import Mathlib
import DiscreteTime.SolowSwanDynamics
import Solow1956.Growth.GeneralSolowApplications
import Solow1956.Growth.GeneralSolowExamples
import AcemogluDifferentialEquations.LinearODE
import AcemogluNeoclassicalGrowth.Detrending
import DiscreteTime.GeneralSolow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# A simple Malthusian model (Acemoglu §21.2.1, Exercise 21.3)

Acemoglu, *Introduction to Modern Economic Growth*, §21.2.1, MS pp. 859–861, and Exercise 21.3
(MS pp. 916–917). Preferences `c^β [y(n − 1) − η₀ n²/2]` (21.6), output `L^{1−α}` (21.7) with land
normalised to one, `L(t+1) = n(t+1) L(t)` (21.8) and wage `(1 − α)L^{−α}` (21.9).

* Fertility: `n = y/η₀` is the unique maximiser of the bracket, with maximal value
  `y²/(2η₀) − y` (`section_21_2_1_fertility`, `malthus_bracket_max`).
* Consumption: `c = w` is optimal when the maximal bracket is positive, `y > 2η₀`
  (`section_21_2_1_consumption`); the book's unqualified "`c(t) = w(t)`" is false at the steady
  state,
  where `y = η₀` and the bracket is negative, so `c = 0` does strictly better
  (`section_21_2_1_consumption_printed_false`).
* (21.10): the symmetric equilibrium law of motion
  `L(t+1) = (1−α)^{1/(1+α)} η₀^{−1/(1+α)} L(t)^{1/(1+α)}` (`equation_21_10`,
  `equation_21_10_book_form`); it is the discrete Solow map with `f(L) = L^{1/(1+α)}`, full
  depreciation and no growth (`malthus_next_eq_solow`), strictly increasing and strictly concave
  (`section_21_2_1_next_strictMonoOn`, `section_21_2_1_next_strictConcaveOn`).
* (21.11): `L* = ((1−α)/η₀)^{1/α}` is the unique positive steady state (`equation_21_11`); it is
  globally stable, the path is monotone, explicitly `L(t) = L*^{1−a^t} L(0)^{a^t}` with
  `a = 1/(1+α)` (`section_21_2_1_global_stability`, `section_21_2_1_path_closed_form`); wages
  fall while population rises and rise while it falls (`section_21_2_1_wages`).
* `c* = (1−α)L*^{−α} = η₀` (`section_21_2_1_consumption_steady`) and consumption converges to it
  (`section_21_2_1_consumption_tendsto`).
* Exercise 21.3 (stochastic Malthus, with (21.8) in place of the printed `n − 1`, see
  `exercise_21_3_printed_false`): the shock rescales `η₀` (`exercise_21_3_law`); `ln L` is a linear
  AR(1) with coefficient `1/(1+α)` (`exercise_21_3_log_ar1`); the band
  `[L*_{1−ε}, L*_{1+ε}]` of the two deterministic steady states is invariant
  (`exercise_21_3_band_invariant`); every path satisfies
  `|ln L(t) − ln L*| ≤ a^t |ln L(0) − ln L*| + |ln(1−ε)|/α` (`exercise_21_3_log_bound`); and a
  rising population means a falling wage (`exercise_21_3_wage_cycle`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section Malthus

/-- Acemoglu, (21.6)/(21.13), MS pp. 859, 862: the bracket `y(n − 1) − (η/2) n²` multiplying
`c^β` (child income `y`, child-rearing cost coefficient `η`). -/
noncomputable def malthus_bracket (η y n : ℝ) : ℝ := y * (n - 1) - η / 2 * n ^ 2

theorem malthus_bracket_gap {η y : ℝ} (hη : 0 < η) (n : ℝ) :
    malthus_bracket η y (y / η) - malthus_bracket η y n = η / 2 * (n - y / η) ^ 2 := by
  unfold malthus_bracket
  field_simp
  ring

/-- The maximal value of the bracket is `y²/(2η) − y`. -/
theorem malthus_bracket_max {η y : ℝ} (hη : 0 < η) :
    malthus_bracket η y (y / η) = y ^ 2 / (2 * η) - y := by
  unfold malthus_bracket
  field_simp
  ring

/-- Acemoglu, §21.2.1, MS p. 861: the optimal number of offspring is `n = y/η₀`, the unique
maximiser of the bracket (for any `c > 0`), i.e. `n(t+1) = (1 − α)L(t+1)^{−α}/η₀`. -/
theorem section_21_2_1_fertility {η y : ℝ} (hη : 0 < η) (n : ℝ) :
    malthus_bracket η y n ≤ malthus_bracket η y (y / η) ∧
      (malthus_bracket η y n = malthus_bracket η y (y / η) → n = y / η) := by
  have h := malthus_bracket_gap (y := y) hη n
  constructor
  · nlinarith [sq_nonneg (n - y / η)]
  · intro he
    have : η / 2 * (n - y / η) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp this]

/-- Acemoglu, §21.2.1, MS p. 861, with the missing hypothesis: when the child income exceeds
`2η₀` (so that the maximal bracket is positive) the choice `c = w`, `n = y/η₀` is optimal among all
`c ∈ [0, w]` and all `n`. -/
theorem section_21_2_1_consumption {β η y w c n : ℝ} (hβ : 0 < β) (hη : 0 < η) (hy : 2 * η < y)
    (hc : 0 ≤ c) (hcw : c ≤ w) :
    c ^ β * malthus_bracket η y n ≤ w ^ β * malthus_bracket η y (y / η) := by
  have hmax := malthus_bracket_max (y := y) hη
  have hpos : 0 < malthus_bracket η y (y / η) := by
    rw [hmax, sub_pos, lt_div_iff₀ (by linarith)]
    nlinarith
  have h1 := (section_21_2_1_fertility (y := y) hη n).1
  have h2 : c ^ β ≤ w ^ β := Real.rpow_le_rpow hc hcw hβ.le
  have h3 : 0 ≤ c ^ β := Real.rpow_nonneg hc β
  calc c ^ β * malthus_bracket η y n ≤ c ^ β * malthus_bracket η y (y / η) :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ w ^ β * malthus_bracket η y (y / η) := mul_le_mul_of_nonneg_right h2 hpos.le

/-- Acemoglu, §21.2.1, MS p. 861: "this maximization problem immediately gives `c(t) = w(t)`" is
false at the steady state, where child income is `y = c* = η₀`: the bracket is then negative for
every `n`, and `c = 0` gives utility `0`, strictly more than `c = w` with the optimal `n`. -/
theorem section_21_2_1_consumption_printed_false {β η w : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hw : 0 < w) :
    ¬ ∀ c n : ℝ, 0 ≤ c → c ≤ w →
      c ^ β * malthus_bracket η η n ≤ w ^ β * malthus_bracket η η (η / η) := by
  intro h
  have := h 0 0 le_rfl hw.le
  rw [Real.zero_rpow hβ.ne', zero_mul, malthus_bracket_max hη] at this
  have hneg : η ^ 2 / (2 * η) - η < 0 := by
    rw [sub_neg, div_lt_iff₀ (by linarith)]
    nlinarith
  have := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hw β) hneg
  linarith

/-- `x = A x^{−a}` iff `x^{1+a} = A` (for `x > 0`). -/
theorem malthus_rpow_neg_fixed_iff {x A a : ℝ} (hx : 0 < x) :
    x = A * x ^ (-a) ↔ x ^ (1 + a) = A := by
  have h1 : x ^ (1 + a) = x * x ^ a := by rw [Real.rpow_add hx, Real.rpow_one]
  have h2 : x ^ (-a) * x ^ a = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  rw [h1]
  constructor
  · intro h
    calc x * x ^ a = A * (x ^ (-a) * x ^ a) := by rw [← mul_assoc, ← h]
      _ = A := by rw [h2, mul_one]
  · intro h
    calc x = x * (x ^ a * x ^ (-a)) := by rw [mul_comm (x ^ a), h2, mul_one]
      _ = A * x ^ (-a) := by rw [← mul_assoc, h]

/-- `x^{1+a} = A` iff `x = A^{1/(1+a)}` (for `x > 0`, `A ≥ 0`, `1 + a > 0`). -/
theorem malthus_rpow_root_iff {x A a : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (ha : 0 < 1 + a) :
    x ^ (1 + a) = A ↔ x = A ^ (1 / (1 + a)) := by
  rw [one_div]
  constructor
  · intro h
    rw [← h, Real.rpow_rpow_inv hx.le ha.ne']
  · intro h
    rw [h, Real.rpow_inv_rpow hA ha.ne']

/-- Acemoglu, (21.10), MS p. 861: the map `L ↦ ((1−α)/η₀)^{1/(1+α)} L^{1/(1+α)}`. -/
noncomputable def malthus_next (α η L : ℝ) : ℝ := ((1 - α) / η) ^ (1 / (1 + α)) * L ^ (1 / (1 + α))

/-- Acemoglu, (21.11), MS p. 861: the steady-state population `L* = ((1−α)/η₀)^{1/α}`. -/
noncomputable def malthus_steady (α η : ℝ) : ℝ := ((1 - α) / η) ^ (1 / α)

/-- Acemoglu, (21.10), MS p. 861: in a symmetric equilibrium `L(t+1) = n(t+1)L(t)` with
`n(t+1) = (1−α)L(t+1)^{−α}/η₀`; for `L(t) > 0` this pins down `L(t+1) > 0` uniquely as
`malthus_next`. -/
theorem equation_21_10 {α η L L' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (hL' : 0 < L') :
    L' = (1 - α) * L' ^ (-α) / η * L ↔ L' = malthus_next α η L := by
  have hA : 0 ≤ (1 - α) / η * L := (mul_pos (div_pos (by linarith) hη) hL).le
  have e : (1 - α) * L' ^ (-α) / η * L = (1 - α) / η * L * L' ^ (-α) := by ring
  rw [e, malthus_rpow_neg_fixed_iff hL', malthus_rpow_root_iff hL' hA (by linarith),
    Real.mul_rpow (div_pos (by linarith) hη).le hL.le]
  rfl

/-- Acemoglu, (21.10), MS p. 861, in the book's factorised form. -/
theorem equation_21_10_book_form {α η L : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    malthus_next α η L = (1 - α) ^ (1 / (1 + α)) * η ^ (-(1 / (1 + α))) * L ^ (1 / (1 + α)) := by
  unfold malthus_next
  rw [Real.div_rpow (by linarith) hη.le, Real.rpow_neg hη.le, div_eq_mul_inv]

/-- Acemoglu, §21.2.1, MS p. 861: (21.10) is the discrete Solow map with `f(L) = L^{1/(1+α)}`,
saving `((1−α)/η₀)^{1/(1+α)}`, full depreciation and no growth. -/
theorem malthus_next_eq_solow (α η L : ℝ) :
    malthus_next α η L = Solow1956.DiscreteTime.next (fun k : ℝ => k ^ (1 / (1 + α)))
      (((1 - α) / η) ^ (1 / (1 + α))) 1 1 L := by
  rw [Solow1956.DiscreteTime.CobbDouglas.next_full_depreciation, div_one]
  rfl

theorem malthus_exponent_bounds {α : ℝ} (hα : 0 < α) :
    0 < 1 / (1 + α) ∧ 1 / (1 + α) < 1 :=
  ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem malthus_saving_pos {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    0 < ((1 - α) / η) ^ (1 / (1 + α)) :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hη) _

theorem malthus_params {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    Solow1956.DiscreteTime.Params (((1 - α) / η) ^ (1 / (1 + α))) 1 1 :=
  ⟨malthus_saving_pos hα1 hη, le_rfl, one_pos, by norm_num⟩

/-- Acemoglu, §21.2.1, MS p. 861: `L(t+1)` is a strictly increasing function of `L(t)`. -/
theorem section_21_2_1_next_strictMonoOn {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    StrictMonoOn (malthus_next α η) (Ici 0) := by
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy (malthus_exponent_bounds hα).1)
    (malthus_saving_pos hα1 hη)

/-- Acemoglu, §21.2.1, MS p. 861: `L(t+1)` is a strictly concave function of `L(t)`. -/
theorem section_21_2_1_next_strictConcaveOn {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    StrictConcaveOn ℝ (Ici 0) (malthus_next α η) := by
  obtain ⟨h0, h1⟩ := malthus_exponent_bounds hα
  have h := Real.strictConcaveOn_rpow h0 h1
  refine ⟨h.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := h.2 hx hy hxy ha hb hab
  have hc := malthus_saving_pos hα1 hη
  simp only [smul_eq_mul] at this ⊢
  unfold malthus_next
  nlinarith [mul_lt_mul_of_pos_left this hc]

theorem malthus_steady_pos {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) : 0 < malthus_steady α η :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hη) _

/-- The Solow steady state of the map is `L*`. -/
theorem malthus_steady_eq_solow {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    Solow1956.SolowSwan.CobbDouglas.steadyState (((1 - α) / η) ^ (1 / (1 + α))) (1 - 1 + 1)
      (1 / (1 + α)) = malthus_steady α η := by
  have hc : 0 ≤ (1 - α) / η := (div_pos (by linarith) hη).le
  unfold Solow1956.SolowSwan.CobbDouglas.steadyState malthus_steady
  rw [show (1 : ℝ) - 1 + 1 = 1 by norm_num, div_one, ← Real.rpow_mul hc]
  congr 1
  field_simp
  rw [add_sub_cancel_left, div_self hα.ne']

/-- `L*` is a fixed point of (21.10). -/
theorem malthus_next_steady {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    malthus_next α η (malthus_steady α η) = malthus_steady α η := by
  have hc : 0 < (1 - α) / η := div_pos (by linarith) hη
  unfold malthus_next malthus_steady
  rw [← Real.rpow_mul hc.le, ← Real.rpow_add hc]
  congr 1
  field_simp
  ring

/-- Acemoglu, (21.11), MS p. 861: `L* = ((1−α)/η₀)^{1/α}` is the unique positive steady state of
(21.10) (uniqueness from the discrete Solow model). -/
theorem equation_21_11 {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃! L : ℝ, 0 < L ∧ malthus_next α η L = L := by
  obtain ⟨h0, h1⟩ := malthus_exponent_bounds hα
  obtain ⟨L, ⟨hL, hLe⟩, hu⟩ := Solow1956.DiscreteTime.existsUnique_steadyState
    (Solow1956.Neoclassical.technology_rpow h0 h1) (malthus_params hα1 hη)
  refine ⟨L, ⟨hL, by rw [malthus_next_eq_solow]; exact hLe⟩, fun L' hL' => hu L' ?_⟩
  exact ⟨hL'.1, by rw [← malthus_next_eq_solow]; exact hL'.2⟩

/-- The unique positive steady state is `L*`. -/
theorem malthus_steady_unique {α η L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (h : malthus_next α η L = L) : L = malthus_steady α η :=
  (equation_21_11 hα hα1 hη).unique ⟨hL, h⟩
    ⟨malthus_steady_pos hα1 hη, malthus_next_steady hα hα1 hη⟩

/-- The population path `L(t) = (21.10)^t (L(0))`. -/
noncomputable def malthus_path (α η L₀ : ℝ) (t : ℕ) : ℝ := (malthus_next α η)^[t] L₀

theorem malthus_path_eq_solow (α η L₀ : ℝ) :
    malthus_path α η L₀ = Solow1956.DiscreteTime.path (fun k : ℝ => k ^ (1 / (1 + α)))
      (((1 - α) / η) ^ (1 / (1 + α))) 1 1 L₀ := by
  funext t
  unfold malthus_path Solow1956.DiscreteTime.path
  congr 1
  funext L
  exact malthus_next_eq_solow α η L

theorem malthus_path_succ (α η L₀ : ℝ) (t : ℕ) :
    malthus_path α η L₀ (t + 1) = malthus_next α η (malthus_path α η L₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Acemoglu, §21.2.1, MS p. 861 (Figure 21.2): from any `L(0) > 0` the path is positive and
converges to `L*`; it increases strictly if `L(0) < L*`, decreases strictly if `L(0) > L*`, and
is constant at `L*`. -/
theorem section_21_2_1_global_stability {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hL₀ : 0 < L₀) :
    (∀ t, 0 < malthus_path α η L₀ t) ∧
      Tendsto (malthus_path α η L₀) atTop (𝓝 (malthus_steady α η)) ∧
      (L₀ < malthus_steady α η → StrictMono (malthus_path α η L₀)) ∧
      (malthus_steady α η < L₀ → StrictAnti (malthus_path α η L₀)) := by
  obtain ⟨h0, h1⟩ := malthus_exponent_bounds hα
  have P := malthus_params hα1 hη
  obtain ⟨hp, hpos, hlim, _⟩ :=
    Solow1956.DiscreteTime.CobbDouglas.positive_dynamics h0 h1 P hL₀
  rw [malthus_steady_eq_solow hα hα1 hη] at hlim
  rw [malthus_path_eq_solow]
  refine ⟨hpos, hlim, fun hlt => ?_, fun hgt => ?_⟩
  · exact Solow1956.DiscreteTime.CobbDouglas.path_strictMono_of_lt h0 h1 P hp
      (by rw [malthus_steady_eq_solow hα hα1 hη]; exact hlt)
  · exact Solow1956.DiscreteTime.CobbDouglas.path_strictAnti_of_gt h0 h1 P hp
      (by rw [malthus_steady_eq_solow hα hα1 hη]; exact hgt)

/-- Acemoglu, §21.2.1, MS p. 861: the explicit path `L(t) = L*^{1 − a^t} L(0)^{a^t}`,
`a = 1/(1+α)` (log distance to `L*` shrinks by the factor `a` each period). -/
theorem section_21_2_1_path_closed_form {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hL₀ : 0 < L₀) (t : ℕ) :
    malthus_path α η L₀ t = malthus_steady α η ^ (1 - (1 / (1 + α)) ^ t) *
      L₀ ^ ((1 / (1 + α)) ^ t) := by
  rw [malthus_path_eq_solow, Solow1956.DiscreteTime.CobbDouglas.path_full_depreciation
    (malthus_saving_pos hα1 hη) one_pos (malthus_exponent_bounds hα).2 hL₀,
    ← malthus_steady_eq_solow hα hα1 hη]
  norm_num

/-- Acemoglu, (21.9), MS p. 860: the wage `(1 − α)L^{−α}`. -/
noncomputable def malthus_wage (α L : ℝ) : ℝ := (1 - α) * L ^ (-α)

theorem malthus_wage_strictAnti {α L₁ L₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hL₁ : 0 < L₁)
    (h : L₁ < L₂) : malthus_wage α L₂ < malthus_wage α L₁ :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hL₁ h (by linarith)) (by linarith)

/-- Acemoglu, §21.2.1, MS p. 861: starting below `L*`, population rises and wages fall every
period; starting above `L*`, population falls and wages rise. -/
theorem section_21_2_1_wages {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hL₀ : 0 < L₀) :
    (L₀ < malthus_steady α η →
      StrictAnti (fun t => malthus_wage α (malthus_path α η L₀ t))) ∧
    (malthus_steady α η < L₀ →
      StrictMono (fun t => malthus_wage α (malthus_path α η L₀ t))) := by
  obtain ⟨hpos, _, hlo, hhi⟩ := section_21_2_1_global_stability hα hα1 hη hL₀
  refine ⟨fun h => fun s t hst => ?_, fun h => fun s t hst => ?_⟩
  · exact malthus_wage_strictAnti hα hα1 (hpos s) (hlo h hst)
  · exact malthus_wage_strictAnti hα hα1 (hpos t) (hhi h hst)

/-- Acemoglu, §21.2.1, MS p. 861: steady-state consumption `c* = (1 − α)(L*)^{−α} = η₀`. -/
theorem section_21_2_1_consumption_steady {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    malthus_wage α (malthus_steady α η) = η := by
  have hc : 0 < (1 - α) / η := div_pos (by linarith) hη
  unfold malthus_wage malthus_steady
  rw [← Real.rpow_mul hc.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one, inv_div]
  field_simp [show (1 - α) ≠ 0 by linarith]

/-- Acemoglu, §21.2.1, MS p. 861: consumption (the wage) converges to `c* = η₀`. -/
theorem section_21_2_1_consumption_tendsto {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hL₀ : 0 < L₀) :
    Tendsto (fun t => malthus_wage α (malthus_path α η L₀ t)) atTop (𝓝 η) := by
  have hlim := (section_21_2_1_global_stability hα hα1 hη hL₀).2.1
  have h := ((Real.continuousAt_rpow_const _ (-α)
    (Or.inl (malthus_steady_pos hα1 hη).ne')).tendsto.comp hlim).const_mul (1 - α)
  have hs := section_21_2_1_consumption_steady hα hα1 hη
  unfold malthus_wage at hs
  rw [hs] at h
  exact h

end Malthus

section MalthusStochastic

/-- Exercise 21.3, MS p. 916, misprint: the printed law `L(t+1) = ε(t)(n(t+1) − 1)L(t)` does not
reduce to (21.8) `L(t+1) = n(t+1)L(t)` when the shock is switched off (`ε(t) = 1`). -/
theorem exercise_21_3_printed_false : ¬ ∀ n L : ℝ, 1 * (n - 1) * L = n * L := by
  intro h
  have := h 0 1
  norm_num at this

/-- Exercise 21.3, MS p. 916 (with (21.8)): if `L(t+1) = ε n(t+1) L(t)` and
`n(t+1) = (1−α)L(t+1)^{−α}/η₀`, then `L(t+1)` is the deterministic map (21.10) with `η₀/ε` in
place of `η₀`. -/
theorem exercise_21_3_law {α η e L L' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) (he : 0 < e)
    (hL : 0 < L) (hL' : 0 < L') :
    L' = e * ((1 - α) * L' ^ (-α) / η) * L ↔ L' = malthus_next α (η / e) L := by
  rw [← equation_21_10 hα hα1 (div_pos hη he) hL hL']
  have : e * ((1 - α) * L' ^ (-α) / η) * L = (1 - α) * L' ^ (-α) / (η / e) * L := by
    field_simp
  rw [this]

/-- Exercise 21.3: `ln L(t+1) − ln L* = a (ln L(t) − ln L*) + a ln ε(t)`, `a = 1/(1+α)`: a linear
AR(1) in logs around the deterministic steady state. -/
theorem exercise_21_3_log_ar1 {α η e L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (he : 0 < e) (hL : 0 < L) :
    Real.log (malthus_next α (η / e) L) - Real.log (malthus_steady α η) =
      1 / (1 + α) * (Real.log L - Real.log (malthus_steady α η)) + 1 / (1 + α) * Real.log e := by
  have hc : 0 < (1 - α) / η := div_pos (by linarith) hη
  have h1α : (1 - α) ≠ 0 := by linarith
  unfold malthus_next malthus_steady
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos (by linarith) (div_pos hη he)) _).ne'
    (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow (div_pos (by linarith) (div_pos hη he)),
    Real.log_rpow hL, Real.log_rpow hc, Real.log_div h1α (div_pos hη he).ne',
    Real.log_div h1α hη.ne', Real.log_div hη.ne' he.ne']
  field_simp
  ring

/-- The stochastic population path driven by shocks `ε(t)`. -/
noncomputable def malthus_stochPath (α η L₀ : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => L₀
  | t + 1 => malthus_next α (η / e t) (malthus_stochPath α η L₀ e t)

theorem malthus_stochPath_succ (α η L₀ : ℝ) (e : ℕ → ℝ) (t : ℕ) :
    malthus_stochPath α η L₀ e (t + 1) = malthus_next α (η / e t) (malthus_stochPath α η L₀ e t) :=
  rfl

theorem malthus_stochPath_pos {α η L₀ : ℝ} {e : ℕ → ℝ} (hα1 : α < 1) (hη : 0 < η)
    (he : ∀ t, 0 < e t) (hL₀ : 0 < L₀) (t : ℕ) : 0 < malthus_stochPath α η L₀ e t := by
  induction t with
  | zero => exact hL₀
  | succ t ih =>
    exact mul_pos (malthus_saving_pos hα1 (div_pos hη (he t))) (Real.rpow_pos_of_pos ih _)

/-- Exercise 21.3, MS p. 916: with shocks `ε(t) ∈ {1 − ε, 1 + ε}`, `0 < ε < 1`, the band between
the two deterministic steady states, `ln L* + ln(1−ε)/α ≤ ln L ≤ ln L* + ln(1+ε)/α`, is invariant:
once the population is in it, it stays there. -/
theorem exercise_21_3_band_invariant {α η ε L₀ : ℝ} {e : ℕ → ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1) (he : ∀ t, e t = 1 - ε ∨ e t = 1 + ε)
    (hL₀ : 0 < L₀)
    (hband : Real.log (1 - ε) / α ≤ Real.log L₀ - Real.log (malthus_steady α η) ∧
      Real.log L₀ - Real.log (malthus_steady α η) ≤ Real.log (1 + ε) / α) (t : ℕ) :
    Real.log (1 - ε) / α ≤ Real.log (malthus_stochPath α η L₀ e t) -
        Real.log (malthus_steady α η) ∧
      Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η) ≤
        Real.log (1 + ε) / α := by
  have hepos : ∀ t, 0 < e t := fun t => by rcases he t with h | h <;> rw [h] <;> linarith
  have hlo : ∀ t, Real.log (1 - ε) ≤ Real.log (e t) := fun t => by
    rcases he t with h | h
    · rw [h]
    · rw [h]
      exact Real.log_le_log (by linarith) (by linarith)
  have hhi : ∀ t, Real.log (e t) ≤ Real.log (1 + ε) := fun t => by
    rcases he t with h | h
    · rw [h]
      exact Real.log_le_log (by linarith) (by linarith)
    · rw [h]
  have ha : 1 / (1 + α) * (1 / α) + 1 / (1 + α) = 1 / α := by field_simp
  have ha0 : 0 < 1 / (1 + α) := (malthus_exponent_bounds hα).1
  induction t with
  | zero => exact hband
  | succ t ih =>
    have hpos := malthus_stochPath_pos hα1 hη hepos hL₀ t
    rw [malthus_stochPath_succ]
    rw [exercise_21_3_log_ar1 hα hα1 hη (hepos t) hpos]
    set x := Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η)
    set a := 1 / (1 + α)
    have e1 : Real.log (1 - ε) / α = a * (Real.log (1 - ε) / α) + a * Real.log (1 - ε) := by
      rw [div_eq_mul_one_div, ← mul_assoc, mul_comm a, mul_assoc, ← mul_add, ha]
    have e2 : Real.log (1 + ε) / α = a * (Real.log (1 + ε) / α) + a * Real.log (1 + ε) := by
      rw [div_eq_mul_one_div, ← mul_assoc, mul_comm a, mul_assoc, ← mul_add, ha]
    constructor
    · rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left ih.1 ha0.le, mul_le_mul_of_nonneg_left (hlo t) ha0.le]
    · rw [e2]
      nlinarith [mul_le_mul_of_nonneg_left ih.2 ha0.le, mul_le_mul_of_nonneg_left (hhi t) ha0.le]

/-- Exercise 21.3, MS p. 916: for every shock path the log population stays within
`a^t |ln L(0) − ln L*| + |ln(1−ε)|/α` of `ln L*` (`a = 1/(1+α)`): the initial condition is forgotten
geometrically and the economy fluctuates in a bounded band around `L*`. -/
theorem exercise_21_3_log_bound {α η ε L₀ : ℝ} {e : ℕ → ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1) (he : ∀ t, e t = 1 - ε ∨ e t = 1 + ε)
    (hL₀ : 0 < L₀) (t : ℕ) :
    |Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η)| ≤
      (1 / (1 + α)) ^ t * |Real.log L₀ - Real.log (malthus_steady α η)| +
        -Real.log (1 - ε) / α := by
  have hepos : ∀ t, 0 < e t := fun t => by rcases he t with h | h <;> rw [h] <;> linarith
  have hB : ∀ t, |Real.log (e t)| ≤ -Real.log (1 - ε) := fun t => by
    have hneg : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
    rcases he t with h | h <;> rw [h]
    · rw [abs_of_neg hneg]
    · have h1 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
      rw [abs_of_pos h1]
      have : Real.log (1 + ε) + Real.log (1 - ε) ≤ 0 := by
        rw [← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_nonpos (by nlinarith) (by nlinarith)
      linarith
  have ha : 1 / (1 + α) * (-Real.log (1 - ε) / α) + 1 / (1 + α) * -Real.log (1 - ε) =
      -Real.log (1 - ε) / α := by field_simp; ring
  have ha0 : 0 < 1 / (1 + α) := (malthus_exponent_bounds hα).1
  induction t with
  | zero =>
    have : 0 ≤ -Real.log (1 - ε) / α :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) hα.le
    simp only [malthus_stochPath, pow_zero, one_mul]
    linarith
  | succ t ih =>
    have hpos := malthus_stochPath_pos hα1 hη hepos hL₀ t
    rw [malthus_stochPath_succ]
    rw [exercise_21_3_log_ar1 hα hα1 hη (hepos t) hpos]
    set x := Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η)
    set a := 1 / (1 + α)
    calc |a * x + a * Real.log (e t)| ≤ |a * x| + |a * Real.log (e t)| := abs_add_le _ _
      _ = a * |x| + a * |Real.log (e t)| := by rw [abs_mul, abs_mul, abs_of_pos ha0]
      _ ≤ a * ((1 / (1 + α)) ^ t * |Real.log L₀ - Real.log (malthus_steady α η)| +
            -Real.log (1 - ε) / α) + a * -Real.log (1 - ε) := by
          gcongr
          exact hB t
      _ = _ := by rw [mul_add, add_assoc, ha, pow_succ]; ring

/-- Exercise 21.3, MS p. 916 (Malthusian cycles): whenever population rises from one period to
the next, the wage falls, and whenever it falls the wage rises. -/
theorem exercise_21_3_wage_cycle {α L L' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hL : 0 < L)
    (hL' : 0 < L') :
    (L < L' → malthus_wage α L' < malthus_wage α L) ∧
      (L' < L → malthus_wage α L < malthus_wage α L') :=
  ⟨malthus_wage_strictAnti hα hα1 hL, malthus_wage_strictAnti hα hα1 hL'⟩

end MalthusStochastic

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The demographic transition (Acemoglu §21.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §21.2.2, MS pp. 861–865. Parents choose
unskilled children (cost `η₀ n²/2`, child income `w_U = (1 − α)U^{−α}` (21.15)) or skilled ones
(cost `η₁ X n²/2`, child income `w_S = X` (21.16)) in the preferences (21.13); both brackets are
`malthus_bracket`.

* (21.17) `n^U = w_U/η₀` and (21.18) `n^S = 1/η₁` (`equation_21_17`, `equation_21_18`); skilled
  parents have fewer children iff `w_U > η₀/η₁` (`section_21_2_2_quality_quantity`).
* Values: `V^U = w_U²/(2η₀) − w_U` and `V^S = X(1/(2η₁) − 1)` (`section_21_2_2_VU`,
  `section_21_2_2_VS`). The printed `V^U = (1−α)²U^{−2α}/(2η₀)` and `V^S = X/(2η₁)` drop the `−y`
  term of (21.13) (`section_21_2_2_VU_printed_false`, `section_21_2_2_VS_printed_false`).
* "Never all skilled": `V^U → ∞` as `U → 0` (`section_21_2_2_VU_tendsto`,
  `section_21_2_2_never_all_skilled`); this survives the correction.
* `V^U ≥ −η₀/2`, with equality only at `U = L*` (`section_21_2_2_VU_ge`). Corrected (21.20): if
  `X(0)(1/(2η₁) − 1) < −η₀/2` nobody ever invests in skills, whatever the population
  (`equation_21_20`); the condition is sharp: if `X(0)(1/(2η₁) − 1) > −η₀/2` the Malthusian path
  eventually makes skills strictly better (`equation_21_20_sharp`). The printed (21.20)
  `X(0)/η₁ < (1−α)²(L*)^{−2α}/η₀` does not guarantee this (`equation_21_20_printed_false`); the
  same instance refutes the printed strict condition before (21.20).
* (21.21): `U(t+1) = u n^U L(t)` solves to `U(t+1) = (u(1−α)L(t)/η₀)^{1/(1+α)}`
  (`equation_21_21`, `equation_21_21_book_form`); the printed exponent `2/(1+α)` on `(1 − α)` is
  wrong (`equation_21_21_printed_false`). The printed first lines of (21.21)–(21.22) use `n − 1`,
  contradicting (21.8) (`section_21_2_2_first_lines_printed_false`, `equation_21_22`,
  `equation_21_22_printed_false`).
* (21.23): with the book's (½-free) indifference and the corrected (21.21) the factor is
  `(1−α)^{2/(1+α)}`, not `(1−α)^{2(1−α)/(1+α)}` (`equation_21_23_book_indifference`,
  `equation_21_23_printed_false`); with the corrected values the indifference condition reads
  `X(t+1)(1/(2η₁) − 1) = ŷ²/(2η₀) − ŷ`, `ŷ = (1−α)^{1/(1+α)}(η₀/(uL(t)))^{α/(1+α)}`
  (`equation_21_23`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section DemographicTransition

/-- Acemoglu, (21.17), MS p. 863: with `e = 0` the optimal fertility is
`n^U = w_U/η₀ = (1 − α)U(t+1)^{−α}/η₀`, the unique maximiser of the bracket. -/
theorem equation_21_17 {α η₀ U : ℝ} (hη₀ : 0 < η₀) (n : ℝ) :
    malthus_bracket η₀ (malthus_wage α U) n ≤
      malthus_bracket η₀ (malthus_wage α U) ((1 - α) * U ^ (-α) / η₀) ∧
    (malthus_bracket η₀ (malthus_wage α U) n =
      malthus_bracket η₀ (malthus_wage α U) ((1 - α) * U ^ (-α) / η₀) →
        n = (1 - α) * U ^ (-α) / η₀) :=
  section_21_2_1_fertility hη₀ n

/-- Acemoglu, (21.18), MS p. 863: with `e = 1` (cost `η₁ X`, child income `w_S = X`) the optimal
fertility is `n^S = X/(η₁ X) = 1/η₁`. -/
theorem equation_21_18 {η₁ X : ℝ} (hη₁ : 0 < η₁) (hX : 0 < X) (n : ℝ) :
    malthus_bracket (η₁ * X) X n ≤ malthus_bracket (η₁ * X) X η₁⁻¹ ∧
      (malthus_bracket (η₁ * X) X n = malthus_bracket (η₁ * X) X η₁⁻¹ → n = η₁⁻¹) := by
  have e : X / (η₁ * X) = η₁⁻¹ := by field_simp
  have := section_21_2_1_fertility (y := X) (mul_pos hη₁ hX) n
  rwa [e] at this

/-- Acemoglu, §21.2.2, MS p. 863 (quality–quantity trade-off): skilled parents have fewer
children, `n^S < n^U`, iff the unskilled wage exceeds `η₀/η₁`. -/
theorem section_21_2_2_quality_quantity {η₀ η₁ wU : ℝ} (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) :
    η₁⁻¹ < wU / η₀ ↔ η₀ / η₁ < wU := by
  rw [lt_div_iff₀ hη₀, div_lt_iff₀ hη₁, inv_mul_eq_div, div_lt_iff₀ hη₁]

/-- The value `V^U` of unskilled children (the bracket at `n^U`). -/
noncomputable def demogTransition_VU (α η₀ U : ℝ) : ℝ :=
  malthus_bracket η₀ (malthus_wage α U) (malthus_wage α U / η₀)

/-- The value `V^S` of skilled children (the bracket at `n^S = 1/η₁`). -/
noncomputable def demogTransition_VS (η₁ X : ℝ) : ℝ := malthus_bracket (η₁ * X) X η₁⁻¹

/-- Acemoglu, §21.2.2, MS p. 863, corrected: `V^U = w_U²/(2η₀) − w_U`. -/
theorem section_21_2_2_VU {α η₀ U : ℝ} (hη₀ : 0 < η₀) :
    demogTransition_VU α η₀ U = malthus_wage α U ^ 2 / (2 * η₀) - malthus_wage α U :=
  malthus_bracket_max hη₀

/-- Acemoglu, §21.2.2, MS p. 863, corrected: `V^S = X/(2η₁) − X`. -/
theorem section_21_2_2_VS {η₁ X : ℝ} (hη₁ : 0 < η₁) :
    demogTransition_VS η₁ X = X * (1 / (2 * η₁) - 1) := by
  unfold demogTransition_VS malthus_bracket
  field_simp
  ring

/-- Acemoglu, §21.2.2, MS p. 863: the printed `V^U = (1−α)²U^{−2α}/(2η₀)` is false (it drops the
`−w_U` coming from `y(n − 1)`): at `U = 1` the two differ by `1 − α ≠ 0`. -/
theorem section_21_2_2_VU_printed_false {α η₀ : ℝ} (hα1 : α < 1) (hη₀ : 0 < η₀) :
    demogTransition_VU α η₀ 1 ≠ 1 / 2 * (1 - α) ^ 2 * (1 : ℝ) ^ (-2 * α) * η₀⁻¹ := by
  rw [section_21_2_2_VU hη₀]
  unfold malthus_wage
  simp only [Real.one_rpow, mul_one]
  intro h
  have : 1 - α = 0 := by
    field_simp at h
    nlinarith
  linarith

/-- Acemoglu, §21.2.2, MS p. 863: the printed `V^S = X/(2η₁)` is false (the `−X` is dropped). -/
theorem section_21_2_2_VS_printed_false {η₁ X : ℝ} (hη₁ : 0 < η₁) (hX : 0 < X) :
    demogTransition_VS η₁ X ≠ 1 / 2 * X * η₁⁻¹ := by
  rw [section_21_2_2_VS hη₁]
  intro h
  have : X = 0 := by
    field_simp at h
    linarith
  linarith

/-- Acemoglu, §21.2.2, MS p. 863: `V^U → ∞` as the unskilled population `U → 0⁺` (still true with
the corrected `V^U`). -/
theorem section_21_2_2_VU_tendsto {α η₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀) :
    Tendsto (demogTransition_VU α η₀) (𝓝[>] 0) atTop := by
  have hw : Tendsto (fun U => malthus_wage α U) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -α < 0)).const_mul_atTop (by linarith)
  have hφ : Tendsto (fun y : ℝ => y ^ 2 / (2 * η₀) - y) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (4 * η₀)] with y hy
    simp only [id]
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  have := hφ.comp hw
  refine this.congr (fun U => ?_)
  simp only [Function.comp, section_21_2_2_VU hη₀]

/-- Acemoglu, §21.2.2, MS p. 863: there is never an equilibrium in which (almost) all offspring
are skilled: for every `X` there is `Ū > 0` with `V^S(X) < V^U(U)` whenever `0 < U < Ū`. -/
theorem section_21_2_2_never_all_skilled {α η₀ η₁ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη₀ : 0 < η₀) (X : ℝ) :
    ∃ Ubar > 0, ∀ U, 0 < U → U < Ubar → demogTransition_VS η₁ X < demogTransition_VU α η₀ U := by
  have h := (section_21_2_2_VU_tendsto hα hα1 hη₀).eventually_gt_atTop (demogTransition_VS η₁ X)
  obtain ⟨Ubar, hU, hball⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  exact ⟨Ubar, hU, fun U h0 h1 => hball ⟨h0, h1⟩⟩

/-- Acemoglu, §21.2.2, MS p. 864: `V^U ≥ −η₀/2` for every `U > 0`, with equality iff `U = L*`
(where `w_U = η₀`). -/
theorem section_21_2_2_VU_ge {α η₀ U : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hU : 0 < U) :
    -η₀ / 2 ≤ demogTransition_VU α η₀ U ∧
      (demogTransition_VU α η₀ U = -η₀ / 2 ↔ U = malthus_steady α η₀) := by
  rw [section_21_2_2_VU hη₀]
  set w := malthus_wage α U
  have key : w ^ 2 / (2 * η₀) - w - -η₀ / 2 = (w - η₀) ^ 2 / (2 * η₀) := by
    field_simp
    ring
  have hsq : 0 ≤ (w - η₀) ^ 2 / (2 * η₀) := div_nonneg (sq_nonneg _) (by linarith)
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (w - η₀) ^ 2 / (2 * η₀) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    have hw : w = η₀ := by
      rcases h0 with h0 | h0
      · nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0]
      · linarith
    have hs := section_21_2_1_consumption_steady hα hα1 hη₀
    rcases lt_trichotomy U (malthus_steady α η₀) with hl | he | hg
    · have := malthus_wage_strictAnti hα hα1 hU hl
      simp only [w] at hw
      linarith
    · exact he
    · have := malthus_wage_strictAnti hα hα1 (malthus_steady_pos hα1 hη₀) hg
      simp only [w] at hw
      linarith
  · have hw : w = η₀ := by
      simp only [w]
      rw [h]
      exact section_21_2_1_consumption_steady hα hα1 hη₀
    rw [hw] at key
    have : (η₀ - η₀) ^ 2 / (2 * η₀) = 0 := by simp
    rw [hw]
    linarith

/-- Acemoglu, (21.20), MS p. 864, corrected: if `X(0)(1/(2η₁) − 1) < −η₀/2`, i.e.
`X(0)(1 − 1/(2η₁)) > η₀/2`, then `V^S(X(0)) < V^U(U)` at every `U > 0`: nobody ever invests in
skills, `X` stays at `X(0)` and the economy is purely Malthusian. -/
theorem equation_21_20 {α η₀ η₁ X₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hη₁ : 0 < η₁) (h : X₀ * (1 / (2 * η₁) - 1) < -η₀ / 2) (U : ℝ) (hU : 0 < U) :
    demogTransition_VS η₁ X₀ < demogTransition_VU α η₀ U := by
  rw [section_21_2_2_VS hη₁]
  linarith [(section_21_2_2_VU_ge hα hα1 hη₀ hU).1]

/-- Acemoglu, (21.20), MS p. 864, sharpness of the corrected condition: if
`X(0)(1/(2η₁) − 1) > −η₀/2`, then along the Malthusian path from any `L(0) > 0` skills eventually
become strictly better than unskilled children (`V^U(L(t)) → −η₀/2`). -/
theorem equation_21_20_sharp {α η₀ η₁ X₀ L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hη₁ : 0 < η₁) (h : -η₀ / 2 < X₀ * (1 / (2 * η₁) - 1)) (hL₀ : 0 < L₀) :
    ∀ᶠ t in atTop, demogTransition_VU α η₀ (malthus_path α η₀ L₀ t) <
      demogTransition_VS η₁ X₀ := by
  have hw := section_21_2_1_consumption_tendsto hα hα1 hη₀ hL₀
  have hφ : Tendsto (fun y : ℝ => y ^ 2 / (2 * η₀) - y) (𝓝 η₀)
      (𝓝 (η₀ ^ 2 / (2 * η₀) - η₀)) :=
    ((continuous_pow 2).div_const _ |>.sub continuous_id).tendsto η₀
  have hv : η₀ ^ 2 / (2 * η₀) - η₀ = -η₀ / 2 := by field_simp; ring
  rw [hv] at hφ
  have hlt : -η₀ / 2 < demogTransition_VS η₁ X₀ := by rwa [section_21_2_2_VS hη₁]
  have := (hφ.comp hw).eventually_lt_const hlt
  filter_upwards [this] with t ht
  simpa only [Function.comp, section_21_2_2_VU hη₀] using ht

theorem demogTransition_rpow_half {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) :
    a ^ (1 / 2 : ℝ) = b := by
  rw [← Real.sqrt_eq_rpow, h, Real.sqrt_sq hb]

/-- Acemoglu, (21.20), MS p. 864, as printed, is not sufficient for a pure Malthusian economy.
With `α = 1/2`, `η₀ = 1`, `η₁ = 2`, `X(0) = 3/5` the standing assumption `X(0)η₁ > η₀` and the
printed (21.20) `X(0)η₁⁻¹ < (1−α)²(L*)^{−2α}η₀⁻¹` hold (`L* = 1/4`), yet at `U = 100/441 < L*`
(reached by the rising Malthusian population) `V^U < V^S`, so parents would invest in skills.
The same numbers refute the printed strict condition before (21.20) with `L(1) = 100/441`. -/
theorem equation_21_20_printed_false :
    (3 / 5 : ℝ) * 2 > 1 ∧
      (3 / 5 : ℝ) * 2⁻¹ < (1 - 1 / 2) ^ 2 * malthus_steady (1 / 2) 1 ^ (-2 * (1 / 2 : ℝ)) * 1⁻¹ ∧
      (3 / 5 : ℝ) * 2⁻¹ < (1 - 1 / 2) ^ 2 * (100 / 441 : ℝ) ^ (-2 * (1 / 2 : ℝ)) * 1⁻¹ ∧
      (100 / 441 : ℝ) < malthus_steady (1 / 2) 1 ∧
      demogTransition_VU (1 / 2) 1 (100 / 441) < demogTransition_VS 2 (3 / 5) := by
  have hL : malthus_steady (1 / 2) 1 = 1 / 4 := by
    unfold malthus_steady
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hU : (100 / 441 : ℝ) ^ (-(1 / 2 : ℝ)) = 21 / 10 := by
    rw [Real.rpow_neg (by norm_num), demogTransition_rpow_half (b := 10 / 21) (by norm_num)
      (by norm_num)]
    norm_num
  have e1 : (-2 * (1 / 2 : ℝ)) = -1 := by norm_num
  refine ⟨by norm_num, ?_, ?_, by rw [hL]; norm_num, ?_⟩
  · rw [hL, e1, Real.rpow_neg_one]
    norm_num
  · rw [e1, Real.rpow_neg_one]
    norm_num
  · rw [section_21_2_2_VU one_pos, section_21_2_2_VS two_pos]
    unfold malthus_wage
    rw [hU]
    norm_num

/-- Acemoglu, (21.21), MS p. 864, corrected: with a fraction `u` of parents choosing unskilled
children, `U(t+1) = u n^U(t+1) L(t)` (by (21.8)) and `n^U = (1−α)U(t+1)^{−α}/η₀` give
`U(t+1) = (u(1−α)L(t)/η₀)^{1/(1+α)}`. -/
theorem equation_21_21 {α η₀ u L U' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hu : 0 ≤ u) (hL : 0 < L) (hU' : 0 < U') :
    U' = u * ((1 - α) * U' ^ (-α) / η₀) * L ↔ U' = (u * (1 - α) * L / η₀) ^ (1 / (1 + α)) := by
  have hA : 0 ≤ u * (1 - α) * L / η₀ :=
    div_nonneg (mul_nonneg (mul_nonneg hu (by linarith)) hL.le) hη₀.le
  have e : u * ((1 - α) * U' ^ (-α) / η₀) * L = u * (1 - α) * L / η₀ * U' ^ (-α) := by ring
  rw [e, malthus_rpow_neg_fixed_iff hU', malthus_rpow_root_iff hU' hA (by linarith)]

/-- Acemoglu, (21.21), MS p. 864, the corrected solution in the book's factorised form
`u^{1/(1+α)}(1−α)^{1/(1+α)}η₀^{−1/(1+α)}L^{1/(1+α)}`. -/
theorem equation_21_21_book_form {α η₀ u L : ℝ} (hα1 : α < 1) (hη₀ : 0 < η₀) (hu : 0 ≤ u)
    (hL : 0 ≤ L) :
    (u * (1 - α) * L / η₀) ^ (1 / (1 + α)) = u ^ (1 / (1 + α)) * (1 - α) ^ (1 / (1 + α)) *
      η₀ ^ (-(1 / (1 + α))) * L ^ (1 / (1 + α)) := by
  have h1α : 0 ≤ 1 - α := by linarith
  rw [Real.div_rpow (mul_nonneg (mul_nonneg hu h1α) hL) hη₀.le, Real.mul_rpow
    (mul_nonneg hu h1α) hL, Real.mul_rpow hu h1α, Real.rpow_neg hη₀.le]
  ring

theorem demogTransition_rpow_ne {b p r : ℝ} (hb : 0 < b) (hb1 : b < 1) (h : p ≠ r) :
    b ^ p ≠ b ^ r := by
  rcases h.lt_or_gt with h | h
  · exact (Real.rpow_lt_rpow_of_exponent_gt hb hb1 h).ne'
  · exact (Real.rpow_lt_rpow_of_exponent_gt hb hb1 h).ne

/-- Acemoglu, (21.21), MS p. 864, as printed (exponent `2/(1+α)` on `1 − α`) is false: at
`u = η₀ = L(t) = 1` the printed value `(1−α)^{2/(1+α)}` does not solve
`U(t+1) = u n^U(t+1) L(t)`. -/
theorem equation_21_21_printed_false {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ¬ ((1 - α) ^ (2 / (1 + α)) = 1 * ((1 - α) * ((1 - α) ^ (2 / (1 + α))) ^ (-α) / 1) * 1) := by
  rw [equation_21_21 hα hα1 one_pos zero_le_one one_pos (Real.rpow_pos_of_pos (by linarith) _),
    one_mul, mul_one, div_one]
  exact demogTransition_rpow_ne (by linarith) (by linarith)
    (by intro h; field_simp at h; linarith)

/-- Acemoglu, (21.21)–(21.22), MS p. 864: the printed first lines `u(n^U − 1)L` and
`(1 − u)(n^S − 1)L` contradict (21.8): their sum is total population `(u n^U + (1−u)n^S)L` minus
`L(t)`, so they cannot both hold with (21.8) when `L(t) ≠ 0`. -/
theorem section_21_2_2_first_lines_printed_false {u nU nS L : ℝ} (hL : L ≠ 0) :
    u * (nU - 1) * L + (1 - u) * (nS - 1) * L = (u * nU + (1 - u) * nS) * L - L ∧
      u * (nU - 1) * L + (1 - u) * (nS - 1) * L ≠ (u * nU + (1 - u) * nS) * L := by
  refine ⟨by ring, fun h => hL ?_⟩
  linarith

/-- Acemoglu, (21.22), MS p. 864 (second line, correct): `S(t+1) = (1 − u) n^S L(t)` with the
optimal `n^S = X/(η₁ X)` (21.18) equals `(1 − u)η₁⁻¹ L(t)`. -/
theorem equation_21_22 {η₁ X u L : ℝ} (hη₁ : 0 < η₁) (hX : 0 < X) :
    (1 - u) * (X / (η₁ * X)) * L = (1 - u) * η₁⁻¹ * L := by
  field_simp

/-- Acemoglu, (21.22), MS p. 864: the printed first line `(1 − u)(n^S − 1)L` differs from the
(correct) second line `(1 − u)η₁⁻¹L` whenever `u < 1` and `L > 0`. -/
theorem equation_21_22_printed_false {η₁ u L : ℝ} (hu : u < 1) (hL : 0 < L) :
    (1 - u) * (η₁⁻¹ - 1) * L ≠ (1 - u) * η₁⁻¹ * L := by
  intro h
  have : (1 - u) * L = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> linarith

/-- The unskilled wage at the corrected (21.21):
`(1−α)U^{−α} = (1−α)^{1/(1+α)} (η₀/(uL))^{α/(1+α)}`. -/
theorem demogTransition_wage_at_U {α η₀ u L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hu : 0 < u) (hL : 0 < L) :
    malthus_wage α ((u * (1 - α) * L / η₀) ^ (1 / (1 + α))) =
      (1 - α) ^ (1 / (1 + α)) * (η₀ / (u * L)) ^ (α / (1 + α)) := by
  have h1α : 0 < 1 - α := by linarith
  have huL : 0 < u * L := mul_pos hu hL
  unfold malthus_wage
  rw [← Real.rpow_mul (by positivity),
    show u * (1 - α) * L / η₀ = (1 - α) * (u * L / η₀) by ring,
    Real.mul_rpow h1α.le (by positivity), ← mul_assoc]
  have e1 : (1 - α) * (1 - α) ^ (1 / (1 + α) * -α) = (1 - α) ^ (1 / (1 + α)) := by
    have := Real.rpow_add h1α 1 (1 / (1 + α) * -α)
    rw [Real.rpow_one] at this
    rw [← this]
    congr 1
    field_simp
    ring
  have e2 : (u * L / η₀) ^ (1 / (1 + α) * -α) = (η₀ / (u * L)) ^ (α / (1 + α)) := by
    rw [show 1 / (1 + α) * -α = -(α / (1 + α)) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div]
  rw [e1, e2]

/-- Acemoglu, (21.23), MS p. 864, with the book's indifference condition
`(1−α)²U^{−2α}/η₀ = X/η₁` and the corrected (21.21): the factor on `1 − α` is `(1−α)^{2/(1+α)}`,
i.e. `X/η₁ = u^{−2α/(1+α)}(1−α)^{2/(1+α)}η₀^{−(1−α)/(1+α)}L^{−2α/(1+α)}`. -/
theorem equation_21_23_book_indifference {α η₀ u L : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη₀ : 0 < η₀) (hu : 0 < u) (hL : 0 < L) :
    malthus_wage α ((u * (1 - α) * L / η₀) ^ (1 / (1 + α))) ^ 2 / η₀ =
      u ^ (-(2 * α / (1 + α))) * (1 - α) ^ (2 / (1 + α)) * η₀ ^ (-((1 - α) / (1 + α))) *
        L ^ (-(2 * α / (1 + α))) := by
  have h1α : 0 < 1 - α := by linarith
  rw [demogTransition_wage_at_U hα hα1 hη₀ hu hL, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul h1α.le, ← Real.rpow_mul (by positivity),
    Real.div_rpow hη₀.le (by positivity), Real.mul_rpow hu.le hL.le]
  have ea : (1 / (1 + α) * ((2 : ℕ) : ℝ)) = 2 / (1 + α) := by push_cast; ring
  have eb : (α / (1 + α) * ((2 : ℕ) : ℝ)) = 2 * α / (1 + α) := by push_cast; ring
  rw [ea, eb, Real.rpow_neg hu.le, Real.rpow_neg hL.le, Real.rpow_neg hη₀.le]
  have ec : η₀ ^ (2 * α / (1 + α)) / η₀ = (η₀ ^ ((1 - α) / (1 + α)))⁻¹ := by
    rw [← Real.rpow_neg hη₀.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hη₀]
    congr 1
    field_simp
    ring
  rw [show (1 - α) ^ (2 / (1 + α)) * (η₀ ^ (2 * α / (1 + α)) / (u ^ (2 * α / (1 + α)) *
      L ^ (2 * α / (1 + α)))) / η₀ = (1 - α) ^ (2 / (1 + α)) * (η₀ ^ (2 * α / (1 + α)) / η₀) /
      (u ^ (2 * α / (1 + α)) * L ^ (2 * α / (1 + α))) by ring, ec]
  field_simp

/-- Acemoglu, (21.23), MS p. 864, as printed (`(1−α)^{2(1−α)/(1+α)}`) is false even with the book's
indifference condition: at `u = η₀ = L(t) = 1`, where (21.21) gives `U = (1−α)^{1/(1+α)}`, the
left side is `(1−α)^{2/(1+α)}`. -/
theorem equation_21_23_printed_false {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    malthus_wage α ((1 * (1 - α) * 1 / 1) ^ (1 / (1 + α))) ^ 2 / 1 ≠
      (1 : ℝ) ^ (-(2 * α / (1 + α))) * (1 - α) ^ (2 * (1 - α) / (1 + α)) *
        (1 : ℝ) ^ (-((1 - α) / (1 + α))) * (1 : ℝ) ^ (-(2 * α / (1 + α))) := by
  rw [equation_21_23_book_indifference hα hα1 one_pos one_pos one_pos]
  simp only [Real.one_rpow, one_mul, mul_one]
  exact demogTransition_rpow_ne (by linarith) (by linarith)
    (by intro h; field_simp at h; linarith)

/-- Acemoglu, (21.23), MS p. 864, fully corrected: with the corrected `V^U`, `V^S` and (21.21),
interior investment `V^U = V^S` holds iff `X(t+1)(1/(2η₁) − 1) = ŷ²/(2η₀) − ŷ`, where
`ŷ = (1−α)^{1/(1+α)} (η₀/(u(t+1)L(t)))^{α/(1+α)}` is the unskilled wage. -/
theorem equation_21_23 {α η₀ η₁ u L X : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hη₁ : 0 < η₁) (hu : 0 < u) (hL : 0 < L) :
    demogTransition_VU α η₀ ((u * (1 - α) * L / η₀) ^ (1 / (1 + α))) =
        demogTransition_VS η₁ X ↔
      X * (1 / (2 * η₁) - 1) =
        ((1 - α) ^ (1 / (1 + α)) * (η₀ / (u * L)) ^ (α / (1 + α))) ^ 2 / (2 * η₀) -
          (1 - α) ^ (1 / (1 + α)) * (η₀ / (u * L)) ^ (α / (1 + α)) := by
  rw [section_21_2_2_VU hη₀, section_21_2_2_VS hη₁, demogTransition_wage_at_U hα hα1 hη₀ hu hL]
  exact eq_comm

end DemographicTransition

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Surplus labour and the dual economy (Acemoglu, §21.3.1, MS pp. 866–870; Exercise 21.4)

Lewis-type migration: urban capital accumulates out of urban output (21.24), rural workers migrate
at most at rate `μ` while the urban wage exceeds the rural wage `B^A` (21.26), and the urban
capital–labour ratio follows (21.27). The production function is the Solow technology
`Solow1956.Neoclassical.Technology f` (Assumptions 1–2 in intensive form, `F(K,L) = L f(K/L)`).

* Urban wage `w(k) = f(k) − k f'(k)`: positive, below `f`, strictly increasing:
  `surplusLabour_wage_pos`, `surplusLabour_wage_strictMono`.
* (21.28) the wage-equalising `k̄` exists uniquely under (21.25): `equation_21_28`.
* (21.29) the steady state `k̂` (`s f(k̂)/k̂ = δ`), reusing `existsUnique_steadyState`:
  `equation_21_29`.
* (21.27) from (21.24) and a migration rate `m(t)`: `equation_21_27`; the migration inclusion
  (21.26) as a set-valued rule `surplusLabourMigration`, its rates `equation_21_26_rate`; the
  printed interval `[0, −μL^R]` is empty: `equation_21_26_printed_empty`.
* Rural population in the migration regime: `section_21_3_1_rural_decay` (reusing
  `equation_B_6_unique`), ratio `ν = L^R/L^U` decreasing to `0`: `section_21_3_1_nu_decay`;
  its derivative `section_21_3_1_nu_hasDerivAt`.
* Convergence of the asymptotically autonomous equation `k̇ = s f(k) − (δ + ε(t))k` with
  `ε(t) → 0` to `k̂`: `section_21_3_1_tendsto_khat` (lower/upper halves
  `surplusLabour_eventually_gt`, `surplusLabour_eventually_lt`); non-vacuity
  `section_21_3_1_tendsto_khat_instance`.
* First transitional case (migration at rate `μ` throughout): convergence to `k̂` and the
  non-monotone path ("falls, then rises"): `section_21_3_1_case_one`; an explicit Cobb–Douglas
  solution with the book's migration regime (Bernoulli substitution, integrating factor):
  `section_21_3_1_case_one_instance`, `section_21_3_1_case_one_instance_applies`.
* Second case (a plateau at `k̄`): migration at a rate `m(t) ≤ μ` with `m ν = s f(k̄)/k̄ − δ > 0`;
  the plateau ends in finite time: `section_21_3_1_plateau_rate_pos`, `section_21_3_1_case_two`.
* Exercise 21.4 (partial): convergence to `k̂` for every migration path with rates in `[0, μ]`
  and `ν → 0` (`exercise_21_4`); a city that starts below `k̄` eventually pays more than the
  village, so migration starts (`exercise_21_4_migration_starts`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology Solow1956.Neoclassical

section SurplusLabour

variable {f : ℝ → ℝ}

/-- Acemoglu, §21.3.1, MS p. 868: the urban (manufacturing) wage `w^U = f(k) − k f'(k)`. -/
noncomputable def surplusLabourWage (f : ℝ → ℝ) (k : ℝ) : ℝ := f k - k * deriv f k

theorem surplusLabour_wage_pos (h : Technology f) {k : ℝ} (hk : 0 < k) :
    0 < surplusLabourWage f k ∧ surplusLabourWage f k < f k := by
  unfold surplusLabourWage
  have h1 := h.output_gap hk
  have h2 := h.marginal_positive k hk
  constructor <;> nlinarith

/-- Acemoglu, §21.3.1, MS p. 868: the urban wage is strictly increasing in `k` (concavity). -/
theorem surplusLabour_wage_strictMono (h : Technology f) :
    StrictMonoOn (surplusLabourWage f) (Ioi 0) := by
  intro k1 hk1 k2 hk2 hlt
  have hs := h.concave.deriv_lt_slope (mem_Ici.mpr (le_of_lt hk1)) (mem_Ici.mpr (le_of_lt hk2))
    hlt (h.differentiable k2 hk2)
  rw [slope_def_field, lt_div_iff₀ (by linarith)] at hs
  have hm := h.marginal_strictAnti hk1 hk2 hlt
  unfold surplusLabourWage
  have hk1' : 0 < k1 := hk1
  nlinarith

theorem surplusLabour_wage_continuousOn (h : Technology f) :
    ContinuousOn (surplusLabourWage f) (Ioi 0) := by
  have hf : ContinuousOn f (Ioi 0) := h.continuous.mono Ioi_subset_Ici_self
  exact hf.sub (continuousOn_id.mul h.derivative_continuous)

/-- Acemoglu, (21.28) with (21.25), MS pp. 868–869: if the urban wage at some `k₁ > 0` exceeds
the rural wage `B^A > 0` (e.g. `k₁ = K(0)`, (21.25)), there is a unique `k̄ > 0` with
`f(k̄) − k̄ f'(k̄) = B^A`, and `k̄ < k₁`. -/
theorem equation_21_28 (h : Technology f) {BA k1 : ℝ} (hBA : 0 < BA) (hk1 : 0 < k1)
    (h25 : BA < surplusLabourWage f k1) :
    ∃ kbar, (0 < kbar ∧ surplusLabourWage f kbar = BA ∧ kbar < k1) ∧
      ∀ k, 0 < k → surplusLabourWage f k = BA → k = kbar := by
  -- a small capital–labour ratio pays less than `B^A`
  have hcont : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have := (h.continuous 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rwa [h.zero] at this
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ), f k < BA ∧ k ∈ Ioo 0 k1 :=
    (hcont.eventually_lt_const hBA).and (Ioo_mem_nhdsGT hk1)
  obtain ⟨e, hfe, he⟩ := hev.exists
  have hwe : surplusLabourWage f e < BA := (surplusLabour_wage_pos h he.1).2.trans hfe
  have hc : ContinuousOn (surplusLabourWage f) (Icc e k1) :=
    (surplusLabour_wage_continuousOn h).mono fun x hx => he.1.trans_le hx.1
  obtain ⟨kbar, hkm, hkv⟩ := intermediate_value_Icc he.2.le hc ⟨hwe.le, h25.le⟩
  have hkpos : 0 < kbar := he.1.trans_le hkm.1
  have hklt : kbar < k1 := lt_of_le_of_ne hkm.2 fun heq => by rw [heq] at hkv; linarith
  refine ⟨kbar, ⟨hkpos, hkv, hklt⟩, fun k hk hkw => ?_⟩
  exact (surplusLabour_wage_strictMono h).injOn hk hkpos (hkw.trans hkv.symm)

/-- Acemoglu, (21.29), MS p. 869: the steady state `k̂` with `s f(k̂)/k̂ = δ` exists uniquely; it
is the Solow steady state `steadyCapital h s δ`. -/
theorem equation_21_29 (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    0 < steadyCapital h s δ ∧ s * f (steadyCapital h s δ) / steadyCapital h s δ = δ ∧
      ∀ k, 0 < k → s * f k / k = δ → k = steadyCapital h s δ := by
  obtain ⟨hp, he⟩ := steadyCapital_spec h hs hδ
  refine ⟨hp, ?_, fun k hk hke => ?_⟩
  · unfold rate at he
    rw [div_eq_iff hp.ne']; linarith
  · refine (steadyCapital_eq h hs hδ hk ?_).symm
    unfold rate
    rw [div_eq_iff hk.ne'] at hke; linarith

/-- Acemoglu, (21.27), MS p. 868: with (21.24) `K̇ = s F(K, L^U) − δK`, `F(K,L) = L f(K/L)`,
`L^U = 1 − L^R` and rural population falling at rate `m` (`L̇^R = −m L^R`), the urban
capital–labour ratio `k = K/L^U` obeys `k̇ = s f(k) − (δ + m ν)k` with `ν = L^R/L^U`. In the
migration regime of (21.26) `m = μ`. -/
theorem equation_21_27 {s δ m t : ℝ} {K LR : ℝ → ℝ} (hLU : LR t < 1)
    (hK : HasDerivAt K (s * ((1 - LR t) * f (K t / (1 - LR t))) - δ * K t) t)
    (hLR : HasDerivAt LR (-m * LR t) t) :
    HasDerivAt (fun u => K u / (1 - LR u))
      (s * f (K t / (1 - LR t)) - (δ + m * (LR t / (1 - LR t))) * (K t / (1 - LR t))) t := by
  have hne : (1 - LR t) ≠ 0 := by linarith
  have := hK.div ((hasDerivAt_const t (1 : ℝ)).sub hLR) hne
  convert this using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Acemoglu, (21.26), MS p. 868: the migration rule as a set-valued map: `L̇^R = −μL^R` when
`w^U > w^R`, `L̇^R ∈ [−μL^R, 0]` when `w^U = w^R`, `L̇^R = 0` when `w^U < w^R`. -/
def surplusLabourMigration (μ wU wR LR : ℝ) : Set ℝ :=
  if wR < wU then {-μ * LR} else if wU = wR then Icc (-μ * LR) 0 else {0}

/-- Acemoglu, (21.26), MS p. 868 (misprint): the printed interval `[0, −μL^R]` is empty when
`μ, L^R > 0`, so read literally (21.26) has no solution at wage equality; the intended set is
`[−μL^R, 0]` (`surplusLabourMigration`). -/
theorem equation_21_26_printed_empty {μ LR : ℝ} (hμ : 0 < μ) (hLR : 0 < LR) :
    Icc 0 (-μ * LR) = ∅ :=
  Icc_eq_empty (by nlinarith)

/-- Acemoglu, (21.26), MS p. 868: every admissible `L̇^R` is `−m L^R` with a migration rate
`m ∈ [0, μ]`, equal to `μ` when `w^U > w^R` and to `0` when `w^U < w^R`. -/
theorem equation_21_26_rate {μ wU wR LR dLR : ℝ} (hμ : 0 ≤ μ) (hLR : 0 < LR)
    (hd : dLR ∈ surplusLabourMigration μ wU wR LR) :
    ∃ m ∈ Icc 0 μ, dLR = -m * LR ∧ (wR < wU → m = μ) ∧ (wU < wR → m = 0) := by
  unfold surplusLabourMigration at hd
  split_ifs at hd with h1 h2
  · exact ⟨μ, ⟨hμ, le_rfl⟩, hd, fun _ => rfl, fun h => absurd h (not_lt.mpr h1.le)⟩
  · have hm0 : 0 ≤ -dLR / LR := div_nonneg (by linarith [hd.2]) hLR.le
    have hm1 : -dLR / LR ≤ μ := by rw [div_le_iff₀ hLR]; linarith [hd.1]
    refine ⟨-dLR / LR, ⟨hm0, hm1⟩, by field_simp, fun h => ?_, fun h => ?_⟩
    · rw [h2] at h; exact absurd h (lt_irrefl _)
    · rw [h2] at h; exact absurd h (lt_irrefl _)
  · refine ⟨0, ⟨le_rfl, hμ⟩, by simpa using hd, fun h => absurd h h1, fun _ => rfl⟩

/-- Acemoglu, §21.3.1, MS p. 869: in the migration regime the rural population decays
exponentially, `L^R(t) = L^R(0) e^{−μt}` (reusing `equation_B_6_unique`). -/
theorem section_21_3_1_rural_decay {μ : ℝ} {LR : ℝ → ℝ} (hd : ∀ t, HasDerivAt LR (-μ * LR t) t)
    (t : ℝ) : LR t = LR 0 * Real.exp (-μ * t) :=
  Acemoglu.DifferentialEquations.equation_B_6_unique (-μ) LR hd t

/-- Acemoglu, §21.3.1, MS p. 869: with `L^R(t) = L^R(0)e^{−μt}`, `0 < L^R(0) < 1`, `μ > 0`, the
rural–urban ratio `ν(t) = L^R/(1 − L^R)` is strictly decreasing and tends to `0`. -/
theorem section_21_3_1_nu_decay {μ c : ℝ} (hμ : 0 < μ) (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMonoOn (fun t => -(c * Real.exp (-μ * t) / (1 - c * Real.exp (-μ * t)))) (Ici 0) ∧
      Tendsto (fun t => c * Real.exp (-μ * t) / (1 - c * Real.exp (-μ * t))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t => c * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => -μ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul c
  refine ⟨fun t1 ht1 t2 ht2 hlt => ?_, ?_⟩
  · have hx1 : c * Real.exp (-μ * t1) < 1 := by
      have : Real.exp (-μ * t1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht1])
      nlinarith [Real.exp_pos (-μ * t1)]
    have hx2 : c * Real.exp (-μ * t2) < c * Real.exp (-μ * t1) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc0
    have hp2 : 0 < c * Real.exp (-μ * t2) := mul_pos hc0 (Real.exp_pos _)
    simp only [neg_lt_neg_iff]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have h2 := hexp.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [zero_div] at h2
    exact h2

/-- Acemoglu, §21.3.1, MS p. 869: if `L̇^R = −m L^R` then `ν = L^R/(1 − L^R)` satisfies
`ν̇ = −m ν (1 + ν)`. -/
theorem section_21_3_1_nu_hasDerivAt {m t : ℝ} {LR : ℝ → ℝ} (hLU : LR t < 1)
    (hLR : HasDerivAt LR (-m * LR t) t) :
    HasDerivAt (fun u => LR u / (1 - LR u))
      (-m * (LR t / (1 - LR t)) * (1 + LR t / (1 - LR t))) t := by
  have hne : (1 - LR t) ≠ 0 := by linarith
  have := hLR.div ((hasDerivAt_const t (1 : ℝ)).sub hLR) hne
  convert this using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Lower half of the convergence in §21.3.1: eventually `k(t) > a` for every `a < k̂`. -/
theorem surplusLabour_eventually_gt (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ε : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t)
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (ha : a < steadyCapital h s δ) :
    ∀ᶠ t in atTop, a < k t := by
  obtain ⟨hks, hrate⟩ := steadyCapital_spec h hs hδ
  set ks := steadyCapital h s δ
  have hksav : s * (f ks / ks) = δ := by
    unfold rate at hrate; field_simp; linarith
  set a2 := (max a (ks / 2) + ks) / 2 with ha2
  have ha2a : a < a2 := by have := le_max_left a (ks / 2); linarith
  have ha2p : 0 < a2 := by have := le_max_right a (ks / 2); linarith
  have ha2k : a2 < ks := by
    have : max a (ks / 2) < ks := max_lt ha (by linarith)
    linarith
  set c := s * (f a2 / a2) - δ with hc_def
  have hc : 0 < c := by
    have := h.average_strictAnti ha2p hks ha2k
    have := mul_lt_mul_of_pos_left this hs
    simp only at this
    linarith
  have hbound : ∀ x, 0 < x → x ≤ a2 → c ≤ s * (f x / x) - δ := by
    intro x hx hxa
    have := h.average_strictAnti.antitoneOn hx ha2p hxa
    have := mul_le_mul_of_nonneg_left this hs.le
    linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((hε.eventually_lt_const (half_pos hc)).and (eventually_ge_atTop 0))
  -- below `a₂` the ratio grows at rate at least `c/2`
  have hgrow : ∀ t, T0 ≤ t → k t ≤ a2 →
      c / 2 * k t ≤ s * f (k t) - (δ + ε t) * k t := by
    intro t ht hka
    have hk := hpos t (hT0 t ht).2
    have hb := hbound (k t) hk hka
    have he := (hT0 t ht).1
    have e : s * f (k t) - (δ + ε t) * k t = k t * (s * (f (k t) / k t) - δ - ε t) := by
      field_simp; ring
    rw [e]
    nlinarith
  -- claim A: the ratio rises above `a₂`
  have hA : ∃ t1, T0 ≤ t1 ∧ a2 ≤ k t1 := by
    by_contra hno
    have hno' : ∀ t, T0 ≤ t → k t < a2 := fun t ht => not_le.mp fun h' => hno ⟨t, ht, h'⟩
    have hT0p : 0 ≤ T0 := (hT0 T0 le_rfl).2
    have hdT : ∀ t ∈ Ici T0, HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t :=
      fun t ht => hd t (hT0p.trans ht)
    have hmono : MonotoneOn k (Ici T0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun t ht => (hdT t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hdT t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : T0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        rw [(hdT t ht').deriv]
        have := hgrow t ht' (hno' t ht').le
        have := hpos t (hT0p.trans ht')
        nlinarith
    set k0 := k T0
    have hk0 : 0 < k0 := hpos T0 hT0p
    have hlin : MonotoneOn (fun t => k t - c / 2 * k0 * t) (Ici T0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun t ht => ((hdT t ht).sub ((hasDerivAt_id t).const_mul _)).continuousAt
          |>.continuousWithinAt
      · exact fun t ht => ((hdT t (interior_subset ht)).sub
          ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : T0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        have hg : HasDerivAt (fun u => k u - c / 2 * k0 * u)
            (s * f (k t) - (δ + ε t) * k t - c / 2 * k0 * 1) t :=
          (hdT t ht').sub ((hasDerivAt_id t).const_mul (c / 2 * k0))
        rw [hg.deriv]
        have h1 := hgrow t ht' (hno' t ht').le
        have h2 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht'
        nlinarith
    set tstar := T0 + 2 * a2 / (c * k0)
    have hts : T0 ≤ tstar := by
      have : 0 ≤ 2 * a2 / (c * k0) := div_nonneg (by linarith) (mul_pos hc hk0).le
      simp only [tstar]; linarith
    have := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr hts) hts
    simp only at this
    have e : c / 2 * k0 * tstar = c / 2 * k0 * T0 + a2 := by
      simp only [tstar]; field_simp
    have := hno' tstar hts
    linarith
  obtain ⟨t1, ht1, hkt1⟩ := hA
  -- claim B: the ratio then stays above `a₂`
  have hB : ∀ t, t1 ≤ t → a2 ≤ k t := by
    intro t ht
    have hT : ∀ u ∈ Icc t1 t, 0 ≤ u ∧ T0 ≤ u := fun u hu =>
      ⟨(hT0 T0 le_rfl).2.trans (ht1.trans hu.1), ht1.trans hu.1⟩
    have := image_le_of_deriv_right_lt_deriv_boundary' (a := t1) (b := t)
      (f := fun u => -k u) (f' := fun u => -(s * f (k u) - (δ + ε u) * k u))
      (B := fun _ => -a2) (B' := fun _ => 0)
      (fun u hu => (hd u (hT u hu).1).neg.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hT u (Ico_subset_Icc_self hu)).1).neg.hasDerivWithinAt)
      (by simpa using hkt1) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun u hu hku => by
        have hk : k u = a2 := by simpa using hku
        have := hgrow u (hT u (Ico_subset_Icc_self hu)).2 hk.le
        rw [hk] at this
        have : 0 < c / 2 * a2 := mul_pos (half_pos hc) ha2p
        change -(s * f (k u) - (δ + ε u) * k u) < 0
        rw [hk]
        linarith) (right_mem_Icc.mpr ht)
    simpa using this
  filter_upwards [eventually_ge_atTop t1] with t ht
  exact ha2a.trans_le (hB t ht)

/-- Upper half of the convergence in §21.3.1: eventually `k(t) < b` for every `b > k̂`. -/
theorem surplusLabour_eventually_lt (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ε : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t)
    (hε : Tendsto ε atTop (𝓝 0)) {b : ℝ} (hb : steadyCapital h s δ < b) :
    ∀ᶠ t in atTop, k t < b := by
  obtain ⟨hks, hrate⟩ := steadyCapital_spec h hs hδ
  set ks := steadyCapital h s δ
  have hksav : s * (f ks / ks) = δ := by
    unfold rate at hrate; field_simp; linarith
  set b2 := (ks + b) / 2 with hb2
  have hb2k : ks < b2 := by linarith
  have hb2b : b2 < b := by linarith
  have hb2p : 0 < b2 := hks.trans hb2k
  set c := δ - s * (f b2 / b2) with hc_def
  have hc : 0 < c := by
    have := h.average_strictAnti hks hb2p hb2k
    have := mul_lt_mul_of_pos_left this hs
    simp only at this
    linarith
  have hbound : ∀ x, b2 ≤ x → s * (f x / x) - δ ≤ -c := by
    intro x hx
    have := h.average_strictAnti.antitoneOn hb2p (hb2p.trans_le hx) hx
    have := mul_le_mul_of_nonneg_left this hs.le
    linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((hε.eventually_const_lt (neg_lt_zero.mpr (half_pos hc))).and (eventually_ge_atTop 0))
  have hshrink : ∀ t, T0 ≤ t → b2 ≤ k t →
      s * f (k t) - (δ + ε t) * k t ≤ -(c / 2) * k t := by
    intro t ht hkb
    have hk := hpos t (hT0 t ht).2
    have hbd := hbound (k t) hkb
    have he := (hT0 t ht).1
    have e : s * f (k t) - (δ + ε t) * k t = k t * (s * (f (k t) / k t) - δ - ε t) := by
      field_simp; ring
    rw [e]
    nlinarith
  have hT0p : 0 ≤ T0 := (hT0 T0 le_rfl).2
  -- claim A: the ratio falls below `b₂`
  have hA : ∃ t1, T0 ≤ t1 ∧ k t1 ≤ b2 := by
    by_contra hno
    have hno' : ∀ t, T0 ≤ t → b2 < k t := fun t ht => not_le.mp fun h' => hno ⟨t, ht, h'⟩
    have hdT : ∀ t ∈ Ici T0, HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t :=
      fun t ht => hd t (hT0p.trans ht)
    have hlin : AntitoneOn (fun t => k t + c / 2 * b2 * t) (Ici T0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun t ht => ((hdT t ht).add ((hasDerivAt_id t).const_mul _)).continuousAt
          |>.continuousWithinAt
      · exact fun t ht => ((hdT t (interior_subset ht)).add
          ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : T0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        have hg : HasDerivAt (fun u => k u + c / 2 * b2 * u)
            (s * f (k t) - (δ + ε t) * k t + c / 2 * b2 * 1) t :=
          (hdT t ht').add ((hasDerivAt_id t).const_mul (c / 2 * b2))
        rw [hg.deriv]
        have h1 := hshrink t ht' (hno' t ht').le
        have h2 := hno' t ht'
        nlinarith
    set k0 := k T0
    set tstar := T0 + 2 * k0 / (c * b2)
    have hk0 : 0 < k0 := hpos T0 hT0p
    have hts : T0 ≤ tstar := by
      have : 0 ≤ 2 * k0 / (c * b2) := div_nonneg (by linarith) (mul_pos hc hb2p).le
      simp only [tstar]; linarith
    have := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr hts) hts
    simp only at this
    have e : c / 2 * b2 * tstar = c / 2 * b2 * T0 + k0 := by
      simp only [tstar]; field_simp
    have := hpos tstar (hT0p.trans hts)
    linarith
  obtain ⟨t1, ht1, hkt1⟩ := hA
  -- claim B: the ratio then stays below `b₂`
  have hB : ∀ t, t1 ≤ t → k t ≤ b2 := by
    intro t ht
    have hT : ∀ u ∈ Icc t1 t, 0 ≤ u ∧ T0 ≤ u := fun u hu =>
      ⟨hT0p.trans (ht1.trans hu.1), ht1.trans hu.1⟩
    exact image_le_of_deriv_right_lt_deriv_boundary' (a := t1) (b := t)
      (f := k) (f' := fun u => s * f (k u) - (δ + ε u) * k u)
      (B := fun _ => b2) (B' := fun _ => 0)
      (fun u hu => (hd u (hT u hu).1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hT u (Ico_subset_Icc_self hu)).1).hasDerivWithinAt)
      hkt1 continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun u hu hku => by
        have := hshrink u (hT u (Ico_subset_Icc_self hu)).2 hku.ge
        rw [hku] at this
        have : 0 < c / 2 * b2 := mul_pos (half_pos hc) hb2p
        change s * f (k u) - (δ + ε u) * k u < 0
        rw [hku]
        linarith) (right_mem_Icc.mpr ht)
  filter_upwards [eventually_ge_atTop t1] with t ht
  exact (hB t ht).trans_lt hb2b

/-- Acemoglu, §21.3.1, MS p. 869: along (21.27) with a vanishing migration term
(`k̇ = s f(k) − (δ + ε(t))k`, `ε(t) → 0`, e.g. `ε = μν` with `ν → 0`) the urban capital–labour
ratio converges to the steady state `k̂` of (21.29). -/
theorem section_21_3_1_tendsto_khat (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ε : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto k atTop (𝓝 (steadyCapital h s δ)) :=
  tendsto_order.2 ⟨fun _ ha => surplusLabour_eventually_gt h hs hδ hpos hd hε ha,
    fun _ hb => surplusLabour_eventually_lt h hs hδ hpos hd hε hb⟩

/-- Non-vacuity of `section_21_3_1_tendsto_khat`: for `f(k) = √k` and any `s, δ > 0` the Solow
path (`ε = 0`, migration stopped) from `general_solow` satisfies its hypotheses. -/
theorem section_21_3_1_tendsto_khat_instance {s δ k0 : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hk0 : 0 < k0) :
    ∃ k : ℝ → ℝ, k 0 = k0 ∧ (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (s * k t ^ (1 / 2 : ℝ) - (δ + 0) * k t) t) := by
  have ht := technology_rpow (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, k, h0, hk, -⟩ := general_solow ht hs hδ hk0
  refine ⟨k, h0, fun t ht => (hk t ht).1, fun t ht => ?_⟩
  have := (hk t ht).2
  simpa [rate] using this

/-- Acemoglu, §21.3.1, first transitional case, MS p. 869: under conditions (1) `k(0) < k̂` and
(3) `s f(k(0)) − (δ + μν(0))k(0) < 0`, if migration continues at rate `μ` with `ν(t) → 0`, the
urban capital–labour ratio first falls below `k(0)`, later rises above it, and converges to
`k̂`; in particular the path is not monotone. -/
theorem section_21_3_1_case_one (h : Technology f) {s δ μ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ν : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + μ * ν t) * k t) t)
    (hν : Tendsto ν atTop (𝓝 0)) (h1 : k 0 < steadyCapital h s δ)
    (h3 : s * f (k 0) - (δ + μ * ν 0) * k 0 < 0) :
    Tendsto k atTop (𝓝 (steadyCapital h s δ)) ∧
      ∃ t1 t2, 0 < t1 ∧ t1 < t2 ∧ k t1 < k 0 ∧ k 0 < k t2 ∧ ¬ MonotoneOn k (Ici 0) ∧
        ¬ AntitoneOn k (Ici 0) := by
  have hε : Tendsto (fun t => μ * ν t) atTop (𝓝 0) := by simpa using hν.const_mul μ
  have hlim := section_21_3_1_tendsto_khat h hs hδ hpos hd hε
  refine ⟨hlim, ?_⟩
  -- an initial fall
  have hsl := (hd 0 le_rfl).tendsto_slope_zero_right
  obtain ⟨t1, ht1, ht1pos⟩ := ((hsl.eventually (gt_mem_nhds h3)).and
    self_mem_nhdsWithin).exists
  have hk1 : k t1 < k 0 := by
    simp only [zero_add, smul_eq_mul] at ht1
    have := (mul_neg_iff.mp ht1)
    rcases this with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · exact absurd ha (not_lt.mpr (inv_pos.mpr ht1pos).le)
  -- a later rise, by convergence to `k̂ > k(0)`
  obtain ⟨t2, ht2⟩ := ((hlim.eventually (lt_mem_nhds h1)).and
    (eventually_gt_atTop t1)).exists
  have ht1p : (0 : ℝ) < t1 := ht1pos
  refine ⟨t1, t2, ht1p, ht2.2, hk1, ht2.1, fun hm => ?_, fun ha => ?_⟩
  · exact absurd (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht1p.le) ht1p.le) (not_le.mpr hk1)
  · exact absurd (ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr (ht1p.trans ht2.2).le)
      (ht1p.trans ht2.2).le) (not_le.mpr ht2.1)

/-- Acemoglu, §21.3.1, second transitional case, MS p. 869: the urban ratio can stay at `k̄` only
if the migration rate keeps `m ν = s f(k̄)/k̄ − δ`, which is positive because `k̄ < k̂`. -/
theorem section_21_3_1_plateau_rate_pos (h : Technology f) {s δ kbar : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hk : 0 < kbar) (hlt : kbar < steadyCapital h s δ) :
    0 < s * (f kbar / kbar) - δ := by
  obtain ⟨hks, -, -⟩ := equation_21_29 h hs hδ
  have h1 := (equation_21_29 h hs hδ).2.1
  have := h.average_strictAnti hk hks hlt
  have := mul_lt_mul_of_pos_left this hs
  simp only at this
  rw [mul_div_assoc] at h1
  linarith

/-- Acemoglu, §21.3.1, second transitional case, MS p. 869: on a plateau `k ≡ k̄` over
`[t₀, t₁]` with migration rate `m(t) ≤ μ` and `m ν = c̄ > 0` (`section_21_3_1_plateau_rate_pos`),
`ν(t) ≥ c̄/μ`, `ν(t₁) ≤ ν(t₀) − c̄(t₁ − t₀)`, so the plateau lasts less than `ν(t₀)/c̄`. -/
theorem section_21_3_1_case_two {μ cbar t0 t1 : ℝ} {ν m : ℝ → ℝ} (hμ : 0 < μ) (hc : 0 < cbar)
    (ht : t0 ≤ t1) (hm : ∀ t ∈ Icc t0 t1, m t ≤ μ) (hmν : ∀ t ∈ Icc t0 t1, m t * ν t = cbar)
    (hpos : ∀ t ∈ Icc t0 t1, 0 < ν t)
    (hd : ∀ t ∈ Icc t0 t1, HasDerivAt ν (-m t * ν t * (1 + ν t)) t) :
    (∀ t ∈ Icc t0 t1, cbar / μ ≤ ν t) ∧ ν t1 ≤ ν t0 - cbar * (t1 - t0) ∧
      t1 - t0 < ν t0 / cbar := by
  have hlow : ∀ t ∈ Icc t0 t1, cbar / μ ≤ ν t := by
    intro t htm
    rw [div_le_iff₀ hμ]
    have := hmν t htm
    have := mul_le_mul_of_nonneg_right (hm t htm) (hpos t htm).le
    linarith
  have hanti : AntitoneOn (fun t => ν t + cbar * t) (Icc t0 t1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t htm => ((hd t htm).add ((hasDerivAt_id t).const_mul cbar)).continuousAt
        |>.continuousWithinAt
    · exact fun t htm => ((hd t (interior_subset htm)).add
        ((hasDerivAt_id t).const_mul cbar)).differentiableAt.differentiableWithinAt
    · intro t htm
      have htm' := interior_subset htm
      have hg : HasDerivAt (fun u => ν u + cbar * u) (-m t * ν t * (1 + ν t) + cbar * 1) t :=
        (hd t htm').add ((hasDerivAt_id t).const_mul cbar)
      rw [hg.deriv]
      have e := hmν t htm'
      have := hpos t htm'
      nlinarith
  have hfin := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only at hfin
  refine ⟨hlow, by linarith, ?_⟩
  rw [lt_div_iff₀ hc]
  have := hpos t1 (right_mem_Icc.mpr ht)
  linarith

/-- Acemoglu, Exercise 21.4 (partial), MS p. 917: whatever the regime sequence of (21.26) —
migration rates `m(t) ∈ [0, μ]` — if the rural–urban ratio `ν(t) → 0` the urban capital–labour
ratio converges to `k̂`. -/
theorem exercise_21_4 (h : Technology f) {s δ μ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ν m : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + m t * ν t) * k t) t)
    (hm : ∀ t, 0 ≤ m t ∧ m t ≤ μ) (hν0 : ∀ t, 0 ≤ ν t) (hν : Tendsto ν atTop (𝓝 0)) :
    Tendsto k atTop (𝓝 (steadyCapital h s δ)) := by
  have hε : Tendsto (fun t => m t * ν t) atTop (𝓝 0) := by
    have hup : Tendsto (fun t => μ * ν t) atTop (𝓝 0) := by simpa using hν.const_mul μ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun t => mul_nonneg (hm t).1 (hν0 t))
      (fun t => mul_le_mul_of_nonneg_right (hm t).2 (hν0 t))
  exact section_21_3_1_tendsto_khat h hs hδ hpos hd hε

/-- Acemoglu, Exercise 21.4 (partial), MS p. 917: if the city starts with `k(0) < k̄` (urban wage
below `B^A`, no migration, Solow dynamics) and `k̄ < k̂`, the urban wage eventually exceeds
`B^A`, so migration starts. -/
theorem exercise_21_4_migration_starts (h : Technology f) {s δ BA kbar : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hkbar : 0 < kbar) (hw : surplusLabourWage f kbar = BA)
    (hlt : kbar < steadyCapital h s δ) {k : ℝ → ℝ} (h0 : 0 < k 0)
    (hk : ∀ t, 0 ≤ t → 0 ≤ k t) (hd : ∀ t, 0 ≤ t → HasDerivAt k (rate f s δ (k t)) t) :
    ∀ᶠ t in atTop, BA < surplusLabourWage f (k t) := by
  have hlim := every_path_converges h hs hδ h0 hk hd
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with t ht
  rw [← hw]
  exact surplusLabour_wage_strictMono h hkbar (hkbar.trans ht) ht

/-- Non-vacuity of `section_21_3_1_case_two`: `μ = 2`, `c̄ = 1` on `[0, 1/2]` with
`ν(t) = 3e^{−t} − 1` and `m = 1/ν` satisfy its hypotheses. -/
theorem section_21_3_1_case_two_instance :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      (1 / (3 * Real.exp (-t) - 1) ≤ 2 ∧
        1 / (3 * Real.exp (-t) - 1) * (3 * Real.exp (-t) - 1) = 1 ∧
        0 < 3 * Real.exp (-t) - 1) ∧
      HasDerivAt (fun u => 3 * Real.exp (-u) - 1)
        (-(1 / (3 * Real.exp (-t) - 1)) * (3 * Real.exp (-t) - 1) *
          (1 + (3 * Real.exp (-t) - 1))) t := by
  intro t ht
  have he : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hν : 1 / 2 ≤ 3 * Real.exp (-t) - 1 := by linarith [ht.2]
  have hpos : 0 < 3 * Real.exp (-t) - 1 := by linarith
  refine ⟨⟨?_, by field_simp, hpos⟩, ?_⟩
  · rw [div_le_iff₀ hpos]; linarith
  · have hd : HasDerivAt (fun u => 3 * Real.exp (-u) - 1) (3 * (Real.exp (-t) * (-1))) t :=
      (((hasDerivAt_neg t).exp).const_mul 3).sub_const 1
    convert hd using 1
    field_simp
    ring

/-- Non-vacuity of `section_21_3_1_case_one` with the book's migration regime: `f(k) = k^{1/2}`,
`s = δ = μ = 1` (so `k̂ = 1`), `L^R(t) = (3/4)e^{−t}` (migration at rate `μ`, `ν(0) = 3`),
`k(0) = 1/4`. By the Bernoulli substitution `x = K^{1/2}`, (21.24) becomes the linear equation
`ẋ = (s√(L^U) − δx)/2`, solved by an integrating factor:
`x(t) = e^{−t/2}(1/4 + ½∫₀ᵗ e^{τ/2}√(L^U(τ)) dτ)`, and `k = x²/L^U`. -/
theorem section_21_3_1_case_one_instance :
    ∃ k ν LR : ℝ → ℝ, (∀ t, HasDerivAt LR (-1 * LR t) t) ∧ (∀ t, ν t = LR t / (1 - LR t)) ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (1 * k t ^ (1 / 2 : ℝ) - (1 + 1 * ν t) * k t) t) ∧
      Tendsto ν atTop (𝓝 0) ∧
      k 0 < steadyCapital (technology_rpow (α := 1 / 2) (by norm_num) (by norm_num)) 1 1 ∧
      1 * k 0 ^ (1 / 2 : ℝ) - (1 + 1 * ν 0) * k 0 < 0 := by
  set LR : ℝ → ℝ := fun t => 3 / 4 * Real.exp (-t)
  set U : ℝ → ℝ := fun t => 1 - LR t
  set g : ℝ → ℝ := fun τ => Real.exp (τ / 2) * Real.sqrt (U τ)
  have hg : Continuous g := by fun_prop
  set x : ℝ → ℝ := fun t => Real.exp (-(t / 2)) * (1 / 4 + 1 / 2 * ∫ τ in (0 : ℝ)..t, g τ)
  set k : ℝ → ℝ := fun t => x t ^ 2 / U t
  set ν : ℝ → ℝ := fun t => LR t / (1 - LR t)
  have hLR : ∀ t, HasDerivAt LR (-1 * LR t) t := fun t => by
    have := ((hasDerivAt_neg t).exp).const_mul (3 / 4 : ℝ)
    convert this using 1; simp only [LR]; ring
  have hU1 : ∀ t, 0 ≤ t → 1 / 4 ≤ U t := fun t ht => by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [U, LR]; linarith
  have hI : ∀ t, 0 ≤ t → 0 ≤ ∫ τ in (0 : ℝ)..t, g τ := fun t ht =>
    intervalIntegral.integral_nonneg ht fun τ _ => mul_nonneg (Real.exp_pos _).le
      (Real.sqrt_nonneg _)
  have hxpos : ∀ t, 0 ≤ t → 0 < x t := fun t ht =>
    mul_pos (Real.exp_pos _) (by nlinarith [hI t ht])
  have hx : ∀ t, HasDerivAt x (-(x t) / 2 + Real.sqrt (U t) / 2) t := by
    intro t
    have h0 : HasDerivAt (fun u : ℝ => -(u / 2)) (-(1 / 2)) t := by
      exact ((hasDerivAt_id t).div_const 2).neg
    have h1 := h0.exp
    have h2 := ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (1 / 2 : ℝ)).const_add
      (1 / 4 : ℝ)
    have := h1.mul h2
    convert this using 1
    simp only [x, g]
    have e : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(1 / 2) * Real.sqrt (U t)) * e
  refine ⟨k, ν, LR, hLR, fun _ => rfl, fun t ht => div_pos (pow_pos (hxpos t ht) 2)
    (by linarith [hU1 t ht]), fun t ht => ?_, ?_, ?_, ?_⟩
  · have hUp : 0 < U t := by linarith [hU1 t ht]
    have hU : HasDerivAt U (-(-1 * LR t)) t := (hLR t).const_sub 1
    have := ((hx t).pow 2).div hU hUp.ne'
    convert this using 1
    have hS : Real.sqrt (U t) ^ 2 = U t := Real.sq_sqrt hUp.le
    have hSp : 0 < Real.sqrt (U t) := Real.sqrt_pos.mpr hUp
    have hr : k t ^ (1 / 2 : ℝ) = x t / Real.sqrt (U t) := by
      rw [← Real.sqrt_eq_rpow]
      simp only [k]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hxpos t ht).le]
    rw [hr]
    simp only [k, ν]
    have hU' : 1 - LR t = U t := rfl
    rw [hU']
    field_simp
    simp only [Pi.pow_apply]
    norm_num
    linear_combination (-2 * U t * x t) * hS
  · exact (section_21_3_1_nu_decay (μ := 1) (c := 3 / 4) one_pos (by norm_num)
      (by norm_num)).2.congr fun t => by
      simp [ν, LR]
  · have h0 : k 0 = 1 / 4 := by
      simp only [k, x, U, LR]; norm_num
    rw [h0, steadyCapital_eq _ one_pos one_pos one_pos (by simp [rate])]
    norm_num
  · have h0 : k 0 = 1 / 4 := by
      simp only [k, x, U, LR]; norm_num
    have hn : ν 0 = 3 := by simp only [ν, LR]; norm_num
    rw [h0, hn, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- `section_21_3_1_case_one` applied to the explicit path of
`section_21_3_1_case_one_instance`: it falls, then rises, and converges to `k̂`. -/
theorem section_21_3_1_case_one_instance_applies :
    ∃ k : ℝ → ℝ,
      Tendsto k atTop
        (𝓝 (steadyCapital (technology_rpow (α := 1 / 2) (by norm_num) (by norm_num)) 1 1)) ∧
      ∃ t1 t2, 0 < t1 ∧ t1 < t2 ∧ k t1 < k 0 ∧ k 0 < k t2 ∧ ¬ MonotoneOn k (Ici 0) ∧
        ¬ AntitoneOn k (Ici 0) := by
  obtain ⟨k, ν, -, -, -, hpos, hd, hν, h1, h3⟩ := section_21_3_1_case_one_instance
  exact ⟨k, section_21_3_1_case_one (technology_rpow (α := 1 / 2) (by norm_num) (by norm_num))
    one_pos one_pos hpos hd hν h1 h3⟩

end SurplusLabour

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Community enforcement, migration and development (Acemoglu, §21.3.2, MS pp. 871–874)

Urban output `X F(L^U, Z)`, learning by doing `Ẋ = η L^U X^ζ`, costless migration and an urban
enforcement cost `ξ`. Write `φ̃(L) = ∂F(L,Z)/∂L` (strictly decreasing, positive, Inada at `0`).

* Labour-market equilibrium (`communityEnfEqm`): `L^U ∈ (0,1]`, net urban wage `Xφ̃(L^U) − ξ ≥ B^A`
  with equality when `L^U < 1`. It exists uniquely (`section_21_3_2_eqm_existsUnique`), is
  nondecreasing in `X` and nonincreasing in `ξ` (`section_21_3_2_eqm_mono`,
  `section_21_3_2_eqm_mono_X`, `section_21_3_2_eqm_anti_xi`).
* The printed `L^U = φ(X/(B^A+ξ))` (interior condition `Xφ̃(L^U) = B^A + ξ`) fails at the corner
  `L^U = 1`; the correct law is `min{φ(·), 1}`: `section_21_3_2_printed_false` (with
  `φ̃(L) = L^{−1/2}`, `section_21_3_2_sqrt_assumptions`, `section_21_3_2_sqrt_eqm`).
* Growth `Ẋ/X = ηL^U X^{ζ−1}` is lower for higher `ξ` (strictly at an interior equilibrium):
  `section_21_3_2_growth_anti_xi`.
* No development trap: every equilibrium path has `X` strictly increasing and unbounded, and the
  economy is fully urbanised in finite time: `section_21_3_2_no_trap`; the text's "may even lead to
  a development trap" is refuted: `section_21_3_2_trap_printed_false`.
* Higher `ξ` slows technological change pathwise (`X_{ξ₂}(t) ≤ X_{ξ₁}(t)` for `ξ₁ ≤ ξ₂`), by a
  time-to-reach comparison of scalar autonomous equations: `communityEnf_path_comparison`,
  `section_21_3_2_slower_with_xi`.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section CommunityEnforcement

/-- Acemoglu, §21.3.2, MS pp. 872–873: urban employment `L` is an equilibrium given modern-sector
productivity `X`: `L ∈ (0,1]`, the net urban wage `X φ̃(L) − ξ` is at least the rural wage `B^A`,
with equality unless the whole population is urban. -/
def communityEnfEqm (φt : ℝ → ℝ) (BA ξ X L : ℝ) : Prop :=
  L ∈ Ioc 0 1 ∧ BA + ξ ≤ X * φt L ∧ (L < 1 → X * φt L = BA + ξ)

/-- Comparative statics of the labour-market equilibrium: a lower cost-to-productivity ratio
`(B^A+ξ)/X` gives (weakly) more urban employment. -/
theorem section_21_3_2_eqm_mono {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 X1 X2 L1 L2 : ℝ} (hX1 : 0 < X1) (hX2 : 0 < X2)
    (hr : (BA + ξ2) / X2 ≤ (BA + ξ1) / X1) (h1 : communityEnfEqm φt BA ξ1 X1 L1)
    (h2 : communityEnfEqm φt BA ξ2 X2 L2) : L1 ≤ L2 := by
  by_contra hlt
  push Not at hlt
  have hL2 : L2 < 1 := hlt.trans_le h1.1.2
  have he := h2.2.2 hL2
  have hφ := hanti h2.1 h1.1 hlt
  have h1' := h1.2.1
  rw [div_le_div_iff₀ hX2 hX1] at hr
  nlinarith [mul_lt_mul_of_pos_left hφ hX1]

/-- Acemoglu, §21.3.2, MS p. 873: urban employment is nondecreasing in productivity `X`. -/
theorem section_21_3_2_eqm_mono_X {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ X1 X2 L1 L2 : ℝ} (hκ : 0 ≤ BA + ξ) (hX1 : 0 < X1) (hX : X1 ≤ X2)
    (h1 : communityEnfEqm φt BA ξ X1 L1) (h2 : communityEnfEqm φt BA ξ X2 L2) : L1 ≤ L2 :=
  section_21_3_2_eqm_mono hanti hX1 (hX1.trans_le hX)
    (div_le_div_of_nonneg_left hκ hX1 hX) h1 h2

/-- Acemoglu, §21.3.2, MS p. 874: urban employment is nonincreasing in the enforcement cost `ξ`. -/
theorem section_21_3_2_eqm_anti_xi {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 X L1 L2 : ℝ} (hX : 0 < X) (hξ : ξ1 ≤ ξ2)
    (h1 : communityEnfEqm φt BA ξ1 X L1) (h2 : communityEnfEqm φt BA ξ2 X L2) : L2 ≤ L1 :=
  section_21_3_2_eqm_mono hanti hX hX (div_le_div_of_nonneg_right (by linarith) hX.le) h2 h1

/-- Acemoglu, §21.3.2, MS pp. 872–873: with `φ̃` continuous, strictly decreasing and Inada at `0`,
for every `X > 0` the equilibrium urban employment exists and is unique. -/
theorem section_21_3_2_eqm_existsUnique {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    (hcont : ContinuousOn φt (Ioc 0 1)) (hinada : Tendsto φt (𝓝[>] 0) atTop)
    {BA ξ X : ℝ} (hX : 0 < X) : ∃! L, communityEnfEqm φt BA ξ X L := by
  have huniq : ∀ L1 L2, communityEnfEqm φt BA ξ X L1 → communityEnfEqm φt BA ξ X L2 → L1 = L2 :=
    fun L1 L2 h1 h2 => le_antisymm (section_21_3_2_eqm_mono hanti hX hX le_rfl h1 h2)
      (section_21_3_2_eqm_mono hanti hX hX le_rfl h2 h1)
  suffices hex : ∃ L, communityEnfEqm φt BA ξ X L by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L, hL, fun L' hL' => huniq L' L hL' hL⟩
  by_cases hcorner : BA + ξ ≤ X * φt 1
  · exact ⟨1, ⟨⟨one_pos, le_rfl⟩, hcorner, fun h => absurd h (lt_irrefl _)⟩⟩
  · push Not at hcorner
    -- a small employment level pays more than `B^A + ξ`
    have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), (BA + ξ) / X < φt L ∧ L ∈ Ioo 0 1 :=
      (hinada.eventually_gt_atTop _).and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨e, hφe, he⟩ := hev.exists
    have hc : ContinuousOn (fun L => X * φt L) (Icc e 1) :=
      continuousOn_const.mul (hcont.mono fun x hx => ⟨he.1.trans_le hx.1, hx.2⟩)
    have hφe' : BA + ξ < X * φt e := by rwa [div_lt_iff₀' hX] at hφe
    obtain ⟨L, hLm, hLv⟩ := intermediate_value_Icc' he.2.le hc ⟨hcorner.le, hφe'.le⟩
    have hL0 : 0 < L := he.1.trans_le hLm.1
    exact ⟨L, ⟨⟨hL0, hLm.2⟩, hLv.ge, fun _ => hLv⟩⟩

/-- The example technology `F(L, Z) = 2√(LZ)` with `Z = 1`: `φ̃(L) = L^{−1/2}` satisfies the
assumptions used above. -/
theorem section_21_3_2_sqrt_assumptions :
    StrictAntiOn (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (Ioc 0 1) ∧
      ContinuousOn (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (Ioc 0 1) ∧
      Tendsto (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (𝓝[>] 0) atTop := by
  refine ⟨fun x hx y _ hxy => Real.rpow_lt_rpow_of_neg hx.1 hxy (by norm_num),
    fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl hx.1.ne')).continuousWithinAt,
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)⟩

/-- For `φ̃(L) = L^{−1/2}` the equilibrium is `L^U = min{(X/(B^A+ξ))², 1}`. -/
theorem section_21_3_2_sqrt_eqm {BA ξ X : ℝ} (hκ : 0 < BA + ξ) (hX : 0 < X) :
    communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) BA ξ X (min ((X / (BA + ξ)) ^ 2) 1) := by
  have hq : 0 < X / (BA + ξ) := div_pos hX hκ
  rcases le_or_gt 1 (X / (BA + ξ)) with h | h
  · have hsq : 1 ≤ (X / (BA + ξ)) ^ 2 := one_le_pow₀ h
    rw [min_eq_right hsq]
    refine ⟨⟨one_pos, le_rfl⟩, ?_, fun h' => absurd h' (lt_irrefl _)⟩
    simp only [Real.one_rpow, mul_one]
    rwa [le_div_iff₀ hκ, one_mul] at h
  · have hsq : (X / (BA + ξ)) ^ 2 < 1 := by nlinarith
    rw [min_eq_left hsq.le]
    have hval : X * ((X / (BA + ξ)) ^ 2) ^ (-(1 / 2) : ℝ) = BA + ξ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    exact ⟨⟨by positivity, hsq.le⟩, hval.ge, fun _ => hval⟩

/-- Acemoglu, §21.3.2, MS p. 873: the printed `L^U = φ(X/(B^A+ξ))`, i.e. the interior condition
`Xφ̃(L^U) = B^A + ξ`, does not describe equilibrium once `X` is large: with `φ̃(L) = L^{−1/2}`,
`B^A = ξ = 1/2`, `X = 4` the unique equilibrium is the corner `L^U = 1` where
`Xφ̃(1) = 4 ≠ 1`. The correct law is `L^U = min{φ(X/(B^A+ξ)), 1}`. -/
theorem section_21_3_2_printed_false :
    ¬ ∀ X L : ℝ, 0 < X → communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (1 / 2) (1 / 2) X L →
      X * L ^ (-(1 / 2) : ℝ) = 1 / 2 + 1 / 2 := by
  intro h
  have he : communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (1 / 2) (1 / 2) 4 1 :=
    ⟨⟨one_pos, le_rfl⟩, by simp only [Real.one_rpow]; norm_num, fun h' => absurd h' (lt_irrefl _)⟩
  have := h 4 1 (by norm_num) he
  simp only [Real.one_rpow] at this
  norm_num at this

/-- Acemoglu, §21.3.2, MS p. 874: at every productivity level `X`, the growth rate
`Ẋ/X = ηL^U X^{ζ−1}` is lower for a higher enforcement cost `ξ`, strictly when the high-`ξ`
equilibrium is interior. -/
theorem section_21_3_2_growth_anti_xi {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 X L1 L2 η ζ : ℝ} (hη : 0 < η) (hX : 0 < X) (hξ : ξ1 ≤ ξ2)
    (h1 : communityEnfEqm φt BA ξ1 X L1) (h2 : communityEnfEqm φt BA ξ2 X L2) :
    η * L2 * X ^ (ζ - 1) ≤ η * L1 * X ^ (ζ - 1) ∧
      (ξ1 < ξ2 → L2 < 1 → η * L2 * X ^ (ζ - 1) < η * L1 * X ^ (ζ - 1)) := by
  have hle := section_21_3_2_eqm_anti_xi hanti hX hξ h1 h2
  have hp : 0 < X ^ (ζ - 1) := Real.rpow_pos_of_pos hX _
  refine ⟨by gcongr, fun hξs hL2 => ?_⟩
  have hlt : L2 < L1 := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have e2 := h2.2.2 hL2
    rw [heq] at hL2 e2
    have e1 := h1.2.2 hL2
    linarith
  gcongr

/-- Acemoglu, §21.3.2, MS pp. 873–874 (corrected): along any equilibrium path
`Ẋ = ηL^U(X)X^ζ` with `L^U(X)` the labour-market equilibrium, `X` is strictly increasing and
unbounded and the whole population is urban after finite time: there is no development trap. -/
theorem section_21_3_2_no_trap {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    (hcont : ContinuousOn φt (Ioc 0 1)) (hinada : Tendsto φt (𝓝[>] 0) atTop)
    (hφ1 : 0 < φt 1) {BA ξ η ζ : ℝ} (hκ : 0 < BA + ξ) (hη : 0 < η) (hζ : 0 ≤ ζ)
    {Lu X : ℝ → ℝ}
    (hLu : ∀ x, 0 < x → communityEnfEqm φt BA ξ x (Lu x)) (hX : ∀ t, 0 ≤ t → 0 < X t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt X (η * Lu (X t) * X t ^ ζ) t) :
    StrictMonoOn X (Ici 0) ∧ Tendsto X atTop atTop ∧ ∃ T, ∀ t, T ≤ t → Lu (X t) = 1 := by
  have hpos : ∀ t, 0 ≤ t → 0 < η * Lu (X t) * X t ^ ζ := fun t ht =>
    mul_pos (mul_pos hη (hLu _ (hX t ht)).1.1) (Real.rpow_pos_of_pos (hX t ht) _)
  have hmono : StrictMonoOn X (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t (le_of_lt ht)).deriv]
      exact hpos t (le_of_lt ht)
  set x0 := X 0
  have hx0 : 0 < x0 := hX 0 le_rfl
  set r := η * Lu x0 * x0 ^ ζ
  have hr : 0 < r := hpos 0 le_rfl
  -- the growth law is bounded below by its initial value
  have hrate : ∀ t, 0 ≤ t → r ≤ η * Lu (X t) * X t ^ ζ := by
    intro t ht
    have hXt : x0 ≤ X t := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hL := section_21_3_2_eqm_mono_X hanti hκ.le hx0 hXt (hLu _ hx0) (hLu _ (hX t ht))
    have hp := Real.rpow_le_rpow hx0.le hXt hζ
    have hL0 : 0 < Lu x0 := (hLu _ hx0).1.1
    have := mul_le_mul hL hp (Real.rpow_pos_of_pos hx0 _).le (hLu _ (hX t ht)).1.1.le
    simp only [r]
    nlinarith
  have hlin : MonotoneOn (fun t => X t - r * t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => ((hd t ht).sub ((hasDerivAt_id t).const_mul r)).continuousAt
        |>.continuousWithinAt
    · exact fun t ht => ((hd t (interior_subset ht)).sub
        ((hasDerivAt_id t).const_mul r)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
      have hg : HasDerivAt (fun u => X u - r * u) (η * Lu (X t) * X t ^ ζ - r * 1) t :=
        (hd t ht').sub ((hasDerivAt_id t).const_mul r)
      rw [hg.deriv]
      linarith [hrate t ht']
  have hlow : ∀ t, 0 ≤ t → x0 + r * t ≤ X t := by
    intro t ht
    have := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    simp only [mul_zero, sub_zero] at this
    linarith
  have htop : Tendsto X atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop x0 (tendsto_id.const_mul_atTop hr))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hlow t ht
  refine ⟨hmono, htop, ?_⟩
  -- full urbanisation once `X φ̃(1) ≥ B^A + ξ`
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((htop.eventually_ge_atTop ((BA + ξ) / φt 1)).and
    (eventually_ge_atTop 0))
  refine ⟨T, fun t ht => ?_⟩
  have hXt := (hT t ht).1
  have hcorner : communityEnfEqm φt BA ξ (X t) 1 :=
    ⟨⟨one_pos, le_rfl⟩, by rwa [div_le_iff₀ hφ1] at hXt, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨L, -, hL⟩ := section_21_3_2_eqm_existsUnique hanti hcont hinada (hX t (hT t ht).2)
  exact (hL _ (hLu _ (hX t (hT t ht).2))).trans (hL _ hcorner).symm

/-- Acemoglu, §21.3.2, MS p. 872: "the community enforcement advantage … may even lead to a
development trap" — not in the stated model: no equilibrium path has bounded modern-sector
productivity. -/
theorem section_21_3_2_trap_printed_false {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    (hcont : ContinuousOn φt (Ioc 0 1)) (hinada : Tendsto φt (𝓝[>] 0) atTop)
    (hφ1 : 0 < φt 1) {BA ξ η ζ : ℝ} (hκ : 0 < BA + ξ) (hη : 0 < η) (hζ : 0 ≤ ζ) :
    ¬ ∃ Lu X : ℝ → ℝ, (∀ x, 0 < x → communityEnfEqm φt BA ξ x (Lu x)) ∧
      (∀ t, 0 ≤ t → 0 < X t) ∧ (∀ t, 0 ≤ t → HasDerivAt X (η * Lu (X t) * X t ^ ζ) t) ∧
      BddAbove (X '' Ici 0) := by
  rintro ⟨Lu, X, hLu, hX, hd, M, hM⟩
  obtain ⟨-, htop, -⟩ := section_21_3_2_no_trap hanti hcont hinada hφ1 hκ hη hζ hLu hX hd
  obtain ⟨t, ht⟩ := ((htop.eventually_gt_atTop M).and (eventually_ge_atTop 0)).exists
  exact absurd (hM ⟨t, ht.2, rfl⟩) (not_le.mpr ht.1)

/-- Comparison of scalar autonomous growth laws by time to reach a level: if `0 < g₂ ≤ g₁` with
`g₁` continuous on `(0,∞)`, solutions from the same `x₀ > 0` satisfy `X₂(t) ≤ X₁(t)` for `t ≥ 0`. -/
theorem communityEnf_path_comparison {g1 g2 X1 X2 : ℝ → ℝ} {x0 : ℝ} (hx0 : 0 < x0)
    (hg1c : ContinuousOn g1 (Ioi 0)) (hg1p : ∀ x, 0 < x → 0 < g1 x)
    (hle : ∀ x, 0 < x → g2 x ≤ g1 x) (h1 : X1 0 = x0) (h2 : X2 0 = x0)
    (hX1 : ∀ t, 0 ≤ t → 0 < X1 t ∧ HasDerivAt X1 (g1 (X1 t)) t)
    (hX2 : ∀ t, 0 ≤ t → 0 < X2 t ∧ HasDerivAt X2 (g2 (X2 t)) t) :
    ∀ t, 0 ≤ t → X2 t ≤ X1 t := by
  have hic : ContinuousOn (fun x => (g1 x)⁻¹) (Ioi 0) :=
    hg1c.inv₀ fun x hx => (hg1p x hx).ne'
  set T : ℝ → ℝ := fun x => ∫ y in x0..x, (g1 y)⁻¹
  have hTd : ∀ x, 0 < x → HasDerivAt T (g1 x)⁻¹ x := by
    intro x hx
    have hsub : uIcc x0 x ⊆ Ioi 0 := fun y hy => by
      rcases le_total x0 x with h | h
      · rw [uIcc_of_le h] at hy; exact hx0.trans_le hy.1
      · rw [uIcc_of_ge h] at hy; exact hx.trans_le hy.1
    exact intervalIntegral.integral_hasDerivAt_right ((hic.mono hsub).intervalIntegrable)
      (hic.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hic.continuousAt (Ioi_mem_nhds hx))
  have hTmono : StrictMonoOn T (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun x hx => (hTd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hTd x hx).deriv]
      exact inv_pos.mpr (hg1p x hx)
  have hT0 : T x0 = 0 := intervalIntegral.integral_same
  -- `T(X₁(t)) − t` is nondecreasing, `T(X₂(t)) − t` is nonincreasing
  have hD : ∀ (X : ℝ → ℝ) (g : ℝ → ℝ), (∀ t, 0 ≤ t → 0 < X t ∧ HasDerivAt X (g (X t)) t) →
      ∀ t, 0 ≤ t → HasDerivAt (fun u => T (X u) - u) ((g1 (X t))⁻¹ * g (X t) - 1) t :=
    fun X g hX t ht => ((hTd _ (hX t ht).1).comp t (hX t ht).2).sub (hasDerivAt_id t)
  have hm1 : MonotoneOn (fun u => T (X1 u) - u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hD X1 g1 hX1 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hD X1 g1 hX1 t (interior_subset ht)).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [(hD X1 g1 hX1 t (interior_subset ht)).deriv,
        inv_mul_cancel₀ (hg1p _ (hX1 t (interior_subset ht)).1).ne']
      simp
  have ha2 : AntitoneOn (fun u => T (X2 u) - u) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hD X2 g2 hX2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hD X2 g2 hX2 t (interior_subset ht)).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hD X2 g2 hX2 t ht').deriv]
      have hp := hX2 t ht'
      have hg := hg1p _ hp.1
      have := hle _ hp.1
      rw [sub_nonpos, inv_mul_le_iff₀ hg, mul_one]
      exact this
  intro t ht
  have e1 := hm1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have e2 := ha2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h1, h2, hT0, sub_zero] at e1 e2
  by_contra hcon
  push Not at hcon
  have := hTmono (hX1 t ht).1 (hX2 t ht).1 hcon
  linarith

/-- Acemoglu, §21.3.2, MS p. 874: "the greater is `ξ`, the slower is technological change and
migration into urban areas" — pathwise: for `ξ₁ ≤ ξ₂` and the same `X(0)`, `X_{ξ₂}(t) ≤ X_{ξ₁}(t)`
and urban employment `L^U(t)` is lower, given that the low-`ξ` equilibrium employment map is
continuous (as in `section_21_3_2_sqrt_eqm`). -/
theorem section_21_3_2_slower_with_xi {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 η ζ x0 : ℝ} (hκ : 0 < BA + ξ1) (hξ : ξ1 ≤ ξ2) (hη : 0 < η) (hx0 : 0 < x0)
    {Lu1 Lu2 X1 X2 : ℝ → ℝ} (hLu1 : ∀ x, 0 < x → communityEnfEqm φt BA ξ1 x (Lu1 x))
    (hLu2 : ∀ x, 0 < x → communityEnfEqm φt BA ξ2 x (Lu2 x)) (hc : ContinuousOn Lu1 (Ioi 0))
    (h1 : X1 0 = x0) (h2 : X2 0 = x0)
    (hX1 : ∀ t, 0 ≤ t → 0 < X1 t ∧ HasDerivAt X1 (η * Lu1 (X1 t) * X1 t ^ ζ) t)
    (hX2 : ∀ t, 0 ≤ t → 0 < X2 t ∧ HasDerivAt X2 (η * Lu2 (X2 t) * X2 t ^ ζ) t) :
    ∀ t, 0 ≤ t → X2 t ≤ X1 t ∧ Lu2 (X2 t) ≤ Lu1 (X1 t) := by
  have hcomp := communityEnf_path_comparison (g1 := fun x => η * Lu1 x * x ^ ζ)
    (g2 := fun x => η * Lu2 x * x ^ ζ) hx0
    ((continuousOn_const.mul hc).mul fun x hx =>
      (Real.continuousAt_rpow_const x ζ (Or.inl (ne_of_gt hx))).continuousWithinAt)
    (fun x hx => mul_pos (mul_pos hη (hLu1 x hx).1.1) (Real.rpow_pos_of_pos hx _))
    (fun x hx => by
      have := section_21_3_2_eqm_anti_xi hanti hx hξ (hLu1 x hx) (hLu2 x hx)
      have hp := Real.rpow_pos_of_pos hx ζ
      gcongr) h1 h2 hX1 hX2
  intro t ht
  have hle := hcomp t ht
  refine ⟨hle, ?_⟩
  have hp1 := (hX1 t ht).1
  have hp2 := (hX2 t ht).1
  exact (section_21_3_2_eqm_anti_xi hanti hp2 hξ (hLu1 _ hp2) (hLu2 _ hp2)).trans
    (section_21_3_2_eqm_mono_X hanti hκ.le hp2 hle (hLu1 _ hp2) (hLu1 _ hp1))

/-- Non-vacuity of `section_21_3_2_no_trap` and `section_21_3_2_slower_with_xi`: with
`φ̃(L) = L^{−1/2}`, `B^A = ξ = 1/2`, `ζ = 0`, `X(0) = 1`, the equilibrium map
`L^U(X) = min{X², 1}` is continuous and `X(t) = 1 + ηt` is an equilibrium path. -/
theorem section_21_3_2_path_instance {η : ℝ} (hη : 0 < η) :
    (∀ x, 0 < x → communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (1 / 2) (1 / 2) x
        (min (x ^ 2) 1)) ∧ ContinuousOn (fun x : ℝ => min (x ^ 2) 1) (Ioi 0) ∧
      ∀ t, 0 ≤ t → 0 < 1 + η * t ∧
        HasDerivAt (fun u => 1 + η * u)
          (η * min ((1 + η * t) ^ 2) 1 * (1 + η * t) ^ (0 : ℝ)) t := by
  refine ⟨fun x hx => ?_, (continuous_pow 2 |>.min continuous_const).continuousOn,
    fun t ht => ⟨by nlinarith, ?_⟩⟩
  · have := section_21_3_2_sqrt_eqm (BA := 1 / 2) (ξ := 1 / 2) (by norm_num) hx
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, div_one] at this
  · have h1 : 1 ≤ (1 + η * t) ^ 2 := one_le_pow₀ (by nlinarith)
    rw [min_eq_right h1, Real.rpow_zero, mul_one, mul_one]
    simpa using ((hasDerivAt_id t).const_mul η).const_add 1

end CommunityEnforcement

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Inappropriate technologies and the dual economy (Acemoglu, §21.3.3, MS pp. 874–876;
Exercise 21.6)

Technology `h ∈ [0, h̄]` is Leontief: it produces `A_h` per unskilled worker and needs `h` skilled
workers per unskilled worker. The allocation problem (21.30) is posed over finite measures `μ` on
`[0, h̄]` (an allocation `L(h)` of unskilled workers that may put point masses on technologies),
with `μ([0,h̄]) = L` and `∫ h dμ = H`. Over densities the supremum is in general not attained
(`section_21_3_3_density_lt`).

* Feasibility and optimality: `dualEconomyFeasible`, `dualEconomyOptimal`; first-order
  conditions (21.31): `dualEconomyKKT`.
* (21.31) is sufficient (weak duality): `equation_21_31_weak_duality`, `equation_21_31_sufficient`;
  complementary slackness: `equation_21_31_support`, `equation_21_31_support_of_optimal`.
* The two-point (dual-economy) allocation `(L − H/h̄)δ₀ + (H/h̄)δ_{h̄}`: `dualEconomyTwoPoint`,
  `section_21_3_3_twoPoint_feasible`, `section_21_3_3_twoPoint_value`. It is optimal **iff** the
  chord condition `A_h ≤ A_0 + (h/h̄)(A_{h̄} − A_0)` holds (`section_21_3_3_twoPoint_optimal_iff`);
  the printed "if `A_{h̄}` is sufficiently high and `A_0 > 0`" is refuted by
  `section_21_3_3_printed_false`.
* Densities never attain the optimum under the strict chord condition:
  `section_21_3_3_density_lt`, `section_21_3_3_density_not_attained`.
* Exercise 21.6: (1) supporting prices `exercise_21_6_1`; (2) the multipliers of the two-point
  solution `exercise_21_6_2`; (3) sufficient conditions `exercise_21_6_3`,
  `exercise_21_6_3_convex`; (4) `exercise_21_6_4` (no worker at `h̄` although `A_{h̄}` is the
  highest); (5) three technologies with ties `exercise_21_6_5`, and only with ties
  (`equation_21_31_support`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology MeasureTheory

section InappropriateTechnology

/-- Acemoglu, (21.30), MS p. 875: `μ` is a feasible allocation of the `L` unskilled workers over
technologies `[0, h̄]` using exactly `H` skilled workers. -/
def dualEconomyFeasible (hbar L H : ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ (Icc 0 hbar)ᶜ = 0 ∧ μ.real univ = L ∧
    Integrable (fun h : ℝ => h) μ ∧ ∫ h, h ∂μ = H

/-- Acemoglu, (21.30), MS p. 875: `μ` maximises output `∫ A_h dμ` among feasible allocations. -/
def dualEconomyOptimal (A : ℝ → ℝ) (hbar L H : ℝ) (μ : Measure ℝ) : Prop :=
  dualEconomyFeasible hbar L H μ ∧ Integrable A μ ∧
    ∀ ν, dualEconomyFeasible hbar L H ν → Integrable A ν → ∫ h, A h ∂ν ≤ ∫ h, A h ∂μ

/-- Acemoglu, (21.31), MS p. 875: `A_h ≤ λ_L + h λ_H` for all `h ∈ [0, h̄]`. -/
def dualEconomyKKT (A : ℝ → ℝ) (hbar lamL lamH : ℝ) : Prop :=
  ∀ h ∈ Icc 0 hbar, A h ≤ lamL + lamH * h

/-- The chord condition: `A` lies below the chord joining `(0, A_0)` and `(h̄, A_{h̄})`. -/
def dualEconomyChord (A : ℝ → ℝ) (hbar : ℝ) : Prop :=
  ∀ h ∈ Icc 0 hbar, A h ≤ A 0 + h / hbar * (A hbar - A 0)

/-- An atom of mass `w` at technology `x`. -/
noncomputable def dualEconomyAtom (w x : ℝ) : Measure ℝ := ENNReal.ofReal w • Measure.dirac x

/-- Acemoglu, §21.3.3, MS p. 875: the dual-economy allocation, `H/h̄` unskilled workers at `h̄`
with all skilled workers, the remaining `L − H/h̄` at `h = 0`. -/
noncomputable def dualEconomyTwoPoint (hbar L H : ℝ) : Measure ℝ :=
  dualEconomyAtom (L - H / hbar) 0 + dualEconomyAtom (H / hbar) hbar

theorem dualEconomyAtom_integrable (w x : ℝ) (f : ℝ → ℝ) : Integrable f (dualEconomyAtom w x) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem dualEconomyAtom_integral {w : ℝ} (hw : 0 ≤ w) (x : ℝ) (f : ℝ → ℝ) :
    ∫ h, f h ∂(dualEconomyAtom w x) = w * f x := by
  unfold dualEconomyAtom
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw, smul_eq_mul]

theorem dualEconomyAtom_compl {hbar w x : ℝ} (hx : x ∈ Icc 0 hbar) :
    dualEconomyAtom w x (Icc 0 hbar)ᶜ = 0 := by
  unfold dualEconomyAtom
  rw [Measure.smul_apply, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
    indicator_of_notMem (by simpa using hx)]
  simp

theorem dualEconomyAtom_isFinite (w x : ℝ) : IsFiniteMeasure (dualEconomyAtom w x) := by
  refine ⟨?_⟩
  unfold dualEconomyAtom
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

/-- A sum of two atoms in `[0, h̄]` with weights `w₁, w₂ ≥ 0` is feasible for `L = w₁ + w₂` and
`H = w₁x₁ + w₂x₂`, with output `w₁A(x₁) + w₂A(x₂)`. -/
theorem dualEconomy_pair {hbar w1 x1 w2 x2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hx1 : x1 ∈ Icc 0 hbar) (hx2 : x2 ∈ Icc 0 hbar) (A : ℝ → ℝ) :
    dualEconomyFeasible hbar (w1 + w2) (w1 * x1 + w2 * x2)
        (dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) ∧
      Integrable A (dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) ∧
      ∫ h, A h ∂(dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) = w1 * A x1 + w2 * A x2 := by
  have hint : ∀ f : ℝ → ℝ, Integrable f (dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) :=
    fun f => (dualEconomyAtom_integrable _ _ f).add_measure (dualEconomyAtom_integrable _ _ f)
  have hval : ∀ f : ℝ → ℝ,
      ∫ h, f h ∂(dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) = w1 * f x1 + w2 * f x2 :=
    fun f => by
      rw [integral_add_measure (dualEconomyAtom_integrable _ _ f)
        (dualEconomyAtom_integrable _ _ f), dualEconomyAtom_integral hw1,
        dualEconomyAtom_integral hw2]
  have := dualEconomyAtom_isFinite w1 x1
  have := dualEconomyAtom_isFinite w2 x2
  refine ⟨⟨inferInstance, ?_, ?_, hint _, hval _⟩, hint A, hval A⟩
  · rw [Measure.add_apply, dualEconomyAtom_compl hx1, dualEconomyAtom_compl hx2, add_zero]
  · have := hval (fun _ => 1)
    rw [integral_const, smul_eq_mul, mul_one] at this
    rw [this]; ring

/-- Acemoglu, (21.31), MS p. 875 (sufficiency, weak duality): if `A_h ≤ λ_L + hλ_H` on
`[0, h̄]`, every feasible allocation produces at most `λ_L L + λ_H H`. -/
theorem equation_21_31_weak_duality {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar lamL lamH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) : ∫ h, A h ∂μ ≤ lamL * L + lamH * H := by
  obtain ⟨hfin, hc, hL, hid, hH⟩ := hμ
  have hae : ∀ᵐ h ∂μ, h ∈ Icc 0 hbar := ae_iff.mpr hc
  have hline : Integrable (fun h : ℝ => lamL + lamH * h) μ :=
    (integrable_const _).add (hid.const_mul _)
  calc ∫ h, A h ∂μ ≤ ∫ h, (lamL + lamH * h) ∂μ :=
        integral_mono_ae hA hline (hae.mono fun h hh => hk h hh)
    _ = lamL * L + lamH * H := by
        rw [integral_add (integrable_const _) (hid.const_mul _), integral_const,
          integral_const_mul, hL, hH, smul_eq_mul, mul_comm]

/-- Acemoglu, (21.31), MS p. 875: a feasible allocation attaining the dual bound is optimal. -/
theorem equation_21_31_sufficient {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar lamL lamH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) (heq : ∫ h, A h ∂μ = lamL * L + lamH * H) :
    dualEconomyOptimal A hbar L H μ :=
  ⟨hμ, hA, fun _ hν hAν => heq ▸ equation_21_31_weak_duality hk hν hAν⟩

/-- Acemoglu, (21.31), MS p. 875 (complementary slackness): an allocation attaining the dual
bound puts no mass on technologies with `A_h < λ_L + hλ_H`. -/
theorem equation_21_31_support {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar lamL lamH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) (heq : ∫ h, A h ∂μ = lamL * L + lamH * H) :
    μ {h | A h < lamL + lamH * h} = 0 := by
  obtain ⟨hfin, hc, hL, hid, hH⟩ := hμ
  have hae : ∀ᵐ h ∂μ, h ∈ Icc 0 hbar := ae_iff.mpr hc
  have hline : Integrable (fun h : ℝ => lamL + lamH * h) μ :=
    (integrable_const _).add (hid.const_mul _)
  have hf : Integrable (fun h => lamL + lamH * h - A h) μ := hline.sub hA
  have hnn : 0 ≤ᵐ[μ] fun h => lamL + lamH * h - A h :=
    hae.mono fun h hh => sub_nonneg.mpr (hk h hh)
  have hint : ∫ h, (lamL + lamH * h - A h) ∂μ = 0 := by
    rw [integral_sub hline hA, integral_add (integrable_const _) (hid.const_mul _),
      integral_const, integral_const_mul, hL, hH, heq, smul_eq_mul]
    ring
  have hsupp := (integral_pos_iff_support_of_nonneg_ae hnn hf).not.mp (by rw [hint]; simp)
  have h0 : μ (Function.support fun h => lamL + lamH * h - A h) = 0 := by
    simpa using hsupp
  refine measure_mono_null (fun h hh => ?_) h0
  simp only [mem_ofPred_eq] at hh
  simp only [Function.mem_support]
  linarith

/-- Complementary slackness for an optimal allocation when some feasible allocation attains
the dual bound. -/
theorem equation_21_31_support_of_optimal {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ}
    {μ μ0 : Measure ℝ} (hk : dualEconomyKKT A hbar lamL lamH)
    (hopt : dualEconomyOptimal A hbar L H μ)
    (hμ0 : dualEconomyFeasible hbar L H μ0) (hA0 : Integrable A μ0)
    (heq0 : ∫ h, A h ∂μ0 = lamL * L + lamH * H) :
    μ {h | A h < lamL + lamH * h} = 0 := by
  obtain ⟨hμ, hA, hmax⟩ := hopt
  have h1 := hmax μ0 hμ0 hA0
  have h2 := equation_21_31_weak_duality hk hμ hA
  exact equation_21_31_support hk hμ hA (le_antisymm h2 (heq0 ▸ h1))

/-- Acemoglu, §21.3.3, MS p. 875: the two-point allocation is feasible when `0 ≤ H ≤ h̄L`. -/
theorem section_21_3_3_twoPoint_feasible {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 ≤ H)
    (hHL : H ≤ L * hbar) : dualEconomyFeasible hbar L H (dualEconomyTwoPoint hbar L H) := by
  have hw1 : 0 ≤ L - H / hbar := by rw [sub_nonneg, div_le_iff₀ hh]; exact hHL
  have := (dualEconomy_pair (A := fun _ => 0) hw1 (div_nonneg hH hh.le)
    ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩).1
  rw [show L - H / hbar + H / hbar = L by ring,
    show (L - H / hbar) * 0 + H / hbar * hbar = H by rw [mul_zero, zero_add]; field_simp] at this
  exact this

/-- Acemoglu, §21.3.3, MS p. 875: output of the two-point allocation. -/
theorem section_21_3_3_twoPoint_value {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 ≤ H)
    (hHL : H ≤ L * hbar) :
    Integrable A (dualEconomyTwoPoint hbar L H) ∧
      ∫ h, A h ∂(dualEconomyTwoPoint hbar L H) = (L - H / hbar) * A 0 + H / hbar * A hbar := by
  have hw1 : 0 ≤ L - H / hbar := by rw [sub_nonneg, div_le_iff₀ hh]; exact hHL
  have := dualEconomy_pair (A := A) hw1 (div_nonneg hH hh.le) ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩
  exact ⟨this.2.1, this.2.2⟩

/-- Acemoglu, Exercise 21.6(3), MS p. 917: under the chord condition the two-point (dual-economy)
allocation is optimal, supported by `λ_L = A_0`, `λ_H = (A_{h̄} − A_0)/h̄`. -/
theorem exercise_21_6_3 {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 ≤ H)
    (hHL : H ≤ L * hbar) (hc : dualEconomyChord A hbar) :
    dualEconomyOptimal A hbar L H (dualEconomyTwoPoint hbar L H) := by
  obtain ⟨hint, hval⟩ := section_21_3_3_twoPoint_value (A := A) hh hH hHL
  refine equation_21_31_sufficient (lamL := A 0) (lamH := (A hbar - A 0) / hbar) (fun h hm => ?_)
    (section_21_3_3_twoPoint_feasible hh hH hHL) hint ?_
  · have := hc h hm
    calc A h ≤ A 0 + h / hbar * (A hbar - A 0) := this
      _ = A 0 + (A hbar - A 0) / hbar * h := by ring
  · rw [hval]; field_simp; ring

/-- Acemoglu, Exercise 21.6(3), MS p. 917: a convex `A` satisfies the chord condition. -/
theorem exercise_21_6_3_convex {A : ℝ → ℝ} {hbar : ℝ} (hh : 0 < hbar)
    (hA : ConvexOn ℝ (Icc 0 hbar) A) : dualEconomyChord A hbar := by
  intro h hm
  have hb0 : 0 ≤ h / hbar := div_nonneg hm.1 hh.le
  have hb1 : h / hbar ≤ 1 := (div_le_one hh).mpr hm.2
  have := hA.2 (x := 0) (y := hbar) ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ (sub_nonneg.mpr hb1) hb0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at this
  rw [show h / hbar * hbar = h by field_simp] at this
  linarith

/-- Acemoglu, §21.3.3, MS p. 875 (corrected), with Exercise 21.6(2): for `0 < H < h̄L` the
two-point dual-economy allocation is optimal **iff** the chord condition holds. When it fails at
some `h`, mixing in technology `h` raises output. -/
theorem section_21_3_3_twoPoint_optimal_iff {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar)
    (hH : 0 < H) (hHL : H < L * hbar) :
    dualEconomyOptimal A hbar L H (dualEconomyTwoPoint hbar L H) ↔ dualEconomyChord A hbar := by
  refine ⟨fun hopt => ?_, exercise_21_6_3 hh hH.le hHL.le⟩
  obtain ⟨-, -, hmax⟩ := hopt
  obtain ⟨-, hval⟩ := section_21_3_3_twoPoint_value (A := A) hh hH.le hHL.le
  intro h0 hm
  by_contra hcon
  push Not at hcon
  have hL : 0 < L := by
    by_contra h; push Not at h; nlinarith
  have hh0 : 0 < h0 := by
    rcases hm.1.lt_or_eq with h | h
    · exact h
    · subst h; simp at hcon
  have hh1 : h0 < hbar := by
    rcases hm.2.lt_or_eq with h | h
    · exact h
    · subst h; rw [div_self hh.ne'] at hcon; linarith
  set s := (A hbar - A 0) / hbar
  have hcon' : A 0 + s * h0 < A h0 := by
    have : h0 / hbar * (A hbar - A 0) = s * h0 := by simp only [s]; ring
    linarith
  have htwo : ∫ h, A h ∂(dualEconomyTwoPoint hbar L H) = L * A 0 + H * s := by
    rw [hval]; simp only [s]; field_simp; ring
  rcases le_or_gt H (L * h0) with hc | hc
  · -- mean below `h₀`: mix technologies `0` and `h₀`
    have hw1 : 0 ≤ L - H / h0 := by rw [sub_nonneg, div_le_iff₀ hh0]; exact hc
    have hw2 : 0 < H / h0 := div_pos hH hh0
    obtain ⟨hf, hi, hv⟩ := dualEconomy_pair (A := A) hw1 hw2.le ⟨le_rfl, hh.le⟩
      ⟨hh0.le, hh1.le⟩
    rw [show L - H / h0 + H / h0 = L by ring,
      show (L - H / h0) * 0 + H / h0 * h0 = H by rw [mul_zero, zero_add]; field_simp] at hf
    have := hmax _ hf hi
    rw [hv, htwo] at this
    have : H / h0 * (A 0 + s * h0) < H / h0 * A h0 := mul_lt_mul_of_pos_left hcon' hw2
    have e : H / h0 * (s * h0) = H * s := by field_simp
    nlinarith
  · -- mean above `h₀`: mix technologies `h₀` and `h̄`
    have hd : 0 < hbar - h0 := by linarith
    have hw1 : 0 < (L * hbar - H) / (hbar - h0) := div_pos (by linarith) hd
    have hw2 : 0 ≤ (H - L * h0) / (hbar - h0) := div_nonneg (by linarith) hd.le
    obtain ⟨hf, hi, hv⟩ := dualEconomy_pair (A := A) hw1.le hw2 ⟨hh0.le, hh1.le⟩
      ⟨hh.le, le_rfl⟩
    rw [show (L * hbar - H) / (hbar - h0) + (H - L * h0) / (hbar - h0) = L by
        field_simp; ring,
      show (L * hbar - H) / (hbar - h0) * h0 + (H - L * h0) / (hbar - h0) * hbar = H by
        field_simp; ring] at hf
    have := hmax _ hf hi
    rw [hv, htwo] at this
    have h1 := mul_lt_mul_of_pos_left hcon' hw1
    have e : (L * hbar - H) / (hbar - h0) * (A 0 + s * h0) +
        (H - L * h0) / (hbar - h0) * A hbar = L * A 0 + H * s := by
      simp only [s]; field_simp; ring
    linarith

/-- Acemoglu, §21.3.3, MS p. 875: "if `A_{h̄}` is sufficiently high and `A_0 > 0`" the two-point
allocation is optimal — false. With `h̄ = 1`, `L = 1`, `H = 1/2` and the increasing concave
technologies `A_h = 1 + c√h` (`A_0 = 1`), the two-point allocation is not optimal for any
`c > 0`, however high `A_{h̄} = 1 + c`. -/
theorem section_21_3_3_printed_false :
    ¬ ∃ M : ℝ, ∀ c : ℝ, 0 < c → M ≤ 1 + c * Real.sqrt 1 →
      dualEconomyOptimal (fun h => 1 + c * Real.sqrt h) 1 1 (1 / 2)
        (dualEconomyTwoPoint 1 1 (1 / 2)) := by
  rintro ⟨M, hM⟩
  have hc : 0 < |M| + 1 := by positivity
  have hopt := hM (|M| + 1) hc (by rw [Real.sqrt_one]; linarith [le_abs_self M])
  have hchord := (section_21_3_3_twoPoint_optimal_iff (A := fun h => 1 + (|M| + 1) * Real.sqrt h)
    one_pos (by norm_num) (by norm_num)).mp hopt
  have := hchord (1 / 4) ⟨by norm_num, by norm_num⟩
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [hs, Real.sqrt_one, Real.sqrt_zero, mul_zero, add_zero, div_one] at this
  nlinarith

/-- Acemoglu, §21.3.3, MS p. 875 (densities): if `A` lies strictly below the chord on `(0, h̄)`,
any feasible allocation without atoms at `0` and `h̄` (e.g. one given by a density `L(h)`)
produces strictly less than the two-point allocation. -/
theorem section_21_3_3_density_lt {A : ℝ → ℝ} {hbar L H : ℝ} {μ : Measure ℝ} (hh : 0 < hbar)
    (hL : 0 < L) (hstrict : ∀ h ∈ Ioo 0 hbar, A h < A 0 + h / hbar * (A hbar - A 0))
    (hμ : dualEconomyFeasible hbar L H μ) (hA : Integrable A μ) (h0 : μ {0} = 0)
    (h1 : μ {hbar} = 0) :
    ∫ h, A h ∂μ < (L - H / hbar) * A 0 + H / hbar * A hbar := by
  set lamL := A 0
  set lamH := (A hbar - A 0) / hbar
  have hk : dualEconomyKKT A hbar lamL lamH := by
    intro h hm
    rcases hm.1.lt_or_eq with h' | h'
    · rcases hm.2.lt_or_eq with h'' | h''
      · have := hstrict h ⟨h', h''⟩
        have e : h / hbar * (A hbar - A 0) = lamH * h := by simp only [lamH]; ring
        linarith
      · subst h''; simp only [lamL, lamH]; field_simp; linarith
    · subst h'; simp [lamL]
  have hle := equation_21_31_weak_duality hk hμ hA
  have hval : lamL * L + lamH * H = (L - H / hbar) * A 0 + H / hbar * A hbar := by
    simp only [lamL, lamH]; field_simp; ring
  rw [← hval]
  refine lt_of_le_of_ne hle fun heq => ?_
  have hnull := equation_21_31_support hk hμ hA heq
  obtain ⟨hfin, hc, hLμ, -, -⟩ := hμ
  have hsub : (univ : Set ℝ) ⊆ (Icc 0 hbar)ᶜ ∪ {0} ∪ {hbar} ∪ {h | A h < lamL + lamH * h} := by
    intro h _
    by_cases hm : h ∈ Icc 0 hbar
    · rcases hm.1.lt_or_eq with h' | h'
      · rcases hm.2.lt_or_eq with h'' | h''
        · right
          have := hstrict h ⟨h', h''⟩
          have e : h / hbar * (A hbar - A 0) = lamH * h := by simp only [lamH]; ring
          simp only [mem_ofPred_eq]; linarith
        · left; right; exact h''
      · left; left; right; exact h'.symm
    · left; left; left; exact hm
  have hzero : μ univ = 0 := measure_mono_null hsub (measure_union_null
    (measure_union_null (measure_union_null hc h0) h1) hnull)
  have : μ.real univ = 0 := by simp [Measure.real, hzero]
  linarith

/-- Acemoglu, §21.3.3, MS p. 875: over allocations given by densities (`μ ≪` Lebesgue) the
optimum is not attained when `A` is strictly below the chord on `(0, h̄)`: every such allocation
is strictly beaten by the two-point allocation. -/
theorem section_21_3_3_density_not_attained {A : ℝ → ℝ} {hbar L H : ℝ} {μ : Measure ℝ}
    (hh : 0 < hbar) (hL : 0 < L) (hH : 0 ≤ H) (hHL : H ≤ L * hbar)
    (hstrict : ∀ h ∈ Ioo 0 hbar, A h < A 0 + h / hbar * (A hbar - A 0))
    (hμ : dualEconomyFeasible hbar L H μ) (hA : Integrable A μ) (hac : μ ≪ volume) :
    ∫ h, A h ∂μ < ∫ h, A h ∂(dualEconomyTwoPoint hbar L H) := by
  rw [(section_21_3_3_twoPoint_value hh hH hHL).2]
  exact section_21_3_3_density_lt hh hL hstrict hμ hA (hac (Real.volume_singleton))
    (hac Real.volume_singleton)

/-- Acemoglu, Exercise 21.6(1), MS p. 917: competitive prices supporting an allocation — an
unskilled wage `w_L` and skilled wage `w_H` such that no technology makes positive profits
`A_h − w_L − h w_H` and active technologies break even — make that allocation output-maximising
(this is why (21.30) describes the competitive equilibrium). -/
theorem exercise_21_6_1 {A : ℝ → ℝ} {hbar L H wL wH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar wL wH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) (hzero : μ {h | A h < wL + wH * h} = 0) :
    dualEconomyOptimal A hbar L H μ := by
  refine equation_21_31_sufficient hk hμ hA ?_
  obtain ⟨hfin, hc, hL, hid, hH⟩ := hμ
  have hae : ∀ᵐ h ∂μ, A h = wL + wH * h := by
    have h1 : ∀ᵐ h ∂μ, h ∈ Icc 0 hbar := ae_iff.mpr hc
    have h2 : ∀ᵐ h ∂μ, ¬ A h < wL + wH * h := ae_iff.mpr (by simpa using hzero)
    filter_upwards [h1, h2] with h hh1 hh2
    exact le_antisymm (hk h hh1) (not_lt.mp hh2)
  rw [integral_congr_ae hae, integral_add (integrable_const _) (hid.const_mul _),
    integral_const, integral_const_mul, hL, hH, smul_eq_mul, mul_comm]

/-- Acemoglu, Exercise 21.6(2), MS p. 917: if the two-point allocation is optimal (with
`0 < H < h̄L`) then the first-order conditions (21.31) hold with `λ_L = A_0` and
`λ_H = (A_{h̄} − A_0)/h̄`. -/
theorem exercise_21_6_2 {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 < H)
    (hHL : H < L * hbar) (hopt : dualEconomyOptimal A hbar L H (dualEconomyTwoPoint hbar L H)) :
    dualEconomyKKT A hbar (A 0) ((A hbar - A 0) / hbar) := by
  intro h hm
  have := (section_21_3_3_twoPoint_optimal_iff hh hH hHL).mp hopt h hm
  calc A h ≤ A 0 + h / hbar * (A hbar - A 0) := this
    _ = A 0 + (A hbar - A 0) / hbar * h := by ring

/-- Acemoglu, Exercise 21.6(4), MS p. 917: with `A_h = 1 + h(2 − h)` on `[0,1]`, `L = 1`,
`H = 1/2`, technology `h̄ = 1` is strictly the most productive, the allocation putting everyone at
`h = 1/2` is optimal, and every optimal allocation employs nobody at `h̄`. -/
theorem exercise_21_6_4 :
    (∀ h ∈ Ico (0 : ℝ) 1, 1 + h * (2 - h) < 1 + 1 * (2 - 1)) ∧
      dualEconomyOptimal (fun h => 1 + h * (2 - h)) 1 1 (1 / 2) (dualEconomyAtom 1 (1 / 2)) ∧
      ∀ μ, dualEconomyOptimal (fun h => 1 + h * (2 - h)) 1 1 (1 / 2) μ → μ {1} = 0 := by
  have hk : dualEconomyKKT (fun h => 1 + h * (2 - h)) 1 (5 / 4) 1 := by
    intro h _; nlinarith [sq_nonneg (h - 1 / 2)]
  have hpair := dualEconomy_pair (A := fun h => 1 + h * (2 - h)) (hbar := 1)
    (w1 := 1) (x1 := 1 / 2) (w2 := 0) (x2 := 1) zero_le_one le_rfl ⟨by norm_num, by norm_num⟩
    ⟨zero_le_one, le_rfl⟩
  have hzero : dualEconomyAtom 0 1 = 0 := by simp [dualEconomyAtom]
  simp only [hzero, add_zero] at hpair
  obtain ⟨hf, hi, hv⟩ := hpair
  rw [show (1 : ℝ) * (1 / 2) + 0 * 1 = 1 / 2 by norm_num] at hf
  have hv' : ∫ h, (1 + h * (2 - h)) ∂(dualEconomyAtom 1 (1 / 2)) = 5 / 4 * 1 + 1 * (1 / 2) := by
    rw [hv]; norm_num
  refine ⟨fun h hm => by nlinarith [hm.1, hm.2], equation_21_31_sufficient hk hf hi hv',
    fun μ hopt => ?_⟩
  have := equation_21_31_support_of_optimal hk hopt hf hi hv'
  refine measure_mono_null (fun h hh => ?_) this
  simp only [mem_singleton_iff] at hh
  subst hh
  simp only [mem_ofPred_eq]; norm_num

/-- Acemoglu, Exercise 21.6(5), MS p. 917: more than two technologies can be used only with ties
(`equation_21_31_support`); e.g. with the linear `A_h = 1 + h` on `[0,1]`, `L = 1`, `H = 1/2`, the
allocation spreading workers equally over `h ∈ {0, 1/2, 1}` is optimal. -/
theorem exercise_21_6_5 :
    dualEconomyOptimal (fun h => 1 + h) 1 1 (1 / 2)
      (dualEconomyAtom (1 / 3) 0 + dualEconomyAtom (1 / 3) (1 / 2) +
        dualEconomyAtom (1 / 3) 1) := by
  have hk : dualEconomyKKT (fun h => 1 + h) 1 1 1 := fun h _ => by linarith
  obtain ⟨⟨hfin, hc, hL, hid, hH⟩, hi, hv⟩ := dualEconomy_pair (A := fun h => 1 + h) (hbar := 1)
    (w1 := 1 / 3) (x1 := 0) (w2 := 1 / 3) (x2 := 1 / 2) (by norm_num) (by norm_num)
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  set μ2 := dualEconomyAtom (1 / 3) 0 + dualEconomyAtom (1 / 3) (1 / 2)
  have hint3 : ∀ f : ℝ → ℝ, Integrable f (μ2 + dualEconomyAtom (1 / 3) 1) := by
    intro f
    exact ((dualEconomyAtom_integrable _ _ f).add_measure
      (dualEconomyAtom_integrable _ _ f)).add_measure (dualEconomyAtom_integrable _ _ f)
  have hval3 : ∀ f : ℝ → ℝ, ∫ h, f h ∂(μ2 + dualEconomyAtom (1 / 3) 1) =
      1 / 3 * f 0 + 1 / 3 * f (1 / 2) + 1 / 3 * f 1 := by
    intro f
    rw [integral_add_measure ((dualEconomyAtom_integrable _ _ f).add_measure
      (dualEconomyAtom_integrable _ _ f)) (dualEconomyAtom_integrable _ _ f),
      integral_add_measure (dualEconomyAtom_integrable _ _ f) (dualEconomyAtom_integrable _ _ f),
      dualEconomyAtom_integral (by norm_num), dualEconomyAtom_integral (by norm_num),
      dualEconomyAtom_integral (by norm_num)]
  have := dualEconomyAtom_isFinite (1 / 3) 1
  have hf : dualEconomyFeasible 1 1 (1 / 2) (μ2 + dualEconomyAtom (1 / 3) 1) := by
    refine ⟨inferInstance, ?_, ?_, hint3 _, ?_⟩
    · rw [Measure.add_apply, hc, dualEconomyAtom_compl ⟨zero_le_one, le_rfl⟩, add_zero]
    · have := hval3 (fun _ => 1)
      rw [integral_const, smul_eq_mul, mul_one] at this
      rw [this]; norm_num
    · rw [hval3]; norm_num
  refine equation_21_31_sufficient hk hf (hint3 _) ?_
  rw [hval3]; norm_num

end InappropriateTechnology

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The big push (Acemoglu, §21.5, MS pp. 886–894; Exercise 21.8)

Murphy–Shleifer–Vishny two-period economy: CES final good, designated producers with a
competitive fringe, an investment `F` raising date-2 labour productivity to `α > 1`.

* (21.44) `R̂ = β⁻¹` from the Euler equation (21.45) with flat consumption: `equation_21_44`.
* (21.46) iso-elastic demand from the final-good first-order condition: `equation_21_46`.
* Unconstrained monopoly price `ε/(ε−1) · w/α`: `bigPush_markup_hasDerivAt`,
  `bigPush_markup_strictMonoOn`, `bigPush_markup_strictAntiOn`, `section_21_5_monopoly_price`.
* (21.47) ⇒ limit price `p* = w(2)`: `equation_21_47_limit_price`,
  `equation_21_47_limit_price_unique`; profit per unit and (21.48): `equation_21_48`.
* `w(2) = 1`: `section_21_5_wage_one` (income accounting holds at `w = 1`),
  `section_21_5_wage_one_of_demand` (demand plus market clearing force `w = 1`);
  the accounting identity alone has a second root: `section_21_5_income_accounting_second_root`.
* (21.49) `R̃ = β⁻¹(αL/(L−F))^θ`: `equation_21_49`; `R̃ > R̂` needs `θ > 0`:
  `equation_21_49_gt`, `equation_21_49_theta_zero`.
* Profits `π^N(2)`, `π^I(2)` and gains `Δπ^N`, `Δπ^I`: `section_21_5_profit_N`,
  `section_21_5_profit_I`, `section_21_5_delta_pi_N`, `section_21_5_delta_pi_I`.
* (21.50) ⇔ (21.51): `equation_21_51`; linear utility case: `section_21_5_theta_zero`;
  instances: `equation_21_51_instance_linear`, `equation_21_51_instance`.
* Exercise 21.8 (Pareto dominance of the investment equilibrium): `exercise_21_8`,
  via the CRRA tangent inequality `bigPush_utility_tangent` (reusing
  `Acemoglu.NeoclassicalGrowth.detrend_crra_tangent`); instance `exercise_21_8_instance`.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section BigPush

/-- Acemoglu, (21.44)–(21.45), MS p. 889: with `C(1) = C(2) = L` the Euler equation
`C(1)^{−θ} = Rβ C(2)^{−θ}` holds iff `R = R̂ = β⁻¹`. -/
theorem equation_21_44 {θ β L R : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    L ^ (-θ) = R * β * L ^ (-θ) ↔ R = β⁻¹ := by
  have hp : 0 < L ^ (-θ) := Real.rpow_pos_of_pos hL _
  constructor
  · intro h
    have h1 : R * β = 1 := by
      have := h.symm
      rw [mul_comm (R * β)] at this
      have h2 := mul_left_cancel₀ hp.ne' (this.trans (mul_one _).symm)
      exact h2
    field_simp
    linarith
  · rintro rfl
    field_simp

/-- Acemoglu, (21.46), MS p. 889: the final-good first-order condition
`y^{−1/ε} Y^{1/ε} = p` is equivalent to the iso-elastic demand `y = p^{−ε} Y`. -/
theorem equation_21_46 {ε y Y p : ℝ} (hε : 0 < ε) (hy : 0 < y) (hY : 0 < Y) (hp : 0 < p) :
    y ^ (-(1 / ε)) * Y ^ (1 / ε) = p ↔ y = p ^ (-ε) * Y := by
  have hε' : ε ≠ 0 := hε.ne'
  have key : y ^ (-(1 / ε)) * Y ^ (1 / ε) = (Y / y) ^ ε⁻¹ := by
    rw [Real.div_rpow hY.le hy.le, Real.rpow_neg hy.le, one_div]
    ring
  rw [key]
  constructor
  · intro h
    have h2 : Y / y = p ^ ε := by
      rw [← h, Real.rpow_inv_rpow (div_pos hY hy).le hε']
    rw [Real.rpow_neg hp.le, ← h2]
    field_simp
  · intro h
    have h2 : Y / y = p ^ ε := by
      rw [h, Real.rpow_neg hp.le]
      have : 0 < p ^ ε := Real.rpow_pos_of_pos hp ε
      field_simp
    rw [h2, Real.rpow_rpow_inv hp.le hε']

/-- Derivative of the markup profit `q ↦ (q − c) q^{−ε}` (demand `q^{−ε}` per unit of `Y`). -/
theorem bigPush_markup_hasDerivAt {c ε p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q : ℝ => (q - c) * q ^ (-ε))
      (p ^ (-ε) * (ε * c - (ε - 1) * p) / p) p := by
  have h1 : HasDerivAt (fun q : ℝ => (q - c) * q ^ (-ε))
      (1 * p ^ (-ε) + (p - c) * (-ε * p ^ (-ε - 1))) p :=
    ((hasDerivAt_id p).sub_const c).mul (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))
  convert h1 using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp
  ring

/-- The markup profit is strictly increasing up to the monopoly price `εc/(ε − 1)`. -/
theorem bigPush_markup_strictMonoOn {c ε : ℝ} (hε : 1 < ε) :
    StrictMonoOn (fun q : ℝ => (q - c) * q ^ (-ε)) (Ioc 0 (ε * c / (ε - 1))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (bigPush_markup_hasDerivAt (c := c) (ε := ε) hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(bigPush_markup_hasDerivAt hx.1).deriv]
    have h1 : 0 < ε - 1 := by linarith
    have hx2 : x * (ε - 1) < ε * c := (lt_div_iff₀ h1).mp hx.2
    have := Real.rpow_pos_of_pos hx.1 (-ε)
    apply div_pos _ hx.1
    apply mul_pos this
    nlinarith

/-- The markup profit is strictly decreasing above the monopoly price `εc/(ε − 1)`. -/
theorem bigPush_markup_strictAntiOn {c ε : ℝ} (hc : 0 < c) (hε : 1 < ε) :
    StrictAntiOn (fun q : ℝ => (q - c) * q ^ (-ε)) (Ici (ε * c / (ε - 1))) := by
  have h1 : 0 < ε - 1 := by linarith
  have hpm : 0 < ε * c / (ε - 1) := div_pos (mul_pos (by linarith) hc) h1
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    exact (bigPush_markup_hasDerivAt (c := c) (ε := ε)
      (hpm.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hpm.trans hx
    rw [(bigPush_markup_hasDerivAt hx0).deriv]
    have hx2 : ε * c < x * (ε - 1) := (div_lt_iff₀ h1).mp hx
    have := Real.rpow_pos_of_pos hx0 (-ε)
    apply div_neg_of_neg_of_pos _ hx0
    apply mul_neg_of_pos_of_neg this
    nlinarith

/-- Acemoglu, §21.5, MS p. 890: with demand `p^{−ε}Y` and marginal cost `w/α`, profit
`(p − w/α) p^{−ε} Y` is maximised at the monopoly price `p = ε/(ε−1) · w/α`. -/
theorem section_21_5_monopoly_price {ε w α Y p : ℝ} (hε : 1 < ε) (hw : 0 < w) (hα : 0 < α)
    (hY : 0 < Y) (hp : 0 < p) :
    (p - w / α) * p ^ (-ε) * Y ≤
      (ε / (ε - 1) * (w / α) - w / α) * (ε / (ε - 1) * (w / α)) ^ (-ε) * Y := by
  have hc : 0 < w / α := div_pos hw hα
  have h1 : 0 < ε - 1 := by linarith
  have heq : ε / (ε - 1) * (w / α) = ε * (w / α) / (ε - 1) := by ring
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ hY.le
  have hpm : 0 < ε * (w / α) / (ε - 1) := div_pos (mul_pos (by linarith) hc) h1
  rcases le_total p (ε * (w / α) / (ε - 1)) with h | h
  · exact (bigPush_markup_strictMonoOn (c := w / α) hε).monotoneOn ⟨hp, h⟩
      ⟨hpm, le_rfl⟩ h
  · exact (bigPush_markup_strictAntiOn hc hε).antitoneOn (mem_Ici.mpr le_rfl) h h

/-- Acemoglu, (21.47) and the limit price, MS p. 890: if `ε/((ε−1)α) > 1` the monopoly price
exceeds the fringe's cost `w`; with the fringe taking the market at any price above `w`
(profit `0` there), the designated producer's profit is maximised at the limit price `p* = w`,
where it is strictly positive. -/
theorem equation_21_47_limit_price {ε w α Y : ℝ} (hε : 1 < ε) (hw : 0 < w) (hα : 1 < α)
    (hY : 0 < Y) (h47 : 1 < ε / (ε - 1) * (1 / α)) (p : ℝ) :
    (if 0 < p ∧ p ≤ w then (p - w / α) * p ^ (-ε) * Y else 0) ≤
      (w - w / α) * w ^ (-ε) * Y ∧ 0 < (w - w / α) * w ^ (-ε) * Y := by
  have h1 : 0 < ε - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hpm : w ≤ ε * (w / α) / (ε - 1) := by
    have : ε * (w / α) / (ε - 1) = w * (ε / (ε - 1) * (1 / α)) := by field_simp
    rw [this]; nlinarith
  have hlt : w / α < w := by rw [div_lt_iff₀ hα0]; nlinarith
  have hpos : 0 < (w - w / α) * w ^ (-ε) * Y :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hw _)) hY
  refine ⟨?_, hpos⟩
  split_ifs with hp
  · apply mul_le_mul_of_nonneg_right _ hY.le
    exact (bigPush_markup_strictMonoOn (c := w / α) hε).monotoneOn
      ⟨hp.1, hp.2.trans hpm⟩ ⟨hw, hpm⟩ hp.2
  · exact hpos.le

/-- Acemoglu, limit price, MS pp. 890–891: under (21.47) any price strictly below `w` earns
strictly less than the limit price `w` (for `Y > 0`). -/
theorem equation_21_47_limit_price_unique {ε w α Y p : ℝ} (hε : 1 < ε) (hw : 0 < w)
    (hα : 0 < α) (hY : 0 < Y) (h47 : 1 < ε / (ε - 1) * (1 / α)) (hp : 0 < p) (hpw : p < w) :
    (p - w / α) * p ^ (-ε) * Y < (w - w / α) * w ^ (-ε) * Y := by
  have h1 : 0 < ε - 1 := by linarith
  have hpm : w ≤ ε * (w / α) / (ε - 1) := by
    have : ε * (w / α) / (ε - 1) = w * (ε / (ε - 1) * (1 / α)) := by field_simp
    rw [this]; nlinarith
  apply mul_lt_mul_of_pos_right _ hY
  exact (bigPush_markup_strictMonoOn (c := w / α) hε) ⟨hp, hpw.le.trans hpm⟩ ⟨hw, hpm⟩ hpw

/-- Acemoglu, per-unit profit and (21.48), MS p. 891: at the limit price `p = w` the margin is
`w − w/α = ((α−1)/α) w` and profit is `((α−1)/α) w^{1−ε} Y`. -/
theorem equation_21_48 {ε w α Y : ℝ} (hw : 0 < w) (hα : 0 < α) :
    w - w / α = (α - 1) / α * w ∧
      (w - w / α) * (w ^ (-ε) * Y) = (α - 1) / α * w ^ (1 - ε) * Y := by
  refine ⟨by field_simp, ?_⟩
  have : w ^ (1 - ε) = w * w ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_one]
  rw [this]
  field_simp

/-- Acemoglu, §21.5, MS p. 891: the income-accounting identity
`((α−1)/α) w^{1−ε} αL + wL = αL` holds at `w(2) = 1`. -/
theorem section_21_5_wage_one {ε α L : ℝ} (hα : 0 < α) :
    (α - 1) / α * (1 : ℝ) ^ (1 - ε) * (α * L) + 1 * L = α * L := by
  rw [Real.one_rpow]
  field_simp
  ring

/-- Acemoglu, §21.5, MS p. 891: demand (21.46) at the common price `w` together with
`y = Y = αL` forces `w(2) = 1`. -/
theorem section_21_5_wage_one_of_demand {ε w α L : ℝ} (hε : 0 < ε) (hw : 0 < w) (hα : 0 < α)
    (hL : 0 < L) (hd : α * L = w ^ (-ε) * (α * L)) : w = 1 := by
  have hpos : 0 < α * L := mul_pos hα hL
  have h1 : w ^ (-ε) = 1 := by
    have := hd.symm
    nlinarith [this]
  rw [Real.rpow_neg hw.le, inv_eq_one] at h1
  have h2 : w ^ ε = (1 : ℝ) ^ ε := by rw [h1, Real.one_rpow]
  exact (Real.rpow_left_inj hw.le zero_le_one hε.ne').mp h2

/-- Acemoglu, §21.5, MS p. 891 (remark): the income-accounting identity alone does not pin down
the wage: with `α = 3/2`, `ε = 2`, `L = 1` it also holds at `w = 1/2`. The wage `w(2) = 1` comes
from demand and market clearing (`section_21_5_wage_one_of_demand`). -/
theorem section_21_5_income_accounting_second_root :
    ((3 / 2 : ℝ) - 1) / (3 / 2) * (1 / 2 : ℝ) ^ (1 - (2 : ℝ)) * (3 / 2 * 1) + 1 / 2 * 1 =
      3 / 2 * 1 ∧ 1 < (2 : ℝ) / (2 - 1) * (1 / (3 / 2)) := by
  refine ⟨?_, by norm_num⟩
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-- Acemoglu, (21.49), MS p. 891: with `C(1) = L − F`, `C(2) = αL`, the Euler equation holds iff
`R = R̃ = β⁻¹ (αL/(L − F))^θ`. -/
theorem equation_21_49 {θ β α L F R : ℝ} (hβ : 0 < β) (hα : 0 < α) (hL : 0 < L)
    (hF : F < L) :
    (L - F) ^ (-θ) = R * β * (α * L) ^ (-θ) ↔ R = β⁻¹ * (α * L / (L - F)) ^ θ := by
  have hLF : 0 < L - F := by linarith
  have hαL : 0 < α * L := mul_pos hα hL
  have e1 : (α * L / (L - F)) ^ θ = (α * L) ^ θ * (L - F) ^ (-θ) := by
    rw [Real.div_rpow hαL.le hLF.le, Real.rpow_neg hLF.le]; ring
  have e2 : (α * L) ^ (-θ) * (α * L) ^ θ = 1 := by
    rw [← Real.rpow_add hαL]; simp
  have hp : 0 < (α * L) ^ θ := Real.rpow_pos_of_pos hαL θ
  rw [e1]
  constructor
  · intro h
    rw [h]
    calc R = R * (β⁻¹ * β) * ((α * L) ^ (-θ) * (α * L) ^ θ) := by
          rw [e2, inv_mul_cancel₀ hβ.ne']; ring
      _ = _ := by ring
  · rintro rfl
    calc (L - F) ^ (-θ) = (L - F) ^ (-θ) * (β⁻¹ * β) * ((α * L) ^ (-θ) * (α * L) ^ θ) := by
          rw [e2, inv_mul_cancel₀ hβ.ne']; ring
      _ = _ := by ring

/-- Acemoglu, (21.49), MS p. 891: `R̃ > R̂` when `θ > 0` (as `αL > L − F`). -/
theorem equation_21_49_gt {θ β α L F : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hα : 1 < α) (hL : 0 < L)
    (hF0 : 0 < F) (hF : F < L) : β⁻¹ < β⁻¹ * (α * L / (L - F)) ^ θ := by
  have hLF : 0 < L - F := by linarith
  have h1 : 1 < α * L / (L - F) := by rw [one_lt_div hLF]; nlinarith
  have := Real.one_lt_rpow h1 hθ
  have hb := inv_pos.mpr hβ
  nlinarith

/-- Acemoglu, (21.49), MS p. 891 (remark): `R̃ > R̂` needs `θ > 0`: with linear utility
(`θ = 0`, used by the text on p. 892) `R̃ = R̂`. -/
theorem equation_21_49_theta_zero {β α L F : ℝ} :
    β⁻¹ * (α * L / (L - F)) ^ (0 : ℝ) = β⁻¹ := by
  rw [Real.rpow_zero, mul_one]

/-- Acemoglu, `π^N(2)`, MS p. 892: by (21.48) with `w(2) = 1` and `Y(2) = L`,
`π^N(2) = ((α−1)/α) L`. -/
theorem section_21_5_profit_N {ε α L : ℝ} :
    (α - 1) / α * (1 : ℝ) ^ (1 - ε) * L = (α - 1) / α * L := by
  rw [Real.one_rpow, mul_one]

/-- Acemoglu, `π^I(2)`, MS p. 892: by (21.48) with `w(2) = 1` and `Y(2) = αL`,
`π^I(2) = (α − 1) L`. -/
theorem section_21_5_profit_I {ε α L : ℝ} (hα : 0 < α) :
    (α - 1) / α * (1 : ℝ) ^ (1 - ε) * (α * L) = (α - 1) * L := by
  rw [Real.one_rpow]; field_simp

/-- Acemoglu, `Δπ^N`, MS p. 892: discounting `π^N(2)` at `R̂ = β⁻¹`. -/
theorem section_21_5_delta_pi_N {β α L F : ℝ} :
    -F + 1 / β⁻¹ * ((α - 1) / α * L) = -F + β * ((α - 1) / α) * L := by
  rw [one_div, inv_inv]; ring

/-- Acemoglu, `Δπ^I`, MS p. 892: discounting `π^I(2)` at `R̃ = β⁻¹(αL/(L−F))^θ`. -/
theorem section_21_5_delta_pi_I {θ β α L F : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hF : F < L) :
    -F + 1 / (β⁻¹ * (α * L / (L - F)) ^ θ) * ((α - 1) * L) =
      -F + β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L := by
  have hLF : 0 < L - F := by linarith
  have hx : 0 < α * L / (L - F) := div_pos (mul_pos hα hL) hLF
  rw [Real.rpow_neg hx.le]
  have := Real.rpow_pos_of_pos hx θ
  field_simp

/-- Acemoglu, (21.50)–(21.51), MS p. 892: both symmetric equilibria exist
(`Δπ^N < 0 < Δπ^I`) iff `β(αL/(L−F))^{−θ}(α−1)L > F > β((α−1)/α)L`. -/
theorem equation_21_51 {θ β α L F : ℝ} :
    (-F + β * ((α - 1) / α) * L < 0 ∧ 0 < -F + β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L) ↔
      (F < β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L ∧ β * ((α - 1) / α) * L < F) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Acemoglu, §21.5, MS p. 892: with linear utility (`θ = 0`) `Δπ^I > Δπ^N` (for `α > 1`). -/
theorem section_21_5_theta_zero {β α L F : ℝ} (hβ : 0 < β) (hα : 1 < α) (hL : 0 < L) :
    -F + β * ((α - 1) / α) * L < -F + β * (α * L / (L - F)) ^ (-(0 : ℝ)) * (α - 1) * L := by
  rw [neg_zero, Real.rpow_zero, mul_one]
  have h1 : (α - 1) / α < α - 1 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have := mul_lt_mul_of_pos_left h1 hβ
  nlinarith

/-- Non-vacuity of (21.51) with linear utility: `θ = 0`, `β = 1`, `α = 2`, `L = 1`, `F = 3/4`. -/
theorem equation_21_51_instance_linear :
    (3 / 4 : ℝ) < 1 * (2 * 1 / (1 - 3 / 4)) ^ (-(0 : ℝ)) * (2 - 1) * 1 ∧
      1 * ((2 - 1) / 2) * 1 < (3 / 4 : ℝ) := by
  rw [neg_zero, Real.rpow_zero]; norm_num

/-- Non-vacuity of (21.51) with curvature: `θ = 1/2`, `β = 1/2`, `α = 4`, `L = 1`, `F = 2/5`. -/
theorem equation_21_51_instance :
    (2 / 5 : ℝ) < 1 / 2 * (4 * 1 / (1 - 2 / 5)) ^ (-(1 / 2 : ℝ)) * (4 - 1) * 1 ∧
      1 / 2 * ((4 - 1) / 4) * 1 < (2 / 5 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  have hx : (4 * 1 / (1 - 2 / 5) : ℝ) = 20 / 3 := by norm_num
  rw [hx, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (20 / 3) < 15 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt (20 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have : (4 / 15 : ℝ) < (Real.sqrt (20 / 3))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs0]; linarith
  linarith

/-- CRRA (log for `θ = 1`) period utility `(c^{1−θ} − 1)/(1 − θ)` of §21.5, MS p. 887. -/
noncomputable def bigPush_utility (θ c : ℝ) : ℝ :=
  if θ = 1 then Real.log c else (c ^ (1 - θ) - 1) / (1 - θ)

/-- Two-period utility `u(C(1)) + β u(C(2))` of §21.5, MS p. 887. -/
noncomputable def bigPush_welfare (θ β C1 C2 : ℝ) : ℝ :=
  bigPush_utility θ C1 + β * bigPush_utility θ C2

/-- Tangent-line inequality `u(c) ≤ u(x) + x^{−θ}(c − x)` for the utility of §21.5 (concavity);
the `θ ≠ 1` case is `Acemoglu.NeoclassicalGrowth.detrend_crra_tangent`. -/
theorem bigPush_utility_tangent {θ c x : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hx : 0 < x) :
    bigPush_utility θ c ≤ bigPush_utility θ x + x ^ (-θ) * (c - x) := by
  unfold bigPush_utility
  by_cases h1 : θ = 1
  · subst h1
    simp only [↓reduceIte, Real.rpow_neg_one]
    have := Real.log_le_sub_one_of_pos (div_pos hc hx)
    rw [Real.log_div hc.ne' hx.ne'] at this
    have e : c / x - 1 = x⁻¹ * (c - x) := by field_simp
    linarith
  · simp only [h1, ↓reduceIte]
    have := Acemoglu.NeoclassicalGrowth.detrend_crra_tangent hθ h1 hc hx
    rw [sub_div, sub_div]
    linarith

/-- Acemoglu, Exercise 21.8 (claim on MS p. 893): when (21.51) holds (its left inequality is all
that is used), the investment allocation `(L − F, αL)` gives the representative household
strictly higher utility than the no-investment allocation `(L, L)`. -/
theorem exercise_21_8 {θ β α L F : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hα : 1 < α) (hF0 : 0 < F)
    (hF : F < L) (h51 : F < β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L) :
    bigPush_welfare θ β L L < bigPush_welfare θ β (L - F) (α * L) := by
  have hL : 0 < L := by linarith
  have hLF : 0 < L - F := by linarith
  have hαL : 0 < α * L := by nlinarith
  have t1 := bigPush_utility_tangent hθ hL hLF
  have t2 := bigPush_utility_tangent hθ hL hαL
  have e1 : (α * L / (L - F)) ^ (-θ) = (α * L) ^ (-θ) * (L - F) ^ θ := by
    rw [Real.div_rpow hαL.le hLF.le, Real.rpow_neg hLF.le, div_inv_eq_mul]
  have e2 : (L - F) ^ θ * (L - F) ^ (-θ) = 1 := by
    rw [← Real.rpow_add hLF]; simp
  have hq : 0 < (L - F) ^ (-θ) := Real.rpow_pos_of_pos hLF _
  set a := (α * L) ^ (-θ)
  set b := (L - F) ^ (-θ)
  have key : F * b < β * a * (α - 1) * L := by
    rw [e1] at h51
    have := mul_lt_mul_of_pos_right h51 hq
    calc F * b < β * (a * (L - F) ^ θ) * (α - 1) * L * b := this
      _ = β * a * (α - 1) * L * ((L - F) ^ θ * b) := by ring
      _ = β * a * (α - 1) * L := by rw [e2, mul_one]
  have t2' : bigPush_utility θ L + a * ((α - 1) * L) ≤ bigPush_utility θ (α * L) := by
    have : a * (L - α * L) = -(a * ((α - 1) * L)) := by ring
    linarith
  have t2'' := mul_le_mul_of_nonneg_left t2' hβ.le
  unfold bigPush_welfare
  have : b * (L - (L - F)) = F * b := by ring
  nlinarith

/-- Non-vacuity of Exercise 21.8: its hypotheses hold at `θ = 1/2`, `β = 1/2`, `α = 4`,
`L = 1`, `F = 2/5`, so the investment equilibrium is strictly preferred there. -/
theorem exercise_21_8_instance :
    bigPush_welfare (1 / 2) (1 / 2) 1 1 < bigPush_welfare (1 / 2) (1 / 2) (1 - 2 / 5) (4 * 1) :=
  exercise_21_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    equation_21_51_instance.1

end BigPush

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Distance to the frontier (Acemoglu, §21.4, MS pp. 876–886; Exercise 21.7)

Acemoglu–Aghion–Zilibotti reduced form: limit pricing against a fringe with cost `χ`, the
linear catch-up map (21.38), the two regimes (21.39) and the four equilibrium configurations.

* Monopoly power `δ = (χ−1)χ^{−1/(1−α)}α^{1/(1−α)}` and profits (21.34):
  `equation_21_34`; limit pricing is optimal for `χ ≤ 1/α`: `section_21_4_limit_price`;
  `δ` strictly increasing on `(0, 1/α]`: `section_21_4_delta_strictMonoOn`.
* (21.38) from (21.35)–(21.37): `equation_21_38`; closed form `equation_21_38_closed`;
  convergence to `η/(1+g−γ)` for `γ < 1+g`: `equation_21_38_tendsto`; divergence for
  `γ > 1+g`: `equation_21_38_diverges`; the limit is `1` iff `γ = γ̄`: `equation_21_38_limit_one`.
  Printed "γ > 1+g ⇒ a(t) → 1" refuted: `equation_21_38_printed_false`.
* (21.41) threshold `â`: `equation_21_41`; `â ∈ (0,1)` needs `η̄ − η < γ̄ − γ`:
  `equation_21_41_mem`, `equation_21_41_printed_false`.
* `a_trap = η̄/(1+g−γ)`: `section_21_4_atrap_fixed`, `section_21_4_atrap_lt_one`,
  `section_21_4_ahat_lt_atrap`.
* Threshold policies `R(t) = 1 ⇔ a(t−1) < a_r` (`frontierThresholdIter`):
  convergence to the frontier when `a_r < a_trap` (`section_21_4_threshold_tendsto_one`);
  non-convergence trap when `a_trap ≤ a_r` (`section_21_4_threshold_trap`).
* The four configurations: growth-maximising `section_21_4_growth_maximizing` (upper envelope,
  growth above `g`, convergence to `1`), underinvestment `section_21_4_underinvestment`,
  sclerotic `section_21_4_sclerotic`, trap `section_21_4_nonconvergence_trap`.
* Exercise 21.7 (vertical integration vs outsourcing): `exercise_21_7_1`,
  `exercise_21_7_1_always_integrate`, `exercise_21_7_2`.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section DistanceToFrontier

/-- Acemoglu, §21.4, MS p. 877: the monopoly-power index `δ = (χ−1)χ^{−1/(1−α)}α^{1/(1−α)}`. -/
noncomputable def frontierDelta (α χ : ℝ) : ℝ :=
  (χ - 1) * χ ^ (-(1 / (1 - α))) * α ^ (1 / (1 - α))

/-- Acemoglu, (21.34), MS p. 877: with final-good demand `x = (α/p)^{1/(1−α)} A` (the first-order
condition `α A^{1−α} x^{α−1} = p` of (21.32)) and the limit price `p = χ` with unit cost, the
monopolist's profit is `(χ − 1) x = δ A`. -/
theorem equation_21_34 {α χ A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hχ : 0 < χ) (hA : 0 < A) :
    α * A ^ (1 - α) * ((α / χ) ^ (1 / (1 - α)) * A) ^ (α - 1) = χ ∧
      (χ - 1) * ((α / χ) ^ (1 / (1 - α)) * A) = frontierDelta α χ * A := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hq : 0 < α / χ := div_pos hα0 hχ
  constructor
  · rw [Real.mul_rpow (Real.rpow_pos_of_pos hq _).le hA.le, ← Real.rpow_mul hq.le]
    have e : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [e, Real.rpow_neg_one]
    have e2 : A ^ (1 - α) * A ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hA]; simp
    calc α * A ^ (1 - α) * ((α / χ)⁻¹ * A ^ (α - 1))
        = α * (α / χ)⁻¹ * (A ^ (1 - α) * A ^ (α - 1)) := by ring
      _ = χ := by rw [e2]; field_simp
  · unfold frontierDelta
    rw [Real.div_rpow hα0.le hχ.le, Real.rpow_neg hχ.le]
    ring

/-- Acemoglu, limit pricing (21.33), MS p. 877: facing demand `(α/p)^{1/(1−α)} A` and the fringe
at `χ ≤ 1/α`, every price `p ∈ (0, χ]` earns at most the limit-price profit. -/
theorem section_21_4_limit_price {α χ A p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hχ : χ ≤ 1 / α)
    (hA : 0 < A) (hp : 0 < p) (hpχ : p ≤ χ) :
    (p - 1) * ((α / p) ^ (1 / (1 - α)) * A) ≤ (χ - 1) * ((α / χ) ^ (1 / (1 - α)) * A) := by
  have hχ0 : 0 < χ := hp.trans_le hpχ
  rw [(equation_21_34 hα0 hα1 hχ0 hA).2, (equation_21_34 hα0 hα1 hp hA).2]
  apply mul_le_mul_of_nonneg_right _ hA.le
  unfold frontierDelta
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hα0 _).le
  have hε : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hpm : 1 / (1 - α) * 1 / (1 / (1 - α) - 1) = 1 / α := by
    have : (1 - α) ≠ 0 := by linarith
    have hα0' : α ≠ 0 := hα0.ne'
    field_simp; ring_nf; exact mul_inv_cancel₀ hα0'
  have hmono := (bigPush_markup_strictMonoOn (c := 1) hε).monotoneOn
  rw [hpm] at hmono
  exact hmono ⟨hp, hpχ.trans hχ⟩ ⟨hχ0, hχ⟩ hpχ

/-- Acemoglu, §21.4, MS p. 877: `δ` is strictly increasing in `χ` on `(0, 1/α]`. -/
theorem section_21_4_delta_strictMonoOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (frontierDelta α) (Ioc 0 (1 / α)) := by
  have hε : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hpm : 1 / (1 - α) * 1 / (1 / (1 - α) - 1) = 1 / α := by
    have : (1 - α) ≠ 0 := by linarith
    have hα0' : α ≠ 0 := hα0.ne'
    field_simp; ring_nf; exact mul_inv_cancel₀ hα0'
  have hmono := bigPush_markup_strictMonoOn (c := 1) hε
  rw [hpm] at hmono
  intro x hx y hy hxy
  unfold frontierDelta
  exact mul_lt_mul_of_pos_right (hmono hx hy hxy) (Real.rpow_pos_of_pos hα0 _)

/-- Acemoglu, (21.38), MS p. 878: integrating (21.37) over `ν ∈ [0,1]` with mean-zero shocks and
dividing by `Ā(t) = (1+g)Ā(t−1)` (21.35) gives `a(t) = (η + γ a(t−1))/(1+g)`. -/
theorem equation_21_38 {η γ g Abar A : ℝ} {e : ℝ → ℝ}
    (he : IntervalIntegrable e MeasureTheory.volume 0 1) (he0 : ∫ ν in (0 : ℝ)..1, e ν = 0)
    (hAbar : Abar ≠ 0) (hg : 1 + g ≠ 0) :
    (∫ ν in (0 : ℝ)..1, (η * Abar + γ * A + e ν)) / ((1 + g) * Abar) =
      (η + γ * (A / Abar)) / (1 + g) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const he, he0,
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul, add_zero]
  field_simp

/-- The linear distance-to-frontier map `a ↦ (η + γa)/(1+g)` of (21.38)/(21.39). -/
noncomputable def frontierLine (η γ g a : ℝ) : ℝ := (η + γ * a) / (1 + g)

/-- Iterates of (21.38) from `a(0) = a0`. -/
noncomputable def frontierIter (η γ g a0 : ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 => frontierLine η γ g (frontierIter η γ g a0 t)

theorem frontierLine_sub_fixed {η γ g a : ℝ} (hg : 1 + g ≠ 0) (hgγ : 1 + g - γ ≠ 0) :
    frontierLine η γ g a - η / (1 + g - γ) = γ / (1 + g) * (a - η / (1 + g - γ)) := by
  unfold frontierLine
  field_simp
  ring

/-- Acemoglu, (21.38), MS p. 878: `a(t) − a* = (γ/(1+g))^t (a(0) − a*)`, `a* = η/(1+g−γ)`. -/
theorem equation_21_38_closed {η γ g a0 : ℝ} (hg : 1 + g ≠ 0) (hgγ : 1 + g - γ ≠ 0) (t : ℕ) :
    frontierIter η γ g a0 t = η / (1 + g - γ) + (γ / (1 + g)) ^ t * (a0 - η / (1 + g - γ)) := by
  induction t with
  | zero => simp [frontierIter]
  | succ t ih =>
    have := frontierLine_sub_fixed (η := η) (a := frontierIter η γ g a0 t) hg hgγ
    simp only [frontierIter]
    rw [ih, pow_succ]
    rw [ih] at this
    linear_combination this

/-- Acemoglu, (21.38), MS p. 879 (corrected): for `0 ≤ γ < 1 + g`, `a(t) → η/(1+g−γ)`. -/
theorem equation_21_38_tendsto {η γ g a0 : ℝ} (hγ : 0 ≤ γ) (hγg : γ < 1 + g) :
    Tendsto (frontierIter η γ g a0) atTop (𝓝 (η / (1 + g - γ))) := by
  have hg : 0 < 1 + g := hγ.trans_lt hγg
  have hgγ : 1 + g - γ ≠ 0 := by linarith
  have hc : Tendsto (fun t : ℕ => (γ / (1 + g)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ hg.le) ((div_lt_one hg).mpr hγg)
  have := (hc.mul_const (a0 - η / (1 + g - γ))).const_add (η / (1 + g - γ))
  simp only [zero_mul, add_zero] at this
  exact this.congr fun t => (equation_21_38_closed hg.ne' hgγ t).symm

/-- Acemoglu, (21.38), MS p. 879: for `0 < 1 + g < γ` the map is expanding: unless
`a(0) = η/(1+g−γ)`, `|a(t) − η/(1+g−γ)| → ∞`. -/
theorem equation_21_38_diverges {η γ g a0 : ℝ} (hg : 0 < 1 + g) (hγg : 1 + g < γ)
    (ha0 : a0 ≠ η / (1 + g - γ)) :
    Tendsto (fun t => |frontierIter η γ g a0 t - η / (1 + g - γ)|) atTop atTop := by
  have hgγ : 1 + g - γ ≠ 0 := by linarith
  have hc : Tendsto (fun t : ℕ => (γ / (1 + g)) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hg).mpr hγg)
  have hd : 0 < |a0 - η / (1 + g - γ)| := abs_pos.mpr (sub_ne_zero.mpr ha0)
  refine (hc.atTop_mul_const hd).congr fun t => ?_
  rw [equation_21_38_closed hg.ne' hgγ t, add_sub_cancel_left, abs_mul,
    abs_of_pos (pow_pos (div_pos (hg.trans hγg) hg) t)]

/-- Acemoglu, (21.38) with (21.36), MS p. 879: when `g = η + γ̄ − 1`, the limit `η/(1+g−γ)` is
the frontier `1` iff `γ = γ̄`. -/
theorem equation_21_38_limit_one {η γ γbar g : ℝ} (hg : g = η + γbar - 1)
    (hgγ : 1 + g - γ ≠ 0) : η / (1 + g - γ) = 1 ↔ γ = γbar := by
  rw [div_eq_one_iff_eq hgγ]
  constructor <;> intro h <;> linarith

/-- Acemoglu, (21.38), MS p. 879: the printed claim "as long as `γ > 1 + g`, `a(t)` converges
to `1`" is false: `η = 1/2`, `γ = 2`, `g = 0`, `a(0) = 1/2` gives a diverging path. -/
theorem equation_21_38_printed_false :
    ¬ ∀ η γ g a0 : ℝ, 0 < η → 0 < γ → 0 < 1 + g → 1 + g < γ → 0 ≤ a0 → a0 ≤ 1 →
      Tendsto (frontierIter η γ g a0) atTop (𝓝 1) := by
  intro h
  have h1 := h (1 / 2) 2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := equation_21_38_diverges (η := 1 / 2) (γ := 2) (g := 0) (a0 := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 : Tendsto (fun t => |frontierIter (1 / 2) 2 0 (1 / 2) t - 1 / 2 / (1 + 0 - 2)|)
      atTop (𝓝 |1 - 1 / 2 / (1 + 0 - 2)|) :=
    (h1.sub_const _).abs
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h3

/-- Acemoglu, (21.41), MS p. 880: the growth-maximising threshold `â = (η̄ − η)/(γ̄ − γ)`. -/
noncomputable def frontierAhat (η ηbar γ γbar : ℝ) : ℝ := (ηbar - η) / (γbar - γ)

/-- Acemoglu, (21.41), MS p. 880: with `γ < γ̄`, the imitation regime `R = 1` gives the larger
`a(t)` iff `a(t−1) < â`. -/
theorem equation_21_41 {η ηbar γ γbar g a : ℝ} (hγ : γ < γbar) (hg : 0 < 1 + g) :
    frontierLine η γbar g a < frontierLine ηbar γ g a ↔ a < frontierAhat η ηbar γ γbar := by
  unfold frontierLine frontierAhat
  rw [div_lt_div_iff_of_pos_right hg, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Acemoglu, (21.41), MS p. 880: the innovation regime `R = 0` gives the larger `a(t)` iff
`a(t−1) > â`. -/
theorem equation_21_41_gt {η ηbar γ γbar g a : ℝ} (hγ : γ < γbar) (hg : 0 < 1 + g) :
    frontierLine ηbar γ g a < frontierLine η γbar g a ↔ frontierAhat η ηbar γ γbar < a := by
  unfold frontierLine frontierAhat
  rw [div_lt_div_iff_of_pos_right hg, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Acemoglu, (21.41), MS p. 880 (corrected): `â ∈ (0,1)` when `η < η̄`, `γ < γ̄` and
`η̄ − η < γ̄ − γ`. -/
theorem equation_21_41_mem {η ηbar γ γbar : ℝ} (hη : η < ηbar)
    (hlt : ηbar - η < γbar - γ) :
    0 < frontierAhat η ηbar γ γbar ∧ frontierAhat η ηbar γ γbar < 1 := by
  unfold frontierAhat
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hlt⟩

/-- Acemoglu, (21.41), MS p. 880: "`â ∈ (0,1)`" does not follow from (21.36) and (21.40):
`η = 1/10`, `γ̄ = 19/20` (so `g = 1/20`), `γ = 9/10`, `η̄ = 1/2` satisfy them and `â = 8`. -/
theorem equation_21_41_printed_false :
    ¬ ∀ η ηbar γ γbar g : ℝ, 0 < η → 0 < γ → g = η + γbar - 1 → γ < γbar → γ < 1 + g →
      η < ηbar → frontierAhat η ηbar γ γbar < 1 := by
  intro h
  have := h (1 / 10) (1 / 2) (9 / 10) (19 / 20) (1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold frontierAhat at this
  norm_num at this

/-- Acemoglu, §21.4, MS p. 884: the trap level `a_trap = η̄/(1+g−γ)`. -/
noncomputable def frontierAtrap (ηbar γ g : ℝ) : ℝ := ηbar / (1 + g - γ)

/-- Acemoglu, §21.4, MS p. 884: `a_trap` is the fixed point of the `R = 1` branch of (21.39). -/
theorem section_21_4_atrap_fixed {ηbar γ g : ℝ} (hg : 1 + g ≠ 0) (hgγ : 1 + g - γ ≠ 0) :
    frontierLine ηbar γ g (frontierAtrap ηbar γ g) = frontierAtrap ηbar γ g := by
  have := frontierLine_sub_fixed (η := ηbar) (a := ηbar / (1 + g - γ)) hg hgγ
  unfold frontierAtrap
  linarith [show ηbar / (1 + g - γ) - ηbar / (1 + g - γ) = 0 from sub_self _,
    show γ / (1 + g) * (ηbar / (1 + g - γ) - ηbar / (1 + g - γ)) = 0 by simp]

/-- Acemoglu, §21.4, MS p. 884: under (21.36), `a_trap < 1` iff `η̄ − η < γ̄ − γ` (iff `â < 1`). -/
theorem section_21_4_atrap_lt_one {η ηbar γ γbar g : ℝ} (hg : g = η + γbar - 1)
    (hpos : 0 < η + γbar - γ) : frontierAtrap ηbar γ g < 1 ↔ ηbar - η < γbar - γ := by
  unfold frontierAtrap
  rw [show 1 + g - γ = η + γbar - γ by rw [hg]; ring, div_lt_one hpos]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Figures 21.4 and 21.7, MS pp. 880–885: `â < a_trap` (when `â < 1`). -/
theorem section_21_4_ahat_lt_atrap {η ηbar γ γbar g : ℝ} (hg : g = η + γbar - 1) (hη : 0 < η)
    (hγ : γ < γbar) (hlt : ηbar - η < γbar - γ) :
    frontierAhat η ηbar γ γbar < frontierAtrap ηbar γ g := by
  unfold frontierAhat frontierAtrap
  rw [show 1 + g - γ = η + γbar - γ by rw [hg]; ring,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- One step of a threshold policy: `R = 1` (imitation, `(η̄, γ)`) when `a < a_r`, else `R = 0`
(innovation, `(η, γ̄)`), as in (21.39) and the configurations on MS pp. 881–885. -/
noncomputable def frontierThresholdStep (η ηbar γ γbar g ar a : ℝ) : ℝ :=
  if a < ar then frontierLine ηbar γ g a else frontierLine η γbar g a

/-- Iterates of a threshold policy from `a(0) = a0`. -/
noncomputable def frontierThresholdIter (η ηbar γ γbar g ar a0 : ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 =>
    frontierThresholdStep η ηbar γ γbar g ar (frontierThresholdIter η ηbar γ γbar g ar a0 t)

theorem frontierThresholdStep_of_lt {η ηbar γ γbar g ar a : ℝ} (h : a < ar) :
    frontierThresholdStep η ηbar γ γbar g ar a = frontierLine ηbar γ g a := by
  simp [frontierThresholdStep, h]

theorem frontierThresholdStep_of_le {η ηbar γ γbar g ar a : ℝ} (h : ar ≤ a) :
    frontierThresholdStep η ηbar γ γbar g ar a = frontierLine η γbar g a := by
  simp [frontierThresholdStep, not_lt.mpr h]

theorem frontierThresholdIter_succ {η ηbar γ γbar g ar a0 : ℝ} (t : ℕ) :
    frontierThresholdIter η ηbar γ γbar g ar a0 (t + 1) =
      frontierThresholdStep η ηbar γ γbar g ar (frontierThresholdIter η ηbar γ γbar g ar a0 t) :=
  rfl

/-- The innovation branch raises `a` towards `1` without overshooting, under (21.36). -/
theorem frontier_line0_bounds {η γbar g a : ℝ} (hg : g = η + γbar - 1) (hη : 0 < η)
    (hγb : 0 < γbar) (ha : a < 1) :
    a < frontierLine η γbar g a ∧ frontierLine η γbar g a < 1 := by
  unfold frontierLine
  have h1 : 0 < 1 + g := by rw [hg]; linarith
  rw [lt_div_iff₀ h1, div_lt_one h1, hg]
  constructor <;> nlinarith

/-- The imitation branch contracts towards `a_trap`; below `a_trap` it stays below `a_trap`. -/
theorem frontier_line1_lt_atrap {ηbar γ g a : ℝ} (hγ : 0 < γ) (hg : 0 < 1 + g)
    (hgγ : 0 < 1 + g - γ) (ha : a < frontierAtrap ηbar γ g) :
    frontierLine ηbar γ g a < frontierAtrap ηbar γ g := by
  have e := frontierLine_sub_fixed (η := ηbar) (a := a) hg.ne' hgγ.ne'
  have hc : 0 < γ / (1 + g) := div_pos hγ hg
  have := mul_neg_of_pos_of_neg hc (show a - frontierAtrap ηbar γ g < 0 by linarith)
  unfold frontierAtrap at *
  linarith

/-- A threshold path with `a_r ≤ a_trap` started below the frontier stays below it. -/
theorem frontier_threshold_lt_one {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar ≤ frontierAtrap ηbar γ g) (ha0 : a0 < 1) (t : ℕ) :
    frontierThresholdIter η ηbar γ γbar g ar a0 t < 1 := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  have hgγ : 0 < 1 + g - γ := by rw [hg]; linarith
  have htrap1 : frontierAtrap ηbar γ g < 1 :=
    (section_21_4_atrap_lt_one hg (by linarith)).mpr hlt
  induction t with
  | zero => exact ha0
  | succ t ih =>
    rw [frontierThresholdIter_succ]
    rcases lt_or_ge (frontierThresholdIter η ηbar γ γbar g ar a0 t) ar with h | h
    · rw [frontierThresholdStep_of_lt h]
      exact (frontier_line1_lt_atrap hγ hg1 hgγ (h.trans_le har)).trans htrap1
    · rw [frontierThresholdStep_of_le h]
      exact (frontier_line0_bounds hg hη (by linarith) ih).2

/-- Acemoglu, configurations (1)–(3), MS pp. 881–884: under (21.36), (21.40) and
`η̄ − η < γ̄ − γ`, any threshold policy with `a_r < a_trap` started below the frontier converges to
the frontier `a = 1`. -/
theorem section_21_4_threshold_tendsto_one {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar < frontierAtrap ηbar γ g) (ha0 : a0 < 1) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) := by
  have hlt1 := frontier_threshold_lt_one hg hη hγ hγb hlt har.le ha0
  -- phase 1: the threshold is eventually reached
  have hreach : ∃ T, ar ≤ frontierThresholdIter η ηbar γ γbar g ar a0 T := by
    by_contra hno
    have hno' : ∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t < ar :=
      fun t => not_le.mp fun h => hno ⟨t, h⟩
    have heq : ∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t = frontierIter ηbar γ g a0 t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [frontierThresholdIter_succ, frontierThresholdStep_of_lt (hno' t), ih]; rfl
    have hlim := equation_21_38_tendsto (η := ηbar) (a0 := a0) hγ.le
      (show γ < 1 + g by rw [hg]; linarith)
    obtain ⟨T, hT⟩ := (hlim.eventually (lt_mem_nhds har)).exists
    have := hno' T
    rw [heq T] at this
    exact absurd hT (not_lt.mpr this.le)
  obtain ⟨T, hT⟩ := hreach
  -- phase 2: after `T` the path follows the innovation branch
  have hafter : ∀ n, ar ≤ frontierThresholdIter η ηbar γ γbar g ar a0 (T + n) ∧
      frontierThresholdIter η ηbar γ γbar g ar a0 (T + n) =
        frontierIter η γbar g (frontierThresholdIter η ηbar γ γbar g ar a0 T) n := by
    intro n
    induction n with
    | zero => exact ⟨hT, rfl⟩
    | succ n ih =>
      have hs : frontierThresholdIter η ηbar γ γbar g ar a0 (T + (n + 1)) =
          frontierLine η γbar g (frontierThresholdIter η ηbar γ γbar g ar a0 (T + n)) := by
        rw [← add_assoc, frontierThresholdIter_succ, frontierThresholdStep_of_le ih.1]
      have hb := frontier_line0_bounds hg hη (by linarith) (hlt1 (T + n))
      refine ⟨?_, ?_⟩
      · rw [hs]; linarith [ih.1, hb.1]
      · rw [hs, ih.2]; rfl
  have hlim0 := equation_21_38_tendsto (η := η)
    (a0 := frontierThresholdIter η ηbar γ γbar g ar a0 T) (by linarith)
    (show γbar < 1 + g by rw [hg]; linarith)
  rw [(equation_21_38_limit_one hg (by rw [hg]; linarith)).mpr rfl] at hlim0
  rw [← tendsto_add_atTop_iff_nat T]
  exact hlim0.congr fun n => by rw [add_comm]; exact (hafter n).2.symm

/-- Acemoglu, configuration (4), MS pp. 884–885: if `a_trap ≤ a_r` and `a(0) < a_r`, the economy
keeps `R = 1` forever and converges to `a_trap < 1`: it never reaches the frontier. -/
theorem section_21_4_threshold_trap {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : frontierAtrap ηbar γ g ≤ ar) (ha0 : a0 < ar) :
    (∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t < ar) ∧
      Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop
        (𝓝 (frontierAtrap ηbar γ g)) ∧ frontierAtrap ηbar γ g < 1 := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  have hgγ : 0 < 1 + g - γ := by rw [hg]; linarith
  have hc1 : 0 < γ / (1 + g) := div_pos hγ hg1
  have hc1' : γ / (1 + g) < 1 := (div_lt_one hg1).mpr (by rw [hg]; linarith)
  have hbelow : ∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t < ar ∧
      frontierThresholdIter η ηbar γ γbar g ar a0 t = frontierIter ηbar γ g a0 t := by
    intro t
    induction t with
    | zero => exact ⟨ha0, rfl⟩
    | succ t ih =>
      have hs : frontierThresholdIter η ηbar γ γbar g ar a0 (t + 1) =
          frontierLine ηbar γ g (frontierThresholdIter η ηbar γ γbar g ar a0 t) := by
        rw [frontierThresholdIter_succ, frontierThresholdStep_of_lt ih.1]
      have e := frontierLine_sub_fixed (η := ηbar)
        (a := frontierThresholdIter η ηbar γ γbar g ar a0 t) hg1.ne' hgγ.ne'
      refine ⟨?_, by rw [hs, ih.2]; rfl⟩
      rw [hs]
      unfold frontierAtrap at har
      have h1 := ih.1
      nlinarith
  refine ⟨fun t => (hbelow t).1, ?_, (section_21_4_atrap_lt_one hg (by linarith)).mpr hlt⟩
  exact (equation_21_38_tendsto (η := ηbar) (a0 := a0) hγ.le
    (show γ < 1 + g by rw [hg]; linarith)).congr fun t => (hbelow t).2.symm

/-- Acemoglu, configuration (1), MS p. 881: the growth-maximising policy (`a_r = â`) picks the
upper envelope of the two lines in Figure 21.4, gives growth above `g` (`a(t) > a(t−1)`) at every
date, and converges to the frontier. -/
theorem section_21_4_growth_maximizing {η ηbar γ γbar g a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ) (ha0 : a0 < 1) :
    (∀ a, frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a =
        max (frontierLine ηbar γ g a) (frontierLine η γbar g a)) ∧
      (∀ t, frontierThresholdIter η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a0 t <
        frontierThresholdIter η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a0 (t + 1)) ∧
      Tendsto (frontierThresholdIter η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a0) atTop
        (𝓝 1) := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  have hat := section_21_4_ahat_lt_atrap hg hη hγb hlt
  have hmax : ∀ a, frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a =
      max (frontierLine ηbar γ g a) (frontierLine η γbar g a) := by
    intro a
    rcases lt_or_ge a (frontierAhat η ηbar γ γbar) with h | h
    · rw [frontierThresholdStep_of_lt h]
      exact (max_eq_left ((equation_21_41 hγb hg1).mpr h).le).symm
    · rw [frontierThresholdStep_of_le h]
      exact (max_eq_right (not_lt.mp fun h' => absurd ((equation_21_41 hγb hg1).mp h')
        (not_lt.mpr h))).symm
  have hlt1 := frontier_threshold_lt_one hg hη hγ hγb hlt hat.le ha0
  refine ⟨hmax, fun t => ?_, section_21_4_threshold_tendsto_one hg hη hγ hγb hlt hat ha0⟩
  rw [frontierThresholdIter_succ, hmax]
  exact lt_of_lt_of_le (frontier_line0_bounds hg hη (by linarith) (hlt1 t)).1 (le_max_right _ _)

/-- Acemoglu, configuration (2) (underinvestment), MS pp. 882–883: with `a_r < â` the economy
still converges to the frontier, but for `a ∈ [a_r, â)` it grows strictly slower than under the
growth-maximising policy. -/
theorem section_21_4_underinvestment {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar < frontierAhat η ηbar γ γbar) (ha0 : a0 < 1) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) ∧
      ∀ a, ar ≤ a → a < frontierAhat η ηbar γ γbar →
        frontierThresholdStep η ηbar γ γbar g ar a <
          frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  refine ⟨section_21_4_threshold_tendsto_one hg hη hγ hγb hlt
    (har.trans (section_21_4_ahat_lt_atrap hg hη hγb hlt)) ha0, fun a h1 h2 => ?_⟩
  rw [frontierThresholdStep_of_le h1, frontierThresholdStep_of_lt h2]
  exact (equation_21_41 hγb hg1).mpr h2

/-- Acemoglu, configuration (3) (sclerotic), MS pp. 883–884: with `â < a_r < a_trap` the economy
converges to the frontier, but for `a ∈ (â, a_r)` it keeps `R = 1` and grows strictly slower
than under the growth-maximising policy. -/
theorem section_21_4_sclerotic {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar < frontierAtrap ηbar γ g) (ha0 : a0 < 1) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) ∧
      ∀ a, frontierAhat η ηbar γ γbar < a → a < ar →
        frontierThresholdStep η ηbar γ γbar g ar a <
          frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  refine ⟨section_21_4_threshold_tendsto_one hg hη hγ hγb hlt har ha0, fun a h1 h2 => ?_⟩
  rw [frontierThresholdStep_of_lt h2, frontierThresholdStep_of_le h1.le]
  exact (equation_21_41_gt hγb hg1).mpr h1

/-- Acemoglu, configuration (4) (non-convergence trap), MS pp. 884–885 and Figure 21.7: with
`a_trap ≤ a_r`, an economy starting below `a_r` converges to `a_trap < 1`. -/
theorem section_21_4_nonconvergence_trap {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : frontierAtrap ηbar γ g ≤ ar) (ha0 : a0 < ar) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 (frontierAtrap ηbar γ g)) ∧
      ¬ Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) := by
  obtain ⟨-, hlim, h1⟩ := section_21_4_threshold_trap hg hη hγ hγb hlt har ha0
  exact ⟨hlim, fun h => absurd (tendsto_nhds_unique hlim h) h1.ne⟩

/-- Non-vacuity of the §21.4 hypotheses: `η = 1/5`, `γ̄ = 9/10`, `g = 1/10`, `γ = 1/2`,
`η̄ = 2/5` satisfy (21.36), (21.40) and `η̄ − η < γ̄ − γ`. -/
theorem section_21_4_instance :
    (1 / 10 : ℝ) = 1 / 5 + 9 / 10 - 1 ∧ (0 : ℝ) < 1 / 5 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < 9 / 10 ∧ (1 / 5 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) - 1 / 5 < 9 / 10 - 1 / 2 := by
  norm_num

/-- Acemoglu, Exercise 21.7(1), MS p. 917: with profits `δA(ν,t)` (21.34), outsourcing
(`γ + θ`, keeping `1 − β` of profits) beats vertical integration (`γ`, keeping everything) iff
`a > ā = βη/((1−β)(γ+θ) − γ)`, when `(1−β)(γ+θ) > γ`. -/
theorem exercise_21_7_1 {δ η γ θ β Abar a : ℝ} (hδ : 0 < δ) (hAbar : 0 < Abar)
    (hκ : 0 < (1 - β) * (γ + θ) - γ) :
    δ * (η * Abar + γ * (a * Abar)) < (1 - β) * (δ * (η * Abar + (γ + θ) * (a * Abar))) ↔
      β * η / ((1 - β) * (γ + θ) - γ) < a := by
  rw [div_lt_iff₀ hκ]
  have hp : 0 < δ * Abar := mul_pos hδ hAbar
  constructor
  · intro h
    have : δ * Abar * (β * η) < δ * Abar * (a * ((1 - β) * (γ + θ) - γ)) := by nlinarith
    exact lt_of_mul_lt_mul_left this hp.le
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hp]

/-- Acemoglu, Exercise 21.7(1), MS p. 917: if `(1−β)(γ+θ) ≤ γ` (and `β, η > 0`) vertical
integration is strictly preferred at every `a ≥ 0` (the threshold is `ā = ∞`). -/
theorem exercise_21_7_1_always_integrate {δ η γ θ β Abar a : ℝ} (hδ : 0 < δ) (hAbar : 0 < Abar)
    (hη : 0 < η) (hβ : 0 < β) (hκ : (1 - β) * (γ + θ) - γ ≤ 0) (ha : 0 ≤ a) :
    (1 - β) * (δ * (η * Abar + (γ + θ) * (a * Abar))) < δ * (η * Abar + γ * (a * Abar)) := by
  have hp : 0 < δ * Abar := mul_pos hδ hAbar
  have : (1 - β) * (η + (γ + θ) * a) < η + γ * a := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left this hp]

/-- Acemoglu, Exercise 21.7(2), MS p. 918: growth maximisation always calls for outsourcing
(`θ > 0` raises `A(ν,t)` whenever `a > 0`), so on `(0, ā]` the equilibrium choice of vertical
integration is not growth maximising; `ā > 0`. -/
theorem exercise_21_7_2 {η γ θ β Abar a : ℝ} (hθ : 0 < θ) (hAbar : 0 < Abar) (ha : 0 < a)
    (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < (1 - β) * (γ + θ) - γ) :
    η * Abar + γ * (a * Abar) < η * Abar + (γ + θ) * (a * Abar) ∧
      0 < β * η / ((1 - β) * (γ + θ) - γ) := by
  exact ⟨by nlinarith [mul_pos ha hAbar], div_pos (mul_pos hβ hη) hκ⟩

end DistanceToFrontier

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Human capital with a nonconvexity and no borrowing (Acemoglu §21.6.1, Exercises 21.9–21.10)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, subsection 21.6.1 (MS pp. 894–898)
and Exercises 21.9, 21.10 (MS p. 918).

A dynasty with human capital `h` earns `A h`, spends `e = δ A h` on its child's education (warm-glow
log preferences, (21.53)), and the child obtains `e^γ` if `e ≥ 1` and the floor `h̄` otherwise
((21.52)). Under (21.54) `δ A > 1 > δ A h̄`:

* `equation_21_53`: the log warm-glow problem `max (1-δ) log c + δ log e`, `c + e ≤ w` is solved by
  `e = δ w` (helper `noBorrowing_log_saving_optimal`, reused for §21.6.2).
* `section_21_6_1_low_basin`: `h(0) < (δA)⁻¹` gives `h(t) = h̄` for every `t ≥ 1`.
* `section_21_6_1_high_basin`: `h(0) ≥ (δA)⁻¹` gives monotone convergence to
  `h* = (δA)^{γ/(1-γ)} > 1`, by Solow–Swan `DiscreteTime.general_solow` applied to the concave
  branch `h ↦ (δA)^γ h^γ` (`noBorrowing_concave_branch`, `noBorrowing_hstar_fixed`,
  `noBorrowing_one_lt_hstar`).
* `section_21_6_1_steady_states`: `h̄` and `h*` are the only positive fixed points.
* `section_21_6_1_longRun_tendsto`: every dynasty converges to `noBorrowing_longRun h(0)`.
* `section_21_6_1_inequality_ambiguous`: in the two-class example a regressive transfer can raise
  long-run average human capital (the "no general inequality–growth result" remark, MS p. 898).
* `exercise_21_9`: without the nonconvexity, `h' = (δAh)^γ` has a unique positive steady state
  attracting every positive initial condition.
* `exercise_21_10_poor`, `exercise_21_10_rich`: for a uniform initial distribution on
  `[h(0) - ψ, h(0) + ψ]`, a larger `ψ` raises long-run average human capital when `h(0)` is below
  the threshold and lowers it when `h(0)` is above (stated for a general threshold `θ` and two
  limit levels, so §21.6.2 reuses it); `noBorrowing_uniformShare_eq` computes the share above the
  threshold from Lebesgue measure.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology MeasureTheory
open Solow1956

section NoBorrowing

/-- Acemoglu, §21.6.1 and §21.6.2, MS pp. 895, 899 (log warm-glow saving): with
`0 < δ < 1` and income `w > 0`, every feasible `(c, e)` with `c + e ≤ w` gives utility
`(1-δ) log c + δ log e` at most the value at `c = (1-δ) w`, `e = δ w`. -/
theorem noBorrowing_log_saving_optimal {δ w c e : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c) (he : 0 < e) (hb : c + e ≤ w) :
    (1 - δ) * Real.log c + δ * Real.log e ≤
      (1 - δ) * Real.log ((1 - δ) * w) + δ * Real.log (δ * w) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hw : 0 < w := by linarith
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - δ) (w₂ := δ)
    (p₁ := c / (1 - δ)) (p₂ := e / δ) h1δ.le hδ0.le (by positivity) (by positivity) (by ring)
  have hsum : (1 - δ) * (c / (1 - δ)) + δ * (e / δ) = c + e := by field_simp
  rw [hsum] at key
  have hpos : 0 < (c / (1 - δ)) ^ (1 - δ) * (e / δ) ^ δ := by positivity
  have hlog := Real.log_le_log hpos (key.trans hb)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div hc.ne' h1δ.ne', Real.log_div he.ne' hδ0.ne']
    at hlog
  rw [Real.log_mul h1δ.ne' hw.ne', Real.log_mul hδ0.ne' hw.ne']
  nlinarith

/-- Acemoglu, (21.53), MS p. 895: the educational spending `e = δ w` (with `c = (1-δ) w`) is
optimal for the warm-glow log preferences; it is feasible and attains the upper bound of
`noBorrowing_log_saving_optimal`. -/
theorem equation_21_53 {δ w : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) * w + δ * w ≤ w ∧ ∀ c e : ℝ, 0 < c → 0 < e → c + e ≤ w →
      (1 - δ) * Real.log c + δ * Real.log e ≤
        (1 - δ) * Real.log ((1 - δ) * w) + δ * Real.log (δ * w) := by
  refine ⟨by nlinarith, fun c e hc he hb => noBorrowing_log_saving_optimal hδ0 hδ1 hc he hb⟩

/-- Acemoglu, (21.52)–(21.53), MS p. 895: next-generation human capital
`h' = (δ A h)^γ` if `δ A h ≥ 1`, and `h̄` otherwise. -/
noncomputable def noBorrowing_next (γ hbar δ A h : ℝ) : ℝ :=
  if 1 ≤ δ * A * h then (δ * A * h) ^ γ else hbar

/-- Acemoglu, §21.6.1, MS p. 896: the high steady state `h* = (δA)^{γ/(1-γ)}`. -/
noncomputable def noBorrowing_hstar (γ δ A : ℝ) : ℝ := (δ * A) ^ (γ / (1 - γ))

/-- The concave branch `h ↦ (δAh)^γ` is the discrete Solow map with `f(k) = k^γ`,
saving `(δA)^γ`, full depreciation and no growth. -/
theorem noBorrowing_concave_branch {γ δ A h : ℝ} (hdA : 0 < δ * A) (hh : 0 ≤ h) :
    (δ * A * h) ^ γ = DiscreteTime.next (fun k : ℝ => k ^ γ) ((δ * A) ^ γ) 1 1 h := by
  rw [DiscreteTime.next_acemoglu, Real.mul_rpow hdA.le hh]
  ring

/-- The Solow parameters of the concave branch. -/
theorem noBorrowing_params {γ δ A : ℝ} (hdA : 0 < δ * A) :
    DiscreteTime.Params ((δ * A) ^ γ) 1 1 :=
  ⟨Real.rpow_pos_of_pos hdA γ, le_rfl, one_pos, by norm_num⟩

theorem noBorrowing_hstar_pos {γ δ A : ℝ} (hdA : 0 < δ * A) : 0 < noBorrowing_hstar γ δ A :=
  Real.rpow_pos_of_pos hdA _

/-- Acemoglu, §21.6.1, MS p. 896: `h* = (δ A h*)^γ`. -/
theorem noBorrowing_hstar_fixed {γ δ A : ℝ} (hγ1 : γ < 1) (hdA : 0 < δ * A) :
    (δ * A * noBorrowing_hstar γ δ A) ^ γ = noBorrowing_hstar γ δ A := by
  unfold noBorrowing_hstar
  have h1γ : (1 - γ) ≠ 0 := by linarith
  rw [Real.mul_rpow hdA.le (Real.rpow_pos_of_pos hdA _).le, ← Real.rpow_mul hdA.le,
    ← Real.rpow_add hdA]
  congr 1
  field_simp
  ring

/-- Acemoglu, §21.6.1, MS p. 896: `h* > 1` when `δ A > 1`. -/
theorem noBorrowing_one_lt_hstar {γ δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hdA : 1 < δ * A) :
    1 < noBorrowing_hstar γ δ A :=
  Real.one_lt_rpow hdA (div_pos hγ0 (by linarith))

/-- The positive fixed points of the concave branch are exactly `h*`. -/
theorem noBorrowing_concave_fixed_unique {γ δ A h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 0 < δ * A) (hh : 0 < h) (hfix : (δ * A * h) ^ γ = h) :
    h = noBorrowing_hstar γ δ A := by
  have hT := Neoclassical.technology_rpow hγ0 hγ1
  obtain ⟨ks, _, _, huniq, _⟩ := DiscreteTime.general_solow hT (noBorrowing_params (γ := γ) hdA)
    (k₀ := 1) one_pos
  have h1 := huniq h hh (by rw [← noBorrowing_concave_branch hdA hh.le]; exact hfix)
  have h2 := huniq _ (noBorrowing_hstar_pos (γ := γ) hdA)
    (by rw [← noBorrowing_concave_branch hdA (noBorrowing_hstar_pos hdA).le]
        exact noBorrowing_hstar_fixed hγ1 hdA)
  rw [h1, h2]

/-- Acemoglu, §21.6.1, MS p. 896: a dynasty starting below `(δA)⁻¹` has `h(t) = h̄` from `t = 1`
on (requires `δ A h̄ < 1` from (21.54)). -/
theorem section_21_6_1_low_basin {γ hbar δ A : ℝ} (hdA : 0 < δ * A) (hbar1 : δ * A * hbar < 1)
    {h : ℕ → ℝ} (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t))
    (h0 : h 0 < (δ * A)⁻¹) : ∀ t, 1 ≤ t → h t = hbar := by
  have hstep : ∀ t, h t < (δ * A)⁻¹ → h (t + 1) = hbar := by
    intro t ht
    rw [hsucc, noBorrowing_next, ite_eq_right]
    rw [not_le]
    calc δ * A * h t < δ * A * (δ * A)⁻¹ := mul_lt_mul_of_pos_left ht hdA
      _ = 1 := mul_inv_cancel₀ hdA.ne'
  have hbar_lt : hbar < (δ * A)⁻¹ := by
    rw [← mul_lt_mul_iff_of_pos_left hdA, mul_inv_cancel₀ hdA.ne']
    exact hbar1
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact hstep 0 h0
    · exact hstep n (by rw [ih hn]; exact hbar_lt)

/-- Paths starting at or above `(δA)⁻¹` stay there and follow the concave branch. -/
theorem noBorrowing_high_invariant {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hdA : 1 < δ * A)
    {h : ℕ → ℝ} (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t))
    (h0 : (δ * A)⁻¹ ≤ h 0) :
    ∀ t, (δ * A)⁻¹ ≤ h t ∧ h (t + 1) = (δ * A * h t) ^ γ := by
  have hdA0 : 0 < δ * A := by linarith
  have hinv1 : (δ * A)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdA
  have hone : ∀ y, (δ * A)⁻¹ ≤ y → 1 ≤ δ * A * y := by
    intro y hy
    calc (1 : ℝ) = δ * A * (δ * A)⁻¹ := (mul_inv_cancel₀ hdA0.ne').symm
      _ ≤ δ * A * y := mul_le_mul_of_nonneg_left hy hdA0.le
  have hstep : ∀ t, (δ * A)⁻¹ ≤ h t → h (t + 1) = (δ * A * h t) ^ γ := by
    intro t ht
    rw [hsucc, noBorrowing_next, ite_eq_left (hone _ ht)]
  have hall : ∀ t, (δ * A)⁻¹ ≤ h t := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih =>
      rw [hstep n ih]
      exact hinv1.le.trans (Real.one_le_rpow (hone _ ih) hγ0.le)
  exact fun t => ⟨hall t, hstep t (hall t)⟩

/-- Acemoglu, §21.6.1, MS p. 896: a dynasty starting at or above `(δA)⁻¹` converges to
`h* = (δA)^{γ/(1-γ)}`, increasing if it starts below `h*` and decreasing if above. (The book
writes the strict `h(0) > (δA)⁻¹`; at equality `e = 1` and the same conclusion holds.) -/
theorem section_21_6_1_high_basin {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) {h : ℕ → ℝ}
    (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t)) (h0 : (δ * A)⁻¹ ≤ h 0) :
    Tendsto h atTop (𝓝 (noBorrowing_hstar γ δ A)) ∧
      (h 0 < noBorrowing_hstar γ δ A → StrictMono h) ∧
      (noBorrowing_hstar γ δ A < h 0 → StrictAnti h) := by
  have hdA0 : 0 < δ * A := by linarith
  have hinv := noBorrowing_high_invariant hγ0 hdA hsucc h0
  have hpos0 : 0 < h 0 := (inv_pos.mpr hdA0).trans_le h0
  have hT := Neoclassical.technology_rpow hγ0 hγ1
  obtain ⟨ks, hks, hfix, huniq, k, hk0, _, hlow, hhigh, _, _, hlim, hpath⟩ :=
    DiscreteTime.general_solow hT (noBorrowing_params (γ := γ) hdA0) hpos0
  have heq : h = k := hpath h rfl (fun t => by
    rw [(hinv t).2, noBorrowing_concave_branch hdA0
      ((inv_pos.mpr hdA0).le.trans (hinv t).1)])
  have hks_eq : ks = noBorrowing_hstar γ δ A :=
    noBorrowing_concave_fixed_unique hγ0 hγ1 hdA0 hks
      (by rw [noBorrowing_concave_branch hdA0 hks.le]; exact hfix)
  subst heq
  rw [← hks_eq]
  exact ⟨hlim, fun hl => (hlow (by rw [hk0] at *; exact hl)).1,
    fun hl => (hhigh (by rw [hk0] at *; exact hl)).1⟩

/-- Acemoglu, §21.6.1, MS p. 896 (Figure 21.8): under (21.54), `h̄` and `h*` are steady states and
they are the only positive ones. -/
theorem section_21_6_1_steady_states {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) (hbar1 : δ * A * hbar < 1) :
    noBorrowing_next γ hbar δ A hbar = hbar ∧
      noBorrowing_next γ hbar δ A (noBorrowing_hstar γ δ A) = noBorrowing_hstar γ δ A ∧
      ∀ h, 0 < h → noBorrowing_next γ hbar δ A h = h → h = hbar ∨ h = noBorrowing_hstar γ δ A := by
  have hdA0 : 0 < δ * A := by linarith
  have hs1 := noBorrowing_one_lt_hstar hγ0 hγ1 hdA
  refine ⟨by rw [noBorrowing_next, ite_eq_right (not_le.mpr hbar1)], ?_, ?_⟩
  · rw [noBorrowing_next, ite_eq_left (by nlinarith), noBorrowing_hstar_fixed hγ1 hdA0]
  · intro h hh hfix
    unfold noBorrowing_next at hfix
    split_ifs at hfix with hc
    · exact Or.inr (noBorrowing_concave_fixed_unique hγ0 hγ1 hdA0 hh hfix)
    · exact Or.inl hfix.symm

/-- The long-run human capital of a dynasty: `h*` from `h(0) ≥ (δA)⁻¹`, `h̄` otherwise. -/
noncomputable def noBorrowing_longRun (γ hbar δ A h0 : ℝ) : ℝ :=
  if (δ * A)⁻¹ ≤ h0 then noBorrowing_hstar γ δ A else hbar

/-- Acemoglu, §21.6.1, MS p. 896: every dynasty converges to `noBorrowing_longRun h(0)`. -/
theorem section_21_6_1_longRun_tendsto {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) (hbar1 : δ * A * hbar < 1) {h : ℕ → ℝ}
    (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t)) :
    Tendsto h atTop (𝓝 (noBorrowing_longRun γ hbar δ A (h 0))) := by
  unfold noBorrowing_longRun
  split_ifs with hc
  · exact (section_21_6_1_high_basin hγ0 hγ1 hdA hsucc hc).1
  · have hlow := section_21_6_1_low_basin (by linarith) hbar1 hsucc (not_le.mp hc)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht => (hlow t ht).symm⟩)

/-- Acemoglu, §21.6.1, MS p. 898: no general result linking inequality and accumulation. Two
classes of masses `λ` and `1-λ` below the threshold both end at `h̄`; a transfer from class 1 to
class 2 that keeps the mean but lifts class 2 to the threshold raises long-run average human
capital from `h̄` to `λ h̄ + (1-λ) h*`. -/
theorem section_21_6_1_inequality_ambiguous {γ hbar δ A lam h1 h2 τ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hdA : 1 < δ * A) (hbar1 : δ * A * hbar < 1) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (h12 : h1 < h2) (h2θ : h2 < (δ * A)⁻¹)
    (hτ : (δ * A)⁻¹ ≤ h2 + τ / (1 - lam)) (hτ0 : 0 < τ) (hτ1 : τ / lam ≤ h1) :
    lam * noBorrowing_longRun γ hbar δ A h1 + (1 - lam) * noBorrowing_longRun γ hbar δ A h2
        = hbar ∧
      lam * (h1 - τ / lam) + (1 - lam) * (h2 + τ / (1 - lam)) = lam * h1 + (1 - lam) * h2 ∧
      h2 + τ / (1 - lam) - (h1 - τ / lam) > h2 - h1 ∧
      lam * noBorrowing_longRun γ hbar δ A (h1 - τ / lam) +
          (1 - lam) * noBorrowing_longRun γ hbar δ A (h2 + τ / (1 - lam)) =
        lam * hbar + (1 - lam) * noBorrowing_hstar γ δ A ∧
      hbar < lam * hbar + (1 - lam) * noBorrowing_hstar γ δ A ∧ 0 ≤ h1 - τ / lam := by
  have hdA0 : 0 < δ * A := by linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hbarθ : hbar < (δ * A)⁻¹ := by
    rw [← mul_lt_mul_iff_of_pos_left hdA0, mul_inv_cancel₀ hdA0.ne']; exact hbar1
  have hs := noBorrowing_one_lt_hstar hγ0 hγ1 hdA
  have hθ1 : (δ * A)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdA
  have hτl : 0 < τ / lam := div_pos hτ0 hlam0
  have hτr : 0 < τ / (1 - lam) := div_pos hτ0 h1lam
  unfold noBorrowing_longRun
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_left hτ]
  refine ⟨by ring, by field_simp; ring, by linarith, rfl, by nlinarith, by linarith⟩

/-- Acemoglu, Exercise 21.9, MS p. 918: without the nonconvexity, `h' = (δAh)^γ` (`δ A > 0`,
`0 < γ < 1`) has the unique positive steady state `h* = (δA)^{γ/(1-γ)}`, and every dynasty with
`h(0) > 0` converges to it monotonically. -/
theorem exercise_21_9 {γ δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hdA : 0 < δ * A) :
    (δ * A * noBorrowing_hstar γ δ A) ^ γ = noBorrowing_hstar γ δ A ∧
      (∀ h, 0 < h → (δ * A * h) ^ γ = h → h = noBorrowing_hstar γ δ A) ∧
      ∀ h : ℕ → ℝ, 0 < h 0 → (∀ t, h (t + 1) = (δ * A * h t) ^ γ) →
        Tendsto h atTop (𝓝 (noBorrowing_hstar γ δ A)) ∧
          (h 0 < noBorrowing_hstar γ δ A → StrictMono h) ∧
          (noBorrowing_hstar γ δ A < h 0 → StrictAnti h) := by
  refine ⟨noBorrowing_hstar_fixed hγ1 hdA,
    fun h hh hf => noBorrowing_concave_fixed_unique hγ0 hγ1 hdA hh hf, fun h h0 hsucc => ?_⟩
  have hT := Neoclassical.technology_rpow hγ0 hγ1
  obtain ⟨ks, hks, hfix, _, k, hk0, hkpos, hlow, hhigh, _, _, hlim, hpath⟩ :=
    DiscreteTime.general_solow hT (noBorrowing_params (γ := γ) hdA) h0
  have hpos : ∀ t, 0 < h t := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih => rw [hsucc]; exact Real.rpow_pos_of_pos (mul_pos hdA ih) _
  have heq : h = k := hpath h rfl (fun t => by
    rw [hsucc, noBorrowing_concave_branch hdA (hpos t).le])
  have hks_eq : ks = noBorrowing_hstar γ δ A :=
    noBorrowing_concave_fixed_unique hγ0 hγ1 hdA hks
      (by rw [noBorrowing_concave_branch hdA hks.le]; exact hfix)
  subst heq
  rw [← hks_eq]
  exact ⟨hlim, fun hl => (hlow (by rw [hk0] at *; exact hl)).1,
    fun hl => (hhigh (by rw [hk0] at *; exact hl)).1⟩

/-- Acemoglu, Exercise 21.9, MS p. 918, "role of the nonconvexity": with the nonconvexity there
are two positive steady states (`section_21_6_1_steady_states`), without it only one. -/
theorem exercise_21_9_nonconvexity {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) (hbar0 : 0 < hbar) (hbar1 : δ * A * hbar < 1) :
    hbar ≠ noBorrowing_hstar γ δ A ∧ noBorrowing_next γ hbar δ A hbar = hbar ∧
      (δ * A * hbar) ^ γ ≠ hbar := by
  have hdA0 : 0 < δ * A := by linarith
  have hs := noBorrowing_one_lt_hstar hγ0 hγ1 hdA
  have hb1 : hbar < 1 := by nlinarith
  refine ⟨by intro h; linarith, (section_21_6_1_steady_states hγ0 hγ1 hdA hbar1).1, ?_⟩
  intro hf
  have := noBorrowing_concave_fixed_unique hγ0 hγ1 hdA0 hbar0 hf
  linarith

/-- The share of a uniform distribution on `[h₀ - ψ, h₀ + ψ]` lying above `θ`. -/
noncomputable def noBorrowing_uniformShare (h0 ψ θ : ℝ) : ℝ :=
  (volume (Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ)).toReal / (2 * ψ)

/-- When the support straddles the threshold, the share above `θ` is `(h₀ + ψ - θ)/(2ψ)`. -/
theorem noBorrowing_uniformShare_eq {h0 ψ θ : ℝ} (hlo : h0 - ψ ≤ θ) (hhi : θ ≤ h0 + ψ) :
    noBorrowing_uniformShare h0 ψ θ = (h0 + ψ - θ) / (2 * ψ) := by
  unfold noBorrowing_uniformShare
  have hset : Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ = Ioc θ (h0 + ψ) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- Long-run average human capital when a share `p` of dynasties ends at the high level `H` and
the rest at the low level `L`. -/
def noBorrowing_longRunMean (L H p : ℝ) : ℝ := L + (H - L) * p

/-- Acemoglu, Exercise 21.10(1), MS p. 918, poor economy: if the mean `h₀` is below the
threshold `θ` (`θ = (δA)⁻¹` in §21.6.1), then on the range where the uniform support straddles
the threshold, greater dispersion `ψ` strictly raises long-run average human capital. -/
theorem exercise_21_10_poor {L H h0 θ ψ ψ' : ℝ} (hLH : L < H) (hpoor : h0 < θ)
    (hψ : θ - h0 ≤ ψ) (hψψ : ψ < ψ') :
    noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ θ) <
      noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ' θ) := by
  have hψ0 : 0 < ψ := by linarith
  rw [noBorrowing_uniformShare_eq (by linarith) (by linarith),
    noBorrowing_uniformShare_eq (by linarith) (by linarith)]
  unfold noBorrowing_longRunMean
  have hd : (h0 + ψ - θ) / (2 * ψ) < (h0 + ψ' - θ) / (2 * ψ') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-- Acemoglu, Exercise 21.10(1), MS p. 918, rich economy: if the mean `h₀` is above the
threshold, greater dispersion strictly lowers long-run average human capital once the support
reaches below the threshold. -/
theorem exercise_21_10_rich {L H h0 θ ψ ψ' : ℝ} (hLH : L < H) (hrich : θ < h0)
    (hψ : h0 - θ ≤ ψ) (hψψ : ψ < ψ') :
    noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ' θ) <
      noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ θ) := by
  have hψ0 : 0 < ψ := by linarith
  rw [noBorrowing_uniformShare_eq (by linarith) (by linarith),
    noBorrowing_uniformShare_eq (by linarith) (by linarith)]
  unfold noBorrowing_longRunMean
  have hd : (h0 + ψ' - θ) / (2 * ψ') < (h0 + ψ - θ) / (2 * ψ) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-- Acemoglu, Exercise 21.10(1), MS p. 918, with small dispersion: if the support stays on one
side of the threshold, the share above it is `0` or `1` and `ψ` has no effect. -/
theorem exercise_21_10_small_dispersion {h0 ψ θ : ℝ} (hψ : 0 < ψ) :
    (h0 + ψ ≤ θ → noBorrowing_uniformShare h0 ψ θ = 0) ∧
      (θ < h0 - ψ → noBorrowing_uniformShare h0 ψ θ = 1) := by
  unfold noBorrowing_uniformShare
  constructor
  · intro h
    have : Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, h3⟩; linarith
    rw [this, measure_empty, ENNReal.toReal_zero, zero_div]
  · intro h
    have : Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ = Icc (h0 - ψ) (h0 + ψ) := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, and_iff_left_iff_imp]
      rintro ⟨h1, _⟩; linarith
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    field_simp
    ring

end NoBorrowing

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Galor–Zeira: human capital with imperfect credit markets (Acemoglu §21.6.2, Exercises 21.10–21.12)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, subsection 21.6.2
(MS pp. 898–902), Exercise 21.10(3), 21.11 and 21.12 (MS pp. 918–919).

Wealth `x` (a bequest), lending rate `r`, borrowing rate `i > r`, unskilled wage `w_u` (earned in
both periods), skilled wage `w_s`, education cost `h`, bequest share `δ`.

* `section_21_6_2_indirect_utility`: the log warm-glow problem has value
  `log y + log((1-δ)^{1-δ}δ^δ)` and bequest `δ y` (the formulas for `U_s`, `b_s`, `U_u`, `b_u`,
  MS p. 899).
* `section_21_6_2_threshold`: a constrained agent (`x < h`) prefers to invest iff `x ≥ f`;
  `equation_21_55_unconstrained`: an unconstrained agent invests under (21.55);
  `section_21_6_2_f_lt_h`: `f < h` under (21.55).
* (21.56): `galorZeira_next`; `galorZeira_next_eq_max_min` (it is `max b_u (min b_s b_n)`),
  continuity and strict monotonicity.
* Steady states (survey error 8: they need `δ(1+r) < 1 < δ(1+i)`, `x̄_U < f` and `x̄_S > h`):
  `section_21_6_2_steady_states` (`x̄_U`, `x*`, `x̄_S` fixed, `f < x* < h`),
  `galorZeira_xS_gt_h_iff`
  (`x̄_S > h ⟺ δ w_s > h`).
* Basins (MS p. 901): `section_21_6_2_low_basin` (`x(0) < x*` ⇒ `x(t) → x̄_U`),
  `section_21_6_2_high_basin` (`x(0) > x*` ⇒ `x(t) → x̄_S`).
* "Such an intersection will exist when `i` is large enough" (MS p. 900) does not give two steady
  states: `section_21_6_2_large_i_printed_false` (with `δ w_s < h` no steady state `≥ h` exists for
  any `i`).
* Financial development (MS p. 901): `section_21_6_2_xstar_strictMono` (`x*` increases with `i`).
* Exercise 21.10(3): `exercise_21_10_3_poor`, `exercise_21_10_3_rich`.
* Exercise 21.11(1): `exercise_21_11_1` (small bounded wage noise keeps both traps);
  (2) partial: `exercise_21_11_2_reach`, `exercise_21_11_2_absorbing`; (3): `exercise_21_11_3`.
* Exercise 21.12: `exercise_21_12_1` (`i = r + m`), `exercise_21_12_2` (`i = r + M/(h - x)`, the
  investment decision no longer depends on `x`), `exercise_21_12_3` (credit limit from
  confiscation).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section GalorZeira

/-- Acemoglu, §21.6.2, MS p. 899: the warm-glow log problem `max (1-δ) log c + δ log b`,
`c + b ≤ y`, has value `log y + log((1-δ)^{1-δ} δ^δ)`, attained at the bequest `b = δ y`. -/
theorem section_21_6_2_indirect_utility {δ y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    (1 - δ) * Real.log ((1 - δ) * y) + δ * Real.log (δ * y) =
        Real.log y + Real.log ((1 - δ) ^ (1 - δ) * δ ^ δ) ∧
      ∀ c b : ℝ, 0 < c → 0 < b → c + b ≤ y →
        (1 - δ) * Real.log c + δ * Real.log b ≤
          Real.log y + Real.log ((1 - δ) ^ (1 - δ) * δ ^ δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have heq : (1 - δ) * Real.log ((1 - δ) * y) + δ * Real.log (δ * y) =
      Real.log y + Real.log ((1 - δ) ^ (1 - δ) * δ ^ δ) := by
    rw [Real.log_mul h1δ.ne' hy.ne', Real.log_mul hδ0.ne' hy.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_rpow h1δ, Real.log_rpow hδ0]
    ring
  exact ⟨heq, fun c b hc hb hcb => heq ▸ noBorrowing_log_saving_optimal hδ0 hδ1 hc hb hcb⟩

/-- Income of a constrained agent who borrows `h - x` at rate `i` to invest. -/
def galorZeira_incomeS (i ws h x : ℝ) : ℝ := ws + (1 + i) * (x - h)

/-- Income of an agent who does not invest: saves `w_u + x` at `r`, earns `w_u` again. -/
def galorZeira_incomeU (r wu x : ℝ) : ℝ := (1 + r) * (wu + x) + wu

/-- Acemoglu, §21.6.2, MS p. 900: the threshold `f = ((2+r) w_u + (1+i) h - w_s)/(i - r)`. -/
noncomputable def galorZeira_f (r i wu ws h : ℝ) : ℝ := ((2 + r) * wu + (1 + i) * h - ws) / (i - r)

/-- Acemoglu, §21.6.2, MS p. 900: a constrained agent prefers investing iff `x ≥ f`
(comparison of incomes; equivalently of the indirect utilities `U_s ≥ U_u`, since both are
`log(income)` plus the same constant). -/
theorem section_21_6_2_threshold {r i wu ws h x : ℝ} (hir : r < i) :
    galorZeira_incomeU r wu x ≤ galorZeira_incomeS i ws h x ↔ galorZeira_f r i wu ws h ≤ x := by
  unfold galorZeira_incomeU galorZeira_incomeS galorZeira_f
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The same threshold for the indirect utilities when both incomes are positive. -/
theorem section_21_6_2_threshold_utility {r i wu ws h x : ℝ} (hir : r < i)
    (hS : 0 < galorZeira_incomeS i ws h x) (hU : 0 < galorZeira_incomeU r wu x) (K : ℝ) :
    Real.log (galorZeira_incomeU r wu x) + K ≤ Real.log (galorZeira_incomeS i ws h x) + K ↔
      galorZeira_f r i wu ws h ≤ x := by
  rw [add_le_add_iff_right, Real.log_le_log_iff hU hS, section_21_6_2_threshold hir]

/-- Acemoglu, (21.55), MS p. 899: an agent with `x ≥ h` (financing at `r`) strictly prefers to
invest iff `w_s - (1+r) h > (2+r) w_u`. -/
theorem equation_21_55_unconstrained {r wu ws h x : ℝ} :
    galorZeira_incomeU r wu x < ws + (1 + r) * (x - h) ↔ (2 + r) * wu < ws - (1 + r) * h := by
  unfold galorZeira_incomeU
  constructor <;> intro h <;> nlinarith

/-- Acemoglu, §21.6.2, MS p. 900 (Figure 21.9): under (21.55) and `i > r`, `f < h`. -/
theorem section_21_6_2_f_lt_h {r i wu ws h : ℝ} (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) : galorZeira_f r i wu ws h < h := by
  unfold galorZeira_f
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Bequest of a non-investing agent. -/
def galorZeira_bu (δ r wu x : ℝ) : ℝ := δ * ((1 + r) * (wu + x) + wu)

/-- Bequest of a constrained investing agent. -/
def galorZeira_bs (δ i ws h x : ℝ) : ℝ := δ * (ws + (1 + i) * (x - h))

/-- Bequest of an unconstrained investing agent. -/
def galorZeira_bn (δ r ws h x : ℝ) : ℝ := δ * (ws + (1 + r) * (x - h))

/-- Acemoglu, (21.56), MS p. 900: the wealth dynamics. -/
noncomputable def galorZeira_next (δ r i wu ws h x : ℝ) : ℝ :=
  if x < galorZeira_f r i wu ws h then galorZeira_bu δ r wu x
  else if x < h then galorZeira_bs δ i ws h x else galorZeira_bn δ r ws h x

/-- Acemoglu, (21.56), MS p. 900: under (21.55) and `i > r` the map is
`max b_u (min b_s b_n)`; in particular it is continuous (the branches meet at `f` and `h`). -/
theorem galorZeira_next_eq_max_min {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) (x : ℝ) :
    galorZeira_next δ r i wu ws h x =
      max (galorZeira_bu δ r wu x) (min (galorZeira_bs δ i ws h x) (galorZeira_bn δ r ws h x)) := by
  have hfh := section_21_6_2_f_lt_h hir h55
  have hthr := fun y => section_21_6_2_threshold (wu := wu) (ws := ws) (h := h) (x := y) hir
  unfold galorZeira_next galorZeira_bu galorZeira_bs galorZeira_bn
  unfold galorZeira_incomeU galorZeira_incomeS at hthr
  split_ifs with h1 h2
  · have hlt : ws + (1 + i) * (x - h) < (1 + r) * (wu + x) + wu := by
      by_contra hc; exact absurd ((hthr x).mp (not_lt.mp hc)) (not_le.mpr h1)
    rw [min_eq_left (by nlinarith), max_eq_left (by nlinarith)]
  · have hle := (hthr x).mpr (not_lt.mp h1)
    have k0 : (i - r) * (x - h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have k1 : δ * ((1 + i) * (x - h)) ≤ δ * ((1 + r) * (x - h)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    have k2 : δ * ((1 + r) * (wu + x) + wu) ≤ δ * (ws + (1 + i) * (x - h)) :=
      mul_le_mul_of_nonneg_left hle hδ.le
    rw [min_eq_left (by linarith), max_eq_right k2]
  · have k0 : 0 ≤ (i - r) * (x - h) := mul_nonneg (by linarith) (by linarith)
    have k1 : δ * ((1 + r) * (x - h)) ≤ δ * ((1 + i) * (x - h)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    have k2 : δ * ((1 + r) * (wu + x) + wu) ≤ δ * (ws + (1 + r) * (x - h)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    rw [min_eq_right (by linarith), max_eq_right k2]

theorem galorZeira_next_continuous {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) : Continuous (galorZeira_next δ r i wu ws h) := by
  have : galorZeira_next δ r i wu ws h = fun x =>
      max (galorZeira_bu δ r wu x) (min (galorZeira_bs δ i ws h x) (galorZeira_bn δ r ws h x)) :=
    funext (galorZeira_next_eq_max_min hδ hir h55)
  rw [this]
  unfold galorZeira_bu galorZeira_bs galorZeira_bn
  fun_prop

theorem galorZeira_next_strictMono {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hr : -1 < r) (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) : StrictMono (galorZeira_next δ r i wu ws h) := by
  intro a b hab
  rw [galorZeira_next_eq_max_min hδ hir h55, galorZeira_next_eq_max_min hδ hir h55]
  unfold galorZeira_bu galorZeira_bs galorZeira_bn
  have h1 : 0 < δ * (1 + r) := mul_pos hδ (by linarith)
  have h2 : 0 < δ * (1 + i) := mul_pos hδ (by linarith)
  apply max_lt_max (by nlinarith)
  exact min_lt_min (by nlinarith) (by nlinarith)

/-- Acemoglu, §21.6.2, MS p. 900: the low steady state `x̄_U = δ(2+r) w_u/(1 - δ(1+r))`. -/
noncomputable def galorZeira_xU (δ r wu : ℝ) : ℝ := δ * (2 + r) * wu / (1 - δ * (1 + r))

/-- Acemoglu, §21.6.2, MS p. 900: the high steady state `x̄_S = δ(w_s - (1+r)h)/(1 - δ(1+r))`. -/
noncomputable def galorZeira_xS (δ r ws h : ℝ) : ℝ := δ * (ws - (1 + r) * h) / (1 - δ * (1 + r))

/-- Acemoglu, §21.6.2, MS p. 900: the unstable steady state `x* = δ(w_s - (1+i)h)/(1 - δ(1+i))`
(the fixed point of the steep branch `b_s`). -/
noncomputable def galorZeira_xstar (δ i ws h : ℝ) : ℝ :=
  δ * (ws - (1 + i) * h) / (1 - δ * (1 + i))

/-- `x̄_S > h` exactly when `δ w_s > h` (for `δ(1+r) < 1`). -/
theorem galorZeira_xS_gt_h_iff {δ r ws h : ℝ} (hc : δ * (1 + r) < 1) :
    h < galorZeira_xS δ r ws h ↔ h < δ * ws := by
  unfold galorZeira_xS
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The hypotheses under which (21.56) has the three steady states of Figure 21.9 (survey
error 8). -/
structure GalorZeiraParams (δ r i wu ws h : ℝ) : Prop where
  delta_pos : 0 < δ
  r_gt : -1 < r
  wage_pos : 0 < wu
  assumption_21_55 : (2 + r) * wu < ws - (1 + r) * h
  lending_contracts : δ * (1 + r) < 1
  borrowing_expands : 1 < δ * (1 + i)
  low_below_f : galorZeira_xU δ r wu < galorZeira_f r i wu ws h
  high_above_h : h < galorZeira_xS δ r ws h

theorem GalorZeiraParams.r_lt_i {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) :
    r < i := by
  by_contra hc
  have : δ * (1 + i) ≤ δ * (1 + r) :=
    mul_le_mul_of_nonneg_left (by linarith [not_lt.mp hc]) P.delta_pos.le
  linarith [P.lending_contracts, P.borrowing_expands]

/-- Acemoglu, §21.6.2, MS pp. 900–901 (Figure 21.9): `x̄_U < f < x* < h < x̄_S`, and the three are
steady states of (21.56). -/
theorem section_21_6_2_steady_states {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) :
    galorZeira_xU δ r wu < galorZeira_f r i wu ws h ∧
      galorZeira_f r i wu ws h < galorZeira_xstar δ i ws h ∧ galorZeira_xstar δ i ws h < h ∧
      h < galorZeira_xS δ r ws h ∧
      galorZeira_next δ r i wu ws h (galorZeira_xU δ r wu) = galorZeira_xU δ r wu ∧
      galorZeira_next δ r i wu ws h (galorZeira_xstar δ i ws h) = galorZeira_xstar δ i ws h ∧
      galorZeira_next δ r i wu ws h (galorZeira_xS δ r ws h) = galorZeira_xS δ r ws h := by
  have hir := P.r_lt_i
  have hc := P.lending_contracts
  have he := P.borrowing_expands
  have hδ := P.delta_pos
  have hU := P.low_below_f
  have hS := P.high_above_h
  have hfh := section_21_6_2_f_lt_h hir P.assumption_21_55
  set f := galorZeira_f r i wu ws h with hf
  have hfdef : f * (i - r) = (2 + r) * wu + (1 + i) * h - ws := by
    rw [hf, galorZeira_f, div_mul_cancel₀ _ (by linarith)]
  have hUdef : galorZeira_xU δ r wu * (1 - δ * (1 + r)) = δ * (2 + r) * wu := by
    unfold galorZeira_xU; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hSdef : galorZeira_xS δ r ws h * (1 - δ * (1 + r)) = δ * (ws - (1 + r) * h) := by
    unfold galorZeira_xS; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hstar : galorZeira_xstar δ i ws h * (1 - δ * (1 + i)) = δ * (ws - (1 + i) * h) := by
    unfold galorZeira_xstar; field_simp [show (1 - δ * (1 + i)) ≠ 0 by linarith]
  set xU := galorZeira_xU δ r wu
  set xS := galorZeira_xS δ r ws h
  set xs := galorZeira_xstar δ i ws h
  -- b_s(f) = b_u(f) < f, since f > x̄_U and b_u contracts
  have hbsf : δ * (ws + (1 + i) * (f - h)) < f := by nlinarith
  have hbsh : h < δ * ws := (galorZeira_xS_gt_h_iff hc).mp hS
  have hxs_gt_f : f < xs := by nlinarith
  have hxs_lt_h : xs < h := by nlinarith
  refine ⟨hU, hxs_gt_f, hxs_lt_h, hS, ?_, ?_, ?_⟩
  · rw [galorZeira_next, ite_eq_left hU, galorZeira_bu]; nlinarith
  · rw [galorZeira_next, ite_eq_right (not_lt.mpr hxs_gt_f.le), ite_eq_left hxs_lt_h,
      galorZeira_bs]; nlinarith
  · rw [galorZeira_next, ite_eq_right (by linarith), ite_eq_right (by linarith), galorZeira_bn]
    nlinarith

/-- Acemoglu, §21.6.2, MS p. 901: the position of the map relative to the 45° line. -/
theorem galorZeira_next_sign {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) (x : ℝ) :
    (x < galorZeira_xU δ r wu → x < galorZeira_next δ r i wu ws h x) ∧
      (galorZeira_xU δ r wu < x → x < galorZeira_xstar δ i ws h →
        galorZeira_next δ r i wu ws h x < x) ∧
      (galorZeira_xstar δ i ws h < x → x < galorZeira_xS δ r ws h →
        x < galorZeira_next δ r i wu ws h x) ∧
      (galorZeira_xS δ r ws h < x → galorZeira_next δ r i wu ws h x < x) := by
  obtain ⟨hU, hfx, hxh, hS, -, -, -⟩ := section_21_6_2_steady_states P
  have hc := P.lending_contracts
  have he := P.borrowing_expands
  have hUdef : galorZeira_xU δ r wu * (1 - δ * (1 + r)) = δ * (2 + r) * wu := by
    unfold galorZeira_xU; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hSdef : galorZeira_xS δ r ws h * (1 - δ * (1 + r)) = δ * (ws - (1 + r) * h) := by
    unfold galorZeira_xS; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hstar : galorZeira_xstar δ i ws h * (1 - δ * (1 + i)) = δ * (ws - (1 + i) * h) := by
    unfold galorZeira_xstar; field_simp [show (1 - δ * (1 + i)) ≠ 0 by linarith]
  set f := galorZeira_f r i wu ws h
  set xU := galorZeira_xU δ r wu
  set xS := galorZeira_xS δ r ws h
  set xs := galorZeira_xstar δ i ws h
  unfold galorZeira_next galorZeira_bu galorZeira_bs galorZeira_bn
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [ite_eq_left (by linarith)]; nlinarith
  · split_ifs with ha hb
    · nlinarith
    · nlinarith
    · exact absurd (h2.trans hxh) hb
  · rw [ite_eq_right (by linarith)]
    split_ifs with hb
    · nlinarith
    · nlinarith
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; nlinarith

/-- Acemoglu, §21.6.2, MS p. 901: every dynasty with `x(0) < x*` converges to `x̄_U`. -/
theorem section_21_6_2_low_basin {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    {x : ℕ → ℝ} (hsucc : ∀ t, x (t + 1) = galorZeira_next δ r i wu ws h (x t))
    (h0 : x 0 < galorZeira_xstar δ i ws h) :
    Tendsto x atTop (𝓝 (galorZeira_xU δ r wu)) ∧ ∀ t, x t < galorZeira_xstar δ i ws h := by
  obtain ⟨hU, hfx, _, _, hfixU, hfixs, _⟩ := section_21_6_2_steady_states P
  have hsign := galorZeira_next_sign P
  have hmono := galorZeira_next_strictMono P.delta_pos P.r_gt P.r_lt_i P.assumption_21_55
  have hcont := galorZeira_next_continuous P.delta_pos P.r_lt_i P.assumption_21_55
  set T := galorZeira_next δ r i wu ws h
  set xs := galorZeira_xstar δ i ws h
  set xU := galorZeira_xU δ r wu
  -- reflect about `x*`: `y = x* - x`
  let g : ℝ → ℝ := fun y => xs - T (xs - y)
  have hg_mono : StrictMonoOn g (Ioi 0) := fun a _ b _ hab => by
    simp only [g]; linarith [hmono (show xs - b < xs - a by linarith)]
  have hg_cont : ContinuousOn g (Ioi 0) := by
    exact (continuous_const.sub (hcont.comp (continuous_const.sub continuous_id))).continuousOn
  have hys : 0 < xs - xU := by linarith
  have hgfix : g (xs - xU) = xs - xU := by simp only [g, sub_sub_cancel, hfixU]
  have hbelow : ∀ y, 0 < y → y < xs - xU → y < g y := by
    intro y hy hy2
    have := (hsign (xs - y)).2.1 (by linarith) (by linarith)
    simp only [g]; linarith
  have habove : ∀ y, xs - xU < y → g y < y := by
    intro y hy
    have := (hsign (xs - y)).1 (by linarith)
    simp only [g]; linarith
  let z : ℕ → ℝ := fun t => xs - x t
  have hz0 : 0 < z 0 := by simp only [z]; linarith
  have hzs : ∀ t, z (t + 1) = g (z t) := fun t => by simp only [z, g, hsucc, sub_sub_cancel]
  obtain ⟨hpos, -, -, -, -, hlim⟩ := Solow1956.DiscreteTime.Map.attracting_orbit hg_mono hg_cont
    hys hgfix hbelow habove hz0 hzs
  refine ⟨?_, fun t => by have := hpos t; simp only [z] at this; linarith⟩
  have : Tendsto (fun t => xs - z t) atTop (𝓝 (xs - (xs - xU))) := tendsto_const_nhds.sub hlim
  simpa [z] using this

/-- Acemoglu, §21.6.2, MS p. 901: every dynasty with `x(0) > x*` converges to `x̄_S`. -/
theorem section_21_6_2_high_basin {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    {x : ℕ → ℝ} (hsucc : ∀ t, x (t + 1) = galorZeira_next δ r i wu ws h (x t))
    (h0 : galorZeira_xstar δ i ws h < x 0) :
    Tendsto x atTop (𝓝 (galorZeira_xS δ r ws h)) ∧ ∀ t, galorZeira_xstar δ i ws h < x t := by
  obtain ⟨_, _, hxh, hS, _, hfixs, hfixS⟩ := section_21_6_2_steady_states P
  have hsign := galorZeira_next_sign P
  have hmono := galorZeira_next_strictMono P.delta_pos P.r_gt P.r_lt_i P.assumption_21_55
  have hcont := galorZeira_next_continuous P.delta_pos P.r_lt_i P.assumption_21_55
  set T := galorZeira_next δ r i wu ws h
  set xs := galorZeira_xstar δ i ws h
  set xS := galorZeira_xS δ r ws h
  let g : ℝ → ℝ := fun y => T (xs + y) - xs
  have hg_mono : StrictMonoOn g (Ioi 0) := fun a _ b _ hab => by
    simp only [g]; linarith [hmono (show xs + a < xs + b by linarith)]
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
  have hys : 0 < xS - xs := by linarith
  have hgfix : g (xS - xs) = xS - xs := by simp only [g, add_sub_cancel, hfixS]
  have hbelow : ∀ y, 0 < y → y < xS - xs → y < g y := by
    intro y hy hy2
    have := (hsign (xs + y)).2.2.1 (by linarith) (by linarith)
    simp only [g]; linarith
  have habove : ∀ y, xS - xs < y → g y < y := by
    intro y hy
    have := (hsign (xs + y)).2.2.2 (by linarith)
    simp only [g]; linarith
  let z : ℕ → ℝ := fun t => x t - xs
  have hz0 : 0 < z 0 := by simp only [z]; linarith
  have hzs : ∀ t, z (t + 1) = g (z t) := fun t => by simp only [z, g, hsucc, add_sub_cancel]
  obtain ⟨hpos, -, -, -, -, hlim⟩ := Solow1956.DiscreteTime.Map.attracting_orbit hg_mono hg_cont
    hys hgfix hbelow habove hz0 hzs
  refine ⟨?_, fun t => by have := hpos t; simp only [z] at this; linarith⟩
  have : Tendsto (fun t => z t + xs) atTop (𝓝 ((xS - xs) + xs)) := hlim.add tendsto_const_nhds
  simpa [z] using this

/-- An economy satisfying all the hypotheses: `δ = 1/2`, `r = 0`, `i = 3`, `w_u = 1`, `w_s = 30`,
`h = 10` (`x̄_U = 2`, `f = 4`, `x* = 5`, `x̄_S = 20`). -/
theorem galorZeira_params_instance : GalorZeiraParams (1 / 2) 0 3 1 30 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold galorZeira_xU galorZeira_f; norm_num
  · unfold galorZeira_xS; norm_num

/-- Acemoglu, §21.6.2, MS p. 900: "such an intersection will exist when the borrowing interest
rate, `i`, is large enough" — read as "for large `i` the map has the high steady state", false:
with `δ w_s < h` (here `δ = 1/2`, `r = 0`, `w_u = 1`, `w_s = 15`, `h = 10`, which satisfy (21.55)),
no `x ≥ h` is a steady state for any `i > r`. The high steady state needs `δ w_s > h`
(`galorZeira_xS_gt_h_iff`). -/
theorem section_21_6_2_large_i_printed_false :
    (2 + 0) * (1 : ℝ) < 15 - (1 + 0) * 10 ∧
      ¬ ∃ I : ℝ, ∀ i > I, ∃ x, 10 ≤ x ∧ galorZeira_next (1 / 2) 0 i 1 15 10 x = x := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨I, hI⟩
  obtain ⟨x, hx, hfix⟩ := hI (max I 0 + 1) (by linarith [le_max_left I 0])
  have hi : (0 : ℝ) < max I 0 + 1 := by linarith [le_max_right I 0]
  have hfh := section_21_6_2_f_lt_h (r := 0) (i := max I 0 + 1) (wu := 1) (ws := 15) (h := 10)
    hi (by norm_num)
  rw [galorZeira_next, ite_eq_right (by linarith), ite_eq_right (by linarith), galorZeira_bn]
    at hfix
  linarith

/-- Acemoglu, §21.6.2, MS p. 901 (financial development): when `δ w_s > h` the unstable steady
state `x*` is strictly increasing in the borrowing rate `i`, so a smaller wedge `i - r` shrinks
the basin of the poverty trap. -/
theorem section_21_6_2_xstar_strictMono {δ ws h i i' : ℝ} (hδ : 0 < δ) (hws : h < δ * ws)
    (hi : 1 < δ * (1 + i)) (hii : i < i') :
    galorZeira_xstar δ i ws h < galorZeira_xstar δ i' ws h := by
  have hi' : 1 < δ * (1 + i') := by nlinarith
  unfold galorZeira_xstar
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (δ * (ws - (1 + i') * h)),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (mul_pos hδ (sub_pos.mpr hii)) (sub_pos.mpr hws)]

/-- Acemoglu, Exercise 21.10(3), MS p. 918, poor economy: in the Galor–Zeira model (limits `x̄_U`,
`x̄_S`, threshold `x*`), greater dispersion of a uniform initial wealth distribution raises
long-run average wealth when mean wealth is below `x*`. -/
theorem exercise_21_10_3_poor {δ r i wu ws h x0 ψ ψ' : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    (hpoor : x0 < galorZeira_xstar δ i ws h) (hψ : galorZeira_xstar δ i ws h - x0 ≤ ψ)
    (hψψ : ψ < ψ') :
    noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ (galorZeira_xstar δ i ws h)) <
      noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ' (galorZeira_xstar δ i ws h)) := by
  obtain ⟨hU, hfx, hxh, hS, -⟩ := section_21_6_2_steady_states P
  exact exercise_21_10_poor (by linarith) hpoor hψ hψψ

/-- Acemoglu, Exercise 21.10(3), MS p. 918, rich economy (mean wealth above `x*`). -/
theorem exercise_21_10_3_rich {δ r i wu ws h x0 ψ ψ' : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    (hrich : galorZeira_xstar δ i ws h < x0) (hψ : x0 - galorZeira_xstar δ i ws h ≤ ψ)
    (hψψ : ψ < ψ') :
    noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ' (galorZeira_xstar δ i ws h)) <
      noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ (galorZeira_xstar δ i ws h)) := by
  obtain ⟨hU, hfx, hxh, hS, -⟩ := section_21_6_2_steady_states P
  exact exercise_21_10_rich (by linarith) hrich hψ hψψ

/-- Exercise 21.11: wealth dynamics when the unskilled wage is `w_u + ε`. With the
risk-neutral utility (21.68) the investment decision compares expected incomes, so the
threshold stays at `f`; the bequest of a non-investor is `b_u(x) + δ(2+r)ε`. -/
noncomputable def galorZeira_noisyNext (δ r i wu ws h ε x : ℝ) : ℝ :=
  if x < galorZeira_f r i wu ws h then galorZeira_bu δ r wu x + δ * (2 + r) * ε
  else galorZeira_next δ r i wu ws h x

theorem galorZeira_noisyNext_close {δ r i wu ws h ε : ℝ} (hδ : 0 < δ) (hr : -1 < r) (x : ℝ) :
    |galorZeira_noisyNext δ r i wu ws h ε x - galorZeira_next δ r i wu ws h x| ≤
      δ * (2 + r) * |ε| := by
  unfold galorZeira_noisyNext
  split_ifs with hx
  · rw [galorZeira_next, ite_eq_left hx, add_sub_cancel_left, abs_mul,
      abs_of_pos (mul_pos hδ (by linarith))]
  · rw [sub_self, abs_zero]
    exact mul_nonneg (mul_pos hδ (by linarith)).le (abs_nonneg _)

/-- Acemoglu, Exercise 21.11(1), MS p. 918: with wage shocks in `[-ψ, ψ]` and `ψ` small enough,
the two traps survive: dynasties starting at or below `a = (x̄_U + f)/2` never invest, and those
starting at or above `b = (h + x̄_S)/2` always invest, whatever the realised shocks. -/
theorem exercise_21_11_1 {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) :
    ∃ ψbar > 0, ∀ ψ, ψ < ψbar → ∀ (ε : ℕ → ℝ), (∀ t, |ε t| ≤ ψ) →
      ∀ x : ℕ → ℝ, (∀ t, x (t + 1) = galorZeira_noisyNext δ r i wu ws h (ε t) (x t)) →
        (x 0 ≤ (galorZeira_xU δ r wu + galorZeira_f r i wu ws h) / 2 →
          ∀ t, x t < galorZeira_f r i wu ws h) ∧
        (h + galorZeira_xS δ r ws h ≤ 2 * x 0 → ∀ t, h < x t) := by
  obtain ⟨hU, hfx, hxh, hS, -⟩ := section_21_6_2_steady_states P
  have hsign := galorZeira_next_sign P
  have hmono := galorZeira_next_strictMono P.delta_pos P.r_gt P.r_lt_i P.assumption_21_55
  set T := galorZeira_next δ r i wu ws h
  set a := (galorZeira_xU δ r wu + galorZeira_f r i wu ws h) / 2
  set b := (h + galorZeira_xS δ r ws h) / 2
  have hκ : 0 < δ * (2 + r) := mul_pos P.delta_pos (by linarith [P.r_gt])
  have hTa : T a < a := (hsign a).2.1 (by simp only [a]; linarith) (by simp only [a]; linarith)
  have hTb : b < T b := (hsign b).2.2.1 (by simp only [b]; linarith) (by simp only [b]; linarith)
  refine ⟨min (a - T a) (T b - b) / (δ * (2 + r)),
    div_pos (lt_min (by linarith) (by linarith)) hκ, fun ψ hψ ε hε x hx => ⟨?_, ?_⟩⟩
  · have hψ' : δ * (2 + r) * ψ < a - T a := by
      have := (lt_div_iff₀ hκ).mp hψ; nlinarith [min_le_left (a - T a) (T b - b)]
    intro h0
    have hall : ∀ t, x t ≤ a := by
      intro t
      induction t with
      | zero => exact h0
      | succ n ih =>
        rw [hx]
        have hc := (abs_le.mp (galorZeira_noisyNext_close (ε := ε n) (i := i) (wu := wu)
          (ws := ws) (h := h) P.delta_pos P.r_gt (x n))).2
        have hm : T (x n) ≤ T a := hmono.monotone ih
        have he : δ * (2 + r) * |ε n| ≤ δ * (2 + r) * ψ :=
          mul_le_mul_of_nonneg_left (hε n) hκ.le
        linarith
    exact fun t => (hall t).trans_lt (by simp only [a]; linarith)
  · have hψ' : δ * (2 + r) * ψ < T b - b := by
      have := (lt_div_iff₀ hκ).mp hψ; nlinarith [min_le_right (a - T a) (T b - b)]
    intro h0
    have hall : ∀ t, b ≤ x t := by
      intro t
      induction t with
      | zero => simp only [b]; linarith
      | succ n ih =>
        rw [hx]
        have hc := (abs_le.mp (galorZeira_noisyNext_close (ε := ε n) (i := i) (wu := wu)
          (ws := ws) (h := h) P.delta_pos P.r_gt (x n))).1
        have hm : T b ≤ T (x n) := hmono.monotone ih
        have he : δ * (2 + r) * |ε n| ≤ δ * (2 + r) * ψ :=
          mul_le_mul_of_nonneg_left (hε n) hκ.le
        linarith
    exact fun t => (show h < b by simp only [b]; linarith).trans_le (hall t)

/-- Acemoglu, Exercise 21.11(2), MS p. 919, deterministic core (partial): if shocks are unbounded
above, from any wealth `x < f` some shock value lifts next-period wealth to at least `h`. -/
theorem exercise_21_11_2_reach {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hr : -1 < r) (x : ℝ) :
    ∃ ε0 : ℝ, ∀ ε ≥ ε0, x < galorZeira_f r i wu ws h →
      h ≤ galorZeira_noisyNext δ r i wu ws h ε x := by
  have hκ : 0 < δ * (2 + r) := mul_pos hδ (by linarith)
  refine ⟨(h - galorZeira_bu δ r wu x) / (δ * (2 + r)), fun ε hε hx => ?_⟩
  rw [galorZeira_noisyNext, ite_eq_left hx]
  have := (div_le_iff₀ hκ).mp hε
  linarith

/-- Acemoglu, Exercise 21.11(2), MS p. 919 (partial): skilled dynasties face no shock, and when
`δ w_s > h` the region `x ≥ h` is absorbing, so a dynasty that once reaches `h` stays skilled. -/
theorem exercise_21_11_2_absorbing {δ r i wu ws h ε x : ℝ} (hδ : 0 < δ) (hr : -1 < r)
    (hir : r < i) (h55 : (2 + r) * wu < ws - (1 + r) * h) (hws : h < δ * ws) (hx : h ≤ x) :
    h < galorZeira_noisyNext δ r i wu ws h ε x := by
  have hfh := section_21_6_2_f_lt_h hir h55
  rw [galorZeira_noisyNext, ite_eq_right (by linarith), galorZeira_next, ite_eq_right (by linarith),
    ite_eq_right (by linarith), galorZeira_bn]
  have : 0 ≤ δ * ((1 + r) * (x - h)) := mul_nonneg hδ.le (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- Acemoglu, Exercise 21.11(3), MS p. 919: with (21.68) the indirect utility is income itself,
`(1-δ)^{-(1-δ)} δ^{-δ} ((1-δ) y)^{1-δ} (δ y)^δ = y`, so investment under wage risk compares
expected incomes (risk neutrality), which keeps the threshold `f`. -/
theorem exercise_21_11_3 {δ y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (((1 - δ) * y) ^ (1 - δ) * (δ * y) ^ δ) = y := by
  have h1δ : 0 < 1 - δ := by linarith
  rw [Real.mul_rpow h1δ.le hy.le, Real.mul_rpow hδ0.le hy.le, Real.rpow_neg h1δ.le,
    Real.rpow_neg hδ0.le]
  have hy' : y ^ (1 - δ) * y ^ δ = y := by
    rw [← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]
  have ha : 0 < (1 - δ) ^ (1 - δ) := by positivity
  have hb : 0 < δ ^ δ := by positivity
  calc ((1 - δ) ^ (1 - δ))⁻¹ * (δ ^ δ)⁻¹ * ((1 - δ) ^ (1 - δ) * y ^ (1 - δ) * (δ ^ δ * y ^ δ))
      = y ^ (1 - δ) * y ^ δ := by field_simp
    _ = y := hy'

/-- Acemoglu, Exercise 21.12(1), MS p. 919: with monitoring cost `m` per unit lent and Bertrand
competition, a monitored loan of size `L > 0` makes zero profit iff `i = r + m`; an unmonitored
loan is never repaid and loses `(1+r) L`. Hence `i > r` iff `m > 0`. -/
theorem exercise_21_12_1 {r m i L : ℝ} (hr : -1 < r) (hL : 0 < L) :
    ((1 + i) * L - (1 + r) * L - m * L = 0 ↔ i = r + m) ∧ 0 - (1 + r) * L < 0 ∧
      (i = r + m → (r < i ↔ 0 < m)) := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; ring⟩, by nlinarith, fun h => by rw [h]; constructor <;>
    intro <;> linarith⟩
  have : (i - r - m) * L = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · linarith

/-- Acemoglu, Exercise 21.12(2), MS p. 919: with a fixed monitoring cost `M`, zero profit on a loan
of `h - x > 0` gives `i = r + M/(h - x)` (the book writes `x - h`, the negative of the loan); the
constrained investor's income is `w_s - (1+r)(h - x) - M`, so investing beats not investing iff
`w_s - (1+r) h - M ≥ (2+r) w_u`, a condition independent of wealth `x`. -/
theorem exercise_21_12_2 {r M i h x wu ws : ℝ} (hx : x < h) :
    ((1 + i) * (h - x) - (1 + r) * (h - x) - M = 0 ↔ i = r + M / (h - x)) ∧
      (i = r + M / (h - x) →
        (galorZeira_incomeU r wu x ≤ galorZeira_incomeS i ws h x ↔
          (2 + r) * wu ≤ ws - (1 + r) * h - M)) := by
  have hL : 0 < h - x := by linarith
  refine ⟨⟨fun hz => ?_, fun hi => ?_⟩, fun hi => ?_⟩
  · field_simp; linarith
  · rw [hi]; field_simp; ring
  · unfold galorZeira_incomeU galorZeira_incomeS
    rw [hi]
    have : (1 + (r + M / (h - x))) * (x - h) = (1 + r) * (x - h) - M := by field_simp; ring
    rw [this]
    constructor <;> intro <;> linarith

/-- Acemoglu, Exercise 21.12(3), MS p. 919: if a defaulter keeps his income `w_s` but is caught with
probability `p` and loses a fraction `λ`, repaying a loan `h - x` at rate `r` is incentive
compatible iff `(1+r)(h - x) ≤ p λ w_s`, i.e. iff wealth is at least `h - pλw_s/(1+r)`: borrowing is
rationed at the lending rate instead of priced by a wedge. -/
theorem exercise_21_12_3 {r p lam ws h x : ℝ} (hr : -1 < r) :
    ((1 - p) * ws + p * (1 - lam) * ws ≤ ws - (1 + r) * (h - x) ↔
        (1 + r) * (h - x) ≤ p * lam * ws) ∧
      ((1 + r) * (h - x) ≤ p * lam * ws ↔ h - p * lam * ws / (1 + r) ≤ x) := by
  refine ⟨by constructor <;> intro <;> nlinarith, ?_⟩
  rw [show h - p * lam * ws / (1 + r) ≤ x ↔ h - x ≤ p * lam * ws / (1 + r) by
    constructor <;> intro <;> linarith, le_div_iff₀ (by linarith), mul_comm (h - x)]

end GalorZeira

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Banerjee–Newman occupational choice (Acemoglu, Exercise 21.13)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, Exercise 21.13 (MS pp. 919–921).
Preferences `(1-δ)^{-(1-δ)} δ^{-δ} c^{1-δ} b^δ - z`, subsistence return `r̂ < 1/δ`, project return
`r̄ > r̂`, investment `I` (self-employment) or `μ I` with `μ` workers (entrepreneurship).

* (1) `exercise_21_13_1`: the indirect utility is income minus effort, with bequest `δ y`;
  `exercise_21_13_1_reservation`: nobody works for a wage below `1`.
* (2) `exercise_21_13_2`: the two sides of the assumption are the private gains from
  entrepreneurship and self-employment over subsistence at wage `1`; it implies `v̄ > 1`.
* (4) `exercise_21_13_4`: self-employment is preferred to entrepreneurship iff `v > v̄`.
* (5)–(6) the demand and supply correspondences `banerjeeNewman_demand`,
  `banerjeeNewman_supply`; (7) `exercise_21_13_7` (excess supply: the unique market-clearing wage
  is `1`); (8) `exercise_21_13_8` (excess demand: the unique market-clearing wage is `v̄`).
* (9)–(10) `exercise_21_13_10`: the steady-state wealths `w_w(v) = δv/(1-δr̂)`,
  `w_se = δ(r̄-r̂)I/(1-δr̂)`, `w_e(v) = δ(r̄μI - r̂μI - μv)/(1-δr̂)`, global convergence of each
  bequest map, and `w_e` decreasing in `v` (so with `w_w(1) < w*` and `w_e(v̄) > w**` workers stay
  workers while entrepreneurs stay entrepreneurs at `v = 1`): `exercise_21_13_10_trap`.
* (3), (11), (12): discussion; not formalised (see the notes).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section BanerjeeNewman

/-- Acemoglu, Exercise 21.13(1) and (9), MS pp. 920–921: with `c + b ≤ y`, `y > 0`, the utility
`(1-δ)^{-(1-δ)} δ^{-δ} c^{1-δ} b^δ - z` is at most `y - z`, attained at `b = δ y`. -/
theorem exercise_21_13_1 {δ y z c b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hcb : c + b ≤ y) :
    (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (c ^ (1 - δ) * b ^ δ) - z ≤ y - z ∧
      (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (((1 - δ) * y) ^ (1 - δ) * (δ * y) ^ δ) - z = y - z := by
  have h1δ : 0 < 1 - δ := by linarith
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - δ) (w₂ := δ)
    (p₁ := c / (1 - δ)) (p₂ := b / δ) h1δ.le hδ0.le (by positivity) (by positivity) (by ring)
  have hsum : (1 - δ) * (c / (1 - δ)) + δ * (b / δ) = c + b := by field_simp
  rw [hsum, Real.div_rpow hc h1δ.le, Real.div_rpow hb hδ0.le] at key
  have hlhs : (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (c ^ (1 - δ) * b ^ δ) =
      c ^ (1 - δ) / (1 - δ) ^ (1 - δ) * (b ^ δ / δ ^ δ) := by
    rw [Real.rpow_neg h1δ.le, Real.rpow_neg hδ0.le]; field_simp
  have heq : (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (((1 - δ) * y) ^ (1 - δ) * (δ * y) ^ δ) = y := by
    rw [Real.mul_rpow h1δ.le hy.le, Real.mul_rpow hδ0.le hy.le, Real.rpow_neg h1δ.le,
      Real.rpow_neg hδ0.le]
    have hy' : y ^ (1 - δ) * y ^ δ = y := by
      rw [← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]
    have ha : 0 < (1 - δ) ^ (1 - δ) := by positivity
    have hb' : 0 < δ ^ δ := by positivity
    calc ((1 - δ) ^ (1 - δ))⁻¹ * (δ ^ δ)⁻¹ * ((1 - δ) ^ (1 - δ) * y ^ (1 - δ) * (δ ^ δ * y ^ δ))
        = y ^ (1 - δ) * y ^ δ := by field_simp
      _ = y := hy'
  exact ⟨by rw [hlhs]; linarith, by rw [heq]⟩

/-- Acemoglu, Exercise 21.13(1), MS p. 920: working for wage `v` (effort cost `1`) beats
subsistence only if `v ≥ 1`. -/
theorem exercise_21_13_1_reservation {rhat w v : ℝ} :
    rhat * w ≤ rhat * w + v - 1 ↔ 1 ≤ v := by
  constructor <;> intro <;> linarith

/-- The threshold wage `v̄ = (μ-1)(r̄-r̂)I/μ` of Exercise 21.13(4). -/
noncomputable def banerjeeNewman_vbar (μ rbar rhat I : ℝ) : ℝ := (μ - 1) / μ * (rbar - rhat) * I

/-- Acemoglu, Exercise 21.13(2), MS p. 920: at the minimum wage `1`, the gains over subsistence of
entrepreneurship and self-employment are `μ[I(r̄-r̂) - 1] - 1` and `I(r̄-r̂) - 1`; the assumption
`μ[I(r̄-r̂) - 1] - 1 > I(r̄-r̂) - 1 > 0` says both occupations are profitable and entrepreneurship
the more so, and it implies `v̄ > 1`. -/
theorem exercise_21_13_2 {μ rbar rhat I w : ℝ} (hμ : 0 < μ)
    (hA : μ * (I * (rbar - rhat) - 1) - 1 > I * (rbar - rhat) - 1)
    (hB : I * (rbar - rhat) - 1 > 0) :
    (rbar * μ * I + rhat * (w - μ * I) - μ * 1 - 1) - rhat * w = μ * (I * (rbar - rhat) - 1) - 1 ∧
      (rbar * I + rhat * (w - I) - 1) - rhat * w = I * (rbar - rhat) - 1 ∧
      1 < banerjeeNewman_vbar μ rbar rhat I ∧
      banerjeeNewman_vbar μ rbar rhat I < (rbar - rhat) * I := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · unfold banerjeeNewman_vbar
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hμ]
    nlinarith
  · unfold banerjeeNewman_vbar
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hμ]
    nlinarith

/-- Acemoglu, Exercise 21.13(4), MS p. 920: self-employment (`r̄ I + r̂(w - I) - 1`) is strictly
preferred to entrepreneurship (`r̄ μ I + r̂(w - μ I) - μ v - 1`) iff `v > v̄`. -/
theorem exercise_21_13_4 {μ rbar rhat I w v : ℝ} (hμ : 0 < μ) :
    rbar * μ * I + rhat * (w - μ * I) - μ * v - 1 < rbar * I + rhat * (w - I) - 1 ↔
      banerjeeNewman_vbar μ rbar rhat I < v := by
  unfold banerjeeNewman_vbar
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hμ]
  constructor <;> intro <;> nlinarith

/-- Acemoglu, Exercise 21.13(5), MS p. 920: labour demand, with `D = μ(1 - G_t(w**))`. -/
def banerjeeNewman_demand (vbar D v : ℝ) : Set ℝ :=
  if vbar < v then {0} else if v = vbar then Icc 0 D else {D}

/-- Acemoglu, Exercise 21.13(6), MS p. 920: labour supply, with `S = G_t(w*)` and `ṽ = (r̄-r̂)I`. -/
def banerjeeNewman_supply (vtilde S v : ℝ) : Set ℝ :=
  if v < 1 then {0} else if v = 1 then Icc 0 S else if v < vtilde then {S}
  else if v = vtilde then Icc S 1 else {1}

/-- Acemoglu, Exercise 21.13(7), MS p. 920: with `1 < v̄ < ṽ`, positive demand `D` and excess
supply `G_t(w*) > μ(1 - G_t(w**))`, the only wage at which supply meets demand is `v = 1`. -/
theorem exercise_21_13_7 {vbar vtilde S D : ℝ} (h1 : 1 < vbar) (h2 : vbar < vtilde)
    (hD : 0 < D) (hS1 : S ≤ 1) (hex : D < S) (v : ℝ) :
    (∃ q, q ∈ banerjeeNewman_supply vtilde S v ∧ q ∈ banerjeeNewman_demand vbar D v) ↔ v = 1 := by
  unfold banerjeeNewman_supply banerjeeNewman_demand
  constructor
  · rintro ⟨q, hq1, hq2⟩
    by_contra hv
    split_ifs at hq1 hq2 <;> simp_all <;> linarith
  · rintro rfl
    refine ⟨D, ?_, ?_⟩
    · rw [ite_eq_right (lt_irrefl 1), ite_eq_left rfl]; exact ⟨hD.le, hex.le⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl

/-- Acemoglu, Exercise 21.13(8), MS p. 921: with `1 < v̄ < ṽ` and excess demand
`0 < G_t(w*) < μ(1 - G_t(w**))`, the only market-clearing wage is `v = v̄`. -/
theorem exercise_21_13_8 {vbar vtilde S D : ℝ} (h1 : 1 < vbar) (h2 : vbar < vtilde)
    (hS : 0 < S) (hex : S < D) (v : ℝ) :
    (∃ q, q ∈ banerjeeNewman_supply vtilde S v ∧ q ∈ banerjeeNewman_demand vbar D v) ↔
      v = vbar := by
  unfold banerjeeNewman_supply banerjeeNewman_demand
  constructor
  · rintro ⟨q, hq1, hq2⟩
    by_contra hv
    split_ifs at hq1 hq2 <;> simp_all <;> linarith
  · rintro rfl
    refine ⟨S, ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]; rfl
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact ⟨hS.le, hex.le⟩

/-- Acemoglu, Exercise 21.13(10), MS p. 921: steady-state wealth of a worker. -/
noncomputable def banerjeeNewman_ww (δ rhat v : ℝ) : ℝ := δ * v / (1 - δ * rhat)

/-- Steady-state wealth of a self-employed agent. -/
noncomputable def banerjeeNewman_wse (δ rhat rbar I : ℝ) : ℝ :=
  δ * (rbar - rhat) * I / (1 - δ * rhat)

/-- Steady-state wealth of an entrepreneur. -/
noncomputable def banerjeeNewman_we (δ rhat rbar μ I v : ℝ) : ℝ :=
  δ * (rbar * μ * I - rhat * μ * I - μ * v) / (1 - δ * rhat)

/-- Acemoglu, Exercise 21.13(9)–(10), MS p. 921: with `0 ≤ δ r̂ < 1` the bequest maps
`w ↦ δ(r̂w + v)`, `w ↦ δ(r̄I + r̂(w - I))`, `w ↦ δ(r̄μI + r̂(w - μI) - μv)` have the fixed points
`w_w(v)`, `w_se`, `w_e(v)`, and every wealth path converges to them. -/
theorem exercise_21_13_10 {δ rhat rbar μ I v : ℝ} (h0 : 0 ≤ δ * rhat) (h1 : δ * rhat < 1)
    {ww wse we : ℕ → ℝ} (hww : ∀ t, ww (t + 1) = δ * (rhat * ww t + v))
    (hwse : ∀ t, wse (t + 1) = δ * (rbar * I + rhat * (wse t - I)))
    (hwe : ∀ t, we (t + 1) = δ * (rbar * μ * I + rhat * (we t - μ * I) - μ * v)) :
    Tendsto ww atTop (𝓝 (banerjeeNewman_ww δ rhat v)) ∧
      Tendsto wse atTop (𝓝 (banerjeeNewman_wse δ rhat rbar I)) ∧
      Tendsto we atTop (𝓝 (banerjeeNewman_we δ rhat rbar μ I v)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact benabou_affine_forced_tendsto (u := fun _ => δ * v) h0 h1 tendsto_const_nhds
      (fun t => by rw [hww]; ring)
  · have := benabou_affine_forced_tendsto (x := wse) (u := fun _ => δ * (rbar - rhat) * I) h0 h1
      tendsto_const_nhds (fun t => by rw [hwse]; ring)
    exact this
  · have := benabou_affine_forced_tendsto (x := we)
      (u := fun _ => δ * (rbar * μ * I - rhat * μ * I - μ * v)) h0 h1 tendsto_const_nhds
      (fun t => by rw [hwe]; ring)
    exact this

/-- Acemoglu, Exercise 21.13(10), MS p. 921: `w_e(v)` is decreasing in the wage, so if
`w_e(v̄) > w**` entrepreneurs at the wage `1 < v̄` also end above `w**` (they stay entrepreneurs),
while if `w_w(1) < w*` workers' wealth converges below the self-employment threshold. -/
theorem exercise_21_13_10_trap {δ rhat rbar μ I wstar wstar2 vbar : ℝ} (hδ : 0 < δ)
    (hμ : 0 < μ) (h1 : δ * rhat < 1) (hv : 1 < vbar)
    (hww : banerjeeNewman_ww δ rhat 1 < wstar)
    (hwe : wstar2 < banerjeeNewman_we δ rhat rbar μ I vbar) :
    banerjeeNewman_we δ rhat rbar μ I vbar < banerjeeNewman_we δ rhat rbar μ I 1 ∧
      wstar2 < banerjeeNewman_we δ rhat rbar μ I 1 ∧ banerjeeNewman_ww δ rhat 1 < wstar := by
  have hlt : banerjeeNewman_we δ rhat rbar μ I vbar < banerjeeNewman_we δ rhat rbar μ I 1 := by
    unfold banerjeeNewman_we
    apply div_lt_div_of_pos_right _ (by linarith)
    nlinarith [mul_pos hδ hμ]
  exact ⟨hlt, hwe.trans hlt, hww⟩

end BanerjeeNewman

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Random matching of human and physical capital (Acemoglu, Exercise 21.18, part 2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, Exercise 21.18 (MS pp. 921–923),
after Acemoglu (1997b). Firms choose capital `k` at unit cost `R` before matching randomly with a
worker drawn from `μ_t`; output `A k^α h^{1-α}`; the wage is the printed bargaining formula.

Part (2), for the case without firing (`η < η*`; the threshold `η*` itself is not derived here):

* `exercise_21_18_2_profit`: expected profit is `(1-β²) A H̄ k^α - β(1-β) A H̄ K̄ - R k`, with
  `H̄ = ∫ h^{1-α} dμ` and `K̄ = ∫ k^α dν`.
* `exercise_21_18_2_optimal_k`: the unique maximiser is `k* = (α(1-β²) A H̄/R)^{1/(1-α)}`, the same
  for all firms (general lemma `acemogluMatching_power_argmax`, via Bernoulli's inequality).
* `exercise_21_18_2_output_mono`: output `A k*^α H̄` is strictly increasing in `H̄`, and
  `exercise_21_18_2_spread`: a mean-preserving two-point spread strictly lowers `H̄` (strict
  concavity of `h^{1-α}`), hence output.

Parts (1), (3)–(6) are not formalised (Nash-bargaining derivation, the two-group dynamics of
`φ(t)` and the threshold `φ̄`, discussion).
-/

namespace Acemoglu.DevelopmentTraps

open Set MeasureTheory

section HumanCapitalMatching

/-- For `c, R > 0` and `0 < α < 1`, `k ↦ c k^α - R k` on `[0, ∞)` has the unique maximiser
`k* = (α c/R)^{1/(1-α)}`. -/
theorem acemogluMatching_power_argmax {c R α : ℝ} (hc : 0 < c) (hR : 0 < R) (hα0 : 0 < α)
    (hα1 : α < 1) {k : ℝ} (hk : 0 ≤ k) (hne : k ≠ (α * c / R) ^ (1 / (1 - α))) :
    c * k ^ α - R * k <
      c * ((α * c / R) ^ (1 / (1 - α))) ^ α - R * (α * c / R) ^ (1 / (1 - α)) := by
  set ks := (α * c / R) ^ (1 / (1 - α)) with hks
  have hb : 0 < α * c / R := by positivity
  have hkspos : 0 < ks := Real.rpow_pos_of_pos hb _
  have h1α : (1 - α) ≠ 0 := by linarith
  -- first-order condition: `α c k*^α = R k*`
  have hpow : ks ^ (1 - α) = α * c / R := by
    rw [hks, ← Real.rpow_mul hb.le, one_div_mul_cancel h1α, Real.rpow_one]
  have hsplit : ks ^ α * ks ^ (1 - α) = ks := by
    rw [← Real.rpow_add hkspos, add_sub_cancel, Real.rpow_one]
  have hfoc : α * c * ks ^ α = R * ks := by
    calc α * c * ks ^ α = R * (ks ^ α * (α * c / R)) := by field_simp
      _ = R * ks := by rw [← hpow, hsplit]
  set s := k / ks - 1 with hs
  have hs1 : -1 ≤ s := by rw [hs]; have := div_nonneg hk hkspos.le; linarith
  have hs0 : s ≠ 0 := by
    rw [hs, sub_ne_zero]; intro h; exact hne ((div_eq_one_iff_eq hkspos.ne').mp h)
  have hkeq : k = ks * (1 + s) := by rw [hs]; field_simp; ring
  have hber := rpow_one_add_lt_one_add_mul_self hs1 hs0 hα0 hα1
  have hkα : k ^ α = ks ^ α * (1 + s) ^ α := by
    rw [hkeq, Real.mul_rpow hkspos.le (by linarith)]
  have hlt : c * k ^ α < c * (ks ^ α * (1 + α * s)) := by
    rw [hkα]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hber (Real.rpow_pos_of_pos hkspos _)) hc
  have : c * (ks ^ α * (1 + α * s)) - R * k = c * ks ^ α - R * ks := by
    rw [hkeq]; linear_combination s * hfoc
  linarith

/-- Acemoglu, Exercise 21.18(2), MS p. 922: with the printed wage
`w = βAk^αh^{1-α} - β(1-β)Ak^αH̄ + β(1-β)Ah^{1-α}K̄`, a firm with capital `k` matched with a random
worker from `μ` (a probability measure, `h^{1-α}` integrable with integral `H̄`) has expected profit
`(1-β²) A H̄ k^α - β(1-β) A H̄ K̄ - R k`. -/
theorem exercise_21_18_2_profit {μ : Measure ℝ} [IsProbabilityMeasure μ] {α β A R k Kbar : ℝ}
    (hint : Integrable (fun h : ℝ => h ^ (1 - α)) μ) :
    (∫ h, (A * k ^ α * h ^ (1 - α) - (β * A * k ^ α * h ^ (1 - α) -
        β * (1 - β) * A * k ^ α * (∫ h', h' ^ (1 - α) ∂μ) +
        β * (1 - β) * A * h ^ (1 - α) * Kbar)) ∂μ) - R * k =
      (1 - β ^ 2) * A * (∫ h, h ^ (1 - α) ∂μ) * k ^ α -
        β * (1 - β) * A * (∫ h, h ^ (1 - α) ∂μ) * Kbar - R * k := by
  set H := ∫ h, h ^ (1 - α) ∂μ with hH
  have hfun : (fun h : ℝ => A * k ^ α * h ^ (1 - α) - (β * A * k ^ α * h ^ (1 - α) -
      β * (1 - β) * A * k ^ α * H + β * (1 - β) * A * h ^ (1 - α) * Kbar)) =
      fun h => ((1 - β) * A * k ^ α - β * (1 - β) * A * Kbar) * h ^ (1 - α) +
        β * (1 - β) * A * k ^ α * H := by
    funext h; ring
  rw [hfun, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← hH]
  ring

/-- Acemoglu, Exercise 21.18(2), MS p. 922: every firm's optimal capital is
`k* = (α(1-β²) A H̄/R)^{1/(1-α)}` (the `K̄` term does not depend on the firm's own `k`). -/
theorem exercise_21_18_2_optimal_k {α β A R Hbar Kbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hA : 0 < A) (hR : 0 < R) (hH : 0 < Hbar) {k : ℝ} (hk : 0 ≤ k)
    (hne : k ≠ (α * ((1 - β ^ 2) * A * Hbar) / R) ^ (1 / (1 - α))) :
    (1 - β ^ 2) * A * Hbar * k ^ α - β * (1 - β) * A * Hbar * Kbar - R * k <
      (1 - β ^ 2) * A * Hbar * ((α * ((1 - β ^ 2) * A * Hbar) / R) ^ (1 / (1 - α))) ^ α -
        β * (1 - β) * A * Hbar * Kbar - R * (α * ((1 - β ^ 2) * A * Hbar) / R) ^ (1 / (1 - α)) := by
  have hc : 0 < (1 - β ^ 2) * A * Hbar := by
    have : 0 < 1 - β ^ 2 := by nlinarith
    positivity
  have := acemogluMatching_power_argmax hc hR hα0 hα1 hk hne
  linarith

/-- Acemoglu, Exercise 21.18(2), MS p. 922: aggregate output `A k*^α H̄` with
`k* = (α(1-β²)AH̄/R)^{1/(1-α)}` is strictly increasing in `H̄ > 0`. -/
theorem exercise_21_18_2_output_mono {α β A R H H' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hA : 0 < A) (hR : 0 < R) (hH : 0 < H) (hHH : H < H') :
    A * ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α * H <
      A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α * H' := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  have hx : 0 < α * ((1 - β ^ 2) * A * H) / R := by positivity
  have hxx : α * ((1 - β ^ 2) * A * H) / R < α * ((1 - β ^ 2) * A * H') / R := by
    apply div_lt_div_of_pos_right _ hR
    apply mul_lt_mul_of_pos_left _ hα0
    exact mul_lt_mul_of_pos_left hHH (by positivity)
  have h1 : (α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α)) <
      (α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α)) :=
    Real.rpow_lt_rpow hx.le hxx (by have : 0 < 1 - α := by linarith
                                    positivity)
  have h2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hx _).le h1 hα0
  have h3 : 0 < ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α := by positivity
  have : A * ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α <
      A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α :=
    mul_lt_mul_of_pos_left h2 hA
  calc A * ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α * H
      < A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α * H :=
        mul_lt_mul_of_pos_right this hH
    _ < A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α * H' :=
        mul_lt_mul_of_pos_left hHH
          (mul_pos hA (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hx.trans hxx) _) _))

/-- Acemoglu, Exercise 21.18(2), MS p. 922: a mean-preserving spread of a worker's human capital
`h` into `h ± d` (`0 < d ≤ h`) strictly lowers `H̄`, the mean of `h^{1-α}`. -/
theorem exercise_21_18_2_spread {α h d : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 < d)
    (hdh : d ≤ h) :
    1 / 2 * (h - d) ^ (1 - α) + 1 / 2 * (h + d) ^ (1 - α) < h ^ (1 - α) := by
  have hc := Real.strictConcaveOn_rpow (p := 1 - α) (by linarith) (by linarith)
  have := hc.2 (mem_Ici.mpr (show (0 : ℝ) ≤ h - d by linarith))
    (mem_Ici.mpr (show (0 : ℝ) ≤ h + d by linarith)) (ne_of_lt (by linarith))
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  have hmid : 1 / 2 * (h - d) + 1 / 2 * (h + d) = h := by ring
  rw [hmid] at this
  exact this

end HumanCapitalMatching

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# A reduced-form model of development and structural change (Acemoglu §21.7, Exercise 21.19)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, Section 21.7 (MS pp. 907–912) and
Exercise 21.19 (MS p. 923). Output `y = f(k, x)` (21.65) depends on capital `k` and a social
variable `x`; `ẋ = g(k, x)` (21.66) with `g_k > 0 > g_x`; `k̇ = s f(k, x) - δ k` (21.67).

* `section_21_7_average_product`: strict concavity in `k` and `f(0, x) ≥ 0` give
  `f_k(k, x) < f(k, x)/k` (MS p. 909); without `f(0, x) ≥ 0` this fails:
  `section_21_7_average_product_printed_false` (`f = √k - 1`; survey error 10).
* `exercise_21_19_1`: the `k̇ = 0` locus is upward sloping when `f_x > 0` (implicit slope
  `(δ - s f_k)/(s f_x) > 0`); `section_21_7_xdot_locus_slope`: the `ẋ = 0` locus has slope
  `-g_k/g_x > 0`. (Exercise 21.19(1) cites (21.66) for the `k̇ = 0` locus; it is (21.67).)
* Local stability. `unifiedTrap_local_stability`: a planar steady state whose Jacobian has negative
  trace and positive determinant is locally asymptotically stable (proved with the quadratic
  Lyapunov function `V = det·|y|² + |Jy|²`, no eigenvalue theory; helper
  `unifiedTrap_lyapunov_decay`). `exercise_21_19_2`: at a steady state with
  `s f_x g_k < (δ - s f_k)(-g_x)` ("`f_x` small") the system is locally stable.
* `exercise_21_19_3_unique`: if along the `ẋ = 0` locus `x = φ(k)`,
  `f_x φ' < f/k - f_k` (a bound on `f_x`), there is at most one steady state.
* Global stability. `section_21_7_global_stability_fx_zero` (Figure 21.10): with `f_x ≡ 0`, `g`
  uniformly mean-reverting and Lipschitz in `k`, every path with `k(0) > 0` converges to the
  unique steady state (reuses Solow–Swan `every_path_converges`; helper
  `unifiedTrap_forced_decay`). The general case (Figure 21.12, Exercise 21.19(3) second part)
  needs the convergence theory of planar cooperative systems, not in Mathlib: it is stated as
  `unifiedTrap_CooperativeConvergence` and deferred (programme decision 6); its proved instance is
  the `f_x ≡ 0` theorem (`unifiedTrap_cooperativeConvergence_fx_zero`).
* `exercise_21_19_4`: `f(k, x) = √k (1 + x)`, `g = k - x`, `s = 1`, `δ = 5/2` has the two steady
  states `(1/4, 1/4)` (locally stable) and `(4, 4)` (a saddle, negative determinant).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section UnifiedTrap

/-- Acemoglu, §21.7, MS p. 909 (and Exercise 21.19(1)): if `f(·, x)` is strictly concave on
`[0, ∞)`, differentiable at `k > 0`, and `f(0, x) ≥ 0`, then `f_k(k, x) < f(k, x)/k`. -/
theorem section_21_7_average_product {φ : ℝ → ℝ} (hc : StrictConcaveOn ℝ (Ici 0) φ)
    (h0 : 0 ≤ φ 0) {k : ℝ} (hk : 0 < k) (hd : DifferentiableAt ℝ φ k) :
    deriv φ k < φ k / k := by
  have := hc.deriv_lt_slope (x := 0) (y := k) (mem_Ici.mpr le_rfl) (le_of_lt hk) hk hd
  rw [slope_def_field, sub_zero] at this
  calc deriv φ k < (φ k - φ 0) / k := this
    _ ≤ φ k / k := div_le_div_of_nonneg_right (by linarith) hk.le

theorem unifiedTrap_sqrt_sub_one_concave :
    StrictConcaveOn ℝ (Ici 0) (fun k : ℝ => Real.sqrt k - 1) := by
  refine ⟨convex_Ici 0, fun a ha b hb hab p q hp hq hpq => ?_⟩
  have := Real.strictConcaveOn_sqrt.2 ha hb hab hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Acemoglu, §21.7, MS p. 909: "by the strict concavity of `f(k, x)` in `k`,
`f(k, x)/k > f_k(k, x)` for all `k` and `x`" is false without `f(0, x) ≥ 0`: `f(k, x) = √k - 1`
is strictly concave and increasing, yet at `k = 1` its average product `0` is below its marginal
product `1/2`. -/
theorem section_21_7_average_product_printed_false :
    StrictConcaveOn ℝ (Ici 0) (fun k : ℝ => Real.sqrt k - 1) ∧
      StrictMonoOn (fun k : ℝ => Real.sqrt k - 1) (Ici 0) ∧
      ¬ (deriv (fun k : ℝ => Real.sqrt k - 1) 1 < (Real.sqrt 1 - 1) / 1) := by
  refine ⟨unifiedTrap_sqrt_sub_one_concave, fun a ha b _ hab => ?_, ?_⟩
  · simp only
    linarith [Real.sqrt_lt_sqrt (mem_Ici.mp ha) hab]
  · have hd : HasDerivAt (fun k : ℝ => Real.sqrt k - 1) (1 / (2 * Real.sqrt 1)) 1 :=
      (Real.hasDerivAt_sqrt one_ne_zero).sub_const 1
    rw [hd.deriv, Real.sqrt_one]
    norm_num

/-- The value of a continuous linear map `ℝ × ℝ → ℝ` in terms of its partial derivatives. -/
theorem unifiedTrap_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u w : ℝ) :
    L (u, w) = L (1, 0) * u + L (0, 1) * w := by
  have : ((u, w) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Differentiating `F(k, ψ(k)) = 0` along a curve: `F_k + F_x ψ' = 0`. -/
theorem unifiedTrap_implicit_slope {F : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ψ : ℝ → ℝ}
    {k0 ψ' : ℝ} (hF : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2) L (k0, ψ k0))
    (hψ : HasDerivAt ψ ψ' k0) (hzero : ∀ᶠ k in 𝓝 k0, F k (ψ k) = 0) :
    L (1, 0) + L (0, 1) * ψ' = 0 := by
  have hpath : HasDerivAt (fun k => (k, ψ k)) ((1 : ℝ), ψ') k0 := (hasDerivAt_id k0).prodMk hψ
  have hcomp := hF.comp_hasDerivAt k0 hpath
  have h0 : HasDerivAt ((fun p : ℝ × ℝ => F p.1 p.2) ∘ fun k => (k, ψ k)) 0 k0 := by
    apply (hasDerivAt_const k0 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hzero] with k hk
    simp only [Function.comp, hk]
  have := hcomp.unique h0
  rw [unifiedTrap_clm_apply, mul_one] at this
  linarith

/-- Acemoglu, Exercise 21.19(1), MS p. 923 (and §21.7, MS p. 909): along a differentiable
parametrisation `x = ψ(k)` of the `k̇ = 0` locus `s f(k, ψ k) = δ k` near `k₀ > 0`, with `f(·, x)`
strictly concave, `f(0, x) ≥ 0` and `f_x > 0`, the slope is `ψ' = (δ - s f_k)/(s f_x) > 0`. -/
theorem exercise_21_19_1 {f : ℝ → ℝ → ℝ} {s δ : ℝ} (hs : 0 < s) {L : ℝ × ℝ →L[ℝ] ℝ}
    {ψ : ℝ → ℝ} {k0 ψ' : ℝ} (hk0 : 0 < k0)
    (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (k0, ψ k0))
    (hconc : StrictConcaveOn ℝ (Ici 0) (fun k => f k (ψ k0))) (hf0 : 0 ≤ f 0 (ψ k0))
    (hdk : HasDerivAt (fun k => f k (ψ k0)) (L (1, 0)) k0) (hfx : 0 < L (0, 1))
    (hψ : HasDerivAt ψ ψ' k0) (hlocus : ∀ᶠ k in 𝓝 k0, s * f k (ψ k) - δ * k = 0) :
    ψ' = (δ - s * L (1, 0)) / (s * L (0, 1)) ∧ 0 < ψ' := by
  have hF : HasFDerivAt (fun p : ℝ × ℝ => s * f p.1 p.2 - δ * p.1)
      (s • L - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (k0, ψ k0) :=
    (hf.const_smul s).sub ((hasFDerivAt_fst).const_smul δ)
  have himp := unifiedTrap_implicit_slope (F := fun k x => s * f k x - δ * k) hF hψ hlocus
  have e1 : (s • L - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = s * L (1, 0) - δ := by simp
  have e2 : (s • L - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = s * L (0, 1) := by simp
  rw [e1, e2] at himp
  have hsfx : 0 < s * L (0, 1) := mul_pos hs hfx
  have hψeq : ψ' = (δ - s * L (1, 0)) / (s * L (0, 1)) := by
    rw [eq_div_iff hsfx.ne']; linarith
  refine ⟨hψeq, ?_⟩
  have hap := section_21_7_average_product hconc hf0 hk0 hdk.differentiableAt
  rw [hdk.deriv] at hap
  have hlocus0 : s * f k0 (ψ k0) - δ * k0 = 0 := hlocus.self_of_nhds
  have hδ : s * L (1, 0) < δ := by
    have h1 : s * L (1, 0) < s * (f k0 (ψ k0) / k0) := mul_lt_mul_of_pos_left hap hs
    have h2 : s * (f k0 (ψ k0) / k0) = δ := by field_simp; linarith
    linarith
  rw [hψeq]
  exact div_pos (by linarith) hsfx

/-- Acemoglu, §21.7, MS p. 909: along a differentiable parametrisation `x = φ(k)` of the `ẋ = 0`
locus, `φ' = -g_k/g_x`, positive when `g_k > 0 > g_x`. -/
theorem section_21_7_xdot_locus_slope {g : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {φ : ℝ → ℝ}
    {k0 φ' : ℝ} (hg : HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2) L (k0, φ k0))
    (hgk : 0 < L (1, 0)) (hgx : L (0, 1) < 0) (hφ : HasDerivAt φ φ' k0)
    (hlocus : ∀ᶠ k in 𝓝 k0, g k (φ k) = 0) :
    φ' = -L (1, 0) / L (0, 1) ∧ 0 < φ' := by
  have himp := unifiedTrap_implicit_slope hg hφ hlocus
  have hφeq : φ' = -L (1, 0) / L (0, 1) := by rw [eq_div_iff hgx.ne]; linarith
  exact ⟨hφeq, by rw [hφeq]; exact div_pos_of_neg_of_neg (by linarith) hgx⟩

/-- Lyapunov decay: if `V' ≤ -κ V` whenever `V < η`, and `0 ≤ V(0) < η`, then
`V(t) ≤ V(0) e^{-κt/2}` for `t ≥ 0`. (Adapted from the App. B stability argument.) -/
theorem unifiedTrap_lyapunov_decay {V V' : ℝ → ℝ} {η κ : ℝ} (hκ : 0 < κ)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t)
    (hdec : ∀ t, 0 ≤ t → V t < η → V' t ≤ -κ * V t) (hV0 : 0 ≤ V 0) (h0 : V 0 < η) :
    ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-(κ / 2) * t) := by
  have hbound : ∀ ε > 0, V 0 + ε < η → ∀ t, 0 ≤ t →
      V t ≤ (V 0 + ε) * Real.exp (-(κ / 2) * t) := by
    intro ε hε hεη t ht
    set c := V 0 + ε with hc
    have hcpos : 0 < c := by rw [hc]; linarith
    have hB : ∀ s, HasDerivAt (fun s => c * Real.exp (-(κ / 2) * s))
        (-(κ / 2) * (c * Real.exp (-(κ / 2) * s))) s := by
      intro s
      refine (((hasDerivAt_id s).const_mul (-(κ / 2))).exp.const_mul c).congr_deriv ?_
      simp only [id]
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (fun s hs => (hV s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hV s hs.1).hasDerivWithinAt) ?_ hB ?_ ⟨ht, le_rfl⟩
    · simp only [mul_zero, Real.exp_zero, mul_one, hc]
      linarith
    · intro s hs hEq
      have hBpos : 0 < c * Real.exp (-(κ / 2) * s) := mul_pos hcpos (Real.exp_pos _)
      have hBle : c * Real.exp (-(κ / 2) * s) ≤ c := by
        have : Real.exp (-(κ / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        nlinarith
      have hk := hdec s hs.1 (by rw [hEq]; linarith)
      rw [hEq] at hk
      nlinarith
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := min ε ((η - V 0) / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by linarith)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'η : V 0 + ε' < η := by
    have := min_le_right ε ((η - V 0) / 2)
    linarith
  have h := hbound ε' hε'pos hε'η t ht
  have he : Real.exp (-(κ / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-(κ / 2) * t)]

theorem unifiedTrap_amgm {θ x y : ℝ} (hθ : 0 < θ) : 2 * x * y ≤ θ * x ^ 2 + y ^ 2 / θ := by
  have h : 0 ≤ (θ * x - y) ^ 2 := sq_nonneg _
  have : θ * (θ * x ^ 2 + y ^ 2 / θ - 2 * x * y) = (θ * x - y) ^ 2 := by field_simp; ring
  nlinarith

/-- The quadratic Lyapunov function `V = det(J)|y|² + |Jy|²` for `J = [[a, b], [c, d]]`. -/
def unifiedTrap_V (a b c d u w : ℝ) : ℝ :=
  (a * d - b * c) * (u * u + w * w) + (a * u + b * w) * (a * u + b * w) +
    (c * u + d * w) * (c * u + d * w)

/-- The derivative of `unifiedTrap_V` along a path with velocity `(u', w')`. -/
def unifiedTrap_dV (a b c d u w u' w' : ℝ) : ℝ :=
  2 * (a * d - b * c) * (u * u' + w * w') + 2 * (a * u + b * w) * (a * u' + b * w') +
    2 * (c * u + d * w) * (c * u' + d * w')

theorem unifiedTrap_V_bounds (a b c d u w : ℝ) :
    (a * d - b * c) * (u ^ 2 + w ^ 2) ≤ unifiedTrap_V a b c d u w ∧
      unifiedTrap_V a b c d u w ≤
        (a * d - b * c + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) * (u ^ 2 + w ^ 2) := by
  unfold unifiedTrap_V
  constructor
  · nlinarith [mul_self_nonneg (a * u + b * w), mul_self_nonneg (c * u + d * w)]
  · nlinarith [sq_nonneg (a * w - b * u), sq_nonneg (c * w - d * u)]

theorem unifiedTrap_sos_lower (a b c d u w : ℝ) :
    (a * d - b * c) ^ 2 * (u ^ 2 + w ^ 2) ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) := by
  have h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) -
      (a * d - b * c) ^ 2 * (u ^ 2 + w ^ 2) =
      (a * (a * u + b * w) + c * (c * u + d * w)) ^ 2 +
        (b * (a * u + b * w) + d * (c * u + d * w)) ^ 2 := by ring
  exact sub_nonneg.mp (by rw [h]; positivity)

theorem unifiedTrap_cauchy (α β u w : ℝ) :
    (α * u + β * w) ^ 2 ≤ (α ^ 2 + β ^ 2) * (u ^ 2 + w ^ 2) := by
  have h : (α ^ 2 + β ^ 2) * (u ^ 2 + w ^ 2) - (α * u + β * w) ^ 2 = (α * w - β * u) ^ 2 := by ring
  exact sub_nonneg.mp (by rw [h]; positivity)

theorem unifiedTrap_dV_split (a b c d u w R1 R2 : ℝ) :
    unifiedTrap_dV a b c d u w (a * u + b * w + R1) (c * u + d * w + R2) =
      2 * (a + d) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) +
        2 * (((a * d - b * c + a ^ 2 + c ^ 2) * u + (a * b + c * d) * w) * R1 +
          ((a * b + c * d) * u + (a * d - b * c + b ^ 2 + d ^ 2) * w) * R2) := by
  unfold unifiedTrap_dV; ring

/-- The key inequality: with negative trace and positive determinant there are `κ₀, ε > 0` such
that whenever the remainders satisfy `R_i² ≤ ε² |y|²`, the derivative of `V` along
`ẏ = J y + R` is at most `-κ₀ |y|²`. -/
theorem unifiedTrap_dV_bound {a b c d : ℝ} (htr : a + d < 0) (hdet : 0 < a * d - b * c) :
    ∃ κ0 > 0, ∃ ε > 0, ∀ u w R1 R2 : ℝ, R1 ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) →
      R2 ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) →
      unifiedTrap_dV a b c d u w (a * u + b * w + R1) (c * u + d * w + R2) ≤
        -κ0 * (u ^ 2 + w ^ 2) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = a * d - b * c := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr, Fr = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := hΔ ▸ hdet
  have hFr0 : 0 < Fr := by rw [hFr]; nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  obtain ⟨κ0, hκ0⟩ : ∃ κ0, κ0 = -(a + d) * Δ ^ 2 / Fr := ⟨_, rfl⟩
  have hκ0pos : 0 < κ0 := by rw [hκ0]; exact div_pos (mul_pos (by linarith) (by positivity)) hFr0
  obtain ⟨α1, hα1⟩ : ∃ α1, α1 = Δ + a ^ 2 + c ^ 2 := ⟨_, rfl⟩
  obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = a * b + c * d := ⟨_, rfl⟩
  obtain ⟨α2, hα2⟩ : ∃ α2, α2 = Δ + b ^ 2 + d ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = α1 ^ 2 + β1 ^ 2 + α2 ^ 2 := ⟨_, rfl⟩
  have hα1pos : 0 < α1 := by rw [hα1]; positivity
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = κ0 / (4 * K) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθK : θ * K = κ0 / 4 := by rw [hθ]; field_simp
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (θ * κ0 / 4) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ θ * κ0 / 4 := by rw [hε]; exact min_le_right _ _
  have hεsq : ε ^ 2 ≤ θ * κ0 / 4 := by nlinarith
  refine ⟨κ0, hκ0pos, ε, hεpos, fun u w R1 R2 h1 h2 => ?_⟩
  have hq0 : 0 ≤ u ^ 2 + w ^ 2 := by positivity
  rw [unifiedTrap_dV_split, ← hΔ, ← hβ1, show Δ + a ^ 2 + c ^ 2 = α1 by rw [hα1],
    show Δ + b ^ 2 + d ^ 2 = α2 by rw [hα2]]
  have hlowJ := unifiedTrap_sos_lower a b c d u w
  rw [← hΔ, ← hFr] at hlowJ
  have hP : Δ ^ 2 * (u ^ 2 + w ^ 2) / Fr ≤ (a * u + b * w) ^ 2 + (c * u + d * w) ^ 2 :=
    (div_le_iff₀ hFr0).mpr (by linarith [mul_comm ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) Fr])
  have hlin : 2 * (a + d) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) ≤
      -2 * κ0 * (u ^ 2 + w ^ 2) := by
    have h2' : -2 * κ0 * (u ^ 2 + w ^ 2) = 2 * (a + d) * (Δ ^ 2 * (u ^ 2 + w ^ 2) / Fr) := by
      rw [hκ0]; ring
    rw [h2']
    exact mul_le_mul_of_nonpos_left hP (by linarith)
  have hCu2 : (α1 * u + β1 * w) ^ 2 ≤ K * (u ^ 2 + w ^ 2) := by
    have := unifiedTrap_cauchy α1 β1 u w
    have : (α1 ^ 2 + β1 ^ 2) * (u ^ 2 + w ^ 2) ≤ K * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith [sq_nonneg α2]) hq0
    linarith
  have hCw2 : (β1 * u + α2 * w) ^ 2 ≤ K * (u ^ 2 + w ^ 2) := by
    have := unifiedTrap_cauchy β1 α2 u w
    have : (β1 ^ 2 + α2 ^ 2) * (u ^ 2 + w ^ 2) ≤ K * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith [sq_nonneg α1]) hq0
    linarith
  have hA1 := unifiedTrap_amgm (x := α1 * u + β1 * w) (y := R1) hθpos
  have hA2 := unifiedTrap_amgm (x := β1 * u + α2 * w) (y := R2) hθpos
  have hR : R1 ^ 2 / θ + R2 ^ 2 / θ ≤ κ0 / 2 * (u ^ 2 + w ^ 2) := by
    rw [← add_div, div_le_iff₀ hθpos]
    have h3 : ε ^ 2 * (u ^ 2 + w ^ 2) ≤ θ * κ0 / 4 * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_right hεsq hq0
    have h4 : κ0 / 2 * (u ^ 2 + w ^ 2) * θ = 2 * (θ * κ0 / 4 * (u ^ 2 + w ^ 2)) := by ring
    linarith
  have e1 : θ * (α1 * u + β1 * w) ^ 2 ≤ θ * (K * (u ^ 2 + w ^ 2)) :=
    mul_le_mul_of_nonneg_left hCu2 hθpos.le
  have e2 : θ * (β1 * u + α2 * w) ^ 2 ≤ θ * (K * (u ^ 2 + w ^ 2)) :=
    mul_le_mul_of_nonneg_left hCw2 hθpos.le
  have e3 : θ * (K * (u ^ 2 + w ^ 2)) = κ0 / 4 * (u ^ 2 + w ^ 2) := by
    rw [← mul_assoc, hθK]
  linear_combination hlin + hA1 + hA2 + e1 + e2 + hR + 2 * e3

/-- Acemoglu, §21.7, MS p. 910 and Exercise 21.19(2), the stability theorem used there: let
`(k*, x*)` be a steady state of `k̇ = F(k, x)`, `ẋ = G(k, x)` with `F, G` differentiable at it and
Jacobian `J = [[a, b], [c, d]]` (`a = F_k`, `b = F_x`, `c = G_k`, `d = G_x`). If `a + d < 0` and
`ad - bc > 0`, the steady state is locally asymptotically stable: there is `η > 0` such that every
solution on `[0, ∞)` with `(k(0) - k*)² + (x(0) - x*)² < η` converges to `(k*, x*)`. -/
theorem unifiedTrap_local_stability {F G : ℝ → ℝ → ℝ} {ks xs : ℝ}
    {LF LG : ℝ × ℝ →L[ℝ] ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2) LF (ks, xs))
    (hG : HasFDerivAt (fun p : ℝ × ℝ => G p.1 p.2) LG (ks, xs))
    (hF0 : F ks xs = 0) (hG0 : G ks xs = 0)
    (htr : LF (1, 0) + LG (0, 1) < 0)
    (hdet : 0 < LF (1, 0) * LG (0, 1) - LF (0, 1) * LG (1, 0)) :
    ∃ η > 0, ∀ k x : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt k (F (k t) (x t)) t ∧ HasDerivAt x (G (k t) (x t)) t) →
      (k 0 - ks) ^ 2 + (x 0 - xs) ^ 2 < η →
      Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨κ0, hκ0, ε, hε, hbound⟩ := unifiedTrap_dV_bound htr hdet
  generalize ha : LF (1, 0) = a at htr hdet hbound
  generalize hb : LF (0, 1) = b at hdet hbound
  generalize hc : LG (1, 0) = c at hdet hbound
  generalize hd : LG (0, 1) = d at htr hdet hbound
  have hlF := hF.isLittleO
  have hlG := hG.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlF hlG
  obtain ⟨rF, hrF, hballF⟩ := Metric.eventually_nhds_iff.mp (hlF hε)
  obtain ⟨rG, hrG, hballG⟩ := Metric.eventually_nhds_iff.mp (hlG hε)
  have hrpos : 0 < min rF rG := lt_min hrF hrG
  -- remainder bound near the steady state
  have hrem : ∀ u w : ℝ, |u| < min rF rG → |w| < min rF rG →
      (F (ks + u) (xs + w) - (a * u + b * w)) ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) ∧
      (G (ks + u) (xs + w) - (c * u + d * w)) ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) := by
    intro u w hu hw
    have hdist : dist ((ks + u, xs + w) : ℝ × ℝ) (ks, xs) < min rF rG := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left]
      exact max_lt hu hw
    have hn : ‖((ks + u, xs + w) : ℝ × ℝ) - (ks, xs)‖ = max |u| |w| := by
      rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, Prod.norm_mk,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have hm2 : (max |u| |w|) ^ 2 ≤ u ^ 2 + w ^ 2 := by
      rcases le_total |u| |w| with h | h
      · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg u]
      · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg w]
    have h1 := hballF (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hballG (lt_of_lt_of_le hdist (min_le_right _ _))
    simp only at h1 h2
    rw [hn, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, hF0, sub_zero,
      unifiedTrap_clm_apply, Real.norm_eq_abs, ha, hb] at h1
    rw [hn, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, hG0, sub_zero,
      unifiedTrap_clm_apply, Real.norm_eq_abs, hc, hd] at h2
    have hε2m : ε ^ 2 * (max |u| |w|) ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_left hm2 (sq_nonneg ε)
    have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow] at e1 e2
    exact ⟨e1.trans hε2m, e2.trans hε2m⟩
  have hFr0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity
  generalize hr : min rF rG = r at hrpos hrem
  generalize hΔ : a * d - b * c = Δ at hdet hbound
  generalize hFr : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = Fr at hFr0
  have hηpos : 0 < Δ * r ^ 2 := by positivity
  refine ⟨Δ * r ^ 2 / (Δ + Fr), div_pos hηpos (by linarith), fun k x hkx h0 => ?_⟩
  have hVd : ∀ t, 0 ≤ t → HasDerivAt (fun t => unifiedTrap_V a b c d (k t - ks) (x t - xs))
      (unifiedTrap_dV a b c d (k t - ks) (x t - xs) (F (k t) (x t)) (G (k t) (x t))) t := by
    intro t ht
    have hu := (hkx t ht).1.sub_const ks
    have hw := (hkx t ht).2.sub_const xs
    have h1 := ((hu.mul hu).add (hw.mul hw)).const_mul (a * d - b * c)
    have hJ1 := (hu.const_mul a).add (hw.const_mul b)
    have hJ2 := (hu.const_mul c).add (hw.const_mul d)
    refine ((h1.add (hJ1.mul hJ1)).add (hJ2.mul hJ2)).congr_deriv ?_
    unfold unifiedTrap_dV; simp only [Pi.add_apply]; ring
  have hdec : ∀ t, 0 ≤ t → unifiedTrap_V a b c d (k t - ks) (x t - xs) < Δ * r ^ 2 →
      unifiedTrap_dV a b c d (k t - ks) (x t - xs) (F (k t) (x t)) (G (k t) (x t)) ≤
        -(κ0 / (Δ + Fr)) * unifiedTrap_V a b c d (k t - ks) (x t - xs) := by
    intro t _ hVt
    obtain ⟨hlow, hup⟩ := unifiedTrap_V_bounds a b c d (k t - ks) (x t - xs)
    rw [hΔ] at hlow; rw [hΔ, hFr] at hup
    have hq : (k t - ks) ^ 2 + (x t - xs) ^ 2 < r ^ 2 := by
      by_contra hcon
      have : Δ * r ^ 2 ≤ Δ * ((k t - ks) ^ 2 + (x t - xs) ^ 2) :=
        mul_le_mul_of_nonneg_left (not_lt.mp hcon) hdet.le
      linarith
    have hu_lt : |k t - ks| < r :=
      abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x t - xs)]) hrpos.le
    have hw_lt : |x t - xs| < r :=
      abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (k t - ks)]) hrpos.le
    obtain ⟨hr1, hr2⟩ := hrem (k t - ks) (x t - xs) hu_lt hw_lt
    rw [add_sub_cancel, add_sub_cancel] at hr1 hr2
    have hb := hbound (k t - ks) (x t - xs) _ _ hr1 hr2
    rw [add_sub_cancel, add_sub_cancel] at hb
    have hq0 : 0 ≤ (k t - ks) ^ 2 + (x t - xs) ^ 2 := by positivity
    have hκV : κ0 / (Δ + Fr) * unifiedTrap_V a b c d (k t - ks) (x t - xs) ≤
        κ0 * ((k t - ks) ^ 2 + (x t - xs) ^ 2) := by
      calc κ0 / (Δ + Fr) * unifiedTrap_V a b c d (k t - ks) (x t - xs)
          ≤ κ0 / (Δ + Fr) * ((Δ + Fr) * ((k t - ks) ^ 2 + (x t - xs) ^ 2)) :=
            mul_le_mul_of_nonneg_left hup (div_pos hκ0 (by linarith)).le
        _ = κ0 * ((k t - ks) ^ 2 + (x t - xs) ^ 2) := by
            field_simp
    linarith
  obtain ⟨hlow0, hup0⟩ := unifiedTrap_V_bounds a b c d (k 0 - ks) (x 0 - xs)
  rw [hΔ] at hlow0; rw [hΔ, hFr] at hup0
  have hV0 : unifiedTrap_V a b c d (k 0 - ks) (x 0 - xs) < Δ * r ^ 2 := by
    rw [lt_div_iff₀ (by linarith)] at h0
    linarith
  have hV0nn : 0 ≤ unifiedTrap_V a b c d (k 0 - ks) (x 0 - xs) :=
    le_trans (by positivity) hlow0
  have hκ : 0 < κ0 / (Δ + Fr) := div_pos hκ0 (by linarith)
  have hdecay := unifiedTrap_lyapunov_decay hκ hVd hdec hV0nn hV0
  set V0 := unifiedTrap_V a b c d (k 0 - ks) (x 0 - xs)
  set κ := κ0 / (Δ + Fr)
  have hexp : Tendsto (fun t => V0 * Real.exp (-(κ / 2) * t) / Δ) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -(κ / 2) < 0 by linarith))).const_mul V0).div_const
      Δ
    simpa using this
  have hq : Tendsto (fun t => (k t - ks) ^ 2 + (x t - xs) ^ 2) atTop (𝓝 0) := by
    have hle : ∀ t, 0 ≤ t → (k t - ks) ^ 2 + (x t - xs) ^ 2 ≤ V0 * Real.exp (-(κ / 2) * t) / Δ := by
      intro t ht
      rw [le_div_iff₀ hdet, mul_comm]
      have hl := (unifiedTrap_V_bounds a b c d (k t - ks) (x t - xs)).1
      rw [hΔ] at hl
      exact hl.trans (hdecay t ht)
    exact squeeze_zero' (Eventually.of_forall fun t => by positivity)
      (eventually_atTop.mpr ⟨0, fun t ht => hle t ht⟩) hexp
  have hu2 : Tendsto (fun t => (k t - ks) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => sq_nonneg _) (fun t => by linarith [sq_nonneg (x t - xs)]) hq
  have hw2 : Tendsto (fun t => (x t - xs) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => sq_nonneg _) (fun t => by linarith [sq_nonneg (k t - ks)]) hq
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hu2.sqrt
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hw2.sqrt

/-- Acemoglu, Exercise 21.19(2), MS p. 923 (and §21.7, MS p. 910): at a steady state `(k*, x*)`,
`k* > 0`, of (21.66)–(21.67), with `f(·, x*)` strictly concave, `f(0, x*) ≥ 0`, `g_x < 0`, and
`f_x` small in the sense `s f_x g_k < (δ - s f_k)(-g_x)`, the Jacobian has negative trace and
positive determinant, so the steady state is locally asymptotically stable. -/
theorem exercise_21_19_2 {f g : ℝ → ℝ → ℝ} {s δ ks xs : ℝ} (hs : 0 < s) (hks : 0 < ks)
    {Lf Lg : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) Lf (ks, xs))
    (hg : HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2) Lg (ks, xs))
    (hconc : StrictConcaveOn ℝ (Ici 0) (fun k => f k xs)) (hf0 : 0 ≤ f 0 xs)
    (hdk : HasDerivAt (fun k => f k xs) (Lf (1, 0)) ks)
    (hkss : s * f ks xs - δ * ks = 0) (hxss : g ks xs = 0) (hgx : Lg (0, 1) < 0)
    (hsmall : s * Lf (0, 1) * Lg (1, 0) < (δ - s * Lf (1, 0)) * -Lg (0, 1)) :
    s * Lf (1, 0) - δ + Lg (0, 1) < 0 ∧
      0 < (s * Lf (1, 0) - δ) * Lg (0, 1) - s * Lf (0, 1) * Lg (1, 0) ∧
      ∃ η > 0, ∀ k x : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) (x t) - δ * k t) t ∧
          HasDerivAt x (g (k t) (x t)) t) →
        (k 0 - ks) ^ 2 + (x 0 - xs) ^ 2 < η →
        Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) := by
  have hap := section_21_7_average_product hconc hf0 hks hdk.differentiableAt
  rw [hdk.deriv] at hap
  have hδ : s * Lf (1, 0) < δ := by
    have h1 : s * Lf (1, 0) < s * (f ks xs / ks) := mul_lt_mul_of_pos_left hap hs
    have h2 : s * (f ks xs / ks) = δ := by field_simp; linarith
    linarith
  have hF : HasFDerivAt (fun p : ℝ × ℝ => s * f p.1 p.2 - δ * p.1)
      (s • Lf - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (ks, xs) :=
    (hf.const_smul s).sub ((hasFDerivAt_fst).const_smul δ)
  have e1 : (s • Lf - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = s * Lf (1, 0) - δ := by simp
  have e2 : (s • Lf - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = s * Lf (0, 1) := by simp
  have htr : s * Lf (1, 0) - δ + Lg (0, 1) < 0 := by linarith
  have hdet : 0 < (s * Lf (1, 0) - δ) * Lg (0, 1) - s * Lf (0, 1) * Lg (1, 0) := by nlinarith
  refine ⟨htr, hdet, ?_⟩
  exact unifiedTrap_local_stability (F := fun k x => s * f k x - δ * k) hF hg hkss hxss
    (by rw [e1]; exact htr) (by rw [e1, e2]; exact hdet)

/-- Along the `ẋ = 0` locus `x = φ(k)`, `Φ(k) = f(k, φ(k))` has derivative `f_k + f_x φ'`. -/
theorem unifiedTrap_locus_deriv {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {k φ' : ℝ}
    (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (k, φ k)) (hφ : HasDerivAt φ φ' k) :
    HasDerivAt (fun k => f k (φ k)) (L (1, 0) + L (0, 1) * φ') k := by
  have hpath : HasDerivAt (fun k => (k, φ k)) ((1 : ℝ), φ') k := (hasDerivAt_id k).prodMk hφ
  have := hf.comp_hasDerivAt k hpath
  rw [unifiedTrap_clm_apply, mul_one] at this
  exact this

/-- Acemoglu, Exercise 21.19(3), first part, MS p. 923: a bound on `f_x` giving a unique steady
state. Let `x = φ(k)` be the `ẋ = 0` locus (`g(k, x) = 0 ⟺ x = φ(k)` for `k > 0`). If at every
`k > 0`, `f_x φ'(k) < f(k, φ k)/k - f_k` (with `φ' = -g_k/g_x > 0` this bounds `f_x`), then there
is at most one steady state with `k > 0`. -/
theorem exercise_21_19_3_unique {f g : ℝ → ℝ → ℝ} {φ φ' : ℝ → ℝ} {Lf : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {s δ : ℝ} (hs : 0 < s)
    (hlocus : ∀ k, 0 < k → ∀ x, g k x = 0 ↔ x = φ k)
    (hf : ∀ k, 0 < k → HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) (Lf k) (k, φ k))
    (hφ : ∀ k, 0 < k → HasDerivAt φ (φ' k) k)
    (hbound : ∀ k, 0 < k → Lf k (0, 1) * φ' k < f k (φ k) / k - Lf k (1, 0))
    {k1 x1 k2 x2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h1 : s * f k1 x1 - δ * k1 = 0) (hg1 : g k1 x1 = 0)
    (h2 : s * f k2 x2 - δ * k2 = 0) (hg2 : g k2 x2 = 0) : k1 = k2 ∧ x1 = x2 := by
  have hx1 := (hlocus k1 hk1 x1).mp hg1
  have hx2 := (hlocus k2 hk2 x2).mp hg2
  subst hx1 hx2
  -- `Φ(k)/k` is strictly decreasing on `(0, ∞)`
  have hΦ : ∀ k, 0 < k → HasDerivAt (fun k => f k (φ k) / k)
      (((Lf k (1, 0) + Lf k (0, 1) * φ' k) * k - f k (φ k) * 1) / k ^ 2) k :=
    fun k hk => (unifiedTrap_locus_deriv (hf k hk) (hφ k hk)).div (hasDerivAt_id k) hk.ne'
  have hanti : StrictAntiOn (fun k => f k (φ k) / k) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro k hk; exact (hΦ k hk).continuousAt.continuousWithinAt
    · intro k hk
      rw [interior_Ioi] at hk
      have hk' : 0 < k := hk
      rw [(hΦ k hk').deriv]
      apply div_neg_of_neg_of_pos _ (by positivity)
      have := hbound k hk'
      have h3 : (Lf k (0, 1) * φ' k) * k < (f k (φ k) / k - Lf k (1, 0)) * k :=
        mul_lt_mul_of_pos_right this hk'
      rw [sub_mul, div_mul_cancel₀ _ hk'.ne'] at h3
      linarith
  have hv1 : f k1 (φ k1) / k1 = δ / s := by field_simp; linarith
  have hv2 : f k2 (φ k2) / k2 = δ / s := by field_simp; linarith
  have hk : k1 = k2 := hanti.injOn hk1 hk2 (by rw [hv1, hv2])
  exact ⟨hk, by rw [hk]⟩

/-- If `V' ≤ -c V + β` with `c > 0`, `V ≥ 0` and `β(t) → 0`, then `V(t) → 0`. -/
theorem unifiedTrap_forced_decay {V V' β : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t) (hVnn : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hdec : ∀ t, 0 ≤ t → V' t ≤ -c * V t + β t) (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hβ (c * (ε / 3) / 2) (by positivity)
  set T := max T0 0 with hT
  have hT0' : 0 ≤ T := le_max_right _ _
  set A := V T + ε / 3 with hA
  have hApos : 0 < A := by have := hVnn T hT0'; rw [hA]; linarith
  have hcomp : ∀ t, T ≤ t → V t ≤ ε / 3 + A * Real.exp (-c * (t - T)) := by
    intro t ht
    have hB : ∀ s, HasDerivAt (fun s => ε / 3 + A * Real.exp (-c * (s - T)))
        (-c * (A * Real.exp (-c * (s - T)))) s := by
      intro s
      have := ((((hasDerivAt_id s).sub_const T).const_mul (-c)).exp.const_mul A).const_add (ε / 3)
      refine this.congr_deriv ?_
      simp only [id]
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary (a := T) (b := t)
      (fun s hs => (hV s (hT0'.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => (hV s (hT0'.trans hs.1)).hasDerivWithinAt) ?_ hB ?_ ⟨ht, le_rfl⟩
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, hA]; linarith
    · intro s hs hEq
      have hβs := hT0 s (le_trans (le_max_left _ _) hs.1)
      rw [Real.dist_eq, sub_zero] at hβs
      have hβs' : β s < c * (ε / 3) / 2 := (abs_lt.mp hβs).2
      have := hdec s (hT0'.trans hs.1)
      rw [hEq] at this
      nlinarith
  have hexp : Tendsto (fun t => A * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -c * (t - T)) atTop atBot :=
      (tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop_of_neg (by linarith)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul A
    simpa using this
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp hexp (ε / 3) (by positivity)
  refine ⟨max T T1, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have h1 := hT1 t (le_trans (le_max_right _ _) ht)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have h2 := hcomp t htT
  have h3 := hVnn t (hT0'.trans htT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
  linarith

/-- Acemoglu, §21.7, MS p. 909 (Figure 21.10): with `f_x ≡ 0` (`f(k, x) = F(k)`, a neoclassical
technology), `g` uniformly mean-reverting (`(g(k,x) - g(k,y))(x - y) ≤ -c (x-y)²`) and Lipschitz in
`k`, every path with `k(0) > 0` converges to the steady state `(k*, x*)`, `k*` the Solow steady
state and `g(k*, x*) = 0`. -/
theorem section_21_7_global_stability_fx_zero {F : ℝ → ℝ} (hF : Solow1956.Neoclassical.Technology F)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {g : ℝ → ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hmr : ∀ k x y, (g k x - g k y) * (x - y) ≤ -c * (x - y) ^ 2)
    (hlip : ∀ k k' x, |g k x - g k' x| ≤ L * |k - k'|) {xs : ℝ}
    (hss : g (Solow1956.Neoclassical.steadyCapital hF s δ) xs = 0) {k x : ℝ → ℝ}
    (hk0 : 0 < k 0) (hknn : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hpath : ∀ t, 0 ≤ t → HasDerivAt k (s * F (k t) - δ * k t) t ∧
      HasDerivAt x (g (k t) (x t)) t) :
    Tendsto k atTop (𝓝 (Solow1956.Neoclassical.steadyCapital hF s δ)) ∧
      Tendsto x atTop (𝓝 xs) := by
  set ks := Solow1956.Neoclassical.steadyCapital hF s δ
  have hk : Tendsto k atTop (𝓝 ks) :=
    Solow1956.Neoclassical.every_path_converges hF hs hδ hk0 hknn (fun t ht => (hpath t ht).1)
  refine ⟨hk, ?_⟩
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => (x t - xs) ^ 2)
      (2 * (x t - xs) * g (k t) (x t)) t := by
    intro t ht
    have := ((hpath t ht).2.sub_const xs).pow 2
    refine this.congr_deriv ?_
    simp
  have hdec : ∀ t, 0 ≤ t → 2 * (x t - xs) * g (k t) (x t) ≤
      -c * (x t - xs) ^ 2 + L ^ 2 * (k t - ks) ^ 2 / c := by
    intro t _
    have h1 := hmr (k t) (x t) xs
    have h2 := hlip (k t) ks xs
    rw [hss, sub_zero] at h2
    have h3 : 2 * (x t - xs) * g (k t) xs ≤ 2 * |x t - xs| * (L * |k t - ks|) := by
      have := neg_abs_le (g (k t) xs)
      have h4 : (x t - xs) * g (k t) xs ≤ |x t - xs| * |g (k t) xs| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (x t - xs)]
    have h5 := unifiedTrap_amgm (x := |x t - xs|) (y := L * |k t - ks|) hc
    rw [sq_abs, mul_pow, sq_abs] at h5
    nlinarith
  have hβ : Tendsto (fun t => L ^ 2 * (k t - ks) ^ 2 / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => k t - ks) atTop (𝓝 0) := by
      have := hk.sub_const ks; rwa [sub_self] at this
    have := ((h1.pow 2).const_mul (L ^ 2)).div_const c
    simpa using this
  have hV0 := unifiedTrap_forced_decay hc hV (fun t _ => sq_nonneg _) hdec hβ
  have : Tendsto (fun t => |x t - xs|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hV0.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using this

/-- The convergence theorem for planar cooperative systems on an open set `U` (Hirsch; Smith,
*Monotone Dynamical Systems*, 1995, Ch. 3), for one system: every solution on `[0, ∞)` whose orbit
stays in a compact subset of `U` converges to an equilibrium in `U`. -/
def unifiedTrap_CooperativeConvergenceFor (F G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ k x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt k (F (k t) (x t)) t ∧ HasDerivAt x (G (k t) (x t)) t) →
    (∃ C ⊆ U, IsCompact C ∧ ∀ t, 0 ≤ t → (k t, x t) ∈ C) →
    ∃ p ∈ U, F p.1 p.2 = 0 ∧ G p.1 p.2 = 0 ∧ Tendsto k atTop (𝓝 p.1) ∧ Tendsto x atTop (𝓝 p.2)

/-- The planar cooperative convergence theorem, as a statement: for `C¹` vector fields on an open
set `U` with `∂F/∂x ≥ 0` and `∂G/∂k ≥ 0` (cooperative), `unifiedTrap_CooperativeConvergenceFor`.
Not in Mathlib and not proved here (programme decision 6); used for Exercise 21.19(3). -/
def unifiedTrap_CooperativeConvergence : Prop :=
  ∀ (F G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (LF LG : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ), IsOpen U →
    (∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2) (LF p) p ∧
      HasFDerivAt (fun q : ℝ × ℝ => G q.1 q.2) (LG p) p) →
    ContinuousOn LF U → ContinuousOn LG U →
    (∀ p ∈ U, 0 ≤ LF p (0, 1) ∧ 0 ≤ LG p (1, 0)) →
    unifiedTrap_CooperativeConvergenceFor F G U

/-- Proved instance of the deferred statement: the `f_x ≡ 0` systems of Figure 21.10 (a
cooperative system with `∂F/∂x = 0`) satisfy `unifiedTrap_CooperativeConvergenceFor` on
`U = (0, ∞) × ℝ`. -/
theorem unifiedTrap_cooperativeConvergence_fx_zero {F : ℝ → ℝ}
    (hF : Solow1956.Neoclassical.Technology F) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {g : ℝ → ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hmr : ∀ k x y, (g k x - g k y) * (x - y) ≤ -c * (x - y) ^ 2)
    (hlip : ∀ k k' x, |g k x - g k' x| ≤ L * |k - k'|) {xs : ℝ}
    (hss : g (Solow1956.Neoclassical.steadyCapital hF s δ) xs = 0) :
    unifiedTrap_CooperativeConvergenceFor (fun k _ => s * F k - δ * k) g (Ioi 0 ×ˢ univ) := by
  intro k x hpath ⟨C, hCU, _, hC⟩
  have hkpos : ∀ t, 0 ≤ t → 0 < k t := fun t ht => (hCU (hC t ht)).1
  obtain ⟨hk, hx⟩ := section_21_7_global_stability_fx_zero hF hs hδ hc hmr hlip hss
    (hkpos 0 le_rfl) (fun t ht => (hkpos t ht).le) hpath
  have hspec := Solow1956.Neoclassical.steadyCapital_spec hF hs hδ
  refine ⟨(Solow1956.Neoclassical.steadyCapital hF s δ, xs), ⟨hspec.1, trivial⟩, ?_, hss, hk, hx⟩
  have := hspec.2
  unfold Solow1956.Neoclassical.rate at this
  exact this

/-- Acemoglu, Exercise 21.19(3), second part, MS p. 923, and §21.7, MS p. 911 (Figure 21.12),
conditional on the deferred planar cooperative convergence theorem: if (21.66)–(21.67) is
cooperative on `U` (`f_x ≥ 0`, `g_k ≥ 0`, `C¹`) and `(k*, x*)` is its only steady state in `U`,
every solution whose orbit stays in a compact subset of `U` converges to `(k*, x*)`. -/
theorem exercise_21_19_3_global (hCC : unifiedTrap_CooperativeConvergence)
    {f g : ℝ → ℝ → ℝ} {s δ ks xs : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Lf Lg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (hs : 0 ≤ s)
    (hd : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2) (Lf p) p ∧
      HasFDerivAt (fun q : ℝ × ℝ => g q.1 q.2) (Lg p) p)
    (hcf : ContinuousOn Lf U) (hcg : ContinuousOn Lg U)
    (hcoop : ∀ p ∈ U, 0 ≤ Lf p (0, 1) ∧ 0 ≤ Lg p (1, 0))
    (huniq : ∀ p ∈ U, s * f p.1 p.2 - δ * p.1 = 0 → g p.1 p.2 = 0 → p = (ks, xs))
    {k x : ℝ → ℝ}
    (hpath : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) (x t) - δ * k t) t ∧
      HasDerivAt x (g (k t) (x t)) t)
    (hbdd : ∃ C ⊆ U, IsCompact C ∧ ∀ t, 0 ≤ t → (k t, x t) ∈ C) :
    Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) := by
  have hF : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => s * f q.1 q.2 - δ * q.1)
      (s • Lf p - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    fun p hp => ((hd p hp).1.const_smul s).sub ((hasFDerivAt_fst).const_smul δ)
  have hcont : ContinuousOn (fun p => s • Lf p - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) U :=
    (hcf.const_smul s).sub continuousOn_const
  obtain ⟨p, hpU, hp1, hp2, hk, hx⟩ := hCC (fun k x => s * f k x - δ * k) g U
    (fun p => s • Lf p - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) Lg hU
    (fun p hp => ⟨hF p hp, (hd p hp).2⟩) hcont hcg
    (fun p hp => ⟨by simpa using mul_nonneg hs (hcoop p hp).1, (hcoop p hp).2⟩) k x hpath hbdd
  have := huniq p hpU hp1 hp2
  subst this
  exact ⟨hk, hx⟩

theorem unifiedTrap_example_F_deriv {k x : ℝ} (hk : 0 < k) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt p.1 * (1 + p.2) - 5 / 2 * p.1) L (k, x) ∧
        L (1, 0) = (1 + x) / (2 * Real.sqrt k) - 5 / 2 ∧ L (0, 1) = Real.sqrt k := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt p.1)
      ((1 / (2 * Real.sqrt k)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (k, x) :=
    (Real.hasDerivAt_sqrt hk.ne').comp_hasFDerivAt (k, x) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (k, x) :=
    hasFDerivAt_snd.const_add 1
  have h3 := (h1.mul h2).sub (hasFDerivAt_fst.const_smul (5 / 2 : ℝ))
  refine ⟨_, h3, ?_, ?_⟩
  · simp; ring
  · simp

theorem unifiedTrap_example_G_deriv {k x : ℝ} :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1 - p.2) L (k, x) ∧
      L (1, 0) = 1 ∧ L (0, 1) = -1 :=
  ⟨_, hasFDerivAt_fst.sub hasFDerivAt_snd, by simp, by simp⟩

/-- Acemoglu, Exercise 21.19(4), MS p. 923: a parameterised example with multiple steady states.
`f(k, x) = √k (1 + x)` (concave in `k`, increasing in `x`), `g(k, x) = k - x`, `s = 1`, `δ = 5/2`:
`(1/4, 1/4)` and `(4, 4)` are steady states; the low one has Jacobian trace `-9/4 < 0` and
determinant `3/4 > 0` and is locally asymptotically stable, the high one has determinant `-3/4`
(a saddle). Multiplicity needs a strong effect of `x` on output (`f_x = √k` large relative to
`(δ - f_k)(-g_x)/g_k` at the high steady state). -/
theorem exercise_21_19_4 :
    (Real.sqrt (1 / 4) * (1 + 1 / 4) - 5 / 2 * (1 / 4 : ℝ) = 0 ∧ (1 / 4 : ℝ) - 1 / 4 = 0) ∧
      (Real.sqrt 4 * (1 + 4) - 5 / 2 * (4 : ℝ) = 0 ∧ (4 : ℝ) - 4 = 0) ∧
      (∃ η > 0, ∀ k x : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt k (Real.sqrt (k t) * (1 + x t) - 5 / 2 * k t) t ∧
          HasDerivAt x (k t - x t) t) →
        (k 0 - 1 / 4) ^ 2 + (x 0 - 1 / 4) ^ 2 < η →
        Tendsto k atTop (𝓝 (1 / 4)) ∧ Tendsto x atTop (𝓝 (1 / 4))) ∧
      ((1 + 4) / (2 * Real.sqrt 4) - 5 / 2) * (-1 : ℝ) - Real.sqrt 4 * 1 < 0 := by
  have hs14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨⟨by rw [hs14]; norm_num, by norm_num⟩, ⟨by rw [hs4]; norm_num, by norm_num⟩, ?_,
    by rw [hs4]; norm_num⟩
  obtain ⟨LF, hLF, hF1, hF2⟩ := unifiedTrap_example_F_deriv (x := 1 / 4) (k := 1 / 4) (by norm_num)
  obtain ⟨LG, hLG, hG1, hG2⟩ := unifiedTrap_example_G_deriv (k := (1 / 4 : ℝ)) (x := 1 / 4)
  rw [hs14] at hF1 hF2
  exact unifiedTrap_local_stability (F := fun k x => Real.sqrt k * (1 + x) - 5 / 2 * k)
    (G := fun k x => k - x) hLF hLG (by rw [hs14]; norm_num) (by norm_num)
    (by rw [hF1, hG2]; norm_num) (by rw [hF1, hF2, hG1, hG2]; norm_num)

end UnifiedTrap

end Acemoglu.DevelopmentTraps

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Convergence of planar cooperative systems (Acemoglu §21.7, Figure 21.12, Exercise 21.19(3))

Proof of the deferred statement `unifiedTrap_CooperativeConvergence` (Hirsch's convergence theorem
for planar cooperative systems; Smith, *Monotone Dynamical Systems*, 1995, Ch. 3), and the
unconditional form of the global part of Exercise 21.19(3).

Route. Along a solution `(k, x)` of `k̇ = F(k, x)`, `ẋ = G(k, x)` with `F, G` of class `C¹`, the
velocity `(v, w) = (F(k, x), G(k, x))` is differentiable by the chain rule and solves the linear
system `v̇ = a v + b w`, `ẇ = c v + d w` with `a = F_k`, `b = F_x ≥ 0`, `c = G_k ≥ 0`, `d = G_x`
evaluated along the orbit (no second derivatives of the path are needed).

* `unifiedTrap_negPartSq_hasDerivAt`: `y ↦ min(y, 0)²` is differentiable with derivative
  `2 min(y, 0)`.
* `unifiedTrap_cooperative_quadrant_invariant`: for a linear system with nonnegative off-diagonal
  coefficients and bounded coefficients, the closed positive quadrant is forward invariant (a
  Gronwall argument on `N = min(v, 0)² + min(w, 0)²`, which satisfies `Ṅ ≤ 4 K N`, `N(s) = 0`).
* `unifiedTrap_cooperative_eventual_sign`: hence each of `v`, `w` eventually has a constant
  weak sign (enter `{v, w ≥ 0}` or `{v, w ≤ 0}` and stay, or stay in the open mixed quadrants,
  where the intermediate value theorem fixes the signs).
* `unifiedTrap_monotoneOn_bdd_tendsto`, `unifiedTrap_deriv_limit_zero`: eventually monotone
  bounded functions converge; if `f → M` and `f' → L` then `L = 0`.
* `unifiedTrap_CooperativeConvergence_holds`: the deferred statement, exactly as stated.
* `exercise_21_19_3_global_unconditional`: Exercise 21.19(3), second part, and Figure 21.12
  without the hypothesis.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section CooperativeConvergence

/-- The squared negative part `y ↦ min(y, 0)²` has derivative `2 min(y, 0)` everywhere. -/
theorem unifiedTrap_negPartSq_hasDerivAt (y : ℝ) :
    HasDerivAt (fun z : ℝ => (min z 0) ^ 2) (2 * min y 0) y := by
  have hne : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun z : ℝ => (min z 0) ^ 2) (2 * min z 0) z := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have hev : (fun w : ℝ => (min w 0) ^ 2) =ᶠ[𝓝 z] fun w => w ^ 2 := by
        filter_upwards [Iio_mem_nhds h] with w hw
        rw [min_eq_left (le_of_lt hw)]
      rw [min_eq_left h.le]
      have := (hasDerivAt_pow 2 z).congr_of_eventuallyEq hev
      simpa using this
    · have hev : (fun w : ℝ => (min w 0) ^ 2) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h] with w hw
        rw [min_eq_right (le_of_lt hw)]
        ring
      rw [min_eq_right h.le, mul_zero]
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
  rcases eq_or_ne y 0 with h | h
  · subst h
    exact hasDerivAt_of_hasDerivAt_of_ne (fun z hz => hne z hz)
      ((continuous_id.min continuous_const).pow 2).continuousAt
      (continuous_const.mul (continuous_id.min continuous_const)).continuousAt
  · exact hne y h

/-- Forward invariance of the closed positive quadrant for a planar linear cooperative system
`v̇ = a v + b w`, `ẇ = c v + d w` on `[s, ∞)` with `b, c ≥ 0` and coefficients bounded by `K`:
if `v(s), w(s) ≥ 0` then `v(t), w(t) ≥ 0` for all `t ≥ s`. -/
theorem unifiedTrap_cooperative_quadrant_invariant {v w a b c d : ℝ → ℝ} {K s : ℝ}
    (hv : ∀ t, s ≤ t → HasDerivAt v (a t * v t + b t * w t) t)
    (hw : ∀ t, s ≤ t → HasDerivAt w (c t * v t + d t * w t) t)
    (hb : ∀ t, s ≤ t → 0 ≤ b t) (hc : ∀ t, s ≤ t → 0 ≤ c t)
    (hK : ∀ t, s ≤ t → |a t| ≤ K ∧ |b t| ≤ K ∧ |c t| ≤ K ∧ |d t| ≤ K)
    (hv0 : 0 ≤ v s) (hw0 : 0 ≤ w s) : ∀ t, s ≤ t → 0 ≤ v t ∧ 0 ≤ w t := by
  have hN : ∀ t, s ≤ t → HasDerivAt (fun t => (min (v t) 0) ^ 2 + (min (w t) 0) ^ 2)
      (2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t)) t := by
    intro t ht
    have h1 := (unifiedTrap_negPartSq_hasDerivAt (v t)).comp t (hv t ht)
    have h2 := (unifiedTrap_negPartSq_hasDerivAt (w t)).comp t (hw t ht)
    exact h1.add h2
  have hbound : ∀ t, s ≤ t → 2 * min (v t) 0 * (a t * v t + b t * w t) +
      2 * min (w t) 0 * (c t * v t + d t * w t) ≤
        4 * K * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2) := by
    intro t ht
    obtain ⟨ha, hb', hc', hd⟩ := hK t ht
    have hbt := hb t ht
    have hct := hc t ht
    have hm0 : min (v t) 0 ≤ 0 := min_le_right _ _
    have hn0 : min (w t) 0 ≤ 0 := min_le_right _ _
    have hmv : min (v t) 0 * v t = (min (v t) 0) ^ 2 := by
      rcases le_total (v t) 0 with h | h
      · rw [min_eq_left h, sq]
      · rw [min_eq_right h]; ring
    have hnw : min (w t) 0 * w t = (min (w t) 0) ^ 2 := by
      rcases le_total (w t) 0 with h | h
      · rw [min_eq_left h, sq]
      · rw [min_eq_right h]; ring
    have hmw : min (v t) 0 * w t ≤ min (v t) 0 * min (w t) 0 :=
      mul_le_mul_of_nonpos_left (min_le_left _ _) hm0
    have hnv : min (w t) 0 * v t ≤ min (w t) 0 * min (v t) 0 :=
      mul_le_mul_of_nonpos_left (min_le_left _ _) hn0
    have hmn0 : 0 ≤ min (v t) 0 * min (w t) 0 := mul_nonneg_of_nonpos_of_nonpos hm0 hn0
    have hmn : 2 * (min (v t) 0 * min (w t) 0) ≤ (min (v t) 0) ^ 2 + (min (w t) 0) ^ 2 := by
      nlinarith [sq_nonneg (min (v t) 0 - min (w t) 0)]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans ha
    have ha' : a t * (min (v t) 0) ^ 2 ≤ K * (min (v t) 0) ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) (sq_nonneg _)
    have hd' : d t * (min (w t) 0) ^ 2 ≤ K * (min (w t) 0) ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (sq_nonneg _)
    have hb2 : b t * (min (v t) 0 * w t) ≤ K * (min (v t) 0 * min (w t) 0) :=
      (mul_le_mul_of_nonneg_left hmw hbt).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb') hmn0)
    have hc2 : c t * (min (w t) 0 * v t) ≤ K * (min (v t) 0 * min (w t) 0) := by
      have h1 := mul_le_mul_of_nonneg_left hnv hct
      have h2 := mul_le_mul_of_nonneg_right ((le_abs_self (c t)).trans hc') hmn0
      rw [mul_comm (min (w t) 0) (min (v t) 0)] at h1
      exact h1.trans h2
    have hKmn := mul_le_mul_of_nonneg_left hmn hK0
    have e : 2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t) =
        2 * (a t * (min (v t) 0 * v t)) + 2 * (b t * (min (v t) 0 * w t)) +
          2 * (c t * (min (w t) 0 * v t)) + 2 * (d t * (min (w t) 0 * w t)) := by ring
    rw [e, hmv, hnw]
    nlinarith
  have hφ : ∀ t, s ≤ t → HasDerivAt
      (fun t => Real.exp (-(4 * K) * t) * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2))
      (Real.exp (-(4 * K) * t) * ((2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t)) -
          4 * K * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2))) t := by
    intro t ht
    have he := ((hasDerivAt_id' t).const_mul (-(4 * K))).exp
    exact (he.mul (hN t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn
      (fun t => Real.exp (-(4 * K) * t) * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2)) (Ici s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
      (f' := fun t => Real.exp (-(4 * K) * t) * ((2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t)) -
          4 * K * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2))) ?_ ?_ ?_
    · exact fun t ht => (hφ t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hφ t (le_of_lt ht)).hasDerivWithinAt
    · rw [interior_Ici]
      intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hbound t (le_of_lt ht)])
  intro t ht
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [min_eq_right hv0, min_eq_right hw0] at h1
  have hNt : (min (v t) 0) ^ 2 + (min (w t) 0) ^ 2 ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos (Real.exp_pos (-(4 * K) * t)) h
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, mul_zero] at h1
    linarith
  constructor
  · by_contra h
    push Not at h
    have e : min (v t) 0 = v t := min_eq_left h.le
    rw [e] at hNt
    nlinarith [sq_nonneg (min (w t) 0)]
  · by_contra h
    push Not at h
    have e : min (w t) 0 = w t := min_eq_left h.le
    rw [e] at hNt
    nlinarith [sq_nonneg (min (v t) 0)]

/-- For a planar linear cooperative system on `[0, ∞)` with bounded coefficients, each component
eventually has a constant weak sign. -/
theorem unifiedTrap_cooperative_eventual_sign {v w a b c d : ℝ → ℝ} {K : ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (a t * v t + b t * w t) t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (c t * v t + d t * w t) t)
    (hb : ∀ t, 0 ≤ t → 0 ≤ b t) (hc : ∀ t, 0 ≤ t → 0 ≤ c t)
    (hK : ∀ t, 0 ≤ t → |a t| ≤ K ∧ |b t| ≤ K ∧ |c t| ≤ K ∧ |d t| ≤ K) :
    ∃ s, 0 ≤ s ∧ ((∀ t, s ≤ t → 0 ≤ v t) ∨ (∀ t, s ≤ t → v t ≤ 0)) ∧
      ((∀ t, s ≤ t → 0 ≤ w t) ∨ (∀ t, s ≤ t → w t ≤ 0)) := by
  by_cases hpos : ∃ s, 0 ≤ s ∧ 0 ≤ v s ∧ 0 ≤ w s
  · obtain ⟨s, hs, hvs, hws⟩ := hpos
    have := unifiedTrap_cooperative_quadrant_invariant (s := s)
      (fun t ht => hv t (hs.trans ht)) (fun t ht => hw t (hs.trans ht))
      (fun t ht => hb t (hs.trans ht)) (fun t ht => hc t (hs.trans ht))
      (fun t ht => hK t (hs.trans ht)) hvs hws
    exact ⟨s, hs, Or.inl fun t ht => (this t ht).1, Or.inl fun t ht => (this t ht).2⟩
  by_cases hneg : ∃ s, 0 ≤ s ∧ v s ≤ 0 ∧ w s ≤ 0
  · obtain ⟨s, hs, hvs, hws⟩ := hneg
    have := unifiedTrap_cooperative_quadrant_invariant (v := fun t => -v t)
      (w := fun t => -w t) (a := a) (b := b) (c := c) (d := d) (s := s)
      (fun t ht => ((hv t (hs.trans ht)).neg).congr_deriv (by ring))
      (fun t ht => ((hw t (hs.trans ht)).neg).congr_deriv (by ring))
      (fun t ht => hb t (hs.trans ht)) (fun t ht => hc t (hs.trans ht))
      (fun t ht => hK t (hs.trans ht)) (neg_nonneg.2 hvs) (neg_nonneg.2 hws)
    exact ⟨s, hs, Or.inr fun t ht => neg_nonneg.1 (this t ht).1,
      Or.inr fun t ht => neg_nonneg.1 (this t ht).2⟩
  push Not at hpos hneg
  have hv0 : ∀ t, 0 ≤ t → v t ≠ 0 := by
    intro t ht h
    have h1 := hpos t ht h.ge
    have h2 := hneg t ht h.le
    linarith
  have hcont : ContinuousOn v (Ici 0) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hv0 0 le_rfl) with h0 | h0
  · have hall : ∀ t, 0 ≤ t → v t < 0 := by
      intro t ht
      by_contra h
      push Not at h
      obtain ⟨r, hr, hr0⟩ :=
        intermediate_value_Icc ht (hcont.mono Icc_subset_Ici_self) ⟨h0.le, h⟩
      exact hv0 r hr.1 hr0
    exact ⟨0, le_rfl, Or.inr fun t ht => (hall t ht).le,
      Or.inl fun t ht => (hneg t ht (hall t ht).le).le⟩
  · have hall : ∀ t, 0 ≤ t → 0 < v t := by
      intro t ht
      by_contra h
      push Not at h
      obtain ⟨r, hr, hr0⟩ :=
        intermediate_value_Icc' ht (hcont.mono Icc_subset_Ici_self) ⟨h, h0.le⟩
      exact hv0 r hr.1 hr0
    exact ⟨0, le_rfl, Or.inl fun t ht => (hall t ht).le,
      Or.inr fun t ht => (hpos t ht (hall t ht).le).le⟩

/-- A function that is monotone or antitone on `[s, ∞)` and bounded there converges. -/
theorem unifiedTrap_monotoneOn_bdd_tendsto {f : ℝ → ℝ} {s R : ℝ}
    (hm : MonotoneOn f (Ici s) ∨ AntitoneOn f (Ici s)) (hR : ∀ t, s ≤ t → |f t| ≤ R) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  have hev : (fun t => f (max t s)) =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [max_eq_left ht]
  have hgR : ∀ t, |f (max t s)| ≤ R := fun t => hR _ (le_max_right _ _)
  rcases hm with hm | hm
  · have hg : Monotone fun t => f (max t s) := fun p q hpq =>
      hm (mem_Ici.2 (le_max_right p s)) (mem_Ici.2 (le_max_right q s)) (max_le_max hpq le_rfl)
    refine ⟨_, (tendsto_atTop_ciSup hg ⟨R, ?_⟩).congr' hev⟩
    rintro _ ⟨t, rfl⟩
    exact (le_abs_self _).trans (hgR t)
  · have hg : Antitone fun t => f (max t s) := fun p q hpq =>
      hm (mem_Ici.2 (le_max_right p s)) (mem_Ici.2 (le_max_right q s)) (max_le_max hpq le_rfl)
    refine ⟨_, (tendsto_atTop_ciInf hg ⟨-R, ?_⟩).congr' hev⟩
    rintro _ ⟨t, rfl⟩
    have := hgR t
    have := neg_abs_le (f (max t s))
    linarith

/-- If `f` is differentiable on `[0, ∞)`, `f → M` and `f' → L`, then `L ≤ 0`. -/
theorem unifiedTrap_deriv_limit_nonpos {f f' : ℝ → ℝ} {L M : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hf : Tendsto f atTop (𝓝 M))
    (hf' : Tendsto f' atTop (𝓝 L)) : L ≤ 0 := by
  by_contra hL
  push Not at hL
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hf'.eventually (lt_mem_nhds (half_lt_self hL)))
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (lt_add_one M)))
  set T := max (max T1 T2) 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  have hT1T : T1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT2T : T2 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hD : ∀ t, T ≤ t → HasDerivAt (fun t => f t - L / 2 * t) (f' t - L / 2 * 1) t :=
    fun t ht => (hd t (hT0.trans ht)).sub ((hasDerivAt_id' t).const_mul (L / 2))
  have hmono : MonotoneOn (fun t => f t - L / 2 * t) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (f' := fun t => f' t - L / 2 * 1) ?_ ?_ ?_
    · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hD t (le_of_lt ht)).hasDerivWithinAt
    · rw [interior_Ici]
      intro t ht
      have := hT1 t (hT1T.trans (le_of_lt ht))
      linarith
  set A := M + 1 - f T with hA
  have hpos : 0 ≤ 2 * |A| / L := by positivity
  have hTt : T ≤ T + 2 * |A| / L := by linarith
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hTt) hTt
  have hcalc : L / 2 * (T + 2 * |A| / L - T) = |A| := by
    field_simp
    ring
  have h2 := hT2 (T + 2 * |A| / L) (hT2T.trans hTt)
  simp only at h
  nlinarith [le_abs_self A]

/-- If `f` is differentiable on `[0, ∞)`, `f → M` and `f' → L`, then `L = 0`. -/
theorem unifiedTrap_deriv_limit_zero {f f' : ℝ → ℝ} {L M : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hf : Tendsto f atTop (𝓝 M))
    (hf' : Tendsto f' atTop (𝓝 L)) : L = 0 := by
  have h1 := unifiedTrap_deriv_limit_nonpos hd hf hf'
  have h2 := unifiedTrap_deriv_limit_nonpos (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hd t ht).neg) hf.neg hf'.neg
  linarith

/-- A linear functional on `ℝ × ℝ` in coordinates: `L(u, w) = u L(1, 0) + w L(0, 1)`. -/
theorem unifiedTrap_clm_prod_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u w : ℝ) :
    L (u, w) = u * L (1, 0) + w * L (0, 1) := by
  have h : ((u, w) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The coordinates `L(1, 0)`, `L(0, 1)` of a linear functional on `ℝ × ℝ` are bounded by its
operator norm. -/
theorem unifiedTrap_clm_coord_bound (L : ℝ × ℝ →L[ℝ] ℝ) {M : ℝ} (hL : ‖L‖ ≤ M) :
    |L (1, 0)| ≤ M ∧ |L (0, 1)| ≤ M := by
  have h1 := L.le_opNorm ((1 : ℝ), (0 : ℝ))
  have h2 := L.le_opNorm ((0 : ℝ), (1 : ℝ))
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
  rw [n1, mul_one, Real.norm_eq_abs] at h1
  rw [n2, mul_one, Real.norm_eq_abs] at h2
  exact ⟨h1.trans hL, h2.trans hL⟩

/-- Acemoglu, §21.7, MS p. 911 (Figure 21.12): the planar cooperative convergence theorem (Hirsch),
`unifiedTrap_CooperativeConvergence`, proved exactly as stated: for `C¹` vector fields `F, G` on
an open set `U` with `∂F/∂x ≥ 0` and `∂G/∂k ≥ 0`, every solution on `[0, ∞)` whose orbit stays
in a compact subset of `U` converges to an equilibrium in `U`. -/
theorem unifiedTrap_CooperativeConvergence_holds : unifiedTrap_CooperativeConvergence := by
  intro F G U LF LG _ hd hcF hcG hcoop k x hpath hbdd
  obtain ⟨C, hCU, hC, hkx⟩ := hbdd
  obtain ⟨MF, hMF⟩ := hC.exists_bound_of_continuousOn (hcF.mono hCU)
  obtain ⟨MG, hMG⟩ := hC.exists_bound_of_continuousOn (hcG.mono hCU)
  have hmem : ∀ t, 0 ≤ t → (k t, x t) ∈ U := fun t ht => hCU (hkx t ht)
  have hv : ∀ t, 0 ≤ t → HasDerivAt (fun t => F (k t) (x t))
      (LF (k t, x t) (1, 0) * F (k t) (x t) + LF (k t, x t) (0, 1) * G (k t) (x t)) t := by
    intro t ht
    have hp := (hpath t ht).1.prodMk (hpath t ht).2
    have := (hd _ (hmem t ht)).1.comp_hasDerivAt t hp
    rw [unifiedTrap_clm_prod_apply] at this
    exact this.congr_deriv (by ring)
  have hw : ∀ t, 0 ≤ t → HasDerivAt (fun t => G (k t) (x t))
      (LG (k t, x t) (1, 0) * F (k t) (x t) + LG (k t, x t) (0, 1) * G (k t) (x t)) t := by
    intro t ht
    have hp := (hpath t ht).1.prodMk (hpath t ht).2
    have := (hd _ (hmem t ht)).2.comp_hasDerivAt t hp
    rw [unifiedTrap_clm_prod_apply] at this
    exact this.congr_deriv (by ring)
  have hK : ∀ t, 0 ≤ t → |LF (k t, x t) (1, 0)| ≤ max MF MG ∧
      |LF (k t, x t) (0, 1)| ≤ max MF MG ∧ |LG (k t, x t) (1, 0)| ≤ max MF MG ∧
      |LG (k t, x t) (0, 1)| ≤ max MF MG := by
    intro t ht
    have h1 := unifiedTrap_clm_coord_bound (LF (k t, x t))
      ((hMF _ (hkx t ht)).trans (le_max_left MF MG))
    have h2 := unifiedTrap_clm_coord_bound (LG (k t, x t))
      ((hMG _ (hkx t ht)).trans (le_max_right MF MG))
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  obtain ⟨s, hs, hvs, hws⟩ := unifiedTrap_cooperative_eventual_sign hv hw
    (fun t ht => (hcoop _ (hmem t ht)).1) (fun t ht => (hcoop _ (hmem t ht)).2) hK
  have hkm : MonotoneOn k (Ici s) ∨ AntitoneOn k (Ici s) := by
    rcases hvs with h | h
    · left
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (f' := fun t => F (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).1.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).1.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
    · right
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
        (f' := fun t => F (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).1.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).1.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
  have hxm : MonotoneOn x (Ici s) ∨ AntitoneOn x (Ici s) := by
    rcases hws with h | h
    · left
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (f' := fun t => G (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).2.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).2.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
    · right
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
        (f' := fun t => G (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).2.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).2.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨L1, hk⟩ := unifiedTrap_monotoneOn_bdd_tendsto (R := R) hkm fun t ht => by
    have := norm_fst_le (k t, x t)
    have := hR _ (hkx t (hs.trans ht))
    rw [← Real.norm_eq_abs]
    linarith
  obtain ⟨L2, hx⟩ := unifiedTrap_monotoneOn_bdd_tendsto (R := R) hxm fun t ht => by
    have := norm_snd_le (k t, x t)
    have := hR _ (hkx t (hs.trans ht))
    rw [← Real.norm_eq_abs]
    linarith
  have hlim : Tendsto (fun t => (k t, x t)) atTop (𝓝 (L1, L2)) := hk.prodMk_nhds hx
  have hpC : (L1, L2) ∈ C := hC.isClosed.mem_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hkx t ht)
  have hpU := hCU hpC
  have hFlim : Tendsto (fun t => F (k t) (x t)) atTop (𝓝 (F L1 L2)) :=
    (hd _ hpU).1.continuousAt.tendsto.comp hlim
  have hGlim : Tendsto (fun t => G (k t) (x t)) atTop (𝓝 (G L1 L2)) :=
    (hd _ hpU).2.continuousAt.tendsto.comp hlim
  exact ⟨(L1, L2), hpU, unifiedTrap_deriv_limit_zero (fun t ht => (hpath t ht).1) hk hFlim,
    unifiedTrap_deriv_limit_zero (fun t ht => (hpath t ht).2) hx hGlim, hk, hx⟩

/-- Acemoglu, Exercise 21.19(3), second part, MS p. 923, and §21.7, MS p. 911 (Figure 21.12),
unconditionally: if (21.66)–(21.67) is cooperative on the open set `U` (`f_x ≥ 0`, `g_k ≥ 0`,
`C¹`) and `(k*, x*)` is its only steady state in `U`, every solution whose orbit stays in a compact
subset of `U` converges to `(k*, x*)`. -/
theorem exercise_21_19_3_global_unconditional
    {f g : ℝ → ℝ → ℝ} {s δ ks xs : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Lf Lg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (hs : 0 ≤ s)
    (hd : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2) (Lf p) p ∧
      HasFDerivAt (fun q : ℝ × ℝ => g q.1 q.2) (Lg p) p)
    (hcf : ContinuousOn Lf U) (hcg : ContinuousOn Lg U)
    (hcoop : ∀ p ∈ U, 0 ≤ Lf p (0, 1) ∧ 0 ≤ Lg p (1, 0))
    (huniq : ∀ p ∈ U, s * f p.1 p.2 - δ * p.1 = 0 → g p.1 p.2 = 0 → p = (ks, xs))
    {k x : ℝ → ℝ}
    (hpath : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) (x t) - δ * k t) t ∧
      HasDerivAt x (g (k t) (x t)) t)
    (hbdd : ∃ C ⊆ U, IsCompact C ∧ ∀ t, 0 ≤ t → (k t, x t) ∈ C) :
    Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) :=
  exercise_21_19_3_global unifiedTrap_CooperativeConvergence_holds hU hs hd hcf hcg hcoop huniq
    hpath hbdd

end CooperativeConvergence

end Acemoglu.DevelopmentTraps

set_option linter.style.longLine false
#print axioms Acemoglu.DevelopmentTraps.finDev_wage
#print axioms Acemoglu.DevelopmentTraps.finDev_valueN
#print axioms Acemoglu.DevelopmentTraps.finDev_valueF
#print axioms Acemoglu.DevelopmentTraps.finDev_threshold
#print axioms Acemoglu.DevelopmentTraps.finDev_ratio_bounds
#print axioms Acemoglu.DevelopmentTraps.finDev_threshold_pos
#print axioms Acemoglu.DevelopmentTraps.finDev_threshold_gt
#print axioms Acemoglu.DevelopmentTraps.finDev_threshold_sub
#print axioms Acemoglu.DevelopmentTraps.finDev_threshold_join
#print axioms Acemoglu.DevelopmentTraps.finDev_value_diff
#print axioms Acemoglu.DevelopmentTraps.equation_21_3
#print axioms Acemoglu.DevelopmentTraps.section_21_1_threshold_indep_R
#print axioms Acemoglu.DevelopmentTraps.finDev_wage_pos
#print axioms Acemoglu.DevelopmentTraps.finDev_wage_strictMono
#print axioms Acemoglu.DevelopmentTraps.finDev_participation
#print axioms Acemoglu.DevelopmentTraps.equation_21_4
#print axioms Acemoglu.DevelopmentTraps.section_21_1_participation_mono
#print axioms Acemoglu.DevelopmentTraps.section_21_1_participation_anti_xi
#print axioms Acemoglu.DevelopmentTraps.finDev_return
#print axioms Acemoglu.DevelopmentTraps.finDev_return_sub_ge
#print axioms Acemoglu.DevelopmentTraps.finDev_return_le
#print axioms Acemoglu.DevelopmentTraps.finDev_return_integrable
#print axioms Acemoglu.DevelopmentTraps.finDev_next
#print axioms Acemoglu.DevelopmentTraps.equation_21_5
#print axioms Acemoglu.DevelopmentTraps.section_21_1_next_strictMono
#print axioms Acemoglu.DevelopmentTraps.section_21_1_cutoff_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_1_full_participation
#print axioms Acemoglu.DevelopmentTraps.finDev_solow_next
#print axioms Acemoglu.DevelopmentTraps.finDev_next_autarky
#print axioms Acemoglu.DevelopmentTraps.finDev_next_le
#print axioms Acemoglu.DevelopmentTraps.exercise_21_2_1
#print axioms Acemoglu.DevelopmentTraps.exercise_21_2_1_printed_false
#print axioms Acemoglu.DevelopmentTraps.finDev_rpow_half
#print axioms Acemoglu.DevelopmentTraps.exercise_21_2_2
#print axioms Acemoglu.DevelopmentTraps.exercise_21_2_3
#print axioms Acemoglu.DevelopmentTraps.exercise_21_2_3_printed_false
#print axioms Acemoglu.DevelopmentTraps.finDev_portfolioValue
#print axioms Acemoglu.DevelopmentTraps.finDev_optimalShare
#print axioms Acemoglu.DevelopmentTraps.finDev_optimalShare_bounds
#print axioms Acemoglu.DevelopmentTraps.exercise_21_1_optimal_share
#print axioms Acemoglu.DevelopmentTraps.exercise_21_1_certainty_equivalent
#print axioms Acemoglu.DevelopmentTraps.finDev_threshold_strictMono
#print axioms Acemoglu.DevelopmentTraps.exercise_21_1
#print axioms Acemoglu.DevelopmentTraps.malthus_bracket
#print axioms Acemoglu.DevelopmentTraps.malthus_bracket_gap
#print axioms Acemoglu.DevelopmentTraps.malthus_bracket_max
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_fertility
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_consumption
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_consumption_printed_false
#print axioms Acemoglu.DevelopmentTraps.malthus_rpow_neg_fixed_iff
#print axioms Acemoglu.DevelopmentTraps.malthus_rpow_root_iff
#print axioms Acemoglu.DevelopmentTraps.malthus_next
#print axioms Acemoglu.DevelopmentTraps.malthus_steady
#print axioms Acemoglu.DevelopmentTraps.equation_21_10
#print axioms Acemoglu.DevelopmentTraps.equation_21_10_book_form
#print axioms Acemoglu.DevelopmentTraps.malthus_next_eq_solow
#print axioms Acemoglu.DevelopmentTraps.malthus_exponent_bounds
#print axioms Acemoglu.DevelopmentTraps.malthus_saving_pos
#print axioms Acemoglu.DevelopmentTraps.malthus_params
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_next_strictMonoOn
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_next_strictConcaveOn
#print axioms Acemoglu.DevelopmentTraps.malthus_steady_pos
#print axioms Acemoglu.DevelopmentTraps.malthus_steady_eq_solow
#print axioms Acemoglu.DevelopmentTraps.malthus_next_steady
#print axioms Acemoglu.DevelopmentTraps.equation_21_11
#print axioms Acemoglu.DevelopmentTraps.malthus_steady_unique
#print axioms Acemoglu.DevelopmentTraps.malthus_path
#print axioms Acemoglu.DevelopmentTraps.malthus_path_eq_solow
#print axioms Acemoglu.DevelopmentTraps.malthus_path_succ
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_global_stability
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_path_closed_form
#print axioms Acemoglu.DevelopmentTraps.malthus_wage
#print axioms Acemoglu.DevelopmentTraps.malthus_wage_strictAnti
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_wages
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_consumption_steady
#print axioms Acemoglu.DevelopmentTraps.section_21_2_1_consumption_tendsto
#print axioms Acemoglu.DevelopmentTraps.exercise_21_3_printed_false
#print axioms Acemoglu.DevelopmentTraps.exercise_21_3_law
#print axioms Acemoglu.DevelopmentTraps.exercise_21_3_log_ar1
#print axioms Acemoglu.DevelopmentTraps.malthus_stochPath
#print axioms Acemoglu.DevelopmentTraps.malthus_stochPath_succ
#print axioms Acemoglu.DevelopmentTraps.malthus_stochPath_pos
#print axioms Acemoglu.DevelopmentTraps.exercise_21_3_band_invariant
#print axioms Acemoglu.DevelopmentTraps.exercise_21_3_log_bound
#print axioms Acemoglu.DevelopmentTraps.exercise_21_3_wage_cycle
#print axioms Acemoglu.DevelopmentTraps.equation_21_17
#print axioms Acemoglu.DevelopmentTraps.equation_21_18
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_quality_quantity
#print axioms Acemoglu.DevelopmentTraps.demogTransition_VU
#print axioms Acemoglu.DevelopmentTraps.demogTransition_VS
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_VU
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_VS
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_VU_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_VS_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_VU_tendsto
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_never_all_skilled
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_VU_ge
#print axioms Acemoglu.DevelopmentTraps.equation_21_20
#print axioms Acemoglu.DevelopmentTraps.equation_21_20_sharp
#print axioms Acemoglu.DevelopmentTraps.demogTransition_rpow_half
#print axioms Acemoglu.DevelopmentTraps.equation_21_20_printed_false
#print axioms Acemoglu.DevelopmentTraps.equation_21_21
#print axioms Acemoglu.DevelopmentTraps.equation_21_21_book_form
#print axioms Acemoglu.DevelopmentTraps.demogTransition_rpow_ne
#print axioms Acemoglu.DevelopmentTraps.equation_21_21_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_2_2_first_lines_printed_false
#print axioms Acemoglu.DevelopmentTraps.equation_21_22
#print axioms Acemoglu.DevelopmentTraps.equation_21_22_printed_false
#print axioms Acemoglu.DevelopmentTraps.demogTransition_wage_at_U
#print axioms Acemoglu.DevelopmentTraps.equation_21_23_book_indifference
#print axioms Acemoglu.DevelopmentTraps.equation_21_23_printed_false
#print axioms Acemoglu.DevelopmentTraps.equation_21_23
#print axioms Acemoglu.DevelopmentTraps.surplusLabourWage
#print axioms Acemoglu.DevelopmentTraps.surplusLabour_wage_pos
#print axioms Acemoglu.DevelopmentTraps.surplusLabour_wage_strictMono
#print axioms Acemoglu.DevelopmentTraps.surplusLabour_wage_continuousOn
#print axioms Acemoglu.DevelopmentTraps.equation_21_28
#print axioms Acemoglu.DevelopmentTraps.equation_21_29
#print axioms Acemoglu.DevelopmentTraps.equation_21_27
#print axioms Acemoglu.DevelopmentTraps.surplusLabourMigration
#print axioms Acemoglu.DevelopmentTraps.equation_21_26_printed_empty
#print axioms Acemoglu.DevelopmentTraps.equation_21_26_rate
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_rural_decay
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_nu_decay
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_nu_hasDerivAt
#print axioms Acemoglu.DevelopmentTraps.surplusLabour_eventually_gt
#print axioms Acemoglu.DevelopmentTraps.surplusLabour_eventually_lt
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_tendsto_khat
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_tendsto_khat_instance
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_case_one
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_plateau_rate_pos
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_case_two
#print axioms Acemoglu.DevelopmentTraps.exercise_21_4
#print axioms Acemoglu.DevelopmentTraps.exercise_21_4_migration_starts
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_case_two_instance
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_case_one_instance
#print axioms Acemoglu.DevelopmentTraps.section_21_3_1_case_one_instance_applies
#print axioms Acemoglu.DevelopmentTraps.communityEnfEqm
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_eqm_mono
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_eqm_mono_X
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_eqm_anti_xi
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_eqm_existsUnique
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_sqrt_assumptions
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_sqrt_eqm
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_growth_anti_xi
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_no_trap
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_trap_printed_false
#print axioms Acemoglu.DevelopmentTraps.communityEnf_path_comparison
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_slower_with_xi
#print axioms Acemoglu.DevelopmentTraps.section_21_3_2_path_instance
#print axioms Acemoglu.DevelopmentTraps.dualEconomyFeasible
#print axioms Acemoglu.DevelopmentTraps.dualEconomyOptimal
#print axioms Acemoglu.DevelopmentTraps.dualEconomyKKT
#print axioms Acemoglu.DevelopmentTraps.dualEconomyChord
#print axioms Acemoglu.DevelopmentTraps.dualEconomyAtom
#print axioms Acemoglu.DevelopmentTraps.dualEconomyTwoPoint
#print axioms Acemoglu.DevelopmentTraps.dualEconomyAtom_integrable
#print axioms Acemoglu.DevelopmentTraps.dualEconomyAtom_integral
#print axioms Acemoglu.DevelopmentTraps.dualEconomyAtom_compl
#print axioms Acemoglu.DevelopmentTraps.dualEconomyAtom_isFinite
#print axioms Acemoglu.DevelopmentTraps.dualEconomy_pair
#print axioms Acemoglu.DevelopmentTraps.equation_21_31_weak_duality
#print axioms Acemoglu.DevelopmentTraps.equation_21_31_sufficient
#print axioms Acemoglu.DevelopmentTraps.equation_21_31_support
#print axioms Acemoglu.DevelopmentTraps.equation_21_31_support_of_optimal
#print axioms Acemoglu.DevelopmentTraps.section_21_3_3_twoPoint_feasible
#print axioms Acemoglu.DevelopmentTraps.section_21_3_3_twoPoint_value
#print axioms Acemoglu.DevelopmentTraps.exercise_21_6_3
#print axioms Acemoglu.DevelopmentTraps.exercise_21_6_3_convex
#print axioms Acemoglu.DevelopmentTraps.section_21_3_3_twoPoint_optimal_iff
#print axioms Acemoglu.DevelopmentTraps.section_21_3_3_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_3_3_density_lt
#print axioms Acemoglu.DevelopmentTraps.section_21_3_3_density_not_attained
#print axioms Acemoglu.DevelopmentTraps.exercise_21_6_1
#print axioms Acemoglu.DevelopmentTraps.exercise_21_6_2
#print axioms Acemoglu.DevelopmentTraps.exercise_21_6_4
#print axioms Acemoglu.DevelopmentTraps.exercise_21_6_5
#print axioms Acemoglu.DevelopmentTraps.equation_21_44
#print axioms Acemoglu.DevelopmentTraps.equation_21_46
#print axioms Acemoglu.DevelopmentTraps.bigPush_markup_hasDerivAt
#print axioms Acemoglu.DevelopmentTraps.bigPush_markup_strictMonoOn
#print axioms Acemoglu.DevelopmentTraps.bigPush_markup_strictAntiOn
#print axioms Acemoglu.DevelopmentTraps.section_21_5_monopoly_price
#print axioms Acemoglu.DevelopmentTraps.equation_21_47_limit_price
#print axioms Acemoglu.DevelopmentTraps.equation_21_47_limit_price_unique
#print axioms Acemoglu.DevelopmentTraps.equation_21_48
#print axioms Acemoglu.DevelopmentTraps.section_21_5_wage_one
#print axioms Acemoglu.DevelopmentTraps.section_21_5_wage_one_of_demand
#print axioms Acemoglu.DevelopmentTraps.section_21_5_income_accounting_second_root
#print axioms Acemoglu.DevelopmentTraps.equation_21_49
#print axioms Acemoglu.DevelopmentTraps.equation_21_49_gt
#print axioms Acemoglu.DevelopmentTraps.equation_21_49_theta_zero
#print axioms Acemoglu.DevelopmentTraps.section_21_5_profit_N
#print axioms Acemoglu.DevelopmentTraps.section_21_5_profit_I
#print axioms Acemoglu.DevelopmentTraps.section_21_5_delta_pi_N
#print axioms Acemoglu.DevelopmentTraps.section_21_5_delta_pi_I
#print axioms Acemoglu.DevelopmentTraps.equation_21_51
#print axioms Acemoglu.DevelopmentTraps.section_21_5_theta_zero
#print axioms Acemoglu.DevelopmentTraps.equation_21_51_instance_linear
#print axioms Acemoglu.DevelopmentTraps.equation_21_51_instance
#print axioms Acemoglu.DevelopmentTraps.bigPush_utility
#print axioms Acemoglu.DevelopmentTraps.bigPush_welfare
#print axioms Acemoglu.DevelopmentTraps.bigPush_utility_tangent
#print axioms Acemoglu.DevelopmentTraps.exercise_21_8
#print axioms Acemoglu.DevelopmentTraps.exercise_21_8_instance
#print axioms Acemoglu.DevelopmentTraps.frontierDelta
#print axioms Acemoglu.DevelopmentTraps.equation_21_34
#print axioms Acemoglu.DevelopmentTraps.section_21_4_limit_price
#print axioms Acemoglu.DevelopmentTraps.section_21_4_delta_strictMonoOn
#print axioms Acemoglu.DevelopmentTraps.equation_21_38
#print axioms Acemoglu.DevelopmentTraps.frontierLine
#print axioms Acemoglu.DevelopmentTraps.frontierIter
#print axioms Acemoglu.DevelopmentTraps.frontierLine_sub_fixed
#print axioms Acemoglu.DevelopmentTraps.equation_21_38_closed
#print axioms Acemoglu.DevelopmentTraps.equation_21_38_tendsto
#print axioms Acemoglu.DevelopmentTraps.equation_21_38_diverges
#print axioms Acemoglu.DevelopmentTraps.equation_21_38_limit_one
#print axioms Acemoglu.DevelopmentTraps.equation_21_38_printed_false
#print axioms Acemoglu.DevelopmentTraps.frontierAhat
#print axioms Acemoglu.DevelopmentTraps.equation_21_41
#print axioms Acemoglu.DevelopmentTraps.equation_21_41_gt
#print axioms Acemoglu.DevelopmentTraps.equation_21_41_mem
#print axioms Acemoglu.DevelopmentTraps.equation_21_41_printed_false
#print axioms Acemoglu.DevelopmentTraps.frontierAtrap
#print axioms Acemoglu.DevelopmentTraps.section_21_4_atrap_fixed
#print axioms Acemoglu.DevelopmentTraps.section_21_4_atrap_lt_one
#print axioms Acemoglu.DevelopmentTraps.section_21_4_ahat_lt_atrap
#print axioms Acemoglu.DevelopmentTraps.frontierThresholdStep
#print axioms Acemoglu.DevelopmentTraps.frontierThresholdIter
#print axioms Acemoglu.DevelopmentTraps.frontierThresholdStep_of_lt
#print axioms Acemoglu.DevelopmentTraps.frontierThresholdStep_of_le
#print axioms Acemoglu.DevelopmentTraps.frontierThresholdIter_succ
#print axioms Acemoglu.DevelopmentTraps.frontier_line0_bounds
#print axioms Acemoglu.DevelopmentTraps.frontier_line1_lt_atrap
#print axioms Acemoglu.DevelopmentTraps.frontier_threshold_lt_one
#print axioms Acemoglu.DevelopmentTraps.section_21_4_threshold_tendsto_one
#print axioms Acemoglu.DevelopmentTraps.section_21_4_threshold_trap
#print axioms Acemoglu.DevelopmentTraps.section_21_4_growth_maximizing
#print axioms Acemoglu.DevelopmentTraps.section_21_4_underinvestment
#print axioms Acemoglu.DevelopmentTraps.section_21_4_sclerotic
#print axioms Acemoglu.DevelopmentTraps.section_21_4_nonconvergence_trap
#print axioms Acemoglu.DevelopmentTraps.section_21_4_instance
#print axioms Acemoglu.DevelopmentTraps.exercise_21_7_1
#print axioms Acemoglu.DevelopmentTraps.exercise_21_7_1_always_integrate
#print axioms Acemoglu.DevelopmentTraps.exercise_21_7_2
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_log_saving_optimal
#print axioms Acemoglu.DevelopmentTraps.equation_21_53
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_next
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_hstar
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_concave_branch
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_params
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_hstar_pos
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_hstar_fixed
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_one_lt_hstar
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_concave_fixed_unique
#print axioms Acemoglu.DevelopmentTraps.section_21_6_1_low_basin
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_high_invariant
#print axioms Acemoglu.DevelopmentTraps.section_21_6_1_high_basin
#print axioms Acemoglu.DevelopmentTraps.section_21_6_1_steady_states
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_longRun
#print axioms Acemoglu.DevelopmentTraps.section_21_6_1_longRun_tendsto
#print axioms Acemoglu.DevelopmentTraps.section_21_6_1_inequality_ambiguous
#print axioms Acemoglu.DevelopmentTraps.exercise_21_9
#print axioms Acemoglu.DevelopmentTraps.exercise_21_9_nonconvexity
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_uniformShare
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_uniformShare_eq
#print axioms Acemoglu.DevelopmentTraps.noBorrowing_longRunMean
#print axioms Acemoglu.DevelopmentTraps.exercise_21_10_poor
#print axioms Acemoglu.DevelopmentTraps.exercise_21_10_rich
#print axioms Acemoglu.DevelopmentTraps.exercise_21_10_small_dispersion
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_indirect_utility
#print axioms Acemoglu.DevelopmentTraps.galorZeira_incomeS
#print axioms Acemoglu.DevelopmentTraps.galorZeira_incomeU
#print axioms Acemoglu.DevelopmentTraps.galorZeira_f
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_threshold
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_threshold_utility
#print axioms Acemoglu.DevelopmentTraps.equation_21_55_unconstrained
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_f_lt_h
#print axioms Acemoglu.DevelopmentTraps.galorZeira_bu
#print axioms Acemoglu.DevelopmentTraps.galorZeira_bs
#print axioms Acemoglu.DevelopmentTraps.galorZeira_bn
#print axioms Acemoglu.DevelopmentTraps.galorZeira_next
#print axioms Acemoglu.DevelopmentTraps.galorZeira_next_eq_max_min
#print axioms Acemoglu.DevelopmentTraps.galorZeira_next_continuous
#print axioms Acemoglu.DevelopmentTraps.galorZeira_next_strictMono
#print axioms Acemoglu.DevelopmentTraps.galorZeira_xU
#print axioms Acemoglu.DevelopmentTraps.galorZeira_xS
#print axioms Acemoglu.DevelopmentTraps.galorZeira_xstar
#print axioms Acemoglu.DevelopmentTraps.galorZeira_xS_gt_h_iff
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.mk
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.delta_pos
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.r_gt
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.wage_pos
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.assumption_21_55
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.lending_contracts
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.borrowing_expands
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.low_below_f
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.high_above_h
#print axioms Acemoglu.DevelopmentTraps.GalorZeiraParams.r_lt_i
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_steady_states
#print axioms Acemoglu.DevelopmentTraps.galorZeira_next_sign
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_low_basin
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_high_basin
#print axioms Acemoglu.DevelopmentTraps.galorZeira_params_instance
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_large_i_printed_false
#print axioms Acemoglu.DevelopmentTraps.section_21_6_2_xstar_strictMono
#print axioms Acemoglu.DevelopmentTraps.exercise_21_10_3_poor
#print axioms Acemoglu.DevelopmentTraps.exercise_21_10_3_rich
#print axioms Acemoglu.DevelopmentTraps.galorZeira_noisyNext
#print axioms Acemoglu.DevelopmentTraps.galorZeira_noisyNext_close
#print axioms Acemoglu.DevelopmentTraps.exercise_21_11_1
#print axioms Acemoglu.DevelopmentTraps.exercise_21_11_2_reach
#print axioms Acemoglu.DevelopmentTraps.exercise_21_11_2_absorbing
#print axioms Acemoglu.DevelopmentTraps.exercise_21_11_3
#print axioms Acemoglu.DevelopmentTraps.exercise_21_12_1
#print axioms Acemoglu.DevelopmentTraps.exercise_21_12_2
#print axioms Acemoglu.DevelopmentTraps.exercise_21_12_3
#print axioms Acemoglu.DevelopmentTraps.benabou_rho
#print axioms Acemoglu.DevelopmentTraps.benabou_sqNN
#print axioms Acemoglu.DevelopmentTraps.benabou_logH
#print axioms Acemoglu.DevelopmentTraps.benabou_H
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_log_output
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_mean_preserving_spread
#print axioms Acemoglu.DevelopmentTraps.benabou_rho_tendsto_atTop
#print axioms Acemoglu.DevelopmentTraps.benabou_rho_tendsto_atBot
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_sigma_top
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_sigma_zero_left
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_sigma_bot_printed_false
#print axioms Acemoglu.DevelopmentTraps.benabou_twoPoint
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_two_point_sigma_bot
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_two_point_printed_false
#print axioms Acemoglu.DevelopmentTraps.benabou_gaussian_closure
#print axioms Acemoglu.DevelopmentTraps.benabou_shockLaw
#print axioms Acemoglu.DevelopmentTraps.exercise_21_15_segregation
#print axioms Acemoglu.DevelopmentTraps.exercise_21_15_integration
#print axioms Acemoglu.DevelopmentTraps.benabou_segMean
#print axioms Acemoglu.DevelopmentTraps.benabou_segVar
#print axioms Acemoglu.DevelopmentTraps.benabou_intMean
#print axioms Acemoglu.DevelopmentTraps.benabou_intVar
#print axioms Acemoglu.DevelopmentTraps.exercise_21_16_segregation
#print axioms Acemoglu.DevelopmentTraps.exercise_21_16_integration
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_one_step
#print axioms Acemoglu.DevelopmentTraps.benabou_affine_forced_tendsto
#print axioms Acemoglu.DevelopmentTraps.benabou_segVarInf
#print axioms Acemoglu.DevelopmentTraps.benabou_intVarInf
#print axioms Acemoglu.DevelopmentTraps.benabou_varInf_lt
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_variance_limits
#print axioms Acemoglu.DevelopmentTraps.benabou_segMeanInf
#print axioms Acemoglu.DevelopmentTraps.benabou_intMeanInf
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_mean_limits
#print axioms Acemoglu.DevelopmentTraps.benabou_logYseg
#print axioms Acemoglu.DevelopmentTraps.benabou_logYint
#print axioms Acemoglu.DevelopmentTraps.section_21_6_3_logY_limits
#print axioms Acemoglu.DevelopmentTraps.exercise_21_17
#print axioms Acemoglu.DevelopmentTraps.exercise_21_17_integration_wins
#print axioms Acemoglu.DevelopmentTraps.exercise_21_17_segregation_wins
#print axioms Acemoglu.DevelopmentTraps.exercise_21_14_not_quasiconcave
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_1
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_1_reservation
#print axioms Acemoglu.DevelopmentTraps.banerjeeNewman_vbar
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_2
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_4
#print axioms Acemoglu.DevelopmentTraps.banerjeeNewman_demand
#print axioms Acemoglu.DevelopmentTraps.banerjeeNewman_supply
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_7
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_8
#print axioms Acemoglu.DevelopmentTraps.banerjeeNewman_ww
#print axioms Acemoglu.DevelopmentTraps.banerjeeNewman_wse
#print axioms Acemoglu.DevelopmentTraps.banerjeeNewman_we
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_10
#print axioms Acemoglu.DevelopmentTraps.exercise_21_13_10_trap
#print axioms Acemoglu.DevelopmentTraps.acemogluMatching_power_argmax
#print axioms Acemoglu.DevelopmentTraps.exercise_21_18_2_profit
#print axioms Acemoglu.DevelopmentTraps.exercise_21_18_2_optimal_k
#print axioms Acemoglu.DevelopmentTraps.exercise_21_18_2_output_mono
#print axioms Acemoglu.DevelopmentTraps.exercise_21_18_2_spread
#print axioms Acemoglu.DevelopmentTraps.section_21_7_average_product
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_sqrt_sub_one_concave
#print axioms Acemoglu.DevelopmentTraps.section_21_7_average_product_printed_false
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_clm_apply
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_implicit_slope
#print axioms Acemoglu.DevelopmentTraps.exercise_21_19_1
#print axioms Acemoglu.DevelopmentTraps.section_21_7_xdot_locus_slope
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_lyapunov_decay
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_amgm
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_V
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_dV
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_V_bounds
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_sos_lower
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_cauchy
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_dV_split
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_dV_bound
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_local_stability
#print axioms Acemoglu.DevelopmentTraps.exercise_21_19_2
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_locus_deriv
#print axioms Acemoglu.DevelopmentTraps.exercise_21_19_3_unique
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_forced_decay
#print axioms Acemoglu.DevelopmentTraps.section_21_7_global_stability_fx_zero
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_CooperativeConvergenceFor
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_CooperativeConvergence
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_cooperativeConvergence_fx_zero
#print axioms Acemoglu.DevelopmentTraps.exercise_21_19_3_global
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_example_F_deriv
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_example_G_deriv
#print axioms Acemoglu.DevelopmentTraps.exercise_21_19_4
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_negPartSq_hasDerivAt
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_cooperative_quadrant_invariant
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_cooperative_eventual_sign
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_monotoneOn_bdd_tendsto
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_deriv_limit_nonpos
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_deriv_limit_zero
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_clm_prod_apply
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_clm_coord_bound
#print axioms Acemoglu.DevelopmentTraps.unifiedTrap_CooperativeConvergence_holds
#print axioms Acemoglu.DevelopmentTraps.exercise_21_19_3_global_unconditional
