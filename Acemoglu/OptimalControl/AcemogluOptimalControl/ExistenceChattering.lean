/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.Existence
import AcemogluOptimalControl.InfHorizonSufficiency

/-! # Theorem 7.17 without convexity: chattering (Acemoglu, §7.6)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.17, MS p. 290, under the local
reading of (7.59) (measurable controls, `ExistenceFeasibleLocal`). The survey's counterexample:
`max ∫_0^∞ e^{−t}(−x²)` subject to `ẋ = y`, `y(t) ∈ Y = {−1, 1}`, `x(t) ∈ X = [−1, 1]`,
`x(0) = 0`.

* `chatter_feasible`, `chatter_objective_ge`: the square-wave controls `y_c(t) = sq(t/c)`
  (period `c`) keep `|x| ≤ c`, so their objective is at least `−c²`.
* `chatter_objective_neg`: every feasible control has objective `< 0` (objective `0` forces
  `x ≡ 0`, hence `y = ẋ = 0` almost everywhere by the Lebesgue differentiation theorem,
  impossible with `y ∈ {−1, 1}`).
* `theorem_7_17_printed_false_nonconvex`: hence no maximiser exists: Theorem 7.17 also fails with
  measurable controls, because the velocity set `{g(x, y) : y ∈ Y}` is not convex.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section ExistenceChattering

/-- The square wave `sq(t) = 1` if `frac(t) < 1/2`, `−1` otherwise. -/
noncomputable def chatterSq (t : ℝ) : ℝ := if Int.fract t < 1 / 2 then 1 else -1

theorem chatterSq_measurable : Measurable chatterSq :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const
    measurable_const

theorem chatterSq_abs (t : ℝ) : |chatterSq t| = 1 := by
  unfold chatterSq
  split_ifs <;> simp

theorem chatterSq_intervalIntegrable (a b : ℝ) : IntervalIntegrable chatterSq volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
    chatterSq_measurable.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simp [chatterSq_abs]

theorem chatterSq_periodic : Function.Periodic chatterSq 1 := fun t => by
  simp [chatterSq, Int.fract_add_one]

theorem chatterSq_integral_one : ∫ t in (0 : ℝ)..1, chatterSq t = 0 := by
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), chatterSq t = ∫ t in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (1 / 2 : ℝ)).ae_notMem volume] with t ht htt
    rw [uIoc_of_le (by norm_num)] at htt
    have hlt : t < 1 / 2 := lt_of_le_of_ne htt.2 ht
    rw [chatterSq, Int.fract_eq_self.2 ⟨htt.1.le, by linarith⟩]
    simp only [hlt, ↓reduceIte]
  have h2 : ∫ t in (1 / 2 : ℝ)..1, chatterSq t = ∫ t in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht htt
    rw [uIoc_of_le (by norm_num)] at htt
    have hlt : t < 1 := lt_of_le_of_ne htt.2 ht
    rw [chatterSq, Int.fract_eq_self.2 ⟨by linarith [htt.1], hlt⟩]
    simp only [not_lt.2 htt.1.le, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals (chatterSq_intervalIntegrable 0 (1 / 2))
    (chatterSq_intervalIntegrable (1 / 2) 1), h1, h2]
  simp
  norm_num

theorem chatterSq_primitive_bound {t : ℝ} (ht : 0 ≤ t) : |∫ s in (0 : ℝ)..t, chatterSq s| ≤ 1 := by
  set n := ⌊t⌋₊ with hn
  have hn0 : ∫ s in (0 : ℝ)..(n : ℝ), chatterSq s = 0 := by
    have := chatterSq_periodic.intervalIntegral_add_zsmul_eq (n : ℤ) 0
      chatterSq_intervalIntegrable
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at this
    rw [this, chatterSq_integral_one, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (chatterSq_intervalIntegrable 0 n)
    (chatterSq_intervalIntegrable n t), hn0, zero_add]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := t)
    (C := 1) (f := chatterSq) fun s _ => by rw [Real.norm_eq_abs, chatterSq_abs]
  rw [Real.norm_eq_abs, one_mul] at hle
  have h1 : (n : ℝ) ≤ t := Nat.floor_le ht
  have h2 : t < n + 1 := Nat.lt_floor_add_one t
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - n)] at hle
  linarith

/-- The chattering state `x_c(t) = ∫_0^t sq(s/c) ds`. -/
noncomputable def chatterX (c t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, chatterSq (s / c)

theorem chatterX_bound {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : |chatterX c t| ≤ c := by
  rw [chatterX, intervalIntegral.integral_comp_div _ hc.ne', zero_div, smul_eq_mul, abs_mul,
    abs_of_pos hc]
  have := chatterSq_primitive_bound (div_nonneg ht hc.le)
  nlinarith

theorem chatterX_continuous (c : ℝ) : Continuous (chatterX c) :=
  intervalIntegral.continuous_primitive (fun a b => by
    refine IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
      (chatterSq_measurable.comp (measurable_id.div_const c)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    simp [chatterSq_abs]) 0

/-- The chattering pair is feasible (local reading) for `c ∈ (0, 1]`. -/
theorem chatter_feasible {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ExistenceFeasibleLocal (fun _ v => v) {-1, 1} (Icc (-1) 1) 0 (-1) (chatterX c)
      (fun t => chatterSq (t / c)) := by
  refine ⟨chatterSq_measurable.comp (measurable_id.div_const c), fun t _ => ?_, fun T => ?_,
    fun t _ => by simp [chatterX], fun t ht => ?_, fun ε hε => ?_⟩
  · change (if Int.fract (t / c) < 1 / 2 then (1 : ℝ) else -1) ∈ ({-1, 1} : Set ℝ)
    split_ifs <;> simp
  · refine IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
      (chatterSq_measurable.comp (measurable_id.div_const c)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    simp [chatterSq_abs]
  · have := abs_le.1 ((chatterX_bound hc ht).trans hc1)
    exact ⟨this.1, this.2⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have := abs_le.1 ((chatterX_bound hc ht).trans hc1)
    linarith [this.1]

/-- The chattering controls have objective at least `−c²`. -/
theorem chatter_objective_ge {c : ℝ} (hc : 0 < c) :
    -c ^ 2 ≤ existenceObjective 1 (fun z _ => -z ^ 2) (chatterX c) fun t => chatterSq (t / c) := by
  have hE : IntegrableOn (fun t => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hint : IntegrableOn (fun t => Real.exp (-1 * t) * -chatterX c t ^ 2) (Ioi 0) := by
    refine Integrable.mono' (hE.const_mul (c ^ 2)) ((by
      have := chatterX_continuous c
      fun_prop : Continuous fun t => Real.exp (-1 * t) * -chatterX c t ^ 2).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := chatterX_bound hc (le_of_lt ht)
    have hsq : chatterX c t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
      abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.exp_pos (-1 * t)]
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) = 1 := by simpa using integral_exp_neg_Ioi_zero
  have hle : ∫ t in Ioi (0 : ℝ), -c ^ 2 * Real.exp (-1 * t) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * -chatterX c t ^ 2 := by
    refine setIntegral_mono_on (hE.const_mul _) hint measurableSet_Ioi fun t ht => ?_
    have hb := chatterX_bound hc (le_of_lt ht)
    have hsq : chatterX c t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [Real.exp_pos (-1 * t)]
  rw [integral_const_mul, h1, mul_one] at hle
  exact hle

/-- Every feasible control of the chattering problem has objective `< 0`. -/
theorem chatter_objective_neg {x y : ℝ → ℝ}
    (h : ExistenceFeasibleLocal (fun _ v => v) {-1, 1} (Icc (-1) 1) 0 (-1) x y) :
    existenceObjective 1 (fun z _ => -z ^ 2) x y < 0 := by
  obtain ⟨hmeas, hY, hint, heq, hX, -⟩ := h
  have hint' : ∀ a b, IntervalIntegrable y volume a b := fun a b => (hint a).symm.trans (hint b)
  have hP : Continuous fun t => ∫ s in (0 : ℝ)..t, y s :=
    intervalIntegral.continuous_primitive hint' 0
  have hxc : ContinuousOn x (Ici 0) :=
    hP.continuousOn.congr fun t ht => by simpa using heq t ht
  have hE : IntegrableOn (fun t => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hint2 : IntegrableOn (fun t => Real.exp (-1 * t) * -x t ^ 2) (Ioi 0) := by
    refine Integrable.mono' hE ?_ ?_
    · have : ContinuousOn (fun t => Real.exp (-1 * t) * -x t ^ 2) (Ioi 0) :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-1 * t)).continuousOn.mul
          ((hxc.mono Ioi_subset_Ici_self).pow 2).neg
      exact this.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hb := hX t (le_of_lt ht)
      have hsq : x t ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.exp_pos (-1 * t)]
  have hnp : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => -(Real.exp (-1 * t) * -x t ^ 2) :=
    Eventually.of_forall fun t => by
      simp only [Pi.zero_apply, mul_neg, neg_neg]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hle : existenceObjective 1 (fun z _ => -z ^ 2) x y ≤ 0 := by
    have := integral_nonneg_of_ae hnp
    rw [integral_neg] at this
    exact neg_nonneg.1 this
  rcases hle.lt_or_eq with hlt | hzero
  · exact hlt
  exfalso
  have hz : (∫ t in Ioi (0 : ℝ), -(Real.exp (-1 * t) * -x t ^ 2)) = 0 := by
    rw [integral_neg]
    exact neg_eq_zero.2 hzero
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnp hint2.neg).1 hz
  have hnull : volume {t | 0 < t ∧ x t ≠ (fun _ => (0 : ℝ)) t} = 0 := by
    have hae' : ∀ᵐ t ∂(volume.restrict (Ioi 0)), -(Real.exp (-1 * t) * -x t ^ 2) = 0 := hae
    rw [ae_restrict_iff' measurableSet_Ioi] at hae'
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae'] with t ht hmem
    have := ht hmem.1
    simp only [mul_neg, neg_neg, mul_eq_zero, (Real.exp_pos _).ne', false_or,
      pow_eq_zero_iff (two_ne_zero)] at this
    exact hmem.2 this
  have hx0 : ∀ t, 0 ≤ t → x t = 0 := infHorizon_eq_of_null hxc continuousOn_const
    (by rw [heq 0 le_rfl]; simp) hnull
  have hLDT := (hint 2).ae_hasDerivAt_integral
  have hbad : volume (Ioo (0 : ℝ) 2) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hLDT] with t ht hmem
    have h02 : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le (by norm_num)
    have hd := ht (by rw [h02]; exact Ioo_subset_Icc_self hmem) 0
      (by rw [h02]; exact ⟨le_rfl, by norm_num⟩)
    have hev : (fun s => ∫ r in (0 : ℝ)..s, y r) =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hmem.1) fun s hs => by
        have h1 := heq s (le_of_lt hs)
        rw [hx0 s (le_of_lt hs)] at h1
        simpa using h1.symm
    have h0 := (hasDerivAt_const t (0 : ℝ)).unique (hd.congr_of_eventuallyEq hev.symm)
    have := hY t (le_of_lt hmem.1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h <;> simp only [h] at h0 <;> norm_num at h0
  simp at hbad

/-- Acemoglu, Theorem 7.17 under the local reading of (7.59) (measurable controls). -/
def printedTheorem_7_17_local : Prop :=
  ∀ (ρ : ℝ) (f g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ), 0 < ρ →
    Continuous (fun p : ℝ × ℝ => f p.1 p.2) → Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
    IsCompact Y → IsCompact X → (∃ x y, ExistenceFeasibleLocal g Y X x0 x1 x y) →
    ∃ x y, ExistenceFeasibleLocal g Y X x0 x1 x y ∧
      ∀ x' y', ExistenceFeasibleLocal g Y X x0 x1 x' y' →
        existenceObjective ρ f x' y' ≤ existenceObjective ρ f x y

/-- Acemoglu, Theorem 7.17, MS p. 290: false also with measurable controls, for lack of convexity
(survey's counterexample): with `f = −x²`, `ẋ = y ∈ {−1, 1}`, `X = [−1, 1]`, every feasible
objective is `< 0` but chattering makes it `≥ −c²` for every `c ∈ (0, 1]`. -/
theorem theorem_7_17_printed_false_nonconvex : ¬ printedTheorem_7_17_local := by
  intro h
  obtain ⟨x, y, hxy, hmax⟩ := h 1 (fun z _ => -z ^ 2) (fun _ v => v) {-1, 1} (Icc (-1) 1) 0 (-1)
    one_pos (by fun_prop) (by fun_prop) (Set.toFinite _).isCompact isCompact_Icc
    ⟨_, _, chatter_feasible one_pos le_rfl⟩
  have hneg := chatter_objective_neg hxy
  set J := existenceObjective 1 (fun z _ => -z ^ 2) x y
  set c := min 1 (Real.sqrt (-J) / 2) with hc
  have hsq : 0 < Real.sqrt (-J) := Real.sqrt_pos.2 (by linarith)
  have hcpos : 0 < c := lt_min one_pos (by positivity)
  have hc2 : c ^ 2 < -J := by
    have h1 : c ≤ Real.sqrt (-J) / 2 := min_le_right _ _
    have h2 : Real.sqrt (-J) ^ 2 = -J := Real.sq_sqrt (by linarith)
    nlinarith
  have := hmax _ _ (chatter_feasible hcpos (min_le_left _ _))
  have := chatter_objective_ge hcpos
  linarith

end ExistenceChattering

end Acemoglu.OptimalControl
