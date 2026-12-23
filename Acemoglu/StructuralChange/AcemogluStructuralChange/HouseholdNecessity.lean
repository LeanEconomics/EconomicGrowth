/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXHousehold

/-!
# Necessity of the household's Euler equation and transversality condition

Acemoglu, *Introduction to Modern Economic Growth*, §8.2 (MS pp. 312–316) and §20.1
(MS pp. 815–819). Proved by direct variations of the consumption plan (a two-sided variation
financed through the asset path, and a one-sided one financed from terminal wealth); no maximum
principle is used.

* `krx_nec_euler`: for a catching-up optimal plan of the one-good household of Chapter 8
  (`HouseholdOptimal`), with `u` differentiable on `(0, ∞)` with continuous `u'` and `r`
  continuous, the present-value marginal utility is proportional to the market discount factor:
  `e^{−(ρ−n)t}u'(c(t)) = u'(c(0)) exp(−∫_0^t (r − n))` for all `t ≥ 0`.
* `krx_nec_tvc_liminf`: if moreover `u' > 0`, the discounted wealth
  `exp(−∫_0^t (r − n)) a(t)` comes arbitrarily close to `0` at arbitrarily late dates (its
  lim inf is `0`; the no-Ponzi condition gives `≥ 0`).
* `krx_household_necessity`: the costate `μ = u'(c)` obeys `μ̇ = −(r − ρ)μ` on `[0, ∞)`
  (`r` continuous on `[0, ∞)` only); the transversality expression `e^{−(ρ−n)t}μ(t)a(t)` has
  lim inf `0`, and it tends to `0` whenever the discounted wealth converges.
* `krx_householdOptimal_reduce`: with constant prices, an optimal Kongsamut–Rebelo–Xie plan
  that buys the Stone–Geary bundle is an optimal plan of the reduced one-good household
  (reduced utility, wage `w − (p^Aγ^A − p^Sγ^S)`, consumption = supernumerary expenditure).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth Interval

section HouseholdNecessity

/-- The tent function of height `h` centred at `x`. -/
noncomputable def krx_nec_tent (x h s : ℝ) : ℝ := max 0 (h - |s - x|)

theorem krx_nec_tent_continuous (x h : ℝ) : Continuous (krx_nec_tent x h) := by
  unfold krx_nec_tent
  fun_prop

theorem krx_nec_tent_nonneg (x h s : ℝ) : 0 ≤ krx_nec_tent x h s := le_max_left _ _

theorem krx_nec_tent_center {x h : ℝ} (hh : 0 ≤ h) : krx_nec_tent x h x = h := by
  simp [krx_nec_tent, hh]

theorem krx_nec_tent_eq_zero {x h s : ℝ} (hs : h ≤ |s - x|) : krx_nec_tent x h s = 0 := by
  unfold krx_nec_tent
  exact max_eq_left (by linarith)

theorem krx_nec_tent_pos {x h s : ℝ} (hs : 0 < krx_nec_tent x h s) : |s - x| < h := by
  unfold krx_nec_tent at hs
  by_contra hc
  push Not at hc
  rw [max_eq_left (by linarith)] at hs
  exact lt_irrefl 0 hs

/-- `∫_0^T ψ > 0` for a tent of positive height centred in `[0, T]`. -/
theorem krx_nec_tent_integral_pos {x h T : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hxT : x ≤ T)
    (hT : 0 < T) : 0 < ∫ s in (0 : ℝ)..T, krx_nec_tent x h s := by
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (continuousOn_const (c := (0 : ℝ))) (krx_nec_tent_continuous x h).continuousOn
    (fun s _ => krx_nec_tent_nonneg x h s)
    ⟨x, ⟨hx, hxT⟩, by rw [krx_nec_tent_center hh.le]; exact hh⟩
  simpa using this

/-- The interest rate extended to `t < 0` by its value at `0`. -/
noncomputable def krx_nec_rext (r : ℝ → ℝ) (t : ℝ) : ℝ := r (max t 0)

theorem krx_nec_rext_continuous {r : ℝ → ℝ} (hr : ContinuousOn r (Ici 0)) :
    Continuous (krx_nec_rext r) :=
  hr.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

theorem krx_nec_rext_eq {r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : krx_nec_rext r t = r t := by
  simp [krx_nec_rext, max_eq_left ht]

/-- The discount factor depends on `r` only through its values on `[0, t]`. -/
theorem krx_nec_discount_congr {n : ℝ} {r R : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = r t) {t : ℝ}
    (ht : 0 ≤ t) : household_discount n R t = household_discount n r t := by
  unfold household_discount
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [hR s hs.1]

/-- Feasibility depends on `r` only through its values on `[0, ∞)`. -/
theorem krx_nec_feasible_congr {n a0 : ℝ} {r R w a c : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = r t)
    (h : HouseholdFeasible n r w a0 a c) : HouseholdFeasible n R w a0 a c :=
  ⟨h.init, h.cpos, h.ccont, fun t ht => by rw [hR t ht]; exact h.budget t ht, fun η hη => by
    filter_upwards [h.npg η hη, eventually_ge_atTop 0] with T hT hT0
    rw [krx_nec_discount_congr hR hT0]
    exact hT⟩

/-- Optimality depends on `r` only through its values on `[0, ∞)`. -/
theorem krx_nec_optimal_congr {ρ n a0 : ℝ} {u r R w a c : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = r t)
    (h : HouseholdOptimal ρ n u r w a0 a c) : HouseholdOptimal ρ n u R w a0 a c :=
  ⟨krx_nec_feasible_congr hR h.1, fun a' c' hf =>
    h.2 a' c' (krx_nec_feasible_congr (fun t ht => (hR t ht).symm) hf)⟩

/-- **A variation financed through assets.** Changing consumption by a continuous `δ` that
vanishes from `T₀` on, and assets by `−(∫_0^t Dδ)/D(t)` (`D` the discount factor), keeps the flow
budget and `a(0)`; from `T₀` on the discounted wealth falls by `∫_0^{T₀} Dδ`. -/
theorem krx_nec_perturb {n : ℝ} {r w a c δ : ℝ → ℝ} {T0 : ℝ} (hr : Continuous r)
    (hδ : Continuous δ) (hδ0 : ∀ t, T0 ≤ t → δ t = 0)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t) :
    (fun t => a t - (∫ s in (0 : ℝ)..t, household_discount n r s * δ s) /
        household_discount n r t) 0 = a 0 ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun t => a t - (∫ s in (0 : ℝ)..t,
          household_discount n r s * δ s) / household_discount n r t)
        ((r t - n) * (a t - (∫ s in (0 : ℝ)..t, household_discount n r s * δ s) /
          household_discount n r t) + w t - (c t + δ t)) t) ∧
      ∀ t, T0 ≤ t → household_discount n r t * (a t - (∫ s in (0 : ℝ)..t,
          household_discount n r s * δ s) / household_discount n r t) =
        household_discount n r t * a t - ∫ s in (0 : ℝ)..T0, household_discount n r s * δ s := by
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  have hIc : Continuous fun s => D s * δ s := hDc.mul hδ
  refine ⟨by simp, fun t ht => ?_, fun t ht => ?_⟩
  · have hI : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, D s * δ s) (D t * δ t) t :=
      (hIc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h := (ha t ht).sub (hI.div (household_discount_hasDerivAt hr t) (hDpos t).ne')
    rw [← hD] at h
    refine h.congr_deriv ?_
    have := (hDpos t).ne'
    field_simp
    ring
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hIc.intervalIntegrable (μ := volume) 0 T0) (hIc.intervalIntegrable (μ := volume) T0 t)
    have htail : ∫ s in T0..t, D s * δ s = 0 := by
      have : ∫ s in T0..t, D s * δ s = ∫ _ in T0..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        simp [hδ0 s hs.1]
      rw [this, intervalIntegral.integral_zero]
    rw [← hsplit, htail, add_zero]
    have := (hDpos t).ne'
    field_simp

/-- Continuity of the objective's integrand along a positive continuous plan. -/
theorem krx_nec_integrand_continuousOn {ρ n : ℝ} {u c : ℝ → ℝ} {s : Set ℝ}
    (hu : ContinuousOn u (Ioi 0)) (hc : ∀ t ∈ s, 0 < c t) (hcc : ContinuousOn c s) :
    ContinuousOn (fun t => Real.exp (-(ρ - n) * t) * u (c t)) s :=
  (Continuous.continuousOn (by fun_prop)).mul (hu.comp hcc fun t ht => hc t ht)

/-- Two plans that agree from `T₀ ≥ 0` on have the same objective difference at every
`T ≥ T₀`. -/
theorem krx_nec_objective_split {ρ n T0 T : ℝ} {u c c' : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0))
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0)) (hc' : ∀ t, 0 ≤ t → 0 < c' t)
    (hcc' : ContinuousOn c' (Ici 0)) (hT0 : 0 ≤ T0) (hT : T0 ≤ T)
    (heq : ∀ t, T0 ≤ t → c' t = c t) :
    household_objective ρ n u c' T - household_objective ρ n u c T =
      household_objective ρ n u c' T0 - household_objective ρ n u c T0 := by
  have h1 := krx_nec_integrand_continuousOn (ρ := ρ) (n := n) hu hc hcc
  have h2 := krx_nec_integrand_continuousOn (ρ := ρ) (n := n) hu hc' hcc'
  have hint : ∀ {H : ℝ → ℝ}, ContinuousOn H (Ici 0) → ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable H volume x y := fun hH x y hx hxy =>
    (hH.mono (by rw [uIcc_of_le hxy]; exact fun s hs => le_trans hx hs.1)).intervalIntegrable
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hint h1 0 T0 le_rfl hT0)
    (hint h1 T0 T hT0 hT)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hint h2 0 T0 le_rfl hT0)
    (hint h2 T0 T hT0 hT)
  have htail : ∫ t in T0..T, Real.exp (-(ρ - n) * t) * u (c' t) =
      ∫ t in T0..T, Real.exp (-(ρ - n) * t) * u (c t) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    simp only [heq s hs.1]
  unfold household_objective
  linarith

/-- **First-order condition.** Along an optimal plan, `∫_0^{T₀} e^{−(ρ−n)t}u'(c)δ = 0` for every
continuous `δ` vanishing from `T₀` on with `∫_0^{T₀} Dδ = 0`. -/
theorem krx_nec_foc {ρ n a0 T0 : ℝ} {u u' r w a c δ : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu' : ContinuousOn u' (Ioi 0))
    (hopt : HouseholdOptimal ρ n u r w a0 a c) (hδ : Continuous δ) (hT0 : 0 < T0)
    (hδ0 : ∀ t, T0 ≤ t → δ t = 0)
    (hδI : ∫ t in (0 : ℝ)..T0, household_discount n r t * δ t = 0) :
    ∫ t in (0 : ℝ)..T0, Real.exp (-(ρ - n) * t) * u' (c t) * δ t = 0 := by
  obtain ⟨hf, hbest⟩ := hopt
  have huc : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hcK : ContinuousOn c (Icc 0 T0) := hf.ccont.mono Icc_subset_Ici_self
  obtain ⟨t1, ht1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT0.le) hcK
  obtain ⟨t2, ht2, hmax⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT0.le)
    (f := fun t => -c t) hcK.neg
  set m := c t1 with hm
  set Mc := c t2 with hMc
  have hmpos : 0 < m := hf.cpos t1 ht1.1
  have hcm : ∀ t ∈ Icc 0 T0, m ≤ c t := fun t ht => hmin ht
  have hcM : ∀ t ∈ Icc 0 T0, c t ≤ Mc := fun t ht => by
    have := (isMinOn_iff.mp hmax) t ht
    linarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hδ.continuousOn (s := Icc 0 T0))
  set Mδ := |C| + 1 with hMδ
  have hMδpos : 0 < Mδ := by positivity
  have hδM : ∀ t ∈ Icc 0 T0, |δ t| ≤ Mδ := fun t ht => by
    have := hC t ht
    rw [Real.norm_eq_abs] at this
    have := le_abs_self C
    linarith
  set h0 := m / (2 * Mδ) with hh0
  have hh0pos : 0 < h0 := by positivity
  have hclose : ∀ h, |h| < h0 → ∀ t ∈ Icc 0 T0, m / 2 < c t + h * δ t ∧
      c t + h * δ t ≤ Mc + m / 2 := fun h hh t ht => by
    have h1 : |h * δ t| < m / 2 := by
      rw [abs_mul]
      calc |h| * |δ t| ≤ |h| * Mδ := mul_le_mul_of_nonneg_left (hδM t ht) (abs_nonneg h)
        _ < h0 * Mδ := mul_lt_mul_of_pos_right hh hMδpos
        _ = m / 2 := by simp only [hh0]; field_simp
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    exact ⟨by linarith [hcm t ht], by linarith [hcM t ht]⟩
  have hpos : ∀ h, |h| < h0 → ∀ t, 0 ≤ t → 0 < c t + h * δ t := fun h hh t ht => by
    rcases le_or_gt t T0 with htT | htT
    · linarith [(hclose h hh t ⟨ht, htT⟩).1]
    · rw [hδ0 t htT.le, mul_zero, add_zero]
      exact hf.cpos t ht
  -- the value of the variation
  set Φ : ℝ → ℝ := fun h => household_objective ρ n u (fun t => c t + h * δ t) T0 with hΦ
  have hΦ0 : Φ 0 = household_objective ρ n u c T0 := by simp [hΦ]
  have hle : ∀ h, |h| < h0 → Φ h ≤ Φ 0 := fun h hh => by
    set δh : ℝ → ℝ := fun t => h * δ t with hδh
    obtain ⟨p0, pd, pT⟩ := krx_nec_perturb (n := n) (w := w) (c := c) (δ := δh) (T0 := T0) hr
      (continuous_const.mul hδ) (fun t ht => by simp [hδh, hδ0 t ht]) hf.budget
    have hI : ∫ s in (0 : ℝ)..T0, household_discount n r s * δh s = 0 := by
      have : ∫ s in (0 : ℝ)..T0, household_discount n r s * δh s =
          h * ∫ s in (0 : ℝ)..T0, household_discount n r s * δ s := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext s
        simp only [hδh]
        ring
      rw [this, hδI, mul_zero]
    have hcc' : ContinuousOn (fun t => c t + h * δ t) (Ici 0) :=
      hf.ccont.add (continuous_const.mul hδ).continuousOn
    have hfeas : HouseholdFeasible n r w a0 (fun t => a t - (∫ s in (0 : ℝ)..t,
        household_discount n r s * δh s) / household_discount n r t)
        (fun t => c t + h * δ t) :=
      ⟨p0.trans hf.init, hpos h hh, hcc', pd, fun η hη => by
        filter_upwards [hf.npg η hη, eventually_ge_atTop T0] with T hT hT0'
        rw [pT T hT0', hI, sub_zero]
        exact hT⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨T, hT, hTT⟩ := ((hbest _ _ hfeas ε hε).and (eventually_ge_atTop T0)).exists
    have hsp := krx_nec_objective_split (ρ := ρ) (n := n) huc hf.cpos hf.ccont (hpos h hh) hcc'
      hT0.le hTT (fun t ht => by simp [hδ0 t ht])
    rw [hΦ0]
    simp only [hΦ]
    linarith
  have hmaxΦ : IsLocalMax Φ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh0pos] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hle h hh
  -- the derivative of the variation
  have hsub : Ι (0 : ℝ) T0 ⊆ Icc 0 T0 := by rw [uIoc_of_le hT0.le]; exact Ioc_subset_Icc_self
  obtain ⟨Bu, hBu⟩ := (isCompact_Icc (a := m / 2) (b := Mc + m / 2)).exists_bound_of_continuousOn
    (hu'.mono fun y (hy : y ∈ Icc (m / 2) (Mc + m / 2)) =>
      (lt_of_lt_of_le (by linarith) hy.1 : (0 : ℝ) < y))
  obtain ⟨Be, hBe⟩ := (isCompact_Icc (a := 0) (b := T0)).exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(ρ - n) * t)).continuousOn)
  have hFc : ∀ h, |h| < h0 → ContinuousOn
      (fun t => Real.exp (-(ρ - n) * t) * u (c t + h * δ t)) (Icc 0 T0) := fun h hh =>
    krx_nec_integrand_continuousOn huc (fun t ht => hpos h hh t ht.1)
      (hcK.add (continuous_const.mul hδ).continuousOn)
  have hF'c : ContinuousOn (fun t => Real.exp (-(ρ - n) * t) * u' (c t + 0 * δ t) * δ t)
      (Icc 0 T0) := by
    refine (((Continuous.continuousOn (by fun_prop)).mul (hu'.comp
      (hcK.add (continuous_const.mul hδ).continuousOn) fun t ht => ?_)).mul hδ.continuousOn)
    exact hpos 0 (by simpa using hh0pos) t ht.1
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := T0) (x₀ := (0 : ℝ)) (bound := fun _ => Be * Bu * Mδ)
    (F := fun h t => Real.exp (-(ρ - n) * t) * u (c t + h * δ t))
    (F' := fun h t => Real.exp (-(ρ - n) * t) * u' (c t + h * δ t) * δ t)
    (Metric.ball_mem_nhds (0 : ℝ) hh0pos)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh0pos] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      exact ((hFc h hh).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hFc 0 (by simpa using hh0pos)).intervalIntegrable_of_Icc hT0.le)
    ((hF'c.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht h hh => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have htI := hsub ht
      obtain ⟨q1, q2⟩ := hclose h hh t htI
      have e1 := hBe t htI
      have e2 := hBu (c t + h * δ t) ⟨q1.le, q2⟩
      have e3 := hδM t htI
      rw [Real.norm_eq_abs] at e1 e2 ⊢
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)) e3
        (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans e1) ((abs_nonneg _).trans e2)))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht h hh => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hp := hpos h hh t (hsub ht).1
      have h1 : HasDerivAt (fun x => c t + x * δ t) (δ t) h :=
        (hasDerivAt_mul_const (δ t)).const_add (c t)
      exact (((hu _ hp).comp h h1).const_mul (Real.exp (-(ρ - n) * t))).congr_deriv (by ring))
  have hz := hmaxΦ.hasDerivAt_eq_zero hderiv.2
  simpa using hz

/-- `G(t) = e^{−(ρ−n)t}u'(c(t))/D(t)` is not strictly increasing between two positive dates
along an optimal plan (the tent variation of `krx_nec_foc` would gain). -/
theorem krx_nec_ratio_not_lt {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu' : ContinuousOn u' (Ioi 0))
    (hopt : HouseholdOptimal ρ n u r w a0 a c) {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hlt : Real.exp (-(ρ - n) * t1) * u' (c t1) / household_discount n r t1 <
      Real.exp (-(ρ - n) * t2) * u' (c t2) / household_discount n r t2) : False := by
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  set G : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) * u' (c t) / D t with hG
  have hGc : ContinuousOn G (Ici 0) :=
    (((Continuous.continuousOn (by fun_prop)).mul (hu'.comp hopt.1.ccont
      fun t ht => hopt.1.cpos t ht)).div hDc.continuousOn fun t _ => (hDpos t).ne')
  set m := (G t1 + G t2) / 2 with hm
  have hG1 : G t1 < m := by simp only [hm]; linarith
  have hG2 : m < G t2 := by simp only [hm]; linarith
  obtain ⟨e1, he1, hb1⟩ := Metric.eventually_nhds_iff.mp
    (((hGc.continuousAt (Ici_mem_nhds ht1))).eventually (Iio_mem_nhds hG1))
  obtain ⟨e2, he2, hb2⟩ := Metric.eventually_nhds_iff.mp
    (((hGc.continuousAt (Ici_mem_nhds ht2))).eventually (Ioi_mem_nhds hG2))
  set h1 := min e1 (t1 / 2) with hh1
  set h2 := min e2 (t2 / 2) with hh2
  have hh1pos : 0 < h1 := lt_min he1 (by linarith)
  have hh2pos : 0 < h2 := lt_min he2 (by linarith)
  have hh1t : h1 ≤ t1 / 2 := min_le_right _ _
  have hh2t : h2 ≤ t2 / 2 := min_le_right _ _
  set ψ1 := krx_nec_tent t1 h1 with hψ1
  set ψ2 := krx_nec_tent t2 h2 with hψ2
  have hψ1G : ∀ s, 0 < ψ1 s → G s < m := fun s hs => by
    have := krx_nec_tent_pos hs
    exact hb1 (by rw [Real.dist_eq]; exact lt_of_lt_of_le this (min_le_left _ _))
  have hψ2G : ∀ s, 0 < ψ2 s → m < G s := fun s hs => by
    have := krx_nec_tent_pos hs
    exact hb2 (by rw [Real.dist_eq]; exact lt_of_lt_of_le this (min_le_left _ _))
  set T0 := t1 + h1 + (t2 + h2) with hT0
  have hT0pos : 0 < T0 := by positivity
  have hzero : ∀ {x h : ℝ}, 0 < x → 0 < h → x + h ≤ T0 → ∀ s, T0 ≤ s →
      krx_nec_tent x h s = 0 := fun hx hh hxT s hs => krx_nec_tent_eq_zero (by
        rw [abs_of_nonneg (by linarith)]; linarith)
  have hψ1z : ∀ s, T0 ≤ s → ψ1 s = 0 := hzero ht1 hh1pos (by simp only [hT0]; linarith)
  have hψ2z : ∀ s, T0 ≤ s → ψ2 s = 0 := hzero ht2 hh2pos (by simp only [hT0]; linarith)
  have hJ1 : 0 < ∫ s in (0 : ℝ)..T0, ψ1 s :=
    krx_nec_tent_integral_pos hh1pos ht1.le (by simp only [hT0]; linarith) hT0pos
  have hJ2 : 0 < ∫ s in (0 : ℝ)..T0, ψ2 s :=
    krx_nec_tent_integral_pos hh2pos ht2.le (by simp only [hT0]; linarith) hT0pos
  set J1 := ∫ s in (0 : ℝ)..T0, ψ1 s with hJ1d
  set J2 := ∫ s in (0 : ℝ)..T0, ψ2 s with hJ2d
  set κ := J1 / J2 with hκ
  have hκpos : 0 < κ := div_pos hJ1 hJ2
  have hψ1c := krx_nec_tent_continuous t1 h1
  have hψ2c := krx_nec_tent_continuous t2 h2
  set δ : ℝ → ℝ := fun s => (ψ1 s - κ * ψ2 s) / D s with hδ
  have hδc : Continuous δ :=
    (hψ1c.sub (continuous_const.mul hψ2c)).div hDc fun s => (hDpos s).ne'
  have hint : ∀ {H : ℝ → ℝ}, Continuous H → IntervalIntegrable H volume 0 T0 :=
    fun hH => hH.intervalIntegrable _ _
  have hδI : ∫ t in (0 : ℝ)..T0, D t * δ t = 0 := by
    have : ∫ t in (0 : ℝ)..T0, D t * δ t = ∫ t in (0 : ℝ)..T0, (ψ1 t - κ * ψ2 t) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hδ]
      field_simp [(hDpos s).ne']
    rw [this, intervalIntegral.integral_sub (hint hψ1c)
      (hint (H := fun t => κ * ψ2 t) (continuous_const.mul hψ2c)),
      intervalIntegral.integral_const_mul]
    simp only [hκ, ← hJ2d]
    field_simp
    ring
  have hfoc := krx_nec_foc hr hu hu' hopt hδc hT0pos
    (fun t ht => by simp only [hδ, hψ1z t ht, hψ2z t ht]; ring) hδI
  have hGc' : ContinuousOn G (Icc 0 T0) := hGc.mono Icc_subset_Ici_self
  have i1 : IntervalIntegrable (fun t => G t * ψ1 t) volume 0 T0 :=
    (hGc'.mul hψ1c.continuousOn).intervalIntegrable_of_Icc hT0pos.le
  have i2 : IntervalIntegrable (fun t => κ * (G t * ψ2 t)) volume 0 T0 :=
    ((hGc'.mul hψ2c.continuousOn).intervalIntegrable_of_Icc hT0pos.le).const_mul κ
  have hrw : ∫ t in (0 : ℝ)..T0, Real.exp (-(ρ - n) * t) * u' (c t) * δ t =
      ∫ t in (0 : ℝ)..T0, (G t * ψ1 t - κ * (G t * ψ2 t)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hδ, hG]
    field_simp [(hDpos s).ne']
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hrw
  have hlt1 : ∫ t in (0 : ℝ)..T0, G t * ψ1 t < ∫ t in (0 : ℝ)..T0, m * ψ1 t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT0pos
      (hGc'.mul hψ1c.continuousOn) (continuous_const.mul hψ1c).continuousOn
      (fun s _ => by
        rcases (krx_nec_tent_nonneg t1 h1 s).eq_or_lt with h0 | h0
        · have e : ψ1 s = 0 := h0.symm
          rw [e]; simp
        · exact mul_le_mul_of_nonneg_right (hψ1G s h0).le h0.le)
      ⟨t1, ⟨ht1.le, by simp only [hT0]; linarith⟩, by
        have hp : 0 < ψ1 t1 := by rw [hψ1, krx_nec_tent_center hh1pos.le]; exact hh1pos
        exact mul_lt_mul_of_pos_right (hψ1G t1 hp) hp⟩
  have hlt2 : ∫ t in (0 : ℝ)..T0, m * ψ2 t < ∫ t in (0 : ℝ)..T0, G t * ψ2 t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT0pos
      (continuous_const.mul hψ2c).continuousOn (hGc'.mul hψ2c.continuousOn)
      (fun s _ => by
        rcases (krx_nec_tent_nonneg t2 h2 s).eq_or_lt with h0 | h0
        · have e : ψ2 s = 0 := h0.symm
          rw [e]; simp
        · exact mul_le_mul_of_nonneg_right (hψ2G s h0).le h0.le)
      ⟨t2, ⟨ht2.le, by simp only [hT0]; linarith⟩, by
        have hp : 0 < ψ2 t2 := by rw [hψ2, krx_nec_tent_center hh2pos.le]; exact hh2pos
        exact mul_lt_mul_of_pos_right (hψ2G t2 hp) hp⟩
  rw [intervalIntegral.integral_const_mul] at hlt1 hlt2
  have hκJ : κ * J2 = J1 := by simp only [hκ]; field_simp
  have h3 := mul_lt_mul_of_pos_left hlt2 hκpos
  have h4 : κ * (m * J2) = m * J1 := by rw [← hκJ]; ring
  rw [hrw] at hfoc
  linarith

/-- **Euler equation (necessity).** Along a catching-up optimal plan, with `r` continuous and
`u` differentiable on `(0, ∞)` with continuous derivative `u'`, the present-value marginal
utility is `e^{−(ρ−n)t}u'(c(t)) = u'(c(0)) exp(−∫_0^t (r − n))` for every `t ≥ 0`. -/
theorem krx_nec_euler {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu' : ContinuousOn u' (Ioi 0))
    (hopt : HouseholdOptimal ρ n u r w a0 a c) :
    ∀ t, 0 ≤ t → Real.exp (-(ρ - n) * t) * u' (c t) = u' (c 0) * household_discount n r t := by
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  set G : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) * u' (c t) / D t with hG
  have hGc : ContinuousOn G (Ici 0) :=
    (((Continuous.continuousOn (by fun_prop)).mul (hu'.comp hopt.1.ccont
      fun t ht => hopt.1.cpos t ht)).div hDc.continuousOn fun t _ => (hDpos t).ne')
  have hpos : ∀ t, 0 < t → G t = G 1 := fun t ht => by
    rcases lt_trichotomy (G t) (G 1) with h | h | h
    · exact (krx_nec_ratio_not_lt hr hu hu' hopt ht one_pos h).elim
    · exact h
    · exact (krx_nec_ratio_not_lt hr hu hu' hopt one_pos ht h).elim
  have hG0 : G 0 = G 1 := by
    have t1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
      ((hGc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
    have t2 : Tendsto G (𝓝[>] 0) (𝓝 (G 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hpos t ht).symm
    exact tendsto_nhds_unique t1 t2
  have hGval : G 0 = u' (c 0) := by
    simp [hG, hD, household_discount_zero]
  intro t ht
  have hGt : G t = u' (c 0) := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hGval]
    · rw [hpos t h, ← hG0, hGval]
  have := (hDpos t).ne'
  simp only [hG] at hGt
  rw [div_eq_iff this] at hGt
  exact hGt

/-- **Transversality (lim inf form).** Along a catching-up optimal plan with `u' > 0`, the
discounted wealth `exp(−∫_0^t (r − n))a(t)` is below any `η > 0` at arbitrarily late dates:
otherwise extra consumption on `[1/2, 3/2]` worth `η/2` in present value, financed from
terminal wealth, is feasible and strictly better. -/
theorem krx_nec_tvc_liminf {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (hopt : HouseholdOptimal ρ n u r w a0 a c) :
    ∀ η > 0, ∃ᶠ T in atTop, household_discount n r T * a T < η := by
  obtain ⟨hf, hbest⟩ := hopt
  intro η hη
  by_contra hcon
  rw [not_frequently] at hcon
  have hge : ∀ᶠ T in atTop, η ≤ household_discount n r T * a T := hcon.mono fun T hT =>
    not_lt.mp hT
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  have huc : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn u (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) huc fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hu x hx).deriv]
    exact hu'pos x hx
  set ψ := krx_nec_tent 1 (1 / 2) with hψ
  have hψc := krx_nec_tent_continuous 1 (1 / 2)
  have hJ : 0 < ∫ s in (0 : ℝ)..2, ψ s :=
    krx_nec_tent_integral_pos (by norm_num) zero_le_one one_le_two two_pos
  set J := ∫ s in (0 : ℝ)..2, ψ s with hJd
  set k := η / (2 * J) with hk
  have hkpos : 0 < k := by positivity
  set δ : ℝ → ℝ := fun s => k * ψ s / D s with hδ
  have hδc : Continuous δ := (continuous_const.mul hψc).div hDc fun s => (hDpos s).ne'
  have hδnn : ∀ s, 0 ≤ δ s := fun s =>
    div_nonneg (mul_nonneg hkpos.le (krx_nec_tent_nonneg _ _ _)) (hDpos s).le
  have hψz : ∀ s, 2 ≤ s → ψ s = 0 := fun s hs => krx_nec_tent_eq_zero (by
    rw [abs_of_nonneg (by linarith)]; linarith)
  have hδ0 : ∀ s, 2 ≤ s → δ s = 0 := fun s hs => by simp [hδ, hψz s hs]
  obtain ⟨p0, pd, pT⟩ := krx_nec_perturb (n := n) (w := w) (c := c) (δ := δ) (T0 := 2) hr hδc
    hδ0 hf.budget
  have hI : ∫ s in (0 : ℝ)..2, D s * δ s = η / 2 := by
    have : ∫ s in (0 : ℝ)..2, D s * δ s = ∫ s in (0 : ℝ)..2, k * ψ s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hδ]
      field_simp [(hDpos s).ne']
    rw [this, intervalIntegral.integral_const_mul, ← hJd, hk]
    field_simp
  have hpos : ∀ t, 0 ≤ t → 0 < c t + δ t := fun t ht =>
    add_pos_of_pos_of_nonneg (hf.cpos t ht) (hδnn t)
  have hcc' : ContinuousOn (fun t => c t + δ t) (Ici 0) := hf.ccont.add hδc.continuousOn
  have hfeas : HouseholdFeasible n r w a0 (fun t => a t - (∫ s in (0 : ℝ)..t, D s * δ s) / D t)
      (fun t => c t + δ t) :=
    ⟨p0.trans hf.init, hpos, hcc', pd, fun η' hη' => by
      filter_upwards [hge, eventually_ge_atTop 2] with T hT hT2
      rw [pT T hT2, hI]
      linarith⟩
  -- the gain on `[0, 2]`
  have hgain : household_objective ρ n u c 2 <
      household_objective ρ n u (fun t => c t + δ t) 2 := by
    have hδ1 : 0 < δ 1 := by
      simp only [hδ, hψ, krx_nec_tent_center (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact div_pos (mul_pos hkpos (by norm_num)) (hDpos 1)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pos
      (krx_nec_integrand_continuousOn huc (fun t ht => hf.cpos t ht.1)
        (hf.ccont.mono Icc_subset_Ici_self))
      (krx_nec_integrand_continuousOn huc (fun t ht => hpos t ht.1)
        (hcc'.mono Icc_subset_Ici_self)) (fun t ht => ?_) ⟨1, ⟨zero_le_one, one_le_two⟩, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact hmono.monotoneOn (hf.cpos t ht.1.le) (hpos t ht.1.le) (by linarith [hδnn t])
    · refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
      exact hmono (hf.cpos 1 zero_le_one) (hpos 1 zero_le_one) (by linarith)
  set gap := household_objective ρ n u (fun t => c t + δ t) 2 - household_objective ρ n u c 2
  have hgap : 0 < gap := by simp only [gap]; linarith
  obtain ⟨T, hT, hT2⟩ := ((hbest _ _ hfeas (gap / 2) (half_pos hgap)).and
    (eventually_ge_atTop 2)).exists
  have hsp := krx_nec_objective_split (ρ := ρ) (n := n) huc hf.cpos hf.ccont hpos hcc'
    zero_le_two hT2 (fun t ht => by simp [hδ0 t ht])
  simp only [gap] at hgap hT
  linarith

/-- **Necessity of the household's optimality conditions** (Acemoglu §8.2, MS pp. 314–316: the
conditions (8.12)–(8.13) and the transversality condition, there obtained from Theorem 7.14).
Let `u` be differentiable on `(0, ∞)` with continuous positive derivative `u'`, and `r` continuous
on `[0, ∞)`. For every catching-up optimal plan `(a, c)` there is a costate `μ` with
`μ = u'(c)` and `μ̇ = −(r − ρ)μ` on `[0, ∞)`; the transversality expression
`e^{−(ρ−n)t}μ(t)a(t)` is below every `η > 0` at arbitrarily late dates; and it tends to `0`
whenever the discounted wealth `exp(−∫_0^t (r − n))a(t)` converges. -/
theorem krx_household_necessity {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ}
    (hr : ContinuousOn r (Ici 0)) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ContinuousOn u' (Ioi 0)) (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (hopt : HouseholdOptimal ρ n u r w a0 a c) :
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → μ t = u' (c t)) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t) ∧
      (∀ η > 0, ∃ᶠ T in atTop, Real.exp (-(ρ - n) * T) * μ T * a T < η) ∧
      ((∃ L, Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 L)) →
        Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) atTop (𝓝 0)) := by
  set R := krx_nec_rext r with hRd
  have hRc : Continuous R := krx_nec_rext_continuous hr
  have hR : ∀ t, 0 ≤ t → R t = r t := fun t ht => krx_nec_rext_eq ht
  have hoptR := krx_nec_optimal_congr hR hopt
  have heul := krx_nec_euler hRc hu hu' hoptR
  have htvc := krx_nec_tvc_liminf hRc hu hu'pos hoptR
  set D := household_discount n R with hD
  set K := u' (c 0) with hK
  have hKpos : 0 < K := hu'pos _ (hopt.1.cpos 0 le_rfl)
  set μ : ℝ → ℝ := fun t => K * D t * Real.exp ((ρ - n) * t) with hμ
  have hμe : ∀ t, Real.exp (-(ρ - n) * t) * μ t = K * D t := fun t => by
    simp only [hμ]
    have : Real.exp (-(ρ - n) * t) * Real.exp ((ρ - n) * t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    linear_combination (K * D t) * this
  have hμu : ∀ t, 0 ≤ t → μ t = u' (c t) := fun t ht => by
    have h1 := heul t ht
    have h2 := hμe t
    have hpos := Real.exp_pos (-(ρ - n) * t)
    have : Real.exp (-(ρ - n) * t) * (μ t - u' (c t)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpos.ne'
    · linarith
  have hDR : ∀ t, 0 ≤ t → D t = household_discount n r t := fun t ht =>
    krx_nec_discount_congr hR ht
  refine ⟨μ, hμu, fun t ht => ?_, fun η hη => ?_, fun ⟨L, hL⟩ => ?_⟩
  · have he : HasDerivAt (fun s => Real.exp ((ρ - n) * s)) (Real.exp ((ρ - n) * t) * (ρ - n)) t :=
      by simpa using ((hasDerivAt_id t).const_mul (ρ - n)).exp
    have := ((household_discount_hasDerivAt (n := n) hRc t).const_mul K).mul he
    refine this.congr_deriv ?_
    simp only [hμ, hR t ht]
    ring
  · have h := htvc (η / K) (div_pos hη hKpos)
    refine h.mono fun T hT => ?_
    rw [hμe T]
    have := mul_lt_mul_of_pos_left hT hKpos
    rw [mul_div_cancel₀ _ hKpos.ne'] at this
    linarith
  · have hLR : Tendsto (fun t => D t * a t) atTop (𝓝 L) := by
      refine hL.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hDR t ht]
    have hL0 : L ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      by_contra hc
      push Not at hc
      have hev := hLR.eventually (lt_mem_nhds (by linarith : η < L))
      obtain ⟨T, h1, h2⟩ := ((htvc η hη).and_eventually hev).exists
      linarith
    have hL0' : 0 ≤ L := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hnpg := hoptR.1.npg η hη
      have := ge_of_tendsto hLR hnpg
      linarith
    have hLz : L = 0 := le_antisymm hL0 hL0'
    rw [hLz] at hLR
    have := hLR.const_mul K
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards with t
    rw [hμe t]
    ring

/-- **Reduction of the Kongsamut–Rebelo–Xie household** (Acemoglu §20.1, MS p. 818, Exercise
20.3 (2)). With prices constant at `p^A, p^S > 0` on `[0, ∞)`, an optimal plan whose
bundle is the Stone–Geary bundle of its supernumerary expenditure `Z` is an optimal plan of the
one-good household with utility the reduced utility `v`, wage `w − (p^Aγ^A − p^Sγ^S)` and
consumption `Z`. -/
theorem krx_householdOptimal_reduce {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ}
    {r w pAt pSt a cA cM cS : ℝ → ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : 0 < pA) (hpS : 0 < pS) (hpAt : ∀ t, 0 ≤ t → pAt t = pA)
    (hpSt : ∀ t, 0 ≤ t → pSt t = pS)
    (hopt : krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w pAt pSt a0 a cA cM cS)
    (hcA : ∀ t, 0 ≤ t → cA t = stoneGeary_demandA ηA ηM ηS γA pA
      (stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t)))
    (hcM : ∀ t, 0 ≤ t → cM t = stoneGeary_demandM ηA ηM ηS
      (stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t)))
    (hcS : ∀ t, 0 ≤ t → cS t = stoneGeary_demandS ηA ηM ηS γS pS
      (stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t))) :
    HouseholdOptimal ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) r
      (fun t => w t - (pA * γA - pS * γS)) a0 a
      (fun t => stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  obtain ⟨hf, hbest⟩ := hopt
  set Z : ℝ → ℝ := fun t => stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t) with hZ
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => by
    simp only [hZ, stoneGeary_supernumerary]
    have := mul_pos hpA (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos hpS (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  have hZc : ContinuousOn Z (Ici 0) := by
    simp only [hZ, stoneGeary_supernumerary]
    exact ((continuousOn_const.mul (hf.cA_cont.sub continuousOn_const)).add hf.cM_cont).add
      (continuousOn_const.mul (hf.cS_cont.add continuousOn_const))
  refine ⟨⟨hf.init, hZpos, hZc, fun t ht => ?_, hf.npg⟩, fun a' Z' hf' ε hε => ?_⟩
  · convert hf.budget t ht using 1
    rw [hpAt t ht, hpSt t ht]
    simp only [hZ, stoneGeary_supernumerary]
    ring
  obtain ⟨hdA, hdM, hdS⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) (pA := fun _ => pA) (pS := fun _ => pS) continuousOn_const
    continuousOn_const hf'.ccont (fun _ _ => hpA.ne') (fun _ _ => hpS.ne') hs.ne'
  have hfeas : krx_HouseholdFeasible γA γS n a0 r w pAt pSt a'
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z' t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z' t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z' t)) :=
    ⟨hf'.init,
      fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
        (hf'.cpos t ht)).1,
      fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
        (hf'.cpos t ht)).2.1,
      fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
        (hf'.cpos t ht)).2.2,
      hdA, hdM, hdS, fun t ht => by
        convert hf'.budget t ht using 1
        rw [hpAt t ht, hpSt t ht, stoneGeary_demand_expenditure hA hM hS hpA hpS]
        ring, hf'.npg⟩
  filter_upwards [hbest _ _ _ _ hfeas ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  have e1 : krx_objective θ ρ n ηA ηM ηS γA γS
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z' t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z' t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z' t)) T =
      household_objective ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) Z' T := rfl
  have e2 : krx_objective θ ρ n ηA ηM ηS γA γS cA cM cS T =
      household_objective ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) Z T := by
    unfold krx_objective household_objective stoneGeary_reducedUtility
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT0] at ht
    simp only [hZ]
    rw [← hcA t ht.1, ← hcM t ht.1, ← hcS t ht.1]
  rw [e1, e2] at hT
  exact hT

end HouseholdNecessity

end Acemoglu.StructuralChange
