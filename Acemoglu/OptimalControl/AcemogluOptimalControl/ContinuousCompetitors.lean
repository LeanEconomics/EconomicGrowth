/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.PiecewiseNecessity

/-! # Continuous and piecewise-continuous competitors

How optimality among *continuous* controls (the hypothesis of the earlier modules) relates to
optimality among *piecewise-continuous* controls (Acemoglu, *Introduction to Modern Economic
Growth*, MS p. 260).

* `piecewise_approx_continuous`: a piecewise-continuous control with values in a convex set is the
  limit, off a finite set, of continuous controls with values in the same set and the same bound.
* `continuous_approx_admissible`: for a constant convex control set and a free terminal state,
  every admissible pair is the limit of admissible pairs with continuous controls, in payoff and
  in terminal state.
* `piecewise_optimal_of_continuous`: so a pair that is optimal among continuous controls is
  optimal among piecewise-continuous ones, and `theorem_7_3_piecewise_of_continuous` is the
  Maximum Principle under the weaker hypothesis.
* `fixedEndpoint_continuous_not_piecewise`: with a FIXED terminal state this fails, even for
  `Y = ℝ` and polynomial `f, g`: `max ∫₀¹ (2t − 1) y dt`, `ẋ = (y² − 1)²`, `x(0) = x(1) = 0`.
  Continuous feasible controls are `±1`, with payoff `0`; the control that jumps from `−1` to `1`
  at `t = 1/2` earns `1/2`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section ApproxContinuous

/-- **Approximation by continuous controls**: `y` piecewise continuous on `[0, T]` with values in a
convex set `K` there. There are continuous `u n : ℝ → F` with values in `K` that agree with `y`
eventually at each point of `[0, T]` off a finite set. -/
theorem piecewise_approx_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} (hK : Convex ℝ K) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → F} (hy : PiecewiseCont y 0 T)
    (hyK : ∀ t ∈ Icc 0 T, y t ∈ K) :
    ∃ u : ℕ → ℝ → F, (∀ n, Continuous (u n)) ∧ (∀ n t, u n t ∈ K) ∧
      ∃ S : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ S → ∀ᶠ n in atTop, u n t = y t := by
  classical
  obtain ⟨S0, hS0⟩ := hy.1
  set S : Finset ℝ := insert 0 (insert T S0) with hS
  have hSne : (S : Set ℝ).Nonempty := ⟨0, by simp [hS]⟩
  have hScl : IsClosed (S : Set ℝ) := S.finite_toSet.isClosed
  set d : ℝ → ℝ := fun t => Metric.infDist t (S : Set ℝ) with hd
  have hdc : Continuous d := Metric.continuous_infDist_pt _
  have hd0 : ∀ t, 0 ≤ d t := fun t => Metric.infDist_nonneg
  have hdS : ∀ t, t ∉ S → 0 < d t := fun t ht =>
    (hScl.notMem_iff_infDist_pos hSne).1 fun h => ht (Finset.mem_coe.1 h)
  have hdS0 : ∀ t ∈ S, d t = 0 := fun t ht => Metric.infDist_zero_of_mem (Finset.mem_coe.2 ht)
  -- `y` frozen outside `[0, T]`
  set z : ℝ → F := fun t => y (projIcc 0 T hT t) with hz
  have hzK : ∀ t, z t ∈ K := fun t => hyK _ (projIcc 0 T hT t).2
  have hzy : ∀ t ∈ Icc 0 T, z t = y t := fun t ht => by simp only [hz, projIcc_of_mem hT ht]
  have hzc : ∀ t, t ∉ S → ContinuousAt z t := by
    intro t ht
    simp only [hS, Finset.mem_insert, not_or] at ht
    rcases lt_or_gt_of_ne ht.1 with h | h
    · refine (continuousAt_const (y := y 0)).congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      simp only [hz, projIcc_of_le_left hT (le_of_lt hs)]
    · rcases lt_or_gt_of_ne ht.2.1 with h' | h'
      · refine (hS0 t ⟨h, h'⟩ ht.2.2).congr ?_
        filter_upwards [Ioo_mem_nhds h h'] with s hs using (hzy s (Ioo_subset_Icc_self hs)).symm
      · refine (continuousAt_const (y := y T)).congr ?_
        filter_upwards [Ioi_mem_nhds h'] with s hs
        simp only [hz, projIcc_of_right_le hT (le_of_lt hs)]
  -- the cut-off: `0` near `S`, `1` where `d ≥ 2/(n+1)`
  set φ : ℕ → ℝ → ℝ := fun n t => min 1 (max 0 ((n + 1) * d t - 1)) with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n => by simp only [hφ]; fun_prop
  have hφ01 : ∀ n t, 0 ≤ φ n t ∧ φ n t ≤ 1 := fun n t =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine ⟨fun n t => φ n t • z t + (1 - φ n t) • z 0, fun n => ?_, fun n t => ?_, S,
    fun t ht hts => ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ S
    · refine (continuousAt_const (y := z 0)).congr ?_
      have h1 : ∀ᶠ s in 𝓝 t, (n + 1 : ℝ) * d s - 1 < 0 := by
        have hc : ContinuousAt (fun s => (n + 1 : ℝ) * d s - 1) t := by fun_prop
        refine hc.eventually_lt continuousAt_const ?_
        rw [hdS0 t ht]; norm_num
      filter_upwards [h1] with s hs
      have : φ n s = 0 := by simp only [hφ]; rw [max_eq_left hs.le, min_eq_right zero_le_one]
      rw [this, zero_smul, sub_zero, one_smul, zero_add]
    · exact ((hφc n).continuousAt.smul (hzc t ht)).add
        ((continuousAt_const.sub (hφc n).continuousAt).smul continuousAt_const)
  · exact hK (hzK t) (hzK 0) (hφ01 n t).1 (by linarith [(hφ01 n t).2]) (by ring)
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / d t)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdt := hdS t hts
    have h1 : 2 ≤ (n + 1 : ℝ) * d t := by
      have h2 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      rw [div_lt_iff₀ hdt] at hN
      nlinarith
    have : φ n t = 1 := by
      simp only [hφ]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [this, one_smul, sub_self, zero_smul, add_zero, hzy t ht]

/-- A solution of the integral equation for a continuous control is differentiable on all of
`[0, T]` (one-sided at the ends): the admissibility notion of the earlier modules. -/
theorem finiteHorizon_admissible_of_solves {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] {g : ℝ → E → F → E}
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) {Y : ℝ → Set F} {x0 : E} {T : ℝ}
    (hT : 0 ≤ T) {x : ℝ → E} {u : ℝ → F} (hx : PiecewiseSolves g x0 T x u) (hu : Continuous u)
    (huY : ∀ t ∈ Icc 0 T, u t ∈ Y t) : finiteHorizon_Admissible g Y x0 T x u := by
  have hq : ContinuousOn (fun t => g t (x t) (u t)) (Icc 0 T) :=
    hg.comp_continuousOn (continuousOn_id.prodMk (hx.1.prodMk hu.continuousOn))
  set Q : ℝ → E := IccExtend hT ((Icc 0 T).domRestrict fun t => g t (x t) (u t)) with hQ
  have hQc : Continuous Q := (continuousOn_iff_continuous_domRestrict.1 hq).Icc_extend'
  have hQe : ∀ t ∈ Icc 0 T, Q t = g t (x t) (u t) := fun t ht => by
    rw [hQ, IccExtend_of_mem hT _ ht]; rfl
  have hxQ : ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in (0 : ℝ)..t, Q s := fun t ht => by
    rw [hx.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hQe s ⟨hs.1, hs.2.trans ht.2⟩).symm
  refine ⟨by simpa using hx.2 0 ⟨le_rfl, hT⟩, fun t ht => ?_, huY⟩
  have hd := (hQc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x0
  rw [hQe t ht] at hd
  exact hd.hasDerivWithinAt.congr hxQ (hxQ t ht)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] {f : ℝ → E → F → ℝ}
  {g : ℝ → E → F → E} {fx : ℝ → E → F → E →L[ℝ] ℝ} {gx : ℝ → E → F → E →L[ℝ] E} {Y : Set F}
  {T : ℝ} {x0 : E}

/-- **Density of continuous controls** (constant convex control set, free terminal state): an
admissible pair is a limit of admissible pairs with continuous controls, in payoff and in
terminal state. -/
theorem continuous_approx_admissible
    (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)
    (hfx : ∀ t x y, HasFDerivAt (fun x => f t x y) (fx t x y) x)
    (hgx : ∀ t x y, HasFDerivAt (fun x => g t x y) (gx t x y) x)
    (hfxc : Continuous fun p : ℝ × E × F => fx p.1 p.2.1 p.2.2)
    (hgxc : Continuous fun p : ℝ × E × F => gx p.1 p.2.1 p.2.2) (hT : 0 ≤ T) (hY : Convex ℝ Y)
    {x : ℝ → E} {y : ℝ → F} (hxy : PiecewiseAdmissible g (fun _ => Y) x0 T x y) :
    ∃ (X : ℕ → ℝ → E) (u : ℕ → ℝ → F), (∀ n, Continuous (u n)) ∧
      (∀ᶠ n in atTop, finiteHorizon_Admissible g (fun _ => Y) x0 T (X n) (u n)) ∧
      Tendsto (fun n => finiteHorizon_W f T (X n) (u n)) atTop (𝓝 (finiteHorizon_W f T x y)) ∧
      Tendsto (fun n => X n T) atTop (𝓝 (x T)) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, hR, hyR⟩ := hxy.ctrl.bounded
  obtain ⟨u, huc, huK, S, hS⟩ := piecewise_approx_continuous
    (hY.inter (convex_closedBall (0 : F) R)) hT hxy.ctrl
    fun t ht => ⟨hxy.mem t ht, mem_closedBall_zero_iff.2 (hyR t ht)⟩
  have huR : ∀ n t, ‖u n t‖ ≤ R := fun n t => mem_closedBall_zero_iff.1 (huK n t).2
  -- the payoff as an extra state
  set G : ℝ → ℝ × E → F → ℝ × E := fun t z v => (f t z.2 v, g t z.2 v) with hG
  set DG : ℝ → ℝ × E → F → (ℝ × E →L[ℝ] ℝ × E) := fun t z v =>
    ((fx t z.2 v).comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
      ((gx t z.2 v).comp (ContinuousLinearMap.snd ℝ ℝ E)) with hDG
  have hGc : Continuous fun p : ℝ × (ℝ × E) × F => G p.1 p.2.1 p.2.2 := by
    have hm : Continuous fun p : ℝ × (ℝ × E) × F => (p.1, p.2.1.2, p.2.2) := by fun_prop
    exact (hf.comp hm).prodMk (hg.comp hm)
  have hD : ∀ t z v, HasFDerivAt (fun z => G t z v) (DG t z v) z := fun t z v =>
    ((hfx t z.2 v).comp z hasFDerivAt_snd).prodMk ((hgx t z.2 v).comp z hasFDerivAt_snd)
  have hDGc : Continuous fun p : ℝ × (ℝ × E) × F => DG p.1 p.2.1 p.2.2 := by
    have hm : Continuous fun p : ℝ × (ℝ × E) × F => (p.1, p.2.1.2, p.2.2) := by fun_prop
    have h1 : Continuous fun L : (E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
        (L.1.comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
          (L.2.comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((continuous_fst.clm_comp continuous_const).prodMk
          (continuous_snd.clm_comp continuous_const))
    exact h1.comp ((hfxc.comp hm).prodMk (hgxc.comp hm))
  have hsol := ((piecewiseAdmissible_iff_solves hg hT).1 hxy).2.2
  have hfpc := piecewiseCont_field hf hxy.cont hxy.ctrl
  set zh : ℝ → ℝ × E := fun t => (∫ s in (0 : ℝ)..t, f s (x s) (y s), x t) with hzh
  have hzsol : PiecewiseSolves G (0, x0) T zh y :=
    (piecewiseSolves_payoff_state hf hg hxy.ctrl).2
      ⟨⟨(piecewise_continuousOn_integral hfpc hT).prodMk hxy.cont, fun t _ => rfl⟩, hsol⟩
  obtain ⟨C, hC, η, hη, hnear⟩ := piecewise_state_near hGc hD hDGc hT hzsol hxy.ctrl R
  set I : ℕ → ℝ := fun n => ∫ s in (0 : ℝ)..T, ‖G s (zh s) (u n s) - G s (zh s) (y s)‖ with hI
  obtain ⟨B, -, hB, -⟩ := piecewise_tube hGc hD hDGc hzsol.1 R
  have hzhc : ContinuousOn zh (Icc 0 T) := hzsol.1
  have hI0 : Tendsto I atTop (𝓝 0) := by
    have h0 : ∫ _ in (0 : ℝ)..T, (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B + B)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) (by simp) ?_
    · have h1 := piecewiseCont_field hGc hzhc
        (piecewiseCont_of_continuousOn (huc n).continuousOn)
      have h2 := piecewiseCont_field hGc hzhc hxy.ctrl
      have h3 := ((h1.prod h2).comp (h := fun p : (ℝ × E) × (ℝ × E) => ‖p.1 - p.2‖)
        (by fun_prop)).intervalIntegrable hT
      rw [uIoc_of_le hT]
      exact h3.1.aestronglyMeasurable
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hT] at hs
      have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        (hB s hsI (zh s) (u n s) (by simp) (huR n s)).1
        (hB s hsI (zh s) (y s) (by simp) (hyR s hsI)).1)
    · have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S :=
        compl_mem_ae_iff.2 (Finset.measure_zero _ _)
      filter_upwards [hae] with s hsS hs
      rw [uIoc_of_le hT] at hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hS s ⟨hs.1.le, hs.2⟩ hsS] with n hn
      rw [hn, sub_self, norm_zero]
  have hex : ∀ n, ∃ z : ℝ → ℝ × E, I n ≤ η →
      PiecewiseSolves G (0, x0) T z (u n) ∧ ∀ t ∈ Icc 0 T, ‖z t - zh t‖ ≤ C * I n := by
    intro n
    by_cases h : I n ≤ η
    · obtain ⟨z, hz⟩ := hnear (u n) (piecewiseCont_of_continuousOn (huc n).continuousOn)
        (fun t _ => huR n t) h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨zh, fun h' => absurd h' h⟩
  choose z hz using hex
  have hev : ∀ᶠ n in atTop, I n ≤ η := (hI0.eventually_lt_const hη).mono fun n hn => hn.le
  have hzT : Tendsto (fun n => z n T) atTop (𝓝 (zh T)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (hev.mono fun n hn => (hz n hn).2 T ⟨hT, le_rfl⟩) ?_
    simpa using hI0.const_mul C
  refine ⟨fun n t => (z n t).2, u, huc, ?_, ?_, (continuous_snd.tendsto _).comp hzT⟩
  · filter_upwards [hev] with n hn
    exact finiteHorizon_admissible_of_solves hg hT ((piecewiseSolves_payoff_state hf hg
      (piecewiseCont_of_continuousOn (huc n).continuousOn)).1 (hz n hn).1).2 (huc n)
      fun t _ => (huK n t).1
  · have h1 : Tendsto (fun n => (z n T).1) atTop (𝓝 (finiteHorizon_W f T x y)) :=
      (continuous_fst.tendsto _).comp hzT
    refine h1.congr' ?_
    filter_upwards [hev] with n hn
    exact ((piecewiseSolves_payoff_state hf hg
      (piecewiseCont_of_continuousOn (huc n).continuousOn)).1 (hz n hn).1).1.2 T ⟨hT, le_rfl⟩

/-- **Optimal among continuous controls implies optimal among piecewise-continuous controls**, for
a constant convex control set and a free terminal state. The reference value `W` is arbitrary: it
bounds the payoff of every continuous competitor, hence of every piecewise-continuous one. -/
theorem piecewise_optimal_of_continuous
    (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)
    (hfx : ∀ t x y, HasFDerivAt (fun x => f t x y) (fx t x y) x)
    (hgx : ∀ t x y, HasFDerivAt (fun x => g t x y) (gx t x y) x)
    (hfxc : Continuous fun p : ℝ × E × F => fx p.1 p.2.1 p.2.2)
    (hgxc : Continuous fun p : ℝ × E × F => gx p.1 p.2.1 p.2.2) (hT : 0 ≤ T) (hY : Convex ℝ Y)
    {W : ℝ} (hopt : ∀ x y, finiteHorizon_Admissible g (fun _ => Y) x0 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ W) {x : ℝ → E} {y : ℝ → F}
    (hxy : PiecewiseAdmissible g (fun _ => Y) x0 T x y) : finiteHorizon_W f T x y ≤ W := by
  obtain ⟨X, u, huc, hadm, hW, -⟩ :=
    continuous_approx_admissible hf hg hfx hgx hfxc hgxc hT hY hxy
  exact le_of_tendsto hW (hadm.mono fun n hn => hopt _ _ hn (huc n).continuousOn)

end ApproxContinuous

section ContinuousScalar

/-- **Theorem 7.3 for a piecewise-continuous `ŷ` that is only compared with continuous controls**
(Acemoglu, MS p. 268): constant convex `Y`, free terminal state. -/
theorem theorem_7_3_piecewise_of_continuous {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {Y : Set ℝ}
    {T x0 : ℝ} {xh yh : ℝ → ℝ} (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hT : 0 ≤ T) (hY : Convex ℝ Y) (had : PiecewiseAdmissible g (fun _ => Y) x0 T xh yh)
    (hopt : ∀ x y, finiteHorizon_Admissible g (fun _ => Y) x0 T x y → ContinuousOn y (Icc 0 T) →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ lam : ℝ → ℝ, lam T = 0 ∧
      PiecewiseMaxPrincipleReal f g fx gx (fun _ => Y) T xh yh 1 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y) →
        PiecewiseStationaryReal fy gy T xh yh 1 lam) := by
  have hts : Continuous fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a := by
    have h : (fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a) =
        fun a : ℝ => a • ContinuousLinearMap.id ℝ ℝ := by
      funext a; ext; simp
    rw [h]
    fun_prop
  exact theorem_7_3_piecewise hf hg hT had fun x y hxy => piecewise_optimal_of_continuous
    (fx := fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (fx t x y))
    (gx := fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (gx t x y)) hf.2.2.1 hg.2.2.1
    (fun t x y => (hf.1 t x y).hasFDerivAt) (fun t x y => (hg.1 t x y).hasFDerivAt)
    (hts.comp hf.2.2.2.1) (hts.comp hg.2.2.2.1) hT hY hopt hxy

/-- **With a fixed terminal state, optimality among continuous controls does not imply optimality
among piecewise-continuous controls.** In `max ∫₀¹ (2t − 1) y dt`, `ẋ = (y² − 1)²`,
`x(0) = x(1) = 0`, `y ∈ ℝ`, the pair `(0, 1)` is optimal among continuous controls, and a control
with one jump is feasible and earns `1/2 > 0`. -/
theorem fixedEndpoint_continuous_not_piecewise :
    finiteHorizon_AdmissibleFixed (fun _ _ y : ℝ => (y ^ 2 - 1) ^ 2) (fun _ => univ) 0 0 1
        (fun _ => 0) (fun _ => 1) ∧
      (∀ x y : ℝ → ℝ, finiteHorizon_AdmissibleFixed (fun _ _ y : ℝ => (y ^ 2 - 1) ^ 2)
        (fun _ => univ) 0 0 1 x y → ContinuousOn y (Icc 0 1) →
        finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1 x y ≤
          finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1 (fun _ : ℝ => (0 : ℝ))
            fun _ => 1) ∧
      ∃ x y : ℝ → ℝ, PiecewiseAdmissible (fun _ _ y : ℝ => (y ^ 2 - 1) ^ 2) (fun _ => univ) 0 1
        x y ∧ x 1 = 0 ∧ finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1
          (fun _ : ℝ => (0 : ℝ)) (fun _ => 1) + 1 / 2 =
          finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1 x y := by
  have hprim : ∀ a b : ℝ, ∫ t in a..b, (2 * t - 1) = (b ^ 2 - b) - (a ^ 2 - a) := fun a b => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 2 - t)
      (fun t _ => ?_) ((by fun_prop : Continuous fun t : ℝ => 2 * t - 1).intervalIntegrable _ _)
    have h := ((hasDerivAt_id' t).fun_pow 2).fun_sub (hasDerivAt_id' t)
    simpa using h
  have hW1 : finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1 (fun _ : ℝ => (0 : ℝ))
      (fun _ => 1) = 0 := by
    simp only [finiteHorizon_W, mul_one, hprim]; norm_num
  refine ⟨⟨⟨rfl, fun t _ => ?_, fun _ _ => mem_univ _⟩, rfl⟩, fun x y hxy hy => ?_,
    fun _ => 0, fun t => if t ≤ 1 / 2 then -1 else 1, ⟨?_, fun _ _ => mem_univ _, rfl,
      continuousOn_const, ∅, fun t _ _ => ?_⟩, rfl, ?_⟩
  · simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
  · rw [hW1]
    have had := piecewiseAdmissible_of_continuous hxy.1 hy
    have hr : ContinuousOn (fun t => -(y t ^ 2 - 1) ^ 2) (Icc 0 1) := by fun_prop
    have hI := piecewise_integral_eq_sub (x := fun t => -x t) (S := ∅)
      (piecewiseCont_of_continuousOn hr) had.cont.neg (fun t ht _ =>
        ((hxy.1.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).neg)
      (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [hxy.2, hxy.1.1, sub_self] at hI
    have hsq : EqOn (y ^ 2) ((fun _ => 1) ^ 2) (Icc (0 : ℝ) 1) := by
      intro t ht
      have hcont : ContinuousOn (fun t => (y t ^ 2 - 1) ^ 2) (Icc 0 1) := by fun_prop
      have h0 : ∫ t in (0 : ℝ)..1, (y t ^ 2 - 1) ^ 2 = 0 := by
        rw [intervalIntegral.integral_neg] at hI
        linarith
      by_contra hne
      have hpos : 0 < ∫ t in (0 : ℝ)..1, (y t ^ 2 - 1) ^ 2 :=
        intervalIntegral.integral_pos zero_lt_one hcont (fun s _ => sq_nonneg _)
          ⟨t, ht, lt_of_le_of_ne (sq_nonneg _) fun h => hne (by
            have := pow_eq_zero_iff two_ne_zero |>.1 h.symm
            simp only [Pi.pow_apply, one_pow]
            linarith)⟩
      exact hpos.ne' h0
    have hW0 : ∀ c : ℝ, EqOn y (fun _ => c) (Icc 0 1) →
        finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1 x y = 0 := by
      intro c hc
      have h1 : finiteHorizon_W (fun t _ y : ℝ => (2 * t - 1) * y) 1 x y =
          ∫ t in (0 : ℝ)..1, (2 * t - 1) * c := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [hc ht]
      rw [h1, intervalIntegral.integral_mul_const, hprim]
      norm_num
    rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hy continuousOn_const hsq
      (fun _ => one_ne_zero) with h | h
    · exact (hW0 1 h).le
    · exact (hW0 (-1) h).le
  · exact PiecewiseCont.glue (piecewiseCont_of_continuousOn (b := 1 / 2) continuousOn_const)
      (piecewiseCont_of_continuousOn continuousOn_const)
  · have h0 : ((if t ≤ 1 / 2 then (-1 : ℝ) else 1) ^ 2 - 1) ^ 2 = 0 := by
      split_ifs <;> norm_num
    rw [h0]
    exact hasDerivAt_const t 0
  · rw [hW1]
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => 2 * t - 1) volume a b := fun a b =>
      (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).intervalIntegrable a b
    have e1 : EqOn (fun t : ℝ => (2 * t - 1) * (if t ≤ 1 / 2 then (-1 : ℝ) else 1))
        (fun t => (2 * t - 1) * -1) (uIoc 0 (1 / 2)) := fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      simp only [ite_eq_left ht.2]
    have e2 : EqOn (fun t : ℝ => (2 * t - 1) * (if t ≤ 1 / 2 then (-1 : ℝ) else 1))
        (fun t => (2 * t - 1) * 1) (uIoc (1 / 2) 1) := fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      simp only [ite_eq_right (not_le.2 ht.1)]
    have i1 := ((hi 0 (1 / 2)).mul_const (-1)).congr e1.symm
    have i2 := ((hi (1 / 2) 1).mul_const 1).congr e2.symm
    rw [finiteHorizon_W, ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_ae (Eventually.of_forall e1),
      intervalIntegral.integral_congr_ae (Eventually.of_forall e2),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hprim, hprim]
    norm_num

end ContinuousScalar

end Acemoglu.OptimalControl
