/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.ControlSensitivity
import AcemogluOptimalControl.PiecewiseControl

/-! # Sensitivity of a vector state to a piecewise-continuous control

Tools for the maximum principle of Acemoglu, *Introduction to Modern Economic Growth*, §7.1–§7.3
(MS pp. 262–276), with vector states and piecewise-continuous controls. State equation
`ż = G(t, z, u)`, `G` and `D_z G` jointly continuous (nothing is assumed about `u ↦ G`
beyond continuity).

* `PiecewiseSolves G z₀ T x u`: `x` is continuous on `[0, T]` and `x(t) = z₀ + ∫₀ᵗ G(s, x, u) ds`;
  `piecewiseSolves_iff_hasDerivAt`: for piecewise-continuous `u` this is the same as
  `x(0) = z₀` and `ẋ = G(t, x, u)` off a finite set.
* `piecewise_tube`: Lipschitz and uniform-continuity constants in a tube around the reference.
* `piecewise_state_near`: a control whose field is `L¹`-close to the reference one along `x̂` has a
  state on `[0, T]`, within a constant times that distance of `x̂`.
* `piecewise_adjoint_exists`, `piecewise_adjoint_duhamel`: the transition operator `M(t)`,
  `Ṁ = −M D_zG`, `M(T) = 1`, and variation of constants `D(T) = ∫ M (Ḋ − D_zG D)`.
* `piecewise_strict_estimate`: first-order comparison of two perturbed endpoints with an error
  proportional to the `L¹` distance of the two fields.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section PiecewiseSensitivity

variable {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F]

/-- `x` solves `ẋ = G(t, x, u)`, `x(0) = z₀` on `[0, T]` in integral form. -/
def PiecewiseSolves (G : ℝ → Z → F → Z) (z0 : Z) (T : ℝ) (x : ℝ → Z) (u : ℝ → F) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t = z0 + ∫ s in (0 : ℝ)..t, G s (x s) (u s)

omit [NormedSpace ℝ Z] in
/-- A jointly continuous field along a continuous state and a piecewise-continuous control is
piecewise continuous. -/
theorem piecewiseCont_field {W : Type*} [TopologicalSpace W] {G : ℝ → Z → F → W}
    (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2) {a b : ℝ} {x : ℝ → Z} {u : ℝ → F}
    (hx : ContinuousOn x (Icc a b)) (hu : PiecewiseCont u a b) :
    PiecewiseCont (fun t => G t (x t) (u t)) a b :=
  ((piecewiseCont_of_continuousOn continuousOn_id).prod
    ((piecewiseCont_of_continuousOn hx).prod hu)).comp hG

/-- Integral form and differential form (off a finite set) of the state equation agree. -/
theorem piecewiseSolves_iff_hasDerivAt [CompleteSpace Z] {G : ℝ → Z → F → Z}
    (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2) {z0 : Z} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Z} {u : ℝ → F} (hu : PiecewiseCont u 0 T) :
    PiecewiseSolves G z0 T x u ↔ x 0 = z0 ∧ ContinuousOn x (Icc 0 T) ∧
      ∃ S : Finset ℝ, ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt x (G t (x t) (u t)) t := by
  constructor
  · rintro ⟨hx, h⟩
    have hq := piecewiseCont_field hG hx hu
    obtain ⟨S, hS⟩ := hq.1
    refine ⟨by simpa using h 0 ⟨le_rfl, hT⟩, hx, S, fun t ht hts => ?_⟩
    refine ((piecewise_hasDerivAt_integral hq ht (hS t ht hts)).const_add z0
      ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h s (Ioo_subset_Icc_self hs)
  · rintro ⟨h0, hx, S, hS⟩
    refine ⟨hx, fun t ht => ?_⟩
    rw [piecewise_integral_eq_sub (piecewiseCont_field hG hx hu) hx hS ht, h0]
    abel

/-- Constants in the unit tube around a continuous path, for controls bounded by `R`: a bound for
the field, a Lipschitz constant in the state, and uniform continuity in the state. -/
theorem piecewise_tube [ProperSpace Z] [ProperSpace F] {G : ℝ → Z → F → Z}
    {DG : ℝ → Z → F → Z →L[ℝ] Z} (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2)
    (hD : ∀ t z u, HasFDerivAt (fun z => G t z u) (DG t z u) z)
    (hDG : Continuous fun p : ℝ × Z × F => DG p.1 p.2.1 p.2.2) {T : ℝ} {xh : ℝ → Z}
    (hxh : ContinuousOn xh (Icc 0 T)) (R : ℝ) :
    ∃ B, 0 ≤ B ∧
      (∀ t ∈ Icc 0 T, ∀ z u, ‖z - xh t‖ ≤ 1 → ‖u‖ ≤ R → ‖G t z u‖ ≤ B ∧ ‖DG t z u‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ z z' u, ‖z - xh t‖ ≤ 1 → ‖z' - xh t‖ ≤ 1 → ‖u‖ ≤ R →
        ‖G t z u - G t z' u‖ ≤ B * ‖z - z'‖) ∧
      ∀ ω > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ z u, ‖z - xh t‖ ≤ δ → ‖u‖ ≤ R →
        ‖G t z u - G t (xh t) u‖ ≤ ω ∧ ‖DG t z u - DG t (xh t) u‖ ≤ ω := by
  set K : Set (ℝ × Z × F) := (fun p : ℝ × Z × F => (p.1, xh p.1 + p.2.1, p.2.2)) ''
    (Icc 0 T ×ˢ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 R) with hKdef
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod ((isCompact_closedBall 0 1).prod
      (isCompact_closedBall 0 R))).image_of_continuousOn ?_
    refine continuousOn_fst.prodMk (ContinuousOn.prodMk (ContinuousOn.add ?_ ?_) ?_)
    · exact hxh.comp continuousOn_fst fun p hp => hp.1
    · fun_prop
    · fun_prop
  have hKm : ∀ t ∈ Icc 0 T, ∀ z u, ‖z - xh t‖ ≤ 1 → ‖u‖ ≤ R → (t, z, u) ∈ K :=
    fun t ht z u hz hu => ⟨(t, z - xh t, u), ⟨ht, by simpa using hz, by simpa using hu⟩, by simp⟩
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn hDG.continuousOn
  have hb1 : ∀ t ∈ Icc 0 T, ∀ z u, ‖z - xh t‖ ≤ 1 → ‖u‖ ≤ R →
      ‖G t z u‖ ≤ max 0 (max B1 B2) ∧ ‖DG t z u‖ ≤ max 0 (max B1 B2) :=
    fun t ht z u hz hu => ⟨(hB1 _ (hKm t ht z u hz hu)).trans
      ((le_max_left _ _).trans (le_max_right _ _)), (hB2 _ (hKm t ht z u hz hu)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨max 0 (max B1 B2), le_max_left _ _, hb1, fun t ht z z' u hz hz' hu => ?_,
    fun ω hω => ?_⟩
  · refine (convex_closedBall (xh t) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => G t z u) (fun w _ => (hD t w u).hasFDerivWithinAt)
      (fun w hw => (hb1 t ht w u (by simpa [dist_eq_norm] using hw) hu).2) ?_ ?_
    · simpa [dist_eq_norm] using hz'
    · simpa [dist_eq_norm] using hz
  · obtain ⟨δ1, h1, hu1⟩ := sensitivity_uniform_near hK (fun _ _ => hG.continuousAt) hω
    obtain ⟨δ2, h2, hu2⟩ := sensitivity_uniform_near hK (fun _ _ => hDG.continuousAt) hω
    refine ⟨min δ1 δ2 / 2, by positivity, fun t ht z u hz hu => ?_⟩
    have hm : (t, xh t, u) ∈ K := hKm t ht _ u (by simp) hu
    have hd : dist (t, xh t, u) (t, z, u) < min δ1 δ2 := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_comm, dist_eq_norm]
      simp only
      rw [max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)]
      have : 0 < min δ1 δ2 := lt_min h1 h2
      linarith
    constructor
    · have := hu1 _ hm (t, z, u) (hd.trans_le (min_le_left _ _))
      rw [dist_comm, dist_eq_norm] at this
      exact this.le
    · have := hu2 _ hm (t, z, u) (hd.trans_le (min_le_right _ _))
      rw [dist_comm, dist_eq_norm] at this
      exact this.le

/-- **State of a nearby control.** Around a solution `(x̂, û)`, for controls bounded by `R`:
if `θ = ∫ ‖G(s, x̂, u) − G(s, x̂, û)‖` is small then `u` has a state `x` on `[0, T]` from the
same initial value and `‖x − x̂‖ ≤ C θ`. -/
theorem piecewise_state_near [ProperSpace Z] [ProperSpace F] {G : ℝ → Z → F → Z}
    {DG : ℝ → Z → F → Z →L[ℝ] Z} (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2)
    (hD : ∀ t z u, HasFDerivAt (fun z => G t z u) (DG t z u) z)
    (hDG : Continuous fun p : ℝ × Z × F => DG p.1 p.2.1 p.2.2) {T : ℝ} (hT : 0 ≤ T) {z0 : Z}
    {xh : ℝ → Z} {uh : ℝ → F} (hs : PiecewiseSolves G z0 T xh uh) (huh : PiecewiseCont uh 0 T)
    (R : ℝ) :
    ∃ C > 0, ∃ η > 0, ∀ u : ℝ → F, PiecewiseCont u 0 T → (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R) →
      ∫ s in (0 : ℝ)..T, ‖G s (xh s) (u s) - G s (xh s) (uh s)‖ ≤ η →
      ∃ x, PiecewiseSolves G z0 T x u ∧ ∀ t ∈ Icc 0 T, ‖x t - xh t‖ ≤
        C * ∫ s in (0 : ℝ)..T, ‖G s (xh s) (u s) - G s (xh s) (uh s)‖ := by
  obtain ⟨B, hB, -, hlip, -⟩ := piecewise_tube hG hD hDG hs.1 R
  obtain ⟨r, hrl, hr1, hrn, hrf⟩ := sensitivity_retract (Z := Z) one_pos
  refine ⟨Real.exp (B * T), Real.exp_pos _, Real.exp (-(B * T)), Real.exp_pos _,
    fun u hu huR hθ => ?_⟩
  set θ := ∫ s in (0 : ℝ)..T, ‖G s (xh s) (u s) - G s (xh s) (uh s)‖ with hθdef
  have hrc : Continuous r := (LipschitzWith.of_dist_le_mul (K := 2) fun w w' => by
    rw [dist_eq_norm, dist_eq_norm]; exact hrl w w').continuous
  set H : ℝ → Z → Z := fun t w => G t (xh t + r w) (u t) - G t (xh t) (uh t) with hH
  have hHpc : ∀ w : ℝ → Z, ContinuousOn w (Icc 0 T) →
      PiecewiseCont (fun t => H t (w t)) 0 T := fun w hw =>
    ((piecewiseCont_field hG (hs.1.add (hrc.comp_continuousOn hw)) hu).prod
      (piecewiseCont_field hG hs.1 huh)).comp (continuous_fst.sub continuous_snd)
  have hdpc : PiecewiseCont (fun s => ‖G s (xh s) (u s) - G s (xh s) (uh s)‖) 0 T :=
    ((piecewiseCont_field hG hs.1 hu).prod (piecewiseCont_field hG hs.1 huh)).comp
      (continuous_fst.sub continuous_snd).norm
  have hb : ∀ t w, ‖xh t + r w - xh t‖ ≤ 1 := fun t w => by
    rw [add_sub_cancel_left]; exact hr1 w
  obtain ⟨w, hwc, hw⟩ := caratheodory_exists (H := H) (K := B * 2) hT (by positivity)
    (fun t ht w w' => by
      have h1 := hlip t ht _ _ (u t) (hb t w) (hb t w') (huR t ht)
      simp only [hH, sub_sub_sub_cancel_right]
      refine h1.trans ?_
      rw [add_sub_add_left_eq_sub]
      nlinarith [hrl w w'])
    (fun w hw => (hHpc w hw.continuousOn).intervalIntegrable hT) 0
  have hwn := (piecewiseCont_of_continuousOn (hwc.norm.continuousOn (s := Icc 0 T)))
  have hbound : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ θ * Real.exp (B * t) := by
    refine integral_gronwall hT hwc.norm.continuousOn (fun _ _ => norm_nonneg _)
      (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _) hB fun t ht => ?_
    have hwt := hwn.mono le_rfl ht.2
    have hdt := hdpc.mono le_rfl ht.2
    rw [hw t ht, zero_add]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s =>
      ‖G s (xh s) (u s) - G s (xh s) (uh s)‖ + B * ‖w s‖) ht.1
      (Eventually.of_forall fun s hs => ?_)
      ((hdt.intervalIntegrable ht.1).add ((hwt.intervalIntegrable ht.1).const_mul B))).trans ?_
    · have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h1 := hlip s hsI (xh s + r (w s)) (xh s) (u s) (hb s _) (by simp) (huR s hsI)
      rw [add_sub_cancel_left] at h1
      have h2 : H s (w s) = (G s (xh s + r (w s)) (u s) - G s (xh s) (u s)) +
          (G s (xh s) (u s) - G s (xh s) (uh s)) := by simp [hH]
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      nlinarith [hrn (w s)]
    · rw [intervalIntegral.integral_add (hdt.intervalIntegrable ht.1)
        ((hwt.intervalIntegrable ht.1).const_mul B), intervalIntegral.integral_const_mul]
      gcongr
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => norm_nonneg _) (hdpc.intervalIntegrable hT)
  have hθ0 : 0 ≤ θ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  have hbound' : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ Real.exp (B * T) * θ := fun t ht => by
    refine (hbound t ht).trans ?_
    rw [mul_comm]
    gcongr
    exact ht.2
  have hw1 : ∀ t ∈ Icc 0 T, r (w t) = w t := fun t ht => by
    refine hrf _ ((hbound' t ht).trans ?_)
    calc Real.exp (B * T) * θ ≤ Real.exp (B * T) * Real.exp (-(B * T)) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  refine ⟨fun t => xh t + w t, ⟨hs.1.add hwc.continuousOn, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have hI1 := ((hHpc w hwc.continuousOn).mono le_rfl ht.2).intervalIntegrable ht.1
    have hI2 := ((piecewiseCont_field hG hs.1 huh).mono le_rfl ht.2).intervalIntegrable ht.1
    change xh t + w t = z0 + ∫ s in (0 : ℝ)..t, G s (xh s + w s) (u s)
    rw [hs.2 t ht, hw t ht, zero_add, add_assoc, ← intervalIntegral.integral_add hI2 hI1]
    congr 1
    refine intervalIntegral.integral_congr fun s hs' => ?_
    rw [uIcc_of_le ht.1] at hs'
    simp only [hH]
    rw [hw1 s ⟨hs'.1, hs'.2.trans ht.2⟩]
    abel
  · rw [add_sub_cancel_left]
    exact hbound' t ht

/-- The transition operator: for piecewise-continuous `A(t) : Z →L Z` there is a continuous `M`
with `M(T) = 1` and `M(t) = 1 + ∫ₜᵀ M A`. -/
theorem piecewise_adjoint_exists [CompleteSpace Z] {A : ℝ → Z →L[ℝ] Z} {T : ℝ} (hT : 0 ≤ T)
    (hA : PiecewiseCont A 0 T) :
    ∃ M : ℝ → Z →L[ℝ] Z, ContinuousOn M (Icc 0 T) ∧ M T = 1 ∧
      ∀ t ∈ Ioo 0 T, ContinuousAt A t → HasDerivAt M (-(M t).comp (A t)) t := by
  obtain ⟨K, hK, hAK⟩ := hA.bounded
  have hmul : Continuous fun p : (Z →L[ℝ] Z) × (Z →L[ℝ] Z) => p.1.comp p.2 := by fun_prop
  have hpc : ∀ w : ℝ → Z →L[ℝ] Z, ContinuousOn w (Icc 0 T) →
      PiecewiseCont (fun t => (w t).comp (A t)) 0 T := fun w hw =>
    ((piecewiseCont_of_continuousOn hw).prod hA).comp hmul
  obtain ⟨X, hXc, hX⟩ := caratheodory_exists (V := Z →L[ℝ] Z)
    (H := fun s X => X.comp (A (T - s))) (K := K) hT hK
    (fun t ht w w' => by
      rw [← ContinuousLinearMap.sub_comp, mul_comm]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact hAK _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun w hw => by
      have h := ((hpc (fun t => w (T - t)) (by fun_prop)).intervalIntegrable hT).comp_sub_left T
      simpa using h.symm) 1
  have hMc : Continuous fun t => X (T - t) := by fun_prop
  refine ⟨fun t => X (T - t), hMc.continuousOn, ?_, fun t ht hc => ?_⟩
  · have := hX 0 ⟨le_rfl, hT⟩
    simpa using this
  · have hq := hpc _ hMc.continuousOn
    have hform : ∀ s ∈ Icc 0 T, X (T - s) = (1 + ∫ r in (0 : ℝ)..T, (X (T - r)).comp (A r)) -
        ∫ r in (0 : ℝ)..s, (X (T - r)).comp (A r) := by
      intro s hs
      rw [hX (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, add_sub_assoc,
        intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable hT)
          ((hq.mono le_rfl hs.2).intervalIntegrable hs.1)]
      congr 1
      have := intervalIntegral.integral_comp_sub_left (a := s) (b := T)
        (fun r => (X r).comp (A (T - r))) T
      simp only [sub_self, sub_sub_cancel] at this
      exact this.symm
    have hd := (piecewise_hasDerivAt_integral hq ht (hmul.continuousAt.comp
      (hMc.continuousAt.prodMk hc))).const_sub (1 + ∫ r in (0 : ℝ)..T, (X (T - r)).comp (A r))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hform s (Ioo_subset_Icc_self hs)

/-- Variation of constants: if `D(t) = ∫₀ᵗ q` then `D(T) = ∫₀ᵀ M (q − A D)`. -/
theorem piecewise_adjoint_duhamel [CompleteSpace Z] {A M : ℝ → Z →L[ℝ] Z} {T : ℝ} (hT : 0 ≤ T)
    (hA : PiecewiseCont A 0 T) (hMc : ContinuousOn M (Icc 0 T)) (hMT : M T = 1)
    (hMd : ∀ t ∈ Ioo 0 T, ContinuousAt A t → HasDerivAt M (-(M t).comp (A t)) t)
    {q D : ℝ → Z} (hq : PiecewiseCont q 0 T)
    (hD : ∀ t ∈ Icc 0 T, D t = ∫ s in (0 : ℝ)..t, q s) :
    D T = ∫ s in (0 : ℝ)..T, M s (q s - A s (D s)) := by
  have hDc : ContinuousOn D (Icc 0 T) := (piecewise_continuousOn_integral hq hT).congr hD
  obtain ⟨S, hS⟩ := (hA.prod hq).1
  have hpc : PiecewiseCont (fun s => M s (q s - A s (D s))) 0 T :=
    (((piecewiseCont_of_continuousOn hMc).prod hq).prod
      (hA.prod (piecewiseCont_of_continuousOn hDc))).comp
      (h := fun p : ((Z →L[ℝ] Z) × Z) × ((Z →L[ℝ] Z) × Z) => p.1.1 (p.1.2 - p.2.1 p.2.2))
      (by fun_prop)
  have h := piecewise_integral_eq_sub (x := fun s => M s (D s)) hpc (hMc.clm_apply hDc)
    (S := S) (fun t ht hts => by
      have hc := hS t ht hts
      have hAc : ContinuousAt A t := continuousAt_fst.comp hc
      have hqc : ContinuousAt q t := continuousAt_snd.comp hc
      have hd : HasDerivAt D (q t) t := by
        refine (piecewise_hasDerivAt_integral hq ht hqc).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hD s (Ioo_subset_Icc_self hs)
      refine ((hMd t ht hAc).clm_apply hd).congr_deriv ?_
      simp only [map_sub, neg_apply, ContinuousLinearMap.comp_apply]
      abel) (t := T) ⟨hT, le_rfl⟩
  have hD0 : D 0 = 0 := by simpa using hD 0 ⟨le_rfl, hT⟩
  rw [h, hMT, hD0]
  simp

/-- **First-order comparison of two perturbed endpoints.** Around a reference `(x̂, û)` with
transition operator `M`: for every `ω > 0` there is `δ > 0` such that for two controls `u, u'`
(bounded by `R`) with states `x, x'` within `δ` of `x̂`, and `u` changing `D_zG` along `x̂` by at
most `δ` in `L¹`,
`‖x(T) − x'(T) − ∫ M (G(s, x', u) − G(s, x', u'))‖ ≤ ω ∫ ‖G(s, x', u) − G(s, x', u')‖`. -/
theorem piecewise_strict_estimate [ProperSpace Z] [ProperSpace F] {G : ℝ → Z → F → Z}
    {DG : ℝ → Z → F → Z →L[ℝ] Z} (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2)
    (hD : ∀ t z u, HasFDerivAt (fun z => G t z u) (DG t z u) z)
    (hDG : Continuous fun p : ℝ × Z × F => DG p.1 p.2.1 p.2.2) {T : ℝ} (hT : 0 ≤ T) {z0 : Z}
    {xh : ℝ → Z} {uh : ℝ → F} (hxh : ContinuousOn xh (Icc 0 T)) (huh : PiecewiseCont uh 0 T)
    {M : ℝ → Z →L[ℝ] Z} (hMc : ContinuousOn M (Icc 0 T)) (hMT : M T = 1)
    (hMd : ∀ t ∈ Ioo 0 T, ContinuousAt (fun t => DG t (xh t) (uh t)) t →
      HasDerivAt M (-(M t).comp (DG t (xh t) (uh t))) t) (R : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ u u' x x', PiecewiseCont u 0 T → PiecewiseCont u' 0 T →
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R) → (∀ t ∈ Icc 0 T, ‖u' t‖ ≤ R) →
      PiecewiseSolves G z0 T x u → PiecewiseSolves G z0 T x' u' →
      (∀ t ∈ Icc 0 T, ‖x t - xh t‖ ≤ δ) → (∀ t ∈ Icc 0 T, ‖x' t - xh t‖ ≤ δ) →
      ∫ s in (0 : ℝ)..T, ‖DG s (xh s) (u s) - DG s (xh s) (uh s)‖ ≤ δ →
      ‖x T - x' T - ∫ s in (0 : ℝ)..T, M s (G s (x' s) (u s) - G s (x' s) (u' s))‖ ≤
        ω * ∫ s in (0 : ℝ)..T, ‖G s (x' s) (u s) - G s (x' s) (u' s)‖ := by
  obtain ⟨B, hB, -, hlip, hunif⟩ := piecewise_tube hG hD hDG hxh R
  obtain ⟨m, hm0, hm⟩ := (piecewiseCont_of_continuousOn hMc).bounded
  set c : ℝ := m * Real.exp (B * T) + 1 with hc
  have hc0 : 0 < c := by positivity
  set ω' : ℝ := ω / (c * (T + 1)) with hω'
  have hω'0 : 0 < ω' := by positivity
  obtain ⟨δ0, hδ0, hu0⟩ := hunif ω' hω'0
  refine ⟨min (min δ0 1) ω', by positivity,
    fun u u' x x' hu hu' huR hu'R hx hx' hxd hx'd hDd => ?_⟩
  have hd0 : min (min δ0 1) ω' ≤ δ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : min (min δ0 1) ω' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hd2 : min (min δ0 1) ω' ≤ ω' := min_le_right _ _
  set Θ := ∫ s in (0 : ℝ)..T, ‖G s (x' s) (u s) - G s (x' s) (u' s)‖ with hΘ
  have hΘ0 : 0 ≤ Θ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  set D : ℝ → Z := fun t => x t - x' t with hDdef
  set A : ℝ → Z →L[ℝ] Z := fun t => DG t (xh t) (uh t) with hAdef
  have hA : PiecewiseCont A 0 T := piecewiseCont_field hDG hxh huh
  have hAu : PiecewiseCont (fun t => DG t (xh t) (u t)) 0 T := piecewiseCont_field hDG hxh hu
  have h1 := piecewiseCont_field hG hx.1 hu
  have h2 := piecewiseCont_field hG hx'.1 hu'
  have h3 := piecewiseCont_field hG hx'.1 hu
  have hDc : ContinuousOn D (Icc 0 T) := hx.1.sub hx'.1
  set q : ℝ → Z := fun s => G s (x s) (u s) - G s (x' s) (u' s) with hq
  have hqpc : PiecewiseCont q 0 T := (h1.prod h2).comp (continuous_fst.sub continuous_snd)
  have hepc : PiecewiseCont (fun s => G s (x' s) (u s) - G s (x' s) (u' s)) 0 T :=
    (h3.prod h2).comp (continuous_fst.sub continuous_snd)
  have hDi : ∀ t ∈ Icc 0 T, D t = ∫ s in (0 : ℝ)..t, q s := by
    intro t ht
    simp only [hDdef, hq]
    rw [intervalIntegral.integral_sub ((h1.mono le_rfl ht.2).intervalIntegrable ht.1)
      ((h2.mono le_rfl ht.2).intervalIntegrable ht.1), hx.2 t ht, hx'.2 t ht]
    abel
  have hDnpc : PiecewiseCont (fun s => ‖D s‖) 0 T := piecewiseCont_of_continuousOn hDc.norm
  -- Grönwall
  have hDb : ∀ t ∈ Icc 0 T, ‖D t‖ ≤ Θ * Real.exp (B * T) := by
    have hg := integral_gronwall (φ := fun t => ‖D t‖) (a := Θ) (K := B) hT hDc.norm
      (fun _ _ => norm_nonneg _) hΘ0 hB fun t ht => by
        have hI1 := (hepc.comp continuous_norm).mono le_rfl ht.2 |>.intervalIntegrable ht.1
        have hI2 := (hDnpc.mono le_rfl ht.2).intervalIntegrable ht.1
        rw [hDi t ht]
        refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s =>
          ‖G s (x' s) (u s) - G s (x' s) (u' s)‖ + B * ‖D s‖) ht.1
          (Eventually.of_forall fun s hs => ?_) (hI1.add (hI2.const_mul B))).trans ?_
        · have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hl := hlip s hsI (x s) (x' s) (u s) ((hxd s hsI).trans hd1)
            ((hx'd s hsI).trans hd1) (huR s hsI)
          have : q s = (G s (x' s) (u s) - G s (x' s) (u' s)) +
              (G s (x s) (u s) - G s (x' s) (u s)) := by simp [hq]
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add le_rfl hl)
        · rw [intervalIntegral.integral_add hI1 (hI2.const_mul B),
            intervalIntegral.integral_const_mul]
          gcongr
          exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun _ => norm_nonneg _)
            ((hepc.comp continuous_norm).intervalIntegrable hT)
    intro t ht
    refine (hg t ht).trans ?_
    gcongr
    exact ht.2
  have hduh := piecewise_adjoint_duhamel hT hA hMc hMT hMd hqpc hDi
  have hMe : PiecewiseCont (fun s => M s (G s (x' s) (u s) - G s (x' s) (u' s))) 0 T :=
    ((piecewiseCont_of_continuousOn hMc).prod hepc).comp
      (h := fun p : (Z →L[ℝ] Z) × Z => p.1 p.2) (by fun_prop)
  have hMq : PiecewiseCont (fun s => M s (q s - A s (D s))) 0 T :=
    (((piecewiseCont_of_continuousOn hMc).prod hqpc).prod
      (hA.prod (piecewiseCont_of_continuousOn hDc))).comp
      (h := fun p : ((Z →L[ℝ] Z) × Z) × ((Z →L[ℝ] Z) × Z) => p.1.1 (p.1.2 - p.2.1 p.2.2))
      (by fun_prop)
  change ‖D T - _‖ ≤ _
  rw [hduh, ← intervalIntegral.integral_sub (hMq.intervalIntegrable hT)
    (hMe.intervalIntegrable hT)]
  have hApc : PiecewiseCont (fun s => ‖DG s (xh s) (u s) - DG s (xh s) (uh s)‖) 0 T :=
    (hAu.prod hA).comp (continuous_fst.sub continuous_snd).norm
  have hAI := hApc.intervalIntegrable hT
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s =>
    m * (Θ * Real.exp (B * T)) * (ω' + ‖DG s (xh s) (u s) - DG s (xh s) (uh s)‖)) hT
    (Eventually.of_forall fun s hs => ?_)
    ((intervalIntegrable_const.add hAI).const_mul _)).trans ?_
  · have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hmv : ‖G s (x s) (u s) - G s (x' s) (u s) - A s (x s - x' s)‖ ≤
        (ω' + ‖DG s (xh s) (u s) - DG s (xh s) (uh s)‖) * ‖x s - x' s‖ := by
      refine (convex_closedBall (xh s) (min (min δ0 1) ω')
        ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun z => G s z (u s))
        (fun w _ => (hD s w (u s)).hasFDerivWithinAt) (fun w hw => ?_) ?_ ?_
      · rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have h4 := (hu0 s hsI w (u s) (hw.trans hd0) (huR s hsI)).2
        have : DG s w (u s) - A s = (DG s w (u s) - DG s (xh s) (u s)) +
            (DG s (xh s) (u s) - DG s (xh s) (uh s)) := by simp [hAdef]
        rw [this]
        exact (norm_add_le _ _).trans (add_le_add h4 le_rfl)
      · rw [Metric.mem_closedBall, dist_eq_norm]; exact hx'd s hsI
      · rw [Metric.mem_closedBall, dist_eq_norm]; exact hxd s hsI
    have heq : M s (q s - A s (D s)) - M s (G s (x' s) (u s) - G s (x' s) (u' s)) =
        M s (G s (x s) (u s) - G s (x' s) (u s) - A s (x s - x' s)) := by
      rw [← map_sub]
      congr 1
      simp only [hq, hDdef]
      abel
    rw [heq]
    refine ((M s).le_opNorm _).trans ?_
    calc ‖M s‖ * _ ≤ m * ((ω' + ‖DG s (xh s) (u s) - DG s (xh s) (uh s)‖) *
          (Θ * Real.exp (B * T))) := by
          gcongr
          · exact hm s hsI
          · exact hmv.trans (mul_le_mul_of_nonneg_left (hDb s hsI) (by positivity))
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hAI, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc m * (Θ * Real.exp (B * T)) * (T * ω' + _) ≤
          m * (Θ * Real.exp (B * T)) * (T * ω' + ω') := by
          gcongr
          exact hDd.trans hd2
      _ = (m * Real.exp (B * T)) * ((T + 1) * ω') * Θ := by ring
      _ ≤ c * ((T + 1) * ω') * Θ := by gcongr; rw [hc]; linarith
      _ = ω * Θ := by rw [hω']; field_simp

end PiecewiseSensitivity

end Acemoglu.OptimalControl
