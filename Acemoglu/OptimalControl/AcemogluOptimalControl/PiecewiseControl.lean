/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluOptimalControl.NecessaryConditions

/-! # Piecewise-continuous controls: integrals, existence, Grönwall

Acemoglu, *Introduction to Modern Economic Growth*, §7.1 (MS pp. 259–262): the book lets the
control `y` be piecewise continuous. This module sets up that class.

* `PiecewiseCont y a b`: `y` is continuous at every point of `(a, b)` outside a finite set and has
  one-sided limits at every point of `[a, b]` (from inside). Closure: `PiecewiseCont.prod`,
  `PiecewiseCont.comp`, `piecewiseCont_of_continuousOn`, `PiecewiseCont.mono`,
  `PiecewiseCont.congr`; boundedness `PiecewiseCont.bounded`; integrability
  `PiecewiseCont.intervalIntegrable`.
* `piecewise_hasDerivAt_integral`, `piecewise_integral_eq_sub`: both halves of the fundamental
  theorem of calculus, the second one for a continuous function differentiable off a finite set.
* `caratheodory_exists`: a state equation `ẇ = H(t, w)` with `H` Lipschitz in `w` and only
  integrable in `t` has a solution in integral form on `[0, T]` (weighted sup-norm contraction).
* `integral_gronwall`: Grönwall's inequality in integral form.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section PiecewiseControl

/-- Piecewise continuity on `[a, b]` (Acemoglu, §7.1): continuity at every point of `(a, b)`
outside a finite set, and one-sided limits (from inside `[a, b]`) at every point. The values at
the exceptional points are arbitrary. -/
def PiecewiseCont {F : Type*} [TopologicalSpace F] (y : ℝ → F) (a b : ℝ) : Prop :=
  (∃ S : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ S → ContinuousAt y t) ∧
    (∀ t ∈ Ico a b, ∃ r, Tendsto y (𝓝[>] t) (𝓝 r)) ∧
    ∀ t ∈ Ioc a b, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l)

variable {F W : Type*} [TopologicalSpace F] [TopologicalSpace W] {a b : ℝ}

/-- A continuous function on `[a, b]` is piecewise continuous. -/
theorem piecewiseCont_of_continuousOn {y : ℝ → F} (hy : ContinuousOn y (Icc a b)) :
    PiecewiseCont y a b := by
  refine ⟨⟨∅, fun t ht _ => (hy t (Ioo_subset_Icc_self ht)).continuousAt
    (Icc_mem_nhds ht.1 ht.2)⟩, fun t ht => ⟨y t, ?_⟩, fun t ht => ⟨y t, ?_⟩⟩
  · refine (hy t ⟨ht.1, ht.2.le⟩).mono_left (nhdsWithin_le_of_mem ?_)
    exact mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩
  · refine (hy t ⟨ht.1.le, ht.2⟩).mono_left (nhdsWithin_le_of_mem ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT ht.1) fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩

/-- Pairs of piecewise-continuous functions. -/
theorem PiecewiseCont.prod {y : ℝ → F} {z : ℝ → W} (hy : PiecewiseCont y a b)
    (hz : PiecewiseCont z a b) : PiecewiseCont (fun t => (y t, z t)) a b := by
  classical
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := hy
  obtain ⟨⟨S', hS'⟩, hr', hl'⟩ := hz
  refine ⟨⟨S ∪ S', fun t ht hts => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Finset.notMem_union] at hts
    exact (hS t ht hts.1).prodMk (hS' t ht hts.2)
  · obtain ⟨r, h⟩ := hr t ht
    obtain ⟨r', h'⟩ := hr' t ht
    exact ⟨(r, r'), h.prodMk_nhds h'⟩
  · obtain ⟨r, h⟩ := hl t ht
    obtain ⟨r', h'⟩ := hl' t ht
    exact ⟨(r, r'), h.prodMk_nhds h'⟩

/-- A continuous function of a piecewise-continuous one is piecewise continuous. -/
theorem PiecewiseCont.comp {y : ℝ → F} (hy : PiecewiseCont y a b) {h : F → W}
    (hh : Continuous h) : PiecewiseCont (fun t => h (y t)) a b := by
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := hy
  refine ⟨⟨S, fun t ht hts => hh.continuousAt.comp (hS t ht hts)⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨r, h'⟩ := hr t ht
    exact ⟨h r, (hh.tendsto r).comp h'⟩
  · obtain ⟨r, h'⟩ := hl t ht
    exact ⟨h r, (hh.tendsto r).comp h'⟩

/-- Restriction to a smaller interval. -/
theorem PiecewiseCont.mono {y : ℝ → F} (hy : PiecewiseCont y a b) {c d : ℝ} (hac : a ≤ c)
    (hdb : d ≤ b) : PiecewiseCont y c d := by
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := hy
  exact ⟨⟨S, fun t ht hts => hS t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩ hts⟩,
    fun t ht => hr t ⟨hac.trans ht.1, ht.2.trans_le hdb⟩,
    fun t ht => hl t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩⟩

/-- Piecewise continuity on `[a, b]` only depends on the values on `(a, b)`. -/
theorem PiecewiseCont.congr {y z : ℝ → F} (hy : PiecewiseCont y a b)
    (h : ∀ t ∈ Ioo a b, z t = y t) : PiecewiseCont z a b := by
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := hy
  refine ⟨⟨S, fun t ht hts => (hS t ht hts).congr ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (h s hs).symm
  · obtain ⟨r, h'⟩ := hr t ht
    refine ⟨r, h'.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs using (h s ⟨ht.1.trans_lt hs.1, hs.2⟩).symm
  · obtain ⟨r, h'⟩ := hl t ht
    refine ⟨r, h'.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs using (h s ⟨hs.1, hs.2.trans_le ht.2⟩).symm

/-- Gluing two piecewise-continuous functions at `c`. -/
theorem PiecewiseCont.glue {y z : ℝ → F} {c : ℝ} (hy : PiecewiseCont y a c)
    (hz : PiecewiseCont z c b) : PiecewiseCont (fun t => if t ≤ c then y t else z t) a b := by
  classical
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := hy
  obtain ⟨⟨S', hS'⟩, hr', hl'⟩ := hz
  have hlt : ∀ t < c, (fun t => if t ≤ c then y t else z t) =ᶠ[𝓝 t] y := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs using ite_eq_left (le_of_lt hs)
  have hgt : ∀ t, c < t → (fun t => if t ≤ c then y t else z t) =ᶠ[𝓝 t] z := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs using ite_eq_right (not_le.2 hs)
  refine ⟨⟨insert c (S ∪ S'), fun t ht hts => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_union, not_or] at hts
    rcases lt_or_gt_of_ne hts.1 with h | h
    · exact (hS t ⟨ht.1, h⟩ hts.2.1).congr (hlt t h).symm
    · exact (hS' t ⟨h, ht.2⟩ hts.2.2).congr (hgt t h).symm
  · rcases lt_or_ge t c with h | h
    · obtain ⟨r, h'⟩ := hr t ⟨ht.1, h⟩
      exact ⟨r, h'.congr' ((hlt t h).filter_mono nhdsWithin_le_nhds).symm⟩
    · obtain ⟨r, h'⟩ := hr' t ⟨h, ht.2⟩
      refine ⟨r, h'.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (not_le.2 (h.trans_lt hs))).symm
  · rcases le_or_gt t c with h | h
    · obtain ⟨r, h'⟩ := hl t ⟨ht.1, h⟩
      refine ⟨r, h'.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left (le_of_lt (lt_of_lt_of_le hs h))).symm
    · obtain ⟨r, h'⟩ := hl' t ⟨h, ht.2⟩
      exact ⟨r, h'.congr' ((hgt t h).filter_mono nhdsWithin_le_nhds).symm⟩

variable {V : Type*} [NormedAddCommGroup V]

/-- A piecewise-continuous function is bounded on `[a, b]`. -/
theorem PiecewiseCont.bounded {y : ℝ → V} (hy : PiecewiseCont y a b) :
    ∃ R, 0 ≤ R ∧ ∀ t ∈ Icc a b, ‖y t‖ ≤ R := by
  obtain ⟨-, hr, hl⟩ := hy
  have hlim : ∀ {l : Filter ℝ} {r : V}, Tendsto y l (𝓝 r) → ∀ᶠ s in l, ‖y s‖ ≤ ‖r‖ + 1 :=
    fun h => (h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ => le_of_lt
  have key : ∃ R, ∀ t ∈ Icc a b, ‖y t‖ ≤ R := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ R, ∀ t ∈ s, ‖y t‖ ≤ R) ⟨0, by simp⟩
      (fun s t hst ⟨R, h⟩ => ⟨R, fun x hx => h x (hst hx)⟩)
      (fun s t ⟨R, h⟩ ⟨R', h'⟩ => ⟨max R R', fun x hx => hx.elim
        (fun hx => (h x hx).trans (le_max_left _ _))
        fun hx => (h' x hx).trans (le_max_right _ _)⟩) fun t ht => ?_
    have h1 : ∃ R, ∀ᶠ s in 𝓝[>] t, s ∈ Icc a b → ‖y s‖ ≤ R := by
      rcases ht.2.lt_or_eq with h | h
      · obtain ⟨r, hr⟩ := hr t ⟨ht.1, h⟩
        exact ⟨_, (hlim hr).mono fun s hs _ => hs⟩
      · refine ⟨0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs hs'
        exact absurd hs'.2 (not_le.2 (h ▸ hs))
    have h2 : ∃ R, ∀ᶠ s in 𝓝[<] t, s ∈ Icc a b → ‖y s‖ ≤ R := by
      rcases ht.1.lt_or_eq with h | h
      · obtain ⟨r, hr⟩ := hl t ⟨h, ht.2⟩
        exact ⟨_, (hlim hr).mono fun s hs _ => hs⟩
      · refine ⟨0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs hs'
        exact absurd hs'.1 (not_le.2 (h ▸ hs))
    obtain ⟨R1, h1⟩ := h1
    obtain ⟨R2, h2⟩ := h2
    have h3 : ∀ᶠ s in 𝓝 t, s ∈ Icc a b → ‖y s‖ ≤ max (max R1 R2) ‖y t‖ := by
      rw [eventually_nhdsWithin_iff] at h1 h2
      filter_upwards [h1, h2] with s hs1 hs2 hs
      rcases lt_trichotomy s t with h | h | h
      · exact (hs2 h hs).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [h]; exact le_max_right _ _
      · exact (hs1 h hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨{s | s ∈ Icc a b → ‖y s‖ ≤ max (max R1 R2) ‖y t‖} ∩ Icc a b,
      inter_mem (mem_nhdsWithin_of_mem_nhds h3) self_mem_nhdsWithin, _, fun s hs => hs.1 hs.2⟩
  obtain ⟨R, hR⟩ := key
  exact ⟨max R 0, le_max_right _ _, fun t ht => (hR t ht).trans (le_max_left _ _)⟩

/-- A piecewise-continuous function is integrable. -/
theorem PiecewiseCont.intervalIntegrable {y : ℝ → V} (hy : PiecewiseCont y a b)
    (hab : a ≤ b) : IntervalIntegrable y volume a b := by
  obtain ⟨R, -, hR⟩ := hy.bounded
  obtain ⟨⟨S, hS⟩, -, -⟩ := hy
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hm : AEStronglyMeasurable y (volume.restrict (Ioo a b)) := by
    have hae : (Ioo a b \ (S : Set ℝ) : Set ℝ) =ᵐ[volume] Ioo a b :=
      sdiff_null_ae_eq_self (S.finite_toSet.measure_zero _)
    rw [← Measure.restrict_congr_set hae]
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_)
      (measurableSet_Ioo.diff S.finite_toSet.measurableSet)
    exact (hS t ht.1 (by simpa using ht.2)).continuousWithinAt
  refine Integrable.of_bound hm R ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hR t (Ioo_subset_Icc_self ht)

variable [NormedSpace ℝ V]

/-- FTC, first half: the integral of a piecewise-continuous function is differentiable at the
continuity points. -/
theorem piecewise_hasDerivAt_integral [CompleteSpace V] {q : ℝ → V} (hq : PiecewiseCont q a b)
    {t : ℝ} (ht : t ∈ Ioo a b) (hc : ContinuousAt q t) :
    HasDerivAt (fun t => ∫ s in a..t, q s) (q t) t := by
  have hI := hq.intervalIntegrable (ht.1.trans ht.2).le
  refine intervalIntegral.integral_hasDerivAt_right
    (hI.mono_set ?_) ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2, ?_⟩ hc
  · rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.trans ht.2).le]
    exact Icc_subset_Icc_right ht.2.le
  · exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le (ht.1.trans ht.2).le).1 hI)).1

/-- The integral of a piecewise-continuous function is continuous. -/
theorem piecewise_continuousOn_integral {q : ℝ → V} (hq : PiecewiseCont q a b) (hab : a ≤ b) :
    ContinuousOn (fun t => ∫ s in a..t, q s) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := q) (a := a)
    (b := b) (by
      rw [uIcc_of_le hab]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hq.intervalIntegrable hab))
  rwa [uIcc_of_le hab] at h

/-- FTC, second half: a continuous function with derivative `q` off a finite set, `q` piecewise
continuous, is the integral of `q`. -/
theorem piecewise_integral_eq_sub [CompleteSpace V] {x q : ℝ → V} (hq : PiecewiseCont q a b)
    (hx : ContinuousOn x (Icc a b)) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt x (q t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..t, q s = x t - x a := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le x q ht.1 S.countable_toSet
    (hx.mono (Icc_subset_Icc_right ht.2)) (fun s hs => hd s ⟨hs.1.1, hs.1.2.trans_le ht.2⟩ ?_)
    ((hq.mono le_rfl ht.2).intervalIntegrable ht.1)
  simpa using hs.2

/-- **Existence for a state equation with an integrable right-hand side** (used with
piecewise-continuous controls): if `H(t, ·)` is `K`-Lipschitz on `[0, T]` and `t ↦ H(t, w(t))` is
integrable for every continuous `w`, then `w(t) = z₀ + ∫₀ᵗ H(s, w(s)) ds` has a continuous
solution on `[0, T]`. -/
theorem caratheodory_exists [CompleteSpace V] {H : ℝ → V → V} {T K : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hl : ∀ t ∈ Icc 0 T, ∀ w w', ‖H t w - H t w'‖ ≤ K * ‖w - w'‖)
    (hint : ∀ w : ℝ → V, Continuous w → IntervalIntegrable (fun t => H t (w t)) volume 0 T)
    (z0 : V) : ∃ w : ℝ → V, Continuous w ∧
      ∀ t ∈ Icc 0 T, w t = z0 + ∫ s in (0 : ℝ)..t, H s (w s) := by
  set c : ℝ := 2 * (K + 1) with hc
  have hc0 : 0 < c := by positivity
  -- the path `e^{c s} v(s)` attached to `v ∈ C([0, T])`
  let P : C(Icc (0 : ℝ) T, V) → ℝ → V := fun v s => Real.exp (c * s) • v (projIcc 0 T hT s)
  have hP : ∀ v, Continuous (P v) := fun v =>
    (by fun_prop : Continuous fun s : ℝ => Real.exp (c * s)).smul
      (v.continuous.comp continuous_projIcc)
  have hprim : ∀ v, ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, H s (P v s)) (Icc 0 T) := by
    intro v
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => H s (P v s)) (a := 0) (b := T) (by
        rw [uIcc_of_le hT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (hint _ (hP v)))
    rwa [uIcc_of_le hT] at h
  let Ψ : C(Icc (0 : ℝ) T, V) → C(Icc (0 : ℝ) T, V) := fun v =>
    ⟨fun t => Real.exp (-(c * t)) • (z0 + ∫ s in (0 : ℝ)..t, H s (P v s)),
      (by fun_prop : Continuous fun t : Icc (0 : ℝ) T => Real.exp (-(c * t))).smul
        (continuous_const.add (continuousOn_iff_continuous_domRestrict.1 (hprim v)))⟩
  have hsub : ∀ v, ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => H s (P v s)) volume 0 t :=
    fun v t ht => (hint _ (hP v)).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hcontr : ContractingWith (1 / 2 : NNReal) Ψ := by
    refine ⟨by
      rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have hbd : ∀ s ∈ Icc (0 : ℝ) t, ‖H s (P v s) - H s (P v' s)‖ ≤
        K * dist v v' * Real.exp (c * s) := by
      intro s hs
      refine (hl s ⟨hs.1, hs.2.trans t.2.2⟩ _ _).trans ?_
      have : P v s - P v' s = Real.exp (c * s) •
          (v (projIcc 0 T hT s) - v' (projIcc 0 T hT s)) := (smul_sub _ _ _).symm
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← dist_eq_norm]
      have h1 := ContinuousMap.dist_apply_le_dist (f := v) (g := v') (projIcc 0 T hT s)
      calc K * (Real.exp (c * s) * dist (v (projIcc 0 T hT s)) (v' (projIcc 0 T hT s)))
          ≤ K * (Real.exp (c * s) * dist v v') := by gcongr
        _ = _ := by ring
    have hexp : ∫ s in (0 : ℝ)..t, K * dist v v' * Real.exp (c * s) =
        K * dist v v' * ((Real.exp (c * t) - 1) / c) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) Real.exp hc0.ne'
      rw [this, integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
      ring
    have hI : ‖(∫ s in (0 : ℝ)..t, H s (P v s)) - ∫ s in (0 : ℝ)..t, H s (P v' s)‖ ≤
        K * dist v v' * ((Real.exp (c * t) - 1) / c) := by
      rw [← intervalIntegral.integral_sub (hsub v t t.2) (hsub v' t t.2), ← hexp]
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_
        ((by fun_prop : Continuous fun s : ℝ => K * dist v v' * Real.exp (c * s)
          ).intervalIntegrable _ _)
      exact Eventually.of_forall fun s hs => hbd s (Ioc_subset_Icc_self hs)
    change dist (Real.exp (-(c * t)) • (z0 + ∫ s in (0 : ℝ)..t, H s (P v s)))
      (Real.exp (-(c * t)) • (z0 + ∫ s in (0 : ℝ)..t, H s (P v' s))) ≤ _
    rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hep := Real.exp_pos (-(c * (t : ℝ)))
    have hd := dist_nonneg (x := v) (y := v')
    calc Real.exp (-(c * t)) * _ ≤ Real.exp (-(c * t)) *
          (K * dist v v' * ((Real.exp (c * t) - 1) / c)) := by gcongr
      _ = K * dist v v' * ((Real.exp (-(c * t)) * Real.exp (c * t) - Real.exp (-(c * t))) / c) :=
          by ring
      _ ≤ K * dist v v' * (1 / c) := by rw [he]; gcongr; linarith
      _ = (K / c) * dist v v' := by ring
      _ ≤ (1 / 2 : NNReal) * dist v v' := by
          have : K / c ≤ 1 / 2 := by rw [div_le_div_iff₀ hc0 two_pos, hc]; linarith
          have h2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by simp
          rw [h2]
          gcongr
  obtain ⟨v, hv⟩ : ∃ v, Ψ v = v := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  refine ⟨P v, hP v, fun t ht => ?_⟩
  have h1 : v ⟨t, ht⟩ = Real.exp (-(c * t)) • (z0 + ∫ s in (0 : ℝ)..t, H s (P v s)) := by
    conv_lhs => rw [← hv]
    rfl
  change Real.exp (c * t) • v (projIcc 0 T hT t) = _
  rw [projIcc_of_mem hT ht, h1, smul_smul, ← Real.exp_add]
  simp

/-- Grönwall's inequality in integral form: `φ(t) ≤ a + K ∫₀ᵗ φ` implies `φ(t) ≤ a e^{Kt}`. -/
theorem integral_gronwall {φ : ℝ → ℝ} {T a K : ℝ} (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T))
    (hφ0 : ∀ t ∈ Icc 0 T, 0 ≤ φ t) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc 0 T, φ t ≤ a + K * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ a * Real.exp (K * t) := by
  have hpc := piecewiseCont_of_continuousOn hφ
  set R : ℝ → ℝ := fun t => a + K * ∫ s in (0 : ℝ)..t, φ s with hR
  have hRc : ContinuousOn R (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (piecewise_continuousOn_integral hpc hT))
  have hR0 : ∀ t ∈ Icc 0 T, 0 ≤ R t := fun t ht => (hφ0 t ht).trans (h t ht)
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt R (K * φ t) (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, φ s) (φ t) (Ici t) t := by
      refine intervalIntegral.integral_hasDerivWithinAt_right
        ((hpc.mono le_rfl ht.2.le).intervalIntegrable ht.1) (t := Ioi t) ?_ ?_
      · refine ⟨Ioo t T, Ioo_mem_nhdsGT ht.2, ?_⟩
        refine ((hφ.mono ?_).aestronglyMeasurable measurableSet_Ioo)
        exact fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩
      · refine (hφ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩
    exact (h1.const_mul K).const_add a
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := R) (f' := fun t => K * φ t)
    (δ := a) (K := K) (ε := 0) hRc hd (by simp [hR, abs_of_nonneg ha]) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hR0 s hs'),
        abs_of_nonneg (mul_nonneg hK (hφ0 s hs'))]
      exact mul_le_mul_of_nonneg_left (h s hs') hK) t ht
  rw [gronwallBound_ε0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hR0 t ht)] at this
  exact (h t ht).trans this

end PiecewiseControl

end Acemoglu.OptimalControl
