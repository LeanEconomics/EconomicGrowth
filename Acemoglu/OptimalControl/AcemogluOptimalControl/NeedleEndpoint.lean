/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.PiecewiseSensitivity

/-! # Needle variations and the endpoint map

Acemoglu, *Introduction to Modern Economic Growth*, §7.2 (MS pp. 266–270): the variations behind
the maximum condition, here genuine (discontinuous) needles, for a vector state and a
piecewise-continuous reference control.

* `needleCtrl σ v û ε`: the control equal to `vᵢ` on `(σᵢ, σᵢ + εᵢ]` and to `û` elsewhere;
  `needleCtrl_mem`, `needleCtrl_notMem`, `needleCtrl_piecewiseCont`, `needleCtrl_sub`.
* `needleWindow_integral`: integrals against differences of window indicators.
* `needle_endpoint`: finitely many needles at distinct times give an endpoint map `ε ↦ x_ε(T)`
  that is `c`-close, in the Lipschitz sense (`ApproximatesLinearOn`), to the linear map
  `ε ↦ ∑ εᵢ M(σᵢ)(G(σᵢ, x̂, vᵢ) − G(σᵢ, x̂, û(σᵢ⁺)))` on a small box of the orthant `ε ≥ 0`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section NeedleEndpoint

variable {ι : Type*} {F : Type*}

open Classical in
/-- The control equal to `vᵢ` on the window `(σᵢ, σᵢ + εᵢ]` and to `û` outside all windows. -/
noncomputable def needleCtrl (σ : ι → ℝ) (v : ι → F) (uh : ℝ → F) (ε : ι → ℝ) (t : ℝ) : F :=
  if h : ∃ i, t ∈ Ioc (σ i) (σ i + ε i) then v h.choose else uh t

/-- The windows of length `ρ` are pairwise disjoint. -/
def needleDisjoint (σ : ι → ℝ) (ρ : ℝ) : Prop :=
  ∀ i j t, t ∈ Ioc (σ i) (σ i + ρ) → t ∈ Ioc (σ j) (σ j + ρ) → i = j

/-- Outside the windows the control is unchanged. -/
theorem needleCtrl_notMem {σ : ι → ℝ} {v : ι → F} {uh : ℝ → F} {ε : ι → ℝ} {t : ℝ}
    (h : ∀ i, t ∉ Ioc (σ i) (σ i + ε i)) : needleCtrl σ v uh ε t = uh t := by
  unfold needleCtrl
  rw [dite_eq_right]
  push Not
  exact h

/-- In window `i` the control is `vᵢ`. -/
theorem needleCtrl_mem {σ : ι → ℝ} {v : ι → F} {uh : ℝ → F} {ε : ι → ℝ} {ρ t : ℝ}
    (hd : needleDisjoint σ ρ) (hε : ∀ i, ε i ≤ ρ) {i : ι} (h : t ∈ Ioc (σ i) (σ i + ε i)) :
    needleCtrl σ v uh ε t = v i := by
  have hex : ∃ i, t ∈ Ioc (σ i) (σ i + ε i) := ⟨i, h⟩
  unfold needleCtrl
  rw [dite_eq_left hex]
  congr 1
  exact hd _ _ t ⟨hex.choose_spec.1, hex.choose_spec.2.trans (by linarith [hε hex.choose])⟩
    ⟨h.1, h.2.trans (by linarith [hε i])⟩

/-- The needle control takes only values of `û` and, inside the windows, of `v`. -/
theorem needleCtrl_cases {σ : ι → ℝ} {v : ι → F} {uh : ℝ → F} {ε : ι → ℝ} {ρ : ℝ}
    (hd : needleDisjoint σ ρ) (hε : ∀ i, ε i ≤ ρ) (t : ℝ) :
    needleCtrl σ v uh ε t = uh t ∨
      ∃ i, t ∈ Ioc (σ i) (σ i + ε i) ∧ needleCtrl σ v uh ε t = v i := by
  by_cases h : ∃ i, t ∈ Ioc (σ i) (σ i + ε i)
  · obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨i, hi, needleCtrl_mem hd hε hi⟩
  · push Not at h
    exact Or.inl (needleCtrl_notMem h)

/-- Needle variations of a piecewise-continuous control are piecewise continuous. -/
theorem needleCtrl_piecewiseCont [Finite ι] [TopologicalSpace F] {σ : ι → ℝ} {v : ι → F}
    {uh : ℝ → F} {ε : ι → ℝ} {ρ a b : ℝ} (hd : needleDisjoint σ ρ) (hε : ∀ i, ε i ≤ ρ)
    (huh : PiecewiseCont uh a b) : PiecewiseCont (needleCtrl σ v uh ε) a b := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := huh
  refine ⟨⟨S ∪ (Finset.univ.image σ ∪ Finset.univ.image fun i => σ i + ε i),
    fun t ht hts => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hts
    by_cases h : ∃ i, t ∈ Ioc (σ i) (σ i + ε i)
    · obtain ⟨i, hi⟩ := h
      refine (continuousAt_const (y := v i)).congr ?_
      filter_upwards [Ioo_mem_nhds hi.1 (lt_of_le_of_ne hi.2 (Ne.symm (hts.2.2 i)))] with s hs
      exact (needleCtrl_mem hd hε (Ioo_subset_Ioc_self hs)).symm
    · push Not at h
      refine (hS t ht hts.1).congr ?_
      have : ∀ i, ∀ᶠ s in 𝓝 t, s ∉ Ioc (σ i) (σ i + ε i) := fun i => by
        rcases lt_or_gt_of_ne (hts.2.1 i) with h1 | h1
        · have h2 : σ i + ε i < t := by
            by_contra h3
            exact h i ⟨h1, not_lt.1 h3⟩
          filter_upwards [Ioi_mem_nhds h2] with s hs hs'
          exact absurd hs'.2 (not_le.2 hs)
        · filter_upwards [Iio_mem_nhds h1] with s hs hs'
          exact absurd hs'.1 (not_lt.2 (le_of_lt hs))
      filter_upwards [eventually_all.2 this] with s hs using (needleCtrl_notMem hs).symm
  · by_cases h : ∃ i, t ∈ Ico (σ i) (σ i + ε i)
    · obtain ⟨i, hi⟩ := h
      refine ⟨v i, (tendsto_const_nhds (x := v i)).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hi.2] with s hs
      exact (needleCtrl_mem hd hε ⟨hi.1.trans_lt hs.1, hs.2.le⟩).symm
    · push Not at h
      obtain ⟨r, hr⟩ := hr t ht
      refine ⟨r, hr.congr' ?_⟩
      have : ∀ i, ∀ᶠ s in 𝓝[>] t, s ∉ Ioc (σ i) (σ i + ε i) := fun i => by
        rcases le_or_gt (σ i) t with h1 | h1
        · have h2 : σ i + ε i ≤ t := by
            by_contra h3
            exact h i ⟨h1, not_le.1 h3⟩
          filter_upwards [self_mem_nhdsWithin] with s hs hs'
          exact absurd hs'.2 (not_le.2 (h2.trans_lt hs))
        · filter_upwards [Ioo_mem_nhdsGT h1] with s hs hs'
          exact absurd hs'.1 (not_lt.2 hs.2.le)
      filter_upwards [eventually_all.2 this] with s hs using (needleCtrl_notMem hs).symm
  · by_cases h : ∃ i, t ∈ Ioc (σ i) (σ i + ε i)
    · obtain ⟨i, hi⟩ := h
      refine ⟨v i, (tendsto_const_nhds (x := v i)).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hi.1] with s hs
      exact (needleCtrl_mem hd hε ⟨hs.1, hs.2.le.trans hi.2⟩).symm
    · push Not at h
      obtain ⟨r, hr⟩ := hl t ht
      refine ⟨r, hr.congr' ?_⟩
      have : ∀ i, ∀ᶠ s in 𝓝[<] t, s ∉ Ioc (σ i) (σ i + ε i) := fun i => by
        rcases lt_or_ge (σ i) t with h1 | h1
        · have h2 : σ i + ε i < t := by
            by_contra h3
            exact h i ⟨h1, not_lt.1 h3⟩
          filter_upwards [Ioo_mem_nhdsLT h2] with s hs hs'
          exact absurd hs'.2 (not_le.2 hs.1)
        · filter_upwards [self_mem_nhdsWithin] with s hs hs'
          exact absurd hs'.1 (not_lt.2 ((le_of_lt hs).trans h1))
      filter_upwards [eventually_all.2 this] with s hs using (needleCtrl_notMem hs).symm

variable [Fintype ι]

/-- The signed indicator of the part of the window `(σ, σ + ρ]` between `σ + ε'` and `σ + ε`. -/
noncomputable def needleWindow (σ ε ε' t : ℝ) : ℝ :=
  (Ioc σ (σ + ε)).indicator (fun _ => (1 : ℝ)) t - (Ioc σ (σ + ε')).indicator (fun _ => 1) t

/-- Any function of the needle control: the difference between two needle lengths is a sum over
the needles. -/
theorem needleCtrl_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : ι → ℝ} {v : ι → F}
    {uh : ℝ → F} {ε ε' : ι → ℝ} {ρ : ℝ} (hd : needleDisjoint σ ρ) (hε : ∀ i, ε i ≤ ρ)
    (hε' : ∀ i, ε' i ≤ ρ) (Φ : F → V) (t : ℝ) :
    Φ (needleCtrl σ v uh ε t) - Φ (needleCtrl σ v uh ε' t) =
      ∑ i, needleWindow (σ i) (ε i) (ε' i) t • (Φ (v i) - Φ (uh t)) := by
  classical
  have key : ∀ e : ι → ℝ, (∀ i, e i ≤ ρ) → Φ (needleCtrl σ v uh e t) = Φ (uh t) +
      ∑ i, (Ioc (σ i) (σ i + e i)).indicator (fun _ => (1 : ℝ)) t • (Φ (v i) - Φ (uh t)) := by
    intro e he
    by_cases h : ∃ i, t ∈ Ioc (σ i) (σ i + e i)
    · obtain ⟨i, hi⟩ := h
      rw [needleCtrl_mem hd he hi, Finset.sum_eq_single i]
      · rw [indicator_of_mem hi, one_smul]; abel
      · intro j _ hj
        rw [indicator_of_notMem, zero_smul]
        intro hj'
        exact hj (hd j i t ⟨hj'.1, hj'.2.trans (by linarith [he j])⟩
          ⟨hi.1, hi.2.trans (by linarith [he i])⟩)
      · exact fun h => absurd (Finset.mem_univ i) h
    · push Not at h
      rw [needleCtrl_notMem h, Finset.sum_eq_zero, add_zero]
      intro i _
      rw [indicator_of_notMem (h i), zero_smul]
  rw [key ε hε, key ε' hε', add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [needleWindow, sub_smul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integration against a window: `∫₀ᵀ χ φ = ∫_{σ + ε'}^{σ + ε} φ`. -/
theorem needleWindow_integral {φ : ℝ → V} {T σ ε ε' : ℝ} (hφ : IntervalIntegrable φ volume 0 T)
    (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hT : σ + ε ≤ T) (hT' : σ + ε' ≤ T) :
    IntervalIntegrable (fun t => needleWindow σ ε ε' t • φ t) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, needleWindow σ ε ε' t • φ t = ∫ t in (σ + ε')..(σ + ε), φ t := by
  have hT0 : 0 ≤ T := by linarith
  have h1 : ∀ e, 0 ≤ e → σ + e ≤ T →
      (fun t => (Ioc σ (σ + e)).indicator (fun _ => (1 : ℝ)) t • φ t) =
        (Ioc σ (σ + e)).indicator φ := by
    intro e _ _
    funext t
    by_cases h : t ∈ Ioc σ (σ + e) <;> simp [h]
  have hsub : ∀ e, σ + e ≤ T → Ioc σ (σ + e) ⊆ Ioc 0 T := fun e he =>
    Ioc_subset_Ioc hσ he
  have h2 : ∀ e, 0 ≤ e → σ + e ≤ T → IntervalIntegrable
      (fun t => (Ioc σ (σ + e)).indicator (fun _ => (1 : ℝ)) t • φ t) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, (Ioc σ (σ + e)).indicator (fun _ => (1 : ℝ)) t • φ t =
        ∫ t in σ..(σ + e), φ t := by
    intro e he heT
    rw [h1 e he heT]
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0] at hφ ⊢
      exact hφ.indicator measurableSet_Ioc
    · rw [intervalIntegral.integral_of_le hT0, intervalIntegral.integral_of_le (by linarith),
        setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right (hsub e heT)]
  have hi : ∀ e, 0 ≤ e → σ + e ≤ T → IntervalIntegrable φ volume σ (σ + e) := fun e he heT =>
    hφ.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hT0]; exact Icc_subset_Icc hσ heT)
  simp only [needleWindow, sub_smul]
  refine ⟨(h2 ε hε hT).1.sub (h2 ε' hε' hT').1, ?_⟩
  rw [intervalIntegral.integral_sub (h2 ε hε hT).1 (h2 ε' hε' hT').1, (h2 ε hε hT).2,
    (h2 ε' hε' hT').2, intervalIntegral.integral_interval_sub_left (hi ε hε hT) (hi ε' hε' hT')]

/-- If `φ` is `ω`-close to `c` on the window then `∫ χ φ` is `ω |ε − ε'|`-close to `(ε − ε') c`. -/
theorem needleWindow_integral_near [CompleteSpace V] {φ : ℝ → V} {T σ ε ε' ρ ω : ℝ} {c : V}
    (hφ : IntervalIntegrable φ volume 0 T) (hσ : 0 ≤ σ) (hε : ε ∈ Icc 0 ρ) (hε' : ε' ∈ Icc 0 ρ)
    (hT : σ + ρ ≤ T) (hc : ∀ t ∈ Ioc σ (σ + ρ), ‖φ t - c‖ ≤ ω) :
    ‖(∫ t in (0 : ℝ)..T, needleWindow σ ε ε' t • φ t) - (ε - ε') • c‖ ≤ ω * |ε - ε'| := by
  have h1 : σ + ε ≤ T := by linarith [hε.2]
  have h2 : σ + ε' ≤ T := by linarith [hε'.2]
  rw [(needleWindow_integral hφ hσ hε.1 hε'.1 h1 h2).2]
  have hi : IntervalIntegrable φ volume (σ + ε') (σ + ε) := hφ.mono_set (by
    rw [uIcc_of_le (by linarith [hε.1] : (0 : ℝ) ≤ T)]
    exact uIcc_subset_Icc ⟨by linarith [hε'.1], h2⟩ ⟨by linarith [hε.1], h1⟩)
  have h3 : (ε - ε') • c = ∫ _ in (σ + ε')..(σ + ε), c := by
    rw [intervalIntegral.integral_const, add_sub_add_left_eq_sub]
  rw [h3, ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ + ε') (b := σ + ε)
    (f := fun t => φ t - c) (C := ω) fun t ht => hc t ?_
  · rwa [add_sub_add_left_eq_sub] at this
  · rcases le_total ε ε' with h | h
    · rw [uIoc_of_ge (by linarith)] at ht
      exact ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε'.2]⟩
    · rw [uIoc_of_le (by linarith)] at ht
      exact ⟨by linarith [ht.1, hε'.1], by linarith [ht.2, hε.2]⟩

/-- The `L¹` size of a window difference is `|ε − ε'|`. -/
theorem needleWindow_integral_abs {T σ ε ε' : ℝ} (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hT : σ + ε ≤ T) (hT' : σ + ε' ≤ T) :
    IntervalIntegrable (fun t => |needleWindow σ ε ε' t|) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, |needleWindow σ ε ε' t| = |ε - ε'| := by
  have key : ∀ e e' : ℝ, 0 ≤ e → 0 ≤ e' → σ + e ≤ T → σ + e' ≤ T → e' ≤ e →
      IntervalIntegrable (fun t => |needleWindow σ e e' t|) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, |needleWindow σ e e' t| = |e - e'| := by
    intro e e' he he' h1 h2 hle
    have habs : (fun t => |needleWindow σ e e' t|) =
        fun t => needleWindow σ e e' t • (1 : ℝ) := by
      funext t
      rw [smul_eq_mul, mul_one, abs_of_nonneg]
      refine sub_nonneg.2 (indicator_le_indicator_of_subset
        (Ioc_subset_Ioc_right (by linarith)) (fun _ => zero_le_one) t)
    have := needleWindow_integral (φ := fun _ => (1 : ℝ)) (T := T) (by simp) hσ he he' h1 h2
    rw [habs]
    refine ⟨this.1, this.2.trans ?_⟩
    rw [abs_of_nonneg (by linarith)]
    simp
  rcases le_total ε' ε with h | h
  · exact key ε ε' hε hε' hT hT' h
  · have hs : ∀ t, |needleWindow σ ε ε' t| = |needleWindow σ ε' ε t| := fun t => by
      rw [needleWindow, needleWindow, abs_sub_comm]
    simp_rw [hs]
    rw [abs_sub_comm]
    exact key ε' ε hε' hε hT' hT h

/-- `L¹` distance of a bounded function of two needle controls. -/
theorem needleCtrl_integral_norm_sub {σ : ι → ℝ} {v : ι → F} {uh : ℝ → F} {ε ε' : ι → ℝ}
    {ρ T B : ℝ} (hd : needleDisjoint σ ρ) (hε : ∀ i, ε i ∈ Icc 0 ρ) (hε' : ∀ i, ε' i ∈ Icc 0 ρ)
    (hσ : ∀ i, 0 ≤ σ i) (hσT : ∀ i, σ i + ρ ≤ T) (hT : 0 ≤ T) {Φ : ℝ → F → V}
    (hv : ∀ i, ∀ t ∈ Icc 0 T, ‖Φ t (v i)‖ ≤ B) (hu : ∀ t ∈ Icc 0 T, ‖Φ t (uh t)‖ ≤ B)
    (hI : IntervalIntegrable (fun t => Φ t (needleCtrl σ v uh ε t) -
      Φ t (needleCtrl σ v uh ε' t)) volume 0 T) :
    ∫ t in (0 : ℝ)..T, ‖Φ t (needleCtrl σ v uh ε t) - Φ t (needleCtrl σ v uh ε' t)‖ ≤
      2 * B * ∑ i, |ε i - ε' i| := by
  have hw := fun i => needleWindow_integral_abs (T := T) (hσ i) (hε i).1 (hε' i).1
    (by linarith [hσT i, (hε i).2]) (by linarith [hσT i, (hε' i).2])
  have hsum : IntervalIntegrable (fun t => ∑ i, 2 * B * |needleWindow (σ i) (ε i) (ε' i) t|)
      volume 0 T := by
    have := IntervalIntegrable.sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (hw i).1.const_mul (2 * B)
    refine this.congr fun t _ => ?_
    simp
  refine (intervalIntegral.integral_mono_on hT hI.norm hsum fun t ht => ?_).trans ?_
  · rw [needleCtrl_sub hd (fun i => (hε i).2) (fun i => (hε' i).2) (Φ t) t]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [norm_sub_le (Φ t (v i)) (Φ t (uh t)), hv i t ht, hu t ht]
  · rw [intervalIntegral.integral_finsetSum fun i _ => (hw i).1.const_mul (2 * B),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, (hw i).2]

/-- The linear map `ε ↦ ∑ εᵢ eᵢ`. -/
noncomputable def needleLinear (e : ι → V) : (ι → ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (e i)

/-- Evaluation of `needleLinear`. -/
theorem needleLinear_apply (e : ι → V) (a : ι → ℝ) : needleLinear e a = ∑ i, a i • e i := by
  simp [needleLinear, sum_apply]

/-- **The endpoint map of a family of needles.** Reference solution `(x̂, û)` with `û` piecewise
continuous, transition operator `M`; needles at distinct times `σᵢ ∈ [0, T)` with values `vᵢ`;
`rᵢ = û(σᵢ⁺)`. For every `c > 0` there is a box `[0, ρ]^ι` on which all needle controls have
states on `[0, T]` and `ε ↦ x_ε(T)` is approximated with Lipschitz constant `c` by
`ε ↦ ∑ εᵢ M(σᵢ)(G(σᵢ, x̂, vᵢ) − G(σᵢ, x̂, rᵢ))`. -/
theorem needle_endpoint {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [NormedAddCommGroup F] [ProperSpace F] {G : ℝ → Z → F → Z}
    {DG : ℝ → Z → F → Z →L[ℝ] Z} (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2)
    (hD : ∀ t z u, HasFDerivAt (fun z => G t z u) (DG t z u) z)
    (hDG : Continuous fun p : ℝ × Z × F => DG p.1 p.2.1 p.2.2) {T : ℝ} (hT : 0 ≤ T) {z0 : Z}
    {xh : ℝ → Z} {uh : ℝ → F} (hs : PiecewiseSolves G z0 T xh uh) (huh : PiecewiseCont uh 0 T)
    {M : ℝ → Z →L[ℝ] Z} (hMc : ContinuousOn M (Icc 0 T)) (hMT : M T = 1)
    (hMd : ∀ t ∈ Ioo 0 T, ContinuousAt (fun t => DG t (xh t) (uh t)) t →
      HasDerivAt M (-(M t).comp (DG t (xh t) (uh t))) t)
    {σ : ι → ℝ} (hσ : ∀ i, σ i ∈ Ico 0 T) (hinj : Function.Injective σ) (v r : ι → F)
    (hr : ∀ i, Tendsto uh (𝓝[>] σ i) (𝓝 (r i))) {c : NNReal} (hc : 0 < c) {ρ0 : ℝ}
    (hρ0 : 0 < ρ0) :
    ∃ ρ > 0, ρ ≤ ρ0 ∧ needleDisjoint σ ρ ∧ (∀ i, σ i + ρ ≤ T) ∧ ∃ sol : (ι → ℝ) → ℝ → Z,
      (∀ ε ∈ Icc (0 : ι → ℝ) (fun _ => ρ),
        PiecewiseSolves G z0 T (sol ε) (needleCtrl σ v uh ε)) ∧ sol 0 T = xh T ∧
      ApproximatesLinearOn (fun ε => sol ε T) (needleLinear fun i =>
        M (σ i) (G (σ i) (xh (σ i)) (v i) - G (σ i) (xh (σ i)) (r i)))
        (Icc (0 : ι → ℝ) (fun _ => ρ)) c := by
  classical
  obtain ⟨R0, hR0, hR⟩ := huh.bounded
  set R : ℝ := R0 + ∑ i, ‖v i‖ with hRdef
  have huR : ∀ t ∈ Icc 0 T, ‖uh t‖ ≤ R := fun t ht =>
    (hR t ht).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hvR : ∀ i, ‖v i‖ ≤ R := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  obtain ⟨B, hB, hbd, -, hunif⟩ := piecewise_tube hG hD hDG hs.1 R
  obtain ⟨C, hC, η, hη, hnear⟩ := piecewise_state_near hG hD hDG hT hs huh R
  obtain ⟨m, hm0, hm⟩ := (piecewiseCont_of_continuousOn hMc).bounded
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hc' : (0 : ℝ) < c := hc
  set ω : ℝ := c / (4 * (n + 1)) with hω
  have hω0 : 0 < ω := by positivity
  set ω2 : ℝ := c / (4 * (n + 1) * (B + 1)) with hω2
  have hω20 : 0 < ω2 := by positivity
  obtain ⟨δ1, hδ1, hstrict⟩ :=
    piecewise_strict_estimate hG hD hDG hT (z0 := z0) hs.1 huh hMc hMT hMd R hω20
  obtain ⟨δ2, hδ2, hu2⟩ := hunif (ω / (4 * (m + 1))) (by positivity)
  set δ := min 1 (min δ1 δ2) with hδ
  have hδ0 : 0 < δ := by positivity
  set e : ι → Z := fun i => M (σ i) (G (σ i) (xh (σ i)) (v i) - G (σ i) (xh (σ i)) (r i))
    with he
  -- the integrand along `x̂` near a needle
  have hlim : ∀ i, ∀ᶠ t in 𝓝[>] σ i,
      ‖M t (G t (xh t) (v i) - G t (xh t) (uh t)) - e i‖ ≤ ω / 2 := by
    intro i
    have hIcc : 𝓝[>] σ i ≤ 𝓝[Icc 0 T] σ i := nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsGT (hσ i).2) fun s hs' =>
        ⟨(hσ i).1.trans hs'.1.le, hs'.2.le⟩)
    have hσI : σ i ∈ Icc 0 T := Ico_subset_Icc_self (hσ i)
    have h1 : Tendsto M (𝓝[>] σ i) (𝓝 (M (σ i))) := (hMc _ hσI).mono_left hIcc
    have h2 : Tendsto xh (𝓝[>] σ i) (𝓝 (xh (σ i))) := (hs.1 _ hσI).mono_left hIcc
    have h3 : Tendsto (fun t : ℝ => t) (𝓝[>] σ i) (𝓝 (σ i)) := nhdsWithin_le_nhds
    have h4 : Tendsto (fun t => G t (xh t) (v i)) (𝓝[>] σ i)
        (𝓝 (G (σ i) (xh (σ i)) (v i))) :=
      (hG.tendsto (σ i, xh (σ i), v i)).comp
        (h3.prodMk_nhds (h2.prodMk_nhds tendsto_const_nhds))
    have h5 : Tendsto (fun t => G t (xh t) (uh t)) (𝓝[>] σ i)
        (𝓝 (G (σ i) (xh (σ i)) (r i))) :=
      (hG.tendsto (σ i, xh (σ i), r i)).comp (h3.prodMk_nhds (h2.prodMk_nhds (hr i)))
    have hap : Continuous fun p : (Z →L[ℝ] Z) × Z => p.1 p.2 := by fun_prop
    have h6 := (((hap.tendsto _).comp (h1.prodMk_nhds (h4.sub h5))).sub_const (e i)).norm
    rw [he, sub_self, norm_zero] at h6
    exact (h6.eventually (gt_mem_nhds (half_pos hω0))).mono fun _ => le_of_lt
  have hlim' : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioc (σ i) (σ i + ρ),
      ‖M t (G t (xh t) (v i) - G t (xh t) (uh t)) - e i‖ ≤ ω / 2 := by
    intro i
    obtain ⟨w, hw, hwsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hlim i)
    have hw' : σ i < w := hw
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hw')] with ρ hρ t ht
    exact hwsub ⟨ht.1, by linarith [ht.2, hρ.2]⟩
  have hdisj : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), needleDisjoint σ ρ := by
    have : ∀ i j, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), i ≠ j → ρ ≤ |σ i - σ j| := by
      intro i j
      by_cases h : i = j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have : 0 < |σ i - σ j| := abs_pos.2 (sub_ne_zero.2 (hinj.ne h))
        filter_upwards [Ioo_mem_nhdsGT this] with ρ hρ _ using hρ.2.le
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with ρ hρ i j t hi hj
    by_contra hij
    have := hρ i j hij
    rcases le_total (σ i) (σ j) with h | h
    · rw [abs_of_nonpos (by linarith)] at this
      linarith [hi.2, hj.1]
    · rw [abs_of_nonneg (by linarith)] at this
      linarith [hj.2, hi.1]
  have hTρ : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), σ i + ρ ≤ T := fun i => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hσ i).2)] with ρ hρ
    linarith [hρ.2]
  have hsmall : ∀ q > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * B * (n * ρ) ≤ q := by
    intro q hq
    have : Tendsto (fun ρ : ℝ => 2 * B * (n * ρ)) (𝓝[>] 0) (𝓝 (2 * B * (n * 0))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, mul_zero] at this
    exact (this.eventually (gt_mem_nhds hq)).mono fun _ => le_of_lt
  have hev0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 ρ0 := Ioo_mem_nhdsGT hρ0
  obtain ⟨ρ, hρl, hρd, hρT, hρη, hρC, hρδ, hρ0', hρpos⟩ := ((eventually_all.2 hlim').and
    (hdisj.and ((eventually_all.2 hTρ).and ((hsmall η hη).and ((hsmall (δ / C)
    (by positivity)).and ((hsmall δ hδ0).and (hev0.and
    self_mem_nhdsWithin))))))).exists
  have hρpos : 0 < ρ := hρpos
  set box := Icc (0 : ι → ℝ) (fun _ => ρ) with hbox
  have hboxm : ∀ ε ∈ box, ∀ i, ε i ∈ Icc 0 ρ := fun ε hε i => ⟨hε.1 i, hε.2 i⟩
  have hpc : ∀ ε ∈ box, PiecewiseCont (needleCtrl σ v uh ε) 0 T := fun ε hε =>
    needleCtrl_piecewiseCont hρd (fun i => (hboxm ε hε i).2) huh
  have hcR : ∀ ε ∈ box, ∀ t ∈ Icc 0 T, ‖needleCtrl σ v uh ε t‖ ≤ R := fun ε hε t ht => by
    rcases needleCtrl_cases (v := v) (uh := uh) hρd (fun i => (hboxm ε hε i).2) t with h | ⟨i, -, h⟩
    · rw [h]; exact huR t ht
    · rw [h]; exact hvR i
  have h0box : (0 : ι → ℝ) ∈ box := ⟨le_rfl, fun _ => hρpos.le⟩
  have hctrl0 : needleCtrl σ v uh 0 = uh := by
    funext t
    exact needleCtrl_notMem fun i h => by simp at h
  have hsumn : ∀ ε ∈ box, ∀ ε' ∈ box, ∑ i, |ε i - ε' i| ≤ n * ‖ε - ε'‖ := by
    intro ε _ ε' _
    refine (Finset.sum_le_card_nsmul Finset.univ _ ‖ε - ε'‖ fun i _ => ?_).trans ?_
    · simpa using norm_le_pi_norm (ε - ε') i
    · simp [hn]
  have hsum0 : ∀ ε ∈ box, ∑ i, |ε i - (0 : ι → ℝ) i| ≤ n * ρ := by
    intro ε hε
    refine (hsumn ε hε 0 h0box).trans ?_
    gcongr
    rw [sub_zero, pi_norm_le_iff_of_nonneg hρpos.le]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hboxm ε hε i).1]
    exact (hboxm ε hε i).2
  -- `L¹` distances
  have hL1 : ∀ x' : ℝ → Z, ContinuousOn x' (Icc 0 T) → (∀ t ∈ Icc 0 T, ‖x' t - xh t‖ ≤ 1) →
      ∀ ε ∈ box, ∀ ε' ∈ box, ∫ t in (0 : ℝ)..T, ‖G t (x' t) (needleCtrl σ v uh ε t) -
        G t (x' t) (needleCtrl σ v uh ε' t)‖ ≤ 2 * B * ∑ i, |ε i - ε' i| := by
    intro x' hx' hx'1 ε hε ε' hε'
    refine needleCtrl_integral_norm_sub (Φ := fun t w => G t (x' t) w) hρd (hboxm ε hε)
      (hboxm ε' hε') (fun i => (hσ i).1) hρT hT
      (fun i t ht => (hbd t ht _ _ (hx'1 t ht) (hvR i)).1)
      (fun t ht => (hbd t ht _ _ (hx'1 t ht) (huR t ht)).1) ?_
    exact (((piecewiseCont_field hG hx' (hpc ε hε)).prod (piecewiseCont_field hG hx'
      (hpc ε' hε'))).comp (continuous_fst.sub continuous_snd)).intervalIntegrable hT
  have hL1D : ∀ ε ∈ box, ∫ t in (0 : ℝ)..T, ‖DG t (xh t) (needleCtrl σ v uh ε t) -
      DG t (xh t) (uh t)‖ ≤ 2 * B * (n * ρ) := by
    intro ε hε
    have h := needleCtrl_integral_norm_sub (v := v) (uh := uh) (Φ := fun t w => DG t (xh t) w)
      hρd (hboxm ε hε) (hboxm 0 h0box) (fun i => (hσ i).1) hρT hT
      (fun i t ht => (hbd t ht _ _ (by simp) (hvR i)).2)
      (fun t ht => (hbd t ht _ _ (by simp) (huR t ht)).2)
      ((((piecewiseCont_field hDG hs.1 (hpc ε hε)).prod (piecewiseCont_field hDG hs.1
        (hpc 0 h0box))).comp (continuous_fst.sub continuous_snd)).intervalIntegrable hT)
    rw [hctrl0] at h
    refine h.trans ?_
    gcongr
    exact hsum0 ε hε
  have hex : ∀ ε ∈ box, ∃ x, PiecewiseSolves G z0 T x (needleCtrl σ v uh ε) ∧
      (∀ t ∈ Icc 0 T, ‖x t - xh t‖ ≤ δ) ∧ (ε = 0 → x T = xh T) := by
    intro ε hε
    have h := hL1 xh hs.1 (by simp) ε hε 0 h0box
    rw [hctrl0] at h
    have h' : 2 * B * ∑ i, |ε i - (0 : ι → ℝ) i| ≤ 2 * B * (n * ρ) := by
      gcongr
      exact hsum0 ε hε
    obtain ⟨x, hx, hxd⟩ := hnear _ (hpc ε hε) (hcR ε hε) (h.trans (h'.trans hρη))
    refine ⟨x, hx, fun t ht => (hxd t ht).trans ?_, fun h0 => ?_⟩
    · calc C * _ ≤ C * (δ / C) := by gcongr; exact h.trans (h'.trans hρC)
        _ = δ := by field_simp
    · subst h0
      have := hxd T ⟨hT, le_rfl⟩
      rw [hctrl0] at this
      simp only [sub_self, norm_zero, intervalIntegral.integral_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  choose! sol hsol hsold hsol0 using hex
  refine ⟨ρ, hρpos, hρ0'.2.le, hρd, hρT, sol, hsol, hsol0 0 h0box rfl, ?_⟩
  have hδ1' : δ ≤ 1 := min_le_left _ _
  have hδδ1 : δ ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδδ2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_right _ _)
  intro ε hε ε' hε'
  set x := sol ε
  set x' := sol ε'
  have hx' := hsol ε' hε'
  have hst := hstrict _ _ x x' (hpc ε hε) (hpc ε' hε') (hcR ε hε) (hcR ε' hε') (hsol ε hε) hx'
    (fun t ht => (hsold ε hε t ht).trans hδδ1) (fun t ht => (hsold ε' hε' t ht).trans hδδ1)
    ((hL1D ε hε).trans (hρδ.trans hδδ1))
  have hΘ := hL1 x' hx'.1 (fun t ht => (hsold ε' hε' t ht).trans hδ1') ε hε ε' hε'
  set φ : ι → ℝ → Z := fun i t => M t (G t (x' t) (v i) - G t (x' t) (uh t)) with hφ
  have hφpc : ∀ i, PiecewiseCont (φ i) 0 T := fun i =>
    ((piecewiseCont_of_continuousOn hMc).prod ((piecewiseCont_field hG hx'.1
      (piecewiseCont_of_continuousOn (continuousOn_const (c := v i)))).prod
      (piecewiseCont_field hG hx'.1 huh))).comp
      (h := fun p : (Z →L[ℝ] Z) × (Z × Z) => p.1 (p.2.1 - p.2.2)) (by fun_prop)
  have hφc : ∀ i, ∀ t ∈ Ioc (σ i) (σ i + ρ), ‖φ i t - e i‖ ≤ ω := by
    intro i t ht
    have htI : t ∈ Icc 0 T := ⟨(hσ i).1.trans ht.1.le, ht.2.trans (hρT i)⟩
    have hd2 := (hsold ε' hε' t htI).trans hδδ2
    have h1 := (hu2 t htI (x' t) (v i) hd2 (hvR i)).1
    have h2 := (hu2 t htI (x' t) (uh t) hd2 (huR t htI)).1
    have h3 := hρl i t ht
    have heq : φ i t - e i = M t ((G t (x' t) (v i) - G t (xh t) (v i)) -
        (G t (x' t) (uh t) - G t (xh t) (uh t))) +
        (M t (G t (xh t) (v i) - G t (xh t) (uh t)) - e i) := by
      simp only [hφ, map_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖M t ((G t (x' t) (v i) - G t (xh t) (v i)) -
        (G t (x' t) (uh t) - G t (xh t) (uh t)))‖ ≤
        (m + 1) * (ω / (4 * (m + 1)) + ω / (4 * (m + 1))) := by
      refine ((M t).le_opNorm _).trans ?_
      gcongr
      · linarith [hm t htI]
      · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have h5 : (m + 1) * (ω / (4 * (m + 1)) + ω / (4 * (m + 1))) = ω / 2 := by
      field_simp; norm_num
    linarith
  have hint : ∫ s in (0 : ℝ)..T, M s (G s (x' s) (needleCtrl σ v uh ε s) -
      G s (x' s) (needleCtrl σ v uh ε' s)) =
      ∑ i, ∫ t in (0 : ℝ)..T, needleWindow (σ i) (ε i) (ε' i) t • φ i t := by
    rw [← intervalIntegral.integral_finsetSum fun i _ => (needleWindow_integral
      ((hφpc i).intervalIntegrable hT) (hσ i).1 (hboxm ε hε i).1 (hboxm ε' hε' i).1
      (by linarith [hρT i, (hboxm ε hε i).2]) (by linarith [hρT i, (hboxm ε' hε' i).2])).1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := needleCtrl_sub (v := v) (uh := uh) hρd (fun i => (hboxm ε hε i).2)
      (fun i => (hboxm ε' hε' i).2) (fun w => M t (G t (x' t) w)) t
    simp only [hφ, map_sub] at this ⊢
    exact this
  have hsumb := hsumn ε hε ε' hε'
  have hS0 : 0 ≤ ∑ i, |ε i - ε' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlin : ‖(∫ s in (0 : ℝ)..T, M s (G s (x' s) (needleCtrl σ v uh ε s) -
      G s (x' s) (needleCtrl σ v uh ε' s))) - needleLinear e (ε - ε')‖ ≤
      ω * ∑ i, |ε i - ε' i| := by
    rw [hint, needleLinear_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact needleWindow_integral_near ((hφpc i).intervalIntegrable hT) (hσ i).1 (hboxm ε hε i)
      (hboxm ε' hε' i) (hρT i) (hφc i)
  have heq : x T - x' T - needleLinear e (ε - ε') =
      (x T - x' T - ∫ s in (0 : ℝ)..T, M s (G s (x' s) (needleCtrl σ v uh ε s) -
        G s (x' s) (needleCtrl σ v uh ε' s))) +
      ((∫ s in (0 : ℝ)..T, M s (G s (x' s) (needleCtrl σ v uh ε s) -
        G s (x' s) (needleCtrl σ v uh ε' s))) - needleLinear e (ε - ε')) := by
    abel
  change ‖x T - x' T - needleLinear e (ε - ε')‖ ≤ _
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ ω2 * (2 * B * ∑ i, |ε i - ε' i|) + ω * ∑ i, |ε i - ε' i| :=
        add_le_add (hst.trans (mul_le_mul_of_nonneg_left hΘ hω20.le)) hlin
    _ = (ω2 * (2 * B) + ω) * ∑ i, |ε i - ε' i| := by ring
    _ ≤ (ω2 * (2 * (B + 1)) + ω) * ((n + 1) * ‖ε - ε'‖) := by
        gcongr
        · linarith
        · exact hsumb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = 3 / 4 * c * ‖ε - ε'‖ := by rw [hω2, hω]; field_simp; norm_num; ring
    _ ≤ c * ‖ε - ε'‖ := by
        have := mul_nonneg hc'.le (norm_nonneg (ε - ε'))
        linarith

end NeedleEndpoint

end Acemoglu.OptimalControl
