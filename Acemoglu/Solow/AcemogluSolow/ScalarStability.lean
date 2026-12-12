/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDifferentialEquations

/-!
# Scalar stability results for differential equations (Acemoglu §2.5, Theorem 2.6, Corollary 2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §2.5, MS p. 60.

* Theorem 2.6: `theorem_2_6` (book form, `g : ℝ → ℝ` continuous) and `theorem_2_6_on` (on any
  interval `S`, e.g. `(0, ∞)` or `[0, ∞)`, as needed for Proposition 2.9). Every solution converges,
  also when solutions are not unique; the proof uses the nonincreasing squared distance
  `(x(t) - x*)²` and compactness.
* Corollary 2.2 (and Exercise 2.8): `corollary_2_2_linear` (`ẋ = a x`, `a < 0`; printed as a
  "difference" equation), `corollary_2_2_nonlinear` (`g'(x*) < 0`, from Appendix B's
  `section_B_4_local_stability`), `exercise_2_8`.
* Helpers: `scalarStab_antitoneOn`, `scalarStab_monotoneOn`, `scalarStab_sq_hasDerivAt`.
-/

namespace Acemoglu.Solow

open Filter Topology Set

section ScalarStability

/-- On `[a, ∞)`, a function with derivative `≤ 0` on `(a, ∞)` (and continuous) is antitone. -/
theorem scalarStab_antitoneOn {V V' : ℝ → ℝ} {a : ℝ}
    (hV : ∀ t, a ≤ t → HasDerivAt V (V' t) t) (hV' : ∀ t, a < t → V' t ≤ 0) :
    AntitoneOn V (Ici a) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := V') (convex_Ici a)
    (HasDerivAt.continuousOn fun t ht => hV t ht) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hV t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact hV' t ht

/-- On `[a, ∞)`, a function with derivative `≥ 0` on `(a, ∞)` (and continuous) is monotone. -/
theorem scalarStab_monotoneOn {V V' : ℝ → ℝ} {a : ℝ}
    (hV : ∀ t, a ≤ t → HasDerivAt V (V' t) t) (hV' : ∀ t, a < t → 0 ≤ V' t) :
    MonotoneOn V (Ici a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := V') (convex_Ici a)
    (HasDerivAt.continuousOn fun t ht => hV t ht) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hV t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact hV' t ht

/-- The squared distance to `x*` along a solution of `ẋ = g(x)`. -/
theorem scalarStab_sq_hasDerivAt {g x : ℝ → ℝ} {xs t : ℝ} (hd : HasDerivAt x (g (x t)) t) :
    HasDerivAt (fun u => (x u - xs) ^ 2) (2 * ((x t - xs) * g (x t))) t := by
  have := (hd.sub_const xs).pow 2
  refine this.congr_deriv ?_
  push_cast
  ring

/-- **Theorem 2.6 on an interval.** Let `S` be an interval containing `x*`, `g` continuous on `S`,
positive on `S` below `x*` and negative on `S` above it. Then every solution of `ẋ = g(x)` on
`[0, ∞)` with values in `S` converges to `x*`. Works for merely continuous `g` (solutions need not
be unique): the squared distance `(x(t) - x*)²` is nonincreasing, and on the compact range of the
solution away from `x*` it decreases at a uniform rate. -/
theorem theorem_2_6_on {g : ℝ → ℝ} {xs : ℝ} {S : Set ℝ} (hS : S.OrdConnected) (hxsS : xs ∈ S)
    (hg : ContinuousOn g S) (hpos : ∀ y ∈ S, y < xs → 0 < g y)
    (hneg : ∀ y ∈ S, xs < y → g y < 0) {x : ℝ → ℝ} (hxS : ∀ t, 0 ≤ t → x t ∈ S)
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) : Tendsto x atTop (𝓝 xs) := by
  have hstrict : ∀ y ∈ S, y ≠ xs → (y - xs) * g y < 0 := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_neg_of_neg_of_pos (by linarith) (hpos y hy h)
    · exact mul_neg_of_pos_of_neg (by linarith) (hneg y hy h)
  have hsign : ∀ y ∈ S, (y - xs) * g y ≤ 0 := by
    intro y hy
    by_cases h : y = xs
    · simp [h]
    · exact (hstrict y hy h).le
  set V := fun t => (x t - xs) ^ 2 with hVdef
  have hVd : ∀ t, 0 ≤ t → HasDerivAt V (2 * ((x t - xs) * g (x t))) t :=
    fun t ht => scalarStab_sq_hasDerivAt (hd t ht)
  have hVanti : AntitoneOn V (Ici 0) :=
    scalarStab_antitoneOn hVd fun t ht => by
      have := hsign (x t) (hxS t ht.le)
      linarith
  have hxc : ContinuousOn x (Ici 0) := HasDerivAt.continuousOn fun t ht => hd t ht
  set a := x 0 with ha
  -- the solution never crosses `x*`
  have hside : ∀ t, 0 ≤ t → 0 ≤ (x t - xs) * (a - xs) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hmem : xs ∈ uIcc (x 0) (x t) := by
      have hane : a - xs ≠ 0 := by
        intro h
        rw [h, mul_zero] at hlt
        exact lt_irrefl 0 hlt
      rcases lt_or_gt_of_ne hane with h | h
      · have : 0 < x t - xs := by nlinarith
        exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · have : x t - xs < 0 := by nlinarith
        exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    have hcont : ContinuousOn x (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact hxc.mono Icc_subset_Ici_self
    obtain ⟨s, hs, hxs⟩ := intermediate_value_uIcc hcont hmem
    rw [uIcc_of_le ht] at hs
    have hVt : V t ≤ V s := hVanti hs.1 ht hs.2
    have hVs : V s = 0 := by simp [V, hxs]
    have : x t - xs = 0 := by
      have h0 : V t ≤ 0 := hVs ▸ hVt
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h0 (sq_nonneg _))
    rw [this, zero_mul] at hlt
    exact lt_irrefl 0 hlt
  have hrange : ∀ t, 0 ≤ t → x t ∈ Icc (min a xs) (max a xs) := by
    intro t ht
    have h1 := hside t ht
    have h2 : V t ≤ V 0 := hVanti self_mem_Ici ht ht
    have h2' : (x t - xs) ^ 2 ≤ (a - xs) ^ 2 := h2
    rcases le_total a xs with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · by_contra hlt
        push Not at hlt
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < 2 * xs - x t - a)]
      · by_contra hlt
        push Not at hlt
        have hax : a = xs := le_antisymm h (by nlinarith)
        rw [hax, sub_self] at h2'
        nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · by_contra hlt
        push Not at hlt
        have hax : a = xs := le_antisymm (by nlinarith) h
        rw [hax, sub_self] at h2'
        nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
      · by_contra hlt
        push Not at hlt
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < x t + a - 2 * xs)]
  have hKS : Icc (min a xs) (max a xs) ⊆ S := by
    have haS : a ∈ S := hxS 0 le_rfl
    rcases le_total a xs with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact hS.out haS hxsS
    · rw [min_eq_right h, max_eq_left h]
      exact hS.out hxsS haS
  -- for each `ε > 0`, the squared distance eventually drops below `ε`
  have hevent : ∀ ε > 0, ∃ t₀, 0 ≤ t₀ ∧ V t₀ < ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    set Kε := Icc (min a xs) (max a xs) ∩ {y | ε ≤ (y - xs) ^ 2} with hKε
    have hKc : IsCompact Kε :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    have hmemK : ∀ t, 0 ≤ t → x t ∈ Kε := fun t ht => ⟨hrange t ht, hno t ht⟩
    have hhc : ContinuousOn (fun y => (y - xs) * g y) Kε :=
      (continuousOn_id.sub continuousOn_const).mul
        (hg.mono (inter_subset_left.trans hKS))
    obtain ⟨y0, hy0, hmax⟩ := hKc.exists_isMaxOn ⟨x 0, hmemK 0 le_rfl⟩ hhc
    have hy0ne : y0 ≠ xs := by
      intro h
      have := hy0.2
      simp only [mem_ofPred_eq, h, sub_self] at this
      norm_num at this
      linarith
    set c := -((y0 - xs) * g y0) with hc
    have hcpos : 0 < c := by
      have := hstrict y0 (hKS hy0.1) hy0ne
      linarith
    have hW : AntitoneOn (fun t => V t + 2 * c * t) (Ici 0) := by
      refine scalarStab_antitoneOn (V' := fun t => 2 * ((x t - xs) * g (x t)) + 2 * c)
        (fun t ht => (hVd t ht).add ((hasDerivAt_id t).const_mul (2 * c) |>.congr_deriv
          (by simp))) fun t ht => ?_
      have := hmax (hmemK t ht.le)
      simp only [mem_ofPred_eq] at this
      linarith
    set T := V 0 / (2 * c) + 1 with hT
    have hTpos : 0 ≤ T := by
      have : 0 ≤ V 0 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have h1 := hW self_mem_Ici hTpos hTpos
    have h2 : 2 * c * T = V 0 + 2 * c := by
      rw [hT]
      field_simp
    simp only at h1
    have h3 := hno T hTpos
    nlinarith
  have hV0 : Tendsto V atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₀, ht₀, hV⟩ := hevent ε hε
    refine ⟨t₀, fun t ht => ?_⟩
    have := hVanti ht₀ (ht₀.trans ht) ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    linarith
  have hn : Tendsto (fun t => |x t - xs|) atTop (𝓝 0) := by
    have := hV0.sqrt
    simpa [V, Real.sqrt_sq_eq_abs] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hn

/-- Acemoglu, Theorem 2.6, MS p. 60: let `g : ℝ → ℝ` be continuous with a unique zero `x*`,
`g(x) < 0` for `x > x*` and `g(x) > 0` for `x < x*`. Then every solution of `ẋ = g(x)` (on
`[0, ∞)`, from any `x(0)`) converges to `x*`. The uniqueness of the zero is implied by the sign
conditions and is not used. Non-unique solutions (non-Lipschitz `g`) are covered. -/
theorem theorem_2_6 {g : ℝ → ℝ} (hg : Continuous g) {xs : ℝ} (_hzero : g xs = 0)
    (_huniq : ∀ y, g y = 0 → y = xs) (hneg : ∀ y, xs < y → g y < 0)
    (hpos : ∀ y, y < xs → 0 < g y) {x : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) :
    Tendsto x atTop (𝓝 xs) :=
  theorem_2_6_on (S := univ) ordConnected_univ (mem_univ xs) hg.continuousOn
    (fun y _ h => hpos y h) (fun y _ h => hneg y h) (fun _ _ => mem_univ _) hd

/-- Acemoglu, Corollary 2.2, MS p. 60, first part: for `a < 0`, every solution of `ẋ = a x`
converges to `0` (the printed statement calls this a "difference" equation; it is the differential
equation `ẋ = a x`). -/
theorem corollary_2_2_linear {a : ℝ} (ha : a < 0) {x : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (a * x t) t) : Tendsto x atTop (𝓝 0) :=
  theorem_2_6 (g := fun y => a * y) (continuous_const.mul continuous_id) (by simp)
    (fun y hy => by simpa [ha.ne] using hy) (fun y hy => mul_neg_of_neg_of_pos ha hy)
    (fun y hy => mul_pos_of_neg_of_neg ha hy) hd

/-- Acemoglu, Corollary 2.2, MS p. 60, second part: if `g(x*) = 0` and `g` is differentiable at
`x*` with `g'(x*) < 0`, then `x*` is locally asymptotically stable; moreover
`|x(t) - x*|² ≤ |x(0) - x*|² e^{g'(x*) t / 2}`. From Appendix B (`section_B_4_local_stability`);
continuity of `g` is not needed. -/
theorem corollary_2_2_nonlinear {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs)
    (hxs : g xs = 0) (hneg : g' < 0) :
    ∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) → |x 0 - xs| < δ →
      (∀ t, 0 ≤ t → |x t - xs| ^ 2 ≤ |x 0 - xs| ^ 2 * Real.exp (-(-g' / 2) * t)) ∧
        Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, h⟩ := Acemoglu.DifferentialEquations.section_B_4_local_stability g
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') xs hg.hasFDerivAt hxs
    (μ := -g') (by linarith) (fun v => by
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul, Real.norm_eq_abs, sq_abs, inner, star_trivial, RCLike.re_to_real]
      nlinarith [sq_nonneg v])
  refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
  simpa [Real.norm_eq_abs] using h x hx (by simpa [Real.norm_eq_abs] using hx0)

/-- Acemoglu, Exercise 2.8, MS p. 81: proof of Corollary 2.2 (both parts). -/
theorem exercise_2_8 {a : ℝ} (ha : a < 0) {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs)
    (hxs : g xs = 0) (hneg : g' < 0) :
    (∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (a * x t) t) → Tendsto x atTop (𝓝 0)) ∧
      ∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) → |x 0 - xs| < δ →
        Tendsto x atTop (𝓝 xs) := by
  refine ⟨fun x hd => corollary_2_2_linear ha hd, ?_⟩
  obtain ⟨δ, hδ, h⟩ := corollary_2_2_nonlinear hg hxs hneg
  exact ⟨δ, hδ, fun x hx hx0 => (h x hx hx0).2⟩

end ScalarStability

end Acemoglu.Solow
