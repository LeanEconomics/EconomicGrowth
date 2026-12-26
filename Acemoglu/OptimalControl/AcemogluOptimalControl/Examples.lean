/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.Vector

/-! # Worked instances, Example 7.1 and Exercises 7.1, 7.2, 7.6, 7.9 (Acemoglu, §§7.1–7.2)

Acemoglu, *Introduction to Modern Economic Growth*, §§7.1–7.2 (MS pp. 265–271) and
Exercises 7.1, 7.2, 7.6, 7.9 (MS pp. 301–302).

* Non-vacuity: `theorem_7_4_instance` (Mangasarian on `max ∫ (x − y²/2)`, `ẋ = y`) and
  `theorem_7_1_instance` (its hypotheses meet Theorem 7.1), with `examples_C1_quad`,
  `examples_C1_y`, `examples_quad_deriv`, `examples_quad_concave`.
* Exercise 7.9: corrected `exercise_7_9` (`λ > 0` on `[0, t₁)`), `exercise_7_9_free` (for the
  optimum of Theorem 7.1); as printed false, `exercise_7_9_printed_false_free`,
  `exercise_7_9_printed_false_fixed`.
* Exercise 7.1: `exercise_7_1_printed`, `exercise_7_1_printed_false`, corrected `exercise_7_1`.
* Exercise 7.2: corrected `exercise_7_2` (under Arrow's hypotheses); as printed false,
  `exercise_7_2_printed_false` (maximized Hamiltonian with a kink at `x̂`).
* Example 7.1: `example_7_1_C1`, `example_7_1_C1_budget`, `example_7_1_costate`,
  `example_7_1_euler` (corrected Euler rule), `example_7_1_profile`, `example_7_1_continued`,
  `example_7_1_optimal` (sufficiency).
* Exercise 7.6: `exercise_7_6_integral_exp`, `exercise_7_6_budget`, `exercise_7_6_log_rule`,
  `exercise_7_6` (closed form for `c(0)`), `exercise_7_6_const_wage`, `exercise_7_6_assets`,
  `exercise_7_6_wage_profile`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section Examples

/-- `f(t, x, y) = x − y²/2` is `C¹`. -/
theorem examples_C1_quad : variational_C1 (fun _ x y => x - y ^ 2 / 2) (fun _ _ _ => 1)
    (fun _ _ y => -y) := by
  refine ⟨fun _ x y => ?_, fun _ x y => ?_, by fun_prop, by fun_prop, by fun_prop⟩
  · simpa using (hasDerivAt_id x).sub_const (y ^ 2 / 2)
  · have := ((hasDerivAt_pow 2 y).div_const 2).const_sub x
    convert this using 1
    simp

/-- `g(t, x, y) = y` is `C¹`. -/
theorem examples_C1_y : variational_C1 (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 1) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
    by fun_prop⟩

/-- `t ↦ t − t²/2` has derivative `1 − t`. -/
theorem examples_quad_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
  have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - 2 * t / 2) t := by
    have := (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    simpa using this
  convert h using 1
  ring

/-- The Hamiltonian `x − y²/2 + λ y` of the quadratic examples is jointly concave. -/
theorem examples_quad_concave (t lam : ℝ) :
    ConcaveOn ℝ (univ ×ˢ univ) (fun p : ℝ × ℝ =>
      finiteHorizon_H (fun _ x y => x - y ^ 2 / 2) (fun _ _ y => y) t p.1 p.2 lam) := by
  refine ⟨convex_univ.prod convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  simp only [finiteHorizon_H, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2))]

/-- Non-vacuity of Theorem 7.1 (and Theorem 7.4): for `max ∫_0^1 (x − y²/2) dt`, `ẋ = y`,
`x(0) = 0` (free terminal state, `Y = ℝ`), the pair `x̂ = t − t²/2`, `ŷ = 1 − t` is optimal
(Mangasarian, `λ = 1 − t`). -/
theorem theorem_7_4_instance {x y : ℝ → ℝ}
    (hxy : finiteHorizon_Admissible (fun _ _ y => y) (fun _ => univ) 0 1 x y)
    (hfi : IntervalIntegrable (fun t => x t - y t ^ 2 / 2) volume 0 1) :
    finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 x y ≤
      finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 (fun t => t - t ^ 2 / 2) (fun t => 1 - t) :=
  theorem_7_4 examples_C1_quad examples_C1_y zero_le_one (lam := fun t => 1 - t)
    (lam' := fun _ => -1)
    ⟨by simp, fun t _ => (examples_quad_deriv t).hasDerivWithinAt, fun _ _ => mem_univ _⟩
    (by fun_prop) (fun t _ => by
      simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt)
    (fun _ _ => by ring) (fun _ _ => by ring) (by ring) (fun t _ => examples_quad_concave t _)
    hxy hfi

/-- **Theorem 7.1, instance**: the hypotheses of `theorem_7_1` are met by the optimum of
`theorem_7_4_instance`, and its costate is `λ = 1 − t`. -/
theorem theorem_7_1_instance :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -(1 - t) + lam t * 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(1 + lam t * 0)) ∧ lam 1 = 0 := by
  have had : finiteHorizon_Admissible (fun _ _ y => y) (fun _ => univ) 0 1
      (fun t => t - t ^ 2 / 2) (fun t => 1 - t) :=
    ⟨by simp, fun t _ => (examples_quad_deriv t).hasDerivWithinAt, fun _ _ => mem_univ _⟩
  exact theorem_7_1 examples_C1_quad examples_C1_y one_pos had (by fun_prop)
    ⟨1, one_pos, fun _ _ => subset_univ _⟩ fun x y hxy hy =>
      theorem_7_4_instance hxy (finiteHorizon_integrable (f := fun _ x y => x - y ^ 2 / 2)
        (by fun_prop) zero_le_one hxy hy)

/-- Acemoglu, **Exercise 7.9**, MS p. 302, corrected: if `λ̇ = −(b + λ a)` on `[0, t₁]` with `a`
continuous (`a = g_x`, `b = f_x` along the path), `b > 0` and `λ(t₁) = 0`, then `λ > 0` on
`[0, t₁)` (not at `t₁`). Proof: `λ e^{∫a}` is strictly decreasing and vanishes at `t₁`. -/
theorem exercise_7_9 {t1 : ℝ} (ht1 : 0 < t1) {a b lam lam' : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t1)) (hb : ∀ t ∈ Icc 0 t1, 0 < b t)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (heq : ∀ t ∈ Icc 0 t1, lam' t = -(b t + lam t * a t)) (hT : lam t1 = 0) :
    ∀ t ∈ Ico 0 t1, 0 < lam t := by
  set p : ℝ → ℝ := fun t => (projIcc 0 t1 ht1.le t : ℝ)
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpeq : ∀ t ∈ Icc 0 t1, p t = t := fun t ht => by simp [p, projIcc_of_mem ht1.le ht]
  set ae : ℝ → ℝ := fun t => a (p t)
  have hae : Continuous ae := ha.comp_continuous hpc fun t => (projIcc 0 t1 ht1.le t).2
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ae s
  have hA : ∀ t, HasDerivAt A (ae t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hae.intervalIntegrable _ _)
      (hae.stronglyMeasurableAtFilter volume _) hae.continuousAt
  set μ : ℝ → ℝ := fun t => lam t * Real.exp (A t)
  have hμc : ContinuousOn μ (Icc 0 t1) := fun t ht =>
    ((hlam t ht).continuousWithinAt).mul (hA t).exp.continuousAt.continuousWithinAt
  have hμd : ∀ t ∈ Ioo 0 t1, HasDerivAt μ (-(b t * Real.exp (A t))) t := by
    intro t ht
    have hl := (hlam t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert hl.mul (hA t).exp using 1
    rw [heq t (Ioo_subset_Icc_self ht)]
    simp only [ae, hpeq t (Ioo_subset_Icc_self ht)]
    ring
  have hanti : StrictAntiOn μ (Icc 0 t1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t1) hμc fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hμd t ht).deriv]
    have := hb t (Ioo_subset_Icc_self ht)
    have := Real.exp_pos (A t)
    nlinarith
  intro t ht
  have hlt := hanti ⟨ht.1, ht.2.le⟩ ⟨ht1.le, le_rfl⟩ ht.2
  simp only [μ, hT, zero_mul] at hlt
  exact pos_of_mul_pos_left hlt (Real.exp_pos _).le

/-- **Exercise 7.9 for the optimum of Theorem 7.1**: if `f_x > 0` along an optimal interior
continuous solution of the free-endpoint problem, its costate is positive on `[0, t₁)`. -/
theorem exercise_7_9_free {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh)
    (hfx : ∀ t ∈ Icc 0 t1, 0 < fx t (xh t) (yh t)) :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧ ∀ t ∈ Ico 0 t1, 0 < lam t := by
  obtain ⟨lam, lam', hc, hd, h79, h710, hT⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  have hxc : ContinuousOn xh (Icc 0 t1) := fun t ht => (had.2.1 t ht).continuousWithinAt
  exact ⟨lam, lam', hc, hd, h79, h710, hT, exercise_7_9 ht1
    (variational_continuousOn_comp hg.2.2.2.1 hxc hyc) hfx (fun t _ => (hd t).hasDerivWithinAt)
    h710 hT⟩

/-- **Exercise 7.9 as printed is false for the free-endpoint problem (7.1)**: the claim
`λ(t) > 0` on all of `[0, t₁]` contradicts `λ(t₁) = 0`. In the instance of
`theorem_7_4_instance` (`f_x = 1 > 0`), (7.9) forces `λ = ŷ = 1 − t`, which vanishes at
`t = 1`. -/
theorem exercise_7_9_printed_false_free (lam : ℝ → ℝ)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, -(1 - t) + lam t * 1 = 0) : ¬ ∀ t ∈ Icc (0 : ℝ) 1, 0 < lam t := by
  intro h
  have h1 := h79 1 ⟨zero_le_one, le_rfl⟩
  have h2 := h 1 ⟨zero_le_one, le_rfl⟩
  linarith

/-- **Exercise 7.9 as printed is false for the fixed-endpoint problem (7.11)**: for
`max ∫_0^1 (x − y²/2)`, `ẋ = y`, `x(0) = 0`, `x(1) = −2` (`f_x = 1 > 0`), the pair
`x̂ = −3t/2 − t²/2`, `ŷ = −3/2 − t` is optimal, and every costate satisfying (7.9) is
`λ = ŷ < 0`. -/
theorem exercise_7_9_printed_false_fixed :
    (∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) 0 (-2) 1 x y →
      IntervalIntegrable (fun t => x t - y t ^ 2 / 2) volume 0 1 →
      finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 x y ≤
        finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 (fun t => -(3 / 2) * t - t ^ 2 / 2)
          (fun t => -(3 / 2) - t)) ∧
    ∀ lam : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, -(-(3 / 2) - t) + lam t * 1 = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, lam t < 0 := by
  have hxh : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(3 / 2) * s - s ^ 2 / 2) (-(3 / 2) - t) t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul (-(3 / 2) : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const 2)
    convert this using 1
    simp
  refine ⟨fun x y hxy hfi => ?_, fun lam h79 t ht => ?_⟩
  · refine theorem_7_4_fixed examples_C1_quad examples_C1_y zero_le_one
      (lam := fun t => -(3 / 2) - t) (lam' := fun _ => -1)
      ⟨⟨by simp, fun t _ => (hxh t).hasDerivWithinAt, fun _ _ => mem_univ _⟩, by norm_num⟩
      (by fun_prop) (fun t _ => ?_) (fun _ _ => by ring) (fun _ _ => by ring)
      (fun t _ => examples_quad_concave t _) hxy hfi
    simpa using ((hasDerivAt_id t).const_sub (-(3 / 2) : ℝ)).hasDerivWithinAt
  · have := h79 t ht
    linarith [ht.1]

/-- Exercise 7.1 as printed (MS p. 301): if some `C¹` function `λ` violates the costate equation
(7.10) on an interval `(t', t'')`, the pair `(x̂, ŷ)` is not optimal. -/
def exercise_7_1_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh lam lam' : ℝ → ℝ)
    (t' t'' : ℝ), variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    finiteHorizon_Admissible g Y x0 t1 xh yh → 0 ≤ t' → t' < t'' → t'' ≤ t1 →
    (∀ t, HasDerivAt lam (lam' t) t) →
    (∀ t ∈ Ioo t' t'', lam' t ≠ -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) →
    ¬ ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh

/-- **Exercise 7.1 as printed is false**: `λ` is arbitrary. With `f = g = 0` every pair is
optimal, yet `λ(t) = t` violates (7.10) (`λ̇ = 1 ≠ 0`) everywhere. -/
theorem exercise_7_1_printed_false : ¬ exercise_7_1_printed := by
  intro h
  refine h (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ => univ) 0 1 (fun _ => 0) (fun _ => 0) (fun t => t) (fun _ => 1) 0 1
    finiteHorizon_C1_zero finiteHorizon_C1_zero one_pos
    (finiteHorizon_admissible_zero fun _ _ => mem_univ _) le_rfl one_pos le_rfl
    (fun t => hasDerivAt_id t) (fun _ _ => by norm_num) fun x y _ _ => ?_
  simp [finiteHorizon_W]

/-- Acemoglu, **Exercise 7.1**, corrected: let `(x̂, ŷ)` be as in Theorem 7.1 with `g_y ≠ 0`
along it, and let `λ` be a `C¹` function satisfying (7.9). If `λ` violates (7.10) at some point
of an open interval `(t', t'') ⊆ [0, t₁]`, then `(x̂, ŷ)` is not optimal ((7.9) determines
`λ = −f_y/g_y`, and Theorem 7.1 provides a solution of (7.9) that satisfies (7.10)). -/
theorem exercise_7_1 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hgy : ∀ t ∈ Icc 0 t1, gy t (xh t) (yh t) ≠ 0) {lam lam' : ℝ → ℝ}
    (h79 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    {t' t'' : ℝ} (ht' : 0 ≤ t') (ht'' : t'' ≤ t1)
    (hd : ∀ t ∈ Ioo t' t'', HasDerivAt lam (lam' t) t)
    (hne : ∃ t ∈ Ioo t' t'', lam' t ≠ -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) :
    ¬ ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  intro hopt
  obtain ⟨μ, μ', -, hμd, hμ9, hμ10, -⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  have hsub : Ioo t' t'' ⊆ Icc 0 t1 := fun t ht => ⟨ht'.trans ht.1.le, ht.2.le.trans ht''⟩
  have heq : ∀ t ∈ Icc 0 t1, lam t = μ t := fun t ht => by
    have h1 := h79 t ht
    have h2 := hμ9 t ht
    have : (lam t - μ t) * gy t (xh t) (yh t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (hgy t ht)
  obtain ⟨t, ht, hlt⟩ := hne
  have hev : lam =ᶠ[𝓝 t] μ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => heq s (hsub hs)
  have hder : lam' t = μ' t := (hd t ht).unique ((hμd t).congr_of_eventuallyEq hev)
  apply hlt
  rw [hder, hμ10 t (hsub ht), heq t (hsub ht)]

/-- Acemoglu, **Exercise 7.2**, MS p. 301, corrected (needs the hypotheses of Arrow's theorem
`theorem_7_5`: `M` concave and attained by `ŷ` at `x̂`): the maximized Hamiltonian is
differentiable in `x` at `x̂(t)` with `M_x = H_x(t, x̂, ŷ, λ)`, hence (7.14) reads
`λ̇ = −M_x(t, x̂, λ)`. -/
theorem exercise_7_2 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {t1 : ℝ} {xh yh lam lam' : ℝ → ℝ}
    {M : ℝ → ℝ → ℝ} (hyY : ∀ t ∈ Icc 0 t1, yh t ∈ Y t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t)) :
    ∀ t ∈ Icc 0 t1, HasDerivAt (M t) (fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)) (xh t) ∧
      lam' t = -deriv (M t) (xh t) := by
  intro t ht
  have hd : HasFDerivAt (M t)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) (xh t) := by
    refine finiteHorizon_envelope_hasFDerivAt (hMconc t ht) (h := fun u =>
      f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (fun u => ?_) ?_
      (finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    · have := (hM t ht u).1 (mem_image_of_mem _ (hyY t ht))
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this
    · rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using hmax t ht
  have hD := hd.hasDerivAt
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul] at hD
  exact ⟨hD, by rw [hD.deriv, h714 t ht]⟩

/-- Example 7.1 data are `C¹`: `f(t, a, c) = e^{−ρt} u(c)` for `C¹` utility `u`. -/
theorem example_7_1_C1 {u u' : ℝ → ℝ} (hu : ∀ c, HasDerivAt u (u' c) c) (hu' : Continuous u')
    (ρ : ℝ) : variational_C1 (fun t _ c => Real.exp (-ρ * t) * u c) (fun _ _ _ => 0)
      (fun t _ c => Real.exp (-ρ * t) * u' c) := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun c => (hu c).continuousAt
  exact ⟨fun _ _ _ => hasDerivAt_const _ _, fun t _ c => (hu c).const_mul _,
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).comp continuous_fst |>.mul
      (huc.comp (continuous_snd.comp continuous_snd)), continuous_const,
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).comp continuous_fst |>.mul
      (hu'.comp (continuous_snd.comp continuous_snd))⟩

/-- Example 7.1's budget `ȧ = r(a + w − c)` is `C¹`. -/
theorem example_7_1_C1_budget (r w : ℝ) : variational_C1 (fun _ a c => r * (a + w - c))
    (fun _ _ _ => r) (fun _ _ _ => -r) := by
  refine ⟨fun _ a c => ?_, fun _ a c => ?_, by fun_prop, by fun_prop, by fun_prop⟩
  · simpa using (((hasDerivAt_id a).add_const w).sub_const c).const_mul r
  · simpa using ((hasDerivAt_id c).const_sub (a + w)).const_mul r

/-- Acemoglu, Example 7.1, MS p. 266: the costate equation `λ̇ = −rλ` (printed `λ̇ = −r`)
integrates to `λ(t) = λ(0) e^{−rt}` on `[0, 1]`. -/
theorem example_7_1_costate {r : ℝ} {lam lam' : ℝ → ℝ}
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t)
    (h710 : ∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) :
    ∀ t ∈ Icc (0 : ℝ) 1, lam t = lam 0 * Real.exp (-r * t) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => lam s * Real.exp (r * s)) 0 (Icc 0 1) t := by
    intro t ht
    have he : HasDerivWithinAt (fun s => Real.exp (r * s)) (Real.exp (r * t) * r) (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul r).exp.hasDerivWithinAt
    convert (hlam t ht).mul he using 1
    rw [h710 t ht]
    ring
  have hc := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
  intro t ht
  have := hc t ht
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  have hE : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc lam t = lam t * Real.exp (r * t) * Real.exp (-r * t) := by rw [mul_assoc, hE, mul_one]
    _ = lam 0 * Real.exp (-r * t) := by rw [this]

/-- Acemoglu, Example 7.1, MS p. 266, corrected: (7.9) `e^{−ρt} u'(ĉ) = rλ` and
`λ = λ(0)e^{−rt}` give the consumption Euler rule `u'(ĉ(t)) = rλ(0) e^{(ρ−r)t}` (printed as
`u'(ĉ) = βrλ` with `β = exp(−ρt)`, which should be `exp(+ρt)`, and with `R` for `r`). -/
theorem example_7_1_euler {ρ r : ℝ} {u' ch lam lam' : ℝ → ℝ}
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0)
    (h710 : ∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u' (ch t) = r * lam 0 * Real.exp ((ρ - r) * t) := by
  intro t ht
  have h1 := h79 t ht
  rw [example_7_1_costate hlam h710 t ht] at h1
  have hE : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hE2 : Real.exp ((ρ - r) * t) = Real.exp (ρ * t) * Real.exp (-r * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hE2]
  have : u' (ch t) = Real.exp (ρ * t) * (Real.exp (-ρ * t) * u' (ch t)) := by
    rw [← mul_assoc, hE, one_mul]
  rw [this]
  have h2 : Real.exp (-ρ * t) * u' (ch t) = r * (lam 0 * Real.exp (-r * t)) := by linarith
  rw [h2]
  ring

/-- Acemoglu, Example 7.1, MS pp. 266–267: the shape of the consumption profile. With `u'`
positive and strictly decreasing (strictly concave `u`): consumption is constant
if `ρ = r`, strictly decreasing if `ρ > r` and strictly increasing if `ρ < r`. -/
theorem example_7_1_profile {ρ r : ℝ} {u' ch lam lam' : ℝ → ℝ}
    (hpos : ∀ c, 0 < u' c) (hanti : StrictAnti u')
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0)
    (h710 : ∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) :
    (ρ = r → ∀ t ∈ Icc (0 : ℝ) 1, ch t = ch 0) ∧ (r < ρ → StrictAntiOn ch (Icc 0 1)) ∧
      (ρ < r → StrictMonoOn ch (Icc 0 1)) := by
  have he := example_7_1_euler hlam h79 h710
  have hk : 0 < r * lam 0 := by
    have := he 0 ⟨le_rfl, zero_le_one⟩
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    rw [← this]; exact hpos _
  refine ⟨fun hρ t ht => ?_, fun hρ s hs t ht hst => ?_, fun hρ s hs t ht hst => ?_⟩
  · have h1 := he t ht
    have h0 := he 0 ⟨le_rfl, zero_le_one⟩
    rw [hρ, sub_self, zero_mul, Real.exp_zero] at h1 h0
    exact hanti.injective (h1.trans h0.symm)
  · have hlt : u' (ch s) < u' (ch t) := by
      rw [he s hs, he t ht]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hk
    exact hanti.lt_iff_gt.1 hlt
  · have hlt : u' (ch t) < u' (ch s) := by
      rw [he s hs, he t ht]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hk
    exact hanti.lt_iff_gt.1 hlt

/-- Acemoglu, Example 7.1 (continued), MS p. 267: with a free terminal asset level, the
necessary conditions of Theorem 7.1 cannot hold: `λ(1) = 0` and `λ = λ(0)e^{−rt}` force
`λ = 0`, contradicting `e^{−ρt} u'(ĉ) = rλ` with `u' > 0`. -/
theorem example_7_1_continued {ρ r : ℝ} {u' ch : ℝ → ℝ} (hpos : ∀ c, 0 < u' c) :
    ¬ ∃ lam lam' : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) ∧ lam 1 = 0 := by
  rintro ⟨lam, lam', hlam, h79, h710, hT⟩
  have hc := example_7_1_costate hlam h710
  have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
  rw [hT] at h1
  have h0 : lam 0 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  have := h79 0 ⟨le_rfl, zero_le_one⟩
  rw [h0] at this
  simp only [mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero] at this
  exact (hpos _).ne' this

/-- Acemoglu, Example 7.1, sufficiency (Theorem 7.4 for the fixed-endpoint problem): with
`u` concave, a path with `a(1) = 0` satisfying (7.9)–(7.10) is optimal among all admissible
paths with `a(0) = a₀`, `a(1) = 0` (in particular among those with `a ≥ 0`). -/
theorem example_7_1_optimal {u u' : ℝ → ℝ} (hu : ∀ c, HasDerivAt u (u' c) c)
    (hu' : Continuous u') (huc : ConcaveOn ℝ univ u) {ρ r w a0 : ℝ} {ah ch lam : ℝ → ℝ}
    (hadm : finiteHorizon_AdmissibleFixed (fun _ a c => r * (a + w - c)) (fun _ => univ) a0 0 1
      ah ch) (hcc : ContinuousOn ch (Icc 0 1))
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (-(0 + lam t * r)) (Icc 0 1) t)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0)
    {a c : ℝ → ℝ}
    (hac : finiteHorizon_AdmissibleFixed (fun _ a c => r * (a + w - c)) (fun _ => univ) a0 0 1
      a c) (hfi : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1) :
    finiteHorizon_W (fun t _ c => Real.exp (-ρ * t) * u c) 1 a c ≤
      finiteHorizon_W (fun t _ c => Real.exp (-ρ * t) * u c) 1 ah ch := by
  refine theorem_7_4_fixed (example_7_1_C1 hu hu' ρ) (example_7_1_C1_budget r w) zero_le_one hadm
    hcc hlam h79 (fun _ _ => rfl) (fun t _ => ⟨convex_univ.prod convex_univ,
      fun p _ q _ α β hα hβ hαβ => ?_⟩) hac hfi
  simp only [finiteHorizon_H, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hu2 := huc.2 (mem_univ p.2) (mem_univ q.2) hα hβ hαβ
  simp only [smul_eq_mul] at hu2
  have hE := (Real.exp_pos (-ρ * t)).le
  have h3 := mul_le_mul_of_nonneg_left hu2 hE
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  nlinarith

/-- `∫_0^1 e^{−ρt} dt = (1 − e^{−ρ})/ρ` for `ρ ≠ 0`. -/
theorem exercise_7_6_integral_exp {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) = (1 - Real.exp (-ρ)) / ρ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -1 / ρ * Real.exp (-ρ * t))
      (Real.exp (-ρ * t)) t := by
    intro t _
    have h : HasDerivAt (fun t => Real.exp (-ρ * t)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    convert h.const_mul (-1 / ρ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).intervalIntegrable 0 1)]
  field_simp
  simp
  ring

/-- Acemoglu, Exercise 7.6, the budget step: along `ȧ = r(a + w(t) − c(t))` on `[0, 1]` with
`a(1) = 0` (Example 7.1), the present value of consumption equals initial assets plus the
present value of labour income: `∫_0^1 r e^{−rt} c = a(0) + ∫_0^1 r e^{−rt} w`. -/
theorem exercise_7_6_budget {r : ℝ} {a c w : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (r * (a t + w t - c t)) (Icc 0 1) t)
    (ha1 : a 1 = 0) :
    ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * c t =
      a 0 + ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w t := by
  have hE : Continuous fun t : ℝ => r * Real.exp (-r * t) := by fun_prop
  have hci : IntervalIntegrable (fun t => r * Real.exp (-r * t) * c t) volume 0 1 :=
    (hE.continuousOn.mul hc).intervalIntegrable_of_Icc zero_le_one
  have hwi : IntervalIntegrable (fun t => r * Real.exp (-r * t) * w t) volume 0 1 :=
    (hE.continuousOn.mul hw).intervalIntegrable_of_Icc zero_le_one
  have hac : ContinuousOn a (Icc 0 1) := fun t ht => (ha t ht).continuousWithinAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (f := fun t => a t * Real.exp (-r * t))
    (f' := fun t => r * Real.exp (-r * t) * w t - r * Real.exp (-r * t) * c t)
    (hac.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t)).continuousOn)
    (fun t ht => by
      have h1 := (ha t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h2 : HasDerivAt (fun s => Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-r)).exp
      convert (h1.mul h2).hasDerivWithinAt using 1
      ring)
    (hwi.sub hci)
  rw [intervalIntegral.integral_sub hwi hci, ha1] at hF
  simp only [zero_mul, mul_zero, Real.exp_zero, mul_one, zero_sub] at hF
  linarith

/-- Acemoglu, Exercise 7.6 with log utility (`u'(c) = 1/c`): the Euler rule of Example 7.1,
`e^{−ρt}/ĉ(t) = rλ(0)e^{−rt}`, gives `ĉ(t) = ĉ(0) e^{(r−ρ)t}`. -/
theorem exercise_7_6_log_rule {ρ r lam0 : ℝ} {c : ℝ → ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t)
    (heul : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * (c t)⁻¹ = r * lam0 * Real.exp (-r * t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, c t = c 0 * Real.exp ((r - ρ) * t) := by
  intro t ht
  have h0 := heul 0 ⟨le_rfl, zero_le_one⟩
  have h1 := heul t ht
  have hc0 := hc 0 ⟨le_rfl, zero_le_one⟩
  have hct := hc t ht
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at h0
  have hk : r * lam0 = (c 0)⁻¹ := h0.symm
  rw [hk] at h1
  have hE : Real.exp ((r - ρ) * t) = Real.exp (-ρ * t) * (Real.exp (-r * t))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [hE]
  field_simp at h1 ⊢
  linarith

/-- Acemoglu, **Exercise 7.6 (1)**, MS p. 302, with log utility: if `ĉ(t) = c₀ e^{(r−ρ)t}`
and the budget holds with `a(1) = 0`, then
`c₀ = ρ (a(0) + ∫_0^1 r e^{−rt} w(t) dt) / (r (1 − e^{−ρ}))`; with a constant wage the
present value is `w (1 − e^{−r})` (`exercise_7_6_const_wage`). (Printed in terms of `β`, a
discrete-time symbol; here `ρ`.) -/
theorem exercise_7_6 {ρ r c0 : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) {a c w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (r * (a t + w t - c t)) (Icc 0 1) t)
    (ha1 : a 1 = 0) (hcf : ∀ t ∈ Icc (0 : ℝ) 1, c t = c0 * Real.exp ((r - ρ) * t)) :
    c0 = ρ * (a 0 + ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w t) /
      (r * (1 - Real.exp (-ρ))) := by
  have hcc : ContinuousOn c (Icc 0 1) :=
    ContinuousOn.congr (f := fun t => c0 * Real.exp ((r - ρ) * t)) (by fun_prop) hcf
  have hb := exercise_7_6_budget hcc hw ha ha1
  have hl : ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * c t =
      r * c0 * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hcf t ht]
    have : Real.exp (-r * t) * Real.exp ((r - ρ) * t) = Real.exp (-ρ * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring
  rw [hl, exercise_7_6_integral_exp hρ] at hb
  have hne : 1 - Real.exp (-ρ) ≠ 0 := by
    intro h
    have : Real.exp (-ρ) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hρ (by linarith [Real.exp_injective this])
  rw [eq_div_iff (mul_ne_zero hr hne), ← hb]
  field_simp

/-- The present value of a constant wage: `∫_0^1 r e^{−rt} w dt = w (1 − e^{−r})`. -/
theorem exercise_7_6_const_wage (r w : ℝ) :
    ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w = w * (1 - Real.exp (-r)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -w * Real.exp (-r * t))
      (r * Real.exp (-r * t) * w) t := by
    intro t _
    have h : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    convert h.const_mul (-w) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => r * Real.exp (-r * t) * w).intervalIntegrable 0 1)]
  simp
  ring

/-- Acemoglu, **Exercise 7.6 (2)**: for `r, ρ > 0`, initial consumption is strictly increasing
in initial assets (by `ρ/(r(1 − e^{−ρ})) > 0` per unit), and the whole path
`c(t) = c₀ e^{(r−ρ)t}` shifts up proportionally. -/
theorem exercise_7_6_assets {ρ r a0 a0' P : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h : a0 < a0') :
    ρ * (a0 + P) / (r * (1 - Real.exp (-ρ))) < ρ * (a0' + P) / (r * (1 - Real.exp (-ρ))) ∧
    ∀ t : ℝ, ρ * (a0 + P) / (r * (1 - Real.exp (-ρ))) * Real.exp ((r - ρ) * t) <
      ρ * (a0' + P) / (r * (1 - Real.exp (-ρ))) * Real.exp ((r - ρ) * t) := by
  have hpos : 0 < r * (1 - Real.exp (-ρ)) := by
    have : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have h1 : ρ * (a0 + P) / (r * (1 - Real.exp (-ρ))) <
      ρ * (a0' + P) / (r * (1 - Real.exp (-ρ))) :=
    div_lt_div_of_pos_right (by nlinarith) hpos
  exact ⟨h1, fun t => mul_lt_mul_of_pos_right h1 (Real.exp_pos _)⟩

/-- Acemoglu, **Exercise 7.6 (3)**: with a time-varying wage `w(t)`, consumption depends on
labour income only through its present value `∫_0^1 r e^{−rt} w(t) dt`: two wage profiles with
the same present value give the same initial consumption, hence the same consumption path. -/
theorem exercise_7_6_wage_profile {ρ r c0 c0' : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0)
    {a a' c c' w w' : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) (hw' : ContinuousOn w' (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (r * (a t + w t - c t)) (Icc 0 1) t)
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a' (r * (a' t + w' t - c' t)) (Icc 0 1) t)
    (ha1 : a 1 = 0) (ha1' : a' 1 = 0) (h0 : a 0 = a' 0)
    (hcf : ∀ t ∈ Icc (0 : ℝ) 1, c t = c0 * Real.exp ((r - ρ) * t))
    (hcf' : ∀ t ∈ Icc (0 : ℝ) 1, c' t = c0' * Real.exp ((r - ρ) * t))
    (hPV : ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w t =
      ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w' t) :
    ∀ t ∈ Icc (0 : ℝ) 1, c t = c' t := by
  have e1 := exercise_7_6 hρ hr hw ha ha1 hcf
  have e2 := exercise_7_6 hρ hr hw' ha' ha1' hcf'
  intro t ht
  rw [hcf t ht, hcf' t ht, e1, e2, h0, hPV]

/-- **Exercise 7.2 as printed is false** (no concavity): for `max ∫_0^1 (xy − (y² − 1)²) dt`,
`ẋ = 0`, `x(0) = 0`, `Y = ℝ`, the pair `x̂ = 0`, `ŷ = 1` is optimal (with `λ̇ = −y`,
`λ(1) = 0`), but the maximized Hamiltonian `M(x) = sup_y (xy − (y² − 1)²) ≥ |x|` with
`M(0) = 0` has a kink at `x̂ = 0`: it is not differentiable there. -/
theorem exercise_7_2_printed_false :
    (∀ x y, finiteHorizon_Admissible (fun _ _ _ => (0 : ℝ)) (fun _ => univ) 0 1 x y →
      ContinuousOn y (Icc 0 1) →
      finiteHorizon_W (fun _ x y => x * y - (y ^ 2 - 1) ^ 2) 1 x y ≤
        finiteHorizon_W (fun _ x y => x * y - (y ^ 2 - 1) ^ 2) 1 (fun _ => 0) (fun _ => 1)) ∧
    ∀ M : ℝ → ℝ, (∀ u, IsLUB ((fun v => u * v - (v ^ 2 - 1) ^ 2) '' univ) (M u)) →
      ¬ DifferentiableAt ℝ M 0 := by
  refine ⟨fun x y hxy hy => ?_, fun M hM hdiff => ?_⟩
  · have hx0 : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
      have := constant_of_has_deriv_right_zero
        (fun t ht => (hxy.2.1 t ht).continuousWithinAt)
        (fun t ht => (hxy.2.1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      intro t ht
      rw [this t ht, hxy.1]
    have hxc : ContinuousOn x (Icc 0 1) := fun t ht => (hxy.2.1 t ht).continuousWithinAt
    have hint : IntervalIntegrable (fun t => x t * y t - (y t ^ 2 - 1) ^ 2) volume 0 1 :=
      ((hxc.mul hy).sub
        ((hy.pow 2).sub continuousOn_const |>.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have := intervalIntegral.integral_mono_on zero_le_one hint
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
        rw [hx0 t ht, zero_mul, zero_sub]
        exact neg_nonpos.2 (sq_nonneg _)
    simpa [finiteHorizon_W] using this
  · have hge : ∀ u, |u| ≤ M u := by
      intro u
      have h1 := (hM u).1 (mem_image_of_mem _ (mem_univ (1 : ℝ)))
      have h2 := (hM u).1 (mem_image_of_mem _ (mem_univ (-1 : ℝ)))
      rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have hM0 : M 0 = 0 := by
      refine le_antisymm ((hM 0).2 ?_) (by simpa using hge 0)
      rintro _ ⟨v, -, rfl⟩
      simp only [zero_mul, zero_sub]
      exact neg_nonpos.2 (sq_nonneg _)
    have hd := hdiff.hasDerivAt
    have hr := hd.tendsto_slope_zero_right
    have hl := hd.tendsto_slope_zero_left
    have h1 : 1 ≤ deriv M 0 := by
      refine ge_of_tendsto hr (eventually_nhdsWithin_of_forall fun s hs => ?_)
      have hs : 0 < s := hs
      simp only [zero_add, hM0, sub_zero, smul_eq_mul]
      rw [le_inv_mul_iff₀ hs, mul_one]
      have := hge s
      rwa [abs_of_pos hs] at this
    have h2 : deriv M 0 ≤ -1 := by
      refine le_of_tendsto hl (eventually_nhdsWithin_of_forall fun s hs => ?_)
      have hs : s < 0 := hs
      simp only [zero_add, hM0, sub_zero, smul_eq_mul]
      have := hge s
      rw [abs_of_neg hs] at this
      have h3 := mul_le_mul_of_nonpos_left this (inv_lt_zero.2 hs).le
      rw [mul_neg, inv_mul_cancel₀ hs.ne] at h3
      exact h3
    linarith

end Examples

end Acemoglu.OptimalControl
