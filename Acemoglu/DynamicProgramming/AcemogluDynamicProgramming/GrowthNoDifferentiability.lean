/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicProgramming.OptimalGrowth

/-!
# Proposition 6.1 without differentiability (Acemoglu, Exercises 6.15(1)–(2) and 6.19)

The one-sector model `max Σ βᵗU(f(k(t)) − k(t+1))`, `0 ≤ k(t+1) ≤ f(k(t))`, on the set
`[0, x̄]` of maintainable stocks, in the setting of SLP §5.1 (`GrowthHyp U f β x̄`: `U` and `f`
continuous and strictly increasing, `f(0) = 0`, `x ≤ f(x) ≤ x̄` on `[0, x̄]`; no
differentiability). Full depreciation is the case where `f` is the gross resource function.

* `exercise_6_19`: with `U` and `f` strictly concave there is a unique bounded continuous
  solution `V` of the Bellman equation; it is the supremum function, strictly increasing and
  strictly concave; the policy `s` is a continuous function generating optimal plans; and both
  savings `s(k)` and consumption `c(k) = f(k) − s(k)` are nondecreasing (by the argument (6.36),
  `optimalGrowth_argmax_monotone`).
* `exercise_6_15_2`: the same statement for Exercise 6.15, with the consumption rule continuous.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology BoundedContinuousFunction
open StokeyLucasPrescott.DeterministicDynamics

section GrowthNoDifferentiability

variable {U f : ℝ → ℝ} {β xbar : ℝ}

/-- The maximization behind the policy, as a maximization over `[0, f(k)] ⊆ ℝ`. -/
theorem growthNoDiff_max [Nonempty (Icc (0 : ℝ) xbar)] (h : GrowthHyp U f β xbar)
    {v : Icc (0 : ℝ) xbar →ᵇ ℝ}
    (hU : UniqueArgmax (growthΓ f xbar) (obj (growthF U f xbar) β v)) (x : Icc (0 : ℝ) xbar) :
    (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1 ∈ Icc 0 (f x.1) ∧
    ∀ y ∈ Icc 0 (f x.1), U (f x.1 - y) + β * optimalGrowthExt v y ≤
      U (f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) +
        β * optimalGrowthExt v (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1 := by
  set g := argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v)
  obtain ⟨hgΓ, hgmax⟩ := hU.argmaxFn_mem x
  have hfx := h.f_maintain x.1 x.2
  have hgx : optimalGrowthExt v (g x).1 = v (g x) := by
    rw [optimalGrowthExt_of_mem v (g x).2]
  refine ⟨⟨(g x).2.1, hgΓ⟩, fun y hy => ?_⟩
  have hyX : y ∈ Icc 0 xbar := ⟨hy.1, hy.2.trans hfx.2⟩
  have hle := le_maxValue hU.cont (hU.compact x) (show (⟨y, hyX⟩ : Icc (0 : ℝ) xbar) ∈
    growthΓ f xbar x from hy.2)
  rw [← hgmax] at hle
  rw [hgx, optimalGrowthExt_of_mem v hyX]
  exact hle

/-- **Acemoglu, Exercise 6.19, MS p. 258: Proposition 6.1 without differentiability of `u`.**
Under (U1)–(U3), (T1)–(T3) of SLP §5.1 with `U` and `f` strictly concave (no derivatives): the
Bellman equation has a unique bounded continuous solution `V`, equal to the supremum function;
`V` is strictly increasing and strictly concave; the policy `s(k)` is a continuous function
whose plans are optimal; and `s(k)` and `c(k) = f(k) − s(k)` are nondecreasing. -/
theorem exercise_6_19 [Nonempty (Icc (0 : ℝ) xbar)] (h : GrowthHyp U f β xbar)
    (hU : StrictConcaveOn ℝ (Ici 0) U)
    (hf : StrictConcaveOn ℝ (Ici 0) f) :
    ∃ v : Icc (0 : ℝ) xbar →ᵇ ℝ,
      bellman (growth_assumption43 h) (growth_assumption44 h) v = v ∧
      (∀ w, bellman (growth_assumption43 h) (growth_assumption44 h) w = w → w = v) ∧
      (fun x => (v x : EReal)) = vstar (growthΓ f xbar) (curryF (growthF U f xbar)) β ∧
      StrictMono v ∧ IsStrictConcaveS (convex_Icc 0 xbar) v ∧
      Continuous (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v)) ∧
      (∀ x₀ : Icc (0 : ℝ) xbar,
        total (curryF (growthF U f xbar)) β
            (fun t => (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v))^[t] x₀) =
          vstar (growthΓ f xbar) (curryF (growthF U f xbar)) β x₀) ∧
      Monotone (fun x => (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) ∧
      Monotone (fun x : Icc (0 : ℝ) xbar =>
        f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) := by
  obtain ⟨v, hv, huniq, hvs, hmono, -⟩ := ex_5_1ab h
  obtain ⟨hconc, hUA, hcont⟩ := ex_5_1c h hU hf hv
  set g := argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v)
  have hplan : ∀ x₀ : Icc (0 : ℝ) xbar, total (curryF (growthF U f xbar)) β
      (fun t => g^[t] x₀) = vstar (growthΓ f xbar) (curryF (growthF U f xbar)) β x₀ := by
    intro x₀
    refine policy_plan_optimal (growth_assumption43 h) (growth_assumption44 h) hv rfl
      fun t => ?_
    rw [Function.iterate_succ_apply']
    exact hUA.argmaxFn_mem _
  -- strict concavity of `βV` on `[0, x̄]`
  have hext := optimalGrowthExt_strictConcaveOn hconc
  have hβ : 0 < β := h.β_pos
  have hβV : StrictConcaveOn ℝ (Icc 0 xbar) (fun y => β * optimalGrowthExt v y) := by
    refine ⟨convex_Icc 0 xbar, fun a ha b hb hab p q hp hq hpq => ?_⟩
    have := hext.2 ha hb hab hp hq hpq
    simp only [smul_eq_mul] at this ⊢
    nlinarith
  -- the comparison for `x < x'`
  have hcomp : ∀ x x' : Icc (0 : ℝ) xbar, x.1 < x'.1 →
      (g x).1 ≤ (g x').1 ∧ f x.1 - (g x).1 ≤ f x'.1 - (g x').1 := by
    intro x x' hxx
    have hz : f x.1 < f x'.1 := h.f_mono x.2.1 x'.2.1 hxx
    have hz' := (h.f_maintain x'.1 x'.2).2
    obtain ⟨hg, hmax⟩ := growthNoDiff_max h hUA x
    obtain ⟨hg', hmax'⟩ := growthNoDiff_max h hUA x'
    refine ⟨optimalGrowth_argmax_monotone (hU.subset Icc_subset_Ici_self (convex_Icc 0 _)) hz
      hg hg' hmax hmax', ?_⟩
    have hsub : Icc (0 : ℝ) (f x'.1) ⊆ Icc 0 xbar := Icc_subset_Icc le_rfl hz'
    refine optimalGrowth_argmax_monotone (ψ := U) (hβV.subset hsub (convex_Icc 0 _)) hz
      ⟨by linarith [hg.2], by linarith [hg.1]⟩ ⟨by linarith [hg'.2], by linarith [hg'.1]⟩
      (fun c hc => ?_) (fun c hc => ?_)
    · have := hmax (f x.1 - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
      simp only [sub_sub_cancel] at this ⊢
      linarith
    · have := hmax' (f x'.1 - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
      simp only [sub_sub_cancel] at this ⊢
      linarith
  refine ⟨v, hv, huniq, hvs, hmono, hconc, hcont, hplan, fun x x' hxx => ?_,
    fun x x' hxx => ?_⟩
  · rcases eq_or_lt_of_le (show x.1 ≤ x'.1 from hxx) with he | hlt
    · rw [Subtype.ext he]
    · exact (hcomp x x' hlt).1
  · rcases eq_or_lt_of_le (show x.1 ≤ x'.1 from hxx) with he | hlt
    · rw [Subtype.ext he]
    · exact (hcomp x x' hlt).2

/-- **Acemoglu, Exercise 6.15(1)–(2), MS p. 257** (full depreciation, `k(t+1) = f(k(t)) − c(t)`),
under the hypotheses of SLP §5.1 with `u` and `f` strictly concave. The dynamic programming
formulation is `V(k) = max_{0 ≤ s ≤ f(k)} {u(f(k) − s) + βV(s)}` on `[0, x̄]`; it has a unique
(bounded continuous) solution `V`, which is continuous, strictly increasing and strictly concave,
and the consumption rule `c = π(k) = f(k) − s(k)` is continuous and nondecreasing. -/
theorem exercise_6_15_2 [Nonempty (Icc (0 : ℝ) xbar)] (h : GrowthHyp U f β xbar)
    (hU : StrictConcaveOn ℝ (Ici 0) U)
    (hf : StrictConcaveOn ℝ (Ici 0) f) :
    ∃ v : Icc (0 : ℝ) xbar →ᵇ ℝ,
      bellman (growth_assumption43 h) (growth_assumption44 h) v = v ∧
      (∀ w, bellman (growth_assumption43 h) (growth_assumption44 h) w = w → w = v) ∧
      StrictMono v ∧ IsStrictConcaveS (convex_Icc 0 xbar) v ∧
      Continuous (fun x : Icc (0 : ℝ) xbar =>
        f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) ∧
      Monotone (fun x : Icc (0 : ℝ) xbar =>
        f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) := by
  obtain ⟨v, hv, huniq, -, hmono, hconc, hcont, -, -, hc⟩ := exercise_6_19 h hU hf
  exact ⟨v, hv, huniq, hmono, hconc,
    (continuous_growth_f h).sub (continuous_subtype_val.comp hcont), hc⟩

/-- **Non-vacuity of Exercises 6.15 and 6.19.** `U = f = √·` on `[0, 1]` satisfies the hypotheses
of SLP §5.1 for every `β ∈ (0, 1)` (and both are strictly concave, `Real.strictConcaveOn_sqrt`). -/
theorem growthNoDiff_sqrt_hyp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    GrowthHyp Real.sqrt Real.sqrt β 1 where
  β_pos := hβ0
  β_lt := hβ1
  U_cont := Real.continuous_sqrt.continuousOn
  U_mono := fun _ hx _ _ hxy => Real.sqrt_lt_sqrt hx hxy
  f_cont := Real.continuous_sqrt.continuousOn
  f_zero := Real.sqrt_zero
  xbar_pos := one_pos
  f_maintain := fun x hx => by
    refine ⟨?_, ?_⟩
    · calc x = √(x ^ 2) := (Real.sqrt_sq hx.1).symm
        _ ≤ √x := Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
    · calc √x ≤ √1 := Real.sqrt_le_sqrt hx.2
        _ = 1 := Real.sqrt_one
  f_mono := fun _ hx _ _ hxy => Real.sqrt_lt_sqrt hx hxy

end GrowthNoDifferentiability

end Acemoglu.DynamicProgramming
