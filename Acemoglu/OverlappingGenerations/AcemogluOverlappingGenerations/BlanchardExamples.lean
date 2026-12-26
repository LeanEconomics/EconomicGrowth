/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.BlanchardSteadyState

/-! # The square-root economy and three printed claims of §9.8 (Acemoglu, MS pp. 372–373)

* `blanchard_sqrtTechnology`: `f(k) = √k`, `f'(k) = 1/(2√k)` satisfies `BlanchardTechnology`
  (non-vacuity of the steady-state results).
* With `ρ = ν = 1/100`, `n = 1/20`, `δ = 1/10` (so `ρ < n − ν`):
  `blanchard_sqrt_steady_state`: `(k*, c*) = (625/36, 125/72)` is the steady state;
  `k_mgr = 2500/121`, `k_gold = 625/49`.
* `equation_9_51_printed_false`: (9.51) also has the root `625/9 > k_mgr` (where `c < 0`), so the
  book's "(9.51) pins down a unique positive `k*`" is false; the true statement is uniqueness in
  `(0, k_mgr)` (`equation_9_51`).
* `blanchard_kmgr_lt_kgold_printed_false`: "naturally `k_mgr < k_gold`" (MS p. 372) fails here.
* `blanchard_no_overaccumulation_printed_false`: "there is no overaccumulation" (MS p. 373)
  fails here: `k* > k_gold`. Both need `ρ ≥ n − ν` (`blanchard_below_kgold`).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set

section Examples

/-- `√k`, `1/(2√k)` is a `BlanchardTechnology`. -/
noncomputable def blanchard_sqrtTechnology : BlanchardTechnology where
  f := fun k => Real.sqrt k
  df := fun k => 1 / (2 * Real.sqrt k)
  hasDerivAt := fun _ hk => Real.hasDerivAt_sqrt hk.ne'
  df_anti := by
    intro x hx y hy hxy
    have hx' : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have h := Real.sqrt_lt_sqrt (le_of_lt hx) hxy
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  df_lt_avg := by
    intro k hk
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hkk : k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk.le).symm
    rw [div_lt_div_iff₀ (by positivity) hk, one_mul]
    nlinarith
  df_zero := by
    have h0 : Tendsto (fun k => 2 * Real.sqrt k) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact mul_pos two_pos (Real.sqrt_pos.mpr hk)
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h0
  df_top := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop two_pos)
    simpa only [one_div, Function.comp_def] using h
  avg_top := by
    refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hkk : k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk.le).symm
    simp only [Function.comp]
    rw [eq_div_iff hk.ne', inv_mul_eq_iff_eq_mul₀ hs.ne']
    exact hkk
  df_cont := by
    refine continuousOn_const.div (continuous_const.mul Real.continuous_sqrt).continuousOn ?_
    intro k hk
    exact (mul_pos two_pos (Real.sqrt_pos.mpr hk)).ne'

theorem blanchard_sqrt_625_36 : Real.sqrt (625 / 36) = 25 / 6 := by
  rw [show (625 / 36 : ℝ) = (25 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem blanchard_sqrt_625_9 : Real.sqrt (625 / 9) = 25 / 3 := by
  rw [show (625 / 9 : ℝ) = (25 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem blanchard_sqrt_2500_121 : Real.sqrt (2500 / 121) = 50 / 11 := by
  rw [show (2500 / 121 : ℝ) = (50 / 11) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem blanchard_sqrt_625_49 : Real.sqrt (625 / 49) = 25 / 7 := by
  rw [show (625 / 49 : ℝ) = (25 / 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The square-root economy with `ρ = ν = 1/100`, `n = 1/20`, `δ = 1/10`: `(625/36, 125/72)` solves
both steady-state equations; `f'(2500/121) = ρ + δ` (`k_mgr`) and `f'(625/49) = n − ν + δ`
(`k_gold`). -/
theorem blanchard_sqrt_steady_state :
    let T := blanchard_sqrtTechnology
    T.f (625 / 36) - (1 / 20 - 1 / 100 + 1 / 10) * (625 / 36) - 125 / 72 = 0 ∧
      (T.df (625 / 36) - 1 / 10 - 1 / 100) * (125 / 72) - (1 / 100 + 1 / 100) * (1 / 20) *
        (625 / 36) = 0 ∧
      T.df (2500 / 121) = 1 / 100 + 1 / 10 ∧ T.df (625 / 49) = 1 / 20 - 1 / 100 + 1 / 10 := by
  intro T
  simp only [T, blanchard_sqrtTechnology, blanchard_sqrt_625_36, blanchard_sqrt_2500_121,
    blanchard_sqrt_625_49]
  norm_num

/-- Acemoglu, MS p. 372, printed: "the second equation [(9.51)] pins down a unique positive level
of steady-state capital-labor ratio". False: in the square-root economy (9.51) has the two positive
roots `625/36 < k_mgr` and `625/9 > k_mgr` (at the latter `c = f(k) − mk < 0`). -/
theorem equation_9_51_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ ν n δ : ℝ), 0 < ρ → 0 < ν → ν < n → 0 ≤ δ →
      ∃! k, 0 < k ∧ blanchard_steadyGap T ρ ν n δ k = 0 := by
  intro h
  obtain ⟨k, _, hk⟩ := h blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : blanchard_steadyGap blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10)
      (625 / 36) = 0 := by
    simp only [blanchard_steadyGap, blanchard_sqrtTechnology, blanchard_sqrt_625_36]
    norm_num
  have h2 : blanchard_steadyGap blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10)
      (625 / 9) = 0 := by
    simp only [blanchard_steadyGap, blanchard_sqrtTechnology, blanchard_sqrt_625_9]
    norm_num
  have e1 := hk _ ⟨by norm_num, h1⟩
  have e2 := hk _ ⟨by norm_num, h2⟩
  rw [← e2] at e1
  norm_num at e1

/-- Acemoglu, MS p. 372, printed: "Naturally, `k_mgr` itself is less than `k_gold`". False when
`ρ < n − ν`: in the square-root economy `k_mgr = 2500/121 > 625/49 = k_gold`. -/
theorem blanchard_kmgr_lt_kgold_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ ν n δ kmgr kgold : ℝ), 0 < ρ → 0 < ν → ν < n → 0 ≤ δ →
      0 < kmgr → 0 < kgold → T.df kmgr = ρ + δ → T.df kgold = n - ν + δ → kmgr < kgold := by
  intro h
  obtain ⟨_, _, hm, hg⟩ := blanchard_sqrt_steady_state
  have := h blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10) (2500 / 121)
    (625 / 49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm hg
  norm_num at this

/-- Acemoglu, MS pp. 372–373, printed: "in this economy there is always underaccumulation …
there is no overaccumulation". False when `ρ < n − ν`: the square-root economy's steady state
`k* = 625/36` (with `c* = 125/72 > 0`) exceeds `k_gold = 625/49`. -/
theorem blanchard_no_overaccumulation_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ ν n δ k c kgold : ℝ), 0 < ρ → 0 < ν → ν < n → 0 ≤ δ →
      0 < k → 0 < c → 0 < kgold → T.f k - (n - ν + δ) * k - c = 0 →
      (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0 → T.df kgold = n - ν + δ → k ≤ kgold := by
  intro h
  obtain ⟨h1, h2, _, hg⟩ := blanchard_sqrt_steady_state
  have := h blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10) (625 / 36) (125 / 72)
    (625 / 49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1 h2 hg
  norm_num at this

end Examples

end Acemoglu.OverlappingGenerations
