/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluSolow.ScalarStability

/-!
# Exercises 2.2 and 2.14 (Acemoglu §2.10)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 2.2 and 2.14, MS pp. 80, 83.

* Exercise 2.2: violations `exercise_2_2_1`; "three steady states" is false in general
  (`exercise_2_2_2_printed_false`); corrected count and stability for `s = 1`, `n + δ = 1/10`:
  three positive steady states, `0` and the middle one locally stable, the outer two repelling
  (`exercise_2_2_2`; repelling criterion `scalarStab_repelling`).
* Exercise 2.14: `exercise_2_14_1`; part (2) is false as printed (`exercise_2_14_2_printed_false`;
  corrected `exercise_2_14_2`, needs `A - n - δ = -1`); part (3) example `exercise_2_14_3`; part
  (4) is in `ContinuousSolow`. Theorem 2.6 fails in discrete time: `theorem_2_6_discrete_false`.
-/

namespace Acemoglu.Solow

open Filter Topology Set

section RepellingSteadyState

/-- A steady state `x*` with `g'(x*) > 0` repels: there is `η > 0` such that no solution of
`ẋ = g(x)` on `[0, ∞)` starting at distance in `(0, η)` from `x*` converges to `x*`. -/
theorem scalarStab_repelling {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs) (hxs : g xs = 0)
    (hpos : 0 < g') :
    ∃ η > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) → x 0 ≠ xs →
      |x 0 - xs| < η → ¬ Tendsto x atTop (𝓝 xs) := by
  have hlo := hg.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hlo (half_pos hpos))
  have hsign : ∀ y, |y - xs| < η → 0 ≤ (y - xs) * g y := by
    intro y hy
    have h := hball (by rwa [Real.dist_eq])
    simp only [hxs, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs] at h
    have h2 := abs_le.mp h
    rcases le_total 0 (y - xs) with h3 | h3
    · rw [abs_of_nonneg h3] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2.1 h3]
    · rw [abs_of_nonpos h3] at h2
      nlinarith [mul_le_mul_of_nonpos_left h2.2 h3]
  refine ⟨η, hη, fun x hd hx0 hx0η hlim => ?_⟩
  set V := fun t => (x t - xs) ^ 2 with hVdef
  have hVd : ∀ t, 0 ≤ t → HasDerivAt V (2 * ((x t - xs) * g (x t))) t :=
    fun t ht => scalarStab_sq_hasDerivAt (hd t ht)
  have hV0 : 0 < V 0 := by
    have : x 0 - xs ≠ 0 := sub_ne_zero.mpr hx0
    positivity
  have hVlim : Tendsto V atTop (𝓝 0) := by
    have := (hlim.sub_const xs).pow 2
    simpa [V] using this
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds xs hη))
  -- `τ`: the last time at distance at least `η` (or `0` if there is none)
  set S := Ici (0 : ℝ) ∩ (fun t => |x t - xs|) ⁻¹' Ici η with hS
  have hxc : ContinuousOn x (Ici 0) := HasDerivAt.continuousOn fun t ht => hd t ht
  have hSc : IsClosed S :=
    ((hxc.sub continuousOn_const).abs).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hSb : BddAbove S := by
    refine ⟨max T0 0, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := hT0 t ((le_max_left _ _).trans hlt.le)
    rw [Real.dist_eq] at h1
    exact absurd ht.2 (not_le.mpr h1)
  have hmono : ∀ τ, 0 ≤ τ → (∀ t, τ < t → |x t - xs| < η) → ∀ t, τ ≤ t → V τ ≤ V t := by
    intro τ hτ hafter t ht
    have hm := scalarStab_monotoneOn (a := τ) (fun u hu => hVd u (hτ.trans hu))
      (fun u hu => by have := hsign (x u) (hafter u hu); linarith)
    exact hm self_mem_Ici (mem_Ici.mpr ht) ht
  have hlow : ∃ c > 0, ∃ τ, 0 ≤ τ ∧ ∀ t, τ ≤ t → c ≤ V t := by
    by_cases hne : S.Nonempty
    · set τ := sSup S
      have hτS := hSc.csSup_mem hne hSb
      have hafter : ∀ t, τ < t → |x t - xs| < η := by
        intro t ht
        by_contra hge
        push Not at hge
        have : t ∈ S := ⟨hτS.1.trans ht.le, hge⟩
        exact absurd (le_csSup hSb this) (not_le.mpr ht)
      refine ⟨η ^ 2, by positivity, τ, hτS.1, fun t ht => ?_⟩
      have h1 := hmono τ hτS.1 hafter t ht
      have h2 : η ^ 2 ≤ V τ := by
        have := hτS.2
        simp only [mem_preimage, mem_Ici] at this
        have := pow_le_pow_left₀ hη.le this 2
        simpa [V, sq_abs] using this
      linarith
    · have hafter : ∀ t, 0 < t → |x t - xs| < η := by
        intro t ht
        by_contra hge
        push Not at hge
        exact hne ⟨t, ht.le, hge⟩
      exact ⟨V 0, hV0, 0, le_rfl, fun t ht => hmono 0 le_rfl hafter t ht⟩
  obtain ⟨c, hc, τ, _, hτ⟩ := hlow
  obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop τ).and
    (hVlim.eventually (gt_mem_nhds hc))).exists
  linarith [hτ t ht1]

end RepellingSteadyState

section Exercise22

/-- The per-worker production function of Exercise 2.2, `f(k) = k⁴ - 6k³ + 11k² - 6k`
`= k (k - 1)(k - 2)(k - 3)`. -/
def exercise22F (k : ℝ) : ℝ := k ^ 4 - 6 * k ^ 3 + 11 * k ^ 2 - 6 * k

theorem exercise22F_hasDerivAt (k : ℝ) :
    HasDerivAt exercise22F (4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6) k := by
  have := (((((hasDerivAt_pow 4 k).sub ((hasDerivAt_pow 3 k).const_mul 6)).add
    ((hasDerivAt_pow 2 k).const_mul 11)).sub ((hasDerivAt_id k).const_mul 6)))
  refine this.congr_deriv ?_
  push_cast
  ring

theorem exercise22F_deriv_hasDerivAt (k : ℝ) :
    HasDerivAt (fun k : ℝ => 4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6) (12 * k ^ 2 - 36 * k + 22) k := by
  have := ((((hasDerivAt_pow 3 k).const_mul 4).sub ((hasDerivAt_pow 2 k).const_mul 18)).add
    ((hasDerivAt_id k).const_mul 22)).sub_const 6
  refine this.congr_deriv ?_
  push_cast
  ring

/-- Acemoglu, Exercise 2.2(1), MS p. 80: `f(k) = k⁴ - 6k³ + 11k² - 6k` violates Assumptions 1–2:
output is negative at `k = 1/2`, the marginal product is negative at `0` (`f'(0) = -6`), `f` is not
concave (`f''(3) = 22 > 0`), and the marginal product does not tend to `0` (it is at least `1` for
`k ≥ 5`), so neither Inada condition holds. -/
theorem exercise_2_2_1 :
    exercise22F (1 / 2) < 0 ∧ deriv exercise22F 0 = -6 ∧
      deriv (deriv exercise22F) 3 = 22 ∧
      ¬ Tendsto (deriv exercise22F) atTop (𝓝 0) := by
  have hd : deriv exercise22F = fun k => 4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6 :=
    funext fun k => (exercise22F_hasDerivAt k).deriv
  refine ⟨by norm_num [exercise22F], by rw [hd]; norm_num, ?_, ?_⟩
  · rw [hd, (exercise22F_deriv_hasDerivAt 3).deriv]
    norm_num
  · intro hlim
    obtain ⟨k, hk, hk2⟩ := ((eventually_ge_atTop (5 : ℝ)).and
      (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
    rw [hd] at hk2
    nlinarith [sq_nonneg k, mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg k)]

/-- The steady states of Exercise 2.2: `s f(k) = (n + δ) k`. -/
def exercise22Steady (s m k : ℝ) : Prop := s * exercise22F k = m * k

/-- Acemoglu, Exercise 2.2(2), MS p. 80: the claim that this production function gives three
steady states is false in general: with `s = 1/2` and `n + δ = 1` the only steady states in
`[0, ∞)` are `0` and one stock above `3`, so there are no three distinct ones. (For
`s = 1`, `n + δ = 1/10` there are three positive ones, `exercise_2_2_2`.) -/
theorem exercise_2_2_2_printed_false :
    ¬ ∀ s m : ℝ, 0 < s → s < 1 → 0 < m → ∃ k₁ k₂ k₃ : ℝ, 0 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      exercise22Steady s m k₁ ∧ exercise22Steady s m k₂ ∧ exercise22Steady s m k₃ := by
  intro h
  obtain ⟨k₁, k₂, k₃, h0, h12, h23, hs1, hs2, hs3⟩ := h (1 / 2) 1 (by norm_num) (by norm_num)
    one_pos
  -- a positive steady state solves `(k - 1)(k - 2)(k - 3) = 2` and lies above `3`
  have hcub : ∀ k, 0 < k → exercise22Steady (1 / 2) 1 k → (k - 1) * (k - 2) * (k - 3) = 2 := by
    intro k hk hss
    unfold exercise22Steady exercise22F at hss
    have : k * ((k - 1) * (k - 2) * (k - 3) - 2) = 0 := by linear_combination 2 * hss
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  have habove : ∀ k, 0 < k → exercise22Steady (1 / 2) 1 k → 3 < k := by
    intro k hk hss
    have hc := hcub k hk hss
    by_contra hle
    push Not at hle
    rcases le_total k 1 with h1 | h1
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (show k ≤ 2 by linarith))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hle), sq_nonneg (k - 2)]
  have h2pos : 0 < k₂ := h0.trans_lt h12
  have h3pos : 0 < k₃ := h2pos.trans h23
  have hk2 := habove k₂ h2pos hs2
  have hk3 := habove k₃ h3pos hs3
  have hc2 := hcub k₂ h2pos hs2
  have hc3 := hcub k₃ h3pos hs3
  have hprod : (k₃ - k₂) * (k₂ ^ 2 + k₂ * k₃ + k₃ ^ 2 - 6 * k₂ - 6 * k₃ + 11) = 0 := by
    linear_combination hc3 - hc2
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hk2) (sub_pos.mpr hk3)]

/-- Net investment `s f(k) - (n + δ) k` for `s = 1`, `n + δ = 1/10`. -/
noncomputable def exercise22G (k : ℝ) : ℝ := exercise22F k - 1 / 10 * k

theorem exercise22G_hasDerivAt (k : ℝ) :
    HasDerivAt exercise22G (4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6 - 1 / 10) k := by
  have := (exercise22F_hasDerivAt k).sub ((hasDerivAt_id k).const_mul (1 / 10))
  refine this.congr_deriv ?_
  ring

theorem exercise22G_continuous : Continuous exercise22G := by
  unfold exercise22G exercise22F
  fun_prop

/-- Acemoglu, Exercise 2.2(2)–(3), MS p. 80 (corrected): for `s = 1`, `n + δ = 1/10` there are three
positive steady states `k₁ ∈ (1.05, 1.1)`, `k₂ ∈ (1.8, 1.9)`, `k₃ ∈ (3.04, 3.05)`, besides `k = 0`.
The derivative `g'` of net investment is negative at `0` and `k₂` and positive at `k₁` and `k₃`:
`0` and `k₂` are locally asymptotically stable (Corollary 2.2), while `k₁` and `k₃` repel (no
solution starting near them, other than the stationary one, converges to them). So exactly one
positive steady state is stable, not two as printed. -/
theorem exercise_2_2_2 :
    ∃ k₁ k₂ k₃ : ℝ, 1.05 < k₁ ∧ k₁ < 1.1 ∧ 1.8 < k₂ ∧ k₂ < 1.9 ∧ 3.04 < k₃ ∧ k₃ < 3.05 ∧
      exercise22G k₁ = 0 ∧ exercise22G k₂ = 0 ∧ exercise22G k₃ = 0 ∧ exercise22G 0 = 0 ∧
      (∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        |x 0 - 0| < δ → Tendsto x atTop (𝓝 0)) ∧
      (∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        |x 0 - k₂| < δ → Tendsto x atTop (𝓝 k₂)) ∧
      (∃ η > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        x 0 ≠ k₁ → |x 0 - k₁| < η → ¬ Tendsto x atTop (𝓝 k₁)) ∧
      (∃ η > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        x 0 ≠ k₃ → |x 0 - k₃| < η → ¬ Tendsto x atTop (𝓝 k₃)) := by
  have hc := exercise22G_continuous.continuousOn (s := Icc (1.05 : ℝ) 1.1)
  obtain ⟨k₁, hk₁, h₁⟩ := intermediate_value_Ioo (show (1.05 : ℝ) ≤ 1.1 by norm_num) hc
    (show (0 : ℝ) ∈ Ioo (exercise22G 1.05) (exercise22G 1.1) by
      norm_num [exercise22G, exercise22F])
  obtain ⟨k₂, hk₂, h₂⟩ := intermediate_value_Ioo' (show (1.8 : ℝ) ≤ 1.9 by norm_num)
    (exercise22G_continuous.continuousOn)
    (show (0 : ℝ) ∈ Ioo (exercise22G 1.9) (exercise22G 1.8) by
      norm_num [exercise22G, exercise22F])
  obtain ⟨k₃, hk₃, h₃⟩ := intermediate_value_Ioo (show (3.04 : ℝ) ≤ 3.05 by norm_num)
    (exercise22G_continuous.continuousOn)
    (show (0 : ℝ) ∈ Ioo (exercise22G 3.04) (exercise22G 3.05) by
      norm_num [exercise22G, exercise22F])
  have hg0 : exercise22G 0 = 0 := by norm_num [exercise22G, exercise22F]
  refine ⟨k₁, k₂, k₃, hk₁.1, hk₁.2, hk₂.1, hk₂.2, hk₃.1, hk₃.2, h₁, h₂, h₃, hg0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := corollary_2_2_nonlinear (exercise22G_hasDerivAt 0) hg0 (by norm_num)
    exact ⟨δ, hδ, fun x hx hx0 => (h x hx hx0).2⟩
  · obtain ⟨δ, hδ, h⟩ := corollary_2_2_nonlinear (exercise22G_hasDerivAt k₂) h₂ (by
      obtain ⟨a, b⟩ := hk₂
      nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])
    exact ⟨δ, hδ, fun x hx hx0 => (h x hx hx0).2⟩
  · exact scalarStab_repelling (exercise22G_hasDerivAt k₁) h₁ (by
      obtain ⟨a, b⟩ := hk₁
      nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])
  · exact scalarStab_repelling (exercise22G_hasDerivAt k₃) h₃ (by
      obtain ⟨a, b⟩ := hk₃
      nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])

end Exercise22

section Exercise214

/-- The map of Exercise 2.14, `k ↦ f(k) - (n + δ) k = (A - n - δ) k + b` for `f(k) = A k + b`. -/
def exercise214Map (A n δ b k : ℝ) : ℝ := (A * k + b) - (n + δ) * k

/-- Acemoglu, Exercise 2.14(1), MS p. 83: `f(k) = A k + b` is not neoclassical: `f(0) = b > 0`,
its marginal product is the constant `A` (so neither Inada condition holds) and it is not strictly
concave (it is affine). -/
theorem exercise_2_14_1 {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    0 < A * 0 + b ∧ (∀ k, deriv (fun k => A * k + b) k = A) ∧
      ¬ Tendsto (deriv fun k => A * k + b) atTop (𝓝 0) ∧
      ¬ Tendsto (deriv fun k => A * k + b) (𝓝[>] 0) atTop ∧
      ¬ StrictConcaveOn ℝ (Ici 0) (fun k => A * k + b) := by
  have hd : ∀ k, deriv (fun k => A * k + b) k = A := fun k => by
    have h := (((hasDerivAt_id k).const_mul A).add_const b).deriv
    simp only [id, mul_one] at h
    exact h
  have hd' : deriv (fun k => A * k + b) = fun _ => A := funext hd
  refine ⟨by simpa using hb, hd, ?_, ?_, ?_⟩
  · rw [hd']
    intro h
    exact hA.ne' (tendsto_nhds_unique tendsto_const_nhds h)
  · rw [hd']
    intro h
    exact not_tendsto_const_atTop A _ h
  · intro h
    have := h.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by simp) zero_ne_one
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    norm_num at this
    linarith

/-- Acemoglu, Exercise 2.14(2), MS p. 83: the printed claim (with `A - n - δ = 1` the economy cycles
between `k(0)` and `b - k(0)`) is false: with `A = 2`, `n = δ = 1/2`, `b = 1`, `k(0) = 1`, the next
stock is `2`, not `b - k(0) = 0`. -/
theorem exercise_2_14_2_printed_false :
    ¬ ∀ A n δ b k0 : ℝ, 0 < A → 0 < b → A - n - δ = 1 → k0 ≠ b / 2 →
      ∀ t : ℕ, (exercise214Map A n δ b)^[2 * t] k0 = k0 ∧
        (exercise214Map A n δ b)^[2 * t + 1] k0 = b - k0 := by
  intro h
  have := (h 2 (1 / 2) (1 / 2) 1 1 two_pos one_pos (by norm_num) (by norm_num) 0).2
  norm_num [exercise214Map] at this

/-- Acemoglu, Exercise 2.14(2), MS p. 83 (corrected): if `A - n - δ = -1` the map is
`k ↦ b - k`, so from any `k(0) ≠ b/2` the economy alternates forever between `k(0)` and
`b - k(0) ≠ k(0)`; if `A - n - δ = 1` (as printed) the stock moves by `b` each period. -/
theorem exercise_2_14_2 {A n δ b k0 : ℝ} :
    (A - n - δ = -1 → k0 ≠ b / 2 → b - k0 ≠ k0 ∧ ∀ t : ℕ,
      (exercise214Map A n δ b)^[2 * t] k0 = k0 ∧
        (exercise214Map A n δ b)^[2 * t + 1] k0 = b - k0) ∧
      (A - n - δ = 1 → ∀ t : ℕ, (exercise214Map A n δ b)^[t] k0 = k0 + t * b) := by
  constructor
  · intro hA hk0
    have hmap : ∀ k, exercise214Map A n δ b k = b - k := by
      intro k
      unfold exercise214Map
      linear_combination k * hA
    have h2 : ∀ k, exercise214Map A n δ b (exercise214Map A n δ b k) = k := by
      intro k
      rw [hmap, hmap]
      ring
    refine ⟨fun h => hk0 (by linarith), fun t => ?_⟩
    have heven : (exercise214Map A n δ b)^[2 * t] k0 = k0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]
        simp [h2]
    refine ⟨heven, ?_⟩
    rw [Function.iterate_succ_apply', heven, hmap]
  · intro hA t
    have hmap : ∀ k, exercise214Map A n δ b k = k + b := by
      intro k
      unfold exercise214Map
      linear_combination k * hA
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, hmap]
      push_cast
      ring

/-- The continuous map of `exercise_2_14_3`: `(k + 1)/2` on `[0, 2]`, joined to the two-cycle
`3 ↦ 5 ↦ 3` by straight lines. -/
noncomputable def exercise214Phi (k : ℝ) : ℝ := max ((k + 1) / 2) (min (7 * k / 2 - 11 / 2) (8 - k))

/-- Acemoglu, Exercise 2.14(3), MS p. 83: a continuous non-neoclassical production function
(`f(k) = φ(k) + (n + δ) k` with the map `φ = exercise214Phi`) can have both a two-cycle
`k₁ = 3`, `k₂ = 5` (`k₂ = f(k₁) - (n + δ) k₁`, `k₁ = f(k₂) - (n + δ) k₂`) and a stable steady state
`k = 1`: from any `k(0) ∈ [0, 2]`, `k(t) - 1 = (k(0) - 1)/2^t → 0`. -/
theorem exercise_2_14_3 (n δ : ℝ) :
    Continuous (fun k => exercise214Phi k + (n + δ) * k) ∧
      (exercise214Phi 3 + (n + δ) * 3) - (n + δ) * 3 = 5 ∧
      (exercise214Phi 5 + (n + δ) * 5) - (n + δ) * 5 = 3 ∧ exercise214Phi 1 = 1 ∧
      ∀ k0 ∈ Icc (0 : ℝ) 2, ∀ t : ℕ, exercise214Phi^[t] k0 - 1 = (k0 - 1) / 2 ^ t ∧
        Tendsto (fun t : ℕ => exercise214Phi^[t] k0) atTop (𝓝 1) := by
  have hlow : ∀ k ∈ Icc (0 : ℝ) 2, exercise214Phi k = (k + 1) / 2 := by
    intro k hk
    unfold exercise214Phi
    refine max_eq_left ((min_le_left _ _).trans ?_)
    linarith [hk.2]
  have hstep : ∀ k0 ∈ Icc (0 : ℝ) 2, ∀ t : ℕ, exercise214Phi^[t] k0 ∈ Icc (0 : ℝ) 2 ∧
      exercise214Phi^[t] k0 - 1 = (k0 - 1) / 2 ^ t := by
    intro k0 hk0 t
    induction t with
    | zero => simpa using hk0
    | succ t ih =>
      rw [Function.iterate_succ_apply', hlow _ ih.1]
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have e : (exercise214Phi^[t] k0 + 1) / 2 - 1 = (exercise214Phi^[t] k0 - 1) / 2 := by ring
      rw [e, h3, pow_succ, div_div]
  refine ⟨by unfold exercise214Phi; fun_prop, by norm_num [exercise214Phi],
    by norm_num [exercise214Phi], by norm_num [exercise214Phi], fun k0 hk0 t => ⟨(hstep k0 hk0 t).2,
      ?_⟩⟩
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).const_mul (k0 - 1)).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr fun t => ?_
  have := (hstep k0 hk0 t).2
  rw [one_div_pow, mul_one_div, ← this]
  ring

/-- Acemoglu, §2.5, MS p. 60 ("the equivalent of Theorem 2.6 is not true in discrete time"): the
map `k ↦ b - k` has a unique steady state `b/2`, the increment `g(k) = (b - k) - k` is positive
below it and negative above it, yet from any `k(0) ≠ b/2` the iterates do not converge. -/
theorem theorem_2_6_discrete_false (b k0 : ℝ) (hk0 : k0 ≠ b / 2) :
    (∀ k, (b - k) - k = 0 ↔ k = b / 2) ∧ (∀ k, k < b / 2 → 0 < (b - k) - k) ∧
      (∀ k, b / 2 < k → (b - k) - k < 0) ∧
      ¬ ∃ l, Tendsto (fun t : ℕ => (fun k => b - k)^[t] k0) atTop (𝓝 l) := by
  refine ⟨fun k => ⟨fun h => by linarith, fun h => by rw [h]; ring⟩, fun k hk => by linarith,
    fun k hk => by linarith, ?_⟩
  rintro ⟨l, hl⟩
  have hev : ∀ t : ℕ, (fun k => b - k)^[2 * t] k0 = k0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]
      simp
  have hodd : ∀ t : ℕ, (fun k => b - k)^[2 * t + 1] k0 = b - k0 := by
    intro t
    rw [Function.iterate_succ_apply', hev]
  have hm1 : Tendsto (fun t : ℕ => 2 * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c, fun a ha => by omega⟩
  have hm2 : Tendsto (fun t : ℕ => 2 * t + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c, fun a ha => by omega⟩
  have h1 : Tendsto (fun t : ℕ => (fun k => b - k)^[2 * t] k0) atTop (𝓝 l) := hl.comp hm1
  have h2 : Tendsto (fun t : ℕ => (fun k => b - k)^[2 * t + 1] k0) atTop (𝓝 l) := hl.comp hm2
  simp only [hev] at h1
  simp only [hodd] at h2
  have e1 := tendsto_nhds_unique tendsto_const_nhds h1
  have e2 := tendsto_nhds_unique tendsto_const_nhds h2
  exact hk0 (by linarith)

end Exercise214

end Acemoglu.Solow
