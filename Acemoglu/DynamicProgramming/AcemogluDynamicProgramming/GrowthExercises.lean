/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import EulerTransversality.Sufficiency
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises 6.8 and 6.14 (Acemoglu)

* Exercise 6.8 (quadratic utility `u(c) = c − ac²/2`, linear technology `k(t+1) = Ak(t) − c(t)`,
  `k(t) ∈ [0, k̄]`):
  `exercise_6_8_printed_false` (the condition `a < k̄⁻¹` does not make utility increasing on the
  feasible consumption range `[0, Ak̄]`), `exercise_6_8_increasing` (`a < (Ak̄)⁻¹` does),
  `exercise_6_8_3_euler` (the linear policy `c = (A − λ)k + (λ − 1)/(a(A − 1))`,
  `λ = (βA)⁻¹`, solves the Euler equation identically) and `exercise_6_8_3` (for `βA = 1` the
  policy `c = (A − 1)k` with `V(k) = u((A − 1)k)/(1 − β)` is optimal, by Euler + transversality).
* Exercise 6.14 (undiscounted cake eating, `k(t+1) = k(t) − c(t)`):
  `exercise_6_14` (with `u(0) = 0`, every plan of finite value is strictly improved upon by
  splitting one positive consumption into two halves, so no optimum exists) and
  `exercise_6_14_printed_false` (without `u(0) = 0`: for the strictly increasing, strictly concave,
  bounded `u(c) = 2 − e^{−c}` every plan has value `+∞`).
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology

section Exercise68

/-- **Acemoglu, Exercise 6.8, MS p. 255, as printed: "`a < k̄⁻¹`, so that the utility function is
always increasing in consumption".** With `A = 2`, `k̄ = 1` and `a = 3/4 < k̄⁻¹`, consumption
`c = Ak̄ = 2` is feasible but `u'(c) = 1 − ac = −1/2 < 0`. -/
theorem exercise_6_8_printed_false :
    ¬ ∀ A kbar a : ℝ, 1 < A → 0 < kbar → 0 < a → a < kbar⁻¹ →
      ∀ c ∈ Icc 0 (A * kbar), 0 ≤ 1 - a * c := by
  intro h
  have := h 2 1 (3 / 4) (by norm_num) one_pos (by norm_num) (by norm_num) 2 ⟨by norm_num, by
    norm_num⟩
  norm_num at this

/-- **Exercise 6.8, corrected:** if `a < (Ak̄)⁻¹` then `u'(c) = 1 − ac > 0` on `[0, Ak̄]`. -/
theorem exercise_6_8_increasing {A kbar a : ℝ} (hA : 0 < A) (hk : 0 < kbar) (ha : 0 ≤ a)
    (hlt : a < (A * kbar)⁻¹) : ∀ c ∈ Icc 0 (A * kbar), 0 < 1 - a * c := by
  intro c hc
  have hAk : 0 < A * kbar := mul_pos hA hk
  have h1 : a * (A * kbar) < 1 := by
    have := mul_lt_mul_of_pos_right hlt hAk
    rwa [inv_mul_cancel₀ hAk.ne'] at this
  nlinarith [hc.1, hc.2]

/-- **Acemoglu, Exercise 6.8(3), MS p. 255: the linear policy solves the Euler equation.** With
`u'(c) = 1 − ac`, `A ≠ 1`, `λ = (βA)⁻¹` and `π(k) = (A − λ)k + (λ − 1)/(a(A − 1))`, next capital is
`k′ = Ak − π(k)` and `u'(π(k)) = βA u'(π(k′))` for every `k`. -/
theorem exercise_6_8_3_euler {a A β : ℝ} (ha : a ≠ 0) (hA : A ≠ 1) (hβ : β ≠ 0) (hA0 : A ≠ 0)
    (k : ℝ) :
    let lam := (β * A)⁻¹
    let pol : ℝ → ℝ := fun k => (A - lam) * k + (lam - 1) / (a * (A - 1))
    1 - a * pol k = β * A * (1 - a * pol (A * k - pol k)) := by
  intro lam pol
  have hA1 : A - 1 ≠ 0 := sub_ne_zero.2 hA
  simp only [pol, lam]
  field_simp
  ring

/-- **Acemoglu, Exercise 6.8(3), MS p. 255, the case `βA = 1`.** Let `A > 1`, `βA = 1`,
`0 ≤ a < (Ak̄)⁻¹` and `k(0) ∈ [0, k̄]`. The plan `k(t) = k(0)`, `c(t) = (A − 1)k(0)` is feasible,
its value is `V(k(0)) = u((A − 1)k(0))/(1 − β)`, and no feasible plan (`0 ≤ k(t+1) ≤ k̄`,
`0 ≤ c(t) = Ak(t) − k(t+1)`) is eventually ahead of it: the Euler equation
`u'(c(t)) = βAu'(c(t+1))` and the transversality condition hold. -/
theorem exercise_6_8_3 {a A β kbar k₀ : ℝ} (hA : 1 < A) (hβA : β * A = 1) (ha : 0 ≤ a)
    (hlt : a * (A * kbar) < 1) (hk₀ : k₀ ∈ Icc 0 kbar) :
    let u : ℝ → ℝ := fun c => c - a * c ^ 2 / 2
    let G : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ kbar ∧ 0 ≤ p.2 ∧ p.2 ≤ kbar ∧ p.2 ≤ A * p.1}
    let F : ℝ → ℝ → ℝ := fun k k' => u (A * k - k')
    (∀ t : ℕ, ((fun _ : ℕ => k₀) t, (fun _ : ℕ => k₀) (t + 1)) ∈ G) ∧
    HasSum (fun t : ℕ => β ^ t * F k₀ k₀) (u ((A - 1) * k₀) / (1 - β)) ∧
    DPExtensions.EulerTransversality.CatchingUp G F β (fun _ => k₀) := by
  intro u G F
  have hβ : 0 < β := by
    by_contra h; push Not at h; nlinarith
  have hβ1 : β < 1 := by nlinarith
  have hk0 := hk₀.1
  have hkb := hk₀.2
  have hfeas : ∀ t : ℕ, ((fun _ : ℕ => k₀) t, (fun _ : ℕ => k₀) (t + 1)) ∈ G := fun _ =>
    ⟨hk0, hkb, hk0, hkb, by nlinarith⟩
  set cs := (A - 1) * k₀
  set du := 1 - a * cs
  have hdu : 0 ≤ du := by
    have : cs ≤ A * kbar := by simp only [cs]; nlinarith
    simp only [du]; nlinarith
  have hFs : F k₀ k₀ = u cs := by simp only [F, cs]; ring_nf
  refine ⟨hfeas, ?_, ?_⟩
  · rw [hFs]
    have := (hasSum_geometric_of_lt_one hβ.le hβ1).mul_right (u cs)
    convert this using 1
    field_simp
  -- Euler + transversality
  refine (DPExtensions.EulerTransversality.euler_tvc_sufficient (G := G) (F := F) hβ.le
    (xs := fun _ => k₀) (p := fun _ => (du * A) • LinearMap.id)
    (q := fun _ => (-du) • LinearMap.id) (fun t x y _ => ?_) (fun t v => ?_)
    (fun x hx t => ?_) ?_).1
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, F, u, du, cs]
    nlinarith [sq_nonneg (A * x - y - (A - 1) * k₀)]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have : β * (du * A * v) = du * v := by rw [show β * (du * A * v) = (β * A) * du * v by ring,
      hβA, one_mul]
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have : 0 ≤ x t := by
      rcases t with _ | t
      · rw [hx.1]; exact hk0
      · exact (hx.2 t).2.2.1
    have hA0 : 0 ≤ A := by linarith
    positivity
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (du * A * k₀)
    rw [zero_mul] at this
    exact this

end Exercise68

section Exercise614

/-- A feasible plan of the cake-eating problem: consumption `c(t) ≥ 0` with
`k(t) = k(0) − Σ_{s<t} c(s) ≥ 0` for every `t`. -/
def CakeFeasible (k₀ : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ c t) ∧ ∀ T, ∑ t ∈ Finset.range T, c t ≤ k₀

/-- **Acemoglu, Exercise 6.14, MS p. 257 (with the missing hypothesis `u(0) = 0`).** In the
undiscounted cake-eating problem with `u` strictly increasing and strictly concave on
`[0, ∞)`, `u(0) = 0` and `k(0) > 0`, every feasible plan with finite value `Σ u(c(t))` is
strictly beaten by another feasible plan of finite value, so no optimal plan exists. (Splitting
a positive consumption into two halves on consecutive dates gains `2u(c/2) − u(c) > 0` and,
without discounting, delaying the rest costs nothing.) -/
theorem exercise_6_14 {u : ℝ → ℝ} (hmono : StrictMonoOn u (Ici 0))
    (hconc : StrictConcaveOn ℝ (Ici 0) u) (hu0 : u 0 = 0) {k₀ : ℝ} (hk₀ : 0 < k₀) {c : ℕ → ℝ}
    (hc : CakeFeasible k₀ c) {S : ℝ} (hS : HasSum (fun t => u (c t)) S) :
    ∃ c' S', CakeFeasible k₀ c' ∧ HasSum (fun t => u (c' t)) S' ∧ S < S' := by
  by_cases hall : ∀ t, c t = 0
  · -- eat the whole cake at once
    refine ⟨fun t => if t = 0 then k₀ else 0, u k₀, ⟨fun t => ?_, fun T => ?_⟩, ?_, ?_⟩
    · change 0 ≤ (if t = 0 then k₀ else 0)
      split_ifs <;> linarith
    · rcases T with _ | T
      · simp only [Finset.range_zero, Finset.sum_empty]; linarith
      · rw [Finset.sum_range_succ']
        simp
    · have : HasSum (fun t => u (if t = 0 then k₀ else 0)) (u (if 0 = 0 then k₀ else 0)) :=
        hasSum_single 0 fun t ht => by simp [ht, hu0]
      simpa using this
    · have hz : (fun t => u (c t)) = fun _ => 0 := by funext t; rw [hall t, hu0]
      rw [hz] at hS
      rw [hS.unique hasSum_zero]
      have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hk₀.le) hk₀
      rwa [hu0] at this
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    have hct : 0 < c t := lt_of_le_of_ne (hc.1 t) (Ne.symm ht)
    -- a later date with smaller consumption
    have hsum : Summable c := summable_of_sum_range_le hc.1 hc.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hct))
    set s := max N (t + 1)
    have hts : t < s := lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)
    have hcs : c s < c t := hN s (le_max_left _ _)
    set m := (c t + c s) / 2
    set c' := Function.update (Function.update c t m) s m
    have hc't : c' t = m := by
      simp only [c', Function.update_of_ne hts.ne, Function.update_self]
    have hc's : c' s = m := by simp only [c', Function.update_self]
    have hc'o : ∀ i, i ≠ t → i ≠ s → c' i = c i := fun i h1 h2 => by
      simp only [c', Function.update_of_ne h2, Function.update_of_ne h1]
    have hm0 : 0 ≤ m := by have := hc.1 s; simp only [m]; linarith
    have hpart : ∀ T, ∑ i ∈ Finset.range T, c' i = ∑ i ∈ Finset.range T, c i +
        ((if t < T then m - c t else 0) + (if s < T then m - c s else 0)) := by
      intro T
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        by_cases h1 : T = t
        · rw [h1, hc't]
          simp only [lt_irrefl, ↓reduceIte, show ¬ s < t by omega, show t < t + 1 by omega,
            show ¬ s < t + 1 by omega]
          ring
        by_cases h2 : T = s
        · rw [h2, hc's]
          simp only [lt_irrefl, ↓reduceIte, hts, show t < s + 1 by omega,
            show s < s + 1 by omega]
          ring
        rw [hc'o T h1 h2]
        have e1 : (t < T + 1) ↔ (t < T) := by omega
        have e2 : (s < T + 1) ↔ (s < T) := by omega
        simp only [e1, e2]
        ring
    have hfeas : CakeFeasible k₀ c' := by
      refine ⟨fun i => ?_, fun T => ?_⟩
      · by_cases h1 : i = t
        · rw [h1, hc't]; exact hm0
        by_cases h2 : i = s
        · rw [h2, hc's]; exact hm0
        rw [hc'o i h1 h2]; exact hc.1 i
      · rw [hpart T]
        have := hc.2 T
        have hneg : (if t < T then m - c t else 0) + (if s < T then m - c s else 0) ≤ 0 := by
          have hm : m = (c t + c s) / 2 := rfl
          split_ifs <;> linarith
        linarith
    have hval : HasSum (fun i => u (c' i)) (u m - u (c s) + (u m - u (c t) + S)) := by
      have h1 := hS.update t (u m)
      have h2 := h1.update s (u m)
      have e : (fun i => u (c' i)) = Function.update (Function.update (fun i => u (c i)) t (u m))
          s (u m) := by
        funext i
        by_cases h1 : i = t
        · subst h1; rw [hc't, Function.update_of_ne hts.ne, Function.update_self]
        by_cases h2 : i = s
        · subst h2; rw [hc's, Function.update_self]
        rw [hc'o i h1 h2, Function.update_of_ne h2, Function.update_of_ne h1]
      rw [e]
      convert h2 using 2
      rw [Function.update_of_ne hts.ne']
    refine ⟨c', _, hfeas, hval, ?_⟩
    have hcs0 := hc.1 s
    have := hconc.2 (mem_Ici.2 hcs0) (mem_Ici.2 hct.le) hcs.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * c s + 1 / 2 * c t = m by simp only [m]; ring] at this
    linarith

/-- **Acemoglu, Exercise 6.14, MS p. 257, as printed (without `u(0) = 0`).** For
`u(c) = 2 − e^{−c}`, which is strictly increasing, strictly concave and bounded on `[0, ∞)`, every
feasible plan has partial values `Σ_{t<T} u(c(t)) ≥ T → ∞`: every plan attains the supremum
`+∞`, so "no optimal solution" fails. -/
theorem exercise_6_14_printed_false :
    let u : ℝ → ℝ := fun c => 2 - Real.exp (-c)
    StrictMonoOn u (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) u ∧ (∀ c, 0 ≤ c → 1 ≤ u c ∧ u c ≤ 2) ∧
    ∀ k₀ : ℝ, ∀ c, CakeFeasible k₀ c →
      Tendsto (fun T => ∑ t ∈ Finset.range T, u (c t)) atTop atTop := by
  intro u
  have hb : ∀ c, 0 ≤ c → 1 ≤ u c ∧ u c ≤ 2 := fun c hc => by
    have h1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-c)
    exact ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  refine ⟨fun x _ y _ hxy => ?_, ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb' hab => ?_⟩, hb,
    fun k₀ c hc => ?_⟩
  · simp only [u]
    have := Real.exp_lt_exp.2 (show -y < -x by linarith)
    linarith
  · have h := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y))
      (fun h => hxy (neg_injective h)) ha hb' hab
    simp only [smul_eq_mul, u] at h ⊢
    rw [show a * -x + b * -y = -(a * x + b * y) by ring] at h
    nlinarith
  · refine tendsto_atTop_mono (fun T => ?_) tendsto_natCast_atTop_atTop
    calc (T : ℝ) = ∑ t ∈ Finset.range T, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range T, u (c t) := Finset.sum_le_sum fun t _ => (hb _ (hc.1 t)).1

end Exercise614

end Acemoglu.DynamicProgramming
