/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDevelopmentTraps.UnifiedTrap

/-!
# Convergence of planar cooperative systems (Acemoglu §21.7, Figure 21.12, Exercise 21.19(3))

Proof of the deferred statement `unifiedTrap_CooperativeConvergence` (Hirsch's convergence theorem
for planar cooperative systems; Smith, *Monotone Dynamical Systems*, 1995, Ch. 3), and the
unconditional form of the global part of Exercise 21.19(3).

Route. Along a solution `(k, x)` of `k̇ = F(k, x)`, `ẋ = G(k, x)` with `F, G` of class `C¹`, the
velocity `(v, w) = (F(k, x), G(k, x))` is differentiable by the chain rule and solves the linear
system `v̇ = a v + b w`, `ẇ = c v + d w` with `a = F_k`, `b = F_x ≥ 0`, `c = G_k ≥ 0`, `d = G_x`
evaluated along the orbit (no second derivatives of the path are needed).

* `unifiedTrap_negPartSq_hasDerivAt`: `y ↦ min(y, 0)²` is differentiable with derivative
  `2 min(y, 0)`.
* `unifiedTrap_cooperative_quadrant_invariant`: for a linear system with nonnegative off-diagonal
  coefficients and bounded coefficients, the closed positive quadrant is forward invariant (a
  Gronwall argument on `N = min(v, 0)² + min(w, 0)²`, which satisfies `Ṅ ≤ 4 K N`, `N(s) = 0`).
* `unifiedTrap_cooperative_eventual_sign`: hence each of `v`, `w` eventually has a constant
  weak sign (enter `{v, w ≥ 0}` or `{v, w ≤ 0}` and stay, or stay in the open mixed quadrants,
  where the intermediate value theorem fixes the signs).
* `unifiedTrap_monotoneOn_bdd_tendsto`, `unifiedTrap_deriv_limit_zero`: eventually monotone
  bounded functions converge; if `f → M` and `f' → L` then `L = 0`.
* `unifiedTrap_CooperativeConvergence_holds`: the deferred statement, exactly as stated.
* `exercise_21_19_3_global_unconditional`: Exercise 21.19(3), second part, and Figure 21.12
  without the hypothesis.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section CooperativeConvergence

/-- The squared negative part `y ↦ min(y, 0)²` has derivative `2 min(y, 0)` everywhere. -/
theorem unifiedTrap_negPartSq_hasDerivAt (y : ℝ) :
    HasDerivAt (fun z : ℝ => (min z 0) ^ 2) (2 * min y 0) y := by
  have hne : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun z : ℝ => (min z 0) ^ 2) (2 * min z 0) z := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have hev : (fun w : ℝ => (min w 0) ^ 2) =ᶠ[𝓝 z] fun w => w ^ 2 := by
        filter_upwards [Iio_mem_nhds h] with w hw
        rw [min_eq_left (le_of_lt hw)]
      rw [min_eq_left h.le]
      have := (hasDerivAt_pow 2 z).congr_of_eventuallyEq hev
      simpa using this
    · have hev : (fun w : ℝ => (min w 0) ^ 2) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h] with w hw
        rw [min_eq_right (le_of_lt hw)]
        ring
      rw [min_eq_right h.le, mul_zero]
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
  rcases eq_or_ne y 0 with h | h
  · subst h
    exact hasDerivAt_of_hasDerivAt_of_ne (fun z hz => hne z hz)
      ((continuous_id.min continuous_const).pow 2).continuousAt
      (continuous_const.mul (continuous_id.min continuous_const)).continuousAt
  · exact hne y h

/-- Forward invariance of the closed positive quadrant for a planar linear cooperative system
`v̇ = a v + b w`, `ẇ = c v + d w` on `[s, ∞)` with `b, c ≥ 0` and coefficients bounded by `K`:
if `v(s), w(s) ≥ 0` then `v(t), w(t) ≥ 0` for all `t ≥ s`. -/
theorem unifiedTrap_cooperative_quadrant_invariant {v w a b c d : ℝ → ℝ} {K s : ℝ}
    (hv : ∀ t, s ≤ t → HasDerivAt v (a t * v t + b t * w t) t)
    (hw : ∀ t, s ≤ t → HasDerivAt w (c t * v t + d t * w t) t)
    (hb : ∀ t, s ≤ t → 0 ≤ b t) (hc : ∀ t, s ≤ t → 0 ≤ c t)
    (hK : ∀ t, s ≤ t → |a t| ≤ K ∧ |b t| ≤ K ∧ |c t| ≤ K ∧ |d t| ≤ K)
    (hv0 : 0 ≤ v s) (hw0 : 0 ≤ w s) : ∀ t, s ≤ t → 0 ≤ v t ∧ 0 ≤ w t := by
  have hN : ∀ t, s ≤ t → HasDerivAt (fun t => (min (v t) 0) ^ 2 + (min (w t) 0) ^ 2)
      (2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t)) t := by
    intro t ht
    have h1 := (unifiedTrap_negPartSq_hasDerivAt (v t)).comp t (hv t ht)
    have h2 := (unifiedTrap_negPartSq_hasDerivAt (w t)).comp t (hw t ht)
    exact h1.add h2
  have hbound : ∀ t, s ≤ t → 2 * min (v t) 0 * (a t * v t + b t * w t) +
      2 * min (w t) 0 * (c t * v t + d t * w t) ≤
        4 * K * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2) := by
    intro t ht
    obtain ⟨ha, hb', hc', hd⟩ := hK t ht
    have hbt := hb t ht
    have hct := hc t ht
    have hm0 : min (v t) 0 ≤ 0 := min_le_right _ _
    have hn0 : min (w t) 0 ≤ 0 := min_le_right _ _
    have hmv : min (v t) 0 * v t = (min (v t) 0) ^ 2 := by
      rcases le_total (v t) 0 with h | h
      · rw [min_eq_left h, sq]
      · rw [min_eq_right h]; ring
    have hnw : min (w t) 0 * w t = (min (w t) 0) ^ 2 := by
      rcases le_total (w t) 0 with h | h
      · rw [min_eq_left h, sq]
      · rw [min_eq_right h]; ring
    have hmw : min (v t) 0 * w t ≤ min (v t) 0 * min (w t) 0 :=
      mul_le_mul_of_nonpos_left (min_le_left _ _) hm0
    have hnv : min (w t) 0 * v t ≤ min (w t) 0 * min (v t) 0 :=
      mul_le_mul_of_nonpos_left (min_le_left _ _) hn0
    have hmn0 : 0 ≤ min (v t) 0 * min (w t) 0 := mul_nonneg_of_nonpos_of_nonpos hm0 hn0
    have hmn : 2 * (min (v t) 0 * min (w t) 0) ≤ (min (v t) 0) ^ 2 + (min (w t) 0) ^ 2 := by
      nlinarith [sq_nonneg (min (v t) 0 - min (w t) 0)]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans ha
    have ha' : a t * (min (v t) 0) ^ 2 ≤ K * (min (v t) 0) ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) (sq_nonneg _)
    have hd' : d t * (min (w t) 0) ^ 2 ≤ K * (min (w t) 0) ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (sq_nonneg _)
    have hb2 : b t * (min (v t) 0 * w t) ≤ K * (min (v t) 0 * min (w t) 0) :=
      (mul_le_mul_of_nonneg_left hmw hbt).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb') hmn0)
    have hc2 : c t * (min (w t) 0 * v t) ≤ K * (min (v t) 0 * min (w t) 0) := by
      have h1 := mul_le_mul_of_nonneg_left hnv hct
      have h2 := mul_le_mul_of_nonneg_right ((le_abs_self (c t)).trans hc') hmn0
      rw [mul_comm (min (w t) 0) (min (v t) 0)] at h1
      exact h1.trans h2
    have hKmn := mul_le_mul_of_nonneg_left hmn hK0
    have e : 2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t) =
        2 * (a t * (min (v t) 0 * v t)) + 2 * (b t * (min (v t) 0 * w t)) +
          2 * (c t * (min (w t) 0 * v t)) + 2 * (d t * (min (w t) 0 * w t)) := by ring
    rw [e, hmv, hnw]
    nlinarith
  have hφ : ∀ t, s ≤ t → HasDerivAt
      (fun t => Real.exp (-(4 * K) * t) * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2))
      (Real.exp (-(4 * K) * t) * ((2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t)) -
          4 * K * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2))) t := by
    intro t ht
    have he := ((hasDerivAt_id' t).const_mul (-(4 * K))).exp
    exact (he.mul (hN t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn
      (fun t => Real.exp (-(4 * K) * t) * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2)) (Ici s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
      (f' := fun t => Real.exp (-(4 * K) * t) * ((2 * min (v t) 0 * (a t * v t + b t * w t) +
        2 * min (w t) 0 * (c t * v t + d t * w t)) -
          4 * K * ((min (v t) 0) ^ 2 + (min (w t) 0) ^ 2))) ?_ ?_ ?_
    · exact fun t ht => (hφ t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hφ t (le_of_lt ht)).hasDerivWithinAt
    · rw [interior_Ici]
      intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hbound t (le_of_lt ht)])
  intro t ht
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [min_eq_right hv0, min_eq_right hw0] at h1
  have hNt : (min (v t) 0) ^ 2 + (min (w t) 0) ^ 2 ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos (Real.exp_pos (-(4 * K) * t)) h
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, mul_zero] at h1
    linarith
  constructor
  · by_contra h
    push Not at h
    have e : min (v t) 0 = v t := min_eq_left h.le
    rw [e] at hNt
    nlinarith [sq_nonneg (min (w t) 0)]
  · by_contra h
    push Not at h
    have e : min (w t) 0 = w t := min_eq_left h.le
    rw [e] at hNt
    nlinarith [sq_nonneg (min (v t) 0)]

/-- For a planar linear cooperative system on `[0, ∞)` with bounded coefficients, each component
eventually has a constant weak sign. -/
theorem unifiedTrap_cooperative_eventual_sign {v w a b c d : ℝ → ℝ} {K : ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (a t * v t + b t * w t) t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (c t * v t + d t * w t) t)
    (hb : ∀ t, 0 ≤ t → 0 ≤ b t) (hc : ∀ t, 0 ≤ t → 0 ≤ c t)
    (hK : ∀ t, 0 ≤ t → |a t| ≤ K ∧ |b t| ≤ K ∧ |c t| ≤ K ∧ |d t| ≤ K) :
    ∃ s, 0 ≤ s ∧ ((∀ t, s ≤ t → 0 ≤ v t) ∨ (∀ t, s ≤ t → v t ≤ 0)) ∧
      ((∀ t, s ≤ t → 0 ≤ w t) ∨ (∀ t, s ≤ t → w t ≤ 0)) := by
  by_cases hpos : ∃ s, 0 ≤ s ∧ 0 ≤ v s ∧ 0 ≤ w s
  · obtain ⟨s, hs, hvs, hws⟩ := hpos
    have := unifiedTrap_cooperative_quadrant_invariant (s := s)
      (fun t ht => hv t (hs.trans ht)) (fun t ht => hw t (hs.trans ht))
      (fun t ht => hb t (hs.trans ht)) (fun t ht => hc t (hs.trans ht))
      (fun t ht => hK t (hs.trans ht)) hvs hws
    exact ⟨s, hs, Or.inl fun t ht => (this t ht).1, Or.inl fun t ht => (this t ht).2⟩
  by_cases hneg : ∃ s, 0 ≤ s ∧ v s ≤ 0 ∧ w s ≤ 0
  · obtain ⟨s, hs, hvs, hws⟩ := hneg
    have := unifiedTrap_cooperative_quadrant_invariant (v := fun t => -v t)
      (w := fun t => -w t) (a := a) (b := b) (c := c) (d := d) (s := s)
      (fun t ht => ((hv t (hs.trans ht)).neg).congr_deriv (by ring))
      (fun t ht => ((hw t (hs.trans ht)).neg).congr_deriv (by ring))
      (fun t ht => hb t (hs.trans ht)) (fun t ht => hc t (hs.trans ht))
      (fun t ht => hK t (hs.trans ht)) (neg_nonneg.2 hvs) (neg_nonneg.2 hws)
    exact ⟨s, hs, Or.inr fun t ht => neg_nonneg.1 (this t ht).1,
      Or.inr fun t ht => neg_nonneg.1 (this t ht).2⟩
  push Not at hpos hneg
  have hv0 : ∀ t, 0 ≤ t → v t ≠ 0 := by
    intro t ht h
    have h1 := hpos t ht h.ge
    have h2 := hneg t ht h.le
    linarith
  have hcont : ContinuousOn v (Ici 0) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hv0 0 le_rfl) with h0 | h0
  · have hall : ∀ t, 0 ≤ t → v t < 0 := by
      intro t ht
      by_contra h
      push Not at h
      obtain ⟨r, hr, hr0⟩ :=
        intermediate_value_Icc ht (hcont.mono Icc_subset_Ici_self) ⟨h0.le, h⟩
      exact hv0 r hr.1 hr0
    exact ⟨0, le_rfl, Or.inr fun t ht => (hall t ht).le,
      Or.inl fun t ht => (hneg t ht (hall t ht).le).le⟩
  · have hall : ∀ t, 0 ≤ t → 0 < v t := by
      intro t ht
      by_contra h
      push Not at h
      obtain ⟨r, hr, hr0⟩ :=
        intermediate_value_Icc' ht (hcont.mono Icc_subset_Ici_self) ⟨h, h0.le⟩
      exact hv0 r hr.1 hr0
    exact ⟨0, le_rfl, Or.inl fun t ht => (hall t ht).le,
      Or.inr fun t ht => (hpos t ht (hall t ht).le).le⟩

/-- A function that is monotone or antitone on `[s, ∞)` and bounded there converges. -/
theorem unifiedTrap_monotoneOn_bdd_tendsto {f : ℝ → ℝ} {s R : ℝ}
    (hm : MonotoneOn f (Ici s) ∨ AntitoneOn f (Ici s)) (hR : ∀ t, s ≤ t → |f t| ≤ R) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  have hev : (fun t => f (max t s)) =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [max_eq_left ht]
  have hgR : ∀ t, |f (max t s)| ≤ R := fun t => hR _ (le_max_right _ _)
  rcases hm with hm | hm
  · have hg : Monotone fun t => f (max t s) := fun p q hpq =>
      hm (mem_Ici.2 (le_max_right p s)) (mem_Ici.2 (le_max_right q s)) (max_le_max hpq le_rfl)
    refine ⟨_, (tendsto_atTop_ciSup hg ⟨R, ?_⟩).congr' hev⟩
    rintro _ ⟨t, rfl⟩
    exact (le_abs_self _).trans (hgR t)
  · have hg : Antitone fun t => f (max t s) := fun p q hpq =>
      hm (mem_Ici.2 (le_max_right p s)) (mem_Ici.2 (le_max_right q s)) (max_le_max hpq le_rfl)
    refine ⟨_, (tendsto_atTop_ciInf hg ⟨-R, ?_⟩).congr' hev⟩
    rintro _ ⟨t, rfl⟩
    have := hgR t
    have := neg_abs_le (f (max t s))
    linarith

/-- If `f` is differentiable on `[0, ∞)`, `f → M` and `f' → L`, then `L ≤ 0`. -/
theorem unifiedTrap_deriv_limit_nonpos {f f' : ℝ → ℝ} {L M : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hf : Tendsto f atTop (𝓝 M))
    (hf' : Tendsto f' atTop (𝓝 L)) : L ≤ 0 := by
  by_contra hL
  push Not at hL
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hf'.eventually (lt_mem_nhds (half_lt_self hL)))
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (lt_add_one M)))
  set T := max (max T1 T2) 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  have hT1T : T1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT2T : T2 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hD : ∀ t, T ≤ t → HasDerivAt (fun t => f t - L / 2 * t) (f' t - L / 2 * 1) t :=
    fun t ht => (hd t (hT0.trans ht)).sub ((hasDerivAt_id' t).const_mul (L / 2))
  have hmono : MonotoneOn (fun t => f t - L / 2 * t) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (f' := fun t => f' t - L / 2 * 1) ?_ ?_ ?_
    · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hD t (le_of_lt ht)).hasDerivWithinAt
    · rw [interior_Ici]
      intro t ht
      have := hT1 t (hT1T.trans (le_of_lt ht))
      linarith
  set A := M + 1 - f T with hA
  have hpos : 0 ≤ 2 * |A| / L := by positivity
  have hTt : T ≤ T + 2 * |A| / L := by linarith
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hTt) hTt
  have hcalc : L / 2 * (T + 2 * |A| / L - T) = |A| := by
    field_simp
    ring
  have h2 := hT2 (T + 2 * |A| / L) (hT2T.trans hTt)
  simp only at h
  nlinarith [le_abs_self A]

/-- If `f` is differentiable on `[0, ∞)`, `f → M` and `f' → L`, then `L = 0`. -/
theorem unifiedTrap_deriv_limit_zero {f f' : ℝ → ℝ} {L M : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hf : Tendsto f atTop (𝓝 M))
    (hf' : Tendsto f' atTop (𝓝 L)) : L = 0 := by
  have h1 := unifiedTrap_deriv_limit_nonpos hd hf hf'
  have h2 := unifiedTrap_deriv_limit_nonpos (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hd t ht).neg) hf.neg hf'.neg
  linarith

/-- A linear functional on `ℝ × ℝ` in coordinates: `L(u, w) = u L(1, 0) + w L(0, 1)`. -/
theorem unifiedTrap_clm_prod_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u w : ℝ) :
    L (u, w) = u * L (1, 0) + w * L (0, 1) := by
  have h : ((u, w) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The coordinates `L(1, 0)`, `L(0, 1)` of a linear functional on `ℝ × ℝ` are bounded by its
operator norm. -/
theorem unifiedTrap_clm_coord_bound (L : ℝ × ℝ →L[ℝ] ℝ) {M : ℝ} (hL : ‖L‖ ≤ M) :
    |L (1, 0)| ≤ M ∧ |L (0, 1)| ≤ M := by
  have h1 := L.le_opNorm ((1 : ℝ), (0 : ℝ))
  have h2 := L.le_opNorm ((0 : ℝ), (1 : ℝ))
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
  rw [n1, mul_one, Real.norm_eq_abs] at h1
  rw [n2, mul_one, Real.norm_eq_abs] at h2
  exact ⟨h1.trans hL, h2.trans hL⟩

/-- Acemoglu, §21.7, MS p. 911 (Figure 21.12): the planar cooperative convergence theorem (Hirsch),
`unifiedTrap_CooperativeConvergence`, proved exactly as stated: for `C¹` vector fields `F, G` on
an open set `U` with `∂F/∂x ≥ 0` and `∂G/∂k ≥ 0`, every solution on `[0, ∞)` whose orbit stays
in a compact subset of `U` converges to an equilibrium in `U`. -/
theorem unifiedTrap_CooperativeConvergence_holds : unifiedTrap_CooperativeConvergence := by
  intro F G U LF LG _ hd hcF hcG hcoop k x hpath hbdd
  obtain ⟨C, hCU, hC, hkx⟩ := hbdd
  obtain ⟨MF, hMF⟩ := hC.exists_bound_of_continuousOn (hcF.mono hCU)
  obtain ⟨MG, hMG⟩ := hC.exists_bound_of_continuousOn (hcG.mono hCU)
  have hmem : ∀ t, 0 ≤ t → (k t, x t) ∈ U := fun t ht => hCU (hkx t ht)
  have hv : ∀ t, 0 ≤ t → HasDerivAt (fun t => F (k t) (x t))
      (LF (k t, x t) (1, 0) * F (k t) (x t) + LF (k t, x t) (0, 1) * G (k t) (x t)) t := by
    intro t ht
    have hp := (hpath t ht).1.prodMk (hpath t ht).2
    have := (hd _ (hmem t ht)).1.comp_hasDerivAt t hp
    rw [unifiedTrap_clm_prod_apply] at this
    exact this.congr_deriv (by ring)
  have hw : ∀ t, 0 ≤ t → HasDerivAt (fun t => G (k t) (x t))
      (LG (k t, x t) (1, 0) * F (k t) (x t) + LG (k t, x t) (0, 1) * G (k t) (x t)) t := by
    intro t ht
    have hp := (hpath t ht).1.prodMk (hpath t ht).2
    have := (hd _ (hmem t ht)).2.comp_hasDerivAt t hp
    rw [unifiedTrap_clm_prod_apply] at this
    exact this.congr_deriv (by ring)
  have hK : ∀ t, 0 ≤ t → |LF (k t, x t) (1, 0)| ≤ max MF MG ∧
      |LF (k t, x t) (0, 1)| ≤ max MF MG ∧ |LG (k t, x t) (1, 0)| ≤ max MF MG ∧
      |LG (k t, x t) (0, 1)| ≤ max MF MG := by
    intro t ht
    have h1 := unifiedTrap_clm_coord_bound (LF (k t, x t))
      ((hMF _ (hkx t ht)).trans (le_max_left MF MG))
    have h2 := unifiedTrap_clm_coord_bound (LG (k t, x t))
      ((hMG _ (hkx t ht)).trans (le_max_right MF MG))
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  obtain ⟨s, hs, hvs, hws⟩ := unifiedTrap_cooperative_eventual_sign hv hw
    (fun t ht => (hcoop _ (hmem t ht)).1) (fun t ht => (hcoop _ (hmem t ht)).2) hK
  have hkm : MonotoneOn k (Ici s) ∨ AntitoneOn k (Ici s) := by
    rcases hvs with h | h
    · left
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (f' := fun t => F (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).1.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).1.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
    · right
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
        (f' := fun t => F (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).1.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).1.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
  have hxm : MonotoneOn x (Ici s) ∨ AntitoneOn x (Ici s) := by
    rcases hws with h | h
    · left
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (f' := fun t => G (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).2.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).2.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
    · right
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
        (f' := fun t => G (k t) (x t)) ?_ ?_ ?_
      · exact fun t ht => (hpath t (hs.trans ht)).2.continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hpath t (hs.trans (le_of_lt ht))).2.hasDerivWithinAt
      · rw [interior_Ici]
        exact fun t ht => h t (le_of_lt ht)
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨L1, hk⟩ := unifiedTrap_monotoneOn_bdd_tendsto (R := R) hkm fun t ht => by
    have := norm_fst_le (k t, x t)
    have := hR _ (hkx t (hs.trans ht))
    rw [← Real.norm_eq_abs]
    linarith
  obtain ⟨L2, hx⟩ := unifiedTrap_monotoneOn_bdd_tendsto (R := R) hxm fun t ht => by
    have := norm_snd_le (k t, x t)
    have := hR _ (hkx t (hs.trans ht))
    rw [← Real.norm_eq_abs]
    linarith
  have hlim : Tendsto (fun t => (k t, x t)) atTop (𝓝 (L1, L2)) := hk.prodMk_nhds hx
  have hpC : (L1, L2) ∈ C := hC.isClosed.mem_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hkx t ht)
  have hpU := hCU hpC
  have hFlim : Tendsto (fun t => F (k t) (x t)) atTop (𝓝 (F L1 L2)) :=
    (hd _ hpU).1.continuousAt.tendsto.comp hlim
  have hGlim : Tendsto (fun t => G (k t) (x t)) atTop (𝓝 (G L1 L2)) :=
    (hd _ hpU).2.continuousAt.tendsto.comp hlim
  exact ⟨(L1, L2), hpU, unifiedTrap_deriv_limit_zero (fun t ht => (hpath t ht).1) hk hFlim,
    unifiedTrap_deriv_limit_zero (fun t ht => (hpath t ht).2) hx hGlim, hk, hx⟩

/-- Acemoglu, Exercise 21.19(3), second part, MS p. 923, and §21.7, MS p. 911 (Figure 21.12),
unconditionally: if (21.66)–(21.67) is cooperative on the open set `U` (`f_x ≥ 0`, `g_k ≥ 0`,
`C¹`) and `(k*, x*)` is its only steady state in `U`, every solution whose orbit stays in a compact
subset of `U` converges to `(k*, x*)`. -/
theorem exercise_21_19_3_global_unconditional
    {f g : ℝ → ℝ → ℝ} {s δ ks xs : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Lf Lg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (hs : 0 ≤ s)
    (hd : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2) (Lf p) p ∧
      HasFDerivAt (fun q : ℝ × ℝ => g q.1 q.2) (Lg p) p)
    (hcf : ContinuousOn Lf U) (hcg : ContinuousOn Lg U)
    (hcoop : ∀ p ∈ U, 0 ≤ Lf p (0, 1) ∧ 0 ≤ Lg p (1, 0))
    (huniq : ∀ p ∈ U, s * f p.1 p.2 - δ * p.1 = 0 → g p.1 p.2 = 0 → p = (ks, xs))
    {k x : ℝ → ℝ}
    (hpath : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) (x t) - δ * k t) t ∧
      HasDerivAt x (g (k t) (x t)) t)
    (hbdd : ∃ C ⊆ U, IsCompact C ∧ ∀ t, 0 ≤ t → (k t, x t) ∈ C) :
    Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) :=
  exercise_21_19_3_global unifiedTrap_CooperativeConvergence_holds hU hs hd hcf hcg hcoop huniq
    hpath hbdd

end CooperativeConvergence

end Acemoglu.DevelopmentTraps
