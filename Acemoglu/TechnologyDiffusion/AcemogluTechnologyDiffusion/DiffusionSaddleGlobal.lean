/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.DiffusionSaddleBounded
import AcemogluTechnologyDiffusion.DiffusionSaddleLocal

/-! # Global saddle-path stability with technology diffusion (Proposition 18.3), proved

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710,
Exercise 18.8 (2), p. 745, Exercise 18.9 (3), p. 746.

* `diffusionSaddleStatement_global`: for **every** technology growth path `gⱼ(·)` that is
  continuous on `[0, ∞)` with `gⱼ(t) → g`, and from **every** `k(0) > 0`, the non-autonomous
  normalised system has a solution on `[0, ∞)` with `k, c > 0` converging to `(k*, c*)`. The
  primitives are `CassPrimitives` with any utility (only `f`, `ρ − n > (1 − θ)g` and `n + g + δ > 0`
  matter); in particular `f''(k*) = 0` and `θ = 1` are allowed.
* `diffusionSaddle_unique`: the converging path is unique; `diffusionSaddle_existsUnique_c0`:
  there is exactly one initial consumption level from which the path converges to the steady state.
* `diffusionSaddle_from_date`: the same from every date `T ≥ 0` and every `k(T) > 0`; hence
  `diffusionSaddleLocalStatement_general`, the local statement without `f''(k*) < 0`.
* `diffusionSaddleStatement_gap`: the country's own `gⱼ(t) = σ(1/a(t) − 1) + λ`, `a(0) > 0`.
* `proposition_18_3_unconditional` (= Exercise 18.8 (2)), `exercise_18_9_3_unconditional`.
* `diffusionSaddleStatement_false_of_gap_nonpos`: `a(0) > 0` cannot be dropped; for `a(0) ≤ 0`
  no path exists from any `k(0) > 0`.
* `proposition_18_3_unconditional_instance`: Cobb–Douglas and CRRA, with a genuinely
  non-constant `gⱼ(·)`.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans AKMM.ContinuousTime
open scoped NNReal

section DiffusionSaddleGlobal

/-- A function continuous on `[0, ∞)` with a limit, extended by its value at `0`, minus the limit:
continuous, bounded and tending to `0`. -/
theorem gsp_extend {gj : ℝ → ℝ} {g : ℝ} (hc : ContinuousOn gj (Ici 0))
    (hg : Tendsto gj atTop (𝓝 g)) :
    Continuous (fun t => gj (max t 0) - g) ∧ (∃ B, ∀ t, |gj (max t 0) - g| ≤ B) ∧
      Tendsto (fun t => gj (max t 0) - g) atTop (𝓝 0) := by
  have h1 : Continuous fun t => gj (max t 0) - g :=
    (hc.comp_continuous (by fun_prop) fun t => mem_Ici.2 (le_max_right t 0)).sub continuous_const
  have h2 : Tendsto (fun t => gj (max t 0) - g) atTop (𝓝 0) := by
    have : Tendsto (fun t => gj t - g) atTop (𝓝 0) := by simpa using hg.sub_const g
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using by rw [max_eq_left ht]
  refine ⟨h1, ?_, h2⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    h1.continuousOn
  refine ⟨max B 1, fun t => ?_⟩
  rcases le_total T t with h | h
  · have := hT t h
    rw [Real.dist_eq, sub_zero] at this
    exact this.le.trans (le_max_right _ _)
  · have := hB (max t 0) ⟨le_max_right _ _, max_le_max h le_rfl⟩
    rw [Real.norm_eq_abs, max_eq_left (le_max_right t 0)] at this
    exact this.trans (le_max_left _ _)

/-- **Global saddle path of the non-autonomous normalised Ramsey system** (Acemoglu,
Proposition 18.3, MS pp. 709–710): for every `gⱼ(·)` continuous on `[0, ∞)` with `gⱼ(t) → g`,
from every `k(0) > 0` there is an equilibrium path converging to `(k*, c*)`. -/
theorem diffusionSaddleStatement_global {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) :
    diffusionSaddleStatement f θ ρ n δ gj (cassSteady P) (cassSteadyConsumption P) := by
  intro k₀ hk₀
  obtain ⟨h1, ⟨B, hB⟩, h2⟩ := gsp_extend hc hg
  obtain ⟨a, b, Q, k₁, k₂, q₁, q₂, ha, hak, hkb, hqQ, X, hX0, hX, hXS⟩ :=
    gsp_bounded_path P hθ h1 hB h2 hk₀
  have hlim := gsp_converges P hθ h2 ha hak hkb hqQ hX hXS
  have hk : ∀ t, HasDerivAt (fun t => (X t).1) _ t := fun t => (hX t).fst
  have hq : ∀ t, HasDerivAt (fun t => (X t).2) _ t := fun t => (hX t).snd
  refine ⟨fun t => (X t).1, fun t => Real.exp (X t).2, hX0,
    ⟨fun t ht => (ha.trans hak).trans_le (hXS t ht).1.1, fun t _ => Real.exp_pos _,
      fun t ht => ?_, fun t ht => ?_⟩, (continuous_fst.tendsto _).comp hlim, ?_⟩
  · refine (hk t).congr_deriv ?_
    have h3 := hXS t ht
    simp only [gspField]
    rw [gspClamp_of_mem (hak.le.trans h3.1.1) (h3.1.2.trans hkb.le),
      min_eq_left (h3.2.2.trans hqQ.le), max_eq_left ht]
    ring
  · refine (hq t).exp.congr_deriv ?_
    have h3 := hXS t ht.le
    simp only [gspField]
    rw [gspClamp_of_mem (hak.le.trans h3.1.1) (h3.1.2.trans hkb.le), max_eq_left ht.le]
    field_simp
    ring
  · have := (Real.continuous_exp.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
    rwa [Real.exp_log (cassSteadyConsumption_pos P)] at this

/-! ### Uniqueness of the converging path -/

/-- Along an equilibrium path `c = e^q` on `[0, ∞)` with `q` differentiable everywhere: the Euler
equation, required only for `t > 0`, and the resource constraint at `t = 0` also determine
`c(0)`. -/
theorem gsp_path_log {f U : ℝ → ℝ} {d m θ ρ n δ : ℝ} (P : CassPrimitives f U d m)
    {gj k c : ℝ → ℝ} (hgj : ContinuousOn gj (Ici 0))
    (hp : diffusionRamseyPath f θ ρ n δ gj k c) :
    ∃ q : ℝ → ℝ, (∀ t, 0 ≤ t → c t = Real.exp (q t)) ∧
      ∀ t, HasDerivAt q ((deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0)) t := by
  obtain ⟨hk0, hc0, hk, hc⟩ := hp
  have hmx : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right t 0)
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (hk t ht).continuousAt.continuousWithinAt
  have hkm : Continuous fun t => k (max t 0) := hkc.comp_continuous (by fun_prop) hmx
  have hgm : Continuous fun t => gj (max t 0) := hgj.comp_continuous (by fun_prop) hmx
  have hf'm : Continuous fun t => deriv f (k (max t 0)) :=
    P.f_prime_cont.comp_continuous hkm fun t => mem_Ioi.2 (hk0 _ (hmx t))
  have hAc : Continuous fun t => (deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0) :=
    (((hf'm.sub continuous_const).sub continuous_const).div_const θ).sub hgm
  set A : ℝ → ℝ := fun t => (deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0)
  set q : ℝ → ℝ := fun t => Real.log (c 1) + ∫ s in (1 : ℝ)..t, A s
  have hq : ∀ t, HasDerivAt q (A t) t := fun t =>
    (hAc.integral_hasStrictDerivAt 1 t).hasDerivAt.const_add _
  have hq1 : q 1 = Real.log (c 1) := by simp [q]
  -- the difference is constant for `t > 0`
  have hD : ∀ t, 0 < t → HasDerivAt (fun t => Real.log (c t) - q t) 0 t := fun t ht => by
    refine (((hc t ht).log (hc0 t ht.le).ne').sub (hq t)).congr_deriv ?_
    simp only [A]
    rw [max_eq_left ht.le, mul_div_cancel_left₀ _ (hc0 t ht.le).ne', sub_self]
  have hconst : ∀ s t, 0 < s → s ≤ t →
      Real.log (c t) - q t = Real.log (c s) - q s := fun s t hs hst => by
    have a1 := gsp_growth_on (C := 0) (fun u hu _ => hD u (hs.trans_le hu)) hst
      fun _ _ _ => le_rfl
    have a2 := gsp_growth_on (C := 0) (fun u hu _ => (hD u (hs.trans_le hu)).fun_neg) hst
      fun _ _ _ => by simp
    linarith
  have hpos : ∀ t, 0 < t → c t = Real.exp (q t) := fun t ht => by
    have : Real.log (c t) = q t := by
      rcases le_total t 1 with h | h
      · have := hconst t 1 ht h
        rw [hq1] at this; linarith
      · have := hconst 1 t one_pos h
        rw [hq1] at this; linarith
    rw [← this, Real.exp_log (hc0 t ht.le)]
  refine ⟨q, fun t ht => ?_, hq⟩
  rcases ht.lt_or_eq with h | h
  · exact hpos t h
  subst h
  -- at `0`: `k̇(0)` is the limit of `k̇(t)`
  have hfk : ContinuousWithinAt (fun t => f (k t)) (Ioi 0) 0 :=
    ((P.f_diff _ (hk0 0 le_rfl)).continuousAt.comp (hk 0 le_rfl).continuousAt).continuousWithinAt
  have hlim : Tendsto (fun t => f (k t) - Real.exp (q t) - (n + gj t + δ) * k t) (𝓝[>] 0)
      (𝓝 (f (k 0) - Real.exp (q 0) - (n + gj 0 + δ) * k 0)) := by
    have h1 : Tendsto (fun t => Real.exp (q t)) (𝓝[>] 0) (𝓝 (Real.exp (q 0))) :=
      (hq 0).continuousAt.rexp.continuousWithinAt
    have h2 : Tendsto gj (𝓝[>] 0) (𝓝 (gj 0)) :=
      (hgj 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    have h3 : Tendsto k (𝓝[>] 0) (𝓝 (k 0)) := (hk 0 le_rfl).continuousAt.continuousWithinAt
    exact (hfk.tendsto.sub h1).sub (((h2.const_add n).add_const δ).mul h3)
  have hder := hasDerivWithinAt_Ici_of_tendsto_deriv (f := k) (s := Ioi 0) (a := 0)
    (fun t ht => (hk t (mem_Ioi.1 ht).le).differentiableAt.differentiableWithinAt)
    (hk 0 le_rfl).continuousAt.continuousWithinAt self_mem_nhdsWithin
    (hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [(hk t (mem_Ioi.1 ht).le).deriv, hpos t ht]))
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hder (hk 0 le_rfl).hasDerivWithinAt
  linarith

/-- Two equilibrium paths from the same `k(0)`: the one with higher initial consumption keeps
consumption higher by at least a fixed factor, so they cannot both have the same positive
consumption limit. -/
theorem gsp_unique_aux {f U : ℝ → ℝ} {d m θ ρ n δ g cs : ℝ} (P : CassPrimitives f U d m)
    (hθ : 0 < θ) {gj k₁ c₁ k₂ c₂ q₁ q₂ : ℝ → ℝ} (hgj : ContinuousOn gj (Ici 0))
    (hg : Tendsto gj atTop (𝓝 g)) (hp₁ : diffusionRamseyPath f θ ρ n δ gj k₁ c₁)
    (hp₂ : diffusionRamseyPath f θ ρ n δ gj k₂ c₂)
    (hc₁ : ∀ t, 0 ≤ t → c₁ t = Real.exp (q₁ t)) (hc₂ : ∀ t, 0 ≤ t → c₂ t = Real.exp (q₂ t))
    (hq₁ : ∀ t, HasDerivAt q₁ ((deriv f (k₁ (max t 0)) - δ - ρ) / θ - gj (max t 0)) t)
    (hq₂ : ∀ t, HasDerivAt q₂ ((deriv f (k₂ (max t 0)) - δ - ρ) / θ - gj (max t 0)) t)
    (h0 : k₁ 0 = k₂ 0) (hcs : 0 < cs) (hl₁ : Tendsto c₁ atTop (𝓝 cs))
    (hl₂ : Tendsto c₂ atTop (𝓝 cs)) : q₁ 0 ≤ q₂ 0 := by
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨-, ⟨B, hB⟩, -⟩ := gsp_extend hgj hg
  have hw0 := (hp₂.2.2.1 0 le_rfl).fun_sub (hp₁.2.2.1 0 le_rfl)
  have hw0pos : 0 < f (k₂ 0) - c₂ 0 - (n + gj 0 + δ) * k₂ 0 -
      (f (k₁ 0) - c₁ 0 - (n + gj 0 + δ) * k₁ 0) := by
    rw [h0, hc₁ 0 le_rfl, hc₂ 0 le_rfl]
    linarith [Real.exp_lt_exp.2 hlt]
  -- shortly after `0` capital is strictly lower and consumption strictly higher
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ : ∃ s, (0 < k₂ s - k₁ s ∧ 0 < q₁ s - q₂ s) ∧ 0 < s := by
    have e1 := ((hasDerivAt_iff_tendsto_slope.1 hw0).mono_left
      (nhdsGT_le_nhdsNE 0)).eventually (lt_mem_nhds hw0pos)
    have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < q₁ s - q₂ s :=
      (((hq₁ 0).continuousAt.sub (hq₂ 0).continuousAt).eventually
        (lt_mem_nhds (by simpa using hlt))).filter_mono nhdsWithin_le_nhds
    refine ((e1.and e2).and self_mem_nhdsWithin).exists.imp fun s hs => ?_
    have hs0 : 0 < s := hs.2
    refine ⟨⟨?_, hs.1.2⟩, hs0⟩
    have h3 := hs.1.1
    rw [slope_def_field, h0, sub_self, sub_zero, sub_zero] at h3
    exact (div_pos_iff_of_pos_right hs0).1 h3
  have hpers : ∀ t, s ≤ t → 0 < k₂ t - k₁ t ∧ q₁ s - q₂ s ≤ q₁ t - q₂ t := fun t ht =>
    gsp_persist (w := fun t => k₂ t - k₁ t) (z := fun t => q₁ t - q₂ t) (M := n + g + δ + B)
      (fun u hu => (hp₂.2.2.1 u (hs0.le.trans hu)).fun_sub (hp₁.2.2.1 u (hs0.le.trans hu)))
      (fun u _ => (hq₁ u).fun_sub (hq₂ u))
      (fun u hu hw => by
        have hu0 := hs0.le.trans hu
        rw [max_eq_left hu0]
        have := gsp_deriv_anti_le P (hp₁.1 u hu0) (by linarith : k₁ u ≤ k₂ u)
        have : (deriv f (k₂ u) - δ - ρ) / θ ≤ (deriv f (k₁ u) - δ - ρ) / θ :=
          div_le_div_of_nonneg_right (by linarith) hθ.le
        linarith)
      (fun u hu hw hz => by
        have hu0 := hs0.le.trans hu
        have a1 := gsp_f_mono P (hp₁.1 u hu0) (by linarith : k₁ u ≤ k₂ u)
        have a2 := Real.exp_le_exp.2 (by linarith : q₂ u ≤ q₁ u)
        have a3 := (abs_le.1 (hB u)).2
        rw [max_eq_left hu0] at a3
        have a4 := mul_le_mul_of_nonneg_right
          (by linarith : n + gj u + δ ≤ n + g + δ + B) hw
        rw [hc₁ u hu0, hc₂ u hu0]
        linarith) hs1 hs2.le ht
  -- so `c₁ ≥ e^{z(s)} c₂` for ever
  have hle : cs * Real.exp (q₁ s - q₂ s) ≤ cs := by
    refine le_of_tendsto_of_tendsto (hl₂.mul_const _) hl₁ ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [hc₁ t (hs0.le.trans ht), hc₂ t (hs0.le.trans ht), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(hpers t ht).2])
  have := Real.one_lt_exp_iff.2 hs2
  nlinarith

/-- **Uniqueness of the saddle path** (Acemoglu, Proposition 18.3, MS pp. 709–710): two
equilibrium paths from the same `k(0)` whose consumption converges to the same positive limit
coincide for all `t ≥ 0`. -/
theorem diffusionSaddle_unique {f U : ℝ → ℝ} {d m θ ρ n δ g cs : ℝ} (P : CassPrimitives f U d m)
    (hθ : 0 < θ) {gj k₁ c₁ k₂ c₂ : ℝ → ℝ} (hgj : ContinuousOn gj (Ici 0))
    (hg : Tendsto gj atTop (𝓝 g)) (hp₁ : diffusionRamseyPath f θ ρ n δ gj k₁ c₁)
    (hp₂ : diffusionRamseyPath f θ ρ n δ gj k₂ c₂) (h0 : k₁ 0 = k₂ 0) (hcs : 0 < cs)
    (hl₁ : Tendsto c₁ atTop (𝓝 cs)) (hl₂ : Tendsto c₂ atTop (𝓝 cs)) :
    ∀ t, 0 ≤ t → k₁ t = k₂ t ∧ c₁ t = c₂ t := by
  obtain ⟨q₁, hc₁, hq₁⟩ := gsp_path_log P hgj hp₁
  obtain ⟨q₂, hc₂, hq₂⟩ := gsp_path_log P hgj hp₂
  have hq0 : q₁ 0 = q₂ 0 := le_antisymm
    (gsp_unique_aux P hθ hgj hg hp₁ hp₂ hc₁ hc₂ hq₁ hq₂ h0 hcs hl₁ hl₂)
    (gsp_unique_aux P hθ hgj hg hp₂ hp₁ hc₂ hc₁ hq₂ hq₁ h0.symm hcs hl₂ hl₁)
  intro T hT
  obtain ⟨-, ⟨B, hB⟩, -⟩ := gsp_extend hgj hg
  -- compact ranges on `[0, T]`
  have hkc : ∀ {k c : ℝ → ℝ}, diffusionRamseyPath f θ ρ n δ gj k c →
      ContinuousOn k (Icc 0 T) := fun hp t ht =>
    (hp.2.2.1 t ht.1).continuousAt.continuousWithinAt
  have hqc : ∀ {q q' : ℝ → ℝ}, (∀ t, HasDerivAt q (q' t) t) → ContinuousOn q (Icc 0 T) :=
    fun hq t _ => (hq t).continuousAt.continuousWithinAt
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨s₁, hs₁, hm₁⟩ := isCompact_Icc.exists_isMinOn hne (hkc hp₁)
  obtain ⟨s₂, hs₂, hm₂⟩ := isCompact_Icc.exists_isMinOn hne (hkc hp₂)
  obtain ⟨b₁, hb₁⟩ := isCompact_Icc.bddAbove_image (hkc hp₁)
  obtain ⟨b₂, hb₂⟩ := isCompact_Icc.bddAbove_image (hkc hp₂)
  obtain ⟨Q₁, hQ₁⟩ := isCompact_Icc.bddAbove_image (hqc hq₁)
  obtain ⟨Q₂, hQ₂⟩ := isCompact_Icc.bddAbove_image (hqc hq₂)
  set a := min (k₁ s₁) (k₂ s₂)
  set b := max b₁ b₂
  set Q := max Q₁ Q₂
  have ha : 0 < a := lt_min (hp₁.1 _ hs₁.1) (hp₂.1 _ hs₂.1)
  have hab : a ≤ b := (min_le_left _ _).trans
    ((hb₁ (mem_image_of_mem _ hs₁)).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ := gspField_lipschitz P (θ := θ) (r := ρ + δ + θ * g) (a := a) (b := b)
    (Q := Q) hθ ha hab hB
  -- both paths solve the truncated system for the depreciation constant `n + g + δ`
  have hpair : ∀ {k c q : ℝ → ℝ}, diffusionRamseyPath f θ ρ n δ gj k c →
      (∀ t, 0 ≤ t → c t = Real.exp (q t)) →
      (∀ t, HasDerivAt q ((deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0)) t) →
      (∀ t ∈ Icc 0 T, a ≤ k t ∧ k t ≤ b ∧ q t ≤ Q) → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun t => (k t, q t)) (gspField f θ m (ρ + δ + θ * g) a b Q
        (fun t => gj (max t 0) - g) (k t, q t) t + ((m - (n + g + δ)) * k t, 0)) t := by
    intro k c q hp hc hq hbd t ht
    obtain ⟨h1, h2, h3⟩ := hbd t ht
    refine ((hp.2.2.1 t ht.1).prodMk (hq t)).congr_deriv ?_
    simp only [gspField, gspClamp_of_mem h1 h2, min_eq_left h3, max_eq_left ht.1, hc t ht.1]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; ring
    · simp only [Prod.snd_add]; field_simp; ring
  have hE : LipschitzWith (Real.toNNReal |m - (n + g + δ)|)
      fun x : ℝ × ℝ => ((m - (n + g + δ)) * x.1, (0 : ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.dist_eq]; exact le_max_left _ _
    · simp only [dist_self]
      exact mul_nonneg (abs_nonneg _) dist_nonneg
  have h1 := hpair hp₁ hc₁ hq₁ fun t ht => ⟨(min_le_left _ _).trans (hm₁ ht),
    (hb₁ (mem_image_of_mem _ ht)).trans (le_max_left _ _),
    (hQ₁ (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
  have h2 := hpair hp₂ hc₂ hq₂ fun t ht => ⟨(min_le_right _ _).trans (hm₂ ht),
    (hb₂ (mem_image_of_mem _ ht)).trans (le_max_right _ _),
    (hQ₂ (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩
  have heq := ODE_solution_unique (v := fun t x => gspField f θ m (ρ + δ + θ * g) a b Q
      (fun t => gj (max t 0) - g) x t + ((m - (n + g + δ)) * x.1, 0))
    (fun t => (hK t).add hE) (a := 0) (b := T)
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h2 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by rw [h0, hq0])
    ⟨hT, le_rfl⟩
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  simp only at e1 e2
  exact ⟨e1, by rw [hc₁ T hT, hc₂ T hT, e2]⟩

/-- Saddle-path stability in the textbook form (Acemoglu, Proposition 18.3): for every
`k(0) > 0` there is exactly one initial consumption level `c(0)` from which an equilibrium path
converges to the steady state `(k*, c*)`. -/
theorem diffusionSaddle_existsUnique_c0 {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃! c₀ : ℝ, ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ c 0 = c₀ ∧ diffusionRamseyPath f θ ρ n δ gj k c ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) := by
  obtain ⟨k, c, h0, hp, hk, hcl⟩ := diffusionSaddleStatement_global hθ P hc hg k₀ hk₀
  refine ⟨c 0, ⟨k, c, h0, rfl, hp, hk, hcl⟩, ?_⟩
  rintro c₀ ⟨k', c', h0', rfl, hp', -, hcl'⟩
  exact (diffusionSaddle_unique P hθ hc hg hp' hp (h0'.trans h0.symm)
    (cassSteadyConsumption_pos P) hcl' hcl 0 le_rfl).2

/-- The saddle path started at any date `T ≥ 0` from any `k(T) > 0`, with both equations holding
on all of `[T, ∞)`. -/
theorem diffusionSaddle_from_date {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) {T kT : ℝ} (hT : 0 ≤ T)
    (hkT : 0 < kT) :
    ∃ k c : ℝ → ℝ, k T = kT ∧
      (∀ t, T ≤ t → 0 < k t ∧ 0 < c t ∧
        HasDerivAt k (f (k t) - c t - (n + gj t + δ) * k t) t ∧
        HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) t) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧
      Tendsto c atTop (𝓝 (cassSteadyConsumption P)) := by
  have hc' : ContinuousOn (fun t => gj (t + T)) (Ici 0) :=
    hc.comp (by fun_prop) fun t ht => mem_Ici.2 (by linarith [mem_Ici.1 ht])
  have hg' : Tendsto (fun t => gj (t + T)) atTop (𝓝 g) :=
    hg.comp (tendsto_atTop_add_const_right atTop T tendsto_id)
  obtain ⟨k, c, h0, hp, hk, hcl⟩ := diffusionSaddleStatement_global hθ P hc' hg' kT hkT
  obtain ⟨q, hq, hqd⟩ := gsp_path_log P hc' hp
  have hsh : Tendsto (fun t : ℝ => t - T) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  refine ⟨fun t => k (t - T), fun t => Real.exp (q (t - T)), by simpa using h0, fun t ht => ?_,
    hk.comp hsh, ?_⟩
  · have ht0 : 0 ≤ t - T := by linarith
    refine ⟨hp.1 _ ht0, Real.exp_pos _, ?_, ?_⟩
    · have h1 := (hp.2.2.1 _ ht0).comp_sub_const t T
      beta_reduce at h1
      rw [hq _ ht0, sub_add_cancel] at h1
      exact h1
    · have h1 := ((hqd (t - T)).comp_sub_const t T).exp
      rw [max_eq_left ht0, sub_add_cancel] at h1
      exact h1
  · refine (hcl.comp hsh).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht using hq _ (by linarith)

/-- The local statement of `DiffusionSaddleLocal` for every `gⱼ(·)` continuous on `[0, ∞)` with
`gⱼ(t) → g`, and without the hypothesis `f''(k*) < 0` used there. -/
theorem diffusionSaddleLocalStatement_general {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) :
    diffusionSaddleLocalStatement f θ ρ n δ gj (cassSteady P) (cassSteadyConsumption P) := by
  have hks := (cassSteady_spec P).1
  refine ⟨0, cassSteady P / 2, by positivity, fun T hT kT hkT => ?_⟩
  exact diffusionSaddle_from_date hθ P hc hg hT (by linarith [(abs_le.1 hkT).1])

/-! ### The country's own technology growth path -/

/-- `diffusionSaddleStatement` for the diffusion model's own `gⱼ(t) = σ(1/a(t) − 1) + λ` with
`a(0) > 0`. -/
theorem diffusionSaddleStatement_gap {f U : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hβ : 0 < σ + g - lam) (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : 0 < a 0) :
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  refine diffusionSaddleStatement_global hθ P (fun t ht => ?_) (diffusion_growth_tendsto hσ hβ ha)
  have hne : a t ≠ 0 := (diffusion_gap_bounds hσ hβ ha ha0 ht).2.2.ne'
  have : ContinuousAt (fun t => diffusionTechGrowth σ lam (a t)) t := by
    unfold diffusionTechGrowth
    exact (((continuousAt_const.div (ha t).continuousAt hne).sub continuousAt_const).const_mul
      σ).add continuousAt_const
  exact this.continuousWithinAt

/-- Acemoglu, Proposition 18.3, MS pp. 709–710 (= Exercise 18.8 (2), p. 745), **with no
saddle-path hypothesis**: `proposition_18_3` with `diffusionSaddleStatement` discharged. The only
addition to its hypotheses is `a(0) > 0` (the book's `Aⱼ(0) > 0`). -/
theorem proposition_18_3_unconditional {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hlam : lam < g) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : 0 < a 0) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧ 0 < cassSteadyConsumption P ∧
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
    (∀ k c : ℝ → ℝ, ∀ kbar cbar : ℝ,
      diffusionRamseyPath f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) k c →
      Tendsto k atTop (𝓝 kbar) → Tendsto c atTop (𝓝 cbar) → 0 < kbar → 0 < cbar →
      kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) :=
  proposition_18_3 hσ hlam hθ P ha
    (diffusionSaddleStatement_gap hσ (by linarith) hθ P ha ha0)

/-- Acemoglu, Exercise 18.9 (3), MS p. 746, with no saddle-path hypothesis: with country-specific
`ρⱼ, nⱼ, σⱼ, λⱼ` and `aⱼ(0) > 0`, every country has a saddle path to its own `(kⱼ*, cⱼ*)` from
every `kⱼ(0) > 0`. -/
theorem exercise_18_9_3_unconditional {ι : Type*} {f : ℝ → ℝ} {θ δ g : ℝ} (ρ n σ lam : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (hβ : ∀ j, 0 < σ j + g - lam j) (hθ : 0 < θ)
    (P : ∀ j, CassPrimitives f (crraUtility θ) (ρ j - n j - (1 - θ) * g) (n j + g + δ))
    (a : ι → ℝ → ℝ) (ha : ∀ j t, HasDerivAt (a j) (σ j - (σ j + g - lam j) * a j t) t)
    (ha0 : ∀ j, 0 < a j 0) (j : ι) :
    diffusionSaddleStatement f θ (ρ j) (n j) δ
      (fun t => diffusionTechGrowth (σ j) (lam j) (a j t)) (cassSteady (P j))
      (cassSteadyConsumption (P j)) :=
  diffusionSaddleStatement_gap (hσ j) (hβ j) hθ (P j) (ha j) (ha0 j)

/-! ### `a(0) > 0` is needed -/

/-- With `a(0) ≤ 0` (excluded in the book, where `a = Aⱼ/A > 0`) the growth rate
`σ(1/a − 1) + λ` is singular at the date where `a = 0`, and there is no equilibrium path from any
`k(0) > 0`, so `diffusionSaddleStatement` is false whatever the target. -/
theorem diffusionSaddleStatement_false_of_gap_nonpos {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ}
    (hσ : 0 < σ) (hβ : 0 < σ + g - lam) (hfd : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hfd' : ContinuousOn (deriv f) (Ioi 0)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : a 0 ≤ 0) (ks cs : ℝ) :
    ¬ diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) ks cs := by
  intro hS
  obtain ⟨k, c, -, ⟨hk0, hc0, hk, hc⟩, -, -⟩ := hS 1 one_pos
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (hk t ht).continuousAt.continuousWithinAt
  -- while `a ≤ 0`, `a` grows at least at rate `σ`
  have hform := diffusion_gap_closed_form hβ ha
  have has : 0 < diffusionGapStar σ g lam := diffusionGapStar_pos hσ hβ
  have hasσ : (σ + g - lam) * diffusionGapStar σ g lam = σ := by
    unfold diffusionGapStar; field_simp
  have hmono : ∀ s t, s ≤ t → a s ≤ a t := fun s t hst => by
    rw [hform s, hform t]
    unfold diffusionGapPath
    have : Real.exp (-(σ + g - lam) * t) ≤ Real.exp (-(σ + g - lam) * s) :=
      Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  rcases ha0.lt_or_eq with hneg | hzero
  · -- `a` crosses zero at some `t₀ > 0`, where `ca → 0`; but `ca` cannot vanish
    obtain ⟨T, hT1, hT2⟩ := ((diffusion_gap_tendsto hβ ha).eventually (lt_mem_nhds has)).and
      (eventually_ge_atTop 0) |>.exists
    obtain ⟨t₀, ht0, -, hat, hlt⟩ := gsp_first_zero (w := fun t => -a t) hT2 hac.neg
      (by linarith) (by linarith)
    have hat0 : a t₀ = 0 := by linarith
    have hsub : Icc (t₀ / 2) t₀ ⊆ Ici 0 := fun t ht => mem_Ici.2 (by linarith [ht.1])
    have hEc : ContinuousOn (fun t => (deriv f (k t) - δ - ρ) / θ - g) (Icc (t₀ / 2) t₀) := by
      have : ContinuousOn (fun t => deriv f (k t)) (Icc (t₀ / 2) t₀) :=
        hfd'.comp (hkc.mono hsub) fun t ht => mem_Ioi.2 (hk0 t (hsub ht))
      exact (((this.sub continuousOn_const).sub continuousOn_const).div_const θ).sub
        continuousOn_const
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hEc
    have hy : ∀ t, t₀ / 2 ≤ t → t < t₀ → HasDerivAt (fun t => -(a t * c t) * Real.exp (M * t))
        (-(a t * c t) * (((deriv f (k t) - δ - ρ) / θ - g) + M) * Real.exp (M * t)) t := by
      intro t h1 h2
      have hane : a t ≠ 0 := by have := hlt t (by linarith) h2; linarith [this] |> ne_of_lt
      have hE : HasDerivAt (fun t => Real.exp (M * t)) (Real.exp (M * t) * M) t := by
        simpa using ((hasDerivAt_id t).const_mul M).exp
      refine ((((ha t).mul (hc t (by linarith))).neg).mul hE).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.mul_apply, diffusionTechGrowth]
      field_simp
      ring
    have hmonoOn : MonotoneOn (fun t => -(a t * c t) * Real.exp (M * t)) (Icc (t₀ / 2) t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => ?_) ?_ ?_
      · have h1 : ContinuousAt c t := (hc t (by linarith [ht.1])).continuousAt
        exact ((hac.continuousAt.mul h1).neg.mul (by fun_prop)).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hy t ht.1.le ht.2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hy t ht.1.le ht.2).deriv]
        have h1 := hlt t (by linarith [ht.1]) ht.2
        have h2 := hc0 t (by linarith [ht.1])
        have h3 := (abs_le.1 (hM t ⟨ht.1.le, ht.2.le⟩)).1
        have h4 : 0 ≤ -(a t * c t) := by nlinarith
        exact mul_nonneg (mul_nonneg h4 (by linarith)) (Real.exp_pos _).le
    have := hmonoOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t₀ / 2 ≤ t₀)
    simp only [hat0, zero_mul, neg_zero] at this
    have h1 := hlt (t₀ / 2) (by linarith) (by linarith)
    have h2 := hc0 (t₀ / 2) (by linarith)
    have h3 : 0 < -(a (t₀ / 2) * c (t₀ / 2)) * Real.exp (M * (t₀ / 2)) := by
      refine mul_pos ?_ (Real.exp_pos _)
      nlinarith
    linarith
  · -- `a(0) = 0`: `(ak)˙ = a(f(k) − c − (n + g + δ)k) ≤ C a(t)`, so `k(t) ≤ Ct`
    have hapos : ∀ t, 0 < t → 0 < a t := fun t ht => by
      rw [hform t, hzero]
      unfold diffusionGapPath
      have : Real.exp (-(σ + g - lam) * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      nlinarith
    have hsub : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun t ht => ht.1
    have hfk : ContinuousOn (fun t => f (k t) - (n + g + δ) * k t) (Icc 0 1) := by
      have : ContinuousOn (fun t => f (k t)) (Icc (0 : ℝ) 1) := fun t ht =>
        ((hfd _ (hk0 t ht.1)).continuousAt.comp (hk t ht.1).continuousAt).continuousWithinAt
      exact this.sub (continuousOn_const.mul (hkc.mono hsub))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfk
    have hbd : ∀ t, 0 < t → t ≤ 1 → k t ≤ C * t := fun t ht ht1 => by
      have hd : ∀ s, 0 < s → HasDerivAt (fun s => a s * k s)
          (a s * (f (k s) - c s - (n + g + δ) * k s)) s := fun s hs => by
        have hane := (hapos s hs).ne'
        refine ((ha s).mul (hk s hs.le)).congr_deriv ?_
        simp only [diffusionTechGrowth]
        field_simp
        ring
      have := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f := fun s => a s * k s)
        (C := a t * C) (fun s hs => (hac.continuousAt.mul
          (hk s hs.1).continuousAt).continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hd s hs.1).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hd s hs.1).deriv]
          have h1 := (abs_le.1 (hC s ⟨hs.1.le, hs.2.le.trans ht1⟩)).2
          have h2 := hc0 s hs.1.le
          have h3 := hapos s hs.1
          have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
          calc _ ≤ a s * C := mul_le_mul_of_nonneg_left (by linarith) h3.le
            _ ≤ a t * C := mul_le_mul_of_nonneg_right (hmono s t hs.2.le) hC0)
        0 ⟨le_rfl, ht.le⟩ t ⟨ht.le, le_rfl⟩ ht.le
      simp only [hzero, zero_mul, sub_zero] at this
      rw [mul_assoc] at this
      exact le_of_mul_le_mul_left this (hapos t ht)
    have hl : k 0 ≤ C * 0 := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
        ((hk 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((show Continuous fun t : ℝ => C * t by fun_prop).tendsto 0 |>.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hbd t ht.1 ht.2
    linarith [hk0 0 le_rfl]

/-! ### Non-vacuity -/

/-- A country that does not start at its steady-state gap has a genuinely non-constant
technology growth rate `gⱼ(·)`: `gⱼ(0) ≠ g`, although `gⱼ(t) → g`. -/
theorem diffusionTechGrowth_gapPath_ne {σ g lam a0 : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam)
    (ha0 : 0 < a0) (hne : a0 ≠ diffusionGapStar σ g lam) :
    diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 0) ≠ g := by
  rw [(diffusionGapPath_solves hβ a0).1]
  intro h
  rw [← diffusionTechGrowth_star (g := g) (lam := lam) hσ] at h
  exact hne ((diffusion_growth_strictAnti hσ).injOn (mem_Ioi.2 ha0)
    (mem_Ioi.2 (diffusionGapStar_pos hσ hβ)) h)

/-- Non-vacuity of the unconditional Proposition 18.3 with a non-constant `gⱼ(·)`: Cobb–Douglas
`f(k) = k^α`, CRRA utility and the gap path from any `a(0) > 0`, `a(0) ≠ a*`. The growth rate is
not constant, and from every `k(0) > 0` there is a path converging to `(k*, c*)`. -/
theorem proposition_18_3_unconditional_instance {α θ ρ n δ σ g lam a0 : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hd : ρ - n > (1 - θ) * g) (hm : 0 < n + g + δ)
    (hσ : 0 < σ) (hβ : 0 < σ + g - lam) (ha0 : 0 < a0) (hne : a0 ≠ diffusionGapStar σ g lam) :
    (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 s) ≠
        diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 t)) ∧
    diffusionSaddleStatement (fun k : ℝ => k ^ α) θ ρ n δ
      (fun t => diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 t))
      (cassSteady (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm))
      (cassSteadyConsumption (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm)) := by
  obtain ⟨h0, hsol⟩ := diffusionGapPath_solves hβ a0
  refine ⟨?_, diffusionSaddleStatement_gap hσ hβ hθ _ hsol (by rw [h0]; exact ha0)⟩
  by_contra hcon
  push Not at hcon
  refine diffusionTechGrowth_gapPath_ne hσ hβ ha0 hne ?_
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (diffusion_growth_tendsto hσ hβ hsol)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hcon 0 t le_rfl ht

/-- Concrete numbers satisfying every hypothesis of the instance: `α = 1/2`, `θ = 2`, `ρ = 1/20`,
`n = 0`, `δ = 1/20`, `σ = 1/10`, `g = 1/50`, `λ = 0`, `a(0) = 1/2`. -/
theorem proposition_18_3_unconditional_numbers :
    diffusionSaddleStatement (fun k : ℝ => k ^ (1 / 2 : ℝ)) 2 (1 / 20) 0 (1 / 20)
      (fun t => diffusionTechGrowth (1 / 10) 0 (diffusionGapPath (1 / 10) (1 / 50) 0 (1 / 2) t))
      (cassSteady (proposition_18_3_instance (α := 1 / 2) (θ := 2) (ρ := 1 / 20) (n := 0)
        (δ := 1 / 20) (g := 1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)))
      (cassSteadyConsumption (proposition_18_3_instance (α := 1 / 2) (θ := 2) (ρ := 1 / 20)
        (n := 0) (δ := 1 / 20) (g := 1 / 50) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))) :=
  (proposition_18_3_unconditional_instance (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold diffusionGapStar; norm_num)).2

end DiffusionSaddleGlobal

end Acemoglu.TechnologyDiffusion
