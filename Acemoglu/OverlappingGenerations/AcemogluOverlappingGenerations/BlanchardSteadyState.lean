/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Steady state of the Blanchard–Yaari economy (Acemoglu §9.8.2)

Acemoglu, (9.50)–(9.51) and Proposition 9.10 (steady-state part), MS pp. 372–373, and
Exercises 9.26–9.27, MS p. 380. Write `m = n − ν + δ`, `A = (ρ + ν)n`. The stationary points of
(9.43) and (9.49) solve `f(k) − mk − c = 0` and `(f'(k) − δ − ρ)c = Ak`.

* `BlanchardTechnology`: a per-capita production function with derivative `f'` strictly
  decreasing, `f'(k) < f(k)/k`, the Inada limits and `f(k)/k → 0`; `blanchard_sqrtTechnology`:
  the instance `f(k) = √k`.
* `blanchard_exists_kmgr`: the modified golden rule `f'(k_mgr) = ρ + δ` has a solution.
* `equation_9_51`: (9.51) has exactly one root in `(0, k_mgr)`; `proposition_9_10_steady_state`:
  there is exactly one steady state `(k*, c*)` with `k*, c* > 0`; `equation_9_50`: `c*/k*`;
  `proposition_9_10_below_mgr`: `f'(k*) > ρ + δ`, i.e. `k* < k_mgr`.
* `equation_9_51_printed_false`: the book's claim that (9.51) alone has a unique positive root
  is false (a second root above `k_mgr`, with `c < 0`, for `f = √k`).
* `blanchard_kmgr_lt_kgold_printed_false`, `blanchard_no_overaccumulation_printed_false`: with
  `ρ < n − ν`, `k_mgr > k_gold` and the steady state has `k* > k_gold` (overaccumulation);
  `blanchard_below_kgold`: the corrected statement under `ρ ≥ n − ν`.
* `exercise_9_26`: at the steady state the Jacobian of (9.43), (9.49) has negative determinant,
  hence one negative and one positive eigenvalue (with eigenvectors).
* `exercise_9_27_n`: `k*` strictly decreases in `n`; `exercise_9_27_nu`: a rise in `ν` raises `k*`
  iff `f'(k*) − δ − ρ > n` (and lowers it iff `< n`) — the sign is ambiguous.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set

section SteadyState

/-- Acemoglu, Assumptions 1–2 as used in §9.8: `f` with derivative `df` on `(0, ∞)`, `df`
continuous and strictly decreasing, `df(k) < f(k)/k` (strict concavity with `f(0) ≥ 0`), the
Inada limits `df(0⁺) = ∞`, `df(∞) = 0`, and `f(k)/k → 0`. -/
structure BlanchardTechnology where
  /-- per-capita production function -/
  f : ℝ → ℝ
  /-- its derivative -/
  df : ℝ → ℝ
  hasDerivAt : ∀ k, 0 < k → HasDerivAt f (df k) k
  df_anti : StrictAntiOn df (Ioi 0)
  df_lt_avg : ∀ k, 0 < k → df k < f k / k
  df_zero : Tendsto df (𝓝[>] 0) atTop
  df_top : Tendsto df atTop (𝓝 0)
  avg_top : Tendsto (fun k => f k / k) atTop (𝓝 0)
  df_cont : ContinuousOn df (Ioi 0)

/-- The left side of (9.51): `f(k)/k − (n − ν + δ) − (ρ + ν)n/(f'(k) − δ − ρ)`. -/
noncomputable def blanchard_steadyGap (T : BlanchardTechnology) (ρ ν n δ k : ℝ) : ℝ :=
  T.f k / k - (n - ν + δ) - (ρ + ν) * n / (T.df k - δ - ρ)

/-- `f(k)/k` is strictly decreasing on `(0, ∞)`. -/
theorem blanchard_avg_strictAnti (T : BlanchardTechnology) :
    StrictAntiOn (fun k => T.f k / k) (Ioi 0) := by
  have hd : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => T.f k / k)
      ((T.df k * k - T.f k * 1) / k ^ 2) k :=
    fun k hk => (T.hasDerivAt k hk).div (hasDerivAt_id' k) (ne_of_gt hk)
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun k hk => (hd k hk).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioi] at hk
    rw [(hd k hk).deriv]
    have hk' : (0 : ℝ) < k := hk
    have h := T.df_lt_avg k hk'
    rw [lt_div_iff₀ hk'] at h
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith

/-- `f(k)/k → ∞` as `k → 0⁺` (it exceeds `f'(k)`). -/
theorem blanchard_avg_zero (T : BlanchardTechnology) :
    Tendsto (fun k => T.f k / k) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ T.df_zero
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (T.df_lt_avg k hk).le

/-- `f` is continuous on `(0, ∞)`. -/
theorem blanchard_f_continuousOn (T : BlanchardTechnology) : ContinuousOn T.f (Ioi 0) :=
  fun k hk => (T.hasDerivAt k hk).continuousAt.continuousWithinAt

/-- Acemoglu, MS p. 372: the modified golden rule `f'(k_mgr) = ρ + δ` has a solution
(`ρ + δ > 0`); it is unique by strict monotonicity. -/
theorem blanchard_exists_kmgr (T : BlanchardTechnology) {d : ℝ} (hd : 0 < d) :
    ∃ k, 0 < k ∧ T.df k = d := by
  obtain ⟨ka, hka, hka0⟩ := ((T.df_zero.eventually (eventually_gt_atTop d)).and
    self_mem_nhdsWithin).exists
  obtain ⟨kb, hkb, hkab⟩ := ((T.df_top.eventually (gt_mem_nhds hd)).and
    (eventually_gt_atTop ka)).exists
  have hka0' : (0 : ℝ) < ka := hka0
  obtain ⟨k, hk, hkd⟩ := intermediate_value_Icc' hkab.le
    (T.df_cont.mono fun x hx => lt_of_lt_of_le hka0' hx.1) ⟨hkb.le, hka.le⟩
  exact ⟨k, lt_of_lt_of_le hka0' hk.1, hkd⟩

/-- Acemoglu, (9.51), MS p. 372 (corrected reading): (9.51) has exactly one root in
`(0, k_mgr)`. -/
theorem equation_9_51 (T : BlanchardTechnology) {ρ ν n δ kmgr : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hn : ν < n) (hδ : 0 ≤ δ) (hkmgr : 0 < kmgr) (hmgr : T.df kmgr = ρ + δ) :
    ∃! k, (0 < k ∧ k < kmgr) ∧ blanchard_steadyGap T ρ ν n δ k = 0 := by
  set d := δ + ρ with hddef
  set m := n - ν + δ with hmdef
  set A := (ρ + ν) * n with hAdef
  have hm : 0 < m := by simp only [hmdef]; linarith
  have hA : 0 < A := by simp only [hAdef]; exact mul_pos (by linarith) (by linarith)
  have hgap : ∀ k, blanchard_steadyGap T ρ ν n δ k = T.f k / k - m - A / (T.df k - d) := by
    intro k; simp only [blanchard_steadyGap, hddef, hmdef, hAdef, sub_sub]
  have hdf : ∀ k, 0 < k → k < kmgr → d < T.df k := by
    intro k hk hkk
    have := T.df_anti hk hkmgr hkk
    rw [hmgr] at this; simp only [hddef]; linarith
  -- strictly decreasing on `(0, k_mgr)`
  have hanti : StrictAntiOn (blanchard_steadyGap T ρ ν n δ) (Ioo 0 kmgr) := by
    intro x hx y hy hxy
    rw [hgap, hgap]
    have h1 := blanchard_avg_strictAnti T hx.1 hy.1 hxy
    have h2 := T.df_anti hx.1 hy.1 hxy
    have hy' := hdf y hy.1 hy.2
    have h3 : A / (T.df x - d) < A / (T.df y - d) :=
      div_lt_div_of_pos_left hA (by linarith) (by linarith)
    simp only at h1
    linarith
  -- a point with positive gap
  obtain ⟨k₁, ⟨hk1a, hk1b⟩, hk1⟩ : ∃ k₁, (0 < k₁ ∧ k₁ < kmgr) ∧
      0 < blanchard_steadyGap T ρ ν n δ k₁ := by
    have e1 := T.df_zero.eventually (eventually_gt_atTop (d + A))
    have e2 := (blanchard_avg_zero T).eventually (eventually_gt_atTop (m + 1))
    have e3 : ∀ᶠ k in 𝓝[>] (0 : ℝ), k < kmgr :=
      nhdsWithin_le_nhds (Iio_mem_nhds hkmgr)
    obtain ⟨k, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
    refine ⟨k, ⟨h4, h3⟩, ?_⟩
    rw [hgap]
    have hlt : A / (T.df k - d) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  -- a later point with negative gap
  set M := T.f k₁ / k₁ with hMdef
  have hM : 0 < M := by
    have := T.df_lt_avg k₁ hk1a
    have := hdf k₁ hk1a hk1b
    simp only [hMdef]; linarith
  obtain ⟨k₂, ⟨hk2a, hk2b⟩, hk2⟩ : ∃ k₂, (k₁ < k₂ ∧ k₂ < kmgr) ∧
      blanchard_steadyGap T ρ ν n δ k₂ < 0 := by
    have hc : ContinuousAt T.df kmgr := T.df_cont.continuousAt (Ioi_mem_nhds hkmgr)
    have hlt : T.df kmgr < d + A / M := by
      rw [hmgr]; simp only [hddef]; linarith [div_pos hA hM]
    have e1 : ∀ᶠ k in 𝓝[<] kmgr, T.df k < d + A / M :=
      nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds hlt))
    have e2 : ∀ᶠ k in 𝓝[<] kmgr, k₁ < k := nhdsWithin_le_nhds (Ioi_mem_nhds hk1b)
    obtain ⟨k, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    have h3' : k < kmgr := h3
    refine ⟨k, ⟨h2, h3'⟩, ?_⟩
    rw [hgap]
    have hk0 : 0 < k := hk1a.trans h2
    have hdk := hdf k hk0 h3'
    have havg : T.f k / k < M := blanchard_avg_strictAnti T hk1a hk0 h2
    have hgt : M < A / (T.df k - d) := by
      rw [lt_div_iff₀ (by linarith)]
      have := mul_lt_mul_of_pos_left (show T.df k - d < A / M by linarith) hM
      rw [mul_div_cancel₀ _ hM.ne'] at this
      linarith
    linarith
  -- intermediate value theorem
  have hcont : ContinuousOn (blanchard_steadyGap T ρ ν n δ) (Icc k₁ k₂) := by
    have hsub : Icc k₁ k₂ ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hk1a hx.1
    have hfc := (blanchard_f_continuousOn T).mono hsub
    have hdc := T.df_cont.mono hsub
    have hne : ∀ x ∈ Icc k₁ k₂, T.df x - δ - ρ ≠ 0 := by
      intro x hx
      have := hdf x (lt_of_lt_of_le hk1a hx.1) (lt_of_le_of_lt hx.2 hk2b)
      simp only [hddef] at this; linarith
    refine ((hfc.div continuousOn_id fun x hx => (hsub hx).ne').sub continuousOn_const).sub
      (continuousOn_const.div ((hdc.sub continuousOn_const).sub continuousOn_const) hne)
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' (hk2a.le) hcont ⟨hk2.le, hk1.le⟩
  have hkI : k ∈ Ioo 0 kmgr := ⟨lt_of_lt_of_le hk1a hk.1, lt_of_le_of_lt hk.2 hk2b⟩
  refine ⟨k, ⟨hkI, hk0⟩, fun k' ⟨hk', hk'0⟩ => ?_⟩
  exact hanti.injOn hk' hkI (hk'0.trans hk0.symm)

/-- Acemoglu, Proposition 9.10, MS p. 372 (steady state): with `ρ, ν > 0`, `n > ν`, `δ ≥ 0`,
there is exactly one steady state `(k*, c*)` of (9.43) and (9.49) with `k*, c* > 0`. -/
theorem proposition_9_10_steady_state (T : BlanchardTechnology) {ρ ν n δ : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn : ν < n) (hδ : 0 ≤ δ) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ T.f p.1 - (n - ν + δ) * p.1 - p.2 = 0 ∧
      (T.df p.1 - δ - ρ) * p.2 - (ρ + ν) * n * p.1 = 0 := by
  obtain ⟨kmgr, hkmgr, hmgr⟩ := blanchard_exists_kmgr T (show 0 < ρ + δ by linarith)
  obtain ⟨k, ⟨⟨hk0, hkm⟩, hk⟩, huniq⟩ := equation_9_51 T hρ hν hn hδ hkmgr hmgr
  have hdk : ρ + δ < T.df k := by rw [← hmgr]; exact T.df_anti hk0 hkmgr hkm
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have hc : T.f k - (n - ν + δ) * k = k * ((ρ + ν) * n / (T.df k - δ - ρ)) := by
    simp only [blanchard_steadyGap] at hk
    have e : T.f k / k = (n - ν + δ) + (ρ + ν) * n / (T.df k - δ - ρ) := by linarith
    have := congrArg (· * k) e
    rw [div_mul_cancel₀ _ hk0.ne'] at this
    linarith
  refine ⟨(k, T.f k - (n - ν + δ) * k), ⟨hk0, ?_, by ring, ?_⟩, ?_⟩
  · rw [hc]; exact mul_pos hk0 (div_pos hA (by linarith))
  · simp only
    rw [hc]
    have hne : T.df k - δ - ρ ≠ 0 := by linarith
    field_simp
    ring
  · rintro ⟨k', c'⟩ ⟨hk', hc', h1, h2⟩
    simp only at hk' hc' h1 h2
    have hdk' : ρ + δ < T.df k' := by
      by_contra hcon
      push Not at hcon
      have : (T.df k' - δ - ρ) * c' ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc'.le
      nlinarith
    have hk'm : k' < kmgr := by
      by_contra hcon
      push Not at hcon
      rcases hcon.eq_or_lt with h | h
      · rw [← h, hmgr] at hdk'; exact lt_irrefl _ hdk'
      · have := T.df_anti hkmgr hk' h
        linarith
    have hgap : blanchard_steadyGap T ρ ν n δ k' = 0 := by
      simp only [blanchard_steadyGap]
      have hc'' : c' = T.f k' - (n - ν + δ) * k' := by linarith
      have hne : T.df k' - δ - ρ ≠ 0 := by linarith
      rw [hc''] at h2
      field_simp
      linear_combination h2
    have := huniq k' ⟨⟨hk', hk'm⟩, hgap⟩
    subst this
    simp only [Prod.mk.injEq, true_and]
    linarith

/-- Acemoglu, (9.50) and MS p. 372: at a steady state with `k*, c* > 0`, `f'(k*) > ρ + δ` (so
`k* < k_mgr` for `f'(k_mgr) = ρ + δ`) and `c*/k* = (ρ + ν)n/(f'(k*) − δ − ρ)`. -/
theorem equation_9_50 (T : BlanchardTechnology) {ρ ν n δ k c kmgr : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn : ν < n) (hk : 0 < k) (hc : 0 < c) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (h949 : (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    ρ + δ < T.df k ∧ k < kmgr ∧ c / k = (ρ + ν) * n / (T.df k - δ - ρ) := by
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have hdk : ρ + δ < T.df k := by
    by_contra hcon
    push Not at hcon
    have : (T.df k - δ - ρ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    nlinarith [mul_pos hA hk]
  refine ⟨hdk, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [← h, hmgr] at hdk; exact lt_irrefl _ hdk
    · have := T.df_anti hkmgr hk h
      linarith
  · have hne : T.df k - δ - ρ ≠ 0 := by linarith
    field_simp
    linear_combination h949

/-- Acemoglu, Proposition 9.10, MS p. 373: the steady state lies below the modified golden rule
(restating `equation_9_50`). -/
theorem proposition_9_10_below_mgr (T : BlanchardTechnology) {ρ ν n δ k c kmgr : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hk : 0 < k) (hc : 0 < c) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (h949 : (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    k < kmgr :=
  (equation_9_50 T hρ hν hn hk hc hkmgr hmgr h949).2.1

/-- Acemoglu, MS p. 372 (corrected): if `ρ ≥ n − ν`, then `k_mgr ≤ k_gold` and every steady state
with `k*, c* > 0` has `k* < k_gold` (`f'(k_gold) = n − ν + δ`): no overaccumulation. -/
theorem blanchard_below_kgold (T : BlanchardTechnology) {ρ ν n δ k c kmgr kgold : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hρn : n - ν ≤ ρ) (hk : 0 < k) (hc : 0 < c)
    (hkmgr : 0 < kmgr) (hkgold : 0 < kgold) (hmgr : T.df kmgr = ρ + δ)
    (hgold : T.df kgold = n - ν + δ) (h949 : (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    kmgr ≤ kgold ∧ k < kgold := by
  have hdk := (equation_9_50 T hρ hν hn hk hc hkmgr hmgr h949).1
  constructor
  · by_contra hcon
    push Not at hcon
    have := T.df_anti hkgold hkmgr hcon
    linarith
  · by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [← h, hgold] at hdk; linarith
    · have := T.df_anti hkgold hk h
      linarith

/-- Acemoglu, Exercise 9.26, MS p. 380: at the steady state `(k*, c*)` (`k*, c* > 0`) the
Jacobian of (9.43), (9.49), `J = [[f'(k*) − m, −1], [f''(k*)c* − A, f'(k*) − δ − ρ]]`
(`m = n − ν + δ`, `A = (ρ + ν)n`), has negative determinant, so it has one negative and one
positive eigenvalue, each with an eigenvector. Here `f''(k*) ≤ 0` and `f'(k*) < f(k*)/k*`. -/
theorem exercise_9_26 {ρ ν n δ k c fk dfk d2fk : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n)
    (hk : 0 < k) (hc : 0 < c) (hconc : dfk < fk / k) (hd2 : d2fk ≤ 0)
    (h943 : fk - (n - ν + δ) * k - c = 0) (h949 : (dfk - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![dfk - (n - ν + δ), -1; d2fk * c - (ρ + ν) * n, dfk - δ - ρ]
    J.det < 0 ∧ ∃ l₁ l₂ : ℝ, l₁ < 0 ∧ 0 < l₂ ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = l₁ • v) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = l₂ • v) := by
  intro J
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have hdet : J.det = (dfk - (n - ν + δ)) * (dfk - δ - ρ) + (d2fk * c - (ρ + ν) * n) := by
    simp only [J, Matrix.det_fin_two_of]; ring
  -- the determinant is `A(kf' − f)/c + f''c < 0`
  have hdetneg : J.det < 0 := by
    rw [hdet]
    have hkf : dfk * k < fk := by rwa [lt_div_iff₀ hk] at hconc
    have key : ((dfk - (n - ν + δ)) * (dfk - δ - ρ) + (d2fk * c - (ρ + ν) * n)) * c =
        (ρ + ν) * n * (dfk * k - fk) + d2fk * c * c := by
      linear_combination (dfk - (n - ν + δ)) * h949 + (ρ + ν) * n * h943
    have hneg : ((dfk - (n - ν + δ)) * (dfk - δ - ρ) + (d2fk * c - (ρ + ν) * n)) * c < 0 := by
      rw [key]
      have h1 : (ρ + ν) * n * (dfk * k - fk) < 0 := mul_neg_of_pos_of_neg hA (by linarith)
      have h2 : d2fk * c * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hd2 hc.le) hc.le
      linarith
    exact (neg_of_mul_neg_left hneg hc.le)
  refine ⟨hdetneg, ?_⟩
  set a := dfk - (n - ν + δ)
  set b := dfk - δ - ρ
  set D := J.det
  set tr := a + b
  have hdisc : 0 < tr ^ 2 - 4 * D := by nlinarith [sq_nonneg tr]
  set s := Real.sqrt (tr ^ 2 - 4 * D)
  have hs : s ^ 2 = tr ^ 2 - 4 * D := Real.sq_sqrt hdisc.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hstr : |tr| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hroot : ∀ l : ℝ, l ^ 2 - tr * l + D = 0 →
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = l • v := by
    intro l hl
    refine ⟨![1, a - l], fun h => by simpa using congrFun h 0, ?_⟩
    ext i
    fin_cases i
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a]
    · simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul, mul_one]
      have hD : D = a * b + (d2fk * c - (ρ + ν) * n) := hdet
      simp only [tr] at hl
      rw [hD] at hl
      simp only [a, b] at hl ⊢
      linear_combination hl
  refine ⟨(tr - s) / 2, (tr + s) / 2, ?_, ?_, hroot _ ?_, hroot _ ?_⟩
  · have := le_abs_self tr; linarith
  · have := neg_abs_le tr; linarith
  · linear_combination hs / 4
  · linear_combination hs / 4

/-- Acemoglu, Exercise 9.27, MS p. 380 (effect of `n`): if `k₁` and `k₂` are steady states
(roots of (9.51) below `k_mgr`) for birth rates `n₁ < n₂`, then `k₂ < k₁`. -/
theorem exercise_9_27_n (T : BlanchardTechnology) {ρ ν n₁ n₂ δ k₁ k₂ kmgr : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn₁ : ν < n₁) (hn : n₁ < n₂) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (hk₁ : 0 < k₁ ∧ k₁ < kmgr) (hk₂ : 0 < k₂ ∧ k₂ < kmgr)
    (h₁ : blanchard_steadyGap T ρ ν n₁ δ k₁ = 0) (h₂ : blanchard_steadyGap T ρ ν n₂ δ k₂ = 0) :
    k₂ < k₁ := by
  have hdf : ∀ k, 0 < k → k < kmgr → ρ + δ < T.df k := by
    intro k hk hkk
    have := T.df_anti hk hkmgr hkk
    rw [hmgr] at this; linarith
  by_contra hcon
  push Not at hcon
  have hd1 := hdf k₁ hk₁.1 hk₁.2
  have hd2 := hdf k₂ hk₂.1 hk₂.2
  have havg : T.f k₂ / k₂ ≤ T.f k₁ / k₁ :=
    (blanchard_avg_strictAnti T).antitoneOn hk₁.1 hk₂.1 hcon
  have hdf12 : T.df k₂ ≤ T.df k₁ := T.df_anti.antitoneOn hk₁.1 hk₂.1 hcon
  have h3 : (ρ + ν) * n₁ / (T.df k₁ - δ - ρ) < (ρ + ν) * n₂ / (T.df k₂ - δ - ρ) := by
    calc (ρ + ν) * n₁ / (T.df k₁ - δ - ρ) ≤ (ρ + ν) * n₁ / (T.df k₂ - δ - ρ) :=
          div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)
      _ < (ρ + ν) * n₂ / (T.df k₂ - δ - ρ) :=
          div_lt_div_of_pos_right (by nlinarith) (by linarith)
  simp only [blanchard_steadyGap] at h₁ h₂
  linarith

/-- Acemoglu, Exercise 9.27, MS p. 380 (effect of `ν`): let `k₁` be the steady state for `ν₁` and
`k₂` the one for `ν₂ > ν₁` (both roots of (9.51) below the common `k_mgr`, with `n > ν₂`). Then
`k₂ > k₁` if `f'(k₁) − δ − ρ > n` and `k₂ < k₁` if `f'(k₁) − δ − ρ < n`: the effect of the
death rate on capital is ambiguous. -/
theorem exercise_9_27_nu (T : BlanchardTechnology) {ρ ν₁ ν₂ n δ k₁ k₂ kmgr : ℝ} (hρ : 0 < ρ)
    (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) (hn : ν₂ < n) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (hk₁ : 0 < k₁ ∧ k₁ < kmgr) (hk₂ : 0 < k₂ ∧ k₂ < kmgr)
    (h₁ : blanchard_steadyGap T ρ ν₁ n δ k₁ = 0) (h₂ : blanchard_steadyGap T ρ ν₂ n δ k₂ = 0) :
    (n < T.df k₁ - δ - ρ → k₁ < k₂) ∧ (T.df k₁ - δ - ρ < n → k₂ < k₁) := by
  have hdf : ∀ k, 0 < k → k < kmgr → ρ + δ < T.df k := by
    intro k hk hkk
    have := T.df_anti hk hkmgr hkk
    rw [hmgr] at this; linarith
  have hd1 := hdf k₁ hk₁.1 hk₁.2
  have hd2 := hdf k₂ hk₂.1 hk₂.2
  have hn0 : 0 < n := by linarith
  -- the gap for `ν₂` at `k₁`
  have hshift : blanchard_steadyGap T ρ ν₂ n δ k₁ =
      (ν₂ - ν₁) * (1 - n / (T.df k₁ - δ - ρ)) := by
    simp only [blanchard_steadyGap] at h₁ ⊢
    have hne : T.df k₁ - δ - ρ ≠ 0 := by linarith
    field_simp at h₁ ⊢
    linear_combination h₁
  -- the gap for `ν₂` is strictly decreasing on `(0, k_mgr)`
  have hanti : ∀ x y, 0 < x → x < y → y < kmgr →
      blanchard_steadyGap T ρ ν₂ n δ y < blanchard_steadyGap T ρ ν₂ n δ x := by
    intro x y hx hxy hy
    have h1 := blanchard_avg_strictAnti T hx (hx.trans hxy) hxy
    have h2 := T.df_anti hx (hx.trans hxy) hxy
    have hy' := hdf y (hx.trans hxy) hy
    have h3 : (ρ + ν₂) * n / (T.df x - δ - ρ) < (ρ + ν₂) * n / (T.df y - δ - ρ) :=
      div_lt_div_of_pos_left (by nlinarith) (by linarith) (by linarith)
    simp only at h1
    simp only [blanchard_steadyGap]
    linarith
  constructor
  · intro hbig
    have hpos : 0 < blanchard_steadyGap T ρ ν₂ n δ k₁ := by
      rw [hshift]
      apply mul_pos (by linarith)
      rw [sub_pos, div_lt_one (by linarith)]
      exact hbig
    by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [h] at h₂; linarith
    · have := hanti k₂ k₁ hk₂.1 h hk₁.2; linarith
  · intro hsmall
    have hneg : blanchard_steadyGap T ρ ν₂ n δ k₁ < 0 := by
      rw [hshift]
      apply mul_neg_of_pos_of_neg (by linarith)
      rw [sub_neg, one_lt_div (by linarith)]
      exact hsmall
    by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [← h] at h₂; linarith
    · have := hanti k₁ k₂ hk₁.1 h hk₂.2; linarith

end SteadyState

end Acemoglu.OverlappingGenerations
