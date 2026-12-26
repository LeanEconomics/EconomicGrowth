/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriCGPAsymptotics
import AcemogluDifferentialEquations.ExistenceUniqueness

/-!
# The Ramsey system with an exponentially decaying forcing: global saddle path

Tools for Acemoglu, *Introduction to Modern Economic Growth*, Exercises 20.4 (2) and 20.9, MS
p. 845, when (20.21) fails. The detrended Kongsamut–Rebelo–Xie system is then
`k̇ = ψ(k) − z − De^{−gt}`, `ż = z(q(k) − R)/ε`, with `ψ(k) = G(k) − mk`, `q = G'`.

* `krx_ode_*`: elementary lemmas on scalar crossings, growth bounds and global solutions of
  Lipschitz fields. They are restated and adapted from the module `SaddleODETools` of the
  Chapter 18 project (`Acemoglu.TechnologyDiffusion.gsp_*`), which is not a dependency here.
* `krx_forced_upper_invariant`, `krx_forced_lower_invariant`: with `D = D⁺ − D⁻`, the regions
  `{k > k*, z < c* − D⁺e^{−gt}}` and `{k < k*, z > ψ(k) + D⁻e^{−gt}}` are forward invariant.
* `krx_forced_shooting`: some initial `z` leads to neither region (connectedness of `ℝ`).
* `krx_forced_converges`: along such a path `k → k*`, `z → c* = ψ(k*)`.

Here `G` has a globally Lipschitz derivative and the exponential `z = e^x` is truncated from above;
`KRXForcedExistence` removes both.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology
open Acemoglu.DifferentialEquations
open scoped NNReal

section KRXForcedSaddle

/-- First zero of a continuous function that starts positive. -/
theorem krx_ode_first_zero {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : Continuous w)
    (h0 : 0 < w s) (h1 : w t ≤ 0) :
    ∃ u, s < u ∧ u ≤ t ∧ w u = 0 ∧ ∀ v, s ≤ v → v < u → 0 < w v := by
  set S := Icc s t ∩ {v | w v ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hw continuous_const)
  obtain ⟨u, ⟨⟨hsu, hut⟩, hu⟩, hmin⟩ := hS.exists_isLeast ⟨t, ⟨hst, le_rfl⟩, h1⟩
  have hsu' : s < u := lt_of_le_of_ne hsu fun h => by
    subst h; exact absurd h0 (not_lt.2 hu)
  have hpos : ∀ v, s ≤ v → v < u → 0 < w v := fun v hv hvu => by
    by_contra hn
    exact absurd (hmin ⟨⟨hv, hvu.le.trans hut⟩, not_lt.1 hn⟩) (not_le.2 hvu)
  refine ⟨u, hsu', hut, le_antisymm hu ?_, hpos⟩
  refine ge_of_tendsto (hw.continuousWithinAt (s := Iio u) (x := u)) ?_
  filter_upwards [Ioo_mem_nhdsLT hsu'] with v hv using (hpos v hv.1.le hv.2).le

/-- Last zero of a continuous function that ends positive. -/
theorem krx_ode_last_zero {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : Continuous w)
    (h0 : w s ≤ 0) (h1 : 0 < w t) :
    ∃ u, s ≤ u ∧ u < t ∧ w u = 0 ∧ ∀ v, u < v → v ≤ t → 0 < w v := by
  obtain ⟨u, h1', h2, h3, h4⟩ := krx_ode_first_zero (w := fun x => w (-x)) (s := -t) (t := -s)
    (by linarith) (by fun_prop) (by simpa using h1) (by simpa using h0)
  refine ⟨-u, by linarith, by linarith, h3, fun v hv hvt => ?_⟩
  simpa using h4 (-v) (by linarith) (by linarith)

theorem krx_ode_deriv_nonneg_right {w : ℝ → ℝ} {w' s t : ℝ} (hst : s < t) (hd : HasDerivAt w w' s)
    (h0 : w s = 0) (h : ∀ v, s < v → v ≤ t → 0 < w v) : 0 ≤ w' := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE s)
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hst] with v hv
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (h v hv.1 hv.2.le).le (by linarith [hv.1])

theorem krx_ode_deriv_nonpos_left {w : ℝ → ℝ} {w' s t : ℝ} (hst : s < t) (hd : HasDerivAt w w' t)
    (h0 : w t = 0) (h : ∀ v, s ≤ v → v < t → 0 < w v) : w' ≤ 0 := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsLT_le_nhdsNE t)
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with v hv
  rw [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (h v hv.1.le hv.2).le (by linarith [hv.2])

/-- Barrier: a function that starts positive and has a positive derivative at each of its zeros
stays positive. -/
theorem krx_ode_barrier {w w' : ℝ → ℝ} {s t : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (h0 : 0 < w s)
    (h : ∀ u, s ≤ u → u ≤ t → w u = 0 → 0 < w' u) (hst : s ≤ t) : 0 < w t := by
  by_contra hn
  obtain ⟨u, h1, h2, h3, h4⟩ := krx_ode_first_zero hst
    (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt) h0 (not_lt.1 hn)
  exact absurd (h u h1.le h2 h3) (not_lt.2 (krx_ode_deriv_nonpos_left h1 (hd u) h3 h4))

/-- Growth from a derivative bound on an interval. -/
theorem krx_ode_growth_on {w w' : ℝ → ℝ} {s t C : ℝ}
    (hd : ∀ u, s ≤ u → u ≤ t → HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → C ≤ w' u) : w s + C * (t - s) ≤ w t := by
  have := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv (f := w) (C := C)
    (fun u hu => (hd u hu.1 hu.2).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      exact (hd u hu.1.le hu.2.le).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [(hd u hu.1.le hu.2.le).deriv]; exact h u hu.1.le hu.2.le)
    s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  linarith

theorem krx_ode_growth {w w' : ℝ → ℝ} {s t C : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → C ≤ w' u) : w s + C * (t - s) ≤ w t :=
  krx_ode_growth_on (fun u _ _ => hd u) hst h

theorem krx_ode_growth_le {w w' : ℝ → ℝ} {s t C : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → w' u ≤ C) : w t ≤ w s + C * (t - s) := by
  have := krx_ode_growth (w := fun u => -w u) (C := -C) (fun u => (hd u).neg) hst
    fun u h1 h2 => neg_le_neg (h u h1 h2)
  linarith

/-- A field on `ℝ × ℝ` that is continuous in time and globally Lipschitz in the state (uniformly
in time) has a solution on all of `ℝ` through every initial state. -/
theorem krx_ode_exists_global (g : ℝ × ℝ → ℝ → ℝ × ℝ) {K : ℝ≥0} (hc : ∀ x, Continuous (g x))
    (hl : ∀ t, LipschitzWith K fun x => g x t) (x₀ : ℝ × ℝ) :
    ∃ X : ℝ → ℝ × ℝ, X 0 = x₀ ∧ ∀ t, HasDerivAt X (g (X t) t) t := by
  have hret : ∀ R : ℝ, 0 ≤ R → ∃ ρ : ℝ × ℝ → ℝ × ℝ, LipschitzWith 1 ρ ∧
      (∀ x, ρ x ∈ Metric.closedBall x₀ R) ∧ ∀ x ∈ Metric.closedBall x₀ R, ρ x = x := by
    intro R hR
    obtain ⟨p, hp1, hp2, hp3⟩ := existUniq_retract_real x₀.1 R hR
    obtain ⟨q, hq1, hq2, hq3⟩ := existUniq_retract_real x₀.2 R hR
    refine ⟨fun x => (p x.1, q x.2), ?_, fun x => ?_, fun x hx => ?_⟩
    · have := (hp1.comp LipschitzWith.prod_fst).prodMk (hq1.comp LipschitzWith.prod_snd)
      simpa using this
    · rw [← closedBall_prod_same]; exact ⟨hp2 _, hq2 _⟩
    · rw [← closedBall_prod_same] at hx
      simp only [hp3 _ hx.1, hq3 _ hx.2]
  have hN : ∀ N : ℕ, (0 : ℝ) ∈ Icc (-(N : ℝ)) N := fun N => by constructor <;> simp
  have hex : ∀ N : ℕ, ∃ x : ℝ → ℝ × ℝ, IsIVPSolutionOn g univ x₀ 0 (Icc (-(N : ℝ)) N) x :=
    fun N => existUniq_exists_global g x₀ (hN N) (fun x => (hc x).continuousOn)
      (fun t _ => hl t) hret
  choose x hx using hex
  have heq : ∀ M N : ℕ, M ≤ N → EqOn (x M) (x N) (Icc (-(M : ℝ)) M) := fun M N h => by
    have h' : (M : ℝ) ≤ N := Nat.cast_le.2 h
    refine existUniq_eqOn (X := univ) (hN M) (fun t _ => (hl t).lipschitzOnWith) (hx M)
      ⟨(hx N).1, fun t ht => ⟨(((hx N).2 t ⟨?_, ?_⟩).1).mono (Icc_subset_Icc ?_ h'), trivial⟩⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · linarith
  have hval : ∀ (N : ℕ) (t : ℝ), |t| ≤ N → x ⌈|t|⌉₊ t = x N t := fun N t ht =>
    heq _ N (Nat.ceil_le.2 ht) (abs_le.1 (Nat.le_ceil _))
  refine ⟨fun t => x ⌈|t|⌉₊ t, by simpa using (hx 0).1, fun t => ?_⟩
  obtain ⟨N, hNt⟩ := exists_nat_gt |t|
  have hev : (fun s => x ⌈|s|⌉₊ s) =ᶠ[𝓝 t] x N := by
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds hNt)] with s hs
      using hval N s hs.le
  have hd := ((hx N).2 t (abs_le.1 hNt.le)).1.hasDerivAt
    (Icc_mem_nhds (abs_lt.1 hNt).1 (abs_lt.1 hNt).2)
  have hvt := hval N t hNt.le
  beta_reduce
  rw [hvt]
  exact hd.congr_of_eventuallyEq hev

/-- Lipschitz dependence on the initial state. -/
theorem krx_ode_dep {g : ℝ × ℝ → ℝ → ℝ × ℝ} {K : ℝ≥0} (hl : ∀ t, LipschitzWith K fun x => g x t)
    {X Y : ℝ → ℝ × ℝ} (hX : ∀ t, HasDerivAt X (g (X t) t) t)
    (hY : ∀ t, HasDerivAt Y (g (Y t) t) t) {t : ℝ} (ht : 0 ≤ t) :
    dist (X t) (Y t) ≤ dist (X 0) (Y 0) * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun t x => g x t) hl
    (fun s _ => (hX s).continuousAt.continuousWithinAt) (fun s _ => (hX s).hasDerivWithinAt)
    (fun s _ => (hY s).continuousAt.continuousWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
    (a := 0) (b := t) le_rfl t ⟨ht, le_rfl⟩
  simpa using this

/-- Continuity in the initial state at a fixed date. -/
theorem krx_ode_dep_continuous {g : ℝ × ℝ → ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hl : ∀ t, LipschitzWith K fun x => g x t) {S : ℝ → ℝ → ℝ × ℝ} {x₀ : ℝ → ℝ × ℝ}
    (hx₀ : Continuous x₀) (hS0 : ∀ q, S q 0 = x₀ q)
    (hS : ∀ q t, HasDerivAt (S q) (g (S q t) t) t) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun q => S q t := by
  rw [continuous_iff_continuousAt]
  intro q
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun p => dist (x₀ p) (x₀ q) * Real.exp (K * t)) (𝓝 q) (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.1 (hx₀.tendsto q)).mul_const (Real.exp (K * t))
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
  rw [← hS0 p, ← hS0 q]
  exact krx_ode_dep hl (hS p) (hS q) ht

/-- Barbalat's lemma for a Lipschitz derivative: if `f` converges and `f'` is Lipschitz on
`[T, ∞)`, then `f' → 0`. -/
theorem krx_ode_barbalat {f f' : ℝ → ℝ} {T l C : ℝ} (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t)
    (hl : Tendsto f atTop (𝓝 l)) (hC : 0 ≤ C)
    (hL : ∀ s t, T ≤ s → s ≤ t → |f' t - f' s| ≤ C * (t - s)) : Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  set d := e / (2 * (C + 1)) with hd
  have hd0 : 0 < d := by positivity
  have hCd : C * d ≤ e / 2 := by
    rw [hd, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (e / 2 * d / 2) (by positivity)
  refine ⟨max N T, fun t ht => ?_⟩
  have h1 := (le_max_left _ _).trans ht
  have h2 := (le_max_right _ _).trans ht
  have a1 := hN t h1
  have a2 := hN (t + d) (by linarith)
  rw [Real.dist_eq, abs_lt] at a1 a2
  have hb : ∀ u, t ≤ u → u ≤ t + d → |f' u - f' t| ≤ e / 2 := fun u hu hu' =>
    (hL t u h2 hu).trans ((mul_le_mul_of_nonneg_left (by linarith) hC).trans hCd)
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · by_contra hn
    have := krx_ode_growth_on (w := fun u => -f u) (C := e / 2) (t := t + d) (s := t)
      (fun u hu _ => (hf u (h2.trans hu)).neg) (by linarith) fun u hu hu' => by
        have := (abs_le.1 (hb u hu hu')).2
        linarith
    nlinarith [a1.1, a1.2, a2.1, a2.2]
  · by_contra hn
    have := krx_ode_growth_on (C := e / 2) (t := t + d) (s := t)
      (fun u hu _ => hf u (h2.trans hu)) (by linarith) fun u hu hu' => by
        have := (abs_le.1 (hb u hu hu')).1
        linarith
    nlinarith [a1.1, a1.2, a2.1, a2.2]

/-- The data of the forced system: `q = G'` antitone and positive, crossing `R` at `k*` only,
`0 ≤ m < R`, and a truncation level `X̄` with `e^{X̄} > c* + D⁻`. -/
structure krx_ForcedData (G q : ℝ → ℝ) (ks m R g ε Dp Dn Xb : ℝ) : Prop where
  dG : ∀ k, HasDerivAt G (q k) k
  anti : Antitone q
  q_pos : ∀ k, 0 < q k
  lo : ∀ k, k < ks → R < q k
  hi : ∀ k, ks < k → q k < R
  mid : q ks = R
  m_nonneg : 0 ≤ m
  m_lt : m < R
  g_pos : 0 < g
  ε_pos : 0 < ε
  Dp_nonneg : 0 ≤ Dp
  Dn_nonneg : 0 ≤ Dn
  trunc : G ks - m * ks + Dn < Real.exp Xb

/-- A solution `(k, x)`, `z = e^x`, of the (truncated) forced system with `D = D⁺ − D⁻`. -/
structure krx_ForcedPath (G q : ℝ → ℝ) (m R g ε Dp Dn Xb : ℝ) (k x : ℝ → ℝ) : Prop where
  dk : ∀ t, HasDerivAt k
    (G (k t) - m * k t - Real.exp (min (x t) Xb) - (Dp - Dn) * Real.exp (-g * t)) t
  dx : ∀ t, HasDerivAt x ((q (k t) - R) / ε) t

/-- The region from which `k` rises above `k*` and `z` falls to zero. -/
def krx_forced_upper (G : ℝ → ℝ) (ks m g Dp : ℝ) (k x : ℝ → ℝ) (t : ℝ) : Prop :=
  ks < k t ∧ Real.exp (x t) < G ks - m * ks - Dp * Real.exp (-g * t)

/-- The region from which `k` falls and `z` rises. -/
def krx_forced_lower (G : ℝ → ℝ) (ks m g Dn : ℝ) (k x : ℝ → ℝ) (t : ℝ) : Prop :=
  k t < ks ∧ G (k t) - m * k t + Dn * Real.exp (-g * t) < Real.exp (x t)

section Forced

variable {G q : ℝ → ℝ} {ks m R g ε Dp Dn Xb : ℝ} {k x : ℝ → ℝ}

/-- `ψ(k) = G(k) − mk` rises at rate at least `R − m` below `k*`. -/
theorem krx_forced_psi_mono (h : krx_ForcedData G q ks m R g ε Dp Dn Xb) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ ks) : G a - m * a + (R - m) * (b - a) ≤ G b - m * b := by
  have := krx_ode_growth_on (w := fun k => G k - m * k) (w' := fun k => q k - m) (C := R - m)
    (s := a) (t := b)
    (fun u _ _ => ((h.dG u).sub ((hasDerivAt_id u).const_mul m)).congr_deriv (by simp)) hab
    fun u _ hu => by
      have : R ≤ q u := by
        rcases (hu.trans hb).lt_or_eq with h1 | h1
        · exact (h.lo u h1).le
        · rw [h1, h.mid]
      linarith
  exact this

theorem krx_forced_y (hg : 0 < g) {s t : ℝ} (hst : s ≤ t) :
    Real.exp (-g * t) ≤ Real.exp (-g * s) := Real.exp_le_exp.2 (by nlinarith)

theorem krx_forced_y_one (hg : 0 < g) {t : ℝ} (ht : 0 ≤ t) : Real.exp (-g * t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

theorem krx_forced_dy (g t : ℝ) :
    HasDerivAt (fun s => Real.exp (-g * s)) (-g * Real.exp (-g * t)) t := by
  have := ((hasDerivAt_id t).const_mul (-g)).exp
  refine this.congr_deriv ?_
  simp only [id]; ring

/-- `z` falls (weakly) while `k ≥ k*`. -/
theorem krx_forced_x_anti (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) {s t : ℝ} (hst : s ≤ t)
    (hk : ∀ u, s ≤ u → u ≤ t → ks ≤ k u) : x t ≤ x s := by
  have := krx_ode_growth_le (C := 0) p.dx hst fun u h1 h2 =>
    div_nonpos_of_nonpos_of_nonneg (by linarith [h.anti (hk u h1 h2), h.mid]) h.ε_pos.le
  linarith

/-- `z` rises (weakly) while `k ≤ k*`. -/
theorem krx_forced_x_mono (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) {s t : ℝ} (hst : s ≤ t)
    (hk : ∀ u, s ≤ u → u ≤ t → k u ≤ ks) : x s ≤ x t := by
  have := krx_ode_growth (C := 0) p.dx hst fun u h1 h2 =>
    div_nonneg (by linarith [h.anti (hk u h1 h2), h.mid]) h.ε_pos.le
  linarith

theorem krx_forced_k_cont (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) : Continuous k :=
  continuous_iff_continuousAt.2 fun t => (p.dk t).continuousAt

theorem krx_forced_x_cont (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) : Continuous x :=
  continuous_iff_continuousAt.2 fun t => (p.dx t).continuousAt

/-- The upper region is forward invariant. -/
theorem krx_forced_upper_invariant (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) {s t : ℝ} (hst : s ≤ t)
    (hs : krx_forced_upper G ks m g Dp k x s) : krx_forced_upper G ks m g Dp k x t := by
  have ck := krx_forced_k_cont p
  have cx := krx_forced_x_cont p
  obtain ⟨h1, h2⟩ := hs
  by_contra hn
  have hW : Continuous fun u => min (k u - ks)
      (G ks - m * ks - Dp * Real.exp (-g * u) - Real.exp (x u)) := by fun_prop
  obtain ⟨u, hsu, -, hu0, hup⟩ := krx_ode_first_zero hst hW (lt_min (by linarith) (by linarith))
    (by
      by_contra hp
      have := lt_min_iff.1 (not_le.1 hp)
      exact hn ⟨by linarith [this.1], by linarith [this.2]⟩)
  have hk : ∀ v, s ≤ v → v ≤ u → ks ≤ k v := fun v hv hvu => by
    rcases hvu.lt_or_eq with hv' | hv'
    · linarith [(lt_min_iff.1 (hup v hv hv')).1]
    · have := min_le_left (k v - ks) (G ks - m * ks - Dp * Real.exp (-g * v) - Real.exp (x v))
      rw [hv'] at this ⊢
      linarith [hu0]
  have hx := Real.exp_le_exp.2 (krx_forced_x_anti h p hsu.le hk)
  have hy := mul_le_mul_of_nonneg_left (krx_forced_y h.g_pos hsu.le) h.Dp_nonneg
  have hw2 : 0 < G ks - m * ks - Dp * Real.exp (-g * u) - Real.exp (x u) := by linarith
  have hku : k u - ks = 0 := by
    rcases min_choice (k u - ks) (G ks - m * ks - Dp * Real.exp (-g * u) - Real.exp (x u))
      with h' | h'
    · rw [← h']; exact hu0
    · rw [h'] at hu0; linarith
  have := krx_ode_deriv_nonpos_left hsu ((p.dk u).sub_const ks) hku
    fun v hv hvu => (lt_min_iff.1 (hup v hv hvu)).1
  rw [show k u = ks by linarith] at this
  have h3 := Real.exp_le_exp.2 (min_le_left (x u) Xb)
  have h4 := mul_nonneg h.Dn_nonneg (Real.exp_pos (-g * u)).le
  linarith

/-- Below the truncation level nothing changes. -/
theorem krx_forced_trunc (h : krx_ForcedData G q ks m R g ε Dp Dn Xb) {a t X : ℝ} (ht : 0 ≤ t)
    (ha : a ≤ ks) (hX : G a - m * a + Dn * Real.exp (-g * t) < Real.exp X) :
    G a - m * a + Dn * Real.exp (-g * t) < Real.exp (min X Xb) := by
  have h1 := krx_forced_psi_mono h ha le_rfl
  have h2 := mul_le_mul_of_nonneg_left (krx_forced_y_one h.g_pos ht) h.Dn_nonneg
  have h3 := h.trunc
  have h4 : 0 ≤ (R - m) * (ks - a) := mul_nonneg (by linarith [h.m_lt]) (by linarith)
  rcases min_choice X Xb with h' | h'
  · rwa [h']
  · rw [h']; linarith

/-- The lower region is forward invariant. -/
theorem krx_forced_lower_invariant (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t)
    (hs : krx_forced_lower G ks m g Dn k x s) : krx_forced_lower G ks m g Dn k x t := by
  have ck := krx_forced_k_cont p
  have cx := krx_forced_x_cont p
  have cG : Continuous G := continuous_iff_continuousAt.2 fun t => (h.dG t).continuousAt
  obtain ⟨h1, h2⟩ := hs
  by_contra hn
  have hW : Continuous fun u => min (ks - k u)
      (Real.exp (x u) - (G (k u) - m * k u + Dn * Real.exp (-g * u))) := by fun_prop
  obtain ⟨u, hsu, -, hu0, hup⟩ := krx_ode_first_zero hst hW (lt_min (by linarith) (by linarith))
    (by
      by_contra hp
      have := lt_min_iff.1 (not_le.1 hp)
      exact hn ⟨by linarith [this.1], by linarith [this.2]⟩)
  have hfall : k u ≤ k s := by
    have := krx_ode_growth_on (w := fun v => -k v) (C := 0) (s := s) (t := u)
      (fun v _ _ => (p.dk v).neg) hsu.le fun v hv hvu => by
        have h5 : k v ≤ ks ∧ G (k v) - m * k v + Dn * Real.exp (-g * v) ≤
            Real.exp (min (x v) Xb) := by
          have h3 := mul_le_mul_of_nonneg_left
            (krx_forced_y_one h.g_pos (h0.trans hv)) h.Dn_nonneg
          rcases hvu.lt_or_eq with hv' | hv'
          · obtain ⟨a1, a2⟩ := lt_min_iff.1 (hup v hv hv')
            exact ⟨by linarith, (krx_forced_trunc h (h0.trans hv) (by linarith)
              (by linarith)).le⟩
          · have a1 := min_le_left (ks - k v)
              (Real.exp (x v) - (G (k v) - m * k v + Dn * Real.exp (-g * v)))
            have a2 := min_le_right (ks - k v)
              (Real.exp (x v) - (G (k v) - m * k v + Dn * Real.exp (-g * v)))
            rw [hv'] at a1 a2 h3 ⊢
            rw [hu0] at a1 a2
            refine ⟨by linarith, ?_⟩
            rcases min_choice (x u) Xb with h' | h'
            · rw [h']; linarith
            · rw [h']
              have h6 := krx_forced_psi_mono h (show k u ≤ ks by linarith) le_rfl
              have h7 : 0 ≤ (R - m) * (ks - k u) :=
                mul_nonneg (by linarith [h.m_lt]) (by linarith)
              linarith [h.trunc]
        have h4 := mul_nonneg h.Dp_nonneg (Real.exp_pos (-g * v)).le
        linarith [h5.2]
    linarith
  have hw2 : Real.exp (x u) - (G (k u) - m * k u + Dn * Real.exp (-g * u)) = 0 := by
    rcases min_choice (ks - k u) (Real.exp (x u) - (G (k u) - m * k u + Dn * Real.exp (-g * u)))
      with h' | h'
    · rw [h'] at hu0; linarith
    · rw [← h']; exact hu0
  have hEx : Real.exp (min (x u) Xb) = Real.exp (x u) := by
    have h3 := mul_le_mul_of_nonneg_left (krx_forced_y_one h.g_pos (h0.trans hsu.le))
      h.Dn_nonneg
    have h6 := krx_forced_psi_mono h (show k u ≤ ks by linarith) le_rfl
    have h7 : 0 ≤ (R - m) * (ks - k u) := mul_nonneg (by linarith [h.m_lt]) (by linarith)
    have : Real.exp (x u) < Real.exp Xb := by linarith [h.trunc]
    rw [min_eq_left (Real.exp_lt_exp.1 this).le]
  have hd := (p.dx u).exp.sub ((((h.dG (k u)).comp u (p.dk u)).sub ((p.dk u).const_mul m)).add
    ((krx_forced_dy g u).const_mul Dn))
  have := krx_ode_deriv_nonpos_left hsu hd hw2 fun v hv hvu => (lt_min_iff.1 (hup v hv hvu)).2
  rw [hEx] at this
  have e1 : G (k u) - m * k u - Real.exp (x u) - (Dp - Dn) * Real.exp (-g * u) =
      -(Dp * Real.exp (-g * u)) := by linarith
  rw [e1] at this
  have hq := h.lo (k u) (by linarith)
  have a1 : 0 < Real.exp (x u) * ((q (k u) - R) / ε) :=
    mul_pos (Real.exp_pos _) (div_pos (by linarith) h.ε_pos)
  have a2 : 0 ≤ (q (k u) - m) * (Dp * Real.exp (-g * u)) :=
    mul_nonneg (by linarith [h.m_lt]) (mul_nonneg h.Dp_nonneg (Real.exp_pos _).le)
  have a3 : 0 ≤ Dn * (g * Real.exp (-g * u)) :=
    mul_nonneg h.Dn_nonneg (mul_nonneg h.g_pos.le (Real.exp_pos _).le)
  nlinarith

/-- A path that never enters either region at a date `t ≥ 0`. -/
def krx_forced_survivor (G : ℝ → ℝ) (ks m g Dp Dn : ℝ) (k x : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ¬ krx_forced_upper G ks m g Dp k x t ∧ ¬ krx_forced_lower G ks m g Dn k x t

/-- A positive derivative at a zero makes the function positive just after. -/
theorem krx_ode_pos_after {w : ℝ → ℝ} {w' t : ℝ} (hd : HasDerivAt w w' t) (h0 : w t = 0)
    (h : 0 < w') : ∀ᶠ v in 𝓝[>] t, 0 < w v := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [h2.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with v hv hv'
  rw [slope_def_field, h0, sub_zero] at hv
  exact (div_pos_iff_of_pos_right (sub_pos.2 hv')).1 hv

/-- On a surviving path `z ≥ c* − D⁺e^{−gt}` whenever `k ≥ k*`. -/
theorem krx_forced_survivor_ge (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) (hs : krx_forced_survivor G ks m g Dp Dn k x)
    {t : ℝ} (ht : 0 ≤ t) (hk : ks ≤ k t) :
    G ks - m * ks - Dp * Real.exp (-g * t) ≤ Real.exp (x t) := by
  by_contra hn
  have hn := not_le.1 hn
  rcases hk.lt_or_eq with hk | hk
  · exact (hs t ht).1 ⟨hk, hn⟩
  have cx := krx_forced_x_cont p
  have h3 := Real.exp_le_exp.2 (min_le_left (x t) Xb)
  have h4 := mul_nonneg h.Dn_nonneg (Real.exp_pos (-g * t)).le
  have h1 := krx_ode_pos_after ((p.dk t).sub_const ks) (by linarith) (by rw [← hk]; linarith)
  have hc : ContinuousAt (fun v => G ks - m * ks - Dp * Real.exp (-g * v) - Real.exp (x v)) t := by
    fun_prop
  have h2 := (hc.eventually (lt_mem_nhds (show (0 : ℝ) < _ by
    beta_reduce; linarith))).filter_mono (nhdsWithin_le_nhds (s := Ioi t))
  obtain ⟨v, ⟨h5, h6⟩, h7⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact (hs v (ht.trans (le_of_lt h7))).1 ⟨by linarith, by linarith⟩

/-- On a surviving path `z ≤ ψ(k) + D⁻e^{−gt}` whenever `k ≤ k*`. -/
theorem krx_forced_survivor_le (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) (hs : krx_forced_survivor G ks m g Dp Dn k x)
    {t : ℝ} (ht : 0 ≤ t) (hk : k t ≤ ks) :
    Real.exp (x t) ≤ G (k t) - m * k t + Dn * Real.exp (-g * t) := by
  by_contra hn
  have hn := not_le.1 hn
  rcases hk.lt_or_eq with hk | hk
  · exact (hs t ht).2 ⟨hk, hn⟩
  have ck := krx_forced_k_cont p
  have cx := krx_forced_x_cont p
  have cG : Continuous G := continuous_iff_continuousAt.2 fun t => (h.dG t).continuousAt
  have h3 := krx_forced_trunc h ht hk.le hn
  have h4 := mul_nonneg h.Dp_nonneg (Real.exp_pos (-g * t)).le
  have h1 := krx_ode_pos_after ((p.dk t).const_sub ks) (by linarith) (by linarith)
  have hc : ContinuousAt (fun v => Real.exp (x v) -
      (G (k v) - m * k v + Dn * Real.exp (-g * v))) t := by fun_prop
  have h2 := (hc.eventually (lt_mem_nhds (show (0 : ℝ) < _ by
    beta_reduce; linarith))).filter_mono (nhdsWithin_le_nhds (s := Ioi t))
  obtain ⟨v, ⟨h5, h6⟩, h7⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact (hs v (ht.trans (le_of_lt h7))).2 ⟨by linarith, by linarith⟩

/-- Lower bound for capital: `k(t) ≥ a₁ − ((D⁺ + δ)/g)(1 − e^{−gt})` as long as
`z ≤ ψ(k) + D⁻e^{−gt}` holds on that curve. -/
theorem krx_forced_k_lower (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) {a₁ δ T : ℝ} (hδ : 0 < δ) (ha : a₁ < k 0)
    (hz : ∀ u, 0 ≤ u → u ≤ T → k u = a₁ - (Dp + δ) / g * (1 - Real.exp (-g * u)) →
      Real.exp (x u) ≤ G (k u) - m * k u + Dn * Real.exp (-g * u)) {t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) : a₁ - (Dp + δ) / g * (1 - Real.exp (-g * t)) < k t := by
  have hd : ∀ u, HasDerivAt (fun s => k s - (a₁ - (Dp + δ) / g * (1 - Real.exp (-g * s))))
      (G (k u) - m * k u - Real.exp (min (x u) Xb) - (Dp - Dn) * Real.exp (-g * u) +
        (Dp + δ) * Real.exp (-g * u)) u := fun u => by
    refine ((p.dk u).sub ((((krx_forced_dy g u).const_sub 1).const_mul
      ((Dp + δ) / g)).const_sub a₁)).congr_deriv ?_
    have := h.g_pos.ne'
    field_simp
    ring
  have := krx_ode_barrier hd (s := 0) (t := t) (by simp; linarith) (fun u hu hut h0 => by
    have h1 := hz u hu (hut.trans htT) (by linarith)
    have h2 := Real.exp_le_exp.2 (min_le_left (x u) Xb)
    have h3 := mul_pos hδ (Real.exp_pos (-g * u))
    linarith) ht
  linarith

/-- Solutions of the truncated system exist for all time, from every initial state, and depend
continuously on `x(0)`. -/
theorem krx_forced_flow (h : krx_ForcedData G q ks m R g ε Dp Dn Xb) {Q : ℝ} {Cq : ℝ≥0}
    (hQ : ∀ k, q k ≤ Q) (hq : LipschitzWith Cq q) (k₀ : ℝ) :
    ∃ κ ξ : ℝ → ℝ → ℝ, (∀ x₀, κ x₀ 0 = k₀ ∧ ξ x₀ 0 = x₀ ∧
      krx_ForcedPath G q m R g ε Dp Dn Xb (κ x₀) (ξ x₀)) ∧
      ∀ t, 0 ≤ t → Continuous (fun x₀ => κ x₀ t) ∧ Continuous fun x₀ => ξ x₀ t := by
  have hQ0 : 0 ≤ Q := (h.q_pos 0).le.trans (hQ 0)
  have lG : LipschitzWith Q.toNNReal G := lipschitzWith_of_nnnorm_deriv_le
    (fun k => (h.dG k).differentiableAt) fun k => by
      rw [(h.dG k).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (h.q_pos k).le,
        Real.coe_toNNReal _ hQ0]
      exact hQ k
  have lE : LipschitzWith (Real.exp Xb).toNNReal fun x => Real.exp (min x Xb) := by
    have h1 : LipschitzOnWith (Real.exp Xb).toNNReal Real.exp (Iic Xb) :=
      (convex_Iic Xb).lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
        fun x hx => by
          rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnnorm,
            Real.norm_of_nonneg (Real.exp_pos x).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 hx
    have h2 : LipschitzWith 1 fun x : ℝ => min x Xb := LipschitzWith.id.min_const Xb
    have := h1.comp (h2.lipschitzOnWith (s := univ)) fun x _ => min_le_right x Xb
    rw [lipschitzOnWith_univ, mul_one] at this
    exact this
  set F : ℝ × ℝ → ℝ → ℝ × ℝ := fun y t =>
    (G y.1 - m * y.1 - Real.exp (min y.2 Xb) - (Dp - Dn) * Real.exp (-g * t), (q y.1 - R) / ε)
    with hF
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ t, LipschitzWith C fun y => F y t := by
    have h2 : LipschitzWith (‖(1 / ε : ℝ)‖₊ * (Cq * 1 + 0)) fun y : ℝ × ℝ => (q y.1 - R) / ε := by
      have := (lipschitzWith_smul (1 / ε : ℝ)).comp ((hq.comp LipschitzWith.prod_fst).sub
        (LipschitzWith.const (α := ℝ × ℝ) R))
      convert this using 2 with y
      simp only [Function.comp, smul_eq_mul]
      ring
    exact ⟨_, fun t => LipschitzWith.prodMk
      ((((lG.comp LipschitzWith.prod_fst).sub ((lipschitzWith_smul m).comp
        LipschitzWith.prod_fst)).sub (lE.comp LipschitzWith.prod_snd)).sub
          (LipschitzWith.const ((Dp - Dn) * Real.exp (-g * t)))) h2⟩
  have hFc : ∀ y, Continuous (F y) := fun y => by simp only [hF]; fun_prop
  choose S hS0 hS using fun x₀ : ℝ => krx_ode_exists_global F hFc hC (k₀, x₀)
  have hcont : ∀ t, 0 ≤ t → Continuous fun x₀ => S x₀ t := fun t ht =>
    krx_ode_dep_continuous (x₀ := fun x₀ => (k₀, x₀)) hC (by fun_prop) hS0 hS ht
  refine ⟨fun x₀ t => (S x₀ t).1, fun x₀ t => (S x₀ t).2, fun x₀ => ⟨by simp [hS0], by simp [hS0],
    fun t => (hS x₀ t).fst, fun t => (hS x₀ t).snd⟩, fun t ht =>
      ⟨continuous_fst.comp (hcont t ht), continuous_snd.comp (hcont t ht)⟩⟩

/-- **Shooting.** If `a₁ < k₀`, `a₁ ≤ k*`, `a ≤ a₁ − (D⁺ + δ)/g` and `ψ(a) > 0`, and the truncation
level is high enough, there is a surviving path from `k(0) = k₀`. -/
theorem krx_forced_shooting (h : krx_ForcedData G q ks m R g ε Dp Dn Xb) {Q M : ℝ} {Cq : ℝ≥0}
    (hQ : ∀ k, q k ≤ Q) (hq : LipschitzWith Cq q) (hM : ∀ k, ks ≤ k → G k - m * k ≤ M)
    {k₀ a a₁ δ : ℝ} (hδ : 0 < δ) (ha₁ : a₁ < k₀) (ha₁s : a₁ ≤ ks) (ha : a ≤ a₁ - (Dp + δ) / g)
    (hψ : 0 < G a - m * a) (hX : M + Dp + Dn + |k₀| + |ks| + 1 ≤ Real.exp (Xb - R / ε)) :
    ∃ k x : ℝ → ℝ, k 0 = k₀ ∧ x 0 < Xb ∧ krx_ForcedPath G q m R g ε Dp Dn Xb k x ∧
      krx_forced_survivor G ks m g Dp Dn k x := by
  have hg := h.g_pos
  have hε := h.ε_pos
  have hR : 0 < R := lt_of_le_of_lt h.m_nonneg h.m_lt
  have hDp := h.Dp_nonneg
  have hDn := h.Dn_nonneg
  have hQ0 : 0 ≤ Q := (h.q_pos 0).le.trans (hQ 0)
  obtain ⟨κ, ξ, hp, hc⟩ := krx_forced_flow h hQ hq k₀
  have cG : Continuous G := continuous_iff_continuousAt.2 fun t => (h.dG t).continuousAt
  set U : Set ℝ := {x₀ | ∃ t, 0 ≤ t ∧ krx_forced_upper G ks m g Dp (κ x₀) (ξ x₀) t} with hU
  set V : Set ℝ := {x₀ | ∃ t, 0 ≤ t ∧ krx_forced_lower G ks m g Dn (κ x₀) (ξ x₀) t} with hV
  have oU : IsOpen U := by
    have : U = ⋃ t, ⋃ _ : 0 ≤ t, {x₀ | krx_forced_upper G ks m g Dp (κ x₀) (ξ x₀) t} := by
      ext; simp [hU]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_iUnion fun ht => ?_
    obtain ⟨c1, c2⟩ := hc t ht
    exact (isOpen_lt continuous_const c1).inter (isOpen_lt c2.rexp continuous_const)
  have oV : IsOpen V := by
    have : V = ⋃ t, ⋃ _ : 0 ≤ t, {x₀ | krx_forced_lower G ks m g Dn (κ x₀) (ξ x₀) t} := by
      ext; simp [hV]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_iUnion fun ht => ?_
    obtain ⟨c1, c2⟩ := hc t ht
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt
      (((cG.comp c1).sub (continuous_const.mul c1)).add continuous_const) c2.rexp)
  -- large initial `z`
  have hVl : ∀ x₀, Xb ≤ x₀ → x₀ ∈ V := by
    intro x₀ hx₀
    obtain ⟨e1, e2, p⟩ := hp x₀
    have hx : ∀ t, 0 ≤ t → t ≤ 1 → Xb - R / ε ≤ ξ x₀ t := fun t h0 h1 => by
      have := krx_ode_growth (C := -(R / ε)) p.dx h0 fun u _ _ => by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [h.q_pos (κ x₀ u)]) hε.le
      have h2 : 0 < R / ε := by positivity
      nlinarith
    have hks : G ks - m * ks ≤ M := hM ks le_rfl
    have hex : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ κ x₀ t < ks := by
      by_contra hn
      push Not at hn
      have := krx_ode_growth_le (C := -(|k₀| + |ks| + 1)) p.dk zero_le_one fun u h0 h1 => by
        have a1 := hM _ (hn u h0 h1)
        have a2 : Real.exp (Xb - R / ε) ≤ Real.exp (min (ξ x₀ u) Xb) :=
          Real.exp_le_exp.2 (le_min (hx u h0 h1) (by
            have : 0 < R / ε := by positivity
            linarith))
        have a3 := mul_le_mul_of_nonneg_left (krx_forced_y_one hg h0) hDn
        have a4 := mul_nonneg hDp (Real.exp_pos (-g * u)).le
        linarith
      have h1 := hn 1 zero_le_one le_rfl
      rw [e1] at this
      linarith [le_abs_self k₀, neg_abs_le ks]
    obtain ⟨t, h0, h1, ht⟩ := hex
    refine ⟨t, h0, ht, ?_⟩
    have a1 := krx_forced_psi_mono h ht.le le_rfl
    have a2 : 0 ≤ (R - m) * (ks - κ x₀ t) := mul_nonneg (by linarith [h.m_lt]) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (krx_forced_y_one hg h0) hDn
    have a4 := Real.exp_le_exp.2 (hx t h0 h1)
    linarith [abs_nonneg k₀, abs_nonneg ks]
  -- small initial `z`
  have hUs : ∃ x₀, x₀ ∈ U := by
    set η := G a - m * a with hη
    have hdiv : 0 ≤ (Dp + δ) / g := by positivity
    have hsa : a ≤ ks := by linarith
    have hcη : η ≤ G ks - m * ks := by
      have a1 := krx_forced_psi_mono h hsa le_rfl
      have a2 : 0 ≤ (R - m) * (ks - a) := mul_nonneg (by linarith [h.m_lt]) (by linarith)
      linarith
    have hy0 : Tendsto (fun t => Dp * Real.exp (-g * t)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
        (by linarith : -g < 0)).2 tendsto_id)).const_mul Dp
      simpa using this
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hy0.eventually (gt_mem_nhds (by linarith : 0 < η / 4)))
    set T₁ := max T₀ 0 with hT₁
    have hT₁0 : 0 ≤ T₁ := le_max_right _ _
    set T := T₁ + 2 * (ks - a + 1) / η with hT
    have hTT : T₁ ≤ T := by
      have : 0 ≤ 2 * (ks - a + 1) / η := div_nonneg (by linarith) hψ.le
      linarith
    refine ⟨Real.log (η / 4) - Q / ε * T, ?_⟩
    set x₀ := Real.log (η / 4) - Q / ε * T with hx₀
    obtain ⟨e1, e2, p⟩ := hp x₀
    have hz : ∀ t, 0 ≤ t → t ≤ T → Real.exp (ξ x₀ t) ≤ η / 4 := fun t h0 h1 => by
      have := krx_ode_growth_le (C := Q / ε) p.dx h0 fun u _ _ =>
        div_le_div_of_nonneg_right (by linarith [hQ (κ x₀ u)]) hε.le
      rw [e2] at this
      have h2 : Q / ε * (t - 0) ≤ Q / ε * T := mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)
      rw [← Real.exp_log (show 0 < η / 4 by linarith)]
      exact Real.exp_le_exp.2 (by linarith)
    have hcurve : ∀ t, 0 ≤ t → a ≤ a₁ - (Dp + δ) / g * (1 - Real.exp (-g * t)) := fun t _ => by
      have := mul_nonneg hdiv (Real.exp_pos (-g * t)).le
      linarith
    have hψa : ∀ y, a ≤ y → y ≤ ks → η ≤ G y - m * y := fun y h1 h2 => by
      have a1 := krx_forced_psi_mono h h1 h2
      have a2 : 0 ≤ (R - m) * (y - a) := mul_nonneg (by linarith [h.m_lt]) (by linarith)
      linarith
    have hka : ∀ t, 0 ≤ t → t ≤ T → a ≤ κ x₀ t := fun t h0 h1 =>
      (hcurve t h0).trans (krx_forced_k_lower h p hδ (by rw [e1]; exact ha₁) (fun u hu huT hku => by
        have b1 := hcurve u hu
        have b2 := mul_nonneg hdiv (sub_nonneg.2 (krx_forced_y_one hg hu))
        have b3 := hψa (κ x₀ u) (by linarith) (by linarith)
        have b4 := mul_nonneg hDn (Real.exp_pos (-g * u)).le
        linarith [hz u hu huT]) h0 h1).le
    have hex : ∃ t, T₁ ≤ t ∧ t ≤ T ∧ ks < κ x₀ t := by
      by_contra hn
      push Not at hn
      have := krx_ode_growth (C := η / 2) p.dk hTT fun u h0 h1 => by
        have a1 := hψa _ (hka u (hT₁0.trans h0) h1) (hn u h0 h1)
        have a2 := Real.exp_le_exp.2 (min_le_left (ξ x₀ u) Xb)
        have a3 := hz u (hT₁0.trans h0) h1
        have a4 := hT₀ u ((le_max_left _ _).trans h0)
        have a5 := mul_nonneg hDn (Real.exp_pos (-g * u)).le
        linarith
      have h1 := hn T hTT le_rfl
      have h2 := hka T₁ hT₁0 hTT
      have h3 : η / 2 * (T - T₁) = ks - a + 1 := by
        rw [hT]; have := hψ.ne'; field_simp; ring
      linarith
    obtain ⟨t, h0, h1, ht⟩ := hex
    refine ⟨t, hT₁0.trans h0, ht, ?_⟩
    linarith [hz t (hT₁0.trans h0) h1, hT₀ t ((le_max_left _ _).trans h0)]
  -- connectedness
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro x₀ ⟨t, ht, hu⟩ ⟨s, hs, hl⟩
    obtain ⟨-, -, p⟩ := hp x₀
    have a1 := krx_forced_upper_invariant h p (le_max_left t s) hu
    have a2 := krx_forced_lower_invariant h p hs (le_max_right t s) hl
    exact lt_asymm a1.1 a2.1
  have hne : ∃ x₀, x₀ ∉ U ∪ V := by
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := hUs
    have := (isPreconnected_univ (α := ℝ)).subset_left_of_subset_union oU oV hdisj
      (fun x _ => hn x) ⟨u, mem_univ u, hu⟩
    exact Set.disjoint_left.1 hdisj (this (mem_univ Xb)) (hVl Xb le_rfl)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨e1, e2, p⟩ := hp x₀
  refine ⟨κ x₀, ξ x₀, e1, ?_, p, fun t ht => ⟨fun hu => hx₀ (Or.inl ⟨t, ht, hu⟩),
    fun hl => hx₀ (Or.inr ⟨t, ht, hl⟩)⟩⟩
  rw [e2]
  by_contra hn
  exact hx₀ (Or.inr (hVl x₀ (not_lt.1 hn)))

/-- With `D ≥ 0` a surviving path that is at or below `k*` stays there. -/
theorem krx_forced_stay_below (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) (hs : krx_forced_survivor G ks m g Dp Dn k x)
    (hD : Dn = 0) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (hk : k s ≤ ks) : k t ≤ ks := by
  by_contra hn
  have ck := krx_forced_k_cont p
  obtain ⟨u, hsu, hut, hu0, hup⟩ := krx_ode_last_zero (w := fun v => k v - ks) hst
    (by fun_prop) (by linarith) (by linarith)
  have hku : k u = ks := by linarith
  have h1 := krx_ode_deriv_nonneg_right hut ((p.dk u).sub_const ks) hu0 hup
  have h2 := krx_forced_survivor_ge h p hs (h0.trans (hsu.trans hut.le)) (not_le.1 hn).le
  have h3 : x t < x u := by
    have hanti : StrictAntiOn x (Icc u t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc u t) (krx_forced_x_cont p).continuousOn
        fun v hv => ?_
      rw [interior_Icc] at hv
      rw [(p.dx v).deriv]
      have := h.hi (k v) (by linarith [hup v hv.1 hv.2.le])
      exact div_neg_of_neg_of_pos (by linarith) h.ε_pos
    exact hanti ⟨le_rfl, hut.le⟩ ⟨hut.le, le_rfl⟩ hut
  have h4 := mul_le_mul_of_nonneg_left (krx_forced_y h.g_pos hut.le) h.Dp_nonneg
  have h5 := Real.exp_lt_exp.2 h3
  rw [hku, hD] at h1
  rcases min_choice (x u) Xb with h' | h'
  · rw [h'] at h1; linarith
  · rw [h'] at h1
    have := h.trunc
    have h6 := mul_nonneg h.Dp_nonneg (Real.exp_pos (-g * u)).le
    linarith

/-- With `D ≤ 0` a surviving path that is at or above `k*` stays there. -/
theorem krx_forced_stay_above (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) (hs : krx_forced_survivor G ks m g Dp Dn k x)
    (hD : Dp = 0) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (hk : ks ≤ k s) : ks ≤ k t := by
  by_contra hn
  have ck := krx_forced_k_cont p
  obtain ⟨u, hsu, hut, hu0, hup⟩ := krx_ode_last_zero (w := fun v => ks - k v) hst
    (by fun_prop) (by linarith) (by linarith)
  have hku : k u = ks := by linarith
  have h1 := krx_ode_deriv_nonneg_right hut ((p.dk u).const_sub ks) hu0 hup
  have h2 := krx_forced_survivor_le h p hs (h0.trans (hsu.trans hut.le)) (not_le.1 hn).le
  have h3 : x u < x t := by
    have hmono : StrictMonoOn x (Icc u t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u t) (krx_forced_x_cont p).continuousOn
        fun v hv => ?_
      rw [interior_Icc] at hv
      rw [(p.dx v).deriv]
      have := h.lo (k v) (by linarith [hup v hv.1 hv.2.le])
      exact div_pos (by linarith) h.ε_pos
    exact hmono ⟨le_rfl, hut.le⟩ ⟨hut.le, le_rfl⟩ hut
  have h4 := mul_le_mul_of_nonneg_left (krx_forced_y h.g_pos hut.le) h.Dn_nonneg
  have h5 := Real.exp_lt_exp.2 h3
  have h6 := krx_forced_psi_mono h (not_le.1 hn).le le_rfl
  have h7 : 0 ≤ (R - m) * (ks - k t) :=
    mul_nonneg (by linarith [h.m_lt]) (by linarith [not_le.1 hn])
  have h8 := Real.exp_le_exp.2 (min_le_left (x u) Xb)
  rw [hku, hD] at h1
  linarith

/-- A surviving path with `x(0) ≤ X̄` never reaches the truncation level. -/
theorem krx_forced_x_le (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) (hs : krx_forced_survivor G ks m g Dp Dn k x)
    (hx0 : x 0 ≤ Xb) {t : ℝ} (ht : 0 ≤ t) : x t ≤ Xb := by
  by_contra hn
  have cx := krx_forced_x_cont p
  obtain ⟨u, hsu, hut, hu0, hup⟩ := krx_ode_last_zero (w := fun v => x v - Xb) ht
    (by fun_prop) (by linarith) (by linarith)
  have hk : ∀ v, u < v → v ≤ t → ks ≤ k v := fun v hv hvt => by
    by_contra hkv
    have hkv := (not_le.1 hkv).le
    have a1 := krx_forced_survivor_le h p hs (hsu.trans hv.le) hkv
    have a2 := krx_forced_psi_mono h hkv le_rfl
    have a3 : 0 ≤ (R - m) * (ks - k v) := mul_nonneg (by linarith [h.m_lt]) (by linarith)
    have a4 := mul_le_mul_of_nonneg_left (krx_forced_y_one h.g_pos (hsu.trans hv.le)) h.Dn_nonneg
    have a5 := Real.exp_lt_exp.2 (show Xb < x v by linarith [hup v hv hvt])
    linarith [h.trunc]
  have hku : ks ≤ k u := by
    refine ge_of_tendsto ((krx_forced_k_cont p).continuousWithinAt (s := Ioi u) (x := u)) ?_
    filter_upwards [Ioo_mem_nhdsGT hut] with v hv using hk v hv.1 hv.2.le
  have := krx_forced_x_anti h p hut.le fun v hv hvt => by
    rcases hv.lt_or_eq with h' | h'
    · exact hk v h' hvt
    · rw [← h']; exact hku
  linarith

/-- **Convergence.** A surviving path with `x(0) ≤ X̄`, `k(0) < b`, `ψ(b) + D⁻ < c*`, bounded below,
and a forcing of one sign, converges: `k → k*` and `z → c* = ψ(k*)`; and `k < b` throughout. -/
theorem krx_forced_converges (h : krx_ForcedData G q ks m R g ε Dp Dn Xb)
    (p : krx_ForcedPath G q m R g ε Dp Dn Xb k x) (hs : krx_forced_survivor G ks m g Dp Dn k x)
    {Cq : ℝ≥0} (hq : LipschitzWith Cq q) (hD : Dp = 0 ∨ Dn = 0) (hc : 0 < G ks - m * ks)
    (hx0 : x 0 ≤ Xb) {a b : ℝ} (hka : ∀ t, 0 ≤ t → a ≤ k t) (hkb : k 0 < b) (hb : ks < b)
    (hψb : G b - m * b + Dn < G ks - m * ks) :
    (∀ t, 0 ≤ t → k t < b) ∧ Tendsto k atTop (𝓝 ks) ∧
      Tendsto (fun t => Real.exp (x t)) atTop (𝓝 (G ks - m * ks)) := by
  have cG : Continuous G := continuous_iff_continuousAt.2 fun t => (h.dG t).continuousAt
  have ck := krx_forced_k_cont p
  have cx := krx_forced_x_cont p
  have hxX := fun t (ht : 0 ≤ t) => krx_forced_x_le h p hs hx0 ht
  have hbb : ∀ t, 0 ≤ t → k t < b := fun t ht => by
    have := krx_ode_barrier (w := fun s => b - k s) (fun u => (p.dk u).const_sub b)
      (by linarith) (fun u hu _ h0 => by
        have e : k u = b := by linarith
        have a1 := krx_forced_survivor_ge h p hs hu (by linarith)
        have a2 := mul_le_mul_of_nonneg_left (krx_forced_y_one h.g_pos hu) h.Dn_nonneg
        rw [min_eq_left (hxX u hu), e]
        linarith) ht
    linarith
  -- `x` converges since `k − k*` eventually has one sign
  have hy0 : Tendsto (fun t => Dp * Real.exp (-g * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (by linarith [h.g_pos] : -g < 0)).2 tendsto_id)).const_mul Dp
    simpa using this
  have hconv : (∃ s, 0 ≤ s ∧ ∀ t, s ≤ t → k t ≤ ks) ∨ (∃ s, 0 ≤ s ∧ ∀ t, s ≤ t → ks ≤ k t) := by
    rcases hD with hD | hD
    · by_cases hex : ∃ s, 0 ≤ s ∧ ks ≤ k s
      · obtain ⟨s, h0, h1⟩ := hex
        exact Or.inr ⟨s, h0, fun t ht => krx_forced_stay_above h p hs hD h0 ht h1⟩
      · push Not at hex
        exact Or.inl ⟨0, le_rfl, fun t ht => (hex t ht).le⟩
    · by_cases hex : ∃ s, 0 ≤ s ∧ k s ≤ ks
      · obtain ⟨s, h0, h1⟩ := hex
        exact Or.inl ⟨s, h0, fun t ht => krx_forced_stay_below h p hs hD h0 ht h1⟩
      · push Not at hex
        exact Or.inr ⟨0, le_rfl, fun t ht => (hex t ht).le⟩
  obtain ⟨l, hl⟩ : ∃ l, Tendsto x atTop (𝓝 l) := by
    rcases hconv with ⟨s, h0, h1⟩ | ⟨s, h0, h1⟩
    · have hmono : Monotone fun t => x (max s t) := fun t t' htt => krx_forced_x_mono h p
        (max_le_max le_rfl htt) fun u hu _ => h1 u ((le_max_left _ _).trans hu)
      have hbdd : BddAbove (range fun t => x (max s t)) :=
        ⟨Xb, by rintro _ ⟨t, rfl⟩; exact hxX _ (h0.trans (le_max_left _ _))⟩
      refine ⟨_, (tendsto_atTop_ciSup hmono hbdd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop s] with t ht using by rw [max_eq_right ht]
    · obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hy0.eventually
        (gt_mem_nhds (by linarith : 0 < (G ks - m * ks) / 2)))
      set r := max s s₁ with hr
      have hrs : s ≤ r := le_max_left _ _
      have hmono : Antitone fun t => x (max r t) := fun t t' htt => krx_forced_x_anti h p
        (max_le_max le_rfl htt) fun u hu _ => h1 u (hrs.trans ((le_max_left _ _).trans hu))
      have hbdd : BddBelow (range fun t => x (max r t)) :=
        ⟨Real.log ((G ks - m * ks) / 2), by
          rintro _ ⟨t, rfl⟩
          have a0 : r ≤ max r t := le_max_left _ _
          have a1 := krx_forced_survivor_ge h p hs (h0.trans (hrs.trans a0)) (h1 _ (hrs.trans a0))
          have a2 := hs₁ (max r t) ((le_max_right _ _).trans a0)
          rw [Real.log_le_iff_le_exp (by linarith)]
          linarith⟩
      refine ⟨_, (tendsto_atTop_ciInf hmono hbdd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop r] with t ht using by rw [max_eq_right ht]
  -- Barbalat: `q(k) → R`
  have hψc : ContinuousOn (fun y => G y - m * y) (Icc a b) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hψc
  have hmem : ∀ t, 0 ≤ t → k t ∈ Icc a b := fun t ht => ⟨hka t ht, (hbb t ht).le⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hmem 0 le_rfl))
  set C := B + Real.exp Xb + Dp + Dn with hCdef
  have hC0 : 0 ≤ C := by have := h.Dp_nonneg; have := h.Dn_nonneg; positivity
  have hkL : ∀ s t, 0 ≤ s → s ≤ t → |k t - k s| ≤ C * (t - s) := fun s t h0 hst => by
    have hb1 : ∀ u, 0 ≤ u → |G (k u) - m * k u - Real.exp (min (x u) Xb) -
        (Dp - Dn) * Real.exp (-g * u)| ≤ C := fun u hu => by
      have a1 := abs_le.1 (Real.norm_eq_abs _ ▸ hB _ (hmem u hu))
      have a2 := Real.exp_le_exp.2 (min_le_right (x u) Xb)
      have a3 := Real.exp_pos (min (x u) Xb)
      have a4 := krx_forced_y_one h.g_pos hu
      have a5 := (Real.exp_pos (-g * u)).le
      have a6 := mul_le_mul_of_nonneg_left a4 h.Dp_nonneg
      have a7 := mul_le_mul_of_nonneg_left a4 h.Dn_nonneg
      have a8 := mul_nonneg h.Dp_nonneg a5
      have a9 := mul_nonneg h.Dn_nonneg a5
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2]
    have a1 := krx_ode_growth p.dk hst fun u hu _ => (abs_le.1 (hb1 u (h0.trans hu))).1
    have a2 := krx_ode_growth_le p.dk hst fun u hu _ => (abs_le.1 (hb1 u (h0.trans hu))).2
    rw [abs_le]
    constructor <;> linarith
  have hx' := krx_ode_barbalat (T := 0) (C := Cq * C / ε) (fun t _ => p.dx t) hl
    (by have := h.ε_pos; positivity) fun s t h0 hst => by
      have a1 := hq.dist_le_mul (k t) (k s)
      rw [Real.dist_eq, Real.dist_eq] at a1
      have a2 := mul_le_mul_of_nonneg_left (hkL s t h0 hst) Cq.2
      rw [← sub_div, abs_div, abs_of_pos h.ε_pos, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ h.ε_pos.le
      rw [show q (k t) - R - (q (k s) - R) = q (k t) - q (k s) by ring, mul_assoc]
      exact a1.trans a2
  have hqR : Tendsto (fun t => q (k t)) atTop (𝓝 R) := by
    have := (hx'.mul_const ε).add_const R
    rw [zero_mul, zero_add] at this
    refine this.congr fun t => ?_
    have := h.ε_pos.ne'
    field_simp
    ring
  have hk : Tendsto k atTop (𝓝 ks) := by
    rw [tendsto_order]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · filter_upwards [hqR.eventually (gt_mem_nhds (h.lo y hy))] with t ht
      by_contra hn
      exact absurd (h.anti (not_lt.1 hn)) (not_le.2 ht)
    · filter_upwards [hqR.eventually (lt_mem_nhds (h.hi y hy))] with t ht
      by_contra hn
      exact absurd (h.anti (not_lt.1 hn)) (not_le.2 ht)
  refine ⟨hbb, hk, ?_⟩
  have hz : Tendsto (fun t => Real.exp (x t)) atTop (𝓝 (Real.exp l)) := hl.rexp
  have hyD : Tendsto (fun t => (Dp - Dn) * Real.exp (-g * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (by linarith [h.g_pos] : -g < 0)).2 tendsto_id)).const_mul (Dp - Dn)
    simpa using this
  have hk' : Tendsto (fun t => G (k t) - m * k t - Real.exp (min (x t) Xb) -
      (Dp - Dn) * Real.exp (-g * t)) atTop (𝓝 (G ks - m * ks - Real.exp l - 0)) := by
    refine ((((cG.tendsto ks).comp hk).sub (hk.const_mul m)).sub (hz.congr' ?_)).sub hyD
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [min_eq_left (hxX t ht)]
  have := acemogluGuerrieri_deriv_limit_zero (T := 0) (fun t _ => p.dk t) hk' hk
  rw [show G ks - m * ks = Real.exp l by linarith]
  exact hz

end Forced

end KRXForcedSaddle

end Acemoglu.StructuralChange
