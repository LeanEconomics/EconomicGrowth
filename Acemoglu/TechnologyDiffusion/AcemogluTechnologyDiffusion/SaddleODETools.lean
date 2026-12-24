/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.BenchmarkDiffusionRamsey
import AcemogluDifferentialEquations.ExistenceUniqueness
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Tools for the global saddle path of the diffusion Ramsey system

Elementary lemmas used by `DiffusionSaddleGlobal` (Acemoglu, Proposition 18.3, MS pp. 709–710):

* `gsp_first_zero`, `gsp_last_zero`, `gsp_deriv_nonneg_right`, `gsp_deriv_nonpos_left`,
  `gsp_barrier`: scalar crossing arguments;
* `gsp_persist`: a two-variable persistence (invariance) lemma for a quasi-monotone pair;
* `gsp_exists_global`: a non-autonomous field on `ℝ × ℝ`, globally Lipschitz in the state and
  continuous in time, has a solution defined on all of `ℝ`;
* `gsp_dep`, `gsp_dep_continuous`: Lipschitz dependence on the initial state;
* `gsp_omega_invariant`: the set of cluster points at `+∞` of a bounded solution of an
  asymptotically autonomous system is invariant under the limiting autonomous system;
* `gsp_no_interior_max`: a second-order condition at an interior extremum;
* `gsp_average`: a perturbation `μ(t) → 0` differs from a `C¹` function with vanishing derivative
  by the derivative of a function tending to `0` (moving averages).
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open Acemoglu.DifferentialEquations
open scoped NNReal

section SaddleODETools

/-- First zero of a continuous function that starts positive. -/
theorem gsp_first_zero {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : Continuous w)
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
theorem gsp_last_zero {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : Continuous w)
    (h0 : w s ≤ 0) (h1 : 0 < w t) :
    ∃ u, s ≤ u ∧ u < t ∧ w u = 0 ∧ ∀ v, u < v → v ≤ t → 0 < w v := by
  obtain ⟨u, h1', h2, h3, h4⟩ := gsp_first_zero (w := fun x => w (-x)) (s := -t) (t := -s)
    (by linarith) (by fun_prop) (by simpa using h1) (by simpa using h0)
  refine ⟨-u, by linarith, by linarith, h3, fun v hv hvt => ?_⟩
  simpa using h4 (-v) (by linarith) (by linarith)

theorem gsp_deriv_nonneg_right {w : ℝ → ℝ} {w' s t : ℝ} (hst : s < t) (hd : HasDerivAt w w' s)
    (h0 : w s = 0) (h : ∀ v, s < v → v ≤ t → 0 < w v) : 0 ≤ w' := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE s)
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hst] with v hv
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (h v hv.1 hv.2.le).le (by linarith [hv.1])

theorem gsp_deriv_nonpos_left {w : ℝ → ℝ} {w' s t : ℝ} (hst : s < t) (hd : HasDerivAt w w' t)
    (h0 : w t = 0) (h : ∀ v, s ≤ v → v < t → 0 < w v) : w' ≤ 0 := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsLT_le_nhdsNE t)
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with v hv
  rw [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (h v hv.1.le hv.2).le (by linarith [hv.2])

/-- Barrier: a function that starts positive and has a positive derivative at each of its zeros
stays positive. -/
theorem gsp_barrier {w w' : ℝ → ℝ} {s t : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (h0 : 0 < w s)
    (h : ∀ u, s ≤ u → u ≤ t → w u = 0 → 0 < w' u) (hst : s ≤ t) : 0 < w t := by
  by_contra hn
  obtain ⟨u, h1, h2, h3, h4⟩ := gsp_first_zero hst
    (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt) h0 (not_lt.1 hn)
  exact absurd (h u h1.le h2 h3) (not_lt.2 (gsp_deriv_nonpos_left h1 (hd u) h3 h4))

/-- Growth from a derivative bound on an interval. -/
theorem gsp_growth_on {w w' : ℝ → ℝ} {s t C : ℝ}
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

theorem gsp_growth {w w' : ℝ → ℝ} {s t C : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → C ≤ w' u) : w s + C * (t - s) ≤ w t :=
  gsp_growth_on (fun u _ _ => hd u) hst h

theorem gsp_growth_le {w w' : ℝ → ℝ} {s t C : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → w' u ≤ C) : w t ≤ w s + C * (t - s) := by
  have := gsp_growth (w := fun u => -w u) (C := -C) (fun u => (hd u).neg) hst
    fun u h1 h2 => neg_le_neg (h u h1 h2)
  linarith

/-- Persistence: if `ż ≥ 0` whenever `w ≥ 0`, and `ẇ ≥ −Mw` whenever `w, z ≥ 0`, then from
`w(s) > 0`, `z(s) ≥ 0` onwards `w` stays positive and `z` does not fall below `z(s)`. -/
theorem gsp_persist {w w' z z' : ℝ → ℝ} {s M : ℝ}
    (hw : ∀ u, s ≤ u → HasDerivAt w (w' u) u)
    (hz : ∀ u, s ≤ u → HasDerivAt z (z' u) u) (h1 : ∀ u, s ≤ u → 0 ≤ w u → 0 ≤ z' u)
    (h2 : ∀ u, s ≤ u → 0 ≤ w u → 0 ≤ z u → -M * w u ≤ w' u) (hs : 0 < w s) (hzs : 0 ≤ z s)
    {t : ℝ} (ht : s ≤ t) : 0 < w t ∧ z s ≤ z t := by
  have hzmono : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → 0 ≤ w u) → z s ≤ z t := fun t ht h => by
    have := gsp_growth_on (C := 0) (fun u hu _ => hz u hu) ht fun u hu hut => h1 u hu (h u hu hut)
    linarith
  have hpos : ∀ t, s ≤ t → 0 < w t := by
    intro t ht
    by_contra hn
    have hcont : Continuous fun u => w (max s u) := continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => max s u) (hw _ (le_max_left _ _)).continuousAt
        (by fun_prop)
    obtain ⟨u, hsu, hut, hu0, hup'⟩ := gsp_first_zero ht hcont (by simpa using hs)
      (by rw [max_eq_right ht]; exact not_lt.1 hn)
    rw [max_eq_right hsu.le] at hu0
    have hup : ∀ v, s ≤ v → v < u → 0 < w v := fun v hv hvu => by
      have := hup' v hv hvu
      rwa [max_eq_right hv] at this
    have hnn : ∀ v, s ≤ v → v ≤ u → 0 ≤ w v := fun v hv hvu => by
      rcases hvu.lt_or_eq with h | h
      · exact (hup v hv h).le
      · rw [h, hu0]
    have hE : ∀ v, s ≤ v → HasDerivAt (fun v => w v * Real.exp (M * v))
        (w' v * Real.exp (M * v) + w v * (Real.exp (M * v) * M)) v := fun v hv => by
      have := ((hasDerivAt_id v).const_mul M).exp
      simp only [id, mul_one] at this
      exact (hw v hv).mul this
    have := gsp_growth_on (C := 0) (fun v hv _ => hE v hv) hsu.le fun v hv hvu => by
      have h3 := h2 v hv (hnn v hv hvu)
        (hzs.trans (hzmono v hv fun x hx hxv => hnn x hx (hxv.trans hvu)))
      have : 0 ≤ (w' v + M * w v) * Real.exp (M * v) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    rw [hu0] at this
    have := mul_pos hs (Real.exp_pos (M * s))
    linarith
  exact ⟨hpos t ht, hzmono t ht fun u hu _ => (hpos u hu).le⟩

/-- A field on `ℝ × ℝ` that is continuous in time and globally Lipschitz in the state (uniformly
in time) has a solution on all of `ℝ` through every initial state. -/
theorem gsp_exists_global (g : ℝ × ℝ → ℝ → ℝ × ℝ) {K : ℝ≥0} (hc : ∀ x, Continuous (g x))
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
theorem gsp_dep {g : ℝ × ℝ → ℝ → ℝ × ℝ} {K : ℝ≥0} (hl : ∀ t, LipschitzWith K fun x => g x t)
    {X Y : ℝ → ℝ × ℝ} (hX : ∀ t, HasDerivAt X (g (X t) t) t)
    (hY : ∀ t, HasDerivAt Y (g (Y t) t) t) {t : ℝ} (ht : 0 ≤ t) :
    dist (X t) (Y t) ≤ dist (X 0) (Y 0) * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun t x => g x t) hl
    (fun s _ => (hX s).continuousAt.continuousWithinAt) (fun s _ => (hX s).hasDerivWithinAt)
    (fun s _ => (hY s).continuousAt.continuousWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
    (a := 0) (b := t) le_rfl t ⟨ht, le_rfl⟩
  simpa using this

/-- Continuity in the initial state at a fixed date. -/
theorem gsp_dep_continuous {g : ℝ × ℝ → ℝ → ℝ × ℝ} {K : ℝ≥0}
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
  exact gsp_dep hl (hS p) (hS q) ht

/-- Invariance of the set of cluster points at `+∞`: if `Ẋ = g(X, t)` stays in a compact set `S`
on which `g(·, t) → G` uniformly, `G` globally Lipschitz, then through every cluster point `p` of
`X` at `+∞` there is a solution `Y` of `Ẏ = G(Y)` with `Y(1) = p`, all of whose values on `[0, 2]`
are cluster points of `X`. -/
theorem gsp_omega_invariant {g : ℝ × ℝ → ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) {S : Set (ℝ × ℝ)} (hS : IsCompact S) {X : ℝ → ℝ × ℝ}
    (hX : ∀ t, HasDerivAt X (g (X t) t) t) (hXS : ∀ t, 0 ≤ t → X t ∈ S)
    (hg : ∀ ε, 0 < ε → ∃ T, ∀ t, T ≤ t → ∀ x ∈ S, dist (g x t) (G x) ≤ ε) {p : ℝ × ℝ}
    (hp : MapClusterPt p atTop X) :
    ∃ Y : ℝ → ℝ × ℝ, Y 1 = p ∧ (∀ t, HasDerivAt Y (G (Y t)) t) ∧
      ∀ t, 0 ≤ t → t ≤ 2 → MapClusterPt (Y t) atTop X := by
  -- times `u n → ∞` with `X (u n) → p`
  have hfreq : ∀ n : ℕ, ∃ u : ℝ, (n : ℝ) + 1 ≤ u ∧ dist (X u) p < 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := mapClusterPt_iff_frequently.1 hp _
      (Metric.ball_mem_nhds p (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    obtain ⟨u, hu1, hu2⟩ := (h1.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
    exact ⟨u, hu2, hu1⟩
  choose u hu1 hu2 using hfreq
  have hup : Tendsto (fun n => X (u n)) atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hu2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨p0, -, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := fun n => X (u n - 1))
    fun n => hXS _ (by linarith [hu1 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨Y, hY0, hY⟩ := gsp_exists_global (fun x _ => G x) (fun x => continuous_const)
    (fun _ => hG) p0
  have hub : Tendsto (fun n => u (φ n) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    simp only [Function.comp]
    linarith [hu1 (φ n)]
  -- convergence of the translates
  have hconv : ∀ t, 0 ≤ t → t ≤ 2 → Tendsto (fun n => X (u (φ n) - 1 + t)) atTop (𝓝 (Y t)) := by
    intro t ht0 ht2
    rw [tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ ε, 0 < ε → ∀ᶠ n in atTop, dist (X (u (φ n) - 1 + t)) (Y t) ≤
        gronwallBound (dist (X (u (φ n) - 1)) p0) K ε t := by
      intro ε hε
      obtain ⟨T, hT⟩ := hg ε hε
      filter_upwards [hub.eventually (eventually_ge_atTop (max T 0))] with n hn
      have hn1 := (le_max_left _ _).trans hn
      have hn2 := (le_max_right _ _).trans hn
      have hZ : ∀ s, HasDerivAt (fun s => X (u (φ n) - 1 + s))
          (g (X (u (φ n) - 1 + s)) (u (φ n) - 1 + s)) s := fun s =>
        (hX _).comp_const_add (u (φ n) - 1) s
      have := dist_le_of_approx_trajectories_ODE (v := fun _ x => G x) (K := K) (a := 0) (b := t)
        (εf := ε) (εg := 0) (δ := dist (X (u (φ n) - 1)) p0) (fun _ => hG)
        (fun s _ => (hZ s).continuousAt.continuousWithinAt)
        (fun s _ => (hZ s).hasDerivWithinAt)
        (fun s hs => hT _ (by linarith [hs.1]) _ (hXS _ (by linarith [hs.1])))
        (fun s _ => (hY s).continuousAt.continuousWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
        (fun s _ => by simp) (by simp [hY0]) t ⟨ht0, le_rfl⟩
      simpa using this
    have hd : Tendsto (fun n => dist (X (u (φ n) - 1)) p0) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hlim
    rw [Metric.tendsto_atTop]
    intro η hη
    -- the Grönwall bound is `δ e^{Kt} + ε C`
    have hC : ∀ δ ε : ℝ, gronwallBound δ K ε t =
        δ * Real.exp (K * t) + ε * gronwallBound 0 K 1 t := by
      intro δ ε
      by_cases hK : (K : ℝ) = 0
      · simp [hK, gronwallBound_K0]
      · rw [gronwallBound_of_K_ne_0 hK, gronwallBound_of_K_ne_0 hK]; ring
    have hC0 : 0 ≤ gronwallBound 0 K 1 t := by
      have := gronwallBound_mono (δ := 0) (ε := 1) (K := K) le_rfl zero_le_one K.2 ht0
      simpa [gronwallBound_x0] using this
    set C := gronwallBound 0 K 1 t
    have h1 := hbound (η / (2 * (C + 1))) (by positivity)
    have h2 : ∀ᶠ n in atTop, dist (X (u (φ n) - 1)) p0 * Real.exp (K * t) < η / 2 := by
      have := hd.mul_const (Real.exp (K * t))
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h3, h4⟩ := hN n hn
    rw [hC] at h3
    have h5 : η / (2 * (C + 1)) * C ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    linarith
  refine ⟨Y, ?_, hY, fun t h0 h2 => ?_⟩
  · refine tendsto_nhds_unique (hconv 1 zero_le_one one_le_two) ?_
    simpa [Function.comp_def] using hup.comp hφ.tendsto_atTop
  · refine MapClusterPt.of_comp (φ := fun n => u (φ n) - 1 + t)
      (tendsto_atTop_add_const_right _ t hub) ?_
    exact (hconv t h0 h2).mapClusterPt

/-- At an interior local maximum `y'` vanishes and `y''` is not positive. -/
theorem gsp_no_interior_max {y y' : ℝ → ℝ} {t y'' : ℝ} (hy : ∀ s, HasDerivAt y (y' s) s)
    (hy' : HasDerivAt y' y'' t) (hmax : IsLocalMax y t) : y' t = 0 ∧ y'' ≤ 0 := by
  have h0 : y' t = 0 := hmax.hasDerivAt_eq_zero (hy t)
  refine ⟨h0, ?_⟩
  by_contra hn
  have hde : deriv y = y' := funext fun s => (hy s).deriv
  have hmin := isLocalMin_of_deriv_deriv_pos (f := y) (x₀ := t)
    (by rw [hde, hy'.deriv]; exact not_le.1 hn) (by rw [hde, h0]) (hy t).continuousAt
  have hc : y =ᶠ[𝓝 t] fun _ => y t := by
    filter_upwards [hmin, hmax] with s h1 h2 using le_antisymm h2 h1
  have h2 := hc.deriv.deriv_eq
  rw [hde, hy'.deriv] at h2
  simp only [deriv_const'] at h2
  exact hn h2.le

/-- Moving averages: a continuous `μ` with `|μ| ≤ B` on `ℝ` and `μ(t) → 0` can be written as
`μ = ν − ḣ` with `h, ν → 0`, `|h|, |ν| ≤ B`, and `ν` differentiable with bounded derivative
tending to `0`. (`ν(t) = ∫_t^{t+1} μ`.) -/
theorem gsp_average {μ : ℝ → ℝ} {B : ℝ} (hμ : Continuous μ) (hB : ∀ t, |μ t| ≤ B)
    (hlim : Tendsto μ atTop (𝓝 0)) :
    ∃ h ν ν' : ℝ → ℝ, (∀ t, HasDerivAt h (ν t - μ t) t) ∧ (∀ t, HasDerivAt ν (ν' t) t) ∧
      (∀ t, |h t| ≤ B) ∧ (∀ t, |ν t| ≤ B) ∧ (∀ t, |ν' t| ≤ 2 * B) ∧
      Tendsto h atTop (𝓝 0) ∧ Tendsto ν atTop (𝓝 0) ∧ Tendsto ν' atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, μ s
  have hM : ∀ t, HasDerivAt M (μ t) t := fun t => hμ.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun t => (hM t).continuousAt
  set J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, M s
  have hJ : ∀ t, HasDerivAt J (M t) t := fun t => hMc.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hJ1 : ∀ t, HasDerivAt (fun s => J (s + 1)) (M (t + 1)) t := fun t =>
    (hJ (t + 1)).comp_add_const t 1
  have hM1 : ∀ t, HasDerivAt (fun s => M (s + 1)) (μ (t + 1)) t := fun t =>
    (hM (t + 1)).comp_add_const t 1
  -- increments of `M` over at most one unit
  have hMd : ∀ (C t v : ℝ), 0 ≤ C → (∀ s, t ≤ s → |μ s| ≤ C) → t ≤ v → v ≤ t + 1 →
      |M v - M t| ≤ C := fun C t v hC0 hC h1 h2 => by
    have a1 := gsp_growth (C := -C) hM h1 fun s hs _ => (abs_le.1 (hC s hs)).1
    have a2 := gsp_growth_le (C := C) hM h1 fun s hs _ => (abs_le.1 (hC s hs)).2
    rw [abs_le]
    constructor <;> nlinarith
  have hJd : ∀ (C t : ℝ), 0 ≤ C → (∀ s, t ≤ s → |μ s| ≤ C) →
      |J (t + 1) - J t - M t| ≤ C := fun C t hC0 hC => by
    have a1 := gsp_growth (C := M t - C) hJ (by linarith : t ≤ t + 1) fun s h1 h2 => by
      linarith [(abs_le.1 (hMd C t s hC0 hC h1 h2)).1]
    have a2 := gsp_growth_le (C := M t + C) hJ (by linarith : t ≤ t + 1) fun s h1 h2 => by
      linarith [(abs_le.1 (hMd C t s hC0 hC h1 h2)).2]
    rw [abs_le]
    constructor <;> linarith
  have hev : ∀ ε, 0 < ε → ∃ T, ∀ t, T ≤ t → ∀ s, t ≤ s → |μ s| ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨T, fun t ht s hs => ?_⟩
    have := hT s (ht.trans hs)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hto : ∀ F : ℝ → ℝ, (∀ (C t : ℝ), 0 ≤ C → (∀ s, t ≤ s → |μ s| ≤ C) → |F t| ≤ C) →
      Tendsto F atTop (𝓝 0) := fun F hF => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := hev (ε / 2) (by linarith)
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [hF (ε / 2) t (by linarith) (hT t ht)]
  refine ⟨fun t => J (t + 1) - J t - M t, fun t => M (t + 1) - M t, fun t => μ (t + 1) - μ t,
    fun t => ((hJ1 t).sub (hJ t)).sub (hM t), fun t => (hM1 t).sub (hM t),
    fun t => hJd B t hB0 fun s _ => hB s,
    fun t => hMd B t _ hB0 (fun s _ => hB s) (by linarith) le_rfl, fun t => ?_, hto _ hJd,
    hto _ fun C t h0 hC => hMd C t _ h0 hC (by linarith) le_rfl, ?_⟩
  · have h1 := abs_le.1 (hB (t + 1))
    have h2 := abs_le.1 (hB t)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have := (hlim.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub hlim
    simpa using this

end SaddleODETools

end Acemoglu.TechnologyDiffusion
