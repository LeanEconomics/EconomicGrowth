/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXNecessity

/-!
# Trajectories of the detrended Ramsey system with a decaying forcing term

Acemoglu, *Introduction to Modern Economic Growth*, §20.1 (Exercise 20.6). Analysis of
`k̇ = F(k) − mk − z − a e^{−gt}`, `ż = z(φ(k) − r)/ε`, `φ = F'`, `g ≥ 0` (`krx_Trajectory`), the
detrended form of every Kongsamut–Rebelo–Xie equilibrium. No Inada condition is used; the steady
state `k*` with `φ(k*) = r` enters as a hypothesis where needed.

* `krx_traj_last_exit`, `krx_traj_trap`, `krx_traj_growth_ge`, `krx_traj_growth_le`: elementary
  crossing and comparison lemmas.
* `krx_traj_low`: a trajectory is eventually above every level `k₁` with `φ(k₁) > r`.
* `krx_traj_high`: at a level `k₂` with `m < φ(k₂) < r`, a trajectory is eventually below `k₂` or
  eventually above it.
* `krx_traj_z_bounded`: `z` is bounded when `k*` exists.
* `krx_traj_golden_false`: if `r ≤ m`, the discounted stock is bounded away from `0`.
* `krx_traj_tendsto`: if `m < r` and the discounted stock has lim inf `0`, then `k → k*`
  (for `a = 0` or `g > 0`).
* `krx_traj_tvc`: if `m < r` and the discounted stock has lim inf `0`, it tends to `0`
  (every `g ≥ 0`).
* `krx_traj_z_tendsto`: `z → F(k*) − mk*` when `k → k*`.
* `krx_traj_unique`: two trajectories from the same `k(0)` that satisfy the transversality condition
  coincide.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section DetrendedTrajectory

/-- A positive trajectory of `k̇ = F(k) − mk − z − a e^{−gt}`, `ż = z(φ(k) − r)/ε` on `[0, ∞)`,
with `φ = F' > 0` strictly decreasing, and `F(k) − kφ(k)` positive and increasing. -/
structure krx_Trajectory (F φ : ℝ → ℝ) (m r ε a g : ℝ) (k z : ℝ → ℝ) : Prop where
  ε_pos : 0 < ε
  g_nonneg : 0 ≤ g
  Fd : ∀ x, 0 < x → HasDerivAt F (φ x) x
  φ_pos : ∀ x, 0 < x → 0 < φ x
  φ_anti : StrictAntiOn φ (Ioi 0)
  φ_cont : ContinuousOn φ (Ioi 0)
  wage_pos : ∀ x, 0 < x → 0 < F x - x * φ x
  wage_mono : StrictMonoOn (fun x => F x - x * φ x) (Ioi 0)
  k_pos : ∀ t, 0 ≤ t → 0 < k t
  z_pos : ∀ t, 0 ≤ t → 0 < z t
  kd : ∀ t, 0 ≤ t → HasDerivAt k (F (k t) - m * k t - z t - a * Real.exp (-g * t)) t
  zd : ∀ t, 0 < t → HasDerivAt z (z t * ((φ (k t) - r) / ε)) t

/-- The last time at which a continuous path that ends below `b` is at `b`. -/
theorem krx_traj_last_exit {k : ℝ → ℝ} {b s t : ℝ} (hst : s ≤ t) (hc : ContinuousOn k (Icc s t))
    (hs : b ≤ k s) (ht : k t < b) :
    ∃ u, s ≤ u ∧ u < t ∧ k u = b ∧ ∀ v, u < v → v ≤ t → k v < b := by
  set S := Icc s t ∩ k ⁻¹' Ici b with hS
  have hcl : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, hs⟩
  obtain ⟨u, ⟨⟨hsu, hut⟩, hub⟩, hmax⟩ := hcl.exists_isGreatest hne
  have hub' : b ≤ k u := hub
  have hlt : u < t := lt_of_le_of_ne hut fun h => by rw [h] at hub'; linarith
  have hafter : ∀ v, u < v → v ≤ t → k v < b := fun v hv hvt => by
    by_contra hcon
    have := hmax ⟨⟨hsu.trans hv.le, hvt⟩, not_lt.mp hcon⟩
    linarith
  refine ⟨u, hsu, hlt, le_antisymm ?_ hub', hafter⟩
  by_contra hcon
  have hcon' : b < k u := not_le.mp hcon
  obtain ⟨v, hv, hvb⟩ := intermediate_value_Ioo' hlt.le
    (hc.mono (Icc_subset_Icc hsu le_rfl)) ⟨ht, hcon'⟩
  exact absurd (hafter v hv.1 hv.2.le) (by rw [hvb]; exact lt_irrefl b)

/-- A right local maximum has nonpositive derivative. -/
theorem krx_traj_deriv_nonpos {k : ℝ → ℝ} {v u t : ℝ} (hut : u < t) (hd : HasDerivAt k v u)
    (h : ∀ x, u < x → x ≤ t → k x ≤ k u) : v ≤ 0 := by
  have h1 : Tendsto (slope k u) (𝓝[>] u) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono u fun x hx => ne_of_gt hx)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hut] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [h x hx.1 hx.2]) (by linarith [hx.1])

/-- **Trapping.** If `k(s) ≤ b` and `k` has negative derivative whenever it is at `b` after having
stayed below `b` since `s`, then `k ≤ b` on `[s, ∞)`. -/
theorem krx_traj_trap {k : ℝ → ℝ} {b s : ℝ} (hc : ContinuousOn k (Ici s)) (hs : k s ≤ b)
    (h : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → k u ≤ b) → k t = b →
      ∃ v < 0, HasDerivAt k v t) : ∀ t, s ≤ t → k t ≤ b := by
  intro T hT
  set S := {t | ∀ u, s ≤ u → u ≤ t → k u ≤ b} with hS
  have hclosed : IsClosed (S ∩ Icc s T) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxI : x ∈ Icc s T := by
      have := closure_mono (inter_subset_right : S ∩ Icc s T ⊆ Icc s T) hx
      rwa [isClosed_Icc.closure_eq] at this
    refine ⟨fun u hsu hux => ?_, hxI⟩
    rcases hux.lt_or_eq with hlt | heq
    · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx (Ioi u) (Ioi_mem_nhds hlt)
      exact hy2.1 u hsu (le_of_lt hy1)
    · subst heq
      have h1 : Tendsto k (𝓝[S ∩ Icc s T] u) (𝓝 (k u)) :=
        (hc u hsu).mono_left (nhdsWithin_mono u fun y hy => hy.2.1)
      have : (𝓝[S ∩ Icc s T] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy.1 y hy.2.1 le_rfl
  have hsub := hclosed.Icc_subset_of_forall_exists_gt (a := s) (b := T)
    (fun u h1 h2 => by rw [le_antisymm h2 h1]; exact hs) (fun x hx y hy => by
      obtain ⟨hxS, hxs, hxT⟩ := hx
      have hxy : x < y := hy
      have hev : ∀ᶠ t in 𝓝[>] x, k t ≤ b := by
        rcases (hxS x hxs le_rfl).lt_or_eq with hlt | heq
        · have h1 : Tendsto k (𝓝[>] x) (𝓝 (k x)) :=
            (hc x hxs).mono_left (nhdsWithin_mono x fun y hy => hxs.trans (le_of_lt hy))
          filter_upwards [h1.eventually_lt_const hlt] with t ht using ht.le
        · obtain ⟨v, hv, hd⟩ := h x hxs hxS heq
          have h1 : Tendsto (slope k x) (𝓝[>] x) (𝓝 v) :=
            (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
              (nhdsWithin_mono x fun y hy => ne_of_gt hy)
          filter_upwards [h1.eventually_lt_const hv, self_mem_nhdsWithin] with t ht htx
          have htx' : x < t := htx
          rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htx')] at ht
          linarith
      obtain ⟨w, hw, hwS⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
      have hw' : x < w := hw
      refine ⟨min w y, fun u hsu huw => ?_, lt_min hw' hxy, min_le_right _ _⟩
      rcases le_or_gt u x with hux | hux
      · exact hxS u hsu hux
      · exact hwS ⟨hux, huw.trans (min_le_left _ _)⟩)
  exact hsub ⟨hT, le_rfl⟩ T hT le_rfl

/-- Growth at a rate of at least `c`. -/
theorem krx_traj_growth_ge {z w : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hz : ∀ u, s ≤ u → u ≤ t → 0 < z u) (hd : ∀ u, s ≤ u → u ≤ t → HasDerivAt z (z u * w u) u)
    (hw : ∀ u, s ≤ u → u ≤ t → c ≤ w u) : z s * Real.exp (c * (t - s)) ≤ z t := by
  have hd2 : ∀ u, s ≤ u → u ≤ t → HasDerivAt (fun u => z u * Real.exp (-c * (u - s)))
      (z u * (w u - c) * Real.exp (-c * (u - s))) u := fun u h1 h2 => by
    have he : HasDerivAt (fun u => Real.exp (-c * (u - s))) (Real.exp (-c * (u - s)) * (-c)) u := by
      simpa using (((hasDerivAt_id u).sub_const s).const_mul (-c)).exp
    exact ((hd u h1 h2).mul he).congr_deriv (by ring)
  have hmono : MonotoneOn (fun u => z u * Real.exp (-c * (u - s))) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun u hu => (hd2 u hu.1 hu.2).continuousAt.continuousWithinAt) (fun u hu => ?_)
      fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (hd2 u hu.1.le hu.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hd2 u hu.1.le hu.2.le).deriv]
      have := hz u hu.1.le hu.2.le
      have := hw u hu.1.le hu.2.le
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  have h1 := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
  calc z s * Real.exp (c * (t - s))
      ≤ z t * Real.exp (-c * (t - s)) * Real.exp (c * (t - s)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = z t := by
        rw [mul_assoc, ← Real.exp_add, show -c * (t - s) + c * (t - s) = 0 by ring,
          Real.exp_zero, mul_one]

/-- Growth at a rate of at most `c`. -/
theorem krx_traj_growth_le {z w : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hz : ∀ u, s ≤ u → u ≤ t → 0 < z u) (hd : ∀ u, s ≤ u → u ≤ t → HasDerivAt z (z u * w u) u)
    (hw : ∀ u, s ≤ u → u ≤ t → w u ≤ c) : z t ≤ z s * Real.exp (c * (t - s)) := by
  have h := krx_traj_growth_ge (z := fun u => (z u)⁻¹) (w := fun u => -w u) (c := -c) hst
    (fun u h1 h2 => inv_pos.mpr (hz u h1 h2))
    (fun u h1 h2 => by
      have h0 := (hz u h1 h2).ne'
      exact ((hd u h1 h2).inv h0).congr_deriv (by field_simp))
    (fun u h1 h2 => neg_le_neg (hw u h1 h2))
  have hzt := hz t hst le_rfl
  have hzs := hz s le_rfl hst
  have h2 := mul_le_mul_of_nonneg_left h (mul_pos hzs hzt).le
  have e1 : z s * z t * ((z s)⁻¹ * Real.exp (-c * (t - s))) =
      z t * Real.exp (-c * (t - s)) := by field_simp
  have e2 : z s * z t * (z t)⁻¹ = z s := by field_simp
  rw [e1, e2] at h2
  calc z t = z t * Real.exp (-c * (t - s)) * Real.exp (c * (t - s)) := by
        rw [mul_assoc, ← Real.exp_add, show -c * (t - s) + c * (t - s) = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ z s * Real.exp (c * (t - s)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- A path whose derivative is eventually at most `−1` is not eventually positive. -/
theorem krx_traj_not_falling {k v : ℝ → ℝ} {T : ℝ} (hd : ∀ t, T ≤ t → HasDerivAt k (v t) t)
    (hv : ∀ t, T ≤ t → v t ≤ -1) (hpos : ∀ t, T ≤ t → 0 < k t) : False := by
  have hanti : AntitoneOn (fun t => k t + t) (Ici T) := by
    have hd2 : ∀ t, T ≤ t → HasDerivAt (fun t => k t + t) (v t + 1) t := fun t ht =>
      (hd t ht).add (hasDerivAt_id' t)
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hd2 t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hd2 t (le_of_lt ht)).deriv]
      linarith [hv t (le_of_lt ht)]
  have h0 := hpos T le_rfl
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : T ≤ T + k T))
    (by linarith)
  have h2 := hpos (T + k T) (by linarith)
  simp only at h1
  linarith

/-- `F` is strictly increasing on `(0, ∞)`. -/
theorem krx_traj_F_mono {F φ k z : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) : StrictMonoOn F (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (h.Fd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(h.Fd x hx).deriv]
  exact h.φ_pos x hx

/-- On `(0, b]`, `F(k) − mk − a e^{−gt} ≤ F(b) + |m|b + |a|`. -/
theorem krx_traj_drift_le {F φ k z : ℝ → ℝ} {m r ε a g b : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) {x t : ℝ} (hx : 0 < x) (hxb : x ≤ b) (ht : 0 ≤ t) :
    F x - m * x - a * Real.exp (-g * t) ≤ F b + |m| * b + |a| := by
  have h1 : F x ≤ F b := (krx_traj_F_mono h).monotoneOn hx (hx.trans_le hxb) hxb
  have h2 : -(m * x) ≤ |m| * b := by
    have := neg_abs_le m
    have := abs_nonneg m
    nlinarith
  have h3 : Real.exp (-g * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg h.g_nonneg ht]
  have h4 : -(a * Real.exp (-g * t)) ≤ |a| := by
    have := neg_abs_le a
    have := abs_nonneg a
    nlinarith [Real.exp_pos (-g * t)]
  linarith

/-- The forcing term is eventually small when `g ≠ 0`. -/
theorem krx_traj_forcing {a g : ℝ} (hg : a = 0 ∨ 0 < g) :
    Tendsto (fun t => a * Real.exp (-g * t)) atTop (𝓝 0) := by
  rcases hg with h | h
  · simp [h]
  · simpa using (krx_exp_neg_tendsto h).const_mul a

/-- Algebra of an excursion below a level: `z₀ ≥ ζ − a₀`, growth of `z` at rate `≥ c`. -/
theorem krx_traj_alg_low {ζ a0 g c τ z0 z1 : ℝ} (hc : 0 < c) (hg : 0 ≤ g) (hτ : 0 < τ)
    (hz0 : 0 < z0) (h0 : ζ - a0 ≤ z0) (h1 : z0 * Real.exp (c * τ) ≤ z1)
    (hs : ζ ≤ 0 ∨ g = 0 ∨ a0 * (1 + g / c) < ζ) :
    ζ - a0 * Real.exp (-g * τ) < z1 := by
  have hP : c * τ + 1 ≤ Real.exp (c * τ) := Real.add_one_le_exp _
  have hq0 : 0 < Real.exp (-g * τ) := Real.exp_pos _
  have hq1 : Real.exp (-g * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hg hτ.le]
  have hq : -g * τ + 1 ≤ Real.exp (-g * τ) := Real.add_one_le_exp _
  set P := Real.exp (c * τ)
  set q := Real.exp (-g * τ)
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have hz01 : z0 < z1 := by nlinarith
  rcases le_or_gt a0 0 with ha | ha
  · nlinarith
  rcases hs with hs | hs | hs
  · nlinarith [mul_pos ha hq0]
  · have : q = 1 := by simp only [q, hs, neg_zero, zero_mul, Real.exp_zero]
    rw [this]; linarith
  · have h2 : a0 * (g * τ) ≤ a0 * (g / c) * (P - 1) := by
      have : g * τ = g / c * (c * τ) := by field_simp
      rw [this, mul_assoc]
      have h3 : g / c * (c * τ) ≤ g / c * (P - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hg hc.le)
      exact mul_le_mul_of_nonneg_left h3 ha.le
    have h3 : a0 * (1 - q) ≤ a0 * (g * τ) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h4 : a0 * (1 + g / c) * (P - 1) < ζ * (P - 1) :=
      mul_lt_mul_of_pos_right hs (by linarith)
    have h5 : (ζ - a0) * P ≤ z0 * P := mul_le_mul_of_nonneg_right h0 (by linarith)
    nlinarith

/-- Algebra of an excursion above a level: `z₀ ≤ ζ − a₀`, decay of `z` at rate `≥ c`. -/
theorem krx_traj_alg_high {ζ a0 g c τ z0 z1 : ℝ} (hc : 0 < c) (hg : 0 ≤ g) (hτ : 0 < τ)
    (hz0 : 0 < z0) (h0 : z0 ≤ ζ - a0) (h1 : z1 ≤ z0 * Real.exp (-c * τ))
    (hs : -a0 * (g / c) < ζ) : z1 < ζ - a0 * Real.exp (-g * τ) := by
  have hp0 : 0 < Real.exp (-c * τ) := Real.exp_pos _
  have hP : c * τ + 1 ≤ Real.exp (c * τ) := Real.add_one_le_exp _
  have hPp : Real.exp (c * τ) * Real.exp (-c * τ) = 1 := by
    rw [← Real.exp_add, show c * τ + -c * τ = 0 by ring, Real.exp_zero]
  have hq : Real.exp (-c * τ) * ((c - g) * τ + 1) ≤ Real.exp (-g * τ) := by
    have h2 : Real.exp (-g * τ) = Real.exp (-c * τ) * Real.exp ((c - g) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp0.le
  have hq1 : Real.exp (-g * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hg hτ.le]
  set P := Real.exp (c * τ)
  set p := Real.exp (-c * τ)
  set q := Real.exp (-g * τ)
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have h1p : p * (c * τ) ≤ 1 - p := by nlinarith
  have hp1 : p < 1 := by nlinarith [mul_pos hp0 hcτ]
  rcases le_or_gt 0 a0 with ha | ha
  · nlinarith
  · have hb : 0 < -a0 := by linarith
    have e : -a0 * (g * τ) = -a0 * (g / c) * (c * τ) := by field_simp
    have h2 : -a0 * (g * τ) < ζ * (c * τ) := by
      rw [e]; exact mul_lt_mul_of_pos_right hs hcτ
    have h3 : p * (-a0 * (g * τ)) < p * (ζ * (c * τ)) := mul_lt_mul_of_pos_left h2 hp0
    have h4 : -a0 * (p - q) ≤ -a0 * (p * (g * τ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hb.le
      nlinarith [mul_pos hp0 hcτ]
    have hζ : 0 < ζ := by
      have : 0 ≤ -a0 * (g / c) := mul_nonneg hb.le (div_nonneg hg hc.le)
      linarith
    have h5 : ζ * (p * (c * τ)) ≤ ζ * (1 - p) := mul_le_mul_of_nonneg_left h1p hζ.le
    have h6 : z0 * p ≤ (ζ - a0) * p := mul_le_mul_of_nonneg_right h0 hp0.le
    nlinarith

/-- A trajectory cannot stay below a level `k₁` with `φ(k₁) > r`: consumption would explode. -/
theorem krx_traj_not_stuck {F φ k z : ℝ → ℝ} {m r ε a g k1 T : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk1 : 0 < k1) (hr : r < φ k1) (hT : 0 < T)
    (hle : ∀ t, T ≤ t → k t ≤ k1) : False := by
  set c := (φ k1 - r) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  have hw : ∀ t, T ≤ t → c ≤ (φ (k t) - r) / ε := fun t ht => by
    have := h.φ_anti.antitoneOn (h.k_pos t (hT.le.trans ht)) hk1 (hle t ht)
    exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le
  set M := F k1 + |m| * k1 + |a| + 1 with hM
  have hzT := h.z_pos T hT.le
  have hlim : Tendsto (fun t => z T * Real.exp (c * (t - T))) atTop atTop := by
    refine Tendsto.const_mul_atTop hzT (Real.tendsto_exp_atTop.comp ?_)
    exact Tendsto.const_mul_atTop hcpos (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop M)
  have hTT : ∀ t, max T T1 ≤ t → T ≤ t := fun t ht => (le_max_left _ _).trans ht
  refine krx_traj_not_falling (k := k) (T := max T T1)
    (fun t ht => h.kd t (hT.le.trans (hTT t ht))) (fun t ht => ?_)
    fun t ht => h.k_pos t (hT.le.trans (hTT t ht))
  have h1 := krx_traj_growth_ge (z := z) (w := fun t => (φ (k t) - r) / ε) (c := c)
    (hTT t ht) (fun u h1 _ => h.z_pos u (hT.le.trans h1))
    (fun u h1 _ => h.zd u (hT.trans_le h1)) fun u h1 _ => hw u h1
  have h2 := hT1 t ((le_max_right _ _).trans ht)
  have h0 : 0 ≤ t := hT.le.trans (hTT t ht)
  have h3 := krx_traj_drift_le h (t := t) (h.k_pos t h0) (hle t (hTT t ht)) h0
  linarith

/-- **Lower levels.** If `φ(k₁) > r`, every trajectory is eventually above `k₁` (`g ≥ 0`). -/
theorem krx_traj_low {F φ k z : ℝ → ℝ} {m r ε a g k1 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk1 : 0 < k1) (hr : r < φ k1) :
    ∀ᶠ t in atTop, k1 ≤ k t := by
  set c := (φ k1 - r) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  set ζ := F k1 - m * k1 with hζ
  have hsmall : ∀ᶠ t in atTop, ζ ≤ 0 ∨ g = 0 ∨ a * Real.exp (-g * t) * (1 + g / c) < ζ := by
    rcases le_or_gt ζ 0 with h1 | h1
    · exact Eventually.of_forall fun t => Or.inl h1
    rcases h.g_nonneg.eq_or_lt with h2 | h2
    · exact Eventually.of_forall fun t => Or.inr (Or.inl h2.symm)
    have h3 := (krx_traj_forcing (a := a) (Or.inr h2)).mul_const (1 + g / c)
    rw [zero_mul] at h3
    filter_upwards [h3.eventually_lt_const h1] with t ht using Or.inr (Or.inr ht)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  by_contra hcon
  have hfreq : ∃ᶠ t in atTop, k t < k1 := by
    simpa only [not_eventually, not_le] using hcon
  obtain ⟨b1, hb1, hkb1⟩ := (frequently_atTop.mp hfreq) (max T 1)
  have hb1T : T ≤ b1 := (le_max_left _ _).trans hb1
  have hb10 : 0 < b1 := one_pos.trans_le ((le_max_right _ _).trans hb1)
  by_cases hall : ∀ t, b1 ≤ t → k t ≤ k1
  · exact krx_traj_not_stuck h hk1 hr hb10 hall
  push Not at hall
  obtain ⟨t3, ht3, hkt3⟩ := hall
  obtain ⟨b, hb, hkb⟩ := (frequently_atTop.mp hfreq) t3
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (h.kd t ht).continuousAt.continuousWithinAt
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := krx_traj_last_exit hb
    (hkc.mono fun x hx => (hb10.le.trans ht3).trans hx.1) hkt3.le hkb
  have hu0 : 0 < u := hb10.trans_le (ht3.trans hu1)
  have hd0 : F k1 - m * k1 - z u - a * Real.exp (-g * u) ≤ 0 := by
    have := krx_traj_deriv_nonpos hu2 (h.kd u hu0.le) fun x h1 h2 => by
      rw [hu3]; exact (hu4 x h1 h2).le
    rwa [hu3] at this
  refine krx_traj_not_stuck h hk1 hr (hu0.trans hu2) (krx_traj_trap (s := b) (b := k1)
    (hkc.mono fun x hx => (hu0.trans hu2).le.trans hx) hkb.le fun t ht hhist hkt => ?_)
  have hut : u < t := hu2.trans_le ht
  refine ⟨_, ?_, h.kd t (hu0.trans hut).le⟩
  rw [hkt]
  have hbelow : ∀ v, u ≤ v → v ≤ t → k v ≤ k1 := fun v h1 h2 => by
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, hu3]
    rcases le_or_gt v b with h4 | h4
    · exact (hu4 v h3 h4).le
    · exact hhist v h4.le h2
  have hgrow := krx_traj_growth_ge (z := z) (w := fun t => (φ (k t) - r) / ε) (c := c)
    hut.le (fun v h1 _ => h.z_pos v (hu0.le.trans h1))
    (fun v h1 _ => h.zd v (hu0.trans_le h1)) fun v h1 h2 => by
      have := h.φ_anti.antitoneOn (h.k_pos v (hu0.le.trans h1)) hk1 (hbelow v h1 h2)
      exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le
  have halg := krx_traj_alg_low (ζ := ζ) (a0 := a * Real.exp (-g * u)) hcpos h.g_nonneg
    (sub_pos.mpr hut) (h.z_pos u hu0.le) (by linarith) hgrow
    (hT u (hb1T.trans (ht3.trans hu1)))
  have e : a * Real.exp (-g * u) * Real.exp (-g * (t - u)) = a * Real.exp (-g * t) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e] at halg
  linarith

/-- **Upper levels.** If `φ(k₂) < r` and `F(k₂) > mk₂`, every trajectory is eventually below
`k₂` or eventually above it (`g ≥ 0`). -/
theorem krx_traj_high {F φ k z : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hζ : 0 < F k2 - m * k2) :
    (∀ᶠ t in atTop, k t ≤ k2) ∨ ∀ᶠ t in atTop, k2 ≤ k t := by
  set c := (r - φ k2) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  have hsmall : ∀ᶠ t in atTop, -(a * Real.exp (-g * t)) * (g / c) < F k2 - m * k2 := by
    rcases h.g_nonneg.eq_or_lt with h2 | h2
    · refine Eventually.of_forall fun t => ?_
      rw [← h2]; simpa using hζ
    have h3 := (krx_traj_forcing (a := a) (Or.inr h2)).neg.mul_const (g / c)
    rw [neg_zero, zero_mul] at h3
    exact h3.eventually_lt_const hζ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hf1, hf2⟩ := hcon
  have hf1' : ∃ᶠ t in atTop, k2 < k t := by simpa only [not_eventually, not_le] using hf1
  have hf2' : ∃ᶠ t in atTop, k t < k2 := by simpa only [not_eventually, not_le] using hf2
  obtain ⟨t3, ht3, hkt3⟩ := (frequently_atTop.mp hf2') (max T 1)
  have ht3T : T ≤ t3 := (le_max_left _ _).trans ht3
  have ht30 : 0 < t3 := one_pos.trans_le ((le_max_right _ _).trans ht3)
  obtain ⟨b, hb, hkb⟩ := (frequently_atTop.mp hf1') t3
  have hkc : ContinuousOn (fun t => -k t) (Ici 0) := fun t ht =>
    (h.kd t ht).neg.continuousAt.continuousWithinAt
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := krx_traj_last_exit (k := fun t => -k t) (b := -k2) hb
    (hkc.mono fun x hx => ht30.le.trans hx.1) (neg_le_neg hkt3.le) (neg_lt_neg hkb)
  have hu0 : 0 < u := ht30.trans_le hu1
  have hu3' : k u = k2 := neg_injective hu3
  have hd0 : -(F k2 - m * k2 - z u - a * Real.exp (-g * u)) ≤ 0 := by
    have := krx_traj_deriv_nonpos hu2 (h.kd u hu0.le).neg fun x h1 h2 => by
      have := hu4 x h1 h2
      simp only [Pi.neg_apply, hu3']
      exact this.le
    rwa [hu3'] at this
  have hstay := krx_traj_trap (k := fun t => -k t) (s := b) (b := -k2)
    (hkc.mono fun x hx => (hu0.trans hu2).le.trans hx) (neg_lt_neg hkb).le
    fun t ht hhist hkt => by
      have hut : u < t := hu2.trans_le ht
      refine ⟨_, ?_, (h.kd t (hu0.trans hut).le).neg⟩
      have hkt' : k t = k2 := neg_injective hkt
      rw [hkt']
      have habove : ∀ v, u ≤ v → v ≤ t → k2 ≤ k v := fun v h1 h2 => by
        rcases h1.eq_or_lt with h3 | h3
        · rw [← h3, hu3']
        rcases le_or_gt v b with h4 | h4
        · exact (neg_lt_neg_iff.mp (hu4 v h3 h4)).le
        · exact neg_le_neg_iff.mp (hhist v h4.le h2)
      have hdecay := krx_traj_growth_le (z := z) (w := fun t => (φ (k t) - r) / ε) (c := -c)
        hut.le (fun v h1 _ => h.z_pos v (hu0.le.trans h1))
        (fun v h1 _ => h.zd v (hu0.trans_le h1)) fun v h1 h2 => by
          have := h.φ_anti.antitoneOn hk2 (h.k_pos v (hu0.le.trans h1)) (habove v h1 h2)
          rw [hc, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le
      have halg := krx_traj_alg_high (ζ := F k2 - m * k2) (a0 := a * Real.exp (-g * u)) hcpos
        h.g_nonneg (sub_pos.mpr hut) (h.z_pos u hu0.le) (by linarith) hdecay
        (hT u (ht3T.trans hu1))
      have e : a * Real.exp (-g * u) * Real.exp (-g * (t - u)) = a * Real.exp (-g * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [e] at halg
      linarith
  obtain ⟨t4, ht4, hkt4⟩ := (frequently_atTop.mp hf2') b
  have := hstay t4 ht4
  linarith

/-- With a steady state `φ(k*) = r`, consumption `z` is bounded for late `t`. -/
theorem krx_traj_z_bounded {F φ k z : ℝ → ℝ} {m r ε a g ks : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hks : 0 < ks) (hr : φ ks = r) :
    ∃ B, 0 < B ∧ ∀ t, 1 ≤ t → z t ≤ B := by
  set M := F ks + |m| * ks + |a| with hM
  refine ⟨max (z 1) (M + 1), (h.z_pos 1 zero_le_one).trans_le (le_max_left _ _), ?_⟩
  set B := max (z 1) (M + 1) with hB
  by_contra hcon
  push Not at hcon
  obtain ⟨t2, ht2, hzt2⟩ := hcon
  have hzc : ContinuousOn (fun t => -z t) (Icc 1 t2) := fun t ht =>
    (h.zd t (one_pos.trans_le ht.1)).neg.continuousAt.continuousWithinAt
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := krx_traj_last_exit (k := fun t => -z t) (b := -B) ht2 hzc
    (neg_le_neg (le_max_left _ _)) (neg_lt_neg hzt2)
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hzs : z s = B := neg_injective hs3
  have hzspos := h.z_pos s hs0.le
  have hks1 : k s ≤ ks := by
    have h1 := krx_traj_deriv_nonpos hs2 (h.zd s hs0).neg fun x h1 h2 => by
      have := hs4 x h1 h2
      simp only [Pi.neg_apply, hzs]
      exact this.le
    have h2 : 0 ≤ (φ (k s) - r) / ε := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hzspos (not_le.mp hneg)
      linarith
    have h3 : 0 ≤ φ (k s) - r := by
      by_contra hneg
      have := div_neg_of_neg_of_pos (not_le.mp hneg) h.ε_pos
      linarith
    by_contra hgt
    have := h.φ_anti hks (h.k_pos s hs0.le) (not_le.mp hgt)
    linarith
  have hkc : ContinuousOn k (Ici s) := fun t ht =>
    (h.kd t (hs0.le.trans ht)).continuousAt.continuousWithinAt
  have hzge : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → k u ≤ ks) → B ≤ z t := fun t ht hh => by
    have := krx_traj_growth_ge (z := z) (w := fun t => (φ (k t) - r) / ε) (c := 0) ht
      (fun v h1 _ => h.z_pos v (hs0.le.trans h1)) (fun v h1 _ => h.zd v (hs0.trans_le h1))
      fun v h1 h2 => by
        have := h.φ_anti.antitoneOn (h.k_pos v (hs0.le.trans h1)) hks (hh v h1 h2)
        exact div_nonneg (by linarith) h.ε_pos.le
    rwa [zero_mul, Real.exp_zero, mul_one, hzs] at this
  have hdrift : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → k u ≤ ks) →
      F (k t) - m * k t - z t - a * Real.exp (-g * t) ≤ -1 := fun t ht hh => by
    have h1 := hzge t ht hh
    have h2 := krx_traj_drift_le h (h.k_pos t (hs0.le.trans ht)) (hh t ht le_rfl)
      (hs0.le.trans ht)
    have h3 : M + 1 ≤ B := le_max_right _ _
    linarith
  have hstay := krx_traj_trap hkc hks1 fun t ht hh _ =>
    ⟨_, (hdrift t ht hh).trans_lt (by norm_num), h.kd t (hs0.le.trans ht)⟩
  exact krx_traj_not_falling (fun t ht => h.kd t (hs0.le.trans ht))
    (fun t ht => hdrift t ht fun u h1 _ => hstay u h1) fun t ht => h.k_pos t (hs0.le.trans ht)

/-- The discounted stock `e·k` has derivative `e(F(k) − kφ(k) − z − a e^{−gt})`. -/
theorem krx_traj_stock_hasDerivAt {F φ k z e : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => e t * k t)
      (e t * (F (k t) - k t * φ (k t) - z t - a * Real.exp (-g * t))) t :=
  ((hed t ht).mul (h.kd t ht.le)).congr_deriv (by ring)

/-- If `k` is eventually below a level `k₂` with `φ(k₂) > m`, the discounted stock tends to
`0`. -/
theorem krx_traj_tvc_of_below {F φ k z e : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hk2 : 0 < k2)
    (hm : m < φ k2) (hle : ∀ᶠ t in atTop, k t ≤ k2) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hle
  set T := max T0 1 with hT
  have hTpos : 0 < T := one_pos.trans_le (le_max_right _ _)
  set c := φ k2 - m with hc
  have hcpos : 0 < c := by linarith
  have hbound : ∀ t, T ≤ t → e t ≤ e T * Real.exp (-c * (t - T)) := fun t ht =>
    krx_traj_growth_le (w := fun t => m - φ (k t)) ht (fun u h1 _ => he u (hTpos.le.trans h1))
      (fun u h1 _ => hed u (hTpos.trans_le h1)) fun u h1 _ => by
        have := h.φ_anti.antitoneOn (h.k_pos u (hTpos.le.trans h1)) hk2
          (hT0 u ((le_max_left _ _).trans h1))
        linarith
  have hlim : Tendsto (fun t => e T * Real.exp (-c * (t - T)) * k2) atTop (𝓝 0) := by
    have h1 := (krx_exp_neg_tendsto hcpos).const_mul (e T * Real.exp (c * T) * k2)
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [show -c * (t - T) = c * T + -c * t by ring, Real.exp_add]; ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with t ht using
      (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 := hTpos.le.trans ht
    exact mul_le_mul (hbound t ht) (hT0 t ((le_max_left _ _).trans ht)) (h.k_pos t ht0).le
      (mul_pos (he T hTpos.le) (Real.exp_pos _)).le

/-- If `k` is eventually above a level `k₂` with `φ(k₂) < r`, then `z → 0`. -/
theorem krx_traj_z_zero {F φ k z : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hge : ∀ᶠ t in atTop, k2 ≤ k t) : Tendsto z atTop (𝓝 0) := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hge
  set T := max T0 1 with hT
  have hTpos : 0 < T := one_pos.trans_le (le_max_right _ _)
  set c := (r - φ k2) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  have hlim : Tendsto (fun t => z T * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
    have h1 := (krx_exp_neg_tendsto hcpos).const_mul (z T * Real.exp (c * T))
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [show -c * (t - T) = c * T + -c * t by ring, Real.exp_add]; ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with t ht using (h.z_pos t ht).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    refine krx_traj_growth_le (w := fun t => (φ (k t) - r) / ε) ht
      (fun u h1 _ => h.z_pos u (hTpos.le.trans h1)) (fun u h1 _ => h.zd u (hTpos.trans_le h1))
      fun u h1 _ => ?_
    have h2 := hT0 u ((le_max_left _ _).trans h1)
    have := h.φ_anti.antitoneOn hk2 (h.k_pos u (hTpos.le.trans h1)) h2
    rw [hc, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le

/-- If the discounted stock is nondecreasing from some date, its lim inf is positive. -/
theorem krx_traj_liminf_of_mono {F φ k z e : ℝ → ℝ} {m r ε a g T : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hT : 0 < T)
    (hy : ∀ t, T ≤ t → 0 ≤ F (k t) - k t * φ (k t) - z t - a * Real.exp (-g * t)) :
    ∃ η > 0, ∀ᶠ t in atTop, η ≤ e t * k t := by
  refine ⟨e T * k T, mul_pos (he T hT.le) (h.k_pos T hT.le), ?_⟩
  have hmono : MonotoneOn (fun t => e t * k t) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun t ht =>
      (krx_traj_stock_hasDerivAt h hed (hT.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (krx_traj_stock_hasDerivAt h hed
        (hT.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : T < t := ht
      rw [(krx_traj_stock_hasDerivAt h hed (hT.trans ht')).deriv]
      exact mul_nonneg (he t (hT.trans ht').le).le (hy t ht'.le)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact hmono (mem_Ici.mpr le_rfl) ht ht

/-- **Over-accumulation.** If `k` is eventually above a level `k₂` with `φ(k₂) < r` (and the
forcing term vanishes), the discounted stock is eventually bounded away from `0`. -/
theorem krx_traj_not_above {F φ k z e : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hag : a = 0 ∨ 0 < g) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hge : ∀ᶠ t in atTop, k2 ≤ k t) : ∃ η > 0, ∀ᶠ t in atTop, η ≤ e t * k t := by
  have hz := (krx_traj_z_zero h hk2 hr hge).add (krx_traj_forcing hag)
  rw [add_zero] at hz
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hz.eventually_lt_const (h.wage_pos k2 hk2)).and hge)
  refine krx_traj_liminf_of_mono h he hed (T := max T 1) (one_pos.trans_le (le_max_right _ _))
    fun t ht => ?_
  obtain ⟨h1, h2⟩ := hT t ((le_max_left _ _).trans ht)
  have h3 := h.wage_mono.monotoneOn hk2 (hk2.trans_le h2) h2
  linarith

/-- **Convergence.** Let `φ(k*) = r > m`, with `a = 0` or `g > 0`. A trajectory whose discounted
stock has lim inf `0` converges: `k → k*`. -/
theorem krx_traj_tendsto {F φ k z e : ℝ → ℝ} {m r ε a g ks : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hag : a = 0 ∨ 0 < g) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hks : 0 < ks) (hr : φ ks = r)
    (hmr : m < r) (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) :
    Tendsto k atTop (𝓝 ks) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have h1 : max b (ks / 2) < ks := max_lt hb (half_lt_self hks)
    obtain ⟨k1, hk1, hk1'⟩ := exists_between h1
    have hk10 : 0 < k1 := (half_pos hks).trans_le ((le_max_right _ _).trans hk1.le)
    filter_upwards [krx_traj_low h hk10 (by rw [← hr]; exact h.φ_anti hk10 hks hk1')]
      with t ht
    exact ((le_max_left _ _).trans_lt hk1).trans_le ht
  · intro b hb
    have hcts : ContinuousAt φ ks := h.φ_cont.continuousAt (Ioi_mem_nhds hks)
    have h1 : ∀ᶠ x in 𝓝[>] ks, m < φ x :=
      (hcts.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rw [hr]; exact hmr)
    obtain ⟨k2, hk2m, hk2⟩ := (h1.and (Ioo_mem_nhdsGT hb)).exists
    have hk20 : 0 < k2 := hks.trans hk2.1
    have hk2r : φ k2 < r := by rw [← hr]; exact h.φ_anti hks hk20 hk2.1
    have hζ : 0 < F k2 - m * k2 := by
      have := h.wage_pos k2 hk20
      nlinarith
    rcases krx_traj_high h hk20 hk2r hζ with h2 | h2
    · filter_upwards [h2] with t ht using ht.trans_lt hk2.2
    · obtain ⟨η, hη, h3⟩ := krx_traj_not_above h hag he hed hk20 hk2r h2
      obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
      linarith

/-- A nonnegative path that is eventually nonincreasing and has lim inf `0` tends to `0`. -/
theorem krx_traj_antitone_tendsto {q : ℝ → ℝ} {T : ℝ} (hq : ∀ t, T ≤ t → 0 ≤ q t)
    (hanti : AntitoneOn q (Ici T)) (hlim : ∀ η > 0, ∃ᶠ t in atTop, q t < η) :
    Tendsto q atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop T] with t ht using hb.trans_le (hq t ht)
  · obtain ⟨s, hs, hsb⟩ := (frequently_atTop.mp (hlim b hb)) T
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (hanti hs (mem_Ici.mpr (hs.trans ht)) ht).trans_lt hsb

/-- **Transversality for a constant forcing term** (`g = 0`): a trajectory eventually above a
level `k₂` with `φ(k₂) < r`, whose discounted stock has lim inf `0`, satisfies the transversality
condition. The discounted investment `e·k̇` is increasing there, so `k` is eventually monotone. -/
theorem krx_traj_tvc_const {F φ k z e : ℝ → ℝ} {m r ε a k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hge : ∀ᶠ t in atTop, k2 ≤ k t) (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  obtain ⟨T0, hT0'⟩ := eventually_atTop.mp hge
  set T := max T0 1 with hTdef
  have hT : 0 < T := one_pos.trans_le (le_max_right _ _)
  have hT0 : ∀ t, T ≤ t → k2 ≤ k t := fun t ht => hT0' t ((le_max_left _ _).trans ht)
  have hexp : ∀ t : ℝ, a * Real.exp (-0 * t) = a := fun t => by simp
  have hkd : ∀ t, 0 ≤ t → HasDerivAt k (F (k t) - m * k t - z t - a) t := fun t ht => by
    have := h.kd t ht; rwa [hexp] at this
  have hzneg : ∀ t, T ≤ t → z t * ((φ (k t) - r) / ε) < 0 := fun t ht => by
    have h1 := h.φ_anti.antitoneOn hk2 (h.k_pos t (hT.le.trans ht)) (hT0 t ht)
    exact mul_neg_of_pos_of_neg (h.z_pos t (hT.le.trans ht))
      (div_neg_of_neg_of_pos (by linarith) h.ε_pos)
  -- `W = e k̇` is increasing
  set W : ℝ → ℝ := fun t => e t * (F (k t) - m * k t - z t - a) with hW
  have hWd : ∀ t, T ≤ t → HasDerivAt W (-(e t * (z t * ((φ (k t) - r) / ε)))) t := fun t ht => by
    have ht0 := hT.trans_le ht
    have h1 := (h.Fd (k t) (h.k_pos t ht0.le)).comp t (hkd t ht0.le)
    exact ((hed t ht0).mul (((h1.sub ((hkd t ht0.le).const_mul m)).sub (h.zd t ht0)).sub_const
      a)).congr_deriv (by simp only [Function.comp, Pi.sub_apply]; ring)
  have hWmono : MonotoneOn W (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht => (hWd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hWd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : T ≤ t := le_of_lt ht
      rw [(hWd t ht').deriv]
      have := mul_neg_of_pos_of_neg (he t (hT.le.trans ht')) (hzneg t ht')
      linarith
  have hkc : ∀ S, T ≤ S → ContinuousOn k (Ici S) := fun S hS t ht =>
    (hkd t (hT.le.trans (hS.trans ht))).continuousAt.continuousWithinAt
  by_cases hsign : ∃ S, T ≤ S ∧ 0 ≤ W S
  · -- `k` is nondecreasing from `S`
    obtain ⟨S, hS, hWS⟩ := hsign
    have hS0 : 0 < S := hT.trans_le hS
    have hkmono : MonotoneOn k (Ici S) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici S) (hkc S hS) (fun t ht => ?_)
        fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (hkd t (hS0.trans ht).le).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : S < t := ht
        rw [(hkd t (hS0.trans ht').le).deriv]
        have h1 : 0 ≤ W t := hWS.trans (hWmono hS (hS.trans ht'.le) ht'.le)
        exact nonneg_of_mul_nonneg_right h1 (he t (hS0.trans ht').le)
    have hzanti : AntitoneOn z (Ici S) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici S)
        (fun t ht => (h.zd t (hS0.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (h.zd t (hS0.trans ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : S < t := ht
        rw [(h.zd t (hS0.trans ht')).deriv]
        exact (hzneg t (hS.trans ht'.le)).le
    have hymono : ∀ s t, S ≤ s → s ≤ t → F (k s) - k s * φ (k s) - z s ≤
        F (k t) - k t * φ (k t) - z t := fun s t hs hst => by
      have h1 := h.wage_mono.monotoneOn (h.k_pos s (hS0.le.trans hs))
        (h.k_pos t (hS0.le.trans (hs.trans hst))) (hkmono hs (hs.trans hst) hst)
      have h2 := hzanti hs (hs.trans hst : S ≤ t) hst
      linarith
    by_cases hy : ∃ s, S ≤ s ∧ 0 ≤ F (k s) - k s * φ (k s) - z s - a
    · obtain ⟨s, hs, hys⟩ := hy
      obtain ⟨η, hη, h3⟩ := krx_traj_liminf_of_mono h he hed (hS0.trans_le hs) fun t ht => by
        rw [hexp]; linarith [hymono s t hs ht]
      obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
      linarith
    · push Not at hy
      refine krx_traj_antitone_tendsto (T := S)
        (fun t ht => (mul_pos (he t (hS0.le.trans ht)) (h.k_pos t (hS0.le.trans ht))).le) ?_ hlim
      refine antitoneOn_of_deriv_nonpos (convex_Ici S) (fun t ht =>
        (krx_traj_stock_hasDerivAt h hed (hS0.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (krx_traj_stock_hasDerivAt h hed
          (hS0.trans ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : S < t := ht
        rw [(krx_traj_stock_hasDerivAt h hed (hS0.trans ht')).deriv, hexp]
        exact mul_nonpos_of_nonneg_of_nonpos (he t (hS0.trans ht').le).le (hy t ht'.le).le
  · -- `k` is decreasing from `T`
    push Not at hsign
    have hkanti : AntitoneOn k (Ici T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T) (hkc T le_rfl) (fun t ht => ?_)
        fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (hkd t (hT.trans ht).le).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : T < t := ht
        rw [(hkd t (hT.trans ht').le).deriv]
        exact (neg_of_mul_neg_right (hsign t ht'.le) (he t (hT.trans ht').le).le).le
    by_cases hφ : ∃ s, T ≤ s ∧ m < φ (k s)
    · obtain ⟨s, hs, hms⟩ := hφ
      refine krx_traj_tvc_of_below h he hed (h.k_pos s (hT.le.trans hs)) hms ?_
      filter_upwards [eventually_ge_atTop s] with t ht using hkanti hs (hs.trans ht : T ≤ t) ht
    · push Not at hφ
      exfalso
      have hkT := h.k_pos T hT.le
      obtain ⟨t, h4, h5⟩ := ((hlim (e T * k2) (mul_pos (he T hT.le) hk2)).and_eventually
        (eventually_ge_atTop T)).exists
      have h6 := krx_traj_growth_ge (z := e) (w := fun t => m - φ (k t)) (c := 0) h5
        (fun u h1 _ => he u (hT.le.trans h1)) (fun u h1 _ => hed u (hT.trans_le h1))
        fun u h1 _ => by linarith [hφ u h1]
      rw [zero_mul, Real.exp_zero, mul_one] at h6
      have h7 := mul_le_mul h6 (hT0 t h5) hk2.le (he t (hT.le.trans h5)).le
      linarith

/-- **Transversality.** Let `φ(k*) = r > m` and `g ≥ 0`. If the discounted stock of a trajectory
has lim inf `0`, it tends to `0`. -/
theorem krx_traj_tvc {F φ k z e : ℝ → ℝ} {m r ε a g ks : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hks : 0 < ks) (hr : φ ks = r)
    (hmr : m < r) (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hcts : ContinuousAt φ ks := h.φ_cont.continuousAt (Ioi_mem_nhds hks)
  have h1 : ∀ᶠ x in 𝓝[>] ks, m < φ x :=
    (hcts.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rw [hr]; exact hmr)
  obtain ⟨k2, hk2m, hk2⟩ := (h1.and (self_mem_nhdsWithin (s := Ioi ks))).exists
  have hk2' : ks < k2 := hk2
  have hk20 : 0 < k2 := hks.trans hk2'
  have hk2r : φ k2 < r := by rw [← hr]; exact h.φ_anti hks hk20 hk2'
  have hζ : 0 < F k2 - m * k2 := by
    have := h.wage_pos k2 hk20
    nlinarith
  rcases krx_traj_high h hk20 hk2r hζ with h2 | h2
  · exact krx_traj_tvc_of_below h he hed hk20 hk2m h2
  rcases h.g_nonneg.eq_or_lt with hg | hg
  · subst hg
    exact krx_traj_tvc_const h he hed hk20 hk2r h2 hlim
  · obtain ⟨η, hη, h3⟩ := krx_traj_not_above h (Or.inr hg) he hed hk20 hk2r h2
    obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
    linarith

/-- **No discounting.** Let `φ(k*) = r ≤ m` and `g ≥ 0`, and `e = A e^{−(r−m)t} z^{−ε}`, `A > 0`.
Then the discounted stock is eventually bounded away from `0`. -/
theorem krx_traj_golden_false {F φ k z e : ℝ → ℝ} {m r ε a g ks A : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hA : 0 < A)
    (hee : ∀ t, 0 ≤ t → e t = A * Real.exp (-(r - m) * t) * z t ^ (-ε)) (hks : 0 < ks)
    (hr : φ ks = r) (hmr : r ≤ m) : ∃ η > 0, ∀ᶠ t in atTop, η ≤ e t * k t := by
  obtain ⟨B, hB, hzB⟩ := krx_traj_z_bounded h hks hr
  have hk1 : 0 < ks / 2 := half_pos hks
  have hlow := krx_traj_low h hk1 (by rw [← hr]; exact h.φ_anti hk1 hks (half_lt_self hks))
  have hBp : 0 < B ^ (-ε) := Real.rpow_pos_of_pos hB _
  refine ⟨A * B ^ (-ε) * (ks / 2), by positivity, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop 1] with t h1 h2
  have ht : 0 ≤ t := zero_le_one.trans h2
  have hzt := h.z_pos t ht
  have h3 : B ^ (-ε) ≤ z t ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hzt (hzB t h2) (neg_nonpos.mpr h.ε_pos.le)
  have h4 : 1 ≤ Real.exp (-(r - m) * t) := Real.one_le_exp (mul_nonneg (by linarith) ht)
  have h5 : A * B ^ (-ε) ≤ e t := by
    rw [hee t ht]
    have : A ≤ A * Real.exp (-(r - m) * t) := le_mul_of_one_le_right hA.le h4
    exact mul_le_mul this h3 hBp.le (by positivity)
  exact mul_le_mul h5 h1 hk1.le ((by positivity : (0 : ℝ) ≤ A * B ^ (-ε)).trans h5)

/-- If `k → k*` (`φ(k*) = r`) and the forcing term tends to `a∞`, then
`z → F(k*) − mk* − a∞`. -/
theorem krx_traj_z_tendsto {F φ k z : ℝ → ℝ} {m r ε a g ks ainf : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hks : 0 < ks) (hr : φ ks = r)
    (hainf : Tendsto (fun t => a * Real.exp (-g * t)) atTop (𝓝 ainf))
    (hk : Tendsto k atTop (𝓝 ks)) : Tendsto z atTop (𝓝 (F ks - m * ks - ainf)) := by
  obtain ⟨B, hB, hzB⟩ := krx_traj_z_bounded h hks hr
  set G : ℝ → ℝ := fun t => F (k t) - m * k t - a * Real.exp (-g * t) with hG
  have hGlim : Tendsto G atTop (𝓝 (F ks - m * ks - ainf)) :=
    ((((h.Fd ks hks).continuousAt.tendsto.comp hk)).sub (hk.const_mul m)).sub hainf
  have hmvt : ∀ t, ∃ s, 0 ≤ t → t < s ∧ s < t + 1 ∧ G s - z s = k (t + 1) - k t := fun t => by
    by_cases ht : 0 ≤ t
    · obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope k
        (fun s => F (k s) - m * k s - z s - a * Real.exp (-g * s)) (lt_add_one t)
        (fun s hs => (h.kd s (ht.trans hs.1)).continuousAt.continuousWithinAt)
        fun s hs => h.kd s (ht.trans hs.1.le)
      refine ⟨s, fun _ => ⟨hs.1, hs.2, ?_⟩⟩
      rw [add_sub_cancel_left, div_one] at he
      simp only [hG]
      linarith
    · exact ⟨0, fun h => absurd h ht⟩
  choose σ hσ using hmvt
  have hσlim : Tendsto σ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with t ht using (hσ t ht).1.le
  have hk1 : Tendsto (fun t => k (t + 1) - k t) atTop (𝓝 0) := by
    simpa using (hk.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id)).sub hk
  have hzσ : Tendsto (fun t => z (σ t)) atTop (𝓝 (F ks - m * ks - ainf)) := by
    have h1 := (hGlim.comp hσlim).sub hk1
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (hσ t ht).2.2
    simp only [Function.comp]
    linarith
  have hrate : Tendsto (fun t => (φ (k t) - r) / ε) atTop (𝓝 0) := by
    have hcts : ContinuousAt φ ks := h.φ_cont.continuousAt (Ioi_mem_nhds hks)
    have h1 := ((hcts.tendsto.comp hk).sub_const r).div_const ε
    rwa [hr, sub_self, zero_div] at h1
  have hdiff : Tendsto (fun t => z (σ t) - z t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hηB : 0 < η / (2 * B) := by positivity
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hrate) (η / (2 * B)) hηB
    refine ⟨max T 1, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    obtain ⟨h1, h2, -⟩ := hσ t ht0
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := z)
      (f' := fun u => z u * ((φ (k u) - r) / ε)) (C := η / 2) (s := Icc t (σ t))
      (fun u hu => (h.zd u (by linarith [hu.1])).hasDerivWithinAt) (fun u hu => by
        have h4 := hT u (((le_max_left _ _).trans ht).trans hu.1)
        rw [Real.dist_eq, sub_zero] at h4
        have hzu := h.z_pos u (ht0.trans hu.1)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hzu]
        calc z u * |(φ (k u) - r) / ε| ≤ B * (η / (2 * B)) :=
              mul_le_mul (hzB u (ht1.trans hu.1)) h4.le (abs_nonneg _) hB.le
          _ = η / 2 := by field_simp)
      (convex_Icc t (σ t)) (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le)
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    refine h3.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
    nlinarith
  have := hzσ.sub hdiff
  rw [sub_zero] at this
  exact this.congr fun t => by ring

/-- Tangent inequality `F(y) ≤ F(x) + φ(x)(y − x)`. -/
theorem krx_traj_tangent {F φ k z : ℝ → ℝ} {m r ε a g x y : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hx : 0 < x) (hy : 0 < y) :
    F y ≤ F x + φ x * (y - x) := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F φ hxy
      (fun s hs => (h.Fd s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
      fun s hs => h.Fd s (hx.trans hs.1)
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    have := h.φ_anti hx (hx.trans hc.1) hc.1
    nlinarith
  · rw [hxy]; linarith
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F φ hxy
      (fun s hs => (h.Fd s (hy.trans_le hs.1)).continuousAt.continuousWithinAt)
      fun s hs => h.Fd s (hy.trans hs.1)
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    have := h.φ_anti (hy.trans hc.1) hx hc.2
    nlinarith

/-- The marginal value `p = e^{−(r−m)t}z^{−ε}` obeys `ṗ = p(m − φ(k))`. -/
theorem krx_traj_price_hasDerivAt {F φ k z : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.exp (-(r - m) * t) * z t ^ (-ε))
      (Real.exp (-(r - m) * t) * z t ^ (-ε) * (m - φ (k t))) t := by
  have hz := h.z_pos t ht.le
  have he : HasDerivAt (fun t => Real.exp (-(r - m) * t))
      (Real.exp (-(r - m) * t) * (-(r - m))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(r - m))).exp
  refine (he.mul ((h.zd t ht).rpow_const (p := -ε) (Or.inl hz.ne'))).congr_deriv ?_
  rw [Real.rpow_sub_one hz.ne']
  have := h.ε_pos
  field_simp
  ring

/-- **Uniqueness.** Two trajectories (same data) from the same `k(0)`, with `z` continuous on
`[0, ∞)`, that both satisfy the transversality condition `e^{−(r−m)t}z^{−ε}k → 0`, coincide. No
restriction on `r − m`, on `k*` or on the forcing term. -/
theorem krx_traj_unique {F φ k z k' z' : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (h' : krx_Trajectory F φ m r ε a g k' z')
    (hzc : ContinuousOn z (Ici 0)) (hzc' : ContinuousOn z' (Ici 0)) (h0 : k 0 = k' 0)
    (htvc : Tendsto (fun t => Real.exp (-(r - m) * t) * z t ^ (-ε) * k t) atTop (𝓝 0))
    (htvc' : Tendsto (fun t => Real.exp (-(r - m) * t) * z' t ^ (-ε) * k' t) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → k t = k' t ∧ z t = z' t := by
  set p : ℝ → ℝ := fun t => Real.exp (-(r - m) * t) * z t ^ (-ε) with hp
  set p' : ℝ → ℝ := fun t => Real.exp (-(r - m) * t) * z' t ^ (-ε) with hp'
  have hppos : ∀ t, 0 ≤ t → 0 < p t := fun t ht =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (h.z_pos t ht) _)
  have hppos' : ∀ t, 0 ≤ t → 0 < p' t := fun t ht =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (h'.z_pos t ht) _)
  have hpc : ContinuousOn p (Ici 0) := (Continuous.continuousOn (by fun_prop)).mul
    (hzc.rpow_const fun t ht => Or.inl (h.z_pos t ht).ne')
  have hpc' : ContinuousOn p' (Ici 0) := (Continuous.continuousOn (by fun_prop)).mul
    (hzc'.rpow_const fun t ht => Or.inl (h'.z_pos t ht).ne')
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (h.kd t ht).continuousAt.continuousWithinAt
  have hkc' : ContinuousOn k' (Ici 0) := fun t ht =>
    (h'.kd t ht).continuousAt.continuousWithinAt
  set S : ℝ → ℝ := fun t => (p t - p' t) * (k' t - k t) with hS
  set v : ℝ → ℝ := fun t => p t * (F (k' t) - F (k t) - φ (k t) * (k' t - k t)) +
    p' t * (F (k t) - F (k' t) - φ (k' t) * (k t - k' t)) + (p t - p' t) * (z t - z' t) with hv
  have hSd : ∀ t, 0 < t → HasDerivAt S (v t) t := fun t ht => by
    have h1 := ((krx_traj_price_hasDerivAt h ht).sub (krx_traj_price_hasDerivAt h' ht)).mul
      ((h'.kd t ht.le).sub (h.kd t ht.le))
    refine h1.congr_deriv ?_
    simp only [hv, hp, hp', Pi.sub_apply]
    ring
  have hthird : ∀ t, 0 ≤ t → (p t - p' t) * (z t - z' t) ≤ 0 ∧
      ((p t - p' t) * (z t - z' t) = 0 → z t = z' t) := fun t ht => by
    have hz := h.z_pos t ht
    have hz' := h'.z_pos t ht
    have hexp := Real.exp_pos (-(r - m) * t)
    have e : p t - p' t = Real.exp (-(r - m) * t) * (z t ^ (-ε) - z' t ^ (-ε)) := by
      simp only [hp, hp']; ring
    have hneg : -ε < 0 := neg_neg_of_pos h.ε_pos
    rcases lt_trichotomy (z t) (z' t) with h1 | h1 | h1
    · have h2 := Real.rpow_lt_rpow_of_neg hz h1 hneg
      have h3 : 0 < p t - p' t := by rw [e]; exact mul_pos hexp (by linarith)
      have h4 := mul_neg_of_pos_of_neg h3 (sub_neg.mpr h1)
      exact ⟨h4.le, fun h5 => absurd h5 h4.ne⟩
    · exact ⟨by rw [h1, sub_self, mul_zero], fun _ => h1⟩
    · have h2 := Real.rpow_lt_rpow_of_neg hz' h1 hneg
      have h3 : p t - p' t < 0 := by
        rw [e]; exact mul_neg_of_pos_of_neg hexp (by linarith)
      have h4 := mul_neg_of_neg_of_pos h3 (sub_pos.mpr h1)
      exact ⟨h4.le, fun h5 => absurd h5 h4.ne⟩
  have hfirst : ∀ t, 0 ≤ t → p t * (F (k' t) - F (k t) - φ (k t) * (k' t - k t)) +
      p' t * (F (k t) - F (k' t) - φ (k' t) * (k t - k' t)) ≤ 0 := fun t ht => by
    have h1 := krx_traj_tangent h (h.k_pos t ht) (h'.k_pos t ht)
    have h2 := krx_traj_tangent h (h'.k_pos t ht) (h.k_pos t ht)
    have h3 := mul_nonpos_of_nonneg_of_nonpos (hppos t ht).le
      (by linarith : F (k' t) - F (k t) - φ (k t) * (k' t - k t) ≤ 0)
    have h4 := mul_nonpos_of_nonneg_of_nonpos (hppos' t ht).le
      (by linarith : F (k t) - F (k' t) - φ (k' t) * (k t - k' t) ≤ 0)
    linarith
  have hanti : AntitoneOn S (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ((hpc.sub hpc').mul (hkc'.sub hkc))
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hSd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      rw [(hSd t ht').deriv]
      have := (hthird t ht'.le).1
      have := hfirst t ht'.le
      simp only [hv]
      linarith
  have hS0 : S 0 = 0 := by simp only [hS, h0, sub_self, mul_zero]
  have hSnonneg : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht => by
    have hlim : Tendsto (fun T => -(p T * k T) - p' T * k' T) atTop (𝓝 0) := by
      have h1 := htvc.neg.sub htvc'
      rwa [neg_zero, sub_zero] at h1
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with T hT
    have hT0 := ht.trans hT
    refine le_trans ?_ (hanti ht hT0 hT)
    have h1 := mul_pos (hppos T hT0) (h'.k_pos T hT0)
    have h2 := mul_pos (hppos' T hT0) (h.k_pos T hT0)
    simp only [hS]
    nlinarith
  have hSzero : ∀ t, 0 ≤ t → S t = 0 := fun t ht =>
    le_antisymm (hS0 ▸ hanti (mem_Ici.mpr le_rfl) ht ht) (hSnonneg t ht)
  have hzeq : ∀ t, 0 < t → z t = z' t := fun t ht => by
    have h1 : HasDerivAt S 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs using hSzero s (le_of_lt hs)
    have h2 := (hSd t ht).unique h1
    refine (hthird t ht.le).2 (le_antisymm (hthird t ht.le).1 ?_)
    have := hfirst t ht.le
    simp only [hv] at h2
    linarith
  have hkeq : ∀ t, 0 < t → k t = k' t := fun t ht => by
    have h1 := h.zd t ht
    have h2 : HasDerivAt z (z' t * ((φ (k' t) - r) / ε)) t :=
      (h'.zd t ht).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht] with s hs using hzeq s hs)
    have h3 := h1.unique h2
    rw [hzeq t ht] at h3
    have h4 := mul_left_cancel₀ (h'.z_pos t ht.le).ne' h3
    have h5 : φ (k t) = φ (k' t) := by
      have := h.ε_pos
      field_simp at h4
      linarith
    exact h.φ_anti.injOn (h.k_pos t ht.le) (h'.k_pos t ht.le) h5
  have hz0 : z 0 = z' 0 := by
    have t1 : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
      (hzc 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have t2 : Tendsto z' (𝓝[>] 0) (𝓝 (z' 0)) :=
      (hzc' 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (hzeq s hs).symm
  intro t ht
  rcases ht.eq_or_lt with h1 | h1
  · rw [← h1]; exact ⟨h0, hz0⟩
  · exact ⟨hkeq t h1, hzeq t h1⟩

end DetrendedTrajectory

end Acemoglu.StructuralChange
