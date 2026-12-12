/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow.DiscreteSolow
import AcemogluSolow.Stability

/-! # Transitional dynamics of the discrete-time Solow model (Acemoglu, §2.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.3, MS pp. 53–55, and
Exercises 2.6–2.7 (MS p. 81).

* (2.28): `equation_2_28` (`f(k) > f(0) + k f'(k) ≥ k f'(k)`).
* Proposition 2.5 for a technology with `f(0) ≥ 0`: `proposition_2_5` (from every `k(0) > 0` the
  path is positive, strictly monotone toward `k*`, stays on its side, and converges),
  `proposition_2_5_local` (`g'(k*) ∈ (0, 1)` and local asymptotic stability, via Corollary 2.1),
  `proposition_2_5_f0_pos` (with `f(0) > 0`, also from `k(0) = 0`); EconomicGrowth's form
  `proposition_2_5_technology` (`IsPath.orbit`). The proof's `g'(k) > 0` needs `δ ≤ 1`, which the
  proposition does not state: `proposition_2_5_proof_printed_false` (a point with `g' < 0`) and
  `proposition_2_5_printed_false` (a non-monotone path) for `δ = 3`.
* Proposition 2.6 = Exercise 2.7 (wages rise and the rental rate falls along a path from below
  `k*`, the opposite from above): `proposition_2_6`, `exercise_2_7`,
  `proposition_2_6_technology` (EconomicGrowth's `factor_prices`).
* Exercise 2.6 (weak concavity): `exercise_2_6_concave` (joint weak concavity of `F` gives a
  concave `f`), `exercise_2_6_prop_2_2`, `exercise_2_6_prop_2_5` (monotone, not necessarily
  strictly monotone, convergence; general lemma `discreteSolow_weak_orbit`) and
  `exercise_2_6_prop_2_6` (Proposition 2.6 holds with weak monotonicity).
-/

namespace Acemoglu.Solow

open Set Filter Topology Solow1956.Neoclassical

section SolowDynamics

variable {f : ℝ → ℝ}

/-- Acemoglu, (2.28), MS p. 53: for a strictly concave differentiable `f` with `f(0) ≥ 0`,
`f(k) > f(0) + k f'(k) ≥ k f'(k)` for `k > 0`. -/
theorem equation_2_28 (h : IntensiveTechnology f) {k : ℝ} (hk : 0 < k) :
    f 0 + k * deriv f k < f k ∧ k * deriv f k ≤ f 0 + k * deriv f k := by
  have hs := h.concave.deriv_lt_slope (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
    (mem_Ici.mpr hk.le) hk (h.differentiable k hk)
  rw [slope_def_field, sub_zero, lt_div_iff₀ hk] at hs
  exact ⟨by linarith, by linarith [h.zero_nonneg]⟩

theorem IntensiveTechnology.strictMonoOn (h : IntensiveTechnology f) :
    StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous fun x hx =>
    h.marginal_positive x (by rwa [interior_Ici] at hx)

theorem WeakIntensiveTechnology.monotoneOn (h : WeakIntensiveTechnology f) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.continuous ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (h.differentiable x hx).differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx => h.deriv_nonneg hx

theorem discreteSolowMap_continuousOn (hc : ContinuousOn f (Ici 0)) (s δ : ℝ) :
    ContinuousOn (discreteSolowMap f s δ) (Ici 0) :=
  (hc.const_mul s).add (continuousOn_id.const_mul (1 - δ))

/-- Below a positive steady state the map lies above the diagonal. -/
theorem discreteSolow_below (h : WeakIntensiveTechnology f) {s δ ks y : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hfix : s * f ks = δ * ks) (hy : 0 < y) (hlt : y < ks) :
    y < discreteSolowMap f s δ y := by
  have ha := h.average_strictAnti hy hks hlt
  simp only at ha
  rw [div_lt_div_iff₀ hks hy] at ha
  have h1 := mul_lt_mul_of_pos_left ha hs
  unfold discreteSolowMap
  nlinarith

/-- Above a positive steady state the map lies below the diagonal. -/
theorem discreteSolow_above (h : WeakIntensiveTechnology f) {s δ ks y : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hfix : s * f ks = δ * ks) (hgt : ks < y) :
    discreteSolowMap f s δ y < y := by
  have hy : 0 < y := hks.trans hgt
  have ha := h.average_strictAnti hks hy hgt
  simp only at ha
  rw [div_lt_div_iff₀ hy hks] at ha
  have h1 := mul_lt_mul_of_pos_left ha hs
  unfold discreteSolowMap
  nlinarith

/-! ### Proposition 2.5 -/

/-- Acemoglu, Proposition 2.5, MS p. 53, for a technology with `f(0) ≥ 0` and `0 < δ ≤ 1`: let
`k*` be the positive steady state of (2.16). From every `k(0) > 0` the path is positive,
strictly increasing and below `k*` if `k(0) < k*`, strictly decreasing and above `k*` if
`k(0) > k*`, constant if `k(0) = k*`, and converges to `k*` (EconomicGrowth's
`Map.attracting_orbit`). -/
theorem proposition_2_5 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (∀ t, 0 < k t) ∧ (k 0 < kstar → StrictMono k ∧ ∀ t, k t < kstar) ∧
      (kstar < k 0 → StrictAnti k ∧ ∀ t, kstar < k t) ∧ (k 0 = kstar → ∀ t, k t = kstar) ∧
      Tendsto k atTop (𝓝 kstar) := by
  have hfix' := discreteSolowMap_eq_self_iff.mp hfix
  have hmono : StrictMonoOn (discreteSolowMap f s δ) (Ioi 0) := by
    intro a ha b hb hab
    have h1 := mul_lt_mul_of_pos_left (h.strictMonoOn (mem_Ici.mpr (le_of_lt ha))
      (mem_Ici.mpr (le_of_lt hb)) hab) hs
    have h2 := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr hδ1)
    unfold discreteSolowMap
    linarith
  obtain ⟨hpos, hlow, hhigh, hconst, -, hlim⟩ := Solow1956.DiscreteTime.Map.attracting_orbit
    hmono ((discreteSolowMap_continuousOn h.continuous s δ).mono Ioi_subset_Ici_self) hks hfix
    (fun y hy hlt => discreteSolow_below h.toWeak hs hks hfix' hy hlt)
    (fun y hgt => discreteSolow_above h.toWeak hs hks hfix' hgt) hk0 hk
  exact ⟨hpos, hlow, hhigh, hconst, hlim⟩

/-- Acemoglu, Proposition 2.5 (local part of the proof), MS p. 53: `g'(k*) = s f'(k*) + 1 − δ`
lies in `(0, 1)` (using (2.28) and `δ ≤ 1`), so `k*` is locally asymptotically stable by
Corollary 2.1. -/
theorem proposition_2_5_local (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar) :
    HasDerivAt (discreteSolowMap f s δ) (s * deriv f kstar + (1 - δ)) kstar ∧
      0 < s * deriv f kstar + (1 - δ) ∧ s * deriv f kstar + (1 - δ) < 1 ∧
      definition_2_4_local (discreteSolowMap f s δ) kstar := by
  have hfix' := discreteSolowMap_eq_self_iff.mp hfix
  have hd : HasDerivAt (discreteSolowMap f s δ) (s * deriv f kstar + (1 - δ)) kstar := by
    have h' : HasDerivAt (fun y => s * f y + (1 - δ) * y) (s * deriv f kstar + (1 - δ) * 1)
        kstar := ((h.differentiable kstar hks).hasDerivAt.const_mul s).add
      ((hasDerivAt_id' kstar).const_mul (1 - δ))
    rw [mul_one] at h'
    exact h'
  have hpos : 0 < s * deriv f kstar + (1 - δ) := by
    have := mul_pos hs (h.marginal_positive kstar hks); linarith
  have hlt : s * deriv f kstar + (1 - δ) < 1 := by
    have h28 := (equation_2_28 h hks).1
    have h0 := h.zero_nonneg
    have : s * (kstar * deriv f kstar) < δ * kstar := by nlinarith
    nlinarith
  refine ⟨hd, hpos, hlt, corollary_2_1_local hd hfix ?_⟩
  rw [abs_lt]
  exact ⟨by linarith, hlt⟩

/-- Acemoglu, Figure 2.3 (MS p. 46) with Proposition 2.5: if `f(0) > 0`, the path from `k(0) = 0`
also converges to `k*` (the first step is `k(1) = s f(0) > 0`). -/
theorem proposition_2_5_f0_pos (h : IntensiveTechnology f) (hf0 : 0 < f 0) {s δ : ℝ}
    (hs : 0 < s) (hδ1 : δ ≤ 1) {kstar : ℝ} (hks : 0 < kstar)
    (hfix : discreteSolowMap f s δ kstar = kstar) {k : ℕ → ℝ}
    (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 ≤ k 0) :
    Tendsto k atTop (𝓝 kstar) := by
  have hk1 : 0 < k 1 := by
    rw [hk 0, discreteSolowMap]
    have h1 : 0 < s * f (k 0) := by
      rcases hk0.eq_or_lt with he | hlt
      · rw [← he]; exact mul_pos hs hf0
      · exact mul_pos hs (hf0.trans (h.strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlt.le)
          hlt))
    have := mul_nonneg (sub_nonneg.mpr hδ1) hk0
    linarith
  have := (proposition_2_5 h hs hδ1 hks hfix (k := fun t => k (t + 1))
    (fun t => hk (t + 1)) hk1).2.2.2.2
  exact (tendsto_add_atTop_iff_nat 1).mp this

/-- Acemoglu, Proposition 2.5, MS p. 53, in EconomicGrowth's form (`Technology`, `δ ≤ 1`):
every path of (2.16) from `k(0) > 0` converges monotonically to `DiscreteTime.steady h s δ 1`
(`IsPath.orbit`). -/
theorem proposition_2_5_technology (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t))
    (hk0 : 0 < k 0) :
    (∀ t, 0 < k t) ∧
      (k 0 < Solow1956.DiscreteTime.steady h s δ 1 →
        StrictMono k ∧ ∀ t, k t < Solow1956.DiscreteTime.steady h s δ 1) ∧
      (Solow1956.DiscreteTime.steady h s δ 1 < k 0 →
        StrictAnti k ∧ ∀ t, Solow1956.DiscreteTime.steady h s δ 1 < k t) ∧
      Tendsto k atTop (𝓝 (Solow1956.DiscreteTime.steady h s δ 1)) := by
  have P : Solow1956.DiscreteTime.Params s δ 1 := ⟨hs, hδ1, one_pos, by linarith⟩
  have hpath : Solow1956.DiscreteTime.IsPath f s δ 1 k :=
    ⟨hk0, fun t => by rw [hk t, discreteSolowMap_eq_next]⟩
  obtain ⟨hpos, hlow, hhigh, -, -, hlim⟩ := hpath.orbit h P
  exact ⟨hpos, hlow, hhigh, hlim⟩

/-- `(-7)^(1/2) = 0` for the real power function (negative base, `cos(π/2) = 0`). -/
theorem solowDynamics_rpow_neg_seven : (-7 : ℝ) ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg (by norm_num), show 1 / 2 * Real.pi = Real.pi / 2 by ring,
    Real.cos_pi_div_two, mul_zero]

theorem solowDynamics_rpow_four : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Acemoglu, proof of Proposition 2.5, MS p. 53: "`g'(k) > 0` for all `k`" needs `δ ≤ 1`.
With `f = √k` (a `Technology`), `s = 1/2`, `δ = 3`: `g'(1) = 1/4 − 2 < 0`. -/
theorem proposition_2_5_proof_printed_false :
    Technology (fun k : ℝ => k ^ (1 / 2 : ℝ)) ∧
      HasDerivAt (discreteSolowMap (fun k : ℝ => k ^ (1 / 2 : ℝ)) (1 / 2) 3) (-7 / 4) 1 := by
  refine ⟨technology_rpow (by norm_num) (by norm_num), ?_⟩
  have h1 : HasDerivAt (fun k : ℝ => k ^ (1 / 2 : ℝ)) (1 / 2 * 1 ^ (1 / 2 - 1 : ℝ)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have h2 : HasDerivAt (fun y : ℝ => 1 / 2 * y ^ (1 / 2 : ℝ) + (1 - 3) * y)
      (1 / 2 * (1 / 2 * 1 ^ (1 / 2 - 1 : ℝ)) + (1 - 3) * 1) 1 :=
    (h1.const_mul (1 / 2)).add ((hasDerivAt_id' (1 : ℝ)).const_mul (1 - 3))
  rw [Real.one_rpow, show (1 / 2 * (1 / 2 * 1) + (1 - 3) * 1 : ℝ) = -7 / 4 by norm_num] at h2
  exact h2

/-- Acemoglu, Proposition 2.5, MS p. 53, as printed (no `δ ≤ 1`) is false: with `f = √k`,
`s = 1/2`, `δ = 3` and `k(0) = 4`, the path is `4, −7, 14, …`, neither increasing nor
decreasing (and it leaves the positive reals). -/
theorem proposition_2_5_printed_false :
    ¬ ∀ (g : ℝ → ℝ), Technology g → ∀ s δ : ℝ, 0 < s → s < 1 → 0 < δ →
      ∀ k : ℕ → ℝ, (∀ t, k (t + 1) = discreteSolowMap g s δ (k t)) → 0 < k 0 →
        Monotone k ∨ Antitone k := by
  intro hall
  set k : ℕ → ℝ := fun t => (discreteSolowMap (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 / 2) 3)^[t] 4
    with hkdef
  have hk : ∀ t, k (t + 1) = discreteSolowMap (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 / 2) 3 (k t) :=
    fun t => Function.iterate_succ_apply' _ _ _
  have hk0 : k 0 = 4 := rfl
  have hk1 : k 1 = -7 := by
    rw [hk 0, hk0, discreteSolowMap, solowDynamics_rpow_four]; norm_num
  have hk2 : k 2 = 14 := by
    rw [hk 1, hk1, discreteSolowMap, solowDynamics_rpow_neg_seven]; norm_num
  rcases hall _ (technology_rpow (by norm_num) (by norm_num)) (1 / 2) 3 (by norm_num)
    (by norm_num) (by norm_num) k hk (by rw [hk0]; norm_num) with hm | ha
  · have := hm (show 0 ≤ 1 by norm_num)
    rw [hk0, hk1] at this
    norm_num at this
  · have := ha (show 1 ≤ 2 by norm_num)
    rw [hk1, hk2] at this
    norm_num at this

/-! ### Proposition 2.6 and Exercise 2.7 -/

/-- The competitive wage `w(k) = f(k) − k f'(k)` is strictly increasing for a strictly concave
`f` (EconomicGrowth's `wage_strictMono`, here without `f(0) = 0`). -/
theorem IntensiveTechnology.wage_strictMono (h : IntensiveTechnology f) :
    StrictMonoOn (Solow1956.DiscreteTime.wage f) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hs := h.concave.deriv_lt_slope (mem_Ici.mpr ha'.le) (mem_Ici.mpr (ha'.trans hab).le) hab
    (h.differentiable b (ha'.trans hab))
  rw [slope_def_field] at hs
  have hs' := (lt_div_iff₀ (sub_pos.mpr hab)).mp hs
  have hm := (h.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    (fun x hx => h.differentiable x hx) ha hb hab
  unfold Solow1956.DiscreteTime.wage
  nlinarith

/-- Acemoglu, Proposition 2.6, MS p. 54 (`f(0) ≥ 0`, `0 < δ ≤ 1`): if `k(0) < k*` the wage
`w(t) = f(k(t)) − k(t) f'(k(t))` is strictly increasing and the rental rate `R(t) = f'(k(t))`
strictly decreasing; if `k(0) > k*` the opposite. -/
theorem proposition_2_6 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (k 0 < kstar → StrictMono (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictAnti (fun t => deriv f (k t))) ∧
      (kstar < k 0 → StrictAnti (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictMono (fun t => deriv f (k t))) := by
  obtain ⟨hpos, hlow, hhigh, -, -⟩ := proposition_2_5 h hs hδ1 hks hfix hk hk0
  have hR := (h.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    (fun x hx => h.differentiable x hx)
  refine ⟨fun hlt => ⟨fun a b hab => ?_, fun a b hab => ?_⟩,
    fun hgt => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
  · exact h.wage_strictMono (hpos a) (hpos b) ((hlow hlt).1 hab)
  · exact hR (hpos a) (hpos b) ((hlow hlt).1 hab)
  · exact h.wage_strictMono (hpos b) (hpos a) ((hhigh hgt).1 hab)
  · exact hR (hpos b) (hpos a) ((hhigh hgt).1 hab)

/-- Acemoglu, Exercise 2.7, MS p. 81: prove Proposition 2.6. -/
theorem exercise_2_7 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (k 0 < kstar → StrictMono (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictAnti (fun t => deriv f (k t))) ∧
      (kstar < k 0 → StrictAnti (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictMono (fun t => deriv f (k t))) :=
  proposition_2_6 h hs hδ1 hks hfix hk hk0

/-- Acemoglu, Proposition 2.6, MS p. 54, in EconomicGrowth's form (`factor_prices`). -/
theorem proposition_2_6_technology (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t))
    (hk0 : 0 < k 0) :
    (k 0 < Solow1956.DiscreteTime.steady h s δ 1 →
      StrictMono (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictAnti (fun t => deriv f (k t))) ∧
    (Solow1956.DiscreteTime.steady h s δ 1 < k 0 →
      StrictAnti (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictMono (fun t => deriv f (k t))) :=
  Solow1956.DiscreteTime.factor_prices h ⟨hs, hδ1, one_pos, by linarith⟩
    ⟨hk0, fun t => by rw [hk t, discreteSolowMap_eq_next]⟩

/-! ### Exercise 2.6: weak concavity -/

/-- Exercise 2.6, the bridge: if `F(·, ·, A)` is (weakly) concave in `(K, L)` on `K ≥ 0, L > 0`,
then `f(k) = F(k, 1, A)` is concave on `[0, ∞)`. -/
theorem exercise_2_6_concave {F : ℝ → ℝ → ℝ → ℝ} {A : ℝ}
    (hF : ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => F p.1 p.2 A)) :
    ConcaveOn ℝ (Ici 0) (fun k => F k 1 A) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hF.2 (show (x, (1 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx, by norm_num⟩)
    (show (y, (1 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hy, by norm_num⟩) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab] at h
  simpa only [smul_eq_mul] using h

/-- Acemoglu, Exercise 2.6 (Proposition 2.2), MS p. 81: with a weakly concave technology,
`f(0) ≥ 0` and the Inada conditions, the positive steady state of (2.16) exists and is
unique. -/
theorem exercise_2_6_prop_2_2 (h : WeakIntensiveTechnology f) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) : ∃! kstar : ℝ, 0 < kstar ∧ discreteSolowMap f s δ kstar = kstar := by
  obtain ⟨k, ⟨hk, hkfix⟩, huniq⟩ := discreteSolow_existsUnique_steady h hs hδ
  exact ⟨k, ⟨hk, discreteSolowMap_eq_self_iff.mpr hkfix⟩, fun y ⟨hy, hyfix⟩ =>
    huniq y ⟨hy, discreteSolowMap_eq_self_iff.mp hyfix⟩⟩

/-- Orbits of a monotone (not necessarily strictly monotone) map with a unique attracting
positive fixed point: positive, monotone toward `x*`, on its side, convergent. -/
theorem discreteSolow_weak_orbit {g : ℝ → ℝ} {xs : ℝ} {x : ℕ → ℝ}
    (hmono : MonotoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0)) (hxs : 0 < xs)
    (hfix : g xs = xs) (hbelow : ∀ y, 0 < y → y < xs → y < g y)
    (habove : ∀ y, xs < y → g y < y) (h0 : 0 < x 0) (hsucc : ∀ t, x (t + 1) = g (x t)) :
    (∀ t, 0 < x t) ∧ (x 0 ≤ xs → Monotone x ∧ ∀ t, x t ≤ xs) ∧
      (xs ≤ x 0 → Antitone x ∧ ∀ t, xs ≤ x t) ∧ Tendsto x atTop (𝓝 xs) := by
  have hlimit : ∀ L, 0 < L → Tendsto x atTop (𝓝 L) → L = xs := by
    intro L hL hx
    have h1 : Tendsto (fun t => x (t + 1)) atTop (𝓝 L) := hx.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun t => x (t + 1)) atTop (𝓝 (g L)) := by
      simp only [hsucc]
      exact ((hc.continuousAt (Ioi_mem_nhds hL)).tendsto).comp hx
    have hgL : g L = L := tendsto_nhds_unique h2 h1
    rcases lt_trichotomy L xs with hlt | heq | hgt
    · exact absurd hgL (ne_of_gt (hbelow L hL hlt))
    · exact heq
    · exact absurd hgL (ne_of_lt (habove L hgt))
  have hlow : x 0 ≤ xs → (∀ t, 0 < x t ∧ x t ≤ xs ∧ x t ≤ x (t + 1)) := by
    intro hx0 t
    induction t with
    | zero =>
      refine ⟨h0, hx0, ?_⟩
      rw [hsucc]
      rcases hx0.lt_or_eq with hlt | heq
      · exact (hbelow _ h0 hlt).le
      · rw [heq, hfix]
    | succ t ih =>
      obtain ⟨hp, hle, hstep⟩ := ih
      have hp' : 0 < x (t + 1) := hp.trans_le hstep
      have hle' : x (t + 1) ≤ xs := by rw [hsucc, ← hfix]; exact hmono hp hxs hle
      refine ⟨hp', hle', ?_⟩
      rw [hsucc (t + 1)]
      rcases hle'.lt_or_eq with hlt | heq
      · exact (hbelow _ hp' hlt).le
      · rw [heq, hfix]
  have hhigh : xs ≤ x 0 → (∀ t, xs ≤ x t ∧ x (t + 1) ≤ x t) := by
    intro hx0 t
    induction t with
    | zero =>
      refine ⟨hx0, ?_⟩
      rw [hsucc]
      rcases hx0.lt_or_eq with hlt | heq
      · exact (habove _ hlt).le
      · rw [← heq, hfix]
    | succ t ih =>
      obtain ⟨hge, hstep⟩ := ih
      have hge' : xs ≤ x (t + 1) := by
        rw [hsucc, ← hfix]; exact hmono hxs (hxs.trans_le hge) hge
      refine ⟨hge', ?_⟩
      rw [hsucc (t + 1)]
      rcases hge'.lt_or_eq with hlt | heq
      · exact (habove _ hlt).le
      · rw [← heq, hfix]
  have hpos : ∀ t, 0 < x t := by
    intro t
    rcases le_total (x 0) xs with hle | hge
    · exact (hlow hle t).1
    · exact hxs.trans_le (hhigh hge t).1
  refine ⟨hpos, fun hle => ⟨monotone_nat_of_le_succ fun t => (hlow hle t).2.2,
    fun t => (hlow hle t).2.1⟩, fun hge => ⟨antitone_nat_of_succ_le fun t => (hhigh hge t).2,
    fun t => (hhigh hge t).1⟩, ?_⟩
  rcases le_total (x 0) xs with hle | hge
  · have hm : Monotone x := monotone_nat_of_le_succ fun t => (hlow hle t).2.2
    have hbdd : BddAbove (range x) := ⟨xs, by rintro _ ⟨t, rfl⟩; exact (hlow hle t).2.1⟩
    have hx := tendsto_atTop_ciSup hm hbdd
    have hL : 0 < ⨆ t, x t := h0.trans_le (le_ciSup hbdd 0)
    rwa [hlimit _ hL hx] at hx
  · have hm : Antitone x := antitone_nat_of_succ_le fun t => (hhigh hge t).2
    have hbdd : BddBelow (range x) := ⟨xs, by rintro _ ⟨t, rfl⟩; exact (hhigh hge t).1⟩
    have hx := tendsto_atTop_ciInf hm hbdd
    have hL : 0 < ⨅ t, x t := hxs.trans_le (le_ciInf fun t => (hhigh hge t).1)
    rwa [hlimit _ hL hx] at hx

/-- Acemoglu, Exercise 2.6 (Proposition 2.5), MS p. 81: with a weakly concave technology and
`0 < δ ≤ 1`, every path from `k(0) > 0` is positive, monotone toward `k*`, stays on its side,
and converges to `k*`. (Monotone, not strictly: with a flat stretch of `f` and `δ = 1` the path
can reach `k*` in finite time.) -/
theorem exercise_2_6_prop_2_5 (h : WeakIntensiveTechnology f) {s δ : ℝ} (hs : 0 < s)
    (hδ1 : δ ≤ 1) {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (∀ t, 0 < k t) ∧ (k 0 ≤ kstar → Monotone k ∧ ∀ t, k t ≤ kstar) ∧
      (kstar ≤ k 0 → Antitone k ∧ ∀ t, kstar ≤ k t) ∧ Tendsto k atTop (𝓝 kstar) := by
  have hfix' := discreteSolowMap_eq_self_iff.mp hfix
  have hmono : MonotoneOn (discreteSolowMap f s δ) (Ioi 0) := by
    intro a ha b hb hab
    have h1 := mul_le_mul_of_nonneg_left (h.monotoneOn (mem_Ici.mpr (le_of_lt ha))
      (mem_Ici.mpr (le_of_lt hb)) hab) hs.le
    have h2 := mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hδ1)
    unfold discreteSolowMap
    linarith
  exact discreteSolow_weak_orbit hmono
    ((discreteSolowMap_continuousOn h.continuous s δ).mono Ioi_subset_Ici_self) hks hfix
    (fun y hy hlt => discreteSolow_below h hs hks hfix' hy hlt)
    (fun y hgt => discreteSolow_above h hs hks hfix' hgt) hk0 hk

/-- With a weakly concave `f`, the wage `f(k) − k f'(k)` is (weakly) increasing on `(0, ∞)`. -/
theorem WeakIntensiveTechnology.wage_monotoneOn (h : WeakIntensiveTechnology f) :
    MonotoneOn (Solow1956.DiscreteTime.wage f) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  rcases hab.lt_or_eq with hlt | heq
  · have hs := h.concave.deriv_le_slope (mem_Ici.mpr ha'.le) (mem_Ici.mpr (ha'.trans hlt).le)
      hlt (h.differentiable b (ha'.trans hlt))
    rw [slope_def_field] at hs
    have hs' := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    have hm := h.deriv_antitone ha hb hab
    unfold Solow1956.DiscreteTime.wage
    nlinarith
  · rw [heq]

/-- Acemoglu, Exercise 2.6 (modifying Proposition 2.6), MS p. 81: with a weakly concave
technology the factor-price monotonicity of Proposition 2.6 holds weakly: from below `k*` the
wage is nondecreasing and the rental rate nonincreasing; from above the opposite. -/
theorem exercise_2_6_prop_2_6 (h : WeakIntensiveTechnology f) {s δ : ℝ} (hs : 0 < s)
    (hδ1 : δ ≤ 1) {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (k 0 ≤ kstar → Monotone (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        Antitone (fun t => deriv f (k t))) ∧
      (kstar ≤ k 0 → Antitone (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        Monotone (fun t => deriv f (k t))) := by
  obtain ⟨hpos, hlow, hhigh, -⟩ := exercise_2_6_prop_2_5 h hs hδ1 hks hfix hk hk0
  refine ⟨fun hle => ⟨fun a b hab => ?_, fun a b hab => ?_⟩,
    fun hge => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
  · exact h.wage_monotoneOn (hpos a) (hpos b) ((hlow hle).1 hab)
  · exact h.deriv_antitone (hpos a) (hpos b) ((hlow hle).1 hab)
  · exact h.wage_monotoneOn (hpos b) (hpos a) ((hhigh hge).1 hab)
  · exact h.deriv_antitone (hpos b) (hpos a) ((hhigh hge).1 hab)

end SolowDynamics

end Acemoglu.Solow
