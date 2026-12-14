/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import RamseyCassKoopmans
import AKMMContinuousTime.RamseyPhase

/-!
# Transitional dynamics: the global saddle path with disinvestment (Acemoglu §8.5)

Acemoglu, *Introduction to Modern Economic Growth*, §8.5, MS pp. 320–323.

**Proposition 8.4 for every `k(0) > 0`, disinvestment allowed** (`proposition_8_4`).
EconomicGrowth's `cass_general_dynamic` proves Cass's theorem under irreversible investment
`c ≤ f(k)`; AKMM's `ramseySaddle_path` gets the book's (unconstrained) saddle path where the
Cass optimum happens to invest strictly (`k(0) ≤ k*` and a bounded slice above). Here the
gap is closed for every `k(0) > 0` under Acemoglu's Assumption 3, which includes `u'(∞) = 0`.

*Route.* Tilt the technology: `f̃ = f + B h_K`, `m̃ = m + B`, with `h_K` a smooth concave function
equal to `k` on `[0, K]` whose slope falls to `0` beyond `K` (`saddle_h`, built from Mathlib's
smooth transition function). On `[0, K]` the tilted resource equation `k̇ = f̃(k) − m̃k − c` is
the original one, while the tilted irreversibility constraint `c ≤ f(k) + Bk` allows
disinvestment up to `Bk`. The tilted economy satisfies the Cass assumptions
(`saddle_tilt_primitives`) and has the same steady state (`saddle_tilt_steady`), so
EconomicGrowth's certified optimum exists in it. `saddle_tilt_interior`: for `B` large, the
constraint never binds. A date with zero tilted investment means `c ≥ BL`; the costate obeys
`q̇ ≤ (d + m) q` (Gronwall), so `u'(c) ≤ u'(BL) e^{(d+m)t}` stays tiny (here `u'(∞) = 0`
is used) and consumption exceeds `f(K) + 1` for a time `K`, exhausting capital: a contradiction.
Hence the path solves the unconstrained first-order system (`saddle_exists`), is catching-up
optimal against every path with disinvestment (`saddle_catchingUp_of_solution`, AKMM
`mangasarian_planner`) and is the unique such solution (`saddle_eq_of_catchingUp`: the average
of two optima is strictly better).

Also: the linearisation, its two real eigenvalues of opposite sign
(`saddle_linearization_eigenvalues`), the identification of the stable one with
EconomicGrowth's exact speed `β*` (`saddle_stable_root_eq_speed`), Exercise 8.11
(`exercise_8_11`, `exercise_8_11_speed`), and the non-vacuity instance
(`proposition_8_4_hypotheses_cobbDouglas_crra`).

Notation: EconomicGrowth's `(d, m)` is Acemoglu's `(ρ − n, n + δ)`. The transversality
condition is stated in costate form `e^{−(ρ−n)t}u'(c(t))k(t) → 0`, which is the book's form
`k(t) exp(−∫₀ᵗ (f'(k) − δ − n)) → 0` up to the positive constant `u'(c(0))`.
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans

/-- The slope of the tilt: `1` up to `K`, falling smoothly to `0` on `[K, K + 1]`. -/
noncomputable def saddle_g (K s : ℝ) : ℝ := 1 - Real.smoothTransition (s - K)

/-- The tilt `h_K(k) = ∫₀ᵏ g_K`: equal to `k` on `[0, K]`, concave, with slope tending to `0`. -/
noncomputable def saddle_h (K k : ℝ) : ℝ := ∫ s in (0 : ℝ)..k, saddle_g K s

/-- The tilted technology `f(k) + B h_K(k)`. -/
noncomputable def saddle_tilt (f : ℝ → ℝ) (B K k : ℝ) : ℝ := f k + B * saddle_h K k

theorem saddle_g_contDiff (K : ℝ) : ContDiff ℝ 2 (saddle_g K) := by
  unfold saddle_g
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem saddle_g_continuous (K : ℝ) : Continuous (saddle_g K) :=
  (saddle_g_contDiff K).continuous

theorem saddle_g_eq_one {K s : ℝ} (hs : s ≤ K) : saddle_g K s = 1 := by
  simp [saddle_g, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)]

theorem saddle_g_eq_zero {K s : ℝ} (hs : K + 1 ≤ s) : saddle_g K s = 0 := by
  simp [saddle_g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - K)]

theorem saddle_g_nonneg (K s : ℝ) : 0 ≤ saddle_g K s := by
  simp only [saddle_g]
  linarith [Real.smoothTransition.le_one (s - K)]

theorem saddle_g_antitone (K : ℝ) : Antitone (saddle_g K) := by
  intro x y hxy
  simp only [saddle_g]
  linarith [Real.smoothTransition.monotone (by linarith : x - K ≤ y - K)]

theorem saddle_h_hasDerivAt (K k : ℝ) : HasDerivAt (saddle_h K) (saddle_g K k) k :=
  ((saddle_g_continuous K).integral_hasStrictDerivAt 0 k).hasDerivAt

theorem saddle_h_deriv (K : ℝ) : deriv (saddle_h K) = saddle_g K :=
  funext fun k => (saddle_h_hasDerivAt K k).deriv

theorem saddle_h_eq {K k : ℝ} (hK : 0 ≤ K) (hk : k ≤ K) : saddle_h K k = k := by
  have h : ∫ s in (0 : ℝ)..k, saddle_g K s = ∫ _ in (0 : ℝ)..k, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => saddle_g_eq_one ?_
    rcases mem_uIcc.mp hs with h | h
    · exact h.2.trans hk
    · exact h.2.trans hK
  simp [saddle_h, h]

theorem saddle_h_concave (K : ℝ) : ConcaveOn ℝ univ (saddle_h K) :=
  Antitone.concaveOn_univ_of_deriv (fun k => (saddle_h_hasDerivAt K k).differentiableAt)
    (by rw [saddle_h_deriv]; exact saddle_g_antitone K)

variable {f U : ℝ → ℝ} {d m : ℝ}

theorem saddle_tilt_hasDerivAt (P : CassPrimitives f U d m) (B K : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (saddle_tilt f B K) (deriv f k + B * saddle_g K k) k :=
  (P.f_diff k hk).hasDerivAt.add ((saddle_h_hasDerivAt K k).const_mul B)

theorem saddle_tilt_deriv_eventually (P : CassPrimitives f U d m) (B K : ℝ) {k : ℝ}
    (hk : 0 < k) :
    deriv (saddle_tilt f B K) =ᶠ[𝓝 k] fun x => deriv f x + B * saddle_g K x := by
  filter_upwards [Ioi_mem_nhds hk] with x hx
  exact (saddle_tilt_hasDerivAt P B K hx).deriv

/-- The tilted economy `(f + B h_K, U, d, m + B)` satisfies the Cass assumptions. -/
theorem saddle_tilt_primitives (P : CassPrimitives f U d m) {B : ℝ} (hB : 0 < B) (K : ℝ) :
    CassPrimitives (saddle_tilt f B K) U d (m + B) := by
  have hgd : Differentiable ℝ (saddle_g K) :=
    (saddle_g_contDiff K).differentiable (by norm_num)
  have hgdc : Continuous (deriv (saddle_g K)) :=
    (saddle_g_contDiff K).continuous_deriv (by norm_num)
  have hD2 : ∀ k, 0 < k → deriv (deriv (saddle_tilt f B K)) k =
      deriv (deriv f) k + B * deriv (saddle_g K) k := by
    intro k hk
    rw [(saddle_tilt_deriv_eventually P B K hk).deriv_eq]
    exact (((P.f_second k hk).hasDerivAt).add
      ((hgd k).hasDerivAt.const_mul B)).deriv
  refine ⟨P.d_pos, add_pos P.m_pos hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.U_conc, P.U_diff,
    P.U_prime_pos, P.U_second, P.U_second_cont, P.U_second_neg, P.U_inada0⟩
  · have hh : ConcaveOn ℝ (Ici 0) (fun k => B * saddle_h K k) := by
      have := ((saddle_h_concave K).subset (subset_univ _) (convex_Ici 0)).smul hB.le
      simpa [smul_eq_mul] using this
    exact P.f_conc.add_concaveOn hh
  · simp [saddle_tilt, saddle_h, P.f_zero]
  · exact fun k hk => (saddle_tilt_hasDerivAt P B K hk).differentiableAt
  · have hc : ContinuousOn (fun x => deriv f x + B * saddle_g K x) (Ioi 0) :=
      P.f_prime_cont.add (continuousOn_const.mul (saddle_g_continuous K).continuousOn)
    exact hc.congr fun k hk => (saddle_tilt_hasDerivAt P B K hk).deriv
  · intro k hk
    rw [(saddle_tilt_hasDerivAt P B K hk).deriv]
    exact add_pos_of_pos_of_nonneg (P.f_prime_pos k hk) (mul_nonneg hB.le (saddle_g_nonneg K k))
  · intro k hk
    exact ((P.f_second k hk).add ((hgd k).const_mul B)).congr_of_eventuallyEq
      (saddle_tilt_deriv_eventually P B K hk)
  · have hc : ContinuousOn (fun x => deriv (deriv f) x + B * deriv (saddle_g K) x) (Ioi 0) :=
      P.f_second_cont.add (continuousOn_const.mul hgdc.continuousOn)
    exact hc.congr hD2
  · refine tendsto_atTop_mono' _ ?_ P.f_inada0
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [(saddle_tilt_hasDerivAt P B K hk).deriv]
    linarith [mul_nonneg hB.le (saddle_g_nonneg K k)]
  · refine P.f_inadaTop.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1), eventually_gt_atTop (0 : ℝ)] with k hk hk0
    rw [(saddle_tilt_hasDerivAt P B K hk0).deriv, saddle_g_eq_zero hk]
    ring


/-- A certified Cass path stays between its initial stock and the steady state. -/
theorem saddle_capital_between (P : CassPrimitives f U d m) {a : FeasiblePath f m}
    {q : ℝ → ℝ} (hc : CassCertificate f U d m a q) {t : ℝ} (ht : 0 ≤ t) :
    min (a.capital 0) (cassSteady P) ≤ a.capital t ∧
      a.capital t ≤ max (a.capital 0) (cassSteady P) := by
  obtain ⟨hk, -, hbelow, habove, hconst⟩ := hc.dynamics P
  rcases lt_trichotomy (a.capital 0) (cassSteady P) with hlt | heq | hgt
  · have hM := (hbelow hlt).1.monotoneOn
    refine ⟨(min_le_left _ _).trans (hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht),
      le_trans ?_ (le_max_right _ _)⟩
    refine ge_of_tendsto hk ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hM (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hs)) hs
  · rw [(hconst heq t ht).1, heq]
    simp
  · have hA := (habove hgt).1.antitoneOn
    refine ⟨le_trans (min_le_right _ _) ?_,
      (hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans (le_max_left _ _)⟩
    refine le_of_tendsto hk ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hA (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hs)) hs

/-- Output is positive at positive capital: `f(k) ≥ f'(k) k > 0`. -/
theorem saddle_f_pos (P : CassPrimitives f U d m) {k : ℝ} (hk : 0 < k) : 0 < f k := by
  have h := concave_support P.f_conc.concaveOn (mem_Ici.mpr hk.le) (mem_Ici.mpr le_rfl)
    (P.f_diff k hk).hasDerivAt
  rw [P.f_zero] at h
  nlinarith [P.f_prime_pos k hk]

/-- Output is increasing on `[0, ∞)`. -/
theorem saddle_f_mono (P : CassPrimitives f U d m) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    f x ≤ f y := by
  have h := concave_support P.f_conc.concaveOn (mem_Ici.mpr (hx.le.trans hxy))
    (mem_Ici.mpr hx.le) (P.f_diff y (hx.trans_le hxy)).hasDerivAt
  nlinarith [P.f_prime_pos y (hx.trans_le hxy)]


/-- The steady state of the tilted economy is the original one when `k* ≤ K`. -/
theorem saddle_tilt_steady (P : CassPrimitives f U d m) {B : ℝ} (hB : 0 < B) {K : ℝ}
    (hK : cassSteady P ≤ K) : cassSteady (saddle_tilt_primitives P hB K) = cassSteady P := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  refine cassSteady_eq _ hks ?_
  rw [(saddle_tilt_hasDerivAt P B K hks).deriv, saddle_g_eq_one hK, hks']
  ring

/-- **The key estimate.** With `u'(∞) = 0`, for a large enough tilt `B` the certified optimum of
the tilted economy from `k₀` invests strictly at every date: a date with zero investment would
force consumption so high, for so long, that capital would be exhausted. -/
theorem saddle_tilt_eq {B K k : ℝ} (hK0 : 0 ≤ K) (hk : k ≤ K) :
    saddle_tilt f B K k = f k + B * k := by
  simp only [saddle_tilt, saddle_h_eq hK0 hk]

theorem saddle_tilt_deriv_eq (P : CassPrimitives f U d m) (B : ℝ) {K k : ℝ} (hk : 0 < k)
    (hkK : k ≤ K) : deriv (saddle_tilt f B K) k = deriv f k + B := by
  rw [(saddle_tilt_hasDerivAt P B K hk).deriv, saddle_g_eq_one hkK]
  ring

/-- **The global saddle path with disinvestment allowed.** Under the Cass assumptions and
`u'(∞) = 0`, from every `k₀ > 0` there is a solution of the planner's first-order system
(`k̇ = f(k) − mk − c`, `μ = e^{−dt}u'(c)`, `μ̇ = −μ(f'(k) − m)`) with positive capital, the
transversality condition, the Euler equation `ċ = −(u'/u'')(c)(f'(k) − (d + m))`, converging to
`(k*, c*)`, monotonically in both coordinates. It is the certified optimum of a tilted economy
(`saddle_tilt_interior`) in which the irreversibility constraint never binds. -/
theorem saddle_tilt_interior (P : CassPrimitives f U d m)
    (hUtop : Tendsto (deriv U) atTop (𝓝 0)) {k0 : ℝ} (hk0 : 0 < k0) :
    ∃ B, ∃ hB : 0 < B, ∃ a : FeasiblePath (saddle_tilt f B (max k0 (cassSteady P) + 1)) (m + B),
      ∃ q : ℝ → ℝ, a.capital 0 = k0 ∧
        CassCertificate (saddle_tilt f B (max k0 (cassSteady P) + 1)) U d (m + B) a q ∧
        (∀ t, 0 ≤ t → 0 < a.investment t) ∧
        cassSteady (saddle_tilt_primitives P hB (max k0 (cassSteady P) + 1)) = cassSteady P := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  set ks := cassSteady P
  set K := max k0 ks with hKdef
  set L := min k0 ks with hLdef
  have hL : 0 < L := lt_min hk0 hks
  have hK0 : 0 ≤ K := hk0.le.trans (le_max_left _ _)
  have hKpos : 0 < K := hk0.trans_le (le_max_left _ _)
  have hLK : L ≤ K := (min_le_left _ _).trans (le_max_left _ _)
  set cbar := f K + 1 with hcbar
  have hcbar0 : 0 < cbar := by linarith [saddle_f_pos P hKpos]
  set Λ := d + m with hΛ
  have hΛ0 : 0 ≤ Λ := (add_pos P.d_pos P.m_pos).le
  set ε := deriv U cbar * Real.exp (-(Λ * K)) with hεdef
  have hε : 0 < ε := mul_pos (P.U_prime_pos cbar hcbar0) (Real.exp_pos _)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hUtop.eventually (gt_mem_nhds hε))
  set B := (|X| + cbar + 1) / L with hBdef
  have hB : 0 < B := div_pos (by positivity) hL
  have hBL : B * L = |X| + cbar + 1 := by rw [hBdef]; field_simp
  have hUBL : deriv U (B * L) < ε := hX _ (by rw [hBL]; linarith [le_abs_self X])
  have hBLpos : 0 < B * L := mul_pos hB hL
  set P' := saddle_tilt_primitives P hB (K + 1)
  have hsteady : cassSteady P' = ks :=
    saddle_tilt_steady P hB ((le_max_right k0 ks).trans (by linarith))
  obtain ⟨a, q, h0, hc⟩ := exists_certified P' hk0
  refine ⟨B, hB, a, q, h0, hc, ?_, hsteady⟩
  have hbd : ∀ t, 0 ≤ t → L ≤ a.capital t ∧ a.capital t ≤ K := fun t ht => by
    have h := saddle_capital_between P' hc ht
    rwa [h0, hsteady] at h
  have hkpos : ∀ t, 0 ≤ t → 0 < a.capital t := fun t ht => hL.trans_le (hbd t ht).1
  have hfeq : ∀ t, 0 ≤ t →
      saddle_tilt f B (K + 1) (a.capital t) = f (a.capital t) + B * a.capital t :=
    fun t ht => saddle_tilt_eq (by linarith) (by linarith [(hbd t ht).2])
  have hfd : ∀ t, 0 ≤ t →
      deriv (saddle_tilt f B (K + 1)) (a.capital t) = deriv f (a.capital t) + B :=
    fun t ht => saddle_tilt_deriv_eq P B (hkpos t ht) (by linarith [(hbd t ht).2])
  have hkd : ∀ t, 0 ≤ t → HasDerivAt a.capital
      (f (a.capital t) - m * a.capital t - a.consumption t) t := fun t ht => by
    have h := a.hasDerivAt_capital' ht
    rw [hfeq t ht] at h
    convert h using 1
    ring
  have hUanti := AKMM.ContinuousTime.ramseyPhase_uprime_anti P
  -- a date with zero investment has huge consumption
  have hcorner : ∀ s, 0 ≤ s → a.investment s = 0 → B * L ≤ a.consumption s := fun s hs hz => by
    have hr := a.resource s hs
    rw [hz, hfeq s hs] at hr
    have := mul_le_mul_of_nonneg_left (hbd s hs).1 hB.le
    linarith [saddle_f_pos P (hkpos s hs)]
  intro t1 ht1
  by_contra hz
  have hz0 : a.investment t1 = 0 := le_antisymm (not_lt.mp hz) (hc.investment_nonneg t1 ht1)
  have hq1 : q t1 < ε := by
    have hw := hc.wedge t1 ht1
    have hanti := hUanti.antitoneOn (mem_Ioi.mpr hBLpos)
      (mem_Ioi.mpr (a.consumption_pos t1 ht1)) (hcorner t1 ht1 hz0)
    linarith
  -- Gronwall: `q(s) ≤ q(t₁) e^{Λ (s - t₁)}`
  have hφd : ∀ s, 0 ≤ s → HasDerivAt (fun x => Real.exp (-(Λ * x)) * q x)
      (Real.exp (-(Λ * s)) * ((d + (m + B)) * q s - deriv U (a.consumption s) *
        deriv (saddle_tilt f B (K + 1)) (a.capital s)) + Real.exp (-(Λ * s)) * (-Λ) * q s) s :=
    fun s hs => by
      have he : HasDerivAt (fun x => Real.exp (-(Λ * x))) (Real.exp (-(Λ * s)) * (-Λ)) s := by
        have h1 : HasDerivAt (fun x : ℝ => -(Λ * x)) (-Λ) s := by
          simpa using ((hasDerivAt_id s).const_mul Λ).fun_neg
        exact h1.exp
      convert he.mul (hc.costate s hs) using 1
      ring
  have hgron : ∀ s, t1 ≤ s → Real.exp (-(Λ * s)) * q s ≤ Real.exp (-(Λ * t1)) * q t1 := by
    have hanti : AntitoneOn (fun x => Real.exp (-(Λ * x)) * q x) (Ici t1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici t1)
        (HasDerivAt.continuousOn fun s hs => hφd s (ht1.trans hs))
        (fun s hs => (hφd s (ht1.trans (interior_subset hs))).differentiableAt
          |>.differentiableWithinAt) fun s hs => ?_
      have hs0 : 0 ≤ s := ht1.trans (interior_subset hs)
      rw [(hφd s hs0).deriv, hfd s hs0]
      have hw := hc.wedge s hs0
      have hq0 := hc.price_nonneg s hs0
      have hfp := P.f_prime_pos _ (hkpos s hs0)
      have he := Real.exp_pos (-(Λ * s))
      have key : (d + (m + B)) * q s - deriv U (a.consumption s) * (deriv f (a.capital s) + B)
          - Λ * q s ≤ 0 := by
        rw [hΛ]; nlinarith
      nlinarith
    exact fun s hs => hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hwin : ∀ s, t1 ≤ s → s ≤ t1 + K → q s < deriv U cbar := by
    intro s hs1 hs2
    have h := hgron s hs1
    have hq0 := hc.price_nonneg t1 ht1
    have hexp : Real.exp (-(Λ * t1)) = Real.exp (-(Λ * s)) * Real.exp (Λ * (s - t1)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, mul_assoc] at h
    have hqs : q s ≤ Real.exp (Λ * (s - t1)) * q t1 :=
      le_of_mul_le_mul_left h (Real.exp_pos _)
    have hle : Real.exp (Λ * (s - t1)) ≤ Real.exp (Λ * K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hΛ0)
    have hεe : ε * Real.exp (Λ * K) = deriv U cbar := by
      rw [hεdef, mul_assoc, ← Real.exp_add]; simp
    calc q s ≤ Real.exp (Λ * (s - t1)) * q t1 := hqs
      _ ≤ Real.exp (Λ * K) * q t1 := mul_le_mul_of_nonneg_right hle hq0
      _ < Real.exp (Λ * K) * ε := mul_lt_mul_of_pos_left hq1 (Real.exp_pos _)
      _ = deriv U cbar := by rw [mul_comm]; exact hεe
  have hcbig : ∀ s, t1 ≤ s → s ≤ t1 + K → cbar < a.consumption s := by
    intro s hs1 hs2
    have hs0 : 0 ≤ s := ht1.trans hs1
    by_contra hle
    push Not at hle
    have h1 := hUanti.antitoneOn (mem_Ioi.mpr (a.consumption_pos s hs0)) (mem_Ioi.mpr hcbar0) hle
    have hlt : q s - deriv U (a.consumption s) ≠ 0 := by linarith [hwin s hs1 hs2]
    have hzs : a.investment s = 0 := (mul_eq_zero.mp (hc.slack s hs0)).resolve_left hlt
    have := hcorner s hs0 hzs
    rw [hBL] at this
    linarith [abs_nonneg X]
  -- capital falls at rate at least one on `[t₁, t₁ + K]`
  have hψd : ∀ s, 0 ≤ s → HasDerivAt (fun x => a.capital x + x)
      (f (a.capital s) - m * a.capital s - a.consumption s + 1) s :=
    fun s hs => (hkd s hs).add (hasDerivAt_id s)
  have hψ : AntitoneOn (fun x => a.capital x + x) (Icc t1 (t1 + K)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (HasDerivAt.continuousOn fun s hs => hψd s (ht1.trans hs.1))
      (fun s hs => (hψd s (ht1.trans (interior_subset hs).1)).differentiableAt
        |>.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs0 : 0 ≤ s := ht1.trans hs.1.le
    rw [(hψd s hs0).deriv]
    have hfK := saddle_f_mono P (hkpos s hs0) (hbd s hs0).2
    have hmk := mul_pos P.m_pos (hkpos s hs0)
    linarith [hcbig s hs.1.le hs.2.le]
  have h := hψ (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    (by linarith : t1 ≤ t1 + K)
  simp only at h
  have := hkpos (t1 + K) (by linarith)
  linarith [(hbd t1 ht1).2]


theorem saddle_exists (P : CassPrimitives f U d m)
    (hUtop : Tendsto (deriv U) atTop (𝓝 0)) {k0 : ℝ} (hk0 : 0 < k0) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧ AKMM.ContinuousTime.ramseyPhaseSolution f U d m k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      (k0 = cassSteady P → ∀ t, 0 ≤ t → k t = cassSteady P ∧ c t = cassSteadyConsumption P) ∧
      (∀ t, 0 < t → HasDerivAt c
        (-(deriv U (c t)) / deriv (deriv U) (c t) * (deriv f (k t) - (d + m))) t) ∧
      (deriv (deriv f) (cassSteady P) < 0 → k0 ≠ cassSteady P →
        Tendsto (fun t => (f (k t) - m * k t - c t) / (k t - cassSteady P)) atTop
          (𝓝 (-cassSpeed P)) ∧
        Tendsto (fun t => Real.log |k t - cassSteady P| / t) atTop (𝓝 (-cassSpeed P)) ∧
        Tendsto (fun t => Real.log |c t - cassSteadyConsumption P| / t) atTop
          (𝓝 (-cassSpeed P))) := by
  obtain ⟨B, hB, a, q, h0, hc, hint, hsteady⟩ := saddle_tilt_interior P hUtop hk0
  set P' := saddle_tilt_primitives P hB ((max k0 (cassSteady P) + 1))
  have hK0 : 0 ≤ (max k0 (cassSteady P) + 1) := by linarith [le_max_left k0 (cassSteady P)]
  have hbd : ∀ t, 0 ≤ t → a.capital t ≤ (max k0 (cassSteady P) + 1) := fun t ht => by
    have h := (saddle_capital_between P' hc ht).2
    rw [h0, hsteady] at h
    linarith
  have hkpos : ∀ t, 0 ≤ t → 0 < a.capital t := hc.capital_pos
  have hqU : ∀ t, 0 ≤ t → q t = deriv U (a.consumption t) := fun t ht => by
    have h := hc.slack t ht
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h (hint t ht).ne'
  have hkd : ∀ t, 0 ≤ t → HasDerivAt a.capital
      (f (a.capital t) - m * a.capital t - a.consumption t) t := fun t ht => by
    have h := a.hasDerivAt_capital' ht
    rw [saddle_tilt_eq hK0 (hbd t ht)] at h
    convert h using 1
    ring
  have hks := cassSteady_spec P
  have hcssP : cassSteadyConsumption P' = cassSteadyConsumption P := by
    simp only [cassSteadyConsumption]
    rw [hsteady, saddle_tilt_eq hK0 (by linarith [le_max_right k0 (cassSteady P)])]
    ring
  have hf2eq : deriv (deriv (saddle_tilt f B (max k0 (cassSteady P) + 1))) (cassSteady P) =
      deriv (deriv f) (cassSteady P) := by
    rw [(saddle_tilt_deriv_eventually P B _ hks.1).deriv_eq]
    have hg : saddle_g (max k0 (cassSteady P) + 1) =ᶠ[𝓝 (cassSteady P)] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (by linarith [le_max_right k0 (cassSteady P)] :
        cassSteady P < max k0 (cassSteady P) + 1)] with x hx
      exact saddle_g_eq_one hx.le
    have hgd : HasDerivAt (saddle_g (max k0 (cassSteady P) + 1)) 0 (cassSteady P) :=
      (hasDerivAt_const _ _).congr_of_eventuallyEq hg
    have h := ((P.f_second _ hks.1).hasDerivAt).fun_add (hgd.const_mul B)
    rw [h.deriv]
    ring
  have hspeed : cassSpeed P' = cassSpeed P := by
    simp only [cassSpeed, cassCurvature]
    rw [hsteady, hcssP, hf2eq]
  have hrate : deriv (deriv f) (cassSteady P) < 0 → k0 ≠ cassSteady P →
      Tendsto (fun t => (f (a.capital t) - m * a.capital t - a.consumption t) /
        (a.capital t - cassSteady P)) atTop (𝓝 (-cassSpeed P)) ∧
      Tendsto (fun t => Real.log |a.capital t - cassSteady P| / t) atTop (𝓝 (-cassSpeed P)) ∧
      Tendsto (fun t => Real.log |a.consumption t - cassSteadyConsumption P| / t) atTop
        (𝓝 (-cassSpeed P)) := by
    intro hf2 hne
    have hf2' : deriv (deriv (saddle_tilt f B (max k0 (cassSteady P) + 1))) (cassSteady P') < 0 :=
      by rw [hsteady, hf2eq]; exact hf2
    have hne' : a.capital 0 ≠ cassSteady P' := by rw [h0, hsteady]; exact hne
    have h1 := speed_tendsto P' hf2' hc hne'
    have h2 := capital_rate P' hf2' hc hne'
    have h3 := consumption_rate P' hf2' hc hne'
    rw [hspeed, hsteady] at h1 h2
    rw [hspeed, hcssP] at h3
    refine ⟨h1.congr' ?_, h2, h3⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [saddle_tilt_eq hK0 (hbd t ht)]
    ring
  obtain ⟨hk, hcon, hbelow, habove, hconst⟩ := hc.dynamics P'
  have hcss : saddle_tilt f B ((max k0 (cassSteady P) + 1)) (cassSteady P) -
      (m + B) * cassSteady P =
      cassSteadyConsumption P := by
    rw [saddle_tilt_eq hK0 (by linarith [le_max_right k0 (cassSteady P)]), cassSteadyConsumption]
    ring
  rw [hsteady] at hk hcon hbelow habove hconst
  rw [hcss] at hcon hconst
  rw [h0] at hbelow habove hconst
  refine ⟨a.capital, a.consumption, fun t => discount d t * q t, h0,
    ⟨a.consumption_pos, a.consumption_continuous, hkd, fun t ht => ?_, fun t ht => ?_⟩,
    hkpos, ?_, hk, hcon, hbelow, habove, ?_, fun t ht => ?_, hrate⟩
  · simp only [discount]
    rw [hqU t ht]
  · have h := hasDerivAt_discounted_costate (hc.costate t ht)
    convert h using 1
    rw [saddle_tilt_deriv_eq P B (hkpos t ht) (hbd t ht), ← hqU t ht]
    ring
  · have h := hc.transversality.mul hk
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp only [discount]
    rw [hqU T hT]
  · intro heq t ht
    exact hconst heq t ht
  · rcases eq_or_ne k0 (cassSteady P) with heq | hne
    · have hct : a.consumption =ᶠ[𝓝 t] fun _ => cassSteadyConsumption P := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (hconst heq s (le_of_lt hs)).2
      have hkt := (hconst heq t ht.le).1
      rw [hkt, hks.2, sub_self, mul_zero]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hct
    · have h := hc.hasDerivAt_consumption P' (by rw [h0, hsteady]; exact hne) le_rfl hint ht
      convert h using 2
      rw [saddle_tilt_deriv_eq P B (hkpos t ht.le) (hbd t ht.le)]
      ring


/-- A path `(k, c)` from `k₀` is **catching-up optimal** in the planner's problem with
disinvestment allowed: against every path from `k₀` with `k' ≥ 0`, positive continuous
consumption and `k̇' = f(k') − mk' − c'`, its finite-horizon welfare advantage is eventually
below any `ε > 0`. -/
def saddle_CatchingUp (f U : ℝ → ℝ) (d m k0 : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ k' c' : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ k' t) → (∀ t, 0 ≤ t → 0 < c' t) →
    ContinuousOn c' (Ici 0) → (∀ t, 0 ≤ t → HasDerivAt k' (f (k' t) - m * k' t - c' t) t) →
    k' 0 = k0 → ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c t)) + ε

/-- Utility is strictly increasing on `(0, ∞)`. -/
theorem saddle_U_strictMono (P : CassPrimitives f U d m) : StrictMonoOn U (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) P.U_cont fun y hy => ?_
  rw [interior_Ioi] at hy
  exact P.U_prime_pos y hy

/-- **Uniqueness of the optimum.** Two catching-up optimal paths from the same stock coincide:
otherwise the average of the two capital paths, with the consumption it leaves (at least the
average consumption, strictly more where the capital stocks differ, by strict concavity of `f`),
beats both by a fixed margin, by strict concavity and monotonicity of `u`. -/
theorem saddle_eq_of_catchingUp (P : CassPrimitives f U d m) {k1 c1 k2 c2 : ℝ → ℝ}
    (hk1 : ∀ t, 0 ≤ t → 0 < k1 t) (hc1 : ∀ t, 0 ≤ t → 0 < c1 t)
    (hcc1 : ContinuousOn c1 (Ici 0))
    (hkd1 : ∀ t, 0 ≤ t → HasDerivAt k1 (f (k1 t) - m * k1 t - c1 t) t)
    (hk2 : ∀ t, 0 ≤ t → 0 < k2 t) (hc2 : ∀ t, 0 ≤ t → 0 < c2 t)
    (hcc2 : ContinuousOn c2 (Ici 0))
    (hkd2 : ∀ t, 0 ≤ t → HasDerivAt k2 (f (k2 t) - m * k2 t - c2 t) t) (h0 : k1 0 = k2 0)
    (hopt1 : saddle_CatchingUp f U d m (k1 0) c1) (hopt2 : saddle_CatchingUp f U d m (k2 0) c2) :
    ∀ t, 0 ≤ t → k1 t = k2 t ∧ c1 t = c2 t := by
  by_contra hne
  push Not at hne
  obtain ⟨t1, ht1, hne1⟩ := hne
  have hgap1 : k1 t1 ≠ k2 t1 ∨ c1 t1 ≠ c2 t1 := by
    by_cases h : k1 t1 = k2 t1
    · exact Or.inr (hne1 h)
    · exact Or.inl h
  have hd := P.d_pos
  set km : ℝ → ℝ := fun t => (k1 t + k2 t) / 2 with hkmdef
  set cm : ℝ → ℝ := fun t => f (km t) - m * km t -
    ((f (k1 t) - m * k1 t - c1 t) + (f (k2 t) - m * k2 t - c2 t)) / 2 with hcmdef
  have hkm : ∀ t, 0 ≤ t → 0 < km t := fun t ht => by
    simp only [km]; linarith [hk1 t ht, hk2 t ht]
  have hkmd : ∀ t, 0 ≤ t → HasDerivAt km (f (km t) - m * km t - cm t) t := fun t ht => by
    have h := ((hkd1 t ht).add (hkd2 t ht)).div_const 2
    convert h using 1
    simp only [cm]
    ring
  have hmid : ∀ t, 0 ≤ t → 1 / 2 * f (k1 t) + 1 / 2 * f (k2 t) ≤ f (km t) := fun t ht => by
    have h := P.f_conc.concaveOn.2 (mem_Ici.mpr (hk1 t ht).le) (mem_Ici.mpr (hk2 t ht).le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    simp only [km]
    convert h using 2; ring
  have hcm : ∀ t, 0 ≤ t → (c1 t + c2 t) / 2 ≤ cm t := fun t ht => by
    have := hmid t ht
    simp only [cm, km] at this ⊢
    linarith
  have hcavg : ∀ t, 0 ≤ t → 0 < (c1 t + c2 t) / 2 := fun t ht => by
    linarith [hc1 t ht, hc2 t ht]
  have hcmpos : ∀ t, 0 ≤ t → 0 < cm t := fun t ht => (hcavg t ht).trans_le (hcm t ht)
  have hfc : ContinuousOn f (Ioi 0) := fun x hx =>
    (P.f_diff x hx).continuousAt.continuousWithinAt
  have hkc1 : ContinuousOn k1 (Ici 0) := fun t ht =>
    (hkd1 t ht).continuousAt.continuousWithinAt
  have hkc2 : ContinuousOn k2 (Ici 0) := fun t ht =>
    (hkd2 t ht).continuousAt.continuousWithinAt
  have hkmc : ContinuousOn km (Ici 0) := (hkc1.add hkc2).div_const 2
  have hfk1 : ContinuousOn (fun t => f (k1 t)) (Ici 0) := hfc.comp hkc1 fun t ht => hk1 t ht
  have hfk2 : ContinuousOn (fun t => f (k2 t)) (Ici 0) := hfc.comp hkc2 fun t ht => hk2 t ht
  have hfkm : ContinuousOn (fun t => f (km t)) (Ici 0) := hfc.comp hkmc fun t ht => hkm t ht
  have hcmc : ContinuousOn cm (Ici 0) :=
    (hfkm.sub (continuousOn_const.mul hkmc)).sub
      ((((hfk1.sub (continuousOn_const.mul hkc1)).sub hcc1).add
        ((hfk2.sub (continuousOn_const.mul hkc2)).sub hcc2)).div_const 2)
  have hA := hopt1 km cm (fun t ht => (hkm t ht).le) hcmpos hcmc hkmd
    (by simp only [km]; rw [h0]; ring)
  have hB := hopt2 km cm (fun t ht => (hkm t ht).le) hcmpos hcmc hkmd
    (by simp only [km]; rw [h0]; ring)
  -- the gap
  have hUc := P.U_cont
  have hUm := saddle_U_strictMono P
  set G : ℝ → ℝ := fun t => U (cm t) - (U (c1 t) + U (c2 t)) / 2 with hGdef
  have havg : ∀ t, 0 ≤ t → (U (c1 t) + U (c2 t)) / 2 ≤ U ((c1 t + c2 t) / 2) := fun t ht => by
    have h := P.U_conc.concaveOn.2 (mem_Ioi.mpr (hc1 t ht)) (mem_Ioi.mpr (hc2 t ht))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : (c1 t + c2 t) / 2 = 1 / 2 * c1 t + 1 / 2 * c2 t := by ring
    rw [e]
    linarith
  have hGnn : ∀ t, 0 ≤ t → 0 ≤ G t := fun t ht => by
    have := hUm.monotoneOn (mem_Ioi.mpr (hcavg t ht)) (mem_Ioi.mpr (hcmpos t ht)) (hcm t ht)
    simp only [G]
    linarith [havg t ht]
  have hG1 : 0 < G t1 := by
    simp only [G]
    rcases hgap1 with hk | hc
    · have hs := P.f_conc.2 (mem_Ici.mpr (hk1 t1 ht1).le) (mem_Ici.mpr (hk2 t1 ht1).le) hk
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hs
      have hlt : (c1 t1 + c2 t1) / 2 < cm t1 := by
        simp only [cm, km]
        have e : (k1 t1 + k2 t1) / 2 = 1 / 2 * k1 t1 + 1 / 2 * k2 t1 := by ring
        rw [e]
        linarith
      have := hUm (mem_Ioi.mpr (hcavg t1 ht1)) (mem_Ioi.mpr (hcmpos t1 ht1)) hlt
      linarith [havg t1 ht1]
    · have h := P.U_conc.2 (mem_Ioi.mpr (hc1 t1 ht1)) (mem_Ioi.mpr (hc2 t1 ht1)) hc
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      have e : (c1 t1 + c2 t1) / 2 = 1 / 2 * c1 t1 + 1 / 2 * c2 t1 := by ring
      have := hUm.monotoneOn (mem_Ioi.mpr (hcavg t1 ht1)) (mem_Ioi.mpr (hcmpos t1 ht1))
        (hcm t1 ht1)
      rw [e] at this
      linarith
  -- continuity of the integrands
  have hE : Continuous fun t : ℝ => Real.exp (-d * t) := by fun_prop
  have hUcc1 : ContinuousOn (fun t => U (c1 t)) (Ici 0) := hUc.comp hcc1 fun t ht => hc1 t ht
  have hUcc2 : ContinuousOn (fun t => U (c2 t)) (Ici 0) := hUc.comp hcc2 fun t ht => hc2 t ht
  have hUcmc : ContinuousOn (fun t => U (cm t)) (Ici 0) := hUc.comp hcmc fun t ht => hcmpos t ht
  have hGc : ContinuousOn G (Ici 0) := hUcmc.sub ((hUcc1.add hUcc2).div_const 2)
  have hint : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun t => Real.exp (-d * t) * g t) MeasureTheory.volume a b := by
    intro g hg a b ha hb
    refine ((hE.continuousOn).mul hg).mono ?_ |>.intervalIntegrable
    intro t ht
    rcases mem_uIcc.mp ht with h | h
    · exact ha.trans h.1
    · exact hb.trans h.1
  -- a fixed welfare margin from the gap near `t₁`
  have hev : ∀ᶠ t in 𝓝[≥] t1, G t1 / 2 < G t :=
    ((hGc t1 (mem_Ici.mpr ht1)).mono (Ici_subset_Ici.mpr ht1)).eventually
      (lt_mem_nhds (half_lt_self hG1))
  obtain ⟨t2, ht2, ht2sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
  have ht20 : 0 ≤ t2 := ht1.trans ht2.le
  set η := (t2 - t1) * (Real.exp (-d * t2) * (G t1 / 2)) with hηdef
  have hη : 0 < η := mul_pos (sub_pos.mpr ht2) (mul_pos (Real.exp_pos _) (half_pos hG1))
  have hgap : ∀ T, t2 ≤ T → η ≤ ∫ t in (0 : ℝ)..T, Real.exp (-d * t) * G t := by
    intro T hT
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint hGc 0 t1 le_rfl ht1)
      (hint hGc t1 T ht1 (ht20.trans hT)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint hGc t1 t2 ht1 ht20)
      (hint hGc t2 T ht20 (ht20.trans hT))]
    have h0' : 0 ≤ ∫ t in (0 : ℝ)..t1, Real.exp (-d * t) * G t :=
      intervalIntegral.integral_nonneg ht1 fun t htt =>
        mul_nonneg (Real.exp_pos _).le (hGnn t htt.1)
    have h1 : η ≤ ∫ t in t1..t2, Real.exp (-d * t) * G t := by
      have h := intervalIntegral.integral_mono_on ht2.le
        (intervalIntegrable_const (μ := MeasureTheory.volume)
          (c := Real.exp (-d * t2) * (G t1 / 2))) (hint hGc t1 t2 ht1 ht20)
        fun t htt => by
          have hGt := ht2sub htt
          simp only [mem_ofPred_eq] at hGt
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) hGt.le (half_pos hG1).le
            (Real.exp_pos _).le
          nlinarith [htt.2]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      exact h
    have h2 : 0 ≤ ∫ t in t2..T, Real.exp (-d * t) * G t :=
      intervalIntegral.integral_nonneg hT fun t htt =>
        mul_nonneg (Real.exp_pos _).le (hGnn t (ht20.trans htt.1))
    linarith
  have hlow : ∀ T, 0 ≤ T → (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c1 t)) / 2 +
      (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c2 t)) / 2 +
      (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * G t) =
      ∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (cm t) := by
    intro T hT
    have e : (fun t => Real.exp (-d * t) * U (cm t)) = fun t =>
        (1 / 2 * (Real.exp (-d * t) * U (c1 t)) + 1 / 2 * (Real.exp (-d * t) * U (c2 t))) +
          Real.exp (-d * t) * G t := by
      funext t; simp only [G]; ring
    rw [e, intervalIntegral.integral_add (((hint hUcc1 0 T le_rfl hT).const_mul (1 / 2)).add
      ((hint hUcc2 0 T le_rfl hT).const_mul (1 / 2))) (hint hGc 0 T le_rfl hT),
      intervalIntegral.integral_add ((hint hUcc1 0 T le_rfl hT).const_mul (1 / 2))
        ((hint hUcc2 0 T le_rfl hT).const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  obtain ⟨T, hT⟩ := ((hA (η / 4) (by positivity)).and ((hB (η / 4) (by positivity)).and
    (eventually_ge_atTop t2))).exists
  have h1 := hlow T (ht20.trans hT.2.2)
  have h2 := hgap T hT.2.2
  linarith [hT.1, hT.2.1]


/-- Mangasarian sufficiency: a solution of the first-order system with positive capital and
the transversality condition is catching-up optimal (AKMM `mangasarian_planner`). -/
theorem saddle_catchingUp_of_solution (P : CassPrimitives f U d m) {k c μ : ℝ → ℝ}
    (hsol : AKMM.ContinuousTime.ramseyPhaseSolution f U d m k c μ)
    (hk : ∀ t, 0 ≤ t → 0 < k t)
    (htvc : Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0)) :
    saddle_CatchingUp f U d m (k 0) c := by
  intro k' c' hk' hc' hcc' hkd' h0
  obtain ⟨hc, hcc, hkd, h9A1, h9A2⟩ := hsol
  exact (AKMM.ContinuousTime.mangasarian_planner (f' := deriv f) P.f_conc.concaveOn
    P.U_conc.concaveOn (fun y hy => (P.U_diff y hy).hasDerivAt)
    (fun y hy => (P.U_prime_pos y hy).le) hk (fun t ht => (P.f_diff _ (hk t ht)).hasDerivAt)
    hc hcc hkd h9A1 h9A2 htvc hk' hc' hcc' hkd' h0).1

/-- A path converging to `(k*, c*)` with `c* > 0` satisfies the transversality condition. -/
theorem saddle_tvc_of_tendsto (P : CassPrimitives f U d m) {k c : ℝ → ℝ}
    (hk : Tendsto k atTop (𝓝 (cassSteady P)))
    (hc : Tendsto c atTop (𝓝 (cassSteadyConsumption P))) :
    Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0) := by
  have hcs := cassSteadyConsumption_pos P
  have hU : Tendsto (fun T => deriv U (c T)) atTop (𝓝 (deriv U (cassSteadyConsumption P))) :=
    ((P.U_prime_cont.continuousAt (Ioi_mem_nhds hcs)).tendsto).comp hc
  have he : Tendsto (fun T : ℝ => Real.exp (-d * T)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr P.d_pos))
    simpa [Function.comp_def] using this
  have h := (he.mul hU).mul hk
  simpa using h


/-- **Uniqueness of the equilibrium path.** Two solutions of the first-order system from the
same stock with positive capital coincide when both satisfy the transversality condition (or
converge to the steady state, which implies it): both are catching-up optimal by Mangasarian
sufficiency, and two catching-up optima coincide (`saddle_eq_of_catchingUp`). -/
theorem saddle_unique (P : CassPrimitives f U d m) {k c μ k' c' μ' : ℝ → ℝ}
    (hsol : AKMM.ContinuousTime.ramseyPhaseSolution f U d m k c μ) (hk : ∀ t, 0 ≤ t → 0 < k t)
    (htvc : Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0))
    (hsol' : AKMM.ContinuousTime.ramseyPhaseSolution f U d m k' c' μ')
    (hk' : ∀ t, 0 ≤ t → 0 < k' t) (h0 : k' 0 = k 0)
    (htv : Tendsto (fun T => Real.exp (-d * T) * deriv U (c' T) * k' T) atTop (𝓝 0) ∨
      (Tendsto k' atTop (𝓝 (cassSteady P)) ∧
        Tendsto c' atTop (𝓝 (cassSteadyConsumption P)))) :
    ∀ t, 0 ≤ t → k' t = k t ∧ c' t = c t := by
  have htvc' : Tendsto (fun T => Real.exp (-d * T) * deriv U (c' T) * k' T) atTop (𝓝 0) := by
    rcases htv with h | ⟨h1, h2⟩
    · exact h
    · exact saddle_tvc_of_tendsto P h1 h2
  exact saddle_eq_of_catchingUp P hk' hsol'.1 hsol'.2.1 hsol'.2.2.1 hk hsol.1 hsol.2.1
    hsol.2.2.1 h0 (saddle_catchingUp_of_solution P hsol' hk' htvc')
    (saddle_catchingUp_of_solution P hsol hk htvc)

/-- The elasticity of marginal utility `ε_u(c) = −u''(c) c / u'(c)` (Acemoglu (8.16)). -/
noncomputable def saddle_elasticity (u : ℝ → ℝ) (c : ℝ) : ℝ :=
  -(deriv (deriv u) c) * c / deriv u c

/-- Acemoglu, Proposition 8.4, MS p. 322, **with disinvestment allowed and for every
`k(0) > 0`**. Assumptions 1–3 and 4′ are the Cass assumptions `P` for `(d, m) = (ρ − n, n + δ)`
together with `u'(∞) = 0` (Assumption 3). There is a path with `k(0) = k₀` solving (8.24),
the costate form of (8.25) and its Euler form `ċ = c (f'(k) − δ − ρ)/ε_u(c)`, the
transversality condition, converging to `(k*, c*)` with `f'(k*) = ρ + δ` (8.21) and
`c* = f(k*) − (n + δ)k*` (8.22); if `k₀ < k*` then `k ↑ k*`, `c ↑ c*`, if `k₀ > k*` then
`k ↓ k*`, `c ↓ c*` (strictly). It is catching-up optimal against every feasible path (initial
consumption above output allowed), and it is the only solution of the system from `k₀` with
positive capital that satisfies the transversality condition or converges to the steady state.
-/
theorem proposition_8_4 {f u : ℝ → ℝ} {ρ n δ k0 : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0) :
    deriv f (cassSteady P) = ρ + δ ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + δ) * cassSteady P ∧
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 < t → HasDerivAt c
        (c t * ((deriv f (k t) - δ - ρ) / saddle_elasticity u (c t))) t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (c T) * k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      saddle_CatchingUp f u (ρ - n) (n + δ) k0 c ∧
      ∀ k' c' μ' : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) k' c' μ' →
        (∀ t, 0 ≤ t → 0 < k' t) → k' 0 = k0 →
        (Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (c' T) * k' T) atTop (𝓝 0) ∨
          (Tendsto k' atTop (𝓝 (cassSteady P)) ∧
            Tendsto c' atTop (𝓝 (cassSteadyConsumption P)))) →
        ∀ t, 0 ≤ t → k' t = k t ∧ c' t = c t := by
  have hks := cassSteady_spec P
  refine ⟨by rw [hks.2]; ring, rfl, ?_⟩
  obtain ⟨k, c, μ, h0, hsol, hk, htvc, hlim, hclim, hmono, hanti, -, heul, -⟩ :=
    saddle_exists P hu hk0
  have hopt := saddle_catchingUp_of_solution P hsol hk htvc
  rw [h0] at hopt
  refine ⟨k, c, μ, h0, hsol, hk, fun t ht => ?_, htvc, hlim, hclim, hmono, hanti, hopt, ?_⟩
  · have hct := hsol.1 t ht.le
    have hu1 := P.U_prime_pos _ hct
    have hu2 := P.U_second_neg _ hct
    convert heul t ht using 1
    simp only [saddle_elasticity]
    field_simp
    ring
  · intro k' c' μ' hsol' hk' h0' htv
    exact saddle_unique P hsol hk htvc hsol' hk' (h0'.trans h0.symm) htv

/-- Acemoglu, Assumption 3, MS p. 309, for CRRA utility `(c^{1−θ} − 1)/(1 − θ)` with
`θ > 0`, `θ ≠ 1`: `u'(c) = c^{−θ} → 0` as `c → ∞`. -/
theorem saddle_crra_uprime_tendsto {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    Tendsto (deriv (AKMM.ContinuousTime.crraUtility θ)) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop hθ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact ((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 hc).1.deriv).symm

/-- Non-vacuity of Proposition 8.4: Cobb–Douglas `f(k) = k^α` with CRRA utility, `ρ > n` and
`n + δ > 0`, satisfies its hypotheses. -/
theorem proposition_8_4_hypotheses_cobbDouglas_crra {α θ ρ n δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hρn : n < ρ) (hnδ : 0 < n + δ) :
    CassPrimitives (fun k : ℝ => k ^ α) (AKMM.ContinuousTime.crraUtility θ) (ρ - n) (n + δ) ∧
      Tendsto (deriv (AKMM.ContinuousTime.crraUtility θ)) atTop (𝓝 0) :=
  ⟨AKMM.ContinuousTime.ramseySaddle_primitives hα0 hα1 hθ hθ1 (sub_pos.mpr hρn) hnδ,
    saddle_crra_uprime_tendsto hθ hθ1⟩

/-- Acemoglu, §8.5, MS p. 323: the characteristic polynomial of the linearised system,
`det [[ρ − n − ξ, −1], [D, −ξ]] = ξ² − (ρ − n)ξ + D`, with `D = c* f''(k*)/ε_u(c*)`. -/
theorem saddle_linearization_det (r D ξ : ℝ) :
    Matrix.det !![r - ξ, -1; D, 0 - ξ] = ξ ^ 2 - r * ξ + D := by
  rw [Matrix.det_fin_two_of]
  ring

/-- Acemoglu, §8.5, MS p. 323: when `D = c* f''(k*)/ε_u(c*) < 0` the linearised system has two
real eigenvalues, `ξ₁ = (r − √(r² − 4D))/2 < 0 < ξ₂ = (r + √(r² − 4D))/2` (`r = ρ − n`), and these
are the only roots of the characteristic equation. -/
theorem saddle_linearization_eigenvalues {r D : ℝ} (hD : D < 0) :
    (r - Real.sqrt (r ^ 2 - 4 * D)) / 2 < 0 ∧ 0 < (r + Real.sqrt (r ^ 2 - 4 * D)) / 2 ∧
      ∀ ξ, Matrix.det !![r - ξ, -1; D, 0 - ξ] = 0 ↔
        ξ = (r - Real.sqrt (r ^ 2 - 4 * D)) / 2 ∨ ξ = (r + Real.sqrt (r ^ 2 - 4 * D)) / 2 := by
  have hpos : 0 ≤ r ^ 2 - 4 * D := by nlinarith [sq_nonneg r]
  set s := Real.sqrt (r ^ 2 - 4 * D) with hs
  have hs2 : s ^ 2 = r ^ 2 - 4 * D := Real.sq_sqrt hpos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hgt : |r| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
  have h1 : r < s := (le_abs_self r).trans_lt hgt
  have h2 : -r < s := (neg_le_abs r).trans_lt hgt
  refine ⟨by linarith, by linarith, fun ξ => ?_⟩
  rw [saddle_linearization_det]
  have hfac : ξ ^ 2 - r * ξ + D = (ξ - (r - s) / 2) * (ξ - (r + s) / 2) := by
    nlinarith [hs2]
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The determinant of the linearised Euler block is negative: `c* f''(k*)/ε_u(c*) < 0` when
`f''(k*) < 0`, `c* > 0`, `u' > 0` and `u'' < 0`. -/
theorem saddle_linearization_D_neg (P : CassPrimitives f U d m)
    (hf2 : deriv (deriv f) (cassSteady P) < 0) :
    cassSteadyConsumption P * deriv (deriv f) (cassSteady P) /
      saddle_elasticity U (cassSteadyConsumption P) < 0 := by
  have hc := cassSteadyConsumption_pos P
  have hu1 := P.U_prime_pos _ hc
  have hu2 := P.U_second_neg _ hc
  have he : 0 < saddle_elasticity U (cassSteadyConsumption P) := by
    unfold saddle_elasticity
    exact div_pos (mul_pos (neg_pos.mpr hu2) hc) hu1
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hf2) he

/-- The stable eigenvalue is minus EconomicGrowth's exact speed of convergence `β*`
(`cassSpeed`): `(d − √(d² − 4D))/2 = −β*` with `D = c* f''(k*)/ε_u(c*)`. -/
theorem saddle_stable_root_eq_speed (P : CassPrimitives f U d m) :
    (d - Real.sqrt (d ^ 2 - 4 * (cassSteadyConsumption P * deriv (deriv f) (cassSteady P) /
      saddle_elasticity U (cassSteadyConsumption P)))) / 2 = -cassSpeed P := by
  have hc := cassSteadyConsumption_pos P
  have hu1 := P.U_prime_pos _ hc
  have hu2 := P.U_second_neg _ hc
  have hD : cassSteadyConsumption P * deriv (deriv f) (cassSteady P) /
      saddle_elasticity U (cassSteadyConsumption P) = -cassCurvature P := by
    unfold saddle_elasticity cassCurvature
    field_simp
  rw [hD, cassSpeed]
  ring_nf


/-- `e^{at} → 0` for `a < 0`. -/
theorem saddle_exp_tendsto_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ => Real.exp (a * t)) atTop (𝓝 0) := by
  have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  simpa [Function.comp_def] using this

/-- Acemoglu, Exercise 8.11 (1)–(4), MS p. 339, for the linearised system in deviations
`x₁ = k − k*`, `x₂ = c − c*`: `ẋ₁ = r x₁ − x₂`, `ẋ₂ = D x₁` with `r = ρ − n > 0` irrelevant in
sign and `D < 0`. With the eigenvalues `ξ₁ < 0 < ξ₂`: (1) for all `η₁, η₂`,
`x₁ = η₁e^{ξ₁t} + η₂e^{ξ₂t}`, `x₂ = (r − ξ₁)η₁e^{ξ₁t} + (r − ξ₂)η₂e^{ξ₂t}` solves the system;
(2) `ξ₂ > 0`; (3) the deviation converges to `0` iff `η₂ = 0`; (4) then `η₁ = x₁(0)` and
`x₂(0) = (r − ξ₁) x₁(0)` (initial consumption on the stable arm). -/
theorem exercise_8_11 {r D : ℝ} (hD : D < 0) (η₁ η₂ : ℝ) :
    let ξ₁ := (r - Real.sqrt (r ^ 2 - 4 * D)) / 2
    let ξ₂ := (r + Real.sqrt (r ^ 2 - 4 * D)) / 2
    (∀ t, HasDerivAt (fun s => η₁ * Real.exp (ξ₁ * s) + η₂ * Real.exp (ξ₂ * s))
        (r * (η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t)) -
          ((r - ξ₁) * η₁ * Real.exp (ξ₁ * t) + (r - ξ₂) * η₂ * Real.exp (ξ₂ * t))) t ∧
      HasDerivAt (fun s => (r - ξ₁) * η₁ * Real.exp (ξ₁ * s) + (r - ξ₂) * η₂ * Real.exp (ξ₂ * s))
        (D * (η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t))) t) ∧
    ξ₁ < 0 ∧ 0 < ξ₂ ∧
    (Tendsto (fun t => η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t)) atTop (𝓝 0) ↔ η₂ = 0) ∧
    (η₂ = 0 → η₁ * Real.exp (ξ₁ * 0) + η₂ * Real.exp (ξ₂ * 0) = η₁ ∧
      (r - ξ₁) * η₁ * Real.exp (ξ₁ * 0) + (r - ξ₂) * η₂ * Real.exp (ξ₂ * 0) = (r - ξ₁) * η₁) := by
  intro ξ₁ ξ₂
  obtain ⟨h1, h2, hroot⟩ := saddle_linearization_eigenvalues (r := r) hD
  have hr1 : ξ₁ ^ 2 - r * ξ₁ + D = 0 := by
    rw [← saddle_linearization_det]; exact (hroot ξ₁).mpr (Or.inl rfl)
  have hr2 : ξ₂ ^ 2 - r * ξ₂ + D = 0 := by
    rw [← saddle_linearization_det]; exact (hroot ξ₂).mpr (Or.inr rfl)
  replace h1 : ξ₁ < 0 := h1
  replace h2 : 0 < ξ₂ := h2
  clear_value ξ₁ ξ₂
  have hE : ∀ (a t : ℝ), HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * t)) t :=
    fun a t => by
      have := ((hasDerivAt_id t).const_mul a).exp
      simpa [mul_comm] using this
  refine ⟨fun t => ⟨?_, ?_⟩, h1, h2, ⟨fun hlim => ?_, fun h => ?_⟩, fun h => ?_⟩
  · convert ((hE ξ₁ t).const_mul η₁).add ((hE ξ₂ t).const_mul η₂) using 1
    ring
  · convert (((hE ξ₁ t).const_mul ((r - ξ₁) * η₁)).add
      ((hE ξ₂ t).const_mul ((r - ξ₂) * η₂))) using 1
    linear_combination η₁ * Real.exp (ξ₁ * t) * hr1 + η₂ * Real.exp (ξ₂ * t) * hr2
  · have hdec := saddle_exp_tendsto_zero (neg_lt_zero.mpr h2)
    have hprod := hdec.mul hlim
    rw [zero_mul] at hprod
    have hother : Tendsto (fun t => Real.exp (-ξ₂ * t) *
        (η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t))) atTop (𝓝 (η₁ * 0 + η₂)) := by
      have hlim2 : Tendsto (fun t => η₁ * Real.exp ((ξ₁ - ξ₂) * t) + η₂) atTop
          (𝓝 (η₁ * 0 + η₂)) :=
        ((saddle_exp_tendsto_zero (sub_neg.mpr (h1.trans h2))).const_mul η₁).add_const η₂
      refine hlim2.congr fun t => ?_
      have e1 : Real.exp ((ξ₁ - ξ₂) * t) = Real.exp (-ξ₂ * t) * Real.exp (ξ₁ * t) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-ξ₂ * t) * Real.exp (ξ₂ * t) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [e1]
      linear_combination (-η₂) * e2
    have := tendsto_nhds_unique hother hprod
    linarith
  · subst h
    simpa using (saddle_exp_tendsto_zero h1).const_mul η₁
  · rw [h]
    simp


/-- Acemoglu, Exercise 8.11 (5), MS p. 340, for the nonlinear model: along the equilibrium path
from any `k(0) ≠ k*` (Proposition 8.4; disinvestment allowed), `log|k(t) − k*|/t` and
`log|c(t) − c*|/t` tend to the stable eigenvalue `ξ₁ = ((ρ − n) − √((ρ − n)² − 4D))/2` of the
linearisation, `D = c* f''(k*)/ε_u(c*)`: the speed of adjustment is `|ξ₁|`. -/
theorem exercise_8_11_speed {f u : ℝ → ℝ} {ρ n δ k0 : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0)
    (hf2 : deriv (deriv f) (cassSteady P) < 0) (hne : k0 ≠ cassSteady P) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (c T) * k T) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.log |k t - cassSteady P| / t) atTop
        (𝓝 (((ρ - n) - Real.sqrt ((ρ - n) ^ 2 - 4 * (cassSteadyConsumption P *
          deriv (deriv f) (cassSteady P) / saddle_elasticity u (cassSteadyConsumption P)))) / 2)) ∧
      Tendsto (fun t => Real.log |c t - cassSteadyConsumption P| / t) atTop
        (𝓝 (((ρ - n) - Real.sqrt ((ρ - n) ^ 2 - 4 * (cassSteadyConsumption P *
          deriv (deriv f) (cassSteady P) / saddle_elasticity u (cassSteadyConsumption P)))) / 2))
    := by
  obtain ⟨k, c, μ, h0, hsol, hk, htvc, -, -, -, -, -, -, hrate⟩ := saddle_exists P hu hk0
  obtain ⟨-, h2, h3⟩ := hrate hf2 hne
  rw [saddle_stable_root_eq_speed P]
  exact ⟨k, c, μ, h0, hsol, hk, htvc, h2, h3⟩

end Acemoglu.NeoclassicalGrowth
