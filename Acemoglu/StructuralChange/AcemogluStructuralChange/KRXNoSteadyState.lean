/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXTransversality

/-!
# Kongsamut–Rebelo–Xie: transversality without a steady state

`KRXTransversality` proves the household's transversality condition along every equilibrium when a
steady state `B^M f'(k*) = ρ + εg` exists. Without Inada conditions `k*` may fail to exist
(`B^M f'` stays above, or below, `ρ + εg`): capital can grow forever, as in an AK economy, or
shrink to `0`. Under (20.21) the transversality condition still holds in every equilibrium provided
`ρ + εg ≠ n + g` (`krx_maxPrinciple_holds_of_discount_ne`). The excluded case is not an artefact:
see `KRXBorderline`.

* `krx_traj_tvc_of_signed`, `krx_traj_tvc_of_price_decay`, `krx_traj_tvc_of_growth`,
  `krx_traj_tvc_of_decline`: four sufficient conditions for `e·k → 0` given lim inf `0`.
* `krx_traj_tvc_above`, `krx_traj_tvc_below`: the cases `φ > r` and `φ < r` everywhere.
* `krx_maxPrinciple_holds_of_discount_ne`: the result for equilibria.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section KRXNoSteadyState

/-- Antitone from a differential inequality on `[T, ∞)`. -/
theorem krx_nss_antitone {q v : ℝ → ℝ} {T : ℝ} (hd : ∀ t, T ≤ t → HasDerivAt q (v t) t)
    (hv : ∀ t, T ≤ t → v t ≤ 0) : AntitoneOn q (Ici T) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici T)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ici] at ht
    exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [(hd t (le_of_lt ht)).deriv]
    exact hv t (le_of_lt ht)

/-- Monotone from a differential inequality on `[T, ∞)`. -/
theorem krx_nss_monotone {q v : ℝ → ℝ} {T : ℝ} (hd : ∀ t, T ≤ t → HasDerivAt q (v t) t)
    (hv : ∀ t, T ≤ t → 0 ≤ v t) : MonotoneOn q (Ici T) := by
  have h := krx_nss_antitone (fun t ht => (hd t ht).neg) fun t ht => neg_nonpos.mpr (hv t ht)
  intro s hs t ht hst
  exact neg_le_neg_iff.mp (h hs ht hst)

/-- An antitone path on `[1, ∞)` bounded below converges to a lower bound. -/
theorem krx_nss_limit {q : ℝ → ℝ} {b : ℝ} (h : AntitoneOn q (Ici 1)) (hb : ∀ t, 1 ≤ t → b ≤ q t) :
    ∃ R, Tendsto q atTop (𝓝 R) ∧ b ≤ R ∧ ∀ t, 1 ≤ t → R ≤ q t := by
  set G : ℝ → ℝ := fun t => q (max t 1) with hG
  have hGa : Antitone G := fun s t hst =>
    h (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max_right 1 hst)
  have hGb : BddBelow (range G) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_right _ _)⟩
  refine ⟨⨅ t, G t, ?_, le_ciInf fun t => hb _ (le_max_right _ _), fun t ht => ?_⟩
  · refine (tendsto_atTop_ciInf hGa hGb).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [hG, max_eq_left ht]
  · have := ciInf_le hGb t
    simpa only [hG, max_eq_left ht] using this

/-- If the discounted saving `F(k) − kφ(k) − z` is eventually monotone, lim inf `0` gives the
transversality condition (`a = 0`). -/
theorem krx_traj_tvc_of_signed {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) {T : ℝ} (hT : 0 < T)
    (hy : MonotoneOn (fun t => F (k t) - k t * φ (k t) - z t) (Ici T) ∨
      AntitoneOn (fun t => F (k t) - k t * φ (k t) - z t) (Ici T)) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hsign : (∃ S, T ≤ S ∧ ∀ t, S ≤ t → 0 ≤ F (k t) - k t * φ (k t) - z t) ∨
      ∃ S, T ≤ S ∧ ∀ t, S ≤ t → F (k t) - k t * φ (k t) - z t ≤ 0 := by
    rcases hy with hy | hy
    · by_cases hs : ∃ S, T ≤ S ∧ 0 ≤ F (k S) - k S * φ (k S) - z S
      · obtain ⟨S, hS, hS0⟩ := hs
        exact Or.inl ⟨S, hS, fun t ht => hS0.trans (hy hS (hS.trans ht : T ≤ t) ht)⟩
      · push Not at hs
        exact Or.inr ⟨T, le_rfl, fun t ht => (hs t ht).le⟩
    · by_cases hs : ∃ S, T ≤ S ∧ F (k S) - k S * φ (k S) - z S ≤ 0
      · obtain ⟨S, hS, hS0⟩ := hs
        exact Or.inr ⟨S, hS, fun t ht => (hy hS (hS.trans ht : T ≤ t) ht).trans hS0⟩
      · push Not at hs
        exact Or.inl ⟨T, le_rfl, fun t ht => (hs t ht).le⟩
  rcases hsign with ⟨S, hS, hs⟩ | ⟨S, hS, hs⟩
  · obtain ⟨η, hη, h3⟩ := krx_traj_liminf_of_mono h he hed (hT.trans_le hS) fun t ht => by
      have := hs t ht
      simpa using this
    obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
    linarith
  · have hS0 := hT.trans_le hS
    refine krx_traj_antitone_tendsto (T := S)
      (fun t ht => (mul_pos (he t (hS0.le.trans ht)) (h.k_pos t (hS0.le.trans ht))).le)
      (krx_nss_antitone (fun t ht => krx_traj_stock_hasDerivAt h hed (hS0.trans_le ht))
        fun t ht => ?_) hlim
    refine mul_nonpos_of_nonneg_of_nonpos (he t (hS0.le.trans ht)).le ?_
    have := hs t ht
    simpa using this

/-- If discounted consumption `e·z` decays at a rate bounded away from `0`, lim inf `0` gives the
transversality condition: `e·k ≤ e·z/c`. -/
theorem krx_traj_tvc_of_price_decay {F φ k z e : ℝ → ℝ} {m r ε c T : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hT : 0 < T) (hc : 0 < c)
    (hdec : ∀ t, T ≤ t → c ≤ φ (k t) - m - (φ (k t) - r) / ε) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hpd : ∀ t, T ≤ t → HasDerivAt (fun t => e t * z t)
      (e t * z t * (-(φ (k t) - m - (φ (k t) - r) / ε))) t := fun t ht =>
    ((hed t (hT.trans_le ht)).mul (h.zd t (hT.trans_le ht))).congr_deriv (by ring)
  have hppos : ∀ t, T ≤ t → 0 < e t * z t := fun t ht =>
    mul_pos (he t (hT.le.trans ht)) (h.z_pos t (hT.le.trans ht))
  have hbound : ∀ t, T ≤ t → e t * z t ≤ e T * z T * Real.exp (-c * (t - T)) := fun t ht =>
    krx_traj_growth_le (z := fun t => e t * z t) ht (fun u h1 _ => hppos u h1)
      (fun u h1 _ => hpd u h1) fun u h1 _ => neg_le_neg (hdec u h1)
  have hmono : MonotoneOn (fun t => e t * k t - e t * z t / c) (Ici T) := by
    refine krx_nss_monotone (fun t ht => (krx_traj_stock_hasDerivAt h hed
      (hT.trans_le ht)).sub ((hpd t ht).div_const c)) fun t ht => ?_
    have h1 := mul_pos (he t (hT.le.trans ht)) (h.wage_pos _ (h.k_pos t (hT.le.trans ht)))
    have h2 : e t * z t ≤ e t * z t * (φ (k t) - m - (φ (k t) - r) / ε) / c := by
      rw [le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hdec t ht) (hppos t ht).le
    have h3 : e t * z t * -(φ (k t) - m - (φ (k t) - r) / ε) / c =
        -(e t * z t * (φ (k t) - m - (φ (k t) - r) / ε) / c) := by ring
    rw [h3]
    have h4 : e t * (F (k t) - k t * φ (k t) - z t - 0 * Real.exp (-0 * t)) =
        e t * (F (k t) - k t * φ (k t)) - e t * z t := by ring
    rw [h4]
    linarith
  have hle : ∀ t, T ≤ t → e t * k t ≤ e t * z t / c := fun t ht => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, h1, h2⟩ := ((hlim _ (sub_pos.mpr hcon)).and_eventually
      (eventually_ge_atTop t)).exists
    have h3 := hmono ht (ht.trans h2 : T ≤ s) h2
    have h4 := div_pos (hppos s (ht.trans h2)) hc
    simp only at h3
    linarith
  have hz0 : Tendsto (fun t => e T * z T * Real.exp (-c * (t - T)) / c) atTop (𝓝 0) := by
    have h1 := (krx_exp_neg_tendsto hc).const_mul (e T * z T * Real.exp (c * T) / c)
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [show -c * (t - T) = c * T + -c * t by ring, Real.exp_add]; ring
  refine squeeze_zero' ?_ ?_ hz0
  · filter_upwards [eventually_ge_atTop 0] with t ht using (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact (hle t ht).trans (div_le_div_of_nonneg_right (hbound t ht) hc.le)

/-- If `k̇ ≥ ck` eventually, lim inf `0` gives the transversality condition: with `H = F(k)/k`,
`e·k·e^{H/c}` is nonincreasing. -/
theorem krx_traj_tvc_of_growth {F φ k z e : ℝ → ℝ} {m r ε c T : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hT : 0 < T) (hc : 0 < c)
    (hgr : ∀ t, T ≤ t → c * k t ≤ F (k t) - m * k t - z t) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hk : ∀ t, T ≤ t → 0 < k t := fun t ht => h.k_pos t (hT.le.trans ht)
  have hkd : ∀ t, T ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hT.le.trans ht)).congr_deriv (by ring)
  have hHd : ∀ t, T ≤ t → HasDerivAt (fun t => F (k t) / k t)
      (-((F (k t) - k t * φ (k t)) / k t ^ 2 * (F (k t) - m * k t - z t))) t := fun t ht => by
    have h1 := ((h.Fd (k t) (hk t ht)).comp t (hkd t ht)).div (hkd t ht) (hk t ht).ne'
    refine h1.congr_deriv ?_
    have := (hk t ht).ne'
    simp only [Function.comp]
    field_simp
    ring
  have hHanti : AntitoneOn (fun t => F (k t) / k t) (Ici T) := by
    refine krx_nss_antitone hHd fun t ht => neg_nonpos.mpr (mul_nonneg
      (div_nonneg (h.wage_pos _ (hk t ht)).le (sq_nonneg _)) ?_)
    exact (mul_pos hc (hk t ht)).le.trans (hgr t ht)
  have hHpos : ∀ t, T ≤ t → 0 ≤ F (k t) / k t := fun t ht => by
    have h1 := h.wage_pos _ (hk t ht)
    have h2 := mul_pos (hk t ht) (h.φ_pos _ (hk t ht))
    exact div_nonneg (by linarith) (hk t ht).le
  set Q : ℝ → ℝ := fun t => e t * k t * Real.exp (F (k t) / k t / c) with hQ
  have hQanti : AntitoneOn Q (Ici T) := by
    refine krx_nss_antitone (fun t ht => (krx_traj_stock_hasDerivAt h hed
      (hT.trans_le ht)).mul (((hHd t ht).div_const c).exp)) fun t ht => ?_
    have hkt := hk t ht
    have het := he t (hT.le.trans ht)
    have hzt := h.z_pos t (hT.le.trans ht)
    have hw := h.wage_pos _ hkt
    set y := F (k t) - k t * φ (k t) with hy
    set V := F (k t) - m * k t - z t with hV
    have h1 : y ≤ y / k t * V / c := by
      rw [le_div_iff₀ hc, div_mul_eq_mul_div, le_div_iff₀ hkt, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgr t ht) hw.le
    have e1 : e t * (y - z t - 0 * Real.exp (-0 * t)) * Real.exp (F (k t) / k t / c) +
        e t * k t * (Real.exp (F (k t) / k t / c) * (-(y / k t ^ 2 * V) / c)) =
        e t * Real.exp (F (k t) / k t / c) * (y - y / k t * V / c - z t) := by
      field_simp
      ring
    rw [e1]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos het (Real.exp_pos _)).le (by linarith)
  have hqQ : ∀ t, T ≤ t → e t * k t ≤ Q t := fun t ht => by
    have h1 : 1 ≤ Real.exp (F (k t) / k t / c) :=
      Real.one_le_exp (div_nonneg (hHpos t ht) hc.le)
    exact le_mul_of_one_le_right (mul_pos (he t (hT.le.trans ht)) (hk t ht)).le h1
  have hQlim : Tendsto Q atTop (𝓝 0) := by
    refine krx_traj_antitone_tendsto (T := T) (fun t ht => ?_) hQanti fun η hη => ?_
    · exact (mul_pos (mul_pos (he t (hT.le.trans ht)) (hk t ht)) (Real.exp_pos _)).le
    · have hM := Real.exp_pos (F (k T) / k T / c)
      refine ((hlim (η / Real.exp (F (k T) / k T / c)) (div_pos hη hM)).and_eventually
        (eventually_ge_atTop T)).mono fun t ht => ?_
      have h1 : Real.exp (F (k t) / k t / c) ≤ Real.exp (F (k T) / k T / c) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (hHanti (mem_Ici.mpr le_rfl) ht.2 ht.2) hc.le)
      have h2 := (lt_div_iff₀ hM).mp ht.1
      exact (mul_le_mul_of_nonneg_left h1
        (mul_pos (he t (hT.le.trans ht.2)) (hk t ht.2)).le).trans_lt h2
  refine squeeze_zero' ?_ ?_ hQlim
  · filter_upwards [eventually_ge_atTop 0] with t ht using (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht using hqQ t ht

/-- If `k̇ ≤ −ck` eventually, lim inf `0` gives the transversality condition. Here `F₀ ≤ z` is a
constant with `xφ(x) ≤ F(x) − F₀ ≤ Mx` along the path (`F₀ = F(0+)`). -/
theorem krx_traj_tvc_of_decline {F φ k z e : ℝ → ℝ} {m r ε c T F0 M : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hT : 0 < T) (hc : 0 < c)
    (hgr : ∀ t, T ≤ t → F (k t) - m * k t - z t ≤ -(c * k t))
    (hF1 : ∀ t, T ≤ t → k t * φ (k t) ≤ F (k t) - F0)
    (hF2 : ∀ t, T ≤ t → F (k t) - F0 ≤ M * k t) (hz : ∀ t, T ≤ t → F0 ≤ z t) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hk : ∀ t, T ≤ t → 0 < k t := fun t ht => h.k_pos t (hT.le.trans ht)
  have hkd : ∀ t, T ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hT.le.trans ht)).congr_deriv (by ring)
  have hHd : ∀ t, T ≤ t → HasDerivAt (fun t => (F (k t) - F0) / k t)
      (-((F (k t) - F0 - k t * φ (k t)) / k t ^ 2 * (F (k t) - m * k t - z t))) t :=
    fun t ht => by
      have h1 := (((h.Fd (k t) (hk t ht)).comp t (hkd t ht)).sub_const F0).div (hkd t ht)
        (hk t ht).ne'
      refine h1.congr_deriv ?_
      have := (hk t ht).ne'
      simp only [Function.comp]
      field_simp
      ring
  set Q : ℝ → ℝ := fun t => e t * k t * Real.exp (-((F (k t) - F0) / k t / c)) with hQ
  have hqQ : ∀ t, T ≤ t → e t * k t ≤ Q t * Real.exp (M / c) := fun t ht => by
    have h1 : (F (k t) - F0) / k t / c ≤ M / c :=
      div_le_div_of_nonneg_right ((div_le_iff₀ (hk t ht)).mpr (hF2 t ht)) hc.le
    have h2 : 1 ≤ Real.exp (-((F (k t) - F0) / k t / c)) * Real.exp (M / c) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    simp only [hQ]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (mul_pos (he t (hT.le.trans ht)) (hk t ht)).le h2
  have hQq : ∀ t, T ≤ t → Q t ≤ e t * k t := fun t ht => by
    have h0 : 0 ≤ F (k t) - F0 :=
      (mul_pos (hk t ht) (h.φ_pos _ (hk t ht))).le.trans (hF1 t ht)
    refine mul_le_of_le_one_right (mul_pos (he t (hT.le.trans ht)) (hk t ht)).le ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (div_nonneg h0 (hk t ht).le) hc.le)
  have hQanti : AntitoneOn Q (Ici T) := by
    refine krx_nss_antitone (fun t ht => (krx_traj_stock_hasDerivAt h hed
      (hT.trans_le ht)).mul (((hHd t ht).div_const c).neg.exp)) fun t ht => ?_
    have hkt := hk t ht
    have het := he t (hT.le.trans ht)
    have hzt := hz t ht
    have hw : 0 ≤ F (k t) - F0 - k t * φ (k t) := by linarith [hF1 t ht]
    set y := F (k t) - F0 - k t * φ (k t) with hy
    set V := F (k t) - m * k t - z t with hV
    have h1 : y / k t * V / c ≤ -y := by
      rw [div_le_iff₀ hc, div_mul_eq_mul_div, div_le_iff₀ hkt]
      have := mul_le_mul_of_nonneg_left (hgr t ht) hw
      linarith
    have e1 : e t * (F (k t) - k t * φ (k t) - z t - 0 * Real.exp (-0 * t)) *
          Real.exp (-((F (k t) - F0) / k t / c)) +
        e t * k t * (Real.exp (-((F (k t) - F0) / k t / c)) * -(-(y / k t ^ 2 * V) / c)) =
        e t * Real.exp (-((F (k t) - F0) / k t / c)) *
          (y + y / k t * V / c - (z t - F0)) := by
      rw [hy]
      field_simp
      ring
    refine (le_of_eq e1).trans ?_
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos het (Real.exp_pos _)).le (by linarith)
  have hQlim : Tendsto Q atTop (𝓝 0) := by
    refine krx_traj_antitone_tendsto (T := T) (fun t ht => ?_) hQanti fun η hη => ?_
    · exact (mul_pos (mul_pos (he t (hT.le.trans ht)) (hk t ht)) (Real.exp_pos _)).le
    · refine ((hlim η hη).and_eventually (eventually_ge_atTop T)).mono fun t ht => ?_
      exact (hQq t ht.2).trans_lt ht.1
  have h0 := hQlim.mul_const (Real.exp (M / c))
  rw [zero_mul] at h0
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_ge_atTop 0] with t ht using (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht using hqQ t ht

/-- The discounted investment `e·k̇` has derivative `−e·ż` (`a = 0`). -/
theorem krx_nss_investment_hasDerivAt {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => e t * (F (k t) - m * k t - z t))
      (-(e t * (z t * ((φ (k t) - r) / ε)))) t := by
  have hkd : HasDerivAt k (F (k t) - m * k t - z t) t :=
    (h.kd t ht.le).congr_deriv (by ring)
  have h1 := (h.Fd (k t) (h.k_pos t ht.le)).comp t hkd
  exact ((hed t ht).mul ((h1.sub (hkd.const_mul m)).sub (h.zd t ht))).congr_deriv
    (by simp only [Function.comp, Pi.sub_apply]; ring)

/-- **The case `φ > r` everywhere** (no steady state; capital may grow without bound). If `r ≠ m`
and the discounted stock has lim inf `0`, it tends to `0`. -/
theorem krx_traj_tvc_above {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hφ : ∀ x, 0 < x → r < φ x)
    (hrm : r ≠ m) : Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hε := h.ε_pos
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => one_pos.trans_le ht
  have hk : ∀ t, 1 ≤ t → 0 < k t := fun t ht => h.k_pos t (hpos t ht).le
  have hz : ∀ t, 1 ≤ t → 0 < z t := fun t ht => h.z_pos t (hpos t ht).le
  have hep : ∀ t, 1 ≤ t → 0 < e t := fun t ht => he t (hpos t ht).le
  have hkd : ∀ t, 1 ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hpos t ht).le).congr_deriv (by ring)
  have hzr : ∀ t, 1 ≤ t → 0 < z t * ((φ (k t) - r) / ε) := fun t ht =>
    mul_pos (hz t ht) (div_pos (sub_pos.mpr (hφ _ (hk t ht))) hε)
  have hWanti : AntitoneOn (fun t => e t * (F (k t) - m * k t - z t)) (Ici 1) :=
    krx_nss_antitone (fun t ht => krx_nss_investment_hasDerivAt h hed (hpos t ht))
      fun t ht => neg_nonpos.mpr (mul_pos (hep t ht) (hzr t ht)).le
  by_cases hsign : ∃ S, 1 ≤ S ∧ e S * (F (k S) - m * k S - z S) ≤ 0
  · obtain ⟨S, hS, hS0⟩ := hsign
    have hkanti : AntitoneOn k (Ici S) := krx_nss_antitone (fun t ht => hkd t (hS.trans ht))
      fun t ht => by
        have h1 := (hWanti hS (hS.trans ht) ht).trans hS0
        exact nonpos_of_mul_nonpos_right h1 (hep t (hS.trans ht))
    have hzmono : MonotoneOn z (Ici S) := krx_nss_monotone
      (fun t ht => h.zd t (hpos t (hS.trans ht))) fun t ht => (hzr t (hS.trans ht)).le
    refine krx_traj_tvc_of_signed h he hed hlim (hpos S hS) (Or.inr fun s hs t ht hst => ?_)
    have h1 := h.wage_mono.monotoneOn (hk t (hS.trans ht)) (hk s (hS.trans hs)) (hkanti hs ht hst)
    have h2 := hzmono hs ht hst
    simp only at h1 ⊢
    linarith
  push Not at hsign
  have hV : ∀ t, 1 ≤ t → 0 < F (k t) - m * k t - z t := fun t ht =>
    pos_of_mul_pos_right (hsign t ht) (hep t ht).le
  have hkmono : MonotoneOn k (Ici 1) := krx_nss_monotone hkd fun t ht => (hV t ht).le
  by_cases hbdd : ∃ K, ∀ t, 1 ≤ t → k t ≤ K
  · obtain ⟨K, hK⟩ := hbdd
    have hK0 : 0 < K := (hk 1 le_rfl).trans_le (hK 1 le_rfl)
    exact (krx_traj_not_stuck h hK0 (hφ K hK0) one_pos hK).elim
  push Not at hbdd
  have hktop : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨S, hS, hSb⟩ := hbdd b
    filter_upwards [eventually_ge_atTop S] with t ht
    exact hSb.le.trans (hkmono hS (hS.trans ht : 1 ≤ t) ht)
  have hφanti : AntitoneOn (fun t => φ (k t)) (Ici 1) := fun s hs t ht hst =>
    h.φ_anti.antitoneOn (hk s hs) (hk t ht) (hkmono hs ht hst)
  obtain ⟨R, hR, hrR, hRle⟩ := krx_nss_limit hφanti fun t ht => (hφ _ (hk t ht)).le
  by_cases hlow : ∃ S, 1 ≤ S ∧ φ (k S) ≤ m
  · exfalso
    obtain ⟨S, hS, hSm⟩ := hlow
    obtain ⟨t, h4, h5⟩ := ((hlim _ (mul_pos (hep S hS) (hk S hS))).and_eventually
      (eventually_ge_atTop S)).exists
    have h6 := krx_traj_growth_ge (z := e) (w := fun t => m - φ (k t)) (c := 0) h5
      (fun u h1 _ => hep u (hS.trans h1)) (fun u h1 _ => hed u (hpos u (hS.trans h1)))
      fun u h1 _ => by
        have := hφanti hS (hS.trans h1 : 1 ≤ u) h1
        simp only at this
        linarith
    rw [zero_mul, Real.exp_zero, mul_one] at h6
    have h7 := mul_le_mul h6 (hkmono hS (hS.trans h5 : 1 ≤ t) h5) (hk S hS).le
      (hep t (hS.trans h5)).le
    linarith
  push Not at hlow
  have hmR : m ≤ R := ge_of_tendsto hR (by
    filter_upwards [eventually_ge_atTop 1] with t ht using (hlow t ht).le)
  set L := R - m - (R - r) / ε with hL
  have hêlim : Tendsto (fun t => φ (k t) - m - (φ (k t) - r) / ε) atTop (𝓝 L) :=
    (hR.sub_const m).sub ((hR.sub_const r).div_const ε)
  by_cases hLpos : 0 < L
  · obtain ⟨T, hT⟩ := eventually_atTop.mp (hêlim.eventually_const_le (half_lt_self hLpos))
    exact krx_traj_tvc_of_price_decay h he hed hlim (T := max T 1)
      (one_pos.trans_le (le_max_right _ _)) (half_pos hLpos)
      fun t ht => hT t ((le_max_left _ _).trans ht)
  -- `z ≤ X k`
  set X := F (k 1) / k 1 + φ (k 1) + |m| with hX
  have hk1 := hk 1 le_rfl
  have hF1 : 0 < F (k 1) := by
    have := h.wage_pos _ hk1
    have := mul_pos hk1 (h.φ_pos _ hk1)
    linarith
  have hXpos : 0 < X := by
    have := div_pos hF1 hk1
    have := h.φ_pos _ hk1
    have := abs_nonneg m
    linarith
  have hzX : ∀ t, 1 ≤ t → z t ≤ X * k t := fun t ht => by
    have h1 := krx_traj_tangent h hk1 (hk t ht)
    have h2 := hV t ht
    have h3 : F (k 1) ≤ F (k 1) / k 1 * k t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk1]
      exact mul_le_mul_of_nonneg_left (hkmono (mem_Ici.mpr le_rfl) ht ht) hF1.le
    have h4 := mul_pos hk1 (h.φ_pos _ hk1)
    have h5 : -(m * k t) ≤ |m| * k t := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs m) (hk t ht).le
    simp only [hX]
    nlinarith
  have hnotle : ∀ S, 1 ≤ S → ¬ ∀ t, S ≤ t → φ (k t) - m - (φ (k t) - r) / ε ≤ 0 := by
    intro S hS hall
    obtain ⟨t, h4, h5⟩ := ((hlim (e S * z S / X) (div_pos (mul_pos (hep S hS) (hz S hS))
      hXpos)).and_eventually (eventually_ge_atTop S)).exists
    have h6 := krx_traj_growth_ge (z := fun t => e t * z t)
      (w := fun t => -(φ (k t) - m - (φ (k t) - r) / ε)) (c := 0) h5
      (fun u h1 _ => mul_pos (hep u (hS.trans h1)) (hz u (hS.trans h1)))
      (fun u h1 _ => ((hed u (hpos u (hS.trans h1))).mul
        (h.zd u (hpos u (hS.trans h1)))).congr_deriv (by ring))
      fun u h1 _ => by linarith [hall u h1]
    rw [zero_mul, Real.exp_zero, mul_one] at h6
    rw [lt_div_iff₀ hXpos] at h4
    have h7 := mul_le_mul_of_nonneg_left (hzX t (hS.trans h5)) (hep t (hS.trans h5)).le
    linarith
  have hform : ∀ t, φ (k t) - m - (φ (k t) - r) / ε = (1 - 1 / ε) * (φ (k t) - R) + L :=
    fun t => by simp only [hL]; ring
  have hcoef : 0 < 1 - 1 / ε := by
    by_contra hcon
    refine hnotle 1 le_rfl fun t ht => ?_
    rw [hform t]
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (sub_nonneg.mpr (hRle t ht))
    linarith
  have hL0 : L = 0 := by
    refine le_antisymm (not_lt.mp hLpos) ?_
    by_contra hneg
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hêlim.eventually_le_const (not_le.mp hneg))
    exact hnotle (max T 1) (le_max_right _ _) fun t ht => hT t ((le_max_left _ _).trans ht)
  have hmR' : m < R := by
    refine lt_of_le_of_ne hmR fun hcon => hrm ?_
    have h1 : (R - r) / ε = 0 := by rw [hL, ← hcon, sub_self, zero_sub, neg_eq_zero] at hL0
                                    rwa [← hcon]
    rcases div_eq_zero_iff.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 hε.ne'
  set s := (R - m) / 2 with hs
  have hspos : 0 < s := by linarith
  -- `F(k) ≤ (R + s/4) k` eventually
  have hFle : ∀ᶠ t in atTop, F (k t) ≤ (R + s / 4) * k t := by
    obtain ⟨N, hN1, hN⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hR.eventually_le_const (by linarith : R < R + s / 8))).exists
    filter_upwards [hktop.eventually_ge_atTop (F (k N) / (s / 8)), eventually_ge_atTop N]
      with t ht htN
    have h1 := krx_traj_tangent h (hk N hN1) (hk t (hN1.trans htN))
    rw [div_le_iff₀ (by positivity)] at ht
    have h2 := mul_pos (hk N hN1) (h.φ_pos _ (hk N hN1))
    have h3 := mul_le_mul_of_nonneg_right hN (hk t (hN1.trans htN)).le
    nlinarith
  have hêle : ∀ᶠ t in atTop, φ (k t) - m - (φ (k t) - r) / ε ≤ s / 4 :=
    hêlim.eventually_le_const (by rw [hL0]; positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hFle.and hêle)
  by_cases hsmall : ∃ S, ∀ t, S ≤ t → z t ≤ s * k t
  · obtain ⟨S, hS⟩ := hsmall
    refine krx_traj_tvc_of_growth h he hed hlim (T := max S 1)
      (one_pos.trans_le (le_max_right _ _)) hspos fun t ht => ?_
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have h1 := hS t ((le_max_left _ _).trans ht)
    have h2 := h.wage_pos _ (hk t ht1)
    have h3 := mul_le_mul_of_nonneg_left (hRle t ht1) (hk t ht1).le
    have h4 : s * k t = (R - m) * k t - s * k t := by simp only [hs]; ring
    nlinarith
  · exfalso
    push Not at hsmall
    obtain ⟨t1, ht1, hzt1⟩ := hsmall (max T 1)
    have ht1T : T ≤ t1 := (le_max_left _ _).trans ht1
    have ht11 : 1 ≤ t1 := (le_max_right _ _).trans ht1
    have hrate : ∀ t, t1 ≤ t → (φ (k t) - r) / ε ≥ R - m - s / 4 := fun t ht => by
      have h1 := (hT t (ht1T.trans ht)).2
      have h2 := hRle t (ht11.trans ht)
      linarith
    have hstay := krx_traj_trap (k := fun t => s * k t - z t) (b := 0) (s := t1)
      (fun t ht => (((hkd t (ht11.trans ht)).const_mul s).sub
        (h.zd t (hpos t (ht11.trans ht)))).continuousAt.continuousWithinAt)
      (by linarith) fun t ht _ hu => by
        have ht1' := ht11.trans ht
        refine ⟨_, ?_, ((hkd t ht1').const_mul s).sub (h.zd t (hpos t ht1'))⟩
        have hzt : z t = s * k t := by linarith
        rw [hzt]
        have h1 := (hT t (ht1T.trans ht)).1
        have h2 := mul_pos hspos (hk t ht1')
        have h3 := mul_le_mul_of_nonneg_left (hrate t ht).le h2.le
        have h4 := mul_le_mul_of_nonneg_left h1 hspos.le
        have h5 := mul_pos hspos h2
        have h6 : R - m = 2 * s := by simp only [hs]; ring
        have h7 : R = 2 * s + m := by linarith
        rw [h7] at h3 h4
        nlinarith
    set x1 := z t1 / k t1 with hx1
    have hx1pos : 0 < x1 := div_pos (hz t1 ht11) (hk t1 ht11)
    set τ := X / (s / 2 * x1) with hτ
    have hτpos : 0 < τ := by positivity
    have hgrow := krx_traj_growth_ge (z := fun t => z t / k t)
      (w := fun t => (φ (k t) - r) / ε - (F (k t) - m * k t - z t) / k t) (c := s / 2)
      (s := t1) (t := t1 + τ) (by linarith)
      (fun u h1 _ => div_pos (hz u (ht11.trans h1)) (hk u (ht11.trans h1)))
      (fun u h1 _ => ((h.zd u (hpos u (ht11.trans h1))).div (hkd u (ht11.trans h1))
        (hk u (ht11.trans h1)).ne').congr_deriv (by
          have := (hk u (ht11.trans h1)).ne'
          field_simp))
      fun u h1 _ => by
        have hku := hk u (ht11.trans h1)
        have h2 := (hT u (ht1T.trans h1)).1
        have h3 := hstay u h1
        have h4 : (F (k u) - m * k u - z u) / k u ≤ R + s / 4 - m - s := by
          rw [div_le_iff₀ hku]
          nlinarith
        have h5 := hrate u h1
        linarith
    have h1 := hzX (t1 + τ) (by linarith)
    rw [← div_le_iff₀ (hk (t1 + τ) (by linarith))] at h1
    have h2 : s / 2 * (t1 + τ - t1) + 1 ≤ Real.exp (s / 2 * (t1 + τ - t1)) :=
      Real.add_one_le_exp _
    have h3 := mul_le_mul_of_nonneg_left h2 hx1pos.le
    have h4 : x1 * (s / 2 * (t1 + τ - t1) + 1) = X + x1 := by
      rw [add_sub_cancel_left, hτ]; field_simp
    linarith

/-- **The case `φ < r` everywhere** (no steady state; capital may shrink to `0`). If `r ≠ m` and
the discounted stock has lim inf `0`, it tends to `0`. -/
theorem krx_traj_tvc_below {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hφ : ∀ x, 0 < x → φ x < r)
    (hrm : r ≠ m) : Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hε := h.ε_pos
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => one_pos.trans_le ht
  have hk : ∀ t, 1 ≤ t → 0 < k t := fun t ht => h.k_pos t (hpos t ht).le
  have hz : ∀ t, 1 ≤ t → 0 < z t := fun t ht => h.z_pos t (hpos t ht).le
  have hep : ∀ t, 1 ≤ t → 0 < e t := fun t ht => he t (hpos t ht).le
  have hkd : ∀ t, 1 ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hpos t ht).le).congr_deriv (by ring)
  have hzr : ∀ t, 1 ≤ t → z t * ((φ (k t) - r) / ε) < 0 := fun t ht =>
    mul_neg_of_pos_of_neg (hz t ht) (div_neg_of_neg_of_pos (sub_neg.mpr (hφ _ (hk t ht))) hε)
  have hzanti : AntitoneOn z (Ici 1) := krx_nss_antitone (fun t ht => h.zd t (hpos t ht))
    fun t ht => (hzr t ht).le
  have hWmono : MonotoneOn (fun t => e t * (F (k t) - m * k t - z t)) (Ici 1) :=
    krx_nss_monotone (fun t ht => krx_nss_investment_hasDerivAt h hed (hpos t ht))
      fun t ht => neg_nonneg.mpr (mul_neg_of_pos_of_neg (hep t ht) (hzr t ht)).le
  by_cases hsign : ∃ S, 1 ≤ S ∧ 0 ≤ e S * (F (k S) - m * k S - z S)
  · obtain ⟨S, hS, hS0⟩ := hsign
    have hkmono : MonotoneOn k (Ici S) := krx_nss_monotone (fun t ht => hkd t (hS.trans ht))
      fun t ht => by
        have h1 := hS0.trans (hWmono hS (hS.trans ht) ht)
        exact nonneg_of_mul_nonneg_right h1 (hep t (hS.trans ht))
    refine krx_traj_tvc_of_signed h he hed hlim (hpos S hS) (Or.inl fun s hs t ht hst => ?_)
    have h1 := h.wage_mono.monotoneOn (hk s (hS.trans hs)) (hk t (hS.trans ht)) (hkmono hs ht hst)
    have h2 := hzanti (hS.trans hs) (hS.trans ht) hst
    simp only at h1 ⊢
    linarith
  push Not at hsign
  have hV : ∀ t, 1 ≤ t → F (k t) - m * k t - z t < 0 := fun t ht =>
    neg_of_mul_neg_right (hsign t ht) (hep t ht).le
  have hkanti : AntitoneOn k (Ici 1) := krx_nss_antitone hkd fun t ht => (hV t ht).le
  by_cases hhigh : ∃ S, 1 ≤ S ∧ m < φ (k S)
  · obtain ⟨S, hS, hSm⟩ := hhigh
    refine krx_traj_tvc_of_below h he hed (hk S hS) hSm ?_
    filter_upwards [eventually_ge_atTop S] with t ht using hkanti hS (hS.trans ht : 1 ≤ t) ht
  push Not at hhigh
  obtain ⟨κ, hκ, hκ0, hκle⟩ := krx_nss_limit hkanti fun t ht => (hk t ht).le
  rcases hκ0.lt_or_eq with hκpos | hκz
  · exfalso
    obtain ⟨t, h4, h5⟩ := ((hlim _ (mul_pos (hep 1 le_rfl) hκpos)).and_eventually
      (eventually_ge_atTop 1)).exists
    have h6 := krx_traj_growth_ge (z := e) (w := fun t => m - φ (k t)) (c := 0) h5
      (fun u h1 _ => hep u h1) (fun u h1 _ => hed u (hpos u h1))
      fun u h1 _ => by linarith [hhigh u h1]
    rw [zero_mul, Real.exp_zero, mul_one] at h6
    have h7 := mul_le_mul h6 (hκle t h5) hκpos.le (hep t h5).le
    linarith
  rw [← hκz] at hκ
  have hφmono : AntitoneOn (fun t => -φ (k t)) (Ici 1) := fun s hs t ht hst =>
    neg_le_neg (h.φ_anti.antitoneOn (hk t ht) (hk s hs) (hkanti hs ht hst))
  obtain ⟨R', hR', -, hRle'⟩ := krx_nss_limit hφmono (b := -m) fun t ht => neg_le_neg (hhigh t ht)
  have hR : Tendsto (fun t => φ (k t)) atTop (𝓝 (-R')) := by simpa using hR'.neg
  set R := -R' with hRdef
  have hRle : ∀ t, 1 ≤ t → φ (k t) ≤ R := fun t ht => by linarith [hRle' t ht]
  have hRm : R ≤ m := le_of_tendsto hR (by
    filter_upwards [eventually_ge_atTop 1] with t ht using hhigh t ht)
  have hRr : R ≤ r := le_of_tendsto hR (by
    filter_upwards [eventually_ge_atTop 1] with t ht using (hφ _ (hk t ht)).le)
  rcases hRm.lt_or_eq with hRm' | hRm'
  · -- `k` declines at a rate of at least `m − R`
    have hFanti : AntitoneOn (fun t => F (k t)) (Ici 1) := fun s hs t ht hst =>
      (krx_traj_F_mono h).monotoneOn (hk t ht) (hk s hs) (hkanti hs ht hst)
    obtain ⟨F0, hF0, -, -⟩ := krx_nss_limit hFanti (b := 0) fun t ht => by
      have := h.wage_pos _ (hk t ht)
      have := mul_pos (hk t ht) (h.φ_pos _ (hk t ht))
      linarith
    have hzF : ∀ t, 1 ≤ t → F0 ≤ z t := fun t ht => by
      have h1 : Tendsto (fun s => F (k s) - m * k s) atTop (𝓝 F0) := by
        simpa using hF0.sub (hκ.const_mul m)
      refine le_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop t] with s hs
      have h2 := hV s (ht.trans hs)
      have h3 := hzanti ht (ht.trans hs : 1 ≤ s) hs
      linarith
    have hFu : ∀ t, 1 ≤ t → F (k t) - F0 ≤ R * k t := fun t ht => by
      have h1 : Tendsto (fun s => F (k s) + R * (k t - k s)) atTop (𝓝 (F0 + R * (k t - 0))) :=
        hF0.add ((tendsto_const_nhds.sub hκ).const_mul R)
      have h2 : F (k t) ≤ F0 + R * (k t - 0) := by
        refine ge_of_tendsto h1 ?_
        filter_upwards [eventually_ge_atTop t] with s hs
        have h3 := krx_traj_tangent h (hk s (ht.trans hs)) (hk t ht)
        have h4 := mul_le_mul_of_nonneg_right (hRle s (ht.trans hs))
          (sub_nonneg.mpr (hkanti ht (ht.trans hs : 1 ≤ s) hs))
        linarith
      linarith
    have hFl : ∀ t, 1 ≤ t → k t * φ (k t) ≤ F (k t) - F0 := fun t ht => by
      have h1 : Tendsto (fun s => F (k t) + φ (k t) * (k s - k t)) atTop
          (𝓝 (F (k t) + φ (k t) * (0 - k t))) :=
        tendsto_const_nhds.add ((hκ.sub_const (k t)).const_mul _)
      have h2 := le_of_tendsto_of_tendsto hF0 h1 (by
        filter_upwards [eventually_ge_atTop 1] with s hs
        exact krx_traj_tangent h (hk t ht) (hk s hs))
      linarith
    refine krx_traj_tvc_of_decline h he hed hlim one_pos (sub_pos.mpr hRm') (fun t ht => ?_)
      hFl hFu hzF
    have h1 := hFu t ht
    have h2 := hzF t ht
    linarith
  · -- `R = m < r`: discounted consumption decays
    have hmr : m < r := lt_of_le_of_ne (hRm' ▸ hRr) (Ne.symm hrm)
    have hêlim : Tendsto (fun t => φ (k t) - m - (φ (k t) - r) / ε) atTop
        (𝓝 (R - m - (R - r) / ε)) := (hR.sub_const m).sub ((hR.sub_const r).div_const ε)
    have hLpos : 0 < R - m - (R - r) / ε := by
      rw [hRm', sub_self, zero_sub, ← neg_div, neg_sub]
      exact div_pos (sub_pos.mpr hmr) hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hêlim.eventually_const_le (half_lt_self hLpos))
    exact krx_traj_tvc_of_price_decay h he hed hlim (T := max T 1)
      (one_pos.trans_le (le_max_right _ _)) (half_pos hLpos)
      fun t ht => hT t ((le_max_left _ _).trans ht)

/-- **Transversality without a steady state** (Acemoglu §20.1, MS pp. 818–819). Standing
assumptions on `f`, condition (20.21), any `g`, no Inada condition and no steady state assumed. If
`ρ + εg ≠ n + g` (the book's discounting assumption is `>`), every equilibrium satisfies
the household's maximum-principle conditions, transversality included. -/
theorem krx_maxPrinciple_holds_of_discount_ne {E : krx_Economy} {P : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hΔ : krx_Δ E = 0) (hd : E.ρ + krx_ε E * E.g ≠ E.n + E.g)
    (h : krx_Equilibrium E P) : krx_MaxPrinciple E P := by
  by_cases hks : ∃ ks, 0 < ks ∧ E.BM * deriv E.f ks = E.ρ + krx_ε E * E.g
  · obtain ⟨ks, hk, hk'⟩ := hks
    exact krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 (Or.inr hΔ) hk hk' h
  push Not at hks
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h (a := 0) (g' := 0) le_rfl
    fun t => by rw [hΔ]; simp
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  refine ⟨μ, hμ, hμd, Tendsto.congr hek ?_⟩
  have hconn : ∀ x y, 0 < x → 0 < y → E.BM * deriv E.f x < E.ρ + krx_ε E * E.g →
      E.ρ + krx_ε E * E.g < E.BM * deriv E.f y → False := fun x y hx hy h1 h2 => by
    obtain ⟨c, hc, hcv⟩ := (isPreconnected_Ioi (a := (0 : ℝ))).intermediate_value hx hy
      (continuousOn_const.mul (krx_deriv_continuousOn hconc hdiff)) ⟨h1.le, h2.le⟩
    exact hks c hc hcv
  rcases lt_or_gt_of_ne (hks 1 one_pos) with h1 | h1
  · exact krx_traj_tvc_below htr he hed hlim (fun x hx => by
      rcases lt_or_gt_of_ne (hks x hx) with h2 | h2
      · exact h2
      · exact (hconn 1 x one_pos hx h1 h2).elim) hd
  · exact krx_traj_tvc_above htr he hed hlim (fun x hx => by
      rcases lt_or_gt_of_ne (hks x hx) with h2 | h2
      · exact (hconn x 1 hx one_pos h2 h1).elim
      · exact h2) hd

/-- Uniqueness of equilibrium under (20.21) and `ρ + εg ≠ n + g`, no steady state assumed. -/
theorem krx_equilibrium_unique_of_discount_ne {E : krx_Economy} {P Q : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hΔ : krx_Δ E = 0) (hd : E.ρ + krx_ε E * E.g ≠ E.n + E.g)
    (h : krx_Equilibrium E P) (h' : krx_Equilibrium E Q) : krx_SamePath P Q :=
  krx_equilibrium_unique_of_maxPrinciple hE hconc hdiff hfpos hf0 (Or.inr hΔ) h h'
    (krx_maxPrinciple_holds_of_discount_ne hE hconc hdiff hfpos hf0 hΔ hd h)
    (krx_maxPrinciple_holds_of_discount_ne hE hconc hdiff hfpos hf0 hΔ hd h')

end KRXNoSteadyState

end Acemoglu.StructuralChange
