/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import Solow1956.Growth.GeneralSolowApplications
import Solow1956.Growth.GeneralSolowExamples
import AcemogluDifferentialEquations.LinearODE

/-! # Surplus labour and the dual economy (Acemoglu, §21.3.1, MS pp. 866–870; Exercise 21.4)

Lewis-type migration: urban capital accumulates out of urban output (21.24), rural workers migrate
at most at rate `μ` while the urban wage exceeds the rural wage `B^A` (21.26), and the urban
capital–labour ratio follows (21.27). The production function is the Solow technology
`Solow1956.Neoclassical.Technology f` (Assumptions 1–2 in intensive form, `F(K,L) = L f(K/L)`).

* Urban wage `w(k) = f(k) − k f'(k)`: positive, below `f`, strictly increasing:
  `surplusLabour_wage_pos`, `surplusLabour_wage_strictMono`.
* (21.28) the wage-equalising `k̄` exists uniquely under (21.25): `equation_21_28`.
* (21.29) the steady state `k̂` (`s f(k̂)/k̂ = δ`), reusing `existsUnique_steadyState`:
  `equation_21_29`.
* (21.27) from (21.24) and a migration rate `m(t)`: `equation_21_27`; the migration inclusion
  (21.26) as a set-valued rule `surplusLabourMigration`, its rates `equation_21_26_rate`; the
  printed interval `[0, −μL^R]` is empty: `equation_21_26_printed_empty`.
* Rural population in the migration regime: `section_21_3_1_rural_decay` (reusing
  `equation_B_6_unique`), ratio `ν = L^R/L^U` decreasing to `0`: `section_21_3_1_nu_decay`;
  its derivative `section_21_3_1_nu_hasDerivAt`.
* Convergence of the asymptotically autonomous equation `k̇ = s f(k) − (δ + ε(t))k` with
  `ε(t) → 0` to `k̂`: `section_21_3_1_tendsto_khat` (lower/upper halves
  `surplusLabour_eventually_gt`, `surplusLabour_eventually_lt`); non-vacuity
  `section_21_3_1_tendsto_khat_instance`.
* First transitional case (migration at rate `μ` throughout): convergence to `k̂` and the
  non-monotone path ("falls, then rises"): `section_21_3_1_case_one`; an explicit Cobb–Douglas
  solution with the book's migration regime (Bernoulli substitution, integrating factor):
  `section_21_3_1_case_one_instance`, `section_21_3_1_case_one_instance_applies`.
* Second case (a plateau at `k̄`): migration at a rate `m(t) ≤ μ` with `m ν = s f(k̄)/k̄ − δ > 0`;
  the plateau ends in finite time: `section_21_3_1_plateau_rate_pos`, `section_21_3_1_case_two`.
* Exercise 21.4 (partial): convergence to `k̂` for every migration path with rates in `[0, μ]`
  and `ν → 0` (`exercise_21_4`); a city that starts below `k̄` eventually pays more than the
  village, so migration starts (`exercise_21_4_migration_starts`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology Solow1956.Neoclassical

section SurplusLabour

variable {f : ℝ → ℝ}

/-- Acemoglu, §21.3.1, MS p. 868: the urban (manufacturing) wage `w^U = f(k) − k f'(k)`. -/
noncomputable def surplusLabourWage (f : ℝ → ℝ) (k : ℝ) : ℝ := f k - k * deriv f k

theorem surplusLabour_wage_pos (h : Technology f) {k : ℝ} (hk : 0 < k) :
    0 < surplusLabourWage f k ∧ surplusLabourWage f k < f k := by
  unfold surplusLabourWage
  have h1 := h.output_gap hk
  have h2 := h.marginal_positive k hk
  constructor <;> nlinarith

/-- Acemoglu, §21.3.1, MS p. 868: the urban wage is strictly increasing in `k` (concavity). -/
theorem surplusLabour_wage_strictMono (h : Technology f) :
    StrictMonoOn (surplusLabourWage f) (Ioi 0) := by
  intro k1 hk1 k2 hk2 hlt
  have hs := h.concave.deriv_lt_slope (mem_Ici.mpr (le_of_lt hk1)) (mem_Ici.mpr (le_of_lt hk2))
    hlt (h.differentiable k2 hk2)
  rw [slope_def_field, lt_div_iff₀ (by linarith)] at hs
  have hm := h.marginal_strictAnti hk1 hk2 hlt
  unfold surplusLabourWage
  have hk1' : 0 < k1 := hk1
  nlinarith

theorem surplusLabour_wage_continuousOn (h : Technology f) :
    ContinuousOn (surplusLabourWage f) (Ioi 0) := by
  have hf : ContinuousOn f (Ioi 0) := h.continuous.mono Ioi_subset_Ici_self
  exact hf.sub (continuousOn_id.mul h.derivative_continuous)

/-- Acemoglu, (21.28) with (21.25), MS pp. 868–869: if the urban wage at some `k₁ > 0` exceeds
the rural wage `B^A > 0` (e.g. `k₁ = K(0)`, (21.25)), there is a unique `k̄ > 0` with
`f(k̄) − k̄ f'(k̄) = B^A`, and `k̄ < k₁`. -/
theorem equation_21_28 (h : Technology f) {BA k1 : ℝ} (hBA : 0 < BA) (hk1 : 0 < k1)
    (h25 : BA < surplusLabourWage f k1) :
    ∃ kbar, (0 < kbar ∧ surplusLabourWage f kbar = BA ∧ kbar < k1) ∧
      ∀ k, 0 < k → surplusLabourWage f k = BA → k = kbar := by
  -- a small capital–labour ratio pays less than `B^A`
  have hcont : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have := (h.continuous 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rwa [h.zero] at this
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ), f k < BA ∧ k ∈ Ioo 0 k1 :=
    (hcont.eventually_lt_const hBA).and (Ioo_mem_nhdsGT hk1)
  obtain ⟨e, hfe, he⟩ := hev.exists
  have hwe : surplusLabourWage f e < BA := (surplusLabour_wage_pos h he.1).2.trans hfe
  have hc : ContinuousOn (surplusLabourWage f) (Icc e k1) :=
    (surplusLabour_wage_continuousOn h).mono fun x hx => he.1.trans_le hx.1
  obtain ⟨kbar, hkm, hkv⟩ := intermediate_value_Icc he.2.le hc ⟨hwe.le, h25.le⟩
  have hkpos : 0 < kbar := he.1.trans_le hkm.1
  have hklt : kbar < k1 := lt_of_le_of_ne hkm.2 fun heq => by rw [heq] at hkv; linarith
  refine ⟨kbar, ⟨hkpos, hkv, hklt⟩, fun k hk hkw => ?_⟩
  exact (surplusLabour_wage_strictMono h).injOn hk hkpos (hkw.trans hkv.symm)

/-- Acemoglu, (21.29), MS p. 869: the steady state `k̂` with `s f(k̂)/k̂ = δ` exists uniquely; it
is the Solow steady state `steadyCapital h s δ`. -/
theorem equation_21_29 (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    0 < steadyCapital h s δ ∧ s * f (steadyCapital h s δ) / steadyCapital h s δ = δ ∧
      ∀ k, 0 < k → s * f k / k = δ → k = steadyCapital h s δ := by
  obtain ⟨hp, he⟩ := steadyCapital_spec h hs hδ
  refine ⟨hp, ?_, fun k hk hke => ?_⟩
  · unfold rate at he
    rw [div_eq_iff hp.ne']; linarith
  · refine (steadyCapital_eq h hs hδ hk ?_).symm
    unfold rate
    rw [div_eq_iff hk.ne'] at hke; linarith

/-- Acemoglu, (21.27), MS p. 868: with (21.24) `K̇ = s F(K, L^U) − δK`, `F(K,L) = L f(K/L)`,
`L^U = 1 − L^R` and rural population falling at rate `m` (`L̇^R = −m L^R`), the urban
capital–labour ratio `k = K/L^U` obeys `k̇ = s f(k) − (δ + m ν)k` with `ν = L^R/L^U`. In the
migration regime of (21.26) `m = μ`. -/
theorem equation_21_27 {s δ m t : ℝ} {K LR : ℝ → ℝ} (hLU : LR t < 1)
    (hK : HasDerivAt K (s * ((1 - LR t) * f (K t / (1 - LR t))) - δ * K t) t)
    (hLR : HasDerivAt LR (-m * LR t) t) :
    HasDerivAt (fun u => K u / (1 - LR u))
      (s * f (K t / (1 - LR t)) - (δ + m * (LR t / (1 - LR t))) * (K t / (1 - LR t))) t := by
  have hne : (1 - LR t) ≠ 0 := by linarith
  have := hK.div ((hasDerivAt_const t (1 : ℝ)).sub hLR) hne
  convert this using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Acemoglu, (21.26), MS p. 868: the migration rule as a set-valued map: `L̇^R = −μL^R` when
`w^U > w^R`, `L̇^R ∈ [−μL^R, 0]` when `w^U = w^R`, `L̇^R = 0` when `w^U < w^R`. -/
def surplusLabourMigration (μ wU wR LR : ℝ) : Set ℝ :=
  if wR < wU then {-μ * LR} else if wU = wR then Icc (-μ * LR) 0 else {0}

/-- Acemoglu, (21.26), MS p. 868 (misprint): the printed interval `[0, −μL^R]` is empty when
`μ, L^R > 0`, so read literally (21.26) has no solution at wage equality; the intended set is
`[−μL^R, 0]` (`surplusLabourMigration`). -/
theorem equation_21_26_printed_empty {μ LR : ℝ} (hμ : 0 < μ) (hLR : 0 < LR) :
    Icc 0 (-μ * LR) = ∅ :=
  Icc_eq_empty (by nlinarith)

/-- Acemoglu, (21.26), MS p. 868: every admissible `L̇^R` is `−m L^R` with a migration rate
`m ∈ [0, μ]`, equal to `μ` when `w^U > w^R` and to `0` when `w^U < w^R`. -/
theorem equation_21_26_rate {μ wU wR LR dLR : ℝ} (hμ : 0 ≤ μ) (hLR : 0 < LR)
    (hd : dLR ∈ surplusLabourMigration μ wU wR LR) :
    ∃ m ∈ Icc 0 μ, dLR = -m * LR ∧ (wR < wU → m = μ) ∧ (wU < wR → m = 0) := by
  unfold surplusLabourMigration at hd
  split_ifs at hd with h1 h2
  · exact ⟨μ, ⟨hμ, le_rfl⟩, hd, fun _ => rfl, fun h => absurd h (not_lt.mpr h1.le)⟩
  · have hm0 : 0 ≤ -dLR / LR := div_nonneg (by linarith [hd.2]) hLR.le
    have hm1 : -dLR / LR ≤ μ := by rw [div_le_iff₀ hLR]; linarith [hd.1]
    refine ⟨-dLR / LR, ⟨hm0, hm1⟩, by field_simp, fun h => ?_, fun h => ?_⟩
    · rw [h2] at h; exact absurd h (lt_irrefl _)
    · rw [h2] at h; exact absurd h (lt_irrefl _)
  · refine ⟨0, ⟨le_rfl, hμ⟩, by simpa using hd, fun h => absurd h h1, fun _ => rfl⟩

/-- Acemoglu, §21.3.1, MS p. 869: in the migration regime the rural population decays
exponentially, `L^R(t) = L^R(0) e^{−μt}` (reusing `equation_B_6_unique`). -/
theorem section_21_3_1_rural_decay {μ : ℝ} {LR : ℝ → ℝ} (hd : ∀ t, HasDerivAt LR (-μ * LR t) t)
    (t : ℝ) : LR t = LR 0 * Real.exp (-μ * t) :=
  Acemoglu.DifferentialEquations.equation_B_6_unique (-μ) LR hd t

/-- Acemoglu, §21.3.1, MS p. 869: with `L^R(t) = L^R(0)e^{−μt}`, `0 < L^R(0) < 1`, `μ > 0`, the
rural–urban ratio `ν(t) = L^R/(1 − L^R)` is strictly decreasing and tends to `0`. -/
theorem section_21_3_1_nu_decay {μ c : ℝ} (hμ : 0 < μ) (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMonoOn (fun t => -(c * Real.exp (-μ * t) / (1 - c * Real.exp (-μ * t)))) (Ici 0) ∧
      Tendsto (fun t => c * Real.exp (-μ * t) / (1 - c * Real.exp (-μ * t))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t => c * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => -μ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul c
  refine ⟨fun t1 ht1 t2 ht2 hlt => ?_, ?_⟩
  · have hx1 : c * Real.exp (-μ * t1) < 1 := by
      have : Real.exp (-μ * t1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht1])
      nlinarith [Real.exp_pos (-μ * t1)]
    have hx2 : c * Real.exp (-μ * t2) < c * Real.exp (-μ * t1) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc0
    have hp2 : 0 < c * Real.exp (-μ * t2) := mul_pos hc0 (Real.exp_pos _)
    simp only [neg_lt_neg_iff]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have h2 := hexp.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [zero_div] at h2
    exact h2

/-- Acemoglu, §21.3.1, MS p. 869: if `L̇^R = −m L^R` then `ν = L^R/(1 − L^R)` satisfies
`ν̇ = −m ν (1 + ν)`. -/
theorem section_21_3_1_nu_hasDerivAt {m t : ℝ} {LR : ℝ → ℝ} (hLU : LR t < 1)
    (hLR : HasDerivAt LR (-m * LR t) t) :
    HasDerivAt (fun u => LR u / (1 - LR u))
      (-m * (LR t / (1 - LR t)) * (1 + LR t / (1 - LR t))) t := by
  have hne : (1 - LR t) ≠ 0 := by linarith
  have := hLR.div ((hasDerivAt_const t (1 : ℝ)).sub hLR) hne
  convert this using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Lower half of the convergence in §21.3.1: eventually `k(t) > a` for every `a < k̂`. -/
theorem surplusLabour_eventually_gt (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ε : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t)
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (ha : a < steadyCapital h s δ) :
    ∀ᶠ t in atTop, a < k t := by
  obtain ⟨hks, hrate⟩ := steadyCapital_spec h hs hδ
  set ks := steadyCapital h s δ
  have hksav : s * (f ks / ks) = δ := by
    unfold rate at hrate; field_simp; linarith
  set a2 := (max a (ks / 2) + ks) / 2 with ha2
  have ha2a : a < a2 := by have := le_max_left a (ks / 2); linarith
  have ha2p : 0 < a2 := by have := le_max_right a (ks / 2); linarith
  have ha2k : a2 < ks := by
    have : max a (ks / 2) < ks := max_lt ha (by linarith)
    linarith
  set c := s * (f a2 / a2) - δ with hc_def
  have hc : 0 < c := by
    have := h.average_strictAnti ha2p hks ha2k
    have := mul_lt_mul_of_pos_left this hs
    simp only at this
    linarith
  have hbound : ∀ x, 0 < x → x ≤ a2 → c ≤ s * (f x / x) - δ := by
    intro x hx hxa
    have := h.average_strictAnti.antitoneOn hx ha2p hxa
    have := mul_le_mul_of_nonneg_left this hs.le
    linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((hε.eventually_lt_const (half_pos hc)).and (eventually_ge_atTop 0))
  -- below `a₂` the ratio grows at rate at least `c/2`
  have hgrow : ∀ t, T0 ≤ t → k t ≤ a2 →
      c / 2 * k t ≤ s * f (k t) - (δ + ε t) * k t := by
    intro t ht hka
    have hk := hpos t (hT0 t ht).2
    have hb := hbound (k t) hk hka
    have he := (hT0 t ht).1
    have e : s * f (k t) - (δ + ε t) * k t = k t * (s * (f (k t) / k t) - δ - ε t) := by
      field_simp; ring
    rw [e]
    nlinarith
  -- claim A: the ratio rises above `a₂`
  have hA : ∃ t1, T0 ≤ t1 ∧ a2 ≤ k t1 := by
    by_contra hno
    have hno' : ∀ t, T0 ≤ t → k t < a2 := fun t ht => not_le.mp fun h' => hno ⟨t, ht, h'⟩
    have hT0p : 0 ≤ T0 := (hT0 T0 le_rfl).2
    have hdT : ∀ t ∈ Ici T0, HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t :=
      fun t ht => hd t (hT0p.trans ht)
    have hmono : MonotoneOn k (Ici T0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun t ht => (hdT t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hdT t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : T0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        rw [(hdT t ht').deriv]
        have := hgrow t ht' (hno' t ht').le
        have := hpos t (hT0p.trans ht')
        nlinarith
    set k0 := k T0
    have hk0 : 0 < k0 := hpos T0 hT0p
    have hlin : MonotoneOn (fun t => k t - c / 2 * k0 * t) (Ici T0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun t ht => ((hdT t ht).sub ((hasDerivAt_id t).const_mul _)).continuousAt
          |>.continuousWithinAt
      · exact fun t ht => ((hdT t (interior_subset ht)).sub
          ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : T0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        have hg : HasDerivAt (fun u => k u - c / 2 * k0 * u)
            (s * f (k t) - (δ + ε t) * k t - c / 2 * k0 * 1) t :=
          (hdT t ht').sub ((hasDerivAt_id t).const_mul (c / 2 * k0))
        rw [hg.deriv]
        have h1 := hgrow t ht' (hno' t ht').le
        have h2 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht'
        nlinarith
    set tstar := T0 + 2 * a2 / (c * k0)
    have hts : T0 ≤ tstar := by
      have : 0 ≤ 2 * a2 / (c * k0) := div_nonneg (by linarith) (mul_pos hc hk0).le
      simp only [tstar]; linarith
    have := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr hts) hts
    simp only at this
    have e : c / 2 * k0 * tstar = c / 2 * k0 * T0 + a2 := by
      simp only [tstar]; field_simp
    have := hno' tstar hts
    linarith
  obtain ⟨t1, ht1, hkt1⟩ := hA
  -- claim B: the ratio then stays above `a₂`
  have hB : ∀ t, t1 ≤ t → a2 ≤ k t := by
    intro t ht
    have hT : ∀ u ∈ Icc t1 t, 0 ≤ u ∧ T0 ≤ u := fun u hu =>
      ⟨(hT0 T0 le_rfl).2.trans (ht1.trans hu.1), ht1.trans hu.1⟩
    have := image_le_of_deriv_right_lt_deriv_boundary' (a := t1) (b := t)
      (f := fun u => -k u) (f' := fun u => -(s * f (k u) - (δ + ε u) * k u))
      (B := fun _ => -a2) (B' := fun _ => 0)
      (fun u hu => (hd u (hT u hu).1).neg.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hT u (Ico_subset_Icc_self hu)).1).neg.hasDerivWithinAt)
      (by simpa using hkt1) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun u hu hku => by
        have hk : k u = a2 := by simpa using hku
        have := hgrow u (hT u (Ico_subset_Icc_self hu)).2 hk.le
        rw [hk] at this
        have : 0 < c / 2 * a2 := mul_pos (half_pos hc) ha2p
        change -(s * f (k u) - (δ + ε u) * k u) < 0
        rw [hk]
        linarith) (right_mem_Icc.mpr ht)
    simpa using this
  filter_upwards [eventually_ge_atTop t1] with t ht
  exact ha2a.trans_le (hB t ht)

/-- Upper half of the convergence in §21.3.1: eventually `k(t) < b` for every `b > k̂`. -/
theorem surplusLabour_eventually_lt (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ε : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t)
    (hε : Tendsto ε atTop (𝓝 0)) {b : ℝ} (hb : steadyCapital h s δ < b) :
    ∀ᶠ t in atTop, k t < b := by
  obtain ⟨hks, hrate⟩ := steadyCapital_spec h hs hδ
  set ks := steadyCapital h s δ
  have hksav : s * (f ks / ks) = δ := by
    unfold rate at hrate; field_simp; linarith
  set b2 := (ks + b) / 2 with hb2
  have hb2k : ks < b2 := by linarith
  have hb2b : b2 < b := by linarith
  have hb2p : 0 < b2 := hks.trans hb2k
  set c := δ - s * (f b2 / b2) with hc_def
  have hc : 0 < c := by
    have := h.average_strictAnti hks hb2p hb2k
    have := mul_lt_mul_of_pos_left this hs
    simp only at this
    linarith
  have hbound : ∀ x, b2 ≤ x → s * (f x / x) - δ ≤ -c := by
    intro x hx
    have := h.average_strictAnti.antitoneOn hb2p (hb2p.trans_le hx) hx
    have := mul_le_mul_of_nonneg_left this hs.le
    linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((hε.eventually_const_lt (neg_lt_zero.mpr (half_pos hc))).and (eventually_ge_atTop 0))
  have hshrink : ∀ t, T0 ≤ t → b2 ≤ k t →
      s * f (k t) - (δ + ε t) * k t ≤ -(c / 2) * k t := by
    intro t ht hkb
    have hk := hpos t (hT0 t ht).2
    have hbd := hbound (k t) hkb
    have he := (hT0 t ht).1
    have e : s * f (k t) - (δ + ε t) * k t = k t * (s * (f (k t) / k t) - δ - ε t) := by
      field_simp; ring
    rw [e]
    nlinarith
  have hT0p : 0 ≤ T0 := (hT0 T0 le_rfl).2
  -- claim A: the ratio falls below `b₂`
  have hA : ∃ t1, T0 ≤ t1 ∧ k t1 ≤ b2 := by
    by_contra hno
    have hno' : ∀ t, T0 ≤ t → b2 < k t := fun t ht => not_le.mp fun h' => hno ⟨t, ht, h'⟩
    have hdT : ∀ t ∈ Ici T0, HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t :=
      fun t ht => hd t (hT0p.trans ht)
    have hlin : AntitoneOn (fun t => k t + c / 2 * b2 * t) (Ici T0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun t ht => ((hdT t ht).add ((hasDerivAt_id t).const_mul _)).continuousAt
          |>.continuousWithinAt
      · exact fun t ht => ((hdT t (interior_subset ht)).add
          ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : T0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        have hg : HasDerivAt (fun u => k u + c / 2 * b2 * u)
            (s * f (k t) - (δ + ε t) * k t + c / 2 * b2 * 1) t :=
          (hdT t ht').add ((hasDerivAt_id t).const_mul (c / 2 * b2))
        rw [hg.deriv]
        have h1 := hshrink t ht' (hno' t ht').le
        have h2 := hno' t ht'
        nlinarith
    set k0 := k T0
    set tstar := T0 + 2 * k0 / (c * b2)
    have hk0 : 0 < k0 := hpos T0 hT0p
    have hts : T0 ≤ tstar := by
      have : 0 ≤ 2 * k0 / (c * b2) := div_nonneg (by linarith) (mul_pos hc hb2p).le
      simp only [tstar]; linarith
    have := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr hts) hts
    simp only at this
    have e : c / 2 * b2 * tstar = c / 2 * b2 * T0 + k0 := by
      simp only [tstar]; field_simp
    have := hpos tstar (hT0p.trans hts)
    linarith
  obtain ⟨t1, ht1, hkt1⟩ := hA
  -- claim B: the ratio then stays below `b₂`
  have hB : ∀ t, t1 ≤ t → k t ≤ b2 := by
    intro t ht
    have hT : ∀ u ∈ Icc t1 t, 0 ≤ u ∧ T0 ≤ u := fun u hu =>
      ⟨hT0p.trans (ht1.trans hu.1), ht1.trans hu.1⟩
    exact image_le_of_deriv_right_lt_deriv_boundary' (a := t1) (b := t)
      (f := k) (f' := fun u => s * f (k u) - (δ + ε u) * k u)
      (B := fun _ => b2) (B' := fun _ => 0)
      (fun u hu => (hd u (hT u hu).1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hT u (Ico_subset_Icc_self hu)).1).hasDerivWithinAt)
      hkt1 continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun u hu hku => by
        have := hshrink u (hT u (Ico_subset_Icc_self hu)).2 hku.ge
        rw [hku] at this
        have : 0 < c / 2 * b2 := mul_pos (half_pos hc) hb2p
        change s * f (k u) - (δ + ε u) * k u < 0
        rw [hku]
        linarith) (right_mem_Icc.mpr ht)
  filter_upwards [eventually_ge_atTop t1] with t ht
  exact (hB t ht).trans_lt hb2b

/-- Acemoglu, §21.3.1, MS p. 869: along (21.27) with a vanishing migration term
(`k̇ = s f(k) − (δ + ε(t))k`, `ε(t) → 0`, e.g. `ε = μν` with `ν → 0`) the urban capital–labour
ratio converges to the steady state `k̂` of (21.29). -/
theorem section_21_3_1_tendsto_khat (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ε : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + ε t) * k t) t)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto k atTop (𝓝 (steadyCapital h s δ)) :=
  tendsto_order.2 ⟨fun _ ha => surplusLabour_eventually_gt h hs hδ hpos hd hε ha,
    fun _ hb => surplusLabour_eventually_lt h hs hδ hpos hd hε hb⟩

/-- Non-vacuity of `section_21_3_1_tendsto_khat`: for `f(k) = √k` and any `s, δ > 0` the Solow
path (`ε = 0`, migration stopped) from `general_solow` satisfies its hypotheses. -/
theorem section_21_3_1_tendsto_khat_instance {s δ k0 : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hk0 : 0 < k0) :
    ∃ k : ℝ → ℝ, k 0 = k0 ∧ (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (s * k t ^ (1 / 2 : ℝ) - (δ + 0) * k t) t) := by
  have ht := technology_rpow (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, k, h0, hk, -⟩ := general_solow ht hs hδ hk0
  refine ⟨k, h0, fun t ht => (hk t ht).1, fun t ht => ?_⟩
  have := (hk t ht).2
  simpa [rate] using this

/-- Acemoglu, §21.3.1, first transitional case, MS p. 869: under conditions (1) `k(0) < k̂` and
(3) `s f(k(0)) − (δ + μν(0))k(0) < 0`, if migration continues at rate `μ` with `ν(t) → 0`, the
urban capital–labour ratio first falls below `k(0)`, later rises above it, and converges to
`k̂`; in particular the path is not monotone. -/
theorem section_21_3_1_case_one (h : Technology f) {s δ μ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ν : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + μ * ν t) * k t) t)
    (hν : Tendsto ν atTop (𝓝 0)) (h1 : k 0 < steadyCapital h s δ)
    (h3 : s * f (k 0) - (δ + μ * ν 0) * k 0 < 0) :
    Tendsto k atTop (𝓝 (steadyCapital h s δ)) ∧
      ∃ t1 t2, 0 < t1 ∧ t1 < t2 ∧ k t1 < k 0 ∧ k 0 < k t2 ∧ ¬ MonotoneOn k (Ici 0) ∧
        ¬ AntitoneOn k (Ici 0) := by
  have hε : Tendsto (fun t => μ * ν t) atTop (𝓝 0) := by simpa using hν.const_mul μ
  have hlim := section_21_3_1_tendsto_khat h hs hδ hpos hd hε
  refine ⟨hlim, ?_⟩
  -- an initial fall
  have hsl := (hd 0 le_rfl).tendsto_slope_zero_right
  obtain ⟨t1, ht1, ht1pos⟩ := ((hsl.eventually (gt_mem_nhds h3)).and
    self_mem_nhdsWithin).exists
  have hk1 : k t1 < k 0 := by
    simp only [zero_add, smul_eq_mul] at ht1
    have := (mul_neg_iff.mp ht1)
    rcases this with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · exact absurd ha (not_lt.mpr (inv_pos.mpr ht1pos).le)
  -- a later rise, by convergence to `k̂ > k(0)`
  obtain ⟨t2, ht2⟩ := ((hlim.eventually (lt_mem_nhds h1)).and
    (eventually_gt_atTop t1)).exists
  have ht1p : (0 : ℝ) < t1 := ht1pos
  refine ⟨t1, t2, ht1p, ht2.2, hk1, ht2.1, fun hm => ?_, fun ha => ?_⟩
  · exact absurd (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht1p.le) ht1p.le) (not_le.mpr hk1)
  · exact absurd (ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr (ht1p.trans ht2.2).le)
      (ht1p.trans ht2.2).le) (not_le.mpr ht2.1)

/-- Acemoglu, §21.3.1, second transitional case, MS p. 869: the urban ratio can stay at `k̄` only
if the migration rate keeps `m ν = s f(k̄)/k̄ − δ`, which is positive because `k̄ < k̂`. -/
theorem section_21_3_1_plateau_rate_pos (h : Technology f) {s δ kbar : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hk : 0 < kbar) (hlt : kbar < steadyCapital h s δ) :
    0 < s * (f kbar / kbar) - δ := by
  obtain ⟨hks, -, -⟩ := equation_21_29 h hs hδ
  have h1 := (equation_21_29 h hs hδ).2.1
  have := h.average_strictAnti hk hks hlt
  have := mul_lt_mul_of_pos_left this hs
  simp only at this
  rw [mul_div_assoc] at h1
  linarith

/-- Acemoglu, §21.3.1, second transitional case, MS p. 869: on a plateau `k ≡ k̄` over
`[t₀, t₁]` with migration rate `m(t) ≤ μ` and `m ν = c̄ > 0` (`section_21_3_1_plateau_rate_pos`),
`ν(t) ≥ c̄/μ`, `ν(t₁) ≤ ν(t₀) − c̄(t₁ − t₀)`, so the plateau lasts less than `ν(t₀)/c̄`. -/
theorem section_21_3_1_case_two {μ cbar t0 t1 : ℝ} {ν m : ℝ → ℝ} (hμ : 0 < μ) (hc : 0 < cbar)
    (ht : t0 ≤ t1) (hm : ∀ t ∈ Icc t0 t1, m t ≤ μ) (hmν : ∀ t ∈ Icc t0 t1, m t * ν t = cbar)
    (hpos : ∀ t ∈ Icc t0 t1, 0 < ν t)
    (hd : ∀ t ∈ Icc t0 t1, HasDerivAt ν (-m t * ν t * (1 + ν t)) t) :
    (∀ t ∈ Icc t0 t1, cbar / μ ≤ ν t) ∧ ν t1 ≤ ν t0 - cbar * (t1 - t0) ∧
      t1 - t0 < ν t0 / cbar := by
  have hlow : ∀ t ∈ Icc t0 t1, cbar / μ ≤ ν t := by
    intro t htm
    rw [div_le_iff₀ hμ]
    have := hmν t htm
    have := mul_le_mul_of_nonneg_right (hm t htm) (hpos t htm).le
    linarith
  have hanti : AntitoneOn (fun t => ν t + cbar * t) (Icc t0 t1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t htm => ((hd t htm).add ((hasDerivAt_id t).const_mul cbar)).continuousAt
        |>.continuousWithinAt
    · exact fun t htm => ((hd t (interior_subset htm)).add
        ((hasDerivAt_id t).const_mul cbar)).differentiableAt.differentiableWithinAt
    · intro t htm
      have htm' := interior_subset htm
      have hg : HasDerivAt (fun u => ν u + cbar * u) (-m t * ν t * (1 + ν t) + cbar * 1) t :=
        (hd t htm').add ((hasDerivAt_id t).const_mul cbar)
      rw [hg.deriv]
      have e := hmν t htm'
      have := hpos t htm'
      nlinarith
  have hfin := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only at hfin
  refine ⟨hlow, by linarith, ?_⟩
  rw [lt_div_iff₀ hc]
  have := hpos t1 (right_mem_Icc.mpr ht)
  linarith

/-- Acemoglu, Exercise 21.4 (partial), MS p. 917: whatever the regime sequence of (21.26) —
migration rates `m(t) ∈ [0, μ]` — if the rural–urban ratio `ν(t) → 0` the urban capital–labour
ratio converges to `k̂`. -/
theorem exercise_21_4 (h : Technology f) {s δ μ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {k ν m : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (δ + m t * ν t) * k t) t)
    (hm : ∀ t, 0 ≤ m t ∧ m t ≤ μ) (hν0 : ∀ t, 0 ≤ ν t) (hν : Tendsto ν atTop (𝓝 0)) :
    Tendsto k atTop (𝓝 (steadyCapital h s δ)) := by
  have hε : Tendsto (fun t => m t * ν t) atTop (𝓝 0) := by
    have hup : Tendsto (fun t => μ * ν t) atTop (𝓝 0) := by simpa using hν.const_mul μ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun t => mul_nonneg (hm t).1 (hν0 t))
      (fun t => mul_le_mul_of_nonneg_right (hm t).2 (hν0 t))
  exact section_21_3_1_tendsto_khat h hs hδ hpos hd hε

/-- Acemoglu, Exercise 21.4 (partial), MS p. 917: if the city starts with `k(0) < k̄` (urban wage
below `B^A`, no migration, Solow dynamics) and `k̄ < k̂`, the urban wage eventually exceeds
`B^A`, so migration starts. -/
theorem exercise_21_4_migration_starts (h : Technology f) {s δ BA kbar : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hkbar : 0 < kbar) (hw : surplusLabourWage f kbar = BA)
    (hlt : kbar < steadyCapital h s δ) {k : ℝ → ℝ} (h0 : 0 < k 0)
    (hk : ∀ t, 0 ≤ t → 0 ≤ k t) (hd : ∀ t, 0 ≤ t → HasDerivAt k (rate f s δ (k t)) t) :
    ∀ᶠ t in atTop, BA < surplusLabourWage f (k t) := by
  have hlim := every_path_converges h hs hδ h0 hk hd
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with t ht
  rw [← hw]
  exact surplusLabour_wage_strictMono h hkbar (hkbar.trans ht) ht

/-- Non-vacuity of `section_21_3_1_case_two`: `μ = 2`, `c̄ = 1` on `[0, 1/2]` with
`ν(t) = 3e^{−t} − 1` and `m = 1/ν` satisfy its hypotheses. -/
theorem section_21_3_1_case_two_instance :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      (1 / (3 * Real.exp (-t) - 1) ≤ 2 ∧
        1 / (3 * Real.exp (-t) - 1) * (3 * Real.exp (-t) - 1) = 1 ∧
        0 < 3 * Real.exp (-t) - 1) ∧
      HasDerivAt (fun u => 3 * Real.exp (-u) - 1)
        (-(1 / (3 * Real.exp (-t) - 1)) * (3 * Real.exp (-t) - 1) *
          (1 + (3 * Real.exp (-t) - 1))) t := by
  intro t ht
  have he : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hν : 1 / 2 ≤ 3 * Real.exp (-t) - 1 := by linarith [ht.2]
  have hpos : 0 < 3 * Real.exp (-t) - 1 := by linarith
  refine ⟨⟨?_, by field_simp, hpos⟩, ?_⟩
  · rw [div_le_iff₀ hpos]; linarith
  · have hd : HasDerivAt (fun u => 3 * Real.exp (-u) - 1) (3 * (Real.exp (-t) * (-1))) t :=
      (((hasDerivAt_neg t).exp).const_mul 3).sub_const 1
    convert hd using 1
    field_simp
    ring

/-- Non-vacuity of `section_21_3_1_case_one` with the book's migration regime: `f(k) = k^{1/2}`,
`s = δ = μ = 1` (so `k̂ = 1`), `L^R(t) = (3/4)e^{−t}` (migration at rate `μ`, `ν(0) = 3`),
`k(0) = 1/4`. By the Bernoulli substitution `x = K^{1/2}`, (21.24) becomes the linear equation
`ẋ = (s√(L^U) − δx)/2`, solved by an integrating factor:
`x(t) = e^{−t/2}(1/4 + ½∫₀ᵗ e^{τ/2}√(L^U(τ)) dτ)`, and `k = x²/L^U`. -/
theorem section_21_3_1_case_one_instance :
    ∃ k ν LR : ℝ → ℝ, (∀ t, HasDerivAt LR (-1 * LR t) t) ∧ (∀ t, ν t = LR t / (1 - LR t)) ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (1 * k t ^ (1 / 2 : ℝ) - (1 + 1 * ν t) * k t) t) ∧
      Tendsto ν atTop (𝓝 0) ∧
      k 0 < steadyCapital (technology_rpow (α := 1 / 2) (by norm_num) (by norm_num)) 1 1 ∧
      1 * k 0 ^ (1 / 2 : ℝ) - (1 + 1 * ν 0) * k 0 < 0 := by
  set LR : ℝ → ℝ := fun t => 3 / 4 * Real.exp (-t)
  set U : ℝ → ℝ := fun t => 1 - LR t
  set g : ℝ → ℝ := fun τ => Real.exp (τ / 2) * Real.sqrt (U τ)
  have hg : Continuous g := by fun_prop
  set x : ℝ → ℝ := fun t => Real.exp (-(t / 2)) * (1 / 4 + 1 / 2 * ∫ τ in (0 : ℝ)..t, g τ)
  set k : ℝ → ℝ := fun t => x t ^ 2 / U t
  set ν : ℝ → ℝ := fun t => LR t / (1 - LR t)
  have hLR : ∀ t, HasDerivAt LR (-1 * LR t) t := fun t => by
    have := ((hasDerivAt_neg t).exp).const_mul (3 / 4 : ℝ)
    convert this using 1; simp only [LR]; ring
  have hU1 : ∀ t, 0 ≤ t → 1 / 4 ≤ U t := fun t ht => by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [U, LR]; linarith
  have hI : ∀ t, 0 ≤ t → 0 ≤ ∫ τ in (0 : ℝ)..t, g τ := fun t ht =>
    intervalIntegral.integral_nonneg ht fun τ _ => mul_nonneg (Real.exp_pos _).le
      (Real.sqrt_nonneg _)
  have hxpos : ∀ t, 0 ≤ t → 0 < x t := fun t ht =>
    mul_pos (Real.exp_pos _) (by nlinarith [hI t ht])
  have hx : ∀ t, HasDerivAt x (-(x t) / 2 + Real.sqrt (U t) / 2) t := by
    intro t
    have h0 : HasDerivAt (fun u : ℝ => -(u / 2)) (-(1 / 2)) t := by
      exact ((hasDerivAt_id t).div_const 2).neg
    have h1 := h0.exp
    have h2 := ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (1 / 2 : ℝ)).const_add
      (1 / 4 : ℝ)
    have := h1.mul h2
    convert this using 1
    simp only [x, g]
    have e : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(1 / 2) * Real.sqrt (U t)) * e
  refine ⟨k, ν, LR, hLR, fun _ => rfl, fun t ht => div_pos (pow_pos (hxpos t ht) 2)
    (by linarith [hU1 t ht]), fun t ht => ?_, ?_, ?_, ?_⟩
  · have hUp : 0 < U t := by linarith [hU1 t ht]
    have hU : HasDerivAt U (-(-1 * LR t)) t := (hLR t).const_sub 1
    have := ((hx t).pow 2).div hU hUp.ne'
    convert this using 1
    have hS : Real.sqrt (U t) ^ 2 = U t := Real.sq_sqrt hUp.le
    have hSp : 0 < Real.sqrt (U t) := Real.sqrt_pos.mpr hUp
    have hr : k t ^ (1 / 2 : ℝ) = x t / Real.sqrt (U t) := by
      rw [← Real.sqrt_eq_rpow]
      simp only [k]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hxpos t ht).le]
    rw [hr]
    simp only [k, ν]
    have hU' : 1 - LR t = U t := rfl
    rw [hU']
    field_simp
    simp only [Pi.pow_apply]
    norm_num
    linear_combination (-2 * U t * x t) * hS
  · exact (section_21_3_1_nu_decay (μ := 1) (c := 3 / 4) one_pos (by norm_num)
      (by norm_num)).2.congr fun t => by
      simp [ν, LR]
  · have h0 : k 0 = 1 / 4 := by
      simp only [k, x, U, LR]; norm_num
    rw [h0, steadyCapital_eq _ one_pos one_pos one_pos (by simp [rate])]
    norm_num
  · have h0 : k 0 = 1 / 4 := by
      simp only [k, x, U, LR]; norm_num
    have hn : ν 0 = 3 := by simp only [ν, LR]; norm_num
    rw [h0, hn, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- `section_21_3_1_case_one` applied to the explicit path of
`section_21_3_1_case_one_instance`: it falls, then rises, and converges to `k̂`. -/
theorem section_21_3_1_case_one_instance_applies :
    ∃ k : ℝ → ℝ,
      Tendsto k atTop
        (𝓝 (steadyCapital (technology_rpow (α := 1 / 2) (by norm_num) (by norm_num)) 1 1)) ∧
      ∃ t1 t2, 0 < t1 ∧ t1 < t2 ∧ k t1 < k 0 ∧ k 0 < k t2 ∧ ¬ MonotoneOn k (Ici 0) ∧
        ¬ AntitoneOn k (Ici 0) := by
  obtain ⟨k, ν, -, -, -, hpos, hd, hν, h1, h3⟩ := section_21_3_1_case_one_instance
  exact ⟨k, section_21_3_1_case_one (technology_rpow (α := 1 / 2) (by norm_num) (by norm_num))
    one_pos one_pos hpos hd hν h1 h3⟩

end SurplusLabour

end Acemoglu.DevelopmentTraps
