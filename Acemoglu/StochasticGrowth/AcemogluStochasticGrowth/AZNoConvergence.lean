/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.AZConvergence

/-! # Acemoglu Ch. 17.6.3: without (17.54) capital does not converge to a point

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 17.27(2), MS p. 694, partial answer.

* `azDynamics_frequently_mem`: independent states hitting a fixed set with a fixed positive
  probability do so infinitely often almost surely (Lévy's Borel–Cantelli lemma with the natural
  filtration of the states).
* `azDynamics_nK_continuousAt`, `azDynamics_bad_continuousAt`, `azDynamics_good_continuousAt`:
  continuity of (17.50) and of both branches of (17.51) below full diversification.
* `azDynamics_path_not_tendsto`: if (17.54) fails strictly, a path along which good states
  (`j ≤ γ`) and states arbitrarily close to `1` recur infinitely often does not converge to any
  point.
* `exercise_17_27_2`: hence, with uniformly distributed independent states, `K(t)` almost surely
  converges to no point. (Whether it converges in distribution is not formalised.)
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory ProbabilityTheory

section AZNoConvergence

/-- Independent states `W t` with `P (W t ∈ A) = p > 0` visit `A` infinitely often, almost
surely. -/
theorem azDynamics_frequently_mem {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun W P) {A : Set ℝ} (hA : MeasurableSet A) {p : ℝ} (hp : 0 < p)
    (hPA : ∀ t, P.real (W t ⁻¹' A) = p) : ∀ᵐ x ∂P, ∃ᶠ t in atTop, W t x ∈ A := by
  set ℱ := azDynamics_past W with hℱ
  set F : Filtration ℕ m0 := ⟨ℱ, azDynamics_past_mono W, azDynamics_past_le hWm⟩ with hF
  set s : ℕ → Set Ω := fun k => if k = 0 then ∅ else W (k - 1) ⁻¹' A with hs
  have hsm : ∀ k, MeasurableSet[F k] (s k) := by
    intro k
    rcases k with _ | k
    · simp [hs]
    · simp only [hs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact azDynamics_W_measurable_past W (Nat.lt_succ_self k) hA
  have hcond : ∀ k, P[(s (k + 1)).indicator (1 : Ω → ℝ) | F k] =ᵐ[P] fun _ => p := by
    intro k
    simp only [hs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set mB : ℕ → MeasurableSpace Ω := fun k =>
      ⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (W i) inferInstance with hmB
    have hBmB : MeasurableSet[mB k] (W k ⁻¹' A) :=
      (measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ ({k} : Set ℕ)) =>
        MeasurableSpace.comap (W j) inferInstance) k rfl)) hA
    have hmB0 : mB k ≤ m0 := iSup₂_le fun i _ => (hWm i).comap_le
    have hindep : Indep (mB k) (ℱ k) P := by
      refine indep_iSup_of_disjoint (fun i => (hWm i).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).1 hind) ?_
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      simp only [mem_singleton_iff, mem_Iio] at hi hi'
      omega
    have hsmB : StronglyMeasurable[mB k] ((W k ⁻¹' A).indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_one.indicator hBmB
    have h := condExp_indep_eq hmB0 (azDynamics_past_le hWm k) hsmB hindep
    rw [integral_indicator_one (hmB0 _ hBmB), hPA] at h
    exact h
  filter_upwards [ae_mem_limsup_atTop_iff P (ℱ := F) hsm, ae_all_iff.2 hcond] with x h1 h2
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n,
      (P[(s (k + 1)).indicator (1 : Ω → ℝ) | F k]) x) atTop atTop := by
    simp_rw [h2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have hmem := mem_limsup_iff_frequently_mem.1 (h1.2 hsum)
  rw [Filter.frequently_atTop] at hmem ⊢
  intro N
  obtain ⟨k, hk, hks⟩ := hmem (N + 1)
  rcases k with _ | k
  · omega
  · refine ⟨k, by omega, ?_⟩
    simpa [hs] using hks

/-- `n*[K]` is continuous at any `K > 0` below full diversification (`Γ K^α < D`). -/
theorem azDynamics_nK_continuousAt {q Q D γ Γ α K : ℝ} (hK : 0 < K) (hs : Γ * K ^ α < D) :
    ContinuousAt (fun K' => azDynamics_nK q Q D γ Γ α K') K := by
  have hpow : ContinuousAt (fun K' : ℝ => K' ^ α) K :=
    Real.continuousAt_rpow_const _ _ (Or.inl hK.ne')
  have hc : ContinuousAt (fun K' => Γ * K' ^ α) K := continuousAt_const.mul hpow
  have hev : (fun K' => azModel_nStarFormula q Q D γ (Γ * K' ^ α)) =ᶠ[𝓝 K]
      fun K' => azDynamics_nK q Q D γ Γ α K' := by
    filter_upwards [hc.eventually (gt_mem_nhds hs)] with K' hK'
    unfold azDynamics_nK azModel_nStar
    rw [ite_eq_left hK']
  refine ContinuousAt.congr ?_ hev
  unfold azModel_nStarFormula
  fun_prop

theorem azDynamics_good_continuousAt {Q Γ α K : ℝ} (hK : 0 < K) :
    ContinuousAt (azDynamics_good Q Γ α) K := by
  have hpow : ContinuousAt (fun K' : ℝ => K' ^ α) K :=
    Real.continuousAt_rpow_const _ _ (Or.inl hK.ne')
  unfold azDynamics_good
  fun_prop

theorem azDynamics_bad_continuousAt {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) (hs : Γ * K ^ α < D) :
    ContinuousAt (fun K' => azDynamics_bad q Q D γ Γ α K') K := by
  have hpow : ContinuousAt (fun K' : ℝ => K' ^ α) K :=
    Real.continuousAt_rpow_const _ _ (Or.inl hK.ne')
  have hn := azDynamics_nK_continuousAt (q := q) (Q := Q) (γ := γ) hK hs
  have hne : Q - q * azDynamics_nK q Q D γ Γ α K ≠ 0 :=
    (azModel_denom_pos hq hqQ (azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK).2).ne'
  unfold azDynamics_bad
  exact ((continuousAt_const.mul (continuousAt_const.sub hn)).div
    (continuousAt_const.sub (continuousAt_const.mul hn)) hne).mul
    (continuousAt_const.mul (continuousAt_const.mul hpow))

/-- If (17.54) fails strictly, a path along which good states `j ≤ γ` recur and states above
`1 − 1/(m+1)` recur for every `m` converges to no point: a limit would be a fixed point of both
branches of (17.51). -/
theorem azDynamics_path_not_tendsto {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q)
    (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1)
    (hfail : Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) < D) (hK0 : 0 < K0)
    (hω : ∀ t, ω t ≤ 1) (hgood : ∃ᶠ t in atTop, ω t ≤ γ)
    (hbad : ∀ m : ℕ, ∃ᶠ t in atTop, 1 - 1 / ((m : ℝ) + 1) < ω t) :
    ¬ ∃ L, Tendsto (azDynamics_path q Q D γ Γ α K0 ω) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hQ0 : 0 < Q := by linarith
  set path := azDynamics_path q Q D γ Γ α K0 ω with hpath
  have hpos : ∀ t, 0 < path t := azDynamics_path_pos hq hqQ hΓ hK0 hω
  have hshift : Tendsto (fun t => path (t + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  -- the limit is positive (region I pushes capital up)
  have hL0 : 0 < L := by
    by_contra hle
    push Not at hle
    obtain ⟨κ, hκ0, hκ⟩ := azDynamics_doubling hq hqQ hγ0 hγ1 hD hQ hΓ hα hα1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hL.eventually (gt_mem_nhds
      (lt_of_le_of_lt hle hκ0)))
    have hmono : ∀ m, path N ≤ path (N + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hκ (path (N + m)) (ω (N + m)) (hpos _) (hN _ (by omega)) (hω _)
        have h2 : path (N + (m + 1)) = azDynamics_next q Q D γ Γ α (path (N + m)) (ω (N + m)) :=
          rfl
        have := hpos (N + m)
        linarith
    have := ge_of_tendsto hL (Filter.eventually_atTop.2 ⟨N, fun t ht => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hmono m⟩)
    linarith [hpos N]
  -- along good states the limit is a fixed point of the good branch, so it is `K^SS`
  have hgL : Tendsto (fun t => azDynamics_good Q Γ α (path t)) atTop
      (𝓝 (azDynamics_good Q Γ α L)) := (azDynamics_good_continuousAt hL0).tendsto.comp hL
  have hf1 : ∃ᶠ t in atTop, path (t + 1) = azDynamics_good Q Γ α (path t) := by
    refine hgood.mono fun t ht => ?_
    obtain ⟨hnγ, _⟩ := azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ (hpos t)
    change azDynamics_next q Q D γ Γ α (path t) (ω t) = _
    unfold azDynamics_next
    rw [ite_eq_left (ht.trans hnγ.le)]
  have hLg : L = azDynamics_good Q Γ α L := tendsto_nhds_unique_of_frequently_eq hshift hgL hf1
  have hLS : L = azDynamics_KQSSG Q Γ α := by
    rcases lt_trichotomy L (azDynamics_KQSSG Q Γ α) with h | h | h
    · have := azDynamics_good_gt hQ0 hΓ hα1 hL0 h; linarith
    · exact h
    · have := azDynamics_good_lt hQ0 hΓ hα1 hL0 h; linarith
  have hsL : Γ * L ^ α < D := by rw [hLS, azDynamics_savings_KQSSG hQ0 hΓ hα1]; exact hfail
  -- near the limit `n* < 1` stays bounded away from `1`
  obtain ⟨_, hnL1⟩ := azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hL0
  have hnL : azDynamics_nK q Q D γ Γ α L < 1 := by
    unfold azDynamics_nK azModel_nStar
    rw [ite_eq_left hsL]
    exact (azModel_nStarFormula_root hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos hL0 α))
      hsL).2.1
  set c := (azDynamics_nK q Q D γ Γ α L + 1) / 2 with hc
  have hc1 : c < 1 := by rw [hc]; linarith
  have hevn : ∀ᶠ t in atTop, azDynamics_nK q Q D γ Γ α (path t) < c :=
    ((azDynamics_nK_continuousAt (q := q) (Q := Q) (γ := γ) hL0 hsL).tendsto.comp hL).eventually
      (gt_mem_nhds (by rw [hc]; linarith))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < 1 - c)
  have hf2 : ∃ᶠ t in atTop, path (t + 1) = azDynamics_bad q Q D γ Γ α (path t) := by
    refine ((hbad m).and_eventually hevn).mono fun t ⟨ht, hnt⟩ => ?_
    change azDynamics_next q Q D γ Γ α (path t) (ω t) = _
    unfold azDynamics_next
    rw [ite_eq_right (not_le.2 (by linarith))]
  have hbL : Tendsto (fun t => azDynamics_bad q Q D γ Γ α (path t)) atTop
      (𝓝 (azDynamics_bad q Q D γ Γ α L)) :=
    (azDynamics_bad_continuousAt hq hqQ hγ1 hD hΓ hL0 hsL).tendsto.comp hL
  have hLb : L = azDynamics_bad q Q D γ Γ α L := tendsto_nhds_unique_of_frequently_eq hshift hbL hf2
  have := azDynamics_bad_lt_good (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hL0
  linarith

/-- Acemoglu, Exercise 17.27(2), MS p. 694 (partial): if (17.54) fails strictly,
`D > Γ^{1/(1−α)} Q^{α/(1−α)}`, and the states are independent and uniform on `[0, 1]`, then the
capital stock almost surely does not converge to any point. -/
theorem exercise_17_27_2 {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Q D γ Γ α K0 : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (hfail : Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) < D) (hK0 : 0 < K0)
    (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W P)
    (hW01 : ∀ t x, W t x ∈ Icc (0 : ℝ) 1)
    (hunif : ∀ t, ∀ a ∈ Icc (0 : ℝ) 1, P (W t ⁻¹' Iic a) = ENNReal.ofReal a) :
    ∀ᵐ x ∂P, ¬ ∃ L, Tendsto (fun t => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) atTop
      (𝓝 L) := by
  have hreal : ∀ t, ∀ a ∈ Icc (0 : ℝ) 1, P.real (W t ⁻¹' Iic a) = a := fun t a ha => by
    rw [Measure.real, hunif t a ha, ENNReal.toReal_ofReal ha.1]
  have h1 := azDynamics_frequently_mem W hWm hind measurableSet_Iic hγ0
    (fun t => hreal t γ ⟨hγ0.le, hγ1.le⟩)
  have h2 : ∀ m : ℕ, ∀ᵐ x ∂P, ∃ᶠ t in atTop, W t x ∈ Ioi (1 - 1 / ((m : ℝ) + 1)) := by
    intro m
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    refine azDynamics_frequently_mem W hWm hind measurableSet_Ioi hm0 (fun t => ?_)
    have hc : W t ⁻¹' Ioi (1 - 1 / ((m : ℝ) + 1)) = (W t ⁻¹' Iic (1 - 1 / ((m : ℝ) + 1)))ᶜ := by
      ext x; simp
    rw [hc, probReal_compl_eq_one_sub ((hWm t) measurableSet_Iic),
      hreal t _ ⟨by linarith, by linarith⟩]
    ring
  filter_upwards [h1, ae_all_iff.2 h2] with x hx1 hx2
  exact azDynamics_path_not_tendsto hq hqQ hγ0.le hγ1 hD hQ hΓ hα hα1 hfail hK0
    (fun t => (hW01 t x).2) (hx1.mono fun _ h => h) (fun m => (hx2 m).mono fun _ h => h)

end AZNoConvergence

end Acemoglu.StochasticGrowth
