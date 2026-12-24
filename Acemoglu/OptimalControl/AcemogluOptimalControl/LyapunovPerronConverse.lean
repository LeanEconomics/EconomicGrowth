/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.LyapunovPerron

/-! # The converse half of the Lyapunov–Perron theorem (for Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, the analytic core of
the converse: a solution of `u̇ = Lu + N(u)` that stays bounded on `[0, ∞)` lies on the graph
constructed by `lyapunovPerron_stable`.

Let `L` have an exponential dichotomy (`P_s + P_u = 1`, constants `K, α`). If `ḋ = Ld + Δ(t)` with
`‖Δ‖ ≤ D` and `d` bounded on `[0, ∞)`, then `‖P_s d(t)‖ ≤ K e^{-αt}‖P_s d(0)‖ + KD/α`, and
`‖P_u d(t)‖ ≤ KD/α`: the unstable part has no free initial value, since
`P_u d(t) = e^{-(T-t)L} P_u d(T) - ∫ₜᵀ e^{-(s-t)L} P_u Δ(s) ds` for every `T ≥ t` and the first
term vanishes as `T → ∞`. Applied to the difference of two bounded solutions this shows that a
bounded solution is determined by the stable part of its initial value.

* `lpConverse_step`: the estimate above.
* `lpConverse_diff`: two bounded solutions satisfy `‖u(t) - v(t)‖ ≤ 2K‖P_s(u(0) - v(0))‖` and
  `‖P_u(u(t) - v(t))‖ ≤ (Kℓ/α)(2K)‖P_s(u(0) - v(0))‖`.
* `lyapunovPerron_converse`: `lyapunovPerron_stable` with a Lipschitz graph map `h` and the
  converse: every bounded solution satisfies `u(t) = P_s u(t) + h(P_s u(t))` for all `t ≥ 0` and
  converges to `0`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace
open scoped NNReal

section LyapunovPerronConverse

variable {n : ℕ}

/-- For `ḋ = Ld + Δ`, the function `s ↦ e^{(t-s)L} d(s)` has derivative `e^{(t-s)L} Δ(s)`. -/
theorem lpConverse_hasDerivAt (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {d : ℝ → Fin n → ℝ}
    {w : Fin n → ℝ} {s : ℝ} (hd : HasDerivAt d (L (d s) + w) s) (t : ℝ) :
    HasDerivAt (fun s => exp ((t - s) • L) (d s)) (exp ((t - s) • L) w) s := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - s)).scomp s
    ((hasDerivAt_id s).const_sub t)
  refine (h1.clm_apply hd).congr_deriv ?_
  simp

/-- Bounded solutions of `ḋ = Ld + Δ(t)` on `[0, ∞)` with `‖Δ‖ ≤ D`: the stable part is at most
`K e^{-αt}‖P_s d(0)‖ + KD/α` and the unstable part at most `KD/α`. -/
theorem lpConverse_step (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {d Δ : ℝ → Fin n → ℝ} {D M : ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt d (L (d t) + Δ t) t)
    (hD : ∀ t, 0 ≤ t → ‖Δ t‖ ≤ D) (hM : ∀ t, 0 ≤ t → ‖d t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖Ps (d t)‖ ≤ K * Real.exp (-α * t) * ‖Ps (d 0)‖ + K * D / α ∧
      ‖Pu (d t)‖ ≤ K * D / α := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 le_rfl)
  have hcommS : ∀ (t : ℝ) v, Ps (exp (t • L) v) = exp (t • L) (Ps v) := by
    intro t v
    have h1 := hsum (exp (t • L) v)
    have h2 : exp (t • L) (Ps v + Pu v) = exp (t • L) v := by rw [hsum]
    rw [map_add, ← hcomm] at h2
    exact add_right_cancel (h1.trans h2.symm)
  have hg : ∀ s, 0 ≤ s → HasDerivAt (fun s => exp ((t - s) • L) (d s))
      (exp ((t - s) • L) (Δ s)) s := fun s hs0 => lpConverse_hasDerivAt L (hd s hs0) t
  have hgt : exp ((t - t) • L) (d t) = d t := by
    rw [sub_self]; exact dichotomy_exp_zero_apply L _
  constructor
  · have hf : ∀ s, 0 ≤ s → HasDerivAt (fun s => Ps (exp ((t - s) • L) (d s)))
        (Ps (exp ((t - s) • L) (Δ s))) s := fun s hs0 =>
      Ps.hasFDerivAt.comp_hasDerivAt s (hg s hs0)
    have hB : ∀ s, HasDerivAt (fun s => K * Real.exp (-α * t) * ‖Ps (d 0)‖ +
        K * D / α * Real.exp (-α * (t - s))) (K * Real.exp (-α * (t - s)) * D) s := by
      intro s
      have h1 : HasDerivAt (fun s => -α * (t - s)) α s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul (-α)
      refine ((h1.exp.const_mul (K * D / α)).const_add _).congr_deriv ?_
      field_simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (HasDerivAt.continuousOn fun s hs0 => hf s hs0.1)
      (fun s hs0 => (hf s hs0.1).hasDerivWithinAt) (ha := by
        rw [hcommS, sub_zero]
        have h1 := hs t ht (Ps (d 0))
        rw [hPs2] at h1
        have : 0 ≤ K * D / α * Real.exp (-α * t) := by positivity
        linarith) hB (fun s hs0 => by
        rw [hcommS]
        exact (hs _ (by linarith [hs0.2]) _).trans
          (mul_le_mul_of_nonneg_left (hD s hs0.1) (by positivity))) ⟨ht, le_rfl⟩
    simp only [hgt] at h
    simpa using h
  · have hT : ∀ T, t ≤ T → ‖Pu (d t)‖ ≤ K * Real.exp (-α * (T - t)) * M + K * D / α := by
      intro T htT
      have hf : ∀ s, 0 ≤ s → HasDerivAt
          (fun s => Pu (exp ((t - s) • L) (d s)) - Pu (d t))
          (Pu (exp ((t - s) • L) (Δ s))) s := fun s hs0 =>
        (Pu.hasFDerivAt.comp_hasDerivAt s (hg s hs0)).sub_const _
      have hB : ∀ s, HasDerivAt (fun s => K * D / α - K * D / α * Real.exp (-α * (s - t)))
          (K * Real.exp (-α * (s - t)) * D) s := by
        intro s
        have h1 : HasDerivAt (fun s => -α * (s - t)) (-α) s := by
          simpa using ((hasDerivAt_id s).sub_const t).const_mul (-α)
        refine ((h1.exp.const_mul (K * D / α)).const_sub _).congr_deriv ?_
        field_simp
      have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := t) (b := T)
        (HasDerivAt.continuousOn fun s hs0 => hf s (ht.trans hs0.1))
        (fun s hs0 => (hf s (ht.trans hs0.1)).hasDerivWithinAt) (ha := by
          rw [hgt]; simp) hB (fun s hs0 => by
          rw [hcomm, show t - s = -(s - t) by ring]
          exact (hu _ (by linarith [hs0.1]) _).trans
            (mul_le_mul_of_nonneg_left (hD s (ht.trans hs0.1)) (by positivity))) ⟨htT, le_rfl⟩
      have h2 : ‖Pu (exp ((t - T) • L) (d T))‖ ≤ K * Real.exp (-α * (T - t)) * M := by
        rw [hcomm, show t - T = -(T - t) by ring]
        exact (hu _ (by linarith) _).trans
          (mul_le_mul_of_nonneg_left (hM T (ht.trans htT)) (by positivity))
      have h3 := norm_sub_norm_le (Pu (d t)) (Pu (exp ((t - T) • L) (d T)))
      rw [norm_sub_rev] at h3
      have : 0 ≤ K * D / α * Real.exp (-α * (T - t)) := by positivity
      linarith
    have h1 : Tendsto (fun T : ℝ => -α * (T - t)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
        (tendsto_atTop_add_const_right _ _ tendsto_id)
    have hlim := (((Real.tendsto_exp_atBot.comp h1).const_mul K).mul_const M).add_const
      (K * D / α)
    rw [mul_zero, zero_mul, zero_add] at hlim
    exact ge_of_tendsto hlim ((eventually_ge_atTop t).mono hT)

/-- Two solutions of `u̇ = Lu + N(u)` that are bounded on `[0, ∞)` (`N` globally `ℓ`-Lipschitz,
`3Kℓ/α ≤ 1/2`) differ by at most `2K‖P_s(u(0) - v(0))‖`, and their unstable parts by at most
`(Kℓ/α)(2K)‖P_s(u(0) - v(0))‖`. In particular they are equal if `P_s u(0) = P_s v(0)`. -/
theorem lpConverse_diff (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) {u v : ℝ → Fin n → ℝ} {Mu Mv : ℝ}
    (hud : ∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t)
    (hvd : ∀ t, 0 ≤ t → HasDerivAt v (L (v t) + Nt (v t)) t)
    (hub : ∀ t, 0 ≤ t → ‖u t‖ ≤ Mu) (hvb : ∀ t, 0 ≤ t → ‖v t‖ ≤ Mv) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t - v t‖ ≤ 2 * K * ‖Ps (u 0 - v 0)‖ ∧
      ‖Pu (u t - v t)‖ ≤ K * ℓ / α * (2 * K) * ‖Ps (u 0 - v 0)‖ := by
  set c := K * ‖Ps (u 0 - v 0)‖
  have hdd : ∀ t, 0 ≤ t → HasDerivAt (fun t => u t - v t)
      (L (u t - v t) + (Nt (u t) - Nt (v t))) t := fun t ht => by
    refine ((hud t ht).sub (hvd t ht)).congr_deriv ?_
    rw [map_sub]; abel
  have hstep : ∀ M, (∀ t, 0 ≤ t → ‖u t - v t‖ ≤ M) → ∀ t, 0 ≤ t →
      ‖u t - v t‖ ≤ c + M / 2 ∧ ‖Pu (u t - v t)‖ ≤ K * (ℓ * M) / α := by
    intro M hM t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
    obtain ⟨h1, h2⟩ := lpConverse_step L Ps Pu hK hα hsum hPs2 hcomm hs hu hdd
      (D := ℓ * M) (fun t ht => by
        have := hN.dist_le_mul (u t) (v t)
        rw [dist_eq_norm, dist_eq_norm] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hM t ht) ℓ.2)) hM ht
    refine ⟨?_, h2⟩
    have h3 : ‖u t - v t‖ ≤ ‖Ps (u t - v t)‖ + ‖Pu (u t - v t)‖ := by
      conv_lhs => rw [← hsum (u t - v t)]
      exact norm_add_le _ _
    have h4 : K * Real.exp (-α * t) * ‖Ps (u 0 - v 0)‖ ≤ c := by
      have he : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have := norm_nonneg (Ps (u 0 - v 0))
      calc K * Real.exp (-α * t) * ‖Ps (u 0 - v 0)‖ ≤ K * 1 * ‖Ps (u 0 - v 0)‖ := by gcongr
        _ = c := by rw [mul_one]
    have h5 : K * (ℓ * M) / α = (3 * K * ℓ / α) * M / 3 := by ring
    have h6 : (3 * K * ℓ / α) * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hℓ hM0
    linarith
  have hiter : ∀ k : ℕ, ∀ t, 0 ≤ t → ‖u t - v t‖ ≤ 2 * c + (Mu + Mv) * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have hc : 0 ≤ c := by positivity
      have := norm_sub_le (u t) (v t)
      have := hub t ht
      have := hvb t ht
      rw [pow_zero]
      linarith
    | succ k ih =>
      intro t ht
      refine (hstep _ ih t ht).1.trans (le_of_eq ?_)
      ring
  have hfin : ∀ t, 0 ≤ t → ‖u t - v t‖ ≤ 2 * c := by
    intro t ht
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Mu + Mv)).const_add (2 * c)
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim fun k => hiter k t ht
  refine ⟨(hfin t ht).trans (le_of_eq (by ring)), ((hstep _ hfin t ht).2).trans (le_of_eq ?_)⟩
  simp only [c]
  ring

/-- Acemoglu, Theorem 7.19, MS p. 295, analytic core with its converse. Under the hypotheses of
`lyapunovPerron_stable` there is a graph map `h` (`h 0 = 0`, values in the range of `P_u`,
Lipschitz with constant `(Kℓ/α)(2K)‖P_s‖`, depending on `P_s v` only) such that
* from `e + h(e)`, `e = P_s e`, there is a solution of `u̇ = Lu + N(u)` on `[0, ∞)` with `u → 0`
  and `‖u(t)‖ ≤ 2K‖e‖`;
* (converse) every solution that is bounded on `[0, ∞)` satisfies
  `u(t) = P_s u(t) + h(P_s u(t))` for all `t ≥ 0`, and converges to `0`. -/
theorem lyapunovPerron_converse (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ (∀ v, Pu (h v) = h v) ∧ (∀ v, h (Ps v) = h v) ∧
      (∀ v w, ‖h v - h w‖ ≤ K * ℓ / α * (2 * K) * ‖Ps‖ * ‖v - w‖) ∧
      (∀ e, Ps e = e → ∃ u : ℝ → Fin n → ℝ, u 0 = e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * K * ‖e‖) ∧
      ∀ (u : ℝ → Fin n → ℝ) (M : ℝ), (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) →
        (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
        Tendsto u atTop (𝓝 0) ∧ ∀ t, 0 ≤ t → u t = Ps (u t) + h (Ps (u t)) := by
  obtain ⟨h, -, h0, hPuh, hsol⟩ := lyapunovPerron_stable L Ps Pu hK hα hsum hPs2 hPu2 hcomm hs hu
    hN hN0 hℓ
  have hPsh : ∀ v, Ps (h v) = 0 := fun v => by
    have := hsum (h v)
    rw [hPuh] at this
    simpa using this
  have hPuS : ∀ v, Pu (Ps v) = 0 := fun v => by
    have := hsum (Ps v)
    rw [hPs2] at this
    simpa using this
  -- a bounded solution is the constructed solution with the same stable part
  have key : ∀ (u : ℝ → Fin n → ℝ) (M : ℝ),
      (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) → (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
      Tendsto u atTop (𝓝 0) ∧ u 0 = Ps (u 0) + h (Ps (u 0)) := by
    intro u M hud hub
    obtain ⟨w, hw0, hwd, hwl, hwb⟩ := hsol (Ps (u 0)) (hPs2 _)
    have heq : ∀ t, 0 ≤ t → u t = w t := fun t ht => by
      have h1 := (lpConverse_diff L Ps Pu hK hα hsum hPs2 hcomm hs hu hN hℓ hud hwd hub hwb
        ht).1
      have h2 : Ps (u 0 - w 0) = 0 := by
        rw [map_sub, hw0, map_add, hPs2, hPsh, add_zero, sub_self]
      rw [h2, norm_zero, mul_zero] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    exact ⟨hwl.congr' ((eventually_ge_atTop 0).mono fun t ht => (heq t ht).symm),
      by rw [← hw0]; exact heq 0 le_rfl⟩
  refine ⟨fun v => h (Ps v), by simp only [map_zero, h0], fun v => hPuh _,
    fun v => by simp only [hPs2], fun v w => ?_, fun e he => by simpa only [he] using hsol e he,
    fun u M hud hub => ⟨(key u M hud hub).1, fun t ht => ?_⟩⟩
  · obtain ⟨x, hx0, hxd, -, hxb⟩ := hsol (Ps v) (hPs2 _)
    obtain ⟨y, hy0, hyd, -, hyb⟩ := hsol (Ps w) (hPs2 _)
    have h1 := (lpConverse_diff L Ps Pu hK hα hsum hPs2 hcomm hs hu hN hℓ hxd hyd hxb hyb
      le_rfl).2
    have e1 : Pu (x 0 - y 0) = h (Ps v) - h (Ps w) := by
      rw [hx0, hy0, map_sub, map_add, map_add, hPuS, hPuS, hPuh, hPuh, zero_add, zero_add]
    have e2 : Ps (x 0 - y 0) = Ps (v - w) := by
      rw [hx0, hy0, map_sub, map_add, map_add, hPs2, hPs2, hPsh, hPsh, add_zero, add_zero,
        map_sub]
    rw [e1, e2] at h1
    refine h1.trans ?_
    rw [mul_assoc _ ‖Ps‖]
    exact mul_le_mul_of_nonneg_left (Ps.le_opNorm _) (by positivity)
  · have h1 := (key (fun s => u (s + t)) M
      (fun s hs0 => (hud (s + t) (by linarith)).comp_add_const s t)
      (fun s hs0 => hub (s + t) (by linarith))).2
    simp only [zero_add] at h1
    simpa only [hPs2] using h1

end LyapunovPerronConverse

end Acemoglu.OptimalControl
