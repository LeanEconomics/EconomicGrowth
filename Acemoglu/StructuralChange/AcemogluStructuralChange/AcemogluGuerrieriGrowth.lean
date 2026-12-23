/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriStatic

/-!
# Acemoglu–Guerrieri: growth rates along equilibrium paths (Acemoglu §20.2.2, (20.58)–(20.62))

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 830–832.

* Limits of exponentially growing quantities: a function whose derivative tends to `c > 0` tends
  to `+∞` (`acemogluGuerrieri_tendsto_atTop_of_deriv`), to `−∞` if `c < 0`
  (`acemogluGuerrieri_tendsto_atBot_of_deriv`); a function that stays bounded and whose derivative
  converges has derivative limit `0` (`acemogluGuerrieri_deriv_limit_eq_zero`); so two positive
  quantities whose ratio stays bounded away from `0` and `∞` have the same asymptotic growth rate
  (`acemogluGuerrieri_growth_eq_of_ratio_bounded`).
* Proposition 20.9: (20.60) `equation_20_60`, (20.61) `equation_20_61` (log-differentiating
  (20.42)–(20.43)), `proposition_20_9`.
* (20.62): the growth rate of aggregate output is the weighted average of the sectoral rates
  (`equation_20_62`).
* Proposition 20.10: `g* = min{g₁*, g₂*}` if `ε < 1`, `max` if `ε > 1` (`proposition_20_10`),
  from the weight lemmas `acemogluGuerrieri_weighted_tendsto`.
* (20.46) asymptotically: if `Y₁/Y₂ → 0` then `κ → 1` when `ε < 1` and `κ → 0` when `ε > 1`
  (`acemogluGuerrieri_kappa_tendsto_one`, `acemogluGuerrieri_kappa_tendsto_zero`); with `κ → 1`,
  `λ → 1` and `σ_K → α₁` (`acemogluGuerrieri_lam_tendsto_one`, `acemogluGuerrieri_sigmaK_tendsto`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set AcemogluGuerrieri

section AcemogluGuerrieriGrowth

variable {E : AcemogluGuerrieri}

/-- A function whose derivative tends to `c > 0` tends to `+∞`. -/
theorem acemogluGuerrieri_tendsto_atTop_of_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto f atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (half_lt_self hc)))
  have hbound : ∀ t, T < t → f T + c / 2 * (t - T) ≤ f t := by
    intro t ht
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' ht
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have h1 := hT ξ hξ.1.le
    rw [hξe, lt_div_iff₀ (by linarith)] at h1
    linarith
  have hlin : Tendsto (fun t => f T + c / 2 * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (f T - c / 2 * T)
      (tendsto_id.const_mul_atTop (by linarith : 0 < c / 2))).congr fun t => by simp only [id]; ring
  exact tendsto_atTop_mono' _ (eventually_atTop.2 ⟨T + 1, fun t ht => hbound t (by linarith)⟩)
    hlin

/-- A function whose derivative tends to `c < 0` tends to `−∞`. -/
theorem acemogluGuerrieri_tendsto_atBot_of_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c)) (hc : c < 0) :
    Tendsto f atTop atBot := by
  have := acemogluGuerrieri_tendsto_atTop_of_deriv (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t => (hf t).neg) hlim.neg (by linarith)
  exact Filter.tendsto_neg_atTop_iff.1 this

/-- A function that stays bounded on a tail and whose derivative converges has derivative limit
zero. -/
theorem acemogluGuerrieri_deriv_limit_eq_zero {f f' : ℝ → ℝ} {c M : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c))
    (hbdd : ∀ᶠ t in atTop, |f t| ≤ M) : c = 0 := by
  by_contra hc
  rcases lt_or_gt_of_ne hc with h | h
  · have := (acemogluGuerrieri_tendsto_atBot_of_deriv hf hlim h).eventually
      (eventually_lt_atBot (-M))
    obtain ⟨t, h1, h2⟩ := (this.and hbdd).exists
    linarith [neg_abs_le (f t)]
  · have := (acemogluGuerrieri_tendsto_atTop_of_deriv hf hlim h).eventually
      (eventually_gt_atTop M)
    obtain ⟨t, h1, h2⟩ := (this.and hbdd).exists
    linarith [le_abs_self (f t)]

/-- If `f → L` and `f′` converges then `f′ → 0`. -/
theorem acemogluGuerrieri_deriv_limit_eq_zero_of_tendsto {f f' : ℝ → ℝ} {c L : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c))
    (hL : Tendsto f atTop (𝓝 L)) : c = 0 := by
  refine acemogluGuerrieri_deriv_limit_eq_zero (M := |L| + 1) hf hlim ?_
  have := hL.eventually (Metric.ball_mem_nhds L one_pos)
  filter_upwards [this] with t ht
  rw [Real.dist_eq] at ht
  have := abs_sub_abs_le_abs_sub (f t) L
  linarith

/-- The log-derivative of a positive path `X` with `Ẋ = gX`. -/
theorem acemogluGuerrieri_hasDerivAt_log_path {X g : ℝ → ℝ} (hX : ∀ t, 0 < X t)
    (hd : ∀ t, HasDerivAt X (g t * X t) t) (t : ℝ) : HasDerivAt (fun τ => log (X τ)) (g t) t := by
  have := (hd t).log (hX t).ne'
  refine this.congr_deriv ?_
  field_simp [(hX t).ne']

/-- Two positive quantities with converging growth rates whose ratio stays in `[m, M]` with
`m > 0` on a tail grow at the same asymptotic rate. -/
theorem acemogluGuerrieri_growth_eq_of_ratio_bounded {X Y gX gY : ℝ → ℝ} {a b m M : ℝ}
    (hX : ∀ t, 0 < X t) (hY : ∀ t, 0 < Y t) (hXd : ∀ t, HasDerivAt X (gX t * X t) t)
    (hYd : ∀ t, HasDerivAt Y (gY t * Y t) t) (ha : Tendsto gX atTop (𝓝 a))
    (hb : Tendsto gY atTop (𝓝 b)) (hm : 0 < m)
    (hbdd : ∀ᶠ t in atTop, m ≤ X t / Y t ∧ X t / Y t ≤ M) : a = b := by
  have hd : ∀ t, HasDerivAt (fun τ => log (X τ) - log (Y τ)) (gX t - gY t) t := fun t =>
    (acemogluGuerrieri_hasDerivAt_log_path hX hXd t).sub
      (acemogluGuerrieri_hasDerivAt_log_path hY hYd t)
  have := acemogluGuerrieri_deriv_limit_eq_zero (M := |log m| + |log M|) hd (ha.sub hb) ?_
  · linarith
  filter_upwards [hbdd] with t ⟨h1, h2⟩
  have hpos : 0 < X t / Y t := lt_of_lt_of_le hm h1
  rw [← log_div (hX t).ne' (hY t).ne', abs_le]
  constructor
  · have := log_le_log hm h1
    linarith [neg_abs_le (log m), abs_nonneg (log M)]
  · have := log_le_log hpos h2
    linarith [le_abs_self (log M), abs_nonneg (log m)]

/-- Acemoglu, (20.60), MS p. 831: log-differentiating (20.42),
`g/ε + ((ε−1)/ε)g₁ − n₁ = g/ε + ((ε−1)/ε)g₂ − n₂`. -/
theorem equation_20_60 (hv : E.Valid) {Y Y₁ Y₂ L₁ L₂ g g₁ g₂ n₁ n₂ : ℝ → ℝ} {t : ℝ}
    (hY : ∀ τ, 0 < Y τ) (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hL₁ : ∀ τ, 0 < L₁ τ)
    (hL₂ : ∀ τ, 0 < L₂ τ) (hYd : ∀ τ, HasDerivAt Y (g τ * Y τ) τ)
    (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ) (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ)
    (hL₁d : ∀ τ, HasDerivAt L₁ (n₁ τ * L₁ τ) τ) (hL₂d : ∀ τ, HasDerivAt L₂ (n₂ τ * L₂ τ) τ)
    (h42 : ∀ τ, E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / L₁ τ) =
      (1 - E.γ) * (1 - E.α₂) * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / L₂ τ)) :
    g t / E.ε + (E.ε - 1) / E.ε * g₁ t - n₁ t = g t / E.ε + (E.ε - 1) / E.ε * g₂ t - n₂ t := by
  have he := hv.ε_pos
  have ha1 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have ha2 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have lg : ∀ {X : ℝ → ℝ} {gX : ℝ → ℝ}, (∀ τ, 0 < X τ) → (∀ τ, HasDerivAt X (gX τ * X τ) τ) →
      HasDerivAt (fun τ => log (X τ)) (gX t) t :=
    fun hX hXd => acemogluGuerrieri_hasDerivAt_log_path hX hXd t
  have e : ∀ {c : ℝ} {Ys Ls : ℝ → ℝ}, 0 < c → (∀ τ, 0 < Ys τ) → (∀ τ, 0 < Ls τ) →
      (fun τ => log (c * (Y τ / Ys τ) ^ (1 / E.ε) * (Ys τ / Ls τ))) =
        fun τ => log c + 1 / E.ε * (log (Y τ) - log (Ys τ)) + (log (Ys τ) - log (Ls τ)) := by
    intro c Ys Ls hc hYs hLs
    funext τ
    have := hY τ; have := hYs τ; have := hLs τ
    rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
      log_rpow (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
  have d1 := (((lg hY hYd).sub (lg hY₁ hY₁d)).const_mul (1 / E.ε)).const_add
    (log (E.γ * (1 - E.α₁))) |>.add ((lg hY₁ hY₁d).sub (lg hL₁ hL₁d))
  have d2 := (((lg hY hYd).sub (lg hY₂ hY₂d)).const_mul (1 / E.ε)).const_add
    (log ((1 - E.γ) * (1 - E.α₂))) |>.add ((lg hY₂ hY₂d).sub (lg hL₂ hL₂d))
  have d1' : HasDerivAt (fun τ => log (E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / L₁ τ))) (1 / E.ε * (g t - g₁ t) + (g₁ t - n₁ t)) t := by
    rw [e (by positivity) hY₁ hL₁]; exact d1
  have d2' : HasDerivAt (fun τ => log (E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / L₁ τ))) (1 / E.ε * (g t - g₂ t) + (g₂ t - n₂ t)) t := by
    have hfun : (fun τ => log (E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / L₁ τ))) =
        fun τ => log ((1 - E.γ) * (1 - E.α₂) * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / L₂ τ)) :=
      funext fun τ => by rw [h42 τ]
    rw [hfun, e (by positivity) hY₂ hL₂]; exact d2
  have := d1'.unique d2'
  field_simp at this ⊢
  linarith

/-- Acemoglu, (20.61), MS p. 831: log-differentiating (20.43),
`g/ε + ((ε−1)/ε)g₁ − z₁ = g/ε + ((ε−1)/ε)g₂ − z₂`. -/
theorem equation_20_61 (hv : E.Valid) {Y Y₁ Y₂ K₁ K₂ g g₁ g₂ z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (hY : ∀ τ, 0 < Y τ) (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hK₁ : ∀ τ, 0 < K₁ τ)
    (hK₂ : ∀ τ, 0 < K₂ τ) (hYd : ∀ τ, HasDerivAt Y (g τ * Y τ) τ)
    (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ) (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ)
    (hK₁d : ∀ τ, HasDerivAt K₁ (z₁ τ * K₁ τ) τ) (hK₂d : ∀ τ, HasDerivAt K₂ (z₂ τ * K₂ τ) τ)
    (h43 : ∀ τ, E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / K₁ τ) =
      (1 - E.γ) * E.α₂ * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / K₂ τ)) :
    g t / E.ε + (E.ε - 1) / E.ε * g₁ t - z₁ t = g t / E.ε + (E.ε - 1) / E.ε * g₂ t - z₂ t := by
  have he := hv.ε_pos
  have ha1 := hv.α₁_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have lg : ∀ {X : ℝ → ℝ} {gX : ℝ → ℝ}, (∀ τ, 0 < X τ) → (∀ τ, HasDerivAt X (gX τ * X τ) τ) →
      HasDerivAt (fun τ => log (X τ)) (gX t) t :=
    fun hX hXd => acemogluGuerrieri_hasDerivAt_log_path hX hXd t
  have e : ∀ {c : ℝ} {Ys Ks : ℝ → ℝ}, 0 < c → (∀ τ, 0 < Ys τ) → (∀ τ, 0 < Ks τ) →
      (fun τ => log (c * (Y τ / Ys τ) ^ (1 / E.ε) * (Ys τ / Ks τ))) =
        fun τ => log c + 1 / E.ε * (log (Y τ) - log (Ys τ)) + (log (Ys τ) - log (Ks τ)) := by
    intro c Ys Ks hc hYs hKs
    funext τ
    have := hY τ; have := hYs τ; have := hKs τ
    rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
      log_rpow (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
  have d1 := (((lg hY hYd).sub (lg hY₁ hY₁d)).const_mul (1 / E.ε)).const_add
    (log (E.γ * E.α₁)) |>.add ((lg hY₁ hY₁d).sub (lg hK₁ hK₁d))
  have d2 := (((lg hY hYd).sub (lg hY₂ hY₂d)).const_mul (1 / E.ε)).const_add
    (log ((1 - E.γ) * E.α₂)) |>.add ((lg hY₂ hY₂d).sub (lg hK₂ hK₂d))
  have d1' : HasDerivAt (fun τ => log (E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / K₁ τ))) (1 / E.ε * (g t - g₁ t) + (g₁ t - z₁ t)) t := by
    rw [e (by positivity) hY₁ hK₁]; exact d1
  have d2' : HasDerivAt (fun τ => log (E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / K₁ τ))) (1 / E.ε * (g t - g₂ t) + (g₂ t - z₂ t)) t := by
    have hfun : (fun τ => log (E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / K₁ τ))) =
        fun τ => log ((1 - E.γ) * E.α₂ * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / K₂ τ)) :=
      funext fun τ => by rw [h43 τ]
    rw [hfun, e (by positivity) hY₂ hK₂]; exact d2
  have := d1'.unique d2'
  field_simp at this ⊢
  linarith

/-- Acemoglu, Proposition 20.9, MS p. 831: along an equilibrium path,
`n₁ − n₂ = z₁ − z₂ = (ε − 1)(g₁ − g₂)/ε`; hence if `ε < 1`, `n₁ > n₂ ⇔ z₁ > z₂ ⇔ g₁ < g₂` (and
likewise for `=`), and if `ε > 1`, `n₁ > n₂ ⇔ z₁ > z₂ ⇔ g₁ > g₂`. -/
theorem proposition_20_9 (hv : E.Valid) {Y Y₁ Y₂ L₁ L₂ K₁ K₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ → ℝ}
    {t : ℝ} (hY : ∀ τ, 0 < Y τ) (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ)
    (hL₁ : ∀ τ, 0 < L₁ τ) (hL₂ : ∀ τ, 0 < L₂ τ) (hK₁ : ∀ τ, 0 < K₁ τ) (hK₂ : ∀ τ, 0 < K₂ τ)
    (hYd : ∀ τ, HasDerivAt Y (g τ * Y τ) τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (hL₁d : ∀ τ, HasDerivAt L₁ (n₁ τ * L₁ τ) τ)
    (hL₂d : ∀ τ, HasDerivAt L₂ (n₂ τ * L₂ τ) τ) (hK₁d : ∀ τ, HasDerivAt K₁ (z₁ τ * K₁ τ) τ)
    (hK₂d : ∀ τ, HasDerivAt K₂ (z₂ τ * K₂ τ) τ)
    (h42 : ∀ τ, E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / L₁ τ) =
      (1 - E.γ) * (1 - E.α₂) * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / L₂ τ))
    (h43 : ∀ τ, E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / K₁ τ) =
      (1 - E.γ) * E.α₂ * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / K₂ τ)) :
    n₁ t - n₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε ∧
      z₁ t - z₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε ∧
      (E.ε < 1 → ((n₂ t < n₁ t ↔ z₂ t < z₁ t) ∧ (z₂ t < z₁ t ↔ g₁ t < g₂ t)) ∧
        ((n₁ t = n₂ t ↔ z₁ t = z₂ t) ∧ (z₁ t = z₂ t ↔ g₁ t = g₂ t))) ∧
      (1 < E.ε → ((n₂ t < n₁ t ↔ z₂ t < z₁ t) ∧ (z₂ t < z₁ t ↔ g₂ t < g₁ t)) ∧
        ((n₁ t = n₂ t ↔ z₁ t = z₂ t) ∧ (z₁ t = z₂ t ↔ g₁ t = g₂ t))) := by
  have he := hv.ε_pos
  have h60 := equation_20_60 (t := t) hv hY hY₁ hY₂ hL₁ hL₂ hYd hY₁d hY₂d hL₁d hL₂d h42
  have h61 := equation_20_61 (t := t) hv hY hY₁ hY₂ hK₁ hK₂ hYd hY₁d hY₂d hK₁d hK₂d h43
  have e1 : n₁ t - n₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε := by
    field_simp at h60 ⊢; linarith
  have e2 : z₁ t - z₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε := by
    field_simp at h61 ⊢; linarith
  have hnz : n₁ t - n₂ t = z₁ t - z₂ t := by rw [e1, e2]
  refine ⟨e1, e2, fun hlt => ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun hgt => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · constructor <;> intro h <;> linarith
  · rw [← sub_pos, e2, div_pos_iff_of_pos_right he]
    constructor
    · intro h; by_contra hc; have hc := not_lt.mp hc; nlinarith
    · intro h; nlinarith
  · constructor <;> intro h <;> linarith
  · rw [← sub_eq_zero, e2, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h) <;> [linarith; exact h; linarith]
    · intro h; exact Or.inl (Or.inr h)
  · constructor <;> intro h <;> linarith
  · rw [← sub_pos, e2, div_pos_iff_of_pos_right he]
    constructor
    · intro h; by_contra hc; have hc := not_lt.mp hc; nlinarith
    · intro h; nlinarith
  · constructor <;> intro h <;> linarith
  · rw [← sub_eq_zero, e2, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h) <;> [linarith; exact h; linarith]
    · intro h; exact Or.inl (Or.inr h)

/-- The weight `w = γY₁^{(ε−1)/ε}/(γY₁^{(ε−1)/ε} + (1−γ)Y₂^{(ε−1)/ε})` of sector 1 in (20.62). -/
noncomputable def AcemogluGuerrieri.weight (E : AcemogluGuerrieri) (y₁ y₂ : ℝ) : ℝ :=
  E.γ * y₁ ^ ((E.ε - 1) / E.ε) /
    (E.γ * y₁ ^ ((E.ε - 1) / E.ε) + (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε))

/-- Acemoglu, (20.62), MS p. 832: `Ẏ/Y = w g₁ + (1 − w) g₂` with the weight
`w = γY₁^{(ε−1)/ε}/(γY₁^{(ε−1)/ε} + (1−γ)Y₂^{(ε−1)/ε})` (`ε ≠ 1`). -/
theorem equation_20_62 (hv : E.Valid) (hε : E.ε ≠ 1) {Y₁ Y₂ g₁ g₂ : ℝ → ℝ}
    (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (t : ℝ) :
    HasDerivAt (fun τ => E.cesOutput (Y₁ τ) (Y₂ τ))
      ((E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t) *
        E.cesOutput (Y₁ t) (Y₂ t)) t := by
  have he := hv.ε_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  set r := (E.ε - 1) / E.ε with hr
  have p1 := hY₁ t; have p2 := hY₂ t
  have hS := acemogluGuerrieri_S_pos hv p1 p2
  have d1 := ((hY₁d t).rpow_const (p := r) (Or.inl p1.ne')).const_mul E.γ
  have d2 := ((hY₂d t).rpow_const (p := r) (Or.inl p2.ne')).const_mul (1 - E.γ)
  have dS := (d1.add d2).rpow_const (p := E.ε / (E.ε - 1)) (Or.inl hS.ne')
  unfold cesOutput
  refine dS.congr_deriv ?_
  unfold weight
  rw [← hr]
  set a := Y₁ t ^ r
  set b := Y₂ t ^ r
  have ha : Y₁ t ^ (r - 1) = a / Y₁ t := rpow_sub_one p1.ne' r
  have hb : Y₂ t ^ (r - 1) = b / Y₂ t := rpow_sub_one p2.ne' r
  have hSp : (E.γ * a + (1 - E.γ) * b) ^ (E.ε / (E.ε - 1) - 1) =
      (E.γ * a + (1 - E.γ) * b) ^ (E.ε / (E.ε - 1)) / (E.γ * a + (1 - E.γ) * b) :=
    rpow_sub_one hS.ne' _
  rw [ha, hb]
  simp only [Pi.add_apply]
  rw [hSp]
  have hrp : r * (E.ε / (E.ε - 1)) = 1 := by rw [hr]; field_simp
  set P := (E.γ * a + (1 - E.γ) * b) ^ (E.ε / (E.ε - 1))
  calc _ = (E.γ * g₁ t * a + (1 - E.γ) * g₂ t * b) * (r * (E.ε / (E.ε - 1))) * P /
        (E.γ * a + (1 - E.γ) * b) := by field_simp
    _ = _ := by rw [hrp]; field_simp; ring

/-- The sector-1 weight tends to `1` when `r(g₂* − g₁*) < 0` and to `0` when
`r(g₂* − g₁*) > 0`, `r = (ε−1)/ε`. -/
theorem acemogluGuerrieri_weight_tendsto (hv : E.Valid) {Y₁ Y₂ g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (ha : Tendsto g₁ atTop (𝓝 a))
    (hb : Tendsto g₂ atTop (𝓝 b)) :
    ((E.ε - 1) / E.ε * (b - a) < 0 →
        Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 1)) ∧
      (0 < (E.ε - 1) / E.ε * (b - a) →
        Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 0)) := by
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  set r := (E.ε - 1) / E.ε
  set ρ : ℝ → ℝ := fun t => (1 - E.γ) * Y₂ t ^ r / (E.γ * Y₁ t ^ r) with hρ
  have hρpos : ∀ t, 0 < ρ t := fun t => by
    have := hY₁ t; have := hY₂ t; simp only [hρ]; positivity
  have hw : ∀ t, E.weight (Y₁ t) (Y₂ t) = (1 + ρ t)⁻¹ := fun t => by
    have := hY₁ t; have := hY₂ t
    unfold weight; simp only [hρ]
    rw [show (E.ε - 1) / E.ε = r from rfl]
    field_simp
  have hlog : ∀ t, HasDerivAt (fun τ => log (ρ τ)) (r * (g₂ t - g₁ t)) t := by
    intro t
    have e : (fun τ => log (ρ τ)) = fun τ => log ((1 - E.γ) / E.γ) + r * (log (Y₂ τ) - log (Y₁ τ))
        := by
      funext τ
      have := hY₁ τ; have := hY₂ τ
      simp only [hρ]
      rw [log_div (by positivity) (by positivity), log_mul hγ1.ne' (by positivity),
        log_mul hγ.ne' (by positivity), log_rpow (by positivity), log_rpow (by positivity),
        log_div hγ1.ne' hγ.ne']
      ring
    rw [e]
    exact (((acemogluGuerrieri_hasDerivAt_log_path hY₂ hY₂d t).sub
      (acemogluGuerrieri_hasDerivAt_log_path hY₁ hY₁d t)).const_mul r).const_add _
  have hlim : Tendsto (fun t => r * (g₂ t - g₁ t)) atTop (𝓝 (r * (b - a))) :=
    (hb.sub ha).const_mul r
  constructor
  · intro hneg
    have h1 := acemogluGuerrieri_tendsto_atBot_of_deriv hlog hlim hneg
    have h2 : Tendsto ρ atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp h1
      refine this.congr fun t => ?_
      simp only [Function.comp_apply, exp_log (hρpos t)]
    have h3 : Tendsto (fun t => (1 + ρ t)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      ((h2.const_add 1).inv₀ (by norm_num))
    rw [add_zero, inv_one] at h3
    exact h3.congr fun t => (hw t).symm
  · intro hpos
    have h1 := acemogluGuerrieri_tendsto_atTop_of_deriv hlog hlim hpos
    have h2 : Tendsto ρ atTop atTop := by
      have := tendsto_exp_atTop.comp h1
      refine this.congr fun t => ?_
      simp only [Function.comp_apply, exp_log (hρpos t)]
    have h3 := (tendsto_atTop_add_const_left atTop 1 h2).inv_tendsto_atTop
    exact h3.congr fun t => (hw t).symm

/-- A weighted average `w g₁ + (1 − w) g₂` with `w ∈ [0,1]` converges to the common limit when
`g₁* = g₂*`. -/
theorem acemogluGuerrieri_weighted_tendsto_eq {w g₁ g₂ : ℝ → ℝ} {a : ℝ}
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (h1 : Tendsto g₁ atTop (𝓝 a)) (h2 : Tendsto g₂ atTop (𝓝 a)) :
    Tendsto (fun t => w t * g₁ t + (1 - w t) * g₂ t) atTop (𝓝 a) := by
  have hz : Tendsto (fun t => |g₁ t - a| + |g₂ t - a|) atTop (𝓝 0) := by
    have := ((h1.sub_const a).abs).add ((h2.sub_const a).abs)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hz
  obtain ⟨w0, w1⟩ := hw t
  rw [Real.norm_eq_abs]
  have e : w t * g₁ t + (1 - w t) * g₂ t - a = w t * (g₁ t - a) + (1 - w t) * (g₂ t - a) := by
    ring
  rw [e]
  calc |w t * (g₁ t - a) + (1 - w t) * (g₂ t - a)|
      ≤ |w t * (g₁ t - a)| + |(1 - w t) * (g₂ t - a)| := abs_add_le _ _
    _ = w t * |g₁ t - a| + (1 - w t) * |g₂ t - a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by linarith : 0 ≤ 1 - w t)]
    _ ≤ |g₁ t - a| + |g₂ t - a| := by
      nlinarith [abs_nonneg (g₁ t - a), abs_nonneg (g₂ t - a)]

theorem acemogluGuerrieri_weight_mem (hv : E.Valid) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) :
    0 ≤ E.weight y₁ y₂ ∧ E.weight y₁ y₂ ≤ 1 := by
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have hS := acemogluGuerrieri_S_pos hv h1 h2
  unfold weight
  constructor
  · positivity
  · rw [div_le_one hS]
    have : 0 < (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε) := by positivity
    linarith

/-- Acemoglu, Proposition 20.10, MS p. 831: if the sectoral growth rates converge to `g₁*`,
`g₂*`, the growth rate of aggregate output converges to `min{g₁*, g₂*}` when `ε < 1` and to
`max{g₁*, g₂*}` when `ε > 1`. -/
theorem proposition_20_10 (hv : E.Valid) {Y₁ Y₂ g₁ g₂ g : ℝ → ℝ} {a b : ℝ}
    (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (ha : Tendsto g₁ atTop (𝓝 a))
    (hb : Tendsto g₂ atTop (𝓝 b))
    (hY : ∀ τ, HasDerivAt (fun s => E.cesOutput (Y₁ s) (Y₂ s))
      (g τ * E.cesOutput (Y₁ τ) (Y₂ τ)) τ) :
    (E.ε < 1 → Tendsto g atTop (𝓝 (min a b))) ∧ (1 < E.ε → Tendsto g atTop (𝓝 (max a b))) := by
  have he := hv.ε_pos
  have hg : E.ε ≠ 1 → ∀ t,
      g t = E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t := by
    intro hne t
    have h1 := (hY t).unique (equation_20_62 hv hne hY₁ hY₂ hY₁d hY₂d t)
    have hpos := acemogluGuerrieri_cesOutput_pos hv (hY₁ t) (hY₂ t)
    exact mul_right_cancel₀ hpos.ne' h1
  obtain ⟨hw1, hw0⟩ := acemogluGuerrieri_weight_tendsto hv hY₁ hY₂ hY₁d hY₂d ha hb
  have hmem := fun t => acemogluGuerrieri_weight_mem hv (hY₁ t) (hY₂ t)
  have lim1 : Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 1) →
      Tendsto (fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t)
        atTop (𝓝 a) := fun h => by
    have := (h.mul ha).add (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul hb)
    simpa using this
  have lim0 : Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 0) →
      Tendsto (fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t)
        atTop (𝓝 b) := fun h => by
    have := (h.mul ha).add (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul hb)
    simpa using this
  constructor
  · intro hlt
    have hr : (E.ε - 1) / E.ε < 0 := div_neg_of_neg_of_pos (by linarith) he
    have hg' := hg (by linarith)
    rw [show g = fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t
      from funext hg']
    rcases lt_trichotomy a b with h | h | h
    · rw [min_eq_left h.le]; exact lim1 (hw1 (mul_neg_of_neg_of_pos hr (by linarith)))
    · subst h; rw [min_self]
      exact acemogluGuerrieri_weighted_tendsto_eq hmem ha hb
    · rw [min_eq_right h.le]; exact lim0 (hw0 (mul_pos_of_neg_of_neg hr (by linarith)))
  · intro hgt
    have hr : 0 < (E.ε - 1) / E.ε := div_pos (by linarith) he
    have hg' := hg (by linarith)
    rw [show g = fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t
      from funext hg']
    rcases lt_trichotomy a b with h | h | h
    · rw [max_eq_right h.le]; exact lim0 (hw0 (mul_pos hr (by linarith)))
    · subst h; rw [max_self]
      exact acemogluGuerrieri_weighted_tendsto_eq hmem ha hb
    · rw [max_eq_left h.le]; exact lim1 (hw1 (mul_neg_of_pos_of_neg hr (by linarith)))

/-- `β = (1 − ε)/ε > 0` iff `ε < 1`. -/
theorem acemogluGuerrieri_β_pos_iff (hv : E.Valid) : 0 < E.β ↔ E.ε < 1 := by
  unfold β; rw [div_pos_iff_of_pos_right hv.ε_pos, sub_pos]

theorem acemogluGuerrieri_β_neg_iff (hv : E.Valid) : E.β < 0 ↔ 1 < E.ε := by
  unfold β; rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith [hv.ε_pos]
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hv.ε_pos⟩

/-- (20.46) asymptotically: if `log(Y₁/Y₂) → −∞`, then `κ → 1` when `ε < 1` (`β > 0`) and
`κ → 0` when `ε > 1` (`β < 0`). (The proof of Proposition 20.11 says "`ε > 1`" where `κ* = 1`
needs `ε < 1`.) -/
theorem acemogluGuerrieri_kappa_tendsto (hv : E.Valid) {κ X : ℝ → ℝ} (hX : ∀ t, 0 < X t)
    (hκ : ∀ t, κ t = (1 + E.B * X t ^ E.β)⁻¹)
    (hlog : Tendsto (fun t => log (X t)) atTop atBot) :
    (0 < E.β → Tendsto κ atTop (𝓝 1)) ∧ (E.β < 0 → Tendsto κ atTop (𝓝 0)) := by
  have hB := acemogluGuerrieri_B_pos hv
  have hrp : ∀ t, X t ^ E.β = exp (E.β * log (X t)) := fun t => by
    rw [rpow_def_of_pos (hX t), mul_comm]
  constructor
  · intro hβ
    have h1 : Tendsto (fun t => X t ^ E.β) atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp (hlog.const_mul_atBot hβ)
      exact this.congr fun t => (hrp t).symm
    have h2 := ((h1.const_mul E.B).const_add 1).inv₀ (by norm_num)
    rw [mul_zero, add_zero, inv_one] at h2
    exact h2.congr fun t => (hκ t).symm
  · intro hβ
    have h1 : Tendsto (fun t => X t ^ E.β) atTop atTop := by
      have := tendsto_exp_atTop.comp (hlog.const_mul_atBot_of_neg hβ)
      exact this.congr fun t => (hrp t).symm
    have h2 := (tendsto_atTop_add_const_left atTop 1 (h1.const_mul_atTop hB)).inv_tendsto_atTop
    exact h2.congr fun t => (hκ t).symm

/-- With `κ → 1`, `λ → 1` ((20.47)): `λ* = κ* = 1` (MS p. 833). -/
theorem acemogluGuerrieri_lam_tendsto_one {κ : ℝ → ℝ} (hκ : Tendsto κ atTop (𝓝 1)) :
    Tendsto (fun t => E.lam (κ t)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => (1 - κ t) / κ t) atTop (𝓝 ((1 - 1) / 1)) :=
    (tendsto_const_nhds.sub hκ).div hκ one_ne_zero
  have h2 := ((h1.const_mul E.c).const_add 1).inv₀ (by norm_num)
  simpa [lam] using h2

/-- With `κ → 0`, `λ → 0` ((20.47)). -/
theorem acemogluGuerrieri_lam_tendsto_zero (hv : E.Valid) {κ : ℝ → ℝ} (hκ0 : ∀ t, 0 < κ t)
    (hκ : Tendsto κ atTop (𝓝 0)) : Tendsto (fun t => E.lam (κ t)) atTop (𝓝 0) := by
  have hc := acemogluGuerrieri_c_pos hv
  have e : ∀ t, E.lam (κ t) = κ t / (κ t + E.c * (1 - κ t)) := fun t => by
    have := hκ0 t
    unfold lam; field_simp
  have hd : Tendsto (fun t => κ t + E.c * (1 - κ t)) atTop (𝓝 (0 + E.c * (1 - 0))) :=
    hκ.add ((tendsto_const_nhds.sub hκ).const_mul E.c)
  have h := hκ.div hd (by simp [hc.ne'])
  simp only [zero_add, sub_zero, mul_one, zero_div] at h
  exact h.congr fun t => (e t).symm

/-- `α₁ < σ_K(κ) < α₂` for `κ ∈ (0,1)`. -/
theorem acemogluGuerrieri_sigmaK_bounds (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    E.α₁ < E.sigmaK κ ∧ E.sigmaK κ < E.α₂ := by
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos
  have hk : 0 < 1 - κ := by linarith
  have hM : 0 < E.α₁ * (1 - κ) + E.α₂ * κ := by nlinarith
  have hlt : E.α₁ * (1 - κ) + E.α₂ * κ < E.α₂ := by nlinarith [mul_lt_mul_of_pos_right ha hk]
  have hgt : E.α₁ < E.α₁ * (1 - κ) + E.α₂ * κ := by nlinarith [mul_lt_mul_of_pos_right ha h0]
  have ha2 : 0 < E.α₂ := by linarith
  unfold sigmaK
  constructor
  · rw [lt_div_iff₀ hM]; nlinarith [mul_lt_mul_of_pos_left hlt ha1]
  · rw [div_lt_iff₀ hM]; nlinarith [mul_lt_mul_of_pos_left hgt ha2]

/-- With `κ → 1`, `σ_K → α₁`: the asymptotic capital share is that of the dominant sector,
`σ_K* = α₁` (MS p. 835). -/
theorem acemogluGuerrieri_sigmaK_tendsto (hv : E.Valid) {κ : ℝ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) : Tendsto (fun t => E.sigmaK (κ t)) atTop (𝓝 E.α₁) := by
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have hd : Tendsto (fun t => E.α₁ * (1 - κ t) + E.α₂ * κ t) atTop
      (𝓝 (E.α₁ * (1 - 1) + E.α₂ * 1)) :=
    ((tendsto_const_nhds.sub hκ).const_mul E.α₁).add (hκ.const_mul E.α₂)
  have h := (tendsto_const_nhds (x := E.α₁ * E.α₂)).div hd (by simp [ha2.ne'])
  have e : E.α₁ * E.α₂ / (E.α₁ * (1 - 1) + E.α₂ * 1) = E.α₁ := by
    rw [sub_self, mul_zero, zero_add, mul_one, mul_div_assoc, div_self ha2.ne', mul_one]
  rw [e] at h
  exact h.congr fun t => rfl

/-- With `κ → 0`, `σ_K → α₂`: when sector 2 dominates, `σ_K* = α₂` (MS p. 835). -/
theorem acemogluGuerrieri_sigmaK_tendsto_zero (hv : E.Valid) {κ : ℝ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) : Tendsto (fun t => E.sigmaK (κ t)) atTop (𝓝 E.α₂) := by
  have ha1 := hv.α₁_pos
  have hd : Tendsto (fun t => E.α₁ * (1 - κ t) + E.α₂ * κ t) atTop
      (𝓝 (E.α₁ * (1 - 0) + E.α₂ * 0)) :=
    ((tendsto_const_nhds.sub hκ).const_mul E.α₁).add (hκ.const_mul E.α₂)
  have h := (tendsto_const_nhds (x := E.α₁ * E.α₂)).div hd (by simp [ha1.ne'])
  have e : E.α₁ * E.α₂ / (E.α₁ * (1 - 0) + E.α₂ * 0) = E.α₂ := by
    rw [sub_zero, mul_zero, add_zero, mul_one, mul_comm, mul_div_assoc, div_self ha1.ne',
      mul_one]
  rw [e] at h
  exact h.congr fun t => rfl

end AcemogluGuerrieriGrowth

end Acemoglu.StructuralChange
