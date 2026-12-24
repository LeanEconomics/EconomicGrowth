/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriOptimality

/-!
# Acemoglu–Guerrieri: Proposition 20.11 for equilibria on `[0, ∞)`

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 20.11, MS p. 833, and Exercise
20.15, MS p. 846. The book defines a constant growth path as an equilibrium along which `ċ/c`
converges (MS p. 832). From this alone, on `[0, ∞)`, all conclusions of the proposition follow.

* `acemogluGuerrieri_kappa_tendsto_one`: under (20.64) and a convergent interest rate, `κ → 1`.
  The reason is `acemogluGuerrieri_kappa_state`: at a given interest rate `κ` depends only on
  `log A₂ − ((1−α₂)/(1−α₁)) log A₁`, which is a linear function of time.
* `acemogluGuerrieri_interest_limit_pos`: the limiting interest rate is positive when
  `n + a₁/(1−α₁) > 0`.
* `acemogluGuerrieri_cgp_tendsto_restPoint`: `g_c* = a₁/(1−α₁)`, `r* = ρ + θa₁/(1−α₁)` and the
  detrended variables converge to the rest point of (20.80) (with `acemogluGuerrieri_ratio_limit`
  for the unstable consumption–capital ratio, and the transversality condition).
* `proposition_20_11_halfline`: all the limits of the proposition
  (`AcemogluGuerrieriCGPLimits`). `proposition_20_11` assumed in addition that the sectoral growth
  rates converge and that `ρ + θg_c* > 0`, and used paths on all of `ℝ`.
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set
open AcemogluGuerrieri

section AcemogluGuerrieriCGPAsymptotics

/-! ### Scalar tools on half-lines -/

/-- A function whose derivative is at most `−m < 0` on a half-line tends to `−∞`. -/
theorem acemogluGuerrieri_atBot_of_deriv_le {f f' : ℝ → ℝ} {T m : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (hle : ∀ t, T ≤ t → f' t ≤ -m) (hm : 0 < m) :
    Tendsto f atTop atBot := by
  have hb : ∀ t, T < t → f t ≤ f T + -m * (t - T) := by
    intro t ht
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' ht
      (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt) (fun x hx => hf x hx.1.le)
    have h1 := hle ξ hξ.1.le
    rw [hξe, div_le_iff₀ (by linarith)] at h1
    linarith
  have hlin : Tendsto (fun t => f T + -m * (t - T)) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ => -m * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact (tendsto_atBot_add_const_right _ (f T + m * T) h1).congr fun t => by ring
  exact tendsto_atBot_mono' _ (eventually_atTop.2 ⟨T + 1, fun t ht => hb t (by linarith)⟩) hlin

/-- If `f` converges and `f'` (on a half-line) converges to `c`, then `c = 0`. -/
theorem acemogluGuerrieri_deriv_limit_zero {f f' : ℝ → ℝ} {c l T : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (hf' : Tendsto f' atTop (𝓝 c))
    (hl : Tendsto f atTop (𝓝 l)) : c = 0 := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exfalso
    obtain ⟨T₀, hT⟩ := eventually_atTop.1 (hf'.eventually (gt_mem_nhds (by linarith :
      c < -(-c / 2))))
    exact not_tendsto_nhds_of_tendsto_atBot (acemogluGuerrieri_atBot_of_deriv_le (T := max T T₀)
      (fun t ht => hf t ((le_max_left _ _).trans ht))
      (fun t ht => (hT t ((le_max_right _ _).trans ht)).le) (by linarith)) l hl
  · exact hc
  · exfalso
    obtain ⟨T₀, hT⟩ := eventually_atTop.1 (hf'.eventually (lt_mem_nhds (by linarith :
      c / 2 < c)))
    exact not_tendsto_nhds_of_tendsto_atBot (acemogluGuerrieri_atBot_of_deriv_le (T := max T T₀)
      (m := c / 2) (fun t ht => (hf t ((le_max_left _ _).trans ht)).neg)
      (fun t ht => neg_le_neg (hT t ((le_max_right _ _).trans ht)).le) (by linarith)) (-l) hl.neg

/-- The unstable scalar equation behind the consumption–capital ratio. Let `q > 0` solve
`q̇ = q(q − b(t))` with `b → b*`, and let a convergent `v` satisfy `v̇ = s(t) − q`, `s → s*`. Then
`q → s*`, and `s* = 0` or `s* = b*`. (If `q` were ever above `b*` by a margin it would explode
and `v` would tend to `−∞`; if ever below by a margin, `q → 0`.) -/
theorem acemogluGuerrieri_ratio_limit {q b v s : ℝ → ℝ} {bs ss vs : ℝ}
    (pq : ∀ t, 0 ≤ t → 0 < q t) (dq : ∀ t, 0 ≤ t → HasDerivAt q (q t * (q t - b t)) t)
    (lb : Tendsto b atTop (𝓝 bs)) (dv : ∀ t, 0 ≤ t → HasDerivAt v (s t - q t) t)
    (ls : Tendsto s atTop (𝓝 ss)) (lv : Tendsto v atTop (𝓝 vs)) :
    Tendsto q atTop (𝓝 ss) ∧ (ss = 0 ∨ ss = bs) := by
  have dlog : ∀ t, 0 ≤ t → HasDerivAt (fun τ => log (q τ)) (q t - b t) t := fun t ht =>
    ((dq t ht).log (pq t ht).ne').congr_deriv (by have := (pq t ht).ne'; field_simp)
  -- upper side
  have up : ∀ δ > 0, ∀ᶠ t in atTop, q t < bs + δ := by
    intro δ hδ
    by_contra hc
    rw [not_eventually] at hc
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((lb.eventually (gt_mem_nhds (by linarith :
      bs < bs + δ / 2))).and (ls.eventually (gt_mem_nhds (by linarith : ss < ss + 1))))
    obtain ⟨t1, ht1, hq1⟩ := (frequently_atTop.1 hc) (max T 0)
    have h1T : T ≤ t1 := (le_max_left _ _).trans ht1
    have h10 : 0 ≤ t1 := (le_max_right _ _).trans ht1
    have stay : ∀ t, t1 ≤ t → bs + δ ≤ q t := by
      intro t ht
      have := image_le_of_deriv_right_lt_deriv_boundary (f := fun τ => -q τ)
        (f' := fun τ => -(q τ * (q τ - b τ))) (a := t1) (b := t) (B := fun _ => -(bs + δ))
        (B' := fun _ => 0)
        (fun x hx => (dq x (h10.trans hx.1)).neg.continuousAt.continuousWithinAt)
        (fun x hx => (dq x (h10.trans hx.1)).neg.hasDerivWithinAt)
        (neg_le_neg (not_lt.1 hq1)) (fun x => hasDerivAt_const x _)
        (fun x hx he => by
          have e : q x = bs + δ := neg_injective he
          have h2 := (hT x (h1T.trans hx.1)).1
          have h3 := pq x (h10.trans hx.1)
          have : 0 < q x * (q x - b x) := mul_pos h3 (by linarith)
          linarith) ⟨ht, le_rfl⟩
      linarith
    have hqinf : Tendsto (fun τ => -log (q τ)) atTop atBot :=
      acemogluGuerrieri_atBot_of_deriv_le (T := t1) (m := δ / 2)
        (fun t ht => (dlog t (h10.trans ht)).neg) (fun t ht => by
          have := stay t ht; have := (hT t (h1T.trans ht)).1; linarith) (by linarith)
    have hqinf' : Tendsto (fun τ => log (q τ)) atTop atTop := tendsto_neg_atBot_iff.1 hqinf
    obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hqinf'.eventually_ge_atTop (ss + 2))
    refine not_tendsto_nhds_of_tendsto_atBot (acemogluGuerrieri_atBot_of_deriv_le
      (T := max t1 T2) (m := 1) (fun t ht => dv t (h10.trans ((le_max_left _ _).trans ht)))
      (fun t ht => ?_) one_pos) vs lv
    have e1 := hT2 t ((le_max_right _ _).trans ht)
    have e2 := log_le_sub_one_of_pos (pq t (h10.trans ((le_max_left _ _).trans ht)))
    have e3 := (hT t (h1T.trans ((le_max_left _ _).trans ht))).2
    linarith
  -- lower side
  have down : (Tendsto q atTop (𝓝 0)) ∨ ∀ δ > 0, ∀ᶠ t in atTop, bs - δ < q t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hn, δ, hδ, hc⟩ := hcon
    apply hn
    obtain ⟨T, hT⟩ := eventually_atTop.1 (lb.eventually (lt_mem_nhds (by linarith :
      bs - δ / 2 < bs)))
    obtain ⟨t1, ht1, hq1⟩ := (frequently_atTop.1 hc) (max T 0)
    have h1T : T ≤ t1 := (le_max_left _ _).trans ht1
    have h10 : 0 ≤ t1 := (le_max_right _ _).trans ht1
    have stay : ∀ t, t1 ≤ t → q t ≤ bs - δ := by
      intro t ht
      exact image_le_of_deriv_right_lt_deriv_boundary (f := q)
        (f' := fun τ => q τ * (q τ - b τ)) (a := t1) (b := t) (B := fun _ => bs - δ)
        (B' := fun _ => 0)
        (fun x hx => (dq x (h10.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (dq x (h10.trans hx.1)).hasDerivWithinAt)
        hq1 (fun x => hasDerivAt_const x _)
        (fun x hx he => by
          have he : q x = bs - δ := he
          have h2 := hT x (h1T.trans hx.1)
          exact mul_neg_of_pos_of_neg (pq x (h10.trans hx.1)) (by linarith)) ⟨ht, le_rfl⟩
    have hq0 : Tendsto (fun τ => log (q τ)) atTop atBot :=
      acemogluGuerrieri_atBot_of_deriv_le (T := t1) (m := δ / 2)
        (fun t ht => dlog t (h10.trans ht)) (fun t ht => by
          have := stay t ht; have := hT t (h1T.trans ht); linarith) (by linarith)
    refine (tendsto_exp_atBot.comp hq0).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using exp_log (pq t ht)
  have fin : ∀ l, Tendsto q atTop (𝓝 l) → l = ss := fun l hl => by
    have := acemogluGuerrieri_deriv_limit_zero dv (ls.sub hl) lv
    linarith
  rcases down with h | h
  · have := fin 0 h
    exact ⟨this ▸ h, Or.inl this.symm⟩
  · have hq : Tendsto q atTop (𝓝 bs) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [up δ hδ, h δ hδ] with t h1 h2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have := fin bs hq
    exact ⟨this ▸ hq, Or.inr this.symm⟩

/-! ### The static equilibrium in the coordinate `u = log(κ/(1−κ))` -/

variable {E : AcemogluGuerrieri}

/-- `log(1 + e^{−v})`. -/
noncomputable def acemogluGuerrieri_softplus (v : ℝ) : ℝ := log (1 + exp (-v))

theorem acemogluGuerrieri_log_logistic (v : ℝ) :
    log (logistic v) = -acemogluGuerrieri_softplus v := by
  unfold logistic acemogluGuerrieri_softplus
  rw [one_div, log_inv]

theorem acemogluGuerrieri_log_one_sub_logistic (v : ℝ) :
    log (1 - logistic v) = -v - acemogluGuerrieri_softplus v := by
  have h0 := acemogluGuerrieri_logistic_pos v
  have h1 : 0 < 1 - logistic v := by linarith [acemogluGuerrieri_logistic_lt_one v]
  have h := congrArg log (acemogluGuerrieri_logistic_odds v)
  rw [log_div h1.ne' h0.ne', log_exp, acemogluGuerrieri_log_logistic] at h
  linarith

/-- `ψ(u) = u/ε + β(1−α₂)d + β(α₂−α₁)[ℓ(u) − ℓ(u+d)]`, `ℓ(v) = log(1+e^{−v})`. -/
theorem acemogluGuerrieri_ψ_eq (hv : E.Valid) (u : ℝ) :
    E.ψ u = u / E.ε + E.β * (1 - E.α₂) * E.d + E.β * (E.α₂ - E.α₁) *
      (acemogluGuerrieri_softplus u - acemogluGuerrieri_softplus (u + E.d)) := by
  have he := hv.ε_pos.ne'
  have hb : 1 / E.ε = 1 + E.β := by unfold AcemogluGuerrieri.β; field_simp; ring
  unfold AcemogluGuerrieri.ψ AcemogluGuerrieri.h
  rw [acemogluGuerrieri_log_logistic, acemogluGuerrieri_log_logistic,
    acemogluGuerrieri_log_one_sub_logistic, acemogluGuerrieri_log_one_sub_logistic,
    div_eq_mul_one_div, hb]
  ring

/-- `0 ≤ ℓ(u) − ℓ(u+d)`. -/
theorem acemogluGuerrieri_softplus_diff_nonneg (hv : E.Valid) (u : ℝ) :
    0 ≤ acemogluGuerrieri_softplus u - acemogluGuerrieri_softplus (u + E.d) := by
  have := acemogluGuerrieri_d_pos hv
  unfold acemogluGuerrieri_softplus
  rw [sub_nonneg]
  refine log_le_log (by positivity) ?_
  have := exp_le_exp.2 (by linarith : -(u + E.d) ≤ -u)
  linarith

/-- The interest rate of (20.80) in the coordinate `u`, `κ = σ(u)`: `log r = log(α₁γ) +
(log γ + log(1 + (α₁/α₂)e^{−u}))/(ε−1) + (1−α₁)[ℓ(u) − ℓ(u+d)] − (1−α₁) log χ`. -/
theorem acemogluGuerrieri_log_interestRate (hv : E.Valid) (hε : E.ε ≠ 1) {χ : ℝ} (hχ : 0 < χ)
    (u : ℝ) :
    0 < E.interestRate χ (logistic u) ∧ log (E.interestRate χ (logistic u)) =
      log (E.α₁ * E.γ) + (log E.γ + log (1 + E.α₁ / E.α₂ * exp (-u))) / (E.ε - 1) +
        (1 - E.α₁) * (acemogluGuerrieri_softplus u - acemogluGuerrieri_softplus (u + E.d)) -
          (1 - E.α₁) * log χ := by
  have hγ := hv.γ_pos
  have ha := hv.α₁_pos
  have he := hv.ε_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have k0 := acemogluGuerrieri_logistic_pos u
  have l0 := acemogluGuerrieri_logistic_pos (u + E.d)
  have hη : E.eta (logistic u) =
      E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * exp (-u)) ^ (E.ε / (E.ε - 1)) := by
    unfold AcemogluGuerrieri.eta; rw [acemogluGuerrieri_logistic_odds]
  have pη : 0 < E.eta (logistic u) := by rw [hη]; positivity
  unfold AcemogluGuerrieri.interestRate
  rw [acemogluGuerrieri_lam_logistic hv]
  refine ⟨by positivity, ?_⟩
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow pη, log_rpow l0, log_rpow k0, log_rpow hχ, hη,
    log_mul (rpow_pos_of_pos hγ _).ne' (by positivity), log_rpow hγ, log_rpow (by positivity),
    acemogluGuerrieri_log_logistic, acemogluGuerrieri_log_logistic]
  field_simp
  ring

/-- (20.46) with the interest rate substituted for capital: in the static equilibrium,
`u = log(κ/(1−κ))` satisfies `u/ε + ((α₂−α₁)/(ε(1−α₁))) log(1 + (α₁/α₂)e^{−u}) = const −
(β(α₂−α₁)/(1−α₁)) log r + β[log A₂ − ((1−α₂)/(1−α₁)) log A₁]`: at a given interest rate, `κ` is
driven by relative technology alone. -/
theorem acemogluGuerrieri_kappa_state (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ : ℝ}
    (pK : 0 < K) (pL : 0 < L) (pA : 0 < A₁) :
    E.uStar hv K L A₁ A₂ / E.ε + (E.α₂ - E.α₁) / (E.ε * (1 - E.α₁)) *
        log (1 + E.α₁ / E.α₂ * exp (-E.uStar hv K L A₁ A₂)) =
      -log E.B - E.β * (1 - E.α₂) * E.d + E.β * (E.α₂ - E.α₁) / (1 - E.α₁) *
          (log (E.α₁ * E.γ) + log E.γ / (E.ε - 1) -
            log (E.interestRate (E.chiOf K L A₁) (E.kappa hv K L A₁ A₂))) +
        E.β * (log A₂ - (1 - E.α₂) / (1 - E.α₁) * log A₁) := by
  have he := hv.ε_pos.ne'
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have pχ : 0 < E.chiOf K L A₁ := by unfold AcemogluGuerrieri.chiOf; positivity
  have h1 := acemogluGuerrieri_ψ_uStar hv K L A₁ A₂
  rw [acemogluGuerrieri_ψ_eq hv] at h1
  have h2 := (acemogluGuerrieri_log_interestRate hv hε pχ (E.uStar hv K L A₁ A₂)).2
  have h3 : log (E.chiOf K L A₁) = log K - log L - 1 / (1 - E.α₁) * log A₁ := by
    unfold AcemogluGuerrieri.chiOf
    rw [log_div pK.ne' (by positivity), log_mul pL.ne' (by positivity), log_rpow pA]
    ring
  unfold AcemogluGuerrieri.kappa
  rw [h3] at h2
  rw [h2]
  set u := E.uStar hv K L A₁ A₂
  set N := log (1 + E.α₁ / E.α₂ * exp (-u))
  set Δ := acemogluGuerrieri_softplus u - acemogluGuerrieri_softplus (u + E.d)
  have hb : E.β / (E.ε - 1) = -(1 / E.ε) := by
    unfold AcemogluGuerrieri.β; field_simp; ring
  unfold target at h1
  have e1 : u / E.ε = -log E.B - E.β * (log A₁ - log A₂ + (E.α₁ - E.α₂) * (log K - log L)) -
      E.β * (1 - E.α₂) * E.d - E.β * (E.α₂ - E.α₁) * Δ := by linear_combination h1
  have e2 : E.β * (E.α₂ - E.α₁) / (1 - E.α₁) * (log (E.α₁ * E.γ) + log E.γ / (E.ε - 1) -
      (log (E.α₁ * E.γ) + (log E.γ + N) / (E.ε - 1) + (1 - E.α₁) * Δ -
        (1 - E.α₁) * (log K - log L - 1 / (1 - E.α₁) * log A₁))) =
      (E.α₂ - E.α₁) / (E.ε * (1 - E.α₁)) * N - E.β * (E.α₂ - E.α₁) * Δ +
        E.β * (E.α₂ - E.α₁) * (log K - log L - 1 / (1 - E.α₁) * log A₁) := by
    have : (E.α₂ - E.α₁) / (E.ε * (1 - E.α₁)) = -(E.β / (E.ε - 1)) * (E.α₂ - E.α₁) /
        (1 - E.α₁) := by rw [hb]; field_simp
    rw [this]
    field_simp
    ring
  rw [e2, e1]
  field_simp
  ring

/-- `u + k log(1 + b e^{−u}) → +∞` forces `u → +∞` when `0 ≤ k < 1` and `0 < b ≤ 1`. -/
theorem acemogluGuerrieri_coercive {u : ℝ → ℝ} {k b : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    (h : Tendsto (fun t => u t + k * log (1 + b * exp (-u t))) atTop atTop) :
    Tendsto u atTop atTop := by
  have bound : ∀ v : ℝ, v + k * log (1 + b * exp (-v)) ≤ (1 - k) * v + k * log (1 + exp v) := by
    intro v
    have h1 : log (1 + b * exp (-v)) ≤ -v + log (1 + exp v) := by
      rw [← log_exp (-v), ← log_mul (exp_pos _).ne' (by positivity), log_exp]
      refine log_le_log (by positivity) ?_
      rw [mul_add, ← exp_add]
      have := mul_le_mul_of_nonneg_right hb1 (exp_pos (-v)).le
      simp only [neg_add_cancel, exp_zero, mul_one]
      linarith
    nlinarith
  rw [tendsto_atTop]
  intro U
  filter_upwards [h.eventually_gt_atTop ((1 - k) * U + k * log (1 + exp U))] with t ht
  by_contra hc
  have hc := not_le.1 hc
  have h1 := bound (u t)
  have h2 : log (1 + exp (u t)) ≤ log (1 + exp U) :=
    log_le_log (by positivity) (by have := exp_le_exp.2 hc.le; linarith)
  nlinarith

section Path

variable {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}

/-- `log X(t) = log X(0) + gt` for a positive path of constant growth rate `g`. -/
theorem acemogluGuerrieri_log_path {X : ℝ → ℝ} {g t : ℝ} (pX : 0 < X 0)
    (hX : ∀ t, 0 ≤ t → HasDerivAt X (g * X t) t) (ht : 0 ≤ t) : log (X t) = log (X 0) + g * t := by
  rw [acemogluGuerrieri_exp_path hX ht, log_mul pX.ne' (exp_pos _).ne', log_exp]

/-- Under (20.64), a dynamic equilibrium whose interest rate converges to `r* > 0` has
`κ → 1`: sector 1 is asymptotically dominant (without assuming that sectoral growth rates
converge). -/
theorem acemogluGuerrieri_kappa_tendsto_one (hv : E.Valid)
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {rs : ℝ}
    (hr : Tendsto r atTop (𝓝 rs)) (hrs : 0 < rs ∨ (rs = 0 ∧ E.ε < 1)) :
    Tendsto (fun t => E.uStar hv (K t) (L t) (A₁ t) (A₂ t)) atTop atTop ∧
      Tendsto (fun t => E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) atTop (𝓝 1) := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have he := hv.ε_pos
  have ha := hv.α₁_pos
  have h12 := hv.α₁_lt_α₂
  have h21 := hv.α₂_lt_one
  have ha1 : 0 < 1 - E.α₁ := by linarith
  have hM : 0 < E.β * (a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) := by
    have := acemogluGuerrieri_64_pos h64
    have e : E.β * (a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) = (1 - E.α₂) / E.ε *
        ((1 - E.ε) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁))) := by
      have : 1 - E.α₂ ≠ 0 := by linarith
      unfold AcemogluGuerrieri.β; field_simp
    rw [e]
    exact mul_pos (div_pos (by linarith) he) this
  set u : ℝ → ℝ := fun t => E.uStar hv (K t) (L t) (A₁ t) (A₂ t) with hu
  have pr : ∀ t, 0 ≤ t → 0 < r t := fun t ht => by
    have q := h.static t ht
    have := q.K₁_pos; have := q.K₂_pos; have := q.L₁_pos; have := q.L₂_pos
    have p1 := acemogluGuerrieri_sectorOutput_pos (α := E.α₁) (h.A₁_pos t ht) q.K₁_pos q.L₁_pos
    have p2 := acemogluGuerrieri_sectorOutput_pos (α := E.α₂) (h.A₂_pos t ht) q.K₂_pos q.L₂_pos
    have pY : 0 < E.finalOutput (A₁ t) (A₂ t) (K₁ t) (K₂ t) (L₁ t) (L₂ t) :=
      acemogluGuerrieri_cesOutput_pos hv p1 p2
    have := hv.γ_pos
    rw [q.rent₁]; positivity
  -- the driving term
  set C := -log E.B - E.β * (1 - E.α₂) * E.d + E.β * (E.α₂ - E.α₁) / (1 - E.α₁) *
      (log (E.α₁ * E.γ) + log E.γ / (E.ε - 1)) +
      E.β * (log (A₂ 0) - (1 - E.α₂) / (1 - E.α₁) * log (A₁ 0)) with hC
  have key : ∀ t, 0 ≤ t → u t + (E.α₂ - E.α₁) / (1 - E.α₁) *
      log (1 + E.α₁ / E.α₂ * exp (-u t)) =
      E.ε * (C + -(E.β * (E.α₂ - E.α₁) / (1 - E.α₁)) * log (r t) +
        E.β * (a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) * t) := by
    intro t ht
    have h1 := acemogluGuerrieri_kappa_state (A₂ := A₂ t) hv hε (h.K_pos t ht) (h.L_pos t ht)
      (h.A₁_pos t ht)
    have h2 := (exercise_20_16_1 hv hε h ht).2.2.2.1
    change r t = E.interestRate (E.chiOf (K t) (L t) (A₁ t))
      (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) at h2
    rw [← h2, acemogluGuerrieri_log_path (h.A₁_pos 0 le_rfl) h.tech₁ ht,
      acemogluGuerrieri_log_path (h.A₂_pos 0 le_rfl) h.tech₂ ht] at h1
    have e : u t + (E.α₂ - E.α₁) / (1 - E.α₁) * log (1 + E.α₁ / E.α₂ * exp (-u t)) =
        E.ε * (u t / E.ε + (E.α₂ - E.α₁) / (E.ε * (1 - E.α₁)) *
          log (1 + E.α₁ / E.α₂ * exp (-u t))) := by field_simp
    rw [e]
    congr 1
    simp only [hu, hC]
    rw [h1]
    ring
  have hlin : Tendsto (fun t => E.β * (a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) * t) atTop atTop :=
    tendsto_id.const_mul_atTop hM
  have hdrive : Tendsto (fun t => C + -(E.β * (E.α₂ - E.α₁) / (1 - E.α₁)) * log (r t) +
      E.β * (a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) * t) atTop atTop := by
    rcases hrs with hrs | ⟨hrs, hlt⟩
    · have h1 : Tendsto (fun t => log (r t)) atTop (𝓝 (log rs)) := hr.log hrs.ne'
      exact ((h1.const_mul _).const_add C).add_atTop hlin
    · have hβ : 0 < E.β := (acemogluGuerrieri_β_pos_iff hv).2 hlt
      have h1 : Tendsto (fun t => log (r t)) atTop atBot := by
        refine tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hrs ▸ hr, ?_⟩)
        filter_upwards [eventually_ge_atTop 0] with t ht using pr t ht
      have h2 : Tendsto (fun t => -(E.β * (E.α₂ - E.α₁) / (1 - E.α₁)) * log (r t)) atTop
          atTop := h1.const_mul_atBot_of_neg
            (neg_lt_zero.2 (div_pos (mul_pos hβ (by linarith)) ha1))
      exact (tendsto_atTop_add_const_left _ C h2).atTop_add_atTop hlin
  have hu1 : Tendsto u atTop atTop := by
    refine acemogluGuerrieri_coercive (k := (E.α₂ - E.α₁) / (1 - E.α₁)) (b := E.α₁ / E.α₂)
      (div_nonneg (by linarith) ha1.le) (by rw [div_lt_one ha1]; linarith)
      (div_pos ha (by linarith)) ((div_le_one (by linarith)).2 h12.le) ?_
    refine (hdrive.const_mul_atTop he).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (key t ht).symm
  refine ⟨hu1, ?_⟩
  have h1 : Tendsto (fun t => exp (-u t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu1)
  have h2 := (h1.const_add 1).inv₀ (by norm_num)
  simp only [add_zero, inv_one] at h2
  refine h2.congr fun t => ?_
  simp only [hu, AcemogluGuerrieri.kappa, logistic, one_div]

end Path

/-- The capital share at a static allocation is `rK/Y = σ_K(κ) = α₁α₂/(α₁(1−κ) + α₂κ)`
((20.51)), so `Y/K = r/σ_K(κ)`. -/
theorem acemogluGuerrieri_capital_share (hv : E.Valid) (hε : E.ε ≠ 1)
    {K L A₁ A₂ K₁ K₂ L₁ L₂ w r : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (h : AcemogluGuerrieriStaticAllocation E K L A₁ A₂ K₁ K₂ L₁ L₂ w r) :
    0 < r ∧ r * K / E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ = E.sigmaK (E.kappa hv K L A₁ A₂) ∧
      E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / K = r / E.sigmaK (E.kappa hv K L A₁ A₂) := by
  have pK₁ := h.K₁_pos; have pK₂ := h.K₂_pos; have pL₁ := h.L₁_pos; have pL₂ := h.L₂_pos
  have hK : 0 < K := by rw [← h.clearK]; linarith
  have hL : 0 < L := by rw [← h.clearL]; linarith
  have p1 := acemogluGuerrieri_sectorOutput_pos (α := E.α₁) hA₁ pK₁ pL₁
  have p2 := acemogluGuerrieri_sectorOutput_pos (α := E.α₂) hA₂ pK₂ pL₂
  have pY : 0 < E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ := acemogluGuerrieri_cesOutput_pos hv p1 p2
  have pr : 0 < r := by
    have := hv.γ_pos; have := hv.α₁_pos
    rw [h.rent₁]; positivity
  obtain ⟨e1, e2, e3, e4, -, -⟩ :=
    acemogluGuerrieri_static_allocation_unique hv hε hA₁ hA₂ h
  have h51 := equation_20_51 hv hε hK hL hA₁ hA₂
    (acemogluGuerrieri_static_exists_unique hv hK hL hA₁ hA₂).1
  have h52 := h51.1.trans h51.2
  change E.γ * E.α₁ * (E.finalOutput A₁ A₂ (E.kappa hv K L A₁ A₂ * K)
    ((1 - E.kappa hv K L A₁ A₂) * K) (E.lam (E.kappa hv K L A₁ A₂) * L)
    ((1 - E.lam (E.kappa hv K L A₁ A₂)) * L) / sectorOutput E.α₁ A₁ (E.kappa hv K L A₁ A₂ * K)
      (E.lam (E.kappa hv K L A₁ A₂) * L)) ^ (1 / E.ε) * (sectorOutput E.α₁ A₁
      (E.kappa hv K L A₁ A₂ * K) (E.lam (E.kappa hv K L A₁ A₂) * L) /
        (E.kappa hv K L A₁ A₂ * K)) * K / E.finalOutput A₁ A₂ (E.kappa hv K L A₁ A₂ * K)
    ((1 - E.kappa hv K L A₁ A₂) * K) (E.lam (E.kappa hv K L A₁ A₂) * L)
    ((1 - E.lam (E.kappa hv K L A₁ A₂)) * L) = _ at h52
  rw [← e1, ← e2, ← e3, ← e4, ← h.rent₁] at h52
  refine ⟨pr, h52, ?_⟩
  rw [← h52]
  field_simp

section Path2

variable {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}

/-- In a dynamic equilibrium `K̇/K = r/σ_K(κ) − Lc/K`. -/
theorem acemogluGuerrieri_capital_growth (hv : E.Valid) (hε : E.ε ≠ 1)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt K ((r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) - L t * c t / K t) *
      K t) t := by
  refine (h.resource t ht).congr_deriv ?_
  rw [← (acemogluGuerrieri_capital_share hv hε (h.A₁_pos t ht) (h.A₂_pos t ht)
    (h.static t ht)).2.2]
  have := (h.K_pos t ht).ne'
  field_simp

/-- `log χ` moves at the rate `r/σ_K(κ) − Lc/K − n − a₁/(1−α₁)`. -/
theorem acemogluGuerrieri_logChi_hasDerivAt (hv : E.Valid) (hε : E.ε ≠ 1)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (fun s => log (E.chiOf (K s) (L s) (A₁ s)))
      ((r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) - n - a₁ / (1 - E.α₁)) -
        L t * c t / K t) t := by
  have pK := h.K_pos t ht; have pL := h.L_pos t ht; have pA := h.A₁_pos t ht
  have pp : 0 < A₁ t ^ (1 / (1 - E.α₁)) := by positivity
  have dp := acemogluGuerrieri_techPower_hasDerivAt (p := 1 / (1 - E.α₁)) pA (h.tech₁ t ht)
  have := (((acemogluGuerrieri_capital_growth hv hε h ht).div ((h.labour t ht).mul dp)
    (mul_pos pL pp).ne').log (div_pos pK (mul_pos pL pp)).ne')
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

/-- `log χ = [log(α₁γ) + (log γ + log(1 + (α₁/α₂)e^{−u}))/(ε−1) − log r]/(1−α₁) + ℓ(u) − ℓ(u+d)`
along a dynamic equilibrium. -/
theorem acemogluGuerrieri_logChi_eq (hv : E.Valid) (hε : E.ε ≠ 1)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {t : ℝ}
    (ht : 0 ≤ t) :
    log (E.chiOf (K t) (L t) (A₁ t)) = (log (E.α₁ * E.γ) + (log E.γ +
      log (1 + E.α₁ / E.α₂ * exp (-E.uStar hv (K t) (L t) (A₁ t) (A₂ t)))) / (E.ε - 1) -
        log (r t)) / (1 - E.α₁) +
      (acemogluGuerrieri_softplus (E.uStar hv (K t) (L t) (A₁ t) (A₂ t)) -
        acemogluGuerrieri_softplus (E.uStar hv (K t) (L t) (A₁ t) (A₂ t) + E.d)) := by
  have pK := h.K_pos t ht; have pL := h.L_pos t ht; have pA := h.A₁_pos t ht
  have pχ : 0 < E.chiOf (K t) (L t) (A₁ t) := by unfold AcemogluGuerrieri.chiOf; positivity
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have h2 := (exercise_20_16_1 hv hε h ht).2.2.2.1
  change r t = E.interestRate (E.chiOf (K t) (L t) (A₁ t))
    (logistic (E.uStar hv (K t) (L t) (A₁ t) (A₂ t))) at h2
  have h3 := (acemogluGuerrieri_log_interestRate hv hε pχ
    (E.uStar hv (K t) (L t) (A₁ t) (A₂ t))).2
  rw [← h2] at h3
  rw [h3]
  field_simp
  ring

/-- With `n + a₁/(1−α₁) > 0` the limiting interest rate of a dynamic equilibrium is positive (so
the hypothesis `ρ + θ g_c* > 0` of `proposition_20_11` is automatic). -/
theorem acemogluGuerrieri_interest_limit_pos (hv : E.Valid)
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hg : 0 < n + a₁ / (1 - E.α₁))
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {rs : ℝ}
    (hr : Tendsto r atTop (𝓝 rs)) : 0 < rs := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have ha := hv.α₁_pos
  have ha1 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have pr : ∀ t, 0 ≤ t → 0 < r t := fun t ht =>
    (acemogluGuerrieri_capital_share hv hε (h.A₁_pos t ht) (h.A₂_pos t ht) (h.static t ht)).1
  have h0 : 0 ≤ rs := ge_of_tendsto hr (by
    filter_upwards [eventually_ge_atTop 0] with t ht using (pr t ht).le)
  rcases h0.eq_or_lt with h0 | h0
  swap
  · exact h0
  exfalso
  have h0 := h0.symm
  -- `log χ` is bounded below by `const − log r/(1−α₁)`
  set u : ℝ → ℝ := fun t => E.uStar hv (K t) (L t) (A₁ t) (A₂ t) with hu
  have hN : ∃ C, ∀ᶠ t in atTop, C ≤ log (1 + E.α₁ / E.α₂ * exp (-u t)) / (E.ε - 1) := by
    rcases lt_or_gt_of_ne hε with hlt | hgt
    · have h1 := (acemogluGuerrieri_kappa_tendsto_one hv h64 h hr (Or.inr ⟨h0, hlt⟩)).1
      have h2 : Tendsto (fun t => exp (-u t)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      have h3 := ((h2.const_mul (E.α₁ / E.α₂)).const_add 1).log (by norm_num)
      have h4 := h3.div_const (E.ε - 1)
      simp only [mul_zero, add_zero, log_one, zero_div] at h4
      exact ⟨-1, (h4.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono
        fun t ht => ht.le⟩
    · refine ⟨0, Eventually.of_forall fun t => div_nonneg (log_nonneg ?_) (by linarith)⟩
      have : 0 < E.α₁ / E.α₂ * exp (-u t) := by positivity
      linarith
  obtain ⟨C, hC⟩ := hN
  have hlogr : Tendsto (fun t => log (r t)) atTop atBot := by
    refine tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hr, ?_⟩)
    filter_upwards [eventually_ge_atTop 0] with t ht using pr t ht
  have hup : Tendsto (fun t => log (E.chiOf (K t) (L t) (A₁ t))) atTop atTop := by
    have h1 : Tendsto (fun t => (log (E.α₁ * E.γ) + log E.γ / (E.ε - 1) + C +
        -log (r t)) / (1 - E.α₁)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp hlogr)).atTop_div_const ha1
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hC, eventually_ge_atTop 0] with t h2 ht
    rw [acemogluGuerrieri_logChi_eq hv hε h ht]
    have h3 := acemogluGuerrieri_softplus_diff_nonneg hv (u t)
    have h4 : (log (E.α₁ * E.γ) + log E.γ / (E.ε - 1) + C + -log (r t)) / (1 - E.α₁) ≤
        (log (E.α₁ * E.γ) + (log E.γ + log (1 + E.α₁ / E.α₂ * exp (-u t))) / (E.ε - 1) -
          log (r t)) / (1 - E.α₁) := by
      refine div_le_div_of_nonneg_right ?_ ha1.le
      rw [add_div]
      linarith
    linarith
  -- but `log χ` falls, since `Y/K ≤ r/α₁ → 0`
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (by
    rw [h0]; positivity : rs < E.α₁ * ((n + a₁ / (1 - E.α₁)) / 2))))
  have hdown := acemogluGuerrieri_atBot_of_deriv_le (T := max T 0)
    (m := (n + a₁ / (1 - E.α₁)) / 2)
    (fun t ht => acemogluGuerrieri_logChi_hasDerivAt hv hε h ((le_max_right _ _).trans ht))
    (fun t ht => by
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have h1 := hT t ((le_max_left _ _).trans ht)
      have hs := acemogluGuerrieri_sigmaK_bounds hv
        (acemogluGuerrieri_kappa_pos hv (K t) (L t) (A₁ t) (A₂ t))
        (acemogluGuerrieri_kappa_lt_one hv (K t) (L t) (A₁ t) (A₂ t))
      have h2 : r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) ≤ r t / E.α₁ :=
        div_le_div_of_nonneg_left (pr t ht0).le ha hs.1.le
      have h3 : r t / E.α₁ < (n + a₁ / (1 - E.α₁)) / 2 := by
        rw [div_lt_iff₀ ha]; linarith
      have h4 : 0 < L t * c t / K t :=
        div_pos (mul_pos (h.L_pos t ht0) (h.c_pos t ht0)) (h.K_pos t ht0)
      linarith) (by linarith)
  exact (hdown.eventually_lt_atBot 0).and (hup.eventually_gt_atTop 0) |>.exists.elim
    fun t ht => lt_asymm ht.1 ht.2

/-- The core of Proposition 20.11 with the book's definition of a CGP only. Under (20.37),
(20.64), `θ > 0` and `n + a₁/(1−α₁) > 0`, let a dynamic equilibrium on `[0, ∞)` have a convergent
growth rate of per-capita consumption, `ċ/c → g_c*`. Then `g_c* = a₁/(1−α₁)`, the interest rate
converges to `ρ + θa₁/(1−α₁) > 0`, and the detrended variables `(ϕ, χ, κ)` converge to the rest
point `(ϕ*, χ*, 1)` of (20.80). -/
theorem acemogluGuerrieri_cgp_tendsto_restPoint (hv : E.Valid)
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hg : 0 < n + a₁ / (1 - E.α₁))
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {gcs : ℝ}
    (hgc : Tendsto (logDeriv c) atTop (𝓝 gcs)) :
    gcs = a₁ / (1 - E.α₁) ∧ 0 < ρ + θ * (a₁ / (1 - E.α₁)) ∧
      Tendsto r atTop (𝓝 (ρ + θ * (a₁ / (1 - E.α₁)))) ∧
      Tendsto (E.detrended hv L A₁ A₂ K c) atTop (𝓝 (E.restPoint n ρ θ a₁)) := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have ha := hv.α₁_pos
  have ha1 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  -- the interest rate converges
  have hr : Tendsto r atTop (𝓝 (ρ + θ * gcs)) := by
    refine ((hgc.const_mul θ).const_add ρ).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (h.c_pos t ht).ne'
    rw [logDeriv_apply, (h.euler t ht).deriv]
    field_simp
    ring
  set rs := ρ + θ * gcs with hrs
  have prs := acemogluGuerrieri_interest_limit_pos hv h64 hg h hr
  obtain ⟨hu, hκ⟩ := acemogluGuerrieri_kappa_tendsto_one hv h64 h hr (Or.inl prs)
  have hσ : Tendsto (fun t => r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))) atTop
      (𝓝 (rs / E.α₁)) := hr.div (acemogluGuerrieri_sigmaK_tendsto hv hκ) ha.ne'
  -- `log χ` converges
  have hsp : ∀ b : ℝ, Tendsto (fun t => acemogluGuerrieri_softplus
      (E.uStar hv (K t) (L t) (A₁ t) (A₂ t) + b)) atTop (𝓝 0) := fun b => by
    have h1 : Tendsto (fun t => exp (-(E.uStar hv (K t) (L t) (A₁ t) (A₂ t) + b))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ b hu))
    have h2 := (h1.const_add 1).log (by norm_num)
    simpa [acemogluGuerrieri_softplus] using h2
  obtain ⟨lv, hlv⟩ : ∃ lv, Tendsto (fun t => log (E.chiOf (K t) (L t) (A₁ t))) atTop (𝓝 lv) := by
    have h1 : Tendsto (fun t => exp (-E.uStar hv (K t) (L t) (A₁ t) (A₂ t))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
    have h2 := ((h1.const_mul (E.α₁ / E.α₂)).const_add 1).log (by norm_num)
    have h3 := hsp 0
    simp only [add_zero] at h3
    refine ⟨_, (((((h2.const_add (log E.γ)).div_const (E.ε - 1)).const_add
      (log (E.α₁ * E.γ))).sub (hr.log prs.ne')).div_const (1 - E.α₁) |>.add
        (h3.sub (hsp E.d))).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht using
      (acemogluGuerrieri_logChi_eq hv hε h ht).symm
  -- the consumption–capital ratio
  set q : ℝ → ℝ := fun t => L t * c t / K t with hq
  have pq : ∀ t, 0 ≤ t → 0 < q t := fun t ht =>
    div_pos (mul_pos (h.L_pos t ht) (h.c_pos t ht)) (h.K_pos t ht)
  have dq : ∀ t, 0 ≤ t → HasDerivAt q (q t * (q t -
      (r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) - n - (r t - ρ) / θ))) t := by
    intro t ht
    have := (h.K_pos t ht).ne'
    refine (((h.labour t ht).mul (h.euler t ht)).div (acemogluGuerrieri_capital_growth hv hε h ht)
      this).congr_deriv ?_
    simp only [Pi.mul_apply, hq]
    field_simp
    ring
  have hgc' : Tendsto (fun t => (r t - ρ) / θ) atTop (𝓝 gcs) := by
    have := (hr.sub_const ρ).div_const θ
    rwa [show (rs - ρ) / θ = gcs by rw [hrs]; field_simp; ring] at this
  obtain ⟨lq, hcase⟩ := acemogluGuerrieri_ratio_limit pq dq ((hσ.sub_const n).sub hgc')
    (fun t ht => acemogluGuerrieri_logChi_hasDerivAt hv hε h ht)
    ((hσ.sub_const n).sub_const (a₁ / (1 - E.α₁))) hlv
  have hgcs : gcs = a₁ / (1 - E.α₁) := by
    rcases hcase with h0 | h1
    · -- `Lc/K → 0` violates the transversality condition
      exfalso
      rw [h0] at lq
      set M : ℝ → ℝ := fun t => exp (-ρ * t) * c t ^ (-θ) * K t with hM
      have pM : ∀ t, 0 ≤ t → 0 < M t := fun t ht => by
        have := h.c_pos t ht; have := h.K_pos t ht; positivity
      have dM : ∀ t, 0 ≤ t → HasDerivAt (fun s => -log (M s))
          (-(r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) - q t - r t)) t := by
        intro t ht
        have e1 := (acemogluGuerrieri_costate hv hε hθ.ne' h ht).2.1
        refine (((e1.mul (acemogluGuerrieri_capital_growth hv hε h ht)).log
          (pM t ht).ne').neg).congr_deriv ?_
        have := h.c_pos t ht; have := h.K_pos t ht
        have := (rpow_pos_of_pos (h.c_pos t ht) (-θ)).ne'
        simp only [Pi.mul_apply, hq]
        field_simp
        ring
      have hl : Tendsto (fun t => -(r t / E.sigmaK (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) -
          q t - r t)) atTop (𝓝 (-(rs / E.α₁ - 0 - rs))) := ((hσ.sub lq).sub hr).neg
      have hpos : 0 < rs / E.α₁ - 0 - rs := by
        have : rs < rs / E.α₁ := by rw [lt_div_iff₀ ha]; nlinarith
        linarith
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (by linarith :
        -(rs / E.α₁ - 0 - rs) < -((rs / E.α₁ - 0 - rs) / 2))))
      have h1 := acemogluGuerrieri_atBot_of_deriv_le (T := max T 0)
        (fun t ht => dM t ((le_max_right _ _).trans ht))
        (fun t ht => (hT t ((le_max_left _ _).trans ht)).le) (by linarith)
      have h2 : Tendsto (fun t => exp (log (M t))) atTop atTop :=
        tendsto_exp_atTop.comp (tendsto_neg_atBot_iff.1 h1)
      have h3 : Tendsto M atTop atTop := h2.congr' (by
        filter_upwards [eventually_ge_atTop 0] with t ht using exp_log (pM t ht))
      exact not_tendsto_nhds_of_tendsto_atTop h3 0
        (acemogluGuerrieri_costate_tvc hv hε hθ.ne' h)
    · linarith
  subst hgcs
  -- the limit of `χ` is `χ*`
  have pχ : ∀ t, 0 ≤ t → 0 < E.chiOf (K t) (L t) (A₁ t) := fun t ht => by
    have := h.K_pos t ht; have := h.L_pos t ht; have := h.A₁_pos t ht
    unfold AcemogluGuerrieri.chiOf; positivity
  have hχ : Tendsto (fun t => E.chiOf (K t) (L t) (A₁ t)) atTop (𝓝 (exp lv)) :=
    (hlv.rexp).congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht using exp_log (pχ t ht))
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hχs : exp lv = E.chiStar ρ θ a₁ := by
    have h1 := (acemogluGuerrieri_rates_continuousAt hv (exp_pos lv) one_pos le_rfl).1.tendsto.comp
      (hχ.prodMk_nhds hκ)
    have h2 : E.interestRate (exp lv) 1 = rs := by
      refine tendsto_nhds_unique (h1.congr' ?_) hr
      filter_upwards [eventually_ge_atTop 0] with t ht using
        (exercise_20_16_1 hv hε h ht).2.2.2.1.symm
    have h3 : E.interestRate (exp lv) 1 = E.α₁ * E.eta 1 * exp lv ^ (-(1 - E.α₁)) := by
      unfold AcemogluGuerrieri.interestRate
      rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow]
      conv_rhs => rw [← acemogluGuerrieri_gamma_eta hv hε]
      ring
    have h4 : rs / (E.α₁ * E.eta 1) = exp lv ^ (-(1 - E.α₁)) := by
      rw [← h2, h3]; field_simp
    unfold AcemogluGuerrieri.chiStar
    rw [← hrs, h4, ← rpow_mul (exp_pos _).le,
      show -(1 - E.α₁) * -(1 / (1 - E.α₁)) = 1 by field_simp, rpow_one]
  rw [hχs] at hχ
  refine ⟨rfl, prs, hr, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have h1 := hχ.mul lq
    have e : E.chiStar ρ θ a₁ * (rs / E.α₁ - n - a₁ / (1 - E.α₁)) = E.phiStar n ρ θ a₁ := rfl
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (h.K_pos t ht).ne'; have := (h.L_pos t ht).ne'
    have := (rpow_pos_of_pos (h.A₁_pos t ht) (1 / (1 - E.α₁))).ne'
    change K t / (L t * A₁ t ^ (1 / (1 - E.α₁))) * (L t * c t / K t) =
      c t / A₁ t ^ (1 / (1 - E.α₁))
    field_simp
  · exact hχ
  · exact hκ

end Path2

/-! ### Asymptotic growth rates -/

/-- The asymptotic growth rate of MS p. 831: `X` is differentiable for `t > 0` and
`Ẋ(t)/X(t) → g`. -/
def acemogluGuerrieri_GrowthRate (X : ℝ → ℝ) (g : ℝ) : Prop :=
  (∀ t, 0 < t → DifferentiableAt ℝ X t) ∧ Tendsto (logDeriv X) atTop (𝓝 g)

/-- `Ẋ = x(t)X` with `x → g` for `t > 0` gives the asymptotic growth rate `g`. -/
theorem acemogluGuerrieri_growthRate_of {X x : ℝ → ℝ} {g : ℝ} (pX : ∀ t, 0 < t → 0 < X t)
    (dX : ∀ t, 0 < t → HasDerivAt X (x t * X t) t) (hx : Tendsto x atTop (𝓝 g)) :
    acemogluGuerrieri_GrowthRate X g := by
  refine ⟨fun t ht => (dX t ht).differentiableAt, hx.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := (pX t ht).ne'
  rw [logDeriv_apply, (dX t ht).deriv]
  field_simp

/-- `d log λ = (1−λ)ω dt` when `d log κ = (1−κ)ω dt`: along (20.47),
`λ′(κ) = λ(1−λ)/(κ(1−κ))`. -/
theorem acemogluGuerrieri_lam_hasDerivAt (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    HasDerivAt E.lam (E.lam κ * (1 - E.lam κ) / (κ * (1 - κ))) κ := by
  have hc := acemogluGuerrieri_c_pos hv
  have h1' : 0 < 1 - κ := by linarith
  have hN : 1 + E.c * ((1 - κ) / κ) ≠ 0 := by positivity
  have hd := ((((((hasDerivAt_id κ).const_sub 1).div (hasDerivAt_id κ) h0.ne').const_mul
    E.c).const_add 1).inv hN)
  have e : E.lam = fun k => (1 + E.c * ((1 - k) / k))⁻¹ := rfl
  rw [e]
  refine hd.congr_deriv ?_
  simp only [id, Pi.div_apply]
  field_simp
  ring

/-- The conclusions of Proposition 20.11 (with Exercise 20.15) along paths on `[0, ∞)`: shares,
growth rates (20.65)–(20.68), the capital share and the interest rate. -/
structure AcemogluGuerrieriCGPLimits (E : AcemogluGuerrieri) (n a₁ a₂ ρ θ : ℝ)
    (L A₁ A₂ K c K₁ K₂ L₁ L₂ r : ℝ → ℝ) : Prop where
  share_K : Tendsto (fun t => K₁ t / K t) atTop (𝓝 1)
  share_L : Tendsto (fun t => L₁ t / L t) atTop (𝓝 1)
  rate_Y : acemogluGuerrieri_GrowthRate
    (fun t => E.finalOutput (A₁ t) (A₂ t) (K₁ t) (K₂ t) (L₁ t) (L₂ t)) (n + a₁ / (1 - E.α₁))
  rate_C : acemogluGuerrieri_GrowthRate (fun t => L t * c t) (n + a₁ / (1 - E.α₁))
  rate_Y₁ : acemogluGuerrieri_GrowthRate (fun t => sectorOutput E.α₁ (A₁ t) (K₁ t) (L₁ t))
    (n + a₁ / (1 - E.α₁))
  rate_K : acemogluGuerrieri_GrowthRate K (n + a₁ / (1 - E.α₁))
  rate_K₁ : acemogluGuerrieri_GrowthRate K₁ (n + a₁ / (1 - E.α₁))
  rate_c : acemogluGuerrieri_GrowthRate c (a₁ / (1 - E.α₁))
  rate_K₂ : acemogluGuerrieri_GrowthRate K₂
    (n - (1 - E.ε) * a₂ + (1 + (1 - E.ε) * (1 - E.α₂)) * (a₁ / (1 - E.α₁)))
  rate_Y₂ : acemogluGuerrieri_GrowthRate (fun t => sectorOutput E.α₂ (A₂ t) (K₂ t) (L₂ t))
    (n + E.ε * a₂ + (1 - E.ε * (1 - E.α₂)) * (a₁ / (1 - E.α₁)))
  rate_L₁ : acemogluGuerrieri_GrowthRate L₁ n
  rate_L₂ : acemogluGuerrieri_GrowthRate L₂
    (n - (1 - E.ε) * (1 - E.α₂) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁)))
  capital_share : Tendsto (fun t => r t * K t /
    E.finalOutput (A₁ t) (A₂ t) (K₁ t) (K₂ t) (L₁ t) (L₂ t)) atTop (𝓝 E.α₁)
  interest : Tendsto r atTop (𝓝 (ρ + θ * (a₁ / (1 - E.α₁))))

/-- Growth of a Cobb–Douglas output: `g = a + αz + (1−α)n` at a date. -/
theorem acemogluGuerrieri_sectorOutput_growth {α a z m t : ℝ} {A K L : ℝ → ℝ} (pA : 0 < A t)
    (pK : 0 < K t) (pL : 0 < L t) (dA : HasDerivAt A (a * A t) t) (dK : HasDerivAt K (z * K t) t)
    (dL : HasDerivAt L (m * L t) t) :
    HasDerivAt (fun s => sectorOutput α (A s) (K s) (L s))
      ((a + α * z + (1 - α) * m) * sectorOutput α (A t) (K t) (L t)) t := by
  have h1 := dK.rpow_const (p := α) (Or.inl pK.ne')
  have h2 := dL.rpow_const (p := 1 - α) (Or.inl pL.ne')
  unfold sectorOutput
  refine ((dA.mul h1).mul h2).congr_deriv ?_
  rw [rpow_sub_one pK.ne', rpow_sub_one pL.ne']
  simp only [Pi.mul_apply]
  field_simp

section Path3

variable {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}

/-- Acemoglu, Proposition 20.11, MS p. 833 (with Exercise 20.15), for equilibria on `[0, ∞)` and
with the book's definition of a constant growth path only: under (20.37), (20.64), `θ > 0` and
`n + a₁/(1−α₁) > 0`, every dynamic equilibrium along which `ċ/c` converges satisfies all the
conclusions of the proposition: `κ, λ → 1`, `g* = g_C* = g₁* = z* = z₁* = n + a₁/(1−α₁)`, (20.66),
(20.67) (corrected), (20.68), `σ_K* = α₁`, `g_c* = a₁/(1−α₁)`, `r* = ρ + θa₁/(1−α₁)`. Compared with
`proposition_20_11`, which quantifies over paths on all of `ℝ`, the convergence of the sectoral
growth rates `n_s, z_s, K̇/K` and `ρ + θg_c* > 0` are conclusions here, not hypotheses. -/
theorem proposition_20_11_halfline (hv : E.Valid) (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂)
    (hθ : 0 < θ) (hg : 0 < n + a₁ / (1 - E.α₁))
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {gcs : ℝ}
    (hgc : Tendsto (logDeriv c) atTop (𝓝 gcs)) :
    AcemogluGuerrieriCGPLimits E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ r := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have ha := hv.α₁_pos
  have ha1 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have ha2' : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hγ := hv.γ_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have he1' : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  obtain ⟨hgcs, prs, hr, hx⟩ := acemogluGuerrieri_cgp_tendsto_restPoint hv h64 hθ hg h hgc
  subst hgcs
  set G := a₁ / (1 - E.α₁) with hG
  set κ : ℝ → ℝ := fun t => E.kappa hv (K t) (L t) (A₁ t) (A₂ t) with hκdef
  have k0 : ∀ t, 0 < κ t := fun t => acemogluGuerrieri_kappa_pos hv _ _ _ _
  have k1 : ∀ t, κ t < 1 := fun t => acemogluGuerrieri_kappa_lt_one hv _ _ _ _
  have l0 : ∀ t, 0 < E.lam (κ t) := fun t => acemogluGuerrieri_lam_pos hv (k0 t) (k1 t)
  have l1 : ∀ t, E.lam (κ t) < 1 := fun t => acemogluGuerrieri_lam_lt_one hv (k0 t) (k1 t)
  have hκ : Tendsto κ atTop (𝓝 1) := (tendsto_pi_nhds.1 hx) 2
  have hlam := acemogluGuerrieri_lam_tendsto_one (E := E) hκ
  have hσ : Tendsto (fun t => r t / E.sigmaK (κ t)) atTop (𝓝 ((ρ + θ * G) / E.α₁)) :=
    hr.div (acemogluGuerrieri_sigmaK_tendsto hv hκ) ha.ne'
  have hst := fun t (ht : 0 ≤ t) => acemogluGuerrieri_static_allocation_unique hv hε
    (h.A₁_pos t ht) (h.A₂_pos t ht) (h.static t ht)
  have hcs := fun t (ht : 0 ≤ t) => acemogluGuerrieri_capital_share hv hε
    (h.A₁_pos t ht) (h.A₂_pos t ht) (h.static t ht)
  -- capital
  set z : ℝ → ℝ := fun t => r t / E.sigmaK (κ t) - L t * c t / K t with hz
  have dK : ∀ t, 0 ≤ t → HasDerivAt K (z t * K t) t := fun t ht =>
    acemogluGuerrieri_capital_growth hv hε h ht
  have hq : Tendsto (fun t => L t * c t / K t) atTop (𝓝 ((ρ + θ * G) / E.α₁ - n - G)) := by
    have pχs := acemogluGuerrieri_chiStar_pos hv prs
    have h1 := ((tendsto_pi_nhds.1 hx) 0).div ((tendsto_pi_nhds.1 hx) 1) pχs.ne'
    have e : E.restPoint n ρ θ a₁ 0 / E.restPoint n ρ θ a₁ 1 = (ρ + θ * G) / E.α₁ - n - G := by
      change E.chiStar ρ θ a₁ * ((ρ + θ * G) / E.α₁ - n - G) / E.chiStar ρ θ a₁ = _
      rw [mul_div_cancel_left₀ _ pχs.ne']
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (h.K_pos t ht).ne'; have := (h.L_pos t ht).ne'
    have := (rpow_pos_of_pos (h.A₁_pos t ht) (1 / (1 - E.α₁))).ne'
    change c t / A₁ t ^ (1 / (1 - E.α₁)) / (K t / (L t * A₁ t ^ (1 / (1 - E.α₁)))) = _
    field_simp
  have lz : Tendsto z atTop (𝓝 (n + G)) := by
    have := hσ.sub hq
    rwa [show (ρ + θ * G) / E.α₁ - ((ρ + θ * G) / E.α₁ - n - G) = n + G by ring] at this
  -- the common factor `ω` of the reallocation rates
  set ω : ℝ → ℝ := fun t => ((E.α₂ - E.α₁) * (z t - n - G) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) /
    ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ t - E.lam (κ t))) with hω
  set W := (1 - E.ε) * (a₂ - (1 - E.α₂) * G) with hW
  have lω : Tendsto ω atTop (𝓝 W) := by
    have h1 := ((((lz.sub_const n).sub_const G).const_mul (E.α₂ - E.α₁)).add_const a₂).sub_const
      ((1 - E.α₂) / (1 - E.α₁) * a₁)
    have h2 := ((hκ.sub hlam).const_mul (E.α₂ - E.α₁)).const_add ((1 - E.ε)⁻¹)
    have h3 := h1.div h2 (by simpa using he1')
    convert h3 using 2
    rw [hW, hG]
    simp only [sub_self, mul_zero, add_zero]
    field_simp
    ring
  have dκ : ∀ t, 0 ≤ t → HasDerivAt κ (κ t * (1 - κ t) * ω t) t := fun t ht =>
    (acemogluGuerrieri_kappa_hasDerivAt hv hε (h.K_pos t ht) (h.L_pos t ht) (h.A₁_pos t ht)
      (h.A₂_pos t ht) (dK t ht) (h.labour t ht) (h.tech₁ t ht) (h.tech₂ t ht)).congr_deriv (by
        simp only [hω, hκdef, hG]; ring)
  have dlam : ∀ t, 0 ≤ t → HasDerivAt (fun s => E.lam (κ s))
      (E.lam (κ t) * (1 - E.lam (κ t)) * ω t) t := fun t ht => by
    refine ((acemogluGuerrieri_lam_hasDerivAt hv (k0 t) (k1 t)).comp t (dκ t ht)).congr_deriv ?_
    have := (k0 t).ne'; have : 1 - κ t ≠ 0 := by linarith [k1 t]
    field_simp
  -- paths given on `[0, ∞)` agree near `t > 0`
  have near : ∀ {X Z : ℝ → ℝ} {t : ℝ}, (∀ s, 0 ≤ s → X s = Z s) → 0 < t → X =ᶠ[𝓝 t] Z :=
    fun hXZ ht => by filter_upwards [Ioi_mem_nhds ht] with s hs using hXZ s (le_of_lt hs)
  have dK₁ : ∀ t, 0 < t → HasDerivAt K₁ ((z t + (1 - κ t) * ω t) * K₁ t) t := fun t ht => by
    refine (((dκ t ht.le).mul (dK t ht.le)).congr_of_eventuallyEq
      (near (fun s hs => (hst s hs).1) ht)).congr_deriv ?_
    rw [(hst t ht.le).1]; ring
  have dK₂ : ∀ t, 0 < t → HasDerivAt K₂ ((z t - κ t * ω t) * K₂ t) t := fun t ht => by
    refine ((((dκ t ht.le).const_sub 1).mul (dK t ht.le)).congr_of_eventuallyEq
      (near (fun s hs => (hst s hs).2.1) ht)).congr_deriv ?_
    rw [(hst t ht.le).2.1]; ring
  have dL₁ : ∀ t, 0 < t → HasDerivAt L₁ ((n + (1 - E.lam (κ t)) * ω t) * L₁ t) t := fun t ht => by
    refine (((dlam t ht.le).mul (h.labour t ht.le)).congr_of_eventuallyEq
      (near (fun s hs => (hst s hs).2.2.1) ht)).congr_deriv ?_
    rw [(hst t ht.le).2.2.1]; ring
  have dL₂ : ∀ t, 0 < t → HasDerivAt L₂ ((n - E.lam (κ t) * ω t) * L₂ t) t := fun t ht => by
    refine ((((dlam t ht.le).const_sub 1).mul (h.labour t ht.le)).congr_of_eventuallyEq
      (near (fun s hs => (hst s hs).2.2.2.1) ht)).congr_deriv ?_
    rw [(hst t ht.le).2.2.2.1]; ring
  have pK₁ := fun t (ht : 0 < t) => (h.static t ht.le).K₁_pos
  have pK₂ := fun t (ht : 0 < t) => (h.static t ht.le).K₂_pos
  have pL₁ := fun t (ht : 0 < t) => (h.static t ht.le).L₁_pos
  have pL₂ := fun t (ht : 0 < t) => (h.static t ht.le).L₂_pos
  have lz₁ : Tendsto (fun t => z t + (1 - κ t) * ω t) atTop (𝓝 (n + G)) := by
    have := lz.add ((hκ.const_sub 1).mul lω)
    simpa using this
  have lz₂ : Tendsto (fun t => z t - κ t * ω t) atTop (𝓝 (n + G - W)) := by
    have := lz.sub (hκ.mul lω)
    simpa using this
  have ln₁ : Tendsto (fun t => n + (1 - E.lam (κ t)) * ω t) atTop (𝓝 n) := by
    have := ((hlam.const_sub 1).mul lω).const_add n
    simpa using this
  have ln₂ : Tendsto (fun t => n - E.lam (κ t) * ω t) atTop (𝓝 (n - W)) := by
    have := (hlam.mul lω).const_sub n
    simpa using this
  have dY₁ := fun t (ht : 0 < t) => acemogluGuerrieri_sectorOutput_growth (α := E.α₁)
    (h.A₁_pos t ht.le) (pK₁ t ht) (pL₁ t ht) (h.tech₁ t ht.le) (dK₁ t ht) (dL₁ t ht)
  have dY₂ := fun t (ht : 0 < t) => acemogluGuerrieri_sectorOutput_growth (α := E.α₂)
    (h.A₂_pos t ht.le) (pK₂ t ht) (pL₂ t ht) (h.tech₂ t ht.le) (dK₂ t ht) (dL₂ t ht)
  have pY₁ := fun t (ht : 0 < t) => acemogluGuerrieri_sectorOutput_pos (α := E.α₁)
    (h.A₁_pos t ht.le) (pK₁ t ht) (pL₁ t ht)
  have pY₂ := fun t (ht : 0 < t) => acemogluGuerrieri_sectorOutput_pos (α := E.α₂)
    (h.A₂_pos t ht.le) (pK₂ t ht) (pL₂ t ht)
  have hGa : a₁ = (1 - E.α₁) * G := by rw [hG]; field_simp
  have lg₁ : Tendsto (fun t => a₁ + E.α₁ * (z t + (1 - κ t) * ω t) +
      (1 - E.α₁) * (n + (1 - E.lam (κ t)) * ω t)) atTop (𝓝 (n + G)) := by
    have := ((lz₁.const_mul E.α₁).const_add a₁).add (ln₁.const_mul (1 - E.α₁))
    rwa [show a₁ + E.α₁ * (n + G) + (1 - E.α₁) * n = n + G by
      linear_combination hGa] at this
  have lg₂ : Tendsto (fun t => a₂ + E.α₂ * (z t - κ t * ω t) +
      (1 - E.α₂) * (n - E.lam (κ t) * ω t)) atTop
        (𝓝 (n + E.ε * a₂ + (1 - E.ε * (1 - E.α₂)) * G)) := by
    have := ((lz₂.const_mul E.α₂).const_add a₂).add (ln₂.const_mul (1 - E.α₂))
    rwa [show a₂ + E.α₂ * (n + G - W) + (1 - E.α₂) * (n - W) =
      n + E.ε * a₂ + (1 - E.ε * (1 - E.α₂)) * G by rw [hW]; ring] at this
  -- output `Y = η(κ)Y₁`
  set N : ℝ → ℝ := fun t => 1 + E.α₁ / E.α₂ * ((1 - κ t) / κ t) with hN
  have pN : ∀ t, 0 < N t := fun t => by
    have := k0 t; have : 0 < 1 - κ t := by linarith [k1 t]
    simp only [hN]; positivity
  have dη : ∀ t, 0 ≤ t → HasDerivAt (fun s => E.eta (κ s)) ((-(E.ε / (E.ε - 1)) *
      (E.α₁ / E.α₂ * ((1 - κ t) / κ t) * ω t / N t)) * E.eta (κ t)) t := fun t ht => by
    have hk := (k0 t).ne'
    have dN : HasDerivAt N (-(E.α₁ / E.α₂ * ((1 - κ t) / κ t) * ω t)) t := by
      refine ((((dκ t ht).const_sub 1).div (dκ t ht) hk).const_mul (E.α₁ / E.α₂)
        |>.const_add 1).congr_deriv ?_
      field_simp
      ring
    have h1 := (dN.rpow_const (p := E.ε / (E.ε - 1)) (Or.inl (pN t).ne')).const_mul
      (E.γ ^ (E.ε / (E.ε - 1)))
    refine h1.congr_deriv ?_
    rw [rpow_sub_one (pN t).ne']
    unfold AcemogluGuerrieri.eta
    change _ = _ * (E.γ ^ (E.ε / (E.ε - 1)) * N t ^ (E.ε / (E.ε - 1)))
    have := (pN t).ne'
    field_simp
  have hYeq : ∀ t, 0 ≤ t → E.finalOutput (A₁ t) (A₂ t) (K₁ t) (K₂ t) (L₁ t) (L₂ t) =
      E.eta (κ t) * sectorOutput E.α₁ (A₁ t) (K₁ t) (L₁ t) := fun t ht => by
    obtain ⟨e1, e2, e3, e4, -, -⟩ := hst t ht
    have := equation_20_81 hv hε (h.K_pos t ht) (h.L_pos t ht) (h.A₁_pos t ht) (h.A₂_pos t ht)
      (acemogluGuerrieri_static_exists_unique hv (h.K_pos t ht) (h.L_pos t ht) (h.A₁_pos t ht)
        (h.A₂_pos t ht)).1
    rw [e1, e2, e3, e4]
    exact this
  have pη : ∀ t, 0 < E.eta (κ t) := fun t => by
    unfold AcemogluGuerrieri.eta
    exact mul_pos (rpow_pos_of_pos hγ _) (rpow_pos_of_pos (pN t) _)
  have lηr : Tendsto (fun t => -(E.ε / (E.ε - 1)) *
      (E.α₁ / E.α₂ * ((1 - κ t) / κ t) * ω t / N t)) atTop (𝓝 0) := by
    have h1 := ((hκ.const_sub 1).div hκ one_ne_zero).const_mul (E.α₁ / E.α₂)
    have h2 := ((h1.mul lω).div (h1.const_add 1) (by norm_num)).const_mul (-(E.ε / (E.ε - 1)))
    simpa using h2
  have rw66 : n + G - W = n - (1 - E.ε) * a₂ + (1 + (1 - E.ε) * (1 - E.α₂)) * G := by
    rw [hW]; ring
  have rw68 : n - W = n - (1 - E.ε) * (1 - E.α₂) * (a₂ / (1 - E.α₂) - G) := by
    rw [hW]; field_simp
  have lgc : Tendsto (fun t => (r t - ρ) / θ) atTop (𝓝 G) := by
    have := (hr.sub_const ρ).div_const θ
    rwa [show (ρ + θ * G - ρ) / θ = G by field_simp; ring] at this
  refine ⟨?_, ?_, ?_, ?_, acemogluGuerrieri_growthRate_of pY₁ dY₁ lg₁,
    acemogluGuerrieri_growthRate_of (fun t ht => h.K_pos t ht.le) (fun t ht => dK t ht.le) lz,
    acemogluGuerrieri_growthRate_of pK₁ dK₁ lz₁,
    acemogluGuerrieri_growthRate_of (fun t ht => h.c_pos t ht.le) (fun t ht => h.euler t ht.le)
      lgc, ?_,
    acemogluGuerrieri_growthRate_of pY₂ dY₂ lg₂, acemogluGuerrieri_growthRate_of pL₁ dL₁ ln₁, ?_,
    ?_, hr⟩
  · refine hκ.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hst t ht).1]
    have := (h.K_pos t ht).ne'
    field_simp
    rfl
  · refine hlam.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hst t ht).2.2.1]
    have := (h.L_pos t ht).ne'
    field_simp
    rfl
  · refine acemogluGuerrieri_growthRate_of (x := fun t => -(E.ε / (E.ε - 1)) *
      (E.α₁ / E.α₂ * ((1 - κ t) / κ t) * ω t / N t) + (a₁ + E.α₁ * (z t + (1 - κ t) * ω t) +
      (1 - E.α₁) * (n + (1 - E.lam (κ t)) * ω t))) (fun t ht => ?_) (fun t ht => ?_) ?_
    · rw [hYeq t ht.le]; exact mul_pos (pη t) (pY₁ t ht)
    · refine (((dη t ht.le).mul (dY₁ t ht)).congr_of_eventuallyEq (near hYeq ht)).congr_deriv ?_
      rw [hYeq t ht.le]; ring
    · have := lηr.add lg₁
      rwa [zero_add] at this
  · refine acemogluGuerrieri_growthRate_of (x := fun t => n + (r t - ρ) / θ)
      (fun t ht => mul_pos (h.L_pos t ht.le) (h.c_pos t ht.le)) (fun t ht => ?_)
      (lgc.const_add n)
    exact ((h.labour t ht.le).mul (h.euler t ht.le)).congr_deriv (by ring)
  · rw [← rw66]
    exact acemogluGuerrieri_growthRate_of pK₂ dK₂ lz₂
  · rw [← rw68]
    exact acemogluGuerrieri_growthRate_of pL₂ dL₂ ln₂
  · refine (acemogluGuerrieri_sigmaK_tendsto hv hκ).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (hcs t ht).2.1.symm

end Path3

end AcemogluGuerrieriCGPAsymptotics

end Acemoglu.StructuralChange
