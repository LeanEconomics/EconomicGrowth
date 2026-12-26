/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.ExponentialDichotomy

/-! # The Lyapunov–Perron integral equation (for Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, the analytic core.
Let `L` be a linear map on `ℝⁿ` with an exponential dichotomy: projections `P_s + P_u = 1`,
`P_u` commuting with `e^{tL}`, and `‖e^{tL} P_s v‖ ≤ K e^{-αt} ‖v‖`,
`‖e^{-tL} P_u v‖ ≤ K e^{-αt} ‖v‖` for `t ≥ 0`. Let `N` be globally `ℓ`-Lipschitz with
`N 0 = 0` and `3Kℓ/α ≤ 1/2`. For `e = P_s e` the Lyapunov–Perron equation

`u(t) = e^{tL} e + ∫₀ᵗ e^{(t-s)L} P_s N(u(s)) ds - ∫ₜ^∞ e^{(t-s)L} P_u N(u(s)) ds`

is solved by Banach's fixed point theorem in the space of bounded continuous functions, after the
weight `e^{αt/2}` (so the solution decays). In the form used here the solution is
`u(t) = e^{tL}(e - J + ∫₀ᵗ e^{-sL} N(u(s)) ds)` with `J = ∫₀^∞ e^{-sL} P_u N(u(s)) ds`
(`lpCore`); the two forms agree (`lp_key_estimate`).

* `lp_key_estimate`: the weighted estimate of the integral terms, `≤ 3KD/α`.
* `lp_core_diff`: the contraction estimate, `≤ K‖e - e'‖ + 3Kℓ‖w - v‖/α`.
* `lp_core_hasDerivAt`: `u̇ = Lu + N(u)` (variation of constants).
* `lyapunovPerron_stable`: for every `e = P_s e` a solution of `u̇ = Lu + N(u)` on `[0, ∞)` with
  `u(0) = e + h(e)`, `u → 0`, `‖u(t)‖ ≤ 2K‖e‖`, where `h` is continuous (Lipschitz), `h 0 = 0`
  and `P_u h = h`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace MeasureTheory
open scoped NNReal BoundedContinuousFunction

section LyapunovPerron

variable {n : ℕ}

/-- `∫₀ᵗ e^{-c(t-s)} ds ≤ 1/c`. -/
theorem lp_kernel_interval {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) ≤ 1 / c := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (-c * (t - s)) / c)
      (Real.exp (-c * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -c * (t - s)) c s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-c)
    have := h1.exp.div_const c
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => Real.exp (-c * (t - s))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have : 0 < Real.exp (-c * (t - 0)) / c := by positivity
  linarith

/-- `e^{-c(s-t)}` is integrable on `(t, ∞)` with integral `1/c`. -/
theorem lp_kernel_Ioi {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IntegrableOn (fun s => Real.exp (-c * (s - t))) (Ioi t) ∧
      ∫ s in Ioi t, Real.exp (-c * (s - t)) = 1 / c := by
  have he : (fun s => Real.exp (-c * (s - t))) = fun s => Real.exp (c * t) * Real.exp (-c * s) := by
    funext s
    rw [← Real.exp_add]
    ring_nf
  have hint : IntegrableOn (fun s => Real.exp (-c * (s - t))) (Ioi t) := by
    rw [he]
    exact (exp_neg_integrableOn_Ioi t hc).const_mul _
  refine ⟨hint, ?_⟩
  have hd : ∀ s ∈ Ioi t, HasDerivAt (fun s => -Real.exp (-c * (s - t)) / c)
      (Real.exp (-c * (s - t))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -c * (s - t)) (-c) s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul (-c)
    have := (h1.exp.neg).div_const c
    convert this using 1
    field_simp
  have hlim : Tendsto (fun s => -Real.exp (-c * (s - t)) / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * (s - t)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hc) (tendsto_atTop_add_const_right _ _
        tendsto_id)
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const c
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous fun s =>
    -Real.exp (-c * (s - t)) / c).continuousWithinAt hd hint hlim]
  simp
  ring

/-- The integrand `e^{-sL} P_u Δ(s)` is integrable on `(0, ∞)` when `Δ` is continuous and bounded
on `[0, ∞)`. -/
theorem lp_integrableOn_unstable (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Δ : ℝ → Fin n → ℝ} (hΔ : Continuous Δ) {D : ℝ} (hD : ∀ s, 0 ≤ s → ‖Δ s‖ ≤ D) :
    IntegrableOn (fun s => exp ((-s) • L) (Pu (Δ s))) (Ioi 0) := by
  have hc : Continuous fun s : ℝ => exp ((-s) • L) (Pu (Δ s)) :=
    ((dichotomy_exp_continuous L).comp continuous_neg).clm_apply (Pu.continuous.comp hΔ)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).const_mul (K * D))
    hc.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  calc ‖exp ((-s) • L) (Pu (Δ s))‖ ≤ K * Real.exp (-α * s) * ‖Δ s‖ := hu s hs0 _
    _ ≤ K * Real.exp (-α * s) * D := mul_le_mul_of_nonneg_left (hD s hs0) (by positivity)
    _ = K * D * Real.exp (-α * s) := by ring

/-- The weighted Lyapunov–Perron estimate: if `‖Δ(s)‖ ≤ D e^{-αs/2}` on `[0, ∞)`, then for
`t ≥ 0`, `e^{αt/2} ‖e^{tL}(-∫₀^∞ e^{-sL} P_u Δ + ∫₀ᵗ e^{-sL} Δ)‖ ≤ 3KD/α`. Inside, the vector
equals `∫₀ᵗ e^{(t-s)L} P_s Δ - ∫ₜ^∞ e^{(t-s)L} P_u Δ`. -/
theorem lp_key_estimate (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v)
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Δ : ℝ → Fin n → ℝ} (hΔ : Continuous Δ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s, 0 ≤ s → ‖Δ s‖ ≤ D * Real.exp (-(α / 2) * s)) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (α / 2 * t) • exp (t • L) (-(∫ s in Ioi 0, exp ((-s) • L) (Pu (Δ s))) +
      ∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s))‖ ≤ 3 * K * D / α := by
  have hexpc : ∀ g : ℝ → ℝ, Continuous g → Continuous fun s => exp (g s • L) :=
    fun g hg => (dichotomy_exp_continuous L).comp hg
  have cf1 : Continuous fun s => exp ((t - s) • L) (Ps (Δ s)) :=
    (hexpc _ (continuous_const.sub continuous_id)).clm_apply (Ps.continuous.comp hΔ)
  have cf2 : Continuous fun s => exp ((t - s) • L) (Pu (Δ s)) :=
    (hexpc _ (continuous_const.sub continuous_id)).clm_apply (Pu.continuous.comp hΔ)
  have cψ : Continuous fun s => exp ((-s) • L) (Δ s) :=
    (hexpc _ continuous_neg).clm_apply hΔ
  have hDb : ∀ s, 0 ≤ s → ‖Δ s‖ ≤ D := fun s hs => (hD s hs).trans (by
    have : Real.exp (-(α / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith)
  have hφint := lp_integrableOn_unstable L Pu hK hα hu hΔ hDb
  have e1 : (fun s => exp (t • L) (exp ((-s) • L) (Pu (Δ s)))) =
      fun s => exp ((t - s) • L) (Pu (Δ s)) := by
    funext s
    rw [← dichotomy_exp_add_apply, ← sub_eq_add_neg]
  have e2 : (fun s => exp (t • L) (exp ((-s) • L) (Δ s))) =
      fun s => exp ((t - s) • L) (Ps (Δ s)) + exp ((t - s) • L) (Pu (Δ s)) := by
    funext s
    rw [← dichotomy_exp_add_apply, ← sub_eq_add_neg, ← map_add, hsum]
  have hf2int : IntegrableOn (fun s => exp ((t - s) • L) (Pu (Δ s))) (Ioi 0) := by
    have := (exp (t • L)).integrable_comp hφint
    rwa [e1] at this
  have hJ : exp (t • L) (∫ s in Ioi 0, exp ((-s) • L) (Pu (Δ s))) =
      ∫ s in Ioi 0, exp ((t - s) • L) (Pu (Δ s)) := by
    rw [← ContinuousLinearMap.integral_comp_comm _ hφint, e1]
  have hI : exp (t • L) (∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s)) =
      (∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) +
        ∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Pu (Δ s)) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (cψ.intervalIntegrable 0 t), e2,
      intervalIntegral.integral_add (cf1.intervalIntegrable _ _) (cf2.intervalIntegrable _ _)]
  have hsplit := intervalIntegral.integral_interval_add_Ioi hf2int
    (hf2int.mono_set (Ioi_subset_Ioi ht))
  rw [map_add, map_neg, hJ, hI, ← hsplit]
  have hvec : -((∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Pu (Δ s))) +
      ∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s))) +
      ((∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) +
        ∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Pu (Δ s))) =
      (∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) -
        ∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s)) := by abel
  rw [hvec]
  set c := α / 2
  have hc : 0 < c := by positivity
  -- the interval part
  have hb1 : ‖∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))‖ ≤
      K * D * Real.exp (-c * t) * (1 / c) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
      (f := fun s => exp ((t - s) • L) (Ps (Δ s)))
      (g := fun s => K * D * Real.exp (-c * t) * Real.exp (-c * (t - s)))
      (Eventually.of_forall fun s hsI => by
        have hts : 0 ≤ t - s := by linarith [hsI.2]
        calc ‖exp ((t - s) • L) (Ps (Δ s))‖ ≤ K * Real.exp (-α * (t - s)) * ‖Δ s‖ :=
              hs _ hts _
          _ ≤ K * Real.exp (-α * (t - s)) * (D * Real.exp (-c * s)) :=
              mul_le_mul_of_nonneg_left (hD s hsI.1.le) (by positivity)
          _ = K * D * Real.exp (-c * t) * Real.exp (-c * (t - s)) := by
              have : Real.exp (-α * (t - s)) * Real.exp (-c * s) =
                  Real.exp (-c * t) * Real.exp (-c * (t - s)) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                simp only [c]
                ring
              calc K * Real.exp (-α * (t - s)) * (D * Real.exp (-c * s))
                  = K * D * (Real.exp (-α * (t - s)) * Real.exp (-c * s)) := by ring
                _ = _ := by rw [this]; ring)
      ((by fun_prop : Continuous fun s =>
        K * D * Real.exp (-c * t) * Real.exp (-c * (t - s))).intervalIntegrable 0 t)
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (lp_kernel_interval hc t) (by positivity)
  -- the tail part
  have hb2 : ‖∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s))‖ ≤
      K * D * Real.exp (-c * t) * (1 / α) := by
    obtain ⟨hki, hkv⟩ := lp_kernel_Ioi hα t
    have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi t))
      (f := fun s => exp ((t - s) • L) (Pu (Δ s)))
      (g := fun s => K * D * Real.exp (-c * t) * Real.exp (-α * (s - t)))
      (hki.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
        have hst : 0 ≤ s - t := by linarith [mem_Ioi.1 hs]
        have hs0 : 0 ≤ s := ht.trans (le_of_lt hs)
        have hts : t - s = -(s - t) := by ring
        rw [hts]
        calc ‖exp ((-(s - t)) • L) (Pu (Δ s))‖ ≤ K * Real.exp (-α * (s - t)) * ‖Δ s‖ :=
              hu _ hst _
          _ ≤ K * Real.exp (-α * (s - t)) * (D * Real.exp (-c * s)) :=
              mul_le_mul_of_nonneg_left (hD s hs0) (by positivity)
          _ ≤ K * Real.exp (-α * (s - t)) * (D * Real.exp (-c * t)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 ?_) hD0) (by positivity)
              nlinarith [mem_Ioi.1 hs, hc]
          _ = K * D * Real.exp (-c * t) * Real.exp (-α * (s - t)) := by ring))
    refine hle.trans ?_
    rw [integral_const_mul, hkv]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsub := norm_sub_le (∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s)))
    (∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s)))
  have hcancel : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (c * t) * ‖(∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) -
        ∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s))‖
      ≤ Real.exp (c * t) * (K * D * Real.exp (-c * t) * (1 / c) +
          K * D * Real.exp (-c * t) * (1 / α)) :=
        mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hb1 hb2)) (Real.exp_pos _).le
    _ = (Real.exp (c * t) * Real.exp (-c * t)) * (K * D * (1 / c + 1 / α)) := by ring
    _ = 3 * K * D / α := by
        rw [hcancel]
        simp only [c]
        field_simp
        ring

/-- The nonlinearity along a weighted function `w`: `N(e^{-αs/2} w(s))`. -/
noncomputable def lpG (Nt : (Fin n → ℝ) → Fin n → ℝ) (α : ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) (s : ℝ) :
    Fin n → ℝ :=
  Nt (Real.exp (-(α / 2) * s) • w s)

/-- The unstable correction `J(w) = ∫₀^∞ e^{-sL} P_u N(u(s)) ds`. -/
noncomputable def lpJ (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Nt : (Fin n → ℝ) → Fin n → ℝ)
    (α : ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) : Fin n → ℝ :=
  ∫ s in Ioi 0, exp ((-s) • L) (Pu (lpG Nt α w s))

/-- The Lyapunov–Perron operator before weighting:
`u(t) = e^{tL}(e - J(w) + ∫₀ᵗ e^{-sL} N(u(s)) ds)`. -/
noncomputable def lpCore (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Nt : (Fin n → ℝ) → Fin n → ℝ)
    (α : ℝ) (e : Fin n → ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  exp (t • L) (e - lpJ L Pu Nt α w + ∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α w s))

theorem lp_G_continuous {Nt : (Fin n → ℝ) → Fin n → ℝ} (hN : Continuous Nt) (α : ℝ)
    (w : ℝ →ᵇ (Fin n → ℝ)) : Continuous (lpG Nt α w) :=
  hN.comp ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(α / 2) * s)).smul w.continuous)

theorem lp_G_diff {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (α : ℝ)
    (w v : ℝ →ᵇ (Fin n → ℝ)) (s : ℝ) :
    ‖lpG Nt α w s - lpG Nt α v s‖ ≤ ℓ * Real.exp (-(α / 2) * s) * dist w v := by
  have h := hN.dist_le_mul (Real.exp (-(α / 2) * s) • w s) (Real.exp (-(α / 2) * s) • v s)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  have hwv : ‖w s - v s‖ ≤ dist w v := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist s
  calc ‖lpG Nt α w s - lpG Nt α v s‖
      ≤ ℓ * (Real.exp (-(α / 2) * s) * ‖w s - v s‖) := h
    _ ≤ ℓ * (Real.exp (-(α / 2) * s) * dist w v) := by gcongr
    _ = ℓ * Real.exp (-(α / 2) * s) * dist w v := by ring

theorem lp_G_zero {Nt : (Fin n → ℝ) → Fin n → ℝ} (hN0 : Nt 0 = 0) (α s : ℝ) :
    lpG Nt α 0 s = 0 := by
  simp [lpG, hN0]

theorem lp_G_bound {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt)
    (hN0 : Nt 0 = 0) (α : ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) {s : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) :
    ‖lpG Nt α w s‖ ≤ ℓ * ‖w‖ := by
  have h := lp_G_diff hN α w 0 s
  rw [lp_G_zero hN0, sub_zero, dist_zero_right] at h
  have he : Real.exp (-(α / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine h.trans ?_
  have := norm_nonneg w
  have := ℓ.2
  calc (ℓ : ℝ) * Real.exp (-(α / 2) * s) * ‖w‖ = ℓ * ‖w‖ * Real.exp (-(α / 2) * s) := by ring
    _ ≤ ℓ * ‖w‖ * 1 := by gcongr
    _ = ℓ * ‖w‖ := mul_one _

theorem lp_integrable_J (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w : ℝ →ᵇ (Fin n → ℝ)) :
    IntegrableOn (fun s => exp ((-s) • L) (Pu (lpG Nt α w s))) (Ioi 0) :=
  lp_integrableOn_unstable L Pu hK hα hu (lp_G_continuous hN.continuous α w)
    (fun _ hs => lp_G_bound hN hN0 α w hs hα.le)

theorem lp_J_sub (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w v : ℝ →ᵇ (Fin n → ℝ)) :
    lpJ L Pu Nt α w - lpJ L Pu Nt α v =
      ∫ s in Ioi 0, exp ((-s) • L) (Pu (lpG Nt α w s - lpG Nt α v s)) := by
  rw [lpJ, lpJ, ← integral_sub (lp_integrable_J L Pu hK hα hu hN hN0 w)
    (lp_integrable_J L Pu hK hα hu hN hN0 v)]
  congr 1
  funext s
  rw [map_sub, map_sub]

/-- `J` is Lipschitz: `‖J(w) - J(v)‖ ≤ Kℓ‖w - v‖/α`. -/
theorem lp_J_dist (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w v : ℝ →ᵇ (Fin n → ℝ)) :
    ‖lpJ L Pu Nt α w - lpJ L Pu Nt α v‖ ≤ K * ℓ * dist w v / α := by
  rw [lp_J_sub L Pu hK hα hu hN hN0]
  obtain ⟨hki, hkv⟩ := lp_kernel_Ioi hα 0
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0))
    (f := fun s => exp ((-s) • L) (Pu (lpG Nt α w s - lpG Nt α v s)))
    (g := fun s => K * ℓ * dist w v * Real.exp (-α * (s - 0)))
    (hki.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
      have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
      have h1 := lp_G_diff hN α w v s
      have he : Real.exp (-(α / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hd := dist_nonneg (x := w) (y := v)
      have := ℓ.2
      calc ‖exp ((-s) • L) (Pu (lpG Nt α w s - lpG Nt α v s))‖
          ≤ K * Real.exp (-α * s) * ‖lpG Nt α w s - lpG Nt α v s‖ := hu s hs0 _
        _ ≤ K * Real.exp (-α * s) * (ℓ * Real.exp (-(α / 2) * s) * dist w v) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ K * Real.exp (-α * s) * (ℓ * 1 * dist w v) := by gcongr
        _ = K * ℓ * dist w v * Real.exp (-α * (s - 0)) := by ring_nf))
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, hkv]
  ring

theorem lp_J_zero (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {Nt : (Fin n → ℝ) → Fin n → ℝ}
    (hN0 : Nt 0 = 0) (α : ℝ) : lpJ L Pu Nt α 0 = 0 := by
  simp [lpJ, lp_G_zero hN0]

theorem lp_core_zero (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {Nt : (Fin n → ℝ) → Fin n → ℝ}
    (hN0 : Nt 0 = 0) (α t : ℝ) : lpCore L Pu Nt α 0 0 t = 0 := by
  simp [lpCore, lp_J_zero L Pu hN0, lp_G_zero hN0]

/-- `J(w)` lies in the unstable subspace: `P_u J(w) = J(w)`. -/
theorem lp_J_Pu (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w : ℝ →ᵇ (Fin n → ℝ)) : Pu (lpJ L Pu Nt α w) = lpJ L Pu Nt α w := by
  rw [lpJ, ← ContinuousLinearMap.integral_comp_comm _ (lp_integrable_J L Pu hK hα hu hN hN0 w)]
  congr 1
  funext s
  rw [hcomm, hPu2]

/-- The contraction estimate: for `t ≥ 0` and `P_s(e - e') = e - e'`,
`‖e^{αt/2}(u_{e,w}(t) - u_{e',v}(t))‖ ≤ K‖e - e'‖ + 3Kℓ‖w - v‖/α`. -/
theorem lp_core_diff (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v)
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    {e e' : Fin n → ℝ} (hee : Ps (e - e') = e - e') (w v : ℝ →ᵇ (Fin n → ℝ)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖Real.exp (α / 2 * t) • lpCore L Pu Nt α e w t -
        Real.exp (α / 2 * t) • lpCore L Pu Nt α e' v t‖ ≤
      K * ‖e - e'‖ + 3 * K * ℓ * dist w v / α := by
  have hNc := hN.continuous
  set Δ := fun s => lpG Nt α w s - lpG Nt α v s with hΔdef
  have hΔc : Continuous Δ := (lp_G_continuous hNc α w).sub (lp_G_continuous hNc α v)
  have hJ := lp_J_sub L Pu hK hα hu hN hN0 w v
  have hci : ∀ z : ℝ →ᵇ (Fin n → ℝ), IntervalIntegrable
      (fun s => exp ((-s) • L) (lpG Nt α z s)) volume 0 t := fun z =>
    (((dichotomy_exp_continuous L).comp continuous_neg).clm_apply
      (lp_G_continuous hNc α z)).intervalIntegrable 0 t
  have hI : (∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α w s)) -
      (∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α v s)) =
      ∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s) := by
    rw [← intervalIntegral.integral_sub (hci w) (hci v)]
    congr 1
    funext s
    rw [map_sub]
  have hdiff : Real.exp (α / 2 * t) • lpCore L Pu Nt α e w t -
      Real.exp (α / 2 * t) • lpCore L Pu Nt α e' v t =
      Real.exp (α / 2 * t) • exp (t • L) (e - e') +
        Real.exp (α / 2 * t) • exp (t • L) (-(∫ s in Ioi 0, exp ((-s) • L) (Pu (Δ s))) +
          ∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s)) := by
    rw [← hJ, ← hI]
    simp only [lpCore]
    rw [← smul_sub, ← map_sub, ← smul_add, ← map_add]
    congr 2
    abel
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hs t ht (e - e')
    rw [hee] at h1
    have h2 : Real.exp (α / 2 * t) * Real.exp (-α * t) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    have := norm_nonneg (e - e')
    calc Real.exp (α / 2 * t) * ‖exp (t • L) (e - e')‖
        ≤ Real.exp (α / 2 * t) * (K * Real.exp (-α * t) * ‖e - e'‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = K * ‖e - e'‖ * (Real.exp (α / 2 * t) * Real.exp (-α * t)) := by ring
      _ ≤ K * ‖e - e'‖ * 1 := by gcongr
      _ = K * ‖e - e'‖ := mul_one _
  · have h := lp_key_estimate L Ps Pu hK hα hsum hs hu hΔc (D := ℓ * dist w v)
      (by positivity) (fun s _ => by
        have := lp_G_diff hN α w v s
        calc ‖Δ s‖ ≤ ℓ * Real.exp (-(α / 2) * s) * dist w v := this
          _ = ℓ * dist w v * Real.exp (-(α / 2) * s) := by ring) ht
    refine h.trans (le_of_eq ?_)
    ring

/-- Variation of constants: `u = lpCore` satisfies `u̇ = Lu + N(e^{-αt/2} w(t))`. -/
theorem lp_core_hasDerivAt (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    {Nt : (Fin n → ℝ) → Fin n → ℝ} (hNc : Continuous Nt) {α : ℝ} (e : Fin n → ℝ)
    (w : ℝ →ᵇ (Fin n → ℝ)) (t : ℝ) :
    HasDerivAt (lpCore L Pu Nt α e w) (L (lpCore L Pu Nt α e w t) + lpG Nt α w t) t := by
  have hψc : Continuous fun s => exp ((-s) • L) (lpG Nt α w s) :=
    ((dichotomy_exp_continuous L).comp continuous_neg).clm_apply (lp_G_continuous hNc α w)
  have hI := intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable 0 t)
    (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt
  have hc := hI.const_add (e - lpJ L Pu Nt α w)
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
  have h := hE.clm_apply hc
  have hfun : lpCore L Pu Nt α e w = fun t => exp (t • L) (e - lpJ L Pu Nt α w +
      ∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α w s)) := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  rw [dichotomy_exp_neg_cancel]
  rfl

/-- Acemoglu, Theorem 7.19, MS p. 295, analytic core (Lyapunov–Perron): under an exponential
dichotomy for `L` (constants `K, α`), for a globally `ℓ`-Lipschitz `N` with `N 0 = 0` and
`3Kℓ/α ≤ 1/2`, there is a continuous `h` with `h 0 = 0` and values in the range of `P_u`, such that
for every `e = P_s e` the system `u̇ = Lu + N(u)` has a solution on `[0, ∞)` with
`u(0) = e + h(e)`, `u(t) → 0`, and `‖u(t)‖ ≤ 2K‖e‖`. -/
theorem lyapunovPerron_stable (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, Continuous h ∧ h 0 = 0 ∧ (∀ v, Pu (h v) = h v) ∧
      ∀ e, Ps e = e → ∃ u : ℝ → Fin n → ℝ, u 0 = e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * K * ‖e‖ := by
  have hNc : Continuous Nt := hN.continuous
  have hcoreC : ∀ e w, Continuous (lpCore L Pu Nt α e w) := fun e w =>
    continuous_iff_continuousAt.2 fun t => (lp_core_hasDerivAt L Pu hNc e w t).continuousAt
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hΦex : ∀ (e : Fin n → ℝ) (w : ℝ →ᵇ (Fin n → ℝ)), ∃ Φ : ℝ →ᵇ (Fin n → ℝ), ∀ t,
      Φ t = Real.exp (α / 2 * max t 0) • lpCore L Pu Nt α (Ps e) w (max t 0) := by
    intro e w
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (((by fun_prop : Continuous fun t : ℝ => Real.exp (α / 2 * t)).comp hmax).smul
        ((hcoreC _ w).comp hmax)) (K * ‖Ps e‖ + 3 * K * ℓ * ‖w‖ / α) (fun t => ?_),
      fun t => rfl⟩
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := 0)
      (by rw [sub_zero, hPs2]) w 0 (le_max_right t 0)
    rw [lp_core_zero L Pu hN0, smul_zero, sub_zero, sub_zero, dist_zero_right] at h
    exact h
  choose Φ hΦ using hΦex
  have hcon : ∀ e, ContractingWith (1 / 2) (Φ e) := by
    intro e
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [hΦ, hΦ, dist_eq_norm]
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e)
      (by rw [sub_self, map_zero]) w v (le_max_right t 0)
    rw [sub_self, norm_zero, mul_zero, zero_add] at h
    refine h.trans ?_
    have e1 : 3 * K * ℓ * dist w v / α = (3 * K * ℓ / α) * dist w v := by ring
    rw [e1]
    push_cast
    exact mul_le_mul_of_nonneg_right hℓ dist_nonneg
  have hfix : ∀ e, ∃ w, Function.IsFixedPt (Φ e) w := fun e =>
    ⟨_, (hcon e).fixedPoint_isFixedPt⟩
  choose W hW using hfix
  have hWd : ∀ e e', dist (W e) (W e') ≤ 2 * K * ‖Ps e - Ps e'‖ := by
    intro e e'
    have h := (hcon e).dist_fixedPoint_fixedPoint_of_dist_le' (Φ e') (hW e) (hW e')
      (C := K * ‖Ps e - Ps e'‖) (fun z => by
        rw [BoundedContinuousFunction.dist_le (by positivity)]
        intro t
        rw [hΦ, hΦ, dist_eq_norm]
        have := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e')
          (by rw [map_sub, hPs2, hPs2]) z z (le_max_right t 0)
        rwa [dist_self, mul_zero, zero_div, add_zero] at this)
    refine h.trans (le_of_eq ?_)
    norm_num
    ring
  have hΦ0 : Function.IsFixedPt (Φ 0) 0 := by
    change Φ 0 0 = 0
    ext t
    rw [hΦ, map_zero, lp_core_zero L Pu hN0, smul_zero]
    rfl
  have hW0 : W 0 = 0 := (hcon 0).fixedPoint_unique' (hW 0) hΦ0
  set h : (Fin n → ℝ) → Fin n → ℝ := fun v => -lpJ L Pu Nt α (W v) with hhdef
  have hC : 0 ≤ K * ℓ / α * (2 * K) * ‖Ps‖ := by positivity
  have hlip : ∀ v v', dist (h v) (h v') ≤ (K * ℓ / α * (2 * K) * ‖Ps‖) * dist v v' := by
    intro v v'
    have h1 : dist (h v) (h v') = ‖lpJ L Pu Nt α (W v) - lpJ L Pu Nt α (W v')‖ := by
      rw [dist_eq_norm, hhdef]
      simp only
      rw [neg_sub_neg, norm_sub_rev]
    have h2 := lp_J_dist L Pu hK hα hu hN hN0 (W v) (W v')
    have h3 := hWd v v'
    have h4 : ‖Ps v - Ps v'‖ ≤ ‖Ps‖ * dist v v' := by
      rw [← map_sub, dist_eq_norm]
      exact Ps.le_opNorm _
    rw [h1]
    refine h2.trans ?_
    have hKl : 0 ≤ K * ℓ / α := by positivity
    calc K * ℓ * dist (W v) (W v') / α = (K * ℓ / α) * dist (W v) (W v') := by ring
      _ ≤ (K * ℓ / α) * (2 * K * ‖Ps v - Ps v'‖) := mul_le_mul_of_nonneg_left h3 hKl
      _ ≤ (K * ℓ / α) * (2 * K * (‖Ps‖ * dist v v')) := by gcongr
      _ = _ := by ring
  have hcont : Continuous h :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K * ℓ / α * (2 * K) * ‖Ps‖))
      fun v v' => by rw [Real.coe_toNNReal _ hC]; exact hlip v v').continuous
  refine ⟨h, hcont, by simp [hhdef, hW0, lp_J_zero L Pu hN0], fun v => by
    rw [hhdef]
    simp only [map_neg]
    rw [lp_J_Pu L Pu hK hα hPu2 hcomm hu hN hN0], fun e he => ?_⟩
  set u := lpCore L Pu Nt α e (W e) with hudef
  have hfixt : ∀ t, 0 ≤ t → W e t = Real.exp (α / 2 * t) • u t := by
    intro t ht
    have h1 := congrArg (fun f : ℝ →ᵇ (Fin n → ℝ) => f t) (hW e)
    rw [← h1, hΦ, max_eq_left ht, he]
  have hinv : ∀ t, 0 ≤ t → u t = Real.exp (-(α / 2) * t) • W e t := by
    intro t ht
    rw [hfixt t ht, smul_smul, ← Real.exp_add]
    have : -(α / 2) * t + α / 2 * t = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hGu : ∀ s, 0 ≤ s → lpG Nt α (W e) s = Nt (u s) := by
    intro s hs
    rw [lpG, hinv s hs]
  have hWe : ‖W e‖ ≤ 2 * K * ‖e‖ := by
    have := hWd e 0
    rwa [hW0, dist_zero_right, map_zero, sub_zero, he] at this
  have hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ Real.exp (-(α / 2) * t) * ‖W e‖ := by
    intro t ht
    rw [hinv t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ t)
      (Real.exp_pos _).le
  refine ⟨u, ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [hudef, lpCore, zero_smul, NormedSpace.exp_zero, intervalIntegral.integral_same,
      add_zero, hhdef]
    rw [sub_eq_add_neg]
    rfl
  · have := lp_core_hasDerivAt L Pu hNc (α := α) e (W e) t
    rwa [hGu t ht] at this
  · refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hbd t ht) ?_
    have h1 : Tendsto (fun t : ℝ => -(α / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖W e‖
  · refine (hbd t ht).trans ?_
    have he1 : Real.exp (-(α / 2) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-(α / 2) * t) * ‖W e‖ ≤ 1 * ‖W e‖ :=
          mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
      _ ≤ 2 * K * ‖e‖ := by rw [one_mul]; exact hWe

end LyapunovPerron

end Acemoglu.OptimalControl
