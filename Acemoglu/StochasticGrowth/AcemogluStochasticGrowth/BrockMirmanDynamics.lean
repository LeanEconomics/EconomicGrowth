/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.BrockMirmanLog

/-!
# Dynamics of the log Brock–Mirman model (Acemoglu, Exercises 17.3, 17.6–17.8; pp. 649–650)

* `exercise_17_6`: the policy `π(k, z) = αβzk^α` satisfies the Euler equation when `z` follows a
  general Markov kernel on `(0, ∞)` (the terms cancel under the integral).
* Ergodicity claims of MS pp. 649–650 in the log example (Exercise 17.7(1)):
  `exercise_17_7_1_log` (`ln k′ = ln(αβ) + ln z + α ln k`), `exercise_17_7_1_forget` (two paths
  driven by the same shocks satisfy `|ln k_t − ln k̃_t| = αᵗ|ln k₀ − ln k̃₀| → 0`: the long-run
  behaviour does not depend on `k(0)`), the ergodic interval `[k_lo, k_hi]` of the steady states
  `(αβz)^{1/(1−α)}` at the extreme shocks: `exercise_17_7_1_grow`, `exercise_17_7_1_decline`,
  `exercise_17_7_1_invariant`, `exercise_17_7_1_contract` (Figure 17.1).
* `exercise_17_7_2`: for the two-state chain that stays put with probability `p`, the history that
  never switches has probability `pᵀ → 1` as `p → 1`; along it the capital stock follows the
  certainty path.
* `exercise_17_8`: no feasible policy `B₀ + B₁k^α` solves (17.5) when `δ < 1`
  (`α = β = δ = 1/2`, one shock state).
* `exercise_17_3_*`: the stochastic Solow model `k′ = sf(k, z) + (1 − δ)k`.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory ProbabilityTheory
open Acemoglu.StochasticDynamicProgramming

section GeneralMarkov

variable {α β : ℝ}

/-- **Acemoglu, Exercise 17.6, MS p. 692.** If `z` follows a general Markov process with kernel
`Q` concentrated on `z′ > 0`, the policy `π(k, z) = αβzk^α` still satisfies the stochastic Euler
equation `1/(zk^α − π) = β∫ αz′π^{α−1}/(z′π^α − π(π, z′)) Q(z, dz′)`: each integrand equals
`α/((1 − αβ)π)`, independent of `z′`. -/
theorem exercise_17_6 (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {z k : ℝ} (hz : 0 < z) (hk : 0 < k)
    (hQ : ∀ᵐ z' ∂(Q z), 0 < z') :
    1 / (z * k ^ α - brockMirman_logPolicy α β z k) =
      β * ∫ z', α * z' * brockMirman_logPolicy α β z k ^ (α - 1) /
        (z' * brockMirman_logPolicy α β z k ^ α -
          brockMirman_logPolicy α β z' (brockMirman_logPolicy α β z k)) ∂(Q z) := by
  have hab : α * β < 1 := by nlinarith
  have hka : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set p := brockMirman_logPolicy α β z k with hpdef
  have hp : 0 < p := by simp only [hpdef, brockMirman_logPolicy]; positivity
  have hae : (fun z' => α * z' * p ^ (α - 1) / (z' * p ^ α - brockMirman_logPolicy α β z' p))
      =ᵐ[Q z] fun _ => α / ((1 - α * β) * p) := by
    filter_upwards [hQ] with z' hz' using brockMirman_euler_term hα0 hα1 hβ1 hz' hp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  simp only [hpdef, brockMirman_logPolicy]
  have h1 : (1 - α * β) ≠ 0 := by linarith
  have h2 : z * k ^ α - α * β * z * k ^ α = (1 - α * β) * (z * k ^ α) := by ring
  rw [h2]
  field_simp

end GeneralMarkov

section Ergodic

variable {α β : ℝ}

/-- **Acemoglu, Exercise 17.7(1), MS p. 692 (log-linear law of motion).** Along the optimal policy
of Example 17.1, `ln k′ = ln(αβ) + ln z + α ln k`. -/
theorem exercise_17_7_1_log (hα0 : 0 < α) (hβ0 : 0 < β) {z k : ℝ} (hz : 0 < z) (hk : 0 < k) :
    Real.log (brockMirman_logPolicy α β z k) =
      Real.log (α * β) + Real.log z + α * Real.log k := by
  unfold brockMirman_logPolicy
  have := Real.rpow_pos_of_pos hk α
  rw [Real.log_mul (by positivity) this.ne', Real.log_mul (by positivity) hz.ne',
    Real.log_rpow hk]

/-- The capital path `k(t + 1) = αβz(t)k(t)^α` driven by a shock sequence `z(t)`, (17.7). -/
noncomputable def brockMirman_path (α β : ℝ) (zs : ℕ → ℝ) (k₀ : ℝ) : ℕ → ℝ
  | 0 => k₀
  | t + 1 => brockMirman_logPolicy α β (zs t) (brockMirman_path α β zs k₀ t)

theorem brockMirman_path_pos (hα0 : 0 < α) (hβ0 : 0 < β) {zs : ℕ → ℝ} (hzs : ∀ t, 0 < zs t)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (t : ℕ) : 0 < brockMirman_path α β zs k₀ t := by
  induction t with
  | zero => exact hk₀
  | succ t ih =>
    simp only [brockMirman_path, brockMirman_logPolicy]
    have := Real.rpow_pos_of_pos ih α
    have := hzs t
    positivity

/-- **Acemoglu, MS pp. 649–650 and Exercise 17.7(1): the long run does not depend on `k(0)`.** Two
capital paths driven by the same shocks from `k₀`, `k̃₀ > 0` satisfy
`|ln k_t − ln k̃_t| = αᵗ |ln k₀ − ln k̃₀|`, which tends to `0` (`0 < α < 1`). This coupling is the
mechanism behind the uniqueness of, and convergence to, the invariant distribution. -/
theorem exercise_17_7_1_forget (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zs : ℕ → ℝ}
    (hzs : ∀ t, 0 < zs t) {k₀ k₀' : ℝ} (hk₀ : 0 < k₀) (hk₀' : 0 < k₀') :
    (∀ t, |Real.log (brockMirman_path α β zs k₀ t) - Real.log (brockMirman_path α β zs k₀' t)| =
      α ^ t * |Real.log k₀ - Real.log k₀'|) ∧
    Tendsto (fun t => |Real.log (brockMirman_path α β zs k₀ t) -
      Real.log (brockMirman_path α β zs k₀' t)|) atTop (𝓝 0) := by
  have h : ∀ t, |Real.log (brockMirman_path α β zs k₀ t) -
      Real.log (brockMirman_path α β zs k₀' t)| = α ^ t * |Real.log k₀ - Real.log k₀'| := by
    intro t
    induction t with
    | zero => simp [brockMirman_path]
    | succ t ih =>
      simp only [brockMirman_path]
      rw [exercise_17_7_1_log hα0 hβ0 (hzs t) (brockMirman_path_pos hα0 hβ0 hzs hk₀ t),
        exercise_17_7_1_log hα0 hβ0 (hzs t) (brockMirman_path_pos hα0 hβ0 hzs hk₀' t)]
      have e : Real.log (α * β) + Real.log (zs t) + α * Real.log (brockMirman_path α β zs k₀ t) -
          (Real.log (α * β) + Real.log (zs t) + α * Real.log (brockMirman_path α β zs k₀' t)) =
          α * (Real.log (brockMirman_path α β zs k₀ t) -
            Real.log (brockMirman_path α β zs k₀' t)) := by ring
      rw [e, abs_mul, abs_of_pos hα0, ih, pow_succ]
      ring
  refine ⟨h, ?_⟩
  simp only [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const
    |Real.log k₀ - Real.log k₀'|

/-- The steady state `(αβz)^{1/(1−α)}` of `k ↦ αβzk^α` at a fixed shock `z`. -/
noncomputable def brockMirman_kSS (α β z : ℝ) : ℝ := (α * β * z) ^ (1 / (1 - α))

theorem brockMirman_log_kSS (hα0 : 0 < α) (hβ0 : 0 < β) {z : ℝ} (hz : 0 < z) :
    Real.log (brockMirman_kSS α β z) = (Real.log (α * β) + Real.log z) / (1 - α) := by
  unfold brockMirman_kSS
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hz.ne']
  ring

theorem brockMirman_kSS_pos (hα0 : 0 < α) (hβ0 : 0 < β) {z : ℝ} (hz : 0 < z) :
    0 < brockMirman_kSS α β z := Real.rpow_pos_of_pos (by positivity) _

/-- **Acemoglu, Exercise 17.7(1) and Figure 17.1: capital grows when it is small.** If
`k < k_lo = (αβz₁)^{1/(1−α)}` (the steady state at the lowest shock), then `k′ > k` whatever the
shock `z ≥ z₁`. -/
theorem exercise_17_7_1_grow (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zlo z k : ℝ}
    (hzlo : 0 < zlo) (hz : zlo ≤ z) (hk : 0 < k) (hlt : k < brockMirman_kSS α β zlo) :
    k < brockMirman_logPolicy α β z k := by
  have hz0 : 0 < z := hzlo.trans_le hz
  have hp : 0 < brockMirman_logPolicy α β z k := by
    unfold brockMirman_logPolicy; have := Real.rpow_pos_of_pos hk α; positivity
  rw [← Real.log_lt_log_iff hk hp, exercise_17_7_1_log hα0 hβ0 hz0 hk]
  rw [← Real.log_lt_log_iff hk (brockMirman_kSS_pos hα0 hβ0 hzlo),
    brockMirman_log_kSS hα0 hβ0 hzlo, lt_div_iff₀ (by linarith)] at hlt
  have := Real.log_le_log hzlo hz
  nlinarith

/-- **Acemoglu, Exercise 17.7(1) and Figure 17.1: capital declines when it is large.** If
`k > k_hi = (αβz_N)^{1/(1−α)}`, then `k′ < k` whatever the shock `z ≤ z_N`. -/
theorem exercise_17_7_1_decline (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zhi z k : ℝ}
    (hz0 : 0 < z) (hz : z ≤ zhi) (hgt : brockMirman_kSS α β zhi < k) :
    brockMirman_logPolicy α β z k < k := by
  have hzhi : 0 < zhi := hz0.trans_le hz
  have hk : 0 < k := (brockMirman_kSS_pos hα0 hβ0 hzhi).trans hgt
  have hp : 0 < brockMirman_logPolicy α β z k := by
    unfold brockMirman_logPolicy; have := Real.rpow_pos_of_pos hk α; positivity
  rw [← Real.log_lt_log_iff hp hk, exercise_17_7_1_log hα0 hβ0 hz0 hk]
  rw [← Real.log_lt_log_iff (brockMirman_kSS_pos hα0 hβ0 hzhi) hk,
    brockMirman_log_kSS hα0 hβ0 hzhi, div_lt_iff₀ (by linarith)] at hgt
  have := Real.log_le_log hz0 hz
  nlinarith

/-- **Acemoglu, Exercise 17.7(1): the ergodic set.** With shocks in `[z₁, z_N]`, the interval
`[k_lo, k_hi]` between the steady states at the extreme shocks is invariant under the policy. -/
theorem exercise_17_7_1_invariant (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zlo zhi z k : ℝ}
    (hzlo : 0 < zlo) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi)
    (hk : k ∈ Icc (brockMirman_kSS α β zlo) (brockMirman_kSS α β zhi)) :
    brockMirman_logPolicy α β z k ∈ Icc (brockMirman_kSS α β zlo) (brockMirman_kSS α β zhi) := by
  have hz0 : 0 < z := hzlo.trans_le hz1
  have hzhi : 0 < zhi := hz0.trans_le hz2
  have hk0 : 0 < k := (brockMirman_kSS_pos hα0 hβ0 hzlo).trans_le hk.1
  have hp : 0 < brockMirman_logPolicy α β z k := by
    unfold brockMirman_logPolicy; have := Real.rpow_pos_of_pos hk0 α; positivity
  have hlo := brockMirman_kSS_pos hα0 hβ0 hzlo
  have hhi := brockMirman_kSS_pos hα0 hβ0 hzhi
  obtain ⟨h1, h2⟩ := hk
  rw [← Real.log_le_log_iff hlo hk0, brockMirman_log_kSS hα0 hβ0 hzlo,
    div_le_iff₀ (by linarith)] at h1
  rw [← Real.log_le_log_iff hk0 hhi, brockMirman_log_kSS hα0 hβ0 hzhi,
    le_div_iff₀ (by linarith)] at h2
  have hl1 := Real.log_le_log hzlo hz1
  have hl2 := Real.log_le_log hz0 hz2
  constructor
  · rw [← Real.log_le_log_iff hlo hp, brockMirman_log_kSS hα0 hβ0 hzlo,
      exercise_17_7_1_log hα0 hβ0 hz0 hk0, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [← Real.log_le_log_iff hp hhi, brockMirman_log_kSS hα0 hβ0 hzhi,
      exercise_17_7_1_log hα0 hβ0 hz0 hk0, le_div_iff₀ (by linarith)]
    nlinarith

/-- **Acemoglu, Exercise 17.7(1): attraction to the ergodic set.** With shocks in `[z₁, z_N]`, the
log-distance above `k_hi` and below `k_lo` shrinks by the factor `α` each period:
`ln k′ − ln k_hi ≤ α(ln k − ln k_hi)` and `ln k_lo − ln k′ ≤ α(ln k_lo − ln k)`. -/
theorem exercise_17_7_1_contract (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zlo zhi z k : ℝ}
    (hzlo : 0 < zlo) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi) (hk : 0 < k) :
    Real.log (brockMirman_logPolicy α β z k) - Real.log (brockMirman_kSS α β zhi) ≤
        α * (Real.log k - Real.log (brockMirman_kSS α β zhi)) ∧
      Real.log (brockMirman_kSS α β zlo) - Real.log (brockMirman_logPolicy α β z k) ≤
        α * (Real.log (brockMirman_kSS α β zlo) - Real.log k) := by
  have hz0 : 0 < z := hzlo.trans_le hz1
  have hzhi : 0 < zhi := hz0.trans_le hz2
  rw [exercise_17_7_1_log hα0 hβ0 hz0 hk, brockMirman_log_kSS hα0 hβ0 hzhi,
    brockMirman_log_kSS hα0 hβ0 hzlo]
  have hl1 := Real.log_le_log hzlo hz1
  have hl2 := Real.log_le_log hz0 hz2
  have h1α : 0 < 1 - α := by linarith
  have e1 : ∀ M : ℝ, M - M / (1 - α) = -(α * (M / (1 - α))) := fun M => by field_simp; ring
  constructor
  · have := e1 (Real.log (α * β) + Real.log zhi)
    nlinarith
  · have := e1 (Real.log (α * β) + Real.log zlo)
    nlinarith

end Ergodic

section Persistence

variable {N : ℕ}

/-- The two-state chain that stays in its current state with probability `p`. -/
def brockMirman_stayChain (p : ℝ) : Fin 2 → Fin 2 → ℝ := fun j j' => if j = j' then p else 1 - p

theorem brockMirman_stayChain_isTransition {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    finiteChain_IsTransition (brockMirman_stayChain p) := by
  refine ⟨fun j j' => ?_, fun j' => ?_⟩
  · unfold brockMirman_stayChain; split_ifs <;> linarith
  · fin_cases j' <;> simp [brockMirman_stayChain, Fin.sum_univ_two]

theorem brockMirman_lastState_const {Z : Type*} (z₀ : Z) (t : ℕ) :
    StokeyLucasPrescott.StochasticDP.lastState z₀ (fun _ : Fin t => z₀) = z₀ := by
  cases t <;> rfl

/-- **Acemoglu, Exercise 17.7(2), MS p. 692.** For the two-state chain that persists with
probability `p`, the history in which the shock never switches up to date `T` has probability
`pᵀ` (`finiteChain_histProb`), and `pᵀ → 1` as `p → 1`. Along that history the capital stock of
Example 17.1 is the certainty path `k(t + 1) = αβz₀k(t)^α` (`brockMirman_path` with a constant
shock), so for every horizon the stochastic capital path coincides with the certainty one with
probability tending to one. (The text's "converges" is read in this sense.) -/
theorem exercise_17_7_2 {p : ℝ} (z₀ : Fin 2) (T : ℕ) :
    finiteChain_histProb (brockMirman_stayChain p) z₀ T (fun _ => z₀) = p ^ T ∧
      Tendsto (fun p : ℝ => p ^ T) (𝓝 1) (𝓝 1) := by
  refine ⟨?_, by simpa using (continuous_pow T).tendsto (1 : ℝ)⟩
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [finiteChain_histProb]
    have hinit : (Fin.init fun _ : Fin (T + 1) => z₀) = fun _ : Fin T => z₀ := rfl
    rw [hinit, ih, brockMirman_lastState_const]
    simp [brockMirman_stayChain, pow_succ]

end Persistence

section NoClosedForm

/-- The Euler equation (17.5) with `u = ln`, one shock state `z = 1` and depreciation `δ`:
`1/(k^α + (1 − δ)k − π(k)) = β(απ(k)^{α−1} + 1 − δ)/(π(k)^α + (1 − δ)π(k) − π(π(k)))`. -/
def brockMirman_eulerDelta (α β δ : ℝ) (pol : ℝ → ℝ) (k : ℝ) : Prop :=
  1 / (k ^ α + (1 - δ) * k - pol k) =
    β * (α * pol k ^ (α - 1) + (1 - δ)) / (pol k ^ α + (1 - δ) * pol k - pol (pol k))

/-- **Acemoglu, Exercise 17.8, MS p. 692 (restricted to the class of Example 17.1).** "No closed
form exists when `δ < 1`" is not a precise statement; here: with `α = β = δ = 1/2` (and one shock
state), **no** policy of the form `π(k) = B₀ + B₁k^α` that is feasible
(`0 < π(k) < k^α + (1 − δ)k` for all `k > 0`) satisfies the Euler equation (17.5) at every
`k > 0`. (Feasibility forces `B₀ = 0`; the Euler equation at the fixed point `k̂ = B₁²` of the
policy forces `B₁ = 1/3`; then it fails at `k = 9`.) -/
theorem exercise_17_8 :
    ¬ ∃ B₀ B₁ : ℝ, (∀ k : ℝ, 0 < k → 0 < B₀ + B₁ * k ^ (1 / 2 : ℝ) ∧
        B₀ + B₁ * k ^ (1 / 2 : ℝ) < k ^ (1 / 2 : ℝ) + (1 - 1 / 2) * k) ∧
      ∀ k : ℝ, 0 < k → brockMirman_eulerDelta (1 / 2) (1 / 2) (1 / 2)
        (fun k => B₀ + B₁ * k ^ (1 / 2 : ℝ)) k := by
  rintro ⟨B₀, B₁, hfeas, heul⟩
  -- `B₀ = 0`
  have hc : Tendsto (fun k : ℝ => k ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg : Tendsto (fun k : ℝ => B₀ + B₁ * k ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 B₀) := by
    simpa using (hc.const_mul B₁).const_add B₀
  have hu := hc.add (hid.const_mul (1 - 1 / 2 : ℝ))
  rw [mul_zero, add_zero] at hu
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
  have hB0a : 0 ≤ B₀ := ge_of_tendsto hg (hev.mono fun k hk => (hfeas k hk).1.le)
  have hB0b : B₀ ≤ 0 := le_of_tendsto_of_tendsto hg hu (hev.mono fun k hk => (hfeas k hk).2.le)
  have hB0 : B₀ = 0 := le_antisymm hB0b hB0a
  subst hB0
  simp only [zero_add] at hfeas heul
  have hsq : ∀ x : ℝ, x ^ (1 / 2 : ℝ) = √x := fun x => (Real.sqrt_eq_rpow x).symm
  have hB1 : 0 < B₁ := by simpa [hsq] using (hfeas 1 one_pos).1
  -- the fixed point `k̂ = B₁²`
  have hkh : 0 < B₁ ^ 2 := by positivity
  have hs : √(B₁ ^ 2) = B₁ := Real.sqrt_sq hB1.le
  have hfix : B₁ * (B₁ ^ 2) ^ (1 / 2 : ℝ) = B₁ ^ 2 := by rw [hsq, hs]; ring
  have h1 := heul (B₁ ^ 2) hkh
  unfold brockMirman_eulerDelta at h1
  simp only [hfix] at h1
  have hc0 := (hfeas (B₁ ^ 2) hkh).2
  rw [hfix, hsq, hs] at hc0
  rw [Real.rpow_sub_one hkh.ne', hsq, hs] at h1
  have hD : 0 < B₁ + (1 - 1 / 2) * B₁ ^ 2 - B₁ ^ 2 := by linarith
  have hB13 : B₁ = 1 / 3 := by
    field_simp at h1
    have hd2 : 2 + B₁ * (2 - 1) - B₁ * 2 ≠ 0 := by nlinarith
    rw [div_left_inj' hd2] at h1
    linarith
  subst hB13
  -- the Euler equation fails at `k = 9`
  have h9 := heul 9 (by norm_num)
  unfold brockMirman_eulerDelta at h9
  have s9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [hsq, s9] at h9
  norm_num at h9

end NoClosedForm

section Solow

/-- The stochastic Solow law of motion with a constant saving rate (Exercise 17.3):
`k′ = sf(k, z) + (1 − δ)k`. -/
def brockMirman_solow (s δ : ℝ) (f : ℝ → ℝ → ℝ) (z k : ℝ) : ℝ := s * f z k + (1 - δ) * k

/-- **Acemoglu, Exercise 17.3, MS p. 692 (Cobb–Douglas, `δ = 1`).** With a constant saving rate,
`ln k′ = ln s + ln z + α ln k`: the same log-linear stochastic difference equation as the optimal
policy of Example 17.1, with `s` in place of `αβ`. -/
theorem exercise_17_3_loglinear {s α z k : ℝ} (hs : 0 < s) (hz : 0 < z) (hk : 0 < k) :
    Real.log (brockMirman_solow s 1 (fun z k => z * k ^ α) z k) =
      Real.log s + Real.log z + α * Real.log k := by
  unfold brockMirman_solow
  have := Real.rpow_pos_of_pos hk α
  rw [sub_self, zero_mul, add_zero, Real.log_mul hs.ne' (by positivity),
    Real.log_mul hz.ne' this.ne', Real.log_rpow hk]
  ring

/-- **Acemoglu, Exercise 17.3: comparison with the optimal policy.** With Cobb–Douglas technology
and `δ = 1`, the Solow law of motion coincides with the optimal policy `αβzk^α` of Example 17.1
(at any `z, k > 0`) exactly when `s = αβ`. -/
theorem exercise_17_3_optimal {s α β z k : ℝ} (hz : 0 < z) (hk : 0 < k) :
    brockMirman_solow s 1 (fun z k => z * k ^ α) z k = brockMirman_logPolicy α β z k ↔
      s = α * β := by
  unfold brockMirman_solow brockMirman_logPolicy
  have := Real.rpow_pos_of_pos hk α
  constructor
  · intro h
    have h' : (s - α * β) * (z * k ^ α) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd h0 (by positivity)
  · intro h; rw [h]; ring

/-- **Acemoglu, Exercise 17.3: monotonicity.** With `s ≥ 0`, `δ ≤ 1` and `f` nondecreasing in `k`
and in `z`, the Solow law of motion is nondecreasing in `k` and in `z`, for any shock process (in
contrast with the optimal policy in `proposition_17_2_crossing_example`). -/
theorem exercise_17_3_mono {s δ : ℝ} {f : ℝ → ℝ → ℝ} (hs : 0 ≤ s) (hδ : δ ≤ 1)
    (hfk : ∀ z, Monotone (f z)) (hfz : ∀ k, Monotone fun z => f z k) :
    (∀ z, Monotone (brockMirman_solow s δ f z)) ∧
      ∀ k, Monotone fun z => brockMirman_solow s δ f z k := by
  refine ⟨fun z a b hab => ?_, fun k a b hab => ?_⟩
  · unfold brockMirman_solow
    have := mul_le_mul_of_nonneg_left (hfk z hab) hs
    have := mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ 1 - δ)
    linarith
  · unfold brockMirman_solow
    have := mul_le_mul_of_nonneg_left (hfz k hab) hs
    linarith

end Solow

end Acemoglu.StochasticGrowth
