/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.ProductVarieties

/-! # Exercises 13.21–13.23 (Acemoglu, Chapter 13)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 13.21–13.23 (MS pp. 502–503).

* `productVariety_exp_const`: `Ae^{kt}` constant in `t` with `A ≠ 0` forces `k = 0`.
* **Exercise 13.21** (lab equipment with `Ṅ = ηN^{−φ}Z`, `φ > 0`): free entry gives
  `V = N^φ/η` (`exercise_13_21_2`); along `N = N₀e^{gt}` with constant `r`, the HJB equation with
  profits `βL(0)e^{nt}` forces `φg = n` (`exercise_13_21_hjb`); so without population growth
  there is no sustained growth (`exercise_13_21_3`), and with it `g = n/φ`
  (`exercise_13_21_4`).
* **Exercise 13.22** (machines depreciating at `δ`, rented): the monopolist's rental problem with
  user cost `(r + δ)ψ` is AKMM's monopoly problem; under the normalisation `(r + δ)ψ = 1 − β`
  quantity, rental price and profit are those of §13.1 (`exercise_13_22`).
* **Exercise 13.23** (`Y = (∫y^β)^{1/β}`, `y = l`, `Ṅ = ηN^φL_R`): it is the §13.4 economy with
  `ε = 1/(1−β)` (`exercise_13_23_epsilon`); (1) with `φ = 1`, `n = 0` and CRRA `θ` the BGP has
  `L_R = (αηL − ρ)/(η(1 + θα))`, `α = (1−β)/β`, and growth `α(αηL − ρ)/(1 + θα)`, which
  depends on `θ` and `L` (`exercise_13_23_1`); (2) with `φ = 1`, `n > 0` and a constant research
  share the growth rate `ηs_RL(0)e^{nt}` rises without bound — no BGP (`exercise_13_23_2`);
  (3) with `φ < 1`, `n > 0` the BGP has `g_N = n/(1−φ)` and per-capita consumption growth
  `αn/(1−φ)`, independent of `L` (`exercise_13_23_3`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set AKMM.Growth

section VarietyExercise21

/-- If `Ae^{kt} = B` for all `t` and `A ≠ 0`, then `k = 0`. -/
theorem productVariety_exp_const {A B k : ℝ} (hA : A ≠ 0)
    (h : ∀ t, A * Real.exp (k * t) = B) : k = 0 := by
  have h0 := h 0
  have h1 := h 1
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  rw [mul_one, ← h0] at h1
  have : Real.exp k = 1 := by
    have := mul_left_cancel₀ hA (h1.trans (mul_one A).symm)
    exact this
  exact Real.exp_eq_one_iff k |>.mp this

/-- Acemoglu, Exercise 13.21(2), MS p. 502: with `Ṅ = ηN^{−φ}Z` and R&D paid in final good, free
entry `ηN^{−φ}V = 1` holds iff `V = N^φ/η` (`N, η > 0`). Factor prices and profits are those of
§13.1 (`equation_13_25`, `equation_13_26` with `L_E = L`). -/
theorem exercise_13_21_2 {η φ N V : ℝ} (hη : 0 < η) (hN : 0 < N) :
    η * N ^ (-φ) * V = 1 ↔ V = N ^ φ / η := by
  rw [Real.rpow_neg hN.le]
  have : 0 < N ^ φ := by positivity
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp

/-- Acemoglu, Exercise 13.21(3)–(4), MS p. 502: **the HJB equation pins the growth rate**. Along
`N(t) = N₀e^{gt}` (`N₀ > 0`) with free entry `V = N^φ/η` and a constant `r`, if the HJB equation
`V̇ = rV − π` holds at every date with profits `π = βL(0)e^{nt}` (`β, L(0) > 0`), then
`φg = n`. -/
theorem exercise_13_21_hjb {η φ g r n β L0 N0 : ℝ} (hN0 : 0 < N0) (hβ : 0 < β)
    (hL0 : 0 < L0)
    (hjb : ∀ t, HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ φ / η)
      (r * ((N0 * Real.exp (g * t)) ^ φ / η) - β * L0 * Real.exp (n * t)) t) :
    φ * g = n := by
  have hpow : ∀ s, (N0 * Real.exp (g * s)) ^ φ / η = N0 ^ φ / η * Real.exp (φ * g * s) := by
    intro s
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have key : ∀ t, (r - φ * g) * (N0 ^ φ / η) * Real.exp ((φ * g - n) * t) = β * L0 := by
    intro t
    have h1 := hjb t
    simp only [hpow] at h1
    have h2 := ((hasDerivAt_id' t).const_mul (φ * g)).exp.const_mul (N0 ^ φ / η)
    have hu := h1.unique h2
    have hE : Real.exp ((φ * g - n) * t) * Real.exp (n * t) = Real.exp (φ * g * t) := by
      rw [← Real.exp_add]; ring_nf
    have hEn : 0 < Real.exp (n * t) := Real.exp_pos _
    apply mul_right_cancel₀ hEn.ne'
    calc (r - φ * g) * (N0 ^ φ / η) * Real.exp ((φ * g - n) * t) * Real.exp (n * t)
        = (r - φ * g) * (N0 ^ φ / η) * Real.exp (φ * g * t) := by rw [mul_assoc _ _ (Real.exp _),
          hE]
      _ = β * L0 * Real.exp (n * t) := by linear_combination hu
  have hc : (r - φ * g) * (N0 ^ φ / η) ≠ 0 := by
    intro h0
    have := key 0
    rw [h0, zero_mul] at this
    have : 0 < β * L0 := by positivity
    linarith
  have := productVariety_exp_const hc key
  linarith

/-- Acemoglu, Exercise 13.21(3), MS p. 502: **no sustained growth without population growth**.
With constant population (`n = 0`) and `φ > 0`, the HJB equation of `exercise_13_21_hjb` along
`N = N₀e^{gt}` forces `g = 0`. -/
theorem exercise_13_21_3 {η φ g r β L N0 : ℝ} (hφ : 0 < φ) (hN0 : 0 < N0)
    (hβ : 0 < β) (hL : 0 < L)
    (hjb : ∀ t, HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ φ / η)
      (r * ((N0 * Real.exp (g * t)) ^ φ / η) - β * L * Real.exp (0 * t)) t) :
    g = 0 := by
  have := exercise_13_21_hjb hN0 hβ hL hjb
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact h

/-- Acemoglu, Exercise 13.21(4), MS p. 502: **semi-endogenous growth with population growth**.
With `L(t) = L(0)e^{nt}` and `φ > 0`, the HJB equation forces `g = n/φ`; output
`NL/(1−β)` then grows at `n/φ + n` and income per capita at `n/φ`. -/
theorem exercise_13_21_4 {η φ g r n β L0 N0 : ℝ} (hφ : 0 < φ) (hN0 : 0 < N0)
    (hβ : 0 < β) (hL0 : 0 < L0)
    (hjb : ∀ t, HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ φ / η)
      (r * ((N0 * Real.exp (g * t)) ^ φ / η) - β * L0 * Real.exp (n * t)) t) :
    g = n / φ := by
  have := exercise_13_21_hjb hN0 hβ hL0 hjb
  field_simp
  linarith

end VarietyExercise21

section VarietyExercise22

/-- Acemoglu, Exercise 13.22(2)–(3), MS p. 502: **depreciating machines, rented**. A machine
costs `ψ` and depreciates at `δ`, so the flow (user) cost of renting it out is `(r + δ)ψ`. The
monopolist facing the rental demand `R(x) = L^βx^{−β}` maximises `L^βx^{1−β} − (r + δ)ψx`: by
AKMM `eq_13_33` the optimum is `x = ((1−β)/((r+δ)ψ))^{1/β}L` at the rental price
`(r + δ)ψ/(1−β)`. Under the normalisation `(r + δ)ψ = 1 − β` (the analogue of `ψ = 1 − β`)
this is `x = L`, rental price `1` and profit `βL`, exactly as in §13.1 (`equation_13_26`). -/
theorem exercise_13_22 {β r δ ψ L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < (r + δ) * ψ)
    (hL : 0 < L) (hx : 0 ≤ x) :
    (1 * L ^ β * x ^ (1 - β) - (r + δ) * ψ * x ≤
        1 * L ^ β * romerXMon 1 β ((r + δ) * ψ) L ^ (1 - β) -
          (r + δ) * ψ * romerXMon 1 β ((r + δ) * ψ) L ∧
      1 * L ^ β * romerXMon 1 β ((r + δ) * ψ) L ^ (-β) = (r + δ) * ψ / (1 - β)) ∧
    ((r + δ) * ψ = 1 - β → romerXMon 1 β ((r + δ) * ψ) L = L ∧
      L ^ β * x ^ (1 - β) - (r + δ) * ψ * x ≤ β * L ∧ (r + δ) * ψ / (1 - β) = 1) := by
  refine ⟨eq_13_33 one_pos hβ0 hβ1 hu hL hx, fun hn => ?_⟩
  have h1β : (1 - β) ≠ 0 := by linarith
  have h26 := equation_13_26 hβ0 hβ1 hL hx
  rw [hn, spillover_XMon hβ1, div_self h1β]
  exact ⟨rfl, h26.2.1 ▸ h26.1, rfl⟩

end VarietyExercise22

section VarietyExercise23

/-- Acemoglu, Exercise 13.23, MS p. 502: with `Y = (∫₀^N y^β)^{1/β}` the elasticity of
substitution is `ε = 1/(1−β) > 1`, and `1/(ε−1) = (1−β)/β = α`; the monopoly price
`εw/(ε−1)` (`productVariety_monopoly_price`) is `w/β`. So the economy is that of §13.4 with
`ε = 1/(1−β)`. -/
theorem exercise_13_23_epsilon {β w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 < 1 / (1 - β) ∧ 1 / (1 / (1 - β) - 1) = (1 - β) / β ∧
      1 / (1 - β) * w / (1 / (1 - β) - 1) = w / β := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨by rw [lt_div_iff₀ h1β]; linarith, ?_, ?_⟩
  · have : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp; ring
    rw [this]; field_simp
  · have : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp; ring
    rw [this]; field_simp

/-- Acemoglu, Exercise 13.23(1), MS p. 503: **the BGP with `φ = 1`, `n = 0`**. With
`α = (1−β)/β`, the HJB interest rate `r = αηL − ηL_R` (`productVariety_hjb_r` with
`1/(ε−1) = α`) and the CRRA Euler equation `θg_C = r − ρ` with `g_C = αηL_R` (output
`Y = N^αL_E`) hold iff `L_R = (αηL − ρ)/(η(1 + θα))`; the growth rate
`α(αηL − ρ)/(1 + θα)` rises with `L` and falls with `θ` (for `αηL > ρ`). -/
theorem exercise_13_23_1 {α η θ ρ L LR : ℝ} (hα : 0 < α) (hη : 0 < η) (hθ : 0 < θ)
    (hpos : ρ < α * η * L) :
    (θ * (α * η * LR) = α * η * L - η * LR - ρ ↔ LR = (α * η * L - ρ) / (η * (1 + θ * α))) ∧
      StrictMono (fun L' => α * (α * η * L' - ρ) / (1 + θ * α)) ∧
      StrictAntiOn (fun θ' => α * (α * η * L - ρ) / (1 + θ' * α)) (Ioi 0) := by
  have hd : 0 < 1 + θ * α := by positivity
  refine ⟨?_, fun a b hab => ?_, fun a ha b hb hab => ?_⟩
  · rw [eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · simp only
    apply div_lt_div_of_pos_right _ hd
    have : α * η * a < α * η * b := mul_lt_mul_of_pos_left hab (by positivity)
    nlinarith
  · simp only [mem_Ioi] at ha hb
    simp only
    apply div_lt_div_of_pos_left (by nlinarith) (by positivity)
    nlinarith

/-- Acemoglu, Exercise 13.23(2), MS p. 503: **`φ = 1` with population growth has no BGP**. With
a constant research share `s_R > 0` of `L(0)e^{nt}` (`n > 0`), the growth rate of technology
`ηs_RL(0)e^{nt}` is strictly increasing and unbounded. -/
theorem exercise_13_23_2 {η sR L0 n : ℝ} (hη : 0 < η) (hsR : 0 < sR) (hL0 : 0 < L0)
    (hn : 0 < n) :
    StrictMono (fun t => η * sR * L0 * Real.exp (n * t)) ∧
      Tendsto (fun t => η * sR * L0 * Real.exp (n * t)) atTop atTop := by
  have hc : 0 < η * sR * L0 := by positivity
  refine ⟨fun a b hab => ?_, ?_⟩
  · simp only
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hn)) hc
  · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hn)).const_mul_atTop hc

/-- Acemoglu, Exercise 13.23(3), MS p. 503: **`φ < 1`, `n > 0`**. Free entry `ηN^φV = w` gives
`V = βN^{α−φ}/η`, and the HJB equation on a BGP needs `π/V ∝ N^{φ−1}L_E` constant. Along
`N = N₀e^{gt}` (`N₀ > 0`), `L_E = L_E(0)e^{nt}` (`L_E(0) ≠ 0`), if `N^{φ−1}L_E` is constant
then `g = n/(1−φ)`, and per-capita consumption `N^αL_E/L` grows at `αn/(1−φ)`: it depends on `n`
but not on `L`. -/
theorem exercise_13_23_3 {φ g n N0 LE0 κ : ℝ} (hφ : φ < 1) (hN0 : 0 < N0) (hLE0 : LE0 ≠ 0)
    (h : ∀ t, (N0 * Real.exp (g * t)) ^ (φ - 1) * (LE0 * Real.exp (n * t)) = κ) :
    g = n / (1 - φ) := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have e : ∀ t, N0 ^ (φ - 1) * LE0 * Real.exp (((φ - 1) * g + n) * t) = κ := by
    intro t
    rw [← h t, Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul,
      show ((φ - 1) * g + n) * t = g * t * (φ - 1) + n * t by ring, Real.exp_add]
    ring
  have hA : N0 ^ (φ - 1) * LE0 ≠ 0 := mul_ne_zero (by positivity) hLE0
  have := productVariety_exp_const hA e
  field_simp
  linarith

end VarietyExercise23

end Acemoglu.ExpandingVariety
