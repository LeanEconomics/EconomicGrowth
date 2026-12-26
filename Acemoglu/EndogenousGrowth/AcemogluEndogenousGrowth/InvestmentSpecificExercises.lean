/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.InvestmentSpecific

/-! # Exercises 11.12–11.14: the two-sector AK model (Acemoglu, §11.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, Exercises 11.12–11.14
(MS p. 438).

* Exercise 11.12: with a general CRS consumption technology `C = L h(K_C/L)`, the capital share
  of GDP `C + p_I I` is `ε/(1 − κ + εκ)`, `ε = xh'(x)/h(x)` (`exercise_11_12_share`); a constant
  share with constant `κ` forces a constant `ε` (`exercise_11_12_elasticity`), and a constant `ε`
  along a growing path forces `h(x) = h(x₀)(x/x₀)^ε` on `[x₀, ∞)`: Cobb–Douglas on the region the
  path visits (`exercise_11_12`).
* Exercise 11.13: `∂g_K*/∂α = (A − δ − ρ)(1 − θ)/(1 − α(1 − θ))²` (`exercise_11_13`), positive iff
  `θ < 1` (`exercise_11_13_sign`); the printed claim that a higher `α` raises capital
  accumulation fails for `θ > 1` (`exercise_11_13_printed_false`).
* Exercise 11.14: with `I = A K_I^β L_I^{1−β}`, `β < 1`, no path with constant allocations grows
  at a nonzero constant rate (`exercise_11_14_2`); the steady-state capital–labour ratios
  (`exercise_11_14_steady_state`, `exercise_11_14_ratio`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set

section InvestSpecificExercises

/-- Acemoglu, Exercise 11.12, MS p. 438: **the capital share of GDP**. Let consumption be
`C = L h(x)` with `x = K_C/L`, investment `I = AκK`, `K_C = (1 − κ)K`, and return equalisation
`p_I A = h'(x)`. Capital income `p_I A K` over GDP `C + p_I I` equals `ε/(1 − κ + εκ)` with
`ε = xh'(x)/h(x)`. -/
theorem exercise_11_12_share {L x h h' κ : ℝ} (hL : 0 < L) (hx : 0 < x) (hh : 0 < h)
    (hh' : 0 ≤ h') (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    h' * (x * L / (1 - κ)) / (L * h + h' * κ * (x * L / (1 - κ))) =
      (x * h' / h) / (1 - κ + (x * h' / h) * κ) := by
  have h1 : 0 < 1 - κ := by linarith
  have h2 : 0 < 1 - κ + x * h' / h * κ := by
    have : 0 ≤ x * h' / h * κ := by positivity
    linarith
  have h3 : 0 < L * h + h' * κ * (x * L / (1 - κ)) := by
    have : 0 ≤ h' * κ * (x * L / (1 - κ)) := by positivity
    have : 0 < L * h := mul_pos hL hh
    linarith
  rw [div_eq_div_iff h3.ne' h2.ne']
  field_simp

/-- Acemoglu, Exercise 11.12, MS p. 438: if the share `s = ε/(1 − κ + εκ)` and `κ` are
constant, so is the elasticity: `ε(1 − sκ) = s(1 − κ)`. -/
theorem exercise_11_12_elasticity {s ε κ : ℝ} (h : s * (1 - κ + ε * κ) = ε) :
    ε * (1 - s * κ) = s * (1 - κ) := by linear_combination -h

/-- Acemoglu, Exercise 11.12, MS p. 438: **Cobb–Douglas is needed**. Let `h` be differentiable
on `(0, ∞)` with derivative `h'`, and let the consumption-sector capital–labour ratio
grow, `x(t) = x₀e^{gt}` with `g > 0`, `x₀ > 0`. If the elasticity `x h'(x)/h(x)` equals `ε` along
the path for all `t ≥ 0` (as a constant capital share forces), then `h(x) = h(x₀)(x/x₀)^ε` for
all `x ≥ x₀`. So without Cobb–Douglas (on the region visited) there is no BGP with a constant
capital share. -/
theorem exercise_11_12 {h h' : ℝ → ℝ} {x0 g ε : ℝ} (hx0 : 0 < x0) (hg : 0 < g)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x)
    (hel : ∀ t, 0 ≤ t → x0 * Real.exp (g * t) * h' (x0 * Real.exp (g * t)) =
      ε * h (x0 * Real.exp (g * t))) :
    ∀ x, x0 ≤ x → h x = h x0 * (x / x0) ^ ε := by
  have hel' : ∀ x, x0 ≤ x → x * h' x = ε * h x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
    set t := Real.log (x / x0) / g
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div hx0).mpr hx)) hg.le
    have hxt : x0 * Real.exp (g * t) = x := by
      simp only [t]
      rw [mul_div_cancel₀ _ hg.ne', Real.exp_log (div_pos hxpos hx0)]
      field_simp
    have := hel t ht
    rwa [hxt] at this
  set f := fun y => h y * y ^ (-ε)
  have hf : ∀ y, x0 ≤ y → HasDerivAt f 0 y := fun y hy => by
    have hypos : 0 < y := lt_of_lt_of_le hx0 hy
    have h1 := (hd y hypos).mul ((hasDerivAt_id y).rpow_const (p := -ε) (Or.inl hypos.ne'))
    refine h1.congr_deriv ?_
    simp only [id, one_mul]
    have he := hel' y hy
    rw [Real.rpow_sub_one hypos.ne']
    field_simp
    linear_combination y ^ (-ε) * he
  intro x hx
  have hconst := constant_of_has_deriv_right_zero (f := f) (a := x0) (b := x)
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt) x (Set.right_mem_Icc.mpr hx)
  simp only [f] at hconst
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
  rw [Real.div_rpow hxpos.le hx0.le]
  have e1 : x ^ (-ε) * x ^ ε = 1 := by
    rw [← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero]
  have e2 : x0 ^ (-ε) * x0 ^ ε = 1 := by
    rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
  have hx0e : 0 < x0 ^ ε := by positivity
  field_simp
  linear_combination x ^ ε * x0 ^ ε * hconst - h x * x0 ^ ε * e1 + h x0 * x ^ ε * e2

/-- Acemoglu, Exercise 11.13, MS p. 438: `∂g_K*/∂α = (A − δ − ρ)(1 − θ)/(1 − α(1 − θ))²`. -/
theorem exercise_11_13 {A δ ρ α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    HasDerivAt (fun a => investSpecificGK A δ ρ a θ)
      ((A - δ - ρ) * (1 - θ) / (1 - α * (1 - θ)) ^ 2) α := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have h := (hasDerivAt_const α (A - δ - ρ)).div
    (((hasDerivAt_id α).mul_const (1 - θ)).const_sub 1) hD.ne'
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- Acemoglu, Exercise 11.13, MS p. 438: with `A − δ − ρ > 0`, a higher `α` raises `g_K*`
(positive derivative) iff `θ < 1`. -/
theorem exercise_11_13_sign {A δ ρ α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hg : 0 < A - δ - ρ) :
    0 < (A - δ - ρ) * (1 - θ) / (1 - α * (1 - θ)) ^ 2 ↔ θ < 1 := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  rw [div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; exact mul_pos hg (by linarith)

/-- Acemoglu, Exercise 11.13, MS p. 438, **as printed** ("why does it increase the rate of
capital accumulation"): false for `θ > 1`. With `A = 1`, `δ = 0`, `ρ = 1/2`, `θ = 2`,
`g_K* = (1/2)/(1 + α)` falls in `α` on `(0, 1)`. -/
theorem exercise_11_13_printed_false :
    ¬ StrictMonoOn (fun a => investSpecificGK 1 0 (1 / 2) a 2) (Ioo 0 1) := by
  intro h
  have := h (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    (by norm_num)
  unfold investSpecificGK at this
  norm_num at this

/-- Acemoglu, Exercise 11.14(2), MS p. 438: **no sustained growth** with
`I = A K_I^β L_I^{1−β}`, `β < 1`. If the capital stock grows at a constant rate,
`K(t) = K₀e^{gt}`, with a constant share `κ > 0` and constant `L_I > 0`, and
`K̇ = I − δK` holds at every date, then `g = 0`. -/
theorem exercise_11_14_2 {A β δ κ LI K0 g : ℝ} (hA : 0 < A) (hβ1 : β < 1) (hκ : 0 < κ)
    (hLI : 0 < LI) (hK0 : 0 < K0)
    (hacc : ∀ t, g * (K0 * Real.exp (g * t)) =
      A * (κ * (K0 * Real.exp (g * t))) ^ β * LI ^ (1 - β) - δ * (K0 * Real.exp (g * t))) :
    g = 0 := by
  set c := A * κ ^ β * LI ^ (1 - β)
  have hc : 0 < c := by positivity
  have key : ∀ t, g + δ = c * K0 ^ (β - 1) * Real.exp ((β - 1) * g * t) := fun t => by
    have h := hacc t
    have hK : 0 < K0 * Real.exp (g * t) := mul_pos hK0 (Real.exp_pos _)
    rw [Real.mul_rpow hκ.le hK.le] at h
    have e : (K0 * Real.exp (g * t)) ^ β =
        K0 ^ (β - 1) * Real.exp ((β - 1) * g * t) * (K0 * Real.exp (g * t)) := by
      rw [Real.mul_rpow hK0.le (Real.exp_pos _).le, ← Real.exp_mul,
        Real.rpow_sub_one hK0.ne']
      have : Real.exp (g * t * β) = Real.exp ((β - 1) * g * t) * Real.exp (g * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      field_simp
    rw [e] at h
    have : (g + δ) * (K0 * Real.exp (g * t)) =
        (c * K0 ^ (β - 1) * Real.exp ((β - 1) * g * t)) * (K0 * Real.exp (g * t)) := by
      simp only [c]; linear_combination h
    exact mul_right_cancel₀ hK.ne' this
  have h01 := (key 0).symm.trans (key 1)
  simp only [mul_zero, Real.exp_zero, mul_one] at h01
  have hcK : 0 < c * K0 ^ (β - 1) := by positivity
  have hexp : Real.exp ((β - 1) * g) = 1 := by
    exact mul_left_cancel₀ hcK.ne' (h01.symm.trans (mul_one _).symm)
  have := Real.exp_eq_one_iff _ |>.mp hexp
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by linarith)
  · exact h

/-- Acemoglu, Exercise 11.14(2) and (4), MS p. 438: **the steady-state capital–labour ratio in
the investment sector**. With a constant relative price, the consumption return is
`r_C = βA k_I^{β−1} − δ`; if capital income is taxed at `τ < 1` and the after-tax return equals
`ρ` in steady state, then `k_I = (βA/(δ + ρ/(1 − τ)))^{1/(1−β)}` (`τ = 0`: no tax). -/
theorem exercise_11_14_steady_state {A β δ ρ τ kI : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hτ : τ < 1) (hkI : 0 < kI)
    (hss : (1 - τ) * (β * A * kI ^ (β - 1) - δ) = ρ) :
    kI = (β * A / (δ + ρ / (1 - τ))) ^ (1 / (1 - β)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have hk : kI ^ (β - 1) = (δ + ρ / (1 - τ)) / (β * A) := by
    field_simp
    linarith
  have hk' : kI ^ (1 - β) = β * A / (δ + ρ / (1 - τ)) := by
    rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg hkI.le, hk, inv_div]
  rw [← hk', ← Real.rpow_mul hkI.le, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- Acemoglu, Exercise 11.14(2), MS p. 438: **factor-price equalisation across sectors**. If the
rental rates `p_I βA k_I^{β−1} = αB k_C^{α−1}` and the wages `p_I(1 − β)A k_I^β = (1 − α)B k_C^α`
are equal across the two sectors, then `k_C = (α(1 − β)/((1 − α)β)) k_I`. -/
theorem exercise_11_14_ratio {A B α β pI kI kC : ℝ} (hA : 0 < A) (hα1 : α < 1) (hβ0 : 0 < β)
    (hpI : 0 < pI) (hkI : 0 < kI) (hkC : 0 < kC)
    (hr : pI * β * A * kI ^ (β - 1) = α * B * kC ^ (α - 1))
    (hw : pI * (1 - β) * A * kI ^ β = (1 - α) * B * kC ^ α) :
    kC = α * (1 - β) / ((1 - α) * β) * kI := by
  rw [Real.rpow_sub_one hkI.ne', Real.rpow_sub_one hkC.ne'] at hr
  have h1a : 0 < 1 - α := by linarith
  have hr' : β * (pI * A * kI ^ β) * kC = α * (B * kC ^ α) * kI := by
    field_simp at hr
    linear_combination hr
  have hP : 0 < pI * A * kI ^ β := by positivity
  have key : (pI * A * kI ^ β) * (kC * ((1 - α) * β)) = (pI * A * kI ^ β) * (α * (1 - β) * kI) :=
    by linear_combination (1 - α) * hr' - α * kI * hw
  have := mul_left_cancel₀ hP.ne' key
  field_simp
  linarith

end InvestSpecificExercises

end Acemoglu.EndogenousGrowth
