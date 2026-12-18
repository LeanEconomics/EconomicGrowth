/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.InvestmentSpecific

/-! # Exercise 11.20: the Uzawa–Lucas model (Acemoglu, §11.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, Exercise 11.20 (MS pp. 440–441).
Output `Y = AK^α(φH)^{1−α}`, `K̇ = Y − C − δK`, `Ḣ = B(1 − φ)H − δH`, CRRA utility.

* (2) the growth rate of output `αg_K + (1 − α)(φ̇/φ + g_H)` (`exercise_11_20_2`).
* (3) the planner's costate for human capital satisfies `ρμ_H − μ̇_H = (B − δ)μ_H` once the
  `φ`-condition is used (`uzawaLucas_costate_H`); on a BGP the `φ`-condition and the two costate
  equations force `MPK = B`, i.e. `r* = B − δ` (`exercise_11_20_3_interest`); the Euler equation
  then gives `g* = (B − δ − ρ)/θ` (`exercise_11_20_3_growth`); on a BGP capital, human capital and
  consumption grow at the same rate, `K/(φH) = (αA/B)^{1/(1−α)}`, `φ = (B − δ − g*)/B`, so
  `k* = K/H` is unique (`exercise_11_20_3_bgp`).
* (4) the transversality condition holds on the BGP iff `(1 − θ)(B − δ) < ρ`, which is also
  exactly `φ* > 0` (`exercise_11_20_4`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set

section UzawaLucasModel

/-- Acemoglu, Exercise 11.20(3), MS p. 440: `g* = (B − δ − ρ)/θ`. -/
noncomputable def uzawaLucasG (B δ ρ θ : ℝ) : ℝ := (B - δ - ρ) / θ

/-- Acemoglu, Exercise 11.20(2), MS p. 440: **output growth**. With `Y = AK^α(φH)^{1−α}` and
positive `K`, `φ`, `H`, `Ẏ/Y = αK̇/K + (1 − α)(φ̇/φ + Ḣ/H)`. -/
theorem exercise_11_20_2 {A α t k' f' h' : ℝ} {K φ H : ℝ → ℝ} (hK : 0 < K t) (hφ : 0 < φ t)
    (hH : 0 < H t) (hKd : HasDerivAt K k' t) (hφd : HasDerivAt φ f' t)
    (hHd : HasDerivAt H h' t) :
    HasDerivAt (fun s => A * K s ^ α * (φ s * H s) ^ (1 - α))
      (A * K t ^ α * (φ t * H t) ^ (1 - α) *
        (α * (k' / K t) + (1 - α) * (f' / φ t + h' / H t))) t := by
  have hP : 0 < φ t * H t := mul_pos hφ hH
  have h1 := (hKd.rpow_const (p := α) (Or.inl hK.ne')).const_mul A
  have h2 := (hφd.mul hHd).rpow_const (p := 1 - α) (Or.inl hP.ne')
  refine (h1.mul h2).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [Real.rpow_sub_one hK.ne', Real.rpow_sub_one hP.ne']
  have := hK.ne'; have := hφ.ne'; have := hH.ne'
  field_simp

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **the costate of human capital**. The planner's
condition for `H`, `ρμ_H − μ̇_H = μ_K(1 − α)Y/H + μ_H(B(1 − φ) − δ)`, and the condition for `φ`,
`μ_K(1 − α)Y/φ = μ_H BH`, give `ρμ_H − μ̇_H = μ_H(B − δ)`. -/
theorem uzawaLucas_costate_H {α B δ ρ μK μH μHdot Y H φ : ℝ} (hH : 0 < H) (hφ : 0 < φ)
    (hHfoc : ρ * μH - μHdot = μK * (1 - α) * Y / H + μH * (B * (1 - φ) - δ))
    (hφfoc : μK * (1 - α) * Y / φ = μH * B * H) :
    ρ * μH - μHdot = μH * (B - δ) := by
  have e : μK * (1 - α) * Y / H = μH * B * φ := by
    have := hH.ne'; have := hφ.ne'
    field_simp at hφfoc ⊢
    linarith
  rw [hHfoc, e]; ring

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **`r* = B − δ`**. On a BGP the wage per unit of
human capital `w̄ = (1 − α)A(K/(φH))^α` is constant, so the `φ`-condition reads
`μ_K w̄ = μ_H B`. With the current-value costate equations `μ̇_K = μ_K(ρ − (MPK − δ))` and
`μ̇_H = μ_H(ρ − (B − δ))`, the marginal product of capital is `MPK = B`. -/
theorem exercise_11_20_3_interest {B δ ρ MPK w : ℝ} {μK μH : ℝ → ℝ} (hw : 0 < w)
    (hμK0 : 0 < μK 0) (hμK : HasDerivAt μK (μK 0 * (ρ - (MPK - δ))) 0)
    (hμH : HasDerivAt μH (μH 0 * (ρ - (B - δ))) 0) (hfoc : ∀ t, μK t * w = μH t * B) :
    MPK = B := by
  have h1 := hμK.mul_const w
  have h2 := hμH.mul_const B
  have hfun : (fun t => μK t * w) = fun t => μH t * B := funext hfoc
  rw [hfun] at h1
  have h := h1.unique h2
  have h0 := hfoc 0
  have : μK 0 * w * (B - MPK) = 0 := by linear_combination h - (ρ - (B - δ)) * h0
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (mul_pos hμK0 hw).ne'
  · linarith

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **`g* = (B − δ − ρ)/θ`**. If consumption grows at a
constant rate, `C = C₀e^{g_C t}`, and the costate `μ_K = C^{−θ}` obeys
`μ̇_K = μ_K(ρ − r*)` with `r* = B − δ`, then `g_C = g*`. -/
theorem exercise_11_20_3_growth {B δ ρ θ C0 gC : ℝ} (hθ : 0 < θ) (hC0 : 0 < C0)
    (hμ : HasDerivAt (fun t => (C0 * Real.exp (gC * t)) ^ (-θ))
      ((C0 * Real.exp (gC * 0)) ^ (-θ) * (ρ - (B - δ))) 0) :
    gC = uzawaLucasG B δ ρ θ := by
  have hc : ∀ t, (C0 * Real.exp (gC * t)) ^ (-θ) = C0 ^ (-θ) * Real.exp ((-θ * gC) * t) :=
    fun t => by
      rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have hfun : (fun t => (C0 * Real.exp (gC * t)) ^ (-θ)) =
      fun t => C0 ^ (-θ) * Real.exp ((-θ * gC) * t) := funext hc
  rw [hfun] at hμ
  have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul (-θ * gC)).exp.const_mul (C0 ^ (-θ))
  have h := hμ.unique h2
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have hpos : 0 < C0 ^ (-θ) := Real.rpow_pos_of_pos hC0 _
  have : C0 ^ (-θ) * (ρ - (B - δ) + θ * gC) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hpos.ne'
  · unfold uzawaLucasG; rw [eq_div_iff hθ.ne']; linarith

/-- `K^α(φH)^{1−α} = (K/(φH))^{α−1}K` for positive `K`, `φH`. -/
theorem uzawaLucas_output_ratio {α K P : ℝ} (hK : 0 < K) (hP : 0 < P) :
    K ^ α * P ^ (1 - α) = (K / P) ^ (α - 1) * K := by
  rw [Real.div_rpow hK.le hP.le, Real.rpow_sub_one hK.ne', show α - 1 = -(1 - α) by ring,
    Real.rpow_neg hP.le]
  field_simp

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **the balanced growth path**. Let
`K = K₀e^{g_K t}`, `H = H₀e^{g_H t}`, `C = C₀e^{g_C t}` (positive), `φ ∈ (0, 1)` constant, with
`K̇ = AK^α(φH)^{1−α} − δK − C` and `Ḣ = B(1 − φ)H − δH` at every date, and a constant interest
rate with `MPK = αA(K/(φH))^{α−1} = B` (as `exercise_11_20_3_interest` gives). Then
`g_K = g_H = g_C`, `K/(φH) = (αA/B)^{1/(1−α)}` and `φ = (B − δ − g_C)/B`; so
`k* = K/H = φ(αA/B)^{1/(1−α)}` is the unique value consistent with the BGP. -/
theorem exercise_11_20_3_bgp {A B α δ φ K0 H0 C0 gK gH gC : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ) (hK0 : 0 < K0) (hH0 : 0 < H0) (hC0 : 0 < C0)
    (hres : ∀ t, gK * (K0 * Real.exp (gK * t)) = A * (K0 * Real.exp (gK * t)) ^ α *
      (φ * (H0 * Real.exp (gH * t))) ^ (1 - α) - δ * (K0 * Real.exp (gK * t)) -
      C0 * Real.exp (gC * t))
    (hHacc : gH = B * (1 - φ) - δ)
    (hmpk : ∀ t,
      α * A * ((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) ^ (α - 1) = B) :
    gK = gH ∧ gC = gK ∧ K0 / (φ * H0) = (α * A / B) ^ (1 / (1 - α)) ∧ φ = (B - δ - gC) / B := by
  have hx : ∀ t, ((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) =
      (α * A / B) ^ (1 / (1 - α)) := fun t => by
    have hxpos : 0 < (K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t))) := by positivity
    have h := hmpk t
    generalize (K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t))) = x at h hxpos ⊢
    have hxa : x ^ (α - 1) = B / (α * A) := by
      rw [eq_div_iff (by positivity)]; linarith
    have hk : x ^ (1 - α) = α * A / B := by
      rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hxpos.le, hxa, inv_div]
    rw [← hk, ← Real.rpow_mul hxpos.le, mul_one_div_cancel (by linarith), Real.rpow_one]
  have hx0 := hx 0
  have hx1 := hx 1
  simp only [mul_zero, Real.exp_zero, mul_one] at hx0
  rw [← hx0] at hx1
  have hgKH : gK = gH := by
    simp only [mul_one] at hx1
    have := hφ.ne'; have := hH0.ne'; have := hK0.ne'
    field_simp at hx1
    exact Real.exp_injective (by linarith)
  -- consumption grows with capital
  have hY : ∀ t, A * (K0 * Real.exp (gK * t)) ^ α * (φ * (H0 * Real.exp (gH * t))) ^ (1 - α) =
      B / α * (K0 * Real.exp (gK * t)) := fun t => by
    have hK : 0 < K0 * Real.exp (gK * t) := by positivity
    have hP : 0 < φ * (H0 * Real.exp (gH * t)) := by positivity
    rw [mul_assoc, uzawaLucas_output_ratio hK hP]
    have h := hmpk t
    have := hα0.ne'
    calc A * (((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) ^ (α - 1) *
          (K0 * Real.exp (gK * t))) =
        (α * A * ((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) ^ (α - 1)) *
          (K0 * Real.exp (gK * t)) / α := by field_simp
      _ = B / α * (K0 * Real.exp (gK * t)) := by rw [h]; ring
  have hc : ∀ t, C0 * Real.exp (gC * t) = (B / α - δ - gK) * K0 * Real.exp (gK * t) := fun t => by
    have := hres t
    rw [hY t] at this
    linarith
  have hc0 := hc 0
  have hc1 := hc 1
  simp only [mul_zero, Real.exp_zero, mul_one] at hc0 hc1
  rw [← hc0] at hc1
  have hgC : gC = gK := by
    have : Real.exp gC = Real.exp gK := mul_left_cancel₀ hC0.ne' hc1
    exact Real.exp_injective this
  refine ⟨hgKH, hgC, hx0, ?_⟩
  rw [eq_div_iff hB.ne']
  linarith

/-- Acemoglu, Exercise 11.20(4), MS p. 440: **the transversality condition**. On the BGP with
`C = C₀e^{g*t}`, `K = K₀e^{g*t}` and `μ_K = C^{−θ}`, `e^{−ρt}μ_K K → 0` iff
`(1 − θ)(B − δ) < ρ`; and this is exactly `φ* = (B − δ − g*)/B > 0`. -/
theorem exercise_11_20_4 {B δ ρ θ C0 K0 : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hC0 : 0 < C0)
    (hK0 : 0 < K0) :
    (Tendsto (fun T => Real.exp (-ρ * T) * (C0 * Real.exp (uzawaLucasG B δ ρ θ * T)) ^ (-θ) *
      (K0 * Real.exp (uzawaLucasG B δ ρ θ * T))) atTop (𝓝 0) ↔ (1 - θ) * (B - δ) < ρ) ∧
      (0 < (B - δ - uzawaLucasG B δ ρ θ) / B ↔ (1 - θ) * (B - δ) < ρ) := by
  set g := uzawaLucasG B δ ρ θ
  have hg : θ * g = B - δ - ρ := by simp only [g, uzawaLucasG]; field_simp
  have e : ∀ T, Real.exp (-ρ * T) * (C0 * Real.exp (g * T)) ^ (-θ) * (K0 * Real.exp (g * T)) =
      (C0 ^ (-θ) * K0) * Real.exp ((g - θ * g - ρ) * T) := fun T => by
    rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp (g * T) =
        Real.exp ((g - θ * g - ρ) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [← this]; ring
  have hiff : g - θ * g - ρ < 0 ↔ (1 - θ) * (B - δ) < ρ := by
    constructor
    · intro h
      have : θ * (g - θ * g - ρ) < 0 := mul_neg_of_pos_of_neg hθ h
      nlinarith
    · intro h
      by_contra h'
      push Not at h'
      have : 0 ≤ θ * (g - θ * g - ρ) := mul_nonneg hθ.le h'
      nlinarith
  refine ⟨?_, ?_⟩
  · simp only [e]
    rw [AKMM.Growth.istc_exp_tendsto_zero_iff (by positivity), hiff]
  · rw [div_pos_iff_of_pos_right hB, ← hiff]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

end UzawaLucasModel

end Acemoglu.EndogenousGrowth
