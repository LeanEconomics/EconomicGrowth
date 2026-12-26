/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Detrending

/-!
# Policy: capital-income and investment taxes (Acemoglu §8.8–8.9)

Acemoglu, *Introduction to Modern Economic Growth*, §8.8–8.9, MS pp. 330–335, and
Exercises 8.18 and 8.23.

* `equation_8_37`: with the net return `r = (1 − τ)(f'(k) − δ)` the normalised Euler equation is
  `ċ/c = ((1 − τ)(f'(k) − δ) − ρ − θg)/θ`; it is stationary iff `f'(k) = δ + (ρ + θg)/(1 − τ)`
  (8.37); the steady state `k*(τ)` exists, is unique, and is strictly decreasing in `τ`
  (`equation_8_37_strictAnti`).
* §8.9: the steady-state capital stock with an investment tax (`section_8_9_capital`), the
  capital–output ratio `K/Y = (K/AH)^α`, (8.41) `Y(τ)/Y(τ') = ((1 + τ')/(1 + τ))^{(1−α)/α}`
  (`equation_8_41`), and the two numerical illustrations `8^{1/2} ∈ (2.8, 2.9)` ("≈ 3") and
  `8² = 64` (`section_8_9_numbers`).
* Exercise 8.18 (steady state with investment taxes financing a public good), Exercise 8.23
  (capital-income taxes are neutral in the Solow model, depress `k*` in the neoclassical one).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans AKMM.ContinuousTime

/-- Acemoglu, §8.8, MS p. 332: with the capital-income tax the household's net rate of return
is `r = (1 − τ)(f'(k) − δ)`, so the normalised Euler equation (from `detrend_euler`) is
`ċ/c = ((1 − τ)(f'(k) − δ) − ρ − θg)/θ`, and normalised consumption is stationary iff (8.37)
`f'(k) = δ + (ρ + θg)/(1 − τ)`. -/
theorem equation_8_37 {c : ℝ → ℝ} {A₀ g θ ρ τ δ fk t : ℝ} (hA : 0 < A₀) (hθ : θ ≠ 0)
    (hτ : τ < 1)
    (h : HasDerivAt (fun s => A₀ * Real.exp (g * s) * c s)
      (A₀ * Real.exp (g * t) * c t * (((1 - τ) * (fk - δ) - ρ) / θ)) t) :
    HasDerivAt c (c t * (((1 - τ) * (fk - δ) - ρ - θ * g) / θ)) t ∧
      ((1 - τ) * (fk - δ) - ρ - θ * g = 0 ↔ fk = δ + (ρ + θ * g) / (1 - τ)) := by
  refine ⟨detrend_euler hA hθ h, ?_⟩
  have h1 : 1 - τ ≠ 0 := by linarith
  constructor
  · intro h0
    field_simp
    linarith
  · intro h0
    rw [h0]
    field_simp
    ring

/-- Acemoglu, §8.8, MS p. 332: the after-tax steady state `k*(τ) = g(δ + (ρ + θg)/(1 − τ))`
(`g` the inverse marginal product) solves (8.37), and higher capital-income taxes give strictly
lower `k*`: for `τ₁ < τ₂ < 1` and `ρ + θg > 0`, `k*(τ₂) < k*(τ₁)`. -/
theorem equation_8_37_strictAnti {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {ρ θ g δ τ₁ τ₂ : ℝ} (hr : 0 < ρ + θ * g) (hδ : 0 ≤ δ) (h12 : τ₁ < τ₂) (h2 : τ₂ < 1) :
    deriv f (marginalInverse P (δ + (ρ + θ * g) / (1 - τ₁))) = δ + (ρ + θ * g) / (1 - τ₁) ∧
    deriv f (marginalInverse P (δ + (ρ + θ * g) / (1 - τ₂))) = δ + (ρ + θ * g) / (1 - τ₂) ∧
    marginalInverse P (δ + (ρ + θ * g) / (1 - τ₂)) <
      marginalInverse P (δ + (ρ + θ * g) / (1 - τ₁)) := by
  have hp1 : 0 < 1 - τ₁ := by linarith
  have hp2 : 0 < 1 - τ₂ := by linarith
  have hr1 : 0 < δ + (ρ + θ * g) / (1 - τ₁) := by positivity
  have hr2 : 0 < δ + (ρ + θ * g) / (1 - τ₂) := by positivity
  refine ⟨(marginalInverse_spec P hr1).2, (marginalInverse_spec P hr2).2,
    marginalInverse_strictAnti P hr1 hr2 ?_⟩
  have : (ρ + θ * g) / (1 - τ₁) < (ρ + θ * g) / (1 - τ₂) :=
    div_lt_div_of_pos_left hr hp2 (by linarith)
  linarith

/-- Acemoglu, §8.9, MS p. 333: with `Y = K^{1−α}(AH)^α` and the investment tax, the steady-state
Euler condition `(1 − α)(AH/K)^α/(1 + τ) = ρ + δ` holds iff
`K = (1 − α)^{1/α} AH / [(1 + τ)(ρ + δ)]^{1/α}`; and `K/Y = (K/AH)^α`. -/
theorem section_8_9_capital {α τ ρ δ AH K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < 1 + τ)
    (hρδ : 0 < ρ + δ) (hAH : 0 < AH) (hK : 0 < K) :
    ((1 - α) * (AH / K) ^ α / (1 + τ) = ρ + δ ↔
      K = (1 - α) ^ (1 / α) * AH / ((1 + τ) * (ρ + δ)) ^ (1 / α)) ∧
    K / (K ^ (1 - α) * AH ^ α) = (K / AH) ^ α := by
  have h1α : 0 < 1 - α := by linarith
  have hb : 0 < (1 + τ) * (ρ + δ) := mul_pos hτ hρδ
  have hq : 0 < AH / K := div_pos hAH hK
  constructor
  · constructor
    · intro h
      have h' : (AH / K) ^ α = (1 + τ) * (ρ + δ) / (1 - α) := by
        field_simp at h ⊢
        linarith
      have hroot : AH / K = ((1 + τ) * (ρ + δ) / (1 - α)) ^ (1 / α) := by
        rw [← h', ← Real.rpow_mul hq.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
      rw [Real.div_rpow hb.le h1α.le] at hroot
      have hpos1 := Real.rpow_pos_of_pos hb (1 / α)
      have hpos2 := Real.rpow_pos_of_pos h1α (1 / α)
      field_simp at hroot ⊢
      linarith
    · intro h
      have hpos1 := Real.rpow_pos_of_pos hb (1 / α)
      have hpos2 := Real.rpow_pos_of_pos h1α (1 / α)
      have hq' : AH / K = ((1 + τ) * (ρ + δ)) ^ (1 / α) / (1 - α) ^ (1 / α) := by
        rw [h]; field_simp
      rw [hq', Real.div_rpow hpos1.le hpos2.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul h1α.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, Real.rpow_one]
      field_simp
  · rw [Real.div_rpow hK.le hAH.le, Real.rpow_sub hK, Real.rpow_one]
    have := Real.rpow_pos_of_pos hK α
    have := Real.rpow_pos_of_pos hAH α
    field_simp

/-- Acemoglu, (8.41), MS p. 334: comparing two countries with the same `AH` and steady-state
capital stocks as in `section_8_9_capital`,
`Y(τ)/Y(τ') = ((1 + τ')/(1 + τ))^{(1−α)/α}`. -/
theorem equation_8_41 {α τ τ' ρ δ AH : ℝ} (hα1 : α < 1) (hτ : 0 < 1 + τ)
    (hτ' : 0 < 1 + τ') (hρδ : 0 < ρ + δ) (hAH : 0 < AH) :
    let K := fun x : ℝ => (1 - α) ^ (1 / α) * AH / ((1 + x) * (ρ + δ)) ^ (1 / α)
    K τ ^ (1 - α) * AH ^ α / (K τ' ^ (1 - α) * AH ^ α) =
      ((1 + τ') / (1 + τ)) ^ ((1 - α) / α) := by
  intro K
  have h1α : 0 < 1 - α := by linarith
  have hb : 0 < (1 + τ) * (ρ + δ) := mul_pos hτ hρδ
  have hb' : 0 < (1 + τ') * (ρ + δ) := mul_pos hτ' hρδ
  have hKτ : K τ / K τ' = ((1 + τ') / (1 + τ)) ^ (1 / α) := by
    simp only [K]
    have hp := Real.rpow_pos_of_pos h1α (1 / α)
    have hp1 := Real.rpow_pos_of_pos hb (1 / α)
    have hp2 := Real.rpow_pos_of_pos hb' (1 / α)
    rw [show (1 + τ') / (1 + τ) = ((1 + τ') * (ρ + δ)) / ((1 + τ) * (ρ + δ)) by
      field_simp, Real.div_rpow hb'.le hb.le]
    field_simp
  have hK1 : 0 < K τ := by
    simp only [K]; positivity
  have hK2 : 0 < K τ' := by
    simp only [K]; positivity
  have hAα := Real.rpow_pos_of_pos hAH α
  have e : K τ ^ (1 - α) * AH ^ α / (K τ' ^ (1 - α) * AH ^ α) = (K τ / K τ') ^ (1 - α) := by
    rw [Real.div_rpow hK1.le hK2.le]
    field_simp
  rw [e, hKτ, ← Real.rpow_mul (div_pos hτ' hτ).le]
  congr 1
  ring

/-- Acemoglu, §8.9, MS pp. 334–335: with relative investment prices differing eightfold,
`α = 2/3` gives an income ratio `8^{1/2} ∈ (2.8, 2.9)` (the book's "≈ 3") and `α = 1/3` gives
`8^2 = 64`. -/
theorem section_8_9_numbers :
    (2.8 : ℝ) < (8 : ℝ) ^ ((1 - 2 / 3 : ℝ) / (2 / 3)) ∧
      (8 : ℝ) ^ ((1 - 2 / 3 : ℝ) / (2 / 3)) < 2.9 ∧
      (8 : ℝ) ^ ((1 - 1 / 3 : ℝ) / (1 / 3)) = 64 := by
  have e1 : ((1 - 2 / 3 : ℝ) / (2 / 3)) = 1 / 2 := by norm_num
  have e2 : ((1 - 1 / 3 : ℝ) / (1 / 3)) = (2 : ℕ) := by norm_num
  rw [e1, e2, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Acemoglu, Exercise 8.23, MS p. 343: a capital-income tax whose proceeds are rebated leaves
the Solow model's law of motion `k̇ = s f(k) − (n + g + δ)k` unchanged, so its steady state does
not depend on `τ`; in the neoclassical model the steady state `k*(τ)` of (8.37) is strictly
decreasing in `τ` (`equation_8_37_strictAnti`). -/
theorem exercise_8_23 {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {s n g ρ θ δ τ : ℝ} (hr : 0 < ρ + θ * g) (hδ : 0 ≤ δ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ k, s * ((1 - τ) * (deriv f k * k) + τ * (deriv f k * k) + (f k - deriv f k * k)) -
      (n + g + δ) * k = s * f k - (n + g + δ) * k) ∧
    marginalInverse P (δ + (ρ + θ * g) / (1 - τ)) <
      marginalInverse P (δ + (ρ + θ * g) / (1 - 0)) := by
  refine ⟨fun k => by ring, (equation_8_37_strictAnti P hr hδ hτ0 hτ1).2.2⟩

/-- Acemoglu, Exercise 8.18 (3), MS p. 341: with `K̇ = (1 − τ)I − δK`, a unit of output invested
yields `1 − τ` units of capital, so the household's Euler equation is
`ċ/c = ((1 − τ)f'(k) − δ − ρ)/θ` and the steady state (`τ(t) → τ < 1`) has
`f'(k*) = (ρ + δ)/(1 − τ)`, investment `I* = δk*/(1 − τ)`, public good `G* = τδk*/(1 − τ)`
and consumption `c* = f(k*) − δk*/(1 − τ)`; `k*` is strictly decreasing in `τ`. -/
theorem exercise_8_18 {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {ρ δ τ τ' fk k : ℝ} (hρδ : 0 < ρ + δ) (hττ : τ < τ') (hτ' : τ' < 1) :
    ((1 - τ) * fk - δ - ρ = 0 ↔ fk = (ρ + δ) / (1 - τ)) ∧
    (0 = (1 - τ) * (δ * k / (1 - τ)) - δ * k) ∧
    τ * (δ * k / (1 - τ)) + (1 - τ) * (δ * k / (1 - τ)) = δ * k / (1 - τ) ∧
    marginalInverse P ((ρ + δ) / (1 - τ')) < marginalInverse P ((ρ + δ) / (1 - τ)) := by
  have h1 : 1 - τ ≠ 0 := by linarith
  have hp1 : 0 < 1 - τ := by linarith
  have hp2 : 0 < 1 - τ' := by linarith
  refine ⟨⟨fun h => by field_simp; linarith, fun h => by rw [h]; field_simp; ring⟩,
    by field_simp; ring, by field_simp; ring, ?_⟩
  exact marginalInverse_strictAnti P (div_pos hρδ hp1) (div_pos hρδ hp2)
    (div_lt_div_of_pos_left hρδ hp2 (by linarith))

end Acemoglu.NeoclassicalGrowth
