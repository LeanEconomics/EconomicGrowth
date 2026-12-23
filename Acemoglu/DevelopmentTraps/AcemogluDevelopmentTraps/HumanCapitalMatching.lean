/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Random matching of human and physical capital (Acemoglu, Exercise 21.18, part 2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, Exercise 21.18 (MS pp. 921–923),
after Acemoglu (1997b). Firms choose capital `k` at unit cost `R` before matching randomly with a
worker drawn from `μ_t`; output `A k^α h^{1-α}`; the wage is the printed bargaining formula.

Part (2), for the case without firing (`η < η*`; the threshold `η*` itself is not derived here):

* `exercise_21_18_2_profit`: expected profit is `(1-β²) A H̄ k^α - β(1-β) A H̄ K̄ - R k`, with
  `H̄ = ∫ h^{1-α} dμ` and `K̄ = ∫ k^α dν`.
* `exercise_21_18_2_optimal_k`: the unique maximiser is `k* = (α(1-β²) A H̄/R)^{1/(1-α)}`, the same
  for all firms (general lemma `acemogluMatching_power_argmax`, via Bernoulli's inequality).
* `exercise_21_18_2_output_mono`: output `A k*^α H̄` is strictly increasing in `H̄`, and
  `exercise_21_18_2_spread`: a mean-preserving two-point spread strictly lowers `H̄` (strict
  concavity of `h^{1-α}`), hence output.

Parts (1), (3)–(6) are not formalised (Nash-bargaining derivation, the two-group dynamics of
`φ(t)` and the threshold `φ̄`, discussion).
-/

namespace Acemoglu.DevelopmentTraps

open Set MeasureTheory

section HumanCapitalMatching

/-- For `c, R > 0` and `0 < α < 1`, `k ↦ c k^α - R k` on `[0, ∞)` has the unique maximiser
`k* = (α c/R)^{1/(1-α)}`. -/
theorem acemogluMatching_power_argmax {c R α : ℝ} (hc : 0 < c) (hR : 0 < R) (hα0 : 0 < α)
    (hα1 : α < 1) {k : ℝ} (hk : 0 ≤ k) (hne : k ≠ (α * c / R) ^ (1 / (1 - α))) :
    c * k ^ α - R * k <
      c * ((α * c / R) ^ (1 / (1 - α))) ^ α - R * (α * c / R) ^ (1 / (1 - α)) := by
  set ks := (α * c / R) ^ (1 / (1 - α)) with hks
  have hb : 0 < α * c / R := by positivity
  have hkspos : 0 < ks := Real.rpow_pos_of_pos hb _
  have h1α : (1 - α) ≠ 0 := by linarith
  -- first-order condition: `α c k*^α = R k*`
  have hpow : ks ^ (1 - α) = α * c / R := by
    rw [hks, ← Real.rpow_mul hb.le, one_div_mul_cancel h1α, Real.rpow_one]
  have hsplit : ks ^ α * ks ^ (1 - α) = ks := by
    rw [← Real.rpow_add hkspos, add_sub_cancel, Real.rpow_one]
  have hfoc : α * c * ks ^ α = R * ks := by
    calc α * c * ks ^ α = R * (ks ^ α * (α * c / R)) := by field_simp
      _ = R * ks := by rw [← hpow, hsplit]
  set s := k / ks - 1 with hs
  have hs1 : -1 ≤ s := by rw [hs]; have := div_nonneg hk hkspos.le; linarith
  have hs0 : s ≠ 0 := by
    rw [hs, sub_ne_zero]; intro h; exact hne ((div_eq_one_iff_eq hkspos.ne').mp h)
  have hkeq : k = ks * (1 + s) := by rw [hs]; field_simp; ring
  have hber := rpow_one_add_lt_one_add_mul_self hs1 hs0 hα0 hα1
  have hkα : k ^ α = ks ^ α * (1 + s) ^ α := by
    rw [hkeq, Real.mul_rpow hkspos.le (by linarith)]
  have hlt : c * k ^ α < c * (ks ^ α * (1 + α * s)) := by
    rw [hkα]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hber (Real.rpow_pos_of_pos hkspos _)) hc
  have : c * (ks ^ α * (1 + α * s)) - R * k = c * ks ^ α - R * ks := by
    rw [hkeq]; linear_combination s * hfoc
  linarith

/-- Acemoglu, Exercise 21.18(2), MS p. 922: with the printed wage
`w = βAk^αh^{1-α} - β(1-β)Ak^αH̄ + β(1-β)Ah^{1-α}K̄`, a firm with capital `k` matched with a random
worker from `μ` (a probability measure, `h^{1-α}` integrable with integral `H̄`) has expected profit
`(1-β²) A H̄ k^α - β(1-β) A H̄ K̄ - R k`. -/
theorem exercise_21_18_2_profit {μ : Measure ℝ} [IsProbabilityMeasure μ] {α β A R k Kbar : ℝ}
    (hint : Integrable (fun h : ℝ => h ^ (1 - α)) μ) :
    (∫ h, (A * k ^ α * h ^ (1 - α) - (β * A * k ^ α * h ^ (1 - α) -
        β * (1 - β) * A * k ^ α * (∫ h', h' ^ (1 - α) ∂μ) +
        β * (1 - β) * A * h ^ (1 - α) * Kbar)) ∂μ) - R * k =
      (1 - β ^ 2) * A * (∫ h, h ^ (1 - α) ∂μ) * k ^ α -
        β * (1 - β) * A * (∫ h, h ^ (1 - α) ∂μ) * Kbar - R * k := by
  set H := ∫ h, h ^ (1 - α) ∂μ with hH
  have hfun : (fun h : ℝ => A * k ^ α * h ^ (1 - α) - (β * A * k ^ α * h ^ (1 - α) -
      β * (1 - β) * A * k ^ α * H + β * (1 - β) * A * h ^ (1 - α) * Kbar)) =
      fun h => ((1 - β) * A * k ^ α - β * (1 - β) * A * Kbar) * h ^ (1 - α) +
        β * (1 - β) * A * k ^ α * H := by
    funext h; ring
  rw [hfun, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← hH]
  ring

/-- Acemoglu, Exercise 21.18(2), MS p. 922: every firm's optimal capital is
`k* = (α(1-β²) A H̄/R)^{1/(1-α)}` (the `K̄` term does not depend on the firm's own `k`). -/
theorem exercise_21_18_2_optimal_k {α β A R Hbar Kbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hA : 0 < A) (hR : 0 < R) (hH : 0 < Hbar) {k : ℝ} (hk : 0 ≤ k)
    (hne : k ≠ (α * ((1 - β ^ 2) * A * Hbar) / R) ^ (1 / (1 - α))) :
    (1 - β ^ 2) * A * Hbar * k ^ α - β * (1 - β) * A * Hbar * Kbar - R * k <
      (1 - β ^ 2) * A * Hbar * ((α * ((1 - β ^ 2) * A * Hbar) / R) ^ (1 / (1 - α))) ^ α -
        β * (1 - β) * A * Hbar * Kbar - R * (α * ((1 - β ^ 2) * A * Hbar) / R) ^ (1 / (1 - α)) := by
  have hc : 0 < (1 - β ^ 2) * A * Hbar := by
    have : 0 < 1 - β ^ 2 := by nlinarith
    positivity
  have := acemogluMatching_power_argmax hc hR hα0 hα1 hk hne
  linarith

/-- Acemoglu, Exercise 21.18(2), MS p. 922: aggregate output `A k*^α H̄` with
`k* = (α(1-β²)AH̄/R)^{1/(1-α)}` is strictly increasing in `H̄ > 0`. -/
theorem exercise_21_18_2_output_mono {α β A R H H' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hA : 0 < A) (hR : 0 < R) (hH : 0 < H) (hHH : H < H') :
    A * ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α * H <
      A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α * H' := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  have hx : 0 < α * ((1 - β ^ 2) * A * H) / R := by positivity
  have hxx : α * ((1 - β ^ 2) * A * H) / R < α * ((1 - β ^ 2) * A * H') / R := by
    apply div_lt_div_of_pos_right _ hR
    apply mul_lt_mul_of_pos_left _ hα0
    exact mul_lt_mul_of_pos_left hHH (by positivity)
  have h1 : (α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α)) <
      (α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α)) :=
    Real.rpow_lt_rpow hx.le hxx (by have : 0 < 1 - α := by linarith
                                    positivity)
  have h2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hx _).le h1 hα0
  have h3 : 0 < ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α := by positivity
  have : A * ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α <
      A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α :=
    mul_lt_mul_of_pos_left h2 hA
  calc A * ((α * ((1 - β ^ 2) * A * H) / R) ^ (1 / (1 - α))) ^ α * H
      < A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α * H :=
        mul_lt_mul_of_pos_right this hH
    _ < A * ((α * ((1 - β ^ 2) * A * H') / R) ^ (1 / (1 - α))) ^ α * H' :=
        mul_lt_mul_of_pos_left hHH
          (mul_pos hA (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hx.trans hxx) _) _))

/-- Acemoglu, Exercise 21.18(2), MS p. 922: a mean-preserving spread of a worker's human capital
`h` into `h ± d` (`0 < d ≤ h`) strictly lowers `H̄`, the mean of `h^{1-α}`. -/
theorem exercise_21_18_2_spread {α h d : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 < d)
    (hdh : d ≤ h) :
    1 / 2 * (h - d) ^ (1 - α) + 1 / 2 * (h + d) ^ (1 - α) < h ^ (1 - α) := by
  have hc := Real.strictConcaveOn_rpow (p := 1 - α) (by linarith) (by linarith)
  have := hc.2 (mem_Ici.mpr (show (0 : ℝ) ≤ h - d by linarith))
    (mem_Ici.mpr (show (0 : ℝ) ≤ h + d by linarith)) (ne_of_lt (by linarith))
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  have hmid : 1 / 2 * (h - d) + 1 / 2 * (h + d) = h := by ring
  rw [hmid] at this
  exact this

end HumanCapitalMatching

end Acemoglu.DevelopmentTraps
