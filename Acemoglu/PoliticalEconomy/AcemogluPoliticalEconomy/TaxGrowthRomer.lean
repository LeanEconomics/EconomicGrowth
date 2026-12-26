/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluEndogenousGrowth.RomerExternality

/-!
# Taxation with a Romer (1986) externality (Acemoglu, Exercise 22.2)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 22.2, MS p. 1014: the model of
§22.2 with `Y_i = F(K_i, A L_i)` and `A = BK` (Chapter 11).

* The private return per unit of capital, holding knowledge `A = BK` fixed, is the constant
  `R = f̃(L) − Lf̃'(L)` (`exercise_22_2_return`, from Chapter 11's `equation_11_38`).
* With the linear utility of §22.2 the entrepreneur's investment problem is linear in next
  period's capital: if `β((1 − τ)R + 1 − δ) > 1` it has no solution (unbounded), if `< 1` the
  unique solution is zero investment, and only at equality is positive investment optimal
  (`exercise_22_2_linear`). So under linear utility a positive, finite growth rate is pinned
  down only at one tax rate, and the exercise needs concave utility.
* With CRRA utility (Euler equation `c_{t+1}/c_t = (β((1 − τ)R + 1 − δ))^{1/θ}`), the growth
  factor is strictly decreasing in the tax, so any positive tax by the elite lowers the growth
  rate (`exercise_22_2_growth`). The MPE tax itself is not formalised (it needs the elite's
  dynamic programme with a growing state).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section Romer

/-- Exercise 22.2 (Chapter 11, (11.38)): with `A = BK` taken as given, the private marginal
product of capital is `R = f̃(L) − Lf̃'(L)`, independent of `K`. -/
theorem exercise_22_2_return {F : ℝ → ℝ → ℝ} {B K L φ1 : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K)
    (hφ : HasDerivAt (fun x => F 1 x) φ1 (B * L)) :
    HasDerivAt (fun k => F k (B * K * L))
      (Acemoglu.EndogenousGrowth.romerFtilde F B L - L * (B * φ1)) K :=
  Acemoglu.EndogenousGrowth.equation_11_38 hF hK hφ

/-- Exercise 22.2 with linear utility: the investment problem `max_{K' ≥ 0} (c − 1)K'` with
`c = β((1 − τ)R + 1 − δ)` is unbounded if `c > 1`, has the unique solution `K' = 0` if `c < 1`,
and is solved by every `K'` if `c = 1`. -/
theorem exercise_22_2_linear (c : ℝ) :
    (1 < c → ∀ M, ∃ K' : ℝ, 0 ≤ K' ∧ M < (c - 1) * K') ∧
      (c < 1 → ∀ K' : ℝ, 0 < K' → (c - 1) * K' < (c - 1) * 0) ∧
      (c = 1 → ∀ K' : ℝ, (c - 1) * K' = 0) := by
  refine ⟨fun hc M => ?_, fun hc K' hK => ?_, fun hc K' => by rw [hc]; ring⟩
  · refine ⟨(|M| + 1) / (c - 1), div_nonneg (by positivity) (by linarith), ?_⟩
    rw [mul_div_cancel₀ _ (by linarith)]
    linarith [le_abs_self M]
  · nlinarith

/-- Exercise 22.2 with CRRA utility (`θ > 0`): the consumption growth factor
`(β((1 − τ)R + 1 − δ))^{1/θ}` is strictly decreasing in the tax on `[0, 1]` when `R > 0`, so a
positive tax lowers the growth rate. -/
theorem exercise_22_2_growth {β R δ θ : ℝ} (hβ : 0 < β) (hR : 0 < R) (hδ : δ ≤ 1) (hθ : 0 < θ) :
    StrictAntiOn (fun τ => (β * ((1 - τ) * R + 1 - δ)) ^ (1 / θ)) (Icc 0 1) := by
  intro x hx y hy hxy
  apply Real.rpow_lt_rpow
  · have : 0 ≤ (1 - y) * R := mul_nonneg (by linarith [hy.2]) hR.le
    have : 0 ≤ (1 - y) * R + 1 - δ := by linarith
    positivity
  · apply mul_lt_mul_of_pos_left _ hβ
    nlinarith
  · positivity

end Romer

end Acemoglu.PoliticalEconomy
