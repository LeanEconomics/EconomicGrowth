/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Exercises 7.14(1), 7.17 and 7.18 (finite horizon)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 7.14, 7.17 and 7.18,
MS pp. 302–304.

* Exercise 7.14(1): integration by parts,
  `W = ∫_0^{t₁}[H + λ̇x] − λ(t₁)x(t₁) + λ(0)x₀`: `exercise_7_14_1`.
* Exercise 7.17 (`max ∫_0^1 f(x, y)`, `ẋ = y²`, `x(0) = 0`, `x(1) = 1`) is false as printed: for
  `f = 0`, both `y ≡ 1` and `y ≡ −1` are optimal (no uniqueness), and `y ≡ 1`, `λ ≡ 0` satisfies
  the conditions of Theorem 7.2 (`exercise_7_17_printed_false`). With the probably intended
  endpoint `x(1) = 0`, only `y = 0` is feasible (`exercise_7_17_corrected_feasible`) and the
  conditions fail whenever `f_y(0, 0) ≠ 0` (`exercise_7_17_corrected`): the problem is abnormal.
* Exercise 7.18 (`max −∫_0^1 x²`, `ẋ = y²`, `x(0) = 0`, `x(1) = 1`): every feasible payoff is
  negative, but `x = tⁿ` gives `−1/(2n + 1)`, so no solution exists at all
  (`exercise_7_18`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section FiniteHorizonExercises

/-- Acemoglu, Exercise 7.14(1), MS p. 302: with `ẋ = g` and any differentiable `λ`,
`∫_0^{t₁} f = ∫_0^{t₁}[f + λg + λ̇x] − λ(t₁)x(t₁) + λ(0)x(0)`. -/
theorem exercise_7_14_1 {f g : ℝ → ℝ → ℝ → ℝ} {x y lam lam' : ℝ → ℝ} {t1 : ℝ}
    (hx : ∀ t ∈ uIcc 0 t1, HasDerivAt x (g t (x t) (y t)) t)
    (hl : ∀ t ∈ uIcc 0 t1, HasDerivAt lam (lam' t) t)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1)
    (hg : IntervalIntegrable (fun t => g t (x t) (y t)) volume 0 t1)
    (hl' : IntervalIntegrable lam' volume 0 t1) :
    ∫ t in (0 : ℝ)..t1, f t (x t) (y t) =
      (∫ t in (0 : ℝ)..t1, (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t)) -
        lam t1 * x t1 + lam 0 * x 0 := by
  have hlc : ContinuousOn lam (uIcc 0 t1) := fun t ht => (hl t ht).continuousAt.continuousWithinAt
  have hxc : ContinuousOn x (uIcc 0 t1) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hl hx hl' hg
  have h1 : IntervalIntegrable (fun t => lam t * g t (x t) (y t)) volume 0 t1 :=
    hg.continuousOn_mul hlc
  have h2 : IntervalIntegrable (fun t => lam' t * x t) volume 0 t1 := hl'.mul_continuousOn hxc
  rw [intervalIntegral.integral_add (hf.add h1) h2, intervalIntegral.integral_add hf h1, hibp]
  ring

/-- Exercises 7.17–7.18: feasibility for `ẋ = y²` on `[0, 1]` with `x(0) = 0`, `x(1) = x₁`
(continuous control). -/
def SquareControlFeasible (x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  Continuous y ∧ (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (y t ^ 2) t) ∧ x 0 = 0 ∧ x 1 = x1

/-- Acemoglu, Exercise 7.17 as printed, MS p. 304: for every `C¹` `f`, the problem has a solution,
unique on `[0, 1]`, and it violates the conditions of Theorem 7.2 (no `C¹` costate with
`f_y + λ·2y = 0` and `λ̇ = −f_x` on `[0, 1]`). -/
def printedExercise_7_17 : Prop :=
  ∀ (f fx fy : ℝ → ℝ → ℝ), ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => f z v) (fx z v) z) →
    (∀ z v, HasDerivAt (fun v => f z v) (fy z v) v) →
    ∃ x y, SquareControlFeasible 1 x y ∧
      (∀ x' y', SquareControlFeasible 1 x' y' →
        ∫ t in (0 : ℝ)..1, f (x' t) (y' t) ≤ ∫ t in (0 : ℝ)..1, f (x t) (y t)) ∧
      (∀ x' y', SquareControlFeasible 1 x' y' →
        (∫ t in (0 : ℝ)..1, f (x t) (y t)) ≤ ∫ t in (0 : ℝ)..1, f (x' t) (y' t) →
        ∀ t ∈ Icc (0 : ℝ) 1, x' t = x t ∧ y' t = y t) ∧
      ¬ ∃ lam : ℝ → ℝ, ∀ t ∈ Icc (0 : ℝ) 1, fy (x t) (y t) + lam t * (2 * y t) = 0 ∧
        HasDerivAt lam (-(fx (x t) (y t) + lam t * 0)) t

/-- `x = t`, `y ≡ c` with `c² = 1` is feasible. -/
theorem squareControl_linear {c : ℝ} (hc : c ^ 2 = 1) :
    SquareControlFeasible 1 (fun t => t) (fun _ => c) :=
  ⟨continuous_const, fun t _ => by rw [hc]; exact hasDerivAt_id' t, rfl, rfl⟩

/-- Acemoglu, Exercise 7.17, MS p. 304: false as printed. For `f = 0` every feasible pair is
optimal; `y ≡ 1` and `y ≡ −1` are distinct solutions, and every solution together with `λ ≡ 0`
satisfies the conditions of Theorem 7.2. -/
theorem exercise_7_17_printed_false : ¬ printedExercise_7_17 := by
  intro h
  obtain ⟨x, y, hxy, -, huniq, hviol⟩ := h (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    contDiff_const (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_const v _)
  apply hviol
  exact ⟨fun _ => 0, fun t _ => ⟨by ring, by simpa using hasDerivAt_const t (0 : ℝ)⟩⟩

/-- Exercise 7.17 (non-uniqueness): for `f = 0`, the two feasible pairs `y ≡ 1`, `y ≡ −1` have
the same (maximal) payoff and differ. -/
theorem exercise_7_17_not_unique :
    SquareControlFeasible 1 (fun t => t) (fun _ => 1) ∧
      SquareControlFeasible 1 (fun t => t) (fun _ => -1) ∧ (fun _ : ℝ => (1 : ℝ)) 0 ≠ -1 :=
  ⟨squareControl_linear (by norm_num), squareControl_linear (by norm_num), by norm_num⟩

/-- Exercise 7.17 corrected (endpoint `x(1) = 0`): the only feasible control is `0` on `(0, 1)`
(and the state is `0` on `[0, 1]`). -/
theorem exercise_7_17_corrected_feasible {x y : ℝ → ℝ} (h : SquareControlFeasible 0 x y) :
    (∀ t ∈ Icc (0 : ℝ) 1, x t = 0) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, y t = 0 := by
  obtain ⟨-, hd, h0, h1⟩ := h
  have hmono : MonotoneOn x (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => y t ^ 2) (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
      (fun t _ => sq_nonneg (y t))
    rw [interior_Icc] at ht
    exact (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
  have hx : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
    intro t ht
    have a := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    have b := hmono ht ⟨zero_le_one, le_rfl⟩ ht.2
    rw [h0] at a
    rw [h1] at b
    linarith
  refine ⟨hx, fun t ht => ?_⟩
  have hev : x =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hx s (Ioo_subset_Icc_self hs)
  have := (hasDerivAt_const t (0 : ℝ)).unique
    ((hd t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq hev.symm)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm

/-- Exercise 7.17 corrected: with `x(1) = 0` and `f_y(0, 0) ≠ 0`, no costate satisfies
`f_y + λ·2y = 0` at the (only) feasible pair: the problem is abnormal, so Theorem 7.2 as
printed (without `λ₀`) fails. -/
theorem exercise_7_17_corrected {fy : ℝ → ℝ → ℝ} (hfy : fy 0 0 ≠ 0) {x y : ℝ → ℝ}
    (h : SquareControlFeasible 0 x y) :
    ¬ ∃ lam : ℝ → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, fy (x t) (y t) + lam t * (2 * y t) = 0 := by
  rintro ⟨lam, hlam⟩
  obtain ⟨hx, hy⟩ := exercise_7_17_corrected_feasible h
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := hlam _ ht
  rw [hx _ (Ioo_subset_Icc_self ht), hy _ ht, mul_zero, mul_zero, add_zero] at this
  exact hfy this

/-- Acemoglu, Exercise 7.18, MS p. 304: `max −∫_0^1 x²` subject to `ẋ = y²`, `x(0) = 0`,
`x(1) = 1` has no solution (with continuous control, a fortiori no continuously differentiable
one): every feasible payoff is negative, while `x = tⁿ` gives `−1/(2n + 1) → 0`. -/
theorem exercise_7_18 :
    ¬ ∃ x y, SquareControlFeasible 1 x y ∧ ∀ x' y', SquareControlFeasible 1 x' y' →
      -(∫ t in (0 : ℝ)..1, x' t ^ 2) ≤ -(∫ t in (0 : ℝ)..1, x t ^ 2) := by
  rintro ⟨x, y, ⟨-, hd, -, h1⟩, hmax⟩
  have hxc : ContinuousOn x (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hpos : 0 < ∫ t in (0 : ℝ)..1, x t ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one (hxc.pow 2) (fun t _ => sq_nonneg _)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h1]; norm_num⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (∫ t in (0 : ℝ)..1, x t ^ 2))
  set m := n + 2 with hm
  have hfeas : SquareControlFeasible 1 (fun t => t ^ m) (fun t => Real.sqrt (m * t ^ (m - 1))) := by
    refine ⟨by fun_prop, fun t ht => ?_, by simp [hm], by simp⟩
    rw [Real.sq_sqrt (by have := pow_nonneg ht.1 (m - 1); positivity)]
    exact hasDerivAt_pow m t
  have := hmax _ _ hfeas
  have hint : ∫ t in (0 : ℝ)..1, (t ^ m) ^ 2 = 1 / (2 * m + 1) := by
    simp_rw [← pow_mul]
    rw [integral_pow]
    push_cast
    ring_nf
  rw [hint] at this
  have hm' : (n : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; linarith
  have h2 : 1 / (2 * (m : ℝ) + 1) < ∫ t in (0 : ℝ)..1, x t ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  linarith

end FiniteHorizonExercises

end Acemoglu.OptimalControl
