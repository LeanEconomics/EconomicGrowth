import AcemogluSolow
import Solow1956
import AcemogluDifferentialEquations
import Mathlib
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Convergence in the Solow model (Acemoglu §3.2, Example 3.1, Exercises 3.3–3.5)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 3, MS pp. 90–93 and
Exercises 3.3–3.5, MS p. 127. Income per capita is `y = A f(k)` (3.5), `Ȧ/A = g`, and the
effective capital–labour ratio obeys `k̇/k = s f(k)/k − (δ + g + n)` (3.6). We write
`m = δ + g + n` and `u = log k`.

* (3.7): `equation_3_7` (`ẏ/y = g + ε_f(k) k̇/k`); `equation_3_7_elasticity`
  (`ε_f(k) ∈ (0,1)` for an intensive technology with `f(0) ≥ 0`, from Ch 2's `equation_2_28`).
* The two first-order expansions: `equation_3_8_capital` (the derivative of `k̇/k` in `log k` at
  `k*` is `(ε_f(k*) − 1) m`), `equation_3_8_output` (the derivative of `log y` in `log k` is
  `ε_f(k*)`), `equation_3_8_growth` (the derivative of `ẏ/y − g` in `log k` is
  `ε_f(k*)(ε_f(k*) − 1) m`).
* (3.8): `equation_3_8` (`ẏ/y − g + (1 − ε_f(k*)) m (log y − log y*)` is flat to first order at
  `k*`), `equation_3_8_coefficient` (whenever `ẏ/y − g` is a differentiable function `Φ` of the
  gap `log y − log y*`, `Φ'(0) = −(1 − ε_f(k*)) m`), `equation_3_8_speed` (the coefficient is
  EconomicGrowth's `convergenceSpeed` at the steady state, via `convergenceSpeed_steady_share`).
* Example 3.1: `example_3_1` (Cobb–Douglas: `ε_f = α`, speed `(1 − α) m`, via `cobbDouglas_speed`),
  `example_3_1_numeric` (`(2/3)(0.08) ∈ (0.053, 0.054)`), `example_3_1_halving` (halving a
  100% income gap takes between 10 and 10.1 years: "little more than 10 years").
* Exercise 3.3: `exercise_3_3` (exact Cobb–Douglas analogue
  `ẏ/y = g + α m (exp(−(1−α)/α · (log y − log y*)) − 1)`), `exercise_3_3_deriv` (its slope at 0 is
  `−(1 − α) m`, the (3.8) coefficient), `exercise_3_3_speed_strictAnti` (the convergence rate is
  strictly decreasing in `log y − log y*`: faster below the steady state, slower above).
* Exercise 3.4: `exercise_3_4_gap` (under (3.8) the log gap of two such countries decays as
  `e^{−βt}`), `exercise_3_4` (from `y₁ = 2 y₂` the gap reaches 10% exactly at
  `T = log(log 2 / log 1.1)/β`, and `37.1 < T < 37.3` years with Example 3.1's parameters).
* Exercise 3.5: `exercise_3_5` (per-country (3.8) gives the (3.10) form with country intercepts
  and slopes), `exercise_3_5_cobbDouglas` (Cobb–Douglas, common `α, δ, n`: one slope
  `−(1−α)(δ+g+n)`, intercepts strictly increasing in the saving rate).
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.SolowData

section Convergence

/-- The elasticity `ε_f(k) = f'(k) k / f(k)` of the intensive production function. -/
noncomputable def solowConvElasticity (f : ℝ → ℝ) (k : ℝ) : ℝ := deriv f k * k / f k

/-! ### Equation (3.7) -/

/-- Acemoglu (3.7), MS p. 91: with `y = A f(k)` and `Ȧ/A = g`,
`ẏ/y = g + ε_f(k) k̇/k`. -/
theorem equation_3_7 {f A k : ℝ → ℝ} {g kd t : ℝ} (hf : DifferentiableAt ℝ f (k t))
    (hA : HasDerivAt A (g * A t) t) (hk : HasDerivAt k kd t) (hA0 : 0 < A t) (hk0 : 0 < k t)
    (hf0 : 0 < f (k t)) :
    ∃ yd, HasDerivAt (fun u => A u * f (k u)) yd t ∧
      yd / (A t * f (k t)) = g + solowConvElasticity f (k t) * (kd / k t) := by
  refine ⟨_, hA.mul (hf.hasDerivAt.comp t hk), ?_⟩
  unfold solowConvElasticity
  field_simp

/-- Acemoglu, MS p. 91: under Assumption 1 (intensive form, `f(0) ≥ 0`), `ε_f(k) ∈ (0, 1)`. -/
theorem equation_3_7_elasticity {f : ℝ → ℝ} (h : Acemoglu.Solow.IntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : 0 < solowConvElasticity f k ∧ solowConvElasticity f k < 1 := by
  obtain ⟨h1, h2⟩ := Acemoglu.Solow.equation_2_28 h hk
  have hd := h.marginal_positive k hk
  have hf : 0 < f k := by nlinarith
  unfold solowConvElasticity
  exact ⟨by positivity, by rw [div_lt_one hf]; linarith⟩

/-! ### The first-order expansions behind (3.8) -/

theorem solowConv_comp_exp_hasDerivAt {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun u => f (Real.exp u)) (deriv f k * k) (Real.log k) := by
  have h := (hf.hasDerivAt.comp_of_eq (Real.log k) (Real.hasDerivAt_exp (Real.log k))
    (Real.exp_log hk).symm)
  rwa [Real.exp_log hk] at h

/-- Acemoglu, first display on MS p. 91: at a steady state (`s f(k*)/k* = m`), the derivative of
`k̇/k = s f(k)/k − m` with respect to `log k` at `log k*` is `(ε_f(k*) − 1) m`. -/
theorem equation_3_8_capital {f : ℝ → ℝ} {s m k : ℝ} (hk : 0 < k) (hf : DifferentiableAt ℝ f k)
    (hfk : 0 < f k) (hss : s * f k / k = m) :
    HasDerivAt (fun u => s * f (Real.exp u) / Real.exp u - m)
      ((solowConvElasticity f k - 1) * m) (Real.log k) := by
  have h1 := (solowConv_comp_exp_hasDerivAt hk hf).const_mul s
  have h2 := h1.div (Real.hasDerivAt_exp (Real.log k)) (Real.exp_pos _).ne'
  refine (h2.sub_const m).congr_deriv ?_
  rw [Real.exp_log hk, ← hss]
  unfold solowConvElasticity
  field_simp

/-- Acemoglu, MS p. 91: the derivative of `log y = log A + log f(k)` with respect to `log k` at
`log k*` is `ε_f(k*)`. -/
theorem equation_3_8_output {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hf : DifferentiableAt ℝ f k)
    (hfk : 0 < f k) :
    HasDerivAt (fun u => Real.log (f (Real.exp u))) (solowConvElasticity f k) (Real.log k) := by
  have h := (solowConv_comp_exp_hasDerivAt hk hf).log (by rw [Real.exp_log hk]; exact hfk.ne')
  rw [Real.exp_log hk] at h
  unfold solowConvElasticity
  convert h using 1

/-- Acemoglu, second display on MS p. 91: by (3.7), `ẏ/y − g = ε_f(k) k̇/k`; as a function of
`log k` its derivative at a steady state is `ε_f(k*) (ε_f(k*) − 1) m`. Needs `f'` continuous at
`k*` (as for EconomicGrowth's `Technology`). -/
theorem equation_3_8_growth {f : ℝ → ℝ} {s m k : ℝ} (hk : 0 < k) (hf : DifferentiableAt ℝ f k)
    (hfc : ContinuousAt (deriv f) k) (hfk : 0 < f k) (hss : s * f k / k = m) :
    HasDerivAt (fun u => solowConvElasticity f (Real.exp u) *
        (s * f (Real.exp u) / Real.exp u - m))
      (solowConvElasticity f k * ((solowConvElasticity f k - 1) * m)) (Real.log k) := by
  have hG := equation_3_8_capital hk hf hfk hss
  have hG0 : s * f (Real.exp (Real.log k)) / Real.exp (Real.log k) - m = 0 := by
    rw [Real.exp_log hk, hss, sub_self]
  have hεc : ContinuousAt (fun u => solowConvElasticity f (Real.exp u)) (Real.log k) := by
    unfold solowConvElasticity
    have hexp := Real.continuous_exp.continuousAt (x := Real.log k)
    have hd : ContinuousAt (fun u => deriv f (Real.exp u)) (Real.log k) :=
      hfc.comp_of_eq hexp (Real.exp_log hk)
    have hfe : ContinuousAt (fun u => f (Real.exp u)) (Real.log k) :=
      hf.continuousAt.comp_of_eq hexp (Real.exp_log hk)
    exact (hd.mul hexp).div hfe (by rw [Real.exp_log hk]; exact hfk.ne')
  rw [hasDerivAt_iff_tendsto_slope] at hG ⊢
  have hε : Tendsto (fun u => solowConvElasticity f (Real.exp u)) (𝓝[≠] (Real.log k))
      (𝓝 (solowConvElasticity f k)) := by
    have := hεc.tendsto.mono_left (nhdsWithin_le_nhds (s := {Real.log k}ᶜ))
    rwa [Real.exp_log hk] at this
  refine (hε.mul hG).congr fun u => ?_
  simp only [slope_def_field, hG0, mul_zero, sub_zero]
  ring

/-- Acemoglu (3.8), MS p. 92, as a first-order statement: with `ẏ/y − g` and
`log y − log y* = log f(k) − log f(k*)` written as functions of `u = log k`,
`(ẏ/y − g) + (1 − ε_f(k*)) m (log y − log y*)` has zero derivative at `log k*`. -/
theorem equation_3_8 {f : ℝ → ℝ} {s m k : ℝ} (hk : 0 < k) (hf : DifferentiableAt ℝ f k)
    (hfc : ContinuousAt (deriv f) k) (hfk : 0 < f k) (hss : s * f k / k = m) :
    HasDerivAt (fun u => solowConvElasticity f (Real.exp u) *
        (s * f (Real.exp u) / Real.exp u - m) +
        (1 - solowConvElasticity f k) * m * (Real.log (f (Real.exp u)) - Real.log (f k)))
      0 (Real.log k) := by
  have h := (equation_3_8_growth hk hf hfc hfk hss).add
    (((equation_3_8_output hk hf hfk).sub_const (Real.log (f k))).const_mul
      ((1 - solowConvElasticity f k) * m))
  refine h.congr_deriv ?_
  ring

/-- Acemoglu (3.8), MS p. 92, coefficient form: if near `k*` the growth term `ẏ/y − g` is a
function `Φ` of the gap `log y − log y*`, differentiable at `0`, then `Φ'(0) = −(1 − ε_f(k*)) m`:
the convergence coefficient is `(1 − ε_f(k*))(δ + g + n)`. (For Cobb–Douglas `Φ` is explicit:
`exercise_3_3`, `exercise_3_3_deriv`.) -/
theorem equation_3_8_coefficient {f Φ : ℝ → ℝ} {s m k Φ' : ℝ} (hk : 0 < k)
    (hf : DifferentiableAt ℝ f k) (hfc : ContinuousAt (deriv f) k) (hfk : 0 < f k)
    (hss : s * f k / k = m) (hdf : 0 < deriv f k) (hΦ : HasDerivAt Φ Φ' 0)
    (hH : ∀ᶠ u in 𝓝 (Real.log k), solowConvElasticity f (Real.exp u) *
        (s * f (Real.exp u) / Real.exp u - m) =
      Φ (Real.log (f (Real.exp u)) - Real.log (f k))) :
    Φ' = -((1 - solowConvElasticity f k) * m) := by
  have hW := (equation_3_8_output hk hf hfk).sub_const (Real.log (f k))
  have hW0 : Real.log (f (Real.exp (Real.log k))) - Real.log (f k) = 0 := by
    rw [Real.exp_log hk, sub_self]
  have hcomp := HasDerivAt.comp (Real.log k) (hW0 ▸ hΦ) hW
  have hcomp' := hcomp.congr_of_eventuallyEq hH
  have huniq := (equation_3_8_growth hk hf hfc hfk hss).unique hcomp'
  have hε : 0 < solowConvElasticity f k := by unfold solowConvElasticity; positivity
  have : solowConvElasticity f k * (Φ' - (solowConvElasticity f k - 1) * m) = 0 := by
    linear_combination -huniq
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- Acemoglu, MS p. 92: for a neoclassical technology (EconomicGrowth's `Technology`) the (3.8)
coefficient `(1 − ε_f(k*)) m` is EconomicGrowth's `convergenceSpeed` at the steady state, and it
is positive. -/
theorem equation_3_8_speed {f : ℝ → ℝ} (h : Technology f) {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    (1 - solowConvElasticity f (steadyCapital h s m)) * m =
        convergenceSpeed f s (steadyCapital h s m) ∧
      0 < (1 - solowConvElasticity f (steadyCapital h s m)) * m := by
  have heq : (1 - solowConvElasticity f (steadyCapital h s m)) * m =
      convergenceSpeed f s (steadyCapital h s m) := by
    rw [convergenceSpeed_steady_share h hs hm, solowConvElasticity]
    ring
  exact ⟨heq, heq ▸ convergenceSpeed_pos h hs (steadyCapital_spec h hs hm).1⟩

/-! ### Example 3.1 -/

/-- Acemoglu, Example 3.1, MS p. 92: with `f(k) = k^α`, `ε_f(k) = α` for every `k > 0`, and the
convergence coefficient at the steady state is `(1 − α) m` (EconomicGrowth's
`cobbDouglas_speed`). -/
theorem example_3_1 {α s m : ℝ} (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hm : 0 < m) :
    (∀ k, 0 < k → solowConvElasticity (fun x => x ^ α) k = α) ∧
      convergenceSpeed (fun k : ℝ => k ^ α) s (steadyCapital (technology_rpow hα hα1) s m) =
        (1 - α) * m := by
  refine ⟨fun k hk => ?_, cobbDouglas_speed hα hα1 hs hm⟩
  unfold solowConvElasticity
  rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).deriv, Real.rpow_sub_one hk.ne']
  have := Real.rpow_pos_of_pos hk α
  field_simp

/-- Acemoglu, Example 3.1, MS pp. 92–93: with `α = 1/3`, `g = 0.02`, `n = 0.01`, `δ = 0.05` the
coefficient is `(1 − α)(δ + g + n) = 4/75 ∈ (0.053, 0.054)`; the text's `0.67 × 0.08 = 0.0536`. -/
theorem example_3_1_numeric :
    (1 - 1 / 3 : ℝ) * (0.05 + 0.02 + 0.01) = 4 / 75 ∧ (0.053 : ℝ) < 4 / 75 ∧ (4 / 75 : ℝ) < 0.054 ∧
      (0.67 : ℝ) * 0.08 = 0.0536 := by
  norm_num

/-- Bounds on `log 2` (Mathlib) and `log (3/2)`, `log (11/10)` (series). -/
theorem solowConv_log_bounds :
    (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6931471808 ∧
      (0.40546 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.40547 ∧
      (0.0953101 : ℝ) < Real.log (11 / 10) ∧ Real.log (11 / 10) < 0.0953102 := by
  refine ⟨Real.log_two_gt_d9, Real.log_two_lt_d9, ?_⟩
  have h3 := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num) 12
  have h11 := Real.abs_log_sub_add_sum_range_le (x := 1 / 11) (by norm_num) 8
  have e3 : Real.log (1 - 1 / 3) = -Real.log (3 / 2) := by
    rw [← Real.log_inv]; norm_num
  have e11 : Real.log (1 - 1 / 11) = -Real.log (11 / 10) := by
    rw [← Real.log_inv]; norm_num
  rw [e3] at h3
  rw [e11] at h11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3 h11
  rw [abs_le] at h3 h11
  norm_num at h3 h11
  refine ⟨by linarith [h3.1, h3.2], by linarith [h3.1, h3.2], by linarith [h11.1, h11.2],
    by linarith [h11.1, h11.2]⟩

/-- Upper bound for `exp x` on `0 ≤ x ≤ 1` from the degree-8 Taylor polynomial. -/
theorem solowConv_exp_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ ∑ i ∈ Finset.range 8, x ^ i / (Nat.factorial i) + x ^ 8 * (9 / (40320 * 8)) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 8) (by norm_num)
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.mp h).2
  norm_num [Nat.factorial] at this ⊢
  linarith

/-- Acemoglu, Example 3.1, MS p. 93: "the gap of income between two similar countries should be
halved in little more than 10 years". Under (3.8) with coefficient `β = 4/75` the log gap decays as
`e^{−βt}` (`exercise_3_4_gap`); halving a 100% gap (`y₁/y₂` from 2 to 1.5) takes
`log(log 2 / log 1.5)/β ∈ (10, 10.1)` years. -/
theorem example_3_1_halving :
    10 < Real.log (Real.log 2 / Real.log (3 / 2)) / (4 / 75) ∧
      Real.log (Real.log 2 / Real.log (3 / 2)) / (4 / 75) < 10.1 := by
  obtain ⟨h2l, h2u, h3l, h3u, -, -⟩ := solowConv_log_bounds
  have hR1 : (1.709 : ℝ) < Real.log 2 / Real.log (3 / 2) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hR2 : Real.log 2 / Real.log (3 / 2) < 1.710 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hRpos : 0 < Real.log 2 / Real.log (3 / 2) := by linarith
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_log_iff_exp_lt hRpos]
    have := solowConv_exp_le (x := 10 * (4 / 75)) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  · rw [div_lt_iff₀ (by norm_num), Real.log_lt_iff_lt_exp hRpos]
    have := Real.sum_le_exp_of_nonneg (x := 10.1 * (4 / 75)) (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith

/-! ### Exercise 3.3: the exact Cobb–Douglas analogue of (3.8) -/

/-- The exact Cobb–Douglas growth term: `ẏ/y − g = Φ(log y − log y*)` with
`Φ(v) = α m (exp(−(1−α)/α · v) − 1)`. -/
noncomputable def solowConvExactPhi (α m v : ℝ) : ℝ := α * m * (Real.exp (-((1 - α) / α * v)) - 1)

/-- Acemoglu, Exercise 3.3, MS p. 127: with `Y = A K^α L^{1−α}`, i.e. `y = A k^α` and
`k̇ = s k^α − m k`, and `y* = A k*^α` where `k*^{1−α} = s/m`, the exact law of motion is
`ẏ/y = g + α m (exp(−(1−α)/α · (log y − log y*)) − 1)`. -/
theorem exercise_3_3 {α s m g t : ℝ} {A k : ℝ → ℝ} {ks : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hks : 0 < ks) (hss : ks ^ (1 - α) = s / m) (hA0 : 0 < A t) (hk0 : 0 < k t)
    (hA : HasDerivAt A (g * A t) t) (hk : HasDerivAt k (s * k t ^ α - m * k t) t) :
    HasDerivAt (fun u => A u * k u ^ α)
      ((A t * k t ^ α) * (g + solowConvExactPhi α m
        (Real.log (A t * k t ^ α) - Real.log (A t * ks ^ α)))) t := by
  have hd := hA.mul (hk.rpow_const (p := α) (Or.inl hk0.ne'))
  refine hd.congr_deriv ?_
  have hgap : Real.log (A t * k t ^ α) - Real.log (A t * ks ^ α) =
      α * (Real.log (k t) - Real.log ks) := by
    rw [Real.log_mul hA0.ne' (Real.rpow_pos_of_pos hk0 α).ne',
      Real.log_mul hA0.ne' (Real.rpow_pos_of_pos hks α).ne', Real.log_rpow hk0,
      Real.log_rpow hks]
    ring
  have hexp : Real.exp (-((1 - α) / α * (α * (Real.log (k t) - Real.log ks)))) =
      k t ^ (α - 1) * (s / m) := by
    rw [← hss, Real.rpow_def_of_pos hk0, Real.rpow_def_of_pos hks, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold solowConvExactPhi
  rw [hgap, hexp, Real.rpow_sub_one hk0.ne']
  have hkα := Real.rpow_pos_of_pos hk0 α
  field_simp

/-- Acemoglu, Exercise 3.3: the exact `Φ` has slope `−(1 − α) m` at a zero gap, the (3.8)
coefficient of Example 3.1 (so `Φ` is an instance of `equation_3_8_coefficient`'s hypothesis). -/
theorem exercise_3_3_deriv {α m : ℝ} (hα : 0 < α) :
    HasDerivAt (solowConvExactPhi α m) (-((1 - α) * m)) 0 ∧ solowConvExactPhi α m 0 = 0 := by
  refine ⟨?_, by simp [solowConvExactPhi]⟩
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul ((1 - α) / α)).neg).exp.sub_const 1).const_mul
    (α * m)
  unfold solowConvExactPhi
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, id, mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp

/-- The secant slope of `exp` from `0`: `S(x) = (e^x − 1)/x`, `S(0) = 1`. -/
noncomputable def solowConvSecant (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x

theorem solowConvSecant_of_ne {x : ℝ} (hx : x ≠ 0) :
    solowConvSecant x = (Real.exp x - 1) / x := by
  simp [solowConvSecant, hx]

theorem solowConvSecant_zero : solowConvSecant 0 = 1 := by simp [solowConvSecant]

theorem solowConvSecant_strictMono : StrictMono solowConvSecant := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [solowConvSecant_of_ne hx.ne, solowConvSecant_of_ne hy.ne]
      have := strictConvexOn_exp.secant_strict_mono (a := 0) (mem_univ _) (mem_univ x)
        (mem_univ y) hx.ne hy.ne hxy
      simpa using this
    · rw [solowConvSecant_of_ne hx.ne, hy, solowConvSecant_zero, div_lt_iff_of_neg hx]
      linarith [Real.add_one_lt_exp hx.ne]
    · rw [solowConvSecant_of_ne hx.ne, solowConvSecant_of_ne hy.ne']
      have h1 : (Real.exp x - 1) / x < 1 := by
        rw [div_lt_iff_of_neg hx]; linarith [Real.add_one_lt_exp hx.ne]
      have h2 : 1 < (Real.exp y - 1) / y := by
        rw [lt_div_iff₀ hy]; linarith [Real.add_one_lt_exp hy.ne']
      linarith
  · subst hx
    rw [solowConvSecant_zero, solowConvSecant_of_ne hxy.ne', lt_div_iff₀ hxy]
    linarith [Real.add_one_lt_exp hxy.ne']
  · have hy : 0 < y := hx.trans hxy
    rw [solowConvSecant_of_ne hx.ne', solowConvSecant_of_ne hy.ne']
    have := strictConvexOn_exp.secant_strict_mono (a := 0) (mem_univ _) (mem_univ x)
      (mem_univ y) hx.ne' hy.ne' hxy
    simpa using this

/-- The exact Cobb–Douglas convergence rate as a function of the gap `v = log y − log y*`:
`−Φ(v)/v` for `v ≠ 0`, and `(1 − α) m` at `v = 0`. -/
noncomputable def solowConvExactSpeed (α m v : ℝ) : ℝ :=
  if v = 0 then (1 - α) * m else -solowConvExactPhi α m v / v

theorem solowConvExactSpeed_eq {α m : ℝ} (hα : 0 < α) (v : ℝ) :
    solowConvExactSpeed α m v = (1 - α) * m * solowConvSecant (-((1 - α) / α * v)) := by
  by_cases hv : v = 0
  · simp [hv, solowConvExactSpeed, solowConvSecant_zero]
  · have hs : solowConvExactSpeed α m v = -solowConvExactPhi α m v / v := by
      simp [solowConvExactSpeed, hv]
    rw [hs]
    unfold solowConvExactPhi
    by_cases hα1 : α = 1
    · subst hα1; simp
    · have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
      have : -((1 - α) / α * v) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (div_ne_zero h1 hα.ne') hv)
      rw [solowConvSecant_of_ne this]
      field_simp

/-- Acemoglu, Exercise 3.3, MS p. 127: the exact convergence rate `−Φ(v)/v` is strictly
decreasing in `v = log y − log y*` (for `0 < α < 1`, `m > 0`): economies below their steady state
converge faster than the linearised rate `(1 − α) m`, those above more slowly. -/
theorem exercise_3_3_speed_strictAnti {α m : ℝ} (hα : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    StrictAnti (solowConvExactSpeed α m) := by
  intro v w hvw
  rw [solowConvExactSpeed_eq hα, solowConvExactSpeed_eq hα]
  have hc : 0 < (1 - α) / α := div_pos (by linarith) hα
  have hpos : 0 < (1 - α) * m := mul_pos (by linarith) hm
  apply mul_lt_mul_of_pos_left _ hpos
  apply solowConvSecant_strictMono
  nlinarith

/-- Acemoglu, Example 3.1 and Exercise 3.3: for `f(k) = k^α` at a steady state
(`s f(k*)/k* = m`), the growth term `ε_f(k) (s f(k)/k − m)` equals `Φ(log y − log y*)` exactly,
with the explicit `Φ = solowConvExactPhi α m` (so the hypothesis of `equation_3_8_coefficient`
holds, globally). -/
theorem example_3_1_exact {α s m k : ℝ} (hα : 0 < α) (hk : 0 < k) (hss : s * k ^ α / k = m)
    (u : ℝ) :
    solowConvElasticity (fun x => x ^ α) (Real.exp u) * (s * Real.exp u ^ α / Real.exp u - m) =
      solowConvExactPhi α m (Real.log (Real.exp u ^ α) - Real.log (k ^ α)) := by
  have hel : solowConvElasticity (fun x => x ^ α) (Real.exp u) = α := by
    unfold solowConvElasticity
    rw [Real.deriv_rpow_const, Real.rpow_sub_one (Real.exp_pos u).ne']
    have := Real.rpow_pos_of_pos (Real.exp_pos u) α
    field_simp
  rw [hel]
  obtain ⟨L, rfl⟩ : ∃ L, k = Real.exp L := ⟨Real.log k, (Real.exp_log hk).symm⟩
  unfold solowConvExactPhi
  rw [← Real.exp_mul, ← Real.exp_mul, Real.log_exp, Real.log_exp, ← hss, ← Real.exp_mul,
    mul_div_assoc, mul_div_assoc, ← Real.exp_sub, ← Real.exp_sub]
  have : -((1 - α) / α * (u * α - L * α)) = u * α - u - (L * α - L) := by
    field_simp
    ring
  rw [this, Real.exp_sub (u * α - u) (L * α - L)]
  have := Real.exp_pos (L * α - L)
  field_simp

/-- Consistency check of (3.8) on Example 3.1: `equation_3_8_coefficient` applied to the exact
Cobb–Douglas `Φ` returns the coefficient `(1 − α) m`, with `ε_f(k*) = α`. -/
theorem example_3_1_coefficient {α s m k : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hss : s * k ^ α / k = m) :
    -((1 - α) * m) = -((1 - solowConvElasticity (fun x => x ^ α) k) * m) := by
  have hdiff : DifferentiableAt ℝ (fun x : ℝ => x ^ α) k :=
    (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).differentiableAt
  have hcont : ContinuousAt (deriv fun x : ℝ => x ^ α) k := by
    have : (deriv fun x : ℝ => x ^ α) = fun x => α * x ^ (α - 1) :=
      funext fun x => Real.deriv_rpow_const x α
    rw [this]
    exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hk.ne'))
  have hdf : 0 < deriv (fun x : ℝ => x ^ α) k := by
    rw [Real.deriv_rpow_const]
    have := Real.rpow_pos_of_pos hk (α - 1)
    positivity
  exact equation_3_8_coefficient hk hdiff hcont (Real.rpow_pos_of_pos hk α) hss hdf
    (exercise_3_3_deriv hα).1 (Filter.Eventually.of_forall fun u => example_3_1_exact hα hk hss u)

/-! ### Exercise 3.4 -/

/-- Acemoglu, Exercise 3.4, MS p. 127: if both countries follow (3.8) with the same coefficient
`β` and the same `y*(t)`, the log gap `log y₁ − log y₂` decays as `e^{−βt}` (Appendix B's
uniqueness for scalar linear ODEs). -/
theorem exercise_3_4_gap {β g : ℝ} {ly1 ly2 lys : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt ly1 (g - β * (ly1 t - lys t)) t)
    (h2 : ∀ t, HasDerivAt ly2 (g - β * (ly2 t - lys t)) t) (t : ℝ) :
    ly1 t - ly2 t = (ly1 0 - ly2 0) * Real.exp (-β * t) := by
  have := Acemoglu.DifferentialEquations.equation_B_8_unique (a := fun _ => -β) continuous_const
    (fun t => ly1 t - ly2 t) (fun t => ((h1 t).sub (h2 t)).congr_deriv (by ring)) t
  simpa [mul_comm] using this

/-- Acemoglu, Exercise 3.4, MS p. 127: with Example 3.1's parameters (`β = (1−α)(δ+g+n) = 4/75`)
and `y₁(0) = 2 y₂(0)`, the income gap falls to 10% (`y₁/y₂ = 1.1`) exactly at
`T = log(log 2 / log 1.1)/β`, and `37.1 < T < 37.3` years. -/
theorem exercise_3_4 {g : ℝ} {ly1 ly2 lys : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt ly1 (g - (1 - 1 / 3) * (0.05 + 0.02 + 0.01) * (ly1 t - lys t)) t)
    (h2 : ∀ t, HasDerivAt ly2 (g - (1 - 1 / 3) * (0.05 + 0.02 + 0.01) * (ly2 t - lys t)) t)
    (h0 : ly1 0 - ly2 0 = Real.log 2) :
    (∀ t, ly1 t - ly2 t = Real.log (11 / 10) ↔
      t = Real.log (Real.log 2 / Real.log (11 / 10)) / (4 / 75)) ∧
      37.1 < Real.log (Real.log 2 / Real.log (11 / 10)) / (4 / 75) ∧
      Real.log (Real.log 2 / Real.log (11 / 10)) / (4 / 75) < 37.3 := by
  obtain ⟨h2l, h2u, -, -, h11l, h11u⟩ := solowConv_log_bounds
  have hβ : (1 - 1 / 3 : ℝ) * (0.05 + 0.02 + 0.01) = 4 / 75 := by norm_num
  rw [hβ] at h1 h2
  have hgap := exercise_3_4_gap h1 h2
  have hl2 : 0 < Real.log 2 := by linarith
  have hl11 : 0 < Real.log (11 / 10) := by linarith
  have hR : 0 < Real.log 2 / Real.log (11 / 10) := div_pos hl2 hl11
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [hgap, h0]
    constructor
    · intro h
      have he : Real.exp (-(4 / 75) * t) = Real.log (11 / 10) / Real.log 2 := by
        rw [eq_div_iff hl2.ne', mul_comm]; exact h
      have := congrArg Real.log he
      rw [Real.log_exp, Real.log_div hl11.ne' hl2.ne'] at this
      rw [Real.log_div hl2.ne' hl11.ne']
      linarith
    · intro h
      rw [h, show -(4 / 75 : ℝ) * (Real.log (Real.log 2 / Real.log (11 / 10)) / (4 / 75)) =
        -Real.log (Real.log 2 / Real.log (11 / 10)) by ring, Real.exp_neg, Real.exp_log hR]
      field_simp
  · have hR1 : (7.2722 : ℝ) < Real.log 2 / Real.log (11 / 10) := by
      rw [lt_div_iff₀ hl11]; nlinarith
    rw [lt_div_iff₀ (by norm_num), Real.lt_log_iff_exp_lt hR]
    have hsplit : Real.exp (37.1 * (4 / 75)) =
        Real.exp (37.1 * (4 / 75) / 2) * Real.exp (37.1 * (4 / 75) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have := solowConv_exp_le (x := 37.1 * (4 / 75) / 2) (by norm_num) (by norm_num)
    have hpos := Real.exp_pos (37.1 * (4 / 75) / 2)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this hsplit ⊢
    rw [hsplit]
    nlinarith
  · have hR2 : Real.log 2 / Real.log (11 / 10) < 7.2729 := by
      rw [div_lt_iff₀ hl11]; nlinarith
    rw [div_lt_iff₀ (by norm_num), Real.log_lt_iff_lt_exp hR]
    have hsplit : Real.exp (37.3 * (4 / 75)) =
        Real.exp (37.3 * (4 / 75) / 2) * Real.exp (37.3 * (4 / 75) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have := Real.sum_le_exp_of_nonneg (x := 37.3 * (4 / 75) / 2) (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at this hsplit ⊢
    rw [hsplit]
    nlinarith

/-! ### Exercise 3.5 -/

/-- Acemoglu, Exercise 3.5, MS p. 127: for country `i` with its own `s_i, δ_i, n_i` (and steady
state `k*_i`), the per-country convergence equation (3.8),
`ẏ_i/y_i ≃ g − β_i (log y_i − log y*_i(t))` with `β_i = (1 − ε_f(k*_i))(δ_i + g + n_i)`,
is the conditional convergence form (3.10) `b_{0i} + b_{1i} log y_i` with
`b_{0i} = g + β_i log y*_i(t)` and `b_{1i} = −β_i`; and the per-country first-order expansion
(`equation_3_8`) holds for each `i`. -/
theorem exercise_3_5 {ι : Type*} (f : ℝ → ℝ) (g : ℝ) (s δ n ks : ι → ℝ)
    (hk : ∀ i, 0 < ks i) (hf : ∀ i, DifferentiableAt ℝ f (ks i))
    (hfc : ∀ i, ContinuousAt (deriv f) (ks i)) (hfk : ∀ i, 0 < f (ks i))
    (hss : ∀ i, s i * f (ks i) / ks i = δ i + g + n i) :
    (∀ i (logy logys : ℝ),
      g - (1 - solowConvElasticity f (ks i)) * (δ i + g + n i) * (logy - logys) =
        (g + (1 - solowConvElasticity f (ks i)) * (δ i + g + n i) * logys) +
          (-((1 - solowConvElasticity f (ks i)) * (δ i + g + n i))) * logy) ∧
      ∀ i, HasDerivAt (fun u => solowConvElasticity f (Real.exp u) *
          (s i * f (Real.exp u) / Real.exp u - (δ i + g + n i)) +
          (1 - solowConvElasticity f (ks i)) * (δ i + g + n i) *
            (Real.log (f (Real.exp u)) - Real.log (f (ks i))))
        0 (Real.log (ks i)) :=
  ⟨fun _ _ _ => by ring, fun i => equation_3_8 (hk i) (hf i) (hfc i) (hfk i) (hss i)⟩

/-- Acemoglu, Exercise 3.5 with Cobb–Douglas `f(k) = k^α` and common `α, δ, n, g`, countries
differing in saving rates and technology levels: the slope is the common `−(1 − α)(δ + g + n)`
and the intercept `b_{0i}(t) = g + (1−α)(δ+g+n) log y*_i(t)` with
`log y*_i(t) = log A_i(t) + α/(1−α) · log(s_i/(δ+g+n))`, strictly increasing in `s_i`. -/
theorem exercise_3_5_cobbDouglas {α δ g n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hm : 0 < δ + g + n)
    {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    Real.log (A * ((s / (δ + g + n)) ^ (1 - α)⁻¹) ^ α) =
        Real.log A + α / (1 - α) * Real.log (s / (δ + g + n)) ∧
      StrictMonoOn (fun s' => g + (1 - α) * (δ + g + n) *
        (Real.log A + α / (1 - α) * Real.log (s' / (δ + g + n)))) (Ioi 0) := by
  have h1α : 0 < 1 - α := by linarith
  refine ⟨?_, fun x hx y hy hxy => ?_⟩
  · rw [Real.log_mul hA.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity)]
    field_simp
  · have hx' : (0 : ℝ) < x := hx
    have hlog : Real.log (x / (δ + g + n)) < Real.log (y / (δ + g + n)) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hxy hm)
    have hc : 0 < (1 - α) * (δ + g + n) * (α / (1 - α)) := by positivity
    simp only
    nlinarith

end Convergence

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Growth accounting (Acemoglu §3.1, Exercises 3.1, 3.2, 3.8)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 3, MS pp. 87–90 and
Exercises 3.1, 3.2, 3.8, MS pp. 126–127. Partial derivatives of a production function are the
values of its Fréchet derivative `D` on the coordinate vectors (`F_K = D(1,0,0)` etc.).

* (3.1): `equation_3_1` (chain rule: `Ẏ/Y = (F_A A/Y)(Ȧ/A) + (F_K K/Y)(K̇/K) + (F_L L/Y)(L̇/L)`).
* (3.2): `equation_3_2` (with `R = F_K`, `w = F_L`: `x = g − α_K g_K − α_L g_L`).
* Labour-augmenting case, MS p. 88: `equation_3_2_harrod` (`Y = F̃(K, A L)`: `x = α_L Ȧ/A` and
  `Ȧ/A = (g − α_K g_K − α_L g_L)/α_L`).
* Exercise 3.1 (discrete-time TFP with beginning- or end-of-period shares, Hicks-neutral
  `F = A L f(K/L)`): `exercise_3_1_bias_begin`, `exercise_3_1_bias_end` (the error `x̂ − x`
  depends only on the capital–labour ratios), `exercise_3_1_same_proportions` (no error if
  `K/L` is unchanged), `exercise_3_1_cobbDouglas` (no error for Cobb–Douglas),
  `exercise_3_1_ratio` (if the error is nonzero, `x̂/x` takes every value `≠ 1`), and the concrete
  technology `f(k) = k^{1/2} + k^{1/4}` (`exercise_3_1_technology`, an `IntensiveTechnology`,
  intensive form of `A(K^{1/2}L^{1/2} + K^{1/4}L^{3/4})`) with both errors nonzero:
  `exercise_3_1`; every ratio `x̂/x ≠ 1` is attained with either date's shares:
  `exercise_3_1_arbitrary`.
* Exercise 3.2: `exercise_3_2` (workers paid `βY`: the measured residual errs by
  `(α_L − β)(g_L − g_K)`), `exercise_3_2_cobbDouglas` (a Cobb–Douglas instance with nonzero bias).
* Exercise 3.8: `exercise_3_8` (`Y = F(K, H, A L)`:
  `x = α_L Ȧ/A = g − α_K g_K − α_H g_H − α_L g_L`).
-/

open Set Filter Topology

namespace Acemoglu.SolowData

section GrowthAccounting

theorem growthAcct_clm_apply3 (D : ℝ × ℝ × ℝ →L[ℝ] ℝ) (a b c : ℝ) :
    D (a, b, c) = a * D (1, 0, 0) + b * D (0, 1, 0) + c * D (0, 0, 1) := by
  have : ((a, b, c) : ℝ × ℝ × ℝ) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
    ext <;> simp
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

theorem growthAcct_clm_apply2 (D : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = a * D (1, 0) + b * D (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Acemoglu (3.1), MS p. 88: differentiating `Y = F(K, L, A)` in time,
`Ẏ/Y = (F_A A/Y)(Ȧ/A) + (F_K K/Y)(K̇/K) + (F_L L/Y)(L̇/L)`. -/
theorem equation_3_1 {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {K L A : ℝ → ℝ}
    {Kd Ld Ad t : ℝ} (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) D (K t, L t, A t))
    (hK : HasDerivAt K Kd t) (hL : HasDerivAt L Ld t) (hA : HasDerivAt A Ad t)
    (hK0 : K t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0) :
    ∃ Yd, HasDerivAt (fun u => F (K u) (L u) (A u)) Yd t ∧
      Yd / F (K t) (L t) (A t) =
        D (0, 0, 1) * A t / F (K t) (L t) (A t) * (Ad / A t) +
        D (1, 0, 0) * K t / F (K t) (L t) (A t) * (Kd / K t) +
        D (0, 1, 0) * L t / F (K t) (L t) (A t) * (Ld / L t) := by
  have hp : HasDerivAt (fun u => (K u, L u, A u)) (Kd, Ld, Ad) t := hK.prodMk (hL.prodMk hA)
  have hc := hF.comp_hasDerivAt t hp
  refine ⟨_, hc, ?_⟩
  rw [growthAcct_clm_apply3 D Kd Ld]
  field_simp
  ring

/-- Acemoglu (3.2), MS p. 88: with competitive factor prices `R = F_K`, `w = F_L`, shares
`α_K = R K/Y`, `α_L = w L/Y` and growth rates `g = Ẏ/Y`, `g_K`, `g_L`, the technology
contribution `x = (F_A A/Y)(Ȧ/A)` is `x = g − α_K g_K − α_L g_L`. -/
theorem equation_3_2 {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {K L A : ℝ → ℝ}
    {Kd Ld Ad t R w : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) D (K t, L t, A t))
    (hK : HasDerivAt K Kd t) (hL : HasDerivAt L Ld t) (hA : HasDerivAt A Ad t)
    (hK0 : K t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0) (hR : R = D (1, 0, 0)) (hw : w = D (0, 1, 0)) :
    ∃ Yd, HasDerivAt (fun u => F (K u) (L u) (A u)) Yd t ∧
      D (0, 0, 1) * A t / F (K t) (L t) (A t) * (Ad / A t) =
        Yd / F (K t) (L t) (A t) - R * K t / F (K t) (L t) (A t) * (Kd / K t) -
          w * L t / F (K t) (L t) (A t) * (Ld / L t) := by
  obtain ⟨Yd, hYd, heq⟩ := equation_3_1 hF hK hL hA hK0 hL0 hA0
  refine ⟨Yd, hYd, ?_⟩
  rw [heq, hR, hw]
  ring

/-- Acemoglu, MS p. 88, labour-augmenting case: if `Y = F̃(K, A L)` (derivative `D` of `F̃` at
`(K, A L)`), `R = F̃_1` and `w = ∂Y/∂L = A F̃_2`, then the technology contribution
`x = (∂Y/∂A · A/Y)(Ȧ/A) = (L F̃_2 A/Y)(Ȧ/A)` equals `α_L Ȧ/A`, and
`Ȧ/A = (g − α_K g_K − α_L g_L)/α_L`. -/
theorem equation_3_2_harrod {Ft : ℝ → ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {K L A : ℝ → ℝ}
    {Kd Ld Ad t R w : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ => Ft p.1 p.2) D (K t, A t * L t))
    (hK : HasDerivAt K Kd t) (hL : HasDerivAt L Ld t) (hA : HasDerivAt A Ad t)
    (hK0 : K t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0) (hY0 : Ft (K t) (A t * L t) ≠ 0)
    (hD : D (0, 1) ≠ 0) (hR : R = D (1, 0)) (hw : w = A t * D (0, 1)) :
    ∃ Yd, HasDerivAt (fun u => Ft (K u) (A u * L u)) Yd t ∧
      L t * D (0, 1) * A t / Ft (K t) (A t * L t) * (Ad / A t) =
        w * L t / Ft (K t) (A t * L t) * (Ad / A t) ∧
      Ad / A t = (Yd / Ft (K t) (A t * L t) - R * K t / Ft (K t) (A t * L t) * (Kd / K t) -
          w * L t / Ft (K t) (A t * L t) * (Ld / L t)) / (w * L t / Ft (K t) (A t * L t)) := by
  have hp : HasDerivAt (fun u => (K u, A u * L u)) (Kd, Ad * L t + A t * Ld) t :=
    hK.prodMk (hA.mul hL)
  have hc := hF.comp_hasDerivAt t hp
  refine ⟨_, hc, by rw [hw]; ring, ?_⟩
  rw [growthAcct_clm_apply2 D Kd, hR, hw]
  field_simp
  ring

/-! ### Exercise 3.1 -/

/-- The growth-accounting residual between two dates with factor shares `(α_K, 1 − α_K)`:
`x̂ = log(Y₁/Y₀) − α_K log(K₁/K₀) − (1 − α_K) log(L₁/L₀)`. -/
noncomputable def growthAcctResidual (Y0 Y1 K0 K1 L0 L1 αK : ℝ) : ℝ :=
  Real.log (Y1 / Y0) - αK * Real.log (K1 / K0) - (1 - αK) * Real.log (L1 / L0)

/-- The residual error with Hicks-neutral `F = A L f(K/L)` and the capital share `ε_f(k_i)` of
date `i` (competitive shares under constant returns, `equation_2_14`): `x̂ − log(A₁/A₀)` equals
`log(f(k₁)/f(k₀)) − ε_f(k_i) log(k₁/k₀)`. -/
theorem growthAcct_residual_error {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 e : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hf1 : 0 < f (K1 / L1)) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1 e -
        Real.log (A1 / A0) =
      Real.log (f (K1 / L1) / f (K0 / L0)) - e * Real.log ((K1 / L1) / (K0 / L0)) := by
  unfold growthAcctResidual
  simp (disch := positivity) only [Real.log_div, Real.log_mul]
  ring

/-- Acemoglu, Exercise 3.1, MS p. 126, beginning-date shares: the error of `x̂` is
`log(f(k₁)/f(k₀)) − ε_f(k₀) log(k₁/k₀)`. -/
theorem exercise_3_1_bias_begin {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hf1 : 0 < f (K1 / L1)) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1
        (solowConvElasticity f (K0 / L0)) - Real.log (A1 / A0) =
      Real.log (f (K1 / L1) / f (K0 / L0)) -
        solowConvElasticity f (K0 / L0) * Real.log ((K1 / L1) / (K0 / L0)) :=
  growthAcct_residual_error hK0 hK1 hL0 hL1 hA0 hA1 hf0 hf1

/-- Acemoglu, Exercise 3.1, end-date shares: the error is
`log(f(k₁)/f(k₀)) − ε_f(k₁) log(k₁/k₀)`. -/
theorem exercise_3_1_bias_end {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hf1 : 0 < f (K1 / L1)) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1
        (solowConvElasticity f (K1 / L1)) - Real.log (A1 / A0) =
      Real.log (f (K1 / L1) / f (K0 / L0)) -
        solowConvElasticity f (K1 / L1) * Real.log ((K1 / L1) / (K0 / L0)) :=
  growthAcct_residual_error hK0 hK1 hL0 hL1 hA0 hA1 hf0 hf1

/-- Acemoglu, Exercise 3.1 ("importance of differences in factor proportions"): if the
capital–labour ratio is the same at both dates, `x̂` is exact with either date's shares. -/
theorem exercise_3_1_same_proportions {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 e : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hk : K1 / L1 = K0 / L0) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1 e =
      Real.log (A1 / A0) := by
  have h := growthAcct_residual_error (e := e) hK0 hK1 hL0 hL1 hA0 hA1 hf0 (by rw [hk]; exact hf0)
  rw [hk, div_self hf0.ne', div_self (by positivity), Real.log_one] at h
  rw [hk]
  linarith

/-- Acemoglu, Exercise 3.1: with Cobb–Douglas `f(k) = k^α` the share is constant and `x̂` is exact
whatever the factor proportions, so the result needs a non-Cobb–Douglas technology. -/
theorem exercise_3_1_cobbDouglas {α K0 K1 L0 L1 A0 A1 : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1) :
    growthAcctResidual (A0 * L0 * (K0 / L0) ^ α) (A1 * L1 * (K1 / L1) ^ α) K0 K1 L0 L1 α =
      Real.log (A1 / A0) := by
  have h := growthAcct_residual_error (f := fun x => x ^ α) (e := α) hK0 hK1 hL0 hL1 hA0 hA1
    (by positivity) (by positivity)
  rw [← Real.div_rpow (by positivity) (by positivity), Real.log_rpow (by positivity),
    sub_self] at h
  linarith

/-- Acemoglu, Exercise 3.1: if the error `B` of the residual at given factor ratios is nonzero,
then by choosing the change in technology, `x̂/x` can be made equal to any `r ≠ 1` (arbitrarily
large, arbitrarily small, or negative). Here `x = log(A₁/A₀)` and `x̂ = x + B`. -/
theorem exercise_3_1_ratio {B : ℝ} (hB : B ≠ 0) {r : ℝ} (hr : r ≠ 1) :
    ∃ A1 : ℝ, 0 < A1 ∧ Real.log A1 ≠ 0 ∧ (Real.log A1 + B) / Real.log A1 = r := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  refine ⟨Real.exp (B / (r - 1)), Real.exp_pos _, ?_, ?_⟩ <;> rw [Real.log_exp]
  · exact div_ne_zero hB hr'
  · field_simp
    ring

theorem growthAcct_ex31_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ))
      (1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ)) k := by
  have h1 := Real.hasDerivAt_rpow_const (x := k) (p := 1 / 2) (Or.inl hk.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := k) (p := 1 / 4) (Or.inl hk.ne')
  convert h1.add h2 using 2 <;> norm_num

/-- The technology `f(k) = k^{1/2} + k^{1/4}` (intensive form of
`F = A(K^{1/2} L^{1/2} + K^{1/4} L^{3/4})`) is an intensive neoclassical technology. -/
theorem exercise_3_1_technology :
    Acemoglu.Solow.IntensiveTechnology (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) := by
  have hd : ∀ k : ℝ, 0 < k → HasDerivAt (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ))
      (1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ)) k :=
    fun k hk => growthAcct_ex31_hasDerivAt hk
  have hderiv : ∀ k : ℝ, 0 < k → deriv (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) k =
      1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ) := fun k hk => (hd k hk).deriv
  refine ⟨((Real.continuous_rpow_const (by norm_num)).add
      (Real.continuous_rpow_const (by norm_num))).continuousOn, by norm_num,
    fun k hk => (hd k hk).differentiableAt,
    (Real.strictConcaveOn_rpow (p := 1 / 2) (by norm_num) (by norm_num)).add
      (Real.strictConcaveOn_rpow (p := 1 / 4) (by norm_num) (by norm_num)),
    fun k hk => by rw [hderiv k hk]; positivity, ?_, ?_⟩
  · have h1 := (tendsto_rpow_neg_nhdsGT_zero (y := -(1 / 2)) (by norm_num)).const_mul_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [hderiv k hk]
    have : 0 < k ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hk _
    linarith
  · have h := ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul (1 / 2)).add
      ((tendsto_rpow_neg_atTop (y := 3 / 4) (by norm_num)).const_mul (1 / 4))
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [hderiv k hk]

theorem growthAcct_ex31_values :
    (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1 = 2 ∧
      (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 = 6 ∧
      solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1 = 3 / 8 ∧
      solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 = 5 / 12 := by
  have h16 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
  have p1 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have p2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have p3 : (16 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), p1]; norm_num
  have p4 : (16 : ℝ) ^ (-(3 / 4) : ℝ) = 1 / 8 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have hd : ∀ k : ℝ, 0 < k → deriv (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) k =
      1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ) :=
    fun k hk => (growthAcct_ex31_hasDerivAt hk).deriv
  refine ⟨by norm_num, by simp only; rw [p1, p2]; norm_num, ?_, ?_⟩
  · unfold solowConvElasticity
    rw [hd 1 one_pos]
    norm_num
  · unfold solowConvElasticity
    rw [hd 16 (by norm_num), p3, p4]
    beta_reduce
    rw [p1, p2]
    norm_num

/-- Acemoglu, Exercise 3.1, MS p. 126: there is a technology satisfying Assumptions 1–2
(`exercise_3_1_technology`) for which, between `k₀ = 1` and `k₁ = 16`, the residual error is
nonzero with beginning-date shares (`log 3 − (3/8) log 16`) and with end-date shares
(`log 3 − (5/12) log 16`); hence by `exercise_3_1_ratio` `x̂/x` can be made arbitrarily large or
small in both cases. -/
theorem exercise_3_1 :
    Real.log ((fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 /
        (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1) -
        solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1 *
          Real.log (16 / 1) ≠ 0 ∧
      Real.log ((fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 /
        (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1) -
        solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 *
          Real.log (16 / 1) ≠ 0 := by
  obtain ⟨v1, v16, e1, e16⟩ := growthAcct_ex31_values
  rw [v1, v16, e1, e16, show (6 : ℝ) / 2 = 3 by norm_num, show (16 : ℝ) / 1 = 2 ^ 4 by norm_num,
    Real.log_pow]
  have key : ∀ a b : ℕ, (a : ℝ) * Real.log 3 = b * Real.log 2 → (3 : ℝ) ^ a = 2 ^ b := by
    intro a b h
    have hl : Real.log ((3 : ℝ) ^ a) = Real.log ((2 : ℝ) ^ b) := by
      rw [Real.log_pow, Real.log_pow]; exact h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hl
  constructor
  · intro h
    have := key 2 3 (by push_cast; linarith)
    norm_num at this
  · intro h
    have := key 3 5 (by push_cast; linarith)
    norm_num at this

/-- Acemoglu, Exercise 3.1, MS p. 126, conclusion: for `F = A(K^{1/2}L^{1/2} + K^{1/4}L^{3/4})`,
`K₀ = L₀ = L₁ = A₀ = 1`, `K₁ = 16`, every ratio `r ≠ 1` is attained as `x̂/x` for a suitable
`A₁`, both with beginning-date and with end-date factor shares. -/
theorem exercise_3_1_arbitrary {r : ℝ} (hr : r ≠ 1) :
    (∃ A1 : ℝ, 0 < A1 ∧ Real.log (A1 / 1) ≠ 0 ∧
      growthAcctResidual (1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1))
        (A1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1)) 1 16 1 1
        (solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1)) /
          Real.log (A1 / 1) = r) ∧
    (∃ A1 : ℝ, 0 < A1 ∧ Real.log (A1 / 1) ≠ 0 ∧
      growthAcctResidual (1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1))
        (A1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1)) 1 16 1 1
        (solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1)) /
          Real.log (A1 / 1) = r) := by
  obtain ⟨hB1, hB2⟩ := exercise_3_1
  have hf1 : 0 < (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1) := by
    simp only; positivity
  have hf16 : 0 < (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1) := by
    simp only; positivity
  constructor
  · obtain ⟨A1, hA1, hx, hr'⟩ := exercise_3_1_ratio hB1 hr
    refine ⟨A1, hA1, by rwa [div_one], ?_⟩
    have hb := exercise_3_1_bias_begin 
      (f := fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (K0 := 1) (K1 := 16)
      (L0 := 1) (L1 := 1) (A0 := 1) one_pos (by norm_num) one_pos one_pos one_pos hA1 hf1 hf16
    simp only [div_one] at hb hr' ⊢
    rw [← hr']
    congr 1
    linarith
  · obtain ⟨A1, hA1, hx, hr'⟩ := exercise_3_1_ratio hB2 hr
    refine ⟨A1, hA1, by rwa [div_one], ?_⟩
    have hb := exercise_3_1_bias_end 
      (f := fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (K0 := 1) (K1 := 16)
      (L0 := 1) (L1 := 1) (A0 := 1) one_pos (by norm_num) one_pos one_pos one_pos hA1 hf1 hf16
    simp only [div_one] at hb hr' ⊢
    rw [← hr']
    congr 1
    linarith

/-! ### Exercise 3.2 -/

/-- Acemoglu, Exercise 3.2, MS p. 127: if workers are paid a share `β` of output (Exercise 2.13(2))
the measured factor shares are `(1 − β, β)`; with true competitive-equivalent shares
`α_K + α_L = 1` (Euler) and (3.1) `g = x + α_K g_K + α_L g_L`, the measured residual
`x̂ = g − (1 − β) g_K − β g_L` errs by `(α_L − β)(g_L − g_K)`. -/
theorem exercise_3_2 {g gK gL x αK αL β : ℝ} (h31 : g = x + αK * gK + αL * gL)
    (heuler : αK + αL = 1) :
    (g - (1 - β) * gK - β * gL) - x = (αL - β) * (gL - gK) := by
  rw [h31]
  linear_combination (gK) * heuler

/-- A Cobb–Douglas instance of Exercise 3.2: with `F = K^{1/3} L^{2/3}` the true shares are
`1/3, 2/3` (Ch 2's `example_2_2_shares`); with `β = 1/2`, `g_K = 0.03`, `g_L = 0.01` the measured
residual is biased by `−1/300 ≠ 0`. -/
theorem exercise_3_2_cobbDouglas {K L g x : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h31 : g = x + deriv (fun K' => K' ^ (1 / 3 : ℝ) * L ^ (1 - 1 / 3 : ℝ)) K * K /
        (K ^ (1 / 3 : ℝ) * L ^ (1 - 1 / 3 : ℝ)) * 0.03 +
      deriv (fun L' => K ^ (1 / 3 : ℝ) * L' ^ (1 - 1 / 3 : ℝ)) L * L /
        (K ^ (1 / 3 : ℝ) * L ^ (1 - 1 / 3 : ℝ)) * 0.01) :
    (g - (1 - 1 / 2) * 0.03 - 1 / 2 * 0.01) - x = -1 / 300 := by
  obtain ⟨h1, h2⟩ := Acemoglu.Solow.example_2_2_shares (α := 1 / 3) (by norm_num) (by norm_num)
    hK hL
  rw [h1, h2] at h31
  rw [exercise_3_2 (αK := 1 / 3) (αL := 1 - 1 / 3) h31 (by norm_num)]
  norm_num

/-! ### Exercise 3.8 -/

/-- Acemoglu, Exercise 3.8, MS p. 127: growth accounting for the augmented model
`Y = F(K, H, A L)` (3.13). With `R = F_1`, `w_H = F_2`, `w = ∂Y/∂L = A F_3`, shares
`α_K = RK/Y`, `α_H = w_H H/Y`, `α_L = wL/Y`, the technology contribution is `x = α_L Ȧ/A` and
`x = g − α_K g_K − α_H g_H − α_L g_L`. -/
theorem exercise_3_8 {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {K H L A : ℝ → ℝ}
    {Kd Hd Ld Ad t R wH w : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) D (K t, H t, A t * L t))
    (hK : HasDerivAt K Kd t) (hH : HasDerivAt H Hd t) (hL : HasDerivAt L Ld t)
    (hA : HasDerivAt A Ad t) (hK0 : K t ≠ 0) (hH0 : H t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0)
    (hR : R = D (1, 0, 0)) (hwH : wH = D (0, 1, 0)) (hw : w = A t * D (0, 0, 1)) :
    ∃ Yd, HasDerivAt (fun u => F (K u) (H u) (A u * L u)) Yd t ∧
      L t * D (0, 0, 1) * A t / F (K t) (H t) (A t * L t) * (Ad / A t) =
        Yd / F (K t) (H t) (A t * L t) - R * K t / F (K t) (H t) (A t * L t) * (Kd / K t) -
          wH * H t / F (K t) (H t) (A t * L t) * (Hd / H t) -
          w * L t / F (K t) (H t) (A t * L t) * (Ld / L t) := by
  have hp : HasDerivAt (fun u => (K u, H u, A u * L u)) (Kd, Hd, Ad * L t + A t * Ld) t :=
    hK.prodMk (hH.prodMk (hA.mul hL))
  have hc := hF.comp_hasDerivAt t hp
  refine ⟨_, hc, ?_⟩
  rw [growthAcct_clm_apply3 D Kd Hd, hR, hwH, hw]
  field_simp
  ring

end GrowthAccounting

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Growth regressions: population OLS biases (Acemoglu §3.2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 3, MS pp. 93–96.
Countries are draws `ω` from a probability space `(Ω, μ)`; the regressor is initial log income
`x = log y_{i,t−1}`. The population OLS slope of `G` on `x` is `Cov(G, x)/Var(x)`
(`growthRegSlope`, with `Var(x) = Cov(x, x)`). Everything is exact covariance algebra
(Mathlib's `covariance`), with no sampling or asymptotics.

* (3.9) estimated when (3.10) is true: `equation_3_10_omitted_bias` (slope
  `= b₁ + Cov(b_{0i}, x)/Var(x)`, so it is below `b₁` iff `Cov(b_{0i}, x) < 0`);
  `equation_3_10_omitted_bias_instance` (a Gaussian example with `Cov(b_{0i}, x) < 0`).
* Point (2), MS p. 95, measurement error `ỹ = y e^u` in both measured growth and initial income:
  `growth_regression_measurement_error` (slope `= (b₁ Var x − Var u)/(Var x + Var u)`; the bias is
  `−(1 + b₁) Var u/(Var x + Var u)`, negative iff `b₁ > −1`; with `b₁ = 0`, a negative slope with
  no convergence); `growth_regression_measurement_error_instance` (Gaussian instance, slope
  `(b₁ − 1)/2`); `growth_regression_measurement_bias_printed_false` (the bias is positive when
  `b₁ < −1`, so "negative bias" needs `b₁ > −1`).
* Classical errors in the regressor only: `growth_regression_attenuation` (slope
  `= b₁ Var x/(Var x + Var u)`: same sign, strictly smaller in absolute value).
* Point (1), MS p. 95 (endogenous controls): `growth_regression_endogenous_control` (with a
  control `X` correlated with the error, the population coefficient on `x` in the regression on
  `(X, x)` is `b₁ − Cov(X, x) Cov(ε, X)/det`, so it equals `b₁` iff `Cov(X, x) = 0` or
  `Cov(ε, X) = 0`).
-/

open MeasureTheory ProbabilityTheory

namespace Acemoglu.SolowData

section GrowthRegressions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Population OLS slope of `G` on `x` (with a constant): `Cov(G, x)/Var(x)`. -/
noncomputable def growthRegSlope (G x : Ω → ℝ) (μ : Measure Ω) : ℝ := cov[G, x; μ] / cov[x, x; μ]

theorem growthReg_cov_add_left [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[fun ω => X ω + Y ω, Z; μ] = cov[X, Z; μ] + cov[Y, Z; μ] :=
  covariance_add_left hX hY hZ

theorem growthReg_cov_add_right [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[Z, fun ω => X ω + Y ω; μ] = cov[Z, X; μ] + cov[Z, Y; μ] := by
  rw [covariance_comm, growthReg_cov_add_left hX hY hZ, covariance_comm, covariance_comm Y]

theorem growthReg_cov_sub_left [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[fun ω => X ω - Y ω, Z; μ] = cov[X, Z; μ] - cov[Y, Z; μ] :=
  covariance_sub_left hX hY hZ

/-- Covariance of `b₀ + b₁ x + ε` with `z`. -/
theorem growthReg_cov_linear [IsFiniteMeasure μ] {b0 x e z : Ω → ℝ} (b1 : ℝ) (hb0 : MemLp b0 2 μ)
    (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hz : MemLp z 2 μ) :
    cov[fun ω => b0 ω + b1 * x ω + e ω, z; μ] =
      cov[b0, z; μ] + b1 * cov[x, z; μ] + cov[e, z; μ] := by
  rw [growthReg_cov_add_left (X := fun ω => b0 ω + b1 * x ω) (hb0.add (hx.const_mul b1)) he hz,
    growthReg_cov_add_left hb0 (hx.const_mul b1) hz, covariance_const_mul_left]

/-- Acemoglu, MS p. 94: if the true model is (3.10), `g = b_{0i} + b₁ log y_{i,t−1} + ε` with
`Cov(ε, x) = 0`, the population slope of (3.9) is `b₁ + Cov(b_{0i}, x)/Var(x)`: it is below `b₁`
(negative bias) iff `Cov(b_{0i}, log y_{i,t−1}) < 0`. -/
theorem equation_3_10_omitted_bias [IsFiniteMeasure μ] {b0 x e : Ω → ℝ} {b1 : ℝ}
    (hb0 : MemLp b0 2 μ) (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hex : cov[e, x; μ] = 0)
    (hvar : 0 < cov[x, x; μ]) :
    growthRegSlope (fun ω => b0 ω + b1 * x ω + e ω) x μ = b1 + cov[b0, x; μ] / cov[x, x; μ] ∧
      (growthRegSlope (fun ω => b0 ω + b1 * x ω + e ω) x μ < b1 ↔ cov[b0, x; μ] < 0) := by
  have hs : growthRegSlope (fun ω => b0 ω + b1 * x ω + e ω) x μ =
      b1 + cov[b0, x; μ] / cov[x, x; μ] := by
    unfold growthRegSlope
    rw [growthReg_cov_linear b1 hb0 hx he hx, hex]
    field_simp
    ring
  refine ⟨hs, ?_⟩
  rw [hs, add_lt_iff_neg_left, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h, hvar⟩

theorem growthReg_gaussian_var : cov[id, id; gaussianReal 0 1] = 1 := by
  rw [covariance_self aemeasurable_id, variance_id_gaussianReal]
  rfl

/-- Non-vacuity of `equation_3_10_omitted_bias`: countries with `log y ∼ N(0, 1)` and intercept
`b_{0i} = −log y_i`, so `Cov(b_{0i}, x) = −1 < 0`: the population slope of (3.9) is
`b₁ − 1 < b₁`. -/
theorem equation_3_10_omitted_bias_instance (b1 : ℝ) :
    growthRegSlope (fun ω : ℝ => -ω + b1 * id ω + 0) id (gaussianReal 0 1) = b1 - 1 := by
  have hx : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have h := (equation_3_10_omitted_bias (μ := gaussianReal 0 1) (b0 := fun ω : ℝ => -ω)
    (e := fun _ => 0) (b1 := b1) hx.neg hx (memLp_const 0) (covariance_const_left 0)
    (by rw [growthReg_gaussian_var]; norm_num)).1
  have hneg : cov[fun ω : ℝ => -ω, id; gaussianReal 0 1] = -cov[id, id; gaussianReal 0 1] :=
    covariance_fun_neg_left (X := id)
  rw [h, hneg, growthReg_gaussian_var]
  ring

/-- Acemoglu, point (2), MS p. 95: measured income is `ỹ = y e^u`, so the regressor is
`x̃ = x + u_{t−1}` and measured growth is `g + u_t − u_{t−1}`. With the true model
`g = c + b₁ x + ε` and `ε, u_t, u_{t−1}, x` pairwise uncorrelated (`u` serially uncorrelated), the
population slope is `(b₁ Var x − Var u)/(Var x + Var u)`; its bias is
`−(1 + b₁) Var u/(Var x + Var u)`, negative iff `b₁ > −1`; in particular with no convergence
(`b₁ = 0`) the slope is negative. -/
theorem growth_regression_measurement_error [IsProbabilityMeasure μ] {x e u v : Ω → ℝ} {c b1 : ℝ}
    (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hex : cov[e, x; μ] = 0) (heu : cov[e, u; μ] = 0) (hux : cov[u, x; μ] = 0)
    (hvx : cov[v, x; μ] = 0) (hvu : cov[v, u; μ] = 0) (hvarx : 0 < cov[x, x; μ])
    (hvaru : 0 < cov[u, u; μ]) :
    growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ =
        (b1 * cov[x, x; μ] - cov[u, u; μ]) / (cov[x, x; μ] + cov[u, u; μ]) ∧
      growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ - b1 =
        -((1 + b1) * cov[u, u; μ] / (cov[x, x; μ] + cov[u, u; μ])) ∧
      (growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ < b1 ↔
        -1 < b1) := by
  have hxu : MemLp (fun ω => x ω + u ω) 2 μ := hx.add hu
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hG1 : MemLp (fun ω => c + b1 * x ω + e ω) 2 μ := (hc.add (hx.const_mul b1)).add he
  have hnum : cov[fun ω => c + b1 * x ω + e ω + v ω - u ω, fun ω => x ω + u ω; μ] =
      b1 * cov[x, x; μ] - cov[u, u; μ] := by
    rw [growthReg_cov_sub_left (X := fun ω => c + b1 * x ω + e ω + v ω) (hG1.add hv) hu hxu,
      growthReg_cov_add_left (X := fun ω => c + b1 * x ω + e ω) hG1 hv hxu,
      growthReg_cov_linear b1 hc hx he hxu, covariance_const_left,
      growthReg_cov_add_right hx hu hx, growthReg_cov_add_right hx hu he,
      growthReg_cov_add_right hx hu hv, growthReg_cov_add_right hx hu hu,
      hex, heu, hvx, hvu, covariance_comm x u, hux]
    ring
  have hden : cov[fun ω => x ω + u ω, fun ω => x ω + u ω; μ] = cov[x, x; μ] + cov[u, u; μ] := by
    rw [growthReg_cov_add_left hx hu hxu, growthReg_cov_add_right hx hu hx,
      growthReg_cov_add_right hx hu hu, covariance_comm x u, hux]
    ring
  have hs : growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ =
      (b1 * cov[x, x; μ] - cov[u, u; μ]) / (cov[x, x; μ] + cov[u, u; μ]) := by
    unfold growthRegSlope
    rw [hnum, hden]
  have hpos : 0 < cov[x, x; μ] + cov[u, u; μ] := by linarith
  have hb : growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ - b1 =
      -((1 + b1) * cov[u, u; μ] / (cov[x, x; μ] + cov[u, u; μ])) := by
    rw [hs]
    field_simp
    ring
  refine ⟨hs, hb, ?_⟩
  rw [← sub_neg, hb, neg_lt_zero, div_pos_iff_of_pos_right hpos]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith
  · intro h
    exact mul_pos (by linarith) hvaru

theorem growthReg_prod_memLp :
    MemLp (fun p : ℝ × ℝ => p.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      MemLp (fun p : ℝ × ℝ => p.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hx : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  exact ⟨hx.comp_fst _, hx.comp_snd _⟩

theorem growthReg_prod_cov :
    cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.1;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.1;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 := by
  have hx : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := covariance_map_fun (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (X := id) (Y := id) (Z := Prod.fst) aestronglyMeasurable_id aestronglyMeasurable_id
      measurable_fst.aemeasurable
    rw [Measure.map_fst_prod, measure_univ, one_smul, growthReg_gaussian_var] at h
    exact h.symm
  · have h := covariance_map_fun (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (X := id) (Y := id) (Z := Prod.snd) aestronglyMeasurable_id aestronglyMeasurable_id
      measurable_snd.aemeasurable
    rw [Measure.map_snd_prod, measure_univ, one_smul, growthReg_gaussian_var] at h
    exact h.symm
  · rw [covariance_comm]
    exact covariance_fst_snd_prod (X := id) (Y := id) hx hx

/-- Non-vacuity of `growth_regression_measurement_error`: `x, u` independent `N(0, 1)`,
`ε = u_t = 0`. The population slope is `(b₁ − 1)/2`. -/
theorem growth_regression_measurement_error_instance (c b1 : ℝ) :
    growthRegSlope (fun p : ℝ × ℝ => c + b1 * p.1 + 0 + 0 - p.2) (fun p => p.1 + p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) = (b1 - 1) / 2 := by
  obtain ⟨hx, hu⟩ := growthReg_prod_memLp
  obtain ⟨h11, h22, h21⟩ := growthReg_prod_cov
  have h := (growth_regression_measurement_error (c := c) (b1 := b1) (x := fun p : ℝ × ℝ => p.1)
    (u := fun p : ℝ × ℝ => p.2) (e := fun _ => 0) (v := fun _ => 0) hx (memLp_const 0) hu
    (memLp_const 0)
    (covariance_const_left 0) (covariance_const_left 0) h21 (covariance_const_left 0)
    (covariance_const_left 0) (by rw [h11]; norm_num) (by rw [h22]; norm_num)).1
  rw [h, h11, h22]
  ring

/-- Acemoglu, MS p. 95, says the shared measurement error leads "to a negative bias" in `b₁`
without qualification. As printed this fails: with `b₁ = −2 < −1` the population slope in the
Gaussian instance is `−3/2 > b₁` (positive bias). The correct statement (bias negative iff
`b₁ > −1`, which holds for the convergence coefficients of interest) is
`growth_regression_measurement_error`. -/
theorem growth_regression_measurement_bias_printed_false :
    ¬ ∀ (c b1 : ℝ), growthRegSlope (fun p : ℝ × ℝ => c + b1 * p.1 + 0 + 0 - p.2)
      (fun p => p.1 + p.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) < b1 := by
  intro h
  have := h 0 (-2)
  rw [growth_regression_measurement_error_instance] at this
  norm_num at this

/-- Classical errors in variables (error only in the regressor `x̃ = x + u`, `u` uncorrelated with
`x` and `ε`): the population slope is `b₁ Var x/(Var x + Var u)`, so it has the sign of `b₁` and is
strictly smaller in absolute value when `b₁ ≠ 0` (attenuation towards zero). -/
theorem growth_regression_attenuation [IsProbabilityMeasure μ] {x e u : Ω → ℝ} {c b1 : ℝ}
    (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hu : MemLp u 2 μ) (hex : cov[e, x; μ] = 0)
    (heu : cov[e, u; μ] = 0) (hux : cov[u, x; μ] = 0) (hvarx : 0 < cov[x, x; μ])
    (hvaru : 0 < cov[u, u; μ]) :
    growthRegSlope (fun ω => c + b1 * x ω + e ω) (fun ω => x ω + u ω) μ =
        b1 * (cov[x, x; μ] / (cov[x, x; μ] + cov[u, u; μ])) ∧
      0 < cov[x, x; μ] / (cov[x, x; μ] + cov[u, u; μ]) ∧
      cov[x, x; μ] / (cov[x, x; μ] + cov[u, u; μ]) < 1 := by
  have hxu : MemLp (fun ω => x ω + u ω) 2 μ := hx.add hu
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hpos : 0 < cov[x, x; μ] + cov[u, u; μ] := by linarith
  refine ⟨?_, div_pos hvarx hpos, (div_lt_one hpos).mpr (by linarith)⟩
  unfold growthRegSlope
  rw [growthReg_cov_linear b1 hc hx he hxu, covariance_const_left,
    growthReg_cov_add_right hx hu hx, growthReg_cov_add_right hx hu he,
    growthReg_cov_add_left hx hu hxu, growthReg_cov_add_right hx hu hx,
    growthReg_cov_add_right hx hu hu, hex, heu, covariance_comm x u, hux]
  field_simp
  ring

/-- Acemoglu, point (1), MS p. 95: the population regression of `g = β X + b₁ x + ε` on a control
`X` and `x` (with `Cov(ε, x) = 0` but possibly `Cov(ε, X) ≠ 0`, `X` endogenous). With
`det = Var X · Var x − Cov(X, x)² > 0` the normal equations have a unique solution `(β̂, b̂)`, and
`b̂ = b₁ − Cov(X, x) Cov(ε, X)/det`; so `b̂ = b₁` iff `Cov(X, x) = 0` or `Cov(ε, X) = 0`. -/
theorem growth_regression_endogenous_control [IsFiniteMeasure μ] {X x e : Ω → ℝ} {β b1 : ℝ}
    (hX : MemLp X 2 μ) (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hex : cov[e, x; μ] = 0)
    (hdet : 0 < cov[X, X; μ] * cov[x, x; μ] - cov[X, x; μ] ^ 2) :
    ∃! p : ℝ × ℝ,
      cov[fun ω => β * X ω + b1 * x ω + e ω, X; μ] = p.1 * cov[X, X; μ] + p.2 * cov[x, X; μ] ∧
      cov[fun ω => β * X ω + b1 * x ω + e ω, x; μ] = p.1 * cov[X, x; μ] + p.2 * cov[x, x; μ] ∧
      p.2 = b1 - cov[X, x; μ] * cov[e, X; μ] /
        (cov[X, X; μ] * cov[x, x; μ] - cov[X, x; μ] ^ 2) ∧
      (p.2 = b1 ↔ cov[X, x; μ] = 0 ∨ cov[e, X; μ] = 0) := by
  have hcX : cov[fun ω => β * X ω + b1 * x ω + e ω, X; μ] =
      β * cov[X, X; μ] + b1 * cov[x, X; μ] + cov[e, X; μ] := by
    rw [growthReg_cov_linear b1 (hX.const_mul β) hx he hX, covariance_const_mul_left]
  have hcx : cov[fun ω => β * X ω + b1 * x ω + e ω, x; μ] =
      β * cov[X, x; μ] + b1 * cov[x, x; μ] := by
    rw [growthReg_cov_linear b1 (hX.const_mul β) hx he hx, covariance_const_mul_left, hex,
      add_zero]
  rw [hcX, hcx, covariance_comm x X]
  set a := cov[X, X; μ]
  set b := cov[X, x; μ]
  set d := cov[x, x; μ]
  set r := cov[e, X; μ]
  have hD : a * d - b ^ 2 ≠ 0 := hdet.ne'
  have key : ∀ p : ℝ × ℝ, (β * a + b1 * b + r = p.1 * a + p.2 * b ∧
      β * b + b1 * d = p.1 * b + p.2 * d) ↔
      p = (β + r * d / (a * d - b ^ 2), b1 - b * r / (a * d - b ^ 2)) := by
    intro p
    constructor
    · rintro ⟨h1, h2⟩
      have e2' : b1 - p.2 = b * r / (a * d - b ^ 2) := by
        rw [eq_div_iff hD]
        linear_combination (-b) * h1 + a * h2
      have e1' : p.1 - β = r * d / (a * d - b ^ 2) := by
        rw [eq_div_iff hD]
        linear_combination (-d) * h1 + b * h2
      have e2 : p.2 = b1 - b * r / (a * d - b ^ 2) := by linarith
      have e1 : p.1 = β + r * d / (a * d - b ^ 2) := by linarith
      exact Prod.ext e1 e2
    · rintro rfl
      constructor <;> field_simp <;> ring
  refine ⟨(β + r * d / (a * d - b ^ 2), b1 - b * r / (a * d - b ^ 2)), ?_, ?_⟩
  · refine ⟨((key _).mpr rfl).1, ((key _).mpr rfl).2, rfl, ?_⟩
    simp only [sub_eq_self, div_eq_zero_iff, mul_eq_zero, hD, or_false]
  · rintro p ⟨h1, h2, -, -⟩
    exact (key p).mp ⟨h1, h2⟩

/-- Non-vacuity of `growth_regression_endogenous_control` with a correlated control: with
`(z₁, z₂)` independent `N(0, 1)`, `X = z₁`, `x = z₁ + z₂` and error `ε = z₁ − z₂` (uncorrelated
with `x`, correlated with `X`), `det = 1 > 0`, `Cov(X, x) = Cov(ε, X) = 1`, so the coefficient on
`x` is `b₁ − 1 ≠ b₁`. -/
theorem growth_regression_endogenous_control_instance :
    cov[fun p : ℝ × ℝ => p.1 - p.2, fun p => p.1 + p.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 ∧
      cov[fun p : ℝ × ℝ => p.1, fun p => p.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] *
          cov[fun p : ℝ × ℝ => p.1 + p.2, fun p => p.1 + p.2;
            (gaussianReal 0 1).prod (gaussianReal 0 1)] -
        cov[fun p : ℝ × ℝ => p.1, fun p => p.1 + p.2;
            (gaussianReal 0 1).prod (gaussianReal 0 1)] ^ 2 = 1 ∧
      cov[fun p : ℝ × ℝ => p.1, fun p => p.1 + p.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun p : ℝ × ℝ => p.1 - p.2, fun p => p.1;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
  obtain ⟨hx, hu⟩ := growthReg_prod_memLp
  obtain ⟨h11, h22, h21⟩ := growthReg_prod_cov
  have h12 : cov[fun p : ℝ × ℝ => p.1, fun p => p.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 := by
    rw [covariance_comm]; exact h21
  have hs : MemLp (fun p : ℝ × ℝ => p.1 + p.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hx.add hu
  have hxs : cov[fun p : ℝ × ℝ => p.1, fun p => p.1 + p.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    rw [growthReg_cov_add_right hx hu hx, h11, h12, add_zero]
  refine ⟨?_, ?_, hxs, ?_⟩
  · rw [growthReg_cov_sub_left hx hu hs, growthReg_cov_add_right hx hu hx,
      growthReg_cov_add_right hx hu hu, h11, h12, h21, h22]
    norm_num
  · rw [hxs, growthReg_cov_add_left hx hu hs, growthReg_cov_add_right hx hu hx,
      growthReg_cov_add_right hx hu hu, h11, h12, h21, h22]
    norm_num
  · rw [growthReg_cov_sub_left hx hu hx, h11, h21]
    norm_num

end GrowthRegressions

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The augmented Solow model with human capital: steady states (Acemoglu, §3.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, MS pp. 98–104 (the section on
the Solow model with human capital) and Exercise 3.7.

The production function is `F(K, H, X)` with `X = AL` effective labour (book (3.13)); per
effective worker `f(k, h) = F(k, h, 1)`. We write `a = δ_k + g + n` and `b = δ_h + g + n`.

* Assumption 1′ and Assumption 2′: `assumption_1_prime`, `assumption_2_prime`.
* `AugmentedMonotoneCRS`: the only properties of `F` the steady-state and stability arguments
  use (strictly increasing in each argument on the open orthant, positive there, constant
  returns); `assumption_1_prime.monotoneCRS` derives it from Assumption 1′, and it is
  invariant under swapping `K` and `H` (`AugmentedMonotoneCRS.swap`).
* Key comparison lemmas (`augmented_ratio_upper`, `augmented_ratio_lower`): if `k/k* ≥ h/h*`
  then `f(k, h)/k ≤ F(k*, h*, k*/k)/k*`, and the reverse inequality when `k/k* ≤ h/h*`.
* Cobb–Douglas and sums of two Cobb–Douglas terms (`augmentedTwoCD`) satisfy Assumptions 1′–2′:
  `augmentedTwoCD_assumption_1_prime`, `augmentedTwoCD_assumption_2_prime`, and for the
  Cobb–Douglas of Example 3.2 `example_3_2_assumption_1_prime`, `example_3_2_assumption_2_prime`.
* The laws of motion `k̇ = s_k f(k, h) − (δ_k + g + n) k`, `ḣ = s_h f(k, h) − (δ_h + g + n) h`
  from those of `K, H, A, L`: `augmented_law_of_motion`, `augmented_law_of_motion_h`.
* (3.14)–(3.15): `equation_3_14`, `equation_3_15`. Every steady state lies on the ray
  `h = (s_h a)/(s_k b) k` (`augmented_steady_ratio`).
* Proposition 3.1. Uniqueness holds under Assumption 1′ alone: `proposition_3_1_unique`.
  Existence holds iff `s_k F(1, ρ, X) = a` has a root `X > 0` (`proposition_3_1_exists_iff`),
  and under the extra conditions `F(K, H, 0) = 0` and `F(1, ρ, X) → ∞` (`proposition_3_1`).
  As printed (existence under Assumptions 1′–2′ alone) it is false:
  `proposition_3_1_printed_false`, with `F = K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}`.
* Euler's theorem in three variables (`augmented_euler`) and the slopes (3.16)–(3.17) of the
  two loci with their comparison (`equation_3_16_3_17`), which follows from Euler's theorem
  (`f > f_k k + f_h h` because `F_X > 0`), not from joint concavity.
* Exercise 3.7 (comparative statics): `exercise_3_7_monotone`, `exercise_3_7_strict`, and the
  book's three cases `exercise_3_7_sk`, `exercise_3_7_sh`, `exercise_3_7_n`.
-/

namespace Acemoglu.SolowData

open Set Filter Topology

section AugmentedSolow

/-! ### Assumptions 1′ and 2′ -/

/-- Acemoglu, Assumption 1′, MS p. 99: `F : ℝ³₊ → ℝ₊`, `F(K, H, X)` with `X = AL`, is twice
continuously differentiable (on the open orthant; continuous on the closed one), has positive
and diminishing marginal products in each argument, and constant returns to scale in its three
arguments. (The book differentiates in `L`; with `A > 0` the signs are those of `∂/∂X`.) -/
structure assumption_1_prime (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ K H X, 0 ≤ K → 0 ≤ H → 0 ≤ X → 0 ≤ F K H X
  continuous : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0)
  smooth : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0)
  FK_pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < deriv (fun K' => F K' H X) K
  FH_pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < deriv (fun H' => F K H' X) H
  FX_pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < deriv (fun X' => F K H X') X
  FKK_neg : ∀ K H X, 0 < K → 0 < H → 0 < X → deriv (deriv fun K' => F K' H X) K < 0
  FHH_neg : ∀ K H X, 0 < K → 0 < H → 0 < X → deriv (deriv fun H' => F K H' X) H < 0
  FXX_neg : ∀ K H X, 0 < K → 0 < H → 0 < X → deriv (deriv fun X' => F K H X') X < 0
  crs : ∀ l K H X, 0 < l → 0 ≤ K → 0 ≤ H → 0 ≤ X → F (l * K) (l * H) (l * X) = l * F K H X

/-- Acemoglu, Assumption 2′ (Inada conditions), MS p. 99: each marginal product tends to `∞` as
its own argument tends to `0` and to `0` as it tends to `∞`, the other two being positive. -/
structure assumption_2_prime (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  inada_K_zero : ∀ H X, 0 < H → 0 < X → Tendsto (deriv fun K => F K H X) (𝓝[>] 0) atTop
  inada_K_top : ∀ H X, 0 < H → 0 < X → Tendsto (deriv fun K => F K H X) atTop (𝓝 0)
  inada_H_zero : ∀ K X, 0 < K → 0 < X → Tendsto (deriv fun H => F K H X) (𝓝[>] 0) atTop
  inada_H_top : ∀ K X, 0 < K → 0 < X → Tendsto (deriv fun H => F K H X) atTop (𝓝 0)
  inada_X_zero : ∀ K H, 0 < K → 0 < H → Tendsto (deriv fun X => F K H X) (𝓝[>] 0) atTop
  inada_X_top : ∀ K H, 0 < K → 0 < H → Tendsto (deriv fun X => F K H X) atTop (𝓝 0)

/-- The properties of `F` used by the steady-state and stability arguments of §3.3: strictly
increasing in each argument on the open orthant, positive there, constant returns. Derived from
Assumption 1′ in `assumption_1_prime.monotoneCRS`. -/
structure AugmentedMonotoneCRS (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  monoK : ∀ H X, 0 < H → 0 < X → StrictMonoOn (fun K => F K H X) (Ioi 0)
  monoH : ∀ K X, 0 < K → 0 < X → StrictMonoOn (fun H => F K H X) (Ioi 0)
  monoX : ∀ K H, 0 < K → 0 < H → StrictMonoOn (fun X => F K H X) (Ioi 0)
  pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < F K H X
  crs : ∀ l K H X, 0 < l → 0 < K → 0 < H → 0 < X → F (l * K) (l * H) (l * X) = l * F K H X

/-- A function with positive derivative on `(0, ∞)` is strictly increasing there. -/
theorem augmented_strictMonoOn_of_deriv_pos {φ : ℝ → ℝ} (h : ∀ x, 0 < x → 0 < deriv φ x) :
    StrictMonoOn φ (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_)
  · exact (differentiableAt_of_deriv_ne_zero (h x hx).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact h x hx

/-- Assumption 1′ gives `AugmentedMonotoneCRS`. -/
theorem assumption_1_prime.monotoneCRS {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F) :
    AugmentedMonotoneCRS F := by
  have hX : ∀ K H, 0 < K → 0 < H → StrictMonoOn (fun X => F K H X) (Ioi 0) := fun K H hK hH =>
    augmented_strictMonoOn_of_deriv_pos fun X hX => h1.FX_pos K H X hK hH hX
  refine ⟨fun H X hH hX => augmented_strictMonoOn_of_deriv_pos fun K hK => h1.FK_pos K H X hK hH hX,
    fun K X hK hX => augmented_strictMonoOn_of_deriv_pos fun H hH => h1.FH_pos K H X hK hH hX, hX,
    fun K H X hK hH hXp => ?_, fun l K H X hl hK hH hX => h1.crs l K H X hl hK.le hH.le hX.le⟩
  have h2 : F K H (X / 2) < F K H X :=
    hX K H hK hH (show (0 : ℝ) < X / 2 by positivity) hXp (by linarith)
  exact lt_of_le_of_lt (h1.nonneg K H (X / 2) hK.le hH.le (by positivity)) h2

/-- `AugmentedMonotoneCRS` is symmetric in `K` and `H`. -/
theorem AugmentedMonotoneCRS.swap {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F) :
    AugmentedMonotoneCRS (fun K H X => F H K X) :=
  ⟨fun H X hH hX => hF.monoH H X hH hX, fun K X hK hX => hF.monoK K X hK hX,
    fun K H hK hH => hF.monoX H K hH hK, fun K H X hK hH hX => hF.pos H K X hH hK hX,
    fun l K H X hl hK hH hX => hF.crs l H K X hl hH hK hX⟩

/-! ### The comparison lemmas behind uniqueness, stability and comparative statics -/

/-- If `k/k* ≥ h/h*` then `f(k, h)/k ≤ F(k*, h*, k*/k)/k*`: raise `h` to `(k/k*) h*` and scale
the point `(k*, h*, k*/k)` up by `k/k*` (constant returns). -/
theorem augmented_ratio_upper {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {k h ks hs : ℝ} (hk : 0 < k) (hh : 0 < h) (hks : 0 < ks) (hhs : 0 < hs)
    (hle : h / hs ≤ k / ks) : F k h 1 / k ≤ F ks hs (ks / k) / ks := by
  set u := k / ks with hu
  have hu0 : 0 < u := div_pos hk hks
  have hhu : h ≤ u * hs := by rwa [div_le_iff₀ hhs] at hle
  have h1 : F k h 1 ≤ F k (u * hs) 1 :=
    (hF.monoH k 1 hk one_pos).monotoneOn hh (mul_pos hu0 hhs) hhu
  have h2 : F k (u * hs) 1 = u * F ks hs (ks / k) := by
    have := hF.crs u ks hs (ks / k) hu0 hks hhs (div_pos hks hk)
    rwa [show u * ks = k by rw [hu]; field_simp, show u * (ks / k) = 1 by rw [hu]; field_simp]
      at this
  rw [div_le_div_iff₀ hk hks]
  calc F k h 1 * ks ≤ u * F ks hs (ks / k) * ks := by rw [← h2]; nlinarith
    _ = F ks hs (ks / k) * k := by rw [hu]; field_simp

/-- If `k/k* ≤ h/h*` then `F(k*, h*, k*/k)/k* ≤ f(k, h)/k`. -/
theorem augmented_ratio_lower {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {k h ks hs : ℝ} (hk : 0 < k) (hh : 0 < h) (hks : 0 < ks) (hhs : 0 < hs)
    (hle : k / ks ≤ h / hs) : F ks hs (ks / k) / ks ≤ F k h 1 / k := by
  set u := k / ks with hu
  have hu0 : 0 < u := div_pos hk hks
  have hhu : u * hs ≤ h := by rwa [le_div_iff₀ hhs] at hle
  have h1 : F k (u * hs) 1 ≤ F k h 1 :=
    (hF.monoH k 1 hk one_pos).monotoneOn (mul_pos hu0 hhs) hh hhu
  have h2 : F k (u * hs) 1 = u * F ks hs (ks / k) := by
    have := hF.crs u ks hs (ks / k) hu0 hks hhs (div_pos hks hk)
    rwa [show u * ks = k by rw [hu]; field_simp, show u * (ks / k) = 1 by rw [hu]; field_simp]
      at this
  rw [div_le_div_iff₀ hks hk]
  calc F ks hs (ks / k) * k = u * F ks hs (ks / k) * ks := by rw [hu]; field_simp
    _ ≤ F k h 1 * ks := by rw [← h2]; nlinarith

/-! ### Cobb–Douglas and sums of two Cobb–Douglas terms -/

/-- The calculus facts behind Assumptions 1′–2′ for power functions: for
`φ(y) = c₁ y^p + c₂ y^q` with `c₁ > 0`, `c₂ ≥ 0`, `0 < p < 1`, `0 ≤ q < 1`: `φ' > 0`,
`φ'' < 0` on `(0, ∞)`, `φ' → ∞` at `0⁺` and `φ' → 0` at `∞`. -/
theorem augmented_twoPower {c1 c2 p q : ℝ} (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hp0 : 0 < p)
    (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∀ x, 0 < x → 0 < deriv (fun y => c1 * y ^ p + c2 * y ^ q) x) ∧
      (∀ x, 0 < x → deriv (deriv fun y => c1 * y ^ p + c2 * y ^ q) x < 0) ∧
      Tendsto (deriv fun y => c1 * y ^ p + c2 * y ^ q) (𝓝[>] 0) atTop ∧
      Tendsto (deriv fun y => c1 * y ^ p + c2 * y ^ q) atTop (𝓝 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => c1 * y ^ p + c2 * y ^ q)
      (c1 * (p * x ^ (p - 1)) + c2 * (q * x ^ (q - 1))) x := fun x hx =>
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul c1).add
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul c2)
  have heq : ∀ x : ℝ, 0 < x → (deriv fun y => c1 * y ^ p + c2 * y ^ q) =ᶠ[𝓝 x]
      fun y => c1 * (p * y ^ (p - 1)) + c2 * (q * y ^ (q - 1)) := fun x hx => by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (hd y hy).deriv
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [(hd x hx).deriv]
    have h1 : 0 < c1 * (p * x ^ (p - 1)) := by positivity
    have h2 : 0 ≤ c2 * (q * x ^ (q - 1)) := by positivity
    linarith
  · have hd2 : HasDerivAt (fun y => c1 * (p * y ^ (p - 1)) + c2 * (q * y ^ (q - 1)))
        (c1 * (p * ((p - 1) * x ^ (p - 1 - 1))) + c2 * (q * ((q - 1) * x ^ (q - 1 - 1)))) x :=
      (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p).const_mul
        c1).add (((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).const_mul q).const_mul
        c2)
    rw [(heq x hx).deriv_eq, hd2.deriv]
    have h1 : 0 < c1 * p * x ^ (p - 1 - 1) := by positivity
    have h2 : 0 ≤ c2 * q * x ^ (q - 1 - 1) := by positivity
    have h3 : c1 * (p * ((p - 1) * x ^ (p - 1 - 1))) = (p - 1) * (c1 * p * x ^ (p - 1 - 1)) := by
      ring
    have h4 : c2 * (q * ((q - 1) * x ^ (q - 1 - 1))) = (q - 1) * (c2 * q * x ^ (q - 1 - 1)) := by
      ring
    rw [h3, h4]
    nlinarith
  · have h := (tendsto_rpow_neg_nhdsGT_zero (show p - 1 < 0 by linarith)).const_mul_atTop
      (show 0 < c1 * p by positivity)
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [(hd y hy).deriv]
    have hy' : (0 : ℝ) < y := hy
    have h2 : 0 ≤ c2 * (q * y ^ (q - 1)) := by positivity
    linarith
  · have h1 := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).const_mul (c1 * p)
    have h2 := (tendsto_rpow_neg_atTop (show 0 < 1 - q by linarith)).const_mul (c2 * q)
    rw [mul_zero] at h1 h2
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [(hd y hy).deriv, show -(1 - p) = p - 1 by ring, show -(1 - q) = q - 1 by ring]
    ring

/-- Cobb–Douglas in `(K, H, X)`: `K^α H^β X^{1−α−β}` (Acemoglu, (3.18), with `X = AL`). -/
noncomputable def augmentedCD (α β K H X : ℝ) : ℝ := K ^ α * H ^ β * X ^ (1 - α - β)

/-- A Cobb–Douglas term plus `c ≥ 0` times a second one:
`K^α H^β X^{1−α−β} + c K^{α'} H^{β'} X^{1−α'−β'}`. With `c = 0` this is `augmentedCD α β`;
with `α' + β' = 1` the second term does not use `X`. -/
noncomputable def augmentedTwoCD (α β c α' β' K H X : ℝ) : ℝ :=
  K ^ α * H ^ β * X ^ (1 - α - β) + c * (K ^ α' * H ^ β' * X ^ (1 - α' - β'))

/-- Constant returns for one Cobb–Douglas term. -/
theorem augmented_cd_term_crs {a b l K H X : ℝ} (hl : 0 < l) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hX : 0 ≤ X) : (l * K) ^ a * (l * H) ^ b * (l * X) ^ (1 - a - b) =
      l * (K ^ a * H ^ b * X ^ (1 - a - b)) := by
  rw [Real.mul_rpow hl.le hK, Real.mul_rpow hl.le hH, Real.mul_rpow hl.le hX]
  have : l ^ a * l ^ b * l ^ (1 - a - b) = l := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, show a + b + (1 - a - b) = 1 by ring,
      Real.rpow_one]
  calc l ^ a * K ^ a * (l ^ b * H ^ b) * (l ^ (1 - a - b) * X ^ (1 - a - b))
      = (l ^ a * l ^ b * l ^ (1 - a - b)) * (K ^ a * H ^ b * X ^ (1 - a - b)) := by ring
    _ = l * (K ^ a * H ^ b * X ^ (1 - a - b)) := by rw [this]

/-- A Cobb–Douglas term is `C²` on the open orthant. -/
theorem augmented_cd_term_contDiffAt {a b : ℝ} {p : ℝ × ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2.1)
    (h3 : 0 < p.2.2) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => p.1 ^ a * p.2.1 ^ b * p.2.2 ^ (1 - a - b)) p :=
  (((Real.contDiffAt_rpow_const_of_ne h1.ne').comp p contDiffAt_fst).mul
    ((Real.contDiffAt_rpow_const_of_ne h2.ne').comp p (contDiffAt_fst.comp p contDiffAt_snd))).mul
    ((Real.contDiffAt_rpow_const_of_ne h3.ne').comp p (contDiffAt_snd.comp p contDiffAt_snd))

/-- A Cobb–Douglas term with nonnegative exponents is continuous. -/
theorem augmented_cd_term_continuous {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ a * p.2.1 ^ b * p.2.2 ^ (1 - a - b)) :=
  (((Real.continuous_rpow_const ha).comp continuous_fst).mul
    ((Real.continuous_rpow_const hb).comp (continuous_fst.comp continuous_snd))).mul
    ((Real.continuous_rpow_const (by linarith)).comp (continuous_snd.comp continuous_snd))

/-- Acemoglu, Example 3.2 setting: `K^α H^β X^{1−α−β} + c K^{α'} H^{β'} X^{1−α'−β'}` with
`α, β > 0`, `α + β < 1`, `c ≥ 0`, `α', β' > 0`, `α' + β' ≤ 1` satisfies Assumption 1′. -/
theorem augmentedTwoCD_assumption_1_prime {α β c α' β' : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hc : 0 ≤ c) (hα' : 0 < α') (hβ' : 0 < β') (hαβ' : α' + β' ≤ 1) :
    assumption_1_prime (augmentedTwoCD α β c α' β') := by
  have hγ : 0 < 1 - α - β := by linarith
  have hγ' : 0 ≤ 1 - α' - β' := by linarith
  have hK : ∀ H X, 0 < H → 0 < X → (fun K' => augmentedTwoCD α β c α' β' K' H X) =
      fun y => (H ^ β * X ^ (1 - α - β)) * y ^ α + (c * (H ^ β' * X ^ (1 - α' - β'))) * y ^ α' :=
    fun H X _ _ => funext fun y => by unfold augmentedTwoCD; ring
  have hH : ∀ K X, 0 < K → 0 < X → (fun H' => augmentedTwoCD α β c α' β' K H' X) =
      fun y => (K ^ α * X ^ (1 - α - β)) * y ^ β + (c * (K ^ α' * X ^ (1 - α' - β'))) * y ^ β' :=
    fun K X _ _ => funext fun y => by unfold augmentedTwoCD; ring
  have hX : ∀ K H, 0 < K → 0 < H → (fun X' => augmentedTwoCD α β c α' β' K H X') =
      fun y => (K ^ α * H ^ β) * y ^ (1 - α - β) + (c * (K ^ α' * H ^ β')) * y ^ (1 - α' - β') :=
    fun K H _ _ => funext fun y => by unfold augmentedTwoCD; ring
  have tK : ∀ H X : ℝ, 0 < H → 0 < X → _ := fun H X hH0 hX0 =>
    augmented_twoPower (c1 := H ^ β * X ^ (1 - α - β)) (c2 := c * (H ^ β' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hα (by linarith) hα'.le (by linarith)
  have tH : ∀ K X : ℝ, 0 < K → 0 < X → _ := fun K X hK0 hX0 =>
    augmented_twoPower (c1 := K ^ α * X ^ (1 - α - β)) (c2 := c * (K ^ α' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hβ (by linarith) hβ'.le (by linarith)
  have tX : ∀ K H : ℝ, 0 < K → 0 < H → _ := fun K H hK0 hH0 =>
    augmented_twoPower (c1 := K ^ α * H ^ β) (c2 := c * (K ^ α' * H ^ β'))
      (by positivity) (by positivity) hγ (by linarith) hγ' (by linarith)
  refine ⟨fun K H X hK0 hH0 hX0 => ?_, ?_, ?_, fun K H X hK0 hH0 hX0 => ?_,
    fun K H X hK0 hH0 hX0 => ?_, fun K H X hK0 hH0 hX0 => ?_, fun K H X hK0 hH0 hX0 => ?_,
    fun K H X hK0 hH0 hX0 => ?_, fun K H X hK0 hH0 hX0 => ?_, fun l K H X hl hK0 hH0 hX0 => ?_⟩
  · unfold augmentedTwoCD; positivity
  · exact ((augmented_cd_term_continuous hα.le hβ.le hαβ.le).add (continuous_const.mul
      (augmented_cd_term_continuous hα'.le hβ'.le hαβ'))).continuousOn
  · intro p hp
    exact ((augmented_cd_term_contDiffAt hp.1 hp.2.1 hp.2.2).add (contDiffAt_const.mul
      (augmented_cd_term_contDiffAt hp.1 hp.2.1 hp.2.2))).contDiffWithinAt
  · rw [hK H X hH0 hX0]; exact (tK H X hH0 hX0).1 K hK0
  · rw [hH K X hK0 hX0]; exact (tH K X hK0 hX0).1 H hH0
  · rw [hX K H hK0 hH0]; exact (tX K H hK0 hH0).1 X hX0
  · rw [hK H X hH0 hX0]; exact (tK H X hH0 hX0).2.1 K hK0
  · rw [hH K X hK0 hX0]; exact (tH K X hK0 hX0).2.1 H hH0
  · rw [hX K H hK0 hH0]; exact (tX K H hK0 hH0).2.1 X hX0
  · unfold augmentedTwoCD
    rw [augmented_cd_term_crs hl hK0 hH0 hX0, augmented_cd_term_crs hl hK0 hH0 hX0]
    ring

/-- The same sums of Cobb–Douglas terms satisfy the Inada conditions, Assumption 2′. -/
theorem augmentedTwoCD_assumption_2_prime {α β c α' β' : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hc : 0 ≤ c) (hα' : 0 < α') (hβ' : 0 < β') (hαβ' : α' + β' ≤ 1) :
    assumption_2_prime (augmentedTwoCD α β c α' β') := by
  have hγ : 0 < 1 - α - β := by linarith
  have hγ' : 0 ≤ 1 - α' - β' := by linarith
  have hK : ∀ H X, (fun K' => augmentedTwoCD α β c α' β' K' H X) =
      fun y => (H ^ β * X ^ (1 - α - β)) * y ^ α + (c * (H ^ β' * X ^ (1 - α' - β'))) * y ^ α' :=
    fun H X => funext fun y => by unfold augmentedTwoCD; ring
  have hH : ∀ K X, (fun H' => augmentedTwoCD α β c α' β' K H' X) =
      fun y => (K ^ α * X ^ (1 - α - β)) * y ^ β + (c * (K ^ α' * X ^ (1 - α' - β'))) * y ^ β' :=
    fun K X => funext fun y => by unfold augmentedTwoCD; ring
  have hX : ∀ K H, (fun X' => augmentedTwoCD α β c α' β' K H X') =
      fun y => (K ^ α * H ^ β) * y ^ (1 - α - β) + (c * (K ^ α' * H ^ β')) * y ^ (1 - α' - β') :=
    fun K H => funext fun y => by unfold augmentedTwoCD; ring
  have tK : ∀ H X : ℝ, 0 < H → 0 < X → _ := fun H X hH0 hX0 =>
    augmented_twoPower (c1 := H ^ β * X ^ (1 - α - β)) (c2 := c * (H ^ β' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hα (by linarith) hα'.le (by linarith)
  have tH : ∀ K X : ℝ, 0 < K → 0 < X → _ := fun K X hK0 hX0 =>
    augmented_twoPower (c1 := K ^ α * X ^ (1 - α - β)) (c2 := c * (K ^ α' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hβ (by linarith) hβ'.le (by linarith)
  have tX : ∀ K H : ℝ, 0 < K → 0 < H → _ := fun K H hK0 hH0 =>
    augmented_twoPower (c1 := K ^ α * H ^ β) (c2 := c * (K ^ α' * H ^ β'))
      (by positivity) (by positivity) hγ (by linarith) hγ' (by linarith)
  refine ⟨fun H X hH0 hX0 => ?_, fun H X hH0 hX0 => ?_, fun K X hK0 hX0 => ?_,
    fun K X hK0 hX0 => ?_, fun K H hK0 hH0 => ?_, fun K H hK0 hH0 => ?_⟩
  · rw [hK H X]; exact (tK H X hH0 hX0).2.2.1
  · rw [hK H X]; exact (tK H X hH0 hX0).2.2.2
  · rw [hH K X]; exact (tH K X hK0 hX0).2.2.1
  · rw [hH K X]; exact (tH K X hK0 hX0).2.2.2
  · rw [hX K H]; exact (tX K H hK0 hH0).2.2.1
  · rw [hX K H]; exact (tX K H hK0 hH0).2.2.2

/-- Cobb–Douglas is the `c = 0` case of `augmentedTwoCD`. -/
theorem augmentedCD_eq_twoCD (α β : ℝ) : augmentedCD α β = augmentedTwoCD α β 0 (1 / 2) (1 / 2) :=
  funext fun K => funext fun H => funext fun X => by simp [augmentedCD, augmentedTwoCD]

/-- Acemoglu, Example 3.2, MS p. 103: the Cobb–Douglas `K^α H^β (AL)^{1−α−β}` with `α, β > 0`
and `α + β < 1` satisfies Assumption 1′. -/
theorem example_3_2_assumption_1_prime {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    assumption_1_prime (augmentedCD α β) := by
  rw [augmentedCD_eq_twoCD]
  exact augmentedTwoCD_assumption_1_prime hα hβ hαβ le_rfl one_half_pos one_half_pos
    (by norm_num)

/-- Acemoglu, Example 3.2, MS p. 103: the same Cobb–Douglas satisfies Assumption 2′. -/
theorem example_3_2_assumption_2_prime {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    assumption_2_prime (augmentedCD α β) := by
  rw [augmentedCD_eq_twoCD]
  exact augmentedTwoCD_assumption_2_prime hα hβ hαβ le_rfl one_half_pos one_half_pos
    (by norm_num)

/-! ### Steady states and Proposition 3.1 -/

/-- Acemoglu, (3.14), MS p. 100: the `k̇ = 0` locus, `s_k f(k, h) − (δ_k + g + n) k = 0`. -/
def equation_3_14 (F : ℝ → ℝ → ℝ → ℝ) (sk δk g n k h : ℝ) : Prop :=
  sk * F k h 1 - (δk + g + n) * k = 0

/-- Acemoglu, (3.15), MS p. 100: the `ḣ = 0` locus, `s_h f(k, h) − (δ_h + g + n) h = 0`. -/
def equation_3_15 (F : ℝ → ℝ → ℝ → ℝ) (sh δh g n k h : ℝ) : Prop :=
  sh * F k h 1 - (δh + g + n) * h = 0

/-- Every steady state lies on the ray `h = (s_h a)/(s_k b) k`: both equations fix
`f(k, h) = a k / s_k = b h / s_h`. -/
theorem augmented_steady_ratio {F : ℝ → ℝ → ℝ → ℝ} {sk sh a b k h : ℝ} (hsk : 0 < sk)
    (hb : 0 < b) (h14 : sk * F k h 1 - a * k = 0) (h15 : sh * F k h 1 - b * h = 0) :
    h = sh * a / (sk * b) * k := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (-sk) * h15 + sh * h14

/-- On the ray `h = ρ k`, `f(k, ρk) = k F(1, ρ, 1/k)` (constant returns). -/
theorem augmented_ray_value {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F) {k ρ : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) : F k (ρ * k) 1 = k * F 1 ρ (1 / k) := by
  have := hF.crs k 1 ρ (1 / k) hk one_pos hρ (by positivity)
  rwa [mul_one, mul_comm k ρ, mul_one_div_cancel hk.ne'] at this

/-- Acemoglu, Proposition 3.1 (uniqueness), MS p. 100: two steady states with `k, h > 0` are
equal (`h > 0` is not needed as a hypothesis). Only monotonicity and constant returns are used:
both lie on the ray
`h = (s_h a)/(s_k b) k`, along which `f(k, h)/k = F(1, ρ, 1/k)` is strictly decreasing. -/
theorem proposition_3_1_unique {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh δk δh g n k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk δk g n k₂ h₂) (f₂ : equation_3_15 F sh δh g n k₂ h₂) :
    k₁ = k₂ ∧ h₁ = h₂ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  set a := δk + g + n
  set b := δh + g + n
  set ρ := sh * a / (sk * b) with hρdef
  have hρ : 0 < ρ := by positivity
  have r₁ := augmented_steady_ratio hsk hb e₁ f₁
  have r₂ := augmented_steady_ratio hsk hb e₂ f₂
  rw [← hρdef] at r₁ r₂
  have v : ∀ k : ℝ, 0 < k → sk * F k (ρ * k) 1 - a * k = 0 → sk * F 1 ρ (1 / k) = a := by
    intro k hk he
    rw [augmented_ray_value hF hk hρ] at he
    have : k * (sk * F 1 ρ (1 / k) - a) = 0 := by linear_combination he
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk.ne'
    · linarith
  rw [r₁] at e₁
  rw [r₂] at e₂
  have v₁ := v k₁ hk₁ e₁
  have v₂ := v k₂ hk₂ e₂
  have hinv : 1 / k₁ = 1 / k₂ := by
    refine (hF.monoX 1 ρ one_pos hρ).injOn (show (0 : ℝ) < 1 / k₁ by positivity)
      (show (0 : ℝ) < 1 / k₂ by positivity) ?_
    have : sk * (F 1 ρ (1 / k₁) - F 1 ρ (1 / k₂)) = 0 := by linear_combination v₁ - v₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hsk.ne'
    · simpa using sub_eq_zero.mp h
  have hk : k₁ = k₂ := by
    have := congrArg (fun x => 1 / x) hinv
    simpa using this
  exact ⟨hk, by rw [r₁, r₂, hk]⟩

/-- Acemoglu, Proposition 3.1 (existence), MS p. 100, exact form: a steady state with
`k, h > 0` exists iff `s_k F(1, ρ, X) = δ_k + g + n` for some `X > 0`, where
`ρ = s_h (δ_k + g + n)/(s_k (δ_h + g + n))`; the steady state is then `(1/X, ρ/X)`. -/
theorem proposition_3_1_exists_iff {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh δk δh g n : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) :
    (∃ k h, 0 < k ∧ 0 < h ∧ equation_3_14 F sk δk g n k h ∧ equation_3_15 F sh δh g n k h) ↔
      ∃ X, 0 < X ∧ sk * F 1 (sh * (δk + g + n) / (sk * (δh + g + n))) X = δk + g + n := by
  unfold equation_3_14 equation_3_15
  set a := δk + g + n
  set b := δh + g + n
  set ρ := sh * a / (sk * b) with hρdef
  have hρ : 0 < ρ := by positivity
  constructor
  · rintro ⟨k, h, hk, hh, e, f⟩
    have r := augmented_steady_ratio hsk hb e f
    rw [← hρdef] at r
    rw [r, augmented_ray_value hF hk hρ] at e
    refine ⟨1 / k, by positivity, ?_⟩
    have : k * (sk * F 1 ρ (1 / k) - a) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hk.ne'
    · linarith
  · rintro ⟨X, hX, hXe⟩
    have hv := augmented_ray_value hF (show (0 : ℝ) < 1 / X by positivity) hρ
    rw [one_div_one_div] at hv
    refine ⟨1 / X, ρ * (1 / X), by positivity, by positivity, ?_, ?_⟩
    · rw [hv]
      linear_combination (1 / X) * hXe
    · have hF1 : F 1 ρ X = a / sk := by field_simp; linarith
      rw [hv, hF1, hρdef]
      field_simp
      ring

/-- Acemoglu, Proposition 3.1, MS p. 100, corrected: under Assumption 1′, if effective labour
is essential (`F(K, H, 0) = 0`) and output along every ray `(1, ρ, X)` is unbounded in `X`,
there is a unique steady state with `k, h > 0`. (These two conditions replace the book's
appeal to Assumption 2′, which does not suffice: `proposition_3_1_printed_false`; they hold for
Cobb–Douglas: `proposition_3_1_cobbDouglas`.) -/
theorem proposition_3_1 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    (h0 : ∀ K H, 0 < K → 0 < H → F K H 0 = 0)
    (hinf : ∀ ρ, 0 < ρ → Tendsto (fun X => F 1 ρ X) atTop atTop)
    {sk sh δk δh g n : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ equation_3_14 F sk δk g n p.1 p.2 ∧
      equation_3_15 F sh δh g n p.1 p.2 := by
  have hF := h1.monotoneCRS
  set ρ := sh * (δk + g + n) / (sk * (δh + g + n)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hex : ∃ X, 0 < X ∧ sk * F 1 ρ X = δk + g + n := by
    obtain ⟨X₁, hX₁, hX₁0⟩ := (((hinf ρ hρ).eventually_gt_atTop ((δk + g + n) / sk)).and
      (eventually_gt_atTop 0)).exists
    have hc : ContinuousOn (fun X => F 1 ρ X) (Icc 0 X₁) := by
      refine h1.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id)).continuousOn ?_
      intro X hX
      exact ⟨mem_Ici.mpr zero_le_one, mem_Ici.mpr hρ.le, mem_Ici.mpr hX.1⟩
    have h00 : F 1 ρ 0 = 0 := h0 1 ρ one_pos hρ
    have hpos : 0 < (δk + g + n) / sk := by positivity
    obtain ⟨X, hXI, hXe⟩ := intermediate_value_Icc hX₁0.le hc
      ⟨by simp only [h00]; exact hpos.le, hX₁.le⟩
    have hXne : X ≠ 0 := by
      rintro rfl
      simp only [h00] at hXe
      exact hpos.ne' hXe.symm
    refine ⟨X, lt_of_le_of_ne hXI.1 (Ne.symm hXne), ?_⟩
    simp only at hXe
    rw [hXe]
    field_simp
  obtain ⟨k, h, hk, hh, e, f⟩ := (proposition_3_1_exists_iff hF hsk hsh ha hb).mpr hex
  refine ⟨(k, h), ⟨hk, hh, e, f⟩, ?_⟩
  rintro ⟨k', h'⟩ ⟨hk', hh', e', f'⟩
  obtain ⟨r1, r2⟩ := proposition_3_1_unique hF hsk hsh ha hb hk' hk e' f' e f
  exact Prod.ext r1 r2

/-- The extra conditions of the corrected `proposition_3_1` hold for Cobb–Douglas: effective
labour is essential and `F(1, ρ, X) = ρ^β X^{1−α−β} → ∞`. -/
theorem proposition_3_1_cobbDouglas {α β : ℝ} (hαβ : α + β < 1) :
    (∀ K H, 0 < K → 0 < H → augmentedCD α β K H 0 = 0) ∧
      ∀ ρ, 0 < ρ → Tendsto (fun X => augmentedCD α β 1 ρ X) atTop atTop := by
  have hγ : 0 < 1 - α - β := by linarith
  refine ⟨fun K H _ _ => by simp [augmentedCD, Real.zero_rpow hγ.ne'], fun ρ hρ => ?_⟩
  have h := (tendsto_rpow_atTop hγ).const_mul_atTop (show 0 < ρ ^ β by positivity)
  refine h.congr fun X => ?_
  simp [augmentedCD]

/-- The `F` of `proposition_3_1_printed_false`: `K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}`. -/
theorem augmented_counterexample_assumptions :
    assumption_1_prime (augmentedTwoCD (1 / 3) (1 / 3) 1 (1 / 2) (1 / 2)) ∧
      assumption_2_prime (augmentedTwoCD (1 / 3) (1 / 3) 1 (1 / 2) (1 / 2)) := by
  constructor
  · exact augmentedTwoCD_assumption_1_prime (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num)
  · exact augmentedTwoCD_assumption_2_prime (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num)

/-- Acemoglu, Proposition 3.1 (existence), MS p. 100, is false as printed: Assumptions 1′–2′
do not give a steady state. For `F = K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}` (which satisfies
both, `augmented_counterexample_assumptions`) with `s_k = s_h = 1/2`, `δ_k = δ_h = 1/10`,
`g = n = 0`, any steady state would have `h = k` and `(k^{2/3} + k)/2 = k/10`. The term
`(KH)^{1/2}` makes `(K, H)` jointly an AK technology. -/
theorem proposition_3_1_printed_false :
    ¬ ∀ F : ℝ → ℝ → ℝ → ℝ, assumption_1_prime F → assumption_2_prime F →
      ∀ sk sh δk δh g n : ℝ, 0 < sk → 0 < sh → sk + sh ≤ 1 → 0 < δk → 0 < δh → 0 ≤ g →
        0 ≤ n → ∃ k h, 0 < k ∧ 0 < h ∧ equation_3_14 F sk δk g n k h ∧
          equation_3_15 F sh δh g n k h := by
  intro H
  obtain ⟨k, h, hk, hh, e, f⟩ := H _ augmented_counterexample_assumptions.1
    augmented_counterexample_assumptions.2 (1 / 2) (1 / 2) (1 / 10) (1 / 10) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  have r := augmented_steady_ratio (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 10 + 0 + 0 by norm_num) e f
  have hρ : (1 : ℝ) / 2 * (1 / 10 + 0 + 0) / (1 / 2 * (1 / 10 + 0 + 0)) = 1 := by norm_num
  rw [hρ, one_mul] at r
  subst r
  unfold augmentedTwoCD at e
  have hkk : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
    rw [← Real.rpow_add hk, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hpos : 0 < h ^ (1 / 3 : ℝ) * h ^ (1 / 3 : ℝ) := by positivity
  rw [Real.one_rpow, Real.one_rpow, hkk] at e
  nlinarith

/-! ### Euler's theorem and the slopes (3.16)–(3.17) -/

/-- Euler's theorem for the three-input constant-returns `F` of Assumption 1′:
`F = F_K K + F_H H + F_X X` on the open orthant. -/
theorem augmented_euler {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F) {k h X : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hX : 0 < X) :
    F k h X = deriv (fun K' => F K' h X) k * k + deriv (fun H' => F k H' X) h * h +
      deriv (fun X' => F k h X') X * X := by
  set G : ℝ × ℝ × ℝ → ℝ := fun p => F p.1 p.2.1 p.2.2 with hG
  have hmem : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (k, h, X) :=
    (isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds ⟨hk, hh, hX⟩
  have hd : HasFDerivAt G (fderiv ℝ G (k, h, X)) (k, h, X) :=
    ((h1.smooth.contDiffAt hmem).differentiableAt (by norm_num)).hasFDerivAt
  set L := fderiv ℝ G (k, h, X)
  have dK : HasDerivAt (fun K' => F K' h X) (L (1, 0, 0)) k := by
    have := hd.comp_hasDerivAt (x := k) (f := fun K' => (K', h, X))
      ((hasDerivAt_id k).prodMk (hasDerivAt_const k (h, X)))
    exact this
  have dH : HasDerivAt (fun H' => F k H' X) (L (0, 1, 0)) h := by
    have := hd.comp_hasDerivAt (x := h) (f := fun H' => (k, H', X))
      ((hasDerivAt_const h k).prodMk ((hasDerivAt_id h).prodMk (hasDerivAt_const h X)))
    exact this
  have dX : HasDerivAt (fun X' => F k h X') (L (0, 0, 1)) X := by
    have := hd.comp_hasDerivAt (x := X) (f := fun X' => (k, h, X'))
      ((hasDerivAt_const X k).prodMk ((hasDerivAt_const X h).prodMk (hasDerivAt_id X)))
    exact this
  have dl : HasDerivAt (fun l => G (l * k, l * h, l * X)) (L (k, h, X)) 1 := by
    have hf : HasDerivAt (fun l : ℝ => (l * k, l * h, l * X)) (k, h, X) 1 := by
      have e1 := (hasDerivAt_id (1 : ℝ)).mul_const k
      have e2 := (hasDerivAt_id (1 : ℝ)).mul_const h
      have e3 := (hasDerivAt_id (1 : ℝ)).mul_const X
      simp only [id, one_mul] at e1 e2 e3
      exact e1.prodMk (e2.prodMk e3)
    have hd1 : HasFDerivAt G L ((fun l : ℝ => (l * k, l * h, l * X)) 1) := by simpa using hd
    exact hd1.comp_hasDerivAt (x := 1) hf
  have dl' : HasDerivAt (fun l => G (l * k, l * h, l * X)) (F k h X) 1 := by
    have e : HasDerivAt (fun l : ℝ => l * F k h X) (F k h X) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (F k h X)
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with l hl
    exact h1.crs l k h X hl hk.le hh.le hX.le
  have hsplit : ((k, h, X) : ℝ × ℝ × ℝ) =
      k • ((1, 0, 0) : ℝ × ℝ × ℝ) + h • ((0, 1, 0) : ℝ × ℝ × ℝ) + X • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  have hL : L (k, h, X) = k * L (1, 0, 0) + h * L (0, 1, 0) + X * L (0, 0, 1) := by
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  rw [dK.deriv, dH.deriv, dX.deriv, dl'.unique dl, hL]
  ring

/-- Acemoglu, (3.16)–(3.17) and the slope comparison in the proof of Proposition 3.1, MS
pp. 100–102: at a steady state with `k, h > 0`, writing `f_k, f_h` for the partials at
`(k, h, 1)`, the numerators `(δ_k+g+n) − s_k f_k` and `(δ_h+g+n) − s_h f_h` are positive, both
loci have positive slope, and the `ḣ = 0` slope `s_h f_k/((δ_h+g+n) − s_h f_h)` is below the
`k̇ = 0` slope `((δ_k+g+n) − s_k f_k)/(s_k f_h)`. The key inequality `f_k k + f_h h < f` comes
from Euler's theorem and `F_X > 0` (the book invokes strict joint concavity of `f`, which
Assumption 1′ does not give). The slope formulas themselves are the implicit-function-theorem
values the book writes; only their signs and comparison are proved here. -/
theorem equation_3_16_3_17 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n k h : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hk : 0 < k) (hh : 0 < h)
    (e : equation_3_14 F sk δk g n k h) (f : equation_3_15 F sh δh g n k h) :
    deriv (fun K' => F K' h 1) k * k + deriv (fun H' => F k H' 1) h * h < F k h 1 ∧
      0 < (δk + g + n) - sk * deriv (fun K' => F K' h 1) k ∧
      0 < (δh + g + n) - sh * deriv (fun H' => F k H' 1) h ∧
      0 < ((δk + g + n) - sk * deriv (fun K' => F K' h 1) k) /
        (sk * deriv (fun H' => F k H' 1) h) ∧
      0 < sh * deriv (fun K' => F K' h 1) k / ((δh + g + n) - sh * deriv (fun H' => F k H' 1) h) ∧
      sh * deriv (fun K' => F K' h 1) k / ((δh + g + n) - sh * deriv (fun H' => F k H' 1) h) <
        ((δk + g + n) - sk * deriv (fun K' => F K' h 1) k) /
          (sk * deriv (fun H' => F k H' 1) h) := by
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  set a := δk + g + n
  set b := δh + g + n
  set fk := deriv (fun K' => F K' h 1) k
  set fh := deriv (fun H' => F k H' 1) h
  set fx := deriv (fun X' => F k h X') 1
  set y := F k h 1
  have hfk : 0 < fk := h1.FK_pos k h 1 hk hh one_pos
  have hfh : 0 < fh := h1.FH_pos k h 1 hk hh one_pos
  have hfx : 0 < fx := h1.FX_pos k h 1 hk hh one_pos
  have hy : 0 < y := h1.monotoneCRS.pos k h 1 hk hh one_pos
  have heul : y = fk * k + fh * h + fx * 1 := augmented_euler h1 hk hh one_pos
  have hak : a * k = sk * y := by linarith
  have hbh : b * h = sh * y := by linarith
  have hA : 0 < a - sk * fk := by
    have : (a - sk * fk) * k = sk * (fh * h + fx) := by rw [sub_mul, hak, heul]; ring
    have h2 : 0 < (a - sk * fk) * k := by rw [this]; positivity
    exact pos_of_mul_pos_left h2 hk.le
  have hB : 0 < b - sh * fh := by
    have : (b - sh * fh) * h = sh * (fk * k + fx) := by rw [sub_mul, hbh, heul]; ring
    have h2 : 0 < (b - sh * fh) * h := by rw [this]; positivity
    exact pos_of_mul_pos_left h2 hh.le
  refine ⟨by nlinarith, hA, hB, by positivity, by positivity, ?_⟩
  rw [div_lt_div_iff₀ hB (by positivity)]
  have key : (a - sk * fk) * (b - sh * fh) * (k * h) - sh * fk * (sk * fh) * (k * h) =
      sk * sh * y * fx := by
    have e1 : (a - sk * fk) * k = sk * (y - fk * k) := by rw [sub_mul, hak]; ring
    have e2 : (b - sh * fh) * h = sh * (y - fh * h) := by rw [sub_mul, hbh]; ring
    calc (a - sk * fk) * (b - sh * fh) * (k * h) - sh * fk * (sk * fh) * (k * h)
        = ((a - sk * fk) * k) * ((b - sh * fh) * h) - sh * fk * (sk * fh) * (k * h) := by ring
      _ = sk * (y - fk * k) * (sh * (y - fh * h)) - sh * fk * (sk * fh) * (k * h) := by
          rw [e1, e2]
      _ = sk * sh * y * (y - fk * k - fh * h) := by ring
      _ = sk * sh * y * fx := by rw [heul]; ring
  have hkh : 0 < k * h := mul_pos hk hh
  have : 0 < sk * sh * y * fx := by positivity
  nlinarith

/-! ### Exercise 3.7: comparative statics -/

/-- The comparative-statics step: if the parameters move to `s_k' ≥ s_k`, `a' ≤ a` and the new
steady state has `k₂/k₁ ≤ h₂/h₁`, then `k₁ ≤ k₂`. -/
theorem augmented_compstat_core {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk a sk' a' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂)
    (hh₂ : 0 < h₂) (e₁ : sk * F k₁ h₁ 1 = a * k₁) (e₂ : sk' * F k₂ h₂ 1 = a' * k₂)
    (hs : sk ≤ sk') (ha : a' ≤ a) (hle : k₂ / k₁ ≤ h₂ / h₁) : k₁ ≤ k₂ := by
  by_contra hlt
  rw [not_le] at hlt
  have hlow := augmented_ratio_lower hF hk₂ hh₂ hk₁ hh₁ hle
  have hgt : F k₁ h₁ 1 < F k₁ h₁ (k₁ / k₂) :=
    hF.monoX k₁ h₁ hk₁ hh₁ (mem_Ioi.mpr one_pos) (show (0 : ℝ) < k₁ / k₂ by positivity)
      (by rw [lt_div_iff₀ hk₂]; linarith)
  have h1 : F k₁ h₁ 1 / k₁ < F k₂ h₂ 1 / k₂ :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hgt hk₁) hlow
  have hs' : 0 < sk' := lt_of_lt_of_le hsk hs
  have hF1 : 0 < F k₁ h₁ 1 / k₁ := div_pos (hF.pos k₁ h₁ 1 hk₁ hh₁ one_pos) hk₁
  have ea : sk * (F k₁ h₁ 1 / k₁) = a := by field_simp; linarith
  have ea' : sk' * (F k₂ h₂ 1 / k₂) = a' := by field_simp; linarith
  nlinarith [mul_lt_mul_of_pos_left h1 hs', mul_le_mul_of_nonneg_right hs hF1.le]

/-- Acemoglu, Exercise 3.7, MS p. 127 (weak form): if `s_k, s_h` weakly rise and
`a = δ_k + g + n`, `b = δ_h + g + n` weakly fall, both steady-state ratios weakly rise. -/
theorem exercise_3_7_monotone {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b sk' sh' a' b' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hk₁ : 0 < k₁)
    (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂) (e₁ : sk * F k₁ h₁ 1 = a * k₁)
    (f₁ : sh * F k₁ h₁ 1 = b * h₁) (e₂ : sk' * F k₂ h₂ 1 = a' * k₂)
    (f₂ : sh' * F k₂ h₂ 1 = b' * h₂) (hs : sk ≤ sk') (hs' : sh ≤ sh') (ha : a' ≤ a)
    (hb : b' ≤ b) : k₁ ≤ k₂ ∧ h₁ ≤ h₂ := by
  rcases le_total (k₂ / k₁) (h₂ / h₁) with hle | hle
  · have hk := augmented_compstat_core hF hsk hk₁ hh₁ hk₂ hh₂ e₁ e₂ hs ha hle
    refine ⟨hk, ?_⟩
    have h1 : 1 ≤ k₂ / k₁ := by rw [le_div_iff₀ hk₁]; linarith
    have h2 : 1 ≤ h₂ / h₁ := le_trans h1 hle
    rwa [le_div_iff₀ hh₁, one_mul] at h2
  · have hh := augmented_compstat_core hF.swap hsh hh₁ hk₁ hh₂ hk₂ f₁ f₂ hs' hb hle
    refine ⟨?_, hh⟩
    have h1 : 1 ≤ h₂ / h₁ := by rw [le_div_iff₀ hh₁]; linarith
    have h2 : 1 ≤ k₂ / k₁ := le_trans h1 hle
    rwa [le_div_iff₀ hk₁, one_mul] at h2

/-- The strictness step: with `s_k' ≥ s_k`, `a' ≤ a`, the new steady state cannot keep `k`
unchanged while raising `h`. -/
theorem augmented_compstat_strict_core {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk a sk' a' k₁ h₁ h₂ : ℝ} (hsk : 0 < sk) (hk₁ : 0 < k₁) (hh₁ : 0 < h₁)
    (e₁ : sk * F k₁ h₁ 1 = a * k₁) (e₂ : sk' * F k₁ h₂ 1 = a' * k₁) (hs : sk ≤ sk')
    (ha : a' ≤ a) (hlt : h₁ < h₂) : False := by
  have hgt : F k₁ h₁ 1 < F k₁ h₂ 1 :=
    hF.monoH k₁ 1 hk₁ one_pos hh₁ (show (0 : ℝ) < h₂ by linarith) hlt
  have hF2 : 0 < F k₁ h₂ 1 := hF.pos k₁ h₂ 1 hk₁ (by linarith) one_pos
  linarith [mul_lt_mul_of_pos_left hgt hsk, mul_le_mul_of_nonneg_right hs hF2.le,
    mul_le_mul_of_nonneg_right ha hk₁.le]

/-- Acemoglu, Exercise 3.7, MS p. 127 (strict form): if `s_k, s_h` weakly rise and
`a = δ_k + g + n`, `b = δ_h + g + n` weakly fall, at least one strictly, then both
steady-state ratios strictly rise. -/
theorem exercise_3_7_strict {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b sk' sh' a' b' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hk₁ : 0 < k₁)
    (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂) (e₁ : sk * F k₁ h₁ 1 = a * k₁)
    (f₁ : sh * F k₁ h₁ 1 = b * h₁) (e₂ : sk' * F k₂ h₂ 1 = a' * k₂)
    (f₂ : sh' * F k₂ h₂ 1 = b' * h₂) (hs : sk ≤ sk') (hs' : sh ≤ sh') (ha : a' ≤ a)
    (hb : b' ≤ b) (hstrict : sk < sk' ∨ sh < sh' ∨ a' < a ∨ b' < b) : k₁ < k₂ ∧ h₁ < h₂ := by
  obtain ⟨hk, hh⟩ := exercise_3_7_monotone hF hsk hsh hk₁ hh₁ hk₂ hh₂ e₁ f₁ e₂ f₂ hs hs' ha hb
  have both : k₁ = k₂ → h₁ = h₂ → False := by
    rintro rfl rfl
    have hy : 0 < F k₁ h₁ 1 := hF.pos k₁ h₁ 1 hk₁ hh₁ one_pos
    rcases hstrict with h | h | h | h
    · nlinarith [mul_le_mul_of_nonneg_right ha hk₁.le]
    · nlinarith [mul_le_mul_of_nonneg_right hb hh₁.le]
    · nlinarith [mul_le_mul_of_nonneg_right hs hy.le]
    · nlinarith [mul_le_mul_of_nonneg_right hs' hy.le]
  refine ⟨lt_of_le_of_ne hk fun hkeq => ?_, lt_of_le_of_ne hh fun hheq => ?_⟩
  · rcases lt_or_eq_of_le hh with hlt | heq
    · subst hkeq
      exact augmented_compstat_strict_core hF hsk hk₁ hh₁ e₁ e₂ hs ha hlt
    · exact both hkeq heq
  · rcases lt_or_eq_of_le hk with hlt | heq
    · subst hheq
      exact augmented_compstat_strict_core hF.swap hsh hh₁ hk₁ f₁ f₂ hs' hb hlt
    · exact both heq hheq

/-- Acemoglu, Exercise 3.7, MS p. 127: a higher `s_k` raises both `k*` and `h*`. -/
theorem exercise_3_7_sk {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sk' sh δk δh g n k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hlt : sk < sk')
    (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk' δk g n k₂ h₂) (f₂ : equation_3_15 F sh δh g n k₂ h₂) :
    k₁ < k₂ ∧ h₁ < h₂ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  exact exercise_3_7_strict (a := δk + g + n) (b := δh + g + n) (a' := δk + g + n)
    (b' := δh + g + n) h1.monotoneCRS hsk hsh hk₁ hh₁ hk₂ hh₂ (by linarith) (by linarith)
    (by linarith) (by linarith) hlt.le le_rfl le_rfl le_rfl (Or.inl hlt)

/-- Acemoglu, Exercise 3.7, MS p. 127: a higher `s_h` raises both `k*` and `h*`. -/
theorem exercise_3_7_sh {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh sh' δk δh g n k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hlt : sh < sh')
    (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk δk g n k₂ h₂) (f₂ : equation_3_15 F sh' δh g n k₂ h₂) :
    k₁ < k₂ ∧ h₁ < h₂ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  exact exercise_3_7_strict (a := δk + g + n) (b := δh + g + n) (a' := δk + g + n)
    (b' := δh + g + n) h1.monotoneCRS hsk hsh hk₁ hh₁ hk₂ hh₂ (by linarith) (by linarith)
    (by linarith) (by linarith) le_rfl hlt.le le_rfl le_rfl (Or.inr (Or.inl hlt))

/-- Acemoglu, Exercise 3.7, MS p. 127: a higher population growth rate `n` lowers both `k*` and
`h*` (it raises both effective depreciation rates `δ_k + g + n` and `δ_h + g + n`). -/
theorem exercise_3_7_n {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n n' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hlt : n < n')
    (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk δk g n' k₂ h₂) (f₂ : equation_3_15 F sh δh g n' k₂ h₂) :
    k₂ < k₁ ∧ h₂ < h₁ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  exact exercise_3_7_strict (a := δk + g + n') (b := δh + g + n') (a' := δk + g + n)
    (b' := δh + g + n) h1.monotoneCRS hsk hsh hk₂ hh₂ hk₁ hh₁ (by linarith) (by linarith)
    (by linarith) (by linarith) le_rfl le_rfl (by linarith) (by linarith)
    (Or.inr (Or.inr (Or.inl (by linarith))))

/-! ### The laws of motion of `k` and `h` -/

/-- Acemoglu, MS p. 100: from `K̇ = s_k F(K, H, AL) − δ_k K`, `Ȧ/A = g` and `L̇/L = n`, the
effective ratio `k = K/(AL)` satisfies `k̇ = s_k f(k, h) − (δ_k + g + n) k` with
`f(k, h) = F(k, h, 1)` (constant returns). -/
theorem augmented_law_of_motion {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {K H A L : ℝ → ℝ} {sk δk g n t : ℝ} (hK : 0 < K t) (hH : 0 < H t) (hA : 0 < A t)
    (hL : 0 < L t) (dK : HasDerivAt K (sk * F (K t) (H t) (A t * L t) - δk * K t) t)
    (dA : HasDerivAt A (g * A t) t) (dL : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun s => K s / (A s * L s))
      (sk * F (K t / (A t * L t)) (H t / (A t * L t)) 1 - (δk + g + n) * (K t / (A t * L t)))
      t := by
  have hX : 0 < A t * L t := mul_pos hA hL
  have hc := hF.crs (A t * L t) (K t / (A t * L t)) (H t / (A t * L t)) 1 hX (by positivity)
    (by positivity) one_pos
  rw [mul_div_cancel₀ _ hX.ne', mul_div_cancel₀ _ hX.ne', mul_one] at hc
  refine (dK.div (dA.mul dL) hX.ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [hc]
  field_simp
  ring

/-- Acemoglu, MS p. 100: the same for `h = H/(AL)`:
`ḣ = s_h f(k, h) − (δ_h + g + n) h` (by the `K ↔ H` symmetry). -/
theorem augmented_law_of_motion_h {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {K H A L : ℝ → ℝ} {sh δh g n t : ℝ} (hK : 0 < K t) (hH : 0 < H t) (hA : 0 < A t)
    (hL : 0 < L t) (dH : HasDerivAt H (sh * F (K t) (H t) (A t * L t) - δh * H t) t)
    (dA : HasDerivAt A (g * A t) t) (dL : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun s => H s / (A s * L s))
      (sh * F (K t / (A t * L t)) (H t / (A t * L t)) 1 - (δh + g + n) * (H t / (A t * L t)))
      t :=
  augmented_law_of_motion (F := fun K H X => F H K X) hF.swap hH hK hA hL dH dA dL

end AugmentedSolow

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Global stability of the augmented Solow model (Acemoglu, Proposition 3.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, MS pp. 102–103 (Proposition 3.2)
and Exercise 3.6 (prove Proposition 3.2).

The system is `k̇ = s_k f(k, h) − a k`, `ḣ = s_h f(k, h) − b h` with `a = δ_k + g + n`,
`b = δ_h + g + n` (different depreciation rates allowed). The proof uses a Lyapunov function
of max type, `V = max(|log(k/k*)|, |log(h/h*)|)`: when `k/k*` is the larger ratio and exceeds
`e^ε`, constant returns and monotonicity give
`d/dt log k = s_k f(k,h)/k − a ≤ s_k F(k*, h*, e^{−ε})/k* − a < 0`, and symmetrically for `h`
and for the smaller ratio. No concavity and no Inada condition is needed; the argument works
for every `F` that is increasing in each input and has constant returns.

* `augmented_max_barrier`: a barrier (comparison) principle for `max(p, q)` of two
  differentiable functions, from Mathlib's
  `image_le_of_liminf_slope_right_lt_deriv_boundary'`.
* `augmented_path_pos`: solutions starting in `(0, ∞)²` stay there.
* `augmented_upper_barrier`, `augmented_lower_barrier`: exponential envelopes
  `max(log(k/k*), log(h/h*)) ≤ ε + R e^{−λt}` and the mirror bound.
* Proposition 3.2: `augmented_global_stability` (for `AugmentedMonotoneCRS F`), the book's form
  `proposition_3_2` (Assumption 1′, any steady state with `k*, h* > 0`), and
  `exercise_3_6`. The constant path at the steady state is a solution
  (`proposition_3_2_steady_path`).
* As printed ("any `k(0) > 0` and `h(0)`") the claim fails at `h(0) = 0`:
  `proposition_3_2_printed_false` (Cobb–Douglas, `h ≡ 0`, `k(t) = e^{−t/10}`).
-/

namespace Acemoglu.SolowData

open Set Filter Topology Real

section AugmentedStability

/-- A barrier principle for the maximum of two functions: if `max(p, q) ≤ B` at `0` and,
whenever one of `p, q` touches `B` from below while the other is `≤ B`, its derivative is
below `B'`, then `max(p, q) ≤ B` on `[0, T]`. -/
theorem augmented_max_barrier {p q p' q' B B' : ℝ → ℝ} {T : ℝ}
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (p' t) t) (hq : ∀ t ∈ Icc 0 T, HasDerivAt q (q' t) t)
    (hB : ∀ t ∈ Icc 0 T, HasDerivAt B (B' t) t) (h0 : max (p 0) (q 0) ≤ B 0)
    (hbp : ∀ t ∈ Ico 0 T, p t = B t → q t ≤ B t → p' t < B' t)
    (hbq : ∀ t ∈ Ico 0 T, q t = B t → p t ≤ B t → q' t < B' t) :
    ∀ t ∈ Icc 0 T, max (p t) (q t) ≤ B t := by
  have hslope : ∀ {φ : ℝ → ℝ} {d t : ℝ}, HasDerivAt φ d t → ∀ r, d < r →
      ∀ᶠ z in 𝓝[>] t, slope φ t z < r := by
    intro φ d t hφ r hr
    have := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono t fun z (hz : t < z) => (ne_of_gt hz : z ≠ t))
    exact this.eventually (gt_mem_nhds hr)
  set f' : ℝ → ℝ := fun t =>
    max (if q t ≤ p t then p' t else q' t) (if p t ≤ q t then q' t else p' t) with hf'
  refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => max (p t) (q t))
    (f' := f') (B' := B') ?_ ?_ h0 ?_ ?_ ?_
  · intro t ht
    have hc : ContinuousAt (fun t => max (p t) (q t)) t :=
      (hp t ht).continuousAt.max (hq t ht).continuousAt
    exact hc.continuousWithinAt
  · intro t ht r hr
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    refine Eventually.frequently ?_
    rcases lt_trichotomy (q t) (p t) with hlt | heq | hgt
    · have hfe : f' t = p' t := by simp [hf', hlt.le, not_le.mpr hlt]
      have hev : ∀ᶠ z in 𝓝[>] t, q z < p z := nhdsWithin_le_nhds
        ((hq t htI).continuousAt.eventually_lt (hp t htI).continuousAt hlt)
      filter_upwards [hev, hslope (hp t htI) r (hfe ▸ hr)] with z hz hz2
      rw [slope_def_field] at hz2 ⊢
      rwa [max_eq_left hz.le, max_eq_left hlt.le]
    · have hfe : f' t = max (p' t) (q' t) := by simp [hf', heq]
      rw [hfe, max_lt_iff] at hr
      filter_upwards [hslope (hp t htI) r hr.1, hslope (hq t htI) r hr.2,
        self_mem_nhdsWithin] with z hz1 hz2 hz3
      have hz3' : 0 < z - t := sub_pos.mpr hz3
      rw [slope_def_field, div_lt_iff₀ hz3'] at hz1 hz2 ⊢
      rw [heq] at hz2
      rw [max_eq_left heq.le, ← max_sub_sub_right]
      exact max_lt hz1 hz2
    · have hfe : f' t = q' t := by simp [hf', hgt.le, not_le.mpr hgt]
      have hev : ∀ᶠ z in 𝓝[>] t, p z < q z := nhdsWithin_le_nhds
        ((hp t htI).continuousAt.eventually_lt (hq t htI).continuousAt hgt)
      filter_upwards [hev, hslope (hq t htI) r (hfe ▸ hr)] with z hz hz2
      rw [slope_def_field] at hz2 ⊢
      rwa [max_eq_right hz.le, max_eq_right hgt.le]
  · intro t ht
    exact (hB t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  · intro t ht hft
    rcases lt_trichotomy (q t) (p t) with hlt | heq | hgt
    · have hfe : f' t = p' t := by simp [hf', hlt.le, not_le.mpr hlt]
      rw [max_eq_left hlt.le] at hft
      rw [hfe]
      exact hbp t ht hft (hft ▸ hlt.le)
    · have hfe : f' t = max (p' t) (q' t) := by simp [hf', heq]
      rw [max_eq_left heq.le] at hft
      rw [hfe, max_lt_iff]
      exact ⟨hbp t ht hft (heq ▸ hft).le, hbq t ht (heq ▸ hft) hft.le⟩
    · have hfe : f' t = q' t := by simp [hf', hgt.le, not_le.mpr hgt]
      rw [max_eq_right hgt.le] at hft
      rw [hfe]
      exact hbq t ht hft (hft ▸ hgt.le)

/-- Solutions of the augmented Solow system starting in `(0, ∞)²` stay in `(0, ∞)²`: the
functions `k(t) e^{at}` and `h(t) e^{bt}` cannot fall below `min(k(0), h(0))/2`, because at a
first touching both are positive and then `d/dt (k e^{at}) = s_k f(k, h) e^{at} > 0`. -/
theorem augmented_path_pos {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) {k h : ℝ → ℝ} (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) :
    ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t := by
  intro t ht
  set c := min (k 0) (h 0) with hc
  have hc0 : 0 < c := lt_min hk0 hh0
  have key := augmented_max_barrier (T := t) (p := fun s => -(k s * exp (a * s)))
    (q := fun s => -(h s * exp (b * s)))
    (p' := fun s => -(sk * F (k s) (h s) 1 * exp (a * s)))
    (q' := fun s => -(sh * F (k s) (h s) 1 * exp (b * s)))
    (B := fun _ => -(c / 2)) (B' := fun _ => 0)
    (fun s hsI => by
      have := ((hkd s hsI.1).mul (((hasDerivAt_id s).const_mul a).exp)).neg
      refine this.congr_deriv ?_
      simp only [id]
      ring)
    (fun s hsI => by
      have := ((hhd s hsI.1).mul (((hasDerivAt_id s).const_mul b).exp)).neg
      refine this.congr_deriv ?_
      simp only [id]
      ring)
    (fun s _ => hasDerivAt_const s _)
    (by
      simp only [mul_zero, exp_zero, mul_one, max_le_iff, neg_le_neg_iff]
      constructor <;> linarith [min_le_left (k 0) (h 0), min_le_right (k 0) (h 0)])
    (fun s _ hps hqs => by
      simp only [neg_inj, neg_le_neg_iff] at hps hqs
      have hks : 0 < k s := by
        have : 0 < k s * exp (a * s) := by rw [hps]; positivity
        exact pos_of_mul_pos_left this (exp_pos _).le
      have hhs : 0 < h s := by
        have : 0 < h s * exp (b * s) := by linarith
        exact pos_of_mul_pos_left this (exp_pos _).le
      have := hF.pos (k s) (h s) 1 hks hhs one_pos
      simp only [neg_lt_zero]
      positivity)
    (fun s _ hqs hps => by
      simp only [neg_inj, neg_le_neg_iff] at hps hqs
      have hhs : 0 < h s := by
        have : 0 < h s * exp (b * s) := by rw [hqs]; positivity
        exact pos_of_mul_pos_left this (exp_pos _).le
      have hks : 0 < k s := by
        have : 0 < k s * exp (a * s) := by linarith
        exact pos_of_mul_pos_left this (exp_pos _).le
      have := hF.pos (k s) (h s) 1 hks hhs one_pos
      simp only [neg_lt_zero]
      positivity)
    t ⟨ht, le_rfl⟩
  simp only [max_le_iff, neg_le_neg_iff] at key
  have h1 : 0 < k t * exp (a * t) := by linarith [key.1]
  have h2 : 0 < h t * exp (b * t) := by linarith [key.2]
  exact ⟨pos_of_mul_pos_left h1 (exp_pos _).le, pos_of_mul_pos_left h2 (exp_pos _).le⟩

/-- `k/k* = exp(log k − log k*)` for `k, k* > 0`. -/
theorem augmented_ratio_exp {k ks : ℝ} (hk : 0 < k) (hks : 0 < ks) :
    k / ks = exp (log k - log ks) := by
  rw [exp_sub, exp_log hk, exp_log hks]

/-- The upper exponential envelope: for every `ε > 0` there are `R` and `λ > 0` with
`max(log(k/k*), log(h/h*)) ≤ ε + R e^{−λt}` for all `t ≥ 0`. -/
theorem augmented_upper_barrier {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : sk * F ks hs 1 = a * ks) (f : sh * F ks hs 1 = b * hs) {k h : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) {ε : ℝ}
    (hε : 0 < ε) : ∃ R l : ℝ, 0 < l ∧ ∀ t, 0 ≤ t →
      max (log (k t) - log ks) (log (h t) - log hs) ≤ ε + R * exp (-(l * t)) := by
  set x : ℝ → ℝ := fun t => log (k t) - log ks with hx
  set y : ℝ → ℝ := fun t => log (h t) - log hs with hy
  set R := max (max (x 0) (y 0) - ε) 0 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hFe : F ks hs (exp (-ε)) < F ks hs 1 :=
    hF.monoX ks hs hks hhs (exp_pos _) (mem_Ioi.mpr one_pos) (exp_lt_one_iff.mpr (by linarith))
  set ηk := a - sk * F ks hs (exp (-ε)) / ks with hηk
  set ηh := b - sh * F ks hs (exp (-ε)) / hs with hηh
  have hηk0 : 0 < ηk := by
    have : sk * F ks hs (exp (-ε)) / ks < a := by
      rw [div_lt_iff₀ hks]; nlinarith
    linarith
  have hηh0 : 0 < ηh := by
    have : sh * F ks hs (exp (-ε)) / hs < b := by
      rw [div_lt_iff₀ hhs]; nlinarith
    linarith
  set η := min ηk ηh with hη
  have hη0 : 0 < η := lt_min hηk0 hηh0
  set l := η / (2 * R) with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R = η / 2 := by rw [hl]; field_simp
  refine ⟨R, l, hl0, fun t ht => ?_⟩
  have hB : ∀ s, HasDerivAt (fun s => ε + R * exp (-(l * s)))
      (R * (exp (-(l * s)) * -(l * 1))) s := fun s =>
    ((((hasDerivAt_id s).const_mul l).neg).exp.const_mul R).const_add ε
  have hBlow : ∀ s, 0 ≤ s → -η < R * (exp (-(l * s)) * -(l * 1)) := by
    intro s hs
    have h1 : exp (-(l * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < exp (-(l * s)) := exp_pos _
    nlinarith
  refine augmented_max_barrier (T := t) (p := x) (q := y)
    (p' := fun s => (sk * F (k s) (h s) 1 - a * k s) / k s)
    (q' := fun s => (sh * F (k s) (h s) 1 - b * h s) / h s)
    (B := fun s => ε + R * exp (-(l * s))) (B' := fun s => R * (exp (-(l * s)) * -(l * 1)))
    (fun s hsI => ((hkd s hsI.1).log (hpos s hsI.1).1.ne').sub_const _)
    (fun s hsI => ((hhd s hsI.1).log (hpos s hsI.1).2.ne').sub_const _)
    (fun s _ => hB s) ?_ ?_ ?_ t ⟨ht, le_rfl⟩
  · simp only [mul_zero, neg_zero, exp_zero, mul_one]
    have := le_max_left (max (x 0) (y 0) - ε) 0
    linarith
  · intro s hsI hxs hys
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hyx : y s ≤ x s := hxs ▸ hys
    have hxe : ε < x s := by
      rw [hxs]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : h s / hs ≤ k s / ks := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr hyx
    have hinv : ks / k s ≤ exp (-ε) := by
      rw [show ks / k s = exp (-(log (k s) - log ks)) by
        rw [exp_neg, ← augmented_ratio_exp hk hks, inv_div]]
      exact exp_le_exp.mpr (by simp only [hx] at hxe; linarith)
    have h1 := augmented_ratio_upper hF hk hh hks hhs hratio
    have h2 : F ks hs (ks / k s) ≤ F ks hs (exp (-ε)) :=
      (hF.monoX ks hs hks hhs).monotoneOn (show (0 : ℝ) < ks / k s by positivity) (exp_pos _)
        hinv
    have h3 : (sk * F (k s) (h s) 1 - a * k s) / k s = sk * (F (k s) (h s) 1 / k s) - a := by
      field_simp
    have h4 : sk * (F (k s) (h s) 1 / k s) ≤ sk * F ks hs (exp (-ε)) / ks := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hks.le)) hsk.le
    have := hBlow s hsI.1
    have := min_le_left ηk ηh
    rw [h3]
    linarith
  · intro s hsI hys hxs
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hxy : x s ≤ y s := hys ▸ hxs
    have hye : ε < y s := by
      rw [hys]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : k s / ks ≤ h s / hs := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr hxy
    have hinv : hs / h s ≤ exp (-ε) := by
      rw [show hs / h s = exp (-(log (h s) - log hs)) by
        rw [exp_neg, ← augmented_ratio_exp hh hhs, inv_div]]
      exact exp_le_exp.mpr (by simp only [hy] at hye; linarith)
    have h1 := augmented_ratio_upper hF.swap hh hk hhs hks hratio
    have h2 : F ks hs (hs / h s) ≤ F ks hs (exp (-ε)) :=
      (hF.monoX ks hs hks hhs).monotoneOn (show (0 : ℝ) < hs / h s by positivity) (exp_pos _)
        hinv
    have h3 : (sh * F (k s) (h s) 1 - b * h s) / h s = sh * (F (k s) (h s) 1 / h s) - b := by
      field_simp
    have h4 : sh * (F (k s) (h s) 1 / h s) ≤ sh * F ks hs (exp (-ε)) / hs := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hhs.le)) hsh.le
    have := hBlow s hsI.1
    have := min_le_right ηk ηh
    rw [h3]
    linarith

/-- The lower exponential envelope: for every `ε > 0` there are `R` and `λ > 0` with
`max(−log(k/k*), −log(h/h*)) ≤ ε + R e^{−λt}` for all `t ≥ 0`. -/
theorem augmented_lower_barrier {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : sk * F ks hs 1 = a * ks) (f : sh * F ks hs 1 = b * hs) {k h : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) {ε : ℝ}
    (hε : 0 < ε) : ∃ R l : ℝ, 0 < l ∧ ∀ t, 0 ≤ t →
      max (-(log (k t) - log ks)) (-(log (h t) - log hs)) ≤ ε + R * exp (-(l * t)) := by
  set x : ℝ → ℝ := fun t => -(log (k t) - log ks) with hx
  set y : ℝ → ℝ := fun t => -(log (h t) - log hs) with hy
  set R := max (max (x 0) (y 0) - ε) 0 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hFe : F ks hs 1 < F ks hs (exp ε) :=
    hF.monoX ks hs hks hhs (mem_Ioi.mpr one_pos) (exp_pos _) (one_lt_exp_iff.mpr hε)
  set ηk := sk * F ks hs (exp ε) / ks - a with hηk
  set ηh := sh * F ks hs (exp ε) / hs - b with hηh
  have hηk0 : 0 < ηk := by
    have : a < sk * F ks hs (exp ε) / ks := by
      rw [lt_div_iff₀ hks]; nlinarith
    linarith
  have hηh0 : 0 < ηh := by
    have : b < sh * F ks hs (exp ε) / hs := by
      rw [lt_div_iff₀ hhs]; nlinarith
    linarith
  set η := min ηk ηh with hη
  have hη0 : 0 < η := lt_min hηk0 hηh0
  set l := η / (2 * R) with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R = η / 2 := by rw [hl]; field_simp
  refine ⟨R, l, hl0, fun t ht => ?_⟩
  have hB : ∀ s, HasDerivAt (fun s => ε + R * exp (-(l * s)))
      (R * (exp (-(l * s)) * -(l * 1))) s := fun s =>
    ((((hasDerivAt_id s).const_mul l).neg).exp.const_mul R).const_add ε
  have hBlow : ∀ s, 0 ≤ s → -η < R * (exp (-(l * s)) * -(l * 1)) := by
    intro s hs
    have h1 : exp (-(l * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < exp (-(l * s)) := exp_pos _
    nlinarith
  refine augmented_max_barrier (T := t) (p := x) (q := y)
    (p' := fun s => -((sk * F (k s) (h s) 1 - a * k s) / k s))
    (q' := fun s => -((sh * F (k s) (h s) 1 - b * h s) / h s))
    (B := fun s => ε + R * exp (-(l * s))) (B' := fun s => R * (exp (-(l * s)) * -(l * 1)))
    (fun s hsI => (((hkd s hsI.1).log (hpos s hsI.1).1.ne').sub_const _).neg)
    (fun s hsI => (((hhd s hsI.1).log (hpos s hsI.1).2.ne').sub_const _).neg)
    (fun s _ => hB s) ?_ ?_ ?_ t ⟨ht, le_rfl⟩
  · simp only [mul_zero, neg_zero, exp_zero, mul_one]
    have := le_max_left (max (x 0) (y 0) - ε) 0
    linarith
  · intro s hsI hxs hys
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hyx : y s ≤ x s := hxs ▸ hys
    have hxe : ε < x s := by
      rw [hxs]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : k s / ks ≤ h s / hs := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr (by simp only [hx, hy] at hyx; linarith)
    have hinv : exp ε ≤ ks / k s := by
      rw [show ks / k s = exp (-(log (k s) - log ks)) by
        rw [exp_neg, ← augmented_ratio_exp hk hks, inv_div]]
      exact exp_le_exp.mpr hxe.le
    have h1 := augmented_ratio_lower hF hk hh hks hhs hratio
    have h2 : F ks hs (exp ε) ≤ F ks hs (ks / k s) :=
      (hF.monoX ks hs hks hhs).monotoneOn (exp_pos _) (show (0 : ℝ) < ks / k s by positivity)
        hinv
    have h3 : (sk * F (k s) (h s) 1 - a * k s) / k s = sk * (F (k s) (h s) 1 / k s) - a := by
      field_simp
    have h4 : sk * F ks hs (exp ε) / ks ≤ sk * (F (k s) (h s) 1 / k s) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h2 hks.le).trans h1) hsk.le
    have := hBlow s hsI.1
    have := min_le_left ηk ηh
    rw [h3]
    linarith
  · intro s hsI hys hxs
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hxy : x s ≤ y s := hys ▸ hxs
    have hye : ε < y s := by
      rw [hys]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : h s / hs ≤ k s / ks := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr (by simp only [hx, hy] at hxy; linarith)
    have hinv : exp ε ≤ hs / h s := by
      rw [show hs / h s = exp (-(log (h s) - log hs)) by
        rw [exp_neg, ← augmented_ratio_exp hh hhs, inv_div]]
      exact exp_le_exp.mpr hye.le
    have h1 := augmented_ratio_lower hF.swap hh hk hhs hks hratio
    have h2 : F ks hs (exp ε) ≤ F ks hs (hs / h s) :=
      (hF.monoX ks hs hks hhs).monotoneOn (exp_pos _) (show (0 : ℝ) < hs / h s by positivity)
        hinv
    have h3 : (sh * F (k s) (h s) 1 - b * h s) / h s = sh * (F (k s) (h s) 1 / h s) - b := by
      field_simp
    have h4 : sh * F ks hs (exp ε) / hs ≤ sh * (F (k s) (h s) 1 / h s) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h2 hhs.le).trans h1) hsh.le
    have := hBlow s hsI.1
    have := min_le_right ηk ηh
    rw [h3]
    linarith

/-- Global stability of the augmented Solow system (the core of Proposition 3.2): for every `F`
increasing in each input with constant returns, every solution starting in `(0, ∞)²`
converges to the steady state `(k*, h*)`. -/
theorem augmented_global_stability {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : sk * F ks hs 1 = a * ks) (f : sh * F ks hs 1 = b * hs) {k h : ℝ → ℝ}
    (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) :
    Tendsto k atTop (𝓝 ks) ∧ Tendsto h atTop (𝓝 hs) := by
  have hpos := augmented_path_pos hF hsk hsh hk0 hh0 hkd hhd
  have hlim : ∀ R l : ℝ, 0 < l → Tendsto (fun t => R * exp (-(l * t))) atTop (𝓝 0) := by
    intro R l hl
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)).const_mul R
    simpa using this
  have hup := fun {ε : ℝ} (hε : 0 < ε) =>
    augmented_upper_barrier hF hsk hsh hks hhs e f hpos hkd hhd hε
  have hlow := fun {ε : ℝ} (hε : 0 < ε) =>
    augmented_lower_barrier hF hsk hsh hks hhs e f hpos hkd hhd hε
  have hx : Tendsto (fun t => log (k t) - log ks) atTop (𝓝 0) ∧
      Tendsto (fun t => log (h t) - log hs) atTop (𝓝 0) := by
    constructor
    · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨R, l, hl, hb⟩ := hlow (ε := -c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < -c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_left _ _).trans (hb t ht0)
        linarith
      · obtain ⟨R, l, hl, hb⟩ := hup (ε := c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_left _ _).trans (hb t ht0)
        linarith
    · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨R, l, hl, hb⟩ := hlow (ε := -c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < -c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_right _ _).trans (hb t ht0)
        linarith
      · obtain ⟨R, l, hl, hb⟩ := hup (ε := c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_right _ _).trans (hb t ht0)
        linarith
  have hconv : ∀ {z : ℝ → ℝ} {zs : ℝ}, 0 < zs → (∀ t, 0 ≤ t → 0 < z t) →
      Tendsto (fun t => log (z t) - log zs) atTop (𝓝 0) → Tendsto z atTop (𝓝 zs) := by
    intro z zs hzs hz hzl
    have := ((continuous_exp.tendsto 0).comp hzl).const_mul zs
    rw [exp_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp, exp_sub, exp_log (hz t ht), exp_log hzs]
    field_simp
  exact ⟨hconv hks (fun t ht => (hpos t ht).1) hx.1, hconv hhs (fun t ht => (hpos t ht).2) hx.2⟩

/-- Acemoglu, Proposition 3.2, MS p. 102: under Assumption 1′, the steady state `(k*, h*)` of
the augmented Solow model (with `k*, h* > 0`; unique by `proposition_3_1_unique`) is globally
stable: every solution with `k(0) > 0` and `h(0) > 0` converges to it. (Assumption 2′ is not
needed; `h(0) > 0` is: `proposition_3_2_printed_false`.) -/
theorem proposition_3_2 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : equation_3_14 F sk δk g n ks hs) (f : equation_3_15 F sh δh g n ks hs) {k h : ℝ → ℝ}
    (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - (δk + g + n) * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - (δh + g + n) * h t) t) :
    Tendsto (fun t => (k t, h t)) atTop (𝓝 (ks, hs)) := by
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  obtain ⟨hk, hh⟩ := augmented_global_stability h1.monotoneCRS hsk hsh hks hhs (by linarith)
    (by linarith) hk0 hh0 hkd hhd
  exact hk.prodMk_nhds hh

/-- Acemoglu, Exercise 3.6, MS p. 127: prove Proposition 3.2 (see `proposition_3_2`). -/
theorem exercise_3_6 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : equation_3_14 F sk δk g n ks hs) (f : equation_3_15 F sh δh g n ks hs) {k h : ℝ → ℝ}
    (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - (δk + g + n) * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - (δh + g + n) * h t) t) :
    Tendsto (fun t => (k t, h t)) atTop (𝓝 (ks, hs)) :=
  proposition_3_2 h1 hsk hsh hks hhs e f hk0 hh0 hkd hhd

/-- The constant path at a steady state solves the augmented Solow system (so the solution
hypotheses of `proposition_3_2` are satisfiable). -/
theorem proposition_3_2_steady_path {F : ℝ → ℝ → ℝ → ℝ} {sk sh δk δh g n ks hs : ℝ}
    (e : equation_3_14 F sk δk g n ks hs) (f : equation_3_15 F sh δh g n ks hs) (t : ℝ) :
    HasDerivAt (fun _ => ks) (sk * F ks hs 1 - (δk + g + n) * ks) t ∧
      HasDerivAt (fun _ => hs) (sh * F ks hs 1 - (δh + g + n) * hs) t := by
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  rw [e, f]
  exact ⟨hasDerivAt_const t ks, hasDerivAt_const t hs⟩

/-- Acemoglu, Proposition 3.2, MS p. 102, as printed ("starting with any `k(0) > 0` and
`h(0)`"), fails at `h(0) = 0`: for Cobb–Douglas `k^{1/3} h^{1/3}` with `s_k = s_h = 1/2`,
`δ_k = δ_h = 1/10`, `g = n = 0`, the path `k(t) = e^{−t/10}`, `h ≡ 0` solves the system with
`k(0) > 0`, so no point with `h* > 0` attracts every solution with `k(0) > 0`, `h(0) ≥ 0`. -/
theorem proposition_3_2_printed_false :
    ¬ ∃ ks hs : ℝ, 0 < hs ∧ ∀ k h : ℝ → ℝ, 0 < k 0 → 0 ≤ h 0 →
      (∀ t, 0 ≤ t → HasDerivAt k
        (1 / 2 * augmentedCD (1 / 3) (1 / 3) (k t) (h t) 1 - (1 / 10 + 0 + 0) * k t) t) →
      (∀ t, 0 ≤ t → HasDerivAt h
        (1 / 2 * augmentedCD (1 / 3) (1 / 3) (k t) (h t) 1 - (1 / 10 + 0 + 0) * h t) t) →
      Tendsto (fun t => (k t, h t)) atTop (𝓝 (ks, hs)) := by
  rintro ⟨ks, hs, hhs, H⟩
  have hz : ∀ x : ℝ, augmentedCD (1 / 3) (1 / 3) x 0 1 = 0 := fun x => by
    simp [augmentedCD]
  have hT := H (fun t => exp (-(1 / 10) * t)) (fun _ => 0) (exp_pos _) le_rfl
    (fun t _ => by
      rw [hz]
      have := ((hasDerivAt_id t).const_mul (-(1 / 10) : ℝ)).exp
      refine this.congr_deriv ?_
      simp only [id]
      ring)
    (fun t _ => by
      rw [hz]
      exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring))
  have h2 := (continuous_snd.tendsto _).comp hT
  have : (0 : ℝ) = hs := tendsto_nhds_unique tendsto_const_nhds h2
  exact hhs.ne this

end AugmentedStability

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The augmented Solow model with Cobb–Douglas technology (Acemoglu, Example 3.2, §3.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, Example 3.2 (MS pp. 103–104) and
the Mankiw–Romer–Weil algebra of §3.4 (MS pp. 104–110).

With `F = K^α H^β (AL)^{1−α−β}` (`augmentedCD α β`), write `σ_k = s_k/(n + g + δ_k)`,
`σ_h = s_h/(n + g + δ_h)` and `D = 1 − α − β`.

* (3.19): `cdSteadyK`, `cdSteadyH` and `equation_3_19` (they solve (3.14)–(3.15) and are the only
  positive steady state).
* (3.20): steady-state output per effective worker is `σ_k^{α/D} σ_h^{β/D}`: `equation_3_20`.
  The printed exponents are swapped (`σ_k^{β/D} σ_h^{α/D}`): `equation_3_20_printed_false`.
  Higher saving in either form raises `k*` and `h*`: `example_3_2_comparative_statics`.
* The text's "nests the basic Solow model when `α = 0`" (MS pp. 105, 107) should read `β = 0`:
  `section_3_4_nesting`, `section_3_4_nesting_printed_false`.
* (3.21)–(3.23): `equation_3_21`, `equation_3_22`, `equation_3_23`, and the restricted
  regression with `β = 0`: `section_3_4_basic_regression`.
* Implied shares: `section_3_4_implied_alpha` (`α = c/(1+c)` from `c = α/(1−α)`),
  `section_3_4_implied_alpha_beta`; the number `1.42 ↦ 0.587`: `section_3_4_implied_alpha_value`
  (the text's "around 2/3" is off; Table 3.1's `.59` is right).
* The schooling calculation on MS p. 110 multiplies `ln 12 − ln 0.4` by the `ln s_h` coefficient
  `0.66`, which in (3.23) is `β/(1−α−β)`, not the printed `α/(1−α−β)`:
  `section_3_4_schooling_coefficient`, `section_3_4_schooling_coefficient_printed_false`.
* Numerical claims of MS pp. 110–112: `section_3_4_log_gap` (`0.66 ln 30 ≈ 2.24`),
  `section_3_4_income_ratio` (`e^{2.24} − 1 ≈ 8.39`, text `≈ 8.5`), `section_3_4_mincer_ratio`
  (`e^{1.2} ≈ 3.3`, `e^{0.72} ≈ 2.05`).
-/

namespace Acemoglu.SolowData

open Set Filter Topology Real

section AugmentedCobbDouglas

/-- Acemoglu, (3.19), MS p. 104: `k* = (σ_k^{1−β} σ_h^β)^{1/(1−α−β)}`. -/
noncomputable def cdSteadyK (α β σk σh : ℝ) : ℝ := (σk ^ (1 - β) * σh ^ β) ^ (1 / (1 - α - β))

/-- Acemoglu, (3.19), MS p. 104: `h* = (σ_k^α σ_h^{1−α})^{1/(1−α−β)}`. -/
noncomputable def cdSteadyH (α β σk σh : ℝ) : ℝ := (σk ^ α * σh ^ (1 - α)) ^ (1 / (1 - α - β))

theorem cdSteadyK_pos {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    0 < cdSteadyK α β σk σh := by unfold cdSteadyK; positivity

theorem cdSteadyH_pos {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    0 < cdSteadyH α β σk σh := by unfold cdSteadyH; positivity

theorem cdSteadyK_log {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    log (cdSteadyK α β σk σh) = ((1 - β) * log σk + β * log σh) / (1 - α - β) := by
  unfold cdSteadyK
  rw [log_rpow (by positivity), log_mul (by positivity) (by positivity), log_rpow hk, log_rpow hh]
  ring

theorem cdSteadyH_log {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    log (cdSteadyH α β σk σh) = (α * log σk + (1 - α) * log σh) / (1 - α - β) := by
  unfold cdSteadyH
  rw [log_rpow (by positivity), log_mul (by positivity) (by positivity), log_rpow hk, log_rpow hh]
  ring

/-- Equality of positive reals from equality of logarithms. -/
theorem augmentedCD_eq_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log x = log y) : x = y :=
  log_injOn_pos (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h

/-- Acemoglu, (3.19), MS p. 104: with Cobb–Douglas technology the pair `(k*, h*)` of (3.19)
solves (3.14)–(3.15), and it is the only steady state with `k, h > 0`. -/
theorem equation_3_19 {α β sk sh δk δh g n : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n) (hb : 0 < δh + g + n) :
    let ks := cdSteadyK α β (sk / (δk + g + n)) (sh / (δh + g + n))
    let hs := cdSteadyH α β (sk / (δk + g + n)) (sh / (δh + g + n))
    0 < ks ∧ 0 < hs ∧ equation_3_14 (augmentedCD α β) sk δk g n ks hs ∧
      equation_3_15 (augmentedCD α β) sh δh g n ks hs ∧
      ∀ k h, 0 < k → 0 < h → equation_3_14 (augmentedCD α β) sk δk g n k h →
        equation_3_15 (augmentedCD α β) sh δh g n k h → k = ks ∧ h = hs := by
  intro ks hs
  set a := δk + g + n
  set b := δh + g + n
  have hσk : 0 < sk / a := div_pos hsk ha
  have hσh : 0 < sh / b := div_pos hsh hb
  have hD : (1 - α - β) ≠ 0 := by linarith
  have hks : 0 < ks := cdSteadyK_pos hσk hσh
  have hhs : 0 < hs := cdSteadyH_pos hσk hσh
  have lk := cdSteadyK_log (α := α) (β := β) hσk hσh
  have lh := cdSteadyH_log (α := α) (β := β) hσk hσh
  have k1 : ks ^ α * hs ^ β * (sk / a) = ks := by
    refine augmentedCD_eq_of_log (by positivity) hks ?_
    rw [log_mul (by positivity) hσk.ne', log_mul (by positivity) (by positivity),
      log_rpow hks, log_rpow hhs, lk, lh]
    field_simp
    ring
  have h1 : ks ^ α * hs ^ β * (sh / b) = hs := by
    refine augmentedCD_eq_of_log (by positivity) hhs ?_
    rw [log_mul (by positivity) hσh.ne', log_mul (by positivity) (by positivity),
      log_rpow hks, log_rpow hhs, lk, lh]
    field_simp
    ring
  have e : equation_3_14 (augmentedCD α β) sk δk g n ks hs := by
    unfold equation_3_14 augmentedCD
    rw [one_rpow, mul_one]
    have : sk * (ks ^ α * hs ^ β) = a * (ks ^ α * hs ^ β * (sk / a)) := by field_simp
    rw [this, k1]
    ring
  have f : equation_3_15 (augmentedCD α β) sh δh g n ks hs := by
    unfold equation_3_15 augmentedCD
    rw [one_rpow, mul_one]
    have : sh * (ks ^ α * hs ^ β) = b * (ks ^ α * hs ^ β * (sh / b)) := by field_simp
    rw [this, h1]
    ring
  refine ⟨hks, hhs, e, f, fun k h hk _ ek fk => ?_⟩
  exact proposition_3_1_unique (example_3_2_assumption_1_prime hα hβ hαβ).monotoneCRS hsk hsh
    ha hb hk hks ek fk e f

/-- Acemoglu, (3.20), MS p. 104, corrected: steady-state output per effective worker is
`ŷ* = σ_k^{α/(1−α−β)} σ_h^{β/(1−α−β)}`. -/
theorem equation_3_20 {α β σk σh : ℝ} (hαβ : α + β < 1) (hk : 0 < σk) (hh : 0 < σh) :
    augmentedCD α β (cdSteadyK α β σk σh) (cdSteadyH α β σk σh) 1 =
      σk ^ (α / (1 - α - β)) * σh ^ (β / (1 - α - β)) := by
  have hD : (1 - α - β) ≠ 0 := by linarith
  have hks := cdSteadyK_pos (α := α) (β := β) hk hh
  have hhs := cdSteadyH_pos (α := α) (β := β) hk hh
  unfold augmentedCD
  rw [one_rpow, mul_one]
  refine augmentedCD_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hks, log_rpow hhs, log_rpow hk, log_rpow hh, cdSteadyK_log hk hh, cdSteadyH_log hk hh]
  field_simp
  ring

/-- Acemoglu, (3.20), MS p. 104, is false as printed: the exponents of `σ_k` and `σ_h` are
swapped. With `α = 1/2`, `β = 1/4`, `s_k = 1/5`, `s_h = 1/10`, `δ_k = δ_h = 1/10`, `g = n = 0`
(so `σ_k = 2`, `σ_h = 1`), steady-state output is `2² = 4`, while the printed formula gives
`2¹ = 2`. (The book's gloss "the larger is `β`, the more important is `s_k`" inherits the
swap; (3.21)–(3.22) use the correct exponents.) -/
theorem equation_3_20_printed_false :
    ¬ ∀ α β sk sh δk δh g n : ℝ, 0 < α → 0 < β → α + β < 1 → 0 < sk → 0 < sh →
      0 < δk + g + n → 0 < δh + g + n →
      augmentedCD α β (cdSteadyK α β (sk / (δk + g + n)) (sh / (δh + g + n)))
          (cdSteadyH α β (sk / (δk + g + n)) (sh / (δh + g + n))) 1 =
        (sk / (n + g + δk)) ^ (β / (1 - α - β)) * (sh / (n + g + δh)) ^ (α / (1 - α - β)) := by
  intro H
  have h := H (1 / 2) (1 / 4) (1 / 5) (1 / 10) (1 / 10) (1 / 10) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equation_3_20 (by norm_num) (by norm_num) (by norm_num)] at h
  have e1 : (1 / 5 : ℝ) / (1 / 10 + 0 + 0) = 2 := by norm_num
  have e2 : (1 / 10 : ℝ) / (1 / 10 + 0 + 0) = 1 := by norm_num
  have e3 : (1 / 5 : ℝ) / (0 + 0 + 1 / 10) = 2 := by norm_num
  have e4 : (1 / 10 : ℝ) / (0 + 0 + 1 / 10) = 1 := by norm_num
  have e5 : (1 / 2 : ℝ) / (1 - 1 / 2 - 1 / 4) = 2 := by norm_num
  have e6 : (1 / 4 : ℝ) / (1 - 1 / 2 - 1 / 4) = 1 := by norm_num
  rw [e1, e2, e3, e4, e5, e6, one_rpow, one_rpow, rpow_one, mul_one, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at h
  norm_num at h

/-- Acemoglu, Example 3.2, MS p. 104: a higher saving rate in either form of capital raises
both `k*` and `h*` (from `exercise_3_7_sk`, `exercise_3_7_sh`). -/
theorem example_3_2_comparative_statics {α β sk sk' sh δk δh g n : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hsk : 0 < sk) (hsh : 0 < sh) (hlt : sk < sk') (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) :
    cdSteadyK α β (sk / (δk + g + n)) (sh / (δh + g + n)) <
        cdSteadyK α β (sk' / (δk + g + n)) (sh / (δh + g + n)) ∧
      cdSteadyH α β (sk / (δk + g + n)) (sh / (δh + g + n)) <
        cdSteadyH α β (sk' / (δk + g + n)) (sh / (δh + g + n)) := by
  obtain ⟨hk1, hh1, e1, f1, _⟩ := equation_3_19 hα hβ hαβ hsk hsh ha hb
  obtain ⟨hk2, hh2, e2, f2, _⟩ := equation_3_19 hα hβ hαβ (hsk.trans hlt) hsh ha hb
  obtain ⟨r1, r2⟩ := exercise_3_7_sk (example_3_2_assumption_1_prime hα hβ hαβ) hsk hsh hlt
    hk1 hh1 hk2 hh2 e1 f1 e2 f2
  exact ⟨r1, r2⟩

/-- Acemoglu, MS p. 105: the augmented production function nests the basic Solow model
(Cobb–Douglas in `K` and `AL` only) when `β = 0`. -/
theorem section_3_4_nesting (α K H X : ℝ) : augmentedCD α 0 K H X = K ^ α * X ^ (1 - α) := by
  simp [augmentedCD]

/-- Acemoglu, MS pp. 105 and 107, as printed ("nests the basic Solow model ... when `α = 0`",
"imposing `α = 0`"): with `α = 0` output still depends on human capital (`1 ≠ 2^β`), so the
restriction meant is `β = 0` (`section_3_4_nesting`), as the displayed regression confirms. -/
theorem section_3_4_nesting_printed_false {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ K H H' X : ℝ, augmentedCD 0 β K H X = augmentedCD 0 β K H' X := by
  intro h
  have h1 := h 1 1 2 1
  simp only [augmentedCD, one_rpow, one_mul, mul_one] at h1
  have : (1 : ℝ) < 2 ^ β := one_lt_rpow (by norm_num) hβ
  linarith

/-- Acemoglu, (3.21), MS p. 105: on the balanced growth path, income per capita is
`y* = Y/L = A · σ_k^{α/(1−α−β)} σ_h^{β/(1−α−β)}`. -/
theorem equation_3_21 {α β σk σh A L Y : ℝ} (hαβ : α + β < 1) (hk : 0 < σk) (hh : 0 < σh)
    (hA : 0 < A) (hL : 0 < L)
    (hY : Y / (A * L) = augmentedCD α β (cdSteadyK α β σk σh) (cdSteadyH α β σk σh) 1) :
    Y / L = A * (σk ^ (α / (1 - α - β)) * σh ^ (β / (1 - α - β))) := by
  rw [← equation_3_20 hαβ hk hh, ← hY]
  field_simp

/-- Acemoglu, (3.22), MS p. 106: with common technology growth `A(t) = Ā e^{gt}`,
`ln y* = ln Ā + g t + (α/(1−α−β)) ln σ_k + (β/(1−α−β)) ln σ_h`. -/
theorem equation_3_22 {α β σk σh Abar g t : ℝ} (hk : 0 < σk) (hh : 0 < σh) (hA : 0 < Abar) :
    log (Abar * exp (g * t) * (σk ^ (α / (1 - α - β)) * σh ^ (β / (1 - α - β)))) =
      log Abar + g * t + α / (1 - α - β) * log σk + β / (1 - α - β) * log σh := by
  rw [log_mul (by positivity) (by positivity), log_mul hA.ne' (exp_pos _).ne', log_exp,
    log_mul (by positivity) (by positivity), log_rpow hk, log_rpow hh]
  ring

/-- Acemoglu, (3.23), MS p. 108: separating `ln s` from `ln(n + g + δ)`, the right-hand side of
(3.22) has coefficients `±α/(1−α−β)` on `ln s_k, ln(n+g+δ_k)` and `±β/(1−α−β)` on
`ln s_h, ln(n+g+δ_h)`. -/
theorem equation_3_23 {α β sk sh ak ah : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hak : 0 < ak)
    (hah : 0 < ah) :
    α / (1 - α - β) * log (sk / ak) + β / (1 - α - β) * log (sh / ah) =
      α / (1 - α - β) * log sk - α / (1 - α - β) * log ak + β / (1 - α - β) * log sh -
        β / (1 - α - β) * log ah := by
  rw [log_div hsk.ne' hak.ne', log_div hsh.ne' hah.ne']
  ring

/-- Acemoglu, MS p. 107: the basic-Solow regression is (3.22)–(3.23) with `β = 0`: the
coefficients on `ln s_k` and `ln(n + g + δ_k)` are `±α/(1−α)`. -/
theorem section_3_4_basic_regression (α : ℝ) :
    α / (1 - α - 0) = α / (1 - α) ∧ (0 : ℝ) / (1 - α - 0) = 0 := by
  simp

/-- Acemoglu, MS p. 107 and Table 3.1: from the coefficient `c = α/(1−α)` the implied share is
`α = c/(1 + c)`. -/
theorem section_3_4_implied_alpha {α c : ℝ} (hα : α < 1) (hc : c = α / (1 - α)) :
    α = c / (1 + c) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  rw [hc]
  field_simp
  ring

/-- Acemoglu, MS p. 108 and Table 3.2: from `c_k = α/(1−α−β)` and `c_h = β/(1−α−β)`,
`α = c_k/(1 + c_k + c_h)` and `β = c_h/(1 + c_k + c_h)`. -/
theorem section_3_4_implied_alpha_beta {α β ck ch : ℝ} (hαβ : α + β < 1)
    (hk : ck = α / (1 - α - β)) (hh : ch = β / (1 - α - β)) :
    α = ck / (1 + ck + ch) ∧ β = ch / (1 + ck + ch) := by
  have h1 : (1 - α - β) ≠ 0 := by linarith
  have h2 : 1 + ck + ch = 1 / (1 - α - β) := by rw [hk, hh]; field_simp; ring
  constructor
  · rw [h2, hk]; field_simp
  · rw [h2, hh]; field_simp

/-- Acemoglu, MS p. 107: the coefficient `1.42` gives `α = 1.42/2.42 ≈ 0.587` (Table 3.1's
`.59`), not the text's "around 2/3" (which would need a coefficient of `2`). -/
theorem section_3_4_implied_alpha_value :
    (0.58 : ℝ) < 1.42 / (1 + 1.42) ∧ (1.42 : ℝ) / (1 + 1.42) < 0.59 ∧
      (2 / 3 : ℝ) - 1.42 / (1 + 1.42) > 0.07 := by
  norm_num

/-- Acemoglu, (3.23) and MS p. 110: the effect on `ln y*` of `ln s_h` is `β/(1−α−β)`; with the
implied `α = 0.30`, `β = 0.28` of Table 3.2 this is about `0.67`, the `0.66` used in the text. -/
theorem section_3_4_schooling_coefficient {α β sk sh ak ah : ℝ} (hah : 0 < ah) :
    HasDerivAt (fun ls => α / (1 - α - β) * log (sk / ak) + β / (1 - α - β) * log (exp ls / ah))
      (β / (1 - α - β)) (log sh) ∧
      (0.66 : ℝ) < 0.28 / (1 - 0.30 - 0.28) ∧ (0.28 : ℝ) / (1 - 0.30 - 0.28) < 0.67 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have he : ∀ ls, log (exp ls / ah) = ls - log ah := fun ls => by
    rw [log_div (exp_pos _).ne' hah.ne', log_exp]
  simp only [he]
  have := (((hasDerivAt_id (log sh)).sub_const (log ah)).const_mul (β / (1 - α - β))).const_add
    (α / (1 - α - β) * log (sk / ak))
  simpa using this

/-- Acemoglu, MS p. 110, as printed: the text writes the schooling coefficient as
`α/(1−α−β)`; at the implied `α = 0.30`, `β = 0.28` this is about `0.71`, not the `0.66` used. -/
theorem section_3_4_schooling_coefficient_printed_false :
    (0.30 : ℝ) / (1 - 0.30 - 0.28) ≠ 0.66 ∧ (0.71 : ℝ) < 0.30 / (1 - 0.30 - 0.28) := by
  norm_num

/-! ### Numerical claims of MS pp. 110–112 -/

/-- A lower bound for `exp x` from `n x = m` and Mathlib's `e > 2.7182818283`. -/
theorem augmented_exp_gt {x lo : ℝ} (n m : ℕ) (hx : (n : ℝ) * x = m)
    (h : lo ^ n < 2.7182818283 ^ m) : lo < exp x := by
  have h1 : exp x ^ n = exp 1 ^ m := by rw [← exp_nat_mul, hx, ← exp_nat_mul, mul_one]
  have h2 : (2.7182818283 : ℝ) ^ m ≤ exp 1 ^ m :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le m
  exact lt_of_pow_lt_pow_left₀ n (exp_pos x).le (by rw [h1]; linarith)

/-- An upper bound for `exp x` from `n x = m` and Mathlib's `e < 2.7182818286`. -/
theorem augmented_exp_lt {x hi : ℝ} (n m : ℕ) (hx : (n : ℝ) * x = m) (hhi : 0 ≤ hi)
    (h : 2.7182818286 ^ m < hi ^ n) : exp x < hi := by
  have h1 : exp x ^ n = exp 1 ^ m := by rw [← exp_nat_mul, hx, ← exp_nat_mul, mul_one]
  have h2 : exp 1 ^ m ≤ (2.7182818286 : ℝ) ^ m :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le m
  exact lt_of_pow_lt_pow_left₀ n hhi (by rw [h1]; linarith)

/-- Acemoglu, MS p. 110: the predicted log income gap `0.66 (ln 12 − ln 0.4)` lies in
`(2.244, 2.26)` (the text's `≈ 2.24`). -/
theorem section_3_4_log_gap :
    (2.244 : ℝ) < 0.66 * (log 12 - log 0.4) ∧ 0.66 * (log 12 - log 0.4) < (2.26 : ℝ) := by
  have hl : log 12 - log 0.4 = log 30 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have h1 : (3.4 : ℝ) < log 30 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact augmented_exp_lt 5 17 (by norm_num) (by norm_num) (by norm_num)
  have h2 : log 30 < (3.42 : ℝ) := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    exact augmented_exp_gt 50 171 (by norm_num) (by norm_num)
  rw [hl]
  constructor <;> linarith

/-- Acemoglu, MS p. 110: `exp(2.24) − 1` lies in `(8.39, 8.4)` (the text says `≈ 8.5`). -/
theorem section_3_4_income_ratio : (8.39 : ℝ) < exp 2.24 - 1 ∧ exp 2.24 - 1 < 8.4 := by
  have h1 : (9.39 : ℝ) < exp 2.24 := augmented_exp_gt 25 56 (by norm_num) (by norm_num)
  have h2 : exp 2.24 < (9.4 : ℝ) := augmented_exp_lt 25 56 (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Acemoglu, MS p. 112: twelve more years of schooling multiply human capital by
`exp(0.10 × 12) ∈ (3.3, 3.33)` or `exp(0.06 × 12) ∈ (2.05, 2.06)` (the text's `≃ 3.3`,
`≃ 2.05`). -/
theorem section_3_4_mincer_ratio :
    (3.3 : ℝ) < exp (0.10 * 12) ∧ exp (0.10 * 12) < 3.33 ∧ (2.05 : ℝ) < exp (0.06 * 12) ∧
      exp (0.06 * 12) < 2.06 := by
  refine ⟨augmented_exp_gt 5 6 (by norm_num) (by norm_num),
    augmented_exp_lt 5 6 (by norm_num) (by norm_num) (by norm_num),
    augmented_exp_gt 25 18 (by norm_num) (by norm_num),
    augmented_exp_lt 25 18 (by norm_num) (by norm_num) (by norm_num)⟩

end AugmentedCobbDouglas

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Development accounting (Acemoglu, §3.5, (3.28), Exercises 3.9–3.11)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, MS pp. 110–118 (the Mincerian
human-capital argument of §3.4 and the calibration of §3.5), (3.28) of §3.6 and
Exercises 3.9, 3.10 and 3.11 (analytic parts).

* (3.24): one more year of schooling multiplies the wage by `e^φ`: `equation_3_24`; the
  human-capital stock `H_j = Σ_S e^{φ(S) S} L_j(S)` (`humanCapitalStock`) reduces to
  `e^{φ S} L` when everybody has `S` years: `section_3_5_human_capital`.
* (3.25) and the Hall–Jones algebra for `Y = K^α (AH)^{1−α}` (`hallJonesOutput`, (3.26)):
  `equation_3_25` (`R = α (K/(AH))^{−(1−α)}`), `section_3_5_capital_ratio` (every firm has
  `K/(AH) = (α/R)^{1/(1−α)}`), `section_3_5_wage` (`w = (1−α) α^{α/(1−α)} A R^{−α/(1−α)}`),
  and total income `section_3_5_income` (`Y = α^{α/(1−α)} R^{−α/(1−α)} A H = w H/(1−α)`).
  The printed income formula carries an extra factor `1 − α` (it is labour income `wH`):
  `section_3_5_income_printed_false`.
* The Hall–Jones productivity ratio
  `A_j/A_US = (Y_j/Y_US)^{3/2} (K_US/K_j)^{1/2} (H_US/H_j)`: `section_3_5_productivity_ratio`;
  the predicted income fits the base country by construction: `section_3_5_predicted_base`.
* (3.28): `log Y = α log K + (1−α) log H + (1−α) log A`: `equation_3_28`; the printed last term
  `α log A` is wrong: `equation_3_28_printed_false`.
* Exercise 3.9 (Solow with `F(K, H)`, `H` fixed): `exercise_3_9_1` (the unique steady state is
  `K* = k* H`), `exercise_3_9_2` (earnings and steady-state output both rise 10% with a 10% rise
  in `h` resp. `H`, while the impact effect on output is strictly less than 10%).
* Exercise 3.10 (equal `K/Y` gives equal rental rates): `exercise_3_10`.
* Exercise 3.11 parts 1 and 4: `exercise_3_11_1` (with Cobb–Douglas the capital share is `σ` and
  levels accounting recovers `A_i/A_j` exactly), `exercise_3_11_4` (unmeasured schooling quality
  shows up one-for-one in the estimated productivity).
-/

namespace Acemoglu.SolowData

open Set Filter Topology Real Acemoglu.Solow

section DevelopmentAccounting

/-! ### Mincerian human capital -/

/-- Acemoglu, (3.24), MS p. 110: with `ln w = X'γ + φ S`, one more year of schooling multiplies
earnings by `e^φ`. -/
theorem equation_3_24 (xγ φ S : ℝ) : exp (xγ + φ * (S + 1)) = exp φ * exp (xγ + φ * S) := by
  rw [← exp_add]
  ring_nf

/-- Acemoglu, MS p. 114: the human-capital stock `H_j = Σ_S e^{φ(S) S} L_j(S)` over schooling
levels `S ∈ {0, …, S_max}`. -/
noncomputable def humanCapitalStock (φ : ℕ → ℝ) (L : ℕ → ℝ) (Smax : ℕ) : ℝ :=
  ∑ S ∈ Finset.range (Smax + 1), exp (φ S * S) * L S

/-- Acemoglu, MS p. 113: if every worker has `S` years of schooling and the return `φ` is
constant, `H_j = e^{φ S} L_j`. -/
theorem section_3_5_human_capital (φ : ℝ) (L : ℕ → ℝ) {S Smax : ℕ} (hS : S ≤ Smax)
    (hL : ∀ S', S' ≠ S → L S' = 0) :
    humanCapitalStock (fun _ => φ) L Smax = exp (φ * S) * L S := by
  unfold humanCapitalStock
  rw [Finset.sum_eq_single S (fun b _ hb => by rw [hL b hb, mul_zero])
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hS)) h)]

/-! ### Hall–Jones calibration -/

/-- Acemoglu, (3.26), MS p. 113: `Y = K^α (AH)^{1−α}`. -/
noncomputable def hallJonesOutput (α K A H : ℝ) : ℝ := K ^ α * (A * H) ^ (1 - α)

theorem hallJonesOutput_pos {α K A H : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    0 < hallJonesOutput α K A H := by unfold hallJonesOutput; positivity

theorem hallJonesOutput_log {α K A H : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    log (hallJonesOutput α K A H) = α * log K + (1 - α) * (log A + log H) := by
  unfold hallJonesOutput
  rw [log_mul (by positivity) (by positivity), log_rpow hK, log_rpow (by positivity),
    log_mul hA.ne' hH.ne']

/-- Equality of positive reals from equality of logarithms. -/
theorem hallJones_eq_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log x = log y) : x = y :=
  log_injOn_pos (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h

/-- Acemoglu, (3.25), MS p. 111: the rental rate equals the marginal product of capital,
`R = α (K/(AH))^{−(1−α)}`. -/
theorem equation_3_25 {α K A H : ℝ} (hα : 0 < α) (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    deriv (fun K' => hallJonesOutput α K' A H) K = α * (K / (A * H)) ^ (-(1 - α)) := by
  have hd : HasDerivAt (fun K' => hallJonesOutput α K' A H)
      (α * K ^ (α - 1) * (A * H) ^ (1 - α)) K :=
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const _
  rw [hd.deriv]
  refine hallJones_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_mul hα.ne' (by positivity), log_rpow hK,
    log_rpow (by positivity), log_mul hα.ne' (by positivity), log_rpow (by positivity),
    log_div hK.ne' (by positivity)]
  ring

/-- Acemoglu, MS p. 112: from `R = α κ^{−(1−α)}`, every firm has the same
`κ = K/(AH) = (α/R)^{1/(1−α)}`. -/
theorem section_3_5_capital_ratio {α κ R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hR : R = α * κ ^ (-(1 - α))) : κ = (α / R) ^ (1 / (1 - α)) := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have h1 : (1 - α) ≠ 0 := by linarith
  refine hallJones_eq_of_log hκ (by positivity) ?_
  rw [log_rpow (by positivity), log_div hα.ne' hR0.ne', hR, log_mul hα.ne' (by positivity),
    log_rpow hκ]
  field_simp
  ring

/-- Acemoglu, MS p. 112: the wage per unit of human capital is
`w = ∂Y/∂H = (1−α) α^{α/(1−α)} A R^{−α/(1−α)}` with `R = α (K/(AH))^{−(1−α)}`. -/
theorem section_3_5_wage {α K A H : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) (hA : 0 < A)
    (hH : 0 < H) :
    deriv (fun H' => hallJonesOutput α K A H') H =
      (1 - α) * α ^ (α / (1 - α)) * A * (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) := by
  have h1 : 0 < 1 - α := by linarith
  have hd : HasDerivAt (fun H' => hallJonesOutput α K A H')
      (K ^ α * (A * (1 - α) * (A * H) ^ (1 - α - 1))) H := by
    refine ((((hasDerivAt_id H).const_mul A).rpow_const (p := 1 - α)
      (Or.inl (mul_pos hA hH).ne')).const_mul (K ^ α)).congr_deriv ?_
    simp only [id, mul_one]
  rw [hd.deriv]
  refine hallJones_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_rpow hK, log_mul (by positivity) (by positivity),
    log_mul hA.ne' h1.ne', log_rpow (by positivity), log_mul hA.ne' hH.ne',
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) hA.ne', log_mul h1.ne' (by positivity), log_rpow hα,
    log_rpow (by positivity), log_mul hα.ne' (by positivity), log_rpow (by positivity),
    log_div hK.ne' (by positivity), log_mul hA.ne' hH.ne']
  field_simp
  ring

/-- Acemoglu, MS p. 112, corrected: total income is
`Y = α^{α/(1−α)} R^{−α/(1−α)} A H`, i.e. `w H/(1−α)`. -/
theorem section_3_5_income {α K A H : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) (hA : 0 < A)
    (hH : 0 < H) :
    hallJonesOutput α K A H =
      α ^ (α / (1 - α)) * (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) * A * H := by
  have h1 : 0 < 1 - α := by linarith
  refine hallJones_eq_of_log (hallJonesOutput_pos hK hA hH) (by positivity) ?_
  rw [hallJonesOutput_log hK hA hH, log_mul (by positivity) hH.ne', log_mul (by positivity) hA.ne',
    log_mul (by positivity) (by positivity), log_rpow hα, log_rpow (by positivity),
    log_mul hα.ne' (by positivity), log_rpow (by positivity), log_div hK.ne' (by positivity),
    log_mul hA.ne' hH.ne']
  field_simp
  ring

/-- Acemoglu, MS p. 112, as printed: `Y_j = (1−α) α^{α/(1−α)} R_j^{−α/(1−α)} A_j H_j` is
labour income `w_j H_j`, not total income; it equals `(1−α) Y_j < Y_j`. (The conclusion drawn,
that `Y_j` is proportional to `H_j` at given `R_j` and `A_j`, is unaffected.) -/
theorem section_3_5_income_printed_false {α K A H : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K)
    (hA : 0 < A) (hH : 0 < H) :
    hallJonesOutput α K A H ≠ (1 - α) * α ^ (α / (1 - α)) *
      (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) * A * H := by
  rw [section_3_5_income hα hα1 hK hA hH]
  intro h
  have hpos : 0 < α ^ (α / (1 - α)) * (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) * A *
      H := by positivity
  nlinarith

/-- Acemoglu, MS p. 115: with `Y = K^{1/3}(AH)^{2/3}` in every country,
`A_j/A_US = (Y_j/Y_US)^{3/2} (K_US/K_j)^{1/2} (H_US/H_j)`. -/
theorem section_3_5_productivity_ratio {Kj Aj Hj Ku Au Hu : ℝ} (hKj : 0 < Kj) (hAj : 0 < Aj)
    (hHj : 0 < Hj) (hKu : 0 < Ku) (hAu : 0 < Au) (hHu : 0 < Hu) :
    Aj / Au = (hallJonesOutput (1 / 3) Kj Aj Hj / hallJonesOutput (1 / 3) Ku Au Hu) ^ (3 / 2 : ℝ) *
      (Ku / Kj) ^ (1 / 2 : ℝ) * (Hu / Hj) := by
  have hYj := hallJonesOutput_pos (α := 1 / 3) hKj hAj hHj
  have hYu := hallJonesOutput_pos (α := 1 / 3) hKu hAu hHu
  refine hallJones_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_div hYj.ne' hYu.ne',
    hallJonesOutput_log hKj hAj hHj, hallJonesOutput_log hKu hAu hHu, log_div hKu.ne' hKj.ne',
    log_div hHu.ne' hHj.ne', log_div hAj.ne' hAu.ne']
  ring

/-- Acemoglu, MS pp. 114–115: choosing `A_US` so that the base country is fitted exactly,
`A_US = Y_US^{3/2} K_US^{−1/2}/H_US`, the predicted income `K_US^{1/3}(A_US H_US)^{2/3}` equals
`Y_US`. -/
theorem section_3_5_predicted_base {Y K H : ℝ} (hY : 0 < Y) (hK : 0 < K) (hH : 0 < H) :
    hallJonesOutput (1 / 3) K (Y ^ (3 / 2 : ℝ) * K ^ (-(1 / 2) : ℝ) / H) H = Y := by
  refine hallJones_eq_of_log (hallJonesOutput_pos hK (by positivity) hH) hY ?_
  rw [hallJonesOutput_log hK (by positivity) hH, log_div (by positivity) hH.ne',
    log_mul (by positivity) (by positivity), log_rpow hY, log_rpow hK]
  ring

/-- Acemoglu, (3.28), MS p. 118, corrected: taking logs of (3.26),
`log Y = α log K + (1−α) log H + (1−α) log A`. -/
theorem equation_3_28 {α K A H : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    log (hallJonesOutput α K A H) = α * log K + (1 - α) * log H + (1 - α) * log A := by
  rw [hallJonesOutput_log hK hA hH]
  ring

/-- Acemoglu, (3.28), MS p. 118, is false as printed (last term `α log A_j`): with
`α = 1/3`, `K = H = 1`, `A = e`, `log Y = 2/3` but the printed right-hand side is `1/3`. -/
theorem equation_3_28_printed_false :
    ¬ ∀ α K A H : ℝ, 0 < α → α < 1 → 0 < K → 0 < A → 0 < H →
      log (hallJonesOutput α K A H) = α * log K + (1 - α) * log H + α * log A := by
  intro h
  have h1 := h (1 / 3) 1 (exp 1) 1 (by norm_num) (by norm_num) one_pos (exp_pos 1) one_pos
  rw [equation_3_28 one_pos (exp_pos 1) one_pos, log_one, log_exp] at h1
  norm_num at h1

/-! ### Exercises 3.9–3.11 -/

/-- Acemoglu, Exercise 3.9 part 1, MS p. 127: in the Solow model `K̇ = s F(K, H) − δ K` with
human capital `H > 0` fixed (no population growth or technical change), under Assumptions 1–2
of Chapter 2 with `F(0, 1) = 0`, there is `k* > 0` such that for every `H > 0` the unique
steady state with `K > 0` is `K* = k* H`. -/
theorem exercise_3_9_1 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) (h2 : assumption_2 F)
    (h0 : F 0 1 1 = 0) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ks, 0 < ks ∧ ∀ H K, 0 < H → 0 < K → (s * F K H 1 - δ * K = 0 ↔ K = ks * H) := by
  have hT := production_technology h1 h2 one_pos h0
  obtain ⟨ks, ⟨hks, hkse, _⟩, huniq⟩ := proposition_2_7 hT hs (show 0 < 0 + δ by linarith)
  refine ⟨ks, hks, fun H K hH hK => ?_⟩
  have hform := production_intensive_form h1 hK.le hH one_pos
  have hiff : s * F K H 1 - δ * K = 0 ↔ F (K / H) 1 1 / (K / H) = (0 + δ) / s := by
    rw [hform, div_eq_div_iff (by positivity) hs.ne']
    constructor
    · intro h
      field_simp
      nlinarith
    · intro h
      field_simp at h
      nlinarith
  rw [hiff]
  constructor
  · intro h
    have := huniq (K / H) ⟨by positivity, h, fun t => by
      have hfk : s * F (K / H) 1 1 - (0 + δ) * (K / H) = 0 := by
        field_simp at h ⊢
        nlinarith
      rw [hfk]
      exact hasDerivAt_const t _⟩
    rw [← this]
    field_simp
  · intro h
    rw [h, mul_div_cancel_right₀ ks hH.ne']
    exact hkse

/-- Acemoglu, Exercise 3.9 part 2, MS p. 127: (i) with competitive markets and no externalities
an individual's earnings are `w h_i` with a common wage `w = F_H(K, H)`, so 10% more `h_i`
means 10% more earnings (`a = 10`); (ii) at the steady state `K* = k* H`, a 10% rise in `H`
raises steady-state output by exactly 10%, i.e. by `a`%; (iii) the impact effect of the same
rise with `K` unchanged is positive but strictly less than 10%. -/
theorem exercise_3_9_2 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {ks K H h : ℝ} (hks : 0 < ks)
    (hK : 0 < K) (hH : 0 < H) :
    deriv (fun H' => F K H' 1) H * (1.1 * h) = 1.1 * (deriv (fun H' => F K H' 1) H * h) ∧
      F (ks * (1.1 * H)) (1.1 * H) 1 = 1.1 * F (ks * H) H 1 ∧
      F K H 1 < F K (1.1 * H) 1 ∧ F K (1.1 * H) 1 < 1.1 * F K H 1 := by
  have hmK : StrictMonoOn (fun K' => F K' H 1) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_)
    · exact (differentiableAt_of_deriv_ne_zero
        (h1.FK_pos x H 1 hx hH one_pos).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hx
      exact h1.FK_pos x H 1 hx hH one_pos
  have hmH : StrictMonoOn (fun H' => F K H' 1) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_)
    · exact (differentiableAt_of_deriv_ne_zero
        (h1.FL_pos K x 1 hK hx one_pos).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hx
      exact h1.FL_pos K x 1 hK hx one_pos
  refine ⟨by ring, ?_, hmH hH (show (0 : ℝ) < 1.1 * H by positivity) (by linarith), ?_⟩
  · rw [show ks * (1.1 * H) = 1.1 * (ks * H) by ring]
    exact h1.crs 1.1 (ks * H) H 1 (by norm_num) (by positivity) hH.le one_pos
  · have hc := h1.crs 1.1 (K / 1.1) H 1 (by norm_num) (by positivity) hH.le one_pos
    rw [show (1.1 : ℝ) * (K / 1.1) = K by ring] at hc
    rw [hc]
    have : F (K / 1.1) H 1 < F K H 1 :=
      hmK (show (0 : ℝ) < K / 1.1 by positivity) hK (by rw [div_lt_iff₀ (by norm_num)]; linarith)
    linarith

/-- Acemoglu, Exercise 3.10, MS pp. 127–128: with a constant-returns `Y = F(K, AH)` satisfying
Assumptions 1–2, equal capital–output ratios in two countries imply equal rental rates
`R = F_K`: `K/Y = k/f(k)` with `k = K/(AH)` and `f(k)/k` strictly decreasing. -/
theorem exercise_3_10 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) (h2 : assumption_2 F)
    {K A H K' A' H' : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) (hK' : 0 < K') (hA' : 0 < A')
    (hH' : 0 < H') (heq : K / F K (A * H) 1 = K' / F K' (A' * H') 1) :
    deriv (fun x => F x (A * H) 1) K = deriv (fun x => F x (A' * H') 1) K' := by
  have hI := (production_intensiveTechnology h1 h2 one_pos).toWeak
  have hL : 0 < A * H := by positivity
  have hL' : 0 < A' * H' := by positivity
  have hk : 0 < K / (A * H) := by positivity
  have hk' : 0 < K' / (A' * H') := by positivity
  have hf : 0 < F (K / (A * H)) 1 1 := by
    have := production_intensive_form h1 hK.le hL one_pos
    have hFp : 0 < F K (A * H) 1 := by
      have hm : F 0 (A * H) 1 < F K (A * H) 1 := by
        refine strictMonoOn_of_deriv_pos (f := fun x => F x (A * H) 1) (convex_Ici 0) ?_ ?_
          (mem_Ici.mpr le_rfl) hK.le hK
        · exact (h1.continuous 1 one_pos).comp (continuous_id.prodMk
            continuous_const).continuousOn fun x hx => ⟨hx, mem_Ici.mpr hL.le⟩
        · intro x hx
          rw [interior_Ici] at hx
          exact h1.FK_pos x _ 1 hx hL one_pos
      linarith [h1.nonneg 0 (A * H) 1 le_rfl hL.le one_pos]
    rw [this] at hFp
    exact pos_of_mul_pos_right hFp hL.le
  have hf' : 0 < F (K' / (A' * H')) 1 1 := by
    have := production_intensive_form h1 hK'.le hL' one_pos
    have hFp : 0 < F K' (A' * H') 1 := by
      have hm : F 0 (A' * H') 1 < F K' (A' * H') 1 := by
        refine strictMonoOn_of_deriv_pos (f := fun x => F x (A' * H') 1) (convex_Ici 0) ?_ ?_
          (mem_Ici.mpr le_rfl) hK'.le hK'
        · exact (h1.continuous 1 one_pos).comp (continuous_id.prodMk
            continuous_const).continuousOn fun x hx => ⟨hx, mem_Ici.mpr hL'.le⟩
        · intro x hx
          rw [interior_Ici] at hx
          exact h1.FK_pos x _ 1 hx hL' one_pos
      linarith [h1.nonneg 0 (A' * H') 1 le_rfl hL'.le one_pos]
    rw [this] at hFp
    exact pos_of_mul_pos_right hFp hL'.le
  have hratio : F (K / (A * H)) 1 1 / (K / (A * H)) =
      F (K' / (A' * H')) 1 1 / (K' / (A' * H')) := by
    rw [production_intensive_form h1 hK.le hL one_pos,
      production_intensive_form h1 hK'.le hL' one_pos] at heq
    have e1 : K / (A * H * F (K / (A * H)) 1 1) = (K / (A * H)) / F (K / (A * H)) 1 1 := by
      field_simp
    have e2 : K' / (A' * H' * F (K' / (A' * H')) 1 1) =
        (K' / (A' * H')) / F (K' / (A' * H')) 1 1 := by field_simp
    rw [e1, e2] at heq
    rw [div_eq_div_iff hk.ne' hk'.ne']
    rw [div_eq_div_iff hf.ne' hf'.ne'] at heq
    linarith
  have hkeq : K / (A * H) = K' / (A' * H') := hI.average_strictAnti.injOn hk hk' hratio
  rw [(equation_2_14 h1 hK hL one_pos).1, (equation_2_14 h1 hK' hL' one_pos).1, hkeq]

/-- Acemoglu, Exercise 3.11 part 1, MS p. 128: with Cobb–Douglas `F = A K^σ L^{1−σ}` and
competitive markets, the observed capital share `R K/Y` is `σ`, and levels accounting with that
share recovers relative productivity exactly:
`log(A_i/A_j) = log(Y_i/Y_j) − σ log(K_i/K_j) − (1−σ) log(L_i/L_j)`. -/
theorem exercise_3_11_1 {σ Ki Li Ai Kj Lj Aj : ℝ} (hσ : 0 < σ) (hKi : 0 < Ki) (hLi : 0 < Li)
    (hAi : 0 < Ai) (hKj : 0 < Kj) (hLj : 0 < Lj) (hAj : 0 < Aj) :
    deriv (fun K' => productionCobbDouglas σ K' Li Ai) Ki * Ki / productionCobbDouglas σ Ki Li Ai
        = σ ∧
      log (Ai / Aj) = log (productionCobbDouglas σ Ki Li Ai / productionCobbDouglas σ Kj Lj Aj) -
        σ * log (Ki / Kj) - (1 - σ) * log (Li / Lj) := by
  have hYi : 0 < productionCobbDouglas σ Ki Li Ai := by unfold productionCobbDouglas; positivity
  have hYj : 0 < productionCobbDouglas σ Kj Lj Aj := by unfold productionCobbDouglas; positivity
  constructor
  · rw [(example_2_1_prices hKi hLi).1, div_eq_iff hYi.ne']
    unfold productionCobbDouglas
    refine hallJones_eq_of_log (by positivity) (by positivity) ?_
    rw [log_mul (by positivity) hKi.ne', log_mul (by positivity) (by positivity),
      log_mul hσ.ne' hAi.ne', log_rpow (by positivity), log_div hKi.ne' hLi.ne',
      log_mul hσ.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul hAi.ne' (by positivity), log_rpow hKi, log_rpow hLi]
    ring
  · unfold productionCobbDouglas at hYi hYj ⊢
    have ei : log (Ai * Ki ^ σ * Li ^ (1 - σ)) = log Ai + σ * log Ki + (1 - σ) * log Li := by
      rw [log_mul (by positivity) (by positivity), log_mul hAi.ne' (by positivity), log_rpow hKi,
        log_rpow hLi]
    have ej : log (Aj * Kj ^ σ * Lj ^ (1 - σ)) = log Aj + σ * log Kj + (1 - σ) * log Lj := by
      rw [log_mul (by positivity) (by positivity), log_mul hAj.ne' (by positivity), log_rpow hKj,
        log_rpow hLj]
    rw [log_div hYi.ne' hYj.ne', ei, ej, log_div hAi.ne' hAj.ne', log_div hKi.ne' hKj.ne',
      log_div hLi.ne' hLj.ne']
    ring

/-- Acemoglu, Exercise 3.11 part 4, MS p. 128: if true efficiency units are `q_i H_i` (schooling
quality `q_i` unmeasured) and `Y_i = K_i^α (A q_i H_i)^{1−α}` with a common `A`, the
productivity estimated from measured `H_i`, `Â_i = (Y_i/K_i^α)^{1/(1−α)}/H_i`, equals `A q_i`;
so `Â_i/Â_j = q_i/q_j`, which differs from `1` whenever qualities differ. -/
theorem exercise_3_11_4 {α A Ki qi Hi Kj qj Hj : ℝ} (hα1 : α < 1) (hA : 0 < A) (hKi : 0 < Ki)
    (hqi : 0 < qi) (hHi : 0 < Hi) (hKj : 0 < Kj) (hqj : 0 < qj) (hHj : 0 < Hj) :
    (hallJonesOutput α Ki (A * qi) Hi / Ki ^ α) ^ (1 / (1 - α)) / Hi = A * qi ∧
      ((hallJonesOutput α Ki (A * qi) Hi / Ki ^ α) ^ (1 / (1 - α)) / Hi) /
          ((hallJonesOutput α Kj (A * qj) Hj / Kj ^ α) ^ (1 / (1 - α)) / Hj) = qi / qj := by
  have h1 : (1 - α) ≠ 0 := by linarith
  have est : ∀ {K q H' : ℝ}, 0 < K → 0 < q → 0 < H' →
      (hallJonesOutput α K (A * q) H' / K ^ α) ^ (1 / (1 - α)) / H' = A * q := by
    intro K q H' hK hq hH'
    have hY := hallJonesOutput_pos (α := α) hK (mul_pos hA hq) hH'
    refine hallJones_eq_of_log (by positivity) (by positivity) ?_
    rw [log_div (by positivity) hH'.ne', log_rpow (by positivity), log_div hY.ne' (by positivity),
      hallJonesOutput_log hK (mul_pos hA hq) hH', log_rpow hK, log_mul hA.ne' hq.ne']
    field_simp
    ring
  refine ⟨est hKi hqi hHi, ?_⟩
  rw [est hKi hqi hHi, est hKj hqj hHj]
  field_simp

end DevelopmentAccounting

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Trefler's factor-content equations (Acemoglu, (3.29))

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, §3.6, MS pp. 119–120.

For one factor (capital, say), (3.29) reads `X_j = A_j K_j − c_j Σ_i A_i K_i` for
`j = 1, …, N`, where `c_j` are consumption shares (`Σ_j c_j = 1`). In terms of the effective
supplies `z_i = A_i K_i` this is `X = (I − c 1ᵀ) z` (`treflerMap c`).

* `treflerMap` is a linear projection (`equation_3_29_idempotent`) whose kernel is the line
  spanned by `c` (`equation_3_29_ker`) and whose range has dimension `N − 1`
  (`equation_3_29_rank`).
* Every image satisfies `Σ_j X_j = 0` (`equation_3_29_sum_zero`), and the system is solvable
  iff `Σ_j X_j = 0` (`equation_3_29_solvable_iff`); two solutions differ by a multiple of `c`
  (`equation_3_29_solutions`); for the productivities themselves, `A` and `A'` give the same net
  factor exports iff `A'_i = A_i + λ c_i/K_i` (`equation_3_29_productivity`).
* With a normalisation (one country's `z_{j₀}` fixed, `c_{j₀} ≠ 0`) and `Σ X = 0`, the solution
  is unique (`equation_3_29_normalised`).
* The book's claim that the `2N` equations can be solved for the `2N` unknowns is false:
  `equation_3_29_printed_false` (the solution is never unique, and does not exist unless
  `Σ X = 0`).
-/

namespace Acemoglu.SolowData

open Finset

section TreflerHOV

variable {N : ℕ}

/-- Acemoglu, (3.29), MS p. 120: the map `z ↦ X`, `X_j = z_j − c_j Σ_i z_i`, from effective
factor supplies `z_i = A_i K_i` to net factor exports. -/
noncomputable def treflerMap (c : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun z := fun j => z j - c j * ∑ i, z i
  map_add' z w := by
    funext j
    simp only [Pi.add_apply, sum_add_distrib]
    ring
  map_smul' r z := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

theorem treflerMap_apply (c z : Fin N → ℝ) (j : Fin N) :
    treflerMap c z j = z j - c j * ∑ i, z i := rfl

/-- Acemoglu, (3.29): net factor exports sum to zero across countries. -/
theorem equation_3_29_sum_zero {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (z : Fin N → ℝ) :
    ∑ j, treflerMap c z j = 0 := by
  simp only [treflerMap_apply, sum_sub_distrib, ← sum_mul, hc, one_mul, sub_self]

/-- Acemoglu, (3.29): `I − c 1ᵀ` is a projection (`1ᵀ c = 1`). -/
theorem equation_3_29_idempotent {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (z : Fin N → ℝ) :
    treflerMap c (treflerMap c z) = treflerMap c z := by
  funext j
  rw [treflerMap_apply, equation_3_29_sum_zero hc, mul_zero, sub_zero]

/-- Acemoglu, (3.29): the kernel of `I − c 1ᵀ` is the line spanned by `c`. -/
theorem equation_3_29_ker {c : Fin N → ℝ} (hc : ∑ i, c i = 1) :
    LinearMap.ker (treflerMap c) = Submodule.span ℝ {c} := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨∑ i, z i, ?_⟩
    funext j
    have := congrFun h j
    rw [treflerMap_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, this, mul_comm]
  · rintro ⟨r, rfl⟩
    funext j
    simp only [treflerMap_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← mul_sum, hc]
    ring

/-- Acemoglu, (3.29): two effective-supply vectors give the same net factor exports iff they
differ by a multiple of the consumption shares `c`. -/
theorem equation_3_29_solutions {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (z z' : Fin N → ℝ) :
    treflerMap c z = treflerMap c z' ↔ ∃ r : ℝ, z' = z + r • c := by
  have hk := equation_3_29_ker hc
  constructor
  · intro h
    have hm : z' - z ∈ LinearMap.ker (treflerMap c) := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    rw [hk, Submodule.mem_span_singleton] at hm
    obtain ⟨r, hr⟩ := hm
    exact ⟨r, by rw [hr]; abel⟩
  · rintro ⟨r, rfl⟩
    have hm : r • c ∈ LinearMap.ker (treflerMap c) := by
      rw [hk]; exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self c)
    rw [LinearMap.mem_ker] at hm
    rw [map_add, hm, add_zero]

/-- Acemoglu, (3.29): the system `X = (I − c 1ᵀ) z` has a solution iff `Σ_j X_j = 0`
(then `z = X` is one). -/
theorem equation_3_29_solvable_iff {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (X : Fin N → ℝ) :
    (∃ z, treflerMap c z = X) ↔ ∑ j, X j = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact equation_3_29_sum_zero hc z
  · intro hX
    refine ⟨X, ?_⟩
    funext j
    rw [treflerMap_apply, hX, mul_zero, sub_zero]

/-- Acemoglu, (3.29): the range of `I − c 1ᵀ` has dimension `N − 1` (rank–nullity, with the
kernel spanned by `c ≠ 0`). -/
theorem equation_3_29_rank {c : Fin N → ℝ} (hc : ∑ i, c i = 1) :
    Module.finrank ℝ (LinearMap.range (treflerMap c)) = N - 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h := LinearMap.finrank_range_add_finrank_ker (treflerMap c)
  rw [equation_3_29_ker hc, finrank_span_singleton hc0, Module.finrank_fin_fun] at h
  omega

/-- Acemoglu, (3.29) for the productivities: with `K_i > 0`, two productivity vectors give the
same net capital exports iff `A'_i = A_i + λ c_i / K_i` for some `λ`. -/
theorem equation_3_29_productivity {c K A A' : Fin N → ℝ} (hc : ∑ i, c i = 1)
    (hK : ∀ i, 0 < K i) :
    (∀ j, A j * K j - c j * ∑ i, A i * K i = A' j * K j - c j * ∑ i, A' i * K i) ↔
      ∃ r : ℝ, ∀ i, A' i = A i + r * c i / K i := by
  have := equation_3_29_solutions hc (fun i => A i * K i) (fun i => A' i * K i)
  rw [funext_iff] at this
  simp only [treflerMap_apply] at this
  rw [this]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i => ?_⟩
    have := congrFun hr i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    field_simp [(hK i).ne']
    linarith
  · rintro ⟨r, hr⟩
    refine ⟨r, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr i]
    field_simp [(hK i).ne']

/-- Acemoglu, (3.29) with a normalisation: if `Σ X = 0`, `c_{j₀} ≠ 0` and the effective supply
of one country `z_{j₀} = v` is fixed (e.g. `A_US = 1`), the solution is unique. -/
theorem equation_3_29_normalised {c : Fin N → ℝ} (hc : ∑ i, c i = 1) {X : Fin N → ℝ}
    (hX : ∑ j, X j = 0) {j₀ : Fin N} (hj₀ : c j₀ ≠ 0) (v : ℝ) :
    ∃! z : Fin N → ℝ, treflerMap c z = X ∧ z j₀ = v := by
  have hsol : treflerMap c X = X := by
    funext j; rw [treflerMap_apply, hX, mul_zero, sub_zero]
  set r := (v - X j₀) / c j₀ with hr
  refine ⟨X + r • c, ⟨?_, ?_⟩, ?_⟩
  · exact (((equation_3_29_solutions hc X (X + r • c)).mpr ⟨r, rfl⟩).symm).trans hsol
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    field_simp
    ring
  · rintro z ⟨hz, hzv⟩
    obtain ⟨r', hr'⟩ := (equation_3_29_solutions hc X z).mp (by rw [hsol, hz])
    have hrr : r' = r := by
      have := congrFun hr' j₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzv] at this
      rw [hr]
      field_simp
      linarith
    rw [hr', hrr]

/-- Acemoglu, (3.29), MS p. 120, is false as stated ("the above system of `2 × N` equations can
be solved for the same number of unknowns"): for `N ≥ 1` and any shares with `Σ c = 1`, the
two systems (capital and human capital) never have a unique solution; with `X = 0` both `z = 0`
and `z = c` solve them. -/
theorem equation_3_29_printed_false {c : Fin N → ℝ} (hc : ∑ i, c i = 1) :
    ¬ ∀ XK XH : Fin N → ℝ, ∃! zz : (Fin N → ℝ) × (Fin N → ℝ),
      treflerMap c zz.1 = XK ∧ treflerMap c zz.2 = XH := by
  intro h
  obtain ⟨zz, _, huniq⟩ := h 0 0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcz : treflerMap c c = 0 := by
    have : c ∈ LinearMap.ker (treflerMap c) := by
      rw [equation_3_29_ker hc]; exact Submodule.mem_span_singleton_self c
    exact this
  have h1 := huniq (0, 0) ⟨map_zero _, map_zero _⟩
  have h2 := huniq (c, c) ⟨hcz, hcz⟩
  have : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) = (c, c) := h1.trans h2.symm
  exact hc0 (congrArg Prod.fst this).symm

end TreflerHOV

end Acemoglu.SolowData

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Simon–Kremer model of population and technology (Acemoglu §4.2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 4, MS pp. 133–135,
and Exercises 4.1–4.3, MS pp. 174–175.

The book's technology is `Y = A L^α Z^{1−α}` with `Z = 1`, population `L = φ Y` (4.2), and either
`Ȧ = λ L` (4.1) or `Ȧ/A = λ L` (4.6). The printed consequences (4.3)–(4.5) and (4.7) are **not**
implied by this technology: they hold for `Y = (A Z)^{1−α} L^α`. With the printed technology the
law of motion is `Ȧ = λ φ^{1/(1−α)} A^{1/(1−α)}`, which explodes in finite time.

All variants are handled by one model `simonKremerModel θ β μ α φ λ`: `Y = A^θ L^α`,
`L = φ Y^β`, `Ȧ = λ L A^μ` (corrected technology `θ = 1 − α`, printed `θ = 1`; (4.2) is `β = 1`;
(4.1) is `μ = 0`, (4.6) is `μ = 1`). It reduces to the scalar ODE `Ȧ = c A^p`
(`simonKremer_reduction`), which is solved exactly for `p ≠ 1` (`simonKremer_power_invariant`,
`simonKremer_power_unique`, `simonKremer_powerPath_hasDerivAt`), explodes at
`T* = A(0)^{1−p}/((p−1)c)` for `p > 1` (`simonKremer_power_lifespan`,
`simonKremer_powerPath_tendsto`)
and grows without bound but with vanishing growth rate for `p < 1` (`simonKremer_power_sublinear`).

* (4.3), corrected technology: `equation_4_3` (`L = φ^{1/(1−α)} A`, `Ȧ = λ φ^{1/(1−α)} A`).
* (4.4): `equation_4_4` (every solution is `A(t) = exp(λ φ^{1/(1−α)} t) A(0)`), existence
  `equation_4_4_exists`.
* (4.5): `equation_4_5` (`Y = φ^{α/(1−α)} A`, growing at rate `λ φ^{1/(1−α)}`).
* (4.7): `equation_4_7` (every solution of the corrected model on `[0, T)` is
  `1/(A(0)^{−1} − λ φ^{1/(1−α)} t)` and `T ≤ t* = 1/(λ φ^{1/(1−α)} A(0))`),
  `equation_4_7_exists` (a solution on `[0, t*)` exists and `A → ∞` as `t → t*`),
  `equation_4_7_unique` (the reduced ODE `Ȧ = c A²`, unique without assuming positivity).
* Refutations of the printed formulas under the printed technology: `equation_4_3_printed_false`,
  `equation_4_5_printed_false`, `equation_4_4_printed_false` (no solution on `[0, ∞)` at all),
  `equation_4_7_printed_false`; the printed model's actual dynamics:
  `simonKremer_printed_reduction`,
  `simonKremer_printed_blowup`.
* Exercise 4.1: `exercise_4_1`. Exercise 4.2 (analytic part): `exercise_4_2`.
* Exercise 4.3(1) (income per capita constant): `exercise_4_3_1`.
* Exercise 4.3(2) (`L = φ Y^β`, `β ∈ (0,1)`): `exercise_4_3_2_population`,
  `exercise_4_3_2_income`, `exercise_4_3_2_linear` (under (4.1) technology grows without bound,
  with growth rate tending to zero), `exercise_4_3_2_scale` (under (4.6) finite-time explosion).
-/

open Set Filter Topology

namespace Acemoglu.SolowData

section SimonKremer

/-! ### The scalar ODE `Ȧ = c A^p` -/

/-- For a positive solution of `Ȧ = c A^p` on `[0, T)`, `A^{1−p}` is affine:
`A(t)^{1−p} = A(0)^{1−p} + (1−p) c t`. -/
theorem simonKremer_power_invariant {c p T : ℝ} {A : ℝ → ℝ}
    (hpos : ∀ t ∈ Ico 0 T, 0 < A t) (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ p) t) :
    ∀ t ∈ Ico 0 T, A t ^ (1 - p) = A 0 ^ (1 - p) + (1 - p) * c * t := by
  have hG : ∀ u ∈ Ico 0 T, HasDerivAt (fun u => A u ^ (1 - p) - (1 - p) * c * u) 0 u := by
    intro u hu
    have hA := hpos u hu
    have hAp : 0 < A u ^ p := Real.rpow_pos_of_pos hA p
    have h1 := (hd u hu).rpow_const (p := 1 - p) (Or.inl hA.ne')
    have h2 : HasDerivAt (fun u => (1 - p) * c * u) ((1 - p) * c) u := by
      simpa using (hasDerivAt_id u).const_mul ((1 - p) * c)
    refine (h1.sub h2).congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hA.le]
    field_simp
    ring
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  have hc := constant_of_has_deriv_right_zero
    (f := fun u => A u ^ (1 - p) - (1 - p) * c * u) (a := 0) (b := t)
    (fun u hu => (hG u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => (hG u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt) t
    ⟨ht.1, le_rfl⟩
  simp only [mul_zero, sub_zero] at hc
  linarith

/-- Uniqueness: a positive solution of `Ȧ = c A^p` (`p ≠ 1`) on `[0, T)` is
`A(t) = (A(0)^{1−p} + (1−p) c t)^{1/(1−p)}`. -/
theorem simonKremer_power_unique {c p T : ℝ} (hp : p ≠ 1) {A : ℝ → ℝ}
    (hpos : ∀ t ∈ Ico 0 T, 0 < A t) (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ p) t) :
    ∀ t ∈ Ico 0 T, A t = (A 0 ^ (1 - p) + (1 - p) * c * t) ^ (1 - p)⁻¹ := by
  intro t ht
  rw [← simonKremer_power_invariant hpos hd t ht,
    Real.rpow_rpow_inv (hpos t ht).le (sub_ne_zero.mpr hp.symm)]

/-- Finite lifespan: for `p > 1`, `c > 0`, a positive solution of `Ȧ = c A^p` on `[0, T)` has
`T ≤ A(0)^{1−p} / ((p−1) c)`. -/
theorem simonKremer_power_lifespan {c p T : ℝ} (hc : 0 < c) (hp : 1 < p) {A : ℝ → ℝ}
    (hA0 : 0 < A 0) (hpos : ∀ t ∈ Ico 0 T, 0 < A t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ p) t) :
    T ≤ A 0 ^ (1 - p) / ((p - 1) * c) := by
  by_contra hT
  push Not at hT
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpc : 0 < (p - 1) * c := mul_pos (by linarith) hc
  have hA0p : 0 < A 0 ^ (1 - p) := Real.rpow_pos_of_pos hA0 _
  have hmem : A 0 ^ (1 - p) / ((p - 1) * c) ∈ Ico 0 T := ⟨by positivity, hT⟩
  have hinv := simonKremer_power_invariant hpos hd _ hmem
  have hpos' := Real.rpow_pos_of_pos (hpos _ hmem) (1 - p)
  rw [hinv] at hpos'
  have : A 0 ^ (1 - p) + (1 - p) * c * (A 0 ^ (1 - p) / ((p - 1) * c)) = 0 := by
    field_simp [hc.ne']
    ring
  linarith

/-- The explicit solution `(A₀^{1−p} + (1−p) c t)^{1/(1−p)}` of `Ȧ = c A^p`. -/
noncomputable def simonKremerPowerPath (c p A0 t : ℝ) : ℝ :=
  (A0 ^ (1 - p) + (1 - p) * c * t) ^ (1 - p)⁻¹

theorem simonKremerPowerPath_zero {c p A0 : ℝ} (hp : p ≠ 1) (hA0 : 0 < A0) :
    simonKremerPowerPath c p A0 0 = A0 := by
  unfold simonKremerPowerPath
  rw [mul_zero, add_zero, Real.rpow_rpow_inv hA0.le (sub_ne_zero.mpr hp.symm)]

/-- Existence: wherever `A₀^{1−p} + (1−p) c t > 0`, the explicit path is positive and solves
`Ȧ = c A^p`. -/
theorem simonKremer_powerPath_hasDerivAt {c p A0 t : ℝ} (hp : p ≠ 1)
    (hb : 0 < A0 ^ (1 - p) + (1 - p) * c * t) :
    0 < simonKremerPowerPath c p A0 t ∧
      HasDerivAt (simonKremerPowerPath c p A0) (c * simonKremerPowerPath c p A0 t ^ p) t := by
  have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr hp.symm
  refine ⟨Real.rpow_pos_of_pos hb _, ?_⟩
  have hbd : HasDerivAt (fun t => A0 ^ (1 - p) + (1 - p) * c * t) ((1 - p) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul ((1 - p) * c)).const_add (A0 ^ (1 - p))
  have h := hbd.rpow_const (p := (1 - p)⁻¹) (Or.inl hb.ne')
  unfold simonKremerPowerPath
  convert h using 1
  rw [← Real.rpow_mul hb.le, show (1 - p)⁻¹ - 1 = (1 - p)⁻¹ * p by field_simp; ring]
  field_simp

/-- Blow-up: for `p > 1`, `c > 0`, the explicit path tends to `+∞` as `t ↑ T*`, where
`T* = A₀^{1−p} / ((p−1) c)`. -/
theorem simonKremer_powerPath_tendsto {c p A0 : ℝ} (hc : 0 < c) (hp : 1 < p) :
    Tendsto (simonKremerPowerPath c p A0) (𝓝[<] (A0 ^ (1 - p) / ((p - 1) * c))) atTop := by
  set Ts := A0 ^ (1 - p) / ((p - 1) * c)
  have hp1 : p - 1 ≠ 0 := by linarith
  set b : ℝ → ℝ := fun t => A0 ^ (1 - p) + (1 - p) * c * t with hbdef
  have hbT : b Ts = 0 := by
    simp only [hbdef, Ts]
    field_simp [hc.ne']
    ring
  have hcont : Continuous b := by fun_prop
  have hlim : Tendsto b (𝓝[<] Ts) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hbT]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < Ts := ht
      have : b t - b Ts = (p - 1) * c * (Ts - t) := by simp only [hbdef]; ring
      have hpos : 0 < (p - 1) * c * (Ts - t) := mul_pos (mul_pos (by linarith) hc) (by linarith)
      simp only [mem_Ioi]
      linarith
  have hq : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  exact (tendsto_rpow_neg_nhdsGT_zero hq).comp hlim

/-- Sublinear case `p < 1`, `c > 0`, `A₀ > 0`: the explicit path is a global positive solution on
`[0, ∞)`, it tends to `+∞`, and its growth rate `Ȧ/A = c/(A₀^{1−p} + (1−p) c t)` tends to `0`. -/
theorem simonKremer_power_sublinear {c p A0 : ℝ} (hc : 0 < c) (hp : p < 1) (hA0 : 0 < A0) :
    (∀ t, 0 ≤ t → 0 < simonKremerPowerPath c p A0 t ∧
      HasDerivAt (simonKremerPowerPath c p A0) (c * simonKremerPowerPath c p A0 t ^ p) t ∧
      c * simonKremerPowerPath c p A0 t ^ p / simonKremerPowerPath c p A0 t =
        c / (A0 ^ (1 - p) + (1 - p) * c * t)) ∧
      Tendsto (simonKremerPowerPath c p A0) atTop atTop ∧
      Tendsto (fun t => c / (A0 ^ (1 - p) + (1 - p) * c * t)) atTop (𝓝 0) := by
  have h1p : 0 < 1 - p := by linarith
  have hA0p : 0 < A0 ^ (1 - p) := Real.rpow_pos_of_pos hA0 _
  have hb : ∀ t, 0 ≤ t → 0 < A0 ^ (1 - p) + (1 - p) * c * t := fun t ht => by positivity
  have hbtop : Tendsto (fun t => A0 ^ (1 - p) + (1 - p) * c * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (mul_pos h1p hc))
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨hpos, hder⟩ := simonKremer_powerPath_hasDerivAt (ne_of_lt hp) (hb t ht)
    refine ⟨hpos, hder, ?_⟩
    have hbt := hb t ht
    unfold simonKremerPowerPath
    rw [← Real.rpow_mul hbt.le, div_eq_div_iff (Real.rpow_pos_of_pos hbt _).ne' hbt.ne',
      mul_assoc, ← Real.rpow_add_one hbt.ne']
    congr 2
    field_simp
    ring
  · exact (tendsto_rpow_atTop (inv_pos.mpr h1p)).comp hbtop
  · simpa [div_eq_mul_inv] using hbtop.inv_tendsto_atTop.const_mul c

/-- For `p = 1`: every solution of `Ȧ = c A` on `[0, ∞)` is `A(t) = exp(c t) A(0)`. -/
theorem simonKremer_exp_unique {c : ℝ} {A : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt A (c * A t) t) : ∀ t, 0 ≤ t → A t = Real.exp (c * t) * A 0 := by
  have hG : ∀ u, 0 ≤ u → HasDerivAt (fun u => A u * Real.exp (-(c * u))) 0 u := by
    intro u hu
    have he : HasDerivAt (fun u => Real.exp (-(c * u))) (Real.exp (-(c * u)) * -(c * 1)) u :=
      (((hasDerivAt_id u).const_mul c).neg).exp
    refine ((hd u hu).mul he).congr_deriv ?_
    ring
  intro t ht
  have hc := constant_of_has_deriv_right_zero
    (f := fun u => A u * Real.exp (-(c * u))) (a := 0) (b := t)
    (fun u hu => (hG u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hG u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_comm, mul_assoc, ← Real.exp_add]
  simp

/-! ### The model and its reduction to `Ȧ = c A^p` -/

/-- The Simon–Kremer economy on a set of dates `S` (Acemoglu §4.2): technology `Y = A^θ L^α`
(`Z = 1`; the formulas (4.3)–(4.5), (4.7) need `θ = 1 − α`, the printed technology is `θ = 1`),
population `L = φ Y^β` ((4.2) is `β = 1`; Exercise 4.3(2) has `β ∈ (0,1)`), and accumulation of
ideas `Ȧ = λ L A^μ` ((4.1) is `μ = 0`, (4.6) `Ȧ/A = λ L` is `μ = 1`). -/
def simonKremerModel (θ β μ α φ lam : ℝ) (A L Y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, 0 < A t ∧ 0 < L t ∧ Y t = A t ^ θ * L t ^ α ∧ L t = φ * Y t ^ β ∧
    HasDerivAt A (lam * L t * A t ^ μ) t

/-- Solving `L = a X L^γ` (`γ < 1`) for `L`: `L = a^{1/(1−γ)} X^{1/(1−γ)}`. -/
theorem simonKremer_fixedPoint {a X L γ : ℝ} (ha : 0 < a) (hX : 0 < X) (hL : 0 < L) (hγ : γ < 1)
    (h : L = a * X * L ^ γ) : L = a ^ (1 - γ)⁻¹ * X ^ (1 - γ)⁻¹ := by
  have h1 : L ^ (1 - γ) = a * X := by
    rw [Real.rpow_sub hL, Real.rpow_one, div_eq_iff (Real.rpow_pos_of_pos hL γ).ne']
    exact h
  calc L = (L ^ (1 - γ)) ^ (1 - γ)⁻¹ := (Real.rpow_rpow_inv hL.le (by linarith)).symm
    _ = a ^ (1 - γ)⁻¹ * X ^ (1 - γ)⁻¹ := by rw [h1, Real.mul_rpow ha.le hX.le]

/-- Reduction of the model: population is `L = φ^{1/(1−αβ)} A^{θβ/(1−αβ)}` and technology obeys
`Ȧ = λ φ^{1/(1−αβ)} A^{θβ/(1−αβ) + μ}`. -/
theorem simonKremer_reduction {θ β μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ}
    (hαβ : α * β < 1) (hφ : 0 < φ) (h : simonKremerModel θ β μ α φ lam A L Y S) :
    ∀ t ∈ S, L t = φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹) ∧
      HasDerivAt A (lam * φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹ + μ)) t := by
  intro t ht
  obtain ⟨hA, hL, hY, hLY, hd⟩ := h t ht
  have hfix : L t = φ * A t ^ (θ * β) * L t ^ (α * β) := by
    calc L t = φ * Y t ^ β := hLY
      _ = φ * (A t ^ θ * L t ^ α) ^ β := by rw [hY]
      _ = φ * A t ^ (θ * β) * L t ^ (α * β) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hA.le,
          Real.rpow_mul hL.le]
        ring
  have hL' := simonKremer_fixedPoint hφ (Real.rpow_pos_of_pos hA _) hL hαβ hfix
  rw [← Real.rpow_mul hA.le] at hL'
  refine ⟨hL', ?_⟩
  convert hd using 1
  rw [hL', Real.rpow_add hA]
  ring

/-- Conversely, any positive solution of the reduced equation gives a model path, with
`L = φ^{1/(1−αβ)} A^{θβ/(1−αβ)}` and `Y = A^θ L^α`. -/
theorem simonKremer_model_of_path {θ β μ α φ lam : ℝ} {S : Set ℝ} (hαβ : α * β < 1)
    (hφ : 0 < φ) {A : ℝ → ℝ} (hA : ∀ t ∈ S, 0 < A t)
    (hd : ∀ t ∈ S,
      HasDerivAt A (lam * φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹ + μ)) t) :
    simonKremerModel θ β μ α φ lam A
      (fun t => φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹))
      (fun t => A t ^ θ * (φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹)) ^ α) S := by
  intro t ht
  have hAt := hA t ht
  have he : (1 - α * β)⁻¹ * (1 - α * β) = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨hAt, by positivity, rfl, ?_, ?_⟩
  · apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    linear_combination (Real.log φ + θ * β * Real.log (A t)) * he
  · convert hd t ht using 1
    rw [Real.rpow_add hAt]
    ring

/-! ### Corrected technology `Y = (A Z)^{1−α} L^α`: equations (4.3)–(4.5) and (4.7) -/

/-- Acemoglu (4.3), MS p. 134, with the technology `Y = A^{1−α} L^α` (corrected; `Z = 1`):
population is `L = φ^{1/(1−α)} A` and `Ȧ = λ φ^{1/(1−α)} A`. -/
theorem equation_4_3 {α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y S) :
    ∀ t ∈ S, L t = φ ^ (1 - α)⁻¹ * A t ∧ HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t) t := by
  intro t ht
  have h' := simonKremer_reduction (by linarith) hφ h t ht
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ = 1 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith)]
  rw [he, add_zero, Real.rpow_one, mul_one] at h'
  exact h'

/-- Acemoglu (4.4), MS p. 134: every path of the corrected model on `[0, ∞)` is
`A(t) = exp(λ φ^{1/(1−α)} t) A(0)`. -/
theorem equation_4_4 {α φ lam : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y (Ici 0)) :
    ∀ t, 0 ≤ t → A t = Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A 0 :=
  simonKremer_exp_unique fun t ht => (equation_4_3 hα1 hφ h t ht).2

/-- Existence for (4.4): from any `A(0) > 0` the exponential path, with `L = φ^{1/(1−α)} A` and
`Y = A^{1−α} L^α`, is a path of the corrected model for all dates. -/
theorem equation_4_4_exists {α φ lam A0 : ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hA0 : 0 < A0) :
    ∃ A L Y : ℝ → ℝ, simonKremerModel (1 - α) 1 0 α φ lam A L Y univ ∧ A 0 = A0 ∧
      ∀ t, A t = Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A0 := by
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ + 0 = 1 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith), add_zero]
  refine ⟨_, _, _, simonKremer_model_of_path (S := univ) (μ := 0) (θ := 1 - α) (β := 1)
    (lam := lam) (by linarith) hφ (A := fun t => Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A0)
    (fun t _ => by positivity) (fun t _ => ?_), by simp, fun t => rfl⟩
  rw [he, Real.rpow_one, mul_one]
  have := (((hasDerivAt_id t).const_mul (lam * φ ^ (1 - α)⁻¹)).exp).mul_const A0
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- Acemoglu (4.5), MS p. 135 (corrected technology): `Y = φ^{α/(1−α)} A`; on an open set of
dates income grows at the constant rate `λ φ^{1/(1−α)}` (the text's "constant level" means
"rate"). -/
theorem equation_4_5 {α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y S) :
    (∀ t ∈ S, Y t = φ ^ (α / (1 - α)) * A t) ∧
      (IsOpen S → ∀ t ∈ S, HasDerivAt Y (lam * φ ^ (1 - α)⁻¹ * Y t) t) := by
  have hY : ∀ t ∈ S, Y t = φ ^ (α / (1 - α)) * A t := by
    intro t ht
    obtain ⟨-, -, -, hLY, -⟩ := h t ht
    have hL := (equation_4_3 hα1 hφ h t ht).1
    rw [Real.rpow_one] at hLY
    have h1 : 1 - α ≠ 0 := by linarith
    have hexp : α / (1 - α) = (1 - α)⁻¹ - 1 := by field_simp; ring
    rw [hexp, Real.rpow_sub_one hφ.ne', div_mul_eq_mul_div, eq_div_iff hφ.ne', ← hL, hLY]
    ring
  refine ⟨hY, fun hS t ht => ?_⟩
  have hd := ((equation_4_3 hα1 hφ h t ht).2.const_mul (φ ^ (α / (1 - α))))
  have hev : Y =ᶠ[𝓝 t] fun u => φ ^ (α / (1 - α)) * A u :=
    Filter.eventually_of_mem (hS.mem_nhds ht) hY
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hY t ht]
  ring

/-- Acemoglu (4.7), MS p. 135 (corrected technology with (4.6)): any path on `[0, T)` with
`A(0) > 0` has `T ≤ t* = 1/(λ φ^{1/(1−α)} A(0))` and `A(t) = 1/(A(0)^{−1} − λ φ^{1/(1−α)} t)`. -/
theorem equation_4_7 {α φ lam T : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (h0 : (0 : ℝ) ∈ Ico 0 T) (h : simonKremerModel (1 - α) 1 1 α φ lam A L Y (Ico 0 T)) :
    T ≤ (lam * φ ^ (1 - α)⁻¹ * A 0)⁻¹ ∧
      ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹ := by
  have hred := simonKremer_reduction (by linarith) hφ h
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ + 1 = 2 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith)]; norm_num
  have hd : ∀ t ∈ Ico 0 T, HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t ^ (2 : ℝ)) t := by
    intro t ht
    have := (hred t ht).2
    rwa [he, mul_one] at this
  have hpos : ∀ t ∈ Ico 0 T, 0 < A t := fun t ht => (h t ht).1
  have hA0 := hpos 0 h0
  have hc : 0 < lam * φ ^ (1 - α)⁻¹ := by positivity
  constructor
  · have := simonKremer_power_lifespan hc (by norm_num : (1 : ℝ) < 2) hA0 hpos hd
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at this
    rw [mul_inv]
    convert this using 1
    field_simp
    ring
  · intro t ht
    rw [simonKremer_power_unique (by norm_num : (2 : ℝ) ≠ 1) hpos hd t ht,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, show (-1 : ℝ)⁻¹ = -1 by norm_num,
      Real.rpow_neg_one]
    ring

/-- Existence and blow-up for (4.7): from any `A(0) > 0` the path
`A(t) = 1/(A(0)^{−1} − λ φ^{1/(1−α)} t)` is a path of the corrected model with (4.6) on all dates
`t < t* = 1/(λ φ^{1/(1−α)} A(0))`, and `A(t) → ∞` as `t ↑ t*` ("take-off"). -/
theorem equation_4_7_exists {α φ lam A0 : ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (hA0 : 0 < A0) :
    ∃ A L Y : ℝ → ℝ,
      simonKremerModel (1 - α) 1 1 α φ lam A L Y (Iio (lam * φ ^ (1 - α)⁻¹ * A0)⁻¹) ∧
      A 0 = A0 ∧ (∀ t < (lam * φ ^ (1 - α)⁻¹ * A0)⁻¹, A t = (A0⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹) ∧
      Tendsto A (𝓝[<] (lam * φ ^ (1 - α)⁻¹ * A0)⁻¹) atTop := by
  set c := lam * φ ^ (1 - α)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ + 1 = 2 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith)]; norm_num
  have hTs : A0 ^ ((1 : ℝ) - 2) / ((2 - 1) * c) = (c * A0)⁻¹ := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    ring
  have hpath : ∀ t, simonKremerPowerPath c 2 A0 t = (A0⁻¹ - c * t)⁻¹ := by
    intro t
    unfold simonKremerPowerPath
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, show (-1 : ℝ)⁻¹ = -1 by norm_num,
      Real.rpow_neg_one]
    ring
  have hb : ∀ t < (c * A0)⁻¹, 0 < A0 ^ ((1 : ℝ) - 2) + (1 - 2) * c * t := by
    intro t ht
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_inv] at ht
    have : c * t < A0⁻¹ := by
      calc c * t < c * (c⁻¹ * A0⁻¹) := mul_lt_mul_of_pos_left ht hc
        _ = A0⁻¹ := by field_simp
    linarith
  refine ⟨_, _, _, simonKremer_model_of_path (S := Iio (c * A0)⁻¹) (μ := 1) (θ := 1 - α)
    (β := 1) (lam := lam) (by linarith) hφ (A := simonKremerPowerPath c 2 A0)
    (fun t ht => (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).1)
    (fun t ht => ?_), simonKremerPowerPath_zero (by norm_num) hA0, fun t _ => hpath t, ?_⟩
  · rw [he, mul_one]
    exact (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).2
  · rw [← hTs]
    exact simonKremer_powerPath_tendsto hc (by norm_num)

/-- Uniqueness for the reduced equation `Ȧ = c A²` behind (4.7), without assuming positivity:
any solution on `[0, T)` with `A(0) > 0` is increasing, hence positive, so `T ≤ 1/(c A(0))` and
`A(t) = 1/(A(0)^{−1} − c t)`. -/
theorem equation_4_7_unique {c T : ℝ} (hc : 0 < c) {A : ℝ → ℝ} (hA0 : 0 < A 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ 2) t) :
    T ≤ (c * A 0)⁻¹ ∧ ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - c * t)⁻¹ := by
  have hmono : MonotoneOn A (Ico 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 T)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Ico] at ht
      exact (hd t (Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hd t (Ioo_subset_Ico_self ht)).deriv]
      positivity
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨hT.trans (by positivity), fun t ht => absurd (ht.1.trans_lt ht.2) (by linarith)⟩
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hpos : ∀ t ∈ Ico 0 T, 0 < A t := fun t ht => hA0.trans_le (hmono h0 ht ht.1)
  have hd' : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ (2 : ℝ)) t := by
    intro t ht
    rw [Real.rpow_two]
    exact hd t ht
  constructor
  · have := simonKremer_power_lifespan hc (by norm_num : (1 : ℝ) < 2) hA0 hpos hd'
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at this
    convert this using 1
    field_simp
    ring
  · intro t ht
    rw [simonKremer_power_unique (by norm_num : (2 : ℝ) ≠ 1) hpos hd' t ht,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, show (-1 : ℝ)⁻¹ = -1 by norm_num,
      Real.rpow_neg_one]
    ring

/-- General existence with blow-up for `p > 1`, `c > 0`, `A₀ > 0`: the explicit path solves
`Ȧ = c A^p` on `t < T* = A₀^{1−p}/((p−1)c)`, starts at `A₀` and tends to `+∞` at `T*`. -/
theorem simonKremer_power_exists_blowup {c p A0 : ℝ} (hc : 0 < c) (hp : 1 < p) (hA0 : 0 < A0) :
    (∀ t < A0 ^ (1 - p) / ((p - 1) * c), 0 < simonKremerPowerPath c p A0 t ∧
      HasDerivAt (simonKremerPowerPath c p A0) (c * simonKremerPowerPath c p A0 t ^ p) t) ∧
      simonKremerPowerPath c p A0 0 = A0 ∧
      Tendsto (simonKremerPowerPath c p A0) (𝓝[<] (A0 ^ (1 - p) / ((p - 1) * c))) atTop := by
  refine ⟨fun t ht => simonKremer_powerPath_hasDerivAt (ne_of_gt hp) ?_,
    simonKremerPowerPath_zero (ne_of_gt hp) hA0, simonKremer_powerPath_tendsto hc hp⟩
  have hpc : 0 < (p - 1) * c := mul_pos (by linarith) hc
  rw [lt_div_iff₀ hpc] at ht
  nlinarith

/-! ### The printed technology `Y = A L^α` -/

theorem simonKremer_rpow_half_four : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- With the printed technology `Y = A L^α` (`θ = 1`), population is
`L = (φ A)^{1/(1−α)}` and `Ȧ = λ φ^{1/(1−α)} A^{1/(1−α) + μ}`: superlinear in `A`. -/
theorem simonKremer_printed_reduction {μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα1 : α < 1)
    (hφ : 0 < φ) (h : simonKremerModel 1 1 μ α φ lam A L Y S) :
    ∀ t ∈ S, L t = φ ^ (1 - α)⁻¹ * A t ^ (1 - α)⁻¹ ∧
      HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t ^ ((1 - α)⁻¹ + μ)) t := by
  intro t ht
  have := simonKremer_reduction (by linarith) hφ h t ht
  simp only [mul_one, one_mul] at this
  exact this

/-- Acemoglu (4.3), MS p. 134, is false for the printed technology `Y = A L^α`: with `α = 1/2`,
`φ = 1`, `A = 2` the population is `L = 4`, not `φ^{1/(1−α)} A = 2` (so `Ȧ = λ L ≠ λ φ^{1/(1−α)} A`
for `λ ≠ 0`). -/
theorem equation_4_3_printed_false :
    ¬ ∀ α φ A L Y : ℝ, 0 < α → α < 1 → 0 < φ → 0 < A → 0 < L → Y = A * L ^ α → L = φ * Y →
      L = φ ^ (1 - α)⁻¹ * A := by
  intro h
  have := h (1 / 2) 1 2 4 4 (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by rw [simonKremer_rpow_half_four]; norm_num) (by norm_num)
  rw [Real.one_rpow] at this
  norm_num at this

/-- Acemoglu (4.5), MS p. 135, is false for the printed technology: in the same example
`Y = 4 ≠ φ^{α/(1−α)} A = 2`. -/
theorem equation_4_5_printed_false :
    ¬ ∀ α φ A L Y : ℝ, 0 < α → α < 1 → 0 < φ → 0 < A → 0 < L → Y = A * L ^ α → L = φ * Y →
      Y = φ ^ (α / (1 - α)) * A := by
  intro h
  have := h (1 / 2) 1 2 4 4 (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by rw [simonKremer_rpow_half_four]; norm_num) (by norm_num)
  rw [Real.one_rpow] at this
  norm_num at this

/-- Acemoglu (4.4), MS p. 134, fails for the printed technology in the strongest sense: with
`Y = A L^α`, (4.1) and (4.2), there is **no** path on `[0, ∞)` at all (it explodes in finite
time, `simonKremer_printed_blowup`), so in particular not the exponential one. -/
theorem equation_4_4_printed_false {α φ lam : ℝ} (hα : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hlam : 0 < lam) : ¬ ∃ A L Y : ℝ → ℝ, simonKremerModel 1 1 0 α φ lam A L Y (Ici 0) := by
  rintro ⟨A, L, Y, h⟩
  have hred := simonKremer_printed_reduction hα1 hφ h
  have hp : 1 < (1 - α)⁻¹ + 0 := by
    rw [add_zero]
    exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc : 0 < lam * φ ^ (1 - α)⁻¹ := by positivity
  have hsub : Ico 0 (A 0 ^ (1 - ((1 - α)⁻¹ + 0)) / (((1 - α)⁻¹ + 0 - 1) * (lam * φ ^ (1 - α)⁻¹))
      + 1) ⊆ Ici 0 := fun t ht => ht.1
  have := simonKremer_power_lifespan hc hp (h 0 (Set.mem_Ici.mpr le_rfl)).1
    (fun t ht => (h t (hsub ht)).1)
    (fun t ht => (hred t (hsub ht)).2)
  linarith

/-- The printed model's actual dynamics: with `Y = A L^α`, (4.1), (4.2) and `A(0) = A₀ > 0`, every
path on `[0, T)` has `T ≤ T₁ = A₀^{1−p}/((p−1) λ φ^{1/(1−α)})` with `p = 1/(1−α)` (that is,
`T₁ = (1−α)/(α λ φ^{1/(1−α)} A₀^{α/(1−α)})`), and a path on `[0, T₁)` exists along which `A → ∞`
as `t ↑ T₁`. -/
theorem simonKremer_printed_blowup {α φ lam A0 : ℝ} (hα : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hlam : 0 < lam) (hA0 : 0 < A0) :
    (∀ (A L Y : ℝ → ℝ) (T : ℝ), simonKremerModel 1 1 0 α φ lam A L Y (Ico 0 T) → A 0 = A0 →
      T ≤ A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹))) ∧
    ∃ A L Y : ℝ → ℝ, simonKremerModel 1 1 0 α φ lam A L Y
      (Iio (A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹)))) ∧ A 0 = A0 ∧
      Tendsto A (𝓝[<] (A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹))))
        atTop := by
  have hp : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc : 0 < lam * φ ^ (1 - α)⁻¹ := by positivity
  have hTs : 0 < A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹)) := by
    have := Real.rpow_pos_of_pos hA0 (1 - (1 - α)⁻¹)
    have : 0 < (1 - α)⁻¹ - 1 := by linarith
    positivity
  obtain ⟨hex, h0, hlim⟩ := simonKremer_power_exists_blowup hc hp hA0
  refine ⟨fun A L Y T h hA => ?_, ?_⟩
  · rcases le_or_gt T 0 with hT | hT
    · linarith
    have hred := simonKremer_printed_reduction hα1 hφ h
    have := simonKremer_power_lifespan hc hp (by rw [hA]; exact hA0) (fun t ht => (h t ht).1)
      (fun t ht => by simpa using (hred t ht).2)
    rwa [hA] at this
  · refine ⟨_, _, _, simonKremer_model_of_path (μ := 0) (θ := 1) (β := 1) (lam := lam)
      (A := simonKremerPowerPath (lam * φ ^ (1 - α)⁻¹) (1 - α)⁻¹ A0)
      (by linarith) hφ (fun t ht => (hex t ht).1) (fun t ht => ?_), h0, hlim⟩
    simp only [mul_one, one_mul, add_zero]
    exact (hex t ht).2

/-- Acemoglu (4.7), MS p. 135, is false for the printed technology with (4.6): for `α = 1/2`,
`φ = λ = 1`, `A(0) = 2` the printed model reduces to `Ȧ = A³` and has a path on `[0, 1/8)`;
at `t = 1/16` it equals `√8`, while (4.7) gives `16/7`. -/
theorem equation_4_7_printed_false :
    ¬ ∀ α φ lam : ℝ, 0 < α → α < 1 → 0 < φ → 0 < lam → ∀ (A L Y : ℝ → ℝ) (T : ℝ),
      simonKremerModel 1 1 1 α φ lam A L Y (Ico 0 T) →
      ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹ := by
  intro h
  have hb : ∀ t ∈ Ico (0 : ℝ) (1 / 8), 0 < (2 : ℝ) ^ (1 - (3 : ℝ)) + (1 - 3) * 1 * t := by
    intro t ht
    rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]
    linarith [ht.2]
  have hmodel := simonKremer_model_of_path (μ := 1) (θ := 1) (β := 1) (α := 1 / 2) (φ := 1)
    (lam := 1) (S := Ico 0 (1 / 8)) (by norm_num) one_pos
    (A := simonKremerPowerPath 1 3 2)
    (fun t ht => (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).1) (fun t ht => by
      have he : (1 : ℝ) * 1 * (1 - 1 / 2 * 1)⁻¹ + 1 = 3 := by norm_num
      rw [he, Real.one_rpow, mul_one]
      exact (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).2)
  have := h (1 / 2) 1 1 (by norm_num) (by norm_num) one_pos one_pos _ _ _ _ hmodel (1 / 16)
    ⟨by norm_num, by norm_num⟩
  rw [simonKremerPowerPath_zero (by norm_num) (by norm_num), Real.one_rpow] at this
  unfold simonKremerPowerPath at this
  rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two] at this
  have h2 := congrArg (fun x : ℝ => x ^ (-2 : ℝ)) this
  rw [Real.rpow_inv_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
    Real.rpow_two] at h2
  norm_num at h2

/-! ### Exercises 4.1–4.3 -/

/-- Acemoglu, Exercise 4.1, MS p. 174: derive (4.3) and (4.4) (corrected technology). -/
theorem exercise_4_1 {α φ lam : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y (Ici 0)) :
    (∀ t, 0 ≤ t → HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t) t) ∧
      ∀ t, 0 ≤ t → A t = Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A 0 :=
  ⟨fun t ht => (equation_4_3 hα1 hφ h t ht).2, equation_4_4 hα1 hφ h⟩

/-- Acemoglu, Exercise 4.2 (analytic part), MS p. 174: derive (4.7) (corrected technology). In
contrast to (4.4), whose path exists for all dates (`equation_4_4_exists`), every path explodes
by `t* = 1/(λ φ^{1/(1−α)} A(0))`, and one exists up to `t*` (`equation_4_7_exists`). -/
theorem exercise_4_2 {α φ lam T : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (h0 : (0 : ℝ) ∈ Ico 0 T) (h : simonKremerModel (1 - α) 1 1 α φ lam A L Y (Ico 0 T)) :
    T ≤ (lam * φ ^ (1 - α)⁻¹ * A 0)⁻¹ ∧
      ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹ :=
  equation_4_7 hα1 hφ hlam h0 h

/-- Acemoglu, Exercise 4.3(1), MS p. 174: under (4.2) income per capita is `Y/L = 1/φ` at every
date, whatever the technology and whether (4.1) or (4.6) holds. -/
theorem exercise_4_3_1 {θ μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hφ : 0 < φ)
    (h : simonKremerModel θ 1 μ α φ lam A L Y S) : ∀ t ∈ S, Y t / L t = φ⁻¹ := by
  intro t ht
  obtain ⟨-, hL, -, hLY, -⟩ := h t ht
  rw [Real.rpow_one] at hLY
  have hY : Y t ≠ 0 := by
    rintro hY
    rw [hY, mul_zero] at hLY
    linarith
  rw [hLY]
  field_simp

/-- Acemoglu, Exercise 4.3(2), MS p. 175, population: with `L = φ Y^β`, `β ∈ (0,1)` and the
corrected technology, `L = φ^{1/(1−αβ)} A^{(1−α)β/(1−αβ)}`, and the exponent lies in `(0, 1)`. -/
theorem exercise_4_3_2_population {β μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα : 0 ≤ α)
    (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) β μ α φ lam A L Y S) :
    (0 < (1 - α) * β * (1 - α * β)⁻¹ ∧ (1 - α) * β * (1 - α * β)⁻¹ < 1) ∧
      ∀ t ∈ S, L t = φ ^ (1 - α * β)⁻¹ * A t ^ ((1 - α) * β * (1 - α * β)⁻¹) := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have h1α : 0 < 1 - α := by linarith
  refine ⟨⟨by positivity, ?_⟩, fun t ht => (simonKremer_reduction hαβ hφ h t ht).1⟩
  rw [mul_inv_lt_iff₀ h1]
  nlinarith

/-- Acemoglu, Exercise 4.3(2), income per capita: `Y/L = φ^{−(1−α)/(1−αβ)} A^{(1−α)(1−β)/(1−αβ)}`
with a positive exponent, so income per capita rises with technology (unlike Exercise 4.3(1)). -/
theorem exercise_4_3_2_income {β μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα : 0 ≤ α)
    (hα1 : α < 1) (hβ1 : β < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) β μ α φ lam A L Y S) :
    0 < (1 - α) * (1 - β) * (1 - α * β)⁻¹ ∧
      ∀ t ∈ S, Y t / L t =
        φ ^ (-((1 - α) * (1 - α * β)⁻¹)) * A t ^ ((1 - α) * (1 - β) * (1 - α * β)⁻¹) := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  refine ⟨by positivity, fun t ht => ?_⟩
  obtain ⟨hA, hL, hY, -, -⟩ := h t ht
  have hLf := (simonKremer_reduction hαβ hφ h t ht).1
  have he : (1 - α * β)⁻¹ * (1 - α * β) = 1 := inv_mul_cancel₀ h1.ne'
  have hlogL : Real.log (L t) = (1 - α * β)⁻¹ * Real.log φ +
      (1 - α) * β * (1 - α * β)⁻¹ * Real.log (A t) := by
    rw [hLf]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  have hlogY : Real.log (Y t) = (1 - α) * Real.log (A t) + α * Real.log (L t) := by
    rw [hY]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  have hYpos : 0 < Y t := by rw [hY]; positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow]
  linear_combination hlogY + (α - 1) * hlogL - (1 - α) * Real.log (A t) * he

/-- Acemoglu, Exercise 4.3(2) under (4.1): with `p = (1−α)β/(1−αβ) < 1` and
`c = λ φ^{1/(1−αβ)}`, every path on `[0, ∞)` is the explicit sublinear path, technology grows
without bound, and its growth rate `Ȧ/A = c A^{p−1}` tends to zero (no take-off). -/
theorem exercise_4_3_2_linear {β α φ lam : ℝ} {A L Y : ℝ → ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (h : simonKremerModel (1 - α) β 0 α φ lam A L Y (Ici 0)) :
    (∀ t, 0 ≤ t → A t = simonKremerPowerPath (lam * φ ^ (1 - α * β)⁻¹)
      ((1 - α) * β * (1 - α * β)⁻¹) (A 0) t) ∧ Tendsto A atTop atTop ∧
      Tendsto (fun t => lam * φ ^ (1 - α * β)⁻¹ * A t ^ ((1 - α) * β * (1 - α * β)⁻¹) / A t)
        atTop (𝓝 0) := by
  have hαβ : α * β < 1 := by nlinarith
  obtain ⟨⟨-, hp1⟩, -⟩ := exercise_4_3_2_population hα hα1 hβ hβ1 hφ h
  have hred := simonKremer_reduction hαβ hφ h
  set c := lam * φ ^ (1 - α * β)⁻¹ with hcdef
  set p := (1 - α) * β * (1 - α * β)⁻¹ with hpdef
  have hc : 0 < c := by positivity
  have hA0 : 0 < A 0 := (h 0 (Set.mem_Ici.mpr le_rfl)).1
  have hd : ∀ t, 0 ≤ t → HasDerivAt A (c * A t ^ p) t := fun t ht => by
    simpa using (hred t ht).2
  have huniq : ∀ t, 0 ≤ t → A t = simonKremerPowerPath c p (A 0) t := by
    intro t ht
    exact simonKremer_power_unique (T := t + 1) (ne_of_lt hp1) (fun u hu => (h u hu.1).1)
      (fun u hu => hd u hu.1) t ⟨ht, by linarith⟩
  obtain ⟨hsol, htop, hrate⟩ := simonKremer_power_sublinear hc hp1 hA0
  have hev : ∀ᶠ t in atTop, simonKremerPowerPath c p (A 0) t = A t :=
    Filter.eventually_atTop.mpr ⟨0, fun t ht => (huniq t ht).symm⟩
  refine ⟨huniq, htop.congr' hev, hrate.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 0] with t ht
  rw [huniq t ht]
  exact ((hsol t ht).2.2).symm

/-- Existence for Exercise 4.3(2) under (4.1): from any `A(0) > 0` a path on `[0, ∞)` exists. -/
theorem exercise_4_3_2_linear_exists {β α φ lam A0 : ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    (hβ1 : β < 1) (hφ : 0 < φ) (hlam : 0 < lam) (hA0 : 0 < A0) :
    ∃ A L Y : ℝ → ℝ, simonKremerModel (1 - α) β 0 α φ lam A L Y (Ici 0) ∧ A 0 = A0 := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have hp1 : (1 - α) * β * (1 - α * β)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ h1]
    nlinarith
  have hc : 0 < lam * φ ^ (1 - α * β)⁻¹ := by positivity
  obtain ⟨hsol, -, -⟩ := simonKremer_power_sublinear hc hp1 hA0
  refine ⟨_, _, _, simonKremer_model_of_path (μ := 0) (θ := 1 - α) (β := β) (lam := lam)
    hαβ hφ (fun t ht => (hsol t ht).1) (fun t ht => ?_),
    simonKremerPowerPath_zero (ne_of_lt hp1) hA0⟩
  rw [add_zero]
  exact (hsol t ht).2.1

/-- Acemoglu, Exercise 4.3(2) under (4.6): `Ȧ = c A^{1+p}` with `1 + p > 1`, so every path on
`[0, T)` has `T ≤ A(0)^{−p}/(p c)` (finite-time take-off persists), and a path exploding at that
date exists. -/
theorem exercise_4_3_2_scale {β α φ lam A0 : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 0 < φ) (hlam : 0 < lam) (hA0 : 0 < A0) :
    (∀ (A L Y : ℝ → ℝ) (T : ℝ), simonKremerModel (1 - α) β 1 α φ lam A L Y (Ico 0 T) →
      A 0 = A0 → T ≤ A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
        (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹))) ∧
    ∃ A L Y : ℝ → ℝ, simonKremerModel (1 - α) β 1 α φ lam A L Y
      (Iio (A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
        (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹)))) ∧ A 0 = A0 ∧
      Tendsto A (𝓝[<] (A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
        (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹)))) atTop := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hp0 : 0 < (1 - α) * β * (1 - α * β)⁻¹ := by positivity
  have hp : 1 < (1 - α) * β * (1 - α * β)⁻¹ + 1 := by linarith
  have hc : 0 < lam * φ ^ (1 - α * β)⁻¹ := by positivity
  have hTs : 0 < A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
      (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹)) := by
    have := Real.rpow_pos_of_pos hA0 (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1))
    have : 0 < (1 - α) * β * (1 - α * β)⁻¹ + 1 - 1 := by linarith
    positivity
  obtain ⟨hex, h0, hlim⟩ := simonKremer_power_exists_blowup hc hp hA0
  refine ⟨fun A L Y T h hA => ?_, ⟨_, _, _, simonKremer_model_of_path (μ := 1) (θ := 1 - α)
    (β := β) (lam := lam) hαβ hφ (fun t ht => (hex t ht).1) (fun t ht => (hex t ht).2), h0,
    hlim⟩⟩
  rcases le_or_gt T 0 with hT | hT
  · linarith
  have hred := simonKremer_reduction hαβ hφ h
  have := simonKremer_power_lifespan hc hp (by rw [hA]; exact hA0) (fun t ht => (h t ht).1)
    (fun t ht => (hred t ht).2)
  rwa [hA] at this

end SimonKremer

end Acemoglu.SolowData

set_option linter.style.longLine false
#print axioms Acemoglu.SolowData.solowConvElasticity
#print axioms Acemoglu.SolowData.equation_3_7
#print axioms Acemoglu.SolowData.equation_3_7_elasticity
#print axioms Acemoglu.SolowData.solowConv_comp_exp_hasDerivAt
#print axioms Acemoglu.SolowData.equation_3_8_capital
#print axioms Acemoglu.SolowData.equation_3_8_output
#print axioms Acemoglu.SolowData.equation_3_8_growth
#print axioms Acemoglu.SolowData.equation_3_8
#print axioms Acemoglu.SolowData.equation_3_8_coefficient
#print axioms Acemoglu.SolowData.equation_3_8_speed
#print axioms Acemoglu.SolowData.example_3_1
#print axioms Acemoglu.SolowData.example_3_1_numeric
#print axioms Acemoglu.SolowData.solowConv_log_bounds
#print axioms Acemoglu.SolowData.solowConv_exp_le
#print axioms Acemoglu.SolowData.example_3_1_halving
#print axioms Acemoglu.SolowData.solowConvExactPhi
#print axioms Acemoglu.SolowData.exercise_3_3
#print axioms Acemoglu.SolowData.exercise_3_3_deriv
#print axioms Acemoglu.SolowData.solowConvSecant
#print axioms Acemoglu.SolowData.solowConvSecant_of_ne
#print axioms Acemoglu.SolowData.solowConvSecant_zero
#print axioms Acemoglu.SolowData.solowConvSecant_strictMono
#print axioms Acemoglu.SolowData.solowConvExactSpeed
#print axioms Acemoglu.SolowData.solowConvExactSpeed_eq
#print axioms Acemoglu.SolowData.exercise_3_3_speed_strictAnti
#print axioms Acemoglu.SolowData.example_3_1_exact
#print axioms Acemoglu.SolowData.example_3_1_coefficient
#print axioms Acemoglu.SolowData.exercise_3_4_gap
#print axioms Acemoglu.SolowData.exercise_3_4
#print axioms Acemoglu.SolowData.exercise_3_5
#print axioms Acemoglu.SolowData.exercise_3_5_cobbDouglas
#print axioms Acemoglu.SolowData.growthAcct_clm_apply3
#print axioms Acemoglu.SolowData.growthAcct_clm_apply2
#print axioms Acemoglu.SolowData.equation_3_1
#print axioms Acemoglu.SolowData.equation_3_2
#print axioms Acemoglu.SolowData.equation_3_2_harrod
#print axioms Acemoglu.SolowData.growthAcctResidual
#print axioms Acemoglu.SolowData.growthAcct_residual_error
#print axioms Acemoglu.SolowData.exercise_3_1_bias_begin
#print axioms Acemoglu.SolowData.exercise_3_1_bias_end
#print axioms Acemoglu.SolowData.exercise_3_1_same_proportions
#print axioms Acemoglu.SolowData.exercise_3_1_cobbDouglas
#print axioms Acemoglu.SolowData.exercise_3_1_ratio
#print axioms Acemoglu.SolowData.growthAcct_ex31_hasDerivAt
#print axioms Acemoglu.SolowData.exercise_3_1_technology
#print axioms Acemoglu.SolowData.growthAcct_ex31_values
#print axioms Acemoglu.SolowData.exercise_3_1
#print axioms Acemoglu.SolowData.exercise_3_1_arbitrary
#print axioms Acemoglu.SolowData.exercise_3_2
#print axioms Acemoglu.SolowData.exercise_3_2_cobbDouglas
#print axioms Acemoglu.SolowData.exercise_3_8
#print axioms Acemoglu.SolowData.growthRegSlope
#print axioms Acemoglu.SolowData.growthReg_cov_add_left
#print axioms Acemoglu.SolowData.growthReg_cov_add_right
#print axioms Acemoglu.SolowData.growthReg_cov_sub_left
#print axioms Acemoglu.SolowData.growthReg_cov_linear
#print axioms Acemoglu.SolowData.equation_3_10_omitted_bias
#print axioms Acemoglu.SolowData.growthReg_gaussian_var
#print axioms Acemoglu.SolowData.equation_3_10_omitted_bias_instance
#print axioms Acemoglu.SolowData.growth_regression_measurement_error
#print axioms Acemoglu.SolowData.growthReg_prod_memLp
#print axioms Acemoglu.SolowData.growthReg_prod_cov
#print axioms Acemoglu.SolowData.growth_regression_measurement_error_instance
#print axioms Acemoglu.SolowData.growth_regression_measurement_bias_printed_false
#print axioms Acemoglu.SolowData.growth_regression_attenuation
#print axioms Acemoglu.SolowData.growth_regression_endogenous_control
#print axioms Acemoglu.SolowData.growth_regression_endogenous_control_instance
#print axioms Acemoglu.SolowData.assumption_1_prime
#print axioms Acemoglu.SolowData.assumption_1_prime.mk
#print axioms Acemoglu.SolowData.assumption_1_prime.nonneg
#print axioms Acemoglu.SolowData.assumption_1_prime.continuous
#print axioms Acemoglu.SolowData.assumption_1_prime.smooth
#print axioms Acemoglu.SolowData.assumption_1_prime.FK_pos
#print axioms Acemoglu.SolowData.assumption_1_prime.FH_pos
#print axioms Acemoglu.SolowData.assumption_1_prime.FX_pos
#print axioms Acemoglu.SolowData.assumption_1_prime.FKK_neg
#print axioms Acemoglu.SolowData.assumption_1_prime.FHH_neg
#print axioms Acemoglu.SolowData.assumption_1_prime.FXX_neg
#print axioms Acemoglu.SolowData.assumption_1_prime.crs
#print axioms Acemoglu.SolowData.assumption_2_prime
#print axioms Acemoglu.SolowData.assumption_2_prime.mk
#print axioms Acemoglu.SolowData.assumption_2_prime.inada_K_zero
#print axioms Acemoglu.SolowData.assumption_2_prime.inada_K_top
#print axioms Acemoglu.SolowData.assumption_2_prime.inada_H_zero
#print axioms Acemoglu.SolowData.assumption_2_prime.inada_H_top
#print axioms Acemoglu.SolowData.assumption_2_prime.inada_X_zero
#print axioms Acemoglu.SolowData.assumption_2_prime.inada_X_top
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.mk
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.monoK
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.monoH
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.monoX
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.pos
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.crs
#print axioms Acemoglu.SolowData.augmented_strictMonoOn_of_deriv_pos
#print axioms Acemoglu.SolowData.assumption_1_prime.monotoneCRS
#print axioms Acemoglu.SolowData.AugmentedMonotoneCRS.swap
#print axioms Acemoglu.SolowData.augmented_ratio_upper
#print axioms Acemoglu.SolowData.augmented_ratio_lower
#print axioms Acemoglu.SolowData.augmented_twoPower
#print axioms Acemoglu.SolowData.augmentedCD
#print axioms Acemoglu.SolowData.augmentedTwoCD
#print axioms Acemoglu.SolowData.augmented_cd_term_crs
#print axioms Acemoglu.SolowData.augmented_cd_term_contDiffAt
#print axioms Acemoglu.SolowData.augmented_cd_term_continuous
#print axioms Acemoglu.SolowData.augmentedTwoCD_assumption_1_prime
#print axioms Acemoglu.SolowData.augmentedTwoCD_assumption_2_prime
#print axioms Acemoglu.SolowData.augmentedCD_eq_twoCD
#print axioms Acemoglu.SolowData.example_3_2_assumption_1_prime
#print axioms Acemoglu.SolowData.example_3_2_assumption_2_prime
#print axioms Acemoglu.SolowData.equation_3_14
#print axioms Acemoglu.SolowData.equation_3_15
#print axioms Acemoglu.SolowData.augmented_steady_ratio
#print axioms Acemoglu.SolowData.augmented_ray_value
#print axioms Acemoglu.SolowData.proposition_3_1_unique
#print axioms Acemoglu.SolowData.proposition_3_1_exists_iff
#print axioms Acemoglu.SolowData.proposition_3_1
#print axioms Acemoglu.SolowData.proposition_3_1_cobbDouglas
#print axioms Acemoglu.SolowData.augmented_counterexample_assumptions
#print axioms Acemoglu.SolowData.proposition_3_1_printed_false
#print axioms Acemoglu.SolowData.augmented_euler
#print axioms Acemoglu.SolowData.equation_3_16_3_17
#print axioms Acemoglu.SolowData.augmented_compstat_core
#print axioms Acemoglu.SolowData.exercise_3_7_monotone
#print axioms Acemoglu.SolowData.augmented_compstat_strict_core
#print axioms Acemoglu.SolowData.exercise_3_7_strict
#print axioms Acemoglu.SolowData.exercise_3_7_sk
#print axioms Acemoglu.SolowData.exercise_3_7_sh
#print axioms Acemoglu.SolowData.exercise_3_7_n
#print axioms Acemoglu.SolowData.augmented_law_of_motion
#print axioms Acemoglu.SolowData.augmented_law_of_motion_h
#print axioms Acemoglu.SolowData.augmented_max_barrier
#print axioms Acemoglu.SolowData.augmented_path_pos
#print axioms Acemoglu.SolowData.augmented_ratio_exp
#print axioms Acemoglu.SolowData.augmented_upper_barrier
#print axioms Acemoglu.SolowData.augmented_lower_barrier
#print axioms Acemoglu.SolowData.augmented_global_stability
#print axioms Acemoglu.SolowData.proposition_3_2
#print axioms Acemoglu.SolowData.exercise_3_6
#print axioms Acemoglu.SolowData.proposition_3_2_steady_path
#print axioms Acemoglu.SolowData.proposition_3_2_printed_false
#print axioms Acemoglu.SolowData.cdSteadyK
#print axioms Acemoglu.SolowData.cdSteadyH
#print axioms Acemoglu.SolowData.cdSteadyK_pos
#print axioms Acemoglu.SolowData.cdSteadyH_pos
#print axioms Acemoglu.SolowData.cdSteadyK_log
#print axioms Acemoglu.SolowData.cdSteadyH_log
#print axioms Acemoglu.SolowData.augmentedCD_eq_of_log
#print axioms Acemoglu.SolowData.equation_3_19
#print axioms Acemoglu.SolowData.equation_3_20
#print axioms Acemoglu.SolowData.equation_3_20_printed_false
#print axioms Acemoglu.SolowData.example_3_2_comparative_statics
#print axioms Acemoglu.SolowData.section_3_4_nesting
#print axioms Acemoglu.SolowData.section_3_4_nesting_printed_false
#print axioms Acemoglu.SolowData.equation_3_21
#print axioms Acemoglu.SolowData.equation_3_22
#print axioms Acemoglu.SolowData.equation_3_23
#print axioms Acemoglu.SolowData.section_3_4_basic_regression
#print axioms Acemoglu.SolowData.section_3_4_implied_alpha
#print axioms Acemoglu.SolowData.section_3_4_implied_alpha_beta
#print axioms Acemoglu.SolowData.section_3_4_implied_alpha_value
#print axioms Acemoglu.SolowData.section_3_4_schooling_coefficient
#print axioms Acemoglu.SolowData.section_3_4_schooling_coefficient_printed_false
#print axioms Acemoglu.SolowData.augmented_exp_gt
#print axioms Acemoglu.SolowData.augmented_exp_lt
#print axioms Acemoglu.SolowData.section_3_4_log_gap
#print axioms Acemoglu.SolowData.section_3_4_income_ratio
#print axioms Acemoglu.SolowData.section_3_4_mincer_ratio
#print axioms Acemoglu.SolowData.equation_3_24
#print axioms Acemoglu.SolowData.humanCapitalStock
#print axioms Acemoglu.SolowData.section_3_5_human_capital
#print axioms Acemoglu.SolowData.hallJonesOutput
#print axioms Acemoglu.SolowData.hallJonesOutput_pos
#print axioms Acemoglu.SolowData.hallJonesOutput_log
#print axioms Acemoglu.SolowData.hallJones_eq_of_log
#print axioms Acemoglu.SolowData.equation_3_25
#print axioms Acemoglu.SolowData.section_3_5_capital_ratio
#print axioms Acemoglu.SolowData.section_3_5_wage
#print axioms Acemoglu.SolowData.section_3_5_income
#print axioms Acemoglu.SolowData.section_3_5_income_printed_false
#print axioms Acemoglu.SolowData.section_3_5_productivity_ratio
#print axioms Acemoglu.SolowData.section_3_5_predicted_base
#print axioms Acemoglu.SolowData.equation_3_28
#print axioms Acemoglu.SolowData.equation_3_28_printed_false
#print axioms Acemoglu.SolowData.exercise_3_9_1
#print axioms Acemoglu.SolowData.exercise_3_9_2
#print axioms Acemoglu.SolowData.exercise_3_10
#print axioms Acemoglu.SolowData.exercise_3_11_1
#print axioms Acemoglu.SolowData.exercise_3_11_4
#print axioms Acemoglu.SolowData.treflerMap
#print axioms Acemoglu.SolowData.treflerMap_apply
#print axioms Acemoglu.SolowData.equation_3_29_sum_zero
#print axioms Acemoglu.SolowData.equation_3_29_idempotent
#print axioms Acemoglu.SolowData.equation_3_29_ker
#print axioms Acemoglu.SolowData.equation_3_29_solutions
#print axioms Acemoglu.SolowData.equation_3_29_solvable_iff
#print axioms Acemoglu.SolowData.equation_3_29_rank
#print axioms Acemoglu.SolowData.equation_3_29_productivity
#print axioms Acemoglu.SolowData.equation_3_29_normalised
#print axioms Acemoglu.SolowData.equation_3_29_printed_false
#print axioms Acemoglu.SolowData.simonKremer_power_invariant
#print axioms Acemoglu.SolowData.simonKremer_power_unique
#print axioms Acemoglu.SolowData.simonKremer_power_lifespan
#print axioms Acemoglu.SolowData.simonKremerPowerPath
#print axioms Acemoglu.SolowData.simonKremerPowerPath_zero
#print axioms Acemoglu.SolowData.simonKremer_powerPath_hasDerivAt
#print axioms Acemoglu.SolowData.simonKremer_powerPath_tendsto
#print axioms Acemoglu.SolowData.simonKremer_power_sublinear
#print axioms Acemoglu.SolowData.simonKremer_exp_unique
#print axioms Acemoglu.SolowData.simonKremerModel
#print axioms Acemoglu.SolowData.simonKremer_fixedPoint
#print axioms Acemoglu.SolowData.simonKremer_reduction
#print axioms Acemoglu.SolowData.simonKremer_model_of_path
#print axioms Acemoglu.SolowData.equation_4_3
#print axioms Acemoglu.SolowData.equation_4_4
#print axioms Acemoglu.SolowData.equation_4_4_exists
#print axioms Acemoglu.SolowData.equation_4_5
#print axioms Acemoglu.SolowData.equation_4_7
#print axioms Acemoglu.SolowData.equation_4_7_exists
#print axioms Acemoglu.SolowData.equation_4_7_unique
#print axioms Acemoglu.SolowData.simonKremer_power_exists_blowup
#print axioms Acemoglu.SolowData.simonKremer_rpow_half_four
#print axioms Acemoglu.SolowData.simonKremer_printed_reduction
#print axioms Acemoglu.SolowData.equation_4_3_printed_false
#print axioms Acemoglu.SolowData.equation_4_5_printed_false
#print axioms Acemoglu.SolowData.equation_4_4_printed_false
#print axioms Acemoglu.SolowData.simonKremer_printed_blowup
#print axioms Acemoglu.SolowData.equation_4_7_printed_false
#print axioms Acemoglu.SolowData.exercise_4_1
#print axioms Acemoglu.SolowData.exercise_4_2
#print axioms Acemoglu.SolowData.exercise_4_3_1
#print axioms Acemoglu.SolowData.exercise_4_3_2_population
#print axioms Acemoglu.SolowData.exercise_4_3_2_income
#print axioms Acemoglu.SolowData.exercise_4_3_2_linear
#print axioms Acemoglu.SolowData.exercise_4_3_2_linear_exists
#print axioms Acemoglu.SolowData.exercise_4_3_2_scale
