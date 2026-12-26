/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow
import Solow1956
import AcemogluDifferentialEquations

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
