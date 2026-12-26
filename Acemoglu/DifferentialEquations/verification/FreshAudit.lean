import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import DifferenceEquations.Scalar
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Appendix B.1–B.2: eigenvalues and integrals

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, Sections B.1 and B.2
(MS pp. 1161–1164), with Exercise B.1.

* §B.1 (MS pp. 1161–1162): a matrix is invertible iff its determinant is nonzero
  (`section_B_1_isUnit_iff_det_ne_zero`, `section_B_1_det_ne_zero_iff_ker`,
  `section_B_1_inv_mul`); an invertible matrix has no zero (complex) eigenvalue
  (`section_B_1_eigenvalue_ne_zero`); eigenvectors may be rescaled
  (`section_B_1_eigenvector_smul`); `n` distinct real eigenvalues give `P⁻¹ A P = D`
  (`section_B_1_diagonalize`, `section_B_1_diagonalize_of_det`).
* Theorem B.1 (FTC I): `theorem_B_1` (continuity of the primitive and one-sided derivative at
  every point of `[a,b]` where `f` is continuous), `theorem_B_1_interior` (two-sided derivative).
  Riemann integrability is replaced by (Lebesgue) interval integrability, which is weaker.
* Theorem B.2 (FTC II): `theorem_B_2` (existence of a primitive), `theorem_B_2_antiderivative`
  (any antiderivative).
* Theorem B.3 (integration by parts): `theorem_B_3`.
* Theorem B.4 (Leibniz's rule): false as printed, `theorem_B_4_printed_false` (a moving bump
  `leibnizBump` with `leibnizBump_integral`, `leibnizBump_eventually_zero`); corrected with jointly
  continuous `f` and `∂f/∂y` and differentiable variable limits, `theorem_B_4` (built from the
  constant-limit case `theorem_B_4_const` and the boundary estimate
  `leibniz_boundary_hasDerivAt_zero`); Mathlib's dominated constant-limit form,
  `theorem_B_4_dominated`.
* Exercise B.1: `exercise_B_1` (via Theorem B.3) and `exercise_B_1_mathlib`.
-/

namespace Acemoglu.DifferentialEquations

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Matrix Interval

section EigenReview

variable {n : ℕ}

/-- Acemoglu, §B.1, MS p. 1161: a square real matrix is invertible iff `det A ≠ 0`. -/
theorem section_B_1_isUnit_iff_det_ne_zero (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Acemoglu, §B.1, MS p. 1161: `det A ≠ 0` iff the only solution of `A v = 0` is `v = 0`. -/
theorem section_B_1_det_ne_zero_iff_ker (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ≠ 0 ↔ ∀ v : Fin n → ℝ, A *ᵥ v = 0 → v = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h v hv
    by_contra hne
    exact h ⟨v, hne, hv⟩
  · rintro h ⟨v, hne, hv⟩
    exact hne (h v hv)

/-- Acemoglu, §B.1, MS p. 1162: if `det A ≠ 0` then `A⁻¹ A = I`. -/
theorem section_B_1_inv_mul (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)

/-- Acemoglu, §B.1, MS p. 1162: an invertible real matrix has no zero eigenvalue (eigenvalues are
the complex roots of `det (A - ξ I) = 0`). -/
theorem section_B_1_eigenvalue_ne_zero (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) (ξ : ℂ)
    (hξ : (A.map (algebraMap ℝ ℂ) - ξ • 1).det = 0) : ξ ≠ 0 := by
  rintro rfl
  rw [zero_smul, sub_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hξ
  exact h (by simpa using hξ)

/-- Acemoglu, §B.1, MS p. 1162: a multiple of an eigenvector solves `(A - ξ I) v = 0`. -/
theorem section_B_1_eigenvector_smul (A : Matrix (Fin n) (Fin n) ℝ) (ξ lam : ℝ)
    (v : Fin n → ℝ) (hv : (A - ξ • 1) *ᵥ v = 0) : (A - ξ • 1) *ᵥ (lam • v) = 0 := by
  rw [Matrix.mulVec_smul, hv, smul_zero]

/-- Acemoglu, §B.1, MS p. 1162: if `A` has `n` distinct real eigenvalues `ξ j` with eigenvectors
`v j`, then the matrix `P = (v_1, …, v_n)` of eigenvectors (as columns) is invertible and
`P⁻¹ A P = D = diag(ξ_1, …, ξ_n)`. -/
theorem section_B_1_diagonalize (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (hξ : Function.Injective ξ) (v : Fin n → Fin n → ℝ) (hv0 : ∀ j, v j ≠ 0)
    (hv : ∀ j, A *ᵥ v j = ξ j • v j) :
    IsUnit (Matrix.of fun i j => v j i).det ∧
      (Matrix.of fun i j => v j i)⁻¹ * A * (Matrix.of fun i j => v j i) =
        Matrix.diagonal ξ := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i with hP
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) ξ hξ v fun j =>
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hv j), hv0 j⟩
  have hcol : P.col = v := by
    funext j i
    rfl
  have hunit : IsUnit P := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit, hcol]
    exact hli
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hunit
  refine ⟨hdet, ?_⟩
  have hAP : A * P = P * Matrix.diagonal ξ := by
    ext i j
    rw [Matrix.mul_diagonal]
    have := congrFun (hv j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hP, mul_comm] using this
  rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]

/-- Acemoglu, §B.1, MS p. 1162, with the eigenvectors produced from the defining equation
`det (A - ξ_j I) = 0`: `n` distinct real eigenvalues give an invertible `P` whose columns are
eigenvectors and `P⁻¹ A P = diag(ξ)`. -/
theorem section_B_1_diagonalize_of_det (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (hξ : Function.Injective ξ) (hdet : ∀ j, (A - ξ j • 1).det = 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧ P⁻¹ * A * P = Matrix.diagonal ξ ∧
      ∀ j, A *ᵥ (fun i => P i j) = ξ j • (fun i => P i j) := by
  have hex : ∀ j, ∃ w : Fin n → ℝ, w ≠ 0 ∧ (A - ξ j • 1) *ᵥ w = 0 := fun j =>
    Matrix.exists_mulVec_eq_zero_iff.mpr (hdet j)
  choose v hv0 hv using hex
  have hv' : ∀ j, A *ᵥ v j = ξ j • v j := by
    intro j
    have := hv j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this
  obtain ⟨h1, h2⟩ := section_B_1_diagonalize A ξ hξ v hv0 hv'
  exact ⟨_, h1, h2, fun j => hv' j⟩

end EigenReview

section Integrals

/-- Acemoglu, Theorem B.1 (Fundamental Theorem of Calculus I), MS p. 1163: for `f` integrable on
`[a,b]`, `F x = ∫_a^x f` is continuous on `[a,b]`, and at every `x₀ ∈ [a,b]` where `f` is
continuous (within `[a,b]`) `F` is differentiable (within `[a,b]`) with `F' x₀ = f x₀`.
(Interval integrability, i.e. Lebesgue integrability, replaces Riemann integrability; every
Riemann integrable function is Lebesgue integrable.) -/
theorem theorem_B_1 (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) ∧
      ∀ x₀ ∈ Icc a b, ContinuousWithinAt f (Icc a b) x₀ →
        HasDerivWithinAt (fun x => ∫ t in a..x, f t) (f x₀) (Icc a b) x₀ := by
  have hIcc : IntegrableOn f (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  refine ⟨?_, ?_⟩
  · have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) (f := f) (by rwa [uIcc_of_le hab])
    rwa [uIcc_of_le hab] at this
  · intro x₀ hx₀ hc
    have : Fact (x₀ ∈ Icc a b) := ⟨hx₀⟩
    have hint : IntervalIntegrable f volume a x₀ :=
      hf.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hx₀.1]
        exact Icc_subset_Icc le_rfl hx₀.2)
    exact integral_hasDerivWithinAt_right hint
      ⟨Icc a b, self_mem_nhdsWithin, hIcc.aestronglyMeasurable⟩ hc

/-- Acemoglu, Theorem B.1, MS p. 1163, at an interior point: `F' x₀ = f x₀` (two-sided). -/
theorem theorem_B_1_interior (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hc : ContinuousAt f x₀) : HasDerivAt (fun x => ∫ t in a..x, f t) (f x₀) x₀ := by
  have hIcc : IntegrableOn f (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  have hint : IntervalIntegrable f volume a x₀ :=
    hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hx₀.1.le]
      exact Icc_subset_Icc le_rfl hx₀.2.le)
  exact integral_hasDerivAt_right hint
    ⟨Icc a b, Icc_mem_nhds hx₀.1 hx₀.2, hIcc.aestronglyMeasurable⟩ hc

/-- Acemoglu, Theorem B.2 (Fundamental Theorem of Calculus II), MS p. 1163: a continuous `f` on
`[a,b]` has a primitive `F`, differentiable on `[a,b]` (one-sided at the endpoints) with `F' = f`,
and `∫_a^b f = F b - F a`. -/
theorem theorem_B_2 (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ F : ℝ → ℝ, (∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) ∧
      ∫ x in a..b, f x = F b - F a := by
  have hint : IntervalIntegrable f volume a b :=
    (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  refine ⟨fun x => ∫ t in a..x, f t, fun x hx => (theorem_B_1 f hab hint).2 x hx (hf x hx), ?_⟩
  simp

/-- Acemoglu, Theorem B.2, MS p. 1163, for an arbitrary antiderivative: if `F` is continuous on
`[a,b]` with `F' = f` on `(a,b)` and `f` is continuous, then `∫_a^b f = F b - F a`. -/
theorem theorem_B_2_antiderivative (f F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hF' : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) : ∫ x in a..b, f x = F b - F a :=
  integral_eq_sub_of_hasDerivAt_of_le hab hF hF'
    ((hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable)

/-- Acemoglu, Theorem B.3 (integration by parts), MS p. 1164: for continuous `f, g` with
antiderivatives `F, G` on `[a,b]`, `∫ F g = F(b)G(b) - F(a)G(a) - ∫ G f`. -/
theorem theorem_B_3 (f g F G : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) :
    ∫ x in a..b, F x * g x = F b * G b - F a * G a - ∫ x in a..b, G x * f x := by
  have h := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := F) (v := G) (u' := f)
    (v' := g) (by rw [uIcc_of_le hab]; exact hF) (by rw [uIcc_of_le hab]; exact hG)
    ((hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
    ((hg.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
  rw [h]
  simp only [mul_comm (f _)]

/-- Acemoglu, Exercise B.1, MS p. 1177: for `0 < a ≤ b`,
`∫_a^b ln x dx = (b ln b - b) - (a ln a - a)`, by integration by parts (Theorem B.3) with
`F = ln`, `g = 1`. -/
theorem exercise_B_1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x = (b * Real.log b - b) - (a * Real.log a - a) := by
  have hpos : ∀ x ∈ Icc a b, 0 < x := fun x hx => ha.trans_le hx.1
  have h := theorem_B_3 (fun x => x⁻¹) (fun _ => (1 : ℝ)) Real.log (fun x => x) hab
    (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne') continuousOn_const
    (fun x hx => Real.hasDerivAt_log (hpos x hx).ne') (fun x _ => hasDerivAt_id x)
  simp only [mul_one] at h
  rw [h]
  have h2 : ∫ x in a..b, x * x⁻¹ = ∫ _ in a..b, (1 : ℝ) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    exact mul_inv_cancel₀ (hpos x hx).ne'
  rw [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Acemoglu, Exercise B.1, MS p. 1177: the same value from Mathlib's `integral_log`, valid for
all `a, b` with Mathlib's convention `log x = log |x|`, `log 0 = 0`. -/
theorem exercise_B_1_mathlib (a b : ℝ) :
    ∫ x in a..b, Real.log x = (b * Real.log b - b) - (a * Real.log a - a) := by
  rw [integral_log]
  ring

/-! ### Theorem B.4 (Leibniz's rule) -/

/-- A moving bump: for `y ≠ 0`, `x ↦ leibnizBump x y` is the parabola `6x(|y|-x)/|y|³` on
`[0,|y|]` and zero elsewhere, with integral `1`; `leibnizBump x 0 = 0`. -/
noncomputable def leibnizBump (x y : ℝ) : ℝ := 6 * max 0 (x * (|y| - x)) / |y| ^ 3

/-- For `0 < y ≤ 1` the bump has integral `1` over `[0,1]`. -/
theorem leibnizBump_integral {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ∫ x in (0 : ℝ)..1, leibnizBump x y = 1 := by
  have hc : Continuous fun x => leibnizBump x y := by
    unfold leibnizBump
    fun_prop
  rw [← integral_add_adjacent_intervals (b := y) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..y, leibnizBump x y = ∫ x in (0 : ℝ)..y, 6 * (x * (y - x)) / y ^ 3 := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hy.le] at hx
    simp only [leibnizBump, abs_of_pos hy]
    rw [max_eq_right (mul_nonneg hx.1 (by linarith [hx.2]))]
  have h2 : ∫ x in y..(1 : ℝ), leibnizBump x y = ∫ _ in y..(1 : ℝ), (0 : ℝ) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hy1] at hx
    simp only [leibnizBump, abs_of_pos hy]
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.1]))]
    simp
  have hd : ∀ x, HasDerivAt (fun x => (3 * y * x ^ 2 - 2 * x ^ 3) / y ^ 3)
      (6 * (x * (y - x)) / y ^ 3) x := by
    intro x
    have := (((hasDerivAt_pow 2 x).const_mul (3 * y)).sub
      ((hasDerivAt_pow 3 x).const_mul 2)).div_const (y ^ 3)
    convert this using 1
    push_cast
    ring
  rw [h1, h2, integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x : ℝ => 6 * (x * (y - x)) / y ^ 3).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_zero, add_zero]
  field_simp
  ring

/-- For each fixed `x`, `y ↦ leibnizBump x y` vanishes near `y = 0`. -/
theorem leibnizBump_eventually_zero (x : ℝ) : ∀ᶠ y in 𝓝 (0 : ℝ), leibnizBump x y = 0 := by
  have key : ∀ y, |y| ≤ |x| → leibnizBump x y = 0 := by
    intro y hy
    have hle : x * (|y| - x) ≤ 0 := by
      have h1 : x * |y| ≤ |x| * |y| := mul_le_mul_of_nonneg_right (le_abs_self x) (abs_nonneg y)
      have h2 : |x| * |y| ≤ |x| * |x| := mul_le_mul_of_nonneg_left hy (abs_nonneg x)
      have h3 : |x| * |x| = x * x := by rw [← sq, sq_abs, sq]
      nlinarith
    simp only [leibnizBump, max_eq_left hle, mul_zero, zero_div]
  rcases eq_or_ne x 0 with rfl | hx
  · exact Eventually.of_forall fun y => by simp [leibnizBump]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (abs_pos.mpr hx)] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    exact key y hy.le

/-- Acemoglu, Theorem B.4 (Leibniz's rule), MS p. 1164, is false as printed: continuity of `f` in
`x` and differentiability of `f` in `y` at `y₀` (for every `x`), with differentiable limits, do
not give the formula. Here `f = leibnizBump`, `[a,b] = [0,1]`, `y₀ = 0`: every `f x ·` is
differentiable at `0` with derivative `0` (it vanishes near `0`), but `∫_0^1 f(x,y) dx = 1` for
`0 < y ≤ 1` while it is `0` at `y = 0`, so the integral is not even continuous at `0`. -/
theorem theorem_B_4_printed_false :
    ¬ ∀ (f : ℝ → ℝ → ℝ) (fy : ℝ → ℝ) (a b : ℝ → ℝ) (a' b' y₀ : ℝ),
      (∀ y, Continuous fun x => f x y) → (∀ x, HasDerivAt (fun y => f x y) (fy x) y₀) →
      HasDerivAt a a' y₀ → HasDerivAt b b' y₀ →
      HasDerivAt (fun y => ∫ x in a y..b y, f x y)
        ((∫ x in a y₀..b y₀, fy x) + b' * f (b y₀) y₀ - a' * f (a y₀) y₀) y₀ := by
  intro h
  have hd := h leibnizBump (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 0 0
    (fun y => by unfold leibnizBump; fun_prop)
    (fun x => (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (leibnizBump_eventually_zero x))
    (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  have hcont := hd.continuousAt
  have h0 : (∫ x in (0 : ℝ)..1, leibnizBump x 0) = 0 := by simp [leibnizBump]
  have hlim : Tendsto (fun y => ∫ x in (0 : ℝ)..1, leibnizBump x y) (𝓝[>] 0) (𝓝 0) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [h0] using this
  have hone : Tendsto (fun y => ∫ x in (0 : ℝ)..1, leibnizBump x y) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    exact (leibnizBump_integral hy.1 hy.2.le).symm
  exact one_ne_zero (tendsto_nhds_unique hone hlim)

/-- Acemoglu, Theorem B.4, MS p. 1164, with constant limits (corrected hypotheses): if `f` and
`∂f/∂y` are jointly continuous, then `d/dy ∫_α^β f(x,y) dx = ∫_α^β ∂f/∂y(x,y) dx`. -/
theorem theorem_B_4_const (f fy : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hfy : Continuous (Function.uncurry fy))
    (hderiv : ∀ x y, HasDerivAt (fun y => f x y) (fy x y) y) (α β y₀ : ℝ) :
    HasDerivAt (fun y => ∫ x in α..β, f x y) (∫ x in α..β, fy x y₀) y₀ := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1))
    |>.exists_bound_of_continuousOn hfy.continuousOn)
  have hfx : ∀ y, Continuous fun x => f x y := fun y =>
    hf.comp (continuous_id.prodMk continuous_const)
  have hfyx : ∀ y, Continuous fun x => fy x y := fun y =>
    hfy.comp (continuous_id.prodMk continuous_const)
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := α) (b := β) (F := fun y x => f x y) (F' := fun y x => fy x y) (x₀ := y₀)
    (bound := fun _ => C) (s := Icc (y₀ - 1) (y₀ + 1))
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (hfx y).aestronglyMeasurable)
    ((hfx y₀).intervalIntegrable _ _) ((hfyx y₀).aestronglyMeasurable)
    (ae_of_all _ fun x hx y hy => hC (x, y) ⟨uIoc_subset_uIcc hx, hy⟩)
    intervalIntegrable_const (ae_of_all _ fun x _ y _ => hderiv x y)
  exact this.2

/-- Acemoglu, Theorem B.4, MS p. 1164, constant limits, Mathlib's dominated form: if `f(·,y)` is
measurable near `y₀`, `f(·,y₀)` integrable, and `∂f/∂y` exists on a neighbourhood `s` of `y₀` and
is bounded there by an integrable function, then
`d/dy ∫_α^β f(x,y) dx = ∫_α^β ∂f/∂y(x,y₀) dx` at `y₀`. -/
theorem theorem_B_4_dominated (f fy : ℝ → ℝ → ℝ) (bound : ℝ → ℝ) (α β y₀ : ℝ) {s : Set ℝ}
    (hs : s ∈ 𝓝 y₀)
    (hf_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (fun x => f x y) (volume.restrict (Ι α β)))
    (hf_int : IntervalIntegrable (fun x => f x y₀) volume α β)
    (hfy_meas : AEStronglyMeasurable (fun x => fy x y₀) (volume.restrict (Ι α β)))
    (h_bound : ∀ x ∈ Ι α β, ∀ y ∈ s, ‖fy x y‖ ≤ bound x)
    (bound_integrable : IntervalIntegrable bound volume α β)
    (h_diff : ∀ x ∈ Ι α β, ∀ y ∈ s, HasDerivAt (fun y => f x y) (fy x y) y) :
    HasDerivAt (fun y => ∫ x in α..β, f x y) (∫ x in α..β, fy x y₀) y₀ :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y x => f x y) (F' := fun y x => fy x y) hs hf_meas hf_int hfy_meas
    (ae_of_all _ h_bound) bound_integrable (ae_of_all _ h_diff)).2

/-- The moving-limit error term in Leibniz's rule: if `β` is differentiable at `y₀` and `f`,
`∂f/∂y` is jointly continuous, then `y ↦ ∫_{β y₀}^{β y} (f(x,y) - f(x,y₀)) dx` has derivative
`0` at `y₀`. -/
theorem leibniz_boundary_hasDerivAt_zero (f fy : ℝ → ℝ → ℝ)
    (hfy : Continuous (Function.uncurry fy))
    (hderiv : ∀ x y, HasDerivAt (fun y => f x y) (fy x y) y) (β : ℝ → ℝ) (β' y₀ : ℝ)
    (hβ : HasDerivAt β β' y₀) :
    HasDerivAt (fun y => ∫ x in β y₀..β y, (f x y - f x y₀)) 0 y₀ := by
  set c := β y₀ with hcdef
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := c - 1) (b := c + 1)).prod
    (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1))).exists_bound_of_continuousOn hfy.continuousOn
  set K := |C| + 1 with hK
  have hKpos : 0 < K := by positivity
  have hdiff : ∀ x ∈ Icc (c - 1) (c + 1), ∀ y ∈ Icc (y₀ - 1) (y₀ + 1),
      ‖f x y - f x y₀‖ ≤ K * ‖y - y₀‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => f x y)
      (f' := fun y => fy x y) (fun s _ => (hderiv x s).hasDerivWithinAt) (fun s hs => ?_)
      (convex_Icc _ _) ⟨by linarith, by linarith⟩ hy
    exact (hC (x, s) ⟨hx, hs⟩).trans ((le_abs_self C).trans (by linarith))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < min 1 (ε / K) := lt_min one_pos (div_pos hε hKpos)
  filter_upwards [Metric.tendsto_nhds.mp hβ.continuousAt.tendsto _ hδ,
    Icc_mem_nhds (show y₀ - 1 < y₀ by linarith) (show y₀ < y₀ + 1 by linarith)] with y hy hyI
  rw [Real.dist_eq] at hy
  have hy1 : |β y - c| ≤ 1 := hy.le.trans (min_le_left _ _)
  have hy2 : K * |β y - c| ≤ ε := by
    have := hy.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hKpos] at this
    linarith
  rw [← hcdef]
  simp only [integral_same, sub_zero, smul_zero]
  have hbound : ∀ x ∈ Ι c (β y), ‖f x y - f x y₀‖ ≤ K * ‖y - y₀‖ := by
    intro x hx
    have hx' := uIoc_subset_uIcc hx
    rw [mem_uIcc] at hx'
    rw [abs_le] at hy1
    apply hdiff x _ y hyI
    constructor <;> rcases hx' with h | h <;> linarith [h.1, h.2]
  calc ‖∫ x in c..β y, (f x y - f x y₀)‖ ≤ K * ‖y - y₀‖ * |β y - c| :=
        norm_integral_le_of_norm_le_const hbound
    _ = (K * |β y - c|) * ‖y - y₀‖ := by ring
    _ ≤ ε * ‖y - y₀‖ := mul_le_mul_of_nonneg_right hy2 (norm_nonneg _)

/-- Acemoglu, Theorem B.4 (Leibniz's rule), MS p. 1164, corrected: if `f` and `∂f/∂y` are jointly
continuous and the limits `a(y), b(y)` are differentiable at `y₀`, then
`d/dy ∫_{a(y)}^{b(y)} f(x,y) dx = ∫_{a(y₀)}^{b(y₀)} ∂f/∂y(x,y₀) dx + b'(y₀) f(b(y₀),y₀)
- a'(y₀) f(a(y₀),y₀)` at `y₀`. -/
theorem theorem_B_4 (f fy : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hfy : Continuous (Function.uncurry fy))
    (hderiv : ∀ x y, HasDerivAt (fun y => f x y) (fy x y) y) (a b : ℝ → ℝ) (a' b' y₀ : ℝ)
    (ha : HasDerivAt a a' y₀) (hb : HasDerivAt b b' y₀) :
    HasDerivAt (fun y => ∫ x in a y..b y, f x y)
      ((∫ x in a y₀..b y₀, fy x y₀) + b' * f (b y₀) y₀ - a' * f (a y₀) y₀) y₀ := by
  have hfx : ∀ y, Continuous fun x => f x y := fun y =>
    hf.comp (continuous_id.prodMk continuous_const)
  have hii : ∀ y u v, IntervalIntegrable (fun x => f x y) volume u v := fun y _ _ =>
    (hfx y).intervalIntegrable _ _
  have hiid : ∀ y u v, IntervalIntegrable (fun x => f x y - f x y₀) volume u v := fun y _ _ =>
    ((hfx y).sub (hfx y₀)).intervalIntegrable _ _
  set P : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, f x y₀ with hP
  have hPd : ∀ u, HasDerivAt P (f u y₀) u := fun u =>
    integral_hasDerivAt_right (hii y₀ 0 u) ((hfx y₀).stronglyMeasurableAtFilter volume _)
      (hfx y₀).continuousAt
  set Q : ℝ → ℝ := fun y => ∫ x in a y₀..b y₀, f x y with hQ
  have hQd : HasDerivAt Q (∫ x in a y₀..b y₀, fy x y₀) y₀ :=
    theorem_B_4_const f fy hf hfy hderiv (a y₀) (b y₀) y₀
  set Ea : ℝ → ℝ := fun y => ∫ x in a y₀..a y, (f x y - f x y₀) with hEa
  set Eb : ℝ → ℝ := fun y => ∫ x in b y₀..b y, (f x y - f x y₀) with hEb
  have hEad : HasDerivAt Ea 0 y₀ := leibniz_boundary_hasDerivAt_zero f fy hfy hderiv a a' y₀ ha
  have hEbd : HasDerivAt Eb 0 y₀ := leibniz_boundary_hasDerivAt_zero f fy hfy hderiv b b' y₀ hb
  have hsplit : (fun y => ∫ x in a y..b y, f x y) =
      fun y => (P (b y) - P (a y)) + ((Q y - Q y₀) + Eb y - Ea y) := by
    funext y
    have e1 : ∫ x in a y..b y, f x y =
        (∫ x in a y..b y, f x y₀) + ∫ x in a y..b y, (f x y - f x y₀) := by
      rw [← integral_add (hii y₀ _ _) (hiid y _ _)]
      congr 1
      funext x
      ring
    have e2 : ∫ x in a y..b y, f x y₀ = P (b y) - P (a y) := by
      simp only [hP]
      rw [integral_interval_sub_left (hii y₀ _ _) (hii y₀ _ _)]
    have e3 : ∫ x in a y..b y, (f x y - f x y₀) =
        (∫ x in a y..a y₀, (f x y - f x y₀)) + (∫ x in a y₀..b y₀, (f x y - f x y₀)) +
          ∫ x in b y₀..b y, (f x y - f x y₀) := by
      rw [integral_add_adjacent_intervals (hiid y _ _) (hiid y _ _),
        integral_add_adjacent_intervals (hiid y _ _) (hiid y _ _)]
    have e4 : ∫ x in a y₀..b y₀, (f x y - f x y₀) = Q y - Q y₀ := by
      simp only [hQ]
      rw [integral_sub (hii y _ _) (hii y₀ _ _)]
    rw [e1, e2, e3, e4, integral_symm (a y₀) (a y)]
    simp only [hEa, hEb]
    ring
  rw [hsplit]
  have hPb := (hPd (b y₀)).comp y₀ hb
  have hPa := (hPd (a y₀)).comp y₀ ha
  have htot := (hPb.sub hPa).add (((hQd.sub_const (Q y₀)).add hEbd).sub hEad)
  refine htot.congr_deriv ?_
  ring

end Integrals

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Appendix B.3: linear differential equations

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, Section B.3 (MS pp. 1164–1170),
with Exercises B.2–B.7.

Scalar equations (all on the whole real line):
* (B.5)–(B.6) `x' = a x`: `equation_B_6` (solution), `equation_B_6_unique` (every solution is
  `x 0 · e^{at}`), `equation_B_6_log_deriv` (the correct manipulation: divide by `x`, not `x'`).
* (B.7)–(B.8) `x' = a(t) x`: `equation_B_8`, `equation_B_8_unique`.
* (B.9)–(B.10) `x' = a x + b`, `a ≠ 0`: `exercise_B_3` (with `y = x + b/a`; the printed
  `y = x - b/a` fails, `exercise_B_3_printed_false`), `equation_B_10` (solutions are exactly
  (B.10)), `equation_B_10_needs_a_ne_zero`, the unique steady state `equation_B_10_steady_state`,
  stability for `a < 0` `equation_B_10_stable`, divergence for `a > 0` `equation_B_10_unstable`.
* (B.4), (B.11): `equation_B_11` (solution with `x 0 = c`), `exercise_B_4` (every solution).

Systems, on a real Banach space `E` (for `n × n` matrices take `E = ℝⁿ` and `A` acting by
`Matrix.mulVecLin`):
* uniqueness for `x' = A(t) x` with continuous `A`: `linearODE_unique`.
* (B.12): `equation_B_12` (`x(t) = exp(tA) x₀`, existence and uniqueness); Exercise B.5
  (Lipschitz condition of Theorem B.10 for `x ↦ A x`): `exercise_B_5`.
* Theorem B.5 (distinct real eigenvalues): `theorem_B_5`; stability consequences
  `theorem_B_5_stable` and `theorem_B_5_tendsto_zero_iff` (the solution tends to `0` iff the
  constants on the eigenvalues `ξ_j ≥ 0` vanish).
* (B.15) state-transition matrix `IsStateTransition`, instances `equation_B_15_const`
  (`Φ(t,s) = exp((t-s)A)`) and `equation_B_15_scalar` (`Φ(t,s) = exp(∫_s^t a) • 1`);
  Exercise B.6 (B.17) `exercise_B_6`; the properties `equation_B_15_mul` (`Φ(t,s)Φ(s,r)=Φ(t,r)`),
  `equation_B_15_mul_swap` (`Φ(t,s)Φ(s,t)=1`); Exercise B.7 (B.18) `exercise_B_7`,
  `equation_B_18_isUnit` (a fundamental matrix invertible at one time is invertible at all times).
* Theorem B.6 (variation of constants, (B.19)): `theorem_B_6` (solution and uniqueness);
  `B(t)` is a vector in `E` (the book calls it an `n × n` matrix).
* Exercise B.2 (an `(n+1)`-th order equation as a first-order system): `higherOrderSystem`,
  `exercise_B_2`, `exercise_B_2_of_system`.
-/

namespace Acemoglu.DifferentialEquations

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Matrix

section ScalarLinear

/-- A function with zero derivative everywhere is constant. -/
theorem linearODE_eq_of_hasDerivAt_zero (g : ℝ → ℝ) (h : ∀ t, HasDerivAt g 0 t) (t : ℝ) :
    g t = g 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- The primitive `t ↦ ∫_0^t a` of a continuous `a` has derivative `a t`. -/
theorem linearODE_primitive {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, a s) (a t) t :=
  integral_hasDerivAt_right (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter volume _)
    ha.continuousAt

/-- Acemoglu, (B.7)–(B.8), MS p. 1166: `x(t) = c exp(∫_0^t a)` solves `x' = a(t) x`. -/
theorem equation_B_8 {a : ℝ → ℝ} (ha : Continuous a) (c t : ℝ) :
    HasDerivAt (fun t => c * Real.exp (∫ s in (0 : ℝ)..t, a s))
      (a t * (c * Real.exp (∫ s in (0 : ℝ)..t, a s))) t := by
  refine ((linearODE_primitive ha t).exp.const_mul c).congr_deriv ?_
  ring

/-- Acemoglu, (B.8), MS p. 1166: every solution of `x' = a(t) x` (`a` continuous) is
`x(t) = x(0) exp(∫_0^t a)`; the constant of integration is `c = x(0)`. -/
theorem equation_B_8_unique {a : ℝ → ℝ} (ha : Continuous a) (x : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (a t * x t) t) (t : ℝ) :
    x t = x 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  have hg : ∀ t, HasDerivAt (fun t => x t * Real.exp (-∫ s in (0 : ℝ)..t, a s)) 0 t := by
    intro t
    refine ((hx t).mul (linearODE_primitive ha t).neg.exp).congr_deriv ?_
    ring
  have h := linearODE_eq_of_hasDerivAt_zero _ hg t
  simp only [integral_same, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Acemoglu, (B.5)–(B.6), MS pp. 1165–1166: `x(t) = c e^{at}` solves `x' = a x`. -/
theorem equation_B_6 (a c t : ℝ) :
    HasDerivAt (fun t => c * Real.exp (a * t)) (a * (c * Real.exp (a * t))) t := by
  refine (((hasDerivAt_id t).const_mul a).exp.const_mul c).congr_deriv ?_
  simp only [id]
  ring

/-- Acemoglu, (B.6), MS p. 1166: every solution of `x' = a x` is `x(t) = x(0) e^{at}`. -/
theorem equation_B_6_unique (a : ℝ) (x : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (a * x t) t) (t : ℝ) :
    x t = x 0 * Real.exp (a * t) := by
  have := equation_B_8_unique (a := fun _ => a) continuous_const x hx t
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at this

/-- Acemoglu, text before (B.6), MS p. 1165, corrected: the derivation divides `x' = a x` by
`x(t)` (printed: by `x'(t)`); along a positive solution `(ln x)' = a`. -/
theorem equation_B_6_log_deriv (a : ℝ) (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (a * x t) t)
    (hpos : 0 < x t) : HasDerivAt (fun t => Real.log (x t)) a t := by
  refine (hx.log hpos.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, Exercise B.3, MS p. 1177, corrected: for `a ≠ 0`, `x` solves (B.9) `x' = a x + b` iff
`y = x + b/a` solves the homogeneous equation `y' = a y`. -/
theorem exercise_B_3 {a : ℝ} (b : ℝ) (ha : a ≠ 0) (x : ℝ → ℝ) :
    (∀ t, HasDerivAt x (a * x t + b) t) ↔
      ∀ t, HasDerivAt (fun t => x t + b / a) (a * (x t + b / a)) t := by
  have he : ∀ t, a * (x t + b / a) = a * x t + b := fun t => by field_simp
  simp only [hasDerivAt_add_const_iff, he]

/-- Acemoglu, Exercise B.3, MS p. 1177, as printed: the substitution `y = x - b/a` does not turn
(B.9) into `y' = a y` (here `a = b = 1` and the steady state `x ≡ -1`). -/
theorem exercise_B_3_printed_false :
    ¬ ∀ a b : ℝ, a ≠ 0 → ∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (a * x t + b) t) →
      ∀ t, HasDerivAt (fun t => x t - b / a) (a * (x t - b / a)) t := by
  intro h
  have h1 := h 1 1 one_ne_zero (fun _ => -1) (fun t => by
    convert hasDerivAt_const t (-1 : ℝ) using 1
    norm_num) 0
  have h2 : HasDerivAt (fun _ : ℝ => (-1 : ℝ) - 1 / 1) 0 0 := hasDerivAt_const _ _
  have := h1.unique h2
  norm_num at this

/-- Acemoglu, (B.9)–(B.10), MS p. 1166 (Exercise B.3): for `a ≠ 0`, `x` solves `x' = a x + b` iff
`x(t) = -b/a + (x(0) + b/a) e^{at}`. -/
theorem equation_B_10 {a : ℝ} (b : ℝ) (ha : a ≠ 0) (x : ℝ → ℝ) :
    (∀ t, HasDerivAt x (a * x t + b) t) ↔
      ∀ t, x t = -b / a + (x 0 + b / a) * Real.exp (a * t) := by
  rw [exercise_B_3 b ha x]
  constructor
  · intro h t
    have := equation_B_6_unique a _ h t
    linarith [show -b / a = -(b / a) by ring]
  · intro h t
    have hy : (fun t => x t + b / a) = fun t => (x 0 + b / a) * Real.exp (a * t) :=
      funext fun t => by rw [h t]; ring
    rw [hy]
    refine (equation_B_6 a (x 0 + b / a) t).congr_deriv ?_
    rw [h t]
    ring

/-- Acemoglu, (B.10), MS p. 1166: the hypothesis `a ≠ 0` is needed; for `a = 0` (where Lean reads
`b/0 = 0`) the formula (B.10) does not solve `x' = b` with `b = 1`. -/
theorem equation_B_10_needs_a_ne_zero :
    ¬ ∀ a b x₀ t : ℝ, HasDerivAt (fun t => -b / a + (x₀ + b / a) * Real.exp (a * t))
      (a * (-b / a + (x₀ + b / a) * Real.exp (a * t)) + b) t := by
  intro h
  have h1 := h 0 1 0 0
  simp only [div_zero, zero_add, zero_mul, add_zero] at h1
  have := h1.unique (hasDerivAt_const 0 0)
  norm_num at this

/-- Acemoglu, (B.9), MS pp. 1166–1167: for `a ≠ 0` the unique steady state is `x* = -b/a`. -/
theorem equation_B_10_steady_state {a : ℝ} (b : ℝ) (ha : a ≠ 0) (xs : ℝ) :
    a * xs + b = 0 ↔ xs = -b / a := by
  constructor
  · intro h
    field_simp
    linarith
  · rintro rfl
    field_simp
    ring

/-- Acemoglu, (B.10), MS p. 1167: if `a < 0`, every solution of `x' = a x + b` converges to the
steady state `-b/a`. -/
theorem equation_B_10_stable {a : ℝ} (b : ℝ) (ha : a < 0) (x : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (a * x t + b) t) : Tendsto x atTop (𝓝 (-b / a)) := by
  have hform := (equation_B_10 b ha.ne x).mp hx
  have he : Tendsto (fun t => Real.exp (a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have := (he.const_mul (x 0 + b / a)).const_add (-b / a)
  simp only [mul_zero, add_zero] at this
  exact this.congr fun t => (hform t).symm

/-- Acemoglu, (B.10), MS p. 1167: if `a > 0`, every solution not starting at the steady state
moves away from it without bound. -/
theorem equation_B_10_unstable {a : ℝ} (b : ℝ) (ha : 0 < a) (x : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (a * x t + b) t) (h0 : x 0 ≠ -b / a) :
    Tendsto (fun t => |x t - (-b / a)|) atTop atTop := by
  have hform := (equation_B_10 b ha.ne' x).mp hx
  have hc : 0 < |x 0 + b / a| := by
    rw [abs_pos]
    intro h
    apply h0
    linarith [show -b / a = -(b / a) by ring]
  have he : Tendsto (fun t => Real.exp (a * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  refine (he.const_mul_atTop hc).congr fun t => ?_
  rw [hform t, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- The integrand of (B.11) is continuous. -/
theorem linearODE_integrand_continuous {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun s => b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹ := by
  have hA : Continuous fun s => ∫ v in (0 : ℝ)..s, a v :=
    continuous_iff_continuousAt.mpr fun t => (linearODE_primitive ha t).continuousAt
  exact hb.mul ((Real.continuous_exp.comp hA).inv₀ fun s => (Real.exp_pos _).ne')

/-- Acemoglu, (B.4) and (B.11), MS p. 1167: for continuous `a, b`,
`x(t) = [c + ∫_0^t b(s) (exp ∫_0^s a)⁻¹ ds] exp(∫_0^t a)` solves `x' = a(t) x + b(t)` with
`x(0) = c`. -/
theorem equation_B_11 {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (c : ℝ) :
    (∀ t, HasDerivAt (fun t => (c + ∫ s in (0 : ℝ)..t, b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹)
        * Real.exp (∫ s in (0 : ℝ)..t, a s))
      (a t * ((c + ∫ s in (0 : ℝ)..t, b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹)
        * Real.exp (∫ s in (0 : ℝ)..t, a s)) + b t) t) ∧
    (c + ∫ s in (0 : ℝ)..0, b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹)
        * Real.exp (∫ s in (0 : ℝ)..0, a s) = c := by
  refine ⟨fun t => ?_, by simp⟩
  have hI := integral_hasDerivAt_right
    ((linearODE_integrand_continuous ha hb).intervalIntegrable 0 t)
    ((linearODE_integrand_continuous ha hb).stronglyMeasurableAtFilter volume _)
    (linearODE_integrand_continuous ha hb).continuousAt
  refine ((hI.const_add c).mul (linearODE_primitive ha t).exp).congr_deriv ?_
  have hne : Real.exp (∫ v in (0 : ℝ)..t, a v) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- Acemoglu, Exercise B.4, MS p. 1177: (B.11) is the general solution of (B.4): every solution
`y` of `y' = a(t) y + b(t)` (continuous `a, b`) is (B.11) with `c = y(0)`. -/
theorem exercise_B_4 {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (y : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (a t * y t + b t) t) (t : ℝ) :
    y t = (y 0 + ∫ s in (0 : ℝ)..t, b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹)
        * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  obtain ⟨hsol, h0⟩ := equation_B_11 ha hb (y 0)
  set x := fun t => (y 0 + ∫ s in (0 : ℝ)..t, b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹)
        * Real.exp (∫ s in (0 : ℝ)..t, a s) with hxdef
  have hd : ∀ t, HasDerivAt (fun t => y t - x t) (a t * (y t - x t)) t := fun t =>
    ((hy t).sub (hsol t)).congr_deriv (by ring)
  have := equation_B_8_unique ha _ hd t
  have hx0 : x 0 = y 0 := h0
  simp only [hx0, sub_self, zero_mul] at this
  linarith

end ScalarLinear

section LinearSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Uniqueness for linear systems `x' = A(t) x` with `A` continuous: two solutions that agree at
one time agree everywhere. -/
theorem linearODE_unique (A : ℝ → E →L[ℝ] E) (hA : Continuous A) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (A t (x t)) t) (hy : ∀ t, HasDerivAt y (A t (y t)) t) {t₀ : ℝ}
    (h : x t₀ = y t₀) : x = y := by
  funext t
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := min t t₀ - 1) (b := max t t₀ + 1))
    |>.exists_bound_of_continuousOn hA.continuousOn
  have hv : ∀ s ∈ Ioo (min t t₀ - 1) (max t t₀ + 1),
      LipschitzOnWith K.toNNReal (fun z => A s z) univ := by
    intro s hs
    refine ((A s).lipschitzWith.weaken ?_).lipschitzOnWith
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hK s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  have hmem : ∀ r, r = t ∨ r = t₀ → r ∈ Ioo (min t t₀ - 1) (max t t₀ + 1) := by
    intro r hr
    have h1 := min_le_left t t₀
    have h2 := min_le_right t t₀
    have h3 := le_max_left t t₀
    have h4 := le_max_right t t₀
    rcases hr with h | h <;> subst h <;> exact ⟨by linarith, by linarith⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun s z => A s z) (s := fun _ => univ) hv
    (hmem t₀ (Or.inr rfl)) (fun s _ => ⟨hx s, trivial⟩) (fun s _ => ⟨hy s, trivial⟩) h
    (hmem t (Or.inl rfl))

/-- Acemoglu, (B.12), MS p. 1167: `x' = A x` with initial value `x(0) = x₀` has the solution
`x(t) = exp(tA) x₀`, and it is the only one. -/
theorem equation_B_12 (L : E →L[ℝ] E) (x₀ : E) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • L) x₀)
        (L (NormedSpace.exp (t • L) x₀)) t) ∧
      NormedSpace.exp ((0 : ℝ) • L) x₀ = x₀ ∧
      ∀ y : ℝ → E, (∀ t, HasDerivAt y (L (y t)) t) → y 0 = x₀ →
        y = fun t : ℝ => NormedSpace.exp (t • L) x₀ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • L) x₀)
      (L (NormedSpace.exp (t • L) x₀)) t := by
    intro t
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t x₀)
    simpa using this
  have h0 : NormedSpace.exp ((0 : ℝ) • L) x₀ = x₀ := by simp
  refine ⟨hd, h0, fun y hy hy0 => ?_⟩
  exact linearODE_unique (fun _ => L) continuous_const hy hd (t₀ := 0) (by rw [hy0, h0])

end LinearSystems

section MatrixSystems

variable {n : ℕ}

/-- Acemoglu, Exercise B.5, MS p. 1177: the right-hand side `G(x,t) = A x` of (B.12) is continuous
and satisfies the Lipschitz condition of Definition B.2 / Theorem B.10. -/
theorem exercise_B_5 (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ => A *ᵥ p.1) ∧
      ∃ L : ℝ, ∀ x x' : Fin n → ℝ, ‖A *ᵥ x - A *ᵥ x'‖ ≤ L * ‖x - x'‖ := by
  refine ⟨continuous_const.matrix_mulVec continuous_fst, ?_⟩
  set f : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  refine ⟨‖f‖, fun x x' => ?_⟩
  have : A *ᵥ x - A *ᵥ x' = f (x - x') := by
    simp [f, Matrix.mulVec_sub]
  rw [this]
  exact f.le_opNorm _

/-- The matrix `A` acting on `ℝⁿ` as a continuous linear map. -/
noncomputable def matrixCLM (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

theorem matrixCLM_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixCLM A x = A *ᵥ x := rfl

/-- The eigen-expansion `∑ c_j e^{ξ_j t} v_j` solves `x' = A x` when `A v_j = ξ_j v_j`. -/
theorem linearODE_eigen_expansion_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (v : Fin n → Fin n → ℝ) (hv : ∀ j, A *ᵥ v j = ξ j • v j) (c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∑ j, (c j * Real.exp (ξ j * t)) • v j)
      (A *ᵥ ∑ j, (c j * Real.exp (ξ j * t)) • v j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j t => (c j * Real.exp (ξ j * t)) • v j)
    (A' := fun j => (ξ j * (c j * Real.exp (ξ j * t))) • v j) fun j _ =>
      (equation_B_6 (ξ j) (c j) t).smul_const (v j)
  refine h.congr_deriv ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, hv j, smul_smul]
  ring_nf

/-- Acemoglu, Theorem B.5, MS pp. 1167–1168: if `A` has `n` distinct real eigenvalues `ξ_j` with
eigenvectors `v_j`, the unique solution of (B.12) with `x(0) = x₀` is
`x(t) = ∑_j c_j e^{ξ_j t} v_j`, with constants `c = P⁻¹ x₀`. -/
theorem theorem_B_5 (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (hξ : Function.Injective ξ)
    (v : Fin n → Fin n → ℝ) (hv0 : ∀ j, v j ≠ 0) (hv : ∀ j, A *ᵥ v j = ξ j • v j)
    (x₀ : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∑ j, c j • v j = x₀ ∧
      (∀ t, HasDerivAt (fun t => ∑ j, (c j * Real.exp (ξ j * t)) • v j)
        (A *ᵥ ∑ j, (c j * Real.exp (ξ j * t)) • v j) t) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t, HasDerivAt y (A *ᵥ y t) t) → y 0 = x₀ →
        ∀ t, y t = ∑ j, (c j * Real.exp (ξ j * t)) • v j := by
  obtain ⟨hdet, _⟩ := section_B_1_diagonalize A ξ hξ v hv0 hv
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i
  refine ⟨P⁻¹ *ᵥ x₀, ?_, linearODE_eigen_expansion_hasDerivAt A ξ v hv _, ?_⟩
  · have hsum : ∀ w : Fin n → ℝ, ∑ j, w j • v j = P *ᵥ w := by
      intro w
      funext i
      simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]
  · intro y hy hy0 t
    have hsol := linearODE_eigen_expansion_hasDerivAt A ξ v hv (P⁻¹ *ᵥ x₀)
    have h0 : ∑ j, ((P⁻¹ *ᵥ x₀) j * Real.exp (ξ j * 0)) • v j = x₀ := by
      simp only [mul_zero, Real.exp_zero, mul_one]
      have : ∀ w : Fin n → ℝ, ∑ j, w j • v j = P *ᵥ w := by
        intro w
        funext i
        simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]
    have := linearODE_unique (fun _ => matrixCLM A) continuous_const (x := y)
      (y := fun t => ∑ j, ((P⁻¹ *ᵥ x₀) j * Real.exp (ξ j * t)) • v j) hy hsol (t₀ := 0)
      (by rw [hy0, h0])
    exact congrFun this t

/-- Acemoglu, §B.3 after Theorem B.5, MS p. 1168 (background to Theorems 2.4 and 7.18): if all
eigenvalues are negative, every solution `∑ c_j e^{ξ_j t} v_j` converges to the steady state `0`. -/
theorem theorem_B_5_stable (ξ : Fin n → ℝ) (hneg : ∀ j, ξ j < 0) (v : Fin n → Fin n → ℝ)
    (c : Fin n → ℝ) :
    Tendsto (fun t => ∑ j, (c j * Real.exp (ξ j * t)) • v j) atTop (𝓝 0) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Tendsto (fun t => (c j * Real.exp (ξ j * t)) • v j) atTop (𝓝 0) := by
    intro j _
    have he : Tendsto (fun t => Real.exp (ξ j * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (hneg j))
    simpa using (he.const_mul (c j)).smul_const (v j)
  simpa using tendsto_finsetSum _ h

/-- Acemoglu, §B.3 after Theorem B.5, MS p. 1168: with distinct real eigenvalues and independent
eigenvectors, the solution `∑ c_j e^{ξ_j t} v_j` tends to `0` iff `c_j = 0` whenever `ξ_j ≥ 0`;
so the initial values from which the solution converges are the span of the eigenvectors with
negative eigenvalues. -/
theorem theorem_B_5_tendsto_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (hξ : Function.Injective ξ) (v : Fin n → Fin n → ℝ) (hv0 : ∀ j, v j ≠ 0)
    (hv : ∀ j, A *ᵥ v j = ξ j • v j) (c : Fin n → ℝ) :
    Tendsto (fun t => ∑ j, (c j * Real.exp (ξ j * t)) • v j) atTop (𝓝 0) ↔
      ∀ j, 0 ≤ ξ j → c j = 0 := by
  obtain ⟨hdet, _⟩ := section_B_1_diagonalize A ξ hξ v hv0 hv
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i
  have hsum : ∀ w : Fin n → ℝ, ∑ j, w j • v j = P *ᵥ w := by
    intro w
    funext i
    simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  constructor
  · intro h j hj
    have hc : Tendsto (fun t => P⁻¹ *ᵥ ∑ j, (c j * Real.exp (ξ j * t)) • v j) atTop
        (𝓝 (P⁻¹ *ᵥ 0)) :=
      ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp h
    have hcomp : ∀ t, P⁻¹ *ᵥ ∑ j, (c j * Real.exp (ξ j * t)) • v j =
        fun j => c j * Real.exp (ξ j * t) := by
      intro t
      rw [hsum (fun j => c j * Real.exp (ξ j * t)), Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    simp only [hcomp, Matrix.mulVec_zero] at hc
    have hj' := (continuous_apply j).tendsto _ |>.comp hc
    simp only [Function.comp_def, Pi.zero_apply] at hj'
    have habs := hj'.abs
    rw [abs_zero] at habs
    have hge : ∀ᶠ t in atTop, |c j| ≤ |c j * Real.exp (ξ j * t)| := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hj ht))
    have := ge_of_tendsto habs hge
    exact abs_nonpos_iff.mp this
  · intro h
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Tendsto (fun t => (c j * Real.exp (ξ j * t)) • v j) atTop (𝓝 0) := by
      intro j _
      rcases lt_or_ge (ξ j) 0 with hneg | hnn
      · have he : Tendsto (fun t => Real.exp (ξ j * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
        simpa using (he.const_mul (c j)).smul_const (v j)
      · simp [h j hnn]
    simpa using tendsto_finsetSum _ hterm

end MatrixSystems

section StateTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Acemoglu, (B.15), MS p. 1169: `Φ` is a state-transition matrix for `A(t)` if
`∂Φ(t,s)/∂t = A(t) Φ(t,s)` and `Φ(t,t) = I` for all `t, s`. -/
def IsStateTransition (A : ℝ → E →L[ℝ] E) (Φ : ℝ → ℝ → E →L[ℝ] E) : Prop :=
  (∀ t s, HasDerivAt (fun τ => Φ τ s) (A t * Φ t s) t) ∧ ∀ t, Φ t t = 1

/-- Acemoglu, (B.15), MS p. 1169, instance (constant coefficients): `Φ(t,s) = exp((t-s)A)`. -/
theorem equation_B_15_const [CompleteSpace E] (L : E →L[ℝ] E) :
    IsStateTransition (fun _ => L) (fun t s => NormedSpace.exp ((t - s) • L)) := by
  refine ⟨fun t s => ?_, fun t => by simp⟩
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L (t - s)).scomp t
    ((hasDerivAt_id t).sub_const s)
  simpa [Function.comp_def] using h

/-- Acemoglu, (B.15), MS p. 1169, instance with time-varying coefficients: for continuous scalar
`a`, `A(t) = a(t) I` has `Φ(t,s) = exp(∫_s^t a) I`. -/
theorem equation_B_15_scalar {a : ℝ → ℝ} (ha : Continuous a) :
    IsStateTransition (E := E) (fun t => a t • (1 : E →L[ℝ] E))
      (fun t s => Real.exp (∫ v in s..t, a v) • (1 : E →L[ℝ] E)) := by
  refine ⟨fun t s => ?_, fun t => by simp⟩
  have hI : HasDerivAt (fun τ => ∫ v in s..τ, a v) (a t) t :=
    integral_hasDerivAt_right (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter volume _)
      ha.continuousAt
  refine (hI.exp.smul_const (1 : E →L[ℝ] E)).congr_deriv ?_
  rw [smul_mul_smul_comm, one_mul, mul_comm]

/-- Acemoglu, Exercise B.6, (B.17), MS p. 1169: every solution of the homogeneous system (B.16)
satisfies `x̂(t) = Φ(t,s) x̂(s)` for all `t, s`. -/
theorem exercise_B_6 (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (Φ : ℝ → ℝ → E →L[ℝ] E)
    (hΦ : IsStateTransition A Φ) (x : ℝ → E) (hx : ∀ t, HasDerivAt x (A t (x t)) t)
    (t s : ℝ) : x t = Φ t s (x s) := by
  have hy : ∀ τ, HasDerivAt (fun τ => Φ τ s (x s)) (A τ (Φ τ s (x s))) τ := by
    intro τ
    simpa using (hΦ.1 τ s).clm_apply (hasDerivAt_const τ (x s))
  have := linearODE_unique A hA hx hy (t₀ := s) (by rw [hΦ.2 s]; rfl)
  exact congrFun this t

/-- Acemoglu, (B.15)–(B.17), MS p. 1169: `Φ(t,s) Φ(s,r) = Φ(t,r)`. -/
theorem equation_B_15_mul (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (Φ : ℝ → ℝ → E →L[ℝ] E)
    (hΦ : IsStateTransition A Φ) (t s r : ℝ) : Φ t s * Φ s r = Φ t r := by
  ext w
  have hx : ∀ τ, HasDerivAt (fun τ => Φ τ r w) (A τ (Φ τ r w)) τ := by
    intro τ
    simpa using (hΦ.1 τ r).clm_apply (hasDerivAt_const τ w)
  exact (exercise_B_6 A hA Φ hΦ (fun τ => Φ τ r w) hx t s).symm

/-- Acemoglu, (B.15), MS p. 1169: `Φ(t,s)` is invertible with inverse `Φ(s,t)`. -/
theorem equation_B_15_mul_swap (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (Φ : ℝ → ℝ → E →L[ℝ] E) (hΦ : IsStateTransition A Φ) (t s : ℝ) : Φ t s * Φ s t = 1 := by
  rw [equation_B_15_mul A hA Φ hΦ, hΦ.2]

/-- Acemoglu, Exercise B.7, (B.18), MS p. 1169: if `X` is a fundamental matrix (`X' = A X`) and
`X(s)` is invertible, then `Φ(t,s) = X(t) X(s)⁻¹`. -/
theorem exercise_B_7 (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (Φ : ℝ → ℝ → E →L[ℝ] E)
    (hΦ : IsStateTransition A Φ) (X : ℝ → E →L[ℝ] E) (hX : ∀ t, HasDerivAt X (A t * X t) t)
    (s : ℝ) (hXs : IsUnit (X s)) (t : ℝ) : Φ t s = X t * Ring.inverse (X s) := by
  have hXt : X t = Φ t s * X s := by
    ext w
    have hx : ∀ τ, HasDerivAt (fun τ => X τ w) (A τ (X τ w)) τ := by
      intro τ
      simpa using (hX τ).clm_apply (hasDerivAt_const τ w)
    exact exercise_B_6 A hA Φ hΦ (fun τ => X τ w) hx t s
  rw [hXt, mul_assoc, Ring.mul_inverse_cancel _ hXs, mul_one]

/-- Acemoglu, (B.18), MS p. 1169: a fundamental matrix invertible at one time is invertible at
every time (`X(t) = Φ(t,s) X(s)`). -/
theorem equation_B_18_isUnit (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (Φ : ℝ → ℝ → E →L[ℝ] E)
    (hΦ : IsStateTransition A Φ) (X : ℝ → E →L[ℝ] E) (hX : ∀ t, HasDerivAt X (A t * X t) t)
    (s : ℝ) (hXs : IsUnit (X s)) (t : ℝ) : IsUnit (X t) := by
  have hXt : X t = Φ t s * X s := by
    ext w
    have hx : ∀ τ, HasDerivAt (fun τ => X τ w) (A τ (X τ w)) τ := by
      intro τ
      simpa using (hX τ).clm_apply (hasDerivAt_const τ w)
    exact exercise_B_6 A hA Φ hΦ (fun τ => X τ w) hx t s
  have hu : IsUnit (Φ t s) :=
    ⟨⟨Φ t s, Φ s t, equation_B_15_mul_swap A hA Φ hΦ t s, equation_B_15_mul_swap A hA Φ hΦ s t⟩,
      rfl⟩
  rw [hXt]
  exact hu.mul hXs

/-- `s ↦ Φ(0,s)` is continuous (it is the inverse of the differentiable `s ↦ Φ(s,0)`). -/
theorem linearODE_stateTransition_continuous_snd [CompleteSpace E] (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A)
    (Φ : ℝ → ℝ → E →L[ℝ] E) (hΦ : IsStateTransition A Φ) :
    Continuous fun s => Φ 0 s := by
  have heq : (fun s => Φ 0 s) = fun s => Ring.inverse (Φ s 0) := by
    funext s
    let u : (E →L[ℝ] E)ˣ := ⟨Φ s 0, Φ 0 s, equation_B_15_mul_swap A hA Φ hΦ s 0,
      equation_B_15_mul_swap A hA Φ hΦ 0 s⟩
    change Φ 0 s = Ring.inverse (u : E →L[ℝ] E)
    rw [Ring.inverse_unit]
    rfl
  rw [heq, continuous_iff_continuousAt]
  intro s
  let u : (E →L[ℝ] E)ˣ := ⟨Φ s 0, Φ 0 s, equation_B_15_mul_swap A hA Φ hΦ s 0,
    equation_B_15_mul_swap A hA Φ hΦ 0 s⟩
  exact (NormedRing.inverse_continuousAt u).comp (f := fun s => Φ s 0)
    (hΦ.1 s 0).continuousAt

/-- Acemoglu, Theorem B.6 (variation of constants, (B.19)), MS p. 1169: for continuous `A, B` and
a state-transition matrix `Φ`, `x̂(t) = Φ(t,0) x₀ + ∫_0^t Φ(t,s) B(s) ds` solves
`x' = A(t) x + B(t)`, `x(0) = x₀`, and it is the only solution. -/
theorem theorem_B_6 [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (B : ℝ → E) (hA : Continuous A)
    (hB : Continuous B)
    (Φ : ℝ → ℝ → E →L[ℝ] E) (hΦ : IsStateTransition A Φ) (x₀ : E) :
    (∀ t, HasDerivAt (fun t => Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s))
        (A t (Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s)) + B t) t) ∧
      Φ 0 0 x₀ + ∫ s in (0 : ℝ)..0, Φ 0 s (B s) = x₀ ∧
      ∀ y : ℝ → E, (∀ t, HasDerivAt y (A t (y t) + B t) t) → y 0 = x₀ →
        y = fun t => Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s) := by
  have hcont : Continuous fun s => Φ 0 s (B s) :=
    (linearODE_stateTransition_continuous_snd A hA Φ hΦ).clm_apply hB
  have hrep : ∀ t, Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s) =
      Φ t 0 (x₀ + ∫ s in (0 : ℝ)..t, Φ 0 s (B s)) := by
    intro t
    have : ∫ s in (0 : ℝ)..t, Φ t s (B s) = ∫ s in (0 : ℝ)..t, Φ t 0 (Φ 0 s (B s)) := by
      refine integral_congr fun s _ => ?_
      rw [← mul_apply_eq_comp, equation_B_15_mul A hA Φ hΦ]
    rw [this, (Φ t 0).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t), map_add]
  have hsol : ∀ t, HasDerivAt (fun t => Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s))
      (A t (Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s)) + B t) t := by
    intro t
    have hw : HasDerivAt (fun t => x₀ + ∫ s in (0 : ℝ)..t, Φ 0 s (B s)) (Φ 0 t (B t)) t :=
      (integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume _) hcont.continuousAt).const_add x₀
    have h := (hΦ.1 t 0).clm_apply hw
    rw [funext hrep, hrep t]
    refine h.congr_deriv ?_
    rw [← mul_apply_eq_comp (Φ t 0) (Φ 0 t), equation_B_15_mul_swap A hA Φ hΦ,
      mul_apply_eq_comp]
    rfl
  have h0 : Φ 0 0 x₀ + ∫ s in (0 : ℝ)..0, Φ 0 s (B s) = x₀ := by
    rw [hΦ.2 0, integral_same, add_zero]
    rfl
  refine ⟨hsol, h0, fun y hy hy0 => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => y t - (Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s)))
      (A t (y t - (Φ t 0 x₀ + ∫ s in (0 : ℝ)..t, Φ t s (B s)))) t := by
    intro t
    refine ((hy t).sub (hsol t)).congr_deriv ?_
    rw [map_sub]
    abel
  have hz : ∀ t, HasDerivAt (fun _ : ℝ => (0 : E)) (A t 0) t := fun t => by
    simpa using hasDerivAt_const t (0 : E)
  have := linearODE_unique A hA hd hz (t₀ := 0) (by rw [hy0, h0, sub_self])
  funext t
  exact sub_eq_zero.mp (congrFun this t)

end StateTransition

section HigherOrder

variable {n : ℕ}

/-- Acemoglu, Exercise B.2, MS p. 1177: the first-order system equivalent to the `(n+1)`-th order
equation `x^{(n+1)} = g(x, x', …, x^{(n)}, t)`: `z_j' = z_{j+1}` for `j < n`, `z_n' = g(z, t)`. -/
def higherOrderSystem (g : (Fin (n + 1) → ℝ) → ℝ → ℝ) (z : Fin (n + 1) → ℝ) (t : ℝ) :
    Fin (n + 1) → ℝ :=
  fun j => if h : (j : ℕ) + 1 < n + 1 then z ⟨j + 1, h⟩ else g z t

/-- Acemoglu, Exercise B.2, MS p. 1177: an `n+1` times differentiable `x` solves the
`(n+1)`-th order equation (B.3) iff `z = (x, x', …, x^{(n)})` solves the first-order system. -/
theorem exercise_B_2 (g : (Fin (n + 1) → ℝ) → ℝ → ℝ) (x : ℝ → ℝ)
    (hx : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j x)) :
    (∀ t, iteratedDeriv (n + 1) x t = g (fun j => iteratedDeriv j x t) t) ↔
      ∀ t, HasDerivAt (fun t => fun j : Fin (n + 1) => iteratedDeriv j x t)
        (higherOrderSystem g (fun j => iteratedDeriv j x t) t) t := by
  have hcomp : ∀ (j : Fin (n + 1)) t,
      HasDerivAt (iteratedDeriv j x) (iteratedDeriv ((j : ℕ) + 1) x t) t := by
    intro j t
    rw [iteratedDeriv_succ]
    exact ((hx j (Nat.lt_succ_iff.mp j.isLt)).differentiableAt).hasDerivAt
  constructor
  · intro h t
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : (j : ℕ) + 1 < n + 1
    · simpa [higherOrderSystem, hj] using hcomp j t
    · have hjn : (j : ℕ) = n := by omega
      simp only [higherOrderSystem, hj, dite_false]
      have := hcomp j t
      rw [show (j : ℕ) + 1 = n + 1 by omega, h t] at this
      exact this
  · intro h t
    have hn := (hasDerivAt_pi.mp (h t)) (Fin.last n)
    simp only [higherOrderSystem, Fin.val_last, lt_irrefl, dite_false] at hn
    exact (hcomp (Fin.last n) t).unique hn

/-- Acemoglu, Exercise B.2, MS p. 1177, converse: if `z` solves the first-order system, then
`x = z_0` has derivatives `x^{(j)} = z_j` (`j ≤ n`) and solves (B.3). -/
theorem exercise_B_2_of_system (g : (Fin (n + 1) → ℝ) → ℝ → ℝ) (z : ℝ → Fin (n + 1) → ℝ)
    (hz : ∀ t, HasDerivAt z (higherOrderSystem g (z t) t) t) :
    (∀ j : Fin (n + 1), iteratedDeriv j (fun t => z t 0) = fun t => z t j) ∧
      ∀ t, iteratedDeriv (n + 1) (fun t => z t 0) t = g (z t) t := by
  have hcomp : ∀ (j : Fin (n + 1)) t,
      HasDerivAt (fun t => z t j) (higherOrderSystem g (z t) t j) t := fun j t =>
    (hasDerivAt_pi.mp (hz t)) j
  have key : ∀ k (hk : k < n + 1), iteratedDeriv k (fun t => z t 0) = fun t => z t ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rw [iteratedDeriv_zero]; rfl
    | succ k ih =>
      intro hk
      rw [iteratedDeriv_succ, ih (by omega)]
      funext t
      have := hcomp ⟨k, by omega⟩ t
      simp only [higherOrderSystem, show k + 1 < n + 1 from hk, dite_true] at this
      exact this.deriv
  refine ⟨fun j => key j j.isLt, fun t => ?_⟩
  rw [iteratedDeriv_succ, key n (Nat.lt_succ_self n)]
  have := hcomp (Fin.last n) t
  simp only [higherOrderSystem, Fin.val_last, lt_irrefl, dite_false] at this
  exact this.deriv

end HigherOrder

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Appendix B.4–B.5: nonlinear stability; separable and exact equations

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, Sections B.4 and B.5
(MS pp. 1170–1172), with Exercise B.8.

* (B.20) and linearisation: `section_B_4_linearisation` (`G(x) = DG(x*)(x - x*) + o(‖x - x*‖)`).
* Local asymptotic stability (the use the book makes of linearisation, Theorems 2.5 and 7.19):
  `section_B_4_local_stability`. Proved for `G` differentiable at the steady state `x*` (in a real
  inner product space) whose derivative `L = DG(x*)` satisfies `⟪L v, v⟫ ≤ -μ ‖v‖²` for some
  `μ > 0` (e.g. `L` symmetric negative definite): every solution starting within `δ` of `x*`
  satisfies `‖x(t) - x*‖² ≤ ‖x(0) - x*‖² e^{-μ t/2}` and converges to `x*`.
* Theorem B.7 (Grobman–Hartman): stated precisely (`IsHyperbolic`, `GrobmanHartmanConclusion`,
  `GrobmanHartmanStatement`), not proved in general (programme decision 6); proved instances:
  linear `G` (`theorem_B_7_linear`) and the nonlinear `x' = -tanh x` with conjugacy `sinh`
  (`theorem_B_7_tanh`, linearisation `theorem_B_7_tanh_deriv`); the same equation is an instance
  of the stability theorem, `section_B_4_local_stability_tanh`.
* (B.21) separable equations: `section_B_5_separable`.
* Example B.1: `example_B_1` (solution), `example_B_1_unique` (only nonvanishing solution), and the
  misprinted intermediate step `example_B_1_printed_false`.
* (B.22)–(B.23) exact equations: `section_B_5_exact`.
* Example B.2: `example_B_2_exact_form`, `example_B_2` (solution), `example_B_2_unique`.
* Exercise B.8 (constant relative risk aversion): `exercise_B_8` (`r ≠ 1`), `exercise_B_8_log`
  (`r = 1`), and the converses `exercise_B_8_converse`, `exercise_B_8_log_converse`.
-/

namespace Acemoglu.DifferentialEquations

open Set Filter Topology

section NonlinearStability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Acemoglu, §B.4, MS p. 1170: near a steady state `x*` of (B.20) (`G x* = 0`),
`G(x) = DG(x*)(x - x*) + R(x - x*)` with `R(x - x*)/‖x - x*‖ → 0`. -/
theorem section_B_4_linearisation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (L : E →L[ℝ] E) (xs : E) (hG : HasFDerivAt G L xs) (h0 : G xs = 0) :
    (fun x => G x - L (x - xs)) =o[𝓝 xs] fun x => x - xs := by
  have := hG.isLittleO
  simpa only [h0, sub_zero] using this

/-- Acemoglu, §B.4, MS p. 1170 (the stability content of Theorems 2.5 and 7.19 used in the text):
if `G` is differentiable at a steady state `x*` and its derivative `L` is uniformly dissipative,
`⟪L v, v⟫ ≤ -μ ‖v‖²` with `μ > 0` (for instance a symmetric negative definite matrix), then `x*`
is locally asymptotically stable: there is `δ > 0` such that every solution on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖² ≤ ‖x(0) - x*‖² e^{-μt/2}` and converges to `x*`. -/
theorem section_B_4_local_stability (G : F → F) (L : F →L[ℝ] F) (xs : F)
    (hG : HasFDerivAt G L xs) (hxs : G xs = 0) {μ : ℝ} (hμ : 0 < μ)
    (hL : ∀ v, inner ℝ (L v) v ≤ -μ * ‖v‖ ^ 2) :
    ∃ δ > 0, ∀ x : ℝ → F, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
      (∀ t, 0 ≤ t → ‖x t - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 * Real.exp (-(μ / 2) * t)) ∧
        Tendsto x atTop (𝓝 xs) := by
  have hlo := hG.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlo (half_pos hμ))
  have key : ∀ y, ‖y - xs‖ < δ → inner ℝ (y - xs) (G y) ≤ -(μ / 2) * ‖y - xs‖ ^ 2 := by
    intro y hy
    have h1 := hball (by rwa [dist_eq_norm])
    rw [hxs, sub_zero] at h1
    have h2 := hL (y - xs)
    have h3 : inner ℝ (y - xs) (G y - L (y - xs)) ≤ ‖y - xs‖ * ‖G y - L (y - xs)‖ :=
      real_inner_le_norm _ _
    have h4 : inner ℝ (y - xs) (G y) =
        inner ℝ (L (y - xs)) (y - xs) + inner ℝ (y - xs) (G y - L (y - xs)) := by
      have hc := real_inner_comm (L (y - xs)) (y - xs)
      rw [inner_sub_right (y - xs) (G y) (L (y - xs))]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (y - xs))
    rw [h4]
    nlinarith
  refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => ‖x t - xs‖ ^ 2)
      (2 * inner ℝ (x t - xs) (G (x t))) t := fun t ht => ((hx t ht).sub_const xs).norm_sq
  have hbound : ∀ ε > 0, ‖x 0 - xs‖ ^ 2 + ε < δ ^ 2 → ∀ t, 0 ≤ t →
      ‖x t - xs‖ ^ 2 ≤ (‖x 0 - xs‖ ^ 2 + ε) * Real.exp (-(μ / 2) * t) := by
    intro ε hε hεδ t ht
    set c := ‖x 0 - xs‖ ^ 2 + ε with hc
    have hcpos : 0 < c := by positivity
    have hB : ∀ s, HasDerivAt (fun s => c * Real.exp (-(μ / 2) * s))
        (-(μ / 2) * (c * Real.exp (-(μ / 2) * s))) s := by
      intro s
      refine (((hasDerivAt_id s).const_mul (-(μ / 2))).exp.const_mul c).congr_deriv ?_
      simp only [id]
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (fun s hs => (hV s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hV s hs.1).hasDerivWithinAt) ?_ hB ?_ ⟨ht, le_rfl⟩
    · simp only [mul_zero, Real.exp_zero, mul_one, hc]
      linarith
    · intro s hs hEq
      have hBpos : 0 < c * Real.exp (-(μ / 2) * s) := mul_pos hcpos (Real.exp_pos _)
      have hBle : c * Real.exp (-(μ / 2) * s) ≤ c := by
        have : Real.exp (-(μ / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        nlinarith
      have hlt : ‖x s - xs‖ < δ := by
        refine lt_of_not_ge fun hge => ?_
        have := pow_le_pow_left₀ hδ.le hge 2
        linarith
      have hk := key (x s) hlt
      nlinarith
  have hδ2 : ‖x 0 - xs‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
  have hdecay : ∀ t, 0 ≤ t → ‖x t - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 * Real.exp (-(μ / 2) * t) := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set ε' := min ε ((δ ^ 2 - ‖x 0 - xs‖ ^ 2) / 2) with hε'
    have hε'pos : 0 < ε' := lt_min hε (by linarith)
    have hε'le : ε' ≤ ε := min_le_left _ _
    have hε'δ : ‖x 0 - xs‖ ^ 2 + ε' < δ ^ 2 := by
      have := min_le_right ε ((δ ^ 2 - ‖x 0 - xs‖ ^ 2) / 2)
      linarith
    have h := hbound ε' hε'pos hε'δ t ht
    have he : Real.exp (-(μ / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-(μ / 2) * t)]
  refine ⟨hdecay, ?_⟩
  have hexp : Tendsto (fun t => ‖x 0 - xs‖ ^ 2 * Real.exp (-(μ / 2) * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -(μ / 2) < 0 by linarith))).const_mul
      (‖x 0 - xs‖ ^ 2)
    simpa using this
  have hV0 : Tendsto (fun t => ‖x t - xs‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => by positivity)
      (eventually_atTop.mpr ⟨0, fun t ht => hdecay t ht⟩) hexp
  have hn : Tendsto (fun t => ‖x t - xs‖) atTop (𝓝 0) := by
    have := hV0.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

end NonlinearStability

section GrobmanHartman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Acemoglu, §B.4, MS p. 1170: a steady state is hyperbolic if `DG(x*)` has no (complex)
eigenvalue with zero real part. -/
def IsHyperbolic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, (M.map (algebraMap ℝ ℂ) - μ • 1).det = 0 → μ.re ≠ 0

/-- Acemoglu, Theorem B.7 (Grobman–Hartman), MS p. 1170, the conclusion made precise: there are
open neighbourhoods `U` of `x*` and `V` of `0` and a homeomorphism `h : U → V` (with inverse
`hinv`), `h x* = 0`, carrying every trajectory of `x' = G(x)` in `U` to a trajectory of the
linearisation `y' = L y` and every trajectory of the linearisation in `V` back to a trajectory of
`x' = G(x)` (time is preserved). -/
def GrobmanHartmanConclusion (G : E → E) (L : E →L[ℝ] E) (xs : E) : Prop :=
  ∃ (U V : Set E) (h hinv : E → E), IsOpen U ∧ IsOpen V ∧ xs ∈ U ∧ h xs = 0 ∧ MapsTo h U V ∧
    MapsTo hinv V U ∧ InvOn hinv h U V ∧ ContinuousOn h U ∧ ContinuousOn hinv V ∧
    (∀ (x : ℝ → E) (I : Set ℝ), IsOpen I → (∀ τ ∈ I, HasDerivAt x (G (x τ)) τ ∧ x τ ∈ U) →
      ∀ τ ∈ I, HasDerivAt (fun s => h (x s)) (L (h (x τ))) τ) ∧
    (∀ (y : ℝ → E) (I : Set ℝ), IsOpen I → (∀ τ ∈ I, HasDerivAt y (L (y τ)) τ ∧ y τ ∈ V) →
      ∀ τ ∈ I, HasDerivAt (fun s => hinv (y s)) (G (hinv (y τ))) τ)

/-- Acemoglu, Theorem B.7 (Grobman–Hartman), MS p. 1170, as a statement on `ℝⁿ`: for `C¹` `G`
with a hyperbolic steady state `x*`, the flows of `x' = G(x)` near `x*` and of
`y' = DG(x*) y` near `0` are conjugate. Not proved here in general (programme decision 6). -/
def GrobmanHartmanStatement (n : ℕ) : Prop :=
  ∀ (G : (Fin n → ℝ) → Fin n → ℝ) (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (xs : Fin n → ℝ), (∀ x, HasFDerivAt G (DG x) x) → Continuous DG → G xs = 0 →
    IsHyperbolic (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) →
    GrobmanHartmanConclusion G (DG xs) xs

/-- Acemoglu, Theorem B.7, MS p. 1170, instance: for linear `G(x) = L(x - x*)` the conclusion holds
with the translation `h(x) = x - x*` on `U = V = E`. -/
theorem theorem_B_7_linear (L : E →L[ℝ] E) (xs : E) :
    GrobmanHartmanConclusion (fun x => L (x - xs)) L xs := by
  refine ⟨univ, univ, fun x => x - xs, fun y => y + xs, isOpen_univ, isOpen_univ, trivial,
    sub_self xs, mapsTo_univ _ _, mapsTo_univ _ _, ⟨fun x _ => sub_add_cancel x xs,
      fun y _ => add_sub_cancel_right y xs⟩, (continuous_id.sub continuous_const).continuousOn,
    (continuous_id.add continuous_const).continuousOn, ?_, ?_⟩
  · intro x I _ hx τ hτ
    exact (hx τ hτ).1.sub_const xs
  · intro y I _ hy τ hτ
    simpa using (hy τ hτ).1.add_const xs

/-- Acemoglu, Theorem B.7, MS p. 1170: `x' = -tanh x` has the hyperbolic steady state `0` with
linearisation `y' = -y`. -/
theorem theorem_B_7_tanh_deriv : HasDerivAt (fun x => -Real.tanh x) (-1) 0 := by
  have h := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
  simp only [Real.sinh_zero, Real.cosh_zero] at h
  have h' : HasDerivAt Real.tanh 1 0 := by
    have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
      funext fun x => Real.tanh_eq_sinh_div_cosh x
    rw [heq]
    convert h using 1
    norm_num
  exact h'.neg

/-- Acemoglu, Theorem B.7, MS p. 1170, a genuinely nonlinear instance: for `x' = -tanh x` at the
steady state `0` the conclusion holds with linearisation `y' = -y`, the explicit global
conjugacy `h = sinh` and inverse `arsinh`. -/
theorem theorem_B_7_tanh :
    GrobmanHartmanConclusion (fun x => -Real.tanh x) (-ContinuousLinearMap.id ℝ ℝ) 0 := by
  refine ⟨univ, univ, Real.sinh, Real.arsinh, isOpen_univ, isOpen_univ, trivial, Real.sinh_zero,
    mapsTo_univ _ _, mapsTo_univ _ _, ⟨fun x _ => Real.arsinh_sinh x,
      fun y _ => Real.sinh_arsinh y⟩, Real.continuous_sinh.continuousOn,
    Real.continuous_arsinh.continuousOn, ?_, ?_⟩
  · intro x I _ hx τ hτ
    have h := (Real.hasDerivAt_sinh (x τ)).comp τ (hx τ hτ).1
    refine h.congr_deriv ?_
    have := (Real.cosh_pos (x τ)).ne'
    have hL : (-ContinuousLinearMap.id ℝ ℝ) (Real.sinh (x τ)) = -Real.sinh (x τ) := by simp
    simp only [hL, Real.tanh_eq_sinh_div_cosh]
    field_simp
  · intro y I _ hy τ hτ
    have h := (Real.hasDerivAt_arsinh (y τ)).comp τ (hy τ hτ).1
    refine h.congr_deriv ?_
    have hL : (-ContinuousLinearMap.id ℝ ℝ) (y τ) = -y τ := by simp
    simp only [hL, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh]
    ring

/-- Acemoglu, §B.4, MS p. 1170, instance of `section_B_4_local_stability` (its hypotheses hold):
the steady state `0` of the nonlinear equation `x' = -tanh x` is locally asymptotically stable,
with `‖x(t)‖² ≤ ‖x(0)‖² e^{-t/2}`. -/
theorem section_B_4_local_stability_tanh :
    ∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (-Real.tanh (x t)) t) → ‖x 0 - 0‖ < δ →
      (∀ t, 0 ≤ t → ‖x t - 0‖ ^ 2 ≤ ‖x 0 - 0‖ ^ 2 * Real.exp (-(1 / 2) * t)) ∧
        Tendsto x atTop (𝓝 0) := by
  have hd : HasFDerivAt (fun x => -Real.tanh x) (-ContinuousLinearMap.id ℝ ℝ) 0 := by
    have h := theorem_B_7_tanh_deriv.hasFDerivAt
    convert h using 1
    ext
    simp
  exact section_B_4_local_stability (fun x => -Real.tanh x) (-ContinuousLinearMap.id ℝ ℝ) 0 hd
    (by simp) one_pos (fun v => by simp [sq])

end GrobmanHartman

section Separable

/-- A function with zero derivative on an open preconnected set is constant there. -/
theorem separable_const_of_hasDerivAt_zero (g : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hg : ∀ t ∈ I, HasDerivAt g 0 t) {t s : ℝ} (ht : t ∈ I)
    (hs : s ∈ I) : g t = g s :=
  hI.is_const_of_deriv_eq_zero hIc (fun u hu => (hg u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hg u hu).deriv) ht hs

/-- Acemoglu, (B.21), MS p. 1171: for a separable equation `x' = f(x) h(t)` with `f(x(t)) ≠ 0`, if
`F' = 1/f` and `H' = h`, then `F(x(t)) - H(t)` is constant: `∫ dx/f(x) = ∫ h(t) dt`. -/
theorem section_B_5_separable (f h F H x : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (f (x t) * h t) t)
    (hf : ∀ t, f (x t) ≠ 0) (hF : ∀ t, HasDerivAt F (f (x t))⁻¹ (x t))
    (hH : ∀ t, HasDerivAt H (h t) t) (t : ℝ) : F (x t) - H t = F (x 0) - H 0 := by
  have hd : ∀ t, HasDerivAt (fun t => F (x t) - H t) 0 t := by
    intro t
    refine (((hF t).comp t (hx t)).sub (hH t)).congr_deriv ?_
    field_simp [hf t]
    ring
  exact linearODE_eq_of_hasDerivAt_zero _ hd t

/-- The polynomial of Example B.1 is positive. -/
theorem example_B_1_poly_pos (t : ℝ) : 0 < t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
  nlinarith [sq_nonneg (t ^ 2 + t / 2), sq_nonneg (t + 2 / 3)]

/-- Acemoglu, Example B.1, MS p. 1171: `x(t) = √(t⁴ + t³ + t² + t + 1)` solves
`x' = (4t³ + 3t² + 2t + 1)/(2x)` on `ℝ` with `x(0) = 1`. -/
theorem example_B_1 :
    (∀ t, HasDerivAt (fun t => √(t ^ 4 + t ^ 3 + t ^ 2 + t + 1))
      ((4 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) / (2 * √(t ^ 4 + t ^ 3 + t ^ 2 + t + 1))) t) ∧
      √((0 : ℝ) ^ 4 + 0 ^ 3 + 0 ^ 2 + 0 + 1) = 1 := by
  refine ⟨fun t => ?_, by norm_num⟩
  have hp : HasDerivAt (fun t => t ^ 4 + t ^ 3 + t ^ 2 + t + 1)
      (4 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) t := by
    have := ((((hasDerivAt_pow 4 t).fun_add (hasDerivAt_pow 3 t)).fun_add
      (hasDerivAt_pow 2 t)).fun_add (hasDerivAt_id' t)).add_const 1
    convert this using 1
    norm_num
  exact hp.sqrt (example_B_1_poly_pos t).ne'

/-- Acemoglu, Example B.1, MS p. 1171: every solution `y` of the equation that never vanishes and
has `y(0) = 1` is `√(t⁴ + t³ + t² + t + 1)` (the negative root is excluded by `y(0) = 1`). -/
theorem example_B_1_unique (y : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y ((4 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) / (2 * y t)) t)
    (hne : ∀ t, y t ≠ 0) (h0 : y 0 = 1) (t : ℝ) : y t = √(t ^ 4 + t ^ 3 + t ^ 2 + t + 1) := by
  have hd : ∀ t, HasDerivAt (fun t => y t ^ 2 - (t ^ 4 + t ^ 3 + t ^ 2 + t + 1)) 0 t := by
    intro t
    have hp : HasDerivAt (fun t => t ^ 4 + t ^ 3 + t ^ 2 + t + 1)
        (4 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) t := by
      have := ((((hasDerivAt_pow 4 t).fun_add (hasDerivAt_pow 3 t)).fun_add
        (hasDerivAt_pow 2 t)).fun_add (hasDerivAt_id' t)).add_const 1
      convert this using 1
      norm_num
    refine (((hy t).pow 2).sub hp).congr_deriv ?_
    field_simp [hne t]
    ring
  have hsq : y t ^ 2 = t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
    have := linearODE_eq_of_hasDerivAt_zero _ hd t
    simp only [h0] at this
    norm_num at this
    linarith
  have hcont : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hpos : 0 < y t := by
    refine lt_of_not_ge fun hle => ?_
    have hmem : (0 : ℝ) ∈ uIcc (y 0) (y t) := by
      rw [h0]
      exact mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩)
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont.continuousOn hmem
    exact hne s hs
  rw [← hsq, Real.sqrt_sq hpos.le]

/-- Acemoglu, Example B.1, MS p. 1171, misprint: the printed intermediate step
`x² - 1 = t⁴ + t³ + t² + 1 + c` holds for no constant `c` along the solution (the `1` should be
`t`). -/
theorem example_B_1_printed_false :
    ¬ ∃ c : ℝ, ∀ t : ℝ,
      √(t ^ 4 + t ^ 3 + t ^ 2 + t + 1) ^ 2 - 1 = t ^ 4 + t ^ 3 + t ^ 2 + 1 + c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [Real.sq_sqrt (example_B_1_poly_pos _).le] at h0 h1
  norm_num at h0 h1
  linarith

/-- Acemoglu, (B.22)–(B.23), MS p. 1172: for an exact equation `x' = -(∂F/∂t)/(∂F/∂x)` (with
`∂F/∂x ≠ 0` along the solution) on an open interval `I`, `d/dt F(x̂(t), t) = 0` (B.22), hence
`F(x̂(t), t)` is constant on `I` (B.23). Here `F' p` is the derivative of `F : ℝ × ℝ → ℝ` at `p`,
with partial derivatives `F' p (1,0)` and `F' p (0,1)`. -/
theorem section_B_5_exact (F : ℝ × ℝ → ℝ) (F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (hF : ∀ p, HasFDerivAt F (F' p) p) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (x : ℝ → ℝ) (hFx : ∀ t ∈ I, F' (x t, t) (1, 0) ≠ 0)
    (hx : ∀ t ∈ I, HasDerivAt x (-(F' (x t, t) (0, 1)) / F' (x t, t) (1, 0)) t) :
    (∀ t ∈ I, HasDerivAt (fun t => F (x t, t)) 0 t) ∧
      ∀ t ∈ I, ∀ s ∈ I, F (x t, t) = F (x s, s) := by
  have hd : ∀ t ∈ I, HasDerivAt (fun t => F (x t, t)) 0 t := by
    intro t ht
    have h := (hF (x t, t)).comp_hasDerivAt (f := fun s => (x s, s)) t
      ((hx t ht).prodMk (hasDerivAt_id' t))
    refine h.congr_deriv ?_
    set v := -(F' (x t, t) (0, 1)) / F' (x t, t) (1, 0) with hv
    have hlin : (v, (1 : ℝ)) = v • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hlin, map_add, map_smul, smul_eq_mul, hv]
    field_simp [hFx t ht]
    ring
  exact ⟨hd, fun t ht s hs => separable_const_of_hasDerivAt_zero _ hI hIc hd ht hs⟩

/-- Acemoglu, Example B.2, MS p. 1172: for `x, t > 0` the right-hand side `-2x ln x / t` equals
`-(∂F/∂t)/(∂F/∂x)` for `F(x,t) = t² ln x` (`∂F/∂t = 2t ln x`, `∂F/∂x = t²/x`). -/
theorem example_B_2_exact_form {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    -(2 * x * Real.log x) / t = -(2 * t * Real.log x) / (t ^ 2 / x) := by
  field_simp

/-- Acemoglu, Example B.2, MS p. 1172: `x̂(t) = exp(t⁻²)` solves `x' = -2x ln x / t` on `t > 0`,
with `x̂(1) = e`. -/
theorem example_B_2 :
    (∀ t > 0, HasDerivAt (fun t => Real.exp (t ^ 2)⁻¹)
      (-(2 * Real.exp (t ^ 2)⁻¹ * Real.log (Real.exp (t ^ 2)⁻¹)) / t) t) ∧
      Real.exp ((1 : ℝ) ^ 2)⁻¹ = Real.exp 1 := by
  refine ⟨fun t ht => ?_, by norm_num⟩
  have h := ((hasDerivAt_inv (pow_ne_zero 2 ht.ne')).comp (h := fun s : ℝ => s ^ 2) t
    (hasDerivAt_pow 2 t)).exp
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Real.log_exp]
  field_simp
  push_cast
  ring

/-- Acemoglu, Example B.2, MS p. 1172: every positive solution of `x' = -2x ln x / t` on `t > 0`
with `x(1) = e` is `exp(t⁻²)`, because `t² ln x(t)` is constant (`= 1`). -/
theorem example_B_2_unique (x : ℝ → ℝ) (hpos : ∀ t > 0, 0 < x t)
    (hx : ∀ t > 0, HasDerivAt x (-(2 * x t * Real.log (x t)) / t) t) (h1 : x 1 = Real.exp 1)
    {t : ℝ} (ht : 0 < t) : x t = Real.exp (t ^ 2)⁻¹ := by
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => s ^ 2 * Real.log (x s)) 0 s := by
    intro s hs
    have hs' : 0 < s := hs
    have h := (hasDerivAt_pow 2 s).mul ((hx s hs').log (hpos s hs').ne')
    refine h.congr_deriv ?_
    have := (hpos s hs').ne'
    field_simp
    push_cast
    ring
  have hc := separable_const_of_hasDerivAt_zero _ isOpen_Ioi (convex_Ioi 0).isPreconnected hd
    (show t ∈ Ioi (0 : ℝ) from ht) (mem_Ioi.mpr one_pos)
  simp only [h1, Real.log_exp, one_pow, one_mul] at hc
  have hlog : Real.log (x t) = (t ^ 2)⁻¹ := by
    field_simp
    linarith
  rw [← hlog, Real.exp_log (hpos t ht)]

/-- Acemoglu, Exercise B.8, MS p. 1177, `r ≠ 1`: if `u` is twice differentiable on `c > 0` with
`u' > 0` and constant relative risk aversion `-u''(c) c / u'(c) = r`, then
`u(c) = a c^{1-r}/(1-r) + b` for some `a > 0` and `b`. -/
theorem exercise_B_8 (u u' u'' : ℝ → ℝ) {r : ℝ} (hr1 : r ≠ 1)
    (hu : ∀ c > 0, HasDerivAt u (u' c) c) (hu' : ∀ c > 0, HasDerivAt u' (u'' c) c)
    (hpos : ∀ c > 0, 0 < u' c) (hR : ∀ c > 0, -(u'' c * c) / u' c = r) :
    ∃ a > 0, ∃ b, ∀ c > 0, u c = a * c ^ (1 - r) / (1 - r) + b := by
  have hv : ∀ c > 0, u'' c = -r * u' c / c := by
    intro c hc
    have h := hR c hc
    have := (hpos c hc).ne'
    field_simp at h ⊢
    linarith
  have hw : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt (fun c => u' c * c ^ r) 0 c := by
    intro c hc
    have hc' : 0 < c := hc
    have h := (hu' c hc').mul (Real.hasDerivAt_rpow_const (p := r) (Or.inl hc'.ne'))
    refine h.congr_deriv ?_
    rw [hv c hc', Real.rpow_sub hc', Real.rpow_one]
    field_simp
    ring
  have hconst : ∀ c > 0, u' c * c ^ r = u' 1 := fun c hc => by
    have := separable_const_of_hasDerivAt_zero _ isOpen_Ioi (convex_Ioi 0).isPreconnected hw
      (show c ∈ Ioi (0 : ℝ) from hc) (mem_Ioi.mpr one_pos)
    simpa using this
  set a := u' 1 with ha
  have hapos : 0 < a := hpos 1 one_pos
  have hr1' : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have hg : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt (fun c => u c - a * c ^ (1 - r) / (1 - r)) 0 c := by
    intro c hc
    have hc' : 0 < c := hc
    have h := (hu c hc').sub
      (((Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl hc'.ne')).const_mul a).div_const (1 - r))
    refine h.congr_deriv ?_
    have hu'c : u' c = a / c ^ r := by
      rw [← hconst c hc']
      field_simp [(Real.rpow_pos_of_pos hc' r).ne']
    rw [hu'c, sub_sub_cancel_left, Real.rpow_neg hc'.le]
    field_simp
    ring
  refine ⟨a, hapos, u 1 - a / (1 - r), fun c hc => ?_⟩
  have := separable_const_of_hasDerivAt_zero _ isOpen_Ioi (convex_Ioi 0).isPreconnected hg
    (show c ∈ Ioi (0 : ℝ) from hc) (mem_Ioi.mpr one_pos)
  simp only [Real.one_rpow, mul_one] at this
  linarith

/-- Acemoglu, Exercise B.8, MS p. 1177, `r = 1`: constant relative risk aversion `1` gives
`u(c) = a ln c + b` with `a > 0`. -/
theorem exercise_B_8_log (u u' u'' : ℝ → ℝ) (hu : ∀ c > 0, HasDerivAt u (u' c) c)
    (hu' : ∀ c > 0, HasDerivAt u' (u'' c) c) (hpos : ∀ c > 0, 0 < u' c)
    (hR : ∀ c > 0, -(u'' c * c) / u' c = 1) :
    ∃ a > 0, ∃ b, ∀ c > 0, u c = a * Real.log c + b := by
  have hw : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt (fun c => u' c * c) 0 c := by
    intro c hc
    have hc' : 0 < c := hc
    have h := (hu' c hc').mul (hasDerivAt_id c)
    refine h.congr_deriv ?_
    have h1 := hR c hc'
    have := (hpos c hc').ne'
    field_simp at h1
    simp only [id]
    linarith
  have hconst : ∀ c > 0, u' c * c = u' 1 := fun c hc => by
    have := separable_const_of_hasDerivAt_zero _ isOpen_Ioi (convex_Ioi 0).isPreconnected hw
      (show c ∈ Ioi (0 : ℝ) from hc) (mem_Ioi.mpr one_pos)
    simpa using this
  set a := u' 1 with ha
  have hg : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt (fun c => u c - a * Real.log c) 0 c := by
    intro c hc
    have hc' : 0 < c := hc
    refine ((hu c hc').sub ((Real.hasDerivAt_log hc'.ne').const_mul a)).congr_deriv ?_
    rw [← hconst c hc']
    field_simp
    ring
  refine ⟨a, hpos 1 one_pos, u 1, fun c hc => ?_⟩
  have := separable_const_of_hasDerivAt_zero _ isOpen_Ioi (convex_Ioi 0).isPreconnected hg
    (show c ∈ Ioi (0 : ℝ) from hc) (mem_Ioi.mpr one_pos)
  simp only [Real.log_one, mul_zero, sub_zero] at this
  linarith

/-- Acemoglu, Exercise B.8, MS p. 1177, converse (`r ≠ 1`): `u(c) = a c^{1-r}/(1-r) + b` with
`a > 0` has relative risk aversion `r` at every `c > 0`. -/
theorem exercise_B_8_converse {a b r c : ℝ} (ha : 0 < a) (hr1 : r ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun c => a * c ^ (1 - r) / (1 - r) + b) (a * c ^ (-r)) c ∧
      HasDerivAt (fun c => a * c ^ (-r)) (a * (-r * c ^ (-r - 1))) c ∧
      -(a * (-r * c ^ (-r - 1)) * c) / (a * c ^ (-r)) = r := by
  have hr1' : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  refine ⟨?_, ?_, ?_⟩
  · refine ((((Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl hc.ne')).const_mul a).div_const
      (1 - r)).add_const b).congr_deriv ?_
    rw [show (1 : ℝ) - r - 1 = -r by ring]
    field_simp
  · exact (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hc.ne')).const_mul a
  · rw [Real.rpow_sub hc, Real.rpow_one]
    have := (Real.rpow_pos_of_pos hc (-r)).ne'
    field_simp

/-- Acemoglu, Exercise B.8, MS p. 1177, converse (`r = 1`): `u(c) = a ln c + b` with `a > 0` has
relative risk aversion `1`. -/
theorem exercise_B_8_log_converse {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    HasDerivAt (fun c => a * Real.log c + b) (a / c) c ∧
      HasDerivAt (fun c => a / c) (-(a / c ^ 2)) c ∧ -(-(a / c ^ 2) * c) / (a / c) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((Real.hasDerivAt_log hc.ne').const_mul a).add_const b).congr_deriv ?_
    field_simp
  · refine ((hasDerivAt_inv hc.ne').const_mul a).congr_deriv ?_
    field_simp
  · field_simp

end Separable

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Existence, uniqueness and continuity of solutions (Acemoglu, §§B.6–B.7)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, MS pp. 1173–1175. The equation is
`ẋ(t) = g(x(t), t)` (book argument order), solutions are `IsIVPSolutionOn g X x₀ t₀ I x`
(derivatives within `I`, values in `X`).

* Definitions B.1, B.2 (Lipschitz condition on a strip): `definition_B_1`, `definition_B_2`,
  with instances `definition_B_1_affine`, `definition_B_2_affine`.
* Theorem B.8 / B.10 (Picard, local): `theorem_B_8`, `theorem_B_10`, with `x₀` interior to `X`;
  for `x₀` on the boundary of `X` the printed statement fails: `theorem_B_8_printed_false`.
* Theorem B.9 / B.11 (compact `D`) corrected to `X = ℝ` / `X = ℝⁿ`: `theorem_B_9`,
  `theorem_B_11`; for a proper subset `X` the solution can leave `X`:
  `theorem_B_9_printed_false`, `theorem_B_11_printed_false`.
* Theorem B.12 (Peano): stated as `theorem_B_12_conclusion`; the general theorem is not proved
  (programme decision 6). Instances: locally Lipschitz `g` (`theorem_B_12_of_locally_lipschitz`)
  and `ẋ = 2√|x|` (`theorem_B_12_sqrt`, not Lipschitz: `existUniq_sqrt_not_lipschitz`). For a
  non-open `X` the conclusion fails: `theorem_B_12_printed_false`.
* Theorem B.13 (continuous dependence) corrected to Lipschitz `g`: `theorem_B_13`,
  `theorem_B_13_system`; as printed (continuity only) it is false for `ẋ = 2√|x|`:
  `theorem_B_13_printed_false`.

Machinery (generic normed space `E`): uniqueness via Grönwall (`existUniq_eqOn`, from Mathlib's
`ODE_solution_unique_of_mem_Icc_left/right`), local existence from Mathlib's
`IsPicardLindelof` (`existUniq_exists_local`), global existence on a compact interval by
truncating the field with a 1-Lipschitz ball retraction and a two-sided Grönwall a-priori bound
(`existUniq_exists_global`, `existUniq_norm_sub_le`), and continuous dependence
(`existUniq_continuous_dependence`).
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section ExistenceUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of the initial value problem `ẋ(t) = g(x(t), t)`, `x(t₀) = x₀`, on the time set
`I`, staying in the state set `X` (Acemoglu's (B.24)/(B.25), with the book's argument order
`g(x, t)`). Derivatives are taken within `I`, so endpoints of a compact `I` are one-sided. -/
def IsIVPSolutionOn (g : E → ℝ → E) (X : Set E) (x₀ : E) (t₀ : ℝ) (I : Set ℝ) (x : ℝ → E) :
    Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (g (x t) t) I t ∧ x t ∈ X

/-- Uniqueness on a compact interval: two solutions of `ẋ = g(x, t)` that stay in a set `X` on
which `g(·, t)` is `K`-Lipschitz, and agree at `t₀ ∈ [a, b]`, agree on `[a, b]` (Grönwall). -/
theorem existUniq_eqOn {g : E → ℝ → E} {X : Set E} {K : ℝ≥0} {a b t₀ : ℝ} {x₀ : E}
    (ht₀ : t₀ ∈ Icc a b) (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => g x t) X)
    {x y : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (hy : IsIVPSolutionOn g X x₀ t₀ (Icc a b) y) : EqOn x y (Icc a b) := by
  have hcx : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  have hcy : ContinuousOn y (Icc a b) := fun t ht => (hy.2 t ht).1.continuousWithinAt
  have heq : x t₀ = y t₀ := hx.1.trans hy.1.symm
  intro t ht
  rcases le_total t₀ t with h | h
  · have hsub : ∀ s ∈ Ico t₀ b, s ∈ Icc a b := fun s hs => ⟨ht₀.1.trans hs.1, hs.2.le⟩
    have hnhds : ∀ s ∈ Ico t₀ b, Icc a b ∈ 𝓝[≥] s := fun s hs =>
      mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left (ht₀.1.trans hs.1))
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => g x t) (s := fun _ => X)
      (fun s hs => hlip s (hsub s hs)) (hcx.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs => (hx.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hx.2 s (hsub s hs)).2) (hcy.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs => (hy.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hy.2 s (hsub s hs)).2) heq ⟨h, ht.2⟩
  · have hsub : ∀ s ∈ Ioc a t₀, s ∈ Icc a b := fun s hs => ⟨hs.1.le, hs.2.trans ht₀.2⟩
    have hnhds : ∀ s ∈ Ioc a t₀, Icc a b ∈ 𝓝[≤] s := fun s hs =>
      mem_of_superset (Icc_mem_nhdsLE hs.1) (Icc_subset_Icc_right (hs.2.trans ht₀.2))
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t x => g x t) (s := fun _ => X)
      (fun s hs => hlip s (hsub s hs)) (hcx.mono (Icc_subset_Icc_right ht₀.2))
      (fun s hs => (hx.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hx.2 s (hsub s hs)).2) (hcy.mono (Icc_subset_Icc_right ht₀.2))
      (fun s hs => (hy.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hy.2 s (hsub s hs)).2) heq ⟨ht.1, h⟩

/-- Time reversal: if `x` has derivative `v t` within `[a, b]` at every `t ∈ [a, b]`, then
`s ↦ x(-s)` has derivative `-v(-s)` within `[-b, -a]`. -/
theorem existUniq_hasDerivWithinAt_neg {x v : ℝ → E} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t) :
    ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun s => x (-s)) (-v (-s)) (Icc (-b) (-a)) s := by
  intro s hs
  have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmaps : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have := (h (-s) hs').scomp s (hasDerivWithinAt_neg (s := Icc (-b) (-a)) (x := s)) hmaps
  simpa [Function.comp_def] using this

/-- Forward a-priori bound (Grönwall): if `‖ẋ‖ ≤ K‖x − x₀‖ + M` on `[c, b]` and `x(c) = x₀`,
then `‖x(t) − x₀‖ ≤ gronwallBound 0 K M (t − c)`. -/
theorem existUniq_norm_sub_le_right {α v : ℝ → E} {x₀ : E} {c b K M : ℝ}
    (hd : ∀ t ∈ Icc c b, HasDerivWithinAt α (v t) (Icc c b) t) (h0 : α c = x₀)
    (hbd : ∀ t ∈ Icc c b, ‖v t‖ ≤ K * ‖α t - x₀‖ + M) :
    ∀ t ∈ Icc c b, ‖α t - x₀‖ ≤ gronwallBound 0 K M (t - c) := by
  have hc : ContinuousOn (fun t => α t - x₀) (Icc c b) := fun t ht =>
    ((hd t ht).sub_const x₀).continuousWithinAt
  exact norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun t ht => ((hd t (Ico_subset_Icc_self ht)).sub_const x₀).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp [h0]) (fun t ht => hbd t (Ico_subset_Icc_self ht))

/-- Two-sided a-priori bound: if `‖ẋ‖ ≤ K‖x − x₀‖ + M` on `[a, b]` and `x(t₀) = x₀` with
`t₀ ∈ [a, b]`, then `‖x(t) − x₀‖ ≤ gronwallBound 0 K M (b − a)` on `[a, b]`. -/
theorem existUniq_norm_sub_le {α v : ℝ → E} {x₀ : E} {a b t₀ K M : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (ht₀ : t₀ ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt α (v t) (Icc a b) t) (h0 : α t₀ = x₀)
    (hbd : ∀ t ∈ Icc a b, ‖v t‖ ≤ K * ‖α t - x₀‖ + M) :
    ∀ t ∈ Icc a b, ‖α t - x₀‖ ≤ gronwallBound 0 K M (b - a) := by
  have hmono := gronwallBound_mono le_rfl hM hK
  intro t ht
  rcases le_total t₀ t with h | h
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have := existUniq_norm_sub_le_right (c := t₀) (b := b)
      (fun s hs => (hd s (hsub hs)).mono hsub) h0 (fun s hs => hbd s (hsub hs)) t ⟨h, ht.2⟩
    exact this.trans (hmono (by linarith [ht₀.1, ht.2]))
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    have hrev := existUniq_hasDerivWithinAt_neg (x := α) (v := v) (a := a) (b := t₀)
      (fun s hs => (hd s (hsub hs)).mono hsub)
    have := existUniq_norm_sub_le_right (α := fun s => α (-s)) (v := fun s => -v (-s))
      (c := -t₀) (b := -a) hrev (by simpa using h0)
      (fun s hs => by
        rw [norm_neg]
        exact hbd (-s) (hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (-t) ⟨by linarith, by linarith [ht.1]⟩
    simp only [neg_neg] at this
    exact this.trans (hmono (by linarith [ht₀.2, ht.1]))

/-- Global existence on a compact interval for a field that is globally `K`-Lipschitz in `x`
(on all of `E`) and continuous in `t`, provided `E` has `1`-Lipschitz retractions onto closed
balls about `x₀` (true for `ℝ` and for `ℝⁿ` with the sup norm). Proof: Picard–Lindelöf for the
field truncated by the retraction (bounded, so one step covers `[a, b]`), and a Grönwall
a-priori bound showing the solution never reaches the truncation radius. -/
theorem existUniq_exists_global [CompleteSpace E] (g : E → ℝ → E) {a b t₀ : ℝ} (x₀ : E)
    (ht₀ : t₀ ∈ Icc a b) {K : ℝ≥0} (hcont : ∀ x, ContinuousOn (g x) (Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (fun x => g x t))
    (hret : ∀ R : ℝ, 0 ≤ R → ∃ ρ : E → E, LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x) :
    ∃ x : ℝ → E, IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont x₀)
  set M : ℝ := max C 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hba : 0 ≤ b - a := by linarith [ht₀.1, ht₀.2]
  have hmono := gronwallBound_mono le_rfl hM K.2
  set R : ℝ := gronwallBound 0 K M (b - a) with hRdef
  have hR : 0 ≤ R := by
    have := hmono hba
    rwa [gronwallBound_x0] at this
  obtain ⟨ρ, hρL, hρin, hρfix⟩ := hret R hR
  have hρx₀ : ρ x₀ = x₀ := hρfix x₀ (mem_closedBall_self hR)
  set L : ℝ := M + K * R with hLdef
  have hL : 0 ≤ L := by positivity
  set A : ℝ := L * (b - a) with hAdef
  have hA : 0 ≤ A := by positivity
  have hnorm : ∀ t ∈ Icc a b, ∀ x, ‖g (ρ x) t‖ ≤ M + K * dist (ρ x) x₀ := by
    intro t ht x
    have h1 := (hlip t ht).dist_le_mul (ρ x) x₀
    have h2 := norm_sub_norm_le (g (ρ x) t) (g x₀ t)
    have h3 : ‖g x₀ t‖ ≤ M := (hC t ht).trans (le_max_left _ _)
    rw [dist_eq_norm] at h1
    linarith
  have hf : IsPicardLindelof (fun t x => g (ρ x) t) (⟨t₀, ht₀⟩ : Icc a b) x₀
      A.toNNReal 0 L.toNNReal K := by
    refine ⟨fun t ht => ?_, fun x _ => hcont (ρ x), fun t ht x _ => ?_, ?_⟩
    · have := ((hlip t ht).comp hρL).lipschitzOnWith (s := closedBall x₀ A)
      rw [mul_one] at this
      rw [Real.coe_toNNReal _ hA]
      exact this
    · have := hnorm t ht x
      have h4 : dist (ρ x) x₀ ≤ R := hρin x
      have : (K : ℝ) * dist (ρ x) x₀ ≤ K * R := mul_le_mul_of_nonneg_left h4 K.2
      rw [Real.coe_toNNReal _ hL]
      linarith
    · change (L.toNNReal : ℝ) * max (b - t₀) (t₀ - a) ≤ (A.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hL, Real.coe_toNNReal _ hA, NNReal.coe_zero]
      have : max (b - t₀) (t₀ - a) ≤ b - a := max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left this hL
  obtain ⟨α, hα0, hαd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hbound := existUniq_norm_sub_le (K := K) (M := M) K.2 hM ht₀ hαd hα0 (fun t ht => by
    have := hnorm t ht (α t)
    have h5 : dist (ρ (α t)) x₀ ≤ dist (α t) x₀ := by
      have := hρL.dist_le_mul (α t) x₀
      rw [hρx₀] at this
      simpa using this
    simp only [dist_eq_norm] at h5
    have : (K : ℝ) * dist (ρ (α t)) x₀ ≤ K * ‖α t - x₀‖ := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left h5 K.2
    linarith)
  have hfixα : ∀ t ∈ Icc a b, ρ (α t) = α t := fun t ht =>
    hρfix _ (by rw [mem_closedBall, dist_eq_norm]; exact hbound t ht)
  refine ⟨α, hα0, fun t ht => ⟨?_, mem_univ _⟩⟩
  have := hαd t ht
  rwa [hfixα t ht] at this

/-- Local existence (Picard–Lindelöf) near `t₀ ∈ [a, b]` for a field continuous on
`X × [a, b]` and `K`-Lipschitz in `x` on `X`, when `X` contains a closed ball about `x₀` (and
`E` is finite dimensional, so the ball is compact). The time interval is
`[max a (t₀ − δ), min b (t₀ + δ)]` and the solution stays in that ball. -/
theorem existUniq_exists_local [CompleteSpace E] [ProperSpace E] (g : E → ℝ → E) {X : Set E}
    {a b t₀ ρ : ℝ} {x₀ : E} {K : ℝ≥0} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ)
    (hball : closedBall x₀ ρ ⊆ X)
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => g x t) X) :
    ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x := by
  have hcpt : IsCompact (closedBall x₀ ρ ×ˢ Icc a b) :=
    (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hcont.mono (prod_mono hball subset_rfl))
  set L : ℝ := max C 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  set δ : ℝ := ρ / (L + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hLδ : L * δ ≤ ρ := by
    rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set lo := max a (t₀ - δ)
  set hi := min b (t₀ + δ)
  have ht₀' : t₀ ∈ Icc lo hi := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hf : IsPicardLindelof (fun t x => g x t) (⟨t₀, ht₀'⟩ : Icc lo hi) x₀
      ρ.toNNReal 0 L.toNNReal K := by
    rw [← Real.coe_toNNReal _ hρ.le] at hball
    refine ⟨fun t ht => (hlip t (hsub ht)).mono hball, fun x hx => ?_, fun t ht x hx => ?_, ?_⟩
    · have hmaps : MapsTo (fun t => (x, t)) (Icc lo hi) (X ×ˢ Icc a b) := fun t ht =>
        ⟨hball hx, hsub ht⟩
      exact hcont.comp (continuousOn_const.prodMk continuousOn_id) hmaps
    · rw [Real.coe_toNNReal _ hL]
      rw [Real.coe_toNNReal _ hρ.le] at hx
      exact (hC (x, t) ⟨hx, hsub ht⟩).trans (le_max_left _ _)
    · change (L.toNNReal : ℝ) * max (hi - t₀) (t₀ - lo) ≤ (ρ.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hL, Real.coe_toNNReal _ hρ.le, NNReal.coe_zero]
      have : max (hi - t₀) (t₀ - lo) ≤ δ :=
        max_le (by linarith [min_le_right b (t₀ + δ)]) (by linarith [le_max_right a (t₀ - δ)])
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left this hL).trans hLδ
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf
    (mem_closedBall_self le_rfl : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ))
  refine ⟨α.compProj, ?_, fun t ht => ⟨?_, hball (by
    have := α.compProj_mem_closedBall hf.mul_max_le (t := t)
    rwa [Real.coe_toNNReal _ hρ.le] at this)⟩⟩
  · change α.compProj ((⟨t₀, ht₀'⟩ : Icc lo hi) : ℝ) = x₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc ht₀' hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Enlarging the state set keeps a solution a solution. -/
theorem existUniq_isIVPSolutionOn_mono {g : E → ℝ → E} {X Y : Set E} {x₀ : E} {t₀ : ℝ}
    {I : Set ℝ} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ I x) (hXY : X ⊆ Y) :
    IsIVPSolutionOn g Y x₀ t₀ I x :=
  ⟨hx.1, fun t ht => ⟨(hx.2 t ht).1, hXY (hx.2 t ht).2⟩⟩

omit [NormedSpace ℝ E] in
/-- A Lipschitz bound in the book's form (some real `L`, possibly not given as nonnegative)
yields `LipschitzOnWith` with constant `max L 0`. -/
theorem existUniq_lipschitzOnWith_of_bound {g : E → ℝ → E} {X : Set E} {D : Set ℝ}
    (h : ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, ‖g x t - g x' t‖ ≤ L * ‖x - x'‖) :
    ∃ K : ℝ≥0, ∀ t ∈ D, LipschitzOnWith K (fun x => g x t) X := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.toNNReal, fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
  exact (hL x hx x' hx' t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

omit [NormedSpace ℝ E] in
/-- Joint continuity on `X × D` gives continuity in `t` for each fixed `x ∈ X`. -/
theorem existUniq_continuousOn_slice {g : E → ℝ → E} {X : Set E} {D : Set ℝ}
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ D)) {x : E} (hx : x ∈ X) :
    ContinuousOn (g x) D :=
  hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hx, ht⟩

/-- Local existence and uniqueness in the book's form (generic finite-dimensional state
space): `x₀` interior to `X`, `0` interior to `D`, `g` jointly continuous and Lipschitz in `x`
on `X × D`. There is `δ > 0` with `[-δ, δ] ⊆ D` and a solution on `[-δ, δ]` staying in `X`,
unique among solutions staying in `X`. -/
theorem existUniq_local_book [CompleteSpace E] [ProperSpace E] (g : E → ℝ → E) {X : Set E}
    {D : Set ℝ} {x₀ : E} (hX : X ∈ 𝓝 x₀) (hD : D ∈ 𝓝 (0 : ℝ))
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ D))
    (hlip : ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, ‖g x t - g x' t‖ ≤ L * ‖x - x'‖) :
    ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → E, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) y → EqOn x y (Icc (-δ) δ) := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound hlip
  obtain ⟨ρ, hρ, hρX⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hX
  obtain ⟨ε, hε, hεD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hD
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hεD
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  obtain ⟨δ', hδ', x, hx⟩ := existUniq_exists_local g h0 hρ hρX
    (hcont.mono (prod_mono subset_rfl hεD)) (fun t ht => hK t (hεD ht))
  have hI : Icc (max (-ε) (0 - δ')) (min ε (0 + δ')) = Icc (-min ε δ') (min ε δ') := by
    rw [zero_sub, zero_add, max_neg_neg]
  rw [hI] at hx
  set δ := min ε δ'
  have hδ : 0 < δ := lt_min hε hδ'
  have hsub : Icc (-δ) δ ⊆ D := (Icc_subset_Icc (neg_le_neg (min_le_left _ _))
    (min_le_left _ _)).trans hεD
  refine ⟨δ, hδ, hsub, x, hx, fun y hy => existUniq_eqOn ⟨by linarith, hδ.le⟩
    (fun t ht => hK t (hsub ht)) hx hy⟩

/-- Global existence and uniqueness in the book's form (generic state space with ball
retractions): `X` is the whole space, `D = [a, b]` compact with `0 ∈ D`, `g` jointly
continuous and Lipschitz in `x` on `E × D`. -/
theorem existUniq_global_book [CompleteSpace E] (g : E → ℝ → E) {a b : ℝ} (x₀ : E)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hlip : ∃ L : ℝ, ∀ x ∈ (univ : Set E), ∀ x' ∈ (univ : Set E), ∀ t ∈ Icc a b,
      ‖g x t - g x' t‖ ≤ L * ‖x - x'‖)
    (hret : ∀ R : ℝ, 0 ≤ R → ∃ ρ : E → E, LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x) :
    ∃ x : ℝ → E, IsIVPSolutionOn g univ x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g univ x₀ 0 (Icc a b) y → EqOn x y (Icc a b) := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound hlip
  obtain ⟨x, hx⟩ := existUniq_exists_global g x₀ h0 (K := K)
    (fun y => existUniq_continuousOn_slice hcont (mem_univ y))
    (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hret
  exact ⟨x, hx, fun y hy => existUniq_eqOn h0 hK hx hy⟩

/-- The clamp onto `[x₀ − R, x₀ + R]` is a `1`-Lipschitz retraction of `ℝ` onto the closed
ball. -/
theorem existUniq_retract_real (x₀ R : ℝ) (hR : 0 ≤ R) :
    ∃ ρ : ℝ → ℝ, LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x := by
  refine ⟨fun x => max (x₀ - R) (min (x₀ + R) x),
    (LipschitzWith.id.const_min _).const_max _, fun x => ?_, fun x hx => ?_⟩
  · rw [Real.closedBall_eq_Icc]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [Real.closedBall_eq_Icc] at hx
    simp only
    rw [min_eq_right hx.2, max_eq_right hx.1]

/-- The coordinatewise clamp is a `1`-Lipschitz retraction of `ℝⁿ` (sup norm) onto the closed
ball (a box). -/
theorem existUniq_retract_pi {n : ℕ} (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ ρ : (Fin n → ℝ) → (Fin n → ℝ), LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x := by
  refine ⟨fun x i => max (x₀ i - R) (min (x₀ i + R) (x i)), ?_, fun x => ?_, fun x hx => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    have h := ((LipschitzWith.id.const_min (x₀ i + R)).const_max (x₀ i - R)).dist_le_mul
      (x i) (y i)
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans (dist_le_pi_dist x y i)
  · rw [mem_closedBall, dist_pi_le_iff hR]
    intro i
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith [le_max_left (x₀ i - R) (min (x₀ i + R) (x i))]
    · have := max_le (by linarith : x₀ i - R ≤ x₀ i + R) (min_le_left (x₀ i + R) (x i))
      linarith
  · rw [mem_closedBall, dist_pi_le_iff hR] at hx
    funext i
    have := hx i
    rw [Real.dist_eq, abs_le] at this
    simp only
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Continuous dependence (Lipschitz case, generic state space): for a field `g` globally
`K`-Lipschitz in `x`, a solution `x` of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]`, and any
`ε > 0`, there is `δ > 0` such that every solution of any perturbed problem with
`‖g̃ − g‖ < δ` and `‖x̃₀ − x₀‖ < δ` stays within `ε` of `x` on `[a, b]`. -/
theorem existUniq_continuous_dependence {g : E → ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {K : ℝ≥0} (hlip : ∀ t ∈ Icc a b, LipschitzWith K (fun x => g x t)) {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ y, ∀ t ∈ Icc a b, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → E, IsIVPSolutionOn g' univ x₀' t₀ (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε := by
  intro ε hε
  have hK : (0 : ℝ) ≤ K := K.2
  set G : ℝ := gronwallBound 0 K (1 + K) (b - a) with hGdef
  have hG : 0 ≤ G := by
    have := gronwallBound_mono (δ := 0) (ε := 1 + (K : ℝ)) le_rfl (by positivity) hK
      (show (0 : ℝ) ≤ b - a by linarith [ht₀.1, ht₀.2])
    rwa [gronwallBound_x0] at this
  refine ⟨ε / (2 * (1 + G)), by positivity, fun g' x₀' hg hx₀ x' hx' t ht => ?_⟩
  set δ : ℝ := ε / (2 * (1 + G)) with hδdef
  have hδ : 0 < δ := by positivity
  have hw : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => x' s - x s)
      (g' (x' s) s - g (x s) s) (Icc a b) s := fun s hs => (hx'.2 s hs).1.sub (hx.2 s hs).1
  have hw0 : ‖x' t₀ - x t₀‖ < δ := by rw [hx'.1, hx.1]; exact hx₀
  have hbd : ∀ s ∈ Icc a b, ‖g' (x' s) s - g (x s) s‖ ≤
      K * ‖(x' s - x s) - (x' t₀ - x t₀)‖ + δ * (1 + K) := by
    intro s hs
    have h1 := (hg (x' s) s hs).le
    have h2 := (hlip s hs).dist_le_mul (x' s) (x s)
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (g' (x' s) s) (g (x' s) s) (g (x s) s)
    have h4 := norm_sub_norm_le (x' s - x s) (x' t₀ - x t₀)
    have h5 : (K : ℝ) * ‖x' s - x s‖ ≤ K * (‖(x' s - x s) - (x' t₀ - x t₀)‖ + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    nlinarith
  have hmain := existUniq_norm_sub_le hK (by positivity) ht₀ hw rfl hbd t ht
  have hlin : gronwallBound 0 K (δ * (1 + K)) (b - a) = δ * G := by
    rw [hGdef]
    unfold gronwallBound
    split_ifs <;> ring
  rw [hlin] at hmain
  have h6 := norm_sub_norm_le (x' t - x t) (x' t₀ - x t₀)
  have h7 : δ * (1 + G) = ε / 2 := by
    rw [hδdef]
    field_simp
  nlinarith

end ExistenceUniqueness

section ExistenceUniquenessBook

/-- Acemoglu, Definition B.1, MS p. 1173: the scalar equation `ẋ = g(x, t)` satisfies the
Lipschitz condition on the strip `X × D` if `|g(x, t) − g(x', t)| ≤ L|x − x'|` for some real
`L` and all `x, x' ∈ X`, `t ∈ D`. -/
def definition_B_1 (g : ℝ → ℝ → ℝ) (X D : Set ℝ) : Prop :=
  ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, |g x t - g x' t| ≤ L * |x - x'|

/-- Acemoglu, Definition B.2, MS p. 1174: the system `ẋ = G(x, t)` in `ℝⁿ` satisfies the
Lipschitz condition on `X × D`. (`ℝⁿ` is `Fin n → ℝ` with its sup norm; all norms on `ℝⁿ`
are equivalent, so the condition does not depend on the choice. The book's text refers to
(B.24) here; it means the system (B.25).) -/
def definition_B_2 {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (X : Set (Fin n → ℝ))
    (D : Set ℝ) : Prop :=
  ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, ‖G x t - G x' t‖ ≤ L * ‖x - x'‖

/-- Definition B.1 is satisfied (non-vacuity): `g(x, t) = c x + h(t)` with `L = |c|`. -/
theorem definition_B_1_affine (c : ℝ) (h : ℝ → ℝ) (X D : Set ℝ) :
    definition_B_1 (fun x t => c * x + h t) X D := by
  refine ⟨|c|, fun x _ x' _ t _ => ?_⟩
  rw [show c * x + h t - (c * x' + h t) = c * (x - x') by ring]
  exact (abs_mul _ _).le

/-- Definition B.2 is satisfied (non-vacuity): `G(x, t) = c x + h(t)` with `L = |c|`. -/
theorem definition_B_2_affine {n : ℕ} (c : ℝ) (h : ℝ → Fin n → ℝ) (X : Set (Fin n → ℝ))
    (D : Set ℝ) : definition_B_2 (fun x t => c • x + h t) X D := by
  refine ⟨|c|, fun x _ x' _ t _ => ?_⟩
  rw [show c • x + h t - (c • x' + h t) = c • (x - x') by rw [smul_sub]; abel, norm_smul,
    Real.norm_eq_abs]

/-- Acemoglu, Theorem B.8 (Picard's Theorem I), MS p. 1173, with the hypothesis made explicit
that `x₀` is an interior point of `X` (and, as the book assumes throughout, `0` is interior to
`D`): for `g` continuous on `X × D` and Lipschitz there (Definition B.1) there is `δ > 0` with
`[-δ, δ] ⊆ D` and a solution of `ẋ = g(x, t)`, `x(0) = x₀`, on `[-δ, δ]`, unique among solutions
staying in `X`. See `theorem_B_8_printed_false` for `x₀` on the boundary of `X`. -/
theorem theorem_B_8 (g : ℝ → ℝ → ℝ) {X D : Set ℝ} {x₀ : ℝ} (hX : X ∈ 𝓝 x₀)
    (hD : D ∈ 𝓝 (0 : ℝ)) (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ D))
    (hlip : definition_B_1 g X D) :
    ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) y → EqOn x y (Icc (-δ) δ) :=
  existUniq_local_book g hX hD hcont (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)

/-- Acemoglu, Theorem B.8, MS p. 1173, as printed (only `x₀ ∈ X`) is false: with
`X = [0, ∞)`, `D = ℝ`, `g ≡ −1`, `x₀ = 0`, the only solution is `x(t) = −t`, which leaves `X`
for every `t > 0`. -/
theorem theorem_B_8_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (X D : Set ℝ) (x₀ : ℝ), x₀ ∈ X → D ∈ 𝓝 (0 : ℝ) →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ D) → definition_B_1 g X D →
      ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) x := by
  intro h
  obtain ⟨δ, hδ, -, x, hx⟩ := h (fun _ _ => -1) (Ici 0) univ 0 (mem_Ici.2 le_rfl) univ_mem
    continuousOn_const ⟨0, fun _ _ _ _ _ _ => by simp⟩
  have hy : IsIVPSolutionOn (fun _ _ => (-1 : ℝ)) univ 0 0 (Icc (-δ) δ) (fun t => -t) :=
    ⟨neg_zero, fun t _ => ⟨hasDerivWithinAt_neg (x := t) (s := Icc (-δ) δ),
      mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) ⟨by linarith, hδ.le⟩
    (fun _ _ => (LipschitzWith.const (-1 : ℝ)).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by linarith, le_rfl⟩ : δ ∈ Icc (-δ) δ)
  have hmem : x δ ∈ Ici (0 : ℝ) := (hx.2 δ ⟨by linarith, le_rfl⟩).2
  rw [heq, mem_Ici] at hmem
  linarith

/-- Acemoglu, Theorem B.9 (Existence and Uniqueness on Compact Sets I), MS p. 1173, corrected:
with `X = ℝ` (so the Lipschitz condition holds on the whole strip `ℝ × D`) and `D = [a, b]`
compact containing `0`, a continuous `g` gives a unique solution on all of `D`. The printed
version allows a proper subset `X`; see `theorem_B_9_printed_false`. -/
theorem theorem_B_9 (g : ℝ → ℝ → ℝ) {a b : ℝ} (x₀ : ℝ) (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hlip : definition_B_1 g univ (Icc a b)) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn g univ x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g univ x₀ 0 (Icc a b) y → EqOn x y (Icc a b) :=
  existUniq_global_book g x₀ h0 hcont (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
    (existUniq_retract_real x₀)

/-- Acemoglu, Theorem B.9, MS p. 1173, as printed (Lipschitz on `X × D` for a subset `X`) is
false: `g ≡ 1`, `X = [-1, 1]`, `D = [-2, 2]`, `x₀ = 0`; the solution `x(t) = t` leaves `X`,
so there is no solution on all of `D` with values in `X`. -/
theorem theorem_B_9_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (X : Set ℝ) (a b x₀ : ℝ), x₀ ∈ X → a < 0 → 0 < b →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b) →
      definition_B_1 g X (Icc a b) → ∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc a b) x := by
  intro h
  obtain ⟨x, hx⟩ := h (fun _ _ => 1) (Icc (-1) 1) (-2) 2 0 ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) continuousOn_const ⟨0, fun _ _ _ _ _ _ => by simp⟩
  have hy : IsIVPSolutionOn (fun _ _ => (1 : ℝ)) univ 0 0 (Icc (-2) 2) (fun t => t) :=
    ⟨rfl, fun t _ => ⟨hasDerivWithinAt_id t _, mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-2) 2)
    (fun _ _ => (LipschitzWith.const (1 : ℝ)).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Icc (-2) 2)
  have hmem : x 2 ∈ Icc (-1 : ℝ) 1 := (hx.2 2 ⟨by norm_num, le_rfl⟩).2
  rw [heq] at hmem
  norm_num at hmem

/-- Acemoglu, Theorem B.10 (Picard's Theorem II), MS p. 1174, for systems in `ℝⁿ`, with `x₀`
interior to `X` and `0` interior to `D`. -/
theorem theorem_B_10 {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {X : Set (Fin n → ℝ)}
    {D : Set ℝ} {x₀ : Fin n → ℝ} (hX : X ∈ 𝓝 x₀) (hD : D ∈ 𝓝 (0 : ℝ))
    (hcont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ D))
    (hlip : definition_B_2 G X D) :
    ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc (-δ) δ) x ∧
      ∀ y, IsIVPSolutionOn G X x₀ 0 (Icc (-δ) δ) y → EqOn x y (Icc (-δ) δ) :=
  existUniq_local_book G hX hD hcont hlip

/-- Acemoglu, Theorem B.11 (Existence and Uniqueness on Compact Sets II), MS p. 1174,
corrected: `X = ℝⁿ`, `D = [a, b]` compact containing `0`. -/
theorem theorem_B_11 {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {a b : ℝ} (x₀ : Fin n → ℝ)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (univ ×ˢ Icc a b))
    (hlip : definition_B_2 G univ (Icc a b)) :
    ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G univ x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn G univ x₀ 0 (Icc a b) y → EqOn x y (Icc a b) :=
  existUniq_global_book G x₀ h0 hcont hlip (existUniq_retract_pi x₀)

/-- Acemoglu, Theorem B.11, MS p. 1174, as printed (a proper subset `X ⊂ ℝⁿ`) is false, already
for `n = 1`: `G ≡ 1`, `X` the closed unit ball, `D = [-2, 2]`, `x₀ = 0`. -/
theorem theorem_B_11_printed_false :
    ¬ ∀ (n : ℕ) (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (X : Set (Fin n → ℝ)) (a b : ℝ)
      (x₀ : Fin n → ℝ), x₀ ∈ X → a < 0 → 0 < b →
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ Icc a b) →
      definition_B_2 G X (Icc a b) → ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc a b) x := by
  intro h
  set v : Fin 1 → ℝ := fun _ => 1
  obtain ⟨x, hx⟩ := h 1 (fun _ _ => v) (closedBall 0 1) (-2) 2 0 (mem_closedBall_self zero_le_one)
    (by norm_num) (by norm_num) continuousOn_const ⟨0, fun _ _ _ _ _ _ => by simp⟩
  have hy : IsIVPSolutionOn (fun _ _ => v) univ 0 0 (Icc (-2) 2) (fun t => t • v) :=
    ⟨zero_smul _ _, fun t _ => ⟨by simpa using (hasDerivWithinAt_id t (Icc (-2) 2)).smul_const v,
      mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-2) 2)
    (fun _ _ => (LipschitzWith.const v).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Icc (-2) 2)
  have hmem : x 2 ∈ closedBall (0 : Fin 1 → ℝ) 1 := (hx.2 2 ⟨by norm_num, le_rfl⟩).2
  rw [heq, mem_closedBall, dist_zero_right] at hmem
  have : ‖(2 : ℝ) • v‖ = 2 := by
    rw [norm_smul, pi_norm_const]
    norm_num
  linarith

/-- The conclusion of Acemoglu, Theorem B.12 (Peano's Theorem), MS p. 1174, for a scalar
`g : X × [a, b] → ℝ`: through every `(x₀, t₀) ∈ X × [a, b]` passes at least one solution of
`ẋ = g(x, t)`, defined on `[a, b] ∩ [t₀ − δ, t₀ + δ]` for some `δ > 0` and staying in `X`. The
general theorem (continuity of `g` suffices, for open `X`) is not proved here (programme
decision 6: Euler polygons and Arzelà–Ascoli); instances follow. -/
def theorem_B_12_conclusion (g : ℝ → ℝ → ℝ) (X : Set ℝ) (a b : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∃ x : ℝ → ℝ,
    IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x

/-- Acemoglu, Theorem B.12, MS p. 1174, instance: the Peano conclusion holds (with `X = ℝ`) for
every `g` continuous on `ℝ × [a, b]` that is locally Lipschitz in `x`, uniformly in `t`
(Picard–Lindelöf). -/
theorem theorem_B_12_of_locally_lipschitz (g : ℝ → ℝ → ℝ) {a b : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hloc : ∀ x₀ : ℝ, ∃ ρ > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith K (fun x => g x t) (closedBall x₀ ρ)) :
    theorem_B_12_conclusion g univ a b := by
  intro x₀ _ t₀ ht₀
  obtain ⟨ρ, hρ, K, hK⟩ := hloc x₀
  obtain ⟨δ, hδ, x, hx⟩ := existUniq_exists_local g ht₀ hρ subset_rfl
    (hcont.mono (prod_mono (subset_univ _) subset_rfl)) hK
  exact ⟨δ, hδ, x, existUniq_isIVPSolutionOn_mono hx (subset_univ _)⟩

/-- Acemoglu, Theorem B.12, MS p. 1174, as printed for an arbitrary set `X` is false: with
`X = [0, ∞)`, `g ≡ −1` (continuous) and `(x₀, t₀) = (0, 0)`, every solution is `x(t) = −t` near
`0` and leaves `X`. Peano's theorem needs `X` open (or `x₀` interior to `X`). -/
theorem theorem_B_12_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (X : Set ℝ) (a b : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b) →
      theorem_B_12_conclusion g X a b := by
  intro h
  obtain ⟨δ, hδ, x, hx⟩ := h (fun _ _ => -1) (Ici 0) (-1) 1 continuousOn_const 0
    (mem_Ici.2 le_rfl) 0 ⟨by norm_num, by norm_num⟩
  set lo : ℝ := max (-1) (0 - δ)
  set hi : ℝ := min 1 (0 + δ)
  have hlo : lo ≤ 0 := max_le (by norm_num) (by linarith)
  have hhi : 0 < hi := lt_min one_pos (by linarith)
  have hy : IsIVPSolutionOn (fun _ _ => (-1 : ℝ)) univ 0 0 (Icc lo hi) (fun t => -t) :=
    ⟨neg_zero, fun t _ => ⟨hasDerivWithinAt_neg (x := t) (s := Icc lo hi), mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) ⟨hlo, hhi.le⟩
    (fun _ _ => (LipschitzWith.const (-1 : ℝ)).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by linarith, le_rfl⟩ : hi ∈ Icc lo hi)
  have hmem : x hi ∈ Ici (0 : ℝ) := (hx.2 hi ⟨by linarith, le_rfl⟩).2
  rw [heq, mem_Ici] at hmem
  linarith

/-- The derivative of `u ↦ u|u|` is `2|u|` (at every point, including `0`). -/
theorem existUniq_hasDerivAt_mul_abs (u : ℝ) :
    HasDerivAt (fun s : ℝ => s * |s|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hev : (fun s : ℝ => s * |s|) =ᶠ[𝓝 u] fun s => -(s * s) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [abs_of_neg hs]
      ring
    have hd := ((hasDerivAt_id u).mul (hasDerivAt_id u)).neg.congr_of_eventuallyEq hev
    rw [abs_of_neg h]
    convert hd using 1
    simp only [id]
    ring
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    have h1 : (fun h : ℝ => |h|) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have h2 := h1.mul_isBigO (Asymptotics.isBigO_refl (fun h : ℝ => h) (𝓝 0))
    simp only [one_mul] at h2
    refine h2.congr_left fun h => ?_
    ring
  · have hev : (fun s : ℝ => s * |s|) =ᶠ[𝓝 u] fun s => s * s := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [abs_of_pos hs]
    have hd := ((hasDerivAt_id u).mul (hasDerivAt_id u)).congr_of_eventuallyEq hev
    rw [abs_of_pos h]
    convert hd using 1
    simp only [id]
    ring

/-- Acemoglu, Theorem B.12, MS p. 1174, instance not covered by Picard: `ẋ = 2√|x|` (continuous,
not Lipschitz at `0`, `existUniq_sqrt_not_lipschitz`). Through `(x₀, t₀)` passes
`x(t) = s|s|` with `s = t − t₀ + c` and `c|c| = x₀`. -/
theorem theorem_B_12_sqrt (a b : ℝ) :
    theorem_B_12_conclusion (fun x _ => 2 * Real.sqrt |x|) univ a b := by
  intro x₀ _ t₀ _
  set c : ℝ := if 0 ≤ x₀ then Real.sqrt x₀ else -Real.sqrt (-x₀) with hcdef
  have hc : c * |c| = x₀ := by
    by_cases h : 0 ≤ x₀
    · simp only [hcdef, h, ↓reduceIte]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h]
    · simp only [hcdef, h, ↓reduceIte]
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
        Real.mul_self_sqrt (by linarith)]
      ring
  refine ⟨1, one_pos, fun t => (t - t₀ + c) * |t - t₀ + c|, by simp [hc],
    fun t _ => ⟨?_, mem_univ _⟩⟩
  have hd := (existUniq_hasDerivAt_mul_abs (t - t₀ + c)).comp t
    (((hasDerivAt_id t).sub_const t₀).add_const c)
  have hs : Real.sqrt (abs ((t - t₀ + c) * |t - t₀ + c|)) = |t - t₀ + c| := by
    rw [abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg _)]
  change HasDerivWithinAt _ (2 * Real.sqrt (abs ((t - t₀ + c) * |t - t₀ + c|))) _ t
  rw [hs]
  exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ t).hasDerivWithinAt

/-- `g(x, t) = 2√|x|` violates Definition B.1 on every strip `X × D` with `X` a neighbourhood
of `0` (and `D` nonempty): `2√x ≤ Lx` fails for small `x > 0`. -/
theorem existUniq_sqrt_not_lipschitz {X D : Set ℝ} (hX : X ∈ 𝓝 (0 : ℝ)) (hD : D.Nonempty) :
    ¬ definition_B_1 (fun x _ => 2 * Real.sqrt |x|) X D := by
  rintro ⟨L, hL⟩
  obtain ⟨t, ht⟩ := hD
  obtain ⟨ρ, hρ, hρX⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hX
  set s : ℝ := min (Real.sqrt ρ) (1 / (|L| + 1)) with hsdef
  have hs : 0 < s := lt_min (Real.sqrt_pos.2 hρ) (by positivity)
  have hsρ : s ^ 2 ≤ ρ := by
    calc s ^ 2 ≤ Real.sqrt ρ ^ 2 := pow_le_pow_left₀ hs.le (min_le_left _ _) 2
      _ = ρ := Real.sq_sqrt hρ.le
  have hx : s ^ 2 ∈ X := hρX (by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hsρ)
  have h0 : (0 : ℝ) ∈ X := hρX (mem_closedBall_self hρ.le)
  have hineq := hL (s ^ 2) hx 0 h0 t ht
  have e1 : Real.sqrt |s ^ 2| = s := by
    rw [abs_of_nonneg (by positivity), Real.sqrt_sq hs.le]
  simp only [e1, abs_zero, Real.sqrt_zero, mul_zero, sub_zero] at hineq
  rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)] at hineq
  have hs1 : s * (|L| + 1) ≤ 1 := by
    have : s ≤ 1 / (|L| + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hLs : L * s ^ 2 ≤ |L| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
  nlinarith [abs_nonneg L]

/-- Acemoglu, Theorem B.13 (Continuity of Solutions), MS p. 1174, corrected: assume `g`
satisfies the Lipschitz condition (Definition B.1) on `ℝ × D`, `D = [a, b]` compact with
`0 ∈ D`. Then for every `ε > 0` there is `δ > 0` such that every solution `x̃` of a perturbed
problem `ẋ = g̃(x, t)`, `x(0) = x̃₀`, with `|g̃ − g| < δ` on `ℝ × D` and `|x̃₀ − x₀| < δ` satisfies
`|x̃(t) − x(t)| < ε` on `D`. (Continuity of `g̃` is not needed.) Without a uniqueness hypothesis
the printed statement is false: `theorem_B_13_printed_false`. -/
theorem theorem_B_13 (g : ℝ → ℝ → ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hlip : definition_B_1 g univ (Icc a b)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g univ x₀ 0 (Icc a b) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      (∀ y, ∀ t ∈ Icc a b, |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
      ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, |x' t - x t| < ε := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound (g := g) (X := univ) (D := Icc a b)
    (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
  have := existUniq_continuous_dependence h0 (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hx
  simpa only [Real.norm_eq_abs] using this

/-- Acemoglu, Theorem B.13, MS p. 1174, for systems in `ℝⁿ` ("can also be extended to
systems"), under the Lipschitz condition of Definition B.2 on `ℝⁿ × D`. -/
theorem theorem_B_13_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (hlip : definition_B_2 G univ (Icc a b)) {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsIVPSolutionOn G univ x₀ 0 (Icc a b) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (G' : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀' : Fin n → ℝ),
      (∀ y, ∀ t ∈ Icc a b, ‖G' y t - G y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → Fin n → ℝ, IsIVPSolutionOn G' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound hlip
  exact existUniq_continuous_dependence h0 (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hx

/-- Acemoglu, Theorem B.13, MS p. 1174, as printed (only continuity of `g`) is false:
`ẋ = 2√|x|`, `x(0) = 0`, `D = [-1, 1]` has the solutions `x ≡ 0` and `x̃(t) = t|t|`; with
`g̃ = g` and `x̃₀ = x₀` every `δ` is admissible, yet `|x̃(1) − x(1)| = 1`. -/
theorem theorem_B_13_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (a b x₀ : ℝ) (x : ℝ → ℝ), a < 0 → 0 < b →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b) →
      IsIVPSolutionOn g univ x₀ 0 (Icc a b) x →
      ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2)
        (univ ×ˢ Icc a b) → ∀ x₀' : ℝ,
        (∀ y, ∀ t ∈ Icc a b, |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
        ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc a b) x' →
        ∀ t ∈ Icc a b, |x' t - x t| < ε := by
  intro h
  set g : ℝ → ℝ → ℝ := fun x _ => 2 * Real.sqrt |x| with hgdef
  have hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc (-1) 1) :=
    Continuous.continuousOn
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst)))
  have hzero : IsIVPSolutionOn g univ 0 0 (Icc (-1) 1) (fun _ => 0) :=
    ⟨rfl, fun t _ => ⟨by simpa [hgdef] using hasDerivWithinAt_const t (Icc (-1 : ℝ) 1) (0 : ℝ),
      mem_univ _⟩⟩
  have hsq : IsIVPSolutionOn g univ 0 0 (Icc (-1) 1) (fun t => t * |t|) := by
    refine ⟨by simp, fun t _ => ⟨?_, mem_univ _⟩⟩
    have hs : Real.sqrt (abs (t * |t|)) = |t| := by
      rw [abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg _)]
    change HasDerivWithinAt _ (2 * Real.sqrt (abs (t * |t|))) _ t
    rw [hs]
    exact (existUniq_hasDerivAt_mul_abs t).hasDerivWithinAt
  obtain ⟨δ, hδ, hδall⟩ := h g (-1) 1 0 (fun _ => 0) (by norm_num) (by norm_num) hcont hzero 1
    one_pos
  have := hδall g hcont 0 (fun y t _ => by simpa using hδ) (by simpa using hδ) _ hsq 1
    ⟨by norm_num, le_rfl⟩
  norm_num at this

end ExistenceUniquenessBook

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Difference equations (Acemoglu, §B.8 and Exercises B.9–B.10)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, MS pp. 1175–1178.

* Scalar `x(t + 1) = a x(t) + b`: closed form `text_B_8_scalar_solution`, steady state
  `text_B_8_scalar_steady_state`, convergence for `|a| < 1` (`text_B_8_scalar_tendsto`) and
  divergence for `|a| > 1` (`text_B_8_scalar_diverges`), reusing Miao's `eq_1_3` family from
  `DifferenceEquations.Scalar`.
* Theorem B.14 (distinct real eigenvalues): `theorem_B_14`, `theorem_B_14_solves`.
* Theorem B.15 (time-varying linear system; printed title says "Differential"): with the
  product state-transition matrix `diffEqB_stateTransition` (`Φ(t, s) = A(t − 1) ⋯ A(s)`),
  `theorem_B_15` = `exercise_B_9`, no invertibility needed. The representation
  `Φ(t, s) = X(t)X(s)⁻¹` holds when every `A(t)` is invertible
  (`theorem_B_15_fundamental_inverse`) and fails otherwise (`theorem_B_15_printed_false`,
  `theorem_B_15_printed_false_singular`).
* Theorem B.16 (existence and uniqueness for `x(t + 1) = G(x(t))`): `theorem_B_16`.
* Exercise B.10 (`n`th-order equation, `H` taking `t` as an argument): `exercise_B_10`, via the
  recursive solution `exerciseB10Solution`; the autonomous form `exercise_B_10_autonomous`.
-/

namespace Acemoglu.DifferentialEquations

open Filter Topology Finset
open scoped Matrix

section DifferenceEquationsB

/-- Acemoglu, §B.8, MS p. 1175: the solution of `x(t + 1) = a x(t) + b`, `x(0) = x₀`, is
`x₀ + bt` if `a = 1` and `aᵗ(x₀ − b/(1 − a)) + b/(1 − a)` otherwise (the case `a ≠ 1` is Miao's
(1.3), `Miao.DifferenceEquations.eq_1_3`). -/
theorem text_B_8_scalar_solution (a b x₀ : ℝ) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = a * x t + b)
    (h0 : x 0 = x₀) (t : ℕ) :
    x t = if a = 1 then x₀ + b * t else a ^ t * (x₀ - b / (1 - a)) + b / (1 - a) := by
  by_cases ha : a = 1
  · simp only [ha, ↓reduceIte]
    subst ha
    induction t with
    | zero => simp [h0]
    | succ k ih => rw [hx k, ih]; push_cast; ring
  · simp only [ha, ↓reduceIte]
    have hs : Miao.DifferenceEquations.IsScalarSol a b (fun _ => 1) x := fun t => by
      rw [hx t, mul_one]
    rw [(Miao.DifferenceEquations.eq_1_3 ha x).1 hs t, h0]
    ring

/-- Acemoglu, §B.8, MS p. 1175: for `a ≠ 1` the point `x* = b/(1 − a)` is a steady state of
`x(t + 1) = a x(t) + b`. -/
theorem text_B_8_scalar_steady_state {a : ℝ} (ha : a ≠ 1) (b : ℝ) :
    b / (1 - a) = a * (b / (1 - a)) + b := by
  have h : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  field_simp
  ring

/-- Acemoglu, §B.8, MS p. 1175: if `|a| < 1` every solution converges to `x* = b/(1 − a)`
(Miao, `eq_1_3_tendsto`). -/
theorem text_B_8_scalar_tendsto {a b : ℝ} (ha : |a| < 1) {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = a * x t + b) : Tendsto x atTop (𝓝 (b / (1 - a))) :=
  Miao.DifferenceEquations.eq_1_3_tendsto ha fun t => by rw [hx t, mul_one]

/-- Acemoglu, §B.8, MS p. 1175: if `|a| > 1` every solution not starting at `x*` diverges,
`|x(t)| → ∞` (Miao, `eq_1_3_diverges`). -/
theorem text_B_8_scalar_diverges {a b : ℝ} (ha : 1 < |a|) {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = a * x t + b) (h0 : x 0 ≠ b / (1 - a)) :
    Tendsto (fun t => |x t|) atTop atTop :=
  Miao.DifferenceEquations.eq_1_3_diverges ha (fun t => by rw [hx t, mul_one]) h0

/-- The sequence `∑ⱼ cⱼ ξⱼᵗ v_{ξⱼ}` solves `x(t + 1) = A x(t)` when each `v_{ξⱼ}` is an
eigenvector of `A` for `ξⱼ`. -/
theorem theorem_B_14_solves {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (v : Fin n → Fin n → ℝ) (hAv : ∀ j, A *ᵥ v j = ξ j • v j) (c : Fin n → ℝ) (t : ℕ) :
    ∑ j, (c j * ξ j ^ (t + 1)) • v j = A *ᵥ ∑ j, (c j * ξ j ^ t) • v j := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, hAv j, smul_smul, pow_succ]
  ring_nf

/-- Acemoglu, Theorem B.14, MS p. 1175: if `A` has `n` distinct real eigenvalues `ξ₁, …, ξₙ`
with eigenvectors `v_{ξ₁}, …, v_{ξₙ}`, then there are unique constants `c₁, …, cₙ` (fixed by
`x₀`) such that every solution of `x(t + 1) = A x(t)`, `x(0) = x₀`, is
`x(t) = ∑ⱼ cⱼ ξⱼᵗ v_{ξⱼ}`. (The eigenvectors are linearly independent, hence a basis of `ℝⁿ`;
existence and uniqueness of the solution itself is Theorem B.16; that the formula solves the
equation is `theorem_B_14_solves`.) -/
theorem theorem_B_14 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (hξ : Function.Injective ξ) (v : Fin n → Fin n → ℝ) (hv0 : ∀ j, v j ≠ 0)
    (hAv : ∀ j, A *ᵥ v j = ξ j • v j) (x₀ : Fin n → ℝ) :
    ∃! c : Fin n → ℝ, ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = A *ᵥ x t) → x 0 = x₀ →
      ∀ t, x t = ∑ j, (c j * ξ j ^ t) • v j := by
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) ξ hξ v fun j =>
      Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact hAv j), hv0 j⟩
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : x₀ ∈ Submodule.span ℝ (Set.range v))
  -- the formula, for any `c'`, matches every solution once it matches at `t = 0`
  have hform : ∀ c' : Fin n → ℝ, ∑ j, c' j • v j = x₀ → ∀ x : ℕ → Fin n → ℝ,
      (∀ t, x (t + 1) = A *ᵥ x t) → x 0 = x₀ → ∀ t, x t = ∑ j, (c' j * ξ j ^ t) • v j := by
    intro c' hc' x hx h0 t
    induction t with
    | zero => simp [h0, hc']
    | succ k ih => rw [hx k, ih, theorem_B_14_solves A ξ v hAv c' k]
  refine ⟨c, hform c hc, fun c' hc' => ?_⟩
  have h0 := hc' (fun t => (A ^ t) *ᵥ x₀) (fun t => by rw [pow_succ', Matrix.mulVec_mulVec])
    (by simp) 0
  simp only [pow_zero, Matrix.one_mulVec, mul_one] at h0
  have hsum : ∑ j, (c' j - c j) • v j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← h0, hc, sub_self]
  have := Fintype.linearIndependent_iff.1 hli _ hsum
  funext j
  linarith [this j]

/-- The state-transition matrix of `x(t + 1) = A(t) x(t)`: `Φ(t, s) = A(t − 1) ⋯ A(s)` for
`s ≤ t` (the identity when `s = t`, and also, by convention, when `s > t`). -/
def diffEqB_stateTransition {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | t + 1, s => if s ≤ t then A t * diffEqB_stateTransition A t s else 1

/-- `Φ(t, t) = I`. -/
theorem diffEqB_stateTransition_self {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    diffEqB_stateTransition A t t = 1 := by
  cases t with
  | zero => rfl
  | succ k => simp [diffEqB_stateTransition]

/-- `Φ(t + 1, s) = A(t) Φ(t, s)` for `s ≤ t`. -/
theorem diffEqB_stateTransition_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) {s t : ℕ}
    (h : s ≤ t) : diffEqB_stateTransition A (t + 1) s = A t * diffEqB_stateTransition A t s := by
  simp [diffEqB_stateTransition, h]

/-- Acemoglu, Theorem B.15, MS p. 1176 (printed title "… Differential Equations"; it is about
difference equations), with the state-transition matrix as the product
`Φ(t, s) = A(t − 1) ⋯ A(s)`: the solution of `x(t + 1) = A(t) x(t) + B(t)`, `x(0) = x₀`, is
`x(t) = Φ(t, 0) x₀ + ∑_{s<t} Φ(t, s + 1) B(s)`. No invertibility is needed in this form. -/
theorem theorem_B_15 {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t) (t : ℕ) :
    x t = diffEqB_stateTransition A t 0 *ᵥ x 0 +
      ∑ s ∈ range t, diffEqB_stateTransition A t (s + 1) *ᵥ B s := by
  induction t with
  | zero => simp [diffEqB_stateTransition]
  | succ k ih =>
    rw [hx k, ih, Finset.sum_range_succ, diffEqB_stateTransition_self, Matrix.one_mulVec,
      diffEqB_stateTransition_succ A (Nat.zero_le k), Matrix.mulVec_add, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec]
    have hsum : ∑ s ∈ range k, A k *ᵥ (diffEqB_stateTransition A k (s + 1) *ᵥ B s) =
        ∑ s ∈ range k, diffEqB_stateTransition A (k + 1) (s + 1) *ᵥ B s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [diffEqB_stateTransition_succ A (Finset.mem_range.1 hs), Matrix.mulVec_mulVec]
    rw [hsum]
    abel

/-- Acemoglu, Exercise B.9, MS p. 1178: prove Theorem B.15 (by induction; `theorem_B_15`). -/
theorem exercise_B_9 {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t) (t : ℕ) :
    x t = diffEqB_stateTransition A t 0 *ᵥ x 0 +
      ∑ s ∈ range t, diffEqB_stateTransition A t (s + 1) *ᵥ B s :=
  theorem_B_15 A B x hx t

/-- A matrix solution `X(t + 1) = A(t) X(t)` satisfies `X(t) = Φ(t, s) X(s)` for `s ≤ t`. -/
theorem diffEqB_stateTransition_fundamental {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ t, X (t + 1) = A t * X t) {s t : ℕ}
    (hst : s ≤ t) : X t = diffEqB_stateTransition A t s * X s := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.1 hst
    simp [diffEqB_stateTransition]
  | succ k ih =>
    rcases Nat.lt_or_ge k s with h | h
    · obtain rfl : s = k + 1 := by omega
      rw [diffEqB_stateTransition_self, Matrix.one_mul]
    · rw [hX k, ih h, diffEqB_stateTransition_succ A h, Matrix.mul_assoc]

/-- Acemoglu, (B.18) for difference equations, MS p. 1176, corrected: if every `A(t)` is
invertible and `X(0)` is invertible (so `X` is a fundamental matrix), then
`Φ(t, s) = X(t) X(s)⁻¹` for `s ≤ t`. -/
theorem theorem_B_15_fundamental_inverse {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, IsUnit (A t).det) (X : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ t, X (t + 1) = A t * X t) (hX0 : IsUnit (X 0).det) {s t : ℕ} (hst : s ≤ t) :
    diffEqB_stateTransition A t s = X t * (X s)⁻¹ := by
  have hXs : ∀ k, IsUnit (X k).det := by
    intro k
    induction k with
    | zero => exact hX0
    | succ k ih => rw [hX k, Matrix.det_mul]; exact (hA k).mul ih
  rw [diffEqB_stateTransition_fundamental A X hX hst, Matrix.mul_nonsing_inv_cancel_right _ _
    (hXs s)]

/-- Acemoglu, (B.18) and Theorem B.15 in the form `Φ(t, s) = X(t) X(s)⁻¹`, MS p. 1176, as
printed (no invertibility) are false: for `n = 1`, `A ≡ 0`, `B ≡ 1`, `X(0) = I`, the
fundamental matrix `X(1) = 0` is singular, `X(1)X(1)⁻¹ ≠ I`, and the solution formula with
`X(t)X(s + 1)⁻¹` gives `x(1) = 0` whereas `x(1) = 1`. (Lean's `⁻¹` is total, `0⁻¹ = 0`; in
the book's reading `X(1)⁻¹` does not exist.) -/
theorem theorem_B_15_printed_false :
    ¬ ∀ (n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Fin n → ℝ)
      (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : ℕ → Fin n → ℝ),
      (∀ t, X (t + 1) = A t * X t) → X 0 = 1 → (∀ t, x (t + 1) = A t *ᵥ x t + B t) →
      ∀ t, x t = (X t * (X 0)⁻¹) *ᵥ x 0 + ∑ s ∈ range t, (X t * (X (s + 1))⁻¹) *ᵥ B s := by
  intro h
  have := h 1 (fun _ => 0) (fun _ _ => 1) (fun t => if t = 0 then 1 else 0)
    (fun t => if t = 0 then 0 else fun _ => 1) (fun t => by simp) (by simp)
    (fun t => by simp) 1
  have h1 := congrFun this 0
  simp at h1

/-- The fundamental matrix in `theorem_B_15_printed_false` is singular at `t = 1`. -/
theorem theorem_B_15_printed_false_singular :
    ¬ IsUnit ((fun t : ℕ => if t = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) 1) := by
  simp

/-- Acemoglu, Theorem B.16, MS p. 1177: for any map `G : ℝⁿ → ℝⁿ` the equation
`x(t + 1) = G(x(t))`, `x(0) = x₀`, has a unique solution on `ℕ` (`x(t) = Gᵗ(x₀)`). -/
theorem theorem_B_16 {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    ∃! x : ℕ → Fin n → ℝ, x 0 = x₀ ∧ ∀ t, x (t + 1) = G (x t) := by
  refine ⟨fun t => G^[t] x₀, ⟨rfl, fun t => Function.iterate_succ_apply' G t x₀⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  funext t
  induction t with
  | zero => exact hy0
  | succ k ih => rw [hy k, ih, Function.iterate_succ_apply']

/-- The solution of the `n`th-order equation of Exercise B.10, defined by recursion: the first
`n` values are the initial values, and `x(m) = H(x(m − 1), …, x(m − n), m − n)` for `m ≥ n`. -/
def exerciseB10Solution (n : ℕ) (H : (Fin n → ℝ) → ℕ → ℝ) (init : Fin n → ℝ) : ℕ → ℝ
  | m => if h : m < n then init ⟨m, h⟩ else
      H (fun i => have := i.isLt; exerciseB10Solution n H init (m - 1 - i)) (m - n)
termination_by m => m
decreasing_by omega

/-- Acemoglu, Exercise B.10, MS p. 1178, with `H` taking `t` as an argument (as printed, `H` has
domain `ℝⁿ` but is applied to `n + 1` arguments): the `n`th-order difference equation
`x(t + n) = H(x(t + n − 1), …, x(t), t)` with given `x(0), …, x(n − 1)` has a unique solution. -/
theorem exercise_B_10 (n : ℕ) (H : (Fin n → ℝ) → ℕ → ℝ) (init : Fin n → ℝ) :
    ∃! x : ℕ → ℝ, (∀ i : Fin n, x i = init i) ∧
      ∀ t, x (t + n) = H (fun i : Fin n => x (t + n - 1 - i)) t := by
  have hinit : ∀ i : Fin n, exerciseB10Solution n H init i = init i := fun i => by
    rw [exerciseB10Solution]
    simp only [i.isLt, ↓reduceDIte]
  have hrec : ∀ t, exerciseB10Solution n H init (t + n) =
      H (fun i : Fin n => exerciseB10Solution n H init (t + n - 1 - i)) t := fun t => by
    rw [exerciseB10Solution]
    simp only [show ¬ (t + n < n) by omega, ↓reduceDIte, Nat.add_sub_cancel]
  refine ⟨exerciseB10Solution n H init, ⟨hinit, hrec⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < n
    · rw [show m = ((⟨m, hm⟩ : Fin n) : ℕ) from rfl, hy0, hinit]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + n := ⟨m - n, by omega⟩
      rw [hy t, hrec t]
      congr 1
      funext i
      exact ih _ (by have := i.isLt; omega)

/-- Exercise B.10 in the printed (autonomous) form, `H : ℝⁿ → ℝ` not depending on `t`: a
special case of `exercise_B_10`. -/
theorem exercise_B_10_autonomous (n : ℕ) (H : (Fin n → ℝ) → ℝ) (init : Fin n → ℝ) :
    ∃! x : ℕ → ℝ, (∀ i : Fin n, x i = init i) ∧
      ∀ t, x (t + n) = H (fun i : Fin n => x (t + n - 1 - i)) :=
  exercise_B_10 n (fun v _ => H v) init

end DifferenceEquationsB

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Compactness tools for ODEs (Arzelà–Ascoli and passing to the limit)

Shared machinery for Peano's theorem (Acemoglu, Theorem B.12) and Kamke's continuous dependence
theorem (Theorem B.13 with uniqueness), Appendix B, MS p. 1174. Everything is stated for a state
space `E` that is a real normed space, on a compact time interval `[c, d]`.

* `odeCompact_exists_tendstoUniformlyOn`: Arzelà–Ascoli for sequences: uniformly Lipschitz curves
  with values in a compact set have a uniformly convergent subsequence (from Mathlib's
  `BoundedContinuousFunction.arzela_ascoli`); the limit keeps the bound and the values.
* `odeCompact_tendsto_integral`: if `uₙ → v` uniformly on `[c, d]` inside a compact `K` where `g`
  is continuous, and `sₙ → s`, then `∫_{t₀}^{sₙ} g(uₙ(r), r) dr → ∫_{t₀}^{s} g(v(r), r) dr`.
* `odeCompact_isIVPSolutionOn`: a continuous solution of the integral equation
  `v(t) = x₀ + ∫_{t₀}^t g(v(r), r) dr` solves the initial value problem (FTC).
* `odeCompact_norm_sub_integral_le`: an approximate solution (derivative within `η` of
  `g(u(t), t)`) satisfies the integral equation up to `η |t − t₀|` (mean value inequality).
* `odeCompact_norm_sub_le_of_deriv`: a derivative bound gives a Lipschitz bound, and
  `odeCompact_continuousOn_of_le`: a Lipschitz bound gives continuity.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

section ODECompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mean value inequality in the form used below: a derivative bounded by `C` on a convex set
of times gives `‖u(t) − u(r)‖ ≤ C |t − r|`. -/
theorem odeCompact_norm_sub_le_of_deriv {u v : ℝ → E} {s : Set ℝ} {C : ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivWithinAt u (v t) s t) (hC : ∀ t ∈ s, ‖v t‖ ≤ C) :
    ∀ t ∈ s, ∀ r ∈ s, ‖u t - u r‖ ≤ C * |t - r| := fun t ht r hr => by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hC hs hr ht

omit [NormedSpace ℝ E] in
/-- A bound `‖u(t) − u(r)‖ ≤ L |t − r|` on a set of times (with `L ≥ 0`) gives continuity. -/
theorem odeCompact_continuousOn_of_le {u : ℝ → E} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ s, ∀ r ∈ s, ‖u t - u r‖ ≤ L * |t - r|) : ContinuousOn u s :=
  (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun t ht r hr => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact h t ht r hr).continuousOn

omit [NormedSpace ℝ E] in
/-- Arzelà–Ascoli for sequences of curves on `[c, d]`: if every `uₙ` satisfies
`‖uₙ(t) − uₙ(s)‖ ≤ L |t − s|` and takes values in a compact set `K`, a subsequence converges
uniformly on `[c, d]` to a curve with the same bound and values in `K`. -/
theorem odeCompact_exists_tendstoUniformlyOn {u : ℕ → ℝ → E} {c d L : ℝ} {K : Set E}
    (hK : IsCompact K) (hL : 0 ≤ L)
    (hlip : ∀ n, ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ‖u n t - u n s‖ ≤ L * |t - s|)
    (hmem : ∀ n, ∀ t ∈ Icc c d, u n t ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ → E, (∀ t ∈ Icc c d, v t ∈ K) ∧
      (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ‖v t - v s‖ ≤ L * |t - s|) ∧
      TendstoUniformlyOn (fun n => u (φ n)) v atTop (Icc c d) := by
  have hdist : ∀ n, ∀ t s : Icc c d, dist (u n t) (u n s) ≤ L * dist t s := by
    intro n t s
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    exact hlip n t t.2 s s.2
  have hcont : ∀ n, Continuous (fun t : Icc c d => u n t) := fun n =>
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun t s =>
      (hdist n t s).trans_eq (by rw [Real.coe_toNNReal _ hL])).continuous
  set F : ℕ → (Icc c d →ᵇ E) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => u n (t : ℝ), hcont n⟩ with hFdef
  have hFapp : ∀ n t, F n t = u n t := fun _ _ => rfl
  have hin : ∀ (f : Icc c d →ᵇ E) (t : Icc c d), f ∈ range F → f t ∈ K := by
    rintro f t ⟨n, rfl⟩
    exact hmem n t t.2
  have hequi : Equicontinuous ((↑) : range F → Icc c d → E) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => L * r) ?_ _ ?_
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L
    · rintro t s ⟨f, n, rfl⟩
      exact hdist n t s
  have hcpt := BoundedContinuousFunction.arzela_ascoli K hK (range F) hin hequi
  obtain ⟨f, -, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (x := F) fun n => subset_closure (mem_range_self n)
  set v : ℝ → E := fun t => if h : t ∈ Icc c d then f ⟨t, h⟩ else 0 with hvdef
  have hunif : TendstoUniformlyOn (fun n => u (φ n)) v atTop (Icc c d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn t ht
    have h1 : v t = f ⟨t, ht⟩ := by simp only [hvdef, ht, ↓reduceDIte]
    rw [h1, ← hFapp (φ n) ⟨t, ht⟩, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hn
  refine ⟨φ, hφ, v, fun t ht => ?_, fun t ht s hs => ?_, hunif⟩
  · exact hK.isClosed.mem_of_tendsto (hunif.tendsto_at ht)
      (Eventually.of_forall fun n => hmem (φ n) t ht)
  · exact le_of_tendsto ((hunif.tendsto_at ht).sub (hunif.tendsto_at hs)).norm
      (Eventually.of_forall fun n => hlip (φ n) t ht s hs)

/-- Passing to the limit in the integral: if `uₙ → v` uniformly on `[c, d]`, with values in a
compact `K` on which `g` is continuous (jointly in `(x, t)`), and `sₙ → s'` in `[c, d]`, then
`∫_{t₀}^{sₙ} g(uₙ(r), r) dr → ∫_{t₀}^{s'} g(v(r), r) dr`. -/
theorem odeCompact_tendsto_integral [CompleteSpace E] {g : E → ℝ → E} {K : Set E}
    {c d t₀ : ℝ} (hK : IsCompact K)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc c d)) (ht₀ : t₀ ∈ Icc c d)
    {u : ℕ → ℝ → E} {v : ℝ → E} (hu : ∀ n, ContinuousOn (u n) (Icc c d))
    (hv : ContinuousOn v (Icc c d))
    (humem : ∀ n, ∀ t ∈ Icc c d, u n t ∈ K) (hvmem : ∀ t ∈ Icc c d, v t ∈ K)
    (hconv : TendstoUniformlyOn u v atTop (Icc c d)) {s : ℕ → ℝ} {s' : ℝ}
    (hs : ∀ n, s n ∈ Icc c d) (hs' : Tendsto s atTop (𝓝 s')) :
    Tendsto (fun n => ∫ r in t₀..s n, g (u n r) r) atTop (𝓝 (∫ r in t₀..s', g (v r) r)) := by
  have hs'mem : s' ∈ Icc c d :=
    isClosed_Icc.mem_of_tendsto hs' (Eventually.of_forall hs)
  have hcpt : IsCompact (K ×ˢ Icc c d) := hK.prod isCompact_Icc
  obtain ⟨M0, hM0⟩ := hcpt.exists_bound_of_continuousOn hg
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hcu : ∀ n, ContinuousOn (fun r => g (u n r) r) (Icc c d) := fun n =>
    hg.comp ((hu n).prodMk continuousOn_id) fun r hr => ⟨humem n r hr, hr⟩
  have hcv : ContinuousOn (fun r => g (v r) r) (Icc c d) :=
    hg.comp (hv.prodMk continuousOn_id) fun r hr => ⟨hvmem r hr, hr⟩
  have hint : ∀ {f : ℝ → E} {p q : ℝ}, ContinuousOn f (Icc c d) → p ∈ Icc c d → q ∈ Icc c d →
      IntervalIntegrable f MeasureTheory.volume p q := fun hf hp hq =>
    (hf.mono (uIcc_subset_Icc hp hq)).intervalIntegrable
  have huc := hcpt.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (d - c + 1)) with hηdef
  have hcd : c ≤ d := ht₀.1.trans ht₀.2
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  have hev1 := Metric.tendstoUniformlyOn_iff.1 hconv δ hδ
  have hev2 := Metric.tendsto_nhds.1 hs' (ε / (2 * (M + 1))) (by positivity)
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hsplit : (∫ r in t₀..s n, g (u n r) r) - ∫ r in t₀..s', g (v r) r =
      (∫ r in t₀..s n, (g (u n r) r - g (v r) r)) + ∫ r in s'..s n, g (v r) r := by
    rw [intervalIntegral.integral_sub (hint (hcu n) ht₀ (hs n)) (hint hcv ht₀ (hs n)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint hcv ht₀ hs'mem)
        (hint hcv hs'mem (hs n))]
    abel
  have hb1 : ‖∫ r in t₀..s n, (g (u n r) r - g (v r) r)‖ ≤ η * |s n - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr' : r ∈ Icc c d := uIcc_subset_Icc ht₀ (hs n) (uIoc_subset_uIcc hr)
    have hd : dist ((u n r, r) : E × ℝ) (v r, r) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact hn1 r hr'
    have := hδuc _ ⟨humem n r hr', hr'⟩ _ ⟨hvmem r hr', hr'⟩ hd
    rw [dist_eq_norm] at this
    exact this.le
  have hb2 : ‖∫ r in s'..s n, g (v r) r‖ ≤ M * |s n - s'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr' : r ∈ Icc c d := uIcc_subset_Icc hs'mem (hs n) (uIoc_subset_uIcc hr)
    exact (hM0 (v r, r) ⟨hvmem r hr', hr'⟩).trans (le_max_left _ _)
  have hst : |s n - t₀| ≤ d - c := abs_sub_le_iff.2
    ⟨by linarith [(hs n).2, ht₀.1], by linarith [(hs n).1, ht₀.2]⟩
  have hss : |s n - s'| < ε / (2 * (M + 1)) := by rwa [← Real.dist_eq]
  rw [dist_eq_norm, hsplit]
  have h3 : η * |s n - t₀| ≤ η * (d - c + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  have h4 : η * (d - c + 1) = ε / 2 := by
    have : d - c + 1 ≠ 0 := by linarith
    rw [hηdef]
    field_simp
  have h5 : M * |s n - s'| ≤ (M + 1) * |s n - s'| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h6 : (M + 1) * |s n - s'| < (M + 1) * (ε / (2 * (M + 1))) :=
    mul_lt_mul_of_pos_left hss (by linarith)
  have h7 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
    field_simp
  calc ‖(∫ r in t₀..s n, (g (u n r) r - g (v r) r)) + ∫ r in s'..s n, g (v r) r‖
      ≤ ‖∫ r in t₀..s n, (g (u n r) r - g (v r) r)‖ + ‖∫ r in s'..s n, g (v r) r‖ :=
        norm_add_le _ _
    _ < ε := by linarith

/-- The integral equation gives the initial value problem: a curve `v`, continuous on `[c, d]`
with values in `K ⊆ X`, with `v(t) = x₀ + ∫_{t₀}^t g(v(r), r) dr` on `[c, d]` and `g`
continuous on `K × [c, d]`, solves `ẋ = g(x, t)`, `x(t₀) = x₀` on `[c, d]` within `X`. -/
theorem odeCompact_isIVPSolutionOn [CompleteSpace E] {g : E → ℝ → E} {X K : Set E}
    {c d t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc c d)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc c d))
    {v : ℝ → E} (hv : ContinuousOn v (Icc c d)) (hmem : ∀ t ∈ Icc c d, v t ∈ K) (hKX : K ⊆ X)
    (heq : ∀ t ∈ Icc c d, v t = x₀ + ∫ r in t₀..t, g (v r) r) :
    IsIVPSolutionOn g X x₀ t₀ (Icc c d) v := by
  refine ⟨by simpa using heq t₀ ht₀, fun t ht => ⟨?_, hKX (hmem t ht)⟩⟩
  have hf : ContinuousOn (Function.uncurry fun (t : ℝ) (x : E) => g x t) (Icc c d ×ˢ K) :=
    hg.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact (ODE.hasDerivWithinAt_picard_Icc ht₀ hf hv hmem x₀ ht).congr_of_mem
    (fun r hr => heq r hr) ht

/-- An approximate solution satisfies the integral equation approximately: if `u` has
derivative `v(t)` within `[c, d]` with `‖v(t) − g(u(t), t)‖ ≤ η`, and `g` is continuous on
`K × [c, d]` with `u` in `K`, then `‖u(t) − u(t₀) − ∫_{t₀}^t g(u(r), r) dr‖ ≤ η |t − t₀|`. -/
theorem odeCompact_norm_sub_integral_le [CompleteSpace E] {g : E → ℝ → E} {K : Set E}
    {c d t₀ η : ℝ} (ht₀ : t₀ ∈ Icc c d)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc c d)) {u v : ℝ → E}
    (hmem : ∀ t ∈ Icc c d, u t ∈ K)
    (hd : ∀ t ∈ Icc c d, HasDerivWithinAt u (v t) (Icc c d) t)
    (hη : ∀ t ∈ Icc c d, ‖v t - g (u t) t‖ ≤ η) :
    ∀ t ∈ Icc c d, ‖u t - u t₀ - ∫ r in t₀..t, g (u r) r‖ ≤ η * |t - t₀| := by
  intro t ht
  have hf : ContinuousOn (Function.uncurry fun (t : ℝ) (x : E) => g x t) (Icc c d ×ˢ K) :=
    hg.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  have hu : ContinuousOn u (Icc c d) := fun r hr => (hd r hr).continuousWithinAt
  have hφ : ∀ r ∈ Icc c d, HasDerivWithinAt
      (fun r => u r - ODE.picard (fun t x => g x t) t₀ 0 u r) (v r - g (u r) r) (Icc c d) r :=
    fun r hr => (hd r hr).sub (ODE.hasDerivWithinAt_picard_Icc ht₀ hf hu hmem 0 hr)
  have := odeCompact_norm_sub_le_of_deriv (convex_Icc c d) hφ hη t ht t₀ ht₀
  have e : (u t - ODE.picard (fun t x => g x t) t₀ 0 u t) -
      (u t₀ - ODE.picard (fun t x => g x t) t₀ 0 u t₀) = u t - u t₀ - ∫ r in t₀..t, g (u r) r := by
    simp only [ODE.picard_apply, intervalIntegral.integral_same, zero_add, sub_zero]
    abel
  rwa [e] at this

end ODECompactness

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Peano's existence theorem (Acemoglu, Theorem B.12)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.6, MS p. 1174. Peano's
theorem: if `g` is continuous on `X × [a, b]` with `X` open, a solution of `ẋ = g(x, t)` passes
through every `(x₀, t₀) ∈ X × [a, b]` (on `[a, b] ∩ [t₀ − δ, t₀ + δ]` for some `δ > 0`).

Proof (any finite-dimensional real normed state space `E`): extend `g` from a closed ball
`B̄(x₀, ρ) × [a, b]` to a continuous field on `E × ℝ` (radial retraction `peanoRetract` and clamping
of time), approximate it uniformly on the compact rectangle by smooth fields (Mathlib's
`Continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le`, `peano_smooth_approx`), which are
Lipschitz there; Picard–Lindelöf gives solutions on a common window of length `ρ / L`
(`peano_picard_window`); they are uniformly Lipschitz with values in the ball, so Arzelà–Ascoli
gives a uniformly convergent subsequence, whose limit solves the integral equation
(`ODECompactness`).

* General theorem: `peano_exists_closedBall` (solution staying in the ball), `peano_existence`
  (`X` a neighbourhood of `x₀`), `peano_existence_of_isOpen` (`X` open, every point).
* Theorem B.12 (scalar, book form): `theorem_B_12 : theorem_B_12_conclusion g X a b` for open `X`
  and continuous `g` (the conclusion is the Prop of `ExistenceUniqueness`).
* Theorem B.12 for systems ("can also be extended to systems"): `theorem_B_12_system_conclusion`
  (`ℝⁿ = Fin n → ℝ`), proved by `theorem_B_12_system`.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section PeanoExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of `E` onto the closed ball `B̄(x₀, ρ)`:
`x ↦ x₀ + (ρ / max ρ ‖x − x₀‖) • (x − x₀)`. -/
noncomputable def peanoRetract (x₀ : E) (ρ : ℝ) (x : E) : E :=
  x₀ + (ρ / max ρ ‖x - x₀‖) • (x - x₀)

/-- The radial retraction is continuous (for `ρ > 0`). -/
theorem peanoRetract_continuous (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (peanoRetract x₀ ρ) := by
  unfold peanoRetract
  refine continuous_const.add (Continuous.smul ?_ (continuous_id.sub continuous_const))
  exact continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
    fun x => (hρ.trans_le (le_max_left _ _)).ne'

/-- The radial retraction takes values in the closed ball. -/
theorem peanoRetract_mem (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    peanoRetract x₀ ρ x ∈ closedBall x₀ ρ := by
  have hm : 0 < max ρ ‖x - x₀‖ := hρ.trans_le (le_max_left _ _)
  rw [mem_closedBall, dist_eq_norm, peanoRetract, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

/-- The radial retraction fixes the closed ball. -/
theorem peanoRetract_of_mem (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {x : E} (hx : x ∈ closedBall x₀ ρ) :
    peanoRetract x₀ ρ x = x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [peanoRetract, max_eq_left hx, div_self hρ.ne', one_smul, add_sub_cancel]

/-- Smooth approximation on a compact set: a continuous map `G` from a finite-dimensional space
is within `ε` of a `C¹` map on any compact set `C` (from Mathlib's convolution approximation). -/
theorem peano_smooth_approx [CompleteSpace E] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : V → E} (hG : Continuous G) {C : Set V}
    (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : V → E, ContDiff ℝ 1 H ∧ ∀ p ∈ C, ‖H p - G p‖ ≤ ε := by
  have huc : UniformContinuousOn G (cthickening 1 C) :=
    hC.cthickening.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨H, hH, hHG⟩ := hG.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  refine ⟨H, hH.of_le (by exact_mod_cast le_top), fun p hp => ?_⟩
  rw [← dist_eq_norm]
  refine hHG p ε fun q hq => ?_
  rw [mem_ball, lt_min_iff] at hq
  exact (hGδ q (mem_cthickening_of_dist_le q p 1 C hp hq.1.le) p
    (self_subset_cthickening C hp) hq.2).le

/-- Picard–Lindelöf with an explicit window: if `h` is continuous on `B̄(x₀, ρ) × [a, b]`,
`K`-Lipschitz in `x` there and bounded by `L > 0`, a solution through `(x₀, t₀)` exists on
`[max a (t₀ − ρ/L), min b (t₀ + ρ/L)]` and stays in the ball. -/
theorem peano_picard_window [CompleteSpace E] (h : E → ℝ → E) {a b t₀ ρ L : ℝ} {x₀ : E}
    {K : ℝ≥0} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ) (hL : 0 < L)
    (hcont : ContinuousOn (fun p : E × ℝ => h p.1 p.2) (closedBall x₀ ρ ×ˢ Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => h x t) (closedBall x₀ ρ))
    (hbd : ∀ x ∈ closedBall x₀ ρ, ∀ t ∈ Icc a b, ‖h x t‖ ≤ L) :
    ∃ x : ℝ → E, IsIVPSolutionOn h (closedBall x₀ ρ) x₀ t₀
      (Icc (max a (t₀ - ρ / L)) (min b (t₀ + ρ / L))) x := by
  set δ : ℝ := ρ / L with hδdef
  have hδ : 0 < δ := div_pos hρ hL
  have hLδ : L * δ = ρ := by
    rw [hδdef]
    field_simp
  set lo := max a (t₀ - δ)
  set hi := min b (t₀ + δ)
  have ht₀' : t₀ ∈ Icc lo hi := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hball : closedBall x₀ (ρ.toNNReal : ℝ) = closedBall x₀ ρ := by
    rw [Real.coe_toNNReal _ hρ.le]
  have hf : IsPicardLindelof (fun t x => h x t) (⟨t₀, ht₀'⟩ : Icc lo hi) x₀
      ρ.toNNReal 0 L.toNNReal K := by
    refine ⟨fun t ht => by rw [hball]; exact hlip t (hsub ht), fun x hx => ?_,
      fun t ht x hx => ?_, ?_⟩
    · rw [hball] at hx
      have hmaps : MapsTo (fun t => (x, t)) (Icc lo hi) (closedBall x₀ ρ ×ˢ Icc a b) :=
        fun t ht => ⟨hx, hsub ht⟩
      exact hcont.comp (continuousOn_const.prodMk continuousOn_id) hmaps
    · rw [Real.coe_toNNReal _ hL.le]
      rw [hball] at hx
      exact hbd x hx t (hsub ht)
    · change (L.toNNReal : ℝ) * max (hi - t₀) (t₀ - lo) ≤ (ρ.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hL.le, Real.coe_toNNReal _ hρ.le, NNReal.coe_zero, sub_zero]
      have : max (hi - t₀) (t₀ - lo) ≤ δ :=
        max_le (by linarith [min_le_right b (t₀ + δ)]) (by linarith [le_max_right a (t₀ - δ)])
      rw [← hLδ]
      exact mul_le_mul_of_nonneg_left this hL.le
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf
    (mem_closedBall_self le_rfl : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ))
  refine ⟨α.compProj, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · change α.compProj ((⟨t₀, ht₀'⟩ : Icc lo hi) : ℝ) = x₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc ht₀' hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · have := α.compProj_mem_closedBall hf.mul_max_le (t := t)
    rwa [hball] at this

/-- Peano's theorem, local form (finite-dimensional `E`): if `g` is continuous on
`B̄(x₀, ρ) × [a, b]` (`ρ > 0`, `t₀ ∈ [a, b]`), there are `δ > 0` and a solution of
`ẋ = g(x, t)`, `x(t₀) = x₀` on `[max a (t₀ − δ), min b (t₀ + δ)]` staying in the ball. -/
theorem peano_exists_closedBall [FiniteDimensional ℝ E] {g : E → ℝ → E} {a b t₀ ρ : ℝ}
    {x₀ : E} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (closedBall x₀ ρ ×ˢ Icc a b)) :
    ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g (closedBall x₀ ρ) x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set C := closedBall x₀ ρ ×ˢ Icc a b with hCdef
  have hC : IsCompact C := (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  have hCconv : Convex ℝ C := (convex_closedBall x₀ ρ).prod (convex_Icc a b)
  obtain ⟨M0, hM0⟩ := hC.exists_bound_of_continuousOn hg
  set L : ℝ := max M0 0 + 1 with hLdef
  have hL : 0 < L := by
    have := le_max_right M0 0
    linarith
  -- a continuous extension of `g` to `E × ℝ`
  set G : E × ℝ → E := fun p => g (peanoRetract x₀ ρ p.1) (max a (min b p.2)) with hGdef
  have hGc : Continuous G := hg.comp_continuous
    (((peanoRetract_continuous x₀ hρ).comp continuous_fst).prodMk
      (continuous_const.max (continuous_const.min continuous_snd)))
    fun p => ⟨peanoRetract_mem x₀ hρ p.1, le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGeq : ∀ p ∈ C, G p = g p.1 p.2 := fun p hp => by
    simp only [hGdef, peanoRetract_of_mem x₀ hρ hp.1, min_eq_right hp.2.2, max_eq_right hp.2.1]
  -- smooth approximations
  have happrox : ∀ n : ℕ, ∃ H : E × ℝ → E, ContDiff ℝ 1 H ∧
      ∀ p ∈ C, ‖H p - G p‖ ≤ 1 / ((n : ℝ) + 1) := fun n =>
    peano_smooth_approx hGc hC (by positivity)
  choose H hHc hHG using happrox
  have hHbd : ∀ n, ∀ x ∈ closedBall x₀ ρ, ∀ t ∈ Icc a b, ‖H n (x, t)‖ ≤ L := by
    intro n x hx t ht
    have h1 := hHG n (x, t) ⟨hx, ht⟩
    have h2 := hM0 (x, t) ⟨hx, ht⟩
    rw [hGeq (x, t) ⟨hx, ht⟩] at h1
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h4 := norm_sub_norm_le (H n (x, t)) (g x t)
    have h5 := le_max_left M0 0
    simp only at h2
    linarith
  have hHlip : ∀ n, ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith K (fun x => H n (x, t)) (closedBall x₀ ρ) := by
    intro n
    obtain ⟨K, hK⟩ := (hHc n).contDiffOn.exists_lipschitzOnWith one_ne_zero hCconv hC
    exact ⟨K * 1, fun t ht =>
      hK.comp (LipschitzWith.prodMk_right t).lipschitzOnWith fun x hx => ⟨hx, ht⟩⟩
  choose K hK using hHlip
  have hsol : ∀ n, ∃ x : ℝ → E, IsIVPSolutionOn (fun x t => H n (x, t)) (closedBall x₀ ρ) x₀ t₀
      (Icc (max a (t₀ - ρ / L)) (min b (t₀ + ρ / L))) x := fun n =>
    peano_picard_window _ ht₀ hρ hL (hHc n).continuous.continuousOn (hK n) (hHbd n)
  choose x hx using hsol
  set lo := max a (t₀ - ρ / L)
  set hi := min b (t₀ + ρ / L)
  have hδ : 0 < ρ / L := div_pos hρ hL
  have ht₀' : t₀ ∈ Icc lo hi := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hmemx : ∀ n, ∀ t ∈ Icc lo hi, x n t ∈ closedBall x₀ ρ := fun n t ht => ((hx n).2 t ht).2
  have hlipx : ∀ n, ∀ t ∈ Icc lo hi, ∀ s ∈ Icc lo hi, ‖x n t - x n s‖ ≤ L * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_Icc lo hi) (fun t ht => ((hx n).2 t ht).1)
      (fun t ht => hHbd n _ (hmemx n t ht) t (hsub ht))
  have hxcont : ∀ n, ContinuousOn (x n) (Icc lo hi) := fun n t ht =>
    ((hx n).2 t ht).1.continuousWithinAt
  obtain ⟨φ, hφ, y, hymem, hylip, hconv⟩ :=
    odeCompact_exists_tendstoUniformlyOn (isCompact_closedBall x₀ ρ) hL.le hlipx hmemx
  have hycont : ContinuousOn y (Icc lo hi) := odeCompact_continuousOn_of_le hL.le hylip
  have hgI : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (closedBall x₀ ρ ×ˢ Icc lo hi) :=
    hg.mono (prod_mono subset_rfl hsub)
  have happ : ∀ n, ∀ t ∈ Icc lo hi,
      ‖x n t - x₀ - ∫ r in t₀..t, g (x n r) r‖ ≤ 1 / ((n : ℝ) + 1) * |t - t₀| := by
    intro n t ht
    have hη : ∀ t ∈ Icc lo hi, ‖H n (x n t, t) - g (x n t) t‖ ≤ 1 / ((n : ℝ) + 1) :=
      fun t ht => by
        have := hHG n (x n t, t) ⟨hmemx n t ht, hsub ht⟩
        rwa [hGeq _ ⟨hmemx n t ht, hsub ht⟩] at this
    have := odeCompact_norm_sub_integral_le ht₀' hgI (hmemx n) (fun t ht => ((hx n).2 t ht).1)
      hη t ht
    rwa [(hx n).1] at this
  have hyeq : ∀ t ∈ Icc lo hi, y t = x₀ + ∫ r in t₀..t, g (y r) r := by
    intro t ht
    have hI := odeCompact_tendsto_integral (isCompact_closedBall x₀ ρ) hgI ht₀'
      (u := fun n => x (φ n)) (fun n => hxcont (φ n)) hycont (fun n => hmemx (φ n)) hymem hconv
      (s := fun _ => t) (fun _ => ht) tendsto_const_nhds
    have hA := ((hconv.tendsto_at ht).sub (tendsto_const_nhds (x := x₀))).sub hI
    have hb : Tendsto (fun n => 1 / ((φ n : ℝ) + 1) * |t - t₀|) atTop (𝓝 0) := by
      simpa using
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul_const |t - t₀|)
    have hle := le_of_tendsto_of_tendsto' hA.norm hb fun n => happ (φ n) t ht
    have h0 : y t - x₀ - ∫ r in t₀..t, g (y r) r = 0 := norm_le_zero_iff.1 hle
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  exact ⟨ρ / L, hδ, y, odeCompact_isIVPSolutionOn ht₀' hgI hycont hymem subset_rfl hyeq⟩

/-- Peano's theorem (finite-dimensional `E`): if `X` is a neighbourhood of `x₀` and `g` is
continuous on `X × [a, b]`, a solution of `ẋ = g(x, t)` through `(x₀, t₀)`, `t₀ ∈ [a, b]`,
exists on `[max a (t₀ − δ), min b (t₀ + δ)]` for some `δ > 0` and stays in `X`. -/
theorem peano_existence [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E} {a b t₀ : ℝ}
    {x₀ : E} (hX : X ∈ 𝓝 x₀) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b)) :
    ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x := by
  obtain ⟨ρ, hρ, hρX⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hX
  obtain ⟨δ, hδ, x, hx⟩ := peano_exists_closedBall ht₀ hρ (hg.mono (prod_mono hρX subset_rfl))
  exact ⟨δ, hδ, x, existUniq_isIVPSolutionOn_mono hx hρX⟩

/-- Peano's theorem for an open state set `X` (finite-dimensional `E`): through every
`(x₀, t₀) ∈ X × [a, b]` passes a local solution staying in `X`. -/
theorem peano_existence_of_isOpen [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b : ℝ} (hX : IsOpen X) (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b)) :
    ∀ x₀ ∈ X, ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x :=
  fun _ hx₀ _ ht₀ => peano_existence (hX.mem_nhds hx₀) ht₀ hg

end PeanoExistence

section PeanoBook

/-- Acemoglu, Theorem B.12 (Peano's Theorem), MS p. 1174, scalar case, corrected to an open
state set `X` (as printed, for arbitrary `X`, it is false: `theorem_B_12_printed_false`): if
`g` is continuous on `X × [a, b]`, a solution of `ẋ = g(x, t)` passes through every
`(x₀, t₀) ∈ X × [a, b]`. -/
theorem theorem_B_12 (g : ℝ → ℝ → ℝ) {X : Set ℝ} (a b : ℝ) (hX : IsOpen X)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b)) :
    theorem_B_12_conclusion g X a b :=
  peano_existence_of_isOpen hX hg

/-- The conclusion of Acemoglu, Theorem B.12, MS p. 1174, for systems ("can also be extended to
systems"): through every `(x₀, t₀) ∈ X × [a, b]`, `X ⊆ ℝⁿ`, passes a solution of
`ẋ = G(x, t)` on `[a, b] ∩ [t₀ − δ, t₀ + δ]` for some `δ > 0`, staying in `X`. -/
def theorem_B_12_system_conclusion {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (a b : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∃ x : ℝ → Fin n → ℝ,
    IsIVPSolutionOn G X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x

/-- Acemoglu, Theorem B.12 (Peano), MS p. 1174, for systems in `ℝⁿ`, for an open state set
`X`: continuity of `G` on `X × [a, b]` gives a solution through every point. -/
theorem theorem_B_12_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    {X : Set (Fin n → ℝ)} (a b : ℝ) (hX : IsOpen X)
    (hG : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ Icc a b)) :
    theorem_B_12_system_conclusion G X a b :=
  peano_existence_of_isOpen hX hG

/-- Acemoglu, Theorem B.12, MS p. 1174: the scalar conclusion is the `n = 1` system conclusion
after identifying `ℝ` with `Fin 1 → ℝ`; directly, the systems conclusion with `X = ℝⁿ` holds
for every continuous field (no Lipschitz condition), e.g. `G(x, t) = 2√|x₀|` componentwise. -/
theorem theorem_B_12_system_univ {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (a b : ℝ)
    (hG : Continuous fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) :
    theorem_B_12_system_conclusion G univ a b :=
  theorem_B_12_system G a b isOpen_univ hG.continuousOn

end PeanoBook

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Kamke's continuous dependence theorem (Acemoglu, Theorem B.13 with uniqueness)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.7, MS pp. 1174–1175. As
printed (continuity of `g` only) Theorem B.13 is false (`theorem_B_13_printed_false`); the
first pass proved it under a Lipschitz condition (`theorem_B_13`). Here it is proved under the
weaker hypothesis that the unperturbed problem has a unique solution (Kamke's theorem), which
is what Walter's §12 (the book's reference) uses.

Hypothesis (`KamkeUniqueness g x₀ t₀ a b x`): every solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on a
subinterval `[c, d] ∋ t₀` of `[a, b]` agrees there with the given solution `x`.

Proof by compactness: if the conclusion failed for some `ε`, take perturbed solutions `x̃ₙ` with
`‖g̃ₙ − g‖, ‖x̃₀ₙ − x₀‖ < δₙ → 0` and a first time `eₙ` (counted from `t₀`) where
`‖x̃ₙ − x‖ = ε` (`kamke_exists_exit`); clamp `x̃ₙ` to the segment between `t₀` and `eₙ`
(`kamkeClamp`), so all curves are uniformly Lipschitz in a compact tube; Arzelà–Ascoli and the
limit lemmas of `ODECompactness` give a solution `w` of the unperturbed problem on the segment
`[t₀, e]` with `‖w(e) − x(e)‖ ≥ ε`, contradicting uniqueness.

* General theorem (finite-dimensional `E`): `kamke_continuous_dependence`.
* Book form: `theorem_B_13_kamke` (scalar), `theorem_B_13_kamke_system` (`ℝⁿ`).
* Non-vacuity: Lipschitz fields satisfy the hypothesis (`kamkeUniqueness_of_lipschitz`); a field
  that is not Lipschitz on `ℝ × D` (Definition B.1 fails, `existUniq_sqrt_not_lipschitz`) but
  satisfies it: `ẋ = 2√|x|`, `x(0) = 1` on `[0, 1]` (`kamkeUniqueness_sqrt`,
  `theorem_B_13_kamke_sqrt`).
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section KamkeContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kamke's uniqueness hypothesis for the solution `x` of `ẋ = g(x, t)`, `x(t₀) = x₀` on
`[a, b]`: on every subinterval `[c, d] ⊆ [a, b]` containing `t₀`, every solution agrees with
`x`. -/
def KamkeUniqueness (g : E → ℝ → E) (x₀ : E) (t₀ a b : ℝ) (x : ℝ → E) : Prop :=
  ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
    IsIVPSolutionOn g univ x₀ t₀ (Icc c d) y → EqOn y x (Icc c d)

/-- The projection of `t` onto the segment between `p` and `q`. -/
def kamkeClamp (p q t : ℝ) : ℝ := max (min p q) (min t (max p q))

theorem kamkeClamp_mem (p q t : ℝ) : kamkeClamp p q t ∈ uIcc p q := by
  rw [← Icc_min_max]
  exact ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩

theorem kamkeClamp_of_mem {p q t : ℝ} (ht : t ∈ uIcc p q) : kamkeClamp p q t = t := by
  rw [← Icc_min_max] at ht
  rw [kamkeClamp, min_eq_left ht.2, max_eq_right ht.1]

theorem kamkeClamp_abs_sub_le (p q t s : ℝ) :
    |kamkeClamp p q t - kamkeClamp p q s| ≤ |t - s| := by
  unfold kamkeClamp
  rw [max_comm (min p q), max_comm (min p q)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

theorem kamkeClamp_continuous (p t : ℝ) : Continuous fun q => kamkeClamp p q t := by
  unfold kamkeClamp
  exact (continuous_const.min continuous_id).max
    (continuous_const.min (continuous_const.max continuous_id))

/-- The first exit time from `t₀` towards `t₁`: if `h` is continuous on `[a, b]`,
`h(t₀) < ε ≤ h(t₁)`, there is `e` between `t₀` and `t₁` with `ε ≤ h(e)` and `h ≤ ε` on the
segment between `t₀` and `e`. -/
theorem kamke_exists_exit {h : ℝ → ℝ} {a b t₀ t₁ ε : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht₁ : t₁ ∈ Icc a b) (hc : ContinuousOn h (Icc a b)) (h0 : h t₀ < ε) (h1 : ε ≤ h t₁) :
    ∃ e ∈ uIcc t₀ t₁, ε ≤ h e ∧ ∀ r ∈ uIcc t₀ e, h r ≤ ε := by
  have hcs : ContinuousOn h (uIcc t₀ t₁) := hc.mono (uIcc_subset_Icc ht₀ ht₁)
  have hcl : IsClosed (uIcc t₀ t₁ ∩ h ⁻¹' Ici ε) :=
    hcs.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_Ici
  have hS : IsCompact (uIcc t₀ t₁ ∩ h ⁻¹' Ici ε) :=
    isCompact_uIcc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨e, ⟨he, hεe⟩, hmin⟩ := hS.exists_isMinOn ⟨t₁, right_mem_uIcc, h1⟩
    (show ContinuousOn (fun r : ℝ => |r - t₀|) _ by fun_prop)
  refine ⟨e, he, hεe, ?_⟩
  have hne : e ≠ t₀ := fun h' => by
    rw [h', mem_preimage, mem_Ici] at hεe
    linarith
  have hsub : uIcc t₀ e ⊆ uIcc t₀ t₁ := uIcc_subset_uIcc left_mem_uIcc he
  have hlt : ∀ r ∈ uIcc t₀ e, |r - t₀| < |e - t₀| → h r ≤ ε := by
    intro r hr hrlt
    by_contra hcon
    have := hmin ⟨hsub hr, le_of_lt (not_le.1 hcon)⟩
    simp only [mem_ofPred_eq] at this
    linarith
  have hQ : IsClosed (uIcc t₀ e ∩ h ⁻¹' Iic ε) :=
    (hcs.mono hsub).preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_Iic
  have hfin : ∀ (I : Set ℝ), I ⊆ uIcc t₀ e ∩ h ⁻¹' Iic ε → e ∈ closure I →
      ∀ r ∈ uIcc t₀ e, h r ≤ ε := by
    intro I hI heI r hr
    rcases eq_or_ne r e with rfl | hre
    · exact (hQ.closure_subset_iff.2 hI heI).2
    · refine hlt r hr ?_
      rw [← Icc_min_max] at hr
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · rw [min_eq_right hlt'.le, max_eq_left hlt'.le] at hr
        rw [abs_of_nonpos (by linarith [hr.2]), abs_of_neg (by linarith)]
        have : e < r := lt_of_le_of_ne hr.1 (Ne.symm hre)
        linarith
      · rw [min_eq_left hgt'.le, max_eq_right hgt'.le] at hr
        rw [abs_of_nonneg (by linarith [hr.1]), abs_of_pos (by linarith)]
        have : r < e := lt_of_le_of_ne hr.2 hre
        linarith
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · refine hfin (Ioc e t₀) (fun r hr => ?_) (by rw [closure_Ioc hlt'.ne]; exact ⟨le_rfl, hlt'.le⟩)
    have hr' : r ∈ uIcc t₀ e := by
      rw [uIcc_comm, uIcc_of_le hlt'.le]
      exact Ioc_subset_Icc_self hr
    refine ⟨hr', hlt r hr' ?_⟩
    rw [abs_of_nonpos (by linarith [hr.2]), abs_of_neg (by linarith)]
    linarith [hr.1]
  · refine hfin (Ico t₀ e) (fun r hr => ?_) (by rw [closure_Ico hgt'.ne]; exact ⟨hgt'.le, le_rfl⟩)
    have hr' : r ∈ uIcc t₀ e := by
      rw [uIcc_of_le hgt'.le]
      exact Ico_subset_Icc_self hr
    refine ⟨hr', hlt r hr' ?_⟩
    rw [abs_of_nonneg (by linarith [hr.1]), abs_of_pos (by linarith)]
    linarith [hr.2]

/-- **Kamke's theorem** (continuous dependence under uniqueness; finite-dimensional `E`): let
`g` be continuous on `E × [a, b]`, `x` a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]`,
and assume Kamke's uniqueness hypothesis. Then for every `ε > 0` there is `δ > 0` such that
every solution `x̃` on `[a, b]` of any perturbed problem `ẋ = g̃(x, t)`, `x(t₀) = x̃₀`, with
`‖g̃ − g‖ < δ` on `E × [a, b]` and `‖x̃₀ − x₀‖ < δ`, satisfies `‖x̃ − x‖ < ε` on `[a, b]`. -/
theorem kamke_continuous_dependence [FiniteDimensional ℝ E] {g : E → ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniqueness g x₀ t₀ a b x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ y, ∀ t ∈ Icc a b, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → E, IsIVPSolutionOn g' univ x₀' t₀ (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set δs : ℕ → ℝ := fun n => min ε 1 / ((n : ℝ) + 2) with hδsdef
  have hm1 : 0 < min ε 1 := lt_min hε one_pos
  have hδpos : ∀ n, 0 < δs n := fun n => div_pos hm1 (by positivity)
  have hδle : ∀ n, δs n ≤ min ε 1 / 2 := fun n =>
    div_le_div_of_nonneg_left hm1.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hδε : ∀ n, δs n < ε := fun n => by
    have := hδle n
    have := min_le_left ε 1
    linarith
  have hδ1 : ∀ n, δs n ≤ 1 := fun n => by
    have := hδle n
    have := min_le_right ε 1
    linarith
  have hδlim : Tendsto δs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hδsdef, div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul (min ε 1)
  choose g' x₀' hg' hx₀' x' hx' t' ht' hεt using fun n => hcon (δs n) (hδpos n)
  -- bounds on the unperturbed solution and on `g` in a compact tube
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  set K : Set E := closedBall 0 (R + ε) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hgK : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc a b) :=
    hg.mono (prod_mono (subset_univ _) subset_rfl)
  obtain ⟨M0, hM0⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hgK
  set M : ℝ := max M0 0 + 1 with hMdef
  have hM : 0 ≤ M := by
    have := le_max_right M0 0
    linarith
  have hx'c : ∀ n, ContinuousOn (x' n) (Icc a b) := fun n t ht =>
    ((hx' n).2 t ht).1.continuousWithinAt
  -- first exit times
  have hexit : ∀ n, ∃ e ∈ uIcc t₀ (t' n), ε ≤ ‖x' n e - x e‖ ∧
      ∀ r ∈ uIcc t₀ e, ‖x' n r - x r‖ ≤ ε := fun n =>
    kamke_exists_exit (h := fun r => ‖x' n r - x r‖) ht₀ (ht' n) ((hx'c n).sub hxc).norm
      (by
        rw [(hx' n).1, hx.1]
        exact (hx₀' n).trans (hδε n)) (hεt n)
  choose e he hεe hle using hexit
  have heab : ∀ n, e n ∈ Icc a b := fun n => uIcc_subset_Icc ht₀ (ht' n) (he n)
  have hseg : ∀ n, uIcc t₀ (e n) ⊆ Icc a b := fun n => uIcc_subset_Icc ht₀ (heab n)
  have hsegK : ∀ n, ∀ r ∈ uIcc t₀ (e n), x' n r ∈ K := fun n r hr => by
    rw [hKdef, mem_closedBall_zero_iff]
    have := norm_sub_norm_le (x' n r) (x r)
    linarith [hR r (hseg n hr), hle n r hr]
  have hsegd : ∀ n, ∀ r ∈ uIcc t₀ (e n), ‖g' n (x' n r) r‖ ≤ M := fun n r hr => by
    have h1 := hM0 (x' n r, r) ⟨hsegK n r hr, hseg n hr⟩
    have h2 := (hg' n (x' n r) r (hseg n hr)).le
    have h3 := norm_sub_norm_le (g' n (x' n r) r) (g (x' n r) r)
    have h4 := le_max_left M0 0
    have h5 := hδ1 n
    simp only at h1
    linarith
  have hseglip : ∀ n, ∀ t ∈ uIcc t₀ (e n), ∀ s ∈ uIcc t₀ (e n),
      ‖x' n t - x' n s‖ ≤ M * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_uIcc t₀ (e n))
      (fun r hr => ((hx' n).2 r (hseg n hr)).1.mono (hseg n)) (hsegd n)
  -- clamped curves
  set z : ℕ → ℝ → E := fun n t => x' n (kamkeClamp t₀ (e n) t) with hzdef
  have hzK : ∀ n t, z n t ∈ K := fun n t => hsegK n _ (kamkeClamp_mem _ _ _)
  have hzlip : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖z n t - z n s‖ ≤ M * |t - s| :=
    fun n t _ s _ => (hseglip n _ (kamkeClamp_mem _ _ _) _ (kamkeClamp_mem _ _ _)).trans
      (mul_le_mul_of_nonneg_left (kamkeClamp_abs_sub_le _ _ _ _) hM)
  have hzapp : ∀ n, ∀ t ∈ Icc a b, ‖z n t - x₀' n -
      ∫ r in t₀..kamkeClamp t₀ (e n) t, g (z n r) r‖ ≤ δs n * (b - a) := by
    intro n t _
    set τ := kamkeClamp t₀ (e n) t
    have hτ : τ ∈ uIcc t₀ (e n) := kamkeClamp_mem _ _ _
    have hτab : τ ∈ Icc a b := hseg n hτ
    have happ := odeCompact_norm_sub_integral_le ht₀ hg (fun _ _ => mem_univ _)
      (fun r hr => ((hx' n).2 r hr).1) (fun r hr => (hg' n (x' n r) r hr).le) τ hτab
    rw [(hx' n).1] at happ
    have hcongr : ∫ r in t₀..τ, g (z n r) r = ∫ r in t₀..τ, g (x' n r) r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ∈ uIcc t₀ (e n) := uIcc_subset_uIcc left_mem_uIcc hτ hr
      simp only [hzdef, kamkeClamp_of_mem hr']
    have hzτ : z n t = x' n τ := rfl
    rw [hzτ, hcongr]
    refine happ.trans (mul_le_mul_of_nonneg_left ?_ (hδpos n).le)
    exact abs_sub_le_iff.2 ⟨by linarith [hτab.2, ht₀.1], by linarith [hτab.1, ht₀.2]⟩
  -- compactness
  obtain ⟨eL, heL, ψ, hψ, heψ⟩ := isCompact_Icc.tendsto_subseq heab
  obtain ⟨φ, hφ, w, hwK, hwlip, hconv⟩ := odeCompact_exists_tendstoUniformlyOn hK hM
    (u := fun n => z (ψ n)) (fun n => hzlip (ψ n)) (fun n t _ => hzK (ψ n) t)
  set m : ℕ → ℕ := fun n => ψ (φ n) with hmdef
  have hm : StrictMono m := hψ.comp hφ
  have hem : Tendsto (fun n => e (m n)) atTop (𝓝 eL) := heψ.comp hφ.tendsto_atTop
  have hconv' : TendstoUniformlyOn (fun n => z (m n)) w atTop (Icc a b) := hconv
  have hwc : ContinuousOn w (Icc a b) := odeCompact_continuousOn_of_le hM hwlip
  have hzc : ∀ n, ContinuousOn (z n) (Icc a b) := fun n =>
    odeCompact_continuousOn_of_le hM (hzlip n)
  have hx₀lim : Tendsto (fun n => x₀' (m n)) atTop (𝓝 x₀) := by
    have h1 : Tendsto x₀' atTop (𝓝 x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hx₀' n).le) hδlim
    exact h1.comp hm.tendsto_atTop
  have hδm : Tendsto (fun n => δs (m n) * (b - a)) atTop (𝓝 0) := by
    simpa using (hδlim.comp hm.tendsto_atTop).mul_const (b - a)
  -- the limit solves the integral equation up to the clamped time
  have hweq : ∀ t ∈ Icc a b, w t = x₀ + ∫ r in t₀..kamkeClamp t₀ eL t, g (w r) r := by
    intro t ht
    have hs : Tendsto (fun n => kamkeClamp t₀ (e (m n)) t) atTop (𝓝 (kamkeClamp t₀ eL t)) :=
      ((kamkeClamp_continuous t₀ t).tendsto eL).comp hem
    have hI := odeCompact_tendsto_integral hK hgK ht₀ (fun n => hzc (m n)) hwc
      (fun n t _ => hzK (m n) t) hwK hconv' (fun n => hseg (m n) (kamkeClamp_mem _ _ _)) hs
    have hA := ((hconv'.tendsto_at ht).sub hx₀lim).sub hI
    have hle' := le_of_tendsto_of_tendsto' hA.norm hδm fun n => hzapp (m n) t ht
    have h0 := norm_le_zero_iff.1 hle'
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  -- `w` solves the unperturbed problem on the segment between `t₀` and `eL`
  have hsegL : Icc (min t₀ eL) (max t₀ eL) ⊆ Icc a b := by
    rw [Icc_min_max]
    exact uIcc_subset_Icc ht₀ heL
  have ht₀seg : t₀ ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact left_mem_uIcc
  have heLseg : eL ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact right_mem_uIcc
  have hwsol : IsIVPSolutionOn g univ x₀ t₀ (Icc (min t₀ eL) (max t₀ eL)) w := by
    refine odeCompact_isIVPSolutionOn ht₀seg (hgK.mono (prod_mono subset_rfl hsegL))
      (hwc.mono hsegL) (fun t ht => hwK t (hsegL ht)) (subset_univ _) fun t ht => ?_
    have := hweq t (hsegL ht)
    rwa [kamkeClamp_of_mem (by rwa [← Icc_min_max])] at this
  have hweqx := huniq _ _ ht₀seg hsegL w hwsol heLseg
  -- but `w` is at distance at least `ε` from `x` at `eL`
  have hwithin : Tendsto (fun n => e (m n)) atTop (𝓝[Icc a b] eL) :=
    tendsto_nhdsWithin_iff.2 ⟨hem, Eventually.of_forall fun n => heab (m n)⟩
  have hz1 : Tendsto (fun n => z (m n) (e (m n))) atTop (𝓝 (w eL)) :=
    hconv'.tendsto_comp (hwc eL heL) hwithin
  have hx1 : Tendsto (fun n => x (e (m n))) atTop (𝓝 (x eL)) :=
    (hxc eL heL).tendsto.comp hwithin
  have hge : ∀ n, ε ≤ ‖z (m n) (e (m n)) - x (e (m n))‖ := fun n => by
    simp only [hzdef, kamkeClamp_of_mem (right_mem_uIcc : e (m n) ∈ uIcc t₀ (e (m n)))]
    exact hεe (m n)
  have hlim := ge_of_tendsto' (hz1.sub hx1).norm hge
  rw [hweqx, sub_self, norm_zero] at hlim
  linarith

/-- Lipschitz fields satisfy Kamke's uniqueness hypothesis (Grönwall, `existUniq_eqOn`). -/
theorem kamkeUniqueness_of_lipschitz {g : E → ℝ → E} {a b t₀ : ℝ} {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (fun x => g x t)) {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x) : KamkeUniqueness g x₀ t₀ a b x := by
  intro c d hcd hsub y hy
  have hxr : IsIVPSolutionOn g univ x₀ t₀ (Icc c d) x :=
    ⟨hx.1, fun t ht => ⟨(hx.2 t (hsub ht)).1.mono hsub, mem_univ _⟩⟩
  exact existUniq_eqOn hcd (fun t ht => (hlip t (hsub ht)).lipschitzOnWith) hy hxr

end KamkeContinuity

section KamkeBook

/-- Acemoglu, Theorem B.13 (Continuity of Solutions), MS pp. 1174–1175, corrected with Kamke's
uniqueness hypothesis in place of a Lipschitz condition (as printed it is false,
`theorem_B_13_printed_false`): let `g` be continuous on `ℝ × D`, `D = [a, b]` with `0 ∈ D`, and
let `x` be a solution of `ẋ = g(x, t)`, `x(0) = x₀` on `D` such that every solution through
`(x₀, 0)` on a subinterval of `D` agrees with `x`. Then for every `ε > 0` there is `δ > 0` such
that `|g̃ − g| < δ` on `ℝ × D` and `|x̃₀ − x₀| < δ` force every solution `x̃` of the perturbed
problem on `D` to satisfy `|x̃(t) − x(t)| < ε` on `D`. (Continuity of `g̃` is not needed.) -/
theorem theorem_B_13_kamke (g : ℝ → ℝ → ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g univ x₀ 0 (Icc a b) x) (huniq : KamkeUniqueness g x₀ 0 a b x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      (∀ y, ∀ t ∈ Icc a b, |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
      ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, |x' t - x t| < ε := by
  simpa only [Real.norm_eq_abs] using kamke_continuous_dependence h0 hg hx huniq

/-- Acemoglu, Theorem B.13, MS pp. 1174–1175, for systems in `ℝⁿ` ("can also be extended to
systems"), with Kamke's uniqueness hypothesis. -/
theorem theorem_B_13_kamke_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hG : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (univ ×ˢ Icc a b))
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsIVPSolutionOn G univ x₀ 0 (Icc a b) x)
    (huniq : KamkeUniqueness G x₀ 0 a b x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (G' : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀' : Fin n → ℝ),
      (∀ y, ∀ t ∈ Icc a b, ‖G' y t - G y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → Fin n → ℝ, IsIVPSolutionOn G' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε :=
  kamke_continuous_dependence h0 hG hx huniq

/-- Acemoglu, Theorem B.13 with uniqueness, instance with a Lipschitz field: Definition B.1 on
`ℝ × D` (with continuity) gives Kamke's hypothesis, so `theorem_B_13_kamke` contains the
continuous Lipschitz case. -/
theorem kamkeUniqueness_of_definition_B_1 (g : ℝ → ℝ → ℝ) {a b : ℝ}
    (hlip : definition_B_1 g univ (Icc a b)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g univ x₀ 0 (Icc a b) x) : KamkeUniqueness g x₀ 0 a b x := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound (g := g) (X := univ) (D := Icc a b)
    (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
  exact kamkeUniqueness_of_lipschitz (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hx

/-- On `[1, ∞)` the field `x ↦ 2√|x|` is `1`-Lipschitz: `|2√x − 2√y| ≤ |x − y|`. -/
theorem kamke_sqrt_lipschitzOnWith :
    LipschitzOnWith 1 (fun x : ℝ => 2 * Real.sqrt |x|) (Ici 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) ≤ y := hy
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ y), NNReal.coe_one, one_mul]
  have hp : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
  have hq : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1
  have hxp : x = Real.sqrt x ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hyq : y = Real.sqrt y ^ 2 := (Real.sq_sqrt (by linarith)).symm
  set p := Real.sqrt x
  set q := Real.sqrt y
  have e1 : 2 * p - 2 * q = 2 * (p - q) := by ring
  have e2 : x - y = (p - q) * (p + q) := by rw [hxp, hyq]; ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < p + q)]
  nlinarith [abs_nonneg (p - q)]

/-- `x(t) = (t + 1)²` solves `ẋ = 2√|x|`, `x(0) = 1` on `[0, 1]`. -/
theorem kamke_sqrt_solution :
    IsIVPSolutionOn (fun x _ => 2 * Real.sqrt |x|) univ 1 0 (Icc 0 1) (fun t => (t + 1) ^ 2) := by
  refine ⟨by norm_num, fun t ht => ⟨?_, mem_univ _⟩⟩
  have hd : HasDerivAt (fun t : ℝ => (t + 1) ^ 2) (2 * (t + 1)) t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).fun_pow 2
  have hs : Real.sqrt |(t + 1) ^ 2| = t + 1 := by
    rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith [ht.1])]
  change HasDerivWithinAt _ (2 * Real.sqrt |(t + 1) ^ 2|) _ t
  rw [hs]
  exact hd.hasDerivWithinAt

/-- Kamke's hypothesis holds for `ẋ = 2√|x|`, `x(0) = 1` on `[0, 1]` (a field that is not
Lipschitz on `ℝ × [0, 1]`): solutions are nondecreasing, so they stay in `[1, ∞)`, where the
field is Lipschitz. -/
theorem kamkeUniqueness_sqrt :
    KamkeUniqueness (fun x _ => 2 * Real.sqrt |x|) 1 0 0 1 (fun t => (t + 1) ^ 2) := by
  intro c d hcd hsub y hy
  have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
  subst hc
  have hyc : ContinuousOn y (Icc 0 d) := fun t ht => (hy.2 t ht).1.continuousWithinAt
  have hmono : MonotoneOn y (Icc 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * Real.sqrt |y t|)
      (convex_Icc 0 d) hyc (fun t ht => ?_)
      (fun t _ => mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    exact (hy.2 t (interior_subset ht)).1.mono interior_subset
  have hy1 : ∀ t ∈ Icc 0 d, y t ∈ Ici (1 : ℝ) := fun t ht => by
    have := hmono hcd ht ht.1
    rw [hy.1] at this
    exact this
  have hyX : IsIVPSolutionOn (fun x _ => 2 * Real.sqrt |x|) (Ici 1) 1 0 (Icc 0 d) y :=
    ⟨hy.1, fun t ht => ⟨(hy.2 t ht).1, hy1 t ht⟩⟩
  have hxX : IsIVPSolutionOn (fun x _ => 2 * Real.sqrt |x|) (Ici 1) 1 0 (Icc 0 d)
      (fun t => (t + 1) ^ 2) :=
    ⟨kamke_sqrt_solution.1, fun t ht => ⟨(kamke_sqrt_solution.2 t (hsub ht)).1.mono hsub, by
      change (1 : ℝ) ≤ (t + 1) ^ 2
      nlinarith [ht.1]⟩⟩
  exact existUniq_eqOn hcd (fun _ _ => kamke_sqrt_lipschitzOnWith) hyX hxX

/-- Acemoglu, Theorem B.13 with uniqueness (Kamke), MS pp. 1174–1175, applied beyond the
Lipschitz case: for `ẋ = 2√|x|`, `x(0) = 1` on `D = [0, 1]` the Lipschitz condition of
Definition B.1 fails on `ℝ × D`, yet solutions depend continuously on `g` and `x₀`. -/
theorem theorem_B_13_kamke_sqrt :
    ¬ definition_B_1 (fun x _ => 2 * Real.sqrt |x|) univ (Icc 0 1) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      (∀ y, ∀ t ∈ Icc (0 : ℝ) 1, |g' y t - 2 * Real.sqrt (abs y)| < δ) → |x₀' - 1| < δ →
      ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc 0 1) x' →
      ∀ t ∈ Icc (0 : ℝ) 1, |x' t - (t + 1) ^ 2| < ε := by
  refine ⟨existUniq_sqrt_not_lipschitz univ_mem ⟨0, by norm_num⟩, ?_⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => 2 * Real.sqrt |p.1|) (univ ×ˢ Icc 0 1) :=
    Continuous.continuousOn
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst)))
  exact theorem_B_13_kamke (fun x _ => 2 * Real.sqrt |x|) ⟨le_rfl, zero_le_one⟩ hcont
    kamke_sqrt_solution kamkeUniqueness_sqrt

end KamkeBook

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Differentiable dependence on initial conditions

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, system (B.20), MS p. 1170:
`ẋ = G(x)` with `G` continuously differentiable. The book never states or proves that the flow
depends differentiably on the initial condition (§B.7 has only continuity, Theorem B.13), but it
uses this without proof behind Theorem B.7 (Grobman–Hartman), Theorem 7.19 (stable manifold) and
Theorem 7.2 (maximum principle). This module proves it, for a finite-dimensional real normed
state space `E` and a compact time interval `[0, T]`.

* The flow: `odeFlow G T ξ`, the solution on `[0, T]` from `ξ` when one exists
  (`odeFlow_spec`); it is unique (`flowDiff_unique`, `odeFlow_eqOn`).
* Part (i), persistence: if the solution from `ξ₀` exists on `[0, T]`, every `ξ` in a ball about
  `ξ₀` has one, with `‖φ(t, ξ) − φ(t, ξ₀)‖ ≤ C‖ξ − ξ₀‖` (`flow_exists_nhds`); the set of such
  initial values is open (`flow_domain_isOpen`).
* The variational equation `Ẏ = DG(φ(t, ξ)) Y`, `Y(0) = I` (field `variationalField`): solved
  by `variationalFlow G T ξ` (`variational_equation`), uniquely (`variationalFlow_eqOn`).
* Part (ii): `ξ ↦ φ(t, ξ)` is Fréchet differentiable with derivative `Y(t)`
  (`flow_hasFDerivAt`, `flow_fderiv_eq`), uniformly in `t ∈ [0, T]`
  (`flow_hasFDerivAt_uniform`).
* Part (iii): strict differentiability at `ξ₀` (`flow_hasStrictFDerivAt`, from the uniform
  two-point estimate `flow_strict_estimate`), continuity of the derivative uniformly in time
  (`variationalFlow_uniform_continuous`, `flow_fderiv_continuousOn`), and `C¹`
  (`flow_contDiffAt_one`, `flow_contDiffOn_one`).
* Book form for `G : ℝⁿ → ℝⁿ`: `equation_B_20_flow_differentiable`.
* Non-vacuity: `G(x) = c x` has the solution `e^{ct} ξ` on every `[0, T]`
  (`flow_linear_solution`), and the theorem gives `D_ξ φ(t, ξ₀) = e^{ct} I`
  (`flow_linear_fderiv`).

Method. Existence near `φ(·, ξ₀)`: truncate the field with the `2`-Lipschitz radial retraction
onto a ball about `φ(t, ξ₀)` (`flowDiffRetract`, valid in any normed space), solve the bounded
globally Lipschitz problem with Mathlib's Picard–Lindelöf (`flowDiff_exists_bounded`), and show
by Grönwall that the truncation is never active (`flowDiff_exists_tube`). `DG` is bounded and
uniformly continuous on the compact unit tube about `φ(·, ξ₀)` (`flowDiff_tube`), so the mean
value inequality gives Lipschitz and linearisation bounds on each ball (`flowDiff_lip_ball`,
`flowDiff_remainder_ball`). The remainder `r(t) = φ(t, ξ) − φ(t, ξ') − Y(t)(ξ − ξ')` has
`r(0) = 0` and `‖ṙ‖ ≤ M‖r‖ + ε‖ξ − ξ'‖ e^{MT}`, and Grönwall (`flowDiff_gronwall`) closes.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section FlowDiffMachinery

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial retraction of `V` onto the closed ball of radius `ρ` about `0`:
`u ↦ (ρ / max ρ ‖u‖) • u`. -/
noncomputable def flowDiffRetract (ρ : ℝ) (u : V) : V := (ρ / max ρ ‖u‖) • u

/-- The radial retraction fixes the closed ball of radius `ρ`. -/
theorem flowDiffRetract_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) {u : V} (hu : ‖u‖ ≤ ρ) :
    flowDiffRetract ρ u = u := by
  unfold flowDiffRetract
  rw [max_eq_left hu, div_self hρ.ne', one_smul]

/-- The radial retraction lands in the closed ball of radius `ρ` and does not increase norms. -/
theorem flowDiffRetract_norm_le {ρ : ℝ} (hρ : 0 < ρ) (u : V) :
    ‖flowDiffRetract ρ u‖ ≤ ρ ∧ ‖flowDiffRetract ρ u‖ ≤ ‖u‖ := by
  unfold flowDiffRetract
  have hm : 0 < max ρ ‖u‖ := lt_max_of_lt_left hρ
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div,
    div_le_iff₀ hm, div_le_iff₀ hm]
  exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le,
    by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)⟩

/-- One case of the Lipschitz bound for the radial retraction. -/
theorem flowDiffRetract_dist_aux {ρ : ℝ} (hρ : 0 < ρ) {u v : V}
    (h : max ρ ‖v‖ ≤ max ρ ‖u‖) :
    ‖flowDiffRetract ρ u - flowDiffRetract ρ v‖ ≤ 2 * ‖u - v‖ := by
  unfold flowDiffRetract
  set mu := max ρ ‖u‖ with hmu_def
  set mv := max ρ ‖v‖ with hmv_def
  have hmv : 0 < mv := lt_max_of_lt_left hρ
  have hmu : 0 < mu := hmv.trans_le h
  have hvle : ‖v‖ ≤ mv := le_max_right _ _
  have hρu : ρ ≤ mu := le_max_left _ _
  have hdiff : mu - mv ≤ ‖u - v‖ := by
    have h1 := abs_max_sub_max_le_abs ‖u‖ ‖v‖ ρ
    have h2 := abs_norm_sub_norm_le u v
    rw [max_comm ‖u‖ ρ, max_comm ‖v‖ ρ] at h1
    linarith [le_abs_self (mu - mv)]
  have heq : (ρ / mu) • u - (ρ / mv) • v = (ρ / mu) • (u - v) + (ρ / mu - ρ / mv) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hmu.le), Real.norm_eq_abs]
  have hs1 : ρ / mu ≤ 1 := (div_le_one hmu).2 hρu
  have hle : ρ / mu ≤ ρ / mv := div_le_div_of_nonneg_left hρ.le hmv h
  have hs2 : |ρ / mu - ρ / mv| * ‖v‖ ≤ ‖u - v‖ := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h3 : (ρ / mv - ρ / mu) * ‖v‖ ≤ (ρ / mv - ρ / mu) * mv :=
      mul_le_mul_of_nonneg_left hvle (by linarith)
    have h4 : (ρ / mv - ρ / mu) * mv = ρ * (mu - mv) / mu := by
      field_simp
    have h5 : ρ * (mu - mv) / mu ≤ mu - mv := by
      rw [div_le_iff₀ hmu]
      nlinarith
    linarith
  have h6 : ρ / mu * ‖u - v‖ ≤ ‖u - v‖ := by
    have := mul_le_mul_of_nonneg_right hs1 (norm_nonneg (u - v))
    linarith
  linarith

/-- The radial retraction is `2`-Lipschitz (in any normed space). -/
theorem flowDiffRetract_lipschitzWith {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith 2 (flowDiffRetract (V := V) ρ) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_total (max ρ ‖v‖) (max ρ ‖u‖) with h | h
  · exact flowDiffRetract_dist_aux hρ h
  · rw [norm_sub_rev, norm_sub_rev u]
    exact flowDiffRetract_dist_aux hρ h

/-- Global existence on `[0, T]` for a field that is bounded, globally Lipschitz in the state and
continuous in time (Mathlib's Picard–Lindelöf with a single step). -/
theorem flowDiff_exists_bounded [CompleteSpace V] (g : V → ℝ → V) {T B : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hcont : ∀ y, ContinuousOn (g y) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (fun y => g y t))
    (hbd : ∀ t ∈ Icc 0 T, ∀ y, ‖g y t‖ ≤ B) (v₀ : V) :
    ∃ v : ℝ → V, IsIVPSolutionOn g univ v₀ 0 (Icc 0 T) v := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hA : 0 ≤ B * T := mul_nonneg hB hT
  have hf : IsPicardLindelof (fun t y => g y t) (⟨0, h0⟩ : Icc 0 T) v₀
      (B * T).toNNReal 0 B.toNNReal K := by
    refine ⟨fun t ht => (hlip t ht).lipschitzOnWith, fun y _ => hcont y,
      fun t ht y _ => ?_, ?_⟩
    · rw [Real.coe_toNNReal _ hB]; exact hbd t ht y
    · change (B.toNNReal : ℝ) * max (T - 0) (0 - 0) ≤ ((B * T).toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hB, Real.coe_toNNReal _ hA, NNReal.coe_zero]
      simp only [sub_zero, sub_self, max_eq_left hT, le_refl]
  obtain ⟨α, hα0, hαd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => ⟨hαd t ht, mem_univ _⟩⟩

/-- Grönwall on `[0, T]` with derivatives within `[0, T]`: if `‖ẇ‖ ≤ K‖w‖ + ε` and
`‖w(0)‖ ≤ δ`, then `‖w(t)‖ ≤ gronwallBound δ K ε t`. -/
theorem flowDiff_gronwall {w w' : ℝ → V} {T K ε δ : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (w' t) (Icc 0 T) t) (h0 : ‖w 0‖ ≤ δ)
    (hb : ∀ t ∈ Icc 0 T, ‖w' t‖ ≤ K * ‖w t‖ + ε) :
    ∀ t ∈ Icc 0 T, ‖w t‖ ≤ gronwallBound δ K ε t := by
  have hc : ContinuousOn w (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    h0 (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  simpa using this

/-- The Grönwall bound splits into the homogeneous part and a part linear in `ε`, and is
monotone in time. -/
theorem flowDiff_gronwallBound_le {δ K ε t T : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (ht : t ≤ T) :
    gronwallBound δ K ε t ≤ δ * Real.exp (K * T) + ε * gronwallBound 0 K 1 T := by
  have hsplit : gronwallBound δ K ε T = δ * Real.exp (K * T) + ε * gronwallBound 0 K 1 T := by
    rcases eq_or_ne K 0 with h | h
    · subst h
      simp [gronwallBound_K0]
    · simp only [gronwallBound_of_K_ne_0 h]
      ring
  exact (gronwallBound_mono hδ hε hK ht).trans hsplit.le

/-- The normalised Grönwall constant `gronwallBound 0 K 1 T` is nonnegative. -/
theorem flowDiff_gronwallBound_nonneg {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ gronwallBound 0 K 1 T := by
  have := gronwallBound_mono le_rfl zero_le_one hK hT
  rwa [gronwallBound_x0] at this

/-- The derivative of `t ↦ Y(t) h` for a curve `Y` of continuous linear maps. -/
theorem flowDiff_hasDerivWithinAt_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Y : ℝ → V →L[ℝ] W} {Y' : V →L[ℝ] W} {s : Set ℝ} {t : ℝ} (hY : HasDerivWithinAt Y Y' s t)
    (h : V) : HasDerivWithinAt (fun t => Y t h) (Y' h) s t := by
  simpa using hY.clm_apply (hasDerivWithinAt_const t s h)

/-- Existence in a tube: let `u` solve `v̇ = g(v, t)` on `[0, T]`, let `g(·, t)` be
`K`-Lipschitz on the closed ball of radius `ρ` about `u(t)`, and let `g` be jointly continuous.
Every initial value `v₀` with `‖v₀ − u(0)‖ e^{2KT} < ρ` has a solution on `[0, T]`, within
`‖v₀ − u(0)‖ e^{2KT}` of `u`. Proof: truncate the field by the radial retraction around `u(t)`
(a bounded, globally `2K`-Lipschitz field), solve, and use Grönwall to see the truncation is
never active. -/
theorem flowDiff_exists_tube [CompleteSpace V] {g : V → ℝ → V} {T K ρ : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hg : ContinuousOn (fun p : ℝ × V => g p.2 p.1) (Icc 0 T ×ˢ univ))
    {u : ℝ → V} (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (g (u t) t) (Icc 0 T) t)
    (hlip : ∀ t ∈ Icc 0 T, ∀ y ∈ closedBall (u t) ρ, ∀ y' ∈ closedBall (u t) ρ,
      ‖g y t - g y' t‖ ≤ K * ‖y - y'‖)
    {v₀ : V} (hv₀ : ‖v₀ - u 0‖ * Real.exp (2 * K * T) < ρ) :
    ∃ v : ℝ → V, IsIVPSolutionOn g univ v₀ 0 (Icc 0 T) v ∧
      ∀ t ∈ Icc 0 T, ‖v t - u t‖ ≤ ‖v₀ - u 0‖ * Real.exp (2 * K * T) := by
  set P : V → V := flowDiffRetract ρ with hPdef
  set H : V → ℝ → V := fun y t => g (u t + P (y - u t)) t with hHdef
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have hPL : LipschitzWith 2 P := flowDiffRetract_lipschitzWith hρ
  have hP0 : P 0 = 0 := by simp [hPdef, flowDiffRetract]
  have hPmem : ∀ t y, u t + P (y - u t) ∈ closedBall (u t) ρ := by
    intro t y
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (flowDiffRetract_norm_le hρ _).1
  have hHu : ∀ t, H (u t) t = g (u t) t := by
    intro t
    simp only [hHdef, sub_self, hP0, add_zero]
  have hcont : ∀ y, ContinuousOn (H y) (Icc 0 T) := by
    intro y
    have h1 : ContinuousOn (fun t => (t, u t + P (y - u t))) (Icc 0 T) :=
      continuousOn_id.prodMk
        (huc.add (hPL.continuous.comp_continuousOn (continuousOn_const.sub huc)))
    exact hg.comp h1 (fun t ht => ⟨ht, mem_univ _⟩)
  have h2K : (0 : ℝ) ≤ 2 * K := by positivity
  have hdistH : ∀ t ∈ Icc 0 T, ∀ y y', ‖H y t - H y' t‖ ≤ 2 * K * ‖y - y'‖ := by
    intro t ht y y'
    have h1 := hlip t ht _ (hPmem t y) _ (hPmem t y')
    have h2 := hPL.dist_le_mul (y - u t) (y' - u t)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h2
    push_cast at h2
    have h3 : u t + P (y - u t) - (u t + P (y' - u t)) = P (y - u t) - P (y' - u t) := by abel
    rw [h3] at h1
    calc ‖H y t - H y' t‖ ≤ K * ‖P (y - u t) - P (y' - u t)‖ := h1
      _ ≤ K * (2 * ‖y - y'‖) := mul_le_mul_of_nonneg_left h2 hK
      _ = 2 * K * ‖y - y'‖ := by ring
  have hlipH : ∀ t ∈ Icc 0 T, LipschitzWith (2 * K).toNNReal (fun y => H y t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h2K]
    exact hdistH t ht y y'
  have hgu : ContinuousOn (fun t => g (u t) t) (Icc 0 T) :=
    hg.comp (continuousOn_id.prodMk huc) (fun t ht => ⟨ht, mem_univ _⟩)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hgu
  have hbd : ∀ t ∈ Icc 0 T, ∀ y, ‖H y t‖ ≤ max B₀ 0 + K * ρ := by
    intro t ht y
    have h1 := hlip t ht _ (hPmem t y) _ (mem_closedBall_self hρ.le)
    rw [add_sub_cancel_left] at h1
    have h2 := (flowDiffRetract_norm_le hρ (y - u t)).1
    have h3 := norm_sub_norm_le (H y t) (g (u t) t)
    have h4 : K * ‖P (y - u t)‖ ≤ K * ρ := mul_le_mul_of_nonneg_left h2 hK
    have h5 := (hB₀ t ht).trans (le_max_left B₀ 0)
    have h6 : ‖H y t - g (u t) t‖ ≤ K * ‖P (y - u t)‖ := h1
    linarith
  obtain ⟨v, hv0, hvd⟩ := flowDiff_exists_bounded H hT (by positivity) hcont hlipH hbd v₀
  have hw := flowDiff_gronwall (w := fun t => v t - u t) (w' := fun t => H (v t) t - g (u t) t)
    (K := 2 * K) (ε := 0) (δ := ‖v₀ - u 0‖)
    (fun t ht => (hvd t ht).1.sub (hu t ht)) (by simp [hv0])
    (fun t ht => by
      rw [← hHu t, add_zero]
      exact hdistH t ht (v t) (u t))
  have hbound : ∀ t ∈ Icc 0 T, ‖v t - u t‖ ≤ ‖v₀ - u 0‖ * Real.exp (2 * K * T) := by
    intro t ht
    have h1 := hw t ht
    rw [gronwallBound_ε0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h2K)
  refine ⟨v, ⟨hv0, fun t ht => ⟨?_, mem_univ _⟩⟩, hbound⟩
  have hfix : P (v t - u t) = v t - u t :=
    flowDiffRetract_of_norm_le hρ ((hbound t ht).trans hv₀.le)
  have h1 := (hvd t ht).1
  simp only [hHdef, hfix, add_sub_cancel] at h1
  exact h1

/-- Mean value bound: if `‖DG‖ ≤ M` on a closed ball, `G` is `M`-Lipschitz there. -/
theorem flowDiff_lip_ball {G : V → V} (hG : ContDiff ℝ 1 G) {c : V} {r M : ℝ}
    (hb : ∀ z ∈ closedBall c r, ‖fderiv ℝ G z‖ ≤ M) :
    ∀ z ∈ closedBall c r, ∀ z' ∈ closedBall c r, ‖G z - G z'‖ ≤ M * ‖z - z'‖ := by
  intro z hz z' hz'
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℝ G)
    (fun x _ => ((hG.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt) hb hz' hz

/-- Linearisation error on a ball: if `‖DG(z) − DG(c)‖ ≤ ε` on a closed ball about `c`, then
`‖G z − G z' − DG(c)(z − z')‖ ≤ ε‖z − z'‖` for `z, z'` in the ball. -/
theorem flowDiff_remainder_ball {G : V → V} (hG : ContDiff ℝ 1 G) {c : V} {r ε : ℝ}
    (hb : ∀ z ∈ closedBall c r, ‖fderiv ℝ G z - fderiv ℝ G c‖ ≤ ε) :
    ∀ z ∈ closedBall c r, ∀ z' ∈ closedBall c r,
      ‖G z - G z' - fderiv ℝ G c (z - z')‖ ≤ ε * ‖z - z'‖ := by
  intro z hz z' hz'
  have h := (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => G x - fderiv ℝ G c x) (f' := fun x => fderiv ℝ G x - fderiv ℝ G c)
    (fun x _ => (((hG.differentiable one_ne_zero) x).hasFDerivAt.sub
      (fderiv ℝ G c).hasFDerivAt).hasFDerivWithinAt) hb hz' hz
  have heq : G z - fderiv ℝ G c z - (G z' - fderiv ℝ G c z') =
      G z - G z' - fderiv ℝ G c (z - z') := by
    rw [map_sub]; abel
  rwa [heq] at h

end FlowDiffMachinery

section FlowDiffTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A tube around a continuous curve `x` on `[0, T]`: `DG` is bounded on the closed unit balls
about `x(t)`, and uniformly continuous there: for every `ε > 0` some radius `ρ ≤ 1` keeps
`‖DG(z) − DG(x(t))‖ ≤ ε` on the ball of radius `ρ` about every `x(t)`. -/
theorem flowDiff_tube {G : E → E} (hG : ContDiff ℝ 1 G) {x : ℝ → E} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (x t) 1, ‖fderiv ℝ G z‖ ≤ M) ∧
      ∀ ε > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (x t) ρ,
        ‖fderiv ℝ G z - fderiv ℝ G (x t)‖ ≤ ε := by
  set S := cthickening 1 (x '' Icc 0 T) with hSdef
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hx).cthickening
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hmem : ∀ t ∈ Icc 0 T, ∀ r ≤ 1, ∀ z ∈ closedBall (x t) r, z ∈ S := fun t ht r hr z hz =>
    mem_cthickening_of_dist_le z (x t) 1 _ (mem_image_of_mem x ht) ((mem_closedBall.1 hz).trans hr)
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hDG.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht z hz =>
      (hC z (hmem t ht 1 le_rfl z hz)).trans (le_max_left _ _)⟩
  · obtain ⟨δ, hδ, hδc⟩ := uniformContinuousOn_iff_le.1
      (hS.uniformContinuousOn_of_continuous hDG.continuousOn) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t ht z hz => ?_⟩
    have h1 := hδc z (hmem t ht _ (min_le_right _ _) z hz) (x t)
      (hmem t ht 1 le_rfl _ (mem_closedBall_self zero_le_one))
      ((mem_closedBall.1 hz).trans (min_le_left _ _))
    rwa [dist_eq_norm] at h1

/-- Uniqueness for `ẋ = G(x)` with `G` of class `C¹` on `[0, T]` (finite-dimensional state
space): both solutions stay in a large closed ball, on which `G` is Lipschitz. -/
theorem flowDiff_unique {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} {ξ : E} {x y : ℝ → E}
    (hx : IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x)
    (hy : IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) y) : EqOn x y (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  have hcx : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  have hcy : ContinuousOn y (Icc 0 T) := fun t ht => (hy.2 t ht).1.continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hcx
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcy
  set R := max Rx Ry
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hDG.continuousOn
  have hlip : LipschitzOnWith (max C 0).toNNReal G (closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact flowDiff_lip_ball hG (fun w hw => (hC w hw).trans (le_max_left _ _)) z hz z' hz'
  have hinx : ∀ t ∈ Icc 0 T, x t ∈ closedBall (0 : E) R := fun t ht => by
    rw [mem_closedBall, dist_zero_right]; exact (hRx t ht).trans (le_max_left _ _)
  have hiny : ∀ t ∈ Icc 0 T, y t ∈ closedBall (0 : E) R := fun t ht => by
    rw [mem_closedBall, dist_zero_right]; exact (hRy t ht).trans (le_max_right _ _)
  exact existUniq_eqOn (g := fun z _ => G z) ⟨le_rfl, hT⟩ (fun _ _ => hlip)
    ⟨hx.1, fun t ht => ⟨(hx.2 t ht).1, hinx t ht⟩⟩ ⟨hy.1, fun t ht => ⟨(hy.2 t ht).1, hiny t ht⟩⟩

/-- Existence and uniqueness for a linear equation `Ẏ = A(t) ∘ Y` in `E →L[ℝ] E`, with `A`
continuous on `[0, T]` and `Y(0) = Y₀` arbitrary. -/
theorem flowDiff_linear_exists {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (Y₀ : E →L[ℝ] E) :
    ∃ Y : ℝ → E →L[ℝ] E,
      IsIVPSolutionOn (fun Y t => (A t).comp Y) univ Y₀ 0 (Icc 0 T) Y := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hg : ContinuousOn (fun p : ℝ × (E →L[ℝ] E) => (A p.1).comp p.2) (Icc 0 T ×ˢ univ) :=
    (hA.comp continuousOn_fst (fun p hp => hp.1)).clm_comp continuousOn_snd
  obtain ⟨Y, hY, -⟩ := flowDiff_exists_tube (g := fun Y t => (A t).comp Y) (u := fun _ => 0)
    (K := K) (ρ := ‖Y₀‖ * Real.exp (2 * K * T) + 1) (v₀ := Y₀) hT hK (by positivity) hg
    (fun t _ => by simpa using hasDerivWithinAt_const (𝕜 := ℝ) t (Icc 0 T) (0 : E →L[ℝ] E))
    (fun t ht y _ y' _ => by
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hK₀ t ht).trans (le_max_left _ _)) (norm_nonneg _)))
    (by simp)
  exact ⟨Y, hY⟩

end FlowDiffTube

section FlowDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The flow `φ(·, ξ)` of the autonomous system `ẋ = G(x)` (Acemoglu's (B.20)) on `[0, T]`:
the solution from `x(0) = ξ` when one exists on `[0, T]` (it is then unique for `C¹` fields,
`odeFlow_eqOn`), and the constant `ξ` otherwise. -/
noncomputable def odeFlow (G : E → E) (T : ℝ) (ξ : E) : ℝ → E := by
  classical
  exact if h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x then
    h.choose else fun _ => ξ

omit [FiniteDimensional ℝ E] in
/-- When a solution from `ξ` exists on `[0, T]`, `odeFlow G T ξ` is one. -/
theorem odeFlow_spec {G : E → E} {T : ℝ} {ξ : E}
    (h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) :
    IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) (odeFlow G T ξ) := by
  unfold odeFlow
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Every solution from `ξ` on `[0, T]` is the flow (uniqueness for `C¹` fields). -/
theorem odeFlow_eqOn {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} {ξ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) :
    EqOn (odeFlow G T ξ) x (Icc 0 T) :=
  flowDiff_unique hG (odeFlow_spec ⟨x, hx⟩) hx

/-- The variational equation along a curve `x`: the linear field `Y ↦ DG(x(t)) ∘ Y` on
`E →L[ℝ] E`. -/
noncomputable def variationalField (G : E → E) (x : ℝ → E) :
    (E →L[ℝ] E) → ℝ → (E →L[ℝ] E) :=
  fun Y t => (fderiv ℝ G (x t)).comp Y

/-- The solution `Y(t)` of the variational equation `Ẏ = DG(φ(t, ξ)) Y`, `Y(0) = I` on
`[0, T]` (the identity if none exists; one always exists when the flow does,
`variational_equation`). -/
noncomputable def variationalFlow (G : E → E) (T : ℝ) (ξ : E) : ℝ → E →L[ℝ] E := by
  classical
  exact if h : ∃ Y : ℝ → E →L[ℝ] E, IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ
      (ContinuousLinearMap.id ℝ E) 0 (Icc 0 T) Y then h.choose
    else fun _ => ContinuousLinearMap.id ℝ E

/-- The variational equation (supporting result for Theorems B.7, 7.19 and 7.2): along a
solution `φ(·, ξ)` of `ẋ = G(x)` on `[0, T]`, the linear equation `Ẏ = DG(φ(t, ξ)) Y`,
`Y(0) = I`, has a solution on `[0, T]`, namely `variationalFlow G T ξ`. -/
theorem variational_equation {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ : E}
    (h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) :
    IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ (ContinuousLinearMap.id ℝ E) 0
      (Icc 0 T) (variationalFlow G T ξ) := by
  have hx := odeFlow_spec h
  have hcx : ContinuousOn (odeFlow G T ξ) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  have hex : ∃ Y : ℝ → E →L[ℝ] E, IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ
      (ContinuousLinearMap.id ℝ E) 0 (Icc 0 T) Y := flowDiff_linear_exists hT
    ((hG.continuous_fderiv one_ne_zero).comp_continuousOn hcx) (ContinuousLinearMap.id ℝ E)
  unfold variationalFlow
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Uniqueness for the variational equation: every solution of `Ẏ = DG(φ(t, ξ)) Y`, `Y(0) = I`
on `[0, T]` is `variationalFlow G T ξ`. -/
theorem variationalFlow_eqOn {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ : E}
    (h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x)
    {Y : ℝ → E →L[ℝ] E} (hY : IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ
      (ContinuousLinearMap.id ℝ E) 0 (Icc 0 T) Y) :
    EqOn (variationalFlow G T ξ) Y (Icc 0 T) := by
  have hx := odeFlow_spec h
  have hcx : ContinuousOn (odeFlow G T ξ) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hG.continuous_fderiv one_ne_zero).comp_continuousOn hcx)
  have hlip : ∀ t ∈ Icc 0 T, LipschitzOnWith (max K₀ 0).toNNReal
      (fun Y => variationalField G (odeFlow G T ξ) Y t) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    simp only [variationalField]
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hK₀ t ht).trans (le_max_left _ _)) (norm_nonneg _))
  exact existUniq_eqOn ⟨le_rfl, hT⟩ hlip (variational_equation hG hT h) hY

/-- Core estimates near a solution: with `M` a bound for `‖DG‖` on the unit tube around
`φ(·, ξ₀)`, every `ξ` with `‖ξ − ξ₀‖ e^{2MT} < 1` has a solution on `[0, T]`, and it stays
within `‖ξ − ξ₀‖ e^{2MT}` of `φ(·, ξ₀)`. -/
theorem flowDiff_core {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (odeFlow G T ξ₀ t) 1, ‖fderiv ℝ G z‖ ≤ M) ∧
      ∀ ξ, ‖ξ - ξ₀‖ * Real.exp (2 * M * T) < 1 →
        (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
        ∀ t ∈ Icc 0 T,
          ‖odeFlow G T ξ t - odeFlow G T ξ₀ t‖ ≤ ‖ξ - ξ₀‖ * Real.exp (2 * M * T) := by
  have hx := odeFlow_spec h₀
  have hcx : ContinuousOn (odeFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨⟨M, hM, hMb⟩, -⟩ := flowDiff_tube hG hcx
  refine ⟨M, hM, hMb, fun ξ hξ => ?_⟩
  obtain ⟨v, hv, hvb⟩ := flowDiff_exists_tube (g := fun z _ => G z) (u := odeFlow G T ξ₀)
    (K := M) (ρ := 1) (v₀ := ξ) hT hM one_pos (hG.continuous.comp continuous_snd).continuousOn
    (fun t ht => (hx.2 t ht).1)
    (fun t ht y hy y' hy' => flowDiff_lip_ball hG (hMb t ht) y hy y' hy')
    (by rw [hx.1]; exact hξ)
  refine ⟨⟨v, hv⟩, fun t ht => ?_⟩
  have h1 := hvb t ht
  rw [hx.1] at h1
  rwa [odeFlow_eqOn hG hv ht]

omit [FiniteDimensional ℝ E] in
/-- Two solutions in the unit tube around `φ(·, ξ₀)` (where `‖DG‖ ≤ M`) separate at most like
`‖ξ − ξ'‖ e^{MT}` (Grönwall). -/
theorem flowDiff_lipschitz_near {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} {ξ₀ : E} {M : ℝ}
    (hMb : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (odeFlow G T ξ₀ t) 1, ‖fderiv ℝ G z‖ ≤ M)
    (hM : 0 ≤ M) {ξ ξ' : E}
    (hξ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x)
    (hξ' : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ' 0 (Icc 0 T) x)
    (hm : ∀ t ∈ Icc 0 T, odeFlow G T ξ t ∈ closedBall (odeFlow G T ξ₀ t) 1)
    (hm' : ∀ t ∈ Icc 0 T, odeFlow G T ξ' t ∈ closedBall (odeFlow G T ξ₀ t) 1) :
    ∀ t ∈ Icc 0 T, ‖odeFlow G T ξ t - odeFlow G T ξ' t‖ ≤ ‖ξ - ξ'‖ * Real.exp (M * T) := by
  have h1 := odeFlow_spec hξ
  have h2 := odeFlow_spec hξ'
  have hw := flowDiff_gronwall (T := T) (w := fun s => odeFlow G T ξ s - odeFlow G T ξ' s)
    (w' := fun s => G (odeFlow G T ξ s) - G (odeFlow G T ξ' s)) (K := M) (ε := 0)
    (δ := ‖ξ - ξ'‖) (fun s hs => (h1.2 s hs).1.sub (h2.2 s hs).1) (by simp [h1.1, h2.1])
    (fun s hs => by
      rw [add_zero]
      exact flowDiff_lip_ball hG (hMb s hs) _ (hm s hs) _ (hm' s hs))
  intro t ht
  have h3 := hw t ht
  rw [gronwallBound_ε0] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ht.2 hM)) (norm_nonneg _))

/-- Part (i): solutions persist near `ξ₀`. If `ẋ = G(x)` (`G` of class `C¹`) has a solution
from `ξ₀` on `[0, T]`, there are `δ > 0` and `C` such that every `ξ` with `‖ξ − ξ₀‖ < δ` has
a (unique, `odeFlow_eqOn`) solution `φ(·, ξ)` on `[0, T]` with
`‖φ(t, ξ) − φ(t, ξ₀)‖ ≤ C‖ξ − ξ₀‖`. Supporting result for Theorems B.7, 7.19 and 7.2. -/
theorem flow_exists_nhds {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∃ δ > 0, ∃ C : ℝ, ∀ ξ ∈ ball ξ₀ δ,
      (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
      ∀ t ∈ Icc 0 T, ‖odeFlow G T ξ t - odeFlow G T ξ₀ t‖ ≤ C * ‖ξ - ξ₀‖ := by
  obtain ⟨M, -, -, hnear⟩ := flowDiff_core hG hT h₀
  have he : 0 < Real.exp (2 * M * T) := Real.exp_pos _
  refine ⟨1 / Real.exp (2 * M * T), by positivity, Real.exp (2 * M * T), fun ξ hξ => ?_⟩
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ he] at hξ
  obtain ⟨h1, h2⟩ := hnear ξ hξ
  exact ⟨h1, fun t ht => (h2 t ht).trans_eq (mul_comm _ _)⟩

/-- The set of initial values with a solution on `[0, T]` is open. -/
theorem flow_domain_isOpen {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) :
    IsOpen {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} := by
  rw [Metric.isOpen_iff]
  intro ξ₀ h₀
  obtain ⟨δ, hδ, _C, hδb⟩ := flow_exists_nhds hG hT h₀
  exact ⟨δ, hδ, fun ξ hξ => (hδb ξ hξ).1⟩

omit [FiniteDimensional ℝ E] in
/-- Membership of nearby solutions in a thin tube: for `ρ ≤ 1`, every `ξ` with
`‖ξ − ξ₀‖ < ρ e^{−2MT}` has a solution, which stays in the closed `ρ`-tube about `φ(·, ξ₀)`. -/
theorem flowDiff_near_tube {G : E → E} {T : ℝ} {ξ₀ : E} {M ρ : ℝ}
    (hρ1 : ρ ≤ 1)
    (hnear : ∀ ξ, ‖ξ - ξ₀‖ * Real.exp (2 * M * T) < 1 →
      (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
      ∀ t ∈ Icc 0 T,
        ‖odeFlow G T ξ t - odeFlow G T ξ₀ t‖ ≤ ‖ξ - ξ₀‖ * Real.exp (2 * M * T))
    {ξ : E} (hξ : ξ ∈ ball ξ₀ (ρ / Real.exp (2 * M * T))) :
    (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
      ∀ t ∈ Icc 0 T, odeFlow G T ξ t ∈ closedBall (odeFlow G T ξ₀ t) ρ := by
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (Real.exp_pos _)] at hξ
  obtain ⟨h1, h2⟩ := hnear ξ (hξ.trans_le hρ1)
  exact ⟨h1, fun t ht => by rw [mem_closedBall, dist_eq_norm]; exact (h2 t ht).trans hξ.le⟩

/-- Uniform strict linearisation of the flow (the analytic core of parts (ii)–(iii)): if a
solution from `ξ₀` exists on `[0, T]`, then for every `ε > 0` there is `η > 0` such that for
all `ξ, ξ'` within `η` of `ξ₀` and all `t ∈ [0, T]`,
`‖φ(t, ξ) − φ(t, ξ') − Y(t)(ξ − ξ')‖ ≤ ε‖ξ − ξ'‖`, where `Y` solves the variational equation
along `φ(·, ξ₀)`. Proof: the remainder `r(t)` satisfies `r(0) = 0` and
`‖ṙ‖ ≤ ‖DG(φ(t, ξ₀))‖ ‖r‖ + ε'‖φ(t, ξ) − φ(t, ξ')‖` on a thin tube where `DG` varies by at
most `ε'` (uniform continuity on a compact tube), and Grönwall. -/
theorem flow_strict_estimate {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∀ ε > 0, ∃ η > 0, ∀ ξ ∈ ball ξ₀ η, ∀ ξ' ∈ ball ξ₀ η, ∀ t ∈ Icc 0 T,
      ‖odeFlow G T ξ t - odeFlow G T ξ' t - variationalFlow G T ξ₀ t (ξ - ξ')‖ ≤
        ε * ‖ξ - ξ'‖ := by
  intro ε hε
  obtain ⟨M, hM, hMb, hnear⟩ := flowDiff_core hG hT h₀
  have hx := odeFlow_spec h₀
  have hcx : ContinuousOn (odeFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨-, huc⟩ := flowDiff_tube hG hcx
  have hY := variational_equation hG hT h₀
  set C := Real.exp (M * T) with hCdef
  have hC : 0 < C := Real.exp_pos _
  set Γ := gronwallBound 0 M 1 T with hΓdef
  have hΓ : 0 ≤ Γ := flowDiff_gronwallBound_nonneg hM hT
  set ε' := ε / (C * Γ + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  have hkey : ε' * (C * Γ) ≤ ε := by
    have h1 : ε' * (C * Γ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  obtain ⟨ρ, hρ, hρ1, hρb⟩ := huc ε' hε'
  refine ⟨ρ / Real.exp (2 * M * T), div_pos hρ (Real.exp_pos _),
    fun ξ hξ ξ' hξ' t ht => ?_⟩
  obtain ⟨hs1, hm1⟩ := flowDiff_near_tube hρ1 hnear hξ
  obtain ⟨hs2, hm2⟩ := flowDiff_near_tube hρ1 hnear hξ'
  have hφ1 := odeFlow_spec hs1
  have hφ2 := odeFlow_spec hs2
  have hlipn := flowDiff_lipschitz_near hG hMb hM hs1 hs2
    (fun s hs => closedBall_subset_closedBall hρ1 (hm1 s hs))
    (fun s hs => closedBall_subset_closedBall hρ1 (hm2 s hs))
  have hA : ∀ s ∈ Icc 0 T, ‖fderiv ℝ G (odeFlow G T ξ₀ s)‖ ≤ M := fun s hs =>
    hMb s hs _ (mem_closedBall_self zero_le_one)
  have hr := flowDiff_gronwall (T := T)
    (w := fun s => odeFlow G T ξ s - odeFlow G T ξ' s - variationalFlow G T ξ₀ s (ξ - ξ'))
    (w' := fun s => G (odeFlow G T ξ s) - G (odeFlow G T ξ' s) -
      fderiv ℝ G (odeFlow G T ξ₀ s) (variationalFlow G T ξ₀ s (ξ - ξ')))
    (K := M) (ε := ε' * C * ‖ξ - ξ'‖) (δ := 0)
    (fun s hs => ((hφ1.2 s hs).1.sub (hφ2.2 s hs).1).sub
      (flowDiff_hasDerivWithinAt_apply (hY.2 s hs).1 (ξ - ξ')))
    (by simp [hφ1.1, hφ2.1, hY.1])
    (fun s hs => by
      set a := odeFlow G T ξ s
      set b := odeFlow G T ξ' s
      set A := fderiv ℝ G (odeFlow G T ξ₀ s)
      set r := a - b - variationalFlow G T ξ₀ s (ξ - ξ')
      have hdec : G a - G b - A (variationalFlow G T ξ₀ s (ξ - ξ')) =
          (G a - G b - A (a - b)) + A r := by
        simp only [r, map_sub]; abel
      rw [hdec]
      have h1 := flowDiff_remainder_ball hG (hρb s hs) a (hm1 s hs) b (hm2 s hs)
      have h2 : ‖A r‖ ≤ M * ‖r‖ :=
        (A.le_opNorm r).trans (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))
      have h3 : ε' * ‖a - b‖ ≤ ε' * C * ‖ξ - ξ'‖ := by
        have := mul_le_mul_of_nonneg_left (hlipn s hs) hε'.le
        linarith
      linarith [norm_add_le (G a - G b - A (a - b)) (A r)])
  have h4 := (hr t ht).trans (flowDiff_gronwallBound_le le_rfl (by positivity) hM ht.2)
  have h5 : ε' * C * ‖ξ - ξ'‖ * Γ ≤ ε * ‖ξ - ξ'‖ := by
    have := mul_le_mul_of_nonneg_right hkey (norm_nonneg (ξ - ξ'))
    linarith
  simp only [zero_mul, zero_add] at h4
  exact h4.trans h5

/-- Part (iii), strict differentiability: if a solution from `ξ₀` exists on `[0, T]`
(`G` of class `C¹`), then for every `t ∈ [0, T]` the time-`t` map `ξ ↦ φ(t, ξ)` is strictly
differentiable at `ξ₀`, with derivative `Y(t) = D_ξ φ(t, ξ₀)`, the solution of the
variational equation `Ẏ = DG(φ(t, ξ₀)) Y`, `Y(0) = I`. Supporting result for Theorems B.7,
7.19 and 7.2. -/
theorem flow_hasStrictFDerivAt {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {ξ₀ : E} (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasStrictFDerivAt (fun ξ => odeFlow G T ξ t) (variationalFlow G T ξ₀ t) ξ₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨η, hη, hest⟩ := flow_strict_estimate hG hT h₀ c hc
  filter_upwards [prod_mem_nhds (ball_mem_nhds ξ₀ hη) (ball_mem_nhds ξ₀ hη)] with p hp
  exact hest p.1 hp.1 p.2 hp.2 t ht

/-- Part (ii): the time-`t` map `ξ ↦ φ(t, ξ)` is Fréchet differentiable at every initial value
`ξ₀` with a solution on `[0, T]` (an open set, `flow_domain_isOpen`, containing a ball about
any such point, `flow_exists_nhds`), with derivative the variational solution `Y(t)`. -/
theorem flow_hasFDerivAt {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (fun ξ => odeFlow G T ξ t) (variationalFlow G T ξ₀ t) ξ₀ :=
  (flow_hasStrictFDerivAt hG hT h₀ ht).hasFDerivAt

/-- The derivative of the time-`t` map is the variational solution: `D_ξ φ(t, ξ₀) = Y(t)`. -/
theorem flow_fderiv_eq {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderiv ℝ (fun ξ => odeFlow G T ξ t) ξ₀ = variationalFlow G T ξ₀ t :=
  (flow_hasFDerivAt hG hT h₀ ht).fderiv

/-- Part (ii), uniformly in time: for every `ε > 0` there is `η > 0` with
`‖φ(t, ξ) − φ(t, ξ₀) − Y(t)(ξ − ξ₀)‖ ≤ ε‖ξ − ξ₀‖` for all `‖ξ − ξ₀‖ < η` and all
`t ∈ [0, T]`. -/
theorem flow_hasFDerivAt_uniform {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {ξ₀ : E} (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∀ ε > 0, ∃ η > 0, ∀ ξ ∈ ball ξ₀ η, ∀ t ∈ Icc 0 T,
      ‖odeFlow G T ξ t - odeFlow G T ξ₀ t - variationalFlow G T ξ₀ t (ξ - ξ₀)‖ ≤
        ε * ‖ξ - ξ₀‖ := by
  intro ε hε
  obtain ⟨η, hη, hest⟩ := flow_strict_estimate hG hT h₀ ε hε
  exact ⟨η, hη, fun ξ hξ t ht => hest ξ hξ ξ₀ (mem_ball_self hη) t ht⟩

/-- The derivative depends continuously on the initial value, uniformly in time: for every
`ε > 0` there is `η > 0` with `‖Y_ξ(t) − Y_{ξ₀}(t)‖ ≤ ε` for `‖ξ − ξ₀‖ < η`, `t ∈ [0, T]`
(Grönwall for `Y_ξ − Y_{ξ₀}`, using the uniform continuity of `DG` on a compact tube). -/
theorem variationalFlow_uniform_continuous {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ}
    (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∀ ε > 0, ∃ η > 0, ∀ ξ ∈ ball ξ₀ η, ∀ t ∈ Icc 0 T,
      ‖variationalFlow G T ξ t - variationalFlow G T ξ₀ t‖ ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, hMb, hnear⟩ := flowDiff_core hG hT h₀
  have hx := odeFlow_spec h₀
  have hcx : ContinuousOn (odeFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨-, huc⟩ := flowDiff_tube hG hcx
  have hY := variational_equation hG hT h₀
  have hcY : ContinuousOn (variationalFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hY.2 t ht).1.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcY
  set B := max B₀ 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  set Γ := gronwallBound 0 M 1 T with hΓdef
  have hΓ : 0 ≤ Γ := flowDiff_gronwallBound_nonneg hM hT
  set ε' := ε / (B * Γ + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  have hkey : ε' * (B * Γ) ≤ ε := by
    have h1 : ε' * (B * Γ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  obtain ⟨ρ, hρ, hρ1, hρb⟩ := huc ε' hε'
  refine ⟨ρ / Real.exp (2 * M * T), div_pos hρ (Real.exp_pos _), fun ξ hξ t ht => ?_⟩
  obtain ⟨hs, hm⟩ := flowDiff_near_tube hρ1 hnear hξ
  have hYξ := variational_equation hG hT hs
  have hD := flowDiff_gronwall (T := T)
    (w := fun s => variationalFlow G T ξ s - variationalFlow G T ξ₀ s)
    (w' := fun s => (fderiv ℝ G (odeFlow G T ξ s)).comp (variationalFlow G T ξ s) -
      (fderiv ℝ G (odeFlow G T ξ₀ s)).comp (variationalFlow G T ξ₀ s))
    (K := M) (ε := ε' * B) (δ := 0)
    (fun s hs => (hYξ.2 s hs).1.sub (hY.2 s hs).1)
    (by simp [hYξ.1, hY.1])
    (fun s hs => by
      set A₁ := fderiv ℝ G (odeFlow G T ξ s)
      set A₀ := fderiv ℝ G (odeFlow G T ξ₀ s)
      set Y₁ := variationalFlow G T ξ s
      set Y₀ := variationalFlow G T ξ₀ s
      have hdec : A₁.comp Y₁ - A₀.comp Y₀ = A₁.comp (Y₁ - Y₀) + (A₁ - A₀).comp Y₀ := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      rw [hdec]
      have h1 : ‖A₁‖ ≤ M := hMb s hs _ (closedBall_subset_closedBall hρ1 (hm s hs))
      have h2 : ‖A₁ - A₀‖ ≤ ε' := hρb s hs _ (hm s hs)
      have h3 : ‖Y₀‖ ≤ B := (hB₀ s hs).trans (le_max_left _ _)
      have h4 : ‖A₁.comp (Y₁ - Y₀)‖ ≤ M * ‖Y₁ - Y₀‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have h5 : ‖(A₁ - A₀).comp Y₀‖ ≤ ε' * B :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul h2 h3 (norm_nonneg _) hε'.le)
      linarith [norm_add_le (A₁.comp (Y₁ - Y₀)) ((A₁ - A₀).comp Y₀)])
  have h6 := (hD t ht).trans (flowDiff_gronwallBound_le le_rfl (by positivity) hM ht.2)
  simp only [zero_mul, zero_add] at h6
  linarith

/-- The derivative `ξ ↦ D_ξ φ(t, ξ) = Y_ξ(t)` is continuous on the (open) set of initial values
with a solution on `[0, T]`. -/
theorem flow_fderiv_continuousOn {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun ξ => fderiv ℝ (fun ζ => odeFlow G T ζ t) ξ)
      {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} := by
  have hcont : ContinuousOn (fun ξ => variationalFlow G T ξ t)
      {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} := by
    intro ξ₁ hξ₁
    refine (Metric.continuousAt_iff.2 fun ε hε => ?_).continuousWithinAt
    obtain ⟨η, hη, hc⟩ := variationalFlow_uniform_continuous hG hT hξ₁ (ε / 2) (half_pos hε)
    exact ⟨η, hη, fun {ξ} hξ => by
      rw [dist_eq_norm]; exact (hc ξ hξ t ht).trans_lt (half_lt_self hε)⟩
  exact hcont.congr fun ξ hξ => flow_fderiv_eq hG hT hξ ht

/-- Part (iii): the time-`t` map `ξ ↦ φ(t, ξ)` is of class `C¹` near every initial value with
a solution on `[0, T]`. -/
theorem flow_contDiffAt_one {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffAt ℝ 1 (fun ξ => odeFlow G T ξ t) ξ₀ := by
  rw [contDiffAt_one_iff]
  refine ⟨fun ξ => fderiv ℝ (fun ζ => odeFlow G T ζ t) ξ,
    {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x},
    (flow_domain_isOpen hG hT).mem_nhds h₀, flow_fderiv_continuousOn hG hT ht,
    fun ξ hξ => (flow_hasFDerivAt hG hT hξ ht).differentiableAt.hasFDerivAt⟩

/-- Part (iii) on the whole domain: the time-`t` map is `C¹` on the open set of initial values
with a solution on `[0, T]`. -/
theorem flow_contDiffOn_one {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ 1 (fun ξ => odeFlow G T ξ t)
      {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} :=
  fun _ hξ => (flow_contDiffAt_one hG hT hξ ht).contDiffWithinAt

end FlowDifferentiability

section FlowDifferentiabilityInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Non-vacuity: for the linear field `G(x) = c x`, `t ↦ e^{ct} ξ` solves `ẋ = G(x)`,
`x(0) = ξ` on every `[0, T]`. -/
theorem flow_linear_solution (c T : ℝ) (ξ : E) :
    IsIVPSolutionOn (fun z _ => c • z) univ ξ 0 (Icc 0 T) (fun t => Real.exp (c * t) • ξ) := by
  refine ⟨by simp, fun t _ => ⟨?_, mem_univ _⟩⟩
  have h := ((hasDerivAt_id t).const_mul c).exp.smul_const ξ
  simp only [id_eq, mul_one] at h
  convert h.hasDerivWithinAt using 1
  change c • (Real.exp (c * t) • ξ) = (Real.exp (c * t) * c) • ξ
  rw [smul_smul, mul_comm]

/-- Non-vacuity check of the derivative: for `G(x) = c x` the flow derivative is
`D_ξ φ(t, ξ₀) = e^{ct} I` (the variational solution), as the explicit flow `e^{ct} ξ` says. -/
theorem flow_linear_fderiv [FiniteDimensional ℝ E] (c : ℝ) {T : ℝ} (hT : 0 ≤ T) (ξ₀ : E)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderiv ℝ (fun ξ => odeFlow (fun z : E => c • z) T ξ t) ξ₀ =
      Real.exp (c * t) • ContinuousLinearMap.id ℝ E := by
  have hG : ContDiff ℝ 1 (fun z : E => c • z) := contDiff_id.const_smul c
  have h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => c • z) univ ξ₀ 0 (Icc 0 T) x :=
    ⟨_, flow_linear_solution c T ξ₀⟩
  rw [flow_fderiv_eq hG hT h₀ ht]
  refine variationalFlow_eqOn hG hT h₀
    (Y := fun s => Real.exp (c * s) • ContinuousLinearMap.id ℝ E)
    ⟨by simp, fun s _ => ⟨?_, mem_univ _⟩⟩ ht
  have hd : fderiv ℝ (fun z : E => c • z) (odeFlow (fun z : E => c • z) T ξ₀ s) =
      c • ContinuousLinearMap.id ℝ E := ((hasFDerivAt_id _).const_smul c).fderiv
  simp only [variationalField, hd]
  have h := ((hasDerivAt_id s).const_mul c).exp.smul_const (ContinuousLinearMap.id ℝ E)
  simp only [id_eq, mul_one] at h
  convert h.hasDerivWithinAt using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, mul_comm]

end FlowDifferentiabilityInstances

section FlowDifferentiabilityBook

/-- Acemoglu, system (B.20), MS p. 1170, `ẋ = G(x)` with `G : ℝⁿ → ℝⁿ` continuously
differentiable (the book's standing hypothesis in §B.4). Differentiable dependence on the
initial condition, a supporting result for Theorem B.7 (Grobman–Hartman), Theorem 7.19 (stable
manifold) and Theorem 7.2 (maximum principle), which the book uses without proof: if the
solution from `ξ₀` exists on `[0, T]`, nearby initial values have solutions on `[0, T]`, and for
each `t ∈ [0, T]` the time-`t` map is strictly differentiable at `ξ₀` with derivative the
solution of the variational equation, and `C¹` near `ξ₀`. -/
theorem equation_B_20_flow_differentiable {n : ℕ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : Fin n → ℝ}
    (h₀ : ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    (∃ δ > 0, ∀ ξ ∈ ball ξ₀ δ,
      ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
    ∀ t ∈ Icc 0 T,
      HasStrictFDerivAt (fun ξ => odeFlow G T ξ t) (variationalFlow G T ξ₀ t) ξ₀ ∧
      ContDiffAt ℝ 1 (fun ξ => odeFlow G T ξ t) ξ₀ := by
  obtain ⟨δ, hδ, _C, hδb⟩ := flow_exists_nhds hG hT h₀
  exact ⟨⟨δ, hδ, fun ξ hξ => (hδb ξ hξ).1⟩, fun t ht =>
    ⟨flow_hasStrictFDerivAt hG hT h₀ ht, flow_contDiffAt_one hG hT h₀ ht⟩⟩

end FlowDifferentiabilityBook

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Solutions on all of a compact interval (Acemoglu, Theorems B.9 and B.11 on a subset `X`)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.6, MS pp. 1173–1174. As
printed (a Lipschitz condition on `X × D` for any subset `X`), Theorems B.9 and B.11 are false,
because the solution can leave `X` (`theorem_B_9_printed_false`, `theorem_B_11_printed_false`).
`theorem_B_9` and `theorem_B_11` take `X` to be the whole space. Here `X` is a proper subset and
the solution is shown to stay in it.

* `peano_global_of_bounded`: a bounded continuous field on `E × [a, b]` (finite-dimensional `E`)
  has a solution on all of `[a, b]` through every point (Peano, no Lipschitz condition).
* `peano_exists_of_apriori`: `X` open, `g` continuous on `X × [a, b]`, and every solution in `X`
  on a subinterval stays in one compact `K ⊆ X`; then a solution exists on all of `[a, b]`.
* `theorem_B_9_open`, `theorem_B_11_open`: with the Lipschitz condition on `X × D`, `X` open, a
  solution on all of `D` staying in `X` exists **if and only if** there is such a compact `K`,
  and it is then unique.
* `theorem_B_9_invariant_interval`: `X = [l, u]`, `D = [0, b]`, `g(l, t) ≥ 0 ≥ g(u, t)`: the
  hypothesis can be read off from the field.
* Instances: the logistic field `x(1 − x)` on `X = (1/4, 3)` and on the corresponding open box
  in `ℝⁿ` (`theorem_B_9_open_logistic`, `theorem_B_11_open_logistic`), and on `X = [1/2, 2]`
  (`theorem_B_9_invariant_interval_logistic`).
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section PeanoGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Peano's theorem on a whole compact interval (finite-dimensional `E`): if `g` is continuous
and bounded on `E × [a, b]`, a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` exists on all of
`[a, b]`, for every `x₀` and every `t₀ ∈ [a, b]`. -/
theorem peano_global_of_bounded [FiniteDimensional ℝ E] {g : E → ℝ → E} {a b t₀ M : ℝ}
    (x₀ : E) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hM : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M) :
    ∃ x : ℝ → E, IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set L : ℝ := max M 0 + 1 with hLdef
  have hL : 0 < L := by
    have := le_max_right M 0
    linarith
  set ρ : ℝ := L * (b - a) + 1 with hρdef
  have hρ : 0 < ρ := by
    have := mul_nonneg hL.le (sub_nonneg.2 hab)
    linarith
  have hwin : b - a ≤ ρ / L := by
    rw [le_div_iff₀ hL]
    linarith
  have hlo : max a (t₀ - ρ / L) = a := max_eq_left (by linarith [ht₀.2])
  have hhi : min b (t₀ + ρ / L) = b := min_eq_left (by linarith [ht₀.1])
  set C := closedBall x₀ ρ ×ˢ Icc a b with hCdef
  have hC : IsCompact C := (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  have hCconv : Convex ℝ C := (convex_closedBall x₀ ρ).prod (convex_Icc a b)
  -- a continuous extension of `g` to `E × ℝ`
  set G : E × ℝ → E := fun p => g p.1 (max a (min b p.2)) with hGdef
  have hGc : Continuous G := hg.comp_continuous
    (continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd)))
    fun p => ⟨mem_univ _, le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGeq : ∀ y, ∀ t ∈ Icc a b, G (y, t) = g y t := fun y t ht => by
    simp only [hGdef, min_eq_right ht.2, max_eq_right ht.1]
  have happrox : ∀ n : ℕ, ∃ H : E × ℝ → E, ContDiff ℝ 1 H ∧
      ∀ p ∈ C, ‖H p - G p‖ ≤ 1 / ((n : ℝ) + 1) := fun n =>
    peano_smooth_approx hGc hC (by positivity)
  choose H hHc hHG using happrox
  have hHbd : ∀ n, ∀ x ∈ closedBall x₀ ρ, ∀ t ∈ Icc a b, ‖H n (x, t)‖ ≤ L := by
    intro n x hx t ht
    have h1 := hHG n (x, t) ⟨hx, ht⟩
    have h2 := hM x t ht
    rw [hGeq x t ht] at h1
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h4 := norm_sub_norm_le (H n (x, t)) (g x t)
    have h5 := le_max_left M 0
    linarith
  have hHlip : ∀ n, ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith K (fun x => H n (x, t)) (closedBall x₀ ρ) := by
    intro n
    obtain ⟨K, hK⟩ := (hHc n).contDiffOn.exists_lipschitzOnWith one_ne_zero hCconv hC
    exact ⟨K * 1, fun t ht =>
      hK.comp (LipschitzWith.prodMk_right t).lipschitzOnWith fun x hx => ⟨hx, ht⟩⟩
  choose K hK using hHlip
  have hsol : ∀ n, ∃ x : ℝ → E, IsIVPSolutionOn (fun x t => H n (x, t)) (closedBall x₀ ρ) x₀ t₀
      (Icc a b) x := fun n => by
    have := peano_picard_window _ ht₀ hρ hL (hHc n).continuous.continuousOn (hK n) (hHbd n)
    rwa [hlo, hhi] at this
  choose x hx using hsol
  have hmemx : ∀ n, ∀ t ∈ Icc a b, x n t ∈ closedBall x₀ ρ := fun n t ht => ((hx n).2 t ht).2
  have hlipx : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖x n t - x n s‖ ≤ L * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_Icc a b) (fun t ht => ((hx n).2 t ht).1)
      (fun t ht => hHbd n _ (hmemx n t ht) t ht)
  have hxcont : ∀ n, ContinuousOn (x n) (Icc a b) := fun n t ht =>
    ((hx n).2 t ht).1.continuousWithinAt
  obtain ⟨φ, hφ, y, hymem, hylip, hconv⟩ :=
    odeCompact_exists_tendstoUniformlyOn (isCompact_closedBall x₀ ρ) hL.le hlipx hmemx
  have hycont : ContinuousOn y (Icc a b) := odeCompact_continuousOn_of_le hL.le hylip
  have hgI : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (closedBall x₀ ρ ×ˢ Icc a b) :=
    hg.mono (prod_mono (subset_univ _) subset_rfl)
  have happ : ∀ n, ∀ t ∈ Icc a b,
      ‖x n t - x₀ - ∫ r in t₀..t, g (x n r) r‖ ≤ 1 / ((n : ℝ) + 1) * |t - t₀| := by
    intro n t ht
    have hη : ∀ t ∈ Icc a b, ‖H n (x n t, t) - g (x n t) t‖ ≤ 1 / ((n : ℝ) + 1) :=
      fun t ht => by
        have := hHG n (x n t, t) ⟨hmemx n t ht, ht⟩
        rwa [hGeq _ t ht] at this
    have := odeCompact_norm_sub_integral_le ht₀ hgI (hmemx n) (fun t ht => ((hx n).2 t ht).1)
      hη t ht
    rwa [(hx n).1] at this
  have hyeq : ∀ t ∈ Icc a b, y t = x₀ + ∫ r in t₀..t, g (y r) r := by
    intro t ht
    have hI := odeCompact_tendsto_integral (isCompact_closedBall x₀ ρ) hgI ht₀
      (u := fun n => x (φ n)) (fun n => hxcont (φ n)) hycont (fun n => hmemx (φ n)) hymem hconv
      (s := fun _ => t) (fun _ => ht) tendsto_const_nhds
    have hA := ((hconv.tendsto_at ht).sub (tendsto_const_nhds (x := x₀))).sub hI
    have hb : Tendsto (fun n => 1 / ((φ n : ℝ) + 1) * |t - t₀|) atTop (𝓝 0) := by
      simpa using
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul_const |t - t₀|)
    have hle := le_of_tendsto_of_tendsto' hA.norm hb fun n => happ (φ n) t ht
    have h0 : y t - x₀ - ∫ r in t₀..t, g (y r) r = 0 := norm_le_zero_iff.1 hle
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  exact ⟨y, odeCompact_isIVPSolutionOn ht₀ hgI hycont hymem (subset_univ _) hyeq⟩

/-- A solution on a set of times restricts to a solution on any subset of times. -/
theorem peanoGlobal_restrict {g : E → ℝ → E} {X : Set E} {x₀ : E} {t₀ : ℝ} {I J : Set ℝ}
    {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ I x) (hJ : J ⊆ I) :
    IsIVPSolutionOn g X x₀ t₀ J x :=
  ⟨hx.1, fun t ht => ⟨(hx.2 t (hJ ht)).1.mono hJ, (hx.2 t (hJ ht)).2⟩⟩

/-- Existence on all of `[a, b]` from an a-priori compact set (finite-dimensional `E`, no
Lipschitz condition): let `X` be open, `g` continuous on `X × [a, b]`, `K ⊆ X` compact with
`x₀ ∈ K`, and suppose every solution of `ẋ = g(x, t)`, `x(t₀) = x₀` in `X` on a subinterval
`[c, d] ∋ t₀` of `[a, b]` stays in `K`. Then a solution exists on all of `[a, b]`, in `K`. -/
theorem peano_exists_of_apriori [FiniteDimensional ℝ E] {g : E → ℝ → E} {X K : Set E}
    {a b t₀ : ℝ} {x₀ : E} (hX : IsOpen X) (hK : IsCompact K) (hKX : K ⊆ X) (hx₀ : x₀ ∈ K)
    (ht₀ : t₀ ∈ Icc a b) (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hapr : ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K) :
    ∃ x : ℝ → E, IsIVPSolutionOn g K x₀ t₀ (Icc a b) x := by
  obtain ⟨η, hη, hηX⟩ := hK.exists_cthickening_subset_open hX hKX
  have hthick : ∀ y, infDist y K ≤ η → y ∈ cthickening η K := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := hK.exists_infDist_eq_dist ⟨x₀, hx₀⟩ y
    exact mem_cthickening_of_dist_le y z η K hz (hyz ▸ hy)
  -- the field cut off outside a compact neighbourhood of `K`
  set φ : E → ℝ := fun y => max 0 (min 1 (2 - 2 / η * infDist y K)) with hφdef
  have hφc : Continuous φ := continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K))))
  have hφ1 : ∀ y, φ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
  have hφout : ∀ y, η ≤ infDist y K → φ y = 0 := fun y hy => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    have : 2 / η * η ≤ 2 / η * infDist y K := mul_le_mul_of_nonneg_left hy (by positivity)
    rw [div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have hφin : ∀ y, infDist y K ≤ η / 2 → φ y = 1 := fun y hy => by
    have : 2 / η * infDist y K ≤ 2 / η * (η / 2) := mul_le_mul_of_nonneg_left hy (by positivity)
    have h2 : 2 / η * (η / 2) = 1 := by field_simp
    simp only [hφdef]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  obtain ⟨M, hM⟩ := (hK.cthickening.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (prod_mono hηX subset_rfl))
  set G : E → ℝ → E := fun y t => φ y • g y t with hGdef
  have hGc : ContinuousOn (fun p : E × ℝ => G p.1 p.2) (univ ×ˢ Icc a b) := by
    rintro ⟨y, t⟩ ⟨-, ht⟩
    rcases le_or_gt (infDist y K) η with hy | hy
    · have hyX : y ∈ X := hηX (hthick y hy)
      have hgy : ContinuousWithinAt (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b) (y, t) := by
        refine (hg (y, t) ⟨hyX, ht⟩).mono_of_mem_nhdsWithin ?_
        refine mem_nhdsWithin.2 ⟨X ×ˢ univ, hX.prod isOpen_univ, ⟨hyX, mem_univ _⟩, ?_⟩
        rintro p ⟨hp, hp'⟩
        exact ⟨hp.1, hp'.2⟩
      exact (hφc.comp continuous_fst).continuousWithinAt.smul hgy
    · have hev : (fun p : E × ℝ => G p.1 p.2) =ᶠ[𝓝 (y, t)] fun _ => 0 := by
        have hopen : IsOpen {p : E × ℝ | η < infDist p.1 K} :=
          isOpen_lt continuous_const ((continuous_infDist_pt K).comp continuous_fst)
        filter_upwards [hopen.mem_nhds hy] with p hp
        simp only [hGdef, hφout p.1 (le_of_lt hp), zero_smul]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hGM : ∀ y, ∀ t ∈ Icc a b, ‖G y t‖ ≤ max M 0 := fun y t ht => by
    rcases le_or_gt (infDist y K) η with hy | hy
    · have h1 := hM (y, t) ⟨hthick y hy, ht⟩
      rw [hGdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 y)).trans (h1.trans (le_max_left _ _))
    · simp only [hGdef, hφout y hy.le, zero_smul, norm_zero]
      exact le_max_right _ _
  obtain ⟨z, hz⟩ := peano_global_of_bounded x₀ ht₀ hGc hGM
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz.2 t ht).1.continuousWithinAt
  have hKc : ∀ y ∈ K, infDist y K = 0 := fun y hy => infDist_zero_of_mem hy
  -- while `z` is near `K` it solves the original problem
  have hzsol : ∀ c d, Icc c d ⊆ Icc a b → (∀ t ∈ Icc c d, infDist (z t) K ≤ η / 2) →
      IsIVPSolutionOn g X x₀ t₀ (Icc c d) z := by
    intro c d hcd hnear
    refine ⟨hz.1, fun t ht => ⟨?_, hηX (hthick _ (by linarith [hnear t ht]))⟩⟩
    have := (hz.2 t (hcd ht)).1.mono hcd
    simpa only [hGdef, hφin _ (hnear t ht), one_smul] using this
  have hnear : ∀ t ∈ Icc a b, infDist (z t) K ≤ η / 2 := by
    intro t ht
    by_contra hcon
    obtain ⟨e, he', hεe, hle⟩ := kamke_exists_exit (h := fun r => infDist (z r) K) ht₀ ht
      ((continuous_infDist_pt K).comp_continuousOn hzc)
      (by simpa only [hz.1, hKc x₀ hx₀] using half_pos hη) (not_le.1 hcon).le
    have he : e ∈ Icc a b := uIcc_subset_Icc ht₀ ht he'
    have hseg : Icc (min t₀ e) (max t₀ e) ⊆ Icc a b := by
      rw [Icc_min_max]
      exact uIcc_subset_Icc ht₀ he
    have hs := hzsol _ _ hseg fun r hr => hle r (by rwa [← Icc_min_max])
    have hzK := hapr _ _ (by rw [Icc_min_max]; exact left_mem_uIcc) hseg z hs e
      (by rw [Icc_min_max]; exact right_mem_uIcc)
    rw [hKc _ hzK] at hεe
    linarith
  have hs := hzsol a b subset_rfl hnear
  exact ⟨z, hz.1, fun t ht => ⟨(hs.2 t ht).1, hapr a b ht₀ subset_rfl z hs t ht⟩⟩

/-- Existence and uniqueness on a compact interval for an open state set `X` (finite-dimensional
`E`, `g` continuous and Lipschitz in `x` on `X × [a, b]`): a solution on all of `[a, b]` staying
in `X` exists if and only if some compact `K ⊆ X` contains `x₀` and every solution in `X` on a
subinterval; and such a solution is unique. -/
theorem peanoGlobal_open_iff [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ : ℝ} {x₀ : E} (hX : IsOpen X) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hlip : ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ Icc a b, ‖g x t - g x' t‖ ≤ L * ‖x - x'‖) :
    (∃ x : ℝ → E, IsIVPSolutionOn g X x₀ t₀ (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ t₀ (Icc a b) y → EqOn x y (Icc a b)) ↔
    ∃ K ⊆ X, IsCompact K ∧ x₀ ∈ K ∧ ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K := by
  obtain ⟨L, hL⟩ := existUniq_lipschitzOnWith_of_bound hlip
  constructor
  · rintro ⟨x, hx, -⟩
    refine ⟨x '' Icc a b, ?_, ?_, ⟨t₀, ht₀, hx.1⟩, fun c d hcd hsub y hy t ht => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hx.2 t ht).2
    · exact isCompact_Icc.image_of_continuousOn fun t ht => (hx.2 t ht).1.continuousWithinAt
    · rw [existUniq_eqOn hcd (fun s hs => hL s (hsub hs)) hy (peanoGlobal_restrict hx hsub) ht]
      exact mem_image_of_mem x (hsub ht)
  · rintro ⟨K, hKX, hK, hx₀, hapr⟩
    obtain ⟨x, hx⟩ := peano_exists_of_apriori hX hK hKX hx₀ ht₀ hg hapr
    exact ⟨x, existUniq_isIVPSolutionOn_mono hx hKX, fun y hy =>
      existUniq_eqOn ht₀ hL (existUniq_isIVPSolutionOn_mono hx hKX) hy⟩

/-- A lower barrier: if `z(c) ≥ l` and `ż(t) ≥ 0` whenever `z(t) ≤ l`, then `z ≥ l` on
`[c, d]`. -/
theorem peanoGlobal_lower_barrier {z v : ℝ → ℝ} {c d l : ℝ}
    (hz : ∀ t ∈ Icc c d, HasDerivWithinAt z (v t) (Icc c d) t) (h0 : l ≤ z c)
    (hv : ∀ t ∈ Icc c d, z t ≤ l → 0 ≤ v t) : ∀ t ∈ Icc c d, l ≤ z t := by
  intro t₁ ht₁
  by_contra hcon
  have hlt : z t₁ < l := not_le.1 hcon
  have hzc : ContinuousOn z (Icc c d) := fun t ht => (hz t ht).continuousWithinAt
  have hsub : Icc c t₁ ⊆ Icc c d := Icc_subset_Icc_right ht₁.2
  have hS : IsCompact (Icc c t₁ ∩ z ⁻¹' Ici l) := isCompact_Icc.of_isClosed_subset
    ((hzc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, ⟨hs, hsl⟩, hmax⟩ := hS.exists_isMaxOn ⟨c, ⟨le_rfl, ht₁.1⟩, h0⟩ continuousOn_id
  have hbelow : ∀ r ∈ Ioo s t₁, z r ≤ l := fun r hr => by
    by_contra h'
    have hr' : r ∈ Icc c t₁ := ⟨hs.1.trans hr.1.le, hr.2.le⟩
    have : r ≤ s := hmax ⟨hr', (not_le.1 h').le⟩
    linarith [hr.1]
  have hsub' : Icc s t₁ ⊆ Icc c d := (Icc_subset_Icc_left hs.1).trans hsub
  have hmono : MonotoneOn z (Icc s t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc s t₁) (hzc.mono hsub')
      (fun t ht => (hz t (hsub' (interior_subset ht))).mono (interior_subset.trans hsub'))
      (fun t ht => hv t (hsub' (interior_subset ht)) ?_)
    rw [interior_Icc] at ht
    exact hbelow t ht
  have := hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
  have h3 : l ≤ z s := hsl
  linarith

/-- An upper barrier: if `z(c) ≤ u` and `ż(t) ≤ 0` whenever `z(t) ≥ u`, then `z ≤ u` on
`[c, d]`. -/
theorem peanoGlobal_upper_barrier {z v : ℝ → ℝ} {c d u : ℝ}
    (hz : ∀ t ∈ Icc c d, HasDerivWithinAt z (v t) (Icc c d) t) (h0 : z c ≤ u)
    (hv : ∀ t ∈ Icc c d, u ≤ z t → v t ≤ 0) : ∀ t ∈ Icc c d, z t ≤ u := fun t ht => by
  have := peanoGlobal_lower_barrier (z := fun s => -z s) (v := fun s => -v s) (l := -u)
    (fun s hs => (hz s hs).neg) (neg_le_neg h0)
    (fun s hs h => neg_nonneg.2 (hv s hs (neg_le_neg_iff.1 h))) t ht
  exact neg_le_neg_iff.1 this

end PeanoGlobal

section CompactIntervalBook

/-- Acemoglu, Theorem B.9 (Existence and Uniqueness on Compact Sets I), MS p. 1173, for an open
state set `X ⊆ ℝ`, with the missing hypothesis made explicit: `g` continuous on `X × D` and
Lipschitz there (Definition B.1), `D = [a, b] ∋ 0`. A solution on all of `D` staying in `X`,
unique among such solutions, exists if and only if the solutions through `(x₀, 0)` on
subintervals of `D` all stay in one compact `K ⊆ X`. (Without this the printed statement is
false: `theorem_B_9_printed_false`.) -/
theorem theorem_B_9_open (g : ℝ → ℝ → ℝ) {X : Set ℝ} {a b x₀ : ℝ} (hX : IsOpen X)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hlip : definition_B_1 g X (Icc a b)) :
    (∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ 0 (Icc a b) y → EqOn x y (Icc a b)) ↔
    ∃ K ⊆ X, IsCompact K ∧ x₀ ∈ K ∧ ∀ c d, 0 ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → ℝ,
      IsIVPSolutionOn g X x₀ 0 (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K :=
  peanoGlobal_open_iff hX h0 hcont (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)

/-- Acemoglu, Theorem B.11 (Existence and Uniqueness on Compact Sets II), MS p. 1174, for an
open state set `X ⊆ ℝⁿ`: as `theorem_B_9_open`, for systems (Definition B.2). -/
theorem theorem_B_11_open {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {X : Set (Fin n → ℝ)}
    {a b : ℝ} {x₀ : Fin n → ℝ} (hX : IsOpen X) (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ Icc a b))
    (hlip : definition_B_2 G X (Icc a b)) :
    (∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn G X x₀ 0 (Icc a b) y → EqOn x y (Icc a b)) ↔
    ∃ K ⊆ X, IsCompact K ∧ x₀ ∈ K ∧ ∀ c d, 0 ∈ Icc c d → Icc c d ⊆ Icc a b →
      ∀ y : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K :=
  peanoGlobal_open_iff hX h0 hcont hlip

/-- Acemoglu, Theorem B.9, MS p. 1173, for the proper compact subset `X = [l, u]` and
`D = [0, b]`, when the field does not point out of `X`: `g(l, t) ≥ 0` and `g(u, t) ≤ 0`. With
`g` continuous and Lipschitz (Definition B.1) on `X × D`, a unique solution exists on all of `D`
with values in `X`. -/
theorem theorem_B_9_invariant_interval (g : ℝ → ℝ → ℝ) {l u b x₀ : ℝ} (hb : 0 ≤ b)
    (hx₀ : x₀ ∈ Icc l u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc l u ×ˢ Icc 0 b))
    (hlip : definition_B_1 g (Icc l u) (Icc 0 b)) (hl : ∀ t ∈ Icc 0 b, 0 ≤ g l t)
    (hu : ∀ t ∈ Icc 0 b, g u t ≤ 0) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn g (Icc l u) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn g (Icc l u) x₀ 0 (Icc 0 b) y → EqOn x y (Icc 0 b) := by
  have hlu : l ≤ u := hx₀.1.trans hx₀.2
  have hclamp : ∀ y, max l (min u y) ∈ Icc l u := fun y =>
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hGc : ContinuousOn (fun p : ℝ × ℝ => g (max l (min u p.1)) p.2) (univ ×ˢ Icc 0 b) :=
    hcont.comp ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
      continuous_snd).continuousOn fun p hp => ⟨hclamp p.1, hp.2⟩
  obtain ⟨z, hz⟩ := peano_global_of_bounded (g := fun y t => g (max l (min u y)) t) x₀
    (⟨le_rfl, hb⟩ : (0 : ℝ) ∈ Icc 0 b) hGc (fun y t ht => hM (max l (min u y), t) ⟨hclamp y, ht⟩)
  have hzl := peanoGlobal_lower_barrier (fun t ht => (hz.2 t ht).1) (hz.1 ▸ hx₀.1)
    fun t ht h => by
      beta_reduce
      rw [max_eq_left ((min_le_right _ _).trans h)]
      exact hl t ht
  have hzu := peanoGlobal_upper_barrier (fun t ht => (hz.2 t ht).1) (hz.1 ▸ hx₀.2)
    fun t ht h => by
      beta_reduce
      rw [min_eq_left h, max_eq_right hlu]
      exact hu t ht
  have hsol : IsIVPSolutionOn g (Icc l u) x₀ 0 (Icc 0 b) z := by
    refine ⟨hz.1, fun t ht => ⟨?_, hzl t ht, hzu t ht⟩⟩
    have := (hz.2 t ht).1
    beta_reduce at this
    rwa [min_eq_right (hzu t ht), max_eq_right (hzl t ht)] at this
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound (g := g) (X := Icc l u) (D := Icc 0 b)
    (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
  exact ⟨z, hsol, fun y hy => existUniq_eqOn ⟨le_rfl, hb⟩ hK hsol hy⟩

/-- The logistic field `x(1 − x)` is Lipschitz on `[1/4, 3]` with constant `5`. -/
theorem peanoGlobal_logistic_lipschitz {x y : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 3)
    (hy : y ∈ Icc (1 / 4 : ℝ) 3) : |x * (1 - x) - y * (1 - y)| ≤ 5 * |x - y| := by
  rw [show x * (1 - x) - y * (1 - y) = (1 - x - y) * (x - y) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- Solutions of `ż = z(1 − z)` starting in `[1/2, 2]` that stay in `(1/4, 3)` stay in
`[1/2, 2]`. -/
theorem peanoGlobal_logistic_apriori {z : ℝ → ℝ} {d : ℝ} (h0 : z 0 ∈ Icc (1 / 2 : ℝ) 2)
    (hz : ∀ t ∈ Icc 0 d, HasDerivWithinAt z (z t * (1 - z t)) (Icc 0 d) t)
    (hX : ∀ t ∈ Icc 0 d, z t ∈ Ioo (1 / 4 : ℝ) 3) : ∀ t ∈ Icc 0 d, z t ∈ Icc (1 / 2 : ℝ) 2 :=
  fun t ht => ⟨peanoGlobal_lower_barrier hz h0.1
    (fun s hs h => mul_nonneg (by linarith [(hX s hs).1]) (by linarith)) t ht,
    peanoGlobal_upper_barrier hz h0.2
    (fun s _ h => mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) t ht⟩

/-- `theorem_B_11_open` applied with a proper open subset `X ⊂ ℝⁿ`: the logistic system
`ẋᵢ = xᵢ(1 − xᵢ)` on the box `X = {x | 1/4 < xᵢ < 3}` with `x₀ ∈ [1/2, 2]ⁿ` has, for every
`b ≥ 0`, a unique solution on `[0, b]` staying in `X`. -/
theorem theorem_B_11_open_logistic {n : ℕ} {b : ℝ} (hb : 0 ≤ b) {x₀ : Fin n → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn (fun x _ i => x i * (1 - x i))
        (univ.pi fun _ => Ioo (1 / 4 : ℝ) 3) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn (fun x _ i => x i * (1 - x i))
        (univ.pi fun _ => Ioo (1 / 4 : ℝ) 3) x₀ 0 (Icc 0 b) y → EqOn x y (Icc 0 b) := by
  refine (theorem_B_11_open (fun x _ i => x i * (1 - x i))
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) ⟨le_rfl, hb⟩
    (Continuous.continuousOn (by fun_prop)) ⟨5, fun x hx y hy t _ => ?_⟩).2
    ⟨univ.pi fun _ => Icc (1 / 2 : ℝ) 2, ?_, isCompact_univ_pi fun _ => isCompact_Icc,
      fun i _ => hx₀ i, fun c d hcd hsub y hy t ht i _ => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (peanoGlobal_logistic_lipschitz (Ioo_subset_Icc_self (hx i (mem_univ i)))
      (Ioo_subset_Icc_self (hy i (mem_univ i)))).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (by norm_num)
  · exact pi_mono fun i _ x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
    subst hc
    refine peanoGlobal_logistic_apriori (z := fun s => y s i) (by rw [hy.1]; exact hx₀ i)
      (fun s hs => (hasDerivWithinAt_pi.1 (hy.2 s hs).1) i)
      (fun s hs => (hy.2 s hs).2 i (mem_univ i)) t ht

/-- `theorem_B_9_open` applied with a proper open subset: the logistic equation
`ẋ = x(1 − x)`, `X = (1/4, 3)`, `x₀ ∈ [1/2, 2]`, has for every `b ≥ 0` a unique solution on
`[0, b]` staying in `X`. -/
theorem theorem_B_9_open_logistic {b x₀ : ℝ} (hb : 0 ≤ b) (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Ioo (1 / 4) 3) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Ioo (1 / 4) 3) x₀ 0 (Icc 0 b) y →
        EqOn x y (Icc 0 b) := by
  refine (theorem_B_9_open (fun x _ => x * (1 - x)) isOpen_Ioo ⟨le_rfl, hb⟩
    (Continuous.continuousOn (by fun_prop)) ⟨5, fun x hx y hy t _ =>
      peanoGlobal_logistic_lipschitz (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)⟩).2
    ⟨Icc (1 / 2) 2, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isCompact_Icc, hx₀,
      fun c d hcd hsub y hy t ht => ?_⟩
  have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
  subst hc
  exact peanoGlobal_logistic_apriori (by rw [hy.1]; exact hx₀) (fun s hs => (hy.2 s hs).1)
    (fun s hs => (hy.2 s hs).2) t ht

/-- `theorem_B_9_invariant_interval` applied: the logistic equation on `X = [1/2, 2]`. -/
theorem theorem_B_9_invariant_interval_logistic {b x₀ : ℝ} (hb : 0 ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Icc (1 / 2) 2) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Icc (1 / 2) 2) x₀ 0 (Icc 0 b) y →
        EqOn x y (Icc 0 b) := by
  have hsub : Icc (1 / 2 : ℝ) 2 ⊆ Icc (1 / 4) 3 := Icc_subset_Icc (by norm_num) (by norm_num)
  exact theorem_B_9_invariant_interval (fun x _ => x * (1 - x)) hb hx₀
    (Continuous.continuousOn (by fun_prop))
    ⟨5, fun x hx y hy t _ => peanoGlobal_logistic_lipschitz (hsub hx) (hsub hy)⟩
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)

end CompactIntervalBook

end Acemoglu.DifferentialEquations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Kamke's theorem on an open state set (Acemoglu, Theorem B.13 on `X × D`)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.7, MS pp. 1174–1175. The book
states Theorem B.13 (continuous dependence on `g` and on the initial value) for `g` on `X × D`
with a state set `X`. `theorem_B_13_kamke` proves it, under uniqueness of the unperturbed
solution, for `X` the whole space. Here `X` is open, `g` is continuous on `X × D` only and the
unperturbed solution `x` on `[a, b] ⊆ D` lies in `X`.

* Hypothesis `KamkeUniquenessOn g X x₀ t₀ a b x`: every solution **in `X`** on a subinterval of
  `[a, b]` containing `t₀` agrees there with `x`; for `X` the whole space it is
  `KamkeUniqueness` (`kamkeUniquenessOn_univ_iff`). It holds for `g` Lipschitz on `X × [a, b]`
  (`kamkeUniquenessOn_of_lipschitz`).
* `kamkeOpen_norm_sub_lt`: if the tube of radius `ρ` about `x` lies in `X`, there is `δ > 0` such
  that every solution of a perturbed problem, on any interval `J ∋ t₀` inside `[a, b]`, stays
  strictly inside the tube. The perturbed field need only be `δ`-close to `g` on the tube; it may
  be discontinuous, and the solution is not assumed to stay in `X`.
* `kamkeOpen_exists`: if the perturbed field is also continuous on the tube, the perturbed problem
  has a solution on all of `[a, b]` (Peano for the field retracted onto the tube).
* `kamkeOpen_continuous_dependence`: both together, for every `ε > 0`.
* Book forms: `theorem_B_13_kamke_open` (scalar), `theorem_B_13_kamke_open_system` (`ℝⁿ`).
* Instance: `theorem_B_13_kamke_open_singular`, `ẋ = (√x⁻ − √x⁺) / (1 − x²)` on `X = (−1, 1)`,
  `x(0) = 0`: not Lipschitz on `X × D`, and without a continuous extension to `ℝ`.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section KamkeOpenDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kamke's uniqueness hypothesis relative to a state set `X`: on every subinterval
`[c, d] ⊆ [a, b]` containing `t₀`, every solution of `ẋ = g(x, t)`, `x(t₀) = x₀` that stays in
`X` agrees with `x`. -/
def KamkeUniquenessOn (g : E → ℝ → E) (X : Set E) (x₀ : E) (t₀ a b : ℝ) (x : ℝ → E) : Prop :=
  ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
    IsIVPSolutionOn g X x₀ t₀ (Icc c d) y → EqOn y x (Icc c d)

/-- For the whole space, `KamkeUniquenessOn` is `KamkeUniqueness`. -/
theorem kamkeUniquenessOn_univ_iff {g : E → ℝ → E} {x₀ : E} {t₀ a b : ℝ} {x : ℝ → E} :
    KamkeUniquenessOn g univ x₀ t₀ a b x ↔ KamkeUniqueness g x₀ t₀ a b x := Iff.rfl

/-- A field that is `K`-Lipschitz in `x` on `X × [a, b]` satisfies Kamke's uniqueness hypothesis
relative to `X`. -/
theorem kamkeUniquenessOn_of_lipschitz {g : E → ℝ → E} {X : Set E} {a b t₀ : ℝ} {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => g x t) X) {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x) : KamkeUniquenessOn g X x₀ t₀ a b x :=
  fun _ _ hcd hsub _ hy =>
    existUniq_eqOn hcd (fun t ht => hlip t (hsub ht)) hy (peanoGlobal_restrict hx hsub)

omit [NormedSpace ℝ E] in
/-- A continuous curve in an open set `X` on a compact interval has a tube of positive radius inside
`X`. -/
theorem kamkeOpen_exists_tube {X : Set E} (hX : IsOpen X) {x : ℝ → E} {a b : ℝ}
    (hxc : ContinuousOn x (Icc a b)) (hxX : ∀ t ∈ Icc a b, x t ∈ X) :
    ∃ ρ > 0, ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X := by
  obtain ⟨ρ, hρ, hρX⟩ := (isCompact_Icc.image_of_continuousOn hxc).exists_cthickening_subset_open
    hX (image_subset_iff.2 hxX)
  exact ⟨ρ, hρ, fun t ht =>
    (closedBall_subset_cthickening (mem_image_of_mem x ht) ρ).trans hρX⟩

/-- Kamke's theorem on a tube, compact intervals: see `kamkeOpen_norm_sub_lt`. -/
theorem kamkeOpen_norm_sub_lt_Icc [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ ρ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniquenessOn g X x₀ t₀ a b x) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) :
    ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ x' : ℝ → E,
      IsIVPSolutionOn g' univ x₀' t₀ (Icc c d) x' → ∀ t ∈ Icc c d, ‖x' t - x t‖ < ρ := by
  by_contra hcon
  push Not at hcon
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set δs : ℕ → ℝ := fun n => min ρ 1 / ((n : ℝ) + 2) with hδsdef
  have hm1 : 0 < min ρ 1 := lt_min hρ one_pos
  have hδpos : ∀ n, 0 < δs n := fun n => div_pos hm1 (by positivity)
  have hδle : ∀ n, δs n ≤ min ρ 1 / 2 := fun n =>
    div_le_div_of_nonneg_left hm1.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hδρ : ∀ n, δs n < ρ := fun n => by
    have := hδle n
    have := min_le_left ρ 1
    linarith
  have hδ1 : ∀ n, δs n ≤ 1 := fun n => by
    have := hδle n
    have := min_le_right ρ 1
    linarith
  have hδlim : Tendsto δs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hδsdef, div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul (min ρ 1)
  choose g' x₀' hg' hx₀' c d hcd hsubcd x' hx' t' ht' hρt using
    fun n => hcon (δs n) (hδpos n)
  -- bounds on the unperturbed solution and on `g` in a compact tube
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  set K : Set E := (fun p : ℝ × E => x p.1 + p.2) '' (Icc a b ×ˢ closedBall 0 ρ) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
    ((hxc.comp continuousOn_fst fun p hp => hp.1).add continuousOn_snd)
  have hKmem : ∀ t ∈ Icc a b, ∀ y, ‖y - x t‖ ≤ ρ → y ∈ K := fun t ht y hy =>
    ⟨(t, y - x t), ⟨ht, by rwa [mem_closedBall_zero_iff]⟩, add_sub_cancel _ _⟩
  have hKX : K ⊆ X := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    refine htube t ht ?_
    rw [mem_closedBall_zero_iff] at hv
    simpa [mem_closedBall, dist_eq_norm] using hv
  have hgK : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc a b) :=
    hg.mono (prod_mono hKX subset_rfl)
  obtain ⟨M0, hM0⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hgK
  set M : ℝ := max M0 0 + 1 with hMdef
  have hM : 0 ≤ M := by
    have := le_max_right M0 0
    linarith
  have hx'c : ∀ n, ContinuousOn (x' n) (Icc (c n) (d n)) := fun n t ht =>
    ((hx' n).2 t ht).1.continuousWithinAt
  -- first exit times
  have hexit : ∀ n, ∃ e ∈ uIcc t₀ (t' n), ρ ≤ ‖x' n e - x e‖ ∧
      ∀ r ∈ uIcc t₀ e, ‖x' n r - x r‖ ≤ ρ := fun n =>
    kamke_exists_exit (h := fun r => ‖x' n r - x r‖) (hcd n) (ht' n)
      ((hx'c n).sub (hxc.mono (hsubcd n))).norm
      (by
        rw [(hx' n).1, hx.1]
        exact (hx₀' n).trans (hδρ n)) (hρt n)
  choose e he hρe hle using hexit
  have hsegcd : ∀ n, uIcc t₀ (e n) ⊆ Icc (c n) (d n) := fun n =>
    uIcc_subset_Icc (hcd n) (uIcc_subset_Icc (hcd n) (ht' n) (he n))
  have heab : ∀ n, e n ∈ Icc a b := fun n => hsubcd n (hsegcd n right_mem_uIcc)
  have hseg : ∀ n, uIcc t₀ (e n) ⊆ Icc a b := fun n => uIcc_subset_Icc ht₀ (heab n)
  have hsegK : ∀ n, ∀ r ∈ uIcc t₀ (e n), x' n r ∈ K := fun n r hr =>
    hKmem r (hseg n hr) _ (hle n r hr)
  have hclose : ∀ n, ∀ r ∈ uIcc t₀ (e n), ‖g' n (x' n r) r - g (x' n r) r‖ ≤ δs n :=
    fun n r hr => (hg' n r (hseg n hr) _
      (by rw [mem_closedBall, dist_eq_norm]; exact hle n r hr)).le
  have hsegd : ∀ n, ∀ r ∈ uIcc t₀ (e n), ‖g' n (x' n r) r‖ ≤ M := fun n r hr => by
    have h1 := hM0 (x' n r, r) ⟨hsegK n r hr, hseg n hr⟩
    have h2 := hclose n r hr
    have h3 := norm_sub_norm_le (g' n (x' n r) r) (g (x' n r) r)
    have h4 := le_max_left M0 0
    have h5 := hδ1 n
    simp only at h1
    linarith
  have hseglip : ∀ n, ∀ t ∈ uIcc t₀ (e n), ∀ s ∈ uIcc t₀ (e n),
      ‖x' n t - x' n s‖ ≤ M * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_uIcc t₀ (e n))
      (fun r hr => ((hx' n).2 r (hsegcd n hr)).1.mono (hsegcd n)) (hsegd n)
  -- clamped curves
  set z : ℕ → ℝ → E := fun n t => x' n (kamkeClamp t₀ (e n) t) with hzdef
  have hzK : ∀ n t, z n t ∈ K := fun n t => hsegK n _ (kamkeClamp_mem _ _ _)
  have hzlip : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖z n t - z n s‖ ≤ M * |t - s| :=
    fun n t _ s _ => (hseglip n _ (kamkeClamp_mem _ _ _) _ (kamkeClamp_mem _ _ _)).trans
      (mul_le_mul_of_nonneg_left (kamkeClamp_abs_sub_le _ _ _ _) hM)
  have hzapp : ∀ n, ∀ t ∈ Icc a b, ‖z n t - x₀' n -
      ∫ r in t₀..kamkeClamp t₀ (e n) t, g (z n r) r‖ ≤ δs n * (b - a) := by
    intro n t _
    set τ := kamkeClamp t₀ (e n) t
    have hτ : τ ∈ uIcc t₀ (e n) := kamkeClamp_mem _ _ _
    have hτab : τ ∈ Icc a b := hseg n hτ
    have hmm : Icc (min t₀ (e n)) (max t₀ (e n)) = uIcc t₀ (e n) := Icc_min_max
    have happ := odeCompact_norm_sub_integral_le (hmm ▸ left_mem_uIcc)
      (hgK.mono (prod_mono subset_rfl (hmm ▸ hseg n)))
      (fun r hr => hsegK n r (hmm ▸ hr))
      (fun r hr => ((hx' n).2 r (hsegcd n (hmm ▸ hr))).1.mono (hmm ▸ hsegcd n))
      (fun r hr => hclose n r (hmm ▸ hr)) τ (hmm ▸ hτ)
    rw [(hx' n).1] at happ
    have hcongr : ∫ r in t₀..τ, g (z n r) r = ∫ r in t₀..τ, g (x' n r) r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ∈ uIcc t₀ (e n) := uIcc_subset_uIcc left_mem_uIcc hτ hr
      simp only [hzdef, kamkeClamp_of_mem hr']
    have hzτ : z n t = x' n τ := rfl
    rw [hzτ, hcongr]
    refine happ.trans (mul_le_mul_of_nonneg_left ?_ (hδpos n).le)
    exact abs_sub_le_iff.2 ⟨by linarith [hτab.2, ht₀.1], by linarith [hτab.1, ht₀.2]⟩
  -- compactness
  obtain ⟨eL, heL, ψ, hψ, heψ⟩ := isCompact_Icc.tendsto_subseq heab
  obtain ⟨φ, hφ, w, hwK, hwlip, hconv⟩ := odeCompact_exists_tendstoUniformlyOn hK hM
    (u := fun n => z (ψ n)) (fun n => hzlip (ψ n)) (fun n t _ => hzK (ψ n) t)
  set m : ℕ → ℕ := fun n => ψ (φ n) with hmdef
  have hm : StrictMono m := hψ.comp hφ
  have hem : Tendsto (fun n => e (m n)) atTop (𝓝 eL) := heψ.comp hφ.tendsto_atTop
  have hconv' : TendstoUniformlyOn (fun n => z (m n)) w atTop (Icc a b) := hconv
  have hwc : ContinuousOn w (Icc a b) := odeCompact_continuousOn_of_le hM hwlip
  have hzc : ∀ n, ContinuousOn (z n) (Icc a b) := fun n =>
    odeCompact_continuousOn_of_le hM (hzlip n)
  have hx₀lim : Tendsto (fun n => x₀' (m n)) atTop (𝓝 x₀) := by
    have h1 : Tendsto x₀' atTop (𝓝 x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hx₀' n).le) hδlim
    exact h1.comp hm.tendsto_atTop
  have hδm : Tendsto (fun n => δs (m n) * (b - a)) atTop (𝓝 0) := by
    simpa using (hδlim.comp hm.tendsto_atTop).mul_const (b - a)
  -- the limit solves the integral equation up to the clamped time
  have hweq : ∀ t ∈ Icc a b, w t = x₀ + ∫ r in t₀..kamkeClamp t₀ eL t, g (w r) r := by
    intro t ht
    have hs : Tendsto (fun n => kamkeClamp t₀ (e (m n)) t) atTop (𝓝 (kamkeClamp t₀ eL t)) :=
      ((kamkeClamp_continuous t₀ t).tendsto eL).comp hem
    have hI := odeCompact_tendsto_integral hK hgK ht₀ (fun n => hzc (m n)) hwc
      (fun n t _ => hzK (m n) t) hwK hconv' (fun n => hseg (m n) (kamkeClamp_mem _ _ _)) hs
    have hA := ((hconv'.tendsto_at ht).sub hx₀lim).sub hI
    have hle' := le_of_tendsto_of_tendsto' hA.norm hδm fun n => hzapp (m n) t ht
    have h0 := norm_le_zero_iff.1 hle'
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  -- `w` solves the unperturbed problem on the segment between `t₀` and `eL`
  have hsegL : Icc (min t₀ eL) (max t₀ eL) ⊆ Icc a b := by
    rw [Icc_min_max]
    exact uIcc_subset_Icc ht₀ heL
  have ht₀seg : t₀ ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact left_mem_uIcc
  have heLseg : eL ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact right_mem_uIcc
  have hwsol : IsIVPSolutionOn g X x₀ t₀ (Icc (min t₀ eL) (max t₀ eL)) w := by
    refine odeCompact_isIVPSolutionOn ht₀seg (hgK.mono (prod_mono subset_rfl hsegL))
      (hwc.mono hsegL) (fun t ht => hwK t (hsegL ht)) hKX fun t ht => ?_
    have := hweq t (hsegL ht)
    rwa [kamkeClamp_of_mem (by rwa [← Icc_min_max])] at this
  have hweqx := huniq _ _ ht₀seg hsegL w hwsol heLseg
  -- but `w` is at distance at least `ρ` from `x` at `eL`
  have hwithin : Tendsto (fun n => e (m n)) atTop (𝓝[Icc a b] eL) :=
    tendsto_nhdsWithin_iff.2 ⟨hem, Eventually.of_forall fun n => heab (m n)⟩
  have hz1 : Tendsto (fun n => z (m n) (e (m n))) atTop (𝓝 (w eL)) :=
    hconv'.tendsto_comp (hwc eL heL) hwithin
  have hx1 : Tendsto (fun n => x (e (m n))) atTop (𝓝 (x eL)) :=
    (hxc eL heL).tendsto.comp hwithin
  have hge : ∀ n, ρ ≤ ‖z (m n) (e (m n)) - x (e (m n))‖ := fun n => by
    simp only [hzdef, kamkeClamp_of_mem (right_mem_uIcc : e (m n) ∈ uIcc t₀ (e (m n)))]
    exact hρe (m n)
  have hlim := ge_of_tendsto' (hz1.sub hx1).norm hge
  rw [hweqx, sub_self, norm_zero] at hlim
  linarith

/-- **Kamke's theorem on an open set, tube form** (finite-dimensional `E`): let `g` be continuous
on `X × [a, b]`, `x` a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]` in `X`, unique in the
sense of `KamkeUniquenessOn`, and let the tube `{(y, t) | ‖y − x(t)‖ ≤ ρ}` lie in `X`. There is
`δ > 0` such that if `‖g̃ − g‖ < δ` on the tube and `‖x̃₀ − x₀‖ < δ`, every solution of the
perturbed problem on any interval `J ∋ t₀` inside `[a, b]` (open, half-open or closed, so every
solution up to its exit) stays strictly inside the tube, hence in `X`. -/
theorem kamkeOpen_norm_sub_lt [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ ρ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniquenessOn g X x₀ t₀ a b x) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) :
    ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ J : Set ℝ, J.OrdConnected → t₀ ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → E,
      IsIVPSolutionOn g' univ x₀' t₀ J x' → ∀ t ∈ J, ‖x' t - x t‖ < ρ := by
  obtain ⟨δ, hδ, h⟩ := kamkeOpen_norm_sub_lt_Icc ht₀ hg hx huniq hρ htube
  refine ⟨δ, hδ, fun g' x₀' hg' hx₀' J hJ ht₀J hJab x' hx' t ht => ?_⟩
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ J := by
    rw [Icc_min_max]
    exact hJ.uIcc_subset ht₀J ht
  exact h g' x₀' hg' hx₀' _ _ (by rw [Icc_min_max]; exact left_mem_uIcc) (hsub.trans hJab) x'
    (peanoGlobal_restrict hx' hsub) t (by rw [Icc_min_max]; exact right_mem_uIcc)

/-- Existence for a field given on a tube: if `f` is continuous on the tube
`{(y, t) | t ∈ [a, b], ‖y − x(t)‖ ≤ ρ}` about a continuous curve `x`, the field
`(y, t) ↦ f(x(t) + r(y − x(t)), t)`, `r` the radial retraction onto the ball of radius `ρ`,
agrees with `f` on the tube and has a solution on all of `[a, b]` through every point. -/
theorem kamkeOpen_exists_retracted [FiniteDimensional ℝ E] {f : E → ℝ → E} {x : ℝ → E}
    {a b t₀ ρ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ) (hxc : ContinuousOn x (Icc a b))
    (hf : ContinuousOn (fun p : E × ℝ => f p.1 p.2)
      {p | p.2 ∈ Icc a b ∧ p.1 ∈ closedBall (x p.2) ρ}) (x₀ : E) :
    ∃ F : E → ℝ → E, (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, F y t = f y t) ∧
      ∃ z : ℝ → E, IsIVPSolutionOn F univ x₀ t₀ (Icc a b) z := by
  set T : Set (E × ℝ) := {p | p.2 ∈ Icc a b ∧ p.1 ∈ closedBall (x p.2) ρ} with hTdef
  -- the tube is the continuous image of a compact set
  have hTc : IsCompact T := by
    have himg : T = (fun p : ℝ × E => (x p.1 + p.2, p.1)) '' (Icc a b ×ˢ closedBall 0 ρ) := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨ht, hy⟩
        refine ⟨(t, y - x t), ⟨ht, ?_⟩, by simp⟩
        rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
      · rintro ⟨⟨s, v⟩, ⟨hs, hv⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [mem_closedBall_zero_iff] at hv
        exact ⟨hs, by simpa [mem_closedBall, dist_eq_norm] using hv⟩
    rw [himg]
    exact (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
      (((hxc.comp continuousOn_fst fun p hp => hp.1).add continuousOn_snd).prodMk continuousOn_fst)
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn hf
  have hmem : ∀ y, ∀ t ∈ Icc a b, (x t + peanoRetract 0 ρ (y - x t), t) ∈ T := fun y t ht => by
    have := peanoRetract_mem (0 : E) hρ (y - x t)
    rw [mem_closedBall_zero_iff] at this
    exact ⟨ht, by simpa [mem_closedBall, dist_eq_norm] using this⟩
  have hx2 : ContinuousOn (fun p : E × ℝ => x p.2) (univ ×ˢ Icc a b) :=
    hxc.comp continuousOn_snd fun p hp => hp.2
  refine ⟨fun y t => f (x t + peanoRetract 0 ρ (y - x t)) t, fun t ht y hy => ?_, ?_⟩
  · have : y - x t ∈ closedBall (0 : E) ρ := by
      rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
    simp only [peanoRetract_of_mem _ hρ this, add_sub_cancel]
  · refine peano_global_of_bounded x₀ ht₀ ?_ (M := M) fun y t ht => hM _ (hmem y t ht)
    exact hf.comp ((hx2.add ((peanoRetract_continuous (0 : E) hρ).comp_continuousOn
      (continuousOn_fst.sub hx2))).prodMk continuousOn_snd) fun p hp => hmem p.1 p.2 hp.2

/-- **Kamke's theorem on an open set** (finite-dimensional `E`): let `X` be open, `g` continuous
on `X × [a, b]`, and `x` a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]` in `X`, unique in
the sense of `KamkeUniquenessOn`. For every `ε > 0` there are a radius `ρ ∈ (0, ε]` with the
compact tube of radius `ρ` about `x` inside `X`, and `δ > 0`, such that if `‖g̃ − g‖ < δ` on the
tube and `‖x̃₀ − x₀‖ < δ`, then
(i) if `g̃` is continuous on the tube, the perturbed problem has a solution on all of `[a, b]`;
(ii) every solution of the perturbed problem on any interval `J ∋ t₀` inside `[a, b]` stays in
`X` and within `ε` of `x`. -/
theorem kamkeOpen_continuous_dependence [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ : ℝ} (hX : IsOpen X) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniquenessOn g X x₀ t₀ a b x) :
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ (∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) ∧
      ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      (ContinuousOn (fun p : E × ℝ => g' p.1 p.2)
          {p | p.2 ∈ Icc a b ∧ p.1 ∈ closedBall (x p.2) ρ} →
        ∃ x' : ℝ → E, IsIVPSolutionOn g' X x₀' t₀ (Icc a b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → t₀ ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → E,
        IsIVPSolutionOn g' univ x₀' t₀ J x' → ∀ t ∈ J, x' t ∈ X ∧ ‖x' t - x t‖ < ε := by
  intro ε hε
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  obtain ⟨ρ₀, hρ₀, hρ₀X⟩ := kamkeOpen_exists_tube hX hxc fun t ht => (hx.2 t ht).2
  have hρ : 0 < min ρ₀ ε := lt_min hρ₀ hε
  have htube : ∀ t ∈ Icc a b, closedBall (x t) (min ρ₀ ε) ⊆ X := fun t ht =>
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hρ₀X t ht)
  obtain ⟨δ, hδ, h⟩ := kamkeOpen_norm_sub_lt ht₀ hg hx huniq hρ htube
  refine ⟨min ρ₀ ε, hρ, min_le_right _ _, htube, δ, hδ, fun g' x₀' hg' hx₀' =>
    ⟨fun hcont => ?_, fun J hJ ht₀J hJab x' hx' t ht => ?_⟩⟩
  · obtain ⟨F, hF, z, hz⟩ := kamkeOpen_exists_retracted ht₀ hρ hxc hcont x₀'
    have hzx := h F x₀' (fun t ht y hy => by rw [hF t ht y hy]; exact hg' t ht y hy) hx₀'
      (Icc a b) ordConnected_Icc ht₀ subset_rfl z hz
    have hzb : ∀ t ∈ Icc a b, z t ∈ closedBall (x t) (min ρ₀ ε) := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      exact (hzx t ht).le
    refine ⟨z, hz.1, fun t ht => ⟨?_, htube t ht (hzb t ht)⟩⟩
    rw [← hF t ht _ (hzb t ht)]
    exact (hz.2 t ht).1
  · have hlt := h g' x₀' hg' hx₀' J hJ ht₀J hJab x' hx' t ht
    refine ⟨htube t (hJab ht) ?_, hlt.trans_le (min_le_right _ _)⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hlt.le

end KamkeOpenDomain

section KamkeOpenBook

/-- Acemoglu, Theorem B.13 (Continuity of Solutions), MS pp. 1174–1175, on an open state set
`X ⊆ ℝ`, with uniqueness of the unperturbed solution (Kamke): `g` continuous on `X × D`, `x` a
solution of `ẋ = g(x, t)`, `x(0) = x₀` on `[a, b] ⊆ D`, `0 ∈ [a, b]`, with values in `X`, unique in
the sense of `KamkeUniquenessOn`. For every `ε > 0` there are `ρ ∈ (0, ε]`, with
`[x(t) − ρ, x(t) + ρ] ⊆ X` for `t ∈ [a, b]`, and `δ > 0`, such that for every `g̃` continuous on
`X × D` with `|g̃(y, t) − g(y, t)| < δ` for `t ∈ [a, b]`, `|y − x(t)| ≤ ρ`, and every
`|x̃₀ − x₀| < δ`: the perturbed problem has a solution on `[a, b]` in `X`, and every solution of
it on an interval `J ∋ 0` inside `[a, b]` stays in `X` and within `ε` of `x`. -/
theorem theorem_B_13_kamke_open (g : ℝ → ℝ → ℝ) {X D : Set ℝ} {a b : ℝ} (hX : IsOpen X)
    (hD : Icc a b ⊆ D) (h0 : (0 : ℝ) ∈ Icc a b)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ D)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g X x₀ 0 (Icc a b) x) (huniq : KamkeUniquenessOn g X x₀ 0 a b x) :
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ (∀ t ∈ Icc a b, Icc (x t - ρ) (x t + ρ) ⊆ X) ∧
      ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2) (X ×ˢ D) →
      (∀ t ∈ Icc a b, ∀ y, |y - x t| ≤ ρ → |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
      (∃ x' : ℝ → ℝ, IsIVPSolutionOn g' X x₀' 0 (Icc a b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → ℝ,
        IsIVPSolutionOn g' univ x₀' 0 J x' → ∀ t ∈ J, x' t ∈ X ∧ |x' t - x t| < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, hρε, htube, δ, hδ, h⟩ := kamkeOpen_continuous_dependence hX h0
    (hg.mono (prod_mono subset_rfl hD)) hx huniq ε hε
  refine ⟨ρ, hρ, hρε, fun t ht => Real.closedBall_eq_Icc ▸ htube t ht, δ, hδ,
    fun g' x₀' hg'c hg' hx₀' => ?_⟩
  obtain ⟨h1, h2⟩ := h g' x₀' (fun t ht y hy => hg' t ht y hy) hx₀'
  exact ⟨h1 (hg'c.mono fun p hp => ⟨htube p.2 hp.1 hp.2, hD hp.1⟩), h2⟩

/-- Acemoglu, Theorem B.13, MS pp. 1174–1175, for systems ("can also be extended to systems") on
an open state set `X ⊆ ℝⁿ`, with uniqueness of the unperturbed solution (Kamke); as
`theorem_B_13_kamke_open`. -/
theorem theorem_B_13_kamke_open_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    {X : Set (Fin n → ℝ)} {D : Set ℝ} {a b : ℝ} (hX : IsOpen X) (hD : Icc a b ⊆ D)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hG : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ D))
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsIVPSolutionOn G X x₀ 0 (Icc a b) x)
    (huniq : KamkeUniquenessOn G X x₀ 0 a b x) :
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ (∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) ∧
      ∃ δ > 0, ∀ (G' : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀' : Fin n → ℝ),
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G' p.1 p.2) (X ×ˢ D) →
      (∀ t ∈ Icc a b, ∀ y, ‖y - x t‖ ≤ ρ → ‖G' y t - G y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      (∃ x' : ℝ → Fin n → ℝ, IsIVPSolutionOn G' X x₀' 0 (Icc a b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → Fin n → ℝ,
        IsIVPSolutionOn G' univ x₀' 0 J x' → ∀ t ∈ J, x' t ∈ X ∧ ‖x' t - x t‖ < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, hρε, htube, δ, hδ, h⟩ := kamkeOpen_continuous_dependence hX h0
    (hG.mono (prod_mono subset_rfl hD)) hx huniq ε hε
  refine ⟨ρ, hρ, hρε, htube, δ, hδ, fun G' x₀' hG'c hG' hx₀' => ?_⟩
  obtain ⟨h1, h2⟩ := h G' x₀'
    (fun t ht y hy => hG' t ht y (by rwa [mem_closedBall, dist_eq_norm] at hy)) hx₀'
  exact ⟨h1 (hG'c.mono fun p hp => ⟨htube p.2 hp.1 hp.2, hD hp.1⟩), h2⟩

/-- The field of the instance: `(√x⁻ − √x⁺) / (1 − x²)` (Lean's `√` is `0` on negatives), i.e.
`−sign(x) √|x| / (1 − x²)`, on `X = (−1, 1)`. -/
noncomputable def kamkeOpenField (x : ℝ) : ℝ := (Real.sqrt (-x) - Real.sqrt x) / (1 - x ^ 2)

/-- The field `kamkeOpenField` is continuous on `(−1, 1)`. -/
theorem kamkeOpenField_continuousOn : ContinuousOn kamkeOpenField (Ioo (-1) 1) := by
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
  nlinarith [hx.1, hx.2]

/-- `x · kamkeOpenField x ≤ 0` on `(−1, 1)`: the field points towards `0`. -/
theorem kamkeOpenField_mul_nonpos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x * kamkeOpenField x ≤ 0 := by
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [kamkeOpenField, mul_div_assoc']
  refine div_nonpos_of_nonpos_of_nonneg ?_ hd.le
  rcases le_total 0 x with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]
    nlinarith [Real.sqrt_nonneg x]
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    nlinarith [Real.sqrt_nonneg (-x)]

/-- No continuous function on `ℝ` agrees with `kamkeOpenField` on `(−1, 1)`: it is unbounded
near `1`. So the whole-space theorem `theorem_B_13_kamke` does not apply to any extension. -/
theorem kamkeOpenField_no_extension :
    ¬ ∃ G : ℝ → ℝ, Continuous G ∧ EqOn G kamkeOpenField (Ioo (-1) 1) := by
  rintro ⟨G, hG, hGe⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  set η : ℝ := 1 / (4 * (C + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηC : η * (4 * (C + 1)) = 1 := by
    rw [hηdef]
    field_simp
  have hη1 : η ≤ 1 / 4 := by nlinarith
  have h1 := hC (1 - η) ⟨by linarith, by linarith⟩
  have hs : 1 / 2 ≤ Real.sqrt (1 - η) := Real.le_sqrt_of_sq_le (by linarith)
  have hd : 0 < 1 - (1 - η) ^ 2 := by nlinarith
  rw [hGe ⟨by linarith, by linarith⟩, kamkeOpenField,
    Real.sqrt_eq_zero_of_nonpos (by linarith : -(1 - η) ≤ 0), zero_sub, neg_div, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hd.le), div_le_iff₀ hd] at h1
  nlinarith [mul_nonneg hC0 (sq_nonneg η)]

/-- `kamkeOpenField` does not satisfy the Lipschitz condition of Definition B.1 on any
neighbourhood of `0`, so in particular not on `(−1, 1)` nor on any tube about the solution
`0`. -/
theorem kamkeOpenField_not_lipschitz {X D : Set ℝ} (hX : X ∈ 𝓝 (0 : ℝ)) (hD : D.Nonempty) :
    ¬ definition_B_1 (fun x _ => kamkeOpenField x) X D := by
  rintro ⟨L, hL⟩
  obtain ⟨t, ht⟩ := hD
  obtain ⟨r, hr, hrX⟩ := Metric.mem_nhds_iff.1 hX
  set K : ℝ := max L 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  -- the point `s²` with `s < 1 / K` small
  set s : ℝ := min (1 / 2) (min (r / 2) (1 / (2 * K))) with hsdef
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s * (2 * K) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hsq : s ^ 2 ≤ s := by nlinarith
  have hsX : s ^ 2 ∈ X := hrX (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have h := hL (s ^ 2) hsX 0 (mem_of_mem_nhds hX) t ht
  have hd : 0 < 1 - (s ^ 2) ^ 2 := by nlinarith
  have hval : |kamkeOpenField (s ^ 2) - kamkeOpenField 0| = s / (1 - (s ^ 2) ^ 2) := by
    simp only [kamkeOpenField, neg_zero, Real.sqrt_zero, sub_zero, zero_div,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 (sq_nonneg s)), Real.sqrt_sq hs.le, zero_sub,
      neg_div, abs_neg]
    exact abs_of_nonneg (by positivity)
  rw [hval, sub_zero, abs_of_pos (by positivity : 0 < s ^ 2)] at h
  have h1 : s ≤ s / (1 - (s ^ 2) ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (s ^ 2)]
  have h2 : L * s ^ 2 ≤ K * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)
  nlinarith

/-- `x ≡ 0` solves `ẋ = kamkeOpenField x`, `x(0) = 0`, and it is unique on `[0, b]` in the sense
of Kamke relative to `X = (−1, 1)`: along a solution `x²` is nonincreasing. -/
theorem kamkeUniquenessOn_kamkeOpenField (b : ℝ) :
    IsIVPSolutionOn (fun x _ => kamkeOpenField x) (Ioo (-1) 1) 0 0 (Icc 0 b) (fun _ => 0) ∧
    KamkeUniquenessOn (fun x _ => kamkeOpenField x) (Ioo (-1) 1) 0 0 0 b (fun _ => 0) := by
  refine ⟨⟨rfl, fun t _ => ⟨?_, by norm_num⟩⟩, fun c d hcd hsub y hy t ht => ?_⟩
  · have : kamkeOpenField 0 = 0 := by simp [kamkeOpenField]
    simpa only [this] using hasDerivWithinAt_const t (Icc 0 b) (0 : ℝ)
  · have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
    subst hc
    have hle := peanoGlobal_upper_barrier (z := fun s => y s ^ 2)
      (v := fun s => 2 * (y s * kamkeOpenField (y s))) (u := 0)
      (fun s hs => by
        have := (hy.2 s hs).1.fun_pow 2
        convert this using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
      (by simp [hy.1])
      (fun s hs _ => by linarith [kamkeOpenField_mul_nonpos (hy.2 s hs).2]) t ht
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hle (sq_nonneg _))

/-- Acemoglu, Theorem B.13 on `X × D` with uniqueness (Kamke), MS pp. 1174–1175, applied where
neither the Lipschitz form nor the whole-space form does: `g(x) = −sign(x) √|x| / (1 − x²)` on
`X = (−1, 1)`, `D = [0, b]`, `x(0) = 0`. `g` is not Lipschitz on `X × D` and has no continuous
extension to `ℝ`, yet every field `g̃` continuous on `X × D` and `δ`-close to `g` for `|y| ≤ ρ`,
with `|x̃₀| < δ`, has a solution on all of `[0, b]`, and all its solutions stay within `ε` of
`0` in `X`. -/
theorem theorem_B_13_kamke_open_singular {b : ℝ} (hb : 0 ≤ b) :
    ¬ definition_B_1 (fun x _ => kamkeOpenField x) (Ioo (-1) 1) (Icc 0 b) ∧
    (¬ ∃ G : ℝ → ℝ, Continuous G ∧ EqOn G kamkeOpenField (Ioo (-1) 1)) ∧
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2) (Ioo (-1) 1 ×ˢ Icc 0 b) →
      (∀ t ∈ Icc 0 b, ∀ y, |y| ≤ ρ → |g' y t - kamkeOpenField y| < δ) → |x₀'| < δ →
      (∃ x' : ℝ → ℝ, IsIVPSolutionOn g' (Ioo (-1) 1) x₀' 0 (Icc 0 b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → J ⊆ Icc 0 b → ∀ x' : ℝ → ℝ,
        IsIVPSolutionOn g' univ x₀' 0 J x' → ∀ t ∈ J, x' t ∈ Ioo (-1) 1 ∧ |x' t| < ε := by
  refine ⟨kamkeOpenField_not_lipschitz (Ioo_mem_nhds (by norm_num) one_pos)
    ⟨0, le_rfl, hb⟩, kamkeOpenField_no_extension, fun ε hε => ?_⟩
  obtain ⟨hsol, huniq⟩ := kamkeUniquenessOn_kamkeOpenField b
  obtain ⟨ρ, hρ, hρε, -, δ, hδ, h⟩ := theorem_B_13_kamke_open (fun x _ => kamkeOpenField x)
    isOpen_Ioo subset_rfl ⟨le_rfl, hb⟩
    (kamkeOpenField_continuousOn.comp continuousOn_fst fun p hp => hp.1) hsol huniq ε hε
  exact ⟨ρ, hρ, hρε, δ, hδ, by simpa only [sub_zero] using h⟩

end KamkeOpenBook

end Acemoglu.DifferentialEquations

set_option linter.style.longLine false
#print axioms Acemoglu.DifferentialEquations.section_B_1_isUnit_iff_det_ne_zero
#print axioms Acemoglu.DifferentialEquations.section_B_1_det_ne_zero_iff_ker
#print axioms Acemoglu.DifferentialEquations.section_B_1_inv_mul
#print axioms Acemoglu.DifferentialEquations.section_B_1_eigenvalue_ne_zero
#print axioms Acemoglu.DifferentialEquations.section_B_1_eigenvector_smul
#print axioms Acemoglu.DifferentialEquations.section_B_1_diagonalize
#print axioms Acemoglu.DifferentialEquations.section_B_1_diagonalize_of_det
#print axioms Acemoglu.DifferentialEquations.theorem_B_1
#print axioms Acemoglu.DifferentialEquations.theorem_B_1_interior
#print axioms Acemoglu.DifferentialEquations.theorem_B_2
#print axioms Acemoglu.DifferentialEquations.theorem_B_2_antiderivative
#print axioms Acemoglu.DifferentialEquations.theorem_B_3
#print axioms Acemoglu.DifferentialEquations.exercise_B_1
#print axioms Acemoglu.DifferentialEquations.exercise_B_1_mathlib
#print axioms Acemoglu.DifferentialEquations.leibnizBump
#print axioms Acemoglu.DifferentialEquations.leibnizBump_integral
#print axioms Acemoglu.DifferentialEquations.leibnizBump_eventually_zero
#print axioms Acemoglu.DifferentialEquations.theorem_B_4_printed_false
#print axioms Acemoglu.DifferentialEquations.theorem_B_4_const
#print axioms Acemoglu.DifferentialEquations.theorem_B_4_dominated
#print axioms Acemoglu.DifferentialEquations.leibniz_boundary_hasDerivAt_zero
#print axioms Acemoglu.DifferentialEquations.theorem_B_4
#print axioms Acemoglu.DifferentialEquations.linearODE_eq_of_hasDerivAt_zero
#print axioms Acemoglu.DifferentialEquations.linearODE_primitive
#print axioms Acemoglu.DifferentialEquations.equation_B_8
#print axioms Acemoglu.DifferentialEquations.equation_B_8_unique
#print axioms Acemoglu.DifferentialEquations.equation_B_6
#print axioms Acemoglu.DifferentialEquations.equation_B_6_unique
#print axioms Acemoglu.DifferentialEquations.equation_B_6_log_deriv
#print axioms Acemoglu.DifferentialEquations.exercise_B_3
#print axioms Acemoglu.DifferentialEquations.exercise_B_3_printed_false
#print axioms Acemoglu.DifferentialEquations.equation_B_10
#print axioms Acemoglu.DifferentialEquations.equation_B_10_needs_a_ne_zero
#print axioms Acemoglu.DifferentialEquations.equation_B_10_steady_state
#print axioms Acemoglu.DifferentialEquations.equation_B_10_stable
#print axioms Acemoglu.DifferentialEquations.equation_B_10_unstable
#print axioms Acemoglu.DifferentialEquations.linearODE_integrand_continuous
#print axioms Acemoglu.DifferentialEquations.equation_B_11
#print axioms Acemoglu.DifferentialEquations.exercise_B_4
#print axioms Acemoglu.DifferentialEquations.linearODE_unique
#print axioms Acemoglu.DifferentialEquations.equation_B_12
#print axioms Acemoglu.DifferentialEquations.exercise_B_5
#print axioms Acemoglu.DifferentialEquations.matrixCLM
#print axioms Acemoglu.DifferentialEquations.matrixCLM_apply
#print axioms Acemoglu.DifferentialEquations.linearODE_eigen_expansion_hasDerivAt
#print axioms Acemoglu.DifferentialEquations.theorem_B_5
#print axioms Acemoglu.DifferentialEquations.theorem_B_5_stable
#print axioms Acemoglu.DifferentialEquations.theorem_B_5_tendsto_zero_iff
#print axioms Acemoglu.DifferentialEquations.IsStateTransition
#print axioms Acemoglu.DifferentialEquations.equation_B_15_const
#print axioms Acemoglu.DifferentialEquations.equation_B_15_scalar
#print axioms Acemoglu.DifferentialEquations.exercise_B_6
#print axioms Acemoglu.DifferentialEquations.equation_B_15_mul
#print axioms Acemoglu.DifferentialEquations.equation_B_15_mul_swap
#print axioms Acemoglu.DifferentialEquations.exercise_B_7
#print axioms Acemoglu.DifferentialEquations.equation_B_18_isUnit
#print axioms Acemoglu.DifferentialEquations.linearODE_stateTransition_continuous_snd
#print axioms Acemoglu.DifferentialEquations.theorem_B_6
#print axioms Acemoglu.DifferentialEquations.higherOrderSystem
#print axioms Acemoglu.DifferentialEquations.exercise_B_2
#print axioms Acemoglu.DifferentialEquations.exercise_B_2_of_system
#print axioms Acemoglu.DifferentialEquations.section_B_4_linearisation
#print axioms Acemoglu.DifferentialEquations.section_B_4_local_stability
#print axioms Acemoglu.DifferentialEquations.IsHyperbolic
#print axioms Acemoglu.DifferentialEquations.GrobmanHartmanConclusion
#print axioms Acemoglu.DifferentialEquations.GrobmanHartmanStatement
#print axioms Acemoglu.DifferentialEquations.theorem_B_7_linear
#print axioms Acemoglu.DifferentialEquations.theorem_B_7_tanh_deriv
#print axioms Acemoglu.DifferentialEquations.theorem_B_7_tanh
#print axioms Acemoglu.DifferentialEquations.section_B_4_local_stability_tanh
#print axioms Acemoglu.DifferentialEquations.separable_const_of_hasDerivAt_zero
#print axioms Acemoglu.DifferentialEquations.section_B_5_separable
#print axioms Acemoglu.DifferentialEquations.example_B_1_poly_pos
#print axioms Acemoglu.DifferentialEquations.example_B_1
#print axioms Acemoglu.DifferentialEquations.example_B_1_unique
#print axioms Acemoglu.DifferentialEquations.example_B_1_printed_false
#print axioms Acemoglu.DifferentialEquations.section_B_5_exact
#print axioms Acemoglu.DifferentialEquations.example_B_2_exact_form
#print axioms Acemoglu.DifferentialEquations.example_B_2
#print axioms Acemoglu.DifferentialEquations.example_B_2_unique
#print axioms Acemoglu.DifferentialEquations.exercise_B_8
#print axioms Acemoglu.DifferentialEquations.exercise_B_8_log
#print axioms Acemoglu.DifferentialEquations.exercise_B_8_converse
#print axioms Acemoglu.DifferentialEquations.exercise_B_8_log_converse
#print axioms Acemoglu.DifferentialEquations.IsIVPSolutionOn
#print axioms Acemoglu.DifferentialEquations.existUniq_eqOn
#print axioms Acemoglu.DifferentialEquations.existUniq_hasDerivWithinAt_neg
#print axioms Acemoglu.DifferentialEquations.existUniq_norm_sub_le_right
#print axioms Acemoglu.DifferentialEquations.existUniq_norm_sub_le
#print axioms Acemoglu.DifferentialEquations.existUniq_exists_global
#print axioms Acemoglu.DifferentialEquations.existUniq_exists_local
#print axioms Acemoglu.DifferentialEquations.existUniq_isIVPSolutionOn_mono
#print axioms Acemoglu.DifferentialEquations.existUniq_lipschitzOnWith_of_bound
#print axioms Acemoglu.DifferentialEquations.existUniq_continuousOn_slice
#print axioms Acemoglu.DifferentialEquations.existUniq_local_book
#print axioms Acemoglu.DifferentialEquations.existUniq_global_book
#print axioms Acemoglu.DifferentialEquations.existUniq_retract_real
#print axioms Acemoglu.DifferentialEquations.existUniq_retract_pi
#print axioms Acemoglu.DifferentialEquations.existUniq_continuous_dependence
#print axioms Acemoglu.DifferentialEquations.definition_B_1
#print axioms Acemoglu.DifferentialEquations.definition_B_2
#print axioms Acemoglu.DifferentialEquations.definition_B_1_affine
#print axioms Acemoglu.DifferentialEquations.definition_B_2_affine
#print axioms Acemoglu.DifferentialEquations.theorem_B_8
#print axioms Acemoglu.DifferentialEquations.theorem_B_8_printed_false
#print axioms Acemoglu.DifferentialEquations.theorem_B_9
#print axioms Acemoglu.DifferentialEquations.theorem_B_9_printed_false
#print axioms Acemoglu.DifferentialEquations.theorem_B_10
#print axioms Acemoglu.DifferentialEquations.theorem_B_11
#print axioms Acemoglu.DifferentialEquations.theorem_B_11_printed_false
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_conclusion
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_of_locally_lipschitz
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_printed_false
#print axioms Acemoglu.DifferentialEquations.existUniq_hasDerivAt_mul_abs
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_sqrt
#print axioms Acemoglu.DifferentialEquations.existUniq_sqrt_not_lipschitz
#print axioms Acemoglu.DifferentialEquations.theorem_B_13
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_system
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_printed_false
#print axioms Acemoglu.DifferentialEquations.text_B_8_scalar_solution
#print axioms Acemoglu.DifferentialEquations.text_B_8_scalar_steady_state
#print axioms Acemoglu.DifferentialEquations.text_B_8_scalar_tendsto
#print axioms Acemoglu.DifferentialEquations.text_B_8_scalar_diverges
#print axioms Acemoglu.DifferentialEquations.theorem_B_14_solves
#print axioms Acemoglu.DifferentialEquations.theorem_B_14
#print axioms Acemoglu.DifferentialEquations.diffEqB_stateTransition
#print axioms Acemoglu.DifferentialEquations.diffEqB_stateTransition_self
#print axioms Acemoglu.DifferentialEquations.diffEqB_stateTransition_succ
#print axioms Acemoglu.DifferentialEquations.theorem_B_15
#print axioms Acemoglu.DifferentialEquations.exercise_B_9
#print axioms Acemoglu.DifferentialEquations.diffEqB_stateTransition_fundamental
#print axioms Acemoglu.DifferentialEquations.theorem_B_15_fundamental_inverse
#print axioms Acemoglu.DifferentialEquations.theorem_B_15_printed_false
#print axioms Acemoglu.DifferentialEquations.theorem_B_15_printed_false_singular
#print axioms Acemoglu.DifferentialEquations.theorem_B_16
#print axioms Acemoglu.DifferentialEquations.exerciseB10Solution
#print axioms Acemoglu.DifferentialEquations.exercise_B_10
#print axioms Acemoglu.DifferentialEquations.exercise_B_10_autonomous
#print axioms Acemoglu.DifferentialEquations.odeCompact_norm_sub_le_of_deriv
#print axioms Acemoglu.DifferentialEquations.odeCompact_continuousOn_of_le
#print axioms Acemoglu.DifferentialEquations.odeCompact_exists_tendstoUniformlyOn
#print axioms Acemoglu.DifferentialEquations.odeCompact_tendsto_integral
#print axioms Acemoglu.DifferentialEquations.odeCompact_isIVPSolutionOn
#print axioms Acemoglu.DifferentialEquations.odeCompact_norm_sub_integral_le
#print axioms Acemoglu.DifferentialEquations.peanoRetract
#print axioms Acemoglu.DifferentialEquations.peanoRetract_continuous
#print axioms Acemoglu.DifferentialEquations.peanoRetract_mem
#print axioms Acemoglu.DifferentialEquations.peanoRetract_of_mem
#print axioms Acemoglu.DifferentialEquations.peano_smooth_approx
#print axioms Acemoglu.DifferentialEquations.peano_picard_window
#print axioms Acemoglu.DifferentialEquations.peano_exists_closedBall
#print axioms Acemoglu.DifferentialEquations.peano_existence
#print axioms Acemoglu.DifferentialEquations.peano_existence_of_isOpen
#print axioms Acemoglu.DifferentialEquations.theorem_B_12
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_system_conclusion
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_system
#print axioms Acemoglu.DifferentialEquations.theorem_B_12_system_univ
#print axioms Acemoglu.DifferentialEquations.KamkeUniqueness
#print axioms Acemoglu.DifferentialEquations.kamkeClamp
#print axioms Acemoglu.DifferentialEquations.kamkeClamp_mem
#print axioms Acemoglu.DifferentialEquations.kamkeClamp_of_mem
#print axioms Acemoglu.DifferentialEquations.kamkeClamp_abs_sub_le
#print axioms Acemoglu.DifferentialEquations.kamkeClamp_continuous
#print axioms Acemoglu.DifferentialEquations.kamke_exists_exit
#print axioms Acemoglu.DifferentialEquations.kamke_continuous_dependence
#print axioms Acemoglu.DifferentialEquations.kamkeUniqueness_of_lipschitz
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_kamke
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_kamke_system
#print axioms Acemoglu.DifferentialEquations.kamkeUniqueness_of_definition_B_1
#print axioms Acemoglu.DifferentialEquations.kamke_sqrt_lipschitzOnWith
#print axioms Acemoglu.DifferentialEquations.kamke_sqrt_solution
#print axioms Acemoglu.DifferentialEquations.kamkeUniqueness_sqrt
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_kamke_sqrt
#print axioms Acemoglu.DifferentialEquations.flowDiffRetract
#print axioms Acemoglu.DifferentialEquations.flowDiffRetract_of_norm_le
#print axioms Acemoglu.DifferentialEquations.flowDiffRetract_norm_le
#print axioms Acemoglu.DifferentialEquations.flowDiffRetract_dist_aux
#print axioms Acemoglu.DifferentialEquations.flowDiffRetract_lipschitzWith
#print axioms Acemoglu.DifferentialEquations.flowDiff_exists_bounded
#print axioms Acemoglu.DifferentialEquations.flowDiff_gronwall
#print axioms Acemoglu.DifferentialEquations.flowDiff_gronwallBound_le
#print axioms Acemoglu.DifferentialEquations.flowDiff_gronwallBound_nonneg
#print axioms Acemoglu.DifferentialEquations.flowDiff_hasDerivWithinAt_apply
#print axioms Acemoglu.DifferentialEquations.flowDiff_exists_tube
#print axioms Acemoglu.DifferentialEquations.flowDiff_lip_ball
#print axioms Acemoglu.DifferentialEquations.flowDiff_remainder_ball
#print axioms Acemoglu.DifferentialEquations.flowDiff_tube
#print axioms Acemoglu.DifferentialEquations.flowDiff_unique
#print axioms Acemoglu.DifferentialEquations.flowDiff_linear_exists
#print axioms Acemoglu.DifferentialEquations.odeFlow
#print axioms Acemoglu.DifferentialEquations.odeFlow_spec
#print axioms Acemoglu.DifferentialEquations.odeFlow_eqOn
#print axioms Acemoglu.DifferentialEquations.variationalField
#print axioms Acemoglu.DifferentialEquations.variationalFlow
#print axioms Acemoglu.DifferentialEquations.variational_equation
#print axioms Acemoglu.DifferentialEquations.variationalFlow_eqOn
#print axioms Acemoglu.DifferentialEquations.flowDiff_core
#print axioms Acemoglu.DifferentialEquations.flowDiff_lipschitz_near
#print axioms Acemoglu.DifferentialEquations.flow_exists_nhds
#print axioms Acemoglu.DifferentialEquations.flow_domain_isOpen
#print axioms Acemoglu.DifferentialEquations.flowDiff_near_tube
#print axioms Acemoglu.DifferentialEquations.flow_strict_estimate
#print axioms Acemoglu.DifferentialEquations.flow_hasStrictFDerivAt
#print axioms Acemoglu.DifferentialEquations.flow_hasFDerivAt
#print axioms Acemoglu.DifferentialEquations.flow_fderiv_eq
#print axioms Acemoglu.DifferentialEquations.flow_hasFDerivAt_uniform
#print axioms Acemoglu.DifferentialEquations.variationalFlow_uniform_continuous
#print axioms Acemoglu.DifferentialEquations.flow_fderiv_continuousOn
#print axioms Acemoglu.DifferentialEquations.flow_contDiffAt_one
#print axioms Acemoglu.DifferentialEquations.flow_contDiffOn_one
#print axioms Acemoglu.DifferentialEquations.flow_linear_solution
#print axioms Acemoglu.DifferentialEquations.flow_linear_fderiv
#print axioms Acemoglu.DifferentialEquations.equation_B_20_flow_differentiable
#print axioms Acemoglu.DifferentialEquations.peano_global_of_bounded
#print axioms Acemoglu.DifferentialEquations.peanoGlobal_restrict
#print axioms Acemoglu.DifferentialEquations.peano_exists_of_apriori
#print axioms Acemoglu.DifferentialEquations.peanoGlobal_open_iff
#print axioms Acemoglu.DifferentialEquations.peanoGlobal_lower_barrier
#print axioms Acemoglu.DifferentialEquations.peanoGlobal_upper_barrier
#print axioms Acemoglu.DifferentialEquations.theorem_B_9_open
#print axioms Acemoglu.DifferentialEquations.theorem_B_11_open
#print axioms Acemoglu.DifferentialEquations.theorem_B_9_invariant_interval
#print axioms Acemoglu.DifferentialEquations.peanoGlobal_logistic_lipschitz
#print axioms Acemoglu.DifferentialEquations.peanoGlobal_logistic_apriori
#print axioms Acemoglu.DifferentialEquations.theorem_B_11_open_logistic
#print axioms Acemoglu.DifferentialEquations.theorem_B_9_open_logistic
#print axioms Acemoglu.DifferentialEquations.theorem_B_9_invariant_interval_logistic
#print axioms Acemoglu.DifferentialEquations.KamkeUniquenessOn
#print axioms Acemoglu.DifferentialEquations.kamkeUniquenessOn_univ_iff
#print axioms Acemoglu.DifferentialEquations.kamkeUniquenessOn_of_lipschitz
#print axioms Acemoglu.DifferentialEquations.kamkeOpen_exists_tube
#print axioms Acemoglu.DifferentialEquations.kamkeOpen_norm_sub_lt_Icc
#print axioms Acemoglu.DifferentialEquations.kamkeOpen_norm_sub_lt
#print axioms Acemoglu.DifferentialEquations.kamkeOpen_exists_retracted
#print axioms Acemoglu.DifferentialEquations.kamkeOpen_continuous_dependence
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_kamke_open
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_kamke_open_system
#print axioms Acemoglu.DifferentialEquations.kamkeOpenField
#print axioms Acemoglu.DifferentialEquations.kamkeOpenField_continuousOn
#print axioms Acemoglu.DifferentialEquations.kamkeOpenField_mul_nonpos
#print axioms Acemoglu.DifferentialEquations.kamkeOpenField_no_extension
#print axioms Acemoglu.DifferentialEquations.kamkeOpenField_not_lipschitz
#print axioms Acemoglu.DifferentialEquations.kamkeUniquenessOn_kamkeOpenField
#print axioms Acemoglu.DifferentialEquations.theorem_B_13_kamke_open_singular
