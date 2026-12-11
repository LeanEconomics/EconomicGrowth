/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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
