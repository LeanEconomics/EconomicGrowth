/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.IntegralsEigen
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Instances.Matrix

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
