/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.LinearODE
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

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
