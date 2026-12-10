/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Appendix A.8: functions of several variables, inverse and implicit functions

Acemoglu, *Introduction to Modern Economic Growth*, Appendix A, Section A.8 (MS pp. 1145–1148),
with Exercise A.28.

* Equation (A.3) (the derivative as a linear map, the Jacobian): `equation_A_3`, uniqueness
  `equation_A_3_unique`; the entries of the Jacobian are the partial derivatives:
  `jacobian_entry_partial`.
* Example A.14 (`|x|` has one-sided derivatives at `0` but is not differentiable there):
  `example_A_14`.
* Fact A.18 (Exercise A.28: continuous partial derivatives on an open set give a `C¹` map):
  `fact_A_18`, with `fact_A_18_hasFDerivAt` (the derivative is the matrix of partials).
* Theorem A.21 (Taylor's theorem II), corrected: the quadratic term carries the factor `1/2` and
  the remainder is `o(‖y - x‖²)`. `theorem_A_21_of_hasFDerivAt` (twice differentiable at `x`
  suffices), `theorem_A_21` (`C²` at `x`). The printed statement (no `1/2`, remainder
  `o(‖y - x‖³)`) is false: `theorem_A_21_printed_false` (`φ = x³` at `0`), and the `1/2` is
  needed even for an `o(‖y - x‖²)` remainder: `theorem_A_21_missing_half_false` (`φ = x²`).
* Theorem A.22 (inverse function theorem): `theorem_A_22`.
* Theorem A.23 (implicit function theorem): `theorem_A_23`, with the derivative of the implicit
  function (`-(D_y φ)⁻¹ D_x φ`, used for comparative statics after (A.4)) and local uniqueness;
  `theorem_A_23_unique` (any continuous solution through `(x*, y*)` agrees with `γ` near `x*`).
-/

namespace Acemoglu.RealAnalysis

open Set Filter Topology Asymptotics Function
open scoped ContDiff

/-! ### Equation (A.3) and the Jacobian -/

/-- Acemoglu, equation (A.3), MS p. 1146: `J` is the derivative of `φ` at `x` exactly when
`‖φ (x + h) - φ x - J h‖ / ‖h‖ → 0` as `h → 0`. -/
theorem equation_A_3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E} {J : E →L[ℝ] F} :
    HasFDerivAt φ J x ↔ Tendsto (fun h => ‖h‖⁻¹ * ‖φ (x + h) - φ x - J h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto]
  constructor
  · intro h
    have hx : Tendsto (fun h : E => x + h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : E) (f := fun h : E => x + h)
    have := h.comp hx
    simp only [Function.comp_def, add_sub_cancel_left] at this
    exact this
  · intro h
    have hx : Tendsto (fun x' : E => x' - x) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto x (f := fun x' : E => x' - x)
    have := h.comp hx
    simp only [Function.comp_def, add_sub_cancel] at this
    exact this

/-- Acemoglu, equation (A.3), MS p. 1146: the derivative `J(x)` is unique. -/
theorem equation_A_3_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E} {J₁ J₂ : E →L[ℝ] F}
    (h₁ : HasFDerivAt φ J₁ x) (h₂ : HasFDerivAt φ J₂ x) : J₁ = J₂ :=
  h₁.unique h₂

/-- Acemoglu, Section A.8, MS pp. 1146–1147: the `(j, k)` entry of the Jacobian, `J e_k` in
coordinate `j`, is the partial derivative of the `j`-th component `φ^j` with respect to `x_k`
(the derivative of `t ↦ φ^j(x_1, …, x_k + t, …, x_K)` at `t = 0`). -/
theorem jacobian_entry_partial {K L : ℕ} {φ : (Fin K → ℝ) → Fin L → ℝ} {x : Fin K → ℝ}
    {J : (Fin K → ℝ) →L[ℝ] Fin L → ℝ} (h : HasFDerivAt φ J x) (j : Fin L) (k : Fin K) :
    HasDerivAt (fun t => φ (update x k (x k + t)) j) (J (Pi.single k 1) j) 0 := by
  have hline : HasDerivAt (fun t : ℝ => update x k (x k + t)) (Pi.single k 1) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    rcases eq_or_ne i k with rfl | hi
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    · simpa [update_of_ne hi, Pi.single_apply, hi] using hasDerivAt_const (0 : ℝ) (x i)
  have hcomp := h.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hasDerivAt_pi.mp hcomp j

/-- Acemoglu, Example A.14, MS p. 1146: `|x|` has a right derivative `1` and a left derivative
`-1` at `0`, but is not differentiable at `0`. -/
theorem example_A_14 :
    HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 ∧ HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨(hasDerivWithinAt_id 0 (Ici 0)).congr (fun y hy => abs_of_nonneg hy) (by simp),
    (hasDerivWithinAt_neg 0 (Iic 0)).congr (fun y hy => abs_of_nonpos hy) (by simp),
    not_differentiableAt_abs_zero⟩

/-! ### Fact A.18 -/

/-- The linear map `h ↦ ∑_k h_k D_k(x)` built from candidate partial derivatives `D k x`. -/
noncomputable def jacobianOfPartials {K : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : Fin K → (Fin K → ℝ) → F) (x : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] F :=
  ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).smulRight (D k x)

/-- Acemoglu, Fact A.18, MS p. 1147 (Exercise A.28), the derivative: if the partial derivatives
`D k` of `φ : ℝ^K → F` exist on an open set `U` and are continuous there, `φ` is differentiable
at every point of `U`, with derivative `h ↦ ∑_k h_k D_k φ(x)`. -/
theorem fact_A_18_hasFDerivAt {K : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin K → ℝ) → F} {U : Set (Fin K → ℝ)} (hU : IsOpen U) (D : Fin K → (Fin K → ℝ) → F)
    (hD : ∀ x ∈ U, ∀ k, HasDerivAt (fun t => φ (update x k t)) (D k x) (x k))
    (hDc : ∀ k, ContinuousOn (D k) U) {x : Fin K → ℝ} (hx : x ∈ U) :
    HasFDerivAt φ (jacobianOfPartials D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  -- The path from `x` to `x + h` changing one coordinate at a time.
  set z : ℕ → (Fin K → ℝ) → Fin K → ℝ := fun j h i => x i + if (i : ℕ) < j then h i else 0
    with hz
  have hz0 : ∀ h, z 0 h = x := fun h => by funext i; simp [z]
  have hzK : ∀ h, z K h = x + h := fun h => by funext i; simp [z, i.isLt]
  have hself : ∀ j (hj : j < K) h, z j h ⟨j, hj⟩ = x ⟨j, hj⟩ := fun j hj h => by simp [z]
  have hsucc : ∀ j (hj : j < K) h,
      update (z j h) ⟨j, hj⟩ (x ⟨j, hj⟩ + h ⟨j, hj⟩) = z (j + 1) h := by
    intro j hj h
    funext i
    rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simp [z]
    · have hi' : (i : ℕ) ≠ j := fun h' => hi (Fin.ext h')
      have hiff : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
      simp only [update_of_ne hi, z, hiff]
  -- The linear part as a sum over `range K`.
  set Dj : ℕ → (Fin K → ℝ) → F := fun j h => if hj : j < K then h ⟨j, hj⟩ • D ⟨j, hj⟩ x else 0
  have hL : ∀ h, (jacobianOfPartials D x) h =
      ∑ j ∈ Finset.range K, Dj j h := by
    intro h
    rw [← Fin.sum_univ_eq_sum_range (fun j => Dj j h)]
    simp [Dj, jacobianOfPartials]
  have hsplit : (fun h => φ (x + h) - φ x - (jacobianOfPartials D x) h)
      = fun h => ∑ j ∈ Finset.range K, (φ (z (j + 1) h) - φ (z j h) - Dj j h) := by
    funext h
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => φ (z j h)), hzK, hz0, hL]
  rw [hsplit]
  refine IsLittleO.fun_sum fun j hj => ?_
  have hjK : j < K := Finset.mem_range.mp hj
  set k : Fin K := ⟨j, hjK⟩ with hk
  -- One coordinate at a time: the one-variable mean value inequality.
  have hDk : ContinuousAt (D k) x := (hDc k).continuousAt (hU.mem_nhds hx)
  rw [isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ q in 𝓝 x, q ∈ U ∧ D k q ∈ Metric.closedBall (D k x) ε :=
    Filter.Eventually.and (hU.mem_nhds hx : ∀ᶠ q in 𝓝 x, q ∈ U)
      (hDk.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  filter_upwards [Metric.ball_mem_nhds (0 : Fin K → ℝ) hδ] with h hh
  have hhδ : ‖h‖ < δ := by simpa using hh
  have hq : ∀ t ∈ uIcc (x k) (x k + h k), dist (update (z j h) k t) x < δ := by
    intro t ht
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun i => ?_) hhδ
    by_cases hi : i = k
    · rw [hi]
      have h1 := abs_sub_left_of_mem_uIcc ht
      rw [add_sub_cancel_left] at h1
      simp only [Pi.sub_apply, update_self, Real.norm_eq_abs]
      exact h1.trans (by simpa using norm_le_pi_norm h k)
    · simp only [Pi.sub_apply, update_of_ne hi, z, add_sub_cancel_left]
      split_ifs
      · exact norm_le_pi_norm h i
      · simp
  set g : ℝ → F := fun t => φ (update (z j h) k t) - t • D k x with hg
  have hgd : ∀ t ∈ uIcc (x k) (x k + h k),
      HasDerivWithinAt g (D k (update (z j h) k t) - D k x) (uIcc (x k) (x k + h k)) t := by
    intro t ht
    have h1 := hD _ (hball (hq t ht)).1 k
    simp only [update_self, update_idem] at h1
    have h2 := h1.sub ((hasDerivAt_id t).smul_const (D k x))
    simp only [one_smul] at h2
    exact h2.hasDerivWithinAt
  have hmv := (convex_uIcc (x k) (x k + h k)).norm_image_sub_le_of_norm_hasDerivWithin_le hgd
    (fun t ht => by
      have := (hball (hq t ht)).2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this) left_mem_uIcc right_mem_uIcc
  have e1 := hsucc j hjK h
  have e2 : update (z j h) k (x k) = z j h := by
    rw [← hself j hjK h]
    exact update_eq_self _ _
  have hT : φ (z (j + 1) h) - φ (z j h) - Dj j h = g (x k + h k) - g (x k) := by
    simp only [g, e2]
    rw [e1]
    simp only [Dj, hjK, ↓reduceDIte, add_smul]
    abel
  rw [hT]
  refine hmv.trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h k) hε.le

/-- Acemoglu, Fact A.18, MS p. 1147 (Exercise A.28): a map `φ : ℝ^K → F` whose partial
derivatives exist and are continuous on an open set `U` is `C¹` on `U`. (For `F = ℝ^{K_Y}`
these are the partial derivatives `φ^j_k` of the components.) -/
theorem fact_A_18 {K : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin K → ℝ) → F} {U : Set (Fin K → ℝ)} (hU : IsOpen U) (D : Fin K → (Fin K → ℝ) → F)
    (hD : ∀ x ∈ U, ∀ k, HasDerivAt (fun t => φ (update x k t)) (D k x) (x k))
    (hDc : ∀ k, ContinuousOn (D k) U) : ContDiffOn ℝ 1 φ U := by
  have hderiv := fun x (hx : x ∈ U) => fact_A_18_hasFDerivAt hU D hD hDc hx
  have hLc : ContinuousOn (fun x => jacobianOfPartials D x) U :=
    continuousOn_finsetSum _ fun k _ =>
      ((ContinuousLinearMap.smulRightL ℝ (Fin K → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k)).continuous
          ).comp_continuousOn (hDc k)
  have h : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) φ U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hLc.congr fun x hx => (hderiv x hx).fderiv
  simpa using h

/-! ### Theorem A.21 -/

/-- Acemoglu, Theorem A.21 (Taylor's theorem II), corrected, MS p. 1147: if `φ : E → ℝ` is
differentiable near `x` and its derivative `φ'` is differentiable at `x` with derivative `φ''`,
then `φ y = φ x + φ'(x)(y - x) + (1/2) φ''(x)(y - x)(y - x) + R` with `R = o(‖y - x‖²)`. -/
theorem theorem_A_21_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ} {φ'' : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (φ' y) y) (hx : HasFDerivAt φ' φ'' x) :
    (fun y => φ y - φ x - φ' x (y - x) - (1 / 2) * φ'' (y - x) (y - x)) =o[𝓝 x]
      fun y => ‖y - x‖ ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  have hlo := hx.isLittleO.def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf.and hlo)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  set u := y - x with hu
  have hun : ‖u‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  set χ : ℝ → ℝ := fun t => φ (x + t • u) - t * φ' x u - (t ^ 2 / 2) * φ'' u u with hχ
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, dist (x + t • u) x < δ := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hun
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt χ
      ((φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u) t := by
    intro t ht
    have hline : HasDerivAt (fun t : ℝ => x + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    have h1 := ((hball (hpt t ht)).1.comp_hasDerivAt t hline)
    have h2 := ((hasDerivAt_id t).mul_const (φ' x u))
    have h3 := (((hasDerivAt_pow 2 t).div_const 2).mul_const (φ'' u u))
    have heq : (φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u =
        φ' (x + t • u) u - 1 * φ' x u - ↑2 * t ^ (2 - 1) / 2 * φ'' u u := by
      simp
    rw [heq]
    exact (h1.sub h2).sub h3
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u‖ ≤ ε * ‖u‖ ^ 2 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have h1 := (hball (hpt t htI)).2
    have h2 : ‖x + t • u - x‖ ≤ ‖u‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1]
      exact mul_le_of_le_one_left (norm_nonneg u) htI.2
    calc ‖(φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u‖
        ≤ ‖φ' (x + t • u) - φ' x - φ'' (x + t • u - x)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖x + t • u - x‖ * ‖u‖ := by gcongr
      _ ≤ ε * ‖u‖ * ‖u‖ := by gcongr
      _ = ε * ‖u‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1 (right_mem_Icc.mpr zero_le_one)
  have hval : χ 1 - χ 0 = φ y - φ x - φ' x u - (1 / 2) * φ'' u u := by
    simp only [χ, one_smul, zero_smul, add_zero, hu, add_sub_cancel]
    ring
  rw [hval, sub_zero, mul_one] at hmvt
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖y - x‖ ^ 2)]
  exact hmvt

/-- Acemoglu, Theorem A.21 (Taylor's theorem II), corrected, MS p. 1147: for `φ : ℝ^K → ℝ` that
is `C²` at `x`,
`φ y = φ x + Dφ(x)(y - x) + (1/2) (y - x)ᵀ D²φ(x) (y - x) + R` with `R / ‖y - x‖² → 0`. -/
theorem theorem_A_21 {K : ℕ} {φ : EuclideanSpace ℝ (Fin K) → ℝ} {x : EuclideanSpace ℝ (Fin K)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (fun y => φ y - φ x - fderiv ℝ φ x (y - x) -
      (1 / 2) * fderiv ℝ (fderiv ℝ φ) x (y - x) (y - x)) =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  have hf : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (fderiv ℝ φ y) y := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  have hx : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  exact theorem_A_21_of_hasFDerivAt hf hx

/-- An `o(|y|^n)` function cannot equal `c |y|^n`-sized values at points arbitrarily close to
`0`: if `R y = c * y ^ n` near `0` with `c ≠ 0`, then `R` is not `o(|y|^n)`. -/
theorem severalVar_not_isLittleO_pow {R : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) {n : ℕ}
    (hR : ∀ y, R y = c * y ^ n) : ¬ R =o[𝓝 0] fun y => |y - 0| ^ n := by
  intro h
  have hpos : 0 < |c| / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h.bound hpos)
  have hy : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have h1 := hball hy
  rw [hR, sub_zero, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow, abs_abs] at h1
  have h2 : 0 < |δ / 2| ^ n := by positivity
  nlinarith [abs_pos.mpr hc]

/-- Acemoglu, Theorem A.21, MS p. 1147: the printed statement (no `1/2`, remainder
`o(‖y - x‖³)`) is false. In dimension one, where `Dφ(x)ᵀ(y - x) = φ'(x)(y - x)` and
`(y - x)ᵀD²φ(x)(y - x) = φ''(x)(y - x)²`, take `φ = x³` at `x = 0`: the remainder is `y³`. -/
theorem theorem_A_21_printed_false :
    ¬ ∀ φ : ℝ → ℝ, ContDiff ℝ 3 φ → ∀ x : ℝ,
      (fun y => φ y - φ x - deriv φ x * (y - x) - deriv (deriv φ) x * (y - x) ^ 2) =o[𝓝 x]
        fun y => |y - x| ^ 3 := by
  intro h
  have h1 := h (fun y => y ^ 3) (contDiff_id.pow 3) 0
  have hd : deriv (fun y : ℝ => y ^ 3) = fun y => 3 * y ^ 2 := by
    funext y
    simp
  have hdd : deriv (fun y : ℝ => 3 * y ^ 2) 0 = 0 := by simp
  rw [hd, hdd] at h1
  exact severalVar_not_isLittleO_pow (c := 1) one_ne_zero (fun y => by simp) h1

/-- Acemoglu, Theorem A.21, MS p. 1147: without the factor `1/2` the expansion fails even with a
remainder `o(‖y - x‖²)`: for `φ = x²` at `0` the remainder is `-y²`. -/
theorem theorem_A_21_missing_half_false :
    ¬ ∀ φ : ℝ → ℝ, ContDiff ℝ 3 φ → ∀ x : ℝ,
      (fun y => φ y - φ x - deriv φ x * (y - x) - deriv (deriv φ) x * (y - x) ^ 2) =o[𝓝 x]
        fun y => |y - x| ^ 2 := by
  intro h
  have h1 := h (fun y => y ^ 2) (contDiff_id.pow 2) 0
  have hd : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
    funext y
    simp
  have hdd : deriv (fun y : ℝ => 2 * y) 0 = 2 := by simp
  rw [hd, hdd] at h1
  exact severalVar_not_isLittleO_pow (c := -1) (by norm_num) (fun y => by ring) h1

/-! ### Theorems A.22 and A.23 -/

/-- Acemoglu, Theorem A.22 (inverse function theorem), MS p. 1148: if `φ : ℝ^K → ℝ^K` is `C¹`
and its Jacobian at `x*` is invertible, there are open sets `X' ∋ x*` and `X'' ∋ φ x*` with `φ`
one-to-one on `X'`, `φ(X') = X''`, and an inverse `φ⁻¹` that is `C¹` on `X''`. -/
theorem theorem_A_22 {K : ℕ} {φ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hφ : ContDiff ℝ 1 φ) {x₀ : EuclideanSpace ℝ (Fin K)}
    (hJ : ∃ e : EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K),
      fderiv ℝ φ x₀ = (e : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))) :
    ∃ X' X'' : Set (EuclideanSpace ℝ (Fin K)), IsOpen X' ∧ IsOpen X'' ∧ x₀ ∈ X' ∧ φ x₀ ∈ X'' ∧
      InjOn φ X' ∧ φ '' X' = X'' ∧
      ∃ ψ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K), (∀ x ∈ X', ψ (φ x) = x) ∧
        (∀ y ∈ X'', φ (ψ y) = y) ∧ ContDiffOn ℝ 1 ψ X'' := by
  obtain ⟨e₀, he₀⟩ := hJ
  have hf' : HasFDerivAt φ (e₀ : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) x₀ := by
    rw [← he₀]
    exact (hφ.differentiable (by simp) x₀).hasFDerivAt
  set W := fderiv ℝ φ ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K))
    → EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) with hW
  have hWo : IsOpen W :=
    ContinuousLinearEquiv.isOpen.preimage (hφ.continuous_fderiv (by simp))
  have hx₀W : x₀ ∈ W := ⟨e₀, he₀.symm⟩
  set P := (hφ.contDiffAt (x := x₀)).toOpenPartialHomeomorph φ hf' (by simp)
  set Q := P.restrOpen W hWo
  have hQ : (Q : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) = φ := rfl
  refine ⟨Q.source, Q.target, Q.open_source, Q.open_target, ?_, ?_, ?_, ?_, Q.symm,
    fun x hx => Q.left_inv hx, fun y hy => Q.right_inv hy, ?_⟩
  · rw [P.restrOpen_source]
    exact ⟨(hφ.contDiffAt).mem_toOpenPartialHomeomorph_source hf' (by simp), hx₀W⟩
  · rw [← hQ]
    exact Q.map_source (by
      rw [P.restrOpen_source]
      exact ⟨(hφ.contDiffAt).mem_toOpenPartialHomeomorph_source hf' (by simp), hx₀W⟩)
  · rw [← hQ]
    exact Q.injOn
  · rw [← hQ]
    exact Q.image_source_eq_target
  · intro y hy
    have hs : Q.symm y ∈ Q.source := Q.map_target hy
    rw [P.restrOpen_source] at hs
    obtain ⟨e, he⟩ := hs.2
    have hd : HasFDerivAt Q (e : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
        (Q.symm y) := by
      rw [hQ, he]
      exact (hφ.differentiable (by simp) _).hasFDerivAt
    exact (Q.contDiffAt_symm hy hd hφ.contDiffAt).contDiffWithinAt

/-- Acemoglu, Theorem A.23 (implicit function theorem), MS p. 1148: let `φ : ℝ^{K_X} × ℝ^{K_Y} →
ℝ^{K_Y}` be `C¹` at `(x*, y*)` with `φ(x*, y*) = 0` and `D_y φ(x*, y*)` invertible. Then there
are an open `X' ∋ x*` and a `C¹` map `γ` on `X'` with `γ x* = y*` and `φ(x, γ x) = 0` on `X'`
(equation (A.4)); `γ` has derivative `-(D_y φ)⁻¹ D_x φ` at `x*`; and near `(x*, y*)` the zeros
of `φ` are exactly the graph of `γ`. -/
theorem theorem_A_23 {KX KY : ℕ}
    {φ : EuclideanSpace ℝ (Fin KX) × EuclideanSpace ℝ (Fin KY) → EuclideanSpace ℝ (Fin KY)}
    {x₀ : EuclideanSpace ℝ (Fin KX)} {y₀ : EuclideanSpace ℝ (Fin KY)}
    (hφ : ContDiffAt ℝ 1 φ (x₀, y₀)) (h0 : φ (x₀, y₀) = 0)
    (hJ : (fderiv ℝ φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible) :
    ∃ X' : Set (EuclideanSpace ℝ (Fin KX)), IsOpen X' ∧ x₀ ∈ X' ∧
      ∃ γ : EuclideanSpace ℝ (Fin KX) → EuclideanSpace ℝ (Fin KY), γ x₀ = y₀ ∧
        ContDiffOn ℝ 1 γ X' ∧ (∀ x ∈ X', φ (x, γ x) = 0) ∧
        HasFDerivAt γ (-(fderiv ℝ φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ _ _).inverse ∘L
          (fderiv ℝ φ (x₀, y₀) ∘L ContinuousLinearMap.inl ℝ _ _)) x₀ ∧
        ∀ᶠ p in 𝓝 (x₀, y₀), φ p = 0 ↔ γ p.1 = p.2 := by
  set γ := hφ.implicitFunction one_ne_zero hJ
  have hγ0 : γ x₀ = y₀ := hφ.implicitFunction_apply_self one_ne_zero hJ
  have hev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 γ x ∧ φ (x, γ x) = 0 := by
    filter_upwards [(hφ.contDiffAt_implicitFunction one_ne_zero hJ).eventually (by simp),
      hφ.eventually_apply_implicitFunction one_ne_zero hJ] with x h1 h2
    exact ⟨h1, by rw [h2, h0]⟩
  refine ⟨interior {x | ContDiffAt ℝ 1 γ x ∧ φ (x, γ x) = 0}, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hev, γ, hγ0, fun x hx => (interior_subset hx).1.contDiffWithinAt,
    fun x hx => (interior_subset hx).2,
    (hφ.hasStrictFDerivAt_implicitFunction one_ne_zero hJ).hasFDerivAt, ?_⟩
  filter_upwards [hφ.eventually_apply_eq_iff_implicitFunction one_ne_zero hJ] with p hp
  rw [h0] at hp
  exact hp

/-- Acemoglu, Theorem A.23, MS p. 1148, uniqueness: any map `γ'` continuous at `x*` with
`γ' x* = y*` and `φ(x, γ' x) = 0` near `x*` coincides with the implicit function near `x*`. -/
theorem theorem_A_23_unique {KX KY : ℕ}
    {φ : EuclideanSpace ℝ (Fin KX) × EuclideanSpace ℝ (Fin KY) → EuclideanSpace ℝ (Fin KY)}
    {x₀ : EuclideanSpace ℝ (Fin KX)} {y₀ : EuclideanSpace ℝ (Fin KY)}
    {γ γ' : EuclideanSpace ℝ (Fin KX) → EuclideanSpace ℝ (Fin KY)}
    (hγ : ∀ᶠ p in 𝓝 (x₀, y₀), φ p = 0 ↔ γ p.1 = p.2) (hγ'c : ContinuousAt γ' x₀)
    (hγ'0 : γ' x₀ = y₀) (hγ' : ∀ᶠ x in 𝓝 x₀, φ (x, γ' x) = 0) : ∀ᶠ x in 𝓝 x₀, γ x = γ' x := by
  have ht : Tendsto (fun x => (x, γ' x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
    rw [← hγ'0]
    exact (continuousAt_id.prodMk hγ'c).tendsto
  filter_upwards [ht hγ, hγ'] with x h1 h2
  exact h1.mp h2

end Acemoglu.RealAnalysis
