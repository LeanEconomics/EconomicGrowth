/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDifferentialEquations

/-!
# Linear and linearised stability of differential equations (Acemoglu §2.5, Theorems 2.4–2.5)

Acemoglu, *Introduction to Modern Economic Growth*, §2.5, MS pp. 59–60. The hypothesis "all
eigenvalues of `A` have negative real parts" is `IsHurwitzMatrix A` (complex roots of
`det(A - μ I) = 0`, as Appendix B's `IsHyperbolic`).

* Key lemma: for Hurwitz `A`, `exp(tA) v → 0` for every `v ∈ ℝⁿ` (`hurwitz_exp_apply_tendsto`) and
  `‖exp(tA)‖ → 0` (`hurwitz_exp_norm_tendsto`). Proof: complexify, decompose into generalised
  eigenspaces (`Module.End.iSup_maxGenEigenspace_eq_top`); on the generalised eigenspace of `μ`,
  `exp(tA) w = e^{μt} Σ_{j<k} t^j/j! (A - μ)^j w` (`hurwitz_genEigen_tendsto`), which decays since
  `Re μ < 0`; the real and complex flows agree by uniqueness for linear systems (Appendix B).
* Theorem 2.4: `theorem_2_4` (every solution of `ẋ = Ax + b` on `[0, ∞)` tends to `x*`), with the
  steady state `theorem_2_4_steady_state` (`A` is invertible). Solutions on `[0, ∞)` are
  `exp(tA) x(0)`: `hurwitz_solution_eq_exp`.
* Theorem 2.5: `theorem_2_5` (open neighbourhood form), `theorem_2_5_bound` (with
  `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖`), `theorem_2_5_jacobian` (`A` defined as the Jacobian of `G`).
  The general Banach-space statement `hurwitz_local_stability` assumes only `G` differentiable at
  `x*` with derivative `L` and `‖exp(tL)‖ → 0`; its proof compares the solution with the linear
  flow on a window `[0, T]` with `‖exp(TL)‖ ≤ 1/4` (barrier estimate `hurwitz_step_growth`,
  Grönwall `hurwitz_step_contract`) and iterates the halving.
* Non-vacuity: `hurwitz_neg_one`, and the Jordan block `hurwitz_jordan_block`, which is Hurwitz but
  not dissipative (`hurwitz_jordan_block_not_dissipative`), so it is outside Appendix B's
  `section_B_4_local_stability`.
-/

namespace Acemoglu.Solow

open Filter Topology Set NormedSpace Matrix
open Acemoglu.DifferentialEquations

section LinearStability

variable {n : ℕ}

/-- Acemoglu, §2.5, MS p. 59 (hypothesis of Theorems 2.4 and 2.5): every (complex) eigenvalue of
the real matrix `A` has negative real part, written with the characteristic equation
`det(A - μ I) = 0` as in Appendix B (`IsHyperbolic`). -/
def IsHurwitzMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ) - μ • 1).det = 0 → μ.re < 0

/-- A complex matrix acting on `ℂⁿ` as a continuous linear map. -/
noncomputable def hurwitzCLMc (M : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

theorem hurwitzCLMc_apply (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hurwitzCLMc M v = M *ᵥ v := rfl

theorem hurwitz_smul_eq (c : ℂ) (X : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    c • X = algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) c * X := by
  ext v i
  simp

theorem hurwitz_algebraMap_mul_apply (c : ℂ) (X : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (v : Fin n → ℂ) : (algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) c * X) v = c • X v := by
  simp

theorem hurwitz_pow_apply (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (j : ℕ) (v : Fin n → ℂ) :
    ((hurwitzCLMc M - μ • 1) ^ j) v = ((M - μ • 1) ^ j) *ᵥ v := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    have h1 : ((hurwitzCLMc M - μ • 1) ^ (j + 1)) v =
        ((hurwitzCLMc M - μ • 1) ^ j) ((hurwitzCLMc M - μ • 1) v) := by
      rw [pow_succ]
      simp
    rw [h1, ih, pow_succ, ← Matrix.mulVec_mulVec]
    congr 1
    simp [hurwitzCLMc_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- `t^j e^{r t} → 0` for `r < 0`. -/
theorem hurwitz_pow_mul_exp_tendsto (j : ℕ) {r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ => t ^ j * Real.exp (t * r)) atTop (𝓝 0) := by
  have hc : 0 < -r := by linarith
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h.const_mul ((-r)⁻¹ ^ j)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp_def, id]
  have e1 : (-r)⁻¹ ^ j * (-r * t) ^ j = t ^ j := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  have e2 : -(-r * t) = t * r := by ring
  rw [← mul_assoc, e1, e2]

/-- The exponential series applied to a vector killed by `N^k` is a finite sum. -/
theorem hurwitz_exp_apply_eq_sum (N : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (k : ℕ) (w : Fin n → ℂ)
    (hw : ∀ j, k ≤ j → (N ^ j) w = 0) (s : ℂ) :
    exp (s • N) w = ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹ * s ^ j) • (N ^ j) w := by
  have hterm : ∀ j : ℕ, (((j.factorial : ℂ)⁻¹ • (s • N) ^ j) w) =
      ((j.factorial : ℂ)⁻¹ * s ^ j) • (N ^ j) w := by
    intro j
    rw [hurwitz_smul_eq s N, Commute.mul_pow (Algebra.commutes s N), ← map_pow,
      Algebra.smul_def ((j.factorial : ℂ)⁻¹)
        (algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (s ^ j) * N ^ j),
      ← mul_assoc, ← map_mul, hurwitz_algebraMap_mul_apply]
  rw [congrFun (exp_eq_tsum ℂ) (s • N), tsum_apply (expSeries_summable' (𝕂 := ℂ) (s • N))]
  rw [tsum_eq_sum (s := Finset.range k)]
  · exact Finset.sum_congr rfl fun j _ => hterm j
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [hterm j, hw j hj, smul_zero]

/-- Decay of `exp(tM) w` for a generalised eigenvector `w` of an eigenvalue with negative real
part. -/
theorem hurwitz_genEigen_tendsto (M : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ} (hμ : μ.re < 0) (k : ℕ)
    (w : Fin n → ℂ) (hw : ((M - μ • 1) ^ k) *ᵥ w = 0) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) w) atTop (𝓝 0) := by
  set N := hurwitzCLMc M - μ • (1 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) with hNdef
  have hN : ∀ j, k ≤ j → (N ^ j) w = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hNdef, hurwitz_pow_apply, add_comm, pow_add, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_zero]
  have hsplit : ∀ t : ℝ, exp ((t : ℂ) • hurwitzCLMc M) w =
      Complex.exp (t * μ) • exp ((t : ℂ) • N) w := by
    intro t
    have hM : (t : ℂ) • hurwitzCLMc M =
        algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ((t : ℂ) * μ) + (t : ℂ) • N := by
      ext v i
      simp [hNdef]
      ring
    have hc : Commute (algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ((t : ℂ) * μ))
        ((t : ℂ) • N) :=
      Algebra.commutes _ _
    let : NormedAlgebra ℚ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
      NormedAlgebra.restrictScalars ℚ ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    rw [hM, NormedSpace.exp_add_of_commute hc, ← algebraMap_exp_comm, hurwitz_algebraMap_mul_apply,
      Complex.exp_eq_exp_ℂ]
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • hurwitzCLMc M) w‖ ≤
      ∑ j ∈ Finset.range k, (t ^ j * Real.exp (t * μ.re)) * ‖(N ^ j) w‖ := by
    intro t ht
    rw [hsplit, norm_smul, Complex.norm_exp, hurwitz_exp_apply_eq_sum N k w hN,
      Complex.re_ofReal_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht, Complex.norm_natCast]
    have hf : (j.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
    have h1 : (j.factorial : ℝ)⁻¹ * t ^ j ≤ t ^ j := by
      have := pow_nonneg ht j
      nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) j.factorial)]
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg ((N ^ j) w))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (t * μ.re)).le
    linarith [h3]
  have hlim : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range k,
      (t ^ j * Real.exp (t * μ.re)) * ‖(N ^ j) w‖) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range k) fun j _ =>
      (hurwitz_pow_mul_exp_tendsto j hμ).mul_const ‖(N ^ j) w‖
    simpa using this
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0, hbound⟩) hlim

/-- Every solution of the complex linear system `z' = M z` decays when every eigenvalue of `M` has
negative real part: decompose `w` into generalised eigenvectors. -/
theorem hurwitz_complex_tendsto (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ μ : ℂ, (M - μ • 1).det = 0 → μ.re < 0) (w : Fin n → ℂ) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) w) atTop (𝓝 0) := by
  have hw : w ∈ ⨆ μ, Module.End.maxGenEigenspace (Matrix.toLin' M) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    trivial
  refine Submodule.iSup_induction _
    (motive := fun w => Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) w) atTop (𝓝 0))
    hw ?_ ?_ ?_
  · intro μ v hv
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
    have hk' : ((M - μ • 1) ^ k) *ᵥ v = 0 := by
      have e : (Matrix.toLin' M - μ • 1) ^ k = Matrix.toLin' ((M - μ • 1) ^ k) := by
        rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
        rfl
      rw [e, Matrix.toLin'_apply] at hk
      exact hk
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hdet : (M - μ • 1).det = 0 := by
        have h1 : ((M - μ • 1) ^ k).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hk'⟩
        rw [Matrix.det_pow] at h1
        exact pow_eq_zero_iff'.mp h1 |>.1
      exact hurwitz_genEigen_tendsto M (hM μ hdet) k v hk'
  · simp
  · intro x y hx hy
    simpa using hx.add hy

/-- The complexification map `ℝⁿ → ℂⁿ`. -/
noncomputable def hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem hurwitzComplexify_apply (u : Fin n → ℝ) (i : Fin n) :
    hurwitzComplexify u i = (u i : ℂ) := rfl

/-- **Key lemma for Theorem 2.4.** If `A` is Hurwitz then `exp(tA) v → 0` for every `v ∈ ℝⁿ`. -/
theorem hurwitz_exp_apply_tendsto {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (v : Fin n → ℝ) :
    Tendsto (fun t : ℝ => exp (t • matrixCLM A) v) atTop (𝓝 0) := by
  set M := A.map (algebraMap ℝ ℂ) with hMdef
  set C := (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ))
  have hC : ∀ u, C (A *ᵥ u) = M *ᵥ C u := by
    intro u
    funext i
    exact RingHom.map_mulVec (algebraMap ℝ ℂ) A u i
  set Lc := (hurwitzCLMc M).restrictScalars ℝ
  set z := fun t : ℝ => C (exp (t • matrixCLM A) v) with hzdef
  set Z := fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) (C v) with hZdef
  have hz : ∀ t, HasDerivAt z (Lc (z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matrixCLM A) t).clm_apply
      (hasDerivAt_const t v)
    have h2 := C.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    simp [Lc, z, matrixCLM_apply, hC, hurwitzCLMc_apply]
  have hZ : ∀ t, HasDerivAt Z (Lc (Z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (hurwitzCLMc M) (t : ℂ)).clm_apply
      (hasDerivAt_const (t : ℂ) (C v))
    have h2 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    have hcs : ((t : ℂ) • hurwitzCLMc M) = (t • hurwitzCLMc M) := by
      ext u i
      simp
    refine h2.congr_deriv ?_
    simp [Lc, Z, hcs]
  have heq : z = Z :=
    linearODE_unique (fun _ => Lc) continuous_const hz hZ (t₀ := 0) (by
      have h0 : ((0 : ℝ) : ℂ) • hurwitzCLMc M = 0 := by
        ext u i
        simp
      simp only [z, Z, zero_smul, NormedSpace.exp_zero, h0]
      rfl)
  have hR : Continuous (fun w : Fin n → ℂ => fun i => (w i).re) := by fun_prop
  have hlim := (hR.tendsto 0).comp (hurwitz_complex_tendsto M hA (C v))
  have hRC : ∀ u : Fin n → ℝ, (fun i => (C u i).re) = u := by
    intro u
    funext i
    simp [C, hurwitzComplexify_apply]
  refine (hlim.congr fun t => ?_).trans (le_of_eq (congrArg 𝓝 (funext fun i => by simp)))
  change (fun i => (Z t i).re) = _
  rw [← heq]
  exact hRC _

/-- On `ℝⁿ` with the sup norm, the operator norm is at most the sum of the norms of the images of
the standard basis vectors. -/
theorem hurwitz_opNorm_le_sum (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    ‖T‖ ≤ ∑ j, ‖T (Pi.single j 1)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℝ) := by
    funext i
    simp [Pi.single_apply]
  calc ‖T x‖ = ‖∑ j, x j • T (Pi.single j 1)‖ := by
        conv_lhs => rw [hx]
        simp [map_sum, map_smul]
    _ ≤ ∑ j, ‖x j • T (Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖x‖ * ‖T (Pi.single j 1)‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg _)
    _ = (∑ j, ‖T (Pi.single j 1)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- If `A` is Hurwitz then `‖exp(tA)‖ → 0`. -/
theorem hurwitz_exp_norm_tendsto {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A) :
    Tendsto (fun t : ℝ => ‖exp (t • matrixCLM A)‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ => ∑ j, ‖exp (t • matrixCLM A) (Pi.single j 1)‖) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
      (hurwitz_exp_apply_tendsto hA (Pi.single j 1)).norm
    simpa using this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hurwitz_opNorm_le_sum _) hsum

/-- A solution of `y' = L y` on `[0, ∞)` is `y(t) = exp(tL) y(0)` there. -/
theorem hurwitz_solution_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) {y : ℝ → E} (hy : ∀ t, 0 ≤ t → HasDerivAt y (L (y t)) t)
    {t : ℝ} (ht : 0 ≤ t) : y t = exp (t • L) (y 0) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  set w := fun s : ℝ => exp ((-s) • L) (y s) with hwdef
  have hw : ∀ s, 0 ≤ s → HasDerivAt w 0 s := by
    intro s hs
    have h0 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L (-s)).scomp s (hasDerivAt_neg s)
    have h1 : HasDerivAt (fun s : ℝ => exp ((-s) • L)) (-(L * exp ((-s) • L))) s :=
      h0.congr_deriv (by simp)
    have h2 := h1.clm_apply (hy s hs)
    refine h2.congr_deriv ?_
    have hc : Commute L (exp ((-s) • L)) := ((Commute.refl L).smul_right (-s)).exp_right
    have e1 : exp ((-s) • L) (L (y s)) = (L * exp ((-s) • L)) (y s) := by
      rw [hc.eq]
      rfl
    rw [e1, _root_.neg_apply, neg_add_cancel]
  have hconst := constant_of_has_deriv_right_zero (f := w) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun s hs => hw s hs.1)
    (fun s hs => (hw s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hinv : exp (t • L) * exp ((-t) • L) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl L).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have h0 : w 0 = y 0 := by simp [w]
  calc y t = (exp (t • L) * exp ((-t) • L)) (y t) := by rw [hinv]; rfl
    _ = exp (t • L) (w t) := rfl
    _ = exp (t • L) (y 0) := by rw [hconst, h0]

/-- Acemoglu, Theorem 2.4, MS p. 59, steady state: a Hurwitz matrix is invertible, so
`A x* + b = 0` has exactly one solution `x* = -A⁻¹ b`. -/
theorem theorem_2_4_steady_state {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (b : Fin n → ℝ) : ∃! xs : Fin n → ℝ, A *ᵥ xs + b = 0 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A.map (algebraMap ℝ ℂ) - (0 : ℂ) • 1).det = 0 := by
      have e : (A.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ A.det :=
        (RingHom.map_det (algebraMap ℝ ℂ) A).symm
      rw [zero_smul, sub_zero, e, h0, map_zero]
    have := hA 0 h1
    simp at this
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨-(A⁻¹ *ᵥ b), ?_, fun y (hy : A *ᵥ y + b = 0) => ?_⟩
  · change A *ᵥ -(A⁻¹ *ᵥ b) + b = 0
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec,
      neg_add_cancel]
  · have h1 : A *ᵥ y = -b := eq_neg_of_add_eq_zero_left hy
    calc y = (A⁻¹ * A) *ᵥ y := by rw [Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
      _ = -(A⁻¹ *ᵥ b) := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_neg]

/-- Acemoglu, Theorem 2.4, MS p. 59: if every eigenvalue of `A` has negative real part, every
solution of `ẋ = A x + b` (on `[0, ∞)`, from any initial value) converges to the steady state
`x*` with `A x* + b = 0`. Proved from the generalised eigenspace decomposition of the
complexified matrix (`hurwitz_exp_apply_tendsto`). -/
theorem theorem_2_4 {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = 0) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + b) t) : Tendsto x atTop (𝓝 xs) := by
  set y := fun t => x t - xs
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (matrixCLM A (y t)) t := by
    intro t ht
    refine ((hx t ht).sub_const xs).congr_deriv ?_
    rw [matrixCLM_apply, Matrix.mulVec_sub]
    have : b = -(A *ᵥ xs) := eq_neg_of_add_eq_zero_right hxs
    rw [this]
    abel
  have hlim := hurwitz_exp_apply_tendsto hA (y 0)
  have hy' : Tendsto y atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hurwitz_solution_eq_exp (matrixCLM A) hy ht).symm
  have := hy'.add_const xs
  simpa [y] using this

/-- First step of the linearised stability argument: as long as `‖x(0) - x*‖ e^{(‖L‖+2)T} < δ`,
where the remainder `G(y) - L(y - x*)` is at most `ε ‖y - x*‖ ≤ ‖y - x*‖` on the `δ`-ball, the
solution grows at most like `e^{(‖L‖+2)t}` on `[0, T]` (barrier argument). -/
theorem hurwitz_step_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (L : E →L[ℝ] E) (xs : E) {ε δ : ℝ} (hε : ε ≤ 1)
    (hrem : ∀ y, ‖y - xs‖ < δ → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖) {T : ℝ}
    (x : ℝ → E) (hx : ∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t)
    (hx0 : ‖x 0 - xs‖ * Real.exp ((‖L‖ + 2) * T) < δ) :
    ∀ t ∈ Icc 0 T, ‖x t - xs‖ ≤ ‖x 0 - xs‖ * Real.exp ((‖L‖ + 2) * t) := by
  intro t ht
  set K := ‖L‖ + 2 with hK
  have hKpos : 0 < K := by positivity
  have heT : 0 < Real.exp (K * T) := Real.exp_pos _
  have het : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKpos.le)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set gap := δ - ‖x 0 - xs‖ * Real.exp (K * T) with hgap
  have hgap0 : 0 < gap := by linarith
  set η' := min (η / Real.exp (K * T)) (gap / 2 / Real.exp (K * T)) with hη'
  have hη'pos : 0 < η' := lt_min (div_pos hη heT) (div_pos (half_pos hgap0) heT)
  have hη'1 : η' * Real.exp (K * T) ≤ η := by
    have := mul_le_mul_of_nonneg_right (min_le_left (η / Real.exp (K * T))
      (gap / 2 / Real.exp (K * T))) heT.le
    rwa [div_mul_cancel₀ _ heT.ne'] at this
  have hη'2 : η' * Real.exp (K * T) ≤ gap / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (η / Real.exp (K * T))
      (gap / 2 / Real.exp (K * T))) heT.le
    rwa [div_mul_cancel₀ _ heT.ne'] at this
  set c := ‖x 0 - xs‖ + η' with hc
  have hcpos : 0 < c := by positivity
  have hcδ : c * Real.exp (K * T) < δ := by
    rw [hc, add_mul]
    linarith
  have hB : ∀ s, HasDerivAt (fun s => c * Real.exp (K * s)) (K * (c * Real.exp (K * s))) s := by
    intro s
    refine (((hasDerivAt_id s).const_mul K).exp.const_mul c).congr_deriv ?_
    simp only [id]
    ring
  have hmain := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := 0) (b := T)
    (f := fun s => x s - xs) (f' := fun s => G (x s))
    (HasDerivAt.continuousOn fun s hs => (hx s hs.1).sub_const xs)
    (fun s hs => ((hx s hs.1).sub_const xs).hasDerivWithinAt)
    (B := fun s => c * Real.exp (K * s)) (by simp [hc, hη'pos.le]) hB ?_ ht
  · have h1 : c * Real.exp (K * t) = ‖x 0 - xs‖ * Real.exp (K * t) + η' * Real.exp (K * t) := by
      rw [hc, add_mul]
    have h2 : η' * Real.exp (K * t) ≤ η' * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left het hη'pos.le
    linarith
  · intro s hs hEq
    have hes : Real.exp (K * s) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hKpos.le)
    have hBs : c * Real.exp (K * s) ≤ c * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left hes hcpos.le
    have hlt : ‖x s - xs‖ < δ := by rw [hEq]; linarith
    have hr := hrem (x s) hlt
    have hLx : ‖L (x s - xs)‖ ≤ ‖L‖ * ‖x s - xs‖ := L.le_opNorm _
    have htri : ‖G (x s)‖ ≤ ‖G (x s) - L (x s - xs)‖ + ‖L (x s - xs)‖ := by
      have := norm_add_le (G (x s) - L (x s - xs)) (L (x s - xs))
      simpa using this
    have hεn : ε * ‖x s - xs‖ ≤ ‖x s - xs‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hε
    have hpos : 0 < c * Real.exp (K * s) := mul_pos hcpos (Real.exp_pos _)
    rw [hEq] at hLx hεn
    rw [hK]
    nlinarith

/-- Second step: compared with the linear flow `exp(tL)(x(0) - x*)`, the error on `[0, T]` is at
most `ε M² ‖x(0) - x*‖` with `M = e^{(‖L‖+2)T}` (Grönwall); if moreover `‖exp(TL)‖ ≤ 1/4` and
`ε M² ≤ 1/4`, the distance to `x*` halves over `[0, T]`. -/
theorem hurwitz_step_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E → E) (L : E →L[ℝ] E) (xs : E) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hrem : ∀ y, ‖y - xs‖ < δ → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖) {T : ℝ} (hT : 0 ≤ T)
    (hTL : ‖exp (T • L)‖ ≤ 1 / 4)
    (hεM : ε * Real.exp ((‖L‖ + 2) * T) ^ 2 ≤ 1 / 4)
    (x : ℝ → E) (hx : ∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t)
    (hx0 : ‖x 0 - xs‖ * Real.exp ((‖L‖ + 2) * T) < δ) :
    ‖x T - xs‖ ≤ 1 / 2 * ‖x 0 - xs‖ := by
  set y0 := x 0 - xs with hy0
  set M := Real.exp ((‖L‖ + 2) * T) with hM
  have hgrow := hurwitz_step_growth G L xs hε hrem x hx hx0
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hin : ∀ s ∈ Icc 0 T, ‖x s - xs‖ ≤ M * ‖y0‖ ∧ ‖x s - xs‖ < δ := by
    intro s hs
    have h1 := hgrow s hs
    have h2 : Real.exp ((‖L‖ + 2) * s) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg y0)
    constructor <;> nlinarith
  set e := fun s : ℝ => (x s - xs) - exp (s • L) y0 with hedef
  have hde : ∀ s, 0 ≤ s → HasDerivAt e (G (x s) - L (exp (s • L) y0)) s := by
    intro s hs
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s y0)
    refine ((hx s hs).sub_const xs).sub (h1.congr_deriv ?_)
    simp
  set K := ‖L‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := T)
    (δ := 0) (K := K) (ε := ε * (M * ‖y0‖))
    (HasDerivAt.continuousOn fun s hs => hde s hs.1)
    (fun s hs => (hde s hs.1).hasDerivWithinAt) (by simp [e, hy0]) ?_ T ⟨hT, le_rfl⟩
  · rw [gronwallBound_of_K_ne_0 hKpos.ne'] at hgr
    simp only [sub_zero, zero_mul, zero_add] at hgr
    have hexpK : Real.exp (K * T) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hT)
    have hK1 : 1 ≤ K := by linarith [norm_nonneg L]
    have hA : 0 ≤ ε * (M * ‖y0‖) := by positivity
    have hdiv : ε * (M * ‖y0‖) / K ≤ ε * (M * ‖y0‖) := div_le_self hA hK1
    have hb : ε * (M * ‖y0‖) / K * (Real.exp (K * T) - 1) ≤ ε * (M * ‖y0‖) * M := by
      have h1 : Real.exp (K * T) - 1 ≤ M := by linarith
      have h2 : 0 ≤ Real.exp (K * T) - 1 := by linarith [Real.one_le_exp (by positivity :
        0 ≤ K * T)]
      calc ε * (M * ‖y0‖) / K * (Real.exp (K * T) - 1)
          ≤ ε * (M * ‖y0‖) * (Real.exp (K * T) - 1) := mul_le_mul_of_nonneg_right hdiv h2
        _ ≤ ε * (M * ‖y0‖) * M := mul_le_mul_of_nonneg_left h1 hA
    have heT : ‖e T‖ ≤ 1 / 4 * ‖y0‖ := by
      have : ε * (M * ‖y0‖) * M = (ε * M ^ 2) * ‖y0‖ := by ring
      have h4 := mul_le_mul_of_nonneg_right hεM (norm_nonneg y0)
      linarith
    have hsplit : x T - xs = exp (T • L) y0 + e T := by simp [e]
    have hlin : ‖exp (T • L) y0‖ ≤ 1 / 4 * ‖y0‖ :=
      ((exp (T • L)).le_opNorm y0).trans (mul_le_mul_of_nonneg_right hTL (norm_nonneg _))
    rw [hsplit]
    linarith [norm_add_le (exp (T • L) y0) (e T)]
  · intro s hs
    obtain ⟨hb1, hb2⟩ := hin s (Ico_subset_Icc_self hs)
    have hr := hrem (x s) hb2
    have heq : G (x s) - L (exp (s • L) y0) = L (e s) + (G (x s) - L (x s - xs)) := by
      simp only [e, map_sub]
      abel
    rw [heq]
    have h1 := norm_add_le (L (e s)) (G (x s) - L (x s - xs))
    have h2 : ‖L (e s)‖ ≤ ‖L‖ * ‖e s‖ := L.le_opNorm _
    have h3 : ε * ‖x s - xs‖ ≤ ε * (M * ‖y0‖) := mul_le_mul_of_nonneg_left hb1 hε0
    have h4 : ‖L‖ * ‖e s‖ ≤ K * ‖e s‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith

/-- Linearised stability in a Banach space: if `G(x*) = 0`, `G` is differentiable at `x*` with
derivative `L`, and `‖exp(tL)‖ → 0`, then there are `δ > 0` and `C` such that every solution of
`ẋ = G(x)` on `[0, ∞)` with `‖x(0) - x*‖ < δ` stays within `C ‖x(0) - x*‖` of `x*` and converges to
`x*`. -/
theorem hurwitz_local_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E → E) (L : E →L[ℝ] E) (xs : E) (hG : HasFDerivAt G L xs)
    (hxs : G xs = 0) (hL : Tendsto (fun t : ℝ => ‖exp (t • L)‖) atTop (𝓝 0)) :
    ∃ δ > 0, ∃ C : ℝ, ∀ x : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ → (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖) ∧
        Tendsto x atTop (𝓝 xs) := by
  obtain ⟨T, hT, hTL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hL.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  set M := Real.exp ((‖L‖ + 2) * T) with hM
  have hMpos : 0 < M := Real.exp_pos _
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set ε := min 1 (1 / (4 * M ^ 2)) with hεdef
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεM : ε * M ^ 2 ≤ 1 / 4 := by
    calc ε * M ^ 2 ≤ 1 / (4 * M ^ 2) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg M)
      _ = 1 / 4 := by field_simp
  have hlo := hG.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp (hlo hεpos)
  have hrem : ∀ y, ‖y - xs‖ < δ0 → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖ := by
    intro y hy
    have h := hball (by rwa [dist_eq_norm])
    simpa [hxs] using h
  refine ⟨δ0 / M, div_pos hδ0 hMpos, M, fun x hx hx0 => ?_⟩
  -- one step, for any solution starting in the δ0/M ball
  have hstep : ∀ z : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt z (G (z t)) t) → ‖z 0 - xs‖ < δ0 / M →
      ‖z T - xs‖ ≤ 1 / 2 * ‖z 0 - xs‖ ∧ ∀ t ∈ Icc 0 T, ‖z t - xs‖ ≤ M * ‖z 0 - xs‖ := by
    intro z hz hz0
    have hz0' : ‖z 0 - xs‖ * M < δ0 := (lt_div_iff₀ hMpos).mp hz0
    refine ⟨hurwitz_step_contract G L xs hεpos.le hε1 hrem hT.le hTL hεM z hz hz0', ?_⟩
    intro t ht
    have h1 := hurwitz_step_growth G L xs hε1 hrem z hz hz0' t ht
    have h2 : Real.exp ((‖L‖ + 2) * t) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z 0 - xs))
    linarith
  -- shifted solutions
  have hshift : ∀ c : ℝ, 0 ≤ c → ∀ t, 0 ≤ t →
      HasDerivAt (fun s => x (s + c)) (G (x (t + c))) t :=
    fun c hc t ht => (hx (t + c) (by linarith)).comp_add_const t c
  have hgeom : ∀ k : ℕ, ‖x (k * T) - xs‖ ≤ (1 / 2) ^ k * ‖x 0 - xs‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : 0 ≤ (k : ℝ) * T := by positivity
      have hsmall : ‖x (0 + k * T) - xs‖ < δ0 / M := by
        rw [zero_add]
        refine ih.trans_lt ?_
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [norm_nonneg (x 0 - xs)]
      have h := (hstep (fun s => x (s + k * T)) (hshift _ hc) hsmall).1
      simp only [zero_add] at h
      have e : (T + k * T) = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
      rw [e] at h
      calc ‖x (((k + 1 : ℕ) : ℝ) * T) - xs‖ ≤ 1 / 2 * ‖x (k * T) - xs‖ := h
        _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖x 0 - xs‖) := by linarith
        _ = (1 / 2) ^ (k + 1) * ‖x 0 - xs‖ := by ring
  have hbound : ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖) := by
    intro t ht
    set k := ⌊t / T⌋₊
    have hkT : (k : ℝ) * T ≤ t := by
      have := Nat.floor_le (div_nonneg ht hT.le)
      rwa [le_div_iff₀ hT] at this
    have hkT' : t < (k : ℝ) * T + T := by
      have := Nat.lt_floor_add_one (t / T)
      rw [div_lt_iff₀ hT] at this
      linarith
    have hc : 0 ≤ (k : ℝ) * T := by positivity
    have hsmall : ‖x (0 + k * T) - xs‖ < δ0 / M := by
      rw [zero_add]
      refine (hgeom k).trans_lt ?_
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg (x 0 - xs)]
    have h := (hstep (fun s => x (s + k * T)) (hshift _ hc) hsmall).2 (t - k * T)
      ⟨by linarith, by linarith⟩
    simp only [zero_add, sub_add_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hgeom k) hMpos.le)
  refine ⟨fun t ht => (hbound t ht).trans ?_, ?_⟩
  · have : (1 / 2 : ℝ) ^ ⌊t / T⌋₊ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_right this (norm_nonneg (x 0 - xs))
    rw [one_mul] at h
    exact mul_le_mul_of_nonneg_left h hMpos.le
  · have hpow : Tendsto (fun t : ℝ => (1 / 2 : ℝ) ^ ⌊t / T⌋₊) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))
    have hR : Tendsto (fun t : ℝ => M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖)) atTop (𝓝 0) := by
      have := (hpow.mul_const ‖x 0 - xs‖).const_mul M
      simpa using this
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      (eventually_atTop.mpr ⟨0, hbound⟩) hR

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, quantitative form: if `G(x*) = 0`, `G` is differentiable
at `x*` with Jacobian `A` (`DG(x*) = A`), and every eigenvalue of `A` has negative real part, then
there are `δ > 0` and `C` such that every solution of `ẋ = G(x)` on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖` and `x(t) → x*`. Only differentiability
at `x*` is used (the book assumes continuous differentiability); existence of solutions is not
asserted. This strictly extends Appendix B's `section_B_4_local_stability`, which needs a
dissipative `DG(x*)` (see `hurwitz_jordan_block`). -/
theorem theorem_2_5_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (hG : HasFDerivAt G (matrixCLM A) xs)
    (hxs : G xs = 0) :
    ∃ δ > 0, ∃ C : ℝ, ∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ → (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖) ∧
        Tendsto x atTop (𝓝 xs) :=
  hurwitz_local_stability G (matrixCLM A) xs hG hxs (hurwitz_exp_norm_tendsto hA)

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, in the book's form: there is an open neighbourhood
`B(x*)` of `x*` such that every solution of `ẋ = G(x)` on `[0, ∞)` starting in `B(x*)` converges
to `x*`. -/
theorem theorem_2_5 {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (hG : HasFDerivAt G (matrixCLM A) xs)
    (hxs : G xs = 0) :
    ∃ B : Set (Fin n → ℝ), IsOpen B ∧ xs ∈ B ∧ ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → x 0 ∈ B → Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, _, h⟩ := theorem_2_5_bound hA G xs hG hxs
  refine ⟨Metric.ball xs δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun x hx hx0 => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  exact (h x hx hx0).2

/-- Acemoglu, Theorem 2.5 with `A` defined as the Jacobian matrix of `G` at `x*`
(`A ≡ DG(x*)`). -/
theorem theorem_2_5_jacobian (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hG : DifferentiableAt ℝ G xs) (hxs : G xs = 0)
    (hA : IsHurwitzMatrix (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ))) :
    ∃ B : Set (Fin n → ℝ), IsOpen B ∧ xs ∈ B ∧ ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → x 0 ∈ B → Tendsto x atTop (𝓝 xs) := by
  have e : matrixCLM (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) =
      fderiv ℝ G xs := by
    ext v i
    rw [matrixCLM_apply, LinearMap.toMatrix'_mulVec]
    rfl
  refine theorem_2_5 hA G xs ?_ hxs
  rw [e]
  exact hG.hasFDerivAt

/-- Non-vacuity of the Hurwitz hypothesis: `-I` is Hurwitz (its only eigenvalue is `-1`). -/
theorem hurwitz_neg_one : IsHurwitzMatrix (-1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro μ hμ
  have e : (-1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) - μ • 1 = (-1 - μ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hμ
  have h0 : n ≠ 0 := by
    rintro rfl
    simp at hμ
  have : -1 - μ = 0 := pow_eq_zero_iff h0 |>.mp hμ
  have hμ1 : μ = -1 := by linear_combination -this
  rw [hμ1]
  norm_num

/-- A Hurwitz matrix which is not dissipative (its symmetric part `[[-1, 2], [2, -1]]` has the
eigenvalue `1`, so Appendix B's `section_B_4_local_stability` does not apply to it): the Jordan
block `[[-1, 4], [0, -1]]`, whose only eigenvalue is `-1`. -/
theorem hurwitz_jordan_block : IsHurwitzMatrix !![(-1 : ℝ), 4; 0, -1] := by
  intro μ hμ
  rw [Matrix.det_fin_two] at hμ
  simp only [Complex.coe_algebraMap, Fin.isValue, Matrix.sub_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Complex.ofReal_neg, Complex.ofReal_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.cons_val_one, Complex.ofReal_ofNat, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, mul_zero, sub_zero, Complex.ofReal_zero, one_ne_zero, sub_self,
    mul_eq_zero, or_self] at hμ
  have hμ1 : μ = -1 := by linear_combination -hμ
  rw [hμ1]
  norm_num

/-- The Jordan block of `hurwitz_jordan_block` is not uniformly dissipative for the Euclidean
inner product: `⟪Av, v⟫ = 2 > 0` at `v = (1, 1)`. -/
theorem hurwitz_jordan_block_not_dissipative :
    (!![(-1 : ℝ), 4; 0, -1] *ᵥ ![1, 1]) ⬝ᵥ ![1, 1] = 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end LinearStability

end Acemoglu.Solow
