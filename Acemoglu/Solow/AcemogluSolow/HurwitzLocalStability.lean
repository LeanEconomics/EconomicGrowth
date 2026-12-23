/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow.LinearStability

/-!
# Local exponential stability under a Hurwitz linearisation (Acemoglu §B.4, Theorem 2.5)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.4, MS p. 1170 (the
linearisation argument behind Theorems 2.5 and 7.19), and §2.5, Theorem 2.5, MS pp. 59–60.

Appendix B's `section_B_4_local_stability` proves local stability of a steady state `x*` of
`ẋ = G(x)` only when `L = DG(x*)` is uniformly dissipative, `⟪L v, v⟫ ≤ -μ ‖v‖²`. This module
proves the general case, "every eigenvalue of `DG(x*)` has negative real part", in the same form:
a `δ`-ball of initial conditions, an exponential bound, and convergence.

* `hurwitz_local_stability_exponential`: Banach-space form. If `G(x*) = 0`, `G` is differentiable
  at `x*` with derivative `L` and `‖exp(tL)‖ → 0`, there are `δ > 0`, `C` and `λ > 0` with
  `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖ e^{-λt}` for every solution on `[0, ∞)` starting within `δ`.
  It sharpens Chapter 2's `hurwitz_local_stability` (bounded and convergent) to an exponential
  rate by the same halving iteration (`hurwitz_step_contract`, `hurwitz_step_growth`) and
  `hurwitzExp_half_pow_floor_le`.
* §B.4 in Appendix B's notion (real inner product space, squared distance):
  `section_B_4_local_stability_hurwitz` (hypothesis `‖exp(tL)‖ → 0`) and
  `section_B_4_local_stability_hurwitz_matrix` (`ℝⁿ` with the Euclidean inner product, `DG(x*)`
  a Hurwitz matrix `A`; the decay `‖exp(tA)‖ → 0` in the Euclidean norm is
  `hurwitzExp_euclidean_tendsto`). Only differentiability of `G` at `x*` is used; the book
  assumes `G` continuously differentiable.
* The constant `C` cannot in general be `1` as in `section_B_4_local_stability`:
  `section_B_4_unit_constant_dissipative` shows that for a linear system the bound
  `‖x(t)‖² ≤ ‖x(0)‖² e^{-ct}` near `0` forces `⟪L v, v⟫ ≤ -(c/2) ‖v‖²`, and
  `section_B_4_unit_constant_fails_jordan` shows Appendix B's conclusion fails for the Hurwitz
  Jordan block `[[-1, 4], [0, -1]]` for every `μ > 0`, while
  `section_B_4_local_stability_hurwitz_jordan` gives the exponential bound with a constant.
* Theorem 2.5 with an exponential rate: `theorem_2_5_exponential` (`DG(x*) = A`) and
  `theorem_2_5_jacobian_exponential` (`A` the Jacobian matrix of `G` at `x*`).
-/

namespace Acemoglu.Solow

open Filter Topology Set NormedSpace Matrix
open Acemoglu.DifferentialEquations

section HurwitzLocalStability

variable {n : ℕ}

/-- The halving factor after `⌊t/T⌋` windows of length `T` decays exponentially:
`(1/2)^⌊t/T⌋ ≤ 2 e^{-(log 2 / T) t}`. -/
theorem hurwitzExp_half_pow_floor_le (T t : ℝ) :
    (1 / 2 : ℝ) ^ ⌊t / T⌋₊ ≤ 2 * Real.exp (-(Real.log 2 / T) * t) := by
  set k := ⌊t / T⌋₊
  have hk : t / T < k + 1 := Nat.lt_floor_add_one (t / T)
  have h2 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div,
      inv_pow]
  have h3 : 2 * Real.exp (-(Real.log 2 / T) * t) =
      Real.exp (Real.log 2 + -(Real.log 2 / T) * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2, h3]
  refine Real.exp_le_exp.mpr ?_
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : Real.log 2 / T * t = Real.log 2 * (t / T) := by ring
  have h4 := mul_lt_mul_of_pos_left hk hl
  nlinarith

/-- An exponential bound `‖x(t) - x*‖ ≤ C a e^{-λt}` on `[0, ∞)` with `λ > 0` gives
`x(t) → x*`. -/
theorem hurwitzExp_tendsto_of_bound {E : Type*} [NormedAddCommGroup E] (x : ℝ → E) (xs : E)
    {C a lam : ℝ} (hlam : 0 < lam)
    (h : ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * a * Real.exp (-lam * t)) : Tendsto x atTop (𝓝 xs) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hR : Tendsto (fun t : ℝ => C * a * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa using he.const_mul (C * a)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (eventually_atTop.mpr ⟨0, h⟩) hR

/-- Linearised exponential stability in a Banach space (the general case of Acemoglu §B.4,
MS p. 1170): if `G(x*) = 0`, `G` is differentiable at `x*` with derivative `L`, and
`‖exp(tL)‖ → 0` (for `L` a matrix: every eigenvalue has negative real part), then there are
`δ > 0`, `C` and `λ > 0` such that every solution of `ẋ = G(x)` on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖ e^{-λt}` and converges to `x*`. -/
theorem hurwitz_local_stability_exponential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G : E → E) (L : E →L[ℝ] E) (xs : E)
    (hG : HasFDerivAt G L xs) (hxs : G xs = 0)
    (hL : Tendsto (fun t : ℝ => ‖exp (t • L)‖) atTop (𝓝 0)) :
    ∃ δ > 0, ∃ C : ℝ, ∃ lam > 0, ∀ x : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ∧
          Tendsto x atTop (𝓝 xs) := by
  obtain ⟨T, hT, hTL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hL.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  set M := Real.exp ((‖L‖ + 2) * T) with hM
  have hMpos : 0 < M := Real.exp_pos _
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
  have hlam : 0 < Real.log 2 / T := div_pos (Real.log_pos one_lt_two) hT
  refine ⟨δ0 / M, div_pos hδ0 hMpos, 2 * M, Real.log 2 / T, hlam, fun x hx hx0 => ?_⟩
  -- one window of length `T`, for any solution starting in the `δ0/M` ball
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
  have hexp : ∀ t, 0 ≤ t →
      ‖x t - xs‖ ≤ 2 * M * ‖x 0 - xs‖ * Real.exp (-(Real.log 2 / T) * t) := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (hurwitzExp_half_pow_floor_le T t)
      (mul_nonneg hMpos.le (norm_nonneg (x 0 - xs)))
    calc ‖x t - xs‖ ≤ M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖) := hbound t ht
      _ = M * ‖x 0 - xs‖ * (1 / 2) ^ ⌊t / T⌋₊ := by ring
      _ ≤ M * ‖x 0 - xs‖ * (2 * Real.exp (-(Real.log 2 / T) * t)) := h
      _ = 2 * M * ‖x 0 - xs‖ * Real.exp (-(Real.log 2 / T) * t) := by ring
  exact ⟨hexp, hurwitzExp_tendsto_of_bound x xs hlam hexp⟩

/-- Acemoglu, §B.4, MS p. 1170, general case, in Appendix B's notion (the form of
`section_B_4_local_stability`, real inner product space, squared distance): if `G(x*) = 0`, `G` is
differentiable at `x*` with derivative `L` and `‖exp(tL)‖ → 0`, then there are `δ > 0`, `C` and
`μ > 0` such that every solution on `[0, ∞)` with `‖x(0) - x*‖ < δ` satisfies
`‖x(t) - x*‖² ≤ C ‖x(0) - x*‖² e^{-μt}` and converges to `x*`. Unlike the dissipative case the
constant `C` cannot be taken to be `1` (`section_B_4_unit_constant_fails_jordan`). -/
theorem section_B_4_local_stability_hurwitz {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (G : F → F) (L : F →L[ℝ] F) (xs : F)
    (hG : HasFDerivAt G L xs) (hxs : G xs = 0)
    (hL : Tendsto (fun t : ℝ => ‖exp (t • L)‖) atTop (𝓝 0)) :
    ∃ δ > 0, ∃ C : ℝ, ∃ μ > 0, ∀ x : ℝ → F, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ^ 2 ≤ C * ‖x 0 - xs‖ ^ 2 * Real.exp (-μ * t)) ∧
          Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, C, lam, hlam, h⟩ := hurwitz_local_stability_exponential G L xs hG hxs hL
  refine ⟨δ, hδ, C ^ 2, 2 * lam, by positivity, fun x hx hx0 => ⟨fun t ht => ?_, (h x hx hx0).2⟩⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((h x hx hx0).1 t ht) 2
  have e : Real.exp (-lam * t) ^ 2 = Real.exp (-(2 * lam) * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc ‖x t - xs‖ ^ 2 ≤ (C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ^ 2 := h1
    _ = C ^ 2 * ‖x 0 - xs‖ ^ 2 * Real.exp (-(2 * lam) * t) := by
        rw [mul_pow, mul_pow, e]

/-- For a Hurwitz matrix `A` acting on Euclidean `ℝⁿ`, `‖exp(tA)‖ → 0` in the Euclidean operator
norm (transported from the sup-norm statement `hurwitz_exp_norm_tendsto` through the identity
`EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ)`, using that both sides solve `ẏ = A y`). -/
theorem hurwitzExp_euclidean_tendsto {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A) :
    Tendsto (fun t : ℝ => ‖exp (t • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)‖) atTop
      (𝓝 0) := by
  have : CompleteSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    FiniteDimensional.complete ℝ _
  set L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A with hLdef
  set e := EuclideanSpace.equiv (Fin n) ℝ with hedef
  have he : ∀ v, e (L v) = matrixCLM A (e v) := fun v => rfl
  have hsol : ∀ v (t : ℝ), 0 ≤ t → e (exp (t • L) v) = exp (t • matrixCLM A) (e v) := by
    intro v t ht
    have hy : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => e (exp (s • L) v))
        (matrixCLM A (e (exp (s • L) v))) s := by
      intro s _
      have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s v)
      have h2 := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt s h1
      refine h2.congr_deriv ?_
      simp [he]
    have := hurwitz_solution_eq_exp (matrixCLM A) hy ht
    have h0 : exp ((0 : ℝ) • L) v = v := by
      have hz : (0 : ℝ) • L = 0 := zero_smul ℝ L
      rw [hz, exp_zero]
      rfl
    beta_reduce at this
    rwa [h0] at this
  set K1 := ‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
  set K2 := ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖
  have hle : ∀ t : ℝ, 0 ≤ t → ‖exp (t • L)‖ ≤ K1 * ‖exp (t • matrixCLM A)‖ * K2 := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : exp (t • L) v = e.symm (exp (t • matrixCLM A) (e v)) := by
      rw [← hsol v t ht, ContinuousLinearEquiv.symm_apply_apply]
    have h2 := (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm
      (exp (t • matrixCLM A) (e v))
    have h3 := (exp (t • matrixCLM A)).le_opNorm (e v)
    have h4 := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).le_opNorm v
    simp only [ContinuousLinearEquiv.coe_coe] at h2 h4
    rw [h1]
    calc ‖e.symm (exp (t • matrixCLM A) (e v))‖ ≤ K1 * ‖exp (t • matrixCLM A) (e v)‖ := h2
      _ ≤ K1 * (‖exp (t • matrixCLM A)‖ * ‖e v‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ ≤ K1 * (‖exp (t • matrixCLM A)‖ * (K2 * ‖v‖)) := by gcongr
      _ = K1 * ‖exp (t • matrixCLM A)‖ * K2 * ‖v‖ := by ring
  have hR : Tendsto (fun t : ℝ => K1 * ‖exp (t • matrixCLM A)‖ * K2) atTop (𝓝 0) := by
    simpa using ((hurwitz_exp_norm_tendsto hA).const_mul K1).mul_const K2
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (eventually_atTop.mpr ⟨0, hle⟩) hR

/-- Acemoglu, §B.4, MS p. 1170, general case for `ℝⁿ` with the Euclidean inner product (Appendix
B's notion): if `G(x*) = 0`, `G` is differentiable at `x*` with `DG(x*) = A` and every eigenvalue
of `A` has negative real part, then `x*` is locally exponentially stable: there are `δ > 0`, `C`
and `μ > 0` such that every solution on `[0, ∞)` with `‖x(0) - x*‖ < δ` satisfies
`‖x(t) - x*‖² ≤ C ‖x(0) - x*‖² e^{-μt}` and converges to `x*`. The book assumes `G` continuously
differentiable; differentiability at `x*` suffices. -/
theorem section_B_4_local_stability_hurwitz_matrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitzMatrix A) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xs : EuclideanSpace ℝ (Fin n))
    (hG : HasFDerivAt G (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) xs) (hxs : G xs = 0) :
    ∃ δ > 0, ∃ C : ℝ, ∃ μ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ^ 2 ≤ C * ‖x 0 - xs‖ ^ 2 * Real.exp (-μ * t)) ∧
          Tendsto x atTop (𝓝 xs) :=
  section_B_4_local_stability_hurwitz G _ xs hG hxs (hurwitzExp_euclidean_tendsto hA)

/-- The Jordan block `J = [[-1, 4], [0, -1]]` acting on Euclidean `ℝ²`. -/
noncomputable def hurwitzJordanCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![(-1 : ℝ), 4; 0, -1]

/-- Acemoglu, §B.4, MS p. 1170, instance: the linear system `ẋ = J x` with the Jordan block
`J = [[-1, 4], [0, -1]]` (Hurwitz, not dissipative) is locally exponentially stable in Appendix B's
squared form with a constant, by `section_B_4_local_stability_hurwitz_matrix`. -/
theorem section_B_4_local_stability_hurwitz_jordan :
    ∃ δ > 0, ∃ C : ℝ, ∃ μ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t, 0 ≤ t → HasDerivAt x (hurwitzJordanCLM (x t)) t) → ‖x 0 - 0‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - 0‖ ^ 2 ≤ C * ‖x 0 - 0‖ ^ 2 * Real.exp (-μ * t)) ∧
          Tendsto x atTop (𝓝 0) :=
  section_B_4_local_stability_hurwitz_matrix hurwitz_jordan_block hurwitzJordanCLM 0
    hurwitzJordanCLM.hasFDerivAt (map_zero _)

/-- The unit-constant bound of `section_B_4_local_stability` forces dissipativity: if for the
linear system `ẋ = L x` every solution with `‖x(0)‖ < δ` satisfies `‖x(t)‖² ≤ ‖x(0)‖² e^{-ct}` on
`[0, ∞)`, then `⟪L v, v⟫ ≤ -(c/2) ‖v‖²` for every `v` (differentiate at `t = 0` along
`x(t) = exp(tL) v`). -/
theorem section_B_4_unit_constant_dissipative {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (L : F →L[ℝ] F) {δ c : ℝ} (hδ : 0 < δ)
    (h : ∀ x : ℝ → F, (∀ t, 0 ≤ t → HasDerivAt x (L (x t)) t) → ‖x 0‖ < δ →
      ∀ t, 0 ≤ t → ‖x t‖ ^ 2 ≤ ‖x 0‖ ^ 2 * Real.exp (-c * t)) (v : F) :
    inner ℝ (L v) v ≤ -(c / 2) * ‖v‖ ^ 2 := by
  have key : ∀ w : F, ‖w‖ < δ → inner ℝ (L w) w ≤ -(c / 2) * ‖w‖ ^ 2 := by
    intro w hw
    set x := fun t : ℝ => exp (t • L) w with hxdef
    have hx : ∀ t, HasDerivAt x (L (x t)) t := by
      intro t
      have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t w)
      refine h1.congr_deriv ?_
      simp [hxdef]
    have hx0 : x 0 = w := by simp [hxdef]
    have hb := h x (fun t _ => hx t) (by rwa [hx0])
    rw [hx0] at hb
    set f := fun t : ℝ => ‖w‖ ^ 2 * Real.exp (-c * t) - ‖x t‖ ^ 2 with hfdef
    have hf : HasDerivAt f (‖w‖ ^ 2 * (Real.exp (-c * 0) * (-c * 1)) -
        2 * inner ℝ (x 0) (L (x 0))) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp).const_mul (‖w‖ ^ 2)).sub (hx 0).norm_sq
    have hf0 : f 0 = 0 := by simp [hfdef, hx0]
    have hslope := hf.tendsto_slope_zero_right
    have hnn : 0 ≤ ‖w‖ ^ 2 * (Real.exp (-c * 0) * (-c * 1)) - 2 * inner ℝ (x 0) (L (x 0)) := by
      refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht' : (0 : ℝ) < t := ht
      have h1 : 0 ≤ f (0 + t) := by
        rw [zero_add]
        simp only [hfdef]
        linarith [hb t ht'.le]
      rw [hf0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht'.le) h1
    rw [hx0, real_inner_comm] at hnn
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hnn
    linarith
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set s := δ / (2 * ‖v‖) with hsdef
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hspos : 0 < s := by positivity
  have hsv : ‖s • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hspos.le, hsdef]
    field_simp
    linarith
  have h1 := key (s • v) hsv
  rw [map_smul, inner_smul_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hspos.le] at h1
  simp only [conj_trivial] at h1
  have hs2 : 0 < s * s := mul_pos hspos hspos
  have h2 : s * s * inner ℝ (L v) v ≤ s * s * (-(c / 2) * ‖v‖ ^ 2) := by
    calc s * s * inner ℝ (L v) v = s * (s * inner ℝ (L v) v) := by ring
      _ ≤ -(c / 2) * (s * ‖v‖) ^ 2 := h1
      _ = s * s * (-(c / 2) * ‖v‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left h2 hs2

/-- Appendix B's unit-constant conclusion fails for a Hurwitz linearisation: for the Jordan block
`J = [[-1, 4], [0, -1]]` (every eigenvalue `-1`) on Euclidean `ℝ²`, there are no `μ > 0` and
`δ > 0` with `‖x(t)‖² ≤ ‖x(0)‖² e^{-μt/2}` for all solutions of `ẋ = J x` starting within `δ`
of `0` (the conclusion of `section_B_4_local_stability`), since `⟪J v, v⟫ = 2 > 0` at
`v = (1, 1)`. So the general case needs the constant `C` of
`section_B_4_local_stability_hurwitz`. -/
theorem section_B_4_unit_constant_fails_jordan :
    ¬ ∃ μ > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t, 0 ≤ t → HasDerivAt x (hurwitzJordanCLM (x t)) t) → ‖x 0 - 0‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - 0‖ ^ 2 ≤ ‖x 0 - 0‖ ^ 2 * Real.exp (-(μ / 2) * t)) ∧
          Tendsto x atTop (𝓝 0) := by
  rintro ⟨μ, hμ, δ, hδ, h⟩
  have hd := section_B_4_unit_constant_dissipative hurwitzJordanCLM (c := μ / 2) hδ
    (fun x hx hx0 t ht => by
      have := (h x hx (by simpa using hx0)).1 t ht
      simpa using this) (WithLp.toLp 2 ![1, 1])
  have hin : inner ℝ (hurwitzJordanCLM (WithLp.toLp 2 ![1, 1])) (WithLp.toLp 2 ![1, 1]) = 2 := by
    rw [hurwitzJordanCLM, Matrix.toEuclideanCLM_toLp]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  rw [hin, hn] at hd
  nlinarith

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, with an exponential rate: if `G(x*) = 0`, `G` is
differentiable at `x*` with `DG(x*) = A` and every eigenvalue of `A` has negative real part, there
are `δ > 0`, `C` and `λ > 0` such that every solution of `ẋ = G(x)` on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖ e^{-λt}` and converges to `x*`. -/
theorem theorem_2_5_exponential {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (hG : HasFDerivAt G (matrixCLM A) xs)
    (hxs : G xs = 0) :
    ∃ δ > 0, ∃ C : ℝ, ∃ lam > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ∧
          Tendsto x atTop (𝓝 xs) :=
  hurwitz_local_stability_exponential G (matrixCLM A) xs hG hxs (hurwitz_exp_norm_tendsto hA)

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, exponential form with `A` the Jacobian matrix of `G` at
`x*` (`A ≡ DG(x*)`), `G` differentiable at `x*`. -/
theorem theorem_2_5_jacobian_exponential (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hG : DifferentiableAt ℝ G xs) (hxs : G xs = 0)
    (hA : IsHurwitzMatrix (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ))) :
    ∃ δ > 0, ∃ C : ℝ, ∃ lam > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ∧
          Tendsto x atTop (𝓝 xs) := by
  have e : matrixCLM (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) =
      fderiv ℝ G xs := by
    ext v i
    rw [matrixCLM_apply, LinearMap.toMatrix'_mulVec]
    rfl
  refine theorem_2_5_exponential hA G xs ?_ hxs
  rw [e]
  exact hG.hasFDerivAt

end HurwitzLocalStability

end Acemoglu.Solow
