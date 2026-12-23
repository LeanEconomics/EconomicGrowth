/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.LinearSaddle

/-! # Exponential dichotomy of a hyperbolic matrix (for Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, preparation. For a
real `n × n` matrix `A` let `E = saddleStableSpace A` (generalised eigenvectors of eigenvalues with
negative real part) and `F = saddleStableSpace (-A)` (those with positive real part).

* `dichotomy_stable_decay`: exponential decay on `E`, `‖e^{tA} w‖ ≤ K e^{-αt} ‖w‖` for `t ≥ 0`,
  from the uniform decay `saddle_uniform_decay` of `LinearSaddle` by the semigroup property
  (no Jordan form: one time `T` with `‖e^{TA}‖_E ≤ 1/2`, then induction over `[kT, (k+1)T]`).
* `dichotomy_isCompl`: for hyperbolic `A`, `ℝⁿ = E ⊕ F`.
* `exponential_dichotomy`: projections `P_s`, `P_u` onto `E` and `F` with `P_s + P_u = 1`, `P_u`
  commuting with `e^{tA}`, and the dichotomy estimates `‖e^{tA} P_s v‖ ≤ K e^{-αt} ‖v‖`,
  `‖e^{-tA} P_u v‖ ≤ K e^{-αt} ‖v‖` for `t ≥ 0`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations Acemoglu.Solow

section ExponentialDichotomy

variable {n : ℕ}

/-- The flow `t ↦ e^{tL}` is continuous. -/
theorem dichotomy_exp_continuous (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Continuous (fun t : ℝ => exp (t • L)) :=
  continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).continuousAt

/-- The semigroup law `e^{(a+b)L} = e^{aL} e^{bL}`. -/
theorem dichotomy_exp_add (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (a b : ℝ) :
    exp ((a + b) • L) = exp (a • L) * exp (b • L) := by
  let : NormedAlgebra ℚ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left a).smul_right b)

theorem dichotomy_exp_add_apply (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (a b : ℝ)
    (v : Fin n → ℝ) : exp ((a + b) • L) v = exp (a • L) (exp (b • L) v) := by
  rw [dichotomy_exp_add]
  rfl

theorem dichotomy_exp_zero_apply (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) :
    exp ((0 : ℝ) • L) v = v := by
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

theorem dichotomy_exp_neg_cancel (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (t : ℝ)
    (v : Fin n → ℝ) : exp (t • L) (exp ((-t) • L) v) = v := by
  rw [← dichotomy_exp_add_apply, add_neg_cancel, dichotomy_exp_zero_apply]

theorem dichotomy_neg_smul_matrixCLM (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (-t) • matrixCLM (-A) = t • matrixCLM A := by
  rw [saddle_matrixCLM_neg, smul_neg, neg_smul, neg_neg]

/-- The unstable subspace (the stable subspace of `-A`) is invariant under `e^{tA}`. -/
theorem dichotomy_unstable_exp_mem (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ}
    (hw : w ∈ saddleStableSpace (-A)) (t : ℝ) :
    exp (t • matrixCLM A) w ∈ saddleStableSpace (-A) := by
  have := saddle_exp_mem (-A) hw (-t)
  rwa [dichotomy_neg_smul_matrixCLM] at this

/-- Exponential decay on the stable subspace: `‖e^{tA} w‖ ≤ K e^{-αt} ‖w‖` for `t ≥ 0`. -/
theorem dichotomy_stable_decay (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t, 0 ≤ t → ∀ w ∈ saddleStableSpace A,
      ‖exp (t • matrixCLM A) w‖ ≤ K * Real.exp (-α * t) * ‖w‖ := by
  set L := matrixCLM A
  obtain ⟨s, hs, hb⟩ := saddle_uniform_decay A
  obtain ⟨T, hsT, hT1⟩ := ((hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 1)).exists
  have hT0 : 0 < T := by linarith
  have hhalf : ∀ w ∈ saddleStableSpace A, ‖exp (T • L) w‖ ≤ 1 / 2 * ‖w‖ := fun w hw =>
    (hb T w hw).trans (mul_le_mul_of_nonneg_right hsT.le (norm_nonneg w))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (dichotomy_exp_continuous L).continuousOn
  set C0 := max C 1
  have hC0 : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hstep : ∀ k : ℕ, ∀ τ ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T),
      ∀ w ∈ saddleStableSpace A, ‖exp (τ • L) w‖ ≤ C0 * (1 / 2) ^ k * ‖w‖ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ w _
      have hτ' : τ ∈ Icc 0 T := by simpa using hτ
      calc ‖exp (τ • L) w‖ ≤ ‖exp (τ • L)‖ * ‖w‖ := (exp (τ • L)).le_opNorm w
        _ ≤ C0 * ‖w‖ := mul_le_mul_of_nonneg_right ((hC τ hτ').trans (le_max_left _ _))
            (norm_nonneg w)
        _ = C0 * (1 / 2) ^ 0 * ‖w‖ := by ring
    | succ k ih =>
      intro τ hτ w hw
      have hτ' : τ - T ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
        push_cast at hτ
        constructor <;> nlinarith [hτ.1, hτ.2]
      have he : exp (τ • L) w = exp ((τ - T) • L) (exp (T • L) w) := by
        rw [← dichotomy_exp_add_apply, sub_add_cancel]
      rw [he]
      calc ‖exp ((τ - T) • L) (exp (T • L) w)‖
          ≤ C0 * (1 / 2) ^ k * ‖exp (T • L) w‖ := ih _ hτ' _ (saddle_exp_mem A hw T)
        _ ≤ C0 * (1 / 2) ^ k * (1 / 2 * ‖w‖) :=
            mul_le_mul_of_nonneg_left (hhalf w hw) (by positivity)
        _ = C0 * (1 / 2) ^ (k + 1) * ‖w‖ := by ring
  refine ⟨2 * C0, Real.log 2 / T, by positivity, div_pos (Real.log_pos one_lt_two) hT0,
    fun t ht w hw => ?_⟩
  set k := ⌊t / T⌋₊
  have hk1 : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT0.le)
  have hk2 : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkt : t ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
    constructor
    · exact (le_div_iff₀ hT0).1 hk1
    · exact ((div_lt_iff₀ hT0).1 hk2).le
  refine (hstep k t hkt w hw).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) = 2 ^ (k + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hmono : Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.log 2)) ≤ Real.exp (-(Real.log 2 / T) * t) := by
    refine Real.exp_le_exp.2 ?_
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : Real.log 2 / T * t = Real.log 2 * (t / T) := by ring
    push_cast
    nlinarith
  rw [Real.exp_neg, hexp] at hmono
  have hpow : ((1 : ℝ) / 2) ^ k = 2 * (2 ^ (k + 1))⁻¹ := by
    rw [pow_succ, mul_inv, one_div, inv_pow]
    field_simp
  rw [hpow]
  nlinarith [hmono, hC0]

/-- For hyperbolic `A`, the stable and unstable subspaces are complementary: `ℝⁿ = E ⊕ F`. -/
theorem dichotomy_isCompl (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A) :
    IsCompl (saddleStableSpace A) (saddleStableSpace (-A)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hvE hvF
    exact saddle_unstable_eq_zero A hvF (saddle_tendsto A hvE)
  · rw [codisjoint_iff_le_sup]
    intro v _
    obtain ⟨e, he, u, hu, hv⟩ := saddle_decomposition A hA v
    rw [hv]
    exact Submodule.add_mem_sup he hu

/-- Acemoglu, Theorem 7.19, MS p. 295, preparation (exponential dichotomy): for hyperbolic `A`
there are continuous projections `P_s` onto the stable subspace `E` and `P_u` onto the unstable
subspace `F` with `P_s + P_u = 1`, `P_u e^{tA} = e^{tA} P_u`, and constants `K, α > 0` with
`‖e^{tA} P_s v‖ ≤ K e^{-αt} ‖v‖` and `‖e^{-tA} P_u v‖ ≤ K e^{-αt} ‖v‖` for `t ≥ 0`. -/
theorem exponential_dichotomy (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A) :
    ∃ (Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (K α : ℝ), 0 < K ∧ 0 < α ∧
      (∀ v, Ps v + Pu v = v) ∧ (∀ v, Ps v ∈ saddleStableSpace A) ∧
      (∀ v, Pu v ∈ saddleStableSpace (-A)) ∧ (∀ v ∈ saddleStableSpace A, Ps v = v) ∧
      (∀ v ∈ saddleStableSpace (-A), Pu v = v) ∧
      (∀ (t : ℝ) v, Pu (exp (t • matrixCLM A) v) = exp (t • matrixCLM A) (Pu v)) ∧
      (∀ t, 0 ≤ t → ∀ v, ‖exp (t • matrixCLM A) (Ps v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t, 0 ≤ t → ∀ v, ‖exp ((-t) • matrixCLM A) (Pu v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) := by
  set E := saddleStableSpace A
  set F := saddleStableSpace (-A)
  have hc := dichotomy_isCompl A hA
  set Ps : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (E.projection F hc)
  set Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (F.projection E hc.symm)
  have hPs : ∀ v, Ps v = E.projection F hc v := fun _ => rfl
  have hPu : ∀ v, Pu v = F.projection E hc.symm v := fun _ => rfl
  have hsum : ∀ v, Ps v + Pu v = v := fun v => by
    rw [hPs, hPu]
    exact Submodule.projection_add_projection_eq_self hc v
  have hPsE : ∀ v, Ps v ∈ E := fun v => Submodule.projection_apply_mem _ v
  have hPuF : ∀ v, Pu v ∈ F := fun v => Submodule.projection_apply_mem _ v
  have hPsId : ∀ v ∈ E, Ps v = v := fun v hv => Submodule.projection_apply_of_mem_left hc hv
  have hPuId : ∀ v ∈ F, Pu v = v := fun v hv =>
    Submodule.projection_apply_of_mem_left hc.symm hv
  have hPuE : ∀ v ∈ E, Pu v = 0 := fun v hv => Submodule.projection_apply_of_mem_right hc.symm hv
  obtain ⟨K1, α1, hK1, hα1, hd1⟩ := dichotomy_stable_decay A
  obtain ⟨K2, α2, hK2, hα2, hd2⟩ := dichotomy_stable_decay (-A)
  set K := (K1 + K2) * (‖Ps‖ + ‖Pu‖ + 1)
  set α := min α1 α2
  have hKpos : 0 < K := by positivity
  refine ⟨Ps, Pu, K, α, hKpos, lt_min hα1 hα2, hsum, hPsE, hPuF, hPsId, hPuId, ?_, ?_, ?_⟩
  · intro t v
    conv_lhs => rw [← hsum v]
    rw [map_add, map_add, hPuE _ (saddle_exp_mem A (hPsE v) t),
      hPuId _ (dichotomy_unstable_exp_mem A (hPuF v) t), zero_add]
  · intro t ht v
    have h1 := hd1 t ht (Ps v) (hPsE v)
    have h2 : ‖Ps v‖ ≤ ‖Ps‖ * ‖v‖ := Ps.le_opNorm v
    have h3 : Real.exp (-α1 * t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left α1 α2])
    have h4 : K1 * ‖Ps‖ ≤ K := by
      have : K1 * ‖Ps‖ ≤ (K1 + K2) * (‖Ps‖ + ‖Pu‖ + 1) := by
        have := norm_nonneg Pu
        have := norm_nonneg Ps
        nlinarith
      exact this
    calc ‖exp (t • matrixCLM A) (Ps v)‖ ≤ K1 * Real.exp (-α1 * t) * (‖Ps‖ * ‖v‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (K1 * ‖Ps‖) * Real.exp (-α1 * t) * ‖v‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖v‖ := by gcongr
  · intro t ht v
    have h1 := hd2 t ht (Pu v) (hPuF v)
    have hneg : t • matrixCLM (-A) = (-t) • matrixCLM A := by
      rw [saddle_matrixCLM_neg, smul_neg, ← neg_smul]
    rw [hneg] at h1
    have h2 : ‖Pu v‖ ≤ ‖Pu‖ * ‖v‖ := Pu.le_opNorm v
    have h3 : Real.exp (-α2 * t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right α1 α2])
    have h4 : K2 * ‖Pu‖ ≤ K := by
      have : K2 * ‖Pu‖ ≤ (K1 + K2) * (‖Ps‖ + ‖Pu‖ + 1) := by
        have := norm_nonneg Pu
        have := norm_nonneg Ps
        nlinarith
      exact this
    calc ‖exp ((-t) • matrixCLM A) (Pu v)‖ ≤ K2 * Real.exp (-α2 * t) * (‖Pu‖ * ‖v‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (K2 * ‖Pu‖) * Real.exp (-α2 * t) * ‖v‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖v‖ := by gcongr

end ExponentialDichotomy

end Acemoglu.OptimalControl
