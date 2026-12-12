/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import DifferenceEquations.LinearSystems
import AKMMSolow.OtherDynamics
import AcemogluDifferentialEquations.DifferenceEquationsB
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Sequences

/-! # Stability of difference equations (Acemoglu, §2.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.3, MS pp. 51–53.

* Definition 2.4 (local and global asymptotic stability of a steady state of
  `x(t + 1) = G(x(t))`): `definition_2_4_local`, `definition_2_4_global`.
* Theorem 2.2 (linear systems `x(t + 1) = A x(t) + b` with all eigenvalues of `A` inside the
  unit circle): `theorem_2_2` (unique steady state, global stability), and the converse
  `theorem_2_2_converse`; the eigenvalue condition is Miao's `IsStableMatrix`, and the proof
  uses Miao's `tendsto_of_isStableMatrix`.
* Theorem 2.3 (local stability of `x(t + 1) = G(x(t))` in `ℝⁿ` when every eigenvalue of the
  Jacobian `DG(x*)` lies inside the unit circle): `theorem_2_3`, with the quantitative
  version `theorem_2_3_rate` (`‖x(t) − x*‖ ≤ C (3/4)^⌊t/N⌋ ‖x(0) − x*‖`). Only
  differentiability at `x*` is needed; `theorem_2_3_contDiff` is the book's `C¹` form. The proof:
  some power `A^N` has sup-norm operator bound `1/2` (`stability_exists_pow_contract`), so the
  iterate `G^N`, whose derivative at `x*` is `A^N`, is a local contraction
  (`stability_local_of_pow_contract`, in any normed space).
* Corollary 2.1: `corollary_2_1_linear`, `corollary_2_1_local` (from AKMM's
  `solow_local_stability`), `corollary_2_1_global`. The printed proof of the global part stops
  at `|x(t + 1) − x*| < |x(t) − x*|`; convergence needs a compactness step, done in
  `stability_global_of_dist_lt` (continuous `g`). Without continuity the inequality alone does
  not give convergence: `corollary_2_1_printed_proof_gap`.
-/

namespace Acemoglu.Solow

open Set Filter Topology
open scoped Matrix

section Stability

/-- Acemoglu, Definition 2.4, MS p. 51: the steady state `x*` of `x(t + 1) = G(x(t))` is
(locally) asymptotically stable if there is an open set `B ∋ x*` such that every solution
starting in `B` converges to `x*`. -/
def definition_2_4_local {α : Type*} [TopologicalSpace α] (G : α → α) (xs : α) : Prop :=
  ∃ B : Set α, IsOpen B ∧ xs ∈ B ∧
    ∀ x : ℕ → α, (∀ t, x (t + 1) = G (x t)) → x 0 ∈ B → Tendsto x atTop (𝓝 xs)

/-- Acemoglu, Definition 2.4, MS p. 51: `x*` is globally asymptotically stable if every
solution of `x(t + 1) = G(x(t))`, from any initial value, converges to `x*`. -/
def definition_2_4_global {α : Type*} [TopologicalSpace α] (G : α → α) (xs : α) : Prop :=
  ∀ x : ℕ → α, (∀ t, x (t + 1) = G (x t)) → Tendsto x atTop (𝓝 xs)

/-- Global asymptotic stability implies local asymptotic stability (take `B` the whole space). -/
theorem definition_2_4_global_local {α : Type*} [TopologicalSpace α] {G : α → α} {xs : α}
    (h : definition_2_4_global G xs) : definition_2_4_local G xs :=
  ⟨univ, isOpen_univ, mem_univ xs, fun x hx _ => h x hx⟩

/-- A solution of `x(t + 1) = G(x(t))` is the orbit of its initial value. -/
theorem stability_solution_eq_iterate {α : Type*} {G : α → α} {x : ℕ → α}
    (hx : ∀ t, x (t + 1) = G (x t)) (t : ℕ) : x t = G^[t] (x 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hx t, ih, Function.iterate_succ_apply']

/-! ### Theorem 2.2: linear systems -/

/-- The deviation from a steady state of `x(t + 1) = A x(t) + b` is `Aᵗ (x(0) − x*)`. -/
theorem stability_linear_deviation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = xs) {x : ℕ → Fin n → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t + b)
    (t : ℕ) : x t - xs = (A ^ t) *ᵥ (x 0 - xs) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, hx t, Matrix.mulVec_sub]
    linear_combination hxs

/-- With all eigenvalues of `A` inside the unit circle, a vector fixed by `A` is zero. -/
theorem stability_fixed_vector_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom)) {v : Fin n → ℝ}
    (hv : A *ᵥ v = v) : v = 0 := by
  have hpow : ∀ t : ℕ, (A ^ t) *ᵥ v = v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
  have h := Miao.DifferenceEquations.tendsto_of_isStableMatrix A hA v
  simp only [hpow] at h
  exact tendsto_const_nhds_iff.mp h

/-- Acemoglu, Theorem 2.2, MS p. 52: if every eigenvalue of `A` lies strictly inside the unit
circle, then `x(t + 1) = A x(t) + b` has a unique steady state `x*` (`A x* + b = x*`), and it is
globally asymptotically stable: from every `x(0) ∈ ℝⁿ` the solution converges to `x*`. -/
theorem theorem_2_2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom)) :
    (∃! xs : Fin n → ℝ, A *ᵥ xs + b = xs) ∧
      ∀ xs, A *ᵥ xs + b = xs → definition_2_4_global (fun y => A *ᵥ y + b) xs := by
  have hdet : (1 - A).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv0 (stability_fixed_vector_zero A hA ?_)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hu : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨⟨(1 - A)⁻¹ *ᵥ b, ?_, ?_⟩, ?_⟩
  · have h1 : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    linear_combination -h1
  · intro y hy
    have hfix := hy
    have h1 : (1 - A) *ᵥ y = b := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      linear_combination -hfix
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · intro xs hxs x hx
    have h := Miao.DifferenceEquations.tendsto_of_isStableMatrix A hA (x 0 - xs)
    simp only [← stability_linear_deviation A b xs hxs hx] at h
    simpa using h.add_const xs

/-- The converse of Theorem 2.2 (Miao's Theorem 1.4.1, other direction): if every solution of
`x(t + 1) = A x(t) + b` converges to the steady state `x*`, all eigenvalues of `A` lie inside the
unit circle. -/
theorem theorem_2_2_converse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = xs) (h : definition_2_4_global (fun y => A *ᵥ y + b) xs) :
    Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom) := by
  refine Miao.DifferenceEquations.isStableMatrix_of_tendsto A fun v => ?_
  set x : ℕ → Fin n → ℝ := fun t => (fun y => A *ᵥ y + b)^[t] (xs + v)
  have hx : ∀ t, x (t + 1) = A *ᵥ x t + b := fun t => Function.iterate_succ_apply' _ _ _
  have hlim := (h x hx).sub_const xs
  rw [sub_self] at hlim
  refine hlim.congr fun t => ?_
  rw [stability_linear_deviation A b xs hxs hx t]
  simp [x]

/-! ### Theorem 2.3: local stability from the linearisation -/

/-- If every eigenvalue of `A` lies inside the unit circle, some power `A^N` (`N ≥ 1`) has
sup-norm operator bound `1/2`. -/
theorem stability_exists_pow_contract {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ v : Fin n → ℝ, ‖(A ^ N) *ᵥ v‖ ≤ ‖v‖ / 2 := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hcol : ∀ j : Fin n, ∀ᶠ t in atTop, ‖(A ^ t) *ᵥ Pi.single j 1‖ < ε := by
    intro j
    have h := Miao.DifferenceEquations.tendsto_of_isStableMatrix A hA (Pi.single j 1)
    exact (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN, hN1⟩ := ((eventually_all.mpr hcol).and (eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, fun v => ?_⟩
  set M := A ^ N
  have hentry : ∀ i j, |M i j| ≤ ε := by
    intro i j
    have h1 : M i j = (M *ᵥ Pi.single j 1) i := by
      simp
    rw [h1]
    exact ((norm_le_pi_norm (M *ᵥ Pi.single j 1) i).trans (hN j).le)
  have hcoord : ∀ i, ‖(M *ᵥ v) i‖ ≤ ‖v‖ / 2 := by
    intro i
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ε * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hentry i j) (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
            hε.le
      _ = n * ε * ‖v‖ := by simp [Finset.sum_const, mul_assoc]
      _ ≤ ‖v‖ / 2 := by
          have hn : (n : ℝ) * ε ≤ 1 / 2 := by
            rw [hεdef]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          nlinarith [norm_nonneg v]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord

/-- Local contraction from a contracting power of the derivative, in any normed space: if
`G(x*) = x*`, `G` has derivative `L` at `x*` and `‖L^N v‖ ≤ ‖v‖/2` for some `N ≥ 1`, then there
are `ρ > 0` and `C ≥ 1` with `‖Gᵗ(x₀) − x*‖ ≤ C (3/4)^⌊t/N⌋ ‖x₀ − x*‖` whenever
`‖x₀ − x*‖ < ρ`. -/
theorem stability_local_of_pow_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {L : E →L[ℝ] E} {xs : E} (hG : HasFDerivAt G L xs) (hfix : G xs = xs)
    {N : ℕ} (hN : 1 ≤ N) (hcontr : ∀ v, ‖(L ^ N) v‖ ≤ ‖v‖ / 2) :
    ∃ ρ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ x₀, ‖x₀ - xs‖ < ρ →
      ∀ t, ‖G^[t] x₀ - xs‖ ≤ C * (3 / 4) ^ (t / N) * ‖x₀ - xs‖ := by
  -- one step: `‖G y − x*‖ ≤ C₁ ‖y − x*‖` near `x*`
  set C₁ : ℝ := ‖L‖ + 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := by have := norm_nonneg L; linarith
  obtain ⟨r₂, hr₂, hstep⟩ : ∃ r₂ > 0, ∀ y, ‖y - xs‖ < r₂ → ‖G y - xs‖ ≤ C₁ * ‖y - xs‖ := by
    have hlo := hG.isLittleO.def (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨r, hr, fun y hy => ?_⟩
    have h1 := hball (by rwa [dist_eq_norm])
    rw [hfix, one_mul] at h1
    have h2 := L.le_opNorm (y - xs)
    have h3 : ‖G y - xs‖ ≤ ‖G y - xs - L (y - xs)‖ + ‖L (y - xs)‖ := by
      have := norm_add_le (G y - xs - L (y - xs)) (L (y - xs))
      rwa [sub_add_cancel] at this
    rw [hC₁]
    nlinarith [norm_nonneg (y - xs)]
  -- `N` steps: `‖G^N y − x*‖ ≤ (3/4) ‖y − x*‖` near `x*`
  have hGN : HasFDerivAt G^[N] (L ^ N) xs := hG.iterate hfix N
  have hfixN : G^[N] xs = xs := Function.iterate_fixed hfix N
  obtain ⟨r₁, hr₁, hcon⟩ : ∃ r₁ > 0, ∀ y, ‖y - xs‖ < r₁ →
      ‖G^[N] y - xs‖ ≤ 3 / 4 * ‖y - xs‖ := by
    have hlo := hGN.isLittleO.def (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨r, hr, fun y hy => ?_⟩
    have h1 := hball (by rwa [dist_eq_norm])
    rw [hfixN] at h1
    have h2 := hcontr (y - xs)
    have h3 : ‖G^[N] y - xs‖ ≤ ‖G^[N] y - xs - (L ^ N) (y - xs)‖ + ‖(L ^ N) (y - xs)‖ := by
      have := norm_add_le (G^[N] y - xs - (L ^ N) (y - xs)) ((L ^ N) (y - xs))
      rwa [sub_add_cancel] at this
    linarith
  set C : ℝ := C₁ ^ N with hC
  have hC1 : 1 ≤ C := one_le_pow₀ hC₁1
  have hCpos : 0 < C := by linarith
  set r : ℝ := min r₁ r₂ with hr
  have hrpos : 0 < r := lt_min hr₁ hr₂
  set ρ : ℝ := r / C with hρ
  have hρpos : 0 < ρ := div_pos hrpos hCpos
  have hρr : ρ ≤ r := div_le_self hrpos.le hC1
  have hCρ : C * ρ = r := by rw [hρ]; field_simp
  -- the first `N` steps stay where the one-step bound applies
  have hfirst : ∀ y, ‖y - xs‖ < ρ → ∀ j, j ≤ N → ‖G^[j] y - xs‖ ≤ C₁ ^ j * ‖y - xs‖ := by
    intro y hy j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      have hpow : C₁ ^ j ≤ C := pow_le_pow_right₀ hC₁1 (by omega)
      have hlt : ‖G^[j] y - xs‖ < r₂ := by
        calc ‖G^[j] y - xs‖ ≤ C₁ ^ j * ‖y - xs‖ := hj'
          _ ≤ C * ‖y - xs‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ < C * ρ := mul_lt_mul_of_pos_left hy hCpos
          _ = r := hCρ
          _ ≤ r₂ := min_le_right _ _
      rw [Function.iterate_succ_apply', pow_succ]
      calc ‖G (G^[j] y) - xs‖ ≤ C₁ * ‖G^[j] y - xs‖ := hstep _ hlt
        _ ≤ C₁ * (C₁ ^ j * ‖y - xs‖) := mul_le_mul_of_nonneg_left hj' (by linarith)
        _ = C₁ ^ j * C₁ * ‖y - xs‖ := by ring
  -- blocks of `N` steps contract
  have hblock : ∀ y, ‖y - xs‖ < ρ → ∀ m : ℕ, ‖G^[m * N] y - xs‖ ≤ (3 / 4) ^ m * ‖y - xs‖ := by
    intro y hy m
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : ‖G^[m * N] y - xs‖ < r₁ := by
        have h34 : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc ‖G^[m * N] y - xs‖ ≤ (3 / 4) ^ m * ‖y - xs‖ := ih
          _ ≤ 1 * ‖y - xs‖ := mul_le_mul_of_nonneg_right h34 (norm_nonneg _)
          _ < ρ := by rw [one_mul]; exact hy
          _ ≤ r := hρr
          _ ≤ r₁ := min_le_left _ _
      rw [show (m + 1) * N = N + m * N by ring, Function.iterate_add_apply]
      calc ‖G^[N] (G^[m * N] y) - xs‖ ≤ 3 / 4 * ‖G^[m * N] y - xs‖ := hcon _ hlt
        _ ≤ 3 / 4 * ((3 / 4) ^ m * ‖y - xs‖) := by gcongr
        _ = (3 / 4) ^ (m + 1) * ‖y - xs‖ := by ring
  refine ⟨ρ, hρpos, C, hC1, fun x₀ hx₀ t => ?_⟩
  have hdecomp : G^[t] x₀ = G^[t % N] (G^[t / N * N] x₀) := by
    rw [← Function.iterate_add_apply, Nat.mod_add_div' t N]
  have hb := hblock x₀ hx₀ (t / N)
  have hyρ : ‖G^[t / N * N] x₀ - xs‖ < ρ := by
    have h34 : (3 / 4 : ℝ) ^ (t / N) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖G^[t / N * N] x₀ - xs‖ ≤ (3 / 4) ^ (t / N) * ‖x₀ - xs‖ := hb
      _ ≤ 1 * ‖x₀ - xs‖ := mul_le_mul_of_nonneg_right h34 (norm_nonneg _)
      _ < ρ := by rw [one_mul]; exact hx₀
  have hmod := hfirst _ hyρ (t % N) (Nat.mod_lt t (by omega)).le
  have hpow : C₁ ^ (t % N) ≤ C := pow_le_pow_right₀ hC₁1 (Nat.mod_lt t (by omega)).le
  rw [hdecomp]
  calc ‖G^[t % N] (G^[t / N * N] x₀) - xs‖ ≤ C₁ ^ (t % N) * ‖G^[t / N * N] x₀ - xs‖ := hmod
    _ ≤ C * ((3 / 4) ^ (t / N) * ‖x₀ - xs‖) :=
        mul_le_mul hpow hb (norm_nonneg _) hCpos.le
    _ = C * (3 / 4) ^ (t / N) * ‖x₀ - xs‖ := by ring

/-- The matrix of a linear map on `ℝⁿ` represents its powers. -/
theorem stability_pow_apply_eq_mulVec {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (N : ℕ)
    (v : Fin n → ℝ) :
    (L ^ N) v = ((LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) ^ N) *ᵥ v := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    change (L ^ N) (L v) = _
    rw [ih, pow_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix']
    rfl

/-- Acemoglu, Theorem 2.3, MS p. 52, quantitative form: let `G : ℝⁿ → ℝⁿ` have the steady state
`x* = G(x*)` and be differentiable at `x*`, and let every eigenvalue of the Jacobian
`A = DG(x*)` lie strictly inside the unit circle. Then there are `ρ > 0`, `C ≥ 1` and `N ≥ 1`
such that every solution with `‖x(0) − x*‖ < ρ` satisfies
`‖x(t) − x*‖ ≤ C (3/4)^⌊t/N⌋ ‖x(0) − x*‖`, and so converges to `x*`. -/
theorem theorem_2_3_rate {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hfix : G xs = xs) (hG : DifferentiableAt ℝ G xs)
    (hA : Miao.DifferenceEquations.IsStableMatrix
      ((LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).map
        Complex.ofRealHom)) :
    ∃ ρ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ x : ℕ → Fin n → ℝ,
      (∀ t, x (t + 1) = G (x t)) → ‖x 0 - xs‖ < ρ →
        (∀ t, ‖x t - xs‖ ≤ C * (3 / 4) ^ (t / N) * ‖x 0 - xs‖) ∧
          Tendsto x atTop (𝓝 xs) := by
  obtain ⟨N, hN1, hNc⟩ := stability_exists_pow_contract _ hA
  have hcontr : ∀ v, ‖(fderiv ℝ G xs ^ N) v‖ ≤ ‖v‖ / 2 := fun v => by
    rw [stability_pow_apply_eq_mulVec]; exact hNc v
  obtain ⟨ρ, hρ, C, hC, hbound⟩ :=
    stability_local_of_pow_contract hG.hasFDerivAt hfix hN1 hcontr
  refine ⟨ρ, hρ, C, hC, N, hN1, fun x hx hx0 => ?_⟩
  have hb : ∀ t, ‖x t - xs‖ ≤ C * (3 / 4) ^ (t / N) * ‖x 0 - xs‖ := fun t => by
    rw [stability_solution_eq_iterate hx t]; exact hbound _ hx0 t
  refine ⟨hb, ?_⟩
  have hdiv : Tendsto (fun t : ℕ => t / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * N, fun t ht => (Nat.le_div_iff_mul_le hN1).mpr ht⟩
  have hgeo : Tendsto (fun t : ℕ => C * (3 / 4 : ℝ) ^ (t / N) * ‖x 0 - xs‖) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (by norm_num)).comp hdiv
    have h2 := (h.const_mul C).mul_const ‖x 0 - xs‖
    simpa only [Function.comp_def, mul_zero, zero_mul] using h2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg _) hb hgeo)

/-- Acemoglu, Theorem 2.3, MS p. 52: if `G : ℝⁿ → ℝⁿ` is differentiable at a steady state
`x* = G(x*)` and every eigenvalue of `A = DG(x*)` lies strictly inside the unit circle, then
`x*` is locally asymptotically stable (Definition 2.4); the neighbourhood is an open ball. -/
theorem theorem_2_3 {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hfix : G xs = xs) (hG : DifferentiableAt ℝ G xs)
    (hA : Miao.DifferenceEquations.IsStableMatrix
      ((LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).map
        Complex.ofRealHom)) :
    definition_2_4_local G xs := by
  obtain ⟨ρ, hρ, C, -, N, -, h⟩ := theorem_2_3_rate G xs hfix hG hA
  refine ⟨Metric.ball xs ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, fun x hx hx0 => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  exact (h x hx hx0).2

/-- Acemoglu, Theorem 2.3, MS p. 52, with the book's hypothesis that `G` is continuously
differentiable at `x*`. -/
theorem theorem_2_3_contDiff {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hfix : G xs = xs) (hG : ContDiffAt ℝ 1 G xs)
    (hA : Miao.DifferenceEquations.IsStableMatrix
      ((LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).map
        Complex.ofRealHom)) :
    definition_2_4_local G xs :=
  theorem_2_3 G xs hfix (hG.differentiableAt (by norm_num)) hA

/-! ### Corollary 2.1: the scalar case -/

/-- Acemoglu, Corollary 2.1 (first part), MS p. 52: for `|a| < 1`, the linear difference
equation `x(t + 1) = a x(t) + b` has the unique steady state `x* = b/(1 − a)`, and it is
globally asymptotically stable. -/
theorem corollary_2_1_linear {a b : ℝ} (ha : |a| < 1) :
    (∃! xs : ℝ, a * xs + b = xs) ∧ b / (1 - a) = a * (b / (1 - a)) + b ∧
      definition_2_4_global (fun x => a * x + b) (b / (1 - a)) := by
  have ha1 : a ≠ 1 := by
    intro h; rw [h, abs_one] at ha; exact lt_irrefl _ ha
  have hne : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have hss := Acemoglu.DifferentialEquations.text_B_8_scalar_steady_state ha1 b
  refine ⟨⟨b / (1 - a), hss.symm, fun y hy => ?_⟩, hss, fun x hx =>
    Acemoglu.DifferentialEquations.text_B_8_scalar_tendsto ha hx⟩
  field_simp
  linarith

/-- Acemoglu, Corollary 2.1 (second part, local), MS pp. 52–53: if `g(x*) = x*`, `g` is
differentiable at `x*` and `|g'(x*)| < 1`, then `x*` is locally asymptotically stable
(AKMM's `solow_local_stability`; continuity of `g` is not needed). -/
theorem corollary_2_1_local {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs)
    (hfix : g xs = xs) (hslope : |g'| < 1) : definition_2_4_local g xs := by
  obtain ⟨ε, hε, ρ, hρ0, hρ1, h⟩ := AKMM.Solow.solow_local_stability hg hfix hslope
  refine ⟨Metric.ball xs ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun x hx hx0 => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hx0
  have hit : x = fun t => g^[t] (x 0) := funext (stability_solution_eq_iterate hx)
  rw [hit]
  exact (h (x 0) hx0).2

/-- The compactness step missing from the printed proof of Corollary 2.1: if `g` is continuous,
`g(x*) = x*` and `|g(x) − x*| < |x − x*|` for every `x ≠ x*`, then every solution of
`x(t + 1) = g(x(t))` converges to `x*`. (The distance to `x*` decreases to some `d`; a limit
point `y` of the bounded orbit has `|y − x*| = |g(y) − x*| = d`, so `d = 0`.) -/
theorem stability_global_of_dist_lt {g : ℝ → ℝ} {xs : ℝ} (hc : Continuous g) (hfix : g xs = xs)
    (hlt : ∀ x, x ≠ xs → |g x - xs| < |x - xs|) : definition_2_4_global g xs := by
  intro x hx
  set d : ℕ → ℝ := fun t => |x t - xs| with hd
  have hstep : ∀ t, d (t + 1) ≤ d t := by
    intro t
    simp only [hd, hx t]
    by_cases he : x t = xs
    · rw [he, hfix]
    · exact (hlt _ he).le
  have hanti : Antitone d := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
  have hlim : Tendsto d atTop (𝓝 (⨅ t, d t)) := tendsto_atTop_ciInf hanti hbdd
  set D := ⨅ t, d t with hD
  have hD0 : 0 ≤ D := le_ciInf fun t => abs_nonneg _
  have hDzero : D = 0 := by
    by_contra hne
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hne)
    have hmem : ∀ t, x t ∈ Metric.closedBall xs (d 0) := by
      intro t
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hanti (Nat.zero_le t)
    obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_closedBall xs (d 0)).tendsto_subseq hmem
    have h1 : Tendsto (fun k => d (φ k)) atTop (𝓝 |y - xs|) :=
      ((continuous_abs.comp (continuous_sub_right xs)).tendsto y).comp hy
    have h2 : Tendsto (fun k => d (φ k)) atTop (𝓝 D) := hlim.comp hφ.tendsto_atTop
    have hyD : |y - xs| = D := tendsto_nhds_unique h1 h2
    have h3 : Tendsto (fun k => d (φ k + 1)) atTop (𝓝 |g y - xs|) := by
      have : Tendsto (fun k => g (x (φ k))) atTop (𝓝 (g y)) := (hc.tendsto y).comp hy
      have h' := ((continuous_abs.comp (continuous_sub_right xs)).tendsto (g y)).comp this
      refine h'.congr fun k => ?_
      simp [hd, hx]
    have h4 : Tendsto (fun k => d (φ k + 1)) atTop (𝓝 D) :=
      hlim.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hgyD : |g y - xs| = D := tendsto_nhds_unique h3 h4
    have hyne : y ≠ xs := by
      intro h; rw [h, sub_self, abs_zero] at hyD; exact hne hyD.symm
    have := hlt y hyne
    linarith
  rw [hDzero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim

/-- Acemoglu, Corollary 2.1 (second part, global), MS pp. 52–53: if `g` is differentiable on
`ℝ`, `g(x*) = x*` and `|g'(x)| < 1` for every `x`, then `x*` is globally asymptotically stable.
The mean value theorem gives `|g(x) − x*| < |x − x*|` for `x ≠ x*` (the printed proof stops
here), and `stability_global_of_dist_lt` supplies the convergence. -/
theorem corollary_2_1_global {g : ℝ → ℝ} {xs : ℝ} (hd : Differentiable ℝ g) (hfix : g xs = xs)
    (hslope : ∀ x, |deriv g x| < 1) : definition_2_4_global g xs := by
  refine stability_global_of_dist_lt hd.continuous hfix fun x hx => ?_
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g hlt hd.continuous.continuousOn
      (fun y _ => (hd y).differentiableWithinAt)
    have hne : xs - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have heq : g xs - g x = deriv g c * (xs - x) := by rw [hc]; field_simp
    rw [hfix] at heq
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm x xs]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hne) (hslope c)
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g hgt hd.continuous.continuousOn
      (fun y _ => (hd y).differentiableWithinAt)
    have hne : x - xs ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have heq : g x - g xs = deriv g c * (x - xs) := by rw [hc]; field_simp
    rw [hfix] at heq
    rw [heq, abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hne) (hslope c)

/-- The map `x ↦ (x + 1)/2` for `x > 1`, `x ↦ x/2` otherwise. -/
noncomputable def stabilityGapMap (x : ℝ) : ℝ := if 1 < x then (x + 1) / 2 else x / 2

/-- The printed proof of Corollary 2.1 (global part) only shows `|x(t + 1) − x*| < |x(t) − x*|`.
That inequality alone does not give convergence: `stabilityGapMap` fixes `0` and satisfies
`|g(x)| < |x|` for every `x ≠ 0`, yet the solution from `3` is `1 + 2 (1/2)ᵗ`, which tends to `1`.
(This map is discontinuous at `1`; for the book's differentiable `g` the corollary holds,
`corollary_2_1_global`.) -/
theorem corollary_2_1_printed_proof_gap :
    stabilityGapMap 0 = 0 ∧ (∀ x, x ≠ 0 → |stabilityGapMap x - 0| < |x - 0|) ∧
      ¬ definition_2_4_global stabilityGapMap 0 := by
  refine ⟨by norm_num [stabilityGapMap], fun x hx => ?_, ?_⟩
  · simp only [stabilityGapMap, sub_zero]
    split_ifs with h1
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [abs_div, abs_two]
      have := abs_pos.mpr hx
      linarith
  · intro h
    set x : ℕ → ℝ := fun t => 1 + 2 * (1 / 2) ^ t with hxdef
    have hx : ∀ t, x (t + 1) = stabilityGapMap (x t) := by
      intro t
      have hpos : (0 : ℝ) < 2 * (1 / 2) ^ t := by positivity
      simp only [hxdef, stabilityGapMap, show 1 < 1 + 2 * (1 / 2 : ℝ) ^ t by linarith,
        ↓reduceIte, pow_succ]
      ring
    have hlim := h x hx
    have hge : ∀ t, 1 ≤ x t := fun t => by
      have : (0 : ℝ) ≤ 2 * (1 / 2) ^ t := by positivity
      simp only [hxdef]; linarith
    have := ge_of_tendsto' hlim hge
    norm_num at this

end Stability

end Acemoglu.Solow
