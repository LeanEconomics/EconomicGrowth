/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.StableManifoldJump

/-! # Planar saddles with an exponentially vanishing forcing term

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, for asymptotically
autonomous planar systems such as the normalised Ramsey system with technology diffusion of
Proposition 18.3, MS pp. 709–710: `ẋ = Ax + F(q(t), x)` in `ℝ²` with `q(t) = q₀e^{-βt}`,
`det A < 0` and `F` of higher order at `0`. With `q` as a third state the system is autonomous with
Jacobian `diag(-β) ⊕ A`, which is hyperbolic with two stable eigenvalues, and
`stableManifold_jump_coord` gives existence and uniqueness of the jump variable among all solutions
that stay near `0`.

* `saddle_left_eigenvector_zero`: a left eigenvector of a positive eigenvalue annihilates the
  stable subspace (a criterion for "the jump direction is not stable" in any dimension).
* `forcedSaddleMatrix` and `forcedSaddle_eigen`, `forcedSaddle_hyperbolic`,
  `forcedSaddle_stableEigenCount`, `forcedSaddle_jump_not_mem`: the `3 × 3` Jacobian.
* `stableManifold_jump_planar_forced`: the theorem; instance
  `stableManifold_jump_planar_forced_instance`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module Polynomial
open Acemoglu.DifferentialEquations

section StableManifoldForced

/-- If `w` is a left eigenvector of `M` with eigenvalue `l > 0` (`w ⬝ Mv = l (w ⬝ v)` for all `v`),
then `w ⬝ v = 0` for every `v` in the stable subspace: `w ⬝ e^{tM}v = e^{lt}(w ⬝ v)` tends to
`0`. -/
theorem saddle_left_eigenvector_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (w : (Fin n → ℝ) →L[ℝ] ℝ) {l : ℝ} (hl : 0 < l) (hw : ∀ v, w (M *ᵥ v) = l * w v)
    {v : Fin n → ℝ} (hv : v ∈ saddleStableSpace M) : w v = 0 := by
  set z : ℝ → ℝ := fun t => w (exp (t • matrixCLM M) v)
  have hz : ∀ t, HasDerivAt z (l * z t) t := by
    intro t
    have h1 := saddle_solution_hasDerivAt M (xs := 0) (b := 0) (by simp) v t
    simp only [zero_add, add_zero] at h1
    exact (w.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (hw _)
  have hz0 : z 0 = w v := by simp [z]
  have hform : ∀ t, 0 ≤ t → z t = w v * Real.exp (l * t) := by
    intro t ht
    have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => z s - w v * Real.exp (l * s))
        (l * (z s - w v * Real.exp (l * s))) s := by
      intro s _
      have h1 : HasDerivAt (fun s => Real.exp (l * s)) (l * Real.exp (l * s)) s := by
        have := ((hasDerivAt_id s).const_mul l).exp
        exact this.congr_deriv (by simp only [id, mul_one]; ring)
      exact ((hz s).sub (h1.const_mul (w v))).congr_deriv (by ring)
    exact sub_eq_zero.1 (stableManifold_scalar_unique hd (by simp [hz0]) ht)
  have hlim : Tendsto z atTop (𝓝 0) := by
    have h1 := (w.continuous.tendsto 0).comp (saddle_tendsto M hv)
    rw [map_zero] at h1
    exact h1
  have hle : ∀ t, 0 ≤ t → |w v| ≤ |z t| := by
    intro t ht
    rw [hform t ht, abs_mul, Real.abs_exp]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  have h0 := ge_of_tendsto hlim.abs ((eventually_ge_atTop 0).mono hle)
  rw [abs_zero] at h0
  exact abs_nonpos_iff.1 h0

/-- The Jacobian `diag(-β) ⊕ A` of a planar system with the forcing state `q̇ = -βq` added as the
first coordinate. -/
def forcedSaddleMatrix (β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-β, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1]

/-- `forcedSaddleMatrix β A` with `det A < 0` has the eigenvalues `-β` and `l₁ < 0 < l₂`. -/
theorem forcedSaddle_eigen (β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det < 0) :
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ l1 + l2 = A 0 0 + A 1 1 ∧
      l1 * l2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
      (forcedSaddleMatrix β A).charpoly = (X - C (-β)) * (X - C l1) * (X - C l2) := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := saddle2_eigen A hdet
  rw [Matrix.trace_fin_two] at hsum
  rw [Matrix.det_fin_two] at hprod
  refine ⟨l1, l2, h1, h2, hsum, hprod, ?_⟩
  have hs : (C l1 + C l2 : ℝ[X]) = C (A 0 0) + C (A 1 1) := by
    rw [← map_add, hsum, map_add]
  have hp : (C l1 * C l2 : ℝ[X]) = C (A 0 0) * C (A 1 1) - C (A 0 1) * C (A 1 0) := by
    rw [← map_mul, hprod, map_sub, map_mul, map_mul]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [forcedSaddleMatrix, Matrix.charmatrix_apply]
  simp
  linear_combination (X + C β) * X * hs - (X + C β) * hp

/-- `forcedSaddleMatrix β A` is hyperbolic if `β > 0` and `det A < 0`. -/
theorem forcedSaddle_hyperbolic {β : ℝ} (hβ : 0 < β) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det < 0) : DifferentialEquations.IsHyperbolic (forcedSaddleMatrix β A) := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := forcedSaddle_eigen β A hdet
  intro z hz
  have hs : (l1 : ℂ) + l2 = A 0 0 + A 1 1 := by exact_mod_cast hsum
  have hp : (l1 : ℂ) * l2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by exact_mod_cast hprod
  have e : ((forcedSaddleMatrix β A).map (algebraMap ℝ ℂ) - z • 1).det =
      -((z + β) * (z - l1) * (z - l2)) := by
    rw [Matrix.det_fin_three]
    simp [forcedSaddleMatrix]
    linear_combination (z + β) * hp - (z + β) * z * hs
  rw [e, neg_eq_zero] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [eq_neg_of_add_eq_zero_left h]; simp; linarith
    · rw [sub_eq_zero.1 h]; simp; linarith
  · rw [sub_eq_zero.1 h]; simp; linarith

/-- `forcedSaddleMatrix β A` has two stable eigenvalues if `β > 0` and `det A < 0`. -/
theorem forcedSaddle_stableEigenCount {β : ℝ} (hβ : 0 < β) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det < 0) : stableEigenCount (forcedSaddleMatrix β A) = 2 := by
  obtain ⟨l1, l2, h1, h2, -, -, hcp⟩ := forcedSaddle_eigen β A hdet
  rw [stableEigenCount, hcp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_C,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [hβ, h1, h2.le]

/-- If `det A < 0` and `A₀₁ ≠ 0`, the jump direction `(0, 0, 1)` is not in the stable subspace of
`forcedSaddleMatrix β A`: `(0, l₂ - A₁₁, A₀₁)` is a left eigenvector of the positive root `l₂`. -/
theorem forcedSaddle_jump_not_mem (β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det < 0)
    (h01 : A 0 1 ≠ 0) :
    (Pi.single 2 1 : Fin 3 → ℝ) ∉ saddleStableSpace (forcedSaddleMatrix β A) := by
  obtain ⟨l1, l2, -, h2, hsum, hprod, -⟩ := forcedSaddle_eigen β A hdet
  intro hmem
  set w : (Fin 3 → ℝ) →L[ℝ] ℝ := (l2 - A 1 1) • ContinuousLinearMap.proj 1 +
    A 0 1 • ContinuousLinearMap.proj 2
  have hw : ∀ v : Fin 3 → ℝ, w v = (l2 - A 1 1) * v 1 + A 0 1 * v 2 := fun v => by simp [w]
  have h := saddle_left_eigenvector_zero (forcedSaddleMatrix β A) w h2 (fun v => by
    rw [hw, hw]
    simp [forcedSaddleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (-(l2 * v 1)) * hsum + v 1 * hprod) hmem
  rw [hw] at h
  exact h01 (by simpa using h)

/-- Acemoglu, Theorem 7.19, MS p. 295, for a planar saddle with forcing `q(t) = q₀e^{-βt}` (as in
Proposition 18.3, MS pp. 709–710). Let `det A < 0`, `A₀₁ ≠ 0`, `β > 0`, and let `F(q, x, y)` vanish
at `0` with strict derivative `0` there. For every `r₀ > 0` there are `0 < r ≤ r₀` and `δ > 0` such
that for `|q₀| < δ`, `|x₀| < δ` the system `(ẋ, ẏ) = A(x, y) + F(q₀e^{-βt}, x, y)` has a solution
on `[0, ∞)` with `x(0) = x₀` that converges to `0` and stays within `r` of it, and **every**
solution on `[0, ∞)` with `x(0) = x₀` that stays within `r` of `0`, whatever its `y(0)`, equals
it. -/
theorem stableManifold_jump_planar_forced {β : ℝ} (hβ : 0 < β) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det < 0) (h01 : A 0 1 ≠ 0) (F : (Fin 3 → ℝ) → Fin 2 → ℝ) (hF0 : F 0 = 0)
    (hF : HasStrictFDerivAt F (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ ∀ q₀ x₀ : ℝ, |q₀| < δ → |x₀| < δ →
      ∃ x y : ℝ → ℝ, x 0 = x₀ ∧
        (∀ t, 0 ≤ t →
          HasDerivAt x (A 0 0 * x t + A 0 1 * y t +
            F ![q₀ * Real.exp (-β * t), x t, y t] 0) t ∧
          HasDerivAt y (A 1 0 * x t + A 1 1 * y t +
            F ![q₀ * Real.exp (-β * t), x t, y t] 1) t ∧ |x t| < r ∧ |y t| < r) ∧
        Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
        ∀ x' y' : ℝ → ℝ, x' 0 = x₀ →
          (∀ t, 0 ≤ t →
            HasDerivAt x' (A 0 0 * x' t + A 0 1 * y' t +
              F ![q₀ * Real.exp (-β * t), x' t, y' t] 0) t ∧
            HasDerivAt y' (A 1 0 * x' t + A 1 1 * y' t +
              F ![q₀ * Real.exp (-β * t), x' t, y' t] 1) t ∧ |x' t| ≤ r ∧ |y' t| ≤ r) →
          ∀ t, 0 ≤ t → x' t = x t ∧ y' t = y t := by
  set M := forcedSaddleMatrix β A with hMdef
  set R : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => ![0, F v 0, F v 1]
  set G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => matrixCLM M v + R v
  have hG0 : ∀ v, G v 0 = -β * v 0 := fun v => by
    simp [G, R, hMdef, forcedSaddleMatrix, matrixCLM_apply, dotProduct, Fin.sum_univ_three]
  have hG1 : ∀ v, G v 1 = A 0 0 * v 1 + A 0 1 * v 2 + F v 0 := fun v => by
    simp [G, R, hMdef, forcedSaddleMatrix, matrixCLM_apply, dotProduct, Fin.sum_univ_three]
  have hG2 : ∀ v, G v 2 = A 1 0 * v 1 + A 1 1 * v 2 + F v 1 := fun v => by
    simp [G, R, hMdef, forcedSaddleMatrix, matrixCLM_apply, dotProduct, Fin.sum_univ_three]
  have hR : HasStrictFDerivAt R (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 := by
    have hFi := hasStrictFDerivAt_pi'.1 hF
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (hasStrictFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)).congr_fderiv (by ext; simp)
    · exact (hFi 0).congr_fderiv (by ext; simp)
    · exact (hFi 1).congr_fderiv (by ext; simp)
  have hG : HasStrictFDerivAt G (matrixCLM M) 0 :=
    ((matrixCLM M).hasStrictFDerivAt.add hR).congr_fderiv (add_zero _)
  have hGz : G 0 = 0 := by
    funext i
    fin_cases i <;> simp [G, R, hF0]
  have hMM := saddle_toMatrix'_matrixCLM M
  obtain ⟨r, δ, hr, hrr₀, hδ, H⟩ := stableManifold_jump_coord G (matrixCLM M) 0 hG hGz
    (by rw [hMM]; exact forcedSaddle_hyperbolic hβ A hdet) 2
    (by rw [hMM, forcedSaddle_stableEigenCount hβ A hdet])
    (by rw [hMM]; exact forcedSaddle_jump_not_mem β A hdet h01) hr₀
  refine ⟨r, min δ r, hr, hrr₀, lt_min hδ hr, fun q₀ x₀ hq hx => ?_⟩
  have hexp : ∀ t, HasDerivAt (fun t => q₀ * Real.exp (-β * t))
      (-β * (q₀ * Real.exp (-β * t))) t := fun t => by
    have h1 := (((hasDerivAt_id t).const_mul (-β)).exp).const_mul q₀
    exact h1.congr_deriv (by simp only [id, mul_one]; ring)
  obtain ⟨u, hu0, hud, hul, hub, huu⟩ := H ![q₀, x₀, 0] (by
    intro j hj
    fin_cases j
    · simpa using hq.trans_le (min_le_left _ _)
    · simpa using hx.trans_le (min_le_left _ _)
    · exact absurd rfl hj)
  have hud' := fun t ht => hasDerivAt_pi.1 (hud t ht)
  have hu00 : u 0 0 = q₀ := by simpa using hu0 0 (by decide)
  have hu01 : u 0 1 = x₀ := by simpa using hu0 1 (by decide)
  have huq : ∀ t, 0 ≤ t → u t 0 = q₀ * Real.exp (-β * t) := fun t ht => by
    refine sub_eq_zero.1 (stableManifold_scalar_unique (c := -β)
      (d := fun t => u t 0 - q₀ * Real.exp (-β * t)) (fun s hs => ?_) (by simp [hu00]) ht)
    have h1 := hud' s hs 0
    rw [hG0] at h1
    exact (h1.sub (hexp s)).congr_deriv (by ring)
  have huv : ∀ t, 0 ≤ t → ![q₀ * Real.exp (-β * t), u t 1, u t 2] = u t := fun t ht => by
    rw [← huq t ht]
    funext i
    fin_cases i <;> rfl
  have hco : ∀ t, 0 ≤ t → ∀ i, |u t i| < r := fun t ht i => by
    have h1 := hub t ht
    rw [sub_zero] at h1
    exact (norm_le_pi_norm (u t) i).trans_lt h1
  refine ⟨fun t => u t 1, fun t => u t 2, hu01, fun t ht => ⟨?_, ?_, hco t ht 1, hco t ht 2⟩,
    by simpa using tendsto_pi_nhds.1 hul 1, by simpa using tendsto_pi_nhds.1 hul 2,
    fun x' y' hx0 hxy t ht => ?_⟩
  · have h1 := hud' t ht 1
    rw [hG1] at h1
    simpa only [huv t ht] using h1
  · have h1 := hud' t ht 2
    rw [hG2] at h1
    simpa only [huv t ht] using h1
  · have h1 := huu (fun t => ![q₀ * Real.exp (-β * t), x' t, y' t]) (fun j hj => by
      fin_cases j
      · simp
      · simpa using hx0
      · exact absurd rfl hj) (fun s hs => by
      obtain ⟨h1, h2, -, -⟩ := hxy s hs
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact (hexp s).congr_deriv (by simp [hG0])
      · exact h1.congr_deriv (by simp [hG1])
      · exact h2.congr_deriv (by simp [hG2])) (fun s hs => by
      obtain ⟨-, -, h1, h2⟩ := hxy s hs
      rw [sub_zero]
      refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
      fin_cases i
      · have he : Real.exp (-β * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hq' : |q₀| ≤ r := (hq.trans_le (min_le_right _ _)).le
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, Real.abs_exp]
        calc |q₀| * Real.exp (-β * s) ≤ |q₀| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
          _ ≤ r := by linarith
      · simpa using h1
      · simpa using h2) t ht
    exact ⟨by simpa using congrFun h1 1, by simpa using congrFun h1 2⟩

/-- Non-vacuity of `stableManifold_jump_planar_forced`: `β = 1`, `A = [[0, -1], [-1, 0]]` and the
forcing `F(q, x, y) = (q², q x)` satisfy its hypotheses. -/
theorem stableManifold_jump_planar_forced_instance :
    (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 ∧
      (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0 ∧
      (fun v : Fin 3 → ℝ => ![v 0 ^ 2, v 0 * v 1]) 0 = 0 ∧
      HasStrictFDerivAt (fun v : Fin 3 → ℝ => ![v 0 ^ 2, v 0 * v 1])
        (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
  refine ⟨by rw [Matrix.det_fin_two]; norm_num, by simp, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp
  · have h0 := hasStrictFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (0 : Fin 3 → ℝ)
    have h1 := hasStrictFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (0 : Fin 3 → ℝ)
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (h0.pow 2).congr_fderiv (by ext; simp)
    · exact (h0.mul h1).congr_fderiv (by ext; simp)

end StableManifoldForced

end Acemoglu.OptimalControl
