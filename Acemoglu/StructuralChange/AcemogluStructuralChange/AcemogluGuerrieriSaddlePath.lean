/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.StableManifoldLocal
import AcemogluStructuralChange.AcemogluGuerrieriStability

/-!
# Acemoglu–Guerrieri: nonlinear saddle-path stability of the CGP (Exercise 20.16(5))

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.16(5), MS p. 847: the detrended
system (20.80) in `(ϕ, χ, κ)` is locally saddle-path stable at the rest point `(ϕ*, χ*, 1)` of
the CGP (Exercise 20.16(4)). The linearisation has two negative eigenvalues and one positive one
(`exercise_20_16_5`); here the nonlinear statement is proved from the stable manifold theorem for
flows (Theorem 7.19, in the confined form `stableManifoldLocal`).

* `AcemogluGuerrieri.field`: the right side of (20.80) as a map `ℝ³ → ℝ³`;
  `AcemogluGuerrieri.restPoint`: `(ϕ*, χ*, 1)`.
* `acemogluGuerrieri_field_contDiffAt`: the field is `C¹` near the rest point (it involves
  `χ^{−(1−α₁)}`, `κ^{−(1−α₁)}` and `η(κ)`, so it is only `C¹` where `χ, κ > 0`).
* `acemogluGuerrieri_jacobian`: the Jacobian at the rest point is
  `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` (entries from `exercise_20_16_5_partials`).
* `acemogluGuerrieri_saddle3_hyperbolic`, `acemogluGuerrieri_saddle3_stableEigenCount`: such a
  matrix with `J₁₂ < 0`, `μ < 0` is hyperbolic with two stable eigenvalues;
  `acemogluGuerrieri_saddle3_jump_not_mem`: the `ϕ` direction `(1, 0, 0)` is not in its stable
  subspace, so the stable subspace is a graph over the `(χ, κ)` coordinates.
* `acemogluGuerrieri_cutoff`: a smooth bounded function equal to the identity near `0`, used to
  extend the field from a ball around the rest point to a `C¹` field on all of `ℝ³` (the extension
  is only used inside the ball, where it equals (20.80)).
* `exercise_20_16_5_nonlinear`: under (20.37), (20.64), `θ > 0` and the transversality condition
  `(1−θ)a₁/(1−α₁) < ρ − n`, there are a 2-dimensional subspace `S`, a Lipschitz graph map `h`
  and radii such that (i) from every point `x* + e + h(e)` (`e ∈ S`, small) the system (20.80)
  itself has a solution converging to the rest point, staying in a small ball where `ϕ, χ, κ > 0`,
  and unique among solutions staying in that ball; (ii) for every pair of predetermined values
  `(χ₀, κ₀)` near `(χ*, 1)` there is exactly one jump value `ϕ₀` with `(ϕ₀, χ₀, κ₀)` on this local
  stable manifold. Its hypotheses hold for a concrete economy
  (`exercise_20_16_5_nonlinear_hypotheses`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set Polynomial Module
open AcemogluGuerrieri Acemoglu.OptimalControl Acemoglu.DifferentialEquations

section AcemogluGuerrieriSaddlePath

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- (20.80) as a vector field on `ℝ³`, coordinates `(ϕ, χ, κ)`. -/
noncomputable def field (n ρ θ a₁ a₂ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![E.phiDot ρ θ a₁ (v 0) (v 1) (v 2), E.chiDot n a₁ (v 0) (v 1) (v 2),
    E.kappaDot n a₁ a₂ (v 0) (v 1) (v 2)]

/-- The rest point `(ϕ*, χ*, 1)` of (20.80) (Exercise 20.16(4)). -/
noncomputable def restPoint (n ρ θ a₁ : ℝ) : Fin 3 → ℝ :=
  ![E.phiStar n ρ θ a₁, E.chiStar ρ θ a₁, 1]

end AcemogluGuerrieri

variable {E : AcemogluGuerrieri}

/-- The rest point is an equilibrium of `AcemogluGuerrieri.field` (Exercise 20.16(4)). -/
theorem acemogluGuerrieri_field_restPoint (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ}
    (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.field n ρ θ a₁ a₂ (E.restPoint n ρ θ a₁) = 0 := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  funext i
  fin_cases i
  · exact h1
  · exact h3
  · exact h4 _ _

/-- The field (20.80) is `C¹` at the rest point (hence on a neighbourhood of it). -/
theorem acemogluGuerrieri_field_contDiffAt (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    ContDiffAt ℝ 1 (E.field n ρ θ a₁ a₂) (E.restPoint n ρ θ a₁) := by
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hc0 := acemogluGuerrieri_c_pos hv
  have hγ := hv.γ_pos
  have hα2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have h1e : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have r1 : E.restPoint n ρ θ a₁ 1 = E.chiStar ρ θ a₁ := rfl
  have r2 : E.restPoint n ρ θ a₁ 2 = 1 := rfl
  have k1 : (1 : ℝ) + E.c * ((1 - 1) / 1) ≠ 0 := by norm_num
  have k2 : ((1 : ℝ) + E.c * ((1 - 1) / 1))⁻¹ ≠ 0 := by norm_num
  have k3 : (1 : ℝ) + E.α₁ / E.α₂ * ((1 - 1) / 1) ≠ 0 := by norm_num
  have k4 : (1 : ℝ) ≠ 0 := one_ne_zero
  have k6 : E.chiStar ρ θ a₁ ≠ 0 := hχ.ne'
  have k7 : E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * ((1 - 1) / 1)) ^ (E.ε / (E.ε - 1)) ≠
      0 := by
    rw [show (1 : ℝ) + E.α₁ / E.α₂ * ((1 - 1) / 1) = 1 by ring, one_rpow, mul_one]
    positivity
  have k5 : (1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (1 - (1 + E.c * ((1 - 1) / 1))⁻¹) ≠ 0 := by
    simp [h1e]
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simp only [AcemogluGuerrieri.field, AcemogluGuerrieri.phiDot, AcemogluGuerrieri.eta,
      AcemogluGuerrieri.lam]
    simp only [Fin.isValue, one_div, neg_sub, Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))
  · simp only [AcemogluGuerrieri.field, AcemogluGuerrieri.chiDot, AcemogluGuerrieri.chiGrowth,
      AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
    simp only [Fin.isValue, neg_sub, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))
  · simp only [AcemogluGuerrieri.field, AcemogluGuerrieri.kappaDot, AcemogluGuerrieri.chiGrowth,
      AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
    simp only [Fin.isValue, neg_sub, Fin.reduceFinMk, Matrix.cons_val]
    fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))

/-- Acemoglu, Exercise 20.16(5), MS p. 847: the Jacobian of (20.80) at the rest point, as a
matrix, for any Fréchet derivative `D` there: `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with
`J₁₂, J₂₂, μ` as in `exercise_20_16_5_partials` and `J₁₃, J₂₃` the `κ`-partials. -/
theorem acemogluGuerrieri_jacobian (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ}
    (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) {D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hD : HasFDerivAt (E.field n ρ θ a₁ a₂) D (E.restPoint n ρ θ a₁)) :
    LinearMap.toMatrix' (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      !![0, -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
            (θ * E.chiStar ρ θ a₁)), D (Pi.single 2 1) 0;
          -1, ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁), D (Pi.single 2 1) 1;
          0, 0, -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))))] := by
  obtain ⟨p00, p01, p10, p11, p20, p21, p22⟩ :=
    exercise_20_16_5_partials (n := n) (a₂ := a₂) hv hε hθ hP
  have hl : ∀ (j : Fin 3) (i : Fin 3), HasDerivAt
      (fun t => E.field n ρ θ a₁ a₂ (Function.update (E.restPoint n ρ θ a₁) j t) i)
      (D (Pi.single j 1) i) (E.restPoint n ρ θ a₁ j) := by
    intro j i
    have h1 := hD
    rw [← Function.update_eq_self j (E.restPoint n ρ θ a₁)] at h1
    exact hasDerivAt_pi.1 (h1.comp_hasDerivAt _ (hasDerivAt_update _ j _)) i
  ext i j
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j
  · exact (hl 0 0).unique (by convert p00 using 1 <;> rfl)
  · exact (hl 1 0).unique (by convert p01 using 1 <;> rfl)
  · simp
  · exact (hl 0 1).unique (by convert p10 using 1 <;> rfl)
  · exact (hl 1 1).unique (by convert p11 using 1 <;> rfl)
  · simp
  · exact (hl 0 2).unique (by convert p20 using 1 <;> rfl)
  · exact (hl 1 2).unique (by convert p21 using 1 <;> rfl)
  · exact (hl 2 2).unique (by convert p22 using 1 <;> rfl)

/-- A matrix `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0` and `μ < 0` is
hyperbolic: no eigenvalue on the imaginary axis. -/
theorem acemogluGuerrieri_saddle3_hyperbolic {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0)
    (hμ : μ < 0) :
    DifferentialEquations.IsHyperbolic
      (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -, -⟩ :=
    exercise_20_16_5_eigen (J₁₃ := J₁₃) (J₂₃ := J₂₃) (J₂₂ := J₂₂) h12 hμ
  intro z hz
  have hs : (l1 : ℂ) + l2 = J₂₂ := by exact_mod_cast hsum
  have hp : (l1 : ℂ) * l2 = J₁₂ := by exact_mod_cast hprod
  have e : ((!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ).map
      (algebraMap ℝ ℂ) - z • 1).det = -((z - μ) * (z - l1) * (z - l2)) := by
    rw [Matrix.det_fin_three]
    simp
    linear_combination (z - μ) * hp - (z - μ) * z * hs
  rw [e, neg_eq_zero] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h]; simp; linarith
    · rw [sub_eq_zero.1 h]; simp; linarith
  · rw [sub_eq_zero.1 h]; simp; linarith

/-- A matrix `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0` and `μ < 0` has exactly
two eigenvalues with negative real part (counted with multiplicity). -/
theorem acemogluGuerrieri_saddle3_stableEigenCount {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0)
    (hμ : μ < 0) :
    stableEigenCount (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ) = 2 := by
  obtain ⟨l1, l2, h1, h2, -, -, -, hcp⟩ :=
    exercise_20_16_5_eigen (J₁₃ := J₁₃) (J₂₃ := J₂₃) (J₂₂ := J₂₂) h12 hμ
  rw [stableEigenCount, hcp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_C,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [hμ, h1, h2.le]

/-- For `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0`, `μ < 0`, the jump direction
`(1, 0, 0)` is not in the stable subspace: along `e^{tA}(1, 0, 0)` the left-eigenvector coordinate
`ϕ − l₂χ + w₂κ` of the positive root `l₂` grows like `e^{l₂t}`. -/
theorem acemogluGuerrieri_saddle3_jump_not_mem {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0)
    (hμ : μ < 0) :
    (Pi.single 0 1 : Fin 3 → ℝ) ∉
      saddleStableSpace (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ]
  obtain ⟨l1, l2, -, h2, hsum, hprod, -, -⟩ :=
    exercise_20_16_5_eigen (J₁₃ := J₁₃) (J₂₃ := J₂₃) (J₂₂ := J₂₂) h12 hμ
  intro hmem
  set w2 := (J₁₃ - l2 * J₂₃) / (l2 - μ)
  have hw : w2 * (l2 - μ) = J₁₃ - l2 * J₂₃ := div_mul_cancel₀ _ (by linarith)
  set y : ℝ → Fin 3 → ℝ := fun t => NormedSpace.exp (t • matrixCLM M) (Pi.single 0 1)
  have hy : ∀ t, HasDerivAt y (M.mulVec (y t)) t := by
    intro t
    have := saddle_solution_hasDerivAt M (xs := 0) (b := 0) (by simp) (Pi.single 0 1) t
    simpa [y] using this
  set z : ℝ → ℝ := fun t => y t 0 - l2 * y t 1 + w2 * y t 2
  have hz : ∀ t, HasDerivAt z (l2 * z t) t := by
    intro t
    have hy' := hasDerivAt_pi.1 (hy t)
    have := ((hy' 0).sub ((hy' 1).const_mul l2)).add ((hy' 2).const_mul w2)
    refine this.congr_deriv ?_
    simp only [z, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination (-(y t 1)) * hprod + (l2 * y t 1) * hsum - (y t 2) * hw
  have hz0 : z 0 = 1 := by simp [z, y]
  have hconst : ∀ t, Real.exp (-l2 * t) * z t = 1 := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => Real.exp (-l2 * s) * z s) 0 s := by
      intro s
      have h1 : HasDerivAt (fun s => Real.exp (-l2 * s)) (-l2 * Real.exp (-l2 * s)) s := by
        have := ((hasDerivAt_id s).const_mul (-l2)).exp
        exact this.congr_deriv (by simp only [id, mul_one]; ring)
      exact (h1.mul (hz s)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    rw [this]
    simp [hz0]
  have hge : ∀ t, 0 ≤ t → 1 ≤ z t := by
    intro t ht
    have h := hconst t
    have he : Real.exp (-l2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hp := Real.exp_pos (-l2 * t)
    nlinarith
  have hlim : Tendsto z atTop (𝓝 0) := by
    have hy0 := saddle_tendsto M hmem
    have hc : Continuous fun v : Fin 3 → ℝ => v 0 - l2 * v 1 + w2 * v 2 := by fun_prop
    have h := (hc.tendsto 0).comp hy0
    rw [show ((0 : Fin 3 → ℝ) 0 - l2 * (0 : Fin 3 → ℝ) 1 + w2 * (0 : Fin 3 → ℝ) 2) = 0 by
      simp] at h
    exact h
  have := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hge)
  linarith

/-- A smooth bounded function equal to the identity on `[−b, b]`: `s(v) = v·f(v)` with `f` a
smooth bump equal to `1` on `[−b, b]` and supported in `(−2b, 2b)`; `|s| ≤ 2b`. -/
theorem acemogluGuerrieri_cutoff {b : ℝ} (hb : 0 < b) :
    ∃ s : ℝ → ℝ, ContDiff ℝ 1 s ∧ (∀ v, |v| ≤ b → s v = v) ∧ ∀ v, |s v| ≤ 2 * b := by
  let f : ContDiffBump (0 : ℝ) := ⟨b, 2 * b, hb, by linarith⟩
  refine ⟨fun v => v * f v, contDiff_id.mul f.contDiff, fun v hv => ?_, fun v => ?_⟩
  · change v * f v = v
    rw [f.one_of_mem_closedBall (by simpa [Real.dist_eq] using hv), mul_one]
  · by_cases hv : |v| < 2 * b
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      calc |v| * f v ≤ |v| * 1 := mul_le_mul_of_nonneg_left f.le_one (abs_nonneg v)
        _ ≤ 2 * b := by linarith
    · have : f v = 0 := by
        rw [← Function.notMem_support, f.support_eq]
        simpa [Real.dist_eq] using hv
      simp only [this, mul_zero, abs_zero]
      positivity

/-- Extension of a field that is `C¹` at `x*` to a `C¹` field on all of `ℝᵐ` that agrees with it
on a closed ball `‖x − x*‖ ≤ b` (with `b ≤ β` for a prescribed `β > 0`): compose with the smooth
coordinatewise retraction `x ↦ x* + s(x − x*)` of `acemogluGuerrieri_cutoff`. -/
theorem acemogluGuerrieri_extend {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ} {xs : Fin m → ℝ}
    (hF : ContDiffAt ℝ 1 F xs) {β : ℝ} (hβ : 0 < β) :
    ∃ (b : ℝ) (G : (Fin m → ℝ) → Fin m → ℝ), 0 < b ∧ b ≤ β ∧ ContDiff ℝ 1 G ∧
      (∀ x, ‖x - xs‖ ≤ b → G x = F x) ∧ ∀ x, ‖x - xs‖ ≤ b → ContDiffAt ℝ 1 F x := by
  obtain ⟨a, ha, hnb⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (by simp))
  have hmin : 0 < min a β := lt_min ha hβ
  set b := min a β / 4
  have hb : 0 < b := by positivity
  obtain ⟨s, hs, hsid, hsb⟩ := acemogluGuerrieri_cutoff hb
  set σ : (Fin m → ℝ) → Fin m → ℝ := fun x i => xs i + s (x i - xs i)
  have hσ : ContDiff ℝ 1 σ := contDiff_pi.2 fun i =>
    contDiff_const.add (hs.comp ((contDiff_apply ℝ ℝ i).sub contDiff_const))
  have hσa : ∀ x, dist (σ x) xs < a := by
    intro x
    rw [dist_eq_norm]
    have h1 : ‖σ x - xs‖ ≤ 2 * b := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simp only [σ, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs]
      exact hsb _
    have h2 : 2 * b < a := by
      simp only [b]
      linarith [min_le_left a β]
    linarith
  have h2b : b < a := by
    simp only [b]
    linarith [min_le_left a β]
  refine ⟨b, fun x => F (σ x), hb, by simp only [b]; linarith [min_le_right a β],
    contDiff_iff_contDiffAt.2 fun x => (hnb (hσa x)).comp x hσ.contDiffAt, fun x hx => ?_,
    fun x hx => hnb (by rw [dist_eq_norm]; linarith)⟩
  have hσx : σ x = x := by
    funext i
    have h1 := norm_le_pi_norm (x - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    simp only [σ]
    rw [hsid _ (h1.trans hx)]
    ring
  simp only [hσx]

/-- The local stable manifold as a graph over the predetermined coordinates. Let `S ⊆ ℝ³` be a
plane not containing the jump direction `e₀ = (1, 0, 0)`. Then there is `C ≥ 1` such that for
every `h` with `h 0 = 0` and Lipschitz constant `1/(2C)`, and every target `q`, there is exactly
one `e ∈ S` such that `e + h(e)` has the coordinates `1, 2` of `q`, and `‖e + h(e)‖ ≤ 4C‖q‖`.
(Projecting along `e₀` onto `S`, `e` is the fixed point of the contraction
`e ↦ P(q) − P(h(e))`.) -/
theorem acemogluGuerrieri_graph {S : Submodule ℝ (Fin 3 → ℝ)} (hS : finrank ℝ S = 2)
    (h0S : (Pi.single 0 1 : Fin 3 → ℝ) ∉ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : (Fin 3 → ℝ) → Fin 3 → ℝ, h 0 = 0 →
      (∀ v w, ‖h v - h w‖ ≤ ‖v - w‖ / (2 * C)) → ∀ q : Fin 3 → ℝ,
      ∃ e ∈ S, ‖e + h e‖ ≤ 4 * C * ‖q‖ ∧ (e + h e) 1 = q 1 ∧ (e + h e) 2 = q 2 ∧
        ∀ e' ∈ S, (e' + h e') 1 = q 1 → (e' + h e') 2 = q 2 → e' = e := by
  set e₀ : Fin 3 → ℝ := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e₀] at this
  have hc : IsCompl S (ℝ ∙ e₀) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
      (Submodule.disjoint_span_singleton_of_notMem h0S)
    rw [Module.finrank_fin_fun, hS, finrank_span_singleton he₀]
  set Pe := S.projection (ℝ ∙ e₀) hc
  set Pc : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap Pe
  have hPc : ∀ v, Pc v = Pe v := fun _ => rfl
  set C := ‖Pc‖ + 1
  have hC : 1 ≤ C := by simp only [C]; linarith [norm_nonneg Pc]
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC, fun h h0 hlip q => ?_⟩
  have hspan : ∀ v : Fin 3 → ℝ, v ∈ (ℝ ∙ e₀) ↔ v 1 = 0 ∧ v 2 = 0 := by
    intro v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp [e₀]
    · rintro ⟨h1, h2⟩
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [e₀, h1, h2]
  set T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun e => Pc q - Pc (h e)
  have hPn : ‖Pc‖ / (2 * C) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [C]
    linarith
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : T v - T w = Pc (h w - h v) := by
      simp only [T, map_sub]
      abel
    rw [e1]
    calc ‖Pc (h w - h v)‖ ≤ ‖Pc‖ * ‖h w - h v‖ := Pc.le_opNorm _
      _ ≤ ‖Pc‖ * (‖w - v‖ / (2 * C)) := mul_le_mul_of_nonneg_left (hlip w v) (norm_nonneg _)
      _ = ‖Pc‖ / (2 * C) * ‖v - w‖ := by rw [norm_sub_rev w v]; ring
      _ ≤ 1 / 2 * ‖v - w‖ := mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖v - w‖ := by norm_num
  set e := ContractingWith.fixedPoint T hT
  have hfix : T e = e := hT.fixedPoint_isFixedPt
  have hTmem : ∀ v, T v ∈ S := fun v => by
    simp only [T, ← map_sub, hPc]
    exact Submodule.projection_apply_mem hc _
  have heS : e ∈ S := hfix ▸ hTmem e
  have hchar : ∀ e' ∈ S, ((e' + h e') 1 = q 1 ∧ (e' + h e') 2 = q 2) → T e' = e' := by
    intro e' he' hq
    have hPe' : Pe e' = e' := Submodule.projection_apply_of_mem_left hc he'
    have hm : e' + h e' - q ∈ (ℝ ∙ e₀) := by
      rw [hspan]
      simp only [Pi.sub_apply, hq.1, hq.2, sub_self, and_self]
    rw [← Submodule.projection_apply_eq_zero_iff hc] at hm
    simp only [map_sub, map_add] at hm
    simp only [T, hPc]
    linear_combination -hm + hPe'
  have hcoord : (e + h e) 1 = q 1 ∧ (e + h e) 2 = q 2 := by
    have hPe : Pe e = e := Submodule.projection_apply_of_mem_left hc heS
    have hm : Pe (e + h e - q) = 0 := by
      simp only [map_sub, map_add]
      have := hfix
      simp only [T, hPc] at this
      linear_combination hPe - this
    rw [Submodule.projection_apply_eq_zero_iff hc, hspan] at hm
    simp only [Pi.sub_apply, sub_eq_zero] at hm
    exact hm
  have hT0 : T 0 = Pc q := by simp [T, h0]
  have he_le : ‖e‖ ≤ 2 * ‖Pc q‖ := by
    have h1 := hT.2.dist_le_mul e 0
    rw [hfix, hT0, dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : ‖e‖ ≤ ‖e - Pc q‖ + ‖Pc q‖ := by
      calc ‖e‖ = ‖(e - Pc q) + Pc q‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    push_cast at h1
    linarith
  have hhe : ‖h e‖ ≤ ‖e‖ := by
    have h1 := hlip e 0
    rw [h0, sub_zero, sub_zero] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg e]
  refine ⟨e, heS, ?_, hcoord.1, hcoord.2, fun e' he' h1 h2 =>
    hT.fixedPoint_unique' (hchar e' he' ⟨h1, h2⟩) hfix⟩
  calc ‖e + h e‖ ≤ ‖e‖ + ‖h e‖ := norm_add_le _ _
    _ ≤ 2 * (2 * ‖Pc q‖) := by linarith
    _ ≤ 2 * (2 * (‖Pc‖ * ‖q‖)) := by gcongr; exact Pc.le_opNorm q
    _ ≤ 4 * C * ‖q‖ := by
      have := norm_nonneg q
      simp only [C]
      nlinarith

/-- Acemoglu, Exercise 20.16(5), MS p. 847 (nonlinear local saddle-path stability of the CGP).
Under (20.37) (`E.Valid`), (20.64), `θ > 0`, `ρ + θa₁/(1−α₁) > 0` and the transversality
condition `(1−θ)a₁/(1−α₁) < ρ − n`, write `x* = (ϕ*, χ*, 1)` for the rest point of (20.80). There
are a plane `S ⊆ ℝ³` (the stable subspace of the Jacobian), a subspace `T` with `S ∩ T = 0`, a map
`h` into `T` with `h 0 = 0` and Lipschitz constant `1`, and radii `b, η, δ > 0` such that
* (local stable manifold) from every `x* + e + h(e)` with `e ∈ S`, `‖e + h(e)‖ < η`, the system
  (20.80) itself has a solution on `[0, ∞)` that converges to `x*`, stays within `b` of `x*`
  (where `ϕ, χ, κ > 0` and (20.80) is `C¹`), and is the only solution of (20.80) from that point
  staying within `b`;
* (saddle path) for every predetermined state `(χ₀, κ₀)` with `|χ₀ − χ*| < δ`, `|κ₀ − 1| < δ`
  there is exactly one jump value `ϕ₀` with `(ϕ₀, χ₀, κ₀)` on this manifold. -/
theorem exercise_20_16_5_nonlinear (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ (S T : Submodule ℝ (Fin 3 → ℝ)) (h : (Fin 3 → ℝ) → Fin 3 → ℝ) (b η δ : ℝ),
      finrank ℝ S = 2 ∧ Disjoint S T ∧ (∀ v, h v ∈ T) ∧ h 0 = 0 ∧
      (∀ v w, ‖h v - h w‖ ≤ ‖v - w‖) ∧ 0 < b ∧ 0 < η ∧ 0 < δ ∧
      (∀ v, ‖v - E.restPoint n ρ θ a₁‖ < b → ContDiffAt ℝ 1 (E.field n ρ θ a₁ a₂) v) ∧
      (∀ e ∈ S, ‖e + h e‖ < η → ∃ x : ℝ → Fin 3 → ℝ,
          x 0 = E.restPoint n ρ θ a₁ + e + h e ∧
          (∀ t, 0 ≤ t → HasDerivAt x (E.field n ρ θ a₁ a₂ (x t)) t) ∧
          Tendsto x atTop (𝓝 (E.restPoint n ρ θ a₁)) ∧
          (∀ t, 0 ≤ t → ‖x t - E.restPoint n ρ θ a₁‖ < b) ∧ (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
          ∀ y : ℝ → Fin 3 → ℝ, y 0 = E.restPoint n ρ θ a₁ + e + h e →
            (∀ t, 0 ≤ t → HasDerivAt y (E.field n ρ θ a₁ a₂ (y t)) t) →
            (∀ t, 0 ≤ t → ‖y t - E.restPoint n ρ θ a₁‖ < b) → ∀ t, 0 ≤ t → y t = x t) ∧
      ∀ χ₀ κ₀ : ℝ, |χ₀ - E.chiStar ρ θ a₁| < δ → |κ₀ - 1| < δ →
        ∃! ϕ₀ : ℝ, ∃ e ∈ S, ‖e + h e‖ < η ∧ E.restPoint n ρ θ a₁ + e + h e = ![ϕ₀, χ₀, κ₀] := by
  have hε := acemogluGuerrieri_64_ne_one h64
  obtain ⟨-, -, -, -, hχ, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  have hϕs := hϕ htvc
  have hα21 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  set xs := E.restPoint n ρ θ a₁ with hxsdef
  set F := E.field n ρ θ a₁ a₂
  set m := min (E.phiStar n ρ θ a₁) (min (E.chiStar ρ θ a₁) 1)
  have hm : 0 < m := lt_min hϕs (lt_min hχ one_pos)
  have hxm : ∀ i, m ≤ xs i := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b, G, hb, hbm, hGc, hGF, hFb⟩ := acemogluGuerrieri_extend
    (acemogluGuerrieri_field_contDiffAt (n := n) (a₂ := a₂) hv hε hP) (β := m / 2)
    (by positivity)
  set DG := fderiv ℝ G
  have hG : ∀ x, HasFDerivAt G (DG x) x := fun x =>
    (hGc.differentiable one_ne_zero x).hasFDerivAt
  have hDGc : Continuous DG := hGc.continuous_fderiv one_ne_zero
  have hev : G =ᶠ[𝓝 xs] F := by
    filter_upwards [Metric.ball_mem_nhds xs hb] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hGF x hx.le
  have hDF : HasFDerivAt F (DG xs) xs := (hG xs).congr_of_eventuallyEq hev.symm
  have hxsG : G xs = 0 := by
    rw [hGF xs (by rw [sub_self, norm_zero]; exact hb.le)]
    exact acemogluGuerrieri_field_restPoint hv hε hθ hP
  have hM := acemogluGuerrieri_jacobian hv hε hθ hP hDF
  have h12 : -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
      (θ * E.chiStar ρ θ a₁)) < 0 := by
    rw [neg_lt_zero]; positivity
  have hμ : -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))) < 0 := by
    have := acemogluGuerrieri_64_pos h64
    have e : (1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))) =
        (1 - E.α₂) * ((1 - E.ε) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁))) := by
      field_simp
    rw [e, neg_lt_zero]
    exact mul_pos hα21 this
  have hhyp : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := by
    rw [hM]; exact acemogluGuerrieri_saddle3_hyperbolic h12 hμ
  have hS2 : finrank ℝ
      (saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))) = 2 := by
    rw [stableManifoldLocal_finrank, hM]
    exact acemogluGuerrieri_saddle3_stableEigenCount h12 hμ
  have hjump : (Pi.single 0 1 : Fin 3 → ℝ) ∉
      saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := by
    rw [hM]; exact acemogluGuerrieri_saddle3_jump_not_mem h12 hμ
  obtain ⟨C, hC, hgraph⟩ := acemogluGuerrieri_graph hS2 hjump
  have hC0 : 0 < C := by linarith
  obtain ⟨η, h, hη, h0, hhT, hhlip, hsol⟩ := stableManifoldLocal G DG xs hG hDGc hxsG hhyp
    (r₀ := b / 2) (c₀ := 1 / (2 * C)) (by positivity) (by positivity)
  have hlip' : ∀ v w, ‖h v - h w‖ ≤ ‖v - w‖ / (2 * C) := fun v w =>
    (hhlip v w).trans (le_of_eq (by ring))
  refine ⟨_, _, h, b, η, η / (4 * C), hS2, stableManifoldLocal_disjoint _ hhyp, hhT, h0,
    fun v w => (hlip' v w).trans ?_, hb, hη, by positivity, fun v hv => hFb v hv.le,
    fun e he hsm => ?_,
    fun χ₀ κ₀ h1 h2 => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (v - w)]
  · obtain ⟨x, hx0, hxd, hxl, hxb, hxu⟩ := hsol e he hsm
    have hxb' : ∀ t, 0 ≤ t → ‖x t - xs‖ < b := fun t ht => (hxb t ht).trans_lt (by linarith)
    have hGx : ∀ t, 0 ≤ t → G (x t) = F (x t) := fun t ht => hGF _ (hxb' t ht).le
    refine ⟨x, hx0, fun t ht => (hGx t ht) ▸ hxd t ht, hxl, hxb', fun t ht i => ?_,
      fun y hy0 hyd hyb => hxu y hy0 (fun t ht => ?_)⟩
    · have h1 := norm_le_pi_norm (x t - xs) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      have h3 := hxm i
      have h4 := hxb' t ht
      linarith [neg_abs_le (x t i - xs i)]
    · rw [hGF _ (hyb t ht).le]
      exact hyd t ht
  · set q : Fin 3 → ℝ := ![0, χ₀ - E.chiStar ρ θ a₁, κ₀ - 1]
    have hpos : 0 < η / (4 * C) := by positivity
    have hq : ‖q‖ < η / (4 * C) := by
      refine (pi_norm_lt_iff hpos).2 fun i => ?_
      fin_cases i
      · simpa [q] using hpos
      · simpa [q, Real.norm_eq_abs] using h1
      · simpa [q, Real.norm_eq_abs] using h2
    obtain ⟨e, he, hbd, hc1, hc2, huniq⟩ := hgraph h h0 hlip' q
    have hsm : ‖e + h e‖ < η := by
      calc ‖e + h e‖ ≤ 4 * C * ‖q‖ := hbd
        _ < 4 * C * (η / (4 * C)) := by gcongr
        _ = η := by field_simp
    have hq1 : q 1 = χ₀ - E.chiStar ρ θ a₁ := rfl
    have hq2 : q 2 = κ₀ - 1 := rfl
    have hx1 : xs 1 = E.chiStar ρ θ a₁ := rfl
    have hx2 : xs 2 = 1 := rfl
    refine ⟨xs 0 + (e + h e) 0, ⟨e, he, hsm, ?_⟩, fun ϕ' ⟨e', he', _, heq⟩ => ?_⟩
    · funext i
      fin_cases i
      · simp [add_assoc]
      · simp only [Pi.add_apply] at hc1 ⊢
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hq1] at hc1
        rw [hx1]
        linarith
      · simp only [Pi.add_apply] at hc2
        change xs 2 + e 2 + h e 2 = κ₀
        rw [hq2] at hc2
        rw [hx2]
        linarith
    · have e0 := congrFun heq 0
      have e1 := congrFun heq 1
      have e2 := congrFun heq 2
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e0 e1 e2
      have hc1' : (e' + h e') 1 = q 1 := by
        rw [Pi.add_apply, hq1, ← hx1]; linarith
      have hc2' : (e' + h e') 2 = q 2 := by
        rw [Pi.add_apply, hq2]; rw [hx2] at e2; linarith
      have := huniq e' he' hc1' hc2'
      subst this
      rw [Pi.add_apply]
      linarith

/-- Non-vacuity of `exercise_20_16_5_nonlinear`: its hypotheses hold for the economy
`acemogluGuerrieri_example_valid` (`α₁ = 1/3`, `α₂ = 2/3`, `γ = ε = 1/2`) with `a₁ = a₂ = 1/10`,
`θ = 1`, `ρ = 1/20`, `n = 0` (case (i) of (20.64): `ε < 1`,
`a₁/(1−α₁) = 3/20 < a₂/(1−α₂) = 3/10`). -/
theorem exercise_20_16_5_nonlinear_hypotheses :
    AcemogluGuerrieri.Valid ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩ ∧
      equation_20_64 (1 / 2) (1 / 10) (1 / 10) (1 / 3) (2 / 3) ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 20 + 1 * (1 / 10 / (1 - 1 / 3)) ∧
      (1 - 1) * ((1 : ℝ) / 10 / (1 - 1 / 3)) < 1 / 20 - 0 :=
  ⟨acemogluGuerrieri_example_valid, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by norm_num⟩

end AcemogluGuerrieriSaddlePath

end Acemoglu.StructuralChange
