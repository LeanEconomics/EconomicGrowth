/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriSaddlePath
import AcemogluOptimalControl.StableManifoldJump

/-! # Acemoglu–Guerrieri: uniqueness of the jump variable near the CGP (Exercise 20.16(5))

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.16(5), MS p. 847. For every
predetermined `(χ₀, κ₀)` near `(χ*, 1)` there is exactly one solution of (20.80) that stays near
the rest point, among **all** initial values `ϕ₀` (`exercise_20_16_5_jump_unique`); it converges.
From the converse of the stable manifold theorem (`stableManifold_jump_coord`, Ch 7).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set Module
open AcemogluGuerrieri Acemoglu.OptimalControl Acemoglu.DifferentialEquations

section AcemogluGuerrieriJumpUnique

variable {E : AcemogluGuerrieri}

/-- Acemoglu, Exercise 20.16(5), MS p. 847, with uniqueness among all nearby paths. Under the
hypotheses of `exercise_20_16_5_nonlinear` there are `r, δ > 0` such that for `|χ₀ - χ*| < δ`,
`|κ₀ - 1| < δ` there are `ϕ₀` and a solution of (20.80) on `[0, ∞)` from `(ϕ₀, χ₀, κ₀)`, converging
to the rest point, staying within `r` of it and positive, and every solution of (20.80) on `[0, ∞)`
with `χ(0) = χ₀`, `κ(0) = κ₀` that stays within `r` of the rest point has `ϕ(0) = ϕ₀` and equals
it. -/
theorem exercise_20_16_5_jump_unique (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ χ₀ κ₀ : ℝ, |χ₀ - E.chiStar ρ θ a₁| < δ → |κ₀ - 1| < δ →
      ∃ (ϕ₀ : ℝ) (x : ℝ → Fin 3 → ℝ), x 0 = ![ϕ₀, χ₀, κ₀] ∧
        (∀ t, 0 ≤ t → HasDerivAt x (E.field n ρ θ a₁ a₂ (x t)) t) ∧
        Tendsto x atTop (𝓝 (E.restPoint n ρ θ a₁)) ∧
        (∀ t, 0 ≤ t → ‖x t - E.restPoint n ρ θ a₁‖ < r) ∧ (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → Fin 3 → ℝ, y 0 1 = χ₀ → y 0 2 = κ₀ →
          (∀ t, 0 ≤ t → HasDerivAt y (E.field n ρ θ a₁ a₂ (y t)) t) →
          (∀ t, 0 ≤ t → ‖y t - E.restPoint n ρ θ a₁‖ ≤ r) →
          y 0 0 = ϕ₀ ∧ ∀ t, 0 ≤ t → y t = x t := by
  have hε := acemogluGuerrieri_64_ne_one h64
  obtain ⟨-, -, -, -, hχ, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  have hϕs := hϕ htvc
  have hα21 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  set xs := E.restPoint n ρ θ a₁ with hxsdef
  set m := min (E.phiStar n ρ θ a₁) (min (E.chiStar ρ θ a₁) 1)
  have hm : 0 < m := lt_min hϕs (lt_min hχ one_pos)
  have hxm : ∀ i, m ≤ xs i := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hF : HasStrictFDerivAt (E.field n ρ θ a₁ a₂) (fderiv ℝ (E.field n ρ θ a₁ a₂) xs) xs :=
    (acemogluGuerrieri_field_contDiffAt (n := n) (a₂ := a₂) hv hε hP).hasStrictFDerivAt
      one_ne_zero
  have hM := acemogluGuerrieri_jacobian hv hε hθ hP hF.hasFDerivAt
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
  obtain ⟨r, δ, hr, hrm, hδ, H⟩ := stableManifold_jump_coord (E.field n ρ θ a₁ a₂) _ xs hF
    (acemogluGuerrieri_field_restPoint hv hε hθ hP)
    (by rw [hM]; exact acemogluGuerrieri_saddle3_hyperbolic h12 hμ) 0
    (by rw [hM, acemogluGuerrieri_saddle3_stableEigenCount h12 hμ])
    (by rw [hM]; exact acemogluGuerrieri_saddle3_jump_not_mem h12 hμ) hm
  refine ⟨r, δ, hr, hδ, fun χ₀ κ₀ h1 h2 => ?_⟩
  have hj : ∀ w : Fin 3 → ℝ, (∀ j, j ≠ 0 → w j = ![0, χ₀, κ₀] j) ↔ w 1 = χ₀ ∧ w 2 = κ₀ := by
    intro w
    simp [Fin.forall_fin_succ]
  obtain ⟨x, hx0, hx, hxl, hxb, hxu⟩ := H ![0, χ₀, κ₀] (by
    intro j hj0
    fin_cases j
    · exact absurd rfl hj0
    · exact h1
    · exact h2)
  refine ⟨x 0 0, x, ?_, hx, hxl, hxb, fun t ht i => ?_, fun y hy1 hy2 hy hyb => ?_⟩
  · funext j
    fin_cases j
    · simp
    · exact ((hj _).1 hx0).1
    · exact ((hj _).1 hx0).2
  · have h3 := norm_le_pi_norm (x t - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h3
    linarith [hxm i, hxb t ht, neg_abs_le (x t i - xs i)]
  · have h3 := hxu y ((hj _).2 ⟨hy1, hy2⟩) hy hyb
    exact ⟨by rw [h3 0 le_rfl], h3⟩

end AcemogluGuerrieriJumpUnique

end Acemoglu.StructuralChange
