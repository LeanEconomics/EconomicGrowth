/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriCGP

/-!
# Acemoglu–Guerrieri: transitional dynamics near the CGP (Acemoglu, Exercise 20.16)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.16, MS pp. 846–847: the system
(20.80)–(20.81) in `ϕ = c/A₁^{1/(1−α₁)}`, `χ = K/(LA₁^{1/(1−α₁)})` and `κ`.

* (20.81) `AcemogluGuerrieri.eta`; the right sides of (20.80): `AcemogluGuerrieri.phiDot`,
  `AcemogluGuerrieri.chiDot` (with `χ̇/χ = AcemogluGuerrieri.chiGrowth`) and
  `AcemogluGuerrieri.kappaDot`.
* (20.80), third equation, derived from the static equilibrium (`exercise_20_16_1_kappa`): along
  any paths of `K, L, A₁, A₂` with `L̇/L = n`, `Ȧ_s/A_s = a_s`, the equilibrium share
  `κ = AcemogluGuerrieri.kappa` satisfies
  `κ̇/κ = (1−κ)[(α₂−α₁)χ̇/χ + a₂ − (1−α₂)a₁/(1−α₁)]/[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]`.
* (4) The CGP is the rest point `(ϕ*, χ*, 1)` (`exercise_20_16_4`): `ϕ̇ = χ̇ = κ̇ = 0` there, with
  `χ*^{−(1−α₁)} = (ρ + θa₁/(1−α₁))/(α₁γ^{ε/(ε−1)})` and `ϕ* > 0` when
  `(1−θ)a₁/(1−α₁) < ρ − n`.
* (5) The partial derivatives of (20.80) at the rest point (`exercise_20_16_5_partials`): the
  `κ`-row is `(0, 0, μ)` with `μ = −(1−ε)(a₂ − (1−α₂)a₁/(1−α₁)) < 0` under (20.64); the
  `(ϕ, χ)` block is `[[0, J₁₂], [−1, J₂₂]]` with `J₁₂ < 0 < J₂₂`. The Jacobian therefore has
  characteristic polynomial `(X − μ)(X − l₁)(X − l₂)` with `μ, l₁ < 0 < l₂`: two negative and one
  positive eigenvalues (`exercise_20_16_5_eigen`, `exercise_20_16_5`).
* Local stability of the nonlinear system from the eigenvalue signs needs the stable manifold
  theorem for flows (programme decision 6) and is not proved; for the linearised system every
  initial `(χ, κ)` has a `ϕ` from which the solution converges (`exercise_20_16_5_linear`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set AcemogluGuerrieri Polynomial

section AcemogluGuerrieriStability

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- (20.81): `η(κ) = γ^{ε/(ε−1)}[1 + (α₁/α₂)(1−κ)/κ]^{ε/(ε−1)}` (equal to `Y/Y₁` in the static
equilibrium). -/
noncomputable def eta (κ : ℝ) : ℝ :=
  E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * ((1 - κ) / κ)) ^ (E.ε / (E.ε - 1))

/-- (20.80), first equation:
`ϕ̇ = ϕ[(α₁γη^{1/ε}λ^{1−α₁}κ^{−(1−α₁)}χ^{−(1−α₁)} − ρ)/θ − a₁/(1−α₁)]`. -/
noncomputable def phiDot (ρ θ a₁ ϕ χ κ : ℝ) : ℝ :=
  ϕ * ((E.α₁ * E.γ * E.eta κ ^ (1 / E.ε) * E.lam κ ^ (1 - E.α₁) * κ ^ (-(1 - E.α₁)) *
    χ ^ (-(1 - E.α₁)) - ρ) / θ - a₁ / (1 - E.α₁))

/-- (20.80), second equation, growth rate:
`χ̇/χ = λ^{1−α₁}κ^{α₁}χ^{−(1−α₁)}η − ϕ/χ − n − a₁/(1−α₁)`. -/
noncomputable def chiGrowth (n a₁ ϕ χ κ : ℝ) : ℝ :=
  E.lam κ ^ (1 - E.α₁) * κ ^ E.α₁ * χ ^ (-(1 - E.α₁)) * E.eta κ - ϕ / χ - n - a₁ / (1 - E.α₁)

/-- (20.80), second equation: `χ̇ = χ · (χ̇/χ)`. -/
noncomputable def chiDot (n a₁ ϕ χ κ : ℝ) : ℝ := χ * E.chiGrowth n a₁ ϕ χ κ

/-- (20.80), third equation: `κ̇ = κ(1−κ)[(α₂−α₁)χ̇/χ + a₂ − (1−α₂)a₁/(1−α₁)]/
[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]`. -/
noncomputable def kappaDot (n a₁ a₂ ϕ χ κ : ℝ) : ℝ :=
  κ * ((1 - κ) * ((E.α₂ - E.α₁) * E.chiGrowth n a₁ ϕ χ κ + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) /
    ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ - E.lam κ))

/-- The rest-point value `χ*`: `χ*^{−(1−α₁)} = (ρ + θa₁/(1−α₁))/(α₁γ^{ε/(ε−1)})`. -/
noncomputable def chiStar (ρ θ a₁ : ℝ) : ℝ :=
  ((ρ + θ * (a₁ / (1 - E.α₁))) / (E.α₁ * E.eta 1)) ^ (-(1 / (1 - E.α₁)))

/-- The rest-point value `ϕ* = χ*((ρ + θa₁/(1−α₁))/α₁ − n − a₁/(1−α₁))`. -/
noncomputable def phiStar (n ρ θ a₁ : ℝ) : ℝ :=
  E.chiStar ρ θ a₁ * ((ρ + θ * (a₁ / (1 - E.α₁))) / E.α₁ - n - a₁ / (1 - E.α₁))

end AcemogluGuerrieri

variable {E : AcemogluGuerrieri}

theorem acemogluGuerrieri_lam_one : E.lam 1 = 1 := by simp [AcemogluGuerrieri.lam]

theorem acemogluGuerrieri_eta_one : E.eta 1 = E.γ ^ (E.ε / (E.ε - 1)) := by
  simp [AcemogluGuerrieri.eta]

theorem acemogluGuerrieri_eta_one_pos (hv : E.Valid) : 0 < E.eta 1 := by
  rw [acemogluGuerrieri_eta_one]; exact rpow_pos_of_pos hv.γ_pos _

/-- `γ η(1)^{1/ε} = η(1)`. -/
theorem acemogluGuerrieri_gamma_eta (hv : E.Valid) (hε : E.ε ≠ 1) :
    E.γ * E.eta 1 ^ (1 / E.ε) = E.eta 1 := by
  have hγ := hv.γ_pos; have he := hv.ε_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  rw [acemogluGuerrieri_eta_one, ← rpow_mul hγ.le]
  rw [show E.γ * E.γ ^ (E.ε / (E.ε - 1) * (1 / E.ε)) = E.γ ^ (1 + E.ε / (E.ε - 1) * (1 / E.ε))
    by rw [rpow_add hγ, rpow_one]]
  congr 1
  field_simp
  ring

theorem acemogluGuerrieri_chiStar_pos (hv : E.Valid) {ρ θ a₁ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) : 0 < E.chiStar ρ θ a₁ := by
  unfold chiStar
  have := acemogluGuerrieri_eta_one_pos hv
  have := hv.α₁_pos
  positivity

/-- `χ*^{−(1−α₁)} = (ρ + θa₁/(1−α₁))/(α₁η(1))`. -/
theorem acemogluGuerrieri_chiStar_rpow (hv : E.Valid) {ρ θ a₁ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.chiStar ρ θ a₁ ^ (-(1 - E.α₁)) = (ρ + θ * (a₁ / (1 - E.α₁))) / (E.α₁ * E.eta 1) := by
  have := acemogluGuerrieri_eta_one_pos hv
  have := hv.α₁_pos
  have h1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  unfold chiStar
  rw [← rpow_mul (by positivity)]
  rw [show -(1 / (1 - E.α₁)) * -(1 - E.α₁) = 1 by field_simp, rpow_one]

/-- Acemoglu, Exercise 20.16(4), MS p. 847: the CGP of Proposition 20.11 corresponds to the rest
point `(ϕ*, χ*, κ = 1)` of (20.80): there `ϕ̇ = 0`, `χ̇ = 0` and `κ̇ = 0` (`κ̇ = 0` at `κ = 1`
for every `ϕ, χ`); `χ* > 0`, and `ϕ* > 0` when `(1−θ)a₁/(1−α₁) < ρ − n`. -/
theorem exercise_20_16_4 (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ} (hθ : 0 < θ)
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 ∧
      E.chiGrowth n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 ∧
      E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 ∧
      (∀ ϕ χ, E.kappaDot n a₁ a₂ ϕ χ 1 = 0) ∧ 0 < E.chiStar ρ θ a₁ ∧
      ((1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n → 0 < E.phiStar n ρ θ a₁) := by
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hχr := acemogluGuerrieri_chiStar_rpow hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hge := acemogluGuerrieri_gamma_eta hv hε
  have ha := hv.α₁_pos
  have hg : E.chiGrowth n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 := by
    unfold AcemogluGuerrieri.chiGrowth AcemogluGuerrieri.phiStar
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow, hχr]
    field_simp
    ring
  refine ⟨?_, hg, by unfold AcemogluGuerrieri.chiDot; rw [hg, mul_zero], fun ϕ χ => ?_, hχ,
    fun h => ?_⟩
  · unfold AcemogluGuerrieri.phiDot
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow, hχr,
      show E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * 1 * 1 = E.α₁ * (E.γ * E.eta 1 ^ (1 / E.ε)) by ring,
      hge]
    field_simp
    ring
  · unfold AcemogluGuerrieri.kappaDot; simp
  · unfold AcemogluGuerrieri.phiStar
    apply mul_pos hχ
    have : ρ + θ * (a₁ / (1 - E.α₁)) < (ρ + θ * (a₁ / (1 - E.α₁))) / E.α₁ := by
      rw [lt_div_iff₀ ha]
      nlinarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
    linarith

/-- A function `κ(1−κ)φ(κ)` with `φ` continuous at `1` has derivative `−φ(1)` at `κ = 1`. -/
theorem acemogluGuerrieri_hasDerivAt_vanish {φ : ℝ → ℝ} (hφ : ContinuousAt φ 1) :
    HasDerivAt (fun κ => κ * (1 - κ) * φ κ) (-φ 1) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto (fun κ => -(κ * φ κ)) (𝓝[≠] (1 : ℝ)) (𝓝 (-(1 * φ 1))) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id.mul hφ).neg)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ1 : κ - 1 ≠ 0 := sub_ne_zero.2 hκ
  rw [slope_def_field]
  field_simp
  ring

/-- Acemoglu, Exercise 20.16(5), MS p. 847: the partial derivatives of (20.80) at the rest point
`(ϕ*, χ*, 1)`. The `ϕ̇` row is `(0, J₁₂, ·)` with `J₁₂ = −ϕ*(1−α₁)(ρ+θa₁/(1−α₁))/(θχ*)`; the `χ̇`
row is `(−1, J₂₂, ·)` with `J₂₂ = ρ + θa₁/(1−α₁) − n − a₁/(1−α₁)`; the `κ̇` row is `(0, 0, μ)` with
`μ = −(1−ε)(a₂ − (1−α₂)a₁/(1−α₁))`. -/
theorem exercise_20_16_5_partials (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ} (hθ : 0 < θ)
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    HasDerivAt (fun ϕ => E.phiDot ρ θ a₁ ϕ (E.chiStar ρ θ a₁) 1) 0 (E.phiStar n ρ θ a₁) ∧
      HasDerivAt (fun χ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) χ 1)
        (-(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
          (θ * E.chiStar ρ θ a₁))) (E.chiStar ρ θ a₁) ∧
      HasDerivAt (fun ϕ => E.chiDot n a₁ ϕ (E.chiStar ρ θ a₁) 1) (-1) (E.phiStar n ρ θ a₁) ∧
      HasDerivAt (fun χ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) χ 1)
        (ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁)) (E.chiStar ρ θ a₁) ∧
      HasDerivAt (fun ϕ => E.kappaDot n a₁ a₂ ϕ (E.chiStar ρ θ a₁) 1) 0 (E.phiStar n ρ θ a₁) ∧
      HasDerivAt (fun χ => E.kappaDot n a₁ a₂ (E.phiStar n ρ θ a₁) χ 1) 0 (E.chiStar ρ θ a₁) ∧
      HasDerivAt (fun κ => E.kappaDot n a₁ a₂ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ)
        (-((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))))) 1 := by
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hχr := acemogluGuerrieri_chiStar_rpow hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hge := acemogluGuerrieri_gamma_eta hv hε
  have ha := hv.α₁_pos
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  obtain ⟨h4φ, h4g, -, h4κ, -, -⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  set χs := E.chiStar ρ θ a₁
  set ϕs := E.phiStar n ρ θ a₁
  -- `χ^{−(1−α₁)}` near `χ*`
  have dr : HasDerivAt (fun χ : ℝ => χ ^ (-(1 - E.α₁)))
      (-(1 - E.α₁) * ((ρ + θ * (a₁ / (1 - E.α₁))) / (E.α₁ * E.eta 1)) / χs) χs := by
    have := hasDerivAt_rpow_const (p := -(1 - E.α₁)) (Or.inl hχ.ne')
    refine this.congr_deriv ?_
    rw [rpow_sub_one hχ.ne', hχr]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ϕ̇` is `ϕ` times a bracket that vanishes at the rest point
    have hb : ((E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * E.lam 1 ^ (1 - E.α₁) * 1 ^ (-(1 - E.α₁)) *
        χs ^ (-(1 - E.α₁)) - ρ) / θ - a₁ / (1 - E.α₁)) = 0 := by
      rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow, hχr,
        show E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * 1 * 1 = E.α₁ * (E.γ * E.eta 1 ^ (1 / E.ε)) by
          ring, hge]
      field_simp
      ring
    have := (hasDerivAt_id ϕs).mul_const ((E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) *
      E.lam 1 ^ (1 - E.α₁) * 1 ^ (-(1 - E.α₁)) * χs ^ (-(1 - E.α₁)) - ρ) / θ - a₁ / (1 - E.α₁))
    exact this.congr_deriv (by rw [hb]; ring)
  · have h := ((((dr.const_mul (E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * E.lam 1 ^ (1 - E.α₁) *
      1 ^ (-(1 - E.α₁)))).sub_const ρ).div_const θ).sub_const (a₁ / (1 - E.α₁))).const_mul ϕs
    refine h.congr_deriv ?_
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow,
      show E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * 1 * 1 = E.α₁ * (E.γ * E.eta 1 ^ (1 / E.ε)) by ring,
      hge]
    field_simp
  · have h := (((((hasDerivAt_id ϕs).div_const χs).const_sub (E.lam 1 ^ (1 - E.α₁) *
      (1 : ℝ) ^ E.α₁ * χs ^ (-(1 - E.α₁)) * E.eta 1)).sub_const n).sub_const
      (a₁ / (1 - E.α₁))).const_mul χs
    refine h.congr_deriv ?_
    field_simp
  · have hinv : HasDerivAt (fun χ => ϕs / χ) (-(ϕs / χs ^ 2)) χs := by
      have := (hasDerivAt_const χs ϕs).div (hasDerivAt_id χs) hχ.ne'
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    have hin := ((((dr.const_mul (E.lam 1 ^ (1 - E.α₁) * (1 : ℝ) ^ E.α₁)).mul_const
      (E.eta 1)).sub hinv).sub_const n).sub_const (a₁ / (1 - E.α₁))
    have h := (hasDerivAt_id χs).mul hin
    refine h.congr_deriv ?_
    have hg := h4g
    unfold AcemogluGuerrieri.chiGrowth at hg
    simp only [id, Pi.sub_apply]
    rw [hg]
    simp only [ϕs, AcemogluGuerrieri.phiStar]
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow]
    field_simp
    ring
  · exact (hasDerivAt_const ϕs (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun ϕ => h4κ ϕ χs)
  · exact (hasDerivAt_const χs (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun χ => h4κ ϕs χ)
  · have he1 : (1 - E.ε)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (Ne.symm hε))
    set φ : ℝ → ℝ := fun κ => ((E.α₂ - E.α₁) * E.chiGrowth n a₁ ϕs χs κ + a₂ -
      (1 - E.α₂) / (1 - E.α₁) * a₁) / ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ - E.lam κ)) with hφ
    have hc : ContinuousAt φ 1 := by
      have hc0 := acemogluGuerrieri_c_pos hv
      have hα2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
      simp only [hφ, AcemogluGuerrieri.chiGrowth, AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
      apply ContinuousAt.div
      · fun_prop (disch := first | norm_num | positivity | exact hχ.ne')
      · fun_prop (disch := norm_num)
      · norm_num; exact sub_ne_zero.2 (Ne.symm hε)
    have h := acemogluGuerrieri_hasDerivAt_vanish hc
    have e : (fun κ => E.kappaDot n a₁ a₂ ϕs χs κ) = fun κ => κ * (1 - κ) * φ κ := by
      funext κ; simp only [hφ, AcemogluGuerrieri.kappaDot]; ring
    rw [e]
    refine h.congr_deriv ?_
    simp only [hφ]
    simp only [h4g, acemogluGuerrieri_lam_one, sub_self, mul_zero, add_zero, zero_add]
    have : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
    field_simp

/-- Acemoglu, Exercise 20.16(5), MS p. 847, the linear algebra: a Jacobian of the form
`[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0` and `μ < 0` has characteristic
polynomial `(X − μ)(X − l₁)(X − l₂)` with `l₁ < 0 < l₂`: two negative eigenvalues and one positive
eigenvalue, whatever `J₁₃, J₂₃`. -/
theorem exercise_20_16_5_eigen {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0) (hμ : μ < 0) :
    ∃ l₁ l₂ : ℝ, l₁ < 0 ∧ 0 < l₂ ∧ l₁ + l₂ = J₂₂ ∧ l₁ * l₂ = J₁₂ ∧ μ < 0 ∧
      (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        (X - C μ) * (X - C l₁) * (X - C l₂) := by
  have hdisc : 0 ≤ J₂₂ ^ 2 - 4 * J₁₂ := by nlinarith [sq_nonneg J₂₂]
  set sq := Real.sqrt (J₂₂ ^ 2 - 4 * J₁₂)
  have hs : sq ^ 2 = J₂₂ ^ 2 - 4 * J₁₂ := Real.sq_sqrt hdisc
  have hsτ : |J₂₂| < sq := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(J₂₂ - sq) / 2, (J₂₂ + sq) / 2, by linarith [le_abs_self J₂₂],
    by linarith [neg_abs_le J₂₂], by ring, by nlinarith, hμ, ?_⟩
  have hcp : (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (X - C μ) * (X ^ 2 - C J₂₂ * X + C J₁₂) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp
    ring
  rw [hcp]
  have ht : C J₂₂ = C ((J₂₂ - sq) / 2) + C ((J₂₂ + sq) / 2) := by
    rw [← map_add]; congr 1; ring
  have hd : C J₁₂ = C ((J₂₂ - sq) / 2) * C ((J₂₂ + sq) / 2) := by
    rw [← map_mul]; congr 1; nlinarith
  rw [ht, hd]
  ring

/-- Acemoglu, Exercise 20.16(5), MS p. 847: under (20.37), (20.64) and the transversality
condition `(1−θ)a₁/(1−α₁) < ρ − n`, the linearisation of (20.80) at the CGP rest point has
Jacobian `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` (the partial derivatives of
`exercise_20_16_5_partials`, and `J₁₃`, `J₂₃` the `κ`-derivatives of `ϕ̇`, `χ̇`, which exist), with
`J₁₂ < 0`, `μ < 0`; hence two negative and one positive eigenvalues. -/
theorem exercise_20_16_5 (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ J₁₃ J₂₃ l₁ l₂ : ℝ,
      HasDerivAt (fun κ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) J₁₃ 1 ∧
      HasDerivAt (fun κ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) J₂₃ 1 ∧
      l₁ < 0 ∧ 0 < l₂ ∧ -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))) < 0 ∧
      (!![0, -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
            (θ * E.chiStar ρ θ a₁)), J₁₃;
          -1, ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁), J₂₃;
          0, 0, -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))))] :
          Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        (X - C (-((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))))) * (X - C l₁) *
          (X - C l₂) := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hc0 := acemogluGuerrieri_c_pos hv
  have hγ := hv.γ_pos
  have hα2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have hα21 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  obtain ⟨-, -, -, -, -, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  have hϕs := hϕ htvc
  have dη : DifferentiableAt ℝ (fun κ => E.eta κ) 1 := by
    unfold AcemogluGuerrieri.eta; fun_prop (disch := norm_num)
  have dη' : DifferentiableAt ℝ (fun κ => E.eta κ ^ (1 / E.ε)) 1 :=
    dη.rpow_const (Or.inl hη.ne')
  have dl : DifferentiableAt ℝ (fun κ => E.lam κ) 1 := by
    unfold AcemogluGuerrieri.lam; fun_prop (disch := norm_num)
  have dl' : DifferentiableAt ℝ (fun κ => E.lam κ ^ (1 - E.α₁)) 1 :=
    dl.rpow_const (Or.inl (by rw [acemogluGuerrieri_lam_one]; norm_num))
  have d1 : DifferentiableAt ℝ
      (fun κ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1 := by
    simp only [AcemogluGuerrieri.phiDot]
    fun_prop (disch := norm_num)
  have d2 : DifferentiableAt ℝ
      (fun κ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1 := by
    simp only [AcemogluGuerrieri.chiDot, AcemogluGuerrieri.chiGrowth]
    fun_prop (disch := first | norm_num | exact hχ.ne')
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
  obtain ⟨l₁, l₂, hl₁, hl₂, -, -, -, hcp⟩ := exercise_20_16_5_eigen (J₁₃ := deriv
    (fun κ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1)
    (J₂₃ := deriv (fun κ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1)
    (J₂₂ := ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁)) h12 hμ
  exact ⟨_, _, l₁, l₂, d1.hasDerivAt, d2.hasDerivAt, hl₁, hl₂, hμ, hcp⟩

/-- Acemoglu, Exercise 20.16(1), MS p. 846, the third equation of (20.80), derived from the static
equilibrium (via `acemogluGuerrieri_log_kappa_deriv`): along paths with `K̇ = zK`, `L̇ = nL`,
`Ȧ_s = a_sA_s`, the equilibrium share `κ(t) = AcemogluGuerrieri.kappa` satisfies
`κ̇/κ = (1−κ)[(α₂−α₁)χ̇/χ + a₂ − (1−α₂)a₁/(1−α₁)]/[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]` with
`χ̇/χ = z − n − a₁/(1−α₁)`. -/
theorem exercise_20_16_1_kappa (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ z : ℝ → ℝ}
    {n a₁ a₂ : ℝ} (pK : ∀ t, 0 < K t) (pL : ∀ t, 0 < L t) (pA₁ : ∀ t, 0 < A₁ t)
    (pA₂ : ∀ t, 0 < A₂ t) (dK : ∀ t, HasDerivAt K (z t * K t) t)
    (dL : ∀ t, HasDerivAt L (n * L t) t) (dA₁ : ∀ t, HasDerivAt A₁ (a₁ * A₁ t) t)
    (dA₂ : ∀ t, HasDerivAt A₂ (a₂ * A₂ t) t) (t : ℝ) :
    HasDerivAt (fun τ => log (E.kappa hv (K τ) (L τ) (A₁ τ) (A₂ τ)))
      ((1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
          ((E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) /
        ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (E.kappa hv (K t) (L t) (A₁ t) (A₂ t) -
          E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))))) t := by
  have hT : HasDerivAt (fun τ => E.target (K τ) (L τ) (A₁ τ) (A₂ τ))
      (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) t := by
    have h := (((((acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => a₁) pA₁ dA₁ t).sub
      (acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => a₂) pA₂ dA₂ t)).add
      (((acemogluGuerrieri_hasDerivAt_log_path pK dK t).sub
      (acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => n) pL dL t)).const_mul
        (E.α₁ - E.α₂))).const_mul E.β).const_sub (-log E.B))
    exact h.congr_deriv (by ring)
  have h := (acemogluGuerrieri_log_kappa_deriv hv hT rfl).1
  refine h.congr_deriv ?_
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv (K t) (L t) (A₁ t) (A₂ t)
  have k1 := acemogluGuerrieri_kappa_lt_one hv (K t) (L t) (A₁ t) (A₂ t)
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have h1e : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have hDe : E.D (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))
      (E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))) = (1 - E.ε) * ((1 - E.ε)⁻¹ +
        (E.α₂ - E.α₁) * (E.kappa hv (K t) (L t) (A₁ t) (A₂ t) -
          E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)))) := by
    unfold AcemogluGuerrieri.D; field_simp
  have hin : (E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁ =
      (E.α₂ - E.α₁) * (z t - n) + a₂ - a₁ := by
    field_simp; ring
  have key : (1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
      (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) * E.ε =
      (1 - E.ε) * ((1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
        ((E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) := by
    rw [hin]
    linear_combination (-(1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
      (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) * hb
  rw [hDe, key, mul_div_mul_left _ _ h1e]

theorem acemogluGuerrieri_exp_tendsto_zero {l : ℝ} (hl : l < 0) :
    Tendsto (fun t => exp (l * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hl)

/-- Exercise 20.16(5), the saddle-path property for the linearised system (the proved instance of
the deferred local-stability claim, programme decision 6): for the linear system
`ϕ̇ = J₁₂χ + J₁₃κ`, `χ̇ = −ϕ + J₂₂χ + J₂₃κ`, `κ̇ = μκ` (deviations from the rest point) with the
stable root `l₁ < 0` of `X² − J₂₂X + J₁₂`, `μ < 0` and `μ ≠ l₁, l₂`, every pair of initial
values `(χ₀, κ₀)` of the state variables has an initial `ϕ₀` from which the solution converges to
the rest point. -/
theorem exercise_20_16_5_linear {J₁₂ J₂₂ J₁₃ J₂₃ μ l₁ : ℝ} (hl : l₁ ^ 2 - J₂₂ * l₁ + J₁₂ = 0)
    (hl₁ : l₁ < 0) (hμ : μ < 0) (hne : μ ^ 2 - J₂₂ * μ + J₁₂ ≠ 0) (χ₀ κ₀ : ℝ) :
    ∃ u v w : ℝ → ℝ, v 0 = χ₀ ∧ w 0 = κ₀ ∧
      (∀ t, HasDerivAt u (J₁₂ * v t + J₁₃ * w t) t) ∧
      (∀ t, HasDerivAt v (-u t + J₂₂ * v t + J₂₃ * w t) t) ∧
      (∀ t, HasDerivAt w (μ * w t) t) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) := by
  set w₂ := (μ * J₂₃ - J₁₃) / (μ ^ 2 - J₂₂ * μ + J₁₂) with hw₂
  set w₁ := (J₂₂ - μ) * w₂ + J₂₃ with hw₁
  set c₂ := κ₀
  set c₁ := χ₀ - κ₀ * w₂
  have hw : w₂ * (μ ^ 2 - J₂₂ * μ + J₁₂) = μ * J₂₃ - J₁₃ := div_mul_cancel₀ _ hne
  have hrow : μ * w₁ = J₁₂ * w₂ + J₁₃ := by
    rw [hw₁]; linear_combination -hw
  have el : ∀ (l : ℝ) (t : ℝ), HasDerivAt (fun s => exp (l * s)) (l * exp (l * t)) t := by
    intro l t
    have := ((hasDerivAt_id t).const_mul l).exp
    exact this.congr_deriv (by simp only [id, mul_one]; ring)
  refine ⟨fun t => c₁ * (J₂₂ - l₁) * exp (l₁ * t) + c₂ * w₁ * exp (μ * t),
    fun t => c₁ * exp (l₁ * t) + c₂ * w₂ * exp (μ * t), fun t => c₂ * exp (μ * t),
    by simp [c₁, c₂], by simp [c₂], fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · have := ((el l₁ t).const_mul (c₁ * (J₂₂ - l₁))).add ((el μ t).const_mul (c₂ * w₁))
    refine this.congr_deriv ?_
    have h1 : l₁ * (J₂₂ - l₁) = J₁₂ := by linarith [hl]
    linear_combination c₁ * exp (l₁ * t) * h1 + c₂ * exp (μ * t) * hrow
  · have := ((el l₁ t).const_mul c₁).add ((el μ t).const_mul (c₂ * w₂))
    refine this.congr_deriv ?_
    rw [hw₁]; ring
  · have := (el μ t).const_mul c₂
    exact this.congr_deriv (by ring)
  · have := ((acemogluGuerrieri_exp_tendsto_zero hl₁).const_mul (c₁ * (J₂₂ - l₁))).add
      ((acemogluGuerrieri_exp_tendsto_zero hμ).const_mul (c₂ * w₁))
    simpa using this
  · have := ((acemogluGuerrieri_exp_tendsto_zero hl₁).const_mul c₁).add
      ((acemogluGuerrieri_exp_tendsto_zero hμ).const_mul (c₂ * w₂))
    simpa using this
  · simpa using (acemogluGuerrieri_exp_tendsto_zero hμ).const_mul c₂

end AcemogluGuerrieriStability

end Acemoglu.StructuralChange
