/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriCGPExistence

/-!
# Acemoglu–Guerrieri: the dynamic equilibrium and the system (20.80) (Exercise 20.16(1)–(3))

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 826–831, and Exercise
20.16(1)–(3), MS pp. 846–847.

* `AcemogluGuerrieriStaticAllocation`: the static equilibrium at one date ((20.39)–(20.45)).
  It exists and is unique: `K₁ = κK`, `L₁ = λL` with `κ = AcemogluGuerrieri.kappa`, and its
  interest rate and output are those of (20.80) (`acemogluGuerrieri_static_allocation`,
  `acemogluGuerrieri_static_allocation_unique`), using `Y = η(κ)Y₁` (`equation_20_81`).
* `AcemogluGuerrieriEquilibrium`: the dynamic equilibrium of MS p. 831 on `[0, ∞)`.
* `exercise_20_16_1`: along every dynamic equilibrium the detrended variables
  `(ϕ, χ, κ)` (`AcemogluGuerrieri.detrended`) solve all three equations of (20.80).
* `acemogluGuerrieri_kappa_of_ode`: conversely a solution `κ` of the third equation of (20.80)
  that starts at the static share stays equal to it.
* `exercise_20_16_3`: a positive solution of (20.80) satisfying the transversality condition, with
  `κ(0)` the static share, is a dynamic equilibrium.
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set
open AcemogluGuerrieri

section AcemogluGuerrieriEquilibrium

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- (20.36): sectoral output `A K^α L^{1−α}`. -/
noncomputable def sectorOutput (α A K L : ℝ) : ℝ := A * K ^ α * L ^ (1 - α)

/-- (20.34) with (20.36): final output at the allocation `(K₁, K₂, L₁, L₂)`. -/
noncomputable def finalOutput (A₁ A₂ K₁ K₂ L₁ L₂ : ℝ) : ℝ :=
  E.cesOutput (sectorOutput E.α₁ A₁ K₁ L₁) (sectorOutput E.α₂ A₂ K₂ L₂)

/-- The detrended capital stock `χ = K/(L A₁^{1/(1−α₁)})` of Exercise 20.16(1). -/
noncomputable def chiOf (K L A₁ : ℝ) : ℝ := K / (L * A₁ ^ (1 / (1 - E.α₁)))

end AcemogluGuerrieri

/-- The static equilibrium at one date, MS pp. 827–828: positive allocations that clear the labour
and capital markets ((20.39)–(20.40)), with the wage and the interest rate equal to the value of
the marginal products in both sectors ((20.42)–(20.45)). -/
structure AcemogluGuerrieriStaticAllocation (E : AcemogluGuerrieri)
    (K L A₁ A₂ K₁ K₂ L₁ L₂ w r : ℝ) : Prop where
  K₁_pos : 0 < K₁
  K₂_pos : 0 < K₂
  L₁_pos : 0 < L₁
  L₂_pos : 0 < L₂
  clearL : L₁ + L₂ = L
  clearK : K₁ + K₂ = K
  wage₁ : w = E.γ * (1 - E.α₁) * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ /
    sectorOutput E.α₁ A₁ K₁ L₁) ^ (1 / E.ε) * (sectorOutput E.α₁ A₁ K₁ L₁ / L₁)
  wage₂ : w = (1 - E.γ) * (1 - E.α₂) * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ /
    sectorOutput E.α₂ A₂ K₂ L₂) ^ (1 / E.ε) * (sectorOutput E.α₂ A₂ K₂ L₂ / L₂)
  rent₁ : r = E.γ * E.α₁ * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ /
    sectorOutput E.α₁ A₁ K₁ L₁) ^ (1 / E.ε) * (sectorOutput E.α₁ A₁ K₁ L₁ / K₁)
  rent₂ : r = (1 - E.γ) * E.α₂ * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ /
    sectorOutput E.α₂ A₂ K₂ L₂) ^ (1 / E.ε) * (sectorOutput E.α₂ A₂ K₂ L₂ / K₂)

/-- Acemoglu, MS p. 831, the dynamic equilibrium on `[0, ∞)`: labour and technology follow (20.1)
and (20.38); at each date the allocation and the factor prices are a static equilibrium
((20.39)–(20.45)); capital obeys the resource constraint (20.35) with equality; per-capita
consumption obeys the Euler equation (20.58); and the transversality condition (20.59) holds. -/
structure AcemogluGuerrieriEquilibrium (E : AcemogluGuerrieri) (n a₁ a₂ ρ θ : ℝ)
    (L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ) : Prop where
  L_pos : ∀ t, 0 ≤ t → 0 < L t
  A₁_pos : ∀ t, 0 ≤ t → 0 < A₁ t
  A₂_pos : ∀ t, 0 ≤ t → 0 < A₂ t
  K_pos : ∀ t, 0 ≤ t → 0 < K t
  c_pos : ∀ t, 0 ≤ t → 0 < c t
  labour : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t
  tech₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (a₁ * A₁ t) t
  tech₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (a₂ * A₂ t) t
  static : ∀ t, 0 ≤ t → AcemogluGuerrieriStaticAllocation E (K t) (L t) (A₁ t) (A₂ t)
    (K₁ t) (K₂ t) (L₁ t) (L₂ t) (w t) (r t)
  resource : ∀ t, 0 ≤ t → HasDerivAt K
    (E.finalOutput (A₁ t) (A₂ t) (K₁ t) (K₂ t) (L₁ t) (L₂ t) - L t * c t) t
  euler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) / θ * c t) t
  tvc : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0)

variable {E : AcemogluGuerrieri}

theorem acemogluGuerrieri_sectorOutput_pos {α A K L : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    0 < sectorOutput α A K L := by
  unfold sectorOutput; positivity

/-- (20.46) solved for the odds of `κ`: `(1−κ)/κ = B (Y₁/Y₂)^{(1−ε)/ε}`. -/
theorem acemogluGuerrieri_staticEqm_odds (hv : E.Valid) {K L A₁ A₂ κ : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (h : E.StaticEqm K L A₁ A₂ κ) :
    (sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) /
      sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L)) ^ E.β =
        (1 - κ) / κ / E.B := by
  obtain ⟨k0, k1, hk⟩ := h
  have l0 := acemogluGuerrieri_lam_pos hv k0 k1
  have l1 := acemogluGuerrieri_lam_lt_one hv k0 k1
  have hB := acemogluGuerrieri_B_pos hv
  have p1 : 0 < sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) :=
    acemogluGuerrieri_sectorOutput_pos hA₁ (by positivity) (by positivity)
  have p2 : 0 < sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L) :=
    acemogluGuerrieri_sectorOutput_pos hA₂ (mul_pos (by linarith) hK) (mul_pos (by linarith) hL)
  change κ = (1 + E.B * (sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) /
      sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L)) ^ E.β)⁻¹ at hk
  set X := (sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) /
      sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L)) ^ E.β
  have hX : 0 < X := rpow_pos_of_pos (div_pos p1 p2) _
  have : κ * (1 + E.B * X) = 1 := by
    rw [hk]; exact inv_mul_cancel₀ (by positivity)
  field_simp
  linarith

/-- (20.47) solved for the odds of `λ`: `(1−λ)/λ = c(1−κ)/κ`. -/
theorem acemogluGuerrieri_lam_odds (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    (1 - E.lam κ) / E.lam κ = E.c * ((1 - κ) / κ) := by
  have hc := acemogluGuerrieri_c_pos hv
  have h1' : 0 < 1 - κ := by linarith
  have : 0 < 1 + E.c * ((1 - κ) / κ) := by positivity
  unfold lam
  field_simp
  ring

/-- (20.81): in the static equilibrium `Y = η(κ) Y₁` (`ε ≠ 1`). -/
theorem equation_20_81 (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ κ : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (h : E.StaticEqm K L A₁ A₂ κ) :
    E.finalOutput A₁ A₂ (κ * K) ((1 - κ) * K) (E.lam κ * L) ((1 - E.lam κ) * L) =
      E.eta κ * sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) := by
  have hodds := acemogluGuerrieri_staticEqm_odds hv hK hL hA₁ hA₂ h
  obtain ⟨k0, k1, -⟩ := h
  have l0 := acemogluGuerrieri_lam_pos hv k0 k1
  have l1 := acemogluGuerrieri_lam_lt_one hv k0 k1
  have hB := acemogluGuerrieri_B_pos hv
  have he := hv.ε_pos
  have hγ := hv.γ_pos
  have ha := hv.α₁_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have k1' : 0 < 1 - κ := by linarith
  have p1 : 0 < sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) :=
    acemogluGuerrieri_sectorOutput_pos hA₁ (by positivity) (by positivity)
  have p2 : 0 < sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L) :=
    acemogluGuerrieri_sectorOutput_pos hA₂ (mul_pos (by linarith) hK) (mul_pos (by linarith) hL)
  unfold finalOutput cesOutput
  set y₁ := sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L)
  set y₂ := sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L)
  have hq : (E.ε - 1) / E.ε = -E.β := by unfold AcemogluGuerrieri.β; ring
  have e2 : y₂ ^ ((E.ε - 1) / E.ε) = y₁ ^ ((E.ε - 1) / E.ε) * ((1 - κ) / κ / E.B) := by
    rw [← hodds, hq, div_rpow p1.le p2.le, rpow_neg p1.le, rpow_neg p2.le]
    have := (rpow_pos_of_pos p1 E.β).ne'
    field_simp
  have e3 : E.γ * y₁ ^ ((E.ε - 1) / E.ε) + (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε) =
      y₁ ^ ((E.ε - 1) / E.ε) * (E.γ * (1 + E.α₁ / E.α₂ * ((1 - κ) / κ))) := by
    rw [e2]; unfold AcemogluGuerrieri.B; field_simp
  have hpos : 0 < 1 + E.α₁ / E.α₂ * ((1 - κ) / κ) := by positivity
  rw [e3, mul_rpow (by positivity) (by positivity), ← rpow_mul p1.le,
    show (E.ε - 1) / E.ε * (E.ε / (E.ε - 1)) = 1 by field_simp, rpow_one,
    mul_rpow hγ.le hpos.le]
  unfold eta
  ring

/-- Sector 1's average product of capital in detrended form:
`Y₁/K₁ = λ^{1−α₁}κ^{−(1−α₁)}χ^{−(1−α₁)}`. -/
theorem acemogluGuerrieri_averageProduct (hv : E.Valid) {K L A₁ κ l : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hA₁ : 0 < A₁) (k0 : 0 < κ) (l0 : 0 < l) :
    sectorOutput E.α₁ A₁ (κ * K) (l * L) / (κ * K) =
      l ^ (1 - E.α₁) * κ ^ (-(1 - E.α₁)) * E.chiOf K L A₁ ^ (-(1 - E.α₁)) := by
  have h1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  unfold sectorOutput chiOf
  apply acemogluGuerrieri_eq_of_log_eq (by positivity) (by positivity)
  have e1 : log (A₁ * (κ * K) ^ E.α₁ * (l * L) ^ (1 - E.α₁) / (κ * K)) =
      log A₁ + E.α₁ * (log κ + log K) + (1 - E.α₁) * (log l + log L) - (log κ + log K) := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_rpow (by positivity),
      log_rpow (by positivity), log_mul k0.ne' hK.ne', log_mul l0.ne' hL.ne']
  have e2 : log (l ^ (1 - E.α₁) * κ ^ (-(1 - E.α₁)) *
      (K / (L * A₁ ^ (1 / (1 - E.α₁)))) ^ (-(1 - E.α₁))) =
      (1 - E.α₁) * log l + -(1 - E.α₁) * log κ +
        -(1 - E.α₁) * (log K - (log L + 1 / (1 - E.α₁) * log A₁)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow l0, log_rpow k0, log_rpow (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_rpow hA₁]
  rw [e1, e2]
  field_simp
  ring

/-- Acemoglu, MS pp. 827–828, existence of the static allocation: at the equilibrium share
`κ = AcemogluGuerrieri.kappa` and `λ = λ(κ)`, the allocation `K₁ = κK`, `K₂ = (1−κ)K`, `L₁ = λL`,
`L₂ = (1−λ)L` solves (20.39)–(20.45), with the interest rate `r` of (20.80),
`AcemogluGuerrieri.interestRate`, and output `Y = K · AcemogluGuerrieri.outputCapital`, both at
`χ = K/(LA₁^{1/(1−α₁)})`. -/
theorem acemogluGuerrieri_static_allocation (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    let κ := E.kappa hv K L A₁ A₂
    AcemogluGuerrieriStaticAllocation E K L A₁ A₂ (κ * K) ((1 - κ) * K) (E.lam κ * L)
        ((1 - E.lam κ) * L)
        (E.γ * (1 - E.α₁) * E.eta κ ^ (1 / E.ε) *
          (sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) / (E.lam κ * L)))
        (E.interestRate (E.chiOf K L A₁) κ) ∧
      E.finalOutput A₁ A₂ (κ * K) ((1 - κ) * K) (E.lam κ * L) ((1 - E.lam κ) * L) =
        E.outputCapital (E.chiOf K L A₁) κ * K := by
  intro κ
  have h := (acemogluGuerrieri_static_exists_unique hv hK hL hA₁ hA₂).1
  change E.StaticEqm K L A₁ A₂ κ at h
  have hodds := acemogluGuerrieri_staticEqm_odds hv hK hL hA₁ hA₂ h
  have hY := equation_20_81 hv hε hK hL hA₁ hA₂ h
  obtain ⟨k0, k1, -⟩ := h
  have l0 := acemogluGuerrieri_lam_pos hv k0 k1
  have l1 := acemogluGuerrieri_lam_lt_one hv k0 k1
  have hlo := acemogluGuerrieri_lam_odds hv k0 k1
  have hap := acemogluGuerrieri_averageProduct hv hK hL hA₁ k0 l0
  have hB := acemogluGuerrieri_B_pos hv
  have he := hv.ε_pos
  have hγ := hv.γ_pos
  have ha := hv.α₁_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have ha1' : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have ha2' : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have k1' : 0 < 1 - κ := by linarith
  have l1' : 0 < 1 - E.lam κ := by linarith
  have p1 : 0 < sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) :=
    acemogluGuerrieri_sectorOutput_pos hA₁ (by positivity) (by positivity)
  have p2 : 0 < sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L) :=
    acemogluGuerrieri_sectorOutput_pos hA₂ (mul_pos (by linarith) hK) (mul_pos (by linarith) hL)
  have hηp : 0 < E.eta κ := by unfold AcemogluGuerrieri.eta; positivity
  set y₁ := sectorOutput E.α₁ A₁ (κ * K) (E.lam κ * L) with hy₁
  set y₂ := sectorOutput E.α₂ A₂ ((1 - κ) * K) ((1 - E.lam κ) * L) with hy₂
  set Y := E.finalOutput A₁ A₂ (κ * K) ((1 - κ) * K) (E.lam κ * L) ((1 - E.lam κ) * L)
  have hY1 : Y / y₁ = E.eta κ := by rw [hY]; field_simp
  -- the relative price: `(Y/Y₂)^{1/ε} Y₂ = (Y/Y₁)^{1/ε} Y₁ (1−κ)/(κB)`
  have hrel : (Y / y₂) ^ (1 / E.ε) * y₂ = E.eta κ ^ (1 / E.ε) * y₁ * ((1 - κ) / κ / E.B) := by
    have e1 : Y / y₂ = E.eta κ * (y₁ / y₂) := by rw [← hY1]; field_simp
    have e2 : (y₁ / y₂) ^ (1 / E.ε) = (y₁ / y₂) ^ E.β * (y₁ / y₂) := by
      rw [show 1 / E.ε = E.β + 1 by unfold AcemogluGuerrieri.β; field_simp; ring,
        rpow_add (by positivity), rpow_one]
    rw [e1, mul_rpow hηp.le (by positivity), e2, hodds]
    field_simp
  have hr1 : E.interestRate (E.chiOf K L A₁) κ =
      E.γ * E.α₁ * E.eta κ ^ (1 / E.ε) * (y₁ / (κ * K)) := by
    rw [hap]; unfold AcemogluGuerrieri.interestRate; ring
  refine ⟨⟨by positivity, by positivity, by positivity, by positivity, by ring, by ring, ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · change _ = E.γ * (1 - E.α₁) * (Y / y₁) ^ (1 / E.ε) * (y₁ / (E.lam κ * L))
    rw [hY1]
  · change _ = (1 - E.γ) * (1 - E.α₂) * (Y / y₂) ^ (1 / E.ε) * (y₂ / ((1 - E.lam κ) * L))
    rw [show (1 - E.γ) * (1 - E.α₂) * (Y / y₂) ^ (1 / E.ε) * (y₂ / ((1 - E.lam κ) * L)) =
      (1 - E.γ) * (1 - E.α₂) * ((Y / y₂) ^ (1 / E.ε) * y₂) / ((1 - E.lam κ) * L) by ring, hrel]
    have h2 : 1 - E.lam κ = E.lam κ * (E.c * ((1 - κ) / κ)) := by
      rw [← hlo]; field_simp
    rw [h2]
    unfold AcemogluGuerrieri.B AcemogluGuerrieri.c
    field_simp
  · change _ = E.γ * E.α₁ * (Y / y₁) ^ (1 / E.ε) * (y₁ / (κ * K))
    rw [hY1, hr1]
  · change _ = (1 - E.γ) * E.α₂ * (Y / y₂) ^ (1 / E.ε) * (y₂ / ((1 - κ) * K))
    rw [show (1 - E.γ) * E.α₂ * (Y / y₂) ^ (1 / E.ε) * (y₂ / ((1 - κ) * K)) =
      (1 - E.γ) * E.α₂ * ((Y / y₂) ^ (1 / E.ε) * y₂) / ((1 - κ) * K) by ring, hrel, hr1]
    unfold AcemogluGuerrieri.B
    field_simp
  · have : y₁ = E.lam κ ^ (1 - E.α₁) * κ ^ (-(1 - E.α₁)) * E.chiOf K L A₁ ^ (-(1 - E.α₁)) *
        (κ * K) := by rw [← hap]; field_simp
    have hk : κ ^ E.α₁ = κ ^ (-(1 - E.α₁)) * κ := by
      rw [← rpow_add_one k0.ne']; ring_nf
    rw [hY, this]
    unfold AcemogluGuerrieri.outputCapital
    rw [hk]
    ring

/-- Acemoglu, MS pp. 827–828, uniqueness of the static allocation: every solution of
(20.39)–(20.45) has `K₁ = κK`, `K₂ = (1−κ)K`, `L₁ = λL`, `L₂ = (1−λ)L` with
`κ = AcemogluGuerrieri.kappa`, `λ = λ(κ)`, the interest rate of (20.80) and
`Y = K · AcemogluGuerrieri.outputCapital`. -/
theorem acemogluGuerrieri_static_allocation_unique (hv : E.Valid) (hε : E.ε ≠ 1)
    {K L A₁ A₂ K₁ K₂ L₁ L₂ w r : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (h : AcemogluGuerrieriStaticAllocation E K L A₁ A₂ K₁ K₂ L₁ L₂ w r) :
    K₁ = E.kappa hv K L A₁ A₂ * K ∧ K₂ = (1 - E.kappa hv K L A₁ A₂) * K ∧
      L₁ = E.lam (E.kappa hv K L A₁ A₂) * L ∧ L₂ = (1 - E.lam (E.kappa hv K L A₁ A₂)) * L ∧
      r = E.interestRate (E.chiOf K L A₁) (E.kappa hv K L A₁ A₂) ∧
      E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ =
        E.outputCapital (E.chiOf K L A₁) (E.kappa hv K L A₁ A₂) * K := by
  have pK₁ := h.K₁_pos; have pK₂ := h.K₂_pos; have pL₁ := h.L₁_pos; have pL₂ := h.L₂_pos
  have hK : 0 < K := by rw [← h.clearK]; linarith
  have hL : 0 < L := by rw [← h.clearL]; linarith
  have pY : 0 < E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ :=
    acemogluGuerrieri_cesOutput_pos hv (acemogluGuerrieri_sectorOutput_pos hA₁ pK₁ pL₁)
      (acemogluGuerrieri_sectorOutput_pos hA₂ pK₂ pL₂)
  obtain ⟨h1, h2⟩ := equation_20_46_47 hv pY hA₁ hA₂ pK₁ pK₂ pL₁ pL₂
    (h.wage₁.symm.trans h.wage₂) (h.rent₁.symm.trans h.rent₂)
  rw [h.clearK, h.clearL] at h2
  rw [h.clearK, h.clearL] at h1
  have hk := (acemogluGuerrieri_static_exists_unique hv hK hL hA₁ hA₂).2 _ h2
  rw [hk] at h1
  have e1 : K₁ = E.kappa hv K L A₁ A₂ * K := by rw [← hk]; field_simp
  have e2 : K₂ = (1 - E.kappa hv K L A₁ A₂) * K := by linarith [h.clearK]
  have e3 : L₁ = E.lam (E.kappa hv K L A₁ A₂) * L := by rw [← h1]; field_simp
  have e4 : L₂ = (1 - E.lam (E.kappa hv K L A₁ A₂)) * L := by linarith [h.clearL]
  obtain ⟨s1, s2⟩ := acemogluGuerrieri_static_allocation hv hε hK hL hA₁ hA₂
  refine ⟨e1, e2, e3, e4, ?_, ?_⟩
  · rw [h.rent₁, s1.rent₁, ← e1, ← e2, ← e3, ← e4]
  · rw [← s2, ← e1, ← e2, ← e3, ← e4]

/-- The equilibrium share `κ` along paths differentiable at `t` (the third equation of (20.80),
as `exercise_20_16_1_kappa` but with hypotheses at the date `t` only): with `K̇ = zK`, `L̇ = nL`,
`Ȧ_s = a_sA_s` at `t`, `κ̇ = κ(1−κ)[(α₂−α₁)(z − n − a₁/(1−α₁)) + a₂ − (1−α₂)a₁/(1−α₁)]/
[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]`. -/
theorem acemogluGuerrieri_kappa_hasDerivAt (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ : ℝ → ℝ}
    {z n a₁ a₂ t : ℝ} (pK : 0 < K t) (pL : 0 < L t) (pA₁ : 0 < A₁ t) (pA₂ : 0 < A₂ t)
    (dK : HasDerivAt K (z * K t) t) (dL : HasDerivAt L (n * L t) t)
    (dA₁ : HasDerivAt A₁ (a₁ * A₁ t) t) (dA₂ : HasDerivAt A₂ (a₂ * A₂ t) t) :
    HasDerivAt (fun τ => E.kappa hv (K τ) (L τ) (A₁ τ) (A₂ τ))
      (E.kappa hv (K t) (L t) (A₁ t) (A₂ t) * ((1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
          ((E.α₂ - E.α₁) * (z - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) /
        ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (E.kappa hv (K t) (L t) (A₁ t) (A₂ t) -
          E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))))) t := by
  have hlog : ∀ {X : ℝ → ℝ} {g : ℝ}, 0 < X t → HasDerivAt X (g * X t) t →
      HasDerivAt (fun τ => log (X τ)) g t := fun {X g} hX hd =>
    (hd.log hX.ne').congr_deriv (by field_simp)
  have hT : HasDerivAt (fun τ => E.target (K τ) (L τ) (A₁ τ) (A₂ τ))
      (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z - n))) t := by
    have h := (((((hlog pA₁ dA₁).sub (hlog pA₂ dA₂)).add
      (((hlog pK dK).sub (hlog pL dL)).const_mul (E.α₁ - E.α₂))).const_mul E.β).const_sub
        (-log E.B))
    exact h.congr_deriv (by ring)
  have h := (acemogluGuerrieri_log_kappa_deriv hv hT rfl).1.exp
  have e : (fun τ => exp (log (logistic ((E.psiIso hv).symm
      (E.target (K τ) (L τ) (A₁ τ) (A₂ τ)))))) =
      fun τ => E.kappa hv (K τ) (L τ) (A₁ τ) (A₂ τ) := by
    funext τ; exact exp_log (acemogluGuerrieri_logistic_pos _)
  rw [e] at h
  refine h.congr_deriv ?_
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv (K t) (L t) (A₁ t) (A₂ t)
  have k1 := acemogluGuerrieri_kappa_lt_one hv (K t) (L t) (A₁ t) (A₂ t)
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have h1e : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  rw [show exp (log (logistic ((E.psiIso hv).symm (E.target (K t) (L t) (A₁ t) (A₂ t))))) =
    E.kappa hv (K t) (L t) (A₁ t) (A₂ t) from congrFun e t]
  set κ := E.kappa hv (K t) (L t) (A₁ t) (A₂ t)
  have hDe : E.D κ (E.lam κ) = (1 - E.ε) * ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ - E.lam κ)) := by
    unfold AcemogluGuerrieri.D; field_simp
  have hin : (E.α₂ - E.α₁) * (z - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁ =
      (E.α₂ - E.α₁) * (z - n) + a₂ - a₁ := by
    field_simp; ring
  have key : (1 - κ) * (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z - n))) * E.ε =
      (1 - E.ε) * ((1 - κ) *
        ((E.α₂ - E.α₁) * (z - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) := by
    rw [hin]
    linear_combination (-(1 - κ) * (a₁ - a₂ + (E.α₁ - E.α₂) * (z - n))) * hb
  rw [hDe, key, mul_div_mul_left _ _ h1e]
  ring

/-- `A₁^{1/(1−α₁)}` grows at `a₁/(1−α₁)`. -/
theorem acemogluGuerrieri_techPower_hasDerivAt {A₁ : ℝ → ℝ} {a₁ p t : ℝ} (pA : 0 < A₁ t)
    (dA : HasDerivAt A₁ (a₁ * A₁ t) t) :
    HasDerivAt (fun τ => A₁ τ ^ p) (a₁ * p * A₁ t ^ p) t := by
  have := dA.rpow_const (p := p) (Or.inl pA.ne')
  refine this.congr_deriv ?_
  rw [rpow_sub_one pA.ne']
  field_simp

/-- The detrended variables `(ϕ, χ, κ)` of Exercise 20.16(1) along paths `(L, A₁, A₂, K, c)`:
`ϕ = c/A₁^{1/(1−α₁)}`, `χ = K/(LA₁^{1/(1−α₁)})`, `κ` the static equilibrium share. -/
noncomputable def AcemogluGuerrieri.detrended (E : AcemogluGuerrieri) (hv : E.Valid)
    (L A₁ A₂ K c : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![c t / A₁ t ^ (1 / (1 - E.α₁)), E.chiOf (K t) (L t) (A₁ t),
    E.kappa hv (K t) (L t) (A₁ t) (A₂ t)]

/-- Acemoglu, Exercise 20.16(1), MS p. 846: along every dynamic equilibrium the detrended
variables `ϕ = c/A₁^{1/(1−α₁)}`, `χ = K/(LA₁^{1/(1−α₁)})` and `κ = K₁/K` satisfy the three
differential equations (20.80), with `λ = L₁/L` given by (20.47), and
`r = AcemogluGuerrieri.interestRate χ κ`, `Y = K · AcemogluGuerrieri.outputCapital χ κ`. -/
theorem exercise_20_16_1 (hv : E.Valid) (hε : E.ε ≠ 1) {n a₁ a₂ ρ θ : ℝ}
    {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (E.detrended hv L A₁ A₂ K c)
        (E.field n ρ θ a₁ a₂ (E.detrended hv L A₁ A₂ K c t)) t ∧
      E.detrended hv L A₁ A₂ K c t 2 = K₁ t / K t ∧
      E.lam (E.detrended hv L A₁ A₂ K c t 2) = L₁ t / L t ∧
      r t = E.interestRate (E.detrended hv L A₁ A₂ K c t 1) (E.detrended hv L A₁ A₂ K c t 2) ∧
      E.finalOutput (A₁ t) (A₂ t) (K₁ t) (K₂ t) (L₁ t) (L₂ t) =
        E.outputCapital (E.detrended hv L A₁ A₂ K c t 1) (E.detrended hv L A₁ A₂ K c t 2) *
          K t := by
  have pK := h.K_pos t ht; have pL := h.L_pos t ht; have pA := h.A₁_pos t ht
  have pA2 := h.A₂_pos t ht; have pc := h.c_pos t ht
  obtain ⟨e1, e2, e3, e4, er, eY⟩ :=
    acemogluGuerrieri_static_allocation_unique hv hε pA pA2 (h.static t ht)
  have x0 : E.detrended hv L A₁ A₂ K c t 0 = c t / A₁ t ^ (1 / (1 - E.α₁)) := rfl
  have x1 : E.detrended hv L A₁ A₂ K c t 1 = E.chiOf (K t) (L t) (A₁ t) := rfl
  have x2 : E.detrended hv L A₁ A₂ K c t 2 = E.kappa hv (K t) (L t) (A₁ t) (A₂ t) := rfl
  rw [x1, x2]
  refine ⟨?_, by rw [e1]; field_simp, by rw [e3]; field_simp, er, eY⟩
  set κ := E.kappa hv (K t) (L t) (A₁ t) (A₂ t)
  set χ := E.chiOf (K t) (L t) (A₁ t) with hχ
  have pp : 0 < A₁ t ^ (1 / (1 - E.α₁)) := by positivity
  have pχ : 0 < χ := by rw [hχ]; unfold AcemogluGuerrieri.chiOf; positivity
  have dp := acemogluGuerrieri_techPower_hasDerivAt (p := 1 / (1 - E.α₁)) pA (h.tech₁ t ht)
  -- capital
  have hz : c t / A₁ t ^ (1 / (1 - E.α₁)) / χ = L t * c t / K t := by
    rw [hχ]; unfold AcemogluGuerrieri.chiOf; field_simp
  have dK : HasDerivAt K ((E.outputCapital χ κ - c t / A₁ t ^ (1 / (1 - E.α₁)) / χ) * K t) t := by
    refine (h.resource t ht).congr_deriv ?_
    rw [eY, hz]; field_simp
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun τ => c τ / A₁ τ ^ (1 / (1 - E.α₁)))
      (E.phiDot ρ θ a₁ (c t / A₁ t ^ (1 / (1 - E.α₁))) χ κ) t
    refine ((h.euler t ht).div dp pp.ne').congr_deriv ?_
    rw [acemogluGuerrieri_phiDot_eq, er]
    field_simp
  · change HasDerivAt (fun τ => K τ / (L τ * A₁ τ ^ (1 / (1 - E.α₁))))
      (E.chiDot n a₁ (c t / A₁ t ^ (1 / (1 - E.α₁))) χ κ) t
    refine (dK.div ((h.labour t ht).mul dp) (mul_pos pL pp).ne').congr_deriv ?_
    unfold AcemogluGuerrieri.chiDot
    rw [acemogluGuerrieri_chiGrowth_eq]
    have hKe : K t = χ * (L t * A₁ t ^ (1 / (1 - E.α₁))) := by
      rw [hχ]; unfold AcemogluGuerrieri.chiOf; field_simp
    simp only [Pi.mul_apply]
    rw [hKe]
    field_simp
    ring
  · change HasDerivAt (fun τ => E.kappa hv (K τ) (L τ) (A₁ τ) (A₂ τ))
      (E.kappaDot n a₁ a₂ (c t / A₁ t ^ (1 / (1 - E.α₁))) χ κ) t
    refine (acemogluGuerrieri_kappa_hasDerivAt hv hε pK pL pA pA2 dK (h.labour t ht)
      (h.tech₁ t ht) (h.tech₂ t ht)).congr_deriv ?_
    unfold AcemogluGuerrieri.kappaDot
    rw [acemogluGuerrieri_chiGrowth_eq]

/-- Uniqueness for the `κ` equation of (20.80): if `κ` solves it along paths `K, L, A₁, A₂` of
growth rates `z, n, a₁, a₂` on `[0, ∞)`, `κ > 0`, and `κ(0)` is the static equilibrium share,
then `κ(t)` is the static equilibrium share `AcemogluGuerrieri.kappa` at every `t ≥ 0` (in
particular `κ(t) < 1`). -/
theorem acemogluGuerrieri_kappa_of_ode (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ z κ : ℝ → ℝ}
    {n a₁ a₂ : ℝ} (pK : ∀ t, 0 ≤ t → 0 < K t) (pL : ∀ t, 0 ≤ t → 0 < L t)
    (pA₁ : ∀ t, 0 ≤ t → 0 < A₁ t) (pA₂ : ∀ t, 0 ≤ t → 0 < A₂ t) (pκ : ∀ t, 0 ≤ t → 0 < κ t)
    (dK : ∀ t, 0 ≤ t → HasDerivAt K (z t * K t) t)
    (dL : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t)
    (dA₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (a₁ * A₁ t) t)
    (dA₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (a₂ * A₂ t) t)
    (dκ : ∀ t, 0 ≤ t → HasDerivAt κ (κ t * ((1 - κ t) *
          ((E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) /
        ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ t - E.lam (κ t)))) t)
    (h0 : κ 0 = E.kappa hv (K 0) (L 0) (A₁ 0) (A₂ 0)) :
    ∀ t, 0 ≤ t → κ t = E.kappa hv (K t) (L t) (A₁ t) (A₂ t) := by
  set κs : ℝ → ℝ := fun t => E.kappa hv (K t) (L t) (A₁ t) (A₂ t) with hκs
  have ds : ∀ t, 0 ≤ t → HasDerivAt κs _ t := fun t ht =>
    acemogluGuerrieri_kappa_hasDerivAt hv hε (pK t ht) (pL t ht) (pA₁ t ht) (pA₂ t ht) (dK t ht)
      (dL t ht) (dA₁ t ht) (dA₂ t ht)
  have hb := acemogluGuerrieri_β_mul_ε hv
  have h1e : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  -- the first integral `ψ(logit κ) − T(K, L, A₁, A₂)`
  set u : ℝ → ℝ := fun t => log (κ t / (1 - κ t)) with hu
  set Q : ℝ → ℝ := fun t => E.ψ (u t) - E.target (K t) (L t) (A₁ t) (A₂ t) with hQ
  have hlogit : ∀ t, 0 ≤ t → κ t < 1 → logistic (u t) = κ t := fun t ht h1 =>
    acemogluGuerrieri_logistic_logit (pκ t ht) h1
  have hQ0 : ∀ t, 0 ≤ t → κ t < 1 → (Q t = 0 ↔ κ t = κs t) := by
    intro t ht h1
    have h2 := acemogluGuerrieri_staticEqm_iff hv (pK t ht) (pL t ht) (pA₁ t ht) (pA₂ t ht) (u t)
    rw [hlogit t ht h1] at h2
    have h3 := acemogluGuerrieri_static_exists_unique hv (pK t ht) (pL t ht) (pA₁ t ht)
      (pA₂ t ht)
    simp only [hQ, sub_eq_zero]
    rw [← h2]
    exact ⟨fun h => h3.2 _ h, fun h => by rw [h]; exact h3.1⟩
  have dQ : ∀ t, 0 ≤ t → κ t < 1 → HasDerivAt Q 0 t := by
    intro t ht h1
    have k0 := pκ t ht
    have k1' : 0 < 1 - κ t := by linarith
    have hlog : ∀ {X : ℝ → ℝ} {g : ℝ}, 0 < X t → HasDerivAt X (g * X t) t →
        HasDerivAt (fun τ => log (X τ)) g t := fun {X g} hX hd =>
      (hd.log hX.ne').congr_deriv (by field_simp)
    have hT : HasDerivAt (fun τ => E.target (K τ) (L τ) (A₁ τ) (A₂ τ))
        (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) t := by
      have h := (((((hlog (pA₁ t ht) (dA₁ t ht)).sub (hlog (pA₂ t ht) (dA₂ t ht))).add
        (((hlog (pK t ht) (dK t ht)).sub (hlog (pL t ht) (dL t ht))).const_mul
          (E.α₁ - E.α₂))).const_mul E.β).const_sub (-log E.B))
      exact h.congr_deriv (by ring)
    have hd := ((dκ t ht).div ((dκ t ht).const_sub 1) k1'.ne').log (div_pos k0 k1').ne'
    have hψ := (acemogluGuerrieri_hasDerivAt_ψ (E := E) (u t)).comp t hd
    refine (hψ.sub hT).congr_deriv ?_
    rw [acemogluGuerrieri_ψ'_eq hv]
    have hl : logistic (u t + E.d) = E.lam (κ t) := by
      rw [← acemogluGuerrieri_lam_logistic hv, hlogit t ht h1]
    rw [hl, hlogit t ht h1]
    have hD := acemogluGuerrieri_D_pos hv k0 h1
    have hDe : E.D (κ t) (E.lam (κ t)) =
        (1 - E.ε) * ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ t - E.lam (κ t))) := by
      unfold AcemogluGuerrieri.D; field_simp
    set M := (1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ t - E.lam (κ t))
    have hM : M ≠ 0 := by rintro hM; rw [hDe, hM, mul_zero] at hD; exact lt_irrefl _ hD
    rw [hDe]
    have he := hv.ε_pos.ne'
    have hβ : E.β = (1 - E.ε) / E.ε := rfl
    rw [hβ]
    simp only [Pi.div_apply]
    field_simp
    ring
  intro T hT
  have hκc : ContinuousOn κ (Icc 0 T) := fun t ht => (dκ t ht.1).continuousAt.continuousWithinAt
  have hsc : ContinuousOn κs (Icc 0 T) := fun t ht =>
    (ds t ht.1).continuousAt.continuousWithinAt
  have hcl : IsClosed ({t | κ t = κs t} ∩ Icc 0 T) := by
    have := (hκc.sub hsc).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0))
    convert this using 1
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero,
      Pi.sub_apply, and_comm]
  have hsub := hcl.Icc_subset_of_forall_exists_gt (a := 0) (b := T) h0 (by
    rintro t ⟨hte, ht⟩ y hy
    have h1 : κ t < 1 := by rw [hte]; exact acemogluGuerrieri_kappa_lt_one hv _ _ _ _
    have hev := (dκ t ht.1).continuousAt.eventually (gt_mem_nhds h1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set y' := min y (t + δ / 2)
    have hty : t < y' := lt_min hy (by linarith)
    have hlt : ∀ s ∈ Icc t y', κ s < 1 := fun s hs => hball (by
      have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith)
    have hc := constant_of_has_deriv_right_zero (f := Q) (a := t) (b := y')
      (fun s hs => (dQ s (ht.1.trans hs.1) (hlt s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (dQ s (ht.1.trans hs.1) (hlt s ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt)
      y' ⟨hty.le, le_rfl⟩
    refine ⟨y', ?_, hty, min_le_left _ _⟩
    have h0t := ht.1.trans hty.le
    rw [(hQ0 t ht.1 h1).2 hte] at hc
    exact (hQ0 y' h0t (hlt y' ⟨hty.le, le_rfl⟩)).1 hc)
  exact hsub ⟨hT, le_rfl⟩

/-- Acemoglu, Exercise 20.16(3), MS p. 847: a positive solution `(ϕ, χ, κ)` of (20.80) on
`[0, ∞)` that satisfies the transversality condition (Exercise 20.16(2), here
`K(t)exp(−∫₀ᵗ r) → 0` with `r` and `K` in terms of `(χ, κ)`), and whose `κ(0)` is the static
equilibrium share at the initial state, corresponds to a dynamic equilibrium:
`c = ϕA₁^{1/(1−α₁)}`, `K = χLA₁^{1/(1−α₁)}`, with the factor allocation and prices of the static
equilibrium at each date. -/
theorem exercise_20_16_3 (hv : E.Valid) (hε : E.ε ≠ 1) {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ : ℝ → ℝ}
    {x : ℝ → Fin 3 → ℝ} (pL : ∀ t, 0 ≤ t → 0 < L t) (pA₁ : ∀ t, 0 ≤ t → 0 < A₁ t)
    (pA₂ : ∀ t, 0 ≤ t → 0 < A₂ t) (dL : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t)
    (dA₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (a₁ * A₁ t) t)
    (dA₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (a₂ * A₂ t) t) (px : ∀ t, 0 ≤ t → ∀ i, 0 < x t i)
    (dx : ∀ t, 0 ≤ t → HasDerivAt x (E.field n ρ θ a₁ a₂ (x t)) t)
    (h0 : x 0 2 = E.kappa hv (x 0 1 * L 0 * A₁ 0 ^ (1 / (1 - E.α₁))) (L 0) (A₁ 0) (A₂ 0))
    (htvc : Tendsto (fun t => x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁)) *
      exp (-∫ s in (0 : ℝ)..t, E.interestRate (x s 1) (x s 2))) atTop (𝓝 0)) :
    ∃ K₁ K₂ L₁ L₂ w r : ℝ → ℝ, AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂
        (fun t => x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁)))
        (fun t => x t 0 * A₁ t ^ (1 / (1 - E.α₁))) K₁ K₂ L₁ L₂ w r ∧
      ∀ t, 0 ≤ t → E.detrended hv L A₁ A₂ (fun t => x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁)))
        (fun t => x t 0 * A₁ t ^ (1 / (1 - E.α₁))) t = x t := by
  set K : ℝ → ℝ := fun t => x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁)) with hK
  set c : ℝ → ℝ := fun t => x t 0 * A₁ t ^ (1 / (1 - E.α₁)) with hc
  have pp : ∀ t, 0 ≤ t → 0 < A₁ t ^ (1 / (1 - E.α₁)) := fun t ht => rpow_pos_of_pos (pA₁ t ht) _
  have pK : ∀ t, 0 ≤ t → 0 < K t := fun t ht =>
    mul_pos (mul_pos (px t ht 1) (pL t ht)) (pp t ht)
  have dp := fun t ht => acemogluGuerrieri_techPower_hasDerivAt (p := 1 / (1 - E.α₁))
    (pA₁ t ht) (dA₁ t ht)
  have dxi : ∀ i, ∀ t, 0 ≤ t →
      HasDerivAt (fun τ => x τ i) (E.field n ρ θ a₁ a₂ (x t) i) t := fun i t ht =>
    hasDerivAt_pi.1 (dx t ht) i
  have dK : ∀ t, 0 ≤ t → HasDerivAt K
      ((E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) * K t) t := by
    intro t ht
    refine (((dxi 1 t ht).mul (dL t ht)).mul (dp t ht)).congr_deriv ?_
    change (x t 1 * E.chiGrowth n a₁ (x t 0) (x t 1) (x t 2) * L t + x t 1 * (n * L t)) *
      A₁ t ^ (1 / (1 - E.α₁)) + x t 1 * L t * (a₁ * (1 / (1 - E.α₁)) *
        A₁ t ^ (1 / (1 - E.α₁))) = _
    rw [acemogluGuerrieri_chiGrowth_eq]
    simp only [hK]
    ring
  have hκ := acemogluGuerrieri_kappa_of_ode hv hε (κ := fun t => x t 2) pK pL pA₁ pA₂
    (fun t ht => px t ht 2) dK dL dA₁ dA₂ (fun t ht => by
      refine (dxi 2 t ht).congr_deriv ?_
      change E.kappaDot n a₁ a₂ (x t 0) (x t 1) (x t 2) = _
      unfold AcemogluGuerrieri.kappaDot
      rw [acemogluGuerrieri_chiGrowth_eq]) h0
  have hχ : ∀ t, 0 ≤ t → E.chiOf (K t) (L t) (A₁ t) = x t 1 := fun t ht => by
    have := pL t ht; have := pp t ht
    simp only [hK, AcemogluGuerrieri.chiOf]
    field_simp
  have hst := fun t ht => acemogluGuerrieri_static_allocation hv hε (pK t ht) (pL t ht)
    (pA₁ t ht) (pA₂ t ht)
  simp only [] at hst
  refine ⟨fun t => x t 2 * K t, fun t => (1 - x t 2) * K t, fun t => E.lam (x t 2) * L t,
    fun t => (1 - E.lam (x t 2)) * L t, fun t => E.γ * (1 - E.α₁) * E.eta (x t 2) ^ (1 / E.ε) *
          (sectorOutput E.α₁ (A₁ t) (x t 2 * K t) (E.lam (x t 2) * L t) / (E.lam (x t 2) * L t)),
    fun t => E.interestRate (x t 1) (x t 2),
    ⟨pL, pA₁, pA₂, pK, fun t ht => mul_pos (px t ht 0) (pp t ht), dL, dA₁, dA₂, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_, htvc⟩, fun t ht => ?_⟩
  · have := (hst t ht).1
    rw [hχ t ht, ← hκ t ht] at this
    exact this
  · refine (dK t ht).congr_deriv ?_
    have := (hst t ht).2
    rw [hχ t ht, ← hκ t ht] at this
    rw [this]
    have := (px t ht 1).ne'
    simp only [hK, hc]
    field_simp
  · refine ((dxi 0 t ht).mul (dp t ht)).congr_deriv ?_
    change E.phiDot ρ θ a₁ (x t 0) (x t 1) (x t 2) * A₁ t ^ (1 / (1 - E.α₁)) +
      x t 0 * (a₁ * (1 / (1 - E.α₁)) * A₁ t ^ (1 / (1 - E.α₁))) = _
    rw [acemogluGuerrieri_phiDot_eq]
    simp only [hc]
    ring
  · funext i
    have := pp t ht
    fin_cases i
    · change x t 0 * A₁ t ^ (1 / (1 - E.α₁)) / A₁ t ^ (1 / (1 - E.α₁)) = x t 0
      field_simp
    · exact hχ t ht
    · exact (hκ t ht).symm

end AcemogluGuerrieriEquilibrium

end Acemoglu.StructuralChange
