/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AKMMGrowth
import AcemogluDirectedTechnicalChange.DirectedBias

/-!
# The baseline model of directed technical change: static equilibrium (Acemoglu §15.3.1)

Acemoglu, *Introduction to Modern Economic Growth*, §15.3.1, MS pp. 570–577.

* Machine demand (15.13)–(15.14) `equation_15_13` and the monopoly price `p^x = 1`
  `equation_15_monopoly_price` (both from AKMM's Romer `eq_13_33`); profits (15.15)
  `equation_15_15`; derived production (15.16)–(15.17) `equation_15_16`; the factor wage
  `w_L = β/(1-β) p_L^{1/β} N_L` `equation_15_wage`.
* The derived elasticity `σ = 1 + (ε-1)β = ε - (ε-1)(1-β)` `equation_15_sigma_def`, positive
  `directedBaseline_sigma_pos`; `σ ≷ 1 ⇔ ε ≷ 1`: `equation_15_sigma_gt_one_iff`,
  `equation_15_sigma_lt_one_iff`, `equation_15_sigma_eq_one_iff`.
* The final good: the intermediate price ratio is `γ (Y_H/Y_L)^{-1/ε}`
  `equation_15_18_marginal` (from (15.1)); the fixed point (15.18) `equation_15_18`; relative wages
  (15.19) `equation_15_19` and `σ = -(d log ω / d log(H/L))⁻¹` `equation_15_19_sigma`.
* BGP values (15.24) `equation_15_24` (HJB with `V̇ = 0`) and `equation_15_24_integral` (the
  present value (15.8)); the ratio `V_H/V_L = p^{1/β} H/L` `equation_15_VH_VL`, (15.25)
  `equation_15_25` and its monotonicity in `H/L` `equation_15_25_mono`; technology market clearing
  (15.26) iff (15.27): `equation_15_27`; relative profitability below/above one off (15.27):
  `directedBaseline_relProfit_lt_one_iff`, `directedBaseline_relProfit_gt_one_iff`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Machines

/-- Acemoglu, (15.13), MS p. 573: **machine demand**. A sector-`L` producer facing machine price
`p^x > 0` maximises `p_L x^{1-β} L^β/(1-β) - p^x x` over `x ≥ 0` at `x = (p_L/p^x)^{1/β} L`
(AKMM's Romer `eq_13_33` with `A = p_L/(1-β)`). -/
theorem equation_15_13 {pL px β L x : ℝ} (hpL : 0 < pL) (hpx : 0 < px) (hβ : 0 < β)
    (hβ1 : β < 1) (hL : 0 < L) (hx : 0 ≤ x) :
    pL / (1 - β) * L ^ β * x ^ (1 - β) - px * x ≤
      pL / (1 - β) * L ^ β * ((pL / px) ^ (1 / β) * L) ^ (1 - β) -
        px * ((pL / px) ^ (1 / β) * L) := by
  have h1β : 0 < 1 - β := by linarith
  have h := (AKMM.Growth.eq_13_33 (A := pL / (1 - β)) (by positivity) hβ hβ1 hpx hL hx).1
  have e : AKMM.Growth.romerXMon (pL / (1 - β)) β px L = (pL / px) ^ (1 / β) * L := by
    simp only [AKMM.Growth.romerXMon, AKMM.Growth.romerX]
    congr 2
    field_simp
  rwa [e] at h

/-- Acemoglu, MS p. 573: **the monopoly price**. A machine monopolist with marginal cost
`ψ = 1 - β` facing the iso-elastic demand of (15.13) chooses quantity `x` to maximise
`p_L L^β x^{1-β} - ψ x`; the optimum is `x = p_L^{1/β} L` and the price there is `p^x = 1`. -/
theorem equation_15_monopoly_price {pL β L x : ℝ} (hpL : 0 < pL) (hβ : 0 < β) (hβ1 : β < 1)
    (hL : 0 < L) (hx : 0 ≤ x) :
    pL * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        pL * L ^ β * (pL ^ (1 / β) * L) ^ (1 - β) - (1 - β) * (pL ^ (1 / β) * L) ∧
      pL * L ^ β * (pL ^ (1 / β) * L) ^ (-β) = 1 := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.eq_13_33 (A := pL) hpL hβ hβ1 h1β hL hx
  have e : AKMM.Growth.romerXMon pL β (1 - β) L = pL ^ (1 / β) * L := by
    simp only [AKMM.Growth.romerXMon, AKMM.Growth.romerX]
    congr 2
    field_simp
  rw [e, div_self h1β.ne'] at h
  exact h

/-- Acemoglu, (15.15), MS p. 574: with `p^x = 1` and `x = p_L^{1/β} L`, profits per machine are
`(1 - ψ) x = β p_L^{1/β} L`. -/
theorem equation_15_15 {pL β L : ℝ} :
    1 * (pL ^ (1 / β) * L) - (1 - β) * (pL ^ (1 / β) * L) = β * pL ^ (1 / β) * L := by
  ring

/-- Acemoglu, (15.16), MS p. 574: **derived production**. With `x = p_L^{1/β} L` for all
`ν ∈ [0, N_L]`, `Y_L = (1/(1-β)) N_L x^{1-β} L^β = p_L^{(1-β)/β} N_L L/(1-β)`. -/
theorem equation_15_16 {pL β NL L : ℝ} (hpL : 0 < pL) (hL : 0 < L) :
    1 / (1 - β) * (NL * (pL ^ (1 / β) * L) ^ (1 - β)) * L ^ β =
      1 / (1 - β) * pL ^ ((1 - β) / β) * NL * L := by
  rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hpL.le]
  have e : L ^ (1 - β) * L ^ β = L := by
    rw [← Real.rpow_add hL]; simp
  rw [show 1 / β * (1 - β) = (1 - β) / β by ring]
  linear_combination (1 / (1 - β) * NL * pL ^ ((1 - β) / β)) * e

/-- Acemoglu, (15.19), MS p. 575: **the factor price**. At given machines `x = p_L^{1/β} L` per
variety, the marginal value product of `L` in sector `L`,
`∂/∂L [p_L N_L x^{1-β} L^β/(1-β)]`, equals `w_L = β/(1-β) p_L^{1/β} N_L`. -/
theorem equation_15_wage {pL β NL L : ℝ} (hpL : 0 < pL) (hβ : 0 < β) (hL : 0 < L) :
    HasDerivAt (fun L' => pL * (1 / (1 - β) * (NL * (pL ^ (1 / β) * L) ^ (1 - β)) * L' ^ β))
      (β / (1 - β) * pL ^ (1 / β) * NL) L := by
  have h := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hL.ne')).const_mul
    (1 / (1 - β) * (NL * (pL ^ (1 / β) * L) ^ (1 - β)))).const_mul pL
  refine h.congr_deriv ?_
  rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hpL.le]
  have e1 : L ^ (1 - β) * L ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hL]; simp
  have e2 : pL * pL ^ (1 / β * (1 - β)) = pL ^ (1 / β) := by
    rw [show 1 / β * (1 - β) = 1 / β - 1 by field_simp, Real.rpow_sub_one hpL.ne']
    field_simp
  calc pL * (1 / (1 - β) * (NL * (pL ^ (1 / β * (1 - β)) * L ^ (1 - β))) * (β * L ^ (β - 1)))
      = β / (1 - β) * (pL * pL ^ (1 / β * (1 - β))) * NL * (L ^ (1 - β) * L ^ (β - 1)) := by
        ring
    _ = _ := by rw [e1, e2, mul_one]

end Machines

section DerivedElasticity

/-- Acemoglu, MS p. 574: the two expressions for the derived elasticity agree,
`ε - (ε-1)(1-β) = 1 + (ε-1)β`. -/
theorem equation_15_sigma_def (ε β : ℝ) : ε - (ε - 1) * (1 - β) = 1 + (ε - 1) * β := by ring

theorem directedBaseline_sigma_pos {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < 1 + (ε - 1) * β := by nlinarith

/-- Acemoglu, MS p. 576: `σ > 1 ⇔ ε > 1` (for `β > 0`). -/
theorem equation_15_sigma_gt_one_iff {ε β : ℝ} (hβ : 0 < β) : 1 < 1 + (ε - 1) * β ↔ 1 < ε := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Acemoglu, MS p. 576: `σ < 1 ⇔ ε < 1`. -/
theorem equation_15_sigma_lt_one_iff {ε β : ℝ} (hβ : 0 < β) : 1 + (ε - 1) * β < 1 ↔ ε < 1 := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Acemoglu, MS p. 576: `σ = 1 ⇔ ε = 1`. -/
theorem equation_15_sigma_eq_one_iff {ε β : ℝ} (hβ : 0 < β) : 1 + (ε - 1) * β = 1 ↔ ε = 1 := by
  constructor
  · intro h
    have : (ε - 1) * β = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hβ.ne'
  · intro h; rw [h]; ring

end DerivedElasticity

section RelativePrices

/-- Positive reals with equal logarithms are equal. -/
theorem directedBaseline_eq_of_log_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a = Real.log b) : a = b :=
  Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h

/-- Acemoglu, (15.18) first line, MS p. 574: the ratio of the marginal products of the final good
(15.3) in `Y_H` and `Y_L` is `γ (Y_H/Y_L)^{-1/ε}` (this is (15.1) with `σ = ε`, `A_L = A_H = 1`).
-/
theorem equation_15_18_marginal {γL γH ε YL YH : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hε : 0 < ε) (hε1 : ε ≠ 1) (hYL : 0 < YL) (hYH : 0 < YH) :
    relativeMPH (directedCES γL γH ε 1 1) YL YH = γH / γL * (YH / YL) ^ (-ε⁻¹) := by
  rw [equation_15_1 hγL hγH hγ hε hε1 one_pos one_pos hYL hYH, cesRelativeMPH, div_one,
    Real.one_rpow, mul_one]

/-- The ratio of the derived outputs (15.16)–(15.17):
`Y_H/Y_L = (p_H/p_L)^{(1-β)/β} N_H H/(N_L L)`. -/
theorem directedBaseline_output_ratio {pL pH β NL NH L H : ℝ} (hpL : 0 < pL) (hpH : 0 < pH)
    (hβ1 : β < 1) (hNL : 0 < NL) (hL : 0 < L) :
    (1 / (1 - β) * pH ^ ((1 - β) / β) * NH * H) / (1 / (1 - β) * pL ^ ((1 - β) / β) * NL * L) =
      (pH / pL) ^ ((1 - β) / β) * (NH * H / (NL * L)) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [Real.div_rpow hpH.le hpL.le]
  have := Real.rpow_pos_of_pos hpL ((1 - β) / β)
  field_simp

/-- Acemoglu, (15.18), MS p. 574: **the relative price of the intermediates**. With
`σ = 1 + (ε-1)β`, a positive `p = p_H/p_L` satisfies `p = γ (Y_H/Y_L)^{-1/ε}` with the derived
outputs (15.16)–(15.17) iff `p = γ^{εβ/σ} (N_H H/(N_L L))^{-β/σ}`. -/
theorem equation_15_18 {γ ε β σ pL pH NL NH L H : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hβ : 0 < β)
    (hβ1 : β < 1) (hσ : σ = 1 + (ε - 1) * β) (hpL : 0 < pL) (hpH : 0 < pH) (hNL : 0 < NL)
    (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    pH / pL = γ * ((1 / (1 - β) * pH ^ ((1 - β) / β) * NH * H) /
        (1 / (1 - β) * pL ^ ((1 - β) / β) * NL * L)) ^ (-ε⁻¹) ↔
      pH / pL = γ ^ (ε * β / σ) * (NH * H / (NL * L)) ^ (-β / σ) := by
  rw [directedBaseline_output_ratio hpL hpH hβ1 hNL hL]
  have hσ0 : 0 < σ := by rw [hσ]; nlinarith
  set p := pH / pL with hp
  have hp0 : 0 < p := div_pos hpH hpL
  set X := NH * H / (NL * L)
  have hX : 0 < X := by positivity
  have hpX : 0 < p ^ ((1 - β) / β) * X := by positivity
  have hl : ∀ q : ℝ, 0 < q → (p = q ↔ Real.log p = Real.log q) := fun q hq =>
    ⟨fun h => by rw [h], fun h => directedBaseline_eq_of_log_eq hp0 hq h⟩
  rw [hl _ (by positivity), hl _ (by positivity)]
  rw [Real.log_mul hγ.ne' (by positivity), Real.log_rpow hpX, Real.log_mul (by positivity) hX.ne',
    Real.log_rpow hp0, Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ,
    Real.log_rpow hX]
  constructor
  · intro h
    field_simp
    field_simp at h
    rw [hσ]
    linear_combination h
  · intro h
    field_simp at h
    field_simp
    rw [hσ] at h
    linear_combination h

/-- Acemoglu, (15.19), MS p. 575: **relative factor prices**. With `p` as in (15.18),
`ω = w_H/w_L = p^{1/β} N_H/N_L = γ^{ε/σ} (N_H/N_L)^{(σ-1)/σ} (H/L)^{-1/σ}`. -/
theorem equation_15_19 {γ ε β σ NL NH L H : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (γ ^ (ε * β / σ) * (NH * H / (NL * L)) ^ (-β / σ)) ^ (1 / β) * (NH / NL) =
      γ ^ (ε / σ) * (NH / NL) ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) := by
  have hN : 0 < NH / NL := div_pos hNH hNL
  have hh : 0 < H / L := div_pos hH hL
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  rw [show NH * H / (NL * L) = NH / NL * (H / L) by field_simp]
  rw [Real.log_mul (by positivity) hN.ne', Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow (by positivity),
    Real.log_mul hN.ne' hh.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow hN,
    Real.log_rpow hh]
  field_simp
  ring

/-- Acemoglu, MS p. 575: `σ = -(d log ω / d log(H/L))⁻¹` for (15.19), in the sense of Ch. 2's
(2.36). -/
theorem equation_15_19_sigma {γ ε σ NL NH κ : ℝ} (hγ : 0 < γ) (hNL : 0 < NL) (hNH : 0 < NH) :
    Acemoglu.Solow.equation_2_36
      (fun h => γ ^ (ε / σ) * (NH / NL) ^ ((σ - 1) / σ) * h ^ (-σ⁻¹)) κ = σ := by
  have hc : 0 < γ ^ (ε / σ) * (NH / NL) ^ ((σ - 1) / σ) := by
    have := Real.rpow_pos_of_pos hγ (ε / σ)
    have := Real.rpow_pos_of_pos (div_pos hNH hNL) ((σ - 1) / σ)
    positivity
  rw [Acemoglu.Solow.equation_2_36_power hc, inv_neg, neg_neg, inv_inv]

end RelativePrices

section Values

/-- Acemoglu, (15.24), MS p. 575: in a BGP (`V̇ = 0`, constant `r > 0`), the HJB equation (15.9)
`rV - V̇ = π` with `π = β p_L^{1/β} L` gives `V_L = β p_L^{1/β} L / r`. -/
theorem equation_15_24 {r V pL β L : ℝ} (hr : 0 < r) :
    r * V - 0 = β * pL ^ (1 / β) * L ↔ V = β * pL ^ (1 / β) * L / r := by
  rw [sub_zero, eq_div_iff hr.ne', mul_comm]

/-- Acemoglu, (15.8) and (15.24), MS p. 572: with constant `r > 0` and profits `π`, the present
value `∫_t^∞ e^{-r(s-t)} π ds` equals `π/r`. -/
theorem equation_15_24_integral {r π t : ℝ} (hr : 0 < r) :
    ∫ s in Ioi t, Real.exp (-(r * (s - t))) * π = π / r := by
  have hsub : ∀ s : ℝ, -(r * (s - t)) = -(r * s) + r * t := fun s => by ring
  have e1 : (∫ s in Ioi t, Real.exp (-(r * (s - t))) * π) =
      Real.exp (r * t) * π * ∫ s in Ioi t, Real.exp (-(r * s)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext s
    rw [hsub, Real.exp_add]
    ring
  have e2 : (∫ s in Ioi t, Real.exp (-(r * s))) = Real.exp (-(r * t)) / r := by
    have h2 := MeasureTheory.integral_comp_mul_left_Ioi (fun u => Real.exp (-u)) t hr
    rw [h2, integral_exp_neg_Ioi, smul_eq_mul]
    field_simp
  rw [e1, e2]
  have : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp
  linear_combination π * this

/-- Acemoglu, MS p. 576: `V_H/V_L = (p_H/p_L)^{1/β} H/L` from (15.24). -/
theorem equation_15_VH_VL {r pL pH β L H : ℝ} (hr : 0 < r) (hβ : 0 < β) (hpL : 0 < pL)
    (hpH : 0 < pH) (hL : 0 < L) :
    (β * pH ^ (1 / β) * H / r) / (β * pL ^ (1 / β) * L / r) = (pH / pL) ^ (1 / β) * (H / L) := by
  rw [Real.div_rpow hpH.le hpL.le]
  have := Real.rpow_pos_of_pos hpL (1 / β)
  field_simp

/-- Acemoglu, (15.25), MS p. 576: substituting (15.18),
`V_H/V_L = γ^{ε/σ} (N_H/N_L)^{-1/σ} (H/L)^{(σ-1)/σ}`. -/
theorem equation_15_25 {γ ε β σ NL NH L H : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (γ ^ (ε * β / σ) * (NH * H / (NL * L)) ^ (-β / σ)) ^ (1 / β) * (H / L) =
      γ ^ (ε / σ) * (NH / NL) ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ) := by
  have hN : 0 < NH / NL := div_pos hNH hNL
  have hh : 0 < H / L := div_pos hH hL
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  rw [show NH * H / (NL * L) = NH / NL * (H / L) by field_simp]
  rw [Real.log_mul (by positivity) hh.ne', Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow (by positivity),
    Real.log_mul hN.ne' hh.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow hN,
    Real.log_rpow hh]
  field_simp
  ring

/-- Acemoglu, MS p. 576: (15.25) is strictly increasing in `H/L` when `σ > 1` and strictly
decreasing when `σ < 1` (the market-size effect against the price effect). -/
theorem equation_15_25_mono {c σ : ℝ} (hc : 0 < c) (hσ0 : 0 < σ) :
    (1 < σ → StrictMonoOn (fun h : ℝ => c * h ^ ((σ - 1) / σ)) (Ioi 0)) ∧
      (σ < 1 → StrictAntiOn (fun h : ℝ => c * h ^ ((σ - 1) / σ)) (Ioi 0)) := by
  constructor
  · intro hσ h1 h1p h2 _ h12
    have : 0 < (σ - 1) / σ := div_pos (by linarith) hσ0
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt h1p) h12 this) hc
  · intro hσ h1 h1p h2 _ h12
    have : (σ - 1) / σ < 0 := div_neg_of_neg_of_pos (by linarith) hσ0
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h1p h12 this) hc

/-- The BGP technology ratio (15.27): `(N_H/N_L)* = η^σ γ^ε (H/L)^{σ-1}`. -/
noncomputable def bgpTechRatio (η γ ε σ L H : ℝ) : ℝ := η ^ σ * γ ^ ε * (H / L) ^ (σ - 1)

theorem bgpTechRatio_pos {η γ ε σ L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hL : 0 < L) (hH : 0 < H) :
    0 < bgpTechRatio η γ ε σ L H := by
  have := Real.rpow_pos_of_pos hη σ
  have := Real.rpow_pos_of_pos hγ ε
  have := Real.rpow_pos_of_pos (div_pos hH hL) (σ - 1)
  simp only [bgpTechRatio]; positivity

/-- The relative profitability `η V_H/V_L` from (15.25) can be written
`(N*/N)^{1/σ}` with `N = N_H/N_L` and `N*` from (15.27). -/
theorem directedBaseline_relProfit_eq {η γ ε σ N L H : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hσ0 : 0 < σ) (hN : 0 < N) (hL : 0 < L) (hH : 0 < H) :
    η * (γ ^ (ε / σ) * N ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) =
      (bgpTechRatio η γ ε σ L H / N) ^ σ⁻¹ := by
  have hh : 0 < H / L := div_pos hH hL
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp only [bgpTechRatio]
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.26)–(15.27), MS pp. 576–577: **technology market clearing**. The BGP condition
`η_L V_L = η_H V_H`, i.e. `η (V_H/V_L) = 1` with (15.25), holds iff
`N_H/N_L = η^σ γ^ε (H/L)^{σ-1}`. -/
theorem equation_15_27 {η γ ε σ NL NH L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    η * (γ ^ (ε / σ) * (NH / NL) ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) = 1 ↔
      NH / NL = bgpTechRatio η γ ε σ L H := by
  have hN : 0 < NH / NL := div_pos hNH hNL
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  rw [directedBaseline_relProfit_eq hη hγ hσ0 hN hL hH]
  constructor
  · intro h
    have h1 : bgpTechRatio η γ ε σ L H / (NH / NL) = 1 := by
      have := congrArg (fun x : ℝ => x ^ σ) h
      simp only [Real.one_rpow] at this
      rwa [← Real.rpow_mul (div_pos hB hN).le, inv_mul_cancel₀ hσ0.ne', Real.rpow_one] at this
    rw [div_eq_one_iff_eq hN.ne'] at h1
    exact h1.symm
  · intro h
    rw [h, div_self hB.ne', Real.one_rpow]

/-- Off the BGP ratio: `η V_H/V_L < 1` iff `N_H/N_L > (N_H/N_L)*` (too many `H`-machines). -/
theorem directedBaseline_relProfit_lt_one_iff {η γ ε σ N L H : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hσ0 : 0 < σ) (hN : 0 < N) (hL : 0 < L) (hH : 0 < H) :
    η * (γ ^ (ε / σ) * N ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) < 1 ↔
      bgpTechRatio η γ ε σ L H < N := by
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  rw [directedBaseline_relProfit_eq hη hγ hσ0 hN hL hH,
    Real.rpow_lt_one_iff_of_pos (div_pos hB hN)]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.mpr (inv_pos.mpr hσ0).le)
    · exact (div_lt_one hN).mp h
  · intro h; exact Or.inr ⟨(div_lt_one hN).mpr h, inv_pos.mpr hσ0⟩

/-- Off the BGP ratio: `η V_H/V_L > 1` iff `N_H/N_L < (N_H/N_L)*` (too few `H`-machines). -/
theorem directedBaseline_relProfit_gt_one_iff {η γ ε σ N L H : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hσ0 : 0 < σ) (hN : 0 < N) (hL : 0 < L) (hH : 0 < H) :
    1 < η * (γ ^ (ε / σ) * N ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) ↔
      N < bgpTechRatio η γ ε σ L H := by
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  rw [directedBaseline_relProfit_eq hη hγ hσ0 hN hL hH,
    Real.one_lt_rpow_iff_of_pos (div_pos hB hN)]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact (one_lt_div hN).mp h
    · exact absurd h (not_lt.mpr (inv_pos.mpr hσ0).le)
  · intro h; exact Or.inl ⟨(one_lt_div hN).mpr h, inv_pos.mpr hσ0⟩

end Values

end Acemoglu.DirectedTechnicalChange
