/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDirectedTechnicalChange.DirectedBaseline

/-!
# Balanced growth and factor prices with directed technical change (Acemoglu §§15.3.1–15.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 575–580, Exercises 15.2, 15.4, 15.5
and 15.21.

* The numeraire (15.10) `equation_15_10_iff`; the sector return `η_f π_f` `sectorReturn`; the
  BGP interest rate `bgpInterest` (the bracket of (15.28)–(15.29)) and prices `bgpPrice`:
  they satisfy (15.10) `directedBaseline_bgpPrice_numeraire`; equal returns plus (15.10) force
  `r = r*` `directedBaseline_interest_unique`; off equal returns one sector beats `r*`
  `directedBaseline_max_return_ge`.
* A BGP equilibrium `IsDirectedBGP`; **Proposition 15.1** `proposition_15_1` (unique BGP,
  (15.27) and growth (15.29)), with existence `directedBaseline_bgp_exists`, positive growth and
  `g* < r*` `directedBaseline_growth_bounds`, the transversality condition (15.23)
  `directedBaseline_tvc`, positive consumption `directedBaseline_consumption_pos`; Exercise 15.2
  `exercise_15_2`.
* **Proposition 15.3** (weak bias) `proposition_15_3`; (15.30) `equation_15_30` (Exercise 15.4
  `exercise_15_4`); **Proposition 15.4** `proposition_15_4` and the converse
  `proposition_15_4_iff`; the endogenous-technology demand is flatter, `σ - 2 ≥ -1/σ`:
  `equation_15_30_flatter`.
* Exercise 15.5 (sign of `∂g*/∂γ_H`): `exercise_15_5`. Exercise 15.21: corrected `exercise_15_21_1`
  (`p ∝ (H/L)^{-β}`), `exercise_15_21_1_printed_false`; trade at `p' < p` `exercise_15_21_2`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Numeraire

/-- Acemoglu, (15.10), MS p. 572: for `ε ≠ 1` and positive prices, the ideal price index
`[γ_L^ε p_L^{1-ε} + γ_H^ε p_H^{1-ε}]^{1/(1-ε)}` equals one iff the bracket equals one. -/
theorem equation_15_10_iff {γL γH ε pL pH : ℝ} (hγL : 0 < γL) (hγH : 0 < γH) (hε1 : ε ≠ 1)
    (hpL : 0 < pL) (hpH : 0 < pH) :
    (γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔
      γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1 := by
  have hB : 0 < γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) := by positivity
  have he : 1 / (1 - ε) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr (Ne.symm hε1))
  constructor
  · intro h
    have := congrArg (fun x : ℝ => x ^ (1 - ε)) h
    simp only [Real.one_rpow] at this
    rwa [← Real.rpow_mul hB.le, one_div_mul_cancel (sub_ne_zero.mpr (Ne.symm hε1)),
      Real.rpow_one] at this
  · intro h; rw [h, Real.one_rpow]

/-- The return to research in sector `f`, `η_f π_f = η_f β p_f^{1/β} f` (`f = L, H`). -/
noncomputable def sectorReturn (ηf β p f : ℝ) : ℝ := ηf * (β * p ^ (1 / β) * f)

/-- The bracket `B = γ_H^ε (η_H H)^{σ-1} + γ_L^ε (η_L L)^{σ-1}` of (15.28)–(15.29). -/
noncomputable def bgpBracket (ε σ γL γH ηL ηH L H : ℝ) : ℝ :=
  γH ^ ε * (ηH * H) ^ (σ - 1) + γL ^ ε * (ηL * L) ^ (σ - 1)

/-- Acemoglu, (15.29), MS p. 577: the BGP interest rate `r* = β B^{1/(σ-1)}`. -/
noncomputable def bgpInterest (β ε σ γL γH ηL ηH L H : ℝ) : ℝ :=
  β * bgpBracket ε σ γL γH ηL ηH L H ^ (1 / (σ - 1))

/-- Acemoglu, (15.29), MS p. 577: the BGP growth rate `g* = (r* - ρ)/θ`. -/
noncomputable def bgpGrowth (β ε σ γL γH ηL ηH L H ρ θ : ℝ) : ℝ :=
  (bgpInterest β ε σ γL γH ηL ηH L H - ρ) / θ

/-- The BGP price of sector `f`'s good: the `p_f` with `η_f β p_f^{1/β} f = r*`. -/
noncomputable def bgpPrice (r β ηf f : ℝ) : ℝ := (r / (β * ηf * f)) ^ β

theorem bgpBracket_pos {ε σ γL γH ηL ηH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) : 0 < bgpBracket ε σ γL γH ηL ηH L H := by
  unfold bgpBracket; positivity

theorem bgpInterest_pos {β ε σ γL γH ηL ηH L H : ℝ} (hβ : 0 < β) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) :
    0 < bgpInterest β ε σ γL γH ηL ηH L H := by
  have := bgpBracket_pos (ε := ε) (σ := σ) hγL hγH hηL hηH hL hH
  unfold bgpInterest; positivity

/-- From `η_f β p^{1/β} f = r`, `p^{1-ε} = (r/β)^{1-σ} (η_f f)^{σ-1}` when `σ - 1 = (ε-1)β`. -/
theorem directedBaseline_price_pow {ηf β ε σ p f r : ℝ} (hηf : 0 < ηf) (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hp : 0 < p) (hf : 0 < f) (hr : sectorReturn ηf β p f = r) :
    p ^ (1 - ε) = (r / β) ^ (1 - σ) * (ηf * f) ^ (σ - 1) := by
  rw [← hr]
  unfold sectorReturn
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  rw [hσ]
  field_simp
  ring

/-- At `r = r*` the prices `bgpPrice` earn the return `r*` in both sectors. -/
theorem directedBaseline_bgpPrice_return {r β ηf f : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hηf : 0 < ηf) (hf : 0 < f) : sectorReturn ηf β (bgpPrice r β ηf f) f = r := by
  unfold sectorReturn bgpPrice
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hβ.ne', Real.rpow_one]
  field_simp

/-- Acemoglu, MS p. 577: the BGP prices satisfy the numeraire (15.10). -/
theorem directedBaseline_bgpPrice_numeraire {β ε σ γL γH ηL ηH L H : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) :
    γL ^ ε * bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηL L ^ (1 - ε) +
      γH ^ ε * bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηH H ^ (1 - ε) = 1 := by
  set r := bgpInterest β ε σ γL γH ηL ηH L H
  have hr : 0 < r := bgpInterest_pos hβ hγL hγH hηL hηH hL hH
  have hB := bgpBracket_pos (ε := ε) (σ := σ) hγL hγH hηL hηH hL hH
  have hpL : 0 < bgpPrice r β ηL L := by unfold bgpPrice; positivity
  have hpH : 0 < bgpPrice r β ηH H := by unfold bgpPrice; positivity
  rw [directedBaseline_price_pow hηL hβ hσ hpL hL (directedBaseline_bgpPrice_return hr hβ hηL hL),
    directedBaseline_price_pow hηH hβ hσ hpH hH (directedBaseline_bgpPrice_return hr hβ hηH hH)]
  have hrb : (r / β) ^ (1 - σ) = (bgpBracket ε σ γL γH ηL ηH L H)⁻¹ := by
    simp only [r, bgpInterest]
    rw [mul_div_cancel_left₀ _ hβ.ne', ← Real.rpow_mul hB.le,
      show 1 / (σ - 1) * (1 - σ) = -1 by field_simp [sub_ne_zero.mpr hσ1]; ring,
      Real.rpow_neg_one]
  rw [hrb]
  have e : γL ^ ε * ((bgpBracket ε σ γL γH ηL ηH L H)⁻¹ * (ηL * L) ^ (σ - 1)) +
      γH ^ ε * ((bgpBracket ε σ γL γH ηL ηH L H)⁻¹ * (ηH * H) ^ (σ - 1)) =
      bgpBracket ε σ γL γH ηL ηH L H * (bgpBracket ε σ γL γH ηL ηH L H)⁻¹ := by
    unfold bgpBracket; ring
  rw [e, mul_inv_cancel₀ hB.ne']

/-- Acemoglu, MS p. 577: **uniqueness of the BGP interest rate**. If the prices satisfy (15.10)
and both sectors earn the same return `r`, then `r = r*`. -/
theorem directedBaseline_interest_unique {β ε σ γL γH ηL ηH L H pL pH r : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH)
    (hnum : γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1)
    (hrL : sectorReturn ηL β pL L = r) (hrH : sectorReturn ηH β pH H = r) :
    r = bgpInterest β ε σ γL γH ηL ηH L H := by
  have hr : 0 < r := by rw [← hrL]; unfold sectorReturn; positivity
  have hB := bgpBracket_pos (ε := ε) (σ := σ) hγL hγH hηL hηH hL hH
  rw [directedBaseline_price_pow hηL hβ hσ hpL hL hrL,
    directedBaseline_price_pow hηH hβ hσ hpH hH hrH] at hnum
  have h1 : (r / β) ^ (1 - σ) * bgpBracket ε σ γL γH ηL ηH L H = 1 := by
    unfold bgpBracket; linear_combination hnum
  have hl := congrArg Real.log h1
  rw [Real.log_one, Real.log_mul (by positivity) hB.ne', Real.log_rpow (by positivity)] at hl
  unfold bgpInterest
  refine directedBaseline_eq_of_log_eq hr (by positivity) ?_
  rw [Real.log_mul hβ.ne' (by positivity), Real.log_rpow hB, Real.log_div hr.ne' hβ.ne'] at *
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  field_simp
  linear_combination (-1 : ℝ) * hl

theorem directedBaseline_sectorReturn_strictMono {ηf β f : ℝ} (hηf : 0 < ηf) (hβ : 0 < β)
    (hf : 0 < f) : StrictMonoOn (fun p => sectorReturn ηf β p f) (Ioi 0) := by
  intro a ha b _ hab
  have : a ^ (1 / β) < b ^ (1 / β) := Real.rpow_lt_rpow (le_of_lt ha) hab (by positivity)
  simp only [sectorReturn]
  have := mul_lt_mul_of_pos_left this hβ
  have := mul_lt_mul_of_pos_right this hf
  exact mul_lt_mul_of_pos_left this hηf

/-- Acemoglu, MS p. 577 (and Exercise 15.2): **one sector always earns at least `r*`**. For any
prices satisfying (15.10), `max(η_L π_L, η_H π_H) ≥ r*`. -/
theorem directedBaseline_max_return_ge {β ε σ γL γH ηL ηH L H pL pH : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH)
    (hnum : γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1) :
    bgpInterest β ε σ γL γH ηL ηH L H ≤
      max (sectorReturn ηL β pL L) (sectorReturn ηH β pH H) := by
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  set r := bgpInterest β ε σ γL γH ηL ηH L H
  have hr : 0 < r := bgpInterest_pos hβ hγL hγH hηL hηH hL hH
  by_contra hlt
  push Not at hlt
  have hqL : 0 < bgpPrice r β ηL L := by unfold bgpPrice; positivity
  have hqH : 0 < bgpPrice r β ηH H := by unfold bgpPrice; positivity
  have hltL : pL < bgpPrice r β ηL L := by
    by_contra h; push Not at h
    have := (directedBaseline_sectorReturn_strictMono hηL hβ hL).monotoneOn hqL hpL h
    rw [directedBaseline_bgpPrice_return hr hβ hηL hL] at this
    exact absurd (lt_of_le_of_lt this (lt_of_le_of_lt (le_max_left _ _) hlt)) (lt_irrefl _)
  have hltH : pH < bgpPrice r β ηH H := by
    by_contra h; push Not at h
    have := (directedBaseline_sectorReturn_strictMono hηH hβ hH).monotoneOn hqH hpH h
    rw [directedBaseline_bgpPrice_return hr hβ hηH hH] at this
    exact absurd (lt_of_le_of_lt this (lt_of_le_of_lt (le_max_right _ _) hlt)) (lt_irrefl _)
  have hstar := directedBaseline_bgpPrice_numeraire hβ hσ hσ1 hγL hγH hηL hηH hL hH
  have hgL := Real.rpow_pos_of_pos hγL ε
  have hgH := Real.rpow_pos_of_pos hγH ε
  rcases lt_or_gt_of_ne hε1 with hε | hε
  · have h1 := Real.rpow_lt_rpow hpL.le hltL (by linarith : 0 < 1 - ε)
    have h2 := Real.rpow_lt_rpow hpH.le hltH (by linarith : 0 < 1 - ε)
    nlinarith [mul_lt_mul_of_pos_left h1 hgL, mul_lt_mul_of_pos_left h2 hgH]
  · have h1 := Real.rpow_lt_rpow_of_neg hpL hltL (by linarith : 1 - ε < 0)
    have h2 := Real.rpow_lt_rpow_of_neg hpH hltH (by linarith : 1 - ε < 0)
    nlinarith [mul_lt_mul_of_pos_left h1 hgL, mul_lt_mul_of_pos_left h2 hgH]

end Numeraire

section BGP

/-- Acemoglu, §15.3.1, MS pp. 575–577: a **BGP equilibrium** with `N_f(t) = n_f e^{gt}`,
`Z_f = Ṅ_f/η_f = g n_f e^{gt}/η_f`, constant prices `p_L, p_H` and interest rate `r`:
(15.10); (15.18) at the constant ratio `n_H/n_L`; values (15.24) `V_f = β p_f^{1/β} f/r`; free
entry (15.20)–(15.21) with equality where `Z_f > 0`; `g ≥ 0`; the Euler equation (15.22). -/
def IsDirectedBGP (β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH : ℝ) : Prop :=
  0 < pL ∧ 0 < pH ∧ 0 < nL ∧ 0 < nH ∧ 0 < r ∧ 0 ≤ g ∧
    γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1 ∧
    pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ) ∧
    sectorReturn ηL β pL L / r ≤ 1 ∧ sectorReturn ηH β pH H / r ≤ 1 ∧
    (0 < g * nL / ηL → sectorReturn ηL β pL L / r = 1) ∧
    (0 < g * nH / ηH → sectorReturn ηH β pH H / r = 1) ∧
    g = (r - ρ) / θ

/-- In a BGP with equal returns the technology ratio is (15.27). -/
theorem directedBaseline_ratio_of_equal_returns {β ε σ γL γH ηL ηH L H pL pH nL nH r : ℝ}
    (hβ : 0 < β) (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL) (hnH : 0 < nH)
    (h1518 : pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ))
    (hrL : sectorReturn ηL β pL L = r) (hrH : sectorReturn ηH β pH H = r) (hr : 0 < r) :
    nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  rw [← equation_15_27 (div_pos hηH hηL) (div_pos hγH hγL) hσ0 hnL hnH hL hH,
    ← equation_15_25 (β := β) (div_pos hγH hγL) hβ hσ0 hnL hnH hL hH, ← h1518,
    ← equation_15_VH_VL hr hβ hpL hpH hL]
  unfold sectorReturn at hrL hrH
  have key : ηH * pH ^ (1 / β) * H = ηL * pL ^ (1 / β) * L := by
    have : β * (ηH * pH ^ (1 / β) * H) = β * (ηL * pL ^ (1 / β) * L) := by
      linear_combination hrH - hrL
    exact mul_left_cancel₀ hβ.ne' this
  have := Real.rpow_pos_of_pos hpL (1 / β)
  field_simp
  linear_combination key

/-- Acemoglu, Proposition 15.1 and Exercise 15.2, MS p. 577: **uniqueness**. Under the first
inequality of (15.28), `r* > ρ`, every BGP has both free-entry conditions binding, `r = r*`,
growth `g = g*` of (15.29) and technology ratio (15.27). -/
theorem directedBaseline_bgp_unique {β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH : ℝ}
    (hβ : 0 < β) (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hσ0 : 0 < σ) (hγL : 0 < γL)
    (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (hbgp : IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH) :
    sectorReturn ηL β pL L / r = 1 ∧ sectorReturn ηH β pH H / r = 1 ∧
      r = bgpInterest β ε σ γL γH ηL ηH L H ∧ g = bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  obtain ⟨hpL, hpH, hnL, hnH, hr, hg, hnum, h1518, hfeL, hfeH, hcsL, hcsH, heul⟩ := hbgp
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  have hg0 : 0 < g := by
    rcases hg.lt_or_eq with h | h
    · exact h
    · exfalso
      have hrρ : r = ρ := by
        rw [← h, eq_div_iff hθ.ne', zero_mul] at heul; linarith
      have hmax := directedBaseline_max_return_ge hβ hσ hε1 hγL hγH hηL hηH hL hH hpL hpH hnum
      have hL' := (div_le_one hr).mp hfeL
      have hH' := (div_le_one hr).mp hfeH
      have := max_le hL' hH'
      linarith
  have eL := hcsL (by positivity)
  have eH := hcsH (by positivity)
  have hrL : sectorReturn ηL β pL L = r := by rwa [div_eq_one_iff_eq hr.ne'] at eL
  have hrH : sectorReturn ηH β pH H = r := by rwa [div_eq_one_iff_eq hr.ne'] at eH
  have hrs := directedBaseline_interest_unique hβ hσ hσ1 hγL hγH hηL hηH hL hH hpL hpH hnum hrL
    hrH
  refine ⟨eL, eH, hrs, ?_, directedBaseline_ratio_of_equal_returns hβ hσ0 hγL hγH hηL hηH hL hH
    hpL hpH hnL hnH h1518 hrL hrH hr⟩
  rw [heul, hrs, bgpGrowth]

/-- Acemoglu, Proposition 15.1, MS p. 577: **existence**. If `r* > ρ`, then from any `n_L > 0`
the prices `bgpPrice`, interest rate `r*`, growth `g*` and `n_H = (N_H/N_L)* n_L` form a BGP. -/
theorem directedBaseline_bgp_exists {β ε σ γL γH ηL ηH ρ θ L H nL : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ) (hnL : 0 < nL)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H) :
    IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H (bgpInterest β ε σ γL γH ηL ηH L H)
      (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηL L)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηH H) nL
      (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL) := by
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  set r := bgpInterest β ε σ γL γH ηL ηH L H
  have hr : 0 < r := bgpInterest_pos hβ hγL hγH hηL hηH hL hH
  have hN := bgpTechRatio_pos (ε := ε) (σ := σ) (div_pos hηH hηL) (div_pos hγH hγL) hL hH
  have hqL : 0 < bgpPrice r β ηL L := by unfold bgpPrice; positivity
  have hqH : 0 < bgpPrice r β ηH H := by unfold bgpPrice; positivity
  have hrL := directedBaseline_bgpPrice_return hr hβ hηL hL
  have hrH := directedBaseline_bgpPrice_return hr hβ hηH hH
  refine ⟨hqL, hqH, hnL, by positivity, hr, ?_,
    directedBaseline_bgpPrice_numeraire hβ hσ hσ1 hγL hγH hηL hηH hL hH, ?_, ?_, ?_,
    fun _ => ?_, fun _ => ?_, rfl⟩
  · unfold bgpGrowth; exact div_nonneg (by linarith) hθ.le
  · refine directedBaseline_eq_of_log_eq (div_pos hqH hqL) (by positivity) ?_
    simp only [bgpPrice, bgpTechRatio]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    field_simp
    ring
  · rw [hrL, div_self hr.ne']
  · rw [hrH, div_self hr.ne']
  · rw [hrL, div_self hr.ne']
  · rw [hrH, div_self hr.ne']

/-- Acemoglu, Proposition 15.1, MS p. 577: under (15.28) the BGP growth rate is positive and
below the interest rate, `0 < g* < r*`. -/
theorem directedBaseline_growth_bounds {β ε σ γL γH ηL ηH ρ θ L H : ℝ} (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (h1528' : (1 - θ) * bgpInterest β ε σ γL γH ηL ηH L H < ρ) :
    0 < bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < bgpInterest β ε σ γL γH ηL ηH L H := by
  unfold bgpGrowth
  refine ⟨div_pos (by linarith) hθ, ?_⟩
  rw [div_lt_iff₀ hθ]
  linarith

/-- Acemoglu, (15.23), MS p. 575: **the transversality condition** on a BGP with `g < r`:
`e^{-rt}(N_L(t) V_L + N_H(t) V_H) → 0` for `N_f(t) = n_f e^{gt}`. -/
theorem directedBaseline_tvc {r g nL nH VL VH : ℝ} (hgr : g < r) :
    Tendsto (fun t => Real.exp (-(r * t)) * (nL * Real.exp (g * t) * VL +
      nH * Real.exp (g * t) * VH)) atTop (𝓝 0) := by
  have h : Tendsto (fun t => Real.exp (-((r - g) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hgr))
  have h2 := h.const_mul (nL * VL + nH * VH)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  have : Real.exp (-(r * t)) * Real.exp (g * t) = Real.exp (-((r - g) * t)) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (-(nL * VL + nH * VH)) * this

/-- Acemoglu, (15.4), MS p. 571: **consumption on the BGP**. With both returns equal to `r`,
output `Y = p_L Y_L + p_H Y_H` from (15.16)–(15.17), machine spending
`X = (1-β)(n_L p_L^{1/β} L + n_H p_H^{1/β} H)` and research `Z = g(n_L/η_L + n_H/η_H)`,
`C = Y - X - Z = (n_L/η_L + n_H/η_H)(r(2-β)/(1-β) - g)`, positive when `g < r`. -/
theorem directedBaseline_consumption_pos {β ηL ηH L H pL pH nL nH r g : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hηL : 0 < ηL) (hηH : 0 < ηH) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL)
    (hnH : 0 < nH) (hrL : sectorReturn ηL β pL L = r) (hrH : sectorReturn ηH β pH H = r)
    (hr : 0 < r) (hgr : g < r) :
    pL * (1 / (1 - β) * pL ^ ((1 - β) / β) * nL * L) +
          pH * (1 / (1 - β) * pH ^ ((1 - β) / β) * nH * H) -
        (1 - β) * (nL * pL ^ (1 / β) * L + nH * pH ^ (1 / β) * H) -
        g * (nL / ηL + nH / ηH) =
      (nL / ηL + nH / ηH) * (r * (2 - β) / (1 - β) - g) ∧
    0 < (nL / ηL + nH / ηH) * (r * (2 - β) / (1 - β) - g) := by
  have h1β : 0 < 1 - β := by linarith
  have hp : ∀ p : ℝ, 0 < p → p * p ^ ((1 - β) / β) = p ^ (1 / β) := fun p hp => by
    rw [show (1 - β) / β = 1 / β - 1 by field_simp, Real.rpow_sub_one hp.ne']
    field_simp
  refine ⟨?_, ?_⟩
  · have eL : pL * (1 / (1 - β) * pL ^ ((1 - β) / β) * nL * L) =
        1 / (1 - β) * (pL * pL ^ ((1 - β) / β)) * nL * L := by ring
    have eH : pH * (1 / (1 - β) * pH ^ ((1 - β) / β) * nH * H) =
        1 / (1 - β) * (pH * pH ^ ((1 - β) / β)) * nH * H := by ring
    rw [eL, eH, hp pL hpL, hp pH hpH]
    unfold sectorReturn at hrL hrH
    field_simp
    linear_combination nL * ηH * (2 - β) * hrL + nH * ηL * (2 - β) * hrH
  · have : 0 < r * (2 - β) / (1 - β) - g := by
      rw [sub_pos, lt_div_iff₀ h1β]; nlinarith
    positivity

/-- Acemoglu, **Proposition 15.1**, MS p. 577. Under (15.28) (`r* > ρ` and `(1-θ) r* < ρ`) there
is a BGP from every `n_L > 0` (with `n_H/n_L` given by (15.27)), every BGP has `r = r*`,
`g = g*` of (15.29) and the ratio (15.27), and `0 < g* < r*` (so the TVC holds:
`directedBaseline_tvc`). -/
theorem proposition_15_1 {β ε σ γL γH ηL ηH ρ θ L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (h1528' : (1 - θ) * bgpInterest β ε σ γL γH ηL ηH L H < ρ) :
    (∀ nL, 0 < nL → IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H (bgpInterest β ε σ γL γH ηL ηH L H)
      (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηL L)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηH H) nL
      (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL)) ∧
    (∀ r g pL pH nL nH, IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH →
      r = bgpInterest β ε σ γL γH ηL ηH L H ∧ g = bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) ∧
    0 < bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < bgpInterest β ε σ γL γH ηL ηH L H := by
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  refine ⟨fun nL hnL => directedBaseline_bgp_exists hβ hσ hε1 hσ0 hγL hγH hηL hηH hL hH hθ hnL
    h1528, fun r g pL pH nL nH h => ?_, directedBaseline_growth_bounds hθ h1528 h1528'⟩
  obtain ⟨-, -, h1, h2, h3⟩ :=
    directedBaseline_bgp_unique hβ hσ hε1 hσ0 hγL hγH hηL hηH hL hH hθ h1528 h
  exact ⟨h1, h2, h3⟩

/-- Acemoglu, Exercise 15.2, MS p. 604: in any BGP (15.27) holds and both free-entry conditions
bind under (15.28); the growth rate is (15.29); and on the BGP the transversality condition
(15.23) holds. -/
theorem exercise_15_2 {β ε σ γL γH ηL ηH ρ θ L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (h1528' : (1 - θ) * bgpInterest β ε σ γL γH ηL ηH L H < ρ) :
    (∀ r g pL pH nL nH, IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH →
      sectorReturn ηL β pL L / r = 1 ∧ sectorReturn ηH β pH H / r = 1 ∧
      g = bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) ∧
    ∀ nL nH VL VH : ℝ, Tendsto (fun t => Real.exp (-(bgpInterest β ε σ γL γH ηL ηH L H * t)) *
      (nL * Real.exp (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ * t) * VL +
        nH * Real.exp (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ * t) * VH)) atTop (𝓝 0) := by
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  refine ⟨fun r g pL pH nL nH h => ?_, fun nL nH VL VH =>
    directedBaseline_tvc (directedBaseline_growth_bounds hθ h1528 h1528').2⟩
  obtain ⟨h1, h2, -, h4, h5⟩ :=
    directedBaseline_bgp_unique hβ hσ hε1 hσ0 hγL hγH hηL hηH hL hH hθ h1528 h
  exact ⟨h1, h2, h4, h5⟩

end BGP

section FactorPrices

/-- Acemoglu, (15.30), MS p. 579: **the BGP relative wage**. Substituting (15.27) into (15.19),
`ω* = γ^{ε/σ} ((N_H/N_L)*)^{(σ-1)/σ} (H/L)^{-1/σ} = η^{σ-1} γ^ε (H/L)^{σ-2}`. -/
theorem equation_15_30 {η γ ε σ L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ) (hL : 0 < L)
    (hH : 0 < H) :
    γ ^ (ε / σ) * bgpTechRatio η γ ε σ L H ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) =
      η ^ (σ - 1) * γ ^ ε * (H / L) ^ (σ - 2) := by
  have hN := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  have hh : 0 < H / L := div_pos hH hL
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp only [bgpTechRatio] at hN ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, Exercise 15.4, MS p. 604: derive (15.30). -/
theorem exercise_15_4 {η γ ε σ L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ) (hL : 0 < L)
    (hH : 0 < H) :
    γ ^ (ε / σ) * bgpTechRatio η γ ε σ L H ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) =
      η ^ (σ - 1) * γ ^ ε * (H / L) ^ (σ - 2) :=
  equation_15_30 hη hγ hσ0 hL hH

/-- The BGP technology ratio as a function of `h = H/L`, `h ↦ η^σ γ^ε h^{σ-1}`. -/
theorem directedBaseline_techRatio_hasDerivAt {η γ ε σ h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun h' => bgpTechRatio η γ ε σ 1 h')
      (η ^ σ * γ ^ ε * ((σ - 1) * h ^ (σ - 1 - 1))) h := by
  have := (Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl hh.ne')).const_mul (η ^ σ * γ ^ ε)
  simpa [bgpTechRatio] using this

/-- Acemoglu, **Proposition 15.3**, MS p. 578: **weak equilibrium bias always holds**. With the
relative wage `ω(N, h) = γ^{ε/σ} N^{(σ-1)/σ} h^{-1/σ}` of (15.19) and the induced technology
`N*(h)` of (15.27), `∂ω/∂N · dN*/dh ≥ 0` at every `h = H/L > 0`, whatever `σ`. -/
theorem proposition_15_3 {η γ ε σ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ) (hh : 0 < h) :
    HasWeakEquilibriumBias (fun x h => γ ^ (ε / σ) * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
      (fun h' => bgpTechRatio η γ ε σ 1 h') h := by
  have hN := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ one_pos hh
  rw [equation_15_weak_bias_ces (by positivity) hh hN (directedBaseline_techRatio_hasDerivAt hh)]
  set c := (η ^ σ * γ ^ ε) ^ ((σ - 1) / σ)
  have hc : 0 < c := by positivity
  have hev : (fun h' => bgpTechRatio η γ ε σ 1 h' ^ ((σ - 1) / σ)) =ᶠ[𝓝 h]
      fun h' => c * h' ^ ((σ - 1) * ((σ - 1) / σ)) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have hx0 : 0 < x := hx
    simp only [bgpTechRatio, div_one, c]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul c).deriv]
  have h1 : 0 ≤ (σ - 1) * ((σ - 1) / σ) := by
    rw [← mul_div_assoc]; exact div_nonneg (mul_self_nonneg _) hσ0.le
  have h2 := Real.rpow_pos_of_pos hh ((σ - 1) * ((σ - 1) / σ) - 1)
  exact mul_nonneg hc.le (mul_nonneg h1 h2.le)

/-- Acemoglu, MS p. 578: when `σ = 1` the BGP technology ratio does not depend on `H/L`. -/
theorem proposition_15_3_sigma_one {η γ ε L H : ℝ} :
    bgpTechRatio η γ ε 1 L H = η * γ ^ ε := by
  simp [bgpTechRatio]

/-- Acemoglu, **Proposition 15.4**, MS p. 579: **strong bias for `σ > 2`**. If `σ > 2` the BGP
relative wage (15.30) is strictly increasing in `H/L`, and there is strong equilibrium bias at
every `h > 0`. -/
theorem proposition_15_4 {η γ ε σ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ2 : 2 < σ) :
    StrictMonoOn (fun h => η ^ (σ - 1) * γ ^ ε * h ^ (σ - 2)) (Ioi 0) ∧
      ∀ h, 0 < h → HasStrongEquilibriumBias
        (fun x h => γ ^ (ε / σ) * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
        (fun h' => bgpTechRatio η γ ε σ 1 h') h := by
  have hc : 0 < η ^ (σ - 1) * γ ^ ε := by positivity
  refine ⟨fun a ha b _ hab => mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)) hc, fun h hh => ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hev : (fun h' => γ ^ (ε / σ) * bgpTechRatio η γ ε σ 1 h' ^ ((σ - 1) / σ) *
      h' ^ (-σ⁻¹)) =ᶠ[𝓝 h] fun h' => η ^ (σ - 1) * γ ^ ε * h' ^ (σ - 2) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have := equation_15_30 (ε := ε) hη hγ hσ0 one_pos hx
    simpa using this
  simp only [HasStrongEquilibriumBias]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul _).deriv]
  have := Real.rpow_pos_of_pos hh (σ - 2 - 1)
  have : 0 < σ - 2 := by linarith
  positivity

/-- Acemoglu, Proposition 15.4, MS p. 579: the converse — strong equilibrium bias holds iff
`σ > 2`. -/
theorem proposition_15_4_iff {η γ ε σ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ)
    (hh : 0 < h) :
    HasStrongEquilibriumBias (fun x h => γ ^ (ε / σ) * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
      (fun h' => bgpTechRatio η γ ε σ 1 h') h ↔ 2 < σ := by
  have hev : (fun h' => γ ^ (ε / σ) * bgpTechRatio η γ ε σ 1 h' ^ ((σ - 1) / σ) *
      h' ^ (-σ⁻¹)) =ᶠ[𝓝 h] fun h' => η ^ (σ - 1) * γ ^ ε * h' ^ (σ - 2) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have := equation_15_30 (ε := ε) hη hγ hσ0 one_pos hx
    simpa using this
  simp only [HasStrongEquilibriumBias]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul _).deriv]
  have hc : 0 < η ^ (σ - 1) * γ ^ ε * h ^ (σ - 2 - 1) := by positivity
  have e : η ^ (σ - 1) * γ ^ ε * ((σ - 2) * h ^ (σ - 2 - 1)) =
      (σ - 2) * (η ^ (σ - 1) * γ ^ ε * h ^ (σ - 2 - 1)) := by ring
  rw [e, mul_pos_iff_of_pos_right hc, sub_pos]

/-- Acemoglu, MS p. 580: **the endogenous-technology relative demand is flatter**: the
log-slope `σ - 2` of (15.30) is never below the log-slope `-1/σ` of (15.19), with equality only
at `σ = 1`; when `σ ≤ 2` (both downward-sloping) `|σ - 2| ≤ 1/σ`. -/
theorem equation_15_30_flatter {σ : ℝ} (hσ0 : 0 < σ) :
    -σ⁻¹ ≤ σ - 2 ∧ (-σ⁻¹ = σ - 2 ↔ σ = 1) ∧ (σ ≤ 2 → |σ - 2| ≤ σ⁻¹) := by
  have key : σ - 2 + σ⁻¹ = (σ - 1) ^ 2 / σ := by field_simp; ring
  have hnn : 0 ≤ (σ - 1) ^ 2 / σ := div_nonneg (sq_nonneg _) hσ0.le
  refine ⟨by linarith, ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩, fun h2 => ?_⟩
  · have : (σ - 1) ^ 2 / σ = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · nlinarith [sq_nonneg (σ - 1)]
    · exact absurd h hσ0.ne'
  · rw [abs_of_nonpos (by linarith)]; linarith

end FactorPrices

section Exercises

/-- Acemoglu, Exercise 15.21(1), MS p. 607 (corrected): in the BGP (equal returns
`η_L π_L = η_H π_H`) the relative price is `p = p_H/p_L = (η H/L)^{-β}`, i.e. proportional to
`(H/L)^{-β}`. -/
theorem exercise_15_21_1 {β ηL ηH L H pL pH : ℝ} (hβ : 0 < β) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH)
    (heq : sectorReturn ηL β pL L = sectorReturn ηH β pH H) :
    pH / pL = (ηH / ηL * (H / L)) ^ (-β) := by
  unfold sectorReturn at heq
  have hl := congrArg Real.log heq
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at hl
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp at hl
  linear_combination (-1 : ℝ) * hl

/-- Acemoglu, Exercise 15.21(1), MS p. 607: the printed `p ∝ (H/L)^β` is false: the BGP price
`(η h)^{-β}` is not `c h^β` for any constant `c` (compare `h = 1` and `h = 2`). -/
theorem exercise_15_21_1_printed_false {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ¬ ∃ c : ℝ, ∀ h : ℝ, 0 < h → (η * h) ^ (-β) = c * h ^ β := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 one_pos
  have h2 := hc 2 two_pos
  rw [mul_one, Real.one_rpow, mul_one] at h1
  rw [← h1, Real.mul_rpow hη.le two_pos.le] at h2
  have hηb : 0 < η ^ (-β) := by positivity
  have h3 : (2 : ℝ) ^ (-β) = 2 ^ β := by
    have := mul_left_cancel₀ hηb.ne' h2
    exact this
  have h4 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h5 : (1 : ℝ) < 2 ^ β := Real.one_lt_rpow (by norm_num) hβ
  linarith

/-- Acemoglu, Exercise 15.21(2), MS p. 607: if trade imposes a relative price `p' < p*` below the
autarky BGP price `p* = (η h)^{-β}`, then `η (V_H/V_L) = η p'^{1/β} h < 1`: at a common interest
rate, research directed at `H` earns less than research directed at `L` (the price effect), so
`Z_H = 0` whenever `L`-research is (weakly) profitable. -/
theorem exercise_15_21_2 {η β h p' : ℝ} (hη : 0 < η) (hβ : 0 < β) (hh : 0 < h) (hp' : 0 < p')
    (hlt : p' < (η * h) ^ (-β)) : η * p' ^ (1 / β) * h < 1 := by
  have h1 : p' ^ (1 / β) < ((η * h) ^ (-β)) ^ (1 / β) :=
    Real.rpow_lt_rpow hp'.le hlt (by positivity)
  rw [← Real.rpow_mul (by positivity), show -β * (1 / β) = -1 by field_simp,
    Real.rpow_neg_one] at h1
  have hηh : 0 < η * h := by positivity
  calc η * p' ^ (1 / β) * h = (η * h) * p' ^ (1 / β) := by ring
    _ < (η * h) * (η * h)⁻¹ := mul_lt_mul_of_pos_left h1 hηh
    _ = 1 := mul_inv_cancel₀ hηh.ne'

/-- Sign of `(q^y - 1)/(yβ)` (for `y ≠ 0`, `β > 0`): positive iff `q > 1`, negative iff
`q < 1`. -/
theorem directedBaseline_sign_lemma {q y β : ℝ} (hq : 0 < q) (hy : y ≠ 0) (hβ : 0 < β) :
    (0 < (q ^ y - 1) / (y * β) ↔ 1 < q) ∧ ((q ^ y - 1) / (y * β) < 0 ↔ q < 1) := by
  have hgt : 1 < q → 0 < (q ^ y - 1) / (y * β) := fun h1 => by
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact div_pos_of_neg_of_neg (by linarith [Real.rpow_lt_one_of_one_lt_of_neg h1 hy])
        (mul_neg_of_neg_of_pos hy hβ)
    · exact div_pos (by linarith [Real.one_lt_rpow h1 hy]) (mul_pos hy hβ)
  have hlt : q < 1 → (q ^ y - 1) / (y * β) < 0 := fun h1 => by
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact div_neg_of_pos_of_neg (by linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hq h1 hy])
        (mul_neg_of_neg_of_pos hy hβ)
    · exact div_neg_of_neg_of_pos (by linarith [Real.rpow_lt_one hq.le h1 hy]) (mul_pos hy hβ)
  have heq : q = 1 → (q ^ y - 1) / (y * β) = 0 := fun h1 => by
    rw [h1, Real.one_rpow, sub_self, zero_div]
  refine ⟨⟨fun h => ?_, hgt⟩, ⟨fun h => ?_, hlt⟩⟩
  · rcases lt_trichotomy q 1 with h1 | h1 | h1
    · linarith [hlt h1]
    · linarith [heq h1]
    · exact h1
  · rcases lt_trichotomy q 1 with h1 | h1 | h1
    · exact h1
    · linarith [heq h1]
    · linarith [hgt h1]

/-- Acemoglu, Exercise 15.5, MS p. 605: **the effect of `γ` on growth (15.29)**. With
`γ_L = 1 - γ_H`, `∂g*/∂γ_H > 0` iff `γ (η H/L)^β > 1` and `< 0` iff `γ (η H/L)^β < 1`
(`γ = γ_H/γ_L`, `η = η_H/η_L`), whatever the sign of `σ - 1`: the effect is ambiguous. (The
requested intuition is not formalised.) -/
theorem exercise_15_5 {β ε σ ηL ηH L H ρ θ γH : ℝ} (hβ : 0 < β) (hσ : σ = 1 + (ε - 1) * β)
    (hε : 0 < ε) (hε1 : ε ≠ 1) (hγ0 : 0 < γH) (hγ1 : γH < 1) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ) :
    (0 < deriv (fun γ => bgpGrowth β ε σ (1 - γ) γ ηL ηH L H ρ θ) γH ↔
        1 < γH / (1 - γH) * (ηH * H / (ηL * L)) ^ β) ∧
      (deriv (fun γ => bgpGrowth β ε σ (1 - γ) γ ηL ηH L H ρ θ) γH < 0 ↔
        γH / (1 - γH) * (ηH * H / (ηL * L)) ^ β < 1) := by
  have hγL : 0 < 1 - γH := by linarith
  have hε1' : ε - 1 ≠ 0 := sub_ne_zero.mpr hε1
  set a := (ηH * H) ^ (σ - 1)
  set b := (ηL * L) ^ (σ - 1)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set B := γH ^ ε * a + (1 - γH) ^ ε * b
  have hB : 0 < B := by positivity
  have hB' : HasDerivAt (fun γ => γ ^ ε * a + (1 - γ) ^ ε * b)
      (ε * γH ^ (ε - 1) * a - ε * (1 - γH) ^ (ε - 1) * b) γH := by
    have h1 := (Real.hasDerivAt_rpow_const (p := ε) (Or.inl hγ0.ne')).mul_const a
    have h2 := (((hasDerivAt_id γH).const_sub 1).rpow_const (p := ε)
      (Or.inl hγL.ne')).mul_const b
    refine (h1.add h2).congr_deriv ?_
    simp only [id]
    ring
  have hfull := (((hB'.rpow_const (p := 1 / (σ - 1)) (Or.inl hB.ne')).const_mul β).sub_const
    ρ).div_const θ
  have e : (fun γ => bgpGrowth β ε σ (1 - γ) γ ηL ηH L H ρ θ) =
      fun γ => (β * (γ ^ ε * a + (1 - γ) ^ ε * b) ^ (1 / (σ - 1)) - ρ) / θ := by
    funext γ
    simp only [bgpGrowth, bgpInterest, bgpBracket, a, b]
  rw [e, hfull.deriv]
  set q := γH / (1 - γH) * (ηH * H / (ηL * L)) ^ β
  have hq : 0 < q := by positivity
  have hfac : γH ^ (ε - 1) * a = (1 - γH) ^ (ε - 1) * b * q ^ (ε - 1) := by
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    simp only [a, b, q]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    rw [hσ]
    ring
  have hK : 0 < β * ε * (1 - γH) ^ (ε - 1) * b * B ^ (1 / (σ - 1) - 1) / θ := by positivity
  have hD : β * ((ε * γH ^ (ε - 1) * a - ε * (1 - γH) ^ (ε - 1) * b) * (1 / (σ - 1)) *
        B ^ (1 / (σ - 1) - 1)) / θ =
      (β * ε * (1 - γH) ^ (ε - 1) * b * B ^ (1 / (σ - 1) - 1) / θ) *
        ((q ^ (ε - 1) - 1) / ((ε - 1) * β)) := by
    have hσ1 : σ - 1 = (ε - 1) * β := by rw [hσ]; ring
    rw [show ε * γH ^ (ε - 1) * a = ε * (γH ^ (ε - 1) * a) by ring, hfac, hσ1]
    field_simp
  rw [hD]
  obtain ⟨s1, s2⟩ := directedBaseline_sign_lemma hq hε1' hβ
  rw [mul_pos_iff_of_pos_left hK, s1]
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro h
    exact s2.mp (by
      by_contra hc; push Not at hc
      exact absurd h (not_lt.mpr (mul_nonneg hK.le hc)))
  · intro h
    exact mul_neg_of_pos_of_neg hK (s2.mpr h)

end Exercises


end Acemoglu.DirectedTechnicalChange
