/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDirectedTechnicalChange.DirectedBGP

/-!
# Pareto optimal allocations with directed technical change (Acemoglu §15.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, §15.3.4, MS pp. 584–585, Exercises 15.6 and
15.7.

* CES duality: for prices with `g_1^s c_1^{1-s} + g_2^s c_2^{1-s} = 1`, a CES aggregate is at
  most the value `c_1 y_1 + c_2 y_2`, with equality when `c_f y_f` is proportional to
  `g_f^s c_f^{1-s}`: `directedWelfare_ces_duality`, `directedWelfare_ces_duality_eq`.
* (15.31) corrected: the planner's maximal net output is
  `Y^S = β (1-β)^{-1/β} [γ_L^{ε/σ} (N_L L)^{(σ-1)/σ} + γ_H^{ε/σ} (N_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`,
  attained at the no-markup machines `x^S = (1-β)^{-1/β} p^{1/β} f`: `equation_15_31`
  (Exercise 15.6 `exercise_15_6`). The printed weights `γ_f^ε` are wrong:
  `equation_15_31_printed_false`.
* `Y^S(N_L, N_H) ≤ A^S (N_L/η_L + N_H/η_H)` with `A^S = (1-β)^{-1/β} r*`, with equality at the
  ratio (15.27): `directedWelfare_AK_bound`, `directedWelfare_AK_bound_eq`.
* **Proposition 15.5** `proposition_15_5`: the stationary planner path has the equilibrium ratio
  (15.27), grows at `g^S = ((1-β)^{-1/β} r* - ρ)/θ > g*`, and is catching-up optimal among all
  feasible paths (via AKMM's `ak_optimal`); Exercise 15.7 `exercise_15_7`. The printed `g^S`
  with `(1-γ)^ε`, `γ^ε` (for `γ = γ_H/γ_L`) is wrong: `proposition_15_5_printed_false`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Duality

/-- The term identity behind CES duality: with `w = g^s c^{1-s}`, `S > 0` and `r = (s-1)/s`,
`g y^r = S^r w^{1-r} (c y/S)^r`. -/
theorem directedWelfare_ces_term {g s c y S : ℝ} (hg : 0 < g) (hs : 0 < s) (hc : 0 < c)
    (hy : 0 < y) (hS : 0 < S) :
    g * y ^ ((s - 1) / s) =
      S ^ ((s - 1) / s) * ((g ^ s * c ^ (1 - s)) ^ (1 - (s - 1) / s) *
        (c * y / S) ^ ((s - 1) / s)) := by
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- **CES duality** (Hölder): if `g_1^s c_1^{1-s} + g_2^s c_2^{1-s} = 1` (`s > 0`, `s ≠ 1`), then
`[g_1 y_1^{(s-1)/s} + g_2 y_2^{(s-1)/s}]^{s/(s-1)} ≤ c_1 y_1 + c_2 y_2`. -/
theorem directedWelfare_ces_duality {g1 g2 s c1 c2 y1 y2 : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hs : 0 < s) (hs1 : s ≠ 1) (hc1 : 0 < c1) (hc2 : 0 < c2) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hnum : g1 ^ s * c1 ^ (1 - s) + g2 ^ s * c2 ^ (1 - s) = 1) :
    (g1 * y1 ^ ((s - 1) / s) + g2 * y2 ^ ((s - 1) / s)) ^ (s / (s - 1)) ≤ c1 * y1 + c2 * y2 := by
  set r := (s - 1) / s with hr
  set S := c1 * y1 + c2 * y2
  have hS : 0 < S := by positivity
  set w1 := g1 ^ s * c1 ^ (1 - s)
  set w2 := g2 ^ s * c2 ^ (1 - s)
  have hw1 : 0 < w1 := by positivity
  have hw2 : 0 < w2 := by positivity
  set q1 := c1 * y1 / S
  set q2 := c2 * y2 / S
  have hq1 : 0 < q1 := by positivity
  have hq2 : 0 < q2 := by positivity
  have hq : q1 + q2 = 1 := by simp only [q1, q2, S]; field_simp
  set T := w1 ^ (1 - r) * q1 ^ r + w2 ^ (1 - r) * q2 ^ r
  have hsum : g1 * y1 ^ r + g2 * y2 ^ r = S ^ r * T := by
    rw [directedWelfare_ces_term hg1 hs hc1 hy1 hS, directedWelfare_ces_term hg2 hs hc2 hy2 hS]
    ring
  have hexp : s / (s - 1) = r⁻¹ := by rw [hr, inv_div]
  have hS1 : (S ^ r) ^ r⁻¹ = S := by
    rw [← Real.rpow_mul hS.le, mul_inv_cancel₀, Real.rpow_one]
    rw [hr]; exact div_ne_zero (sub_ne_zero.mpr hs1) hs.ne'
  rw [hsum, hexp]
  have hT : 0 < T := by positivity
  rcases lt_or_gt_of_ne hs1 with hs' | hs'
  · -- `0 < s < 1`: `r < 0`
    have hr0 : r < 0 := div_neg_of_neg_of_pos (by linarith) hs
    have hα : s * (1 - r) = 1 := by rw [hr]; field_simp; ring
    have hT1 : 1 ≤ T := by
      have hA : ∀ w q : ℝ, 0 < w → 0 < q →
          w ≤ s * (w ^ (1 - r) * q ^ r) + (1 - s) * q := by
        intro w q hw hq
        have hAM := Real.geom_mean_le_arith_mean2_weighted (w₁ := s) (w₂ := 1 - s)
          (p₁ := w ^ (1 - r) * q ^ r) (p₂ := q) hs.le (by linarith) (by positivity) hq.le
          (by ring)
        have e : (w ^ (1 - r) * q ^ r) ^ s * q ^ (1 - s) = w := by
          refine directedBaseline_eq_of_log_eq (by positivity) hw ?_
          simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
          have : r * s + (1 - s) = 0 := by rw [hr]; field_simp; ring
          linear_combination (Real.log w) * hα + (Real.log q) * this
        rw [e] at hAM
        exact hAM
      have h1 := hA w1 q1 hw1 hq1
      have h2 := hA w2 q2 hw2 hq2
      have hw : w1 + w2 = 1 := hnum
      nlinarith
    have hle : S ^ r ≤ S ^ r * T := le_mul_of_one_le_right (by positivity) hT1
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (inv_nonpos.mpr hr0.le)
    rwa [hS1] at this
  · -- `s > 1`: `0 < r < 1`
    have hr0 : 0 < r := div_pos (by linarith) hs
    have hr1 : r < 1 := by rw [hr, div_lt_one hs]; linarith
    have hT1 : T ≤ 1 := by
      have hA : ∀ w q : ℝ, 0 < w → 0 < q → w ^ (1 - r) * q ^ r ≤ (1 - r) * w + r * q :=
        fun w q hw hq => Real.geom_mean_le_arith_mean2_weighted (by linarith) hr0.le hw.le hq.le
          (by ring)
      have h1 := hA w1 q1 hw1 hq1
      have h2 := hA w2 q2 hw2 hq2
      have hw : w1 + w2 = 1 := hnum
      simp only [T]
      nlinarith
    have hle : S ^ r * T ≤ S ^ r := mul_le_of_le_one_right (by positivity) hT1
    have := Real.rpow_le_rpow (by positivity) hle (inv_nonneg.mpr hr0.le)
    rwa [hS1] at this

/-- **CES duality, equality case**: if moreover `c_f y_f = k (g_f^s c_f^{1-s})` for a common
`k`, the CES aggregate equals `c_1 y_1 + c_2 y_2`. -/
theorem directedWelfare_ces_duality_eq {g1 g2 s c1 c2 y1 y2 k : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hs : 0 < s) (hs1 : s ≠ 1) (hc1 : 0 < c1) (hc2 : 0 < c2) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hnum : g1 ^ s * c1 ^ (1 - s) + g2 ^ s * c2 ^ (1 - s) = 1)
    (hk1 : c1 * y1 = k * (g1 ^ s * c1 ^ (1 - s))) (hk2 : c2 * y2 = k * (g2 ^ s * c2 ^ (1 - s))) :
    (g1 * y1 ^ ((s - 1) / s) + g2 * y2 ^ ((s - 1) / s)) ^ (s / (s - 1)) = c1 * y1 + c2 * y2 := by
  set r := (s - 1) / s with hr
  set S := c1 * y1 + c2 * y2
  have hS : 0 < S := by positivity
  have hSk : S = k := by simp only [S]; rw [hk1, hk2]; linear_combination k * hnum
  have hk : 0 < k := hSk ▸ hS
  have hsum : g1 * y1 ^ r + g2 * y2 ^ r = S ^ r := by
    rw [directedWelfare_ces_term hg1 hs hc1 hy1 hS, directedWelfare_ces_term hg2 hs hc2 hy2 hS,
      hk1, hk2, hSk]
    have hw1 : 0 < g1 ^ s * c1 ^ (1 - s) := by positivity
    have hw2 : 0 < g2 ^ s * c2 ^ (1 - s) := by positivity
    rw [mul_div_cancel_left₀ _ hk.ne', mul_div_cancel_left₀ _ hk.ne',
      ← Real.rpow_add hw1, ← Real.rpow_add hw2, sub_add_cancel, Real.rpow_one, Real.rpow_one,
      ← mul_add, hnum, mul_one]
  rw [hsum, show s / (s - 1) = r⁻¹ by rw [hr, inv_div], ← Real.rpow_mul hS.le, mul_inv_cancel₀,
    Real.rpow_one]
  rw [hr]; exact div_ne_zero (sub_ne_zero.mpr hs1) hs.ne'

end Duality

section NetOutput

/-- Acemoglu, (15.5)–(15.6), MS p. 571: sector output with `x` units of each of the `N` machine
varieties and factor `f`: `Y_f = N x^{1-β} f^β/(1-β)`. -/
noncomputable def sectorOutput (β N f x : ℝ) : ℝ := 1 / (1 - β) * N * x ^ (1 - β) * f ^ β

/-- Acemoglu, §15.3.4, MS p. 584: the planner's net output `Y - X` with machines `x_L`, `x_H` per
variety, `Y` the CES (15.3) and `X = (1-β)(N_L x_L + N_H x_H)`. -/
noncomputable def plannerNetOutput (β ε γL γH NL NH L H xL xH : ℝ) : ℝ :=
  directedCES γL γH ε 1 1 (sectorOutput β NL L xL) (sectorOutput β NH H xH) -
    (1 - β) * (NL * xL + NH * xH)

/-- Acemoglu, (15.31) corrected, MS p. 584:
`Y^S = β (1-β)^{-1/β} [γ_L^{ε/σ} (N_L L)^{(σ-1)/σ} + γ_H^{ε/σ} (N_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`. -/
noncomputable def plannerYS (β ε σ γL γH NL NH L H : ℝ) : ℝ :=
  β * (1 - β) ^ (-(1 / β)) * (γL ^ (ε / σ) * (NL * L) ^ ((σ - 1) / σ) +
    γH ^ (ε / σ) * (NH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- The one-sector planner problem: `c Y_f(x) - (1-β) N x ≤ N β (c/(1-β))^{1/β} f`, with
equality at `x* = (c/(1-β))^{1/β} f`, where also `c Y_f(x*) = N f (c/(1-β))^{1/β}`. -/
theorem directedWelfare_sector_bound {β c N f x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hN : 0 < N) (hf : 0 < f) (hx : 0 ≤ x) :
    c * sectorOutput β N f x - (1 - β) * (N * x) ≤ N * (β * (c / (1 - β)) ^ (1 / β) * f) ∧
      c * sectorOutput β N f ((c / (1 - β)) ^ (1 / β) * f) =
        N * f * (c / (1 - β)) ^ (1 / β) := by
  have h1β : 0 < 1 - β := by linarith
  set u := (c / (1 - β)) ^ (1 / β)
  have hu : 0 < u := by positivity
  have huβ : u ^ β = c / (1 - β) := by
    simp only [u]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hval : c / (1 - β) * f ^ β * (u * f) ^ (1 - β) = u * f := by
    rw [Real.mul_rpow hu.le hf.le, ← huβ]
    have e1 : u ^ β * u ^ (1 - β) = u := by rw [← Real.rpow_add hu]; simp
    have e2 : f ^ β * f ^ (1 - β) = f := by rw [← Real.rpow_add hf]; simp
    calc u ^ β * f ^ β * (u ^ (1 - β) * f ^ (1 - β))
        = (u ^ β * u ^ (1 - β)) * (f ^ β * f ^ (1 - β)) := by ring
      _ = u * f := by rw [e1, e2]
  have hbound := equation_15_13 (pL := c) (px := 1 - β) (L := f) hc h1β hβ hβ1 hf hx
  have e : ∀ y, c * sectorOutput β N f y = N * (c / (1 - β) * f ^ β * y ^ (1 - β)) := fun y => by
    simp only [sectorOutput]; ring
  refine ⟨?_, ?_⟩
  · rw [e]
    have := mul_le_mul_of_nonneg_left hbound hN.le
    rw [hval] at this
    simp only [u] at this ⊢
    nlinarith
  · rw [e, hval]; ring

/-- The planner's shadow prices `c_f = (γ_f^{ε/σ} (N_f f)^{-1/σ} M^{1/(σ-1)})^β`. -/
noncomputable def plannerPrice (β ε σ γf Nf f M : ℝ) : ℝ :=
  (γf ^ (ε / σ) * (Nf * f) ^ (-σ⁻¹) * M ^ (1 / (σ - 1))) ^ β

theorem directedWelfare_price_share {β ε σ γf Nf f M : ℝ}
    (hσ : σ = 1 + (ε - 1) * β) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγ : 0 < γf) (hN : 0 < Nf)
    (hf : 0 < f) (hM : 0 < M) :
    γf ^ ε * plannerPrice β ε σ γf Nf f M ^ (1 - ε) =
      γf ^ (ε / σ) * (Nf * f) ^ ((σ - 1) / σ) / M := by
  unfold plannerPrice
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  have hs1 : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  have hb : β * (1 - ε) = 1 - σ := by rw [hσ]; ring
  field_simp
  linear_combination (ε * Real.log γf * (σ - 1) - (Real.log Nf + Real.log f) * (σ - 1)
    + σ * Real.log M) * hb

theorem directedWelfare_price_value {β ε σ γf Nf f M : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hγ : 0 < γf) (hN : 0 < Nf) (hf : 0 < f) (hM : 0 < M) :
    (plannerPrice β ε σ γf Nf f M / (1 - β)) ^ (1 / β) * (Nf * f) =
      (1 - β) ^ (-(1 / β)) * (γf ^ (ε / σ) * (Nf * f) ^ ((σ - 1) / σ)) * M ^ (1 / (σ - 1)) := by
  have h1β : 0 < 1 - β := by linarith
  unfold plannerPrice
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.31) and Exercise 15.6, MS p. 584 (corrected): **the planner's net output**.
For all positive machine levels `x_L, x_H` (per variety), net output `Y - X` is at most
`Y^S = β (1-β)^{-1/β} [γ_L^{ε/σ} (N_L L)^{(σ-1)/σ} + γ_H^{ε/σ} (N_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`, and
`Y^S` is attained (at the no-markup machines `x_f = (c_f/(1-β))^{1/β} f`, `c_f` the planner's
shadow prices). Proof: CES duality at the shadow prices plus the one-sector problems. -/
theorem equation_15_31 {β ε σ γL γH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hε1 : ε ≠ 1) (hσ : σ = 1 + (ε - 1) * β) (hγL : 0 < γL) (hγH : 0 < γH) (hNL : 0 < NL)
    (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (∀ xL xH, 0 < xL → 0 < xH →
      plannerNetOutput β ε γL γH NL NH L H xL xH ≤ plannerYS β ε σ γL γH NL NH L H) ∧
    ∃ xL xH, 0 < xL ∧ 0 < xH ∧
      plannerNetOutput β ε γL γH NL NH L H xL xH = plannerYS β ε σ γL γH NL NH L H := by
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  have h1β : 0 < 1 - β := by linarith
  set ρ' := (σ - 1) / σ
  set aL := γL ^ (ε / σ) * (NL * L) ^ ρ'
  set aH := γH ^ (ε / σ) * (NH * H) ^ ρ'
  have haL : 0 < aL := by positivity
  have haH : 0 < aH := by positivity
  set M := aL + aH
  have hM : 0 < M := by positivity
  set cL := plannerPrice β ε σ γL NL L M
  set cH := plannerPrice β ε σ γH NH H M
  have hcL : 0 < cL := by simp only [cL, plannerPrice]; positivity
  have hcH : 0 < cH := by simp only [cH, plannerPrice]; positivity
  have hsL := directedWelfare_price_share (β := β) hσ hσ0 hσ1 hγL hNL hL hM
  have hsH := directedWelfare_price_share (β := β) hσ hσ0 hσ1 hγH hNH hH hM
  have hnum : γL ^ ε * cL ^ (1 - ε) + γH ^ ε * cH ^ (1 - ε) = 1 := by
    rw [hsL, hsH, ← add_div, div_eq_one_iff_eq hM.ne']
  set κ := (1 - β) ^ (-(1 / β))
  have hvL := directedWelfare_price_value (ε := ε) hβ hβ1 hσ0 hγL hNL hL hM
  have hvH := directedWelfare_price_value (ε := ε) hβ hβ1 hσ0 hγH hNH hH hM
  set uL := (cL / (1 - β)) ^ (1 / β)
  set uH := (cH / (1 - β)) ^ (1 / β)
  have huL : 0 < uL := by positivity
  have huH : 0 < uH := by positivity
  have hMpow : M * M ^ (1 / (σ - 1)) = M ^ (σ / (σ - 1)) := by
    rw [← Real.rpow_one_add' hM.le]
    · congr 1; field_simp [sub_ne_zero.mpr hσ1]; ring
    · have : (1 : ℝ) + 1 / (σ - 1) = σ / (σ - 1) := by field_simp [sub_ne_zero.mpr hσ1]; ring
      rw [this]; exact div_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1)
  have hYS : NL * (β * uL * L) + NH * (β * uH * H) = plannerYS β ε σ γL γH NL NH L H := by
    have e : NL * (β * uL * L) + NH * (β * uH * H) =
        β * (uL * (NL * L) + uH * (NH * H)) := by ring
    rw [e, hvL, hvH]
    simp only [plannerYS]
    rw [← hMpow]
    simp only [M, aL, aH, ρ']
    ring
  have hces : ∀ yL yH, directedCES γL γH ε 1 1 yL yH =
      (γL * yL ^ ((ε - 1) / ε) + γH * yH ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) := fun yL yH => by
    simp [directedCES]
  refine ⟨fun xL xH hxL hxH => ?_, ?_⟩
  · have hYL : 0 < sectorOutput β NL L xL := by unfold sectorOutput; positivity
    have hYH : 0 < sectorOutput β NH H xH := by unfold sectorOutput; positivity
    have hdual := directedWelfare_ces_duality hγL hγH hε hε1 hcL hcH hYL hYH hnum
    have hbL := (directedWelfare_sector_bound (N := NL) (f := L) hβ hβ1 hcL hNL hL hxL.le).1
    have hbH := (directedWelfare_sector_bound (N := NH) (f := H) hβ hβ1 hcH hNH hH hxH.le).1
    rw [← hYS]
    simp only [plannerNetOutput, hces]
    nlinarith
  · refine ⟨uL * L, uH * H, by positivity, by positivity, ?_⟩
    have hxL := (directedWelfare_sector_bound (N := NL) (f := L) hβ hβ1 hcL hNL hL
      (by positivity : (0 : ℝ) ≤ uL * L)).2
    have hxH := (directedWelfare_sector_bound (N := NH) (f := H) hβ hβ1 hcH hNH hH
      (by positivity : (0 : ℝ) ≤ uH * H)).2
    have hYL : 0 < sectorOutput β NL L (uL * L) := by unfold sectorOutput; positivity
    have hYH : 0 < sectorOutput β NH H (uH * H) := by unfold sectorOutput; positivity
    set k := κ * M ^ (σ / (σ - 1))
    have hMk : M ^ (σ / (σ - 1)) / M = M ^ (1 / (σ - 1)) := by
      rw [← hMpow]; field_simp
    have hk1 : cL * sectorOutput β NL L (uL * L) = k * (γL ^ ε * cL ^ (1 - ε)) := by
      rw [hxL, hsL, show NL * L * uL = uL * (NL * L) by ring, hvL, ← hMk]
      simp only [k, κ]
      field_simp
    have hk2 : cH * sectorOutput β NH H (uH * H) = k * (γH ^ ε * cH ^ (1 - ε)) := by
      rw [hxH, hsH, show NH * H * uH = uH * (NH * H) by ring, hvH, ← hMk]
      simp only [k, κ]
      field_simp
    have heq := directedWelfare_ces_duality_eq hγL hγH hε hε1 hcL hcH hYL hYH hnum hk1 hk2
    rw [← hYS]
    simp only [plannerNetOutput, hces]
    rw [heq, hxL, hxH]
    ring


/-- Acemoglu, Exercise 15.6, MS p. 605: derive (15.31) (corrected weights `γ_f^{ε/σ}`). -/
theorem exercise_15_6 {β ε σ γL γH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hε1 : ε ≠ 1) (hσ : σ = 1 + (ε - 1) * β) (hγL : 0 < γL) (hγH : 0 < γH) (hNL : 0 < NL)
    (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (∀ xL xH, 0 < xL → 0 < xH →
      plannerNetOutput β ε γL γH NL NH L H xL xH ≤ plannerYS β ε σ γL γH NL NH L H) ∧
    ∃ xL xH, 0 < xL ∧ 0 < xH ∧
      plannerNetOutput β ε γL γH NL NH L H xL xH = plannerYS β ε σ γL γH NL NH L H :=
  equation_15_31 hβ hβ1 hε hε1 hσ hγL hγH hNL hNH hL hH

/-- Acemoglu, (15.31), MS p. 584: the printed weights `γ_f^ε` (instead of `γ_f^{ε/σ}`) are wrong:
with `β = 1/2`, `ε = 2` (so `σ = 3/2`), `γ_L = γ_H = 1/2` and `N_L = N_H = L = H = 1`, the
planner attains a net output above the printed value. -/
theorem equation_15_31_printed_false :
    ¬ ∀ β ε σ γL γH NL NH L H : ℝ, 0 < β → β < 1 → 0 < ε → ε ≠ 1 → σ = 1 + (ε - 1) * β →
      0 < γL → 0 < γH → γL + γH = 1 → 0 < NL → 0 < NH → 0 < L → 0 < H →
      ∀ xL xH, 0 < xL → 0 < xH → plannerNetOutput β ε γL γH NL NH L H xL xH ≤
        β * (1 - β) ^ (-(1 / β)) * (γL ^ ε * (NL * L) ^ ((σ - 1) / σ) +
          γH ^ ε * (NH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)) := by
  intro h
  have hσ : (3 / 2 : ℝ) = 1 + (2 - 1) * (1 / 2) := by norm_num
  obtain ⟨-, xL, xH, hxL, hxH, heq⟩ := equation_15_31 (β := 1 / 2) (ε := 2) (σ := 3 / 2)
    (γL := 1 / 2) (γH := 1 / 2) (NL := 1) (NH := 1) (L := 1) (H := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num) one_pos one_pos
    one_pos one_pos
  have hle := h (1 / 2) 2 (3 / 2) (1 / 2) (1 / 2) 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
    one_pos one_pos xL xH hxL hxH
  rw [heq] at hle
  simp only [plannerYS] at hle
  have hlt : (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) / (3 / 2)) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (1 / 2) ^ (2 : ℝ) := by positivity
  have hbr : (1 / 2 : ℝ) ^ (2 : ℝ) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) +
      (1 / 2) ^ (2 : ℝ) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) <
      (1 / 2 : ℝ) ^ ((2 : ℝ) / (3 / 2)) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) +
      (1 / 2) ^ ((2 : ℝ) / (3 / 2)) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) := by
    simp only [mul_one]; linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hbr (show (0 : ℝ) < 3 / 2 / (3 / 2 - 1) by
    norm_num)
  have hc : (0 : ℝ) < 1 / 2 * (1 - 1 / 2 : ℝ) ^ (-(1 / (1 / 2 : ℝ))) := by positivity
  have := mul_lt_mul_of_pos_left hpow hc
  linarith

end NetOutput

section Planner

/-- Acemoglu, MS p. 585: **the AK bound**. `Y^S(N_L, N_H) ≤ (1-β)^{-1/β} r* (N_L/η_L + N_H/η_H)`,
CES duality for the aggregate with elasticity `σ` (weights `γ_f^{ε/σ}`) at prices
`B^{1/(σ-1)}/(η_f f)`. -/
theorem directedWelfare_AK_bound {β ε σ γL γH ηL ηH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    plannerYS β ε σ γL γH NL NH L H ≤
      (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH) := by
  have h1β : 0 < 1 - β := by linarith
  set B := bgpBracket ε σ γL γH ηL ηH L H
  have hB : 0 < B := bgpBracket_pos hγL hγH hηL hηH hL hH
  have hw : ∀ γf ηf f : ℝ, 0 < γf → 0 < ηf → 0 < f →
      (γf ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηf * f)) ^ (1 - σ) =
        γf ^ ε * (ηf * f) ^ (σ - 1) / B := fun γf ηf f hγ hη hf => by
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    field_simp
    ring
  have hnum : (γL ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηL * L)) ^ (1 - σ) +
      (γH ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηH * H)) ^ (1 - σ) = 1 := by
    rw [hw γL ηL L hγL hηL hL, hw γH ηH H hγH hηH hH, ← add_div, div_eq_one_iff_eq hB.ne']
    simp only [B, bgpBracket]; ring
  have hd := directedWelfare_ces_duality (g1 := γL ^ (ε / σ)) (g2 := γH ^ (ε / σ))
    (y1 := NL * L) (y2 := NH * H) (by positivity) (by positivity) hσ0 hσ1 (by positivity)
    (by positivity) (by positivity) (by positivity) hnum
  have hk : 0 < β * (1 - β) ^ (-(1 / β)) := by positivity
  have := mul_le_mul_of_nonneg_left hd hk.le
  simp only [plannerYS, bgpInterest]
  calc β * (1 - β) ^ (-(1 / β)) * (γL ^ (ε / σ) * (NL * L) ^ ((σ - 1) / σ) +
        γH ^ (ε / σ) * (NH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))
      ≤ β * (1 - β) ^ (-(1 / β)) * (B ^ (1 / (σ - 1)) / (ηL * L) * (NL * L) +
        B ^ (1 / (σ - 1)) / (ηH * H) * (NH * H)) := this
    _ = _ := by field_simp; rfl

/-- Acemoglu, MS p. 585: the AK bound holds with equality at the technology ratio (15.27). -/
theorem directedWelfare_AK_bound_eq {β ε σ γL γH ηL ηH NL NH L H : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H)
    (hratio : NH / NL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) :
    plannerYS β ε σ γL γH NL NH L H =
      (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH) := by
  have h1β : 0 < 1 - β := by linarith
  set B := bgpBracket ε σ γL γH ηL ηH L H
  have hB : 0 < B := bgpBracket_pos hγL hγH hηL hηH hL hH
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  have hw : ∀ γf ηf f : ℝ, 0 < γf → 0 < ηf → 0 < f →
      (γf ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηf * f)) ^ (1 - σ) =
        γf ^ ε * (ηf * f) ^ (σ - 1) / B := fun γf ηf f hγ hη hf => by
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    field_simp
    ring
  have hnum : (γL ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηL * L)) ^ (1 - σ) +
      (γH ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηH * H)) ^ (1 - σ) = 1 := by
    rw [hw γL ηL L hγL hηL hL, hw γH ηH H hγH hηH hH, ← add_div, div_eq_one_iff_eq hB.ne']
    simp only [B, bgpBracket]; ring
  set k := B ^ (1 / (σ - 1)) * B * NL / (ηL * (γL ^ ε * (ηL * L) ^ (σ - 1)))
  have hk1 : B ^ (1 / (σ - 1)) / (ηL * L) * (NL * L) =
      k * ((γL ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηL * L)) ^ (1 - σ)) := by
    rw [hw γL ηL L hγL hηL hL]
    simp only [k]
    field_simp
  have hNH' : NH = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * NL := by
    rw [← hratio]; field_simp
  have hk2 : B ^ (1 / (σ - 1)) / (ηH * H) * (NH * H) =
      k * ((γH ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηH * H)) ^ (1 - σ)) := by
    rw [hw γH ηH H hγH hηH hH]
    simp only [k]
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    rw [hNH']
    simp only [bgpTechRatio]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  have hd := directedWelfare_ces_duality_eq (g1 := γL ^ (ε / σ)) (g2 := γH ^ (ε / σ))
    (y1 := NL * L) (y2 := NH * H) (by positivity) (by positivity) hσ0 hσ1 (by positivity)
    (by positivity) (by positivity) (by positivity) hnum hk1 hk2
  simp only [plannerYS, bgpInterest]
  rw [hd]
  field_simp
  rfl

/-- Acemoglu, Proposition 15.5, MS p. 585: the planner's stationary growth rate
`g^S = ((1-β)^{-1/β} r* - ρ)/θ`. -/
noncomputable def plannerGrowth (β ε σ γL γH ηL ηH L H ρ θ : ℝ) : ℝ :=
  ((1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H - ρ) / θ

/-- Acemoglu, Proposition 15.5, MS p. 585: `g^S > g*`, since `(1-β)^{-1/β} > 1`. -/
theorem directedWelfare_growth_gt {β ε σ γL γH ηL ηH L H ρ θ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H)
    (hθ : 0 < θ) :
    bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < plannerGrowth β ε σ γL γH ηL ηH L H ρ θ := by
  have hr := bgpInterest_pos (ε := ε) (σ := σ) hβ hγL hγH hηL hηH hL hH
  have h1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith)
      (by have := one_div_pos.mpr hβ; linarith)
  unfold bgpGrowth plannerGrowth
  rw [div_lt_div_iff_of_pos_right hθ]
  nlinarith

/-- Acemoglu, **Proposition 15.5** and Exercise 15.7, MS p. 585. Let
`A^S = (1-β)^{-1/β} r*` and suppose `(1-θ) A^S < ρ` (boundedness) and `u` concave with
`u'(c) = c^{-θ}`. From `N_L(0) = n_L`, `N_H(0) = (N_H/N_L)* n_L` (the equilibrium ratio (15.27)):
(1) the stationary path `N_f(t) = N_f(0) e^{g^S t}`, `Z = g^S K`, `C = (A^S - g^S) K` with
`K = N_L/η_L + N_H/η_H` is feasible: `C = Y^S(N_L, N_H) - Z_L - Z_H`; (2) it is catching-up optimal
against every feasible path (`Ṅ_f = η_f Z_f`, `Z_f ≥ 0` continuous, `C = Y^S - Z_L - Z_H > 0`
continuous); (3) `g^S > g*`. The proof reduces the planner's problem to an AK model in `K`
(`directedWelfare_AK_bound`) and applies AKMM's `ak_optimal`. -/
theorem proposition_15_5 {β ε σ γL γH ηL ηH L H ρ θ nL : ℝ} {u : ℝ → ℝ}
    {NL' NH' ZL' ZH' C' : ℝ → ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (hε1 : ε ≠ 1)
    (hσ : σ = 1 + (ε - 1) * β) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ) (hnL : 0 < nL)
    (hbound : (1 - θ) * ((1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hpath : ∀ t, 0 ≤ t → 0 < NL' t ∧ 0 < NH' t ∧ 0 ≤ ZL' t ∧ 0 ≤ ZH' t ∧
      HasDerivAt NL' (ηL * ZL' t) t ∧ HasDerivAt NH' (ηH * ZH' t) t ∧
      C' t = plannerYS β ε σ γL γH (NL' t) (NH' t) L H - ZL' t - ZH' t ∧ 0 < C' t)
    (hZL : ContinuousOn ZL' (Ici 0)) (hZH : ContinuousOn ZH' (Ici 0))
    (hC : ContinuousOn C' (Ici 0)) (h0L : NL' 0 = nL)
    (h0H : NH' 0 = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL) :
    let A := (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H
    let g := plannerGrowth β ε σ γL γH ηL ηH L H ρ θ
    let K0 := nL / ηL + bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL / ηH
    (∀ t, (A - g) * (K0 * Real.exp (g * t)) =
      plannerYS β ε σ γL γH (nL * Real.exp (g * t))
        (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL * Real.exp (g * t)) L H -
        g * (nL * Real.exp (g * t)) / ηL -
        g * (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL * Real.exp (g * t)) / ηH) ∧
    (∀ ε' > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u ((A - g) * (K0 * Real.exp (g * t)))) + ε') ∧
    bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < g := by
  intro A g K0
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  set Ns := bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H
  have hNs : 0 < Ns := bgpTechRatio_pos (div_pos hηH hηL) (div_pos hγH hγL) hL hH
  have hK0 : 0 < K0 := by positivity
  refine ⟨fun t => ?_, fun ε' hε' => ?_, directedWelfare_growth_gt hβ hβ1 hγL hγH hηL hηH hL hH hθ⟩
  · have he := Real.exp_pos (g * t)
    rw [directedWelfare_AK_bound_eq hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH (by positivity)
      (by positivity) hL hH (by field_simp; rfl)]
    simp only [A, K0]
    ring
  · -- the AK reduction
    set k' : ℝ → ℝ := fun t => NL' t / ηL + NH' t / ηH
    set c'' : ℝ → ℝ := fun t => A * k' t - (ZL' t + ZH' t)
    have hkd : ∀ t, 0 ≤ t → HasDerivAt k' ((A - 0 - 0) * k' t - c'' t) t := by
      intro t ht
      obtain ⟨-, -, -, -, hdL, hdH, -⟩ := hpath t ht
      refine ((hdL.div_const ηL).add (hdH.div_const ηH)).congr_deriv ?_
      simp only [c'']
      field_simp
      ring
    have hCle : ∀ t, 0 ≤ t → C' t ≤ c'' t := by
      intro t ht
      obtain ⟨h1, h2, -, -, -, -, hCt, -⟩ := hpath t ht
      have := directedWelfare_AK_bound (ε := ε) hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH h1 h2 hL hH
      simp only [c'', k', A]
      rw [hCt]
      linarith
    have hcpos : ∀ t, 0 ≤ t → 0 < c'' t := fun t ht =>
      lt_of_lt_of_le (hpath t ht).2.2.2.2.2.2.2 (hCle t ht)
    have hkc : ContinuousOn k' (Ici 0) := fun t ht =>
      ((hkd t ht).continuousAt).continuousWithinAt
    have hcc : ContinuousOn c'' (Ici 0) :=
      (continuousOn_const.mul hkc).sub (hZL.add hZH)
    have hbd : A - 0 - ρ < θ * (A - 0 - 0) := by simp only [sub_zero]; linarith
    have hak := AKMM.Growth.ak_optimal (A := A) (δ := 0) (n := 0) (k0 := K0) (k' := k')
      (c' := c'') hθ hK0 hbd hconc hu (fun t ht => by
        obtain ⟨h1, h2, -⟩ := hpath t ht; simp only [k']; positivity)
      hcpos hcc hkd (by simp only [k', K0]; rw [h0L, h0H]) ε' hε'
    have hg : AKMM.Growth.akG A 0 ρ θ = g := by
      simp only [AKMM.Growth.akG, g, plannerGrowth, A, sub_zero]
    simp only [hg, sub_zero, neg_mul] at hak
    have humono : MonotoneOn u (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun y hy => (hu y hy).continuousAt.continuousWithinAt) (fun y hy => ?_)
        (fun y hy => ?_)
      · rw [interior_Ioi] at hy
        exact (hu y hy).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi] at hy
        rw [(hu y hy).deriv]; exact (Real.rpow_pos_of_pos hy _).le
    have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
    filter_upwards [hak, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    refine le_trans ?_ (by simpa [neg_mul] using hT)
    have hint : ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) → (∀ t, 0 ≤ t → 0 < f t) →
        IntervalIntegrable (fun t => Real.exp (-(ρ * t)) * u (f t)) MeasureTheory.volume 0 T := by
      intro f hf hfpos
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT0]
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine hucont.comp (hf.mono Set.Icc_subset_Ici_self) ?_
      intro t ht; exact hfpos t ht.1
    refine intervalIntegral.integral_mono_on hT0
      (by simpa [neg_mul] using hint C' hC (fun t ht => (hpath t ht).2.2.2.2.2.2.2))
      (hint c'' hcc hcpos) ?_
    intro t ht
    have h1 := (hpath t ht.1).2.2.2.2.2.2.2
    simp only [neg_mul]
    exact mul_le_mul_of_nonneg_left (humono h1 (hcpos t ht.1) (hCle t ht.1))
      (Real.exp_pos _).le

/-- Acemoglu, Exercise 15.7, MS p. 605: prove Proposition 15.5 (see `proposition_15_5`). The
hinted costate ratio `μ_H/μ_L = η_L/η_H` corresponds to the AK reduction in
`K = N_L/η_L + N_H/η_H`: one unit of output buys `η_f` units of `N_f`, so the two technologies
have the same shadow value per unit of research spending exactly at the ratio (15.27), where
the AK bound binds. -/
theorem exercise_15_7 {β ε σ γL γH ηL ηH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    plannerYS β ε σ γL γH NL NH L H ≤
        (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH) ∧
      (NH / NL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H →
        plannerYS β ε σ γL γH NL NH L H =
          (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH)) :=
  ⟨directedWelfare_AK_bound hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH hNL hNH hL hH,
    directedWelfare_AK_bound_eq hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH hNL hNH hL hH⟩

/-- Acemoglu, Proposition 15.5, MS p. 585: the printed growth rate, with `(1-γ)^ε` on `η_H H` and
`γ^ε` on `η_L L` for the chapter's `γ = γ_H/γ_L`, is wrong: with `β = 1/2`, `ε = 2`,
`γ_L = γ_H = 1/2` (so `γ = 1`), `η_f = L = H = 1`, `ρ = 0`, `θ = 1` the printed rate is `2` while
the planner's rate is `1/2`. -/
theorem proposition_15_5_printed_false :
    ¬ ∀ β ε σ γL γH ηL ηH L H ρ θ : ℝ, 0 < β → β < 1 → 0 < ε → ε ≠ 1 →
      σ = 1 + (ε - 1) * β → 0 < γL → 0 < γH → γL + γH = 1 → 0 < ηL → 0 < ηH → 0 < L → 0 < H →
      0 < θ → plannerGrowth β ε σ γL γH ηL ηH L H ρ θ =
        ((1 - β) ^ (-(1 / β)) * β * ((1 - γH / γL) ^ ε * (ηH * H) ^ (σ - 1) +
          (γH / γL) ^ ε * (ηL * L) ^ (σ - 1)) ^ (1 / (σ - 1)) - ρ) / θ := by
  intro h
  have h1 := h (1 / 2) 2 (3 / 2) (1 / 2) (1 / 2) 1 1 1 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    one_pos one_pos one_pos one_pos
  simp only [plannerGrowth, bgpInterest, bgpBracket] at h1
  norm_num [Real.rpow_two] at h1

end Planner


end Acemoglu.DirectedTechnicalChange
