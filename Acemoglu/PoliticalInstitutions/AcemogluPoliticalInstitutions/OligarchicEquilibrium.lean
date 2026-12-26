/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.EliteCompetition

/-!
# The oligarchic equilibrium (Acemoglu, §23.3.3)

Acemoglu, *Introduction to Modern Economic Growth*, §23.3.3, MS pp. 1047–1049, and Exercises
23.8 and 23.10 (MS pp. 1091–1092). The model of Acemoglu (2008): entrepreneurs of skill
`A^H > A^L` with Markov skill persistence `σ^H, σ^L`, firm size `L̄`, entry barriers `b`, taxes
`τ ≤ τ̂`. In oligarchy the current entrepreneurs vote over policy.

The per-worker gross profit at the production date is the Chapter 22 net revenue
`elite_netRev α β A τ` (`= (1 − α)α⁻¹β^{α/(1−α)}(1 − τ)^{1/(1−α)}A`, the corrected (23.10); with
`τ = 0`, `oligDemoc_netRev_zero`).

* Condition 23.1 (`oligDemoc_cond231`): high-skill elites always prefer `τ = 0`; low-skill elites
  prefer `τ = 0` whenever `μ ≤ 1/2`, and Condition 23.1 is exactly the condition for this at
  `μ = 1/2`; so the elite majority always chooses `τ = 0` (`condition_23_1`, `condition_23_1_iff`,
  `oligDemoc_tax_zero_iff`). The text's "both groups prefer zero taxes" fails for `μ > 1/2`
  (`condition_23_1_printed_false`).
* Values with zero wages (23.26)–(23.27): the Bellman system (with the stay/leave `max`) has the
  unique solution `Ṽ^H, Ṽ^L` (`equation_23_26_27`, `oligDemoc_bellman_iff`); workers' values are
  zero (`oligDemoc_workers_zero`, `oligDemoc_workers_unique`); values fall with a stationary wage,
  so both elite groups want the lowest wage (`oligDemoc_value_wage`,
  `oligDemoc_value_wage_strictAnti`).
* Barriers (23.25), (23.28): the threshold wage `w^H` is zero iff `b ≥ b^E = Ṽ^H/L̄`
  (`equation_23_25`, `equation_23_28`); the printed (23.25) threshold is `β` times too small in its
  first term and leaves entry strictly profitable (`equation_23_25_printed_false`); the printed
  (23.28) is `L̄ b^E` (sufficient, not the threshold: `equation_23_28_printed_false`). The
  equilibrium is sclerotic, `w^H = 0 < w^L` (`oligDemoc_sclerotic`).
* (23.20), (23.29)–(23.30): `μ(t) − M = (σ^H − σ^L)^t(μ(0) − M)` (`oligDemoc_mu_eq`), output
  (23.29) (`equation_23_29`), its limit (`equation_23_30`), monotonicity
  (`oligDemoc_YE_mu_antitone`, `oligDemoc_YE_mu_strictAnti`).
* Proposition 23.5 / Exercise 23.8 (`proposition_23_5`); the barrier is not unique
  (`proposition_23_5_barrier_not_unique`); "output decreasing" needs `σ^H ≥ σ^L`
  (`proposition_23_5_printed_false`).
* Exercise 23.10 (partial): without Condition 23.1 a low-skill elite majority taxes at `τ̂`
  (`exercise_23_10_tax`), and in such a period oligarchic output is below democratic output
  (`exercise_23_10_output`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology Acemoglu.PoliticalEconomy

section OligDemocProfits

/-- The coefficient `(1 − α)α⁻¹β^{α/(1−α)}` of (23.26)–(23.28). -/
noncomputable def oligDemoc_coef (α β : ℝ) : ℝ := (1 - α) / α * β ^ (α / (1 - α))

theorem oligDemoc_coef_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    0 < oligDemoc_coef α β := by
  unfold oligDemoc_coef
  have : 0 < 1 - α := by linarith
  positivity

/-- Acemoglu (23.10) corrected, MS p. 1040: with `τ = 0` and `w = 0` the per-worker gross profit
is `(1 − α)α⁻¹β^{α/(1−α)}A`. -/
theorem oligDemoc_netRev_zero {α β A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) : elite_netRev α β A 0 = oligDemoc_coef α β * A := by
  rw [elite_netRev_eq' hα0 hα1 hβ hA zero_le_one, sub_zero, Real.one_rpow]
  unfold oligDemoc_coef
  ring

end OligDemocProfits

section OligDemocTaxes

/-- Payoff, at the tax stage, of an elite entrepreneur of skill `A_z` from the tax `τ` when
investment is sunk: own after-tax output `(1 − τ)y L̄ A_z` plus the per capita transfer
`τ y(μA^H + (1 − μ)A^L)` (the mass of entrepreneurs is `1/L̄`, each producing `y L̄ A`). -/
noncomputable def oligDemoc_taxPayoff (y Lbar AH AL μ Az τ : ℝ) : ℝ :=
  (1 - τ) * y * Lbar * Az + τ * y * (μ * AH + (1 - μ) * AL)

/-- Acemoglu, Condition 23.1, MS p. 1047: `L̄ ≥ A^H/(2A^L) + 1/2`. -/
def oligDemoc_cond231 (Lbar AH AL : ℝ) : Prop := 1 / 2 * (AH / AL) + 1 / 2 ≤ Lbar

/-- An elite of skill `A_z` (weakly) prefers `τ = 0` to every `τ ∈ [0, τ̂]` iff the average
productivity `μA^H + (1 − μ)A^L` is at most `L̄ A_z`. -/
theorem oligDemoc_tax_zero_iff {y Lbar AH AL μ Az τh : ℝ} (hy : 0 < y) (hτh : 0 < τh) :
    (∀ τ ∈ Icc 0 τh, oligDemoc_taxPayoff y Lbar AH AL μ Az τ ≤
      oligDemoc_taxPayoff y Lbar AH AL μ Az 0) ↔ μ * AH + (1 - μ) * AL ≤ Lbar * Az := by
  have key : ∀ τ, oligDemoc_taxPayoff y Lbar AH AL μ Az τ -
      oligDemoc_taxPayoff y Lbar AH AL μ Az 0 = τ * y * (μ * AH + (1 - μ) * AL - Lbar * Az) := by
    intro τ; unfold oligDemoc_taxPayoff; ring
  constructor
  · intro h
    have h1 := h τh ⟨hτh.le, le_rfl⟩
    have h2 := key τh
    by_contra hc
    push Not at hc
    have : 0 < τh * y * (μ * AH + (1 - μ) * AL - Lbar * Az) :=
      mul_pos (mul_pos hτh hy) (by linarith)
    linarith
  · intro h τ hτ
    have h2 := key τ
    have : τ * y * (μ * AH + (1 - μ) * AL - Lbar * Az) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ.1 hy.le) (by linarith)
    linarith

/-- Acemoglu, Condition 23.1, MS p. 1047: with `L̄ ≥ 1` a high-skill elite always prefers `τ = 0`;
under Condition 23.1 a low-skill elite prefers `τ = 0` whenever `μ ≤ 1/2`. Hence the elite
majority (high-skill if `μ ≥ 1/2`, low-skill if `μ ≤ 1/2`) chooses `τ = 0`. -/
theorem condition_23_1 {y Lbar AH AL μ τh : ℝ} (hy : 0 < y) (hτh : 0 < τh) (hAL : 0 < AL)
    (hA : AL < AH) (hL : 1 ≤ Lbar) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hcond : oligDemoc_cond231 Lbar AH AL) :
    (∀ τ ∈ Icc 0 τh, oligDemoc_taxPayoff y Lbar AH AL μ AH τ ≤
      oligDemoc_taxPayoff y Lbar AH AL μ AH 0) ∧
    (μ ≤ 1 / 2 → ∀ τ ∈ Icc 0 τh, oligDemoc_taxPayoff y Lbar AH AL μ AL τ ≤
      oligDemoc_taxPayoff y Lbar AH AL μ AL 0) := by
  refine ⟨(oligDemoc_tax_zero_iff hy hτh).2 ?_, fun hμ2 => (oligDemoc_tax_zero_iff hy hτh).2 ?_⟩
  · nlinarith [hμ.1, hμ.2]
  · unfold oligDemoc_cond231 at hcond
    have h1 : 1 / 2 * AH + 1 / 2 * AL ≤ Lbar * AL := by
      have := mul_le_mul_of_nonneg_right hcond hAL.le
      have e : (1 / 2 * (AH / AL) + 1 / 2) * AL = 1 / 2 * AH + 1 / 2 * AL := by
        field_simp
      linarith
    nlinarith [hμ.1]

/-- Condition 23.1 is exactly the condition that a low-skill elite prefers `τ = 0` when
`μ = 1/2`. -/
theorem condition_23_1_iff {y Lbar AH AL τh : ℝ} (hy : 0 < y) (hτh : 0 < τh) (hAL : 0 < AL) :
    (∀ τ ∈ Icc 0 τh, oligDemoc_taxPayoff y Lbar AH AL (1 / 2) AL τ ≤
      oligDemoc_taxPayoff y Lbar AH AL (1 / 2) AL 0) ↔ oligDemoc_cond231 Lbar AH AL := by
  rw [oligDemoc_tax_zero_iff hy hτh]
  unfold oligDemoc_cond231
  rw [← div_le_iff₀ hAL]
  have e : (1 / 2 * AH + (1 - 1 / 2) * AL) / AL = 1 / 2 * (AH / AL) + 1 / 2 := by
    field_simp; ring
  rw [e]

/-- Acemoglu, MS p. 1047: the claim that under Condition 23.1 *both* high- and low-skill
entrepreneurs prefer zero taxes is false when `μ > 1/2`: with `L̄ = 5/2`, `A^H = 4`, `A^L = 1`
(Condition 23.1 holds with equality) and `μ = 1`, a low-skill elite strictly gains from `τ̂`. -/
theorem condition_23_1_printed_false :
    ¬ (∀ (y Lbar AH AL μ τh : ℝ), 0 < y → 0 < τh → 0 < AL → AL < AH → 2 < Lbar →
      μ ∈ Icc (0 : ℝ) 1 → oligDemoc_cond231 Lbar AH AL →
      ∀ τ ∈ Icc 0 τh, oligDemoc_taxPayoff y Lbar AH AL μ AL τ ≤
        oligDemoc_taxPayoff y Lbar AH AL μ AL 0) := by
  intro h
  have := h 1 (5 / 2) 4 1 1 (1 / 2) one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    ⟨zero_le_one, le_rfl⟩ (by unfold oligDemoc_cond231; norm_num) (1 / 2) ⟨by norm_num, le_rfl⟩
  unfold oligDemoc_taxPayoff at this
  norm_num at this

end OligDemocTaxes

section OligDemocValues

/-- Acemoglu (23.26), MS p. 1048: value of a low-skill entrepreneur in oligarchy. -/
noncomputable def oligDemoc_VL (α β σH σL AH AL Lbar : ℝ) : ℝ :=
  1 / (1 - β) * (((1 - β * σH) * AL + β * σL * AH) / (1 - β * (σH - σL)) *
    (oligDemoc_coef α β * Lbar))

/-- Acemoglu (23.27), MS p. 1048: value of a high-skill entrepreneur in oligarchy. -/
noncomputable def oligDemoc_VH (α β σH σL AH AL Lbar : ℝ) : ℝ :=
  1 / (1 - β) * (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (1 - β * (σH - σL)) *
    (oligDemoc_coef α β * Lbar))

theorem oligDemoc_den_pos {β σH σL : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1)
    (hσL0 : 0 < σL) : 0 < 1 - β * (σH - σL) := by
  nlinarith [mul_pos hβ0 (show 0 < 1 - (σH - σL) by linarith)]

/-- The two-state Bellman system of entrepreneurs who stay in business has the unique solution
given by Cramer's rule (determinant `(1 − β)(1 − β(σ^H − σ^L))`). -/
theorem oligDemoc_bellman_iff {β σH σL PH PL VH VL : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσH1 : σH < 1) (hσL0 : 0 < σL) :
    (VH = PH + β * (σH * VH + (1 - σH) * VL) ∧ VL = PL + β * (σL * VH + (1 - σL) * VL)) ↔
    (VH = ((1 - β * (1 - σL)) * PH + β * (1 - σH) * PL) / ((1 - β) * (1 - β * (σH - σL))) ∧
     VL = ((1 - β * σH) * PL + β * σL * PH) / ((1 - β) * (1 - β * (σH - σL)))) := by
  have hD : 0 < (1 - β) * (1 - β * (σH - σL)) :=
    mul_pos (by linarith) (oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0)
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [eq_div_iff hD.ne']
      linear_combination (1 - β * (1 - σL)) * h1 + β * (1 - σH) * h2
    · rw [eq_div_iff hD.ne']
      linear_combination (β * σL) * h1 + (1 - β * σH) * h2
  · rintro ⟨h1, h2⟩
    have hD1 : 1 - β ≠ 0 := by linarith
    have hD2 := (oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0).ne'
    constructor
    · rw [h1, h2]; field_simp; ring
    · rw [h1, h2]; field_simp; ring

theorem oligDemoc_VH_eq (α β σH σL AH AL Lbar : ℝ) (hβ1 : β < 1)
    (hden : 0 < 1 - β * (σH - σL)) :
    oligDemoc_VH α β σH σL AH AL Lbar =
      ((1 - β * (1 - σL)) * (Lbar * (oligDemoc_coef α β * AH)) +
        β * (1 - σH) * (Lbar * (oligDemoc_coef α β * AL))) /
        ((1 - β) * (1 - β * (σH - σL))) := by
  have h1 : 1 - β ≠ 0 := by linarith
  have h2 := hden.ne'
  unfold oligDemoc_VH
  field_simp

theorem oligDemoc_VL_eq (α β σH σL AH AL Lbar : ℝ) (hβ1 : β < 1)
    (hden : 0 < 1 - β * (σH - σL)) :
    oligDemoc_VL α β σH σL AH AL Lbar =
      ((1 - β * σH) * (Lbar * (oligDemoc_coef α β * AL)) +
        β * σL * (Lbar * (oligDemoc_coef α β * AH))) /
        ((1 - β) * (1 - β * (σH - σL))) := by
  have h1 : 1 - β ≠ 0 := by linarith
  have h2 := hden.ne'
  unfold oligDemoc_VL
  field_simp

theorem oligDemoc_VL_pos {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hAH : 0 < AH) (hL : 0 < Lbar) : 0 < oligDemoc_VL α β σH σL AH AL Lbar := by
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have h1 : 0 < 1 - β * σH := by nlinarith
  unfold oligDemoc_VL
  have : 0 < (1 - β * σH) * AL + β * σL * AH := by positivity
  have : 0 < 1 - β := by linarith
  positivity

theorem oligDemoc_VH_pos {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hAH : 0 < AH) (hL : 0 < Lbar) : 0 < oligDemoc_VH α β σH σL AH AL Lbar := by
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have h1 : 0 < 1 - β * (1 - σL) := by nlinarith
  have h2 : 0 < 1 - σH := by linarith
  unfold oligDemoc_VH
  have : 0 < (1 - β * (1 - σL)) * AH + β * (1 - σH) * AL := by positivity
  have : 0 < 1 - β := by linarith
  positivity

/-- `Ṽ^L < Ṽ^H` (Exercise 23.5 in the oligarchic equilibrium). -/
theorem oligDemoc_VL_lt_VH {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hA : AL < AH)
    (hL : 0 < Lbar) :
    oligDemoc_VL α β σH σL AH AL Lbar < oligDemoc_VH α β σH σL AH AL Lbar := by
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have hD : 0 < (1 - β) * (1 - β * (σH - σL)) := mul_pos (by linarith) hden
  rw [oligDemoc_VH_eq α β σH σL AH AL Lbar hβ1 hden, oligDemoc_VL_eq α β σH σL AH AL Lbar hβ1 hden,
    div_lt_div_iff_of_pos_right hD]
  have hcl : 0 < oligDemoc_coef α β * Lbar := mul_pos hc hL
  nlinarith [mul_pos hcl (show 0 < (1 - β) * (AH - AL) by nlinarith)]

/-- Acemoglu (23.26)–(23.27), MS p. 1048: with `w = T = τ = 0` and workers' value `0`, the Bellman
equations (23.14)–(23.15) of entrepreneurs (period payoff `L̄·π^z`, continuation
`max(W, V)`) have the unique solution `(Ṽ^H, Ṽ^L)`. -/
theorem equation_23_26_27 {α β σH σL AH AL Lbar VH VL : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hL : 0 < Lbar) :
    (VH = Lbar * elite_netRev α β AH 0 + β * (σH * max 0 VH + (1 - σH) * max 0 VL) ∧
     VL = Lbar * elite_netRev α β AL 0 + β * (σL * max 0 VH + (1 - σL) * max 0 VL)) ↔
    (VH = oligDemoc_VH α β σH σL AH AL Lbar ∧ VL = oligDemoc_VL α β σH σL AH AL Lbar) := by
  have hAH : 0 < AH := hAL.trans hA
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  rw [oligDemoc_netRev_zero hα0 hα1 hβ0 hAH, oligDemoc_netRev_zero hα0 hα1 hβ0 hAL,
    oligDemoc_VH_eq α β σH σL AH AL Lbar hβ1 hden, oligDemoc_VL_eq α β σH σL AH AL Lbar hβ1 hden]
  rw [← oligDemoc_bellman_iff hβ0 hβ1 hσH1 hσL0]
  have hPH : 0 < Lbar * (oligDemoc_coef α β * AH) := by positivity
  have hPL : 0 < Lbar * (oligDemoc_coef α β * AL) := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    have hm1 := le_max_left (0 : ℝ) VH
    have hm2 := le_max_left (0 : ℝ) VL
    have hVH : 0 < VH := by
      rw [h1]
      have : 0 ≤ β * (σH * max 0 VH + (1 - σH) * max 0 VL) := by
        have : 0 < 1 - σH := by linarith
        positivity
      linarith
    have hVL : 0 < VL := by
      rw [h2]
      have : 0 ≤ β * (σL * max 0 VH + (1 - σL) * max 0 VL) := by
        have : 0 < 1 - σL := by linarith
        positivity
      linarith
    rw [max_eq_right hVH.le, max_eq_right hVL.le] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hcf := (oligDemoc_bellman_iff hβ0 hβ1 hσH1 hσL0).1 ⟨h1, h2⟩
    have hVH : 0 < VH := by
      have hp := oligDemoc_VH_pos (α := α) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hAH hL (σL := σL)
        (σH := σH) (Lbar := Lbar)
      rw [oligDemoc_VH_eq α β σH σL AH AL Lbar hβ1 hden] at hp
      rw [hcf.1]; exact hp
    have hVL : 0 < VL := by
      have hp := oligDemoc_VL_pos (α := α) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hAH hL (σL := σL)
        (σH := σH) (Lbar := Lbar)
      rw [oligDemoc_VL_eq α β σH σL AH AL Lbar hβ1 hden] at hp
      rw [hcf.2]; exact hp
    rw [max_eq_right hVH.le, max_eq_right hVL.le]
    exact ⟨h1, h2⟩

/-- Acemoglu, MS p. 1048: with zero wages and transfers and barriers `bL̄ ≥ Ṽ^H ≥ Ṽ^L`,
workers' values `W^H = W^L = 0` solve (23.12)–(23.13). -/
theorem oligDemoc_workers_zero {β σ VH VL b Lbar : ℝ} (hb : VH ≤ b * Lbar) (hV : VL ≤ VH) :
    (0 : ℝ) = 0 + 0 + β * (σ * max 0 (VH - b * Lbar) + (1 - σ) * max 0 (VL - b * Lbar)) := by
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Uniqueness of the workers' values: if entering yields at most `0` (`x, y ≤ 0`), the only
solution of the workers' Bellman equations with zero wages and transfers is `W^H = W^L = 0`. -/
theorem oligDemoc_workers_unique {β σH σL WH WL x y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hσH0 : 0 ≤ σH) (hσH1 : σH ≤ 1) (hσL0 : 0 ≤ σL) (hσL1 : σL ≤ 1) (hx : x ≤ 0) (hy : y ≤ 0)
    (h1 : WH = β * (σH * max WH x + (1 - σH) * max WL y))
    (h2 : WL = β * (σL * max WH x + (1 - σL) * max WL y)) : WH = 0 ∧ WL = 0 := by
  set u := max (max WH WL) 0 with hu
  have hu0 : 0 ≤ u := le_max_right _ _
  have hu1 : max WH x ≤ u :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (hx.trans hu0)
  have hu2 : max WL y ≤ u :=
    max_le ((le_max_right _ _).trans (le_max_left _ _)) (hy.trans hu0)
  have hcomb : ∀ s, 0 ≤ s → s ≤ 1 → s * max WH x + (1 - s) * max WL y ≤ u := by
    intro s hs0 hs1
    nlinarith [mul_le_mul_of_nonneg_left hu1 hs0,
      mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 1 - s by linarith)]
  have hWH : WH ≤ β * u := h1 ▸ mul_le_mul_of_nonneg_left (hcomb σH hσH0 hσH1) hβ0
  have hWL : WL ≤ β * u := h2 ▸ mul_le_mul_of_nonneg_left (hcomb σL hσL0 hσL1) hβ0
  have huβ : u ≤ β * u := max_le (max_le hWH hWL) (mul_nonneg hβ0 hu0)
  have hu_eq : u = 0 := by nlinarith
  have hWH0 : WH ≤ 0 := hu_eq ▸ (le_max_left WH WL).trans (le_max_left _ _)
  have hWL0 : WL ≤ 0 := hu_eq ▸ (le_max_right WH WL).trans (le_max_left _ _)
  set l := min WH WL with hl
  have hl1 : l ≤ max WH x := (min_le_left _ _).trans (le_max_left _ _)
  have hl2 : l ≤ max WL y := (min_le_right _ _).trans (le_max_left _ _)
  have hcomb' : ∀ s, 0 ≤ s → s ≤ 1 → l ≤ s * max WH x + (1 - s) * max WL y := by
    intro s hs0 hs1
    nlinarith [mul_le_mul_of_nonneg_left hl1 hs0,
      mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 1 - s by linarith)]
  have hWH' : β * l ≤ WH := h1 ▸ mul_le_mul_of_nonneg_left (hcomb' σH hσH0 hσH1) hβ0
  have hWL' : β * l ≤ WL := h2 ▸ mul_le_mul_of_nonneg_left (hcomb' σL hσL0 hσL1) hβ0
  have hlβ : β * l ≤ l := le_min hWH' hWL'
  have hl0 : 0 ≤ l := by nlinarith
  exact ⟨le_antisymm hWH0 (hl0.trans (min_le_left _ _)),
    le_antisymm hWL0 (hl0.trans (min_le_right _ _))⟩

/-- Acemoglu, MS p. 1047: entrepreneurs who stay in business facing a stationary wage `w` receive
`w + L̄(π^z − w)` per period; their values are `Ṽ^z − (L̄ − 1)w/(1 − β)` (the unique solution of
the Bellman system). -/
theorem oligDemoc_value_wage {α β σH σL AH AL Lbar w VH VL : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL) (hA : AL < AH) :
    (VH = w + Lbar * (elite_netRev α β AH 0 - w) + β * (σH * VH + (1 - σH) * VL) ∧
     VL = w + Lbar * (elite_netRev α β AL 0 - w) + β * (σL * VH + (1 - σL) * VL)) ↔
    (VH = oligDemoc_VH α β σH σL AH AL Lbar - (Lbar - 1) * w / (1 - β) ∧
     VL = oligDemoc_VL α β σH σL AH AL Lbar - (Lbar - 1) * w / (1 - β)) := by
  have hAH : 0 < AH := hAL.trans hA
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  rw [oligDemoc_netRev_zero hα0 hα1 hβ0 hAH, oligDemoc_netRev_zero hα0 hα1 hβ0 hAL,
    oligDemoc_VH_eq α β σH σL AH AL Lbar hβ1 hden, oligDemoc_VL_eq α β σH σL AH AL Lbar hβ1 hden,
    oligDemoc_bellman_iff hβ0 hβ1 hσH1 hσL0]
  have h1 : 1 - β ≠ 0 := by linarith
  have h2 := hden.ne'
  have e1 : ((1 - β * (1 - σL)) * (w + Lbar * (oligDemoc_coef α β * AH - w)) +
      β * (1 - σH) * (w + Lbar * (oligDemoc_coef α β * AL - w))) /
      ((1 - β) * (1 - β * (σH - σL))) =
      ((1 - β * (1 - σL)) * (Lbar * (oligDemoc_coef α β * AH)) +
        β * (1 - σH) * (Lbar * (oligDemoc_coef α β * AL))) /
        ((1 - β) * (1 - β * (σH - σL))) - (Lbar - 1) * w / (1 - β) := by
    field_simp; ring
  have e2 : ((1 - β * σH) * (w + Lbar * (oligDemoc_coef α β * AL - w)) +
      β * σL * (w + Lbar * (oligDemoc_coef α β * AH - w))) /
      ((1 - β) * (1 - β * (σH - σL))) =
      ((1 - β * σH) * (Lbar * (oligDemoc_coef α β * AL)) +
        β * σL * (Lbar * (oligDemoc_coef α β * AH))) /
        ((1 - β) * (1 - β * (σH - σL))) - (Lbar - 1) * w / (1 - β) := by
    field_simp; ring
  rw [e1, e2]

/-- Acemoglu, MS p. 1047: with `L̄ > 1` the values of both elite groups are strictly decreasing in
the (stationary) wage, so both prefer barriers that minimise wages. -/
theorem oligDemoc_value_wage_strictAnti {β Lbar V : ℝ} (hβ1 : β < 1) (hL : 1 < Lbar) :
    StrictAnti fun w : ℝ => V - (Lbar - 1) * w / (1 - β) := by
  intro w1 w2 h
  have : 0 < 1 - β := by linarith
  have : (Lbar - 1) * w1 / (1 - β) < (Lbar - 1) * w2 / (1 - β) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by linarith)) this
  simp only
  linarith

end OligDemocValues

section OligDemocBarriers

/-- The minimal entry barrier supporting zero wages, `b^E = Ṽ^H/L̄` (the corrected (23.28)). -/
noncomputable def oligDemoc_bE (α β σH σL AH AL Lbar : ℝ) : ℝ :=
  oligDemoc_VH α β σH σL AH AL Lbar / Lbar

/-- Acemoglu (23.16), MS p. 1042: the threshold wage at which a high-skill non-elite agent is
indifferent about entry, `w^H = max{π^H − b + β(CV^H − CW^H)/L̄, 0}` (per-worker profit `π^H`). -/
noncomputable def oligDemoc_wH (piH b β CVH CWH Lbar : ℝ) : ℝ :=
  max (piH - b + β * (CVH - CWH) / Lbar) 0

/-- Acemoglu (23.17), MS p. 1042: the threshold wage of a low-skill incumbent,
`w^L = max{π^L + β(CV^L − CW^L)/L̄, 0}`. -/
noncomputable def oligDemoc_wL (piL β CVL CWL Lbar : ℝ) : ℝ :=
  max (piL + β * (CVL - CWL) / Lbar) 0

/-- Acemoglu (23.25) corrected, MS p. 1047: in the oligarchic equilibrium (`CV^H = σ^HṼ^H +
(1 − σ^H)Ṽ^L`, `CW^H = 0`) the expression `π^H + β(CV^H − CW^H)/L̄` equals `b^E = Ṽ^H/L̄`, and the
threshold wage is zero iff `b ≥ b^E`. -/
theorem equation_23_25 {α β σH σL AH AL Lbar b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hL : 0 < Lbar) :
    elite_netRev α β AH 0 + β * ((σH * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar) - 0) / Lbar =
      oligDemoc_bE α β σH σL AH AL Lbar ∧
    (oligDemoc_wH (elite_netRev α β AH 0) b β (σH * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar) 0 Lbar = 0 ↔
      oligDemoc_bE α β σH σL AH AL Lbar ≤ b) := by
  have hAH : 0 < AH := hAL.trans hA
  have hV := (equation_23_26_27 (VH := oligDemoc_VH α β σH σL AH AL Lbar)
    (VL := oligDemoc_VL α β σH σL AH AL Lbar) hα0 hα1 hβ0 hβ1 hσH0 hσH1 hσL0 hσL1 hAL hA hL).2
    ⟨rfl, rfl⟩
  have hVH := oligDemoc_VH_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL hAH hL
  have hVL := oligDemoc_VL_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL hAH hL
  rw [max_eq_right hVH.le, max_eq_right hVL.le] at hV
  have e : elite_netRev α β AH 0 + β * ((σH * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar) - 0) / Lbar =
      oligDemoc_bE α β σH σL AH AL Lbar := by
    unfold oligDemoc_bE
    rw [eq_div_iff hL.ne']
    have := hV.1
    field_simp
    linarith
  refine ⟨e, ?_⟩
  unfold oligDemoc_wH
  rw [show elite_netRev α β AH 0 - b + β * ((σH * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar) - 0) / Lbar =
      oligDemoc_bE α β σH σL AH AL Lbar - b by rw [← e]; ring]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : max (oligDemoc_bE α β σH σL AH AL Lbar - b) 0 > 0 :=
      lt_max_of_lt_left (by linarith)
    linarith
  · intro h
    exact max_eq_right (by linarith)

/-- Acemoglu (23.28) corrected, MS p. 1048: with zero wages (so `W^H = 0`) the net value of entry
of a high-skill worker, `Ṽ^H − bL̄`, is nonpositive iff `b ≥ b^E = Ṽ^H/L̄`. -/
theorem equation_23_28 {α β σH σL AH AL Lbar b : ℝ} (hL : 0 < Lbar) :
    oligDemoc_VH α β σH σL AH AL Lbar - 0 - b * Lbar ≤ 0 ↔
      oligDemoc_bE α β σH σL AH AL Lbar ≤ b := by
  unfold oligDemoc_bE
  rw [div_le_iff₀ hL]
  constructor <;> intro h <;> linarith

/-- The printed (23.25) threshold `(1 − α)α⁻¹β^{1/(1−α)}A^H + β(CV^H − CW^H)/L̄`. -/
noncomputable def oligDemoc_bE2325_printed (α β AH CVH CWH Lbar : ℝ) : ℝ :=
  (1 - α) / α * β ^ (1 / (1 - α)) * AH + β * (CVH - CWH) / Lbar

/-- Acemoglu (23.25) as printed, MS p. 1047, is false: its first term is `β` times the true
per-worker profit, so at the printed barrier a high-skill outsider strictly gains from entry
(`Ṽ^H − bL̄ > 0`) and zero wages are not supported. -/
theorem equation_23_25_printed_false {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hL : 0 < Lbar) :
    ¬ (oligDemoc_VH α β σH σL AH AL Lbar - 0 - oligDemoc_bE2325_printed α β AH
        (σH * oligDemoc_VH α β σH σL AH AL Lbar + (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar)
        0 Lbar * Lbar ≤ 0) := by
  have hAH : 0 < AH := hAL.trans hA
  have h25 := (equation_23_25 (b := 0) hα0 hα1 hβ0 hβ1 hσH0 hσH1 hσL0 hσL1 hAL hA hL).1
  rw [equation_23_28 hL]
  have hp : (1 - α) / α * β ^ (1 / (1 - α)) * AH = β * elite_netRev α β AH 0 := by
    rw [oligDemoc_netRev_zero hα0 hα1 hβ0 hAH, taxGrowth_exp hα1,
      Real.rpow_add hβ0, Real.rpow_one]
    unfold oligDemoc_coef; ring
  have hpos : 0 < elite_netRev α β AH 0 := by
    rw [oligDemoc_netRev_zero hα0 hα1 hβ0 hAH]
    exact mul_pos (oligDemoc_coef_pos hα0 hα1 hβ0) hAH
  unfold oligDemoc_bE2325_printed
  rw [hp, ← h25]
  intro h
  nlinarith

/-- The printed (23.28): `1/(1 − β)·[…]·(1 − α)α⁻¹β^{α/(1−α)}L̄`, which is `Ṽ^H` itself. -/
noncomputable def oligDemoc_bE2328_printed (α β σH σL AH AL Lbar : ℝ) : ℝ :=
  1 / (1 - β) * (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (1 - β * (σH - σL)) *
    (oligDemoc_coef α β * Lbar))

/-- Acemoglu (23.28) as printed, MS p. 1048: the printed barrier equals `Ṽ^H = L̄ b^E`, not the
threshold `b^E` of (23.25) (the text drops the `L̄` in `NV = Ṽ^H − bL̄`); for `L̄ > 1` it is
strictly above `b^E`, hence sufficient for zero wages but not the minimal barrier. -/
theorem equation_23_28_printed_false {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL) (hA : AL < AH)
    (hL : 1 < Lbar) :
    oligDemoc_bE2328_printed α β σH σL AH AL Lbar ≠ oligDemoc_bE α β σH σL AH AL Lbar ∧
    oligDemoc_bE α β σH σL AH AL Lbar < oligDemoc_bE2328_printed α β σH σL AH AL Lbar := by
  have hVH := oligDemoc_VH_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL (hAL.trans hA) (by linarith)
  have e : oligDemoc_bE2328_printed α β σH σL AH AL Lbar = oligDemoc_VH α β σH σL AH AL Lbar :=
    rfl
  have hlt : oligDemoc_bE α β σH σL AH AL Lbar < oligDemoc_bE2328_printed α β σH σL AH AL Lbar := by
    rw [e]; unfold oligDemoc_bE
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  exact ⟨hlt.ne', hlt⟩

/-- Acemoglu, MS pp. 1043–1044, 1048: the oligarchic equilibrium is sclerotic: with `b ≥ b^E`,
`w^H = 0 < w^L = Ṽ^L/L̄` (low-skill incumbents outbid high-skill entrants, the converse of
(23.18)), so the `ε → 0` equilibrium wage `w^H` is zero. -/
theorem oligDemoc_sclerotic {α β σH σL AH AL Lbar b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hL : 0 < Lbar)
    (hb : oligDemoc_bE α β σH σL AH AL Lbar ≤ b) :
    oligDemoc_wH (elite_netRev α β AH 0) b β (σH * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar) 0 Lbar = 0 ∧
    oligDemoc_wL (elite_netRev α β AL 0) β (σL * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σL) * oligDemoc_VL α β σH σL AH AL Lbar) 0 Lbar =
      oligDemoc_VL α β σH σL AH AL Lbar / Lbar ∧
    oligDemoc_wH (elite_netRev α β AH 0) b β (σH * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar) 0 Lbar <
    oligDemoc_wL (elite_netRev α β AL 0) β (σL * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σL) * oligDemoc_VL α β σH σL AH AL Lbar) 0 Lbar := by
  have hAH : 0 < AH := hAL.trans hA
  have hw := (equation_23_25 (b := b) hα0 hα1 hβ0 hβ1 hσH0 hσH1 hσL0 hσL1 hAL hA hL).2.2 hb
  have hV := (equation_23_26_27 (VH := oligDemoc_VH α β σH σL AH AL Lbar)
    (VL := oligDemoc_VL α β σH σL AH AL Lbar) hα0 hα1 hβ0 hβ1 hσH0 hσH1 hσL0 hσL1 hAL hA hL).2
    ⟨rfl, rfl⟩
  have hVH := oligDemoc_VH_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL hAH hL
  have hVL := oligDemoc_VL_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL hAH hL
  rw [max_eq_right hVH.le, max_eq_right hVL.le] at hV
  have eL : elite_netRev α β AL 0 + β * ((σL * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σL) * oligDemoc_VL α β σH σL AH AL Lbar) - 0) / Lbar =
      oligDemoc_VL α β σH σL AH AL Lbar / Lbar := by
    rw [eq_div_iff hL.ne']
    have := hV.2
    field_simp
    linarith
  have hwL : oligDemoc_wL (elite_netRev α β AL 0) β (σL * oligDemoc_VH α β σH σL AH AL Lbar +
        (1 - σL) * oligDemoc_VL α β σH σL AH AL Lbar) 0 Lbar =
      oligDemoc_VL α β σH σL AH AL Lbar / Lbar := by
    unfold oligDemoc_wL
    rw [eL]
    exact max_eq_left (div_pos hVL hL).le
  refine ⟨hw, hwL, ?_⟩
  rw [hw, hwL]
  exact div_pos hVL hL

end OligDemocBarriers

section OligDemocDynamics

/-- Acemoglu (23.8), MS p. 1037: the stationary share of high-skill agents
`M = σ^L/(1 − σ^H + σ^L)`. -/
noncomputable def oligDemoc_M (σH σL : ℝ) : ℝ := σL / (1 - σH + σL)

/-- Acemoglu (23.20), sclerotic branch, MS p. 1045: `μ(t) = σ^Hμ(t − 1) + σ^L(1 − μ(t − 1))`. -/
noncomputable def oligDemoc_mu (σH σL μ0 : ℝ) : ℕ → ℝ
  | 0 => μ0
  | t + 1 => σH * oligDemoc_mu σH σL μ0 t + σL * (1 - oligDemoc_mu σH σL μ0 t)

/-- Acemoglu (23.29), MS p. 1048: oligarchic output `Y^E = α⁻¹β^{α/(1−α)}[μA^H + (1 − μ)A^L]`. -/
noncomputable def oligDemoc_YE (α β AH AL μ : ℝ) : ℝ :=
  β ^ (α / (1 - α)) / α * (μ * AH + (1 - μ) * AL)

theorem oligDemoc_M_mem {σH σL : ℝ} (hσH1 : σH < 1) (hσL0 : 0 < σL) :
    oligDemoc_M σH σL ∈ Ioo (0 : ℝ) 1 := by
  unfold oligDemoc_M
  have h : 0 < 1 - σH + σL := by linarith
  exact ⟨div_pos hσL0 h, (div_lt_one h).2 (by linarith)⟩

theorem oligDemoc_M_fixed {σH σL : ℝ} (hσH1 : σH < 1) (hσL0 : 0 < σL) :
    σH * oligDemoc_M σH σL + σL * (1 - oligDemoc_M σH σL) = oligDemoc_M σH σL := by
  unfold oligDemoc_M
  have h : 1 - σH + σL ≠ 0 := by linarith
  field_simp
  ring

/-- Closed form of (23.20): `μ(t) − M = (σ^H − σ^L)^t (μ(0) − M)`. -/
theorem oligDemoc_mu_eq {σH σL μ0 : ℝ} (hσH1 : σH < 1) (hσL0 : 0 < σL) (t : ℕ) :
    oligDemoc_mu σH σL μ0 t =
      oligDemoc_M σH σL + (σH - σL) ^ t * (μ0 - oligDemoc_M σH σL) := by
  induction t with
  | zero => simp [oligDemoc_mu]
  | succ n ih =>
    have hM := oligDemoc_M_fixed hσH1 hσL0
    simp only [oligDemoc_mu]
    rw [ih, pow_succ]
    linear_combination hM

theorem oligDemoc_mu_mem {σH σL μ0 : ℝ} (hσH0 : 0 ≤ σH) (hσH1 : σH ≤ 1) (hσL0 : 0 ≤ σL)
    (hσL1 : σL ≤ 1) (hμ0 : μ0 ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    oligDemoc_mu σH σL μ0 t ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | zero => exact hμ0
  | succ n ih =>
    simp only [oligDemoc_mu]
    obtain ⟨h0, h1⟩ := ih
    constructor <;> nlinarith [mul_nonneg hσH0 h0,
      mul_nonneg hσL0 (show 0 ≤ 1 - oligDemoc_mu σH σL μ0 n by linarith)]

/-- `μ(t) → M`. -/
theorem oligDemoc_mu_tendsto {σH σL μ0 : ℝ} (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) :
    Tendsto (oligDemoc_mu σH σL μ0) atTop (𝓝 (oligDemoc_M σH σL)) := by
  have hq : |σH - σL| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const
    (μ0 - oligDemoc_M σH σL)).const_add (oligDemoc_M σH σL)
  rw [zero_mul, add_zero] at h
  refine h.congr (fun t => ?_)
  rw [oligDemoc_mu_eq hσH1 hσL0]

/-- With `σ^H ≥ σ^L` and `μ(0) ≥ M`, `μ(t)` is nonincreasing and stays `≥ M`. -/
theorem oligDemoc_mu_antitone {σH σL μ0 : ℝ} (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL ≤ σH)
    (hμ0 : oligDemoc_M σH σL ≤ μ0) : Antitone (oligDemoc_mu σH σL μ0) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [oligDemoc_mu_eq hσH1 hσL0, oligDemoc_mu_eq hσH1 hσL0, pow_succ]
  have hq0 : 0 ≤ σH - σL := by linarith
  have hq1 : σH - σL ≤ 1 := by linarith
  have hp := pow_nonneg hq0 n
  have hd : 0 ≤ μ0 - oligDemoc_M σH σL := by linarith
  nlinarith [mul_nonneg hp hd, mul_nonneg (mul_nonneg hp hd) (show 0 ≤ 1 - (σH - σL) by linarith)]

/-- With `σ^H > σ^L` and `μ(0) > M`, `μ(t)` is strictly decreasing. -/
theorem oligDemoc_mu_strictAnti {σH σL μ0 : ℝ} (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL < σH)
    (hμ0 : oligDemoc_M σH σL < μ0) : StrictAnti (oligDemoc_mu σH σL μ0) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [oligDemoc_mu_eq hσH1 hσL0, oligDemoc_mu_eq hσH1 hσL0, pow_succ]
  have hq0 : 0 < σH - σL := by linarith
  have hp := pow_pos hq0 n
  have hd : 0 < μ0 - oligDemoc_M σH σL := by linarith
  nlinarith [mul_pos (mul_pos hp hd) (show 0 < 1 - (σH - σL) by linarith)]

/-- `Y^E` is strictly increasing in `μ` when `A^L < A^H`. -/
theorem oligDemoc_YE_strictMono {α β AH AL : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hA : AL < AH) :
    StrictMono (oligDemoc_YE α β AH AL) := by
  intro x y h
  unfold oligDemoc_YE
  have hc : 0 < β ^ (α / (1 - α)) / α := div_pos (Real.rpow_pos_of_pos hβ0 _) hα0
  apply mul_lt_mul_of_pos_left _ hc
  nlinarith

/-- Acemoglu (23.29), MS p. 1048: aggregate output in the oligarchic equilibrium. The mass `1/L̄`
of entrepreneurs, a share `μ` of them high skill, each produces `L̄` times the per-worker output
`f(k̂(0)) = α⁻¹β^{α/(1−α)}A` (Chapter 22, `elite_output_eq`). -/
theorem equation_23_29 {α β AH AL μ Lbar : ℝ} (hβ0 : 0 < β) (hAL : 0 < AL) (hA : AL < AH)
    (hL : 0 < Lbar) :
    1 / Lbar * (μ * (Lbar * taxGrowth_cdF α AH (taxGrowth_cdKhat α β AH 0)) +
      (1 - μ) * (Lbar * taxGrowth_cdF α AL (taxGrowth_cdKhat α β AL 0))) =
      oligDemoc_YE α β AH AL μ := by
  rw [elite_output_eq hβ0 (hAL.trans hA) zero_le_one, elite_output_eq hβ0 hAL zero_le_one,
    sub_zero, Real.one_rpow]
  unfold oligDemoc_YE
  field_simp

/-- Acemoglu (23.30), MS p. 1048: `Y^E(t) → Y^E_∞ = α⁻¹β^{α/(1−α)}[A^L + M(A^H − A^L)]`. -/
theorem equation_23_30 {α β σH σL AH AL μ0 : ℝ} (hσH0 : 0 < σH) (hσH1 : σH < 1)
    (hσL0 : 0 < σL) (hσL1 : σL < 1) :
    Tendsto (fun t => oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) atTop
      (𝓝 (β ^ (α / (1 - α)) / α * (AL + oligDemoc_M σH σL * (AH - AL)))) := by
  have h := oligDemoc_mu_tendsto (μ0 := μ0) hσH0 hσH1 hσL0 hσL1
  have hc : Continuous (oligDemoc_YE α β AH AL) := by unfold oligDemoc_YE; fun_prop
  have e : β ^ (α / (1 - α)) / α * (AL + oligDemoc_M σH σL * (AH - AL)) =
      oligDemoc_YE α β AH AL (oligDemoc_M σH σL) := by unfold oligDemoc_YE; ring
  rw [e]
  exact (hc.tendsto _).comp h

theorem oligDemoc_YE_mu_antitone {α β σH σL AH AL μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hA : AL < AH) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL ≤ σH)
    (hμ0 : oligDemoc_M σH σL ≤ μ0) :
    Antitone fun t => oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t) :=
  (oligDemoc_YE_strictMono hα0 hβ0 hA).monotone.comp_antitone
    (oligDemoc_mu_antitone hσH1 hσL0 hσ hμ0)

theorem oligDemoc_YE_mu_strictAnti {α β σH σL AH AL μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hA : AL < AH) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL < σH)
    (hμ0 : oligDemoc_M σH σL < μ0) :
    StrictAnti fun t => oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t) :=
  (oligDemoc_YE_strictMono hα0 hβ0 hA).comp_strictAnti
    (oligDemoc_mu_strictAnti hσH1 hσL0 hσ hμ0)

end OligDemocDynamics

section OligDemocProposition

/-- Acemoglu, Proposition 23.5 and Exercise 23.8, MS p. 1049. Under Condition 23.1:
(1) at every date the elite majority prefers `τ = 0` (high-skill if `μ(t) ≥ 1/2`, low-skill if
`μ(t) ≤ 1/2`); (2) with `τ = 0` and zero wages the entrepreneurs' values are `Ṽ^H, Ṽ^L`
((23.26)–(23.27)); (3) the barrier `b^E` gives the sclerotic equilibrium with `w^E = w^H = 0`
(and incumbents of both skills stay, `Ṽ^L > 0`); (4) `μ` follows (23.20) and output (23.29)
converges to `Y^E_∞` (23.30); (5) for `μ(0) > M` and `σ^H > σ^L` output strictly decreases. -/
theorem proposition_23_5 {α β σH σL AH AL Lbar τh μ0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hL : 2 < Lbar) (hτh : 0 < τh)
    (hμ0 : μ0 ∈ Icc (0 : ℝ) 1) (hcond : oligDemoc_cond231 Lbar AH AL) :
    (∀ t, ∀ τ ∈ Icc 0 τh,
      (1 / 2 ≤ oligDemoc_mu σH σL μ0 t →
        oligDemoc_taxPayoff (oligDemoc_YE α β 1 0 1) Lbar AH AL (oligDemoc_mu σH σL μ0 t) AH τ ≤
        oligDemoc_taxPayoff (oligDemoc_YE α β 1 0 1) Lbar AH AL (oligDemoc_mu σH σL μ0 t) AH 0) ∧
      (oligDemoc_mu σH σL μ0 t ≤ 1 / 2 →
        oligDemoc_taxPayoff (oligDemoc_YE α β 1 0 1) Lbar AH AL (oligDemoc_mu σH σL μ0 t) AL τ ≤
        oligDemoc_taxPayoff (oligDemoc_YE α β 1 0 1) Lbar AH AL (oligDemoc_mu σH σL μ0 t) AL 0))
    ∧ (∀ VH VL,
      (VH = Lbar * elite_netRev α β AH 0 + β * (σH * max 0 VH + (1 - σH) * max 0 VL) ∧
       VL = Lbar * elite_netRev α β AL 0 + β * (σL * max 0 VH + (1 - σL) * max 0 VL)) ↔
      (VH = oligDemoc_VH α β σH σL AH AL Lbar ∧ VL = oligDemoc_VL α β σH σL AH AL Lbar))
    ∧ (oligDemoc_wH (elite_netRev α β AH 0) (oligDemoc_bE α β σH σL AH AL Lbar) β
        (σH * oligDemoc_VH α β σH σL AH AL Lbar + (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar)
        0 Lbar = 0 ∧
      oligDemoc_wH (elite_netRev α β AH 0) (oligDemoc_bE α β σH σL AH AL Lbar) β
        (σH * oligDemoc_VH α β σH σL AH AL Lbar + (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar)
        0 Lbar <
      oligDemoc_wL (elite_netRev α β AL 0) β
        (σL * oligDemoc_VH α β σH σL AH AL Lbar + (1 - σL) * oligDemoc_VL α β σH σL AH AL Lbar)
        0 Lbar ∧ 0 < oligDemoc_VL α β σH σL AH AL Lbar)
    ∧ (∀ t, oligDemoc_mu σH σL μ0 (t + 1) =
        σH * oligDemoc_mu σH σL μ0 t + σL * (1 - oligDemoc_mu σH σL μ0 t))
    ∧ Tendsto (fun t => oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) atTop
        (𝓝 (β ^ (α / (1 - α)) / α * (AL + oligDemoc_M σH σL * (AH - AL))))
    ∧ (oligDemoc_M σH σL < μ0 → σL < σH →
        StrictAnti fun t => oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) := by
  have hAH : 0 < AH := hAL.trans hA
  have hL0 : 0 < Lbar := by linarith
  have hy : 0 < oligDemoc_YE α β 1 0 1 := by
    unfold oligDemoc_YE; have := Real.rpow_pos_of_pos hβ0 (α / (1 - α)); positivity
  have hscl := oligDemoc_sclerotic (b := oligDemoc_bE α β σH σL AH AL Lbar) hα0 hα1 hβ0 hβ1
    hσH0 hσH1 hσL0 hσL1 hAL hA hL0 le_rfl
  refine ⟨fun t τ hτ => ⟨fun _ => ?_, fun h => ?_⟩, fun VH VL =>
    equation_23_26_27 hα0 hα1 hβ0 hβ1 hσH0 hσH1 hσL0 hσL1 hAL hA hL0,
    ⟨hscl.1, hscl.2.2, oligDemoc_VL_pos hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hAH hL0⟩,
    fun t => rfl, equation_23_30 hσH0 hσH1 hσL0 hσL1,
    fun hm hσ => oligDemoc_YE_mu_strictAnti hα0 hβ0 hA hσH1 hσL0 hσ hm⟩
  · exact (condition_23_1 hy hτh hAL hA (by linarith)
      (oligDemoc_mu_mem hσH0.le hσH1.le hσL0.le hσL1.le hμ0 t) hcond).1 τ hτ
  · exact (condition_23_1 hy hτh hAL hA (by linarith)
      (oligDemoc_mu_mem hσH0.le hσH1.le hσL0.le hσL1.le hμ0 t) hcond).2 h τ hτ

/-- Acemoglu, Proposition 23.5, MS p. 1049: the barrier is not unique. Every `b ≥ b^E` supports the
same sclerotic zero-wage outcome (`b = b^E` is the least such barrier, chosen "without loss of
generality" on p. 1048). -/
theorem proposition_23_5_barrier_not_unique {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hL : 0 < Lbar) :
    {b : ℝ | oligDemoc_wH (elite_netRev α β AH 0) b β
        (σH * oligDemoc_VH α β σH σL AH AL Lbar + (1 - σH) * oligDemoc_VL α β σH σL AH AL Lbar)
        0 Lbar = 0} = Ici (oligDemoc_bE α β σH σL AH AL Lbar) ∧
    ¬ (Ici (oligDemoc_bE α β σH σL AH AL Lbar)).Subsingleton := by
  refine ⟨Set.ext fun b =>
    (equation_23_25 (b := b) hα0 hα1 hβ0 hβ1 hσH0 hσH1 hσL0 hσL1 hAL hA hL).2, ?_⟩
  intro h
  have := h (Set.mem_Ici.2 le_rfl) (show oligDemoc_bE α β σH σL AH AL Lbar + 1 ∈
    Ici (oligDemoc_bE α β σH σL AH AL Lbar) from by simp)
  linarith

/-- Acemoglu, Proposition 23.5, MS p. 1049: "as long as `μ(0) > M`, aggregate output is decreasing"
is false without `σ^H ≥ σ^L`: with `σ^H = 1/5`, `σ^L = 3/5`, `μ(0) = 1` (> `M = 3/7`),
`μ(1) = 1/5 < μ(2) = 13/25`, so output rises from `t = 1` to `t = 2`. -/
theorem proposition_23_5_printed_false :
    ¬ (∀ (α β σH σL AH AL μ0 : ℝ), 0 < α → α < 1 → 0 < β → β < 1 → 0 < σH → σH < 1 →
      0 < σL → σL < 1 → 0 < AL → AL < AH → oligDemoc_M σH σL < μ0 → μ0 ≤ 1 →
      Antitone fun t => oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) := by
  intro h
  have hm := h (1 / 2) (1 / 2) (1 / 5) (3 / 5) 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by unfold oligDemoc_M; norm_num) le_rfl
  have h12 := hm (show 1 ≤ 2 by norm_num)
  have hs := (oligDemoc_YE_strictMono (AH := 2) (AL := 1) (α := 1 / 2) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)).le_iff_le.1 h12
  simp only [oligDemoc_mu] at hs
  norm_num at hs

end OligDemocProposition

section OligDemocExercise

/-- Acemoglu, Exercise 23.10 (partial), MS p. 1092: without Condition 23.1, the elite majority's
tax. If `μ ≥ 1/2` the high-skill majority sets `τ = 0`; if `μ ≤ 1/2` and
`μA^H + (1 − μ)A^L > L̄A^L` (which is possible exactly when Condition 23.1 fails at `μ = 1/2`) the
low-skill majority's payoff is strictly increasing in `τ`, so it sets `τ = τ̂`. -/
theorem exercise_23_10_tax {y Lbar AH AL μ τh : ℝ} (hy : 0 < y) (hτh : 0 < τh) (hAL : 0 < AL)
    (hA : AL < AH) (hL : 1 ≤ Lbar) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    (1 / 2 ≤ μ → ∀ τ ∈ Icc 0 τh, oligDemoc_taxPayoff y Lbar AH AL μ AH τ ≤
      oligDemoc_taxPayoff y Lbar AH AL μ AH 0) ∧
    (Lbar * AL < μ * AH + (1 - μ) * AL →
      StrictMono fun τ => oligDemoc_taxPayoff y Lbar AH AL μ AL τ) := by
  refine ⟨fun _ => (oligDemoc_tax_zero_iff hy hτh).2 (by nlinarith [hμ.1, hμ.2]), ?_⟩
  intro h τ1 τ2 h12
  unfold oligDemoc_taxPayoff
  nlinarith [mul_pos (mul_pos (sub_pos.2 h12) hy) (sub_pos.2 h)]

/-- Acemoglu, Exercise 23.10 (partial): in a period in which the oligarchy taxes at `τ̂`
(anticipated by investors, so per-worker output is `α⁻¹(β(1 − τ̂))^{α/(1−α)}A`), oligarchic output
`α⁻¹(β(1 − τ̂))^{α/(1−α)}[μA^H + (1 − μ)A^L]` is strictly below democratic output
`Y^D = α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H` whenever `μ < 1`: Proposition 23.6's ranking then fails in
oligarchy's favour in every taxing period. -/
theorem exercise_23_10_output {α β AH AL μ τh : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hτh : τh < 1)
    (hA : AL < AH) (hμ : μ < 1) :
    (β * (1 - τh)) ^ (α / (1 - α)) / α * (μ * AH + (1 - μ) * AL) <
      (β * (1 - τh)) ^ (α / (1 - α)) / α * AH := by
  have hc : 0 < (β * (1 - τh)) ^ (α / (1 - α)) / α :=
    div_pos (Real.rpow_pos_of_pos (mul_pos hβ0 (by linarith)) _) hα0
  apply mul_lt_mul_of_pos_left _ hc
  nlinarith

end OligDemocExercise

end Acemoglu.PoliticalInstitutions
