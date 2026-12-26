/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.OligarchicEquilibrium

/-!
# Oligarchy versus democracy (Acemoglu, §23.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, §23.3.4, MS pp. 1049–1054, and Exercises
23.9, 23.11(1)–(2) and 23.12 (MS pp. 1091–1092). Democratic output is
`Y^D = α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H` (`oligDemoc_YD`, (23.24)); oligarchic output is (23.29).

* (23.31): `Y^E(μ) > Y^D ⟺ μ > μ̄(0)` (`equation_23_31`, `oligDemoc_YE_lt_YD_iff`).
* Condition 23.2 (`oligDemoc_cond232`): `⟺ Y^D > Y^E_∞` (`condition_23_2`) `⟺ μ̄(0) > M`
  (`oligDemoc_mubar_gt_M_iff`); it is monotone in `τ̂`, `A^L/A^H`, `M` (`oligDemoc_cond232_mono`).
* Proposition 23.6 / Exercise 23.9: part (1) (`proposition_23_6_1`), the first two claims of part
  (2) (`proposition_23_6_2_above`, `proposition_23_6_2_below`); the third claim of part (2) is false
  (`proposition_23_6_2_printed_false`); corrected versions `proposition_23_6_2_corrected` (with
  `μ(0) > μ̄(0)`) and `proposition_23_6_2_eventually`.
* Welfare comparisons (MS pp. 1053–1054): democratic value `W^L` (`oligDemoc_WD`), built from the
  zero-rent wage `(1 − α)(1 − τ̂)Y^D` and transfers `τ̂Y^D` (`oligDemoc_WD_eq`,
  `oligDemoc_wD_zero_rent`); workers prefer democracy (`oligDemoc_WD_pos`); high-skill elites prefer
  oligarchy (`oligDemoc_WD_lt_VH`).
* Proposition 23.7 / Exercise 23.11(1): `W^L > Ṽ^L` iff the corrected (23.32)
  (`proposition_23_7_iff`); the printed (23.32) is sufficient (`proposition_23_7`) but not necessary
  (`equation_23_32_printed_false`). Exercise 23.11(2): Condition 23.1 and (23.32) hold together
  (`exercise_23_11_2`).
* Exercise 23.12 (new technology `ψ`): `exercise_23_12_1`, `exercise_23_12_2`, `exercise_23_12_3`,
  `exercise_23_12_4`.
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology Acemoglu.PoliticalEconomy

section OligDemocOutput

/-- Acemoglu (23.24), MS p. 1046: democratic output `Y^D = α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H`. -/
noncomputable def oligDemoc_YD (α β τh AH : ℝ) : ℝ := (β * (1 - τh)) ^ (α / (1 - α)) / α * AH

/-- Acemoglu (23.31), MS p. 1050: `μ̄(0) = ((1 − τ̂)^{α/(1−α)} − A^L/A^H)/(1 − A^L/A^H)`. -/
noncomputable def oligDemoc_mubar (α τh AH AL : ℝ) : ℝ :=
  ((1 - τh) ^ (α / (1 - α)) - AL / AH) / (1 - AL / AH)

/-- Acemoglu, Condition 23.2, MS p. 1049: `(1 − τ̂)^{α/(1−α)} > r + M(1 − r)` with `r = A^L/A^H`. -/
def oligDemoc_cond232 (α τh r M : ℝ) : Prop := r + M * (1 - r) < (1 - τh) ^ (α / (1 - α))

theorem oligDemoc_YD_eq {α β τh AH : ℝ} (hβ0 : 0 < β) (hτh1 : τh < 1) :
    oligDemoc_YD α β τh AH = β ^ (α / (1 - α)) / α * ((1 - τh) ^ (α / (1 - α)) * AH) := by
  unfold oligDemoc_YD
  rw [Real.mul_rpow hβ0.le (by linarith)]
  ring

theorem oligDemoc_mubar_eq {α τh AH AL : ℝ} (hAL : 0 < AL) (hA : AL < AH) :
    oligDemoc_mubar α τh AH AL = ((1 - τh) ^ (α / (1 - α)) * AH - AL) / (AH - AL) := by
  have hAH : AH ≠ 0 := (hAL.trans hA).ne'
  have h : AH - AL ≠ 0 := by linarith
  have hr : 1 - AL / AH = (AH - AL) / AH := by field_simp
  have hs : (1 - τh) ^ (α / (1 - α)) - AL / AH = ((1 - τh) ^ (α / (1 - α)) * AH - AL) / AH := by
    field_simp
  unfold oligDemoc_mubar
  rw [hr, hs, div_div_div_cancel_right₀ hAH]

/-- `Y^E(μ) < Y^D ⟺ μ < μ̄(0)`. -/
theorem oligDemoc_YE_lt_YD_iff {α β τh AH AL μ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hτh1 : τh < 1)
    (hAL : 0 < AL) (hA : AL < AH) :
    oligDemoc_YE α β AH AL μ < oligDemoc_YD α β τh AH ↔ μ < oligDemoc_mubar α τh AH AL := by
  rw [oligDemoc_YD_eq hβ0 hτh1, oligDemoc_mubar_eq hAL hA, lt_div_iff₀ (by linarith)]
  unfold oligDemoc_YE
  have hc : 0 < β ^ (α / (1 - α)) / α := div_pos (Real.rpow_pos_of_pos hβ0 _) hα0
  rw [mul_lt_mul_iff_of_pos_left hc]
  constructor <;> intro h <;> linarith

/-- `Y^D < Y^E(μ) ⟺ μ̄(0) < μ`. -/
theorem oligDemoc_YD_lt_YE_iff {α β τh AH AL μ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hτh1 : τh < 1)
    (hAL : 0 < AL) (hA : AL < AH) :
    oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL μ ↔ oligDemoc_mubar α τh AH AL < μ := by
  rw [oligDemoc_YD_eq hβ0 hτh1, oligDemoc_mubar_eq hAL hA, div_lt_iff₀ (by linarith)]
  unfold oligDemoc_YE
  have hc : 0 < β ^ (α / (1 - α)) / α := div_pos (Real.rpow_pos_of_pos hβ0 _) hα0
  rw [mul_lt_mul_iff_of_pos_left hc]
  constructor <;> intro h <;> linarith

/-- Acemoglu (23.31), MS p. 1050: oligarchy produces more than democracy in the initial period iff
`μ(0) > μ̄(0)`. -/
theorem equation_23_31 {α β τh AH AL μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hτh1 : τh < 1)
    (hAL : 0 < AL) (hA : AL < AH) :
    oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL μ0 ↔ oligDemoc_mubar α τh AH AL < μ0 :=
  oligDemoc_YD_lt_YE_iff hα0 hβ0 hτh1 hAL hA

/-- Acemoglu, MS p. 1050: `μ̄(0) > M` iff Condition 23.2 holds. -/
theorem oligDemoc_mubar_gt_M_iff {α τh AH AL M : ℝ} (hAL : 0 < AL) (hA : AL < AH) :
    M < oligDemoc_mubar α τh AH AL ↔ oligDemoc_cond232 α τh (AL / AH) M := by
  have hAH : 0 < AH := hAL.trans hA
  have hr : 0 < 1 - AL / AH := by rw [sub_pos, div_lt_one hAH]; exact hA
  unfold oligDemoc_mubar oligDemoc_cond232
  rw [lt_div_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Condition 23.2, MS p. 1049: Condition 23.2 holds iff democratic output exceeds the
limit `Y^E_∞` of oligarchic output (23.30). -/
theorem condition_23_2 {α β τh AH AL M : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hτh1 : τh < 1)
    (hAL : 0 < AL) (hA : AL < AH) :
    oligDemoc_cond232 α τh (AL / AH) M ↔
      β ^ (α / (1 - α)) / α * (AL + M * (AH - AL)) < oligDemoc_YD α β τh AH := by
  have e : β ^ (α / (1 - α)) / α * (AL + M * (AH - AL)) = oligDemoc_YE α β AH AL M := by
    unfold oligDemoc_YE; ring
  rw [e, oligDemoc_YE_lt_YD_iff hα0 hβ0 hτh1 hAL hA, oligDemoc_mubar_gt_M_iff hAL hA]

/-- Acemoglu, Proposition 23.6(1), MS p. 1050: "leapfrogging is more likely when `τ̂`, `A^L/A^H`
and `M` are low": the set of parameters satisfying Condition 23.2 is a lower set in
`(τ̂, A^L/A^H, M)`. -/
theorem oligDemoc_cond232_mono {α τh τh' r r' M M' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτh1 : τh ≤ 1) (hτ : τh' ≤ τh) (hr1 : r ≤ 1) (hr : r' ≤ r) (hM1 : M' ≤ 1) (hM : M' ≤ M)
    (h : oligDemoc_cond232 α τh r M) : oligDemoc_cond232 α τh' r' M' := by
  unfold oligDemoc_cond232 at *
  have ha : 0 ≤ α / (1 - α) := div_nonneg hα0.le (by linarith)
  have hs : (1 - τh) ^ (α / (1 - α)) ≤ (1 - τh') ^ (α / (1 - α)) :=
    Real.rpow_le_rpow (by linarith) (by linarith) ha
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 1 - M' by linarith),
    mul_le_mul_of_nonneg_right hM (show 0 ≤ 1 - r by linarith)]

end OligDemocOutput

section OligDemocProposition236

/-- A nonincreasing sequence that starts at or above `c` and eventually falls below `c` crosses
`c` exactly once. -/
theorem oligDemoc_cutoff {u : ℕ → ℝ} {c : ℝ} (hu : Antitone u) (h0 : c ≤ u 0)
    (hev : ∃ t, u t < c) : ∃ t0, ∀ t, (t ≤ t0 → c ≤ u t) ∧ (t0 < t → u t < c) := by
  classical
  have hn : Nat.find hev ≠ 0 := by
    intro h
    have := Nat.find_spec hev
    rw [h] at this
    linarith
  refine ⟨Nat.find hev - 1, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have : t < Nat.find hev := by omega
    exact not_lt.1 (Nat.find_min hev this)
  · exact (hu (show Nat.find hev ≤ t by omega)).trans_lt (Nat.find_spec hev)

/-- Acemoglu, Proposition 23.6, MS p. 1050, the case `μ(0) > max{M, μ̄(0)}` (part (2), first
claim; part (1) is the special case `μ(0) = 1`): with `σ^H > σ^L`, oligarchy produces more at
`t = 0`; if Condition 23.2 fails it produces more at every date; if Condition 23.2 holds there is
`t'` with `Y^E(t) ≥ Y^D` for `t ≤ t'` and `Y^E(t) < Y^D` for `t > t'` (leapfrogging). -/
theorem proposition_23_6_2_above {α β σH σL AH AL τh μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL < σH) (hAL : 0 < AL) (hA : AL < AH)
    (hτh1 : τh < 1) (hM : oligDemoc_M σH σL < μ0) (hbar : oligDemoc_mubar α τh AH AL < μ0) :
    oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 0) ∧
    (¬ oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) →
      ∀ t, oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) ∧
    (oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) →
      ∃ t0, ∀ t, (t ≤ t0 → oligDemoc_YD α β τh AH ≤
          oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) ∧
        (t0 < t → oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t) < oligDemoc_YD α β τh AH)) := by
  have hσH0 : 0 < σH := hσL0.trans hσ
  have hσL1 : σL < 1 := hσ.trans hσH1
  refine ⟨(oligDemoc_YD_lt_YE_iff hα0 hβ0 hτh1 hAL hA).2 hbar, fun hc t => ?_, fun hc => ?_⟩
  · rw [← oligDemoc_mubar_gt_M_iff hAL hA, not_lt] at hc
    rw [oligDemoc_YD_lt_YE_iff hα0 hβ0 hτh1 hAL hA, oligDemoc_mu_eq hσH1 hσL0]
    have := mul_pos (pow_pos (show 0 < σH - σL by linarith) t) (show 0 < μ0 - oligDemoc_M σH σL
      by linarith)
    linarith
  · rw [← oligDemoc_mubar_gt_M_iff hAL hA] at hc
    have hev : ∃ t, oligDemoc_mu σH σL μ0 t < oligDemoc_mubar α τh AH AL :=
      ((oligDemoc_mu_tendsto hσH0 hσH1 hσL0 hσL1).eventually (gt_mem_nhds hc)).exists
    obtain ⟨t0, ht0⟩ := oligDemoc_cutoff (oligDemoc_mu_antitone hσH1 hσL0 hσ.le hM.le)
      hbar.le hev
    refine ⟨t0, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [← not_lt, oligDemoc_YE_lt_YD_iff hα0 hβ0 hτh1 hAL hA, not_lt]
      exact (ht0 t).1 ht
    · exact (oligDemoc_YE_lt_YD_iff hα0 hβ0 hτh1 hAL hA).2 ((ht0 t).2 ht)

/-- Acemoglu, Proposition 23.6(1) and Exercise 23.9, MS p. 1050: with `μ(0) = 1`, `τ̂ ∈ (0, 1)` and
`σ^H > σ^L`: `Y^E(0) > Y^D`; without Condition 23.2, `Y^E(t) > Y^D` for all `t`; with it,
democracy leapfrogs oligarchy after some `t'`; and Condition 23.2 is easier to satisfy for lower
`τ̂`, `A^L/A^H`, `M`. -/
theorem proposition_23_6_1 {α β σH σL AH AL τh : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL < σH) (hAL : 0 < AL) (hA : AL < AH)
    (hτh0 : 0 < τh) (hτh1 : τh < 1) :
    oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL 1 0) ∧
    (¬ oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) →
      ∀ t, oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL 1 t)) ∧
    (oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) →
      ∃ t0, ∀ t, (t ≤ t0 → oligDemoc_YD α β τh AH ≤
          oligDemoc_YE α β AH AL (oligDemoc_mu σH σL 1 t)) ∧
        (t0 < t → oligDemoc_YE α β AH AL (oligDemoc_mu σH σL 1 t) < oligDemoc_YD α β τh AH)) ∧
    (∀ τh' r' M', τh' ≤ τh → r' ≤ AL / AH → M' ≤ oligDemoc_M σH σL →
      oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) → oligDemoc_cond232 α τh' r' M') := by
  have hAH : 0 < AH := hAL.trans hA
  have hMm := oligDemoc_M_mem hσH1 hσL0
  have hbar : oligDemoc_mubar α τh AH AL < 1 := by
    have hr : 0 < 1 - AL / AH := by rw [sub_pos, div_lt_one hAH]; exact hA
    have hs : (1 - τh) ^ (α / (1 - α)) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (div_pos hα0 (by linarith))
    unfold oligDemoc_mubar
    rw [div_lt_one hr]
    linarith
  obtain ⟨h1, h2, h3⟩ := proposition_23_6_2_above (β := β) hα0 hβ0 hσH1 hσL0 hσ hAL hA hτh1
    hMm.2 hbar
  refine ⟨h1, h2, h3, fun τh' r' M' hτ hr hM hc => ?_⟩
  exact oligDemoc_cond232_mono hα0 hα1 hτh1.le hτ ((div_lt_one hAH).2 hA).le hr
    (hM.trans hMm.2.le) hM hc

/-- Acemoglu, Proposition 23.6(2), second claim, MS p. 1050: with `σ^H ≥ σ^L`, if Condition 23.2
holds and `μ(0) < μ̄(0)`, oligarchic output is below democratic output at every date. -/
theorem proposition_23_6_2_below {α β σH σL AH AL τh μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL ≤ σH) (hAL : 0 < AL) (hA : AL < AH)
    (hτh1 : τh < 1) (hc : oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL))
    (hbar : μ0 < oligDemoc_mubar α τh AH AL) :
    ∀ t, oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t) < oligDemoc_YD α β τh AH := by
  intro t
  rw [← oligDemoc_mubar_gt_M_iff hAL hA] at hc
  rw [oligDemoc_YE_lt_YD_iff hα0 hβ0 hτh1 hAL hA, oligDemoc_mu_eq hσH1 hσL0]
  have hq0 : 0 ≤ (σH - σL) ^ t := pow_nonneg (by linarith) t
  have hq1 : (σH - σL) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rcases le_or_gt (oligDemoc_M σH σL) μ0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ μ0 - oligDemoc_M σH σL by linarith)]
  · nlinarith [mul_nonneg hq0 (show 0 ≤ oligDemoc_M σH σL - μ0 by linarith)]

/-- Acemoglu, Proposition 23.6(2), third claim, MS p. 1050, is false: "if Condition 23.2 does not
hold and `μ(0) < M`, then `Y^E(t) > Y^D` for all `t`". Counterexample (all standing assumptions,
Condition 23.1, Condition 23.2 failing strictly): `α = β = 1/2`, `σ^H = 3/5`, `σ^L = 2/5`
(`M = 1/2`), `A^H = 2`, `A^L = 1`, `L̄ = 3`, `τ̂ = 1/3`, `μ(0) = 0`: `Y^E(0) = 1 < Y^D = 4/3`. -/
theorem proposition_23_6_2_printed_false :
    ¬ (∀ (α β σH σL AH AL Lbar τh μ0 : ℝ), 0 < α → α < 1 → 0 < β → β < 1 → 0 < σL →
      σL < σH → σH < 1 → 0 < AL → AL < AH → 2 < Lbar → 1 < oligDemoc_M σH σL * Lbar →
      0 < τh → τh < 1 → oligDemoc_cond231 Lbar AH AL →
      ¬ oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) → 0 ≤ μ0 → μ0 < oligDemoc_M σH σL →
      ∀ t, oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t)) := by
  intro h
  have := h (1 / 2) (1 / 2) (3 / 5) (2 / 5) 2 1 3 (1 / 3) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by unfold oligDemoc_M; norm_num) (by norm_num) (by norm_num)
    (by unfold oligDemoc_cond231; norm_num)
    (by unfold oligDemoc_cond232 oligDemoc_M; norm_num) le_rfl
    (by unfold oligDemoc_M; norm_num) 0
  unfold oligDemoc_YD oligDemoc_YE oligDemoc_mu at this
  norm_num at this

/-- Proposition 23.6(2), third claim, corrected: with `σ^H ≥ σ^L`, if `μ̄(0) < μ(0) ≤ M` (which
forces Condition 23.2 to fail), then `Y^E(t) > Y^D` for all `t`. -/
theorem proposition_23_6_2_corrected {α β σH σL AH AL τh μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσ : σL ≤ σH) (hAL : 0 < AL) (hA : AL < AH)
    (hτh1 : τh < 1) (hbar : oligDemoc_mubar α τh AH AL < μ0) (hM : μ0 ≤ oligDemoc_M σH σL) :
    ¬ oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) ∧
    ∀ t, oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t) := by
  refine ⟨fun hc => ?_, fun t => ?_⟩
  · rw [← oligDemoc_mubar_gt_M_iff hAL hA] at hc
    linarith
  · rw [oligDemoc_YD_lt_YE_iff hα0 hβ0 hτh1 hAL hA, oligDemoc_mu_eq hσH1 hσL0]
    have hq1 : (σH - σL) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ oligDemoc_M σH σL - μ0 by linarith)]

/-- Proposition 23.6(2), third claim, "eventually" version: if Condition 23.2 fails strictly
(`(1 − τ̂)^{α/(1−α)} < r + M(1 − r)`), then from some date on `Y^E(t) > Y^D`, whatever `μ(0)`. -/
theorem proposition_23_6_2_eventually {α β σH σL AH AL τh μ0 : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσL1 : σL < 1) (hAL : 0 < AL)
    (hA : AL < AH) (hτh1 : τh < 1)
    (hc : (1 - τh) ^ (α / (1 - α)) < AL / AH + oligDemoc_M σH σL * (1 - AL / AH)) :
    ∀ᶠ t in atTop, oligDemoc_YD α β τh AH < oligDemoc_YE α β AH AL (oligDemoc_mu σH σL μ0 t) := by
  have hAH : 0 < AH := hAL.trans hA
  have hlt : oligDemoc_mubar α τh AH AL < oligDemoc_M σH σL := by
    have hr : 0 < 1 - AL / AH := by rw [sub_pos, div_lt_one hAH]; exact hA
    unfold oligDemoc_mubar
    rw [div_lt_iff₀ hr]
    linarith
  filter_upwards [(oligDemoc_mu_tendsto (μ0 := μ0) hσH0 hσH1 hσL0 hσL1).eventually
    (lt_mem_nhds hlt)] with t ht
  exact (oligDemoc_YD_lt_YE_iff hα0 hβ0 hτh1 hAL hA).2 ht

end OligDemocProposition236

section OligDemocWelfare

/-- Acemoglu, MS p. 1053: the value of every agent in democracy,
`W^L = [(α⁻¹(1 − α)(1 − τ̂) + α⁻¹τ̂)(β(1 − τ̂))^{α/(1−α)}A^H]/(1 − β)`. -/
noncomputable def oligDemoc_WD (α β τh AH : ℝ) : ℝ :=
  1 / (1 - β) * (((1 - α) / α * (1 - τh) + τh / α) * (β * (1 - τh)) ^ (α / (1 - α)) * AH)

/-- (23.22) with the corrected (23.23): `W^L = (w^D + T^D)/(1 − β)` with the zero-rent wage
`w^D = (1 − α)(1 − τ̂)Y^D` and transfers `T^D = τ̂Y^D`. -/
theorem oligDemoc_WD_eq (α β τh AH : ℝ) :
    oligDemoc_WD α β τh AH =
      ((1 - α) * (1 - τh) * oligDemoc_YD α β τh AH + τh * oligDemoc_YD α β τh AH) / (1 - β) := by
  unfold oligDemoc_WD oligDemoc_YD
  ring

/-- The democratic wage `(1 − α)(1 − τ̂)Y^D` leaves high-skill entrepreneurs zero rents:
`L̄(π^H(τ̂) − w^D) = 0`. -/
theorem oligDemoc_wD_zero_rent {α β τh AH Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hAH : 0 < AH) (hτh1 : τh < 1) :
    Lbar * (elite_netRev α β AH τh - (1 - α) * (1 - τh) * oligDemoc_YD α β τh AH) = 0 := by
  rw [elite_netRev_eq' hα0 hα1 hβ0 hAH hτh1.le, oligDemoc_YD_eq hβ0 hτh1,
    Real.rpow_add (by linarith), Real.rpow_one]
  ring

/-- Acemoglu, MS p. 1054: workers (value `0` in oligarchy) are better off in democracy. -/
theorem oligDemoc_WD_pos {α β τh AH : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hAH : 0 < AH) (hτh0 : 0 ≤ τh) (hτh1 : τh < 1) : 0 < oligDemoc_WD α β τh AH := by
  unfold oligDemoc_WD
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - α := by linarith
  have h3 : 0 < 1 - τh := by linarith
  have h4 : 0 < (β * (1 - τh)) ^ (α / (1 - α)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- `((1 − α)(1 − τ) + τ)(1 − τ)^{α/(1−α)} ≤ 1 − α` for `τ < 1` (via `1 + x ≤ eˣ`). -/
theorem oligDemoc_democ_factor_le {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ1 : τ < 1) :
    ((1 - α) * (1 - τ) + τ) * (1 - τ) ^ (α / (1 - α)) ≤ 1 - α := by
  set a := α / (1 - α) with ha
  have h1α : 0 < 1 - α := by linarith
  have ha0 : 0 ≤ a := div_nonneg hα0.le h1α.le
  have e : (1 - α) * (1 - τ) + τ = (1 - α) * (1 + a * τ) := by rw [ha]; field_simp; ring
  have h1 : (1 - τ) ^ a ≤ Real.exp (-τ * a) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) (Real.one_sub_le_exp_neg τ) ha0
  have h2 : 1 + a * τ ≤ Real.exp (a * τ) := by linarith [Real.add_one_le_exp (a * τ)]
  have h3 : (1 + a * τ) * (1 - τ) ^ a ≤ Real.exp (a * τ) * Real.exp (-τ * a) :=
    mul_le_mul h2 h1 (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  rw [← Real.exp_add, show a * τ + -τ * a = 0 by ring, Real.exp_zero] at h3
  rw [e, mul_assoc]
  nlinarith

/-- Acemoglu, MS p. 1054: high-skill elites are always better off in oligarchy, `W^L < Ṽ^H`
(using `M L̄ > 1`). -/
theorem oligDemoc_WD_lt_VH {α β σH σL AH AL Lbar τh : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hML : 1 < oligDemoc_M σH σL * Lbar) (hτh1 : τh < 1) :
    oligDemoc_WD α β τh AH < oligDemoc_VH α β σH σL AH AL Lbar := by
  have hAH : 0 < AH := hAL.trans hA
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have h1β : 0 < 1 - β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hb := Real.rpow_pos_of_pos hβ0 (α / (1 - α))
  have hf := oligDemoc_democ_factor_le hα0 hα1 hτh1
  have hK : 0 < β ^ (α / (1 - α)) * AH / (α * (1 - β)) := by positivity
  have hM := oligDemoc_M_mem hσH1 hσL0
  have hLpos : 0 < Lbar := by
    by_contra hc; push Not at hc; nlinarith [hM.1]
  -- `X_H ≥ M`
  have hXH : oligDemoc_M σH σL ≤
      ((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (AH * (1 - β * (σH - σL))) := by
    unfold oligDemoc_M
    have h1 : 0 < 1 - σH + σL := by linarith
    rw [div_le_div_iff₀ h1 (by positivity)]
    nlinarith [mul_pos (mul_pos hAH h1β) (show 0 < 1 - σH by linarith),
      mul_pos (mul_pos hβ0 (show 0 < 1 - σH by linarith)) hAL]
  have eW : oligDemoc_WD α β τh AH = β ^ (α / (1 - α)) * AH / (α * (1 - β)) *
      (((1 - α) * (1 - τh) + τh) * (1 - τh) ^ (α / (1 - α))) := by
    unfold oligDemoc_WD
    rw [Real.mul_rpow hβ0.le (by linarith)]
    field_simp
  have eV : oligDemoc_VH α β σH σL AH AL Lbar = β ^ (α / (1 - α)) * AH / (α * (1 - β)) *
      ((1 - α) * (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (AH * (1 - β * (σH - σL))) *
        Lbar)) := by
    unfold oligDemoc_VH oligDemoc_coef
    field_simp
  rw [eW, eV, mul_lt_mul_iff_of_pos_left hK]
  have : 1 < ((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (AH * (1 - β * (σH - σL))) * Lbar :=
    lt_of_lt_of_le hML (mul_le_mul_of_nonneg_right hXH hLpos.le)
  nlinarith

/-- The term `X = [(1 − βσ^H)A^L/A^H + βσ^L]/(1 − β(σ^H − σ^L))` of (23.32). -/
noncomputable def oligDemoc_X (β σH σL AH AL : ℝ) : ℝ :=
  ((1 - β * σH) * (AL / AH) + β * σL) / (1 - β * (σH - σL))

/-- Corrected (23.32): `X L̄ < ((1 − τ̂) + τ̂/(1 − α))(1 − τ̂)^{α/(1−α)}`. -/
def oligDemoc_eq2332 (α β σH σL AH AL Lbar τh : ℝ) : Prop :=
  oligDemoc_X β σH σL AH AL * Lbar < ((1 - τh) + τh / (1 - α)) * (1 - τh) ^ (α / (1 - α))

/-- (23.32) as printed: `X L̄ < ((1 − τ̂) + τ̂/(1 − α))(β(1 − τ̂))^{α/(1−α)}`. -/
def oligDemoc_eq2332_printed (α β σH σL AH AL Lbar τh : ℝ) : Prop :=
  oligDemoc_X β σH σL AH AL * Lbar < ((1 - τh) + τh / (1 - α)) * (β * (1 - τh)) ^ (α / (1 - α))

/-- Acemoglu, Proposition 23.7 and Exercise 23.11(1), MS p. 1054, sharp form: low-skill elites are
better off in democracy, `Ṽ^L < W^L`, iff the corrected (23.32) holds. -/
theorem proposition_23_7_iff {α β σH σL AH AL Lbar τh : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hτh1 : τh < 1) :
    oligDemoc_VL α β σH σL AH AL Lbar < oligDemoc_WD α β τh AH ↔
      oligDemoc_eq2332 α β σH σL AH AL Lbar τh := by
  have hAH : 0 < AH := hAL.trans hA
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have h1β : 0 < 1 - β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hb := Real.rpow_pos_of_pos hβ0 (α / (1 - α))
  have hK : 0 < β ^ (α / (1 - α)) * AH * (1 - α) / (α * (1 - β)) := by positivity
  have eW : oligDemoc_WD α β τh AH = β ^ (α / (1 - α)) * AH * (1 - α) / (α * (1 - β)) *
      (((1 - τh) + τh / (1 - α)) * (1 - τh) ^ (α / (1 - α))) := by
    unfold oligDemoc_WD
    rw [Real.mul_rpow hβ0.le (by linarith)]
    field_simp
  have eV : oligDemoc_VL α β σH σL AH AL Lbar = β ^ (α / (1 - α)) * AH * (1 - α) / (α * (1 - β)) *
      (oligDemoc_X β σH σL AH AL * Lbar) := by
    unfold oligDemoc_VL oligDemoc_coef oligDemoc_X
    field_simp
  rw [eW, eV, mul_lt_mul_iff_of_pos_left hK]
  rfl

/-- Acemoglu, Proposition 23.7, MS p. 1054, as printed: the printed (23.32) implies the corrected
one (its right-hand side carries an extra factor `β^{α/(1−α)} ≤ 1`), so it is sufficient for
`Ṽ^L < W^L`. -/
theorem proposition_23_7 {α β σH σL AH AL Lbar τh : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hτh0 : 0 ≤ τh) (hτh1 : τh < 1)
    (h : oligDemoc_eq2332_printed α β σH σL AH AL Lbar τh) :
    oligDemoc_VL α β σH σL AH AL Lbar < oligDemoc_WD α β τh AH := by
  rw [proposition_23_7_iff hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hτh1]
  unfold oligDemoc_eq2332_printed at h
  unfold oligDemoc_eq2332
  have h1α : 0 < 1 - α := by linarith
  have ha : 0 ≤ α / (1 - α) := div_nonneg hα0.le h1α.le
  have hle : (β * (1 - τh)) ^ (α / (1 - α)) ≤ (1 - τh) ^ (α / (1 - α)) :=
    Real.rpow_le_rpow (mul_nonneg hβ0.le (by linarith)) (by nlinarith) ha
  have hpos : 0 ≤ (1 - τh) + τh / (1 - α) := by
    have := div_nonneg hτh0 h1α.le; linarith
  exact h.trans_le (mul_le_mul_of_nonneg_left hle hpos)

/-- Acemoglu (23.32) as printed, MS p. 1054, is not the condition for `Ṽ^L < W^L`: with
`α = β = 1/2`, `σ^H = 99/100`, `σ^L = 1/2000`, `A^H = 100`, `A^L = 1`, `L̄ = 101/2`,
`τ̂ = 1/10` (standing assumptions and Condition 23.1 hold), low-skill elites prefer democracy
but the printed (23.32) fails. -/
theorem equation_23_32_printed_false :
    ¬ (∀ (α β σH σL AH AL Lbar τh : ℝ), 0 < α → α < 1 → 0 < β → β < 1 → 0 < σL → σL < σH →
      σH < 1 → 0 < AL → AL < AH → 2 < Lbar → 1 < oligDemoc_M σH σL * Lbar → 0 < τh → τh < 1 →
      oligDemoc_cond231 Lbar AH AL →
      oligDemoc_VL α β σH σL AH AL Lbar < oligDemoc_WD α β τh AH →
      oligDemoc_eq2332_printed α β σH σL AH AL Lbar τh) := by
  intro h
  have hV : oligDemoc_VL (1 / 2) (1 / 2) (99 / 100) (1 / 2000) 100 1 (101 / 2) <
      oligDemoc_WD (1 / 2) (1 / 2) (1 / 10) 100 := by
    rw [proposition_23_7_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)]
    unfold oligDemoc_eq2332 oligDemoc_X
    norm_num
  have := h (1 / 2) (1 / 2) (99 / 100) (1 / 2000) 100 1 (101 / 2) (1 / 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) (by unfold oligDemoc_M; norm_num) (by norm_num) (by norm_num)
    (by unfold oligDemoc_cond231; norm_num) hV
  unfold oligDemoc_eq2332_printed oligDemoc_X at this
  norm_num at this

/-- Acemoglu, Exercise 23.11(2), MS p. 1092: Condition 23.1 and (23.32) (printed, hence also
corrected) can hold together with all standing assumptions (`M L̄ > 1`, `L̄ > 2`); in the example
Condition 23.2 and `M < 1/2` (the case of Proposition 23.8) hold as well:
`α = 1/2`, `β = 9/10`, `σ^H = 99/100`, `σ^L = 1/2000`, `A^H = 100`, `A^L = 1`, `L̄ = 101/2`,
`τ̂ = 1/10`. -/
theorem exercise_23_11_2 :
    ∃ (α β σH σL AH AL Lbar τh : ℝ), 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < σL ∧ σL < σH ∧
      σH < 1 ∧ 0 < AL ∧ AL < AH ∧ 2 < Lbar ∧ 1 < oligDemoc_M σH σL * Lbar ∧ 0 < τh ∧ τh < 1 ∧
      oligDemoc_cond231 Lbar AH AL ∧ oligDemoc_eq2332_printed α β σH σL AH AL Lbar τh ∧
      oligDemoc_eq2332 α β σH σL AH AL Lbar τh ∧
      oligDemoc_cond232 α τh (AL / AH) (oligDemoc_M σH σL) ∧ oligDemoc_M σH σL < 1 / 2 := by
  refine ⟨1 / 2, 9 / 10, 99 / 100, 1 / 2000, 100, 1, 101 / 2, 1 / 10, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, one_pos, by norm_num,
    by norm_num, by unfold oligDemoc_M; norm_num, by norm_num, by norm_num,
    by unfold oligDemoc_cond231; norm_num, ?_, ?_, ?_, by unfold oligDemoc_M; norm_num⟩
  · unfold oligDemoc_eq2332_printed oligDemoc_X; norm_num
  · unfold oligDemoc_eq2332 oligDemoc_X; norm_num
  · unfold oligDemoc_cond232 oligDemoc_M; norm_num

end OligDemocWelfare

section OligDemocNewTechnology

/-- Values are linear in productivity: a technology `ψ` times as productive scales `Ṽ^H`. -/
theorem oligDemoc_VH_scale (α β σH σL AH AL Lbar ψ : ℝ) :
    oligDemoc_VH α β σH σL (ψ * AH) (ψ * AL) Lbar = ψ * oligDemoc_VH α β σH σL AH AL Lbar := by
  unfold oligDemoc_VH; ring

theorem oligDemoc_VL_scale (α β σH σL AH AL Lbar ψ : ℝ) :
    oligDemoc_VL α β σH σL (ψ * AH) (ψ * AL) Lbar = ψ * oligDemoc_VL α β σH σL AH AL Lbar := by
  unfold oligDemoc_VL; ring

/-- Expected value, with the new technology (productivity factor 1), of an incumbent whose new-
technology skill is uncorrelated with the old one: high with probability `m̂`, Markov
persistence `σ̂^H, σ̂^L`. -/
noncomputable def oligDemoc_Enew (α β σhH σhL mh AH AL Lbar : ℝ) : ℝ :=
  mh * oligDemoc_VH α β σhH σhL AH AL Lbar + (1 - mh) * oligDemoc_VL α β σhH σhL AH AL Lbar

/-- The switching threshold `ψ̄ = Ṽ^H/Ê` of a high-skill (old technology) incumbent. -/
noncomputable def oligDemoc_psibar (α β σH σL σhH σhL mh AH AL Lbar : ℝ) : ℝ :=
  oligDemoc_VH α β σH σL AH AL Lbar / oligDemoc_Enew α β σhH σhL mh AH AL Lbar

theorem oligDemoc_Enew_pos {α β σhH σhL mh AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σhH < 1) (hσL0 : 0 < σhL) (hAL : 0 < AL)
    (hA : AL < AH) (hL : 0 < Lbar) (hm0 : 0 ≤ mh) (hm1 : mh ≤ 1) :
    0 < oligDemoc_Enew α β σhH σhL mh AH AL Lbar := by
  have h1 := oligDemoc_VH_pos (α := α) (σH := σhH) (σL := σhL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL (hAL.trans hA) hL
  have h2 := oligDemoc_VL_pos (α := α) (σH := σhH) (σL := σhL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL (hAL.trans hA) hL
  unfold oligDemoc_Enew
  nlinarith [mul_nonneg hm0 h1.le, mul_nonneg (show 0 ≤ 1 - mh by linarith) h2.le]

/-- Acemoglu, Exercise 23.12(1), MS p. 1092: if `ψ > ψ̄`, every incumbent (high or low skill in
the old technology) strictly gains by switching, and the barrier needed to keep wages at zero,
`ψV̂^H/L̄`, exceeds the old `b^E = Ṽ^H/L̄` (entry barriers are raised). -/
theorem exercise_23_12_1 {α β σH σL σhH σhL mh AH AL Lbar ψ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hσhH1 : σhH < 1)
    (hσhL0 : 0 < σhL) (hAL : 0 < AL) (hA : AL < AH) (hL : 0 < Lbar) (hm0 : 0 ≤ mh)
    (hm1 : mh ≤ 1) (hψ : oligDemoc_psibar α β σH σL σhH σhL mh AH AL Lbar < ψ) :
    oligDemoc_VH α β σH σL AH AL Lbar < ψ * oligDemoc_Enew α β σhH σhL mh AH AL Lbar ∧
    oligDemoc_VL α β σH σL AH AL Lbar < ψ * oligDemoc_Enew α β σhH σhL mh AH AL Lbar ∧
    oligDemoc_bE α β σH σL AH AL Lbar <
      oligDemoc_VH α β σhH σhL (ψ * AH) (ψ * AL) Lbar / Lbar := by
  have hE := oligDemoc_Enew_pos (α := α) (β := β) (σhH := σhH) (σhL := σhL) (AH := AH) (AL := AL)
    (Lbar := Lbar) hα0 hα1 hβ0 hβ1 hσhH1 hσhL0 hAL hA hL hm0 hm1
  have h1 : oligDemoc_VH α β σH σL AH AL Lbar < ψ * oligDemoc_Enew α β σhH σhL mh AH AL Lbar := by
    unfold oligDemoc_psibar at hψ
    rwa [div_lt_iff₀ hE] at hψ
  have hlt := oligDemoc_VL_lt_VH (α := α) (σH := σH) (σL := σL) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hA hL
  have hltn := oligDemoc_VL_lt_VH (α := α) (σH := σhH) (σL := σhL) hα0 hα1 hβ0 hβ1 hσhH1 hσhL0
    hA hL
  have hψ0 : 0 < ψ := by
    have := oligDemoc_VH_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1 hσH1
      hσL0 hAL (hAL.trans hA) hL
    by_contra hc; push Not at hc; nlinarith
  have hEle : oligDemoc_Enew α β σhH σhL mh AH AL Lbar ≤ oligDemoc_VH α β σhH σhL AH AL Lbar := by
    unfold oligDemoc_Enew
    nlinarith [mul_le_mul_of_nonneg_left hltn.le (show 0 ≤ 1 - mh by linarith)]
  refine ⟨h1, hlt.trans h1, ?_⟩
  unfold oligDemoc_bE
  rw [oligDemoc_VH_scale]
  apply div_lt_div_of_pos_right _ hL
  nlinarith [mul_le_mul_of_nonneg_left hEle hψ0.le]

/-- Acemoglu, Exercise 23.12(2), MS p. 1092: if `ψ < ψ̄`, high-skill incumbents keep the old
technology, and low-skill incumbents switch iff `ψ > Ṽ^L/Ê`. When new skills follow the old
process (`σ̂ = σ`) and are drawn from its stationary distribution (`m̂ = M`), `Ṽ^L/Ê < 1 < ψ̄`, so
for every `ψ ∈ (1, ψ̄)` exactly the low-skill incumbents switch, and the zero-wage barrier rises. -/
theorem exercise_23_12_2 {α β σH σL σhH σhL mh AH AL Lbar ψ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσhH1 : σhH < 1) (hσhL0 : 0 < σhL) (hAL : 0 < AL)
    (hA : AL < AH) (hL : 0 < Lbar) (hm0 : 0 ≤ mh) (hm1 : mh ≤ 1)
    (hψ : ψ < oligDemoc_psibar α β σH σL σhH σhL mh AH AL Lbar) :
    ψ * oligDemoc_Enew α β σhH σhL mh AH AL Lbar < oligDemoc_VH α β σH σL AH AL Lbar ∧
    (oligDemoc_VL α β σH σL AH AL Lbar < ψ * oligDemoc_Enew α β σhH σhL mh AH AL Lbar ↔
      oligDemoc_VL α β σH σL AH AL Lbar / oligDemoc_Enew α β σhH σhL mh AH AL Lbar < ψ) := by
  have hE := oligDemoc_Enew_pos (α := α) (β := β) (σhH := σhH) (σhL := σhL) (AH := AH) (AL := AL)
    (Lbar := Lbar) hα0 hα1 hβ0 hβ1 hσhH1 hσhL0 hAL hA hL hm0 hm1
  unfold oligDemoc_psibar at hψ
  rw [lt_div_iff₀ hE] at hψ
  refine ⟨hψ, ?_⟩
  rw [div_lt_iff₀ hE, mul_comm]

/-- Exercise 23.12(2), the nonvacuous case `σ̂ = σ`, `m̂ = M`: `Ṽ^L/Ê < 1 < ψ̄`, and for `ψ > 1`
the new zero-wage barrier `ψṼ^H/L̄` exceeds the old one. -/
theorem exercise_23_12_2_instance {α β σH σL AH AL Lbar ψ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL) (hA : AL < AH)
    (hL : 0 < Lbar) (hψ : 1 < ψ) :
    oligDemoc_VL α β σH σL AH AL Lbar /
        oligDemoc_Enew α β σH σL (oligDemoc_M σH σL) AH AL Lbar < 1 ∧
    1 < oligDemoc_psibar α β σH σL σH σL (oligDemoc_M σH σL) AH AL Lbar ∧
    oligDemoc_bE α β σH σL AH AL Lbar < oligDemoc_VH α β σH σL (ψ * AH) (ψ * AL) Lbar / Lbar := by
  have hM := oligDemoc_M_mem hσH1 hσL0
  have hE := oligDemoc_Enew_pos (α := α) (β := β) (σhH := σH) (σhL := σL) (AH := AH) (AL := AL)
    (Lbar := Lbar) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hL hM.1.le hM.2.le
  have hlt := oligDemoc_VL_lt_VH (α := α) (σH := σH) (σL := σL) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hA hL
  have hVH := oligDemoc_VH_pos (α := α) (σH := σH) (σL := σL) (Lbar := Lbar) hα0 hα1 hβ0 hβ1
    hσH1 hσL0 hAL (hAL.trans hA) hL
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_one hE]; unfold oligDemoc_Enew; nlinarith [mul_pos hM.1 (sub_pos.2 hlt)]
  · unfold oligDemoc_psibar
    rw [one_lt_div hE]; unfold oligDemoc_Enew
    nlinarith [mul_pos (sub_pos.2 hM.2) (sub_pos.2 hlt)]
  · unfold oligDemoc_bE
    rw [oligDemoc_VH_scale]
    exact div_lt_div_of_pos_right (by nlinarith) hL

/-- Acemoglu, Exercise 23.12(3), MS p. 1092: democracy sets no barriers, so the new technology is
run by agents with high skill in it; output, the wage and the common value all scale by `ψ`. -/
theorem exercise_23_12_3 {α β τh AH ψ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hAH : 0 < AH)
    (hτh1 : τh < 1) (hψ : 1 < ψ) :
    oligDemoc_YD α β τh (ψ * AH) = ψ * oligDemoc_YD α β τh AH ∧
    oligDemoc_WD α β τh (ψ * AH) = ψ * oligDemoc_WD α β τh AH ∧
    oligDemoc_YD α β τh AH < oligDemoc_YD α β τh (ψ * AH) := by
  refine ⟨by unfold oligDemoc_YD; ring, by unfold oligDemoc_WD; ring, ?_⟩
  have : 0 < oligDemoc_YD α β τh AH := by
    unfold oligDemoc_YD
    exact mul_pos (div_pos (Real.rpow_pos_of_pos (mul_pos hβ0 (by linarith)) _) hα0) hAH
  rw [show oligDemoc_YD α β τh (ψ * AH) = ψ * oligDemoc_YD α β τh AH by
    unfold oligDemoc_YD; ring]
  nlinarith

/-- Acemoglu, Exercise 23.12(4), MS p. 1092 (the formal part): after an arrival with `ψ > ψ̄`, all
incumbents run the new technology with uncorrelated skills, so the oligarchy's share of
high-skill entrepreneurs drops to `m̂` and its output is `ψY^E(m̂)`, while democracy produces
`ψY^D`. Democracy is ahead iff `m̂ < μ̄(0)`; with `σ̂ = σ` and `m̂ = M` this is exactly Condition
23.2, so under Condition 23.2 democracy overtakes oligarchy immediately; and if the oligarchy had
`μ > m̂`, its output relative to democracy falls. -/
theorem exercise_23_12_4 {α β τh AH AL mh μ ψ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hτh1 : τh < 1)
    (hAL : 0 < AL) (hA : AL < AH) (hψ : 0 < ψ) :
    (oligDemoc_YE α β (ψ * AH) (ψ * AL) mh < oligDemoc_YD α β τh (ψ * AH) ↔
      mh < oligDemoc_mubar α τh AH AL) ∧
    (oligDemoc_YE α β (ψ * AH) (ψ * AL) mh < oligDemoc_YD α β τh (ψ * AH) ↔
      oligDemoc_cond232 α τh (AL / AH) mh) ∧
    (mh < μ → oligDemoc_YE α β (ψ * AH) (ψ * AL) mh / oligDemoc_YD α β τh (ψ * AH) <
      oligDemoc_YE α β AH AL μ / oligDemoc_YD α β τh AH) := by
  have hAH : 0 < AH := hAL.trans hA
  have eE : oligDemoc_YE α β (ψ * AH) (ψ * AL) mh = ψ * oligDemoc_YE α β AH AL mh := by
    unfold oligDemoc_YE; ring
  have eD : oligDemoc_YD α β τh (ψ * AH) = ψ * oligDemoc_YD α β τh AH := by
    unfold oligDemoc_YD; ring
  have hD : 0 < oligDemoc_YD α β τh AH := by
    unfold oligDemoc_YD
    exact mul_pos (div_pos (Real.rpow_pos_of_pos (mul_pos hβ0 (by linarith)) _) hα0) hAH
  have h1 : oligDemoc_YE α β (ψ * AH) (ψ * AL) mh < oligDemoc_YD α β τh (ψ * AH) ↔
      mh < oligDemoc_mubar α τh AH AL := by
    rw [eE, eD, mul_lt_mul_iff_of_pos_left hψ, oligDemoc_YE_lt_YD_iff hα0 hβ0 hτh1 hAL hA]
  refine ⟨h1, ?_, fun h => ?_⟩
  · rw [h1]
    unfold oligDemoc_cond232
    rw [oligDemoc_mubar_eq hAL hA, lt_div_iff₀ (by linarith)]
    have e : AL / AH + mh * (1 - AL / AH) = (AL + mh * (AH - AL)) / AH := by field_simp
    rw [e, div_lt_iff₀ hAH]
    constructor <;> intro h <;> linarith
  · rw [eE, eD, mul_div_mul_left _ _ hψ.ne']
    exact div_lt_div_of_pos_right (oligDemoc_YE_strictMono hα0 hβ0 hA h) hD

end OligDemocNewTechnology

end Acemoglu.PoliticalInstitutions
