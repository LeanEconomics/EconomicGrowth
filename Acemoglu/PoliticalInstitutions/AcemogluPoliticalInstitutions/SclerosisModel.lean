/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.EliteCompetition

/-!
# Oligarchy and entry: the baseline model and democracy (Acemoglu, §§23.3.1–23.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §§23.3.1–23.3.2, MS pp. 1035–1047, and
Exercises 23.5 and 23.7 (MS p. 1091). The model is Acemoglu (2008): occupational choice with a
two-state Markov chain for entrepreneurial talent, firms of fixed size `L̄`, entry barriers `b`,
output taxes `τ ≤ τ̂`.

* Technology (23.3)–(23.5), (23.9)–(23.11): the profit-maximising investment is
  `k = (β(1 − τ))^{1/(1−α)}aL̄` (`equation_23_9`); the maximal profit is
  `(1 − α)α⁻¹β^{α/(1−α)}(1 − τ)^{1/(1−α)}aL̄ − wL̄` (`equation_23_10`); the printed (23.10) has
  `β^{1/(1−α)}` in place of `β^{α/(1−α)}` and understates it (`equation_23_10_printed_false`).
  Tax revenue (23.11): `equation_23_11`, `equation_23_11_integral`.
* Talent (23.7)–(23.8), Exercise 23.7: the stationary high-skill share is
  `M = σ^L/(1 − σ^H + σ^L) ∈ (0, 1)`, the unique fixed point of `m ↦ σ^Hm + σ^L(1 − m)`, and every
  path converges to it geometrically (`equation_23_8`, `exercise_23_7`,
  `exercise_23_7_converges`). The sclerotic law of motion (23.20) is this map: from `μ(0) > M`
  with `σ^H > σ^L`, `μ(t)` decreases strictly to `M` (`equation_23_20_monotone`).
* Values (23.12)–(23.15) (`sclerosis_IsValue`). Exercise 23.5: with `σ^H ≥ σ^L`, `β < 1`,
  `b ≥ 0`, `Π^L < Π^H` and bounded values, `V^H > V^L`, `W^H ≥ W^L`, and the net value of
  entrepreneurship is larger for high skill, so `NV(H, 1) ≥ NV(a, e) ≥ NV(L, 0)` (`exercise_23_5`,
  `sclerosis_NV_order`); current-period monotonicity `exercise_23_5_current`; a concrete value
  system `sclerosis_isValue_instance`. The thresholds (23.16)–(23.17): `equation_23_16_17`.
* The labour market, (23.18)–(23.19) and footnote 4. Entry equilibrium (`w^L ≤ w^H`): the unique
  wage is `w^H` and only high-skill agents are entrepreneurs (`equation_23_19`,
  `sclerosis_entry_unique`). Sclerotic case without deaths: every `w ∈ [w^H, w^L]` is an
  equilibrium wage (`sclerosis_sclerotic_wages`). With deaths `ε > 0` the wage is unique, `w^H`
  (`sclerosis_deaths_unique`), and the high-skill share of entrepreneurs is `(1 − ε)p + ε`
  (`sclerosis_deaths_share`,
  `sclerosis_deaths_mu`). The lower-hemicontinuous selection at `ε = 0` is `w^H`
  (`footnote_23_4`, `sclerosis_lhc_selection`).
* Democracy, §23.3.2: workers set `τ = τ̂` at the tax stage (`proposition_23_4_tax`), (23.21)
  (`equation_23_21`); `b = 0` maximises wage plus transfers (`proposition_23_4_barrier`); with
  `b ≡ 0` the thresholds are the net revenues (`proposition_23_4_thresholds`); (23.22)
  (`equation_23_22`). Proposition 23.4 (corrected): the wage is
  `w^D = (1 − α)(1 − τ̂)Y^D`, `Y^D = α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H` (`proposition_23_4`,
  `equation_23_23`, `equation_23_24`, `sclerosis_netOutput_democracy`); the printed (23.23)
  omits the factor `1 − τ̂` and at it the labour market does not clear
  (`equation_23_23_printed_false`, `sclerosis_printedWage_noEqm`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Real Filter Topology Acemoglu.PoliticalEconomy

section Technology

/-- Acemoglu, (23.4), MS p. 1037: profits of an entrepreneur with talent `a`, capital `k`, firm
size `L̄`, at tax `τ` and wage `w`: `(1 − τ)α⁻¹k^α(aL̄)^{1−α} − wL̄ − β⁻¹k`. -/
noncomputable def sclerosis_profit (α β τ w Lbar a k : ℝ) : ℝ :=
  (1 - τ) * (k ^ α * (a * Lbar) ^ (1 - α) / α) - w * Lbar - k / β

/-- Acemoglu, (23.9), MS p. 1039: the profit-maximising investment
`k = (β(1 − τ))^{1/(1−α)}aL̄`. -/
noncomputable def sclerosis_kStar (α β τ Lbar a : ℝ) : ℝ := taxGrowth_cdKhat α β a τ * Lbar

/-- Profits in per-worker form: `π(k) = L̄((1 − τ)f(k/L̄) − (k/L̄)/β) − wL̄`. -/
theorem sclerosis_profit_eq {α β τ w Lbar a k : ℝ} (hβ : 0 < β) (ha : 0 < a) (hL : 0 < Lbar)
    (hk : 0 ≤ k) :
    sclerosis_profit α β τ w Lbar a k =
      Lbar * ((1 - τ) * taxGrowth_cdF α a (k / Lbar) - k / Lbar / β) - w * Lbar := by
  unfold sclerosis_profit
  rw [equation_22_17 ha hk hL]
  field_simp
  ring

/-- Acemoglu, (23.5) and (23.9), MS pp. 1037, 1039: for `τ < 1`, `k* = (β(1 − τ))^{1/(1−α)}aL̄`
maximises profits over `k ≥ 0`, uniquely. -/
theorem equation_23_9 {α β τ w Lbar a k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha : 0 < a) (hL : 0 < Lbar) (hτ : τ < 1) (hk : 0 ≤ k) :
    sclerosis_profit α β τ w Lbar a k ≤
      sclerosis_profit α β τ w Lbar a (sclerosis_kStar α β τ Lbar a)
      ∧ (sclerosis_profit α β τ w Lbar a k =
        sclerosis_profit α β τ w Lbar a (sclerosis_kStar α β τ Lbar a) ↔
          k = sclerosis_kStar α β τ Lbar a) := by
  have hks : 0 ≤ sclerosis_kStar α β τ Lbar a :=
    mul_nonneg (taxGrowth_cdKhat_nonneg hβ ha hτ.le) hL.le
  have hkL : 0 ≤ k / Lbar := div_nonneg hk hL.le
  have hm := elite_netRev_max hα0 hα1 hβ ha hτ hkL
  have hm' := elite_netRev_max hα0 hα1 hβ ha hτ (taxGrowth_cdKhat_nonneg (α := α) hβ ha hτ.le)
  have hsk : sclerosis_kStar α β τ Lbar a / Lbar = taxGrowth_cdKhat α β a τ := by
    unfold sclerosis_kStar; field_simp
  rw [sclerosis_profit_eq hβ ha hL hk, sclerosis_profit_eq hβ ha hL hks, hsk]
  have hstar := (hm'.2).2 rfl
  rw [hstar]
  refine ⟨by nlinarith [hm.1], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : (1 - τ) * taxGrowth_cdF α a (k / Lbar) - k / Lbar / β = elite_netRev α β a τ := by
      have := mul_left_cancel₀ hL.ne' (by linarith : Lbar * ((1 - τ) * taxGrowth_cdF α a (k / Lbar)
        - k / Lbar / β) = Lbar * elite_netRev α β a τ)
      exact this
    have := hm.2.1 h1
    unfold sclerosis_kStar
    rw [← this]; field_simp
  · rw [h, hsk, hstar]

/-- Acemoglu, (23.10), MS p. 1040 (corrected): the net gain from entrepreneurship is
`Π = L̄(π(τ) − w) = (1 − α)α⁻¹β^{α/(1−α)}(1 − τ)^{1/(1−α)}aL̄ − wL̄`, with `π` the per-worker net
revenue of Chapter 22. -/
theorem equation_23_10 {α β τ w Lbar a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha : 0 < a) (hL : 0 < Lbar) (hτ : τ < 1) :
    sclerosis_profit α β τ w Lbar a (sclerosis_kStar α β τ Lbar a) =
        Lbar * (elite_netRev α β a τ - w) ∧
      sclerosis_profit α β τ w Lbar a (sclerosis_kStar α β τ Lbar a) =
        (1 - α) / α * β ^ (α / (1 - α)) * (1 - τ) ^ (1 / (1 - α)) * a * Lbar - w * Lbar := by
  have hks : 0 ≤ sclerosis_kStar α β τ Lbar a :=
    mul_nonneg (taxGrowth_cdKhat_nonneg hβ ha hτ.le) hL.le
  have hsk : sclerosis_kStar α β τ Lbar a / Lbar = taxGrowth_cdKhat α β a τ := by
    unfold sclerosis_kStar; field_simp
  have h1 : sclerosis_profit α β τ w Lbar a (sclerosis_kStar α β τ Lbar a) =
      Lbar * (elite_netRev α β a τ - w) := by
    rw [sclerosis_profit_eq hβ ha hL hks, hsk, ← (elite_netRev_max (k := taxGrowth_cdKhat α β a τ)
      hα0 hα1 hβ ha hτ (taxGrowth_cdKhat_nonneg hβ ha hτ.le)).2.2 rfl]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, elite_netRev_eq' hα0 hα1 hβ ha hτ.le, taxGrowth_exp hα1]
  ring

/-- Acemoglu, (23.10), MS p. 1040, as printed: `(1 − α)α⁻¹(β(1 − τ))^{1/(1−α)}aL̄ − wL̄`. -/
noncomputable def sclerosis_printedGain (α β τ w Lbar a : ℝ) : ℝ :=
  (1 - α) / α * (β * (1 - τ)) ^ (1 / (1 - α)) * a * Lbar - w * Lbar

/-- The printed (23.10) is `β` times the gross gain minus `wL̄`, strictly below the maximal profit
for `β < 1`. -/
theorem sclerosis_printedGain_lt {α β τ w Lbar a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (ha : 0 < a) (hL : 0 < Lbar) (hτ : τ < 1) :
    sclerosis_printedGain α β τ w Lbar a =
        β * (Lbar * elite_netRev α β a τ) - w * Lbar ∧
      sclerosis_printedGain α β τ w Lbar a <
        sclerosis_profit α β τ w Lbar a (sclerosis_kStar α β τ Lbar a) := by
  have hp := elite_netRev_pos hα0 hα1 hβ ha hτ
  have he : sclerosis_printedGain α β τ w Lbar a =
      β * (Lbar * elite_netRev α β a τ) - w * Lbar := by
    unfold sclerosis_printedGain
    rw [elite_netRev_eq hα0 hα1 hβ ha hτ.le]
    unfold taxGrowth_cdKhat
    field_simp
  refine ⟨he, ?_⟩
  rw [he, (equation_23_10 (w := w) hα0 hα1 hβ ha hL hτ).1]
  have : 0 < Lbar * elite_netRev α β a τ := mul_pos hL hp
  nlinarith

/-- Acemoglu, (23.10), MS p. 1040, as printed, is not the maximal profit: instance
`α = β = 1/2`, `τ = w = 0`, `L̄ = a = 1`, where it gives `1/4` against `1/2`. -/
theorem equation_23_10_printed_false :
    ¬ ∀ α β τ w Lbar a : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 ≤ τ → τ < 1 → 0 < a →
      0 < Lbar → ∀ k, 0 ≤ k → sclerosis_profit α β τ w Lbar a k ≤
        sclerosis_printedGain α β τ w Lbar a := by
  intro h
  have h1 := h (1 / 2) (1 / 2) 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (sclerosis_kStar (1 / 2) (1 / 2) 0 1 1)
    (mul_nonneg (taxGrowth_cdKhat_nonneg (by norm_num) (by norm_num) (by norm_num)) zero_le_one)
  have h2 := (sclerosis_printedGain_lt (α := 1 / 2) (β := 1 / 2) (τ := 0) (w := 0) (Lbar := 1)
    (a := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2
  linarith

/-- Acemoglu, (23.11), MS p. 1040: at `k*` an entrepreneur's tax payment is
`τy = α⁻¹τ(β(1 − τ))^{α/(1−α)}L̄a`. -/
theorem equation_23_11 {α β τ Lbar a : ℝ} (hβ : 0 < β) (ha : 0 < a) (hL : 0 < Lbar)
    (hτ : τ ≤ 1) :
    τ * (sclerosis_kStar α β τ Lbar a ^ α * (a * Lbar) ^ (1 - α) / α) =
      α⁻¹ * τ * (β * (1 - τ)) ^ (α / (1 - α)) * Lbar * a := by
  have hks : 0 ≤ sclerosis_kStar α β τ Lbar a :=
    mul_nonneg (taxGrowth_cdKhat_nonneg hβ ha hτ) hL.le
  have hsk : sclerosis_kStar α β τ Lbar a / Lbar = taxGrowth_cdKhat α β a τ := by
    unfold sclerosis_kStar; field_simp
  rw [equation_22_17 ha hks hL, hsk, taxGrowth_cdF_khat hβ ha hτ]
  ring

/-- Acemoglu, (23.11), MS p. 1040, integrated over the entrepreneurs (any measure `μ` on agents,
talent `a i`): `T = α⁻¹τ(β(1 − τ))^{α/(1−α)}L̄ ∫ a`. -/
theorem equation_23_11_integral {ι : Type*} [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
    {α β τ Lbar : ℝ} (a : ι → ℝ) (hβ : 0 < β) (ha : ∀ i, 0 < a i) (hL : 0 < Lbar) (hτ : τ ≤ 1) :
    ∫ i, τ * (sclerosis_kStar α β τ Lbar (a i) ^ α * (a i * Lbar) ^ (1 - α) / α) ∂μ =
      α⁻¹ * τ * (β * (1 - τ)) ^ (α / (1 - α)) * Lbar * ∫ i, a i ∂μ := by
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext i
  exact equation_23_11 hβ (ha i) hL hτ

end Technology

section TalentChain

/-- Acemoglu, (23.8), MS p. 1037: `M = σ^L/(1 − σ^H + σ^L)`. -/
noncomputable def sclerosis_M (σH σL : ℝ) : ℝ := σL / (1 - σH + σL)

/-- One step of the talent chain (23.7) for the high-skill share, also the sclerotic law of motion
(23.20): `m ↦ σ^Hm + σ^L(1 − m)`. -/
def sclerosis_step (σH σL m : ℝ) : ℝ := σH * m + σL * (1 - m)

/-- Acemoglu, (23.8), MS p. 1037: `M ∈ (0, 1)` for `σ^H, σ^L ∈ (0, 1)`. -/
theorem equation_23_8 {σH σL : ℝ} (hH1 : σH < 1) (hL0 : 0 < σL) :
    0 < sclerosis_M σH σL ∧ sclerosis_M σH σL < 1 := by
  unfold sclerosis_M
  have h : 0 < 1 - σH + σL := by linarith
  exact ⟨div_pos hL0 h, by rw [div_lt_one h]; linarith⟩

/-- The step map in deviation form: `step(m) − M = (σ^H − σ^L)(m − M)`. -/
theorem sclerosis_step_sub {σH σL m : ℝ} (hH1 : σH < 1) (hL0 : 0 < σL) :
    sclerosis_step σH σL m - sclerosis_M σH σL = (σH - σL) * (m - sclerosis_M σH σL) := by
  unfold sclerosis_step sclerosis_M
  have h : 1 - σH + σL ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, Exercise 23.7, MS p. 1091: `M` is the stationary high-skill share of the chain
(23.7), and the only one. -/
theorem exercise_23_7 {σH σL : ℝ} (hH1 : σH < 1) (hL0 : 0 < σL) :
    sclerosis_step σH σL (sclerosis_M σH σL) = sclerosis_M σH σL ∧
      ∀ m, sclerosis_step σH σL m = m → m = sclerosis_M σH σL := by
  refine ⟨by have := sclerosis_step_sub (m := sclerosis_M σH σL) hH1 hL0; linarith, ?_⟩
  intro m hm
  have := sclerosis_step_sub (m := m) hH1 hL0
  rw [hm] at this
  have h : (1 - (σH - σL)) * (m - sclerosis_M σH σL) = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (by linarith)
  · linarith

/-- `n` steps: `step^[n](m) − M = (σ^H − σ^L)^n(m − M)`. -/
theorem sclerosis_iterate_sub {σH σL : ℝ} (hH1 : σH < 1) (hL0 : 0 < σL) (m : ℝ) (n : ℕ) :
    (sclerosis_step σH σL)^[n] m - sclerosis_M σH σL = (σH - σL) ^ n * (m - sclerosis_M σH σL) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', sclerosis_step_sub hH1 hL0, ih]
    ring

/-- Acemoglu, Exercise 23.7 and MS p. 1037: from any initial share the chain converges to `M`
(`σ^H, σ^L ∈ (0, 1)`). -/
theorem exercise_23_7_converges {σH σL : ℝ} (hH0 : 0 < σH) (hH1 : σH < 1) (hL0 : 0 < σL)
    (hL1 : σL < 1) (m : ℝ) :
    Tendsto (fun n => (sclerosis_step σH σL)^[n] m) atTop (𝓝 (sclerosis_M σH σL)) := by
  have hr : |σH - σL| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h0 : Tendsto (fun n : ℕ => (σH - σL) ^ n * (m - sclerosis_M σH σL)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (m - sclerosis_M σH σL)
  have := h0.add_const (sclerosis_M σH σL)
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [← sclerosis_iterate_sub hH1 hL0 m n]
  ring

/-- Acemoglu, (23.20), MS p. 1045: in a sclerotic equilibrium `μ(t) = σ^Hμ(t − 1) +
σ^L(1 − μ(t − 1))`; if `σ^H > σ^L` and `μ(0) > M`, the share stays above `M` and falls strictly
each period. -/
theorem equation_23_20_monotone {σH σL μ0 : ℝ} (hH1 : σH < 1) (hL0 : 0 < σL) (hHL : σL < σH)
    (hμ : sclerosis_M σH σL < μ0) (n : ℕ) :
    sclerosis_M σH σL < (sclerosis_step σH σL)^[n] μ0 ∧
      (sclerosis_step σH σL)^[n + 1] μ0 < (sclerosis_step σH σL)^[n] μ0 := by
  have h1 := sclerosis_iterate_sub hH1 hL0 μ0 n
  have h2 := sclerosis_iterate_sub hH1 hL0 μ0 (n + 1)
  have hp : 0 < (σH - σL) ^ n := pow_pos (by linarith) n
  have hd : 0 < μ0 - sclerosis_M σH σL := by linarith
  have hlt : (σH - σL) ^ (n + 1) < (σH - σL) ^ n := pow_lt_pow_right_of_lt_one₀ (by linarith)
    (by linarith) (Nat.lt_succ_self n)
  constructor
  · nlinarith [mul_pos hp hd]
  · nlinarith [mul_lt_mul_of_pos_right hlt hd]

end TalentChain

section Values

/-- Acemoglu, (23.12)–(23.15), MS pp. 1040–1041: the value recursions for workers (`W^z`) and
entrepreneurs (`V^z`) of skill `z ∈ {H, L}` along given sequences of wages `w`, transfers `T`,
net gains `Π^z` and entry barriers `b` (cost `b(t + 1)L̄` for non-incumbents). -/
def sclerosis_IsValue (β σH σL Lbar : ℝ) (w T PiH PiL b VH VL WH WL : ℕ → ℝ) : Prop :=
  ∀ t,
    WH t = w t + T t + β * (σH * max (WH (t + 1)) (VH (t + 1) - b (t + 1) * Lbar) +
      (1 - σH) * max (WL (t + 1)) (VL (t + 1) - b (t + 1) * Lbar)) ∧
    WL t = w t + T t + β * (σL * max (WH (t + 1)) (VH (t + 1) - b (t + 1) * Lbar) +
      (1 - σL) * max (WL (t + 1)) (VL (t + 1) - b (t + 1) * Lbar)) ∧
    VH t = w t + T t + PiH t + β * (σH * max (WH (t + 1)) (VH (t + 1)) +
      (1 - σH) * max (WL (t + 1)) (VL (t + 1))) ∧
    VL t = w t + T t + PiL t + β * (σL * max (WH (t + 1)) (VH (t + 1)) +
      (1 - σL) * max (WL (t + 1)) (VL (t + 1)))

/-- A bounded-below sequence with `x_t ≥ ρ min(0, x_{t+1})`, `0 ≤ ρ < 1`, is nonnegative. -/
theorem sclerosis_nonneg_of_rec {x : ℕ → ℝ} {B ρ : ℝ} (hB : ∀ t, -B ≤ x t) (hB0 : 0 ≤ B)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h : ∀ t, ρ * min 0 (x (t + 1)) ≤ x t) : ∀ t, 0 ≤ x t := by
  have hz : ∀ t, ρ * min 0 (x (t + 1)) ≤ min 0 (x t) := fun t =>
    le_min (mul_nonpos_of_nonneg_of_nonpos hρ0 (min_le_left _ _)) (h t)
  have hn : ∀ n : ℕ, ∀ t, -B * ρ ^ n ≤ min 0 (x t) := by
    intro n
    induction n with
    | zero => intro t; rw [pow_zero, mul_one]; exact le_min (by linarith) (hB t)
    | succ n ih =>
      intro t
      calc -B * ρ ^ (n + 1) = ρ * (-B * ρ ^ n) := by ring
        _ ≤ ρ * min 0 (x (t + 1)) := mul_le_mul_of_nonneg_left (ih (t + 1)) hρ0
        _ ≤ _ := hz t
  intro t
  have hlim : Tendsto (fun n : ℕ => -B * ρ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (-B)
  have : 0 ≤ min 0 (x t) := le_of_tendsto' hlim fun n => hn n t
  exact this.trans (min_le_right _ _)

/-- With an entry cost `c ≥ 0`, the option value `max(W, V) − max(W, V − c)` is a nondecreasing,
1-Lipschitz function of the net value `V − W`. -/
theorem sclerosis_clamp_diff {W1 V1 W2 V2 c : ℝ} (hc : 0 ≤ c) :
    min 0 ((V1 - W1) - (V2 - W2)) ≤
      (max W1 V1 - max W1 (V1 - c)) - (max W2 V2 - max W2 (V2 - c)) := by
  rcases le_total 0 ((V1 - W1) - (V2 - W2)) with h | h
  · rw [min_eq_left h]
    simp only [max_def]
    split_ifs <;> linarith
  · rw [min_eq_right h]
    simp only [max_def]
    split_ifs <;> linarith

/-- `max a b − max c d ≥ min(a − c, b − d)`. -/
theorem sclerosis_max_sub {a b c d : ℝ} : min (a - c) (b - d) ≤ max a b - max c d := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Acemoglu, Exercise 23.5, MS p. 1091 (with `σ^H ≥ σ^L`, as the text calls natural). With
`0 ≤ β < 1`, `b ≥ 0`, `Π^L < Π^H` at every date and bounded values, at every date
`W^L ≤ W^H`, `V^L < V^H`, and the net value of entrepreneurship is strictly higher for high skill:
`V^L − W^L < V^H − W^H`. -/
theorem exercise_23_5 {β σH σL Lbar : ℝ} {w T PiH PiL b VH VL WH WL : ℕ → ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hσ : σL ≤ σH) (hσH1 : σH ≤ 1) (hσL0 : 0 ≤ σL) (hb : ∀ t, 0 ≤ b t)
    (hL : 0 ≤ Lbar) (hPi : ∀ t, PiL t < PiH t)
    (hbd : ∃ B, ∀ t, |VH t| ≤ B ∧ |VL t| ≤ B ∧ |WH t| ≤ B ∧ |WL t| ≤ B)
    (hV : sclerosis_IsValue β σH σL Lbar w T PiH PiL b VH VL WH WL) :
    ∀ t, WL t ≤ WH t ∧ VL t < VH t ∧ VL t - WL t < VH t - WH t := by
  obtain ⟨B, hB⟩ := hbd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  set ρ := β * (σH - σL) with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hβ0 (by linarith)
  have hρ1 : ρ < 1 := by
    have : σH - σL ≤ 1 := by linarith
    calc ρ ≤ β * 1 := mul_le_mul_of_nonneg_left this hβ0
      _ < 1 := by linarith
  set y : ℕ → ℝ := fun t => (VH t - WH t) - (VL t - WL t) with hy
  -- the recursion for `y`
  have hyrec : ∀ t, y t = (PiH t - PiL t) + ρ *
      ((max (WH (t + 1)) (VH (t + 1)) - max (WH (t + 1)) (VH (t + 1) - b (t + 1) * Lbar)) -
        (max (WL (t + 1)) (VL (t + 1)) - max (WL (t + 1)) (VL (t + 1) - b (t + 1) * Lbar))) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hV t
    simp only [hy]
    rw [h1, h2, h3, h4, hρ]
    ring
  have hy_ge : ∀ t, (PiH t - PiL t) + ρ * min 0 (y (t + 1)) ≤ y t := by
    intro t
    rw [hyrec t]
    have := sclerosis_clamp_diff (W1 := WH (t + 1)) (V1 := VH (t + 1)) (W2 := WL (t + 1))
      (V2 := VL (t + 1)) (mul_nonneg (hb (t + 1)) hL)
    have := mul_le_mul_of_nonneg_left this hρ0
    simp only [hy]
    linarith
  have hy0 : ∀ t, 0 ≤ y t := by
    apply sclerosis_nonneg_of_rec (B := 4 * B) _ (by linarith) hρ0 hρ1
    · intro t; have := hy_ge t; linarith [hPi t]
    · intro t
      obtain ⟨a1, a2, a3, a4⟩ := hB t
      simp only [hy]
      linarith [neg_abs_le (VH t), le_abs_self (WH t), le_abs_self (VL t), neg_abs_le (WL t)]
  have hypos : ∀ t, 0 < y t := by
    intro t
    have := hy_ge t
    rw [min_eq_left (hy0 (t + 1)), mul_zero, add_zero] at this
    linarith [hPi t]
  -- the recursion for `ΔW`
  set dW : ℕ → ℝ := fun t => WH t - WL t with hdW
  have hdW_ge : ∀ t, ρ * min 0 (dW (t + 1)) ≤ dW t := by
    intro t
    obtain ⟨h1, h2, -, -⟩ := hV t
    have hm := sclerosis_max_sub (a := WH (t + 1)) (b := VH (t + 1) - b (t + 1) * Lbar)
      (c := WL (t + 1)) (d := VL (t + 1) - b (t + 1) * Lbar)
    have hmin : min 0 (dW (t + 1)) ≤ min (WH (t + 1) - WL (t + 1))
        (VH (t + 1) - b (t + 1) * Lbar - (VL (t + 1) - b (t + 1) * Lbar)) := by
      have := hy0 (t + 1)
      simp only [hy] at this
      simp only [hdW]
      exact le_min (min_le_right _ _) ((min_le_right _ _).trans (by linarith))
    have e : dW t = ρ * (max (WH (t + 1)) (VH (t + 1) - b (t + 1) * Lbar) -
        max (WL (t + 1)) (VL (t + 1) - b (t + 1) * Lbar)) := by
      simp only [hdW]; rw [h1, h2, hρ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hmin.trans hm) hρ0
  have hdW0 : ∀ t, 0 ≤ dW t := by
    apply sclerosis_nonneg_of_rec (B := 2 * B) _ (by linarith) hρ0 hρ1 hdW_ge
    intro t
    obtain ⟨-, -, a3, a4⟩ := hB t
    simp only [hdW]
    linarith [neg_abs_le (WH t), le_abs_self (WL t)]
  intro t
  have h1 := hdW0 t
  have h2 := hypos t
  simp only [hdW] at h1
  simp only [hy] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Acemoglu, MS p. 1041: the ordering of the net values of entrepreneurship
`NV(z, e) = V^z − W^z − (1 − e)bL̄`: `NV(L, 0) ≤ NV(L, 1) < NV(H, 1)` and
`NV(L, 0) < NV(H, 0) ≤ NV(H, 1)`; so high-skill incumbents value entrepreneurship most and
low-skill outsiders least. -/
theorem sclerosis_NV_order {β σH σL Lbar : ℝ} {w T PiH PiL b VH VL WH WL : ℕ → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ : σL ≤ σH) (hσH1 : σH ≤ 1) (hσL0 : 0 ≤ σL)
    (hb : ∀ t, 0 ≤ b t) (hL : 0 ≤ Lbar) (hPi : ∀ t, PiL t < PiH t)
    (hbd : ∃ B, ∀ t, |VH t| ≤ B ∧ |VL t| ≤ B ∧ |WH t| ≤ B ∧ |WL t| ≤ B)
    (hV : sclerosis_IsValue β σH σL Lbar w T PiH PiL b VH VL WH WL) (t : ℕ) :
    VL t - WL t - b t * Lbar ≤ VL t - WL t ∧ VL t - WL t < VH t - WH t ∧
      VL t - WL t - b t * Lbar < VH t - WH t - b t * Lbar ∧
      VH t - WH t - b t * Lbar ≤ VH t - WH t := by
  have h := (exercise_23_5 hβ0 hβ1 hσ hσH1 hσL0 hb hL hPi hbd hV t).2.2
  have hbL : 0 ≤ b t * Lbar := mul_nonneg (hb t) hL
  exact ⟨by linarith, h, by linarith, by linarith⟩

/-- Acemoglu, Exercise 23.5, MS p. 1091, current-period part: for two value systems with the same
continuation values at `t + 1` (and the same `b(t + 1)`), `V^z(t)` differs by exactly the
difference in `w(t) + T(t) + Π^z(t)`; so `V^z(t)` is strictly increasing in each of `w(t)`,
`T(t)`, `Π^z(t)`. -/
theorem exercise_23_5_current {β σH σL Lbar : ℝ}
    {w T PiH PiL b VH VL WH WL w' T' PiH' PiL' VH' VL' WH' WL' : ℕ → ℝ}
    (hV : sclerosis_IsValue β σH σL Lbar w T PiH PiL b VH VL WH WL)
    (hV' : sclerosis_IsValue β σH σL Lbar w' T' PiH' PiL' b VH' VL' WH' WL') (t : ℕ)
    (hc : VH (t + 1) = VH' (t + 1) ∧ VL (t + 1) = VL' (t + 1) ∧ WH (t + 1) = WH' (t + 1) ∧
      WL (t + 1) = WL' (t + 1)) :
    VH' t - VH t = (w' t - w t) + (T' t - T t) + (PiH' t - PiH t) ∧
      VL' t - VL t = (w' t - w t) + (T' t - T t) + (PiL' t - PiL t) := by
  obtain ⟨-, -, h3, h4⟩ := hV t
  obtain ⟨-, -, h3', h4'⟩ := hV' t
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rw [h3, h4, h3', h4', c1, c2, c3, c4]
  constructor <;> ring

/-- A concrete value system (non-vacuity of Exercise 23.5): `β = σ^H = σ^L = 1/2`, `w = T = b = 0`,
`Π^H = 2`, `Π^L = 0`; `V^H = 3`, `V^L = W^H = W^L = 1`. -/
theorem sclerosis_isValue_instance :
    sclerosis_IsValue (1 / 2) (1 / 2) (1 / 2) 1 (fun _ => 0) (fun _ => 0) (fun _ => 2)
      (fun _ => 0) (fun _ => 0) (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 1) ∧
    (∃ B, ∀ t : ℕ, |(fun _ => (3 : ℝ)) t| ≤ B ∧ |(fun _ => (1 : ℝ)) t| ≤ B ∧
      |(fun _ => (1 : ℝ)) t| ≤ B ∧ |(fun _ => (1 : ℝ)) t| ≤ B) := by
  refine ⟨fun t => ?_, 3, fun t => ?_⟩
  · norm_num
  · norm_num

/-- Acemoglu, (23.16)–(23.17), MS p. 1042 (with the corrected (23.10)): if `Π^z = L̄(P^z − w)`,
the net value of entrepreneurship is `NV(H, 0) = L̄(P^H − b + D^H/L̄ − w)` and
`NV(L, 1) = L̄(P^L + D^L/L̄ − w)`, where `D^z = V^z − W^z − Π^z = β(CV^z − CW^z)` depends on the
future only; so the thresholds are `P^H − b + D^H/L̄` and `P^L + D^L/L̄` (cut at 0). -/
theorem equation_23_16_17 {β σH σL Lbar : ℝ} {w T PiH PiL b VH VL WH WL PH PL : ℕ → ℝ}
    (hL : 0 < Lbar) (hV : sclerosis_IsValue β σH σL Lbar w T PiH PiL b VH VL WH WL)
    (hPH : ∀ t, PiH t = Lbar * (PH t - w t)) (hPL : ∀ t, PiL t = Lbar * (PL t - w t)) (t : ℕ) :
    VH t - WH t - PiH t = β * (σH * (max (WH (t + 1)) (VH (t + 1)) -
        max (WH (t + 1)) (VH (t + 1) - b (t + 1) * Lbar)) + (1 - σH) *
        (max (WL (t + 1)) (VL (t + 1)) - max (WL (t + 1)) (VL (t + 1) - b (t + 1) * Lbar))) ∧
      VH t - WH t - b t * Lbar =
        Lbar * ((PH t - b t + (VH t - WH t - PiH t) / Lbar) - w t) ∧
      VL t - WL t = Lbar * ((PL t + (VL t - WL t - PiL t) / Lbar) - w t) := by
  obtain ⟨h1, h2, h3, h4⟩ := hV t
  refine ⟨by rw [h1, h3]; ring, ?_, ?_⟩
  · rw [hPH t]; field_simp; ring
  · rw [hPL t]; field_simp; ring

/-- Exercise 23.5 applies to `sclerosis_isValue_instance` (its hypotheses are satisfiable). -/
theorem sclerosis_exercise_23_5_nonvacuous (t : ℕ) :
    (fun _ : ℕ => (1 : ℝ)) t ≤ (fun _ : ℕ => (1 : ℝ)) t ∧
      (fun _ : ℕ => (1 : ℝ)) t < (fun _ : ℕ => (3 : ℝ)) t ∧
      (fun _ : ℕ => (1 : ℝ)) t - (fun _ : ℕ => (1 : ℝ)) t <
        (fun _ : ℕ => (3 : ℝ)) t - (fun _ : ℕ => (1 : ℝ)) t :=
  exercise_23_5 (β := 1 / 2) (σH := 1 / 2) (σL := 1 / 2) (Lbar := 1) (w := fun _ => 0)
    (T := fun _ => 0) (b := fun _ => 0) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (fun _ => le_rfl) zero_le_one (fun _ => by norm_num)
    sclerosis_isValue_instance.2 sclerosis_isValue_instance.1 t

end Values

section LabourMarket

/-- Acemoglu, MS pp. 1042–1044: labour-market equilibrium among four groups `g` (`0` high-skill
incumbents, `1` high-skill outsiders, `2` low-skill incumbents, `3` low-skill outsiders) of masses
`m g`, each entrepreneur hiring `L̄` workers; group `g` strictly gains from entrepreneurship iff
the wage is below its reservation wage `r g`; `e g` is the fraction that becomes entrepreneurs.
Labour demand cannot exceed the unit supply, and a positive wage requires full employment. -/
def sclerosis_IsLabourEqm (Lbar w : ℝ) (m r e : Fin 4 → ℝ) : Prop :=
  0 ≤ w ∧ (∀ g, e g ∈ Icc (0 : ℝ) 1 ∧ (r g < w → e g = 0) ∧ (w < r g → e g = 1)) ∧
    Lbar * ∑ g, m g * e g ≤ 1 ∧ (0 < w → Lbar * ∑ g, m g * e g = 1)

/-- The reservation wages: `w^H + b`, `w^H`, `w^L`, `w^L − b` (Figures 23.1–23.2). -/
def sclerosis_res (wH wL b : ℝ) : Fin 4 → ℝ := ![wH + b, wH, wL, wL - b]

/-- No equilibrium wage lies below `w^H` when high-skill agents can more than fill the labour
force. -/
theorem sclerosis_wage_ge {Lbar w wH wL b : ℝ} {m e : Fin 4 → ℝ} (hm : ∀ g, 0 ≤ m g)
    (hb : 0 ≤ b) (hH : 1 < Lbar * (m 0 + m 1)) (hL : 0 < Lbar)
    (h : sclerosis_IsLabourEqm Lbar w m (sclerosis_res wH wL b) e) : wH ≤ w := by
  by_contra hlt
  push Not at hlt
  obtain ⟨-, he, hle, -⟩ := h
  have e0 : e 0 = 1 := (he 0).2.2 (by simp [sclerosis_res]; linarith)
  have e1 : e 1 = 1 := (he 1).2.2 (by simp [sclerosis_res]; linarith)
  rw [Fin.sum_univ_four, e0, e1] at hle
  have h2 := mul_nonneg (hm 2) (he 2).1.1
  have h3 := mul_nonneg (hm 3) (he 3).1.1
  nlinarith

/-- Acemoglu, (23.18)–(23.19), MS pp. 1042–1043: entry equilibrium. If `w^L ≤ w^H`, `b ≥ 0`,
`w^H ≥ 0`, high-skill incumbents alone cannot fill the labour force (`L̄m_0 < 1`) but all high-skill
agents can (`L̄(m_0 + m_1) > 1`), then `w^H` is the unique equilibrium wage; it is attained with no
low-skill entrepreneurs, and if `w^L < w^H` and `w^L − b < w^H` no low-skill agent is an
entrepreneur in any equilibrium (`μ(t) = 1`). -/
theorem sclerosis_entry_unique {Lbar wH wL b : ℝ} {m : Fin 4 → ℝ} (hm : ∀ g, 0 ≤ m g)
    (hb : 0 ≤ b) (hwH : 0 ≤ wH) (hLH : wL ≤ wH) (hHI : Lbar * m 0 < 1)
    (hH : 1 < Lbar * (m 0 + m 1)) (hL : 0 < Lbar) :
    (∃ e, sclerosis_IsLabourEqm Lbar wH m (sclerosis_res wH wL b) e ∧ e 2 = 0 ∧ e 3 = 0) ∧
      (∀ w e, sclerosis_IsLabourEqm Lbar w m (sclerosis_res wH wL b) e → w = wH) ∧
      (wL < wH → wL - b < wH → ∀ e, sclerosis_IsLabourEqm Lbar wH m (sclerosis_res wH wL b) e →
        e 2 = 0 ∧ e 3 = 0) := by
  have hm1 : 0 < Lbar * m 1 := by nlinarith
  have hm1ne : m 1 ≠ 0 := fun h => by rw [h, mul_zero] at hm1; exact lt_irrefl _ hm1
  refine ⟨?_, fun w e h => ?_, fun h1 h2 e h => ?_⟩
  · refine ⟨![1, (1 - Lbar * m 0) / (Lbar * m 1), 0, 0], ⟨hwH, fun g => ?_, ?_, fun _ => ?_⟩,
      rfl, rfl⟩
    · have hx0 : 0 ≤ (1 - Lbar * m 0) / (Lbar * m 1) := div_nonneg (by linarith) hm1.le
      have hx1 : (1 - Lbar * m 0) / (Lbar * m 1) ≤ 1 := by rw [div_le_one hm1]; linarith
      fin_cases g <;> simp [sclerosis_res, hx0, hx1] <;> linarith
    · rw [Fin.sum_univ_four]
      simp
      field_simp
      linarith
    · rw [Fin.sum_univ_four]
      simp
      field_simp
      ring
  · have hge := sclerosis_wage_ge hm hb hH hL h
    by_contra hne
    have hgt : wH < w := lt_of_le_of_ne hge (Ne.symm hne)
    obtain ⟨-, he, -, hfull⟩ := h
    have e1 : e 1 = 0 := (he 1).2.1 (by simp [sclerosis_res]; linarith)
    have e2 : e 2 = 0 := (he 2).2.1 (by simp [sclerosis_res]; linarith)
    have e3 : e 3 = 0 := (he 3).2.1 (by simp [sclerosis_res]; linarith)
    have hf := hfull (by linarith)
    rw [Fin.sum_univ_four, e1, e2, e3] at hf
    simp only [mul_zero, add_zero] at hf
    have h' := mul_le_mul_of_nonneg_left (he 0).1.2 (mul_nonneg hL.le (hm 0))
    rw [mul_one] at h'
    linarith [mul_assoc Lbar (m 0) (e 0)]
  · obtain ⟨-, he, -, -⟩ := h
    exact ⟨(he 2).2.1 (by simp [sclerosis_res]; linarith),
      (he 3).2.1 (by simp [sclerosis_res]; linarith)⟩

/-- Acemoglu, MS p. 1044: sclerotic case without deaths. If `w^H < w^L ≤ w^H + b` (equivalently
`w^L − b ≤ w^H`), `w^H ≥ 0`, the incumbents exactly fill the labour force (`L̄(m_0 + m_2) = 1`),
`L̄m_0 < 1 < L̄(m_0 + m_1)`, then the equilibrium wages are exactly `[w^H, w^L]`. -/
theorem sclerosis_sclerotic_wages {Lbar wH wL b : ℝ} {m : Fin 4 → ℝ} (hm : ∀ g, 0 ≤ m g)
    (hb : 0 ≤ b) (hwH : 0 ≤ wH) (hHL : wH < wL) (hHI_L : wL ≤ wH + b)
    (hinc : Lbar * (m 0 + m 2) = 1) (hHI : Lbar * m 0 < 1) (hH : 1 < Lbar * (m 0 + m 1))
    (hL : 0 < Lbar) (w : ℝ) :
    (∃ e, sclerosis_IsLabourEqm Lbar w m (sclerosis_res wH wL b) e) ↔ w ∈ Icc wH wL := by
  constructor
  · rintro ⟨e, h⟩
    refine ⟨sclerosis_wage_ge hm hb hH hL h, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨-, he, -, hfull⟩ := h
    have e1 : e 1 = 0 := (he 1).2.1 (by simp [sclerosis_res]; linarith)
    have e2 : e 2 = 0 := (he 2).2.1 (by simp [sclerosis_res]; linarith)
    have e3 : e 3 = 0 := (he 3).2.1 (by simp [sclerosis_res]; linarith)
    have hf := hfull (by linarith)
    rw [Fin.sum_univ_four, e1, e2, e3] at hf
    simp only [mul_zero, add_zero] at hf
    have h' := mul_le_mul_of_nonneg_left (he 0).1.2 (mul_nonneg hL.le (hm 0))
    rw [mul_one] at h'
    linarith [mul_assoc Lbar (m 0) (e 0)]
  · rintro ⟨h1, h2⟩
    refine ⟨![1, 0, 1, 0], ⟨by linarith, fun g => ?_, ?_, fun _ => ?_⟩⟩
    · fin_cases g <;> simp [sclerosis_res] <;> linarith
    · rw [Fin.sum_univ_four]; simp; linarith
    · rw [Fin.sum_univ_four]; simp; linarith

/-- Acemoglu, MS p. 1044: with deaths (`ε > 0`) the surviving incumbents cannot fill the labour
force (`L̄(m_0 + m_2) < 1`); then `w^H` is the unique equilibrium wage (whether or not
`w^H < w^L`). -/
theorem sclerosis_deaths_unique {Lbar wH wL b : ℝ} {m : Fin 4 → ℝ} (hm : ∀ g, 0 ≤ m g)
    (hb : 0 ≤ b) (hwH : 0 ≤ wH) (hHI_L : wL ≤ wH + b)
    (hinc : Lbar * (m 0 + m 2) < 1) (hH : 1 < Lbar * (m 0 + m 1)) (hL : 0 < Lbar) :
    (∃ e, sclerosis_IsLabourEqm Lbar wH m (sclerosis_res wH wL b) e) ∧
      ∀ w e, sclerosis_IsLabourEqm Lbar w m (sclerosis_res wH wL b) e → w = wH := by
  have hm1 : 0 < Lbar * m 1 := by nlinarith [hm 2]
  have hm1ne : m 1 ≠ 0 := fun h => by rw [h, mul_zero] at hm1; exact lt_irrefl _ hm1
  have h02 : 0 ≤ Lbar * m 2 := mul_nonneg hL.le (hm 2)
  refine ⟨?_, fun w e h => ?_⟩
  · by_cases hc : wH < wL
    · refine ⟨![1, (1 - Lbar * (m 0 + m 2)) / (Lbar * m 1), 1, 0],
        ⟨hwH, fun g => ?_, ?_, fun _ => ?_⟩⟩
      · have hx0 : 0 ≤ (1 - Lbar * (m 0 + m 2)) / (Lbar * m 1) := div_nonneg (by linarith) hm1.le
        have hx1 : (1 - Lbar * (m 0 + m 2)) / (Lbar * m 1) ≤ 1 := by
          rw [div_le_one hm1]; nlinarith
        fin_cases g <;> simp [sclerosis_res, hx0, hx1] <;> linarith
      · rw [Fin.sum_univ_four]; simp; field_simp; linarith
      · rw [Fin.sum_univ_four]; simp; field_simp; ring
    · push Not at hc
      have h00 : Lbar * m 0 < 1 := by nlinarith
      exact ⟨_, ((sclerosis_entry_unique hm hb hwH hc h00 hH hL).1.choose_spec).1⟩
  · have hge := sclerosis_wage_ge hm hb hH hL h
    by_contra hne
    have hgt : wH < w := lt_of_le_of_ne hge (Ne.symm hne)
    obtain ⟨-, he, -, hfull⟩ := h
    have e1 : e 1 = 0 := (he 1).2.1 (by simp [sclerosis_res]; linarith)
    have e3 : e 3 = 0 := (he 3).2.1 (by simp [sclerosis_res]; linarith)
    have hf := hfull (by linarith)
    rw [Fin.sum_univ_four, e1, e3] at hf
    have a0 := (he 0).1.2
    have a2 := (he 2).1.2
    nlinarith [mul_le_mul_of_nonneg_left a0 (hm 0), mul_le_mul_of_nonneg_left a2 (hm 2)]

/-- Acemoglu, MS p. 1044: in an equilibrium with deaths, a positive wage, `w^H < w^L` and
`w^L − b < w^H`, all incumbents stay and enough high-skill outsiders enter; the high-skill share
of entrepreneurs (whose total mass is `1/L̄`) is `1 − L̄m_2`. -/
theorem sclerosis_deaths_share {Lbar wH wL b : ℝ} {m e : Fin 4 → ℝ} (hwH : 0 < wH)
    (hHL : wH < wL) (hLO : wL - b < wH)
    (h : sclerosis_IsLabourEqm Lbar wH m (sclerosis_res wH wL b) e) :
    e 0 = 1 ∧ e 2 = 1 ∧ Lbar * (m 0 * e 0 + m 1 * e 1) = 1 - Lbar * m 2 := by
  have hb : 0 < b := by linarith
  obtain ⟨-, he, -, hfull⟩ := h
  have e0 : e 0 = 1 := (he 0).2.2 (by simp [sclerosis_res]; linarith)
  have e2 : e 2 = 1 := (he 2).2.2 (by simp [sclerosis_res]; linarith)
  have e3 : e 3 = 0 := (he 3).2.1 (by simp [sclerosis_res]; linarith)
  have hf := hfull hwH
  rw [Fin.sum_univ_four, e2, e3] at hf
  refine ⟨e0, e2, by linarith⟩

/-- The masses of the four groups at date `t` when a fraction `ε` of agents has died and been
replaced by newborns (no firm), the incumbents (mass `1/L̄` before deaths) have high skill with
probability `p`, and the high-skill share in the population is `M`. -/
noncomputable def sclerosis_masses (ε p M Lbar : ℝ) : Fin 4 → ℝ :=
  ![(1 - ε) * p / Lbar, M - (1 - ε) * p / Lbar, (1 - ε) * (1 - p) / Lbar,
    1 - M - (1 - ε) * (1 - p) / Lbar]

/-- Properties of `sclerosis_masses` under `ML̄ > 1`, `(1 − M)L̄ ≥ 1`, `p ∈ [0, 1)`,
`ε ∈ [0, 1)`. -/
theorem sclerosis_masses_spec {ε p M Lbar : ℝ} (hL : 0 < Lbar) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hML : 1 < M * Lbar) (hML' : 1 ≤ (1 - M) * Lbar) :
    (∀ g, 0 ≤ sclerosis_masses ε p M Lbar g) ∧
      Lbar * sclerosis_masses ε p M Lbar 0 < 1 ∧
      1 < Lbar * (sclerosis_masses ε p M Lbar 0 + sclerosis_masses ε p M Lbar 1) ∧
      Lbar * (sclerosis_masses ε p M Lbar 0 + sclerosis_masses ε p M Lbar 2) = 1 - ε := by
  have h1e : 0 < 1 - ε := by linarith
  have hq : (1 - ε) * p < 1 := by nlinarith
  have hq' : (1 - ε) * (1 - p) ≤ 1 := by nlinarith
  refine ⟨fun g => ?_, ?_, ?_, ?_⟩
  · fin_cases g
    · change 0 ≤ (1 - ε) * p / Lbar
      positivity
    · change 0 ≤ M - (1 - ε) * p / Lbar
      have : (1 - ε) * p / Lbar ≤ M := by rw [div_le_iff₀ hL]; nlinarith
      linarith
    · change 0 ≤ (1 - ε) * (1 - p) / Lbar
      exact div_nonneg (mul_nonneg h1e.le (by linarith)) hL.le
    · change 0 ≤ 1 - M - (1 - ε) * (1 - p) / Lbar
      have : (1 - ε) * (1 - p) / Lbar ≤ 1 - M := by rw [div_le_iff₀ hL]; nlinarith
      linarith
  · simp [sclerosis_masses]; field_simp; linarith
  · simp [sclerosis_masses]; field_simp; linarith
  · simp [sclerosis_masses]; field_simp; ring

/-- Acemoglu, (23.19) and (23.20) second line, MS pp. 1043, 1045: in the model, with
`w^L < w^H` (entry equilibrium), the unique equilibrium wage is `w^H` and all
entrepreneurs have high skill (`μ(t) = 1`), for any death rate `ε ∈ [0, 1)`. -/
theorem equation_23_19 {ε p M Lbar wH wL b : ℝ} (hL : 0 < Lbar) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hML : 1 < M * Lbar) (hML' : 1 ≤ (1 - M) * Lbar) (hb : 0 ≤ b)
    (hwH : 0 ≤ wH) (hLH : wL < wH) :
    (∀ w e, sclerosis_IsLabourEqm Lbar w (sclerosis_masses ε p M Lbar) (sclerosis_res wH wL b) e →
      w = wH ∧ e 2 = 0 ∧ e 3 = 0) ∧
      ∃ e, sclerosis_IsLabourEqm Lbar wH (sclerosis_masses ε p M Lbar)
        (sclerosis_res wH wL b) e := by
  obtain ⟨hm, h0, h01, -⟩ := sclerosis_masses_spec hL hε0 hε1 hp0 hp1 hML hML'
  have H := sclerosis_entry_unique hm hb hwH hLH.le h0 h01 hL
  refine ⟨fun w e h => ?_, H.1.choose, H.1.choose_spec.1⟩
  have hw := H.2.1 w e h
  subst hw
  exact ⟨rfl, H.2.2 hLH (by linarith) e h⟩

/-- The equilibrium wage correspondence `ε ↦ E(ε)` of the model. -/
def sclerosis_wageSet (p M Lbar wH wL b ε : ℝ) : Set ℝ :=
  {w | ∃ e, sclerosis_IsLabourEqm Lbar w (sclerosis_masses ε p M Lbar) (sclerosis_res wH wL b) e}

/-- Sequential lower hemicontinuity at `ε = 0` from the right (Acemoglu, Definitions A.24–A.25,
used in footnote 4): every sequence `ε_n ∈ (0, 1)`, `ε_n → 0` admits `w_n ∈ E(ε_n)` with
`w_n → w`. -/
def sclerosis_IsLhcPoint (E : ℝ → Set ℝ) (w : ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, ε n ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ E (ε n)) ∧ Tendsto x atTop (𝓝 w)

/-- If `E(ε) = {w^H}` for all `ε ∈ (0, 1)`, the only lower-hemicontinuous point at `0` is `w^H`. -/
theorem sclerosis_lhc_selection {E : ℝ → Set ℝ} {wH : ℝ} (hE : ∀ ε ∈ Ioo (0 : ℝ) 1, E ε = {wH})
    (w : ℝ) : sclerosis_IsLhcPoint E w ↔ w = wH := by
  constructor
  · intro h
    have hs : ∀ n : ℕ, (1 : ℝ) / (n + 2) ∈ Ioo (0 : ℝ) 1 := fun n =>
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := this.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    obtain ⟨x, hx, hlim⟩ := h _ hs ht
    have hxc : x = fun _ => wH := funext fun n => by
      have := hx n
      rw [hE _ (hs n)] at this
      exact this
    rw [hxc] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rintro rfl ε hε _
    exact ⟨fun _ => w, fun n => by rw [hE _ (hε n)]; rfl, tendsto_const_nhds⟩

/-- Acemoglu, footnote 4 and MS p. 1044, in the model (sclerotic case `w^H < w^L`, thresholds held
fixed): without deaths the equilibrium wages form the interval `[w^H, w^L]`; with deaths
`ε ∈ (0, 1)` the wage is `w^H`; and `w^H` is the only point of `E(0)` at which the equilibrium
correspondence is lower hemicontinuous. -/
theorem footnote_23_4 {p M Lbar wH wL b : ℝ} (hL : 0 < Lbar) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hML : 1 < M * Lbar) (hML' : 1 ≤ (1 - M) * Lbar) (hb : 0 ≤ b) (hwH : 0 ≤ wH)
    (hHL : wH < wL) (hHI_L : wL ≤ wH + b) :
    sclerosis_wageSet p M Lbar wH wL b 0 = Icc wH wL ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, sclerosis_wageSet p M Lbar wH wL b ε = {wH}) ∧
      ∀ w, sclerosis_IsLhcPoint (sclerosis_wageSet p M Lbar wH wL b) w ↔ w = wH := by
  have hE : ∀ ε ∈ Ioo (0 : ℝ) 1, sclerosis_wageSet p M Lbar wH wL b ε = {wH} := by
    intro ε hε
    obtain ⟨hm, -, h01, h02⟩ := sclerosis_masses_spec hL hε.1.le hε.2 hp0 hp1 hML hML'
    have H := sclerosis_deaths_unique hm hb hwH hHI_L (by rw [h02]; linarith [hε.1]) h01 hL
    ext w
    exact ⟨fun ⟨e, he⟩ => H.2 w e he, fun hw => by rw [hw]; exact H.1⟩
  refine ⟨?_, hE, sclerosis_lhc_selection hE⟩
  obtain ⟨hm, h00, h01, h02⟩ := sclerosis_masses_spec hL le_rfl one_pos hp0 hp1 hML hML'
  ext w
  exact sclerosis_sclerotic_wages hm hb hwH hHL hHI_L (by rw [h02]; ring) h00 h01 hL w

/-- Acemoglu, (23.20) first line, MS pp. 1044–1045: in the sclerotic equilibrium with deaths and a
positive wage, the high-skill share of entrepreneurs is `(1 − ε)p + ε`, which tends to `p =
σ^Hμ(t − 1) + σ^L(1 − μ(t − 1))` as `ε → 0`. -/
theorem sclerosis_deaths_mu {ε p M Lbar wH wL b : ℝ} {e : Fin 4 → ℝ} (hL : 0 < Lbar)
    (hwH : 0 < wH) (hHL : wH < wL) (hLO : wL - b < wH)
    (h : sclerosis_IsLabourEqm Lbar wH (sclerosis_masses ε p M Lbar) (sclerosis_res wH wL b) e) :
    Lbar * (sclerosis_masses ε p M Lbar 0 * e 0 + sclerosis_masses ε p M Lbar 1 * e 1) =
      (1 - ε) * p + ε := by
  rw [(sclerosis_deaths_share hwH hHL hLO h).2.2]
  simp [sclerosis_masses]
  field_simp
  ring

end LabourMarket


section Democracy

/-- Acemoglu, §23.3.2, MS p. 1045: at the tax stage capital is sunk, so per-capita transfers are
`τc` with `c = α⁻¹k^αL̄Σa > 0`; the workers' unique choice on `[0, τ̂]` is `τ = τ̂`. -/
theorem proposition_23_4_tax {c τhat τ : ℝ} (hc : 0 < c) (hτ : τ ∈ Icc 0 τhat) (hne : τ ≠ τhat) :
    τ * c < τhat * c :=
  mul_lt_mul_of_pos_right (lt_of_le_of_ne hτ.2 hne) hc

/-- Per-capita transfers when the mass `1/L̄` of entrepreneurs has high-skill share `μ`:
`α⁻¹τ(β(1 − τ))^{α/(1−α)}(μA^H + (1 − μ)A^L)`. -/
noncomputable def sclerosis_transfer (α β τ AH AL μ : ℝ) : ℝ :=
  α⁻¹ * τ * (β * (1 - τ)) ^ (α / (1 - α)) * (μ * AH + (1 - μ) * AL)

/-- Acemoglu, (23.21), MS p. 1045: with `τ = τ̂` the tax revenue from `μ/L̄` high-skill and
`(1 − μ)/L̄` low-skill entrepreneurs is `α⁻¹τ̂(β(1 − τ̂))^{α/(1−α)}L̄Σa`, i.e.
`sclerosis_transfer`. -/
theorem equation_23_21 {α β τhat Lbar AH AL μ : ℝ} (hβ : 0 < β) (hAH : 0 < AH) (hAL : 0 < AL)
    (hL : 0 < Lbar) (hτ : τhat ≤ 1) :
    μ / Lbar * (τhat * (sclerosis_kStar α β τhat Lbar AH ^ α * (AH * Lbar) ^ (1 - α) / α)) +
        (1 - μ) / Lbar *
          (τhat * (sclerosis_kStar α β τhat Lbar AL ^ α * (AL * Lbar) ^ (1 - α) / α)) =
      sclerosis_transfer α β τhat AH AL μ := by
  rw [equation_23_11 hβ hAH hL hτ, equation_23_11 hβ hAL hL hτ]
  unfold sclerosis_transfer
  field_simp

/-- Acemoglu, §23.3.2, MS p. 1046: `b = 0` maximises the workers' `w^E + T^E`. The entry wage
`w^H(b) = max(P^H − b + D, 0)` falls with `b`, and transfers are highest with only high-skill
entrepreneurs (`μ = 1`); for `b > 0` and `P^H + D > 0` the sum is strictly lower. -/
theorem proposition_23_4_barrier {α β τhat AH AL P D b μ : ℝ} (hα0 : 0 < α) (hβ : 0 < β)
    (hτ0 : 0 ≤ τhat) (hτ1 : τhat < 1) (hAA : AL < AH) (hb : 0 < b) (hPD : 0 < P + D)
    (hμ : μ ≤ 1) :
    max (P - b + D) 0 + sclerosis_transfer α β τhat AH AL μ <
      max (P - 0 + D) 0 + sclerosis_transfer α β τhat AH AL 1 := by
  have hw : max (P - b + D) 0 < max (P - 0 + D) 0 := by
    rw [sub_zero, max_eq_left hPD.le]
    exact max_lt (by linarith) hPD
  have hT : sclerosis_transfer α β τhat AH AL μ ≤ sclerosis_transfer α β τhat AH AL 1 := by
    unfold sclerosis_transfer
    have hc : 0 ≤ α⁻¹ * τhat * (β * (1 - τhat)) ^ (α / (1 - α)) := by
      have := Real.rpow_nonneg (mul_nonneg hβ.le (by linarith : (0 : ℝ) ≤ 1 - τhat)) (α / (1 - α))
      positivity
    apply mul_le_mul_of_nonneg_left _ hc
    nlinarith
  linarith

/-- Acemoglu, §23.3.2, MS p. 1046: with no entry barriers (`b ≡ 0`) the continuation terms
vanish, `V^z − W^z = Π^z`; so the thresholds (23.16)–(23.17) are the net revenues. -/
theorem proposition_23_4_thresholds {β σH σL Lbar : ℝ} {w T PiH PiL VH VL WH WL : ℕ → ℝ}
    (hV : sclerosis_IsValue β σH σL Lbar w T PiH PiL (fun _ => 0) VH VL WH WL) (t : ℕ) :
    VH t - WH t = PiH t ∧ VL t - WL t = PiL t := by
  obtain ⟨h1, h2, h3, h4⟩ := hV t
  simp only [zero_mul, sub_zero] at h1 h2
  constructor <;> linarith

/-- The net revenue per worker is `c·A`, so it is strictly increasing in talent. -/
theorem sclerosis_netRev_lt {α β τ AL AH : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAL : 0 < AL) (hAA : AL < AH) (hτ : τ < 1) :
    elite_netRev α β AL τ < elite_netRev α β AH τ := by
  rw [elite_netRev_eq' hα0 hα1 hβ hAL hτ.le, elite_netRev_eq' hα0 hα1 hβ (by linarith) hτ.le]
  have : 0 < β ^ (α / (1 - α)) / α * ((1 - α) * (1 - τ) ^ (α / (1 - α) + 1)) := by
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - τ) (α / (1 - α) + 1)
    have : 0 < 1 - α := by linarith
    positivity
  nlinarith

/-- Acemoglu, (23.23) (corrected), MS p. 1046: the zero-rent wage `π^H(τ̂)` equals
`(1 − α)(1 − τ̂)Y^D` with `Y^D = α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H`. -/
theorem equation_23_23 {α β τhat AH : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAH : 0 < AH) (hτ : τhat ≤ 1) :
    elite_netRev α β AH τhat =
      (1 - α) * (1 - τhat) * ((β * (1 - τhat)) ^ (α / (1 - α)) * AH / α) := by
  have hg : α / (1 - α) + 1 ≠ 0 := by
    have : 0 < α / (1 - α) := div_pos hα0 (by linarith)
    linarith
  rw [elite_netRev_eq' hα0 hα1 hβ hAH hτ, Real.mul_rpow hβ.le (by linarith),
    Real.rpow_add_one' (by linarith) hg]
  ring

/-- Acemoglu, Proposition 23.4, MS p. 1046 (corrected wage). In democracy (`b ≡ 0`, so by
`proposition_23_4_thresholds` the thresholds are `w^H = π^H(τ̂)`, `w^L = π^L(τ̂)`), at any date and
for any death rate `ε ∈ [0, 1)`, the unique equilibrium wage is
`w^D = π^H(τ̂) = (1 − α)(1 − τ̂)Y^D`, it is attained, and only high-skill agents are
entrepreneurs (`μ(t) = 1`). -/
theorem proposition_23_4 {α β τhat AH AL ε p M Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ1 : τhat < 1) (hAL : 0 < AL) (hAA : AL < AH) (hL : 0 < Lbar)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hp0 : 0 ≤ p) (hp1 : p < 1) (hML : 1 < M * Lbar)
    (hML' : 1 ≤ (1 - M) * Lbar) :
    (∀ w e, sclerosis_IsLabourEqm Lbar w (sclerosis_masses ε p M Lbar)
        (sclerosis_res (elite_netRev α β AH τhat) (elite_netRev α β AL τhat) 0) e →
        w = elite_netRev α β AH τhat ∧ e 2 = 0 ∧ e 3 = 0) ∧
      (∃ e, sclerosis_IsLabourEqm Lbar (elite_netRev α β AH τhat) (sclerosis_masses ε p M Lbar)
        (sclerosis_res (elite_netRev α β AH τhat) (elite_netRev α β AL τhat) 0) e) ∧
      elite_netRev α β AH τhat =
        (1 - α) * (1 - τhat) * ((β * (1 - τhat)) ^ (α / (1 - α)) * AH / α) := by
  have hAH : 0 < AH := by linarith
  have H := equation_23_19 (b := 0) hL hε0 hε1 hp0 hp1 hML hML' le_rfl
    (elite_netRev_pos hα0 hα1 hβ hAH hτ1).le (sclerosis_netRev_lt hα0 hα1 hβ hAL hAA hτ1)
  exact ⟨H.1, H.2, equation_23_23 hα0 hα1 hβ hAH hτ1.le⟩

/-- Acemoglu, (23.22), MS p. 1046: in the democratic equilibrium the constant values
`V^H = W^H = W^L = W = (w^D + T^D)/(1 − β)` (and `V^L = W + L̄(π^L − π^H) < W`) solve the value
recursions with `b ≡ 0`, `w ≡ w^D = π^H`, `T ≡ T^D`, `Π^H ≡ 0`, `Π^L ≡ L̄(π^L − π^H)`. -/
theorem equation_23_22 {β σH σL Lbar PH PL TD : ℝ} (hβ1 : β < 1) (hL : 0 < Lbar)
    (hP : PL < PH) :
    sclerosis_IsValue β σH σL Lbar (fun _ => PH) (fun _ => TD) (fun _ => 0)
      (fun _ => Lbar * (PL - PH)) (fun _ => 0) (fun _ => (PH + TD) / (1 - β))
      (fun _ => (PH + TD) / (1 - β) + Lbar * (PL - PH)) (fun _ => (PH + TD) / (1 - β))
      (fun _ => (PH + TD) / (1 - β)) := by
  intro t
  have hneg : Lbar * (PL - PH) < 0 := mul_neg_of_pos_of_neg hL (by linarith)
  set W := (PH + TD) / (1 - β) with hW
  have hm1 : max W (W + Lbar * (PL - PH)) = W := max_eq_left (by linarith)
  have hm2 : max W (W + Lbar * (PL - PH) - 0 * Lbar) = W := max_eq_left (by linarith)
  have hm3 : max W (W - 0 * Lbar) = W := by simp
  have hm4 : max W W = W := max_self W
  have hWe : W = PH + TD + β * W := by
    rw [hW]; field_simp [show 1 - β ≠ 0 by linarith]; ring
  simp only [hm1, hm2, hm3, hm4]
  refine ⟨by linear_combination hWe, by linear_combination hWe, by linear_combination hWe,
    by linear_combination hWe⟩

/-- Acemoglu, (23.23), MS p. 1046, as printed: `w^D = (1 − α)α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H`. False:
at `α = β = τ̂ = 1/2`, `A^H = 1` the zero-rent wage is `1/8`, the printed one `1/4`. -/
theorem equation_23_23_printed_false :
    ¬ ∀ α β τhat AH : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 ≤ τhat → τhat < 1 → 0 < AH →
      elite_netRev α β AH τhat = (1 - α) / α * (β * (1 - τhat)) ^ (α / (1 - α)) * AH := by
  intro h
  have h1 := h (1 / 2) (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos
  rw [elite_half_netRev one_pos (by norm_num)] at h1
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [e, Real.rpow_one] at h1
  norm_num at h1

/-- At the printed (23.23) wage, which exceeds `π^H(τ̂)` for `τ̂ > 0`, entrepreneurs lose money
and the labour market does not clear: in the model with `b ≡ 0` there is no equilibrium at it. -/
theorem sclerosis_printedWage_noEqm {α β τhat AH AL ε p M Lbar : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hτ0 : 0 < τhat) (hτ1 : τhat < 1) (hAL : 0 < AL)
    (hAA : AL < AH) (hL : 0 < Lbar) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hML : 1 < M * Lbar) (hML' : 1 ≤ (1 - M) * Lbar) :
    elite_netRev α β AH τhat < (1 - α) / α * (β * (1 - τhat)) ^ (α / (1 - α)) * AH ∧
      ∀ e, ¬ sclerosis_IsLabourEqm Lbar ((1 - α) / α * (β * (1 - τhat)) ^ (α / (1 - α)) * AH)
        (sclerosis_masses ε p M Lbar)
        (sclerosis_res (elite_netRev α β AH τhat) (elite_netRev α β AL τhat) 0) e := by
  have hAH : 0 < AH := by linarith
  have hlt : elite_netRev α β AH τhat < (1 - α) / α * (β * (1 - τhat)) ^ (α / (1 - α)) * AH := by
    rw [equation_23_23 hα0 hα1 hβ hAH hτ1.le]
    have hy : 0 < (β * (1 - τhat)) ^ (α / (1 - α)) * AH / α := by
      have := Real.rpow_pos_of_pos (mul_pos hβ (by linarith : (0 : ℝ) < 1 - τhat)) (α / (1 - α))
      positivity
    have : (1 - α) / α * (β * (1 - τhat)) ^ (α / (1 - α)) * AH =
        (1 - α) * ((β * (1 - τhat)) ^ (α / (1 - α)) * AH / α) := by ring
    rw [this]
    have h1α : 0 < 1 - α := by linarith
    nlinarith [mul_pos h1α hy]
  refine ⟨hlt, fun e he => ?_⟩
  have := ((proposition_23_4 hα0 hα1 hβ hτ1 hAL hAA hL hε0 hε1 hp0 hp1 hML hML').1 _ e he).1
  linarith

/-- Acemoglu, (23.24), MS p. 1046: output per capita in democracy (mass `1/L̄` of high-skill
entrepreneurs, each producing `y = α⁻¹k^α(A^HL̄)^{1−α}` at `k*`) is
`Y^D = α⁻¹(β(1 − τ̂))^{α/(1−α)}A^H`. -/
theorem equation_23_24 {α β τhat AH Lbar : ℝ} (hβ : 0 < β) (hAH : 0 < AH) (hL : 0 < Lbar)
    (hτ : τhat ≤ 1) :
    1 / Lbar * (sclerosis_kStar α β τhat Lbar AH ^ α * (AH * Lbar) ^ (1 - α) / α) =
      α⁻¹ * (β * (1 - τhat)) ^ (α / (1 - α)) * AH := by
  have hks : 0 ≤ sclerosis_kStar α β τhat Lbar AH :=
    mul_nonneg (taxGrowth_cdKhat_nonneg hβ hAH hτ) hL.le
  have hsk : sclerosis_kStar α β τhat Lbar AH / Lbar = taxGrowth_cdKhat α β AH τhat := by
    unfold sclerosis_kStar; field_simp
  rw [equation_22_17 hAH hks hL, hsk, taxGrowth_cdF_khat hβ hAH hτ]
  field_simp

/-- Acemoglu, MS p. 1047: net output per capita in democracy (output less investment) is
`(α⁻¹ − β(1 − τ̂))(β(1 − τ̂))^{α/(1−α)}A^H`. -/
theorem sclerosis_netOutput_democracy {α β τhat AH Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAH : 0 < AH) (hL : 0 < Lbar) (hτ : τhat ≤ 1) :
    1 / Lbar * (sclerosis_kStar α β τhat Lbar AH ^ α * (AH * Lbar) ^ (1 - α) / α -
        sclerosis_kStar α β τhat Lbar AH) =
      (α⁻¹ - β * (1 - τhat)) * (β * (1 - τhat)) ^ (α / (1 - α)) * AH := by
  have h := equation_23_24 (α := α) hβ hAH hL hτ
  have hk : 1 / Lbar * sclerosis_kStar α β τhat Lbar AH =
      β * (1 - τhat) * (β * (1 - τhat)) ^ (α / (1 - α)) * AH := by
    have hg : α / (1 - α) + 1 ≠ 0 := by
      have : 0 < α / (1 - α) := div_pos hα0 (by linarith)
      linarith
    unfold sclerosis_kStar taxGrowth_cdKhat
    rw [taxGrowth_exp hα1, Real.rpow_add_one' (mul_nonneg hβ.le (by linarith)) hg]
    field_simp
  rw [mul_sub, h, hk]
  ring

end Democracy

end Acemoglu.PoliticalInstitutions
