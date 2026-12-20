/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Directed technical change with knowledge spillovers (Acemoglu, §15.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.4 (MS pp. 585–589), with
Exercises 15.8–15.11, 15.12(2) and 15.13. The two-sector economy of §15.3 (final good
`[γ_L Y_L^{(ε−1)/ε} + γ_H Y_H^{(ε−1)/ε}]^{ε/(ε−1)}`, machine varieties `N_L`, `N_H`, derived
elasticity `σ = 1 + (ε − 1)β`) in which research is done by `S` scientists with the innovation
possibilities frontier (15.32) `Ṅ_L = η_L N_L^{(1+δ)/2} N_H^{(1−δ)/2} S_L`,
`Ṅ_H = η_H N_L^{(1−δ)/2} N_H^{(1+δ)/2} S_H`. Throughout `γ = γ_H/γ_L`, `η = η_H/η_L`,
`N = N_H/N_L`, `h = H/L`.

* Statics (from §15.3): the relative price (15.18) `spilloverDTC_relPrice`, the relative profit
  `π_H/π_L = p^{1/β}h` (`spilloverDTC_relProfit`, closed form `spilloverDTC_relProfit_eq`) and the
  relative wage `ω = p^{1/β}N` (15.19) (`spilloverDTC_relWage`, `spilloverDTC_relWage_eq`).
* (15.32): growth rates in terms of `N` (`equation_15_32`); the relative marginal research
  productivity `η N^δ`, equal to `η` for `δ = 0` and `ηN` for `δ = 1`
  (`spilloverDTC_research_ratio`).
* **Exercise 15.8**: free entry for a research firm with linear technology (`exercise_15_8`), giving
  (15.34)–(15.35) (`equation_15_34_35`); (15.36) from both free-entry equalities (`equation_15_36`).
* (15.37) (**Exercise 15.9**): technology market clearing `ηN^δπ_H/π_L = 1` holds iff `N = N*`
  (`equation_15_37`, `exercise_15_9`), provided `δσ ≠ 1`; key identity
  `ηN^δπ_H/π_L = (N*/N)^{(1−δσ)/σ}` (`spilloverDTC_clearing_eq`); for `δσ = 1` the condition does
  not involve `N` (`equation_15_37_knife_edge`); `δ = 0` gives (15.27)
  (`equation_15_37_delta_zero`).
* (15.38): the long-run relative wage (`equation_15_38`).
* (15.39): the scientist allocation, corrected (`equation_15_39`), and the printed form refuted
  (`equation_15_39_printed_false`).
* **Proposition 15.6** (**Exercise 15.10**): uniqueness of the BGP, the allocation of scientists and
  the growth rate (15.40) (`proposition_15_6`), existence with `g* > 0`
  (`proposition_15_6_exists`, `equation_15_40`), the transversality condition
  (`spilloverDTC_tvc_iff`, `proposition_15_6_tvc`); all together `exercise_15_10`.
* **Exercise 15.11**: `S_H*` rises with `η_H` when `1 < σ < 1/δ`, falls when `σ < 1`
  (`exercise_15_11_mono`, `exercise_15_11_anti`).
* **Exercise 15.12(2)**: the derivative of `η N^δ π_H/π_L` in `N` is negative iff `δσ < 1`
  (`exercise_15_12_2`).
* **Proposition 15.8** (**Exercise 15.13**): weak equilibrium bias holds iff `δσ < 1` (for `σ ≠ 1`)
  (`proposition_15_8`, `exercise_15_13`); the printed version (no `σ < 1/δ`) is false
  (`proposition_15_8_printed_false`, at `δ = 0.9`, `σ = 1.5`).
* **Proposition 15.9**: strong bias when `2 − δ < σ < 1/δ` (`proposition_15_9`), none when
  `σ < 2 − δ` (`proposition_15_9_converse`); printed version
  false (`proposition_15_9_printed_false`); for `δ = 1` the region is empty
  (`proposition_15_9_delta_one_empty`) and `ω*` always falls (`proposition_15_9_delta_one`).
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set

section SpilloverStatics

/-- Acemoglu, (15.18), MS p. 574: the relative price `p = p_H/p_L = γ^{εβ/σ}(N h)^{−β/σ}` of the
two intermediate goods, with `N = N_H/N_L` and `h = H/L`. -/
noncomputable def spilloverDTC_relPrice (γ ε β σ N h : ℝ) : ℝ :=
  γ ^ (ε * β / σ) * (N * h) ^ (-β / σ)

/-- Acemoglu, (15.15) and (15.24), MS pp. 574–575: relative profits (and relative BGP values)
`π_H/π_L = V_H/V_L = p^{1/β} H/L`. -/
noncomputable def spilloverDTC_relProfit (γ ε β σ N h : ℝ) : ℝ :=
  spilloverDTC_relPrice γ ε β σ N h ^ (1 / β) * h

/-- Acemoglu, (15.19), MS p. 575: the relative wage (relative marginal product)
`ω = w_H/w_L = p^{1/β} N_H/N_L`. -/
noncomputable def spilloverDTC_relWage (γ ε β σ N h : ℝ) : ℝ :=
  spilloverDTC_relPrice γ ε β σ N h ^ (1 / β) * N

theorem spilloverDTC_relPrice_pos {γ ε β σ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h) :
    0 < spilloverDTC_relPrice γ ε β σ N h := by
  unfold spilloverDTC_relPrice; positivity

/-- Acemoglu, (15.25), MS p. 576: `π_H/π_L = γ^{ε/σ} N^{−1/σ} h^{(σ−1)/σ}`. -/
theorem spilloverDTC_relProfit_eq {γ ε β σ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_relProfit γ ε β σ N h =
      γ ^ (ε / σ) * N ^ (-1 / σ) * h ^ ((σ - 1) / σ) := by
  have hp := spilloverDTC_relPrice_pos (ε := ε) (β := β) (σ := σ) hγ hN hh
  unfold spilloverDTC_relProfit
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_relPrice at hp ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, (15.19), MS p. 575: `ω = γ^{ε/σ} N^{(σ−1)/σ} h^{−1/σ}`. -/
theorem spilloverDTC_relWage_eq {γ ε β σ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_relWage γ ε β σ N h =
      γ ^ (ε / σ) * N ^ ((σ - 1) / σ) * h ^ (-1 / σ) := by
  have hp := spilloverDTC_relPrice_pos (ε := ε) (β := β) (σ := σ) hγ hN hh
  unfold spilloverDTC_relWage
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_relPrice at hp ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, (15.32), MS p. 586: with `N = N_H/N_L`, the growth rates implied by the innovation
possibilities frontier are `Ṅ_L/N_L = η_L N^{(1−δ)/2} S_L` and `Ṅ_H/N_H = η_H N^{(δ−1)/2} S_H`. -/
theorem equation_15_32 {ηL ηH δ NL NH SL SH : ℝ} (hL : 0 < NL) (hH : 0 < NH) :
    ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * SL / NL =
        ηL * (NH / NL) ^ ((1 - δ) / 2) * SL ∧
      ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * SH / NH =
        ηH * (NH / NL) ^ ((δ - 1) / 2) * SH := by
  have e1 : NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) / NL = (NH / NL) ^ ((1 - δ) / 2) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  have e2 : NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) / NH = (NH / NL) ^ ((δ - 1) / 2) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  constructor
  · rw [← e1]; ring
  · rw [← e2]; ring

/-- Acemoglu, §15.4, MS p. 586: the relative marginal productivity of scientists in the two
research lines, `(∂Ṅ_H/∂S_H)/(∂Ṅ_L/∂S_L) = η (N_H/N_L)^δ`; it is `η` with no state dependence
(`δ = 0`) and `η N_H/N_L` with extreme state dependence (`δ = 1`). -/
theorem spilloverDTC_research_ratio {ηL ηH δ NL NH : ℝ} (hηL : 0 < ηL) (hL : 0 < NL)
    (hH : 0 < NH) :
    ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) / (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2)) =
        ηH / ηL * (NH / NL) ^ δ ∧
      (δ = 0 → ηH / ηL * (NH / NL) ^ δ = ηH / ηL) ∧
      (δ = 1 → ηH / ηL * (NH / NL) ^ δ = ηH / ηL * (NH / NL)) := by
  refine ⟨?_, fun h => by simp [h], fun h => by simp [h]⟩
  have key : NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) / (NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2)) =
      (NH / NL) ^ δ := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  rw [← key]
  field_simp

end SpilloverStatics

section SpilloverFreeEntry

/-- Acemoglu, Exercise 15.8, MS p. 605: **free entry in research**. A research firm hiring `S ≥ 0`
scientists at wage `w` obtains `a` (the value of the new machines one scientist produces, e.g.
`a = η_L N_L^{(1+δ)/2} N_H^{(1−δ)/2} V_L`) per scientist. `S` maximises `(a − w)S` over `S ≥ 0` iff
`a ≤ w`, with equality when `S > 0`: these are (15.34) and (15.35). -/
theorem exercise_15_8 {a w S : ℝ} (hS : 0 ≤ S) :
    (∀ S', 0 ≤ S' → (a - w) * S' ≤ (a - w) * S) ↔ a ≤ w ∧ (0 < S → a = w) := by
  constructor
  · intro h
    have h1 : a ≤ w := by
      by_contra hc
      push Not at hc
      have := h (S + 1) (by linarith)
      nlinarith
    refine ⟨h1, fun hSpos => ?_⟩
    have := h 0 le_rfl
    by_contra hne
    have hlt : a - w < 0 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · linarith
      · exact absurd h' hne
    nlinarith
  · rintro ⟨h1, h2⟩ S' hS'
    rcases eq_or_lt_of_le hS with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hS'
    · rw [h2 hpos, sub_self, zero_mul, zero_mul]

/-- Acemoglu, (15.34)–(15.35), MS p. 586: the free-entry conditions for the two research lines,
from `exercise_15_8` applied to each line. -/
theorem equation_15_34_35 {ηL ηH δ NL NH VL VH wS SL SH : ℝ} (hSL : 0 ≤ SL) (hSH : 0 ≤ SH)
    (hoptL : ∀ S', 0 ≤ S' →
      (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL - wS) * S' ≤
        (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL - wS) * SL)
    (hoptH : ∀ S', 0 ≤ S' →
      (ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH - wS) * S' ≤
        (ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH - wS) * SH) :
    (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL ≤ wS ∧
        (0 < SL → ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL = wS)) ∧
      (ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH ≤ wS ∧
        (0 < SH → ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH = wS)) :=
  ⟨(exercise_15_8 hSL).1 hoptL, (exercise_15_8 hSH).1 hoptH⟩

/-- Acemoglu, (15.36), MS p. 586: when both free-entry conditions hold with equality,
`η_L N_L^δ V_L = η_H N_H^δ V_H`. -/
theorem equation_15_36 {ηL ηH δ NL NH VL VH wS : ℝ} (hL : 0 < NL) (hH : 0 < NH)
    (hEL : ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL = wS)
    (hEH : ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH = wS) :
    ηL * NL ^ δ * VL = ηH * NH ^ δ * VH := by
  have hc : 0 < NL ^ ((1 - δ) / 2) * NH ^ ((1 - δ) / 2) := by positivity
  have eL : NL ^ ((1 + δ) / 2) = NL ^ δ * NL ^ ((1 - δ) / 2) := by
    rw [← Real.rpow_add hL]; ring_nf
  have eH : NH ^ ((1 + δ) / 2) = NH ^ δ * NH ^ ((1 - δ) / 2) := by
    rw [← Real.rpow_add hH]; ring_nf
  rw [eL] at hEL
  rw [eH] at hEH
  have : (ηL * NL ^ δ * VL) * (NL ^ ((1 - δ) / 2) * NH ^ ((1 - δ) / 2)) =
      (ηH * NH ^ δ * VH) * (NL ^ ((1 - δ) / 2) * NH ^ ((1 - δ) / 2)) := by
    linear_combination hEL - hEH
  exact mul_right_cancel₀ hc.ne' this

end SpilloverFreeEntry

section SpilloverRelativeTechnology

/-- Acemoglu, (15.37), MS p. 587: the BGP relative technology
`N* = η^{σ/(1−δσ)} γ^{ε/(1−δσ)} h^{(σ−1)/(1−δσ)}`. -/
noncomputable def spilloverDTC_Nstar (η γ ε σ δ h : ℝ) : ℝ :=
  η ^ (σ / (1 - δ * σ)) * γ ^ (ε / (1 - δ * σ)) * h ^ ((σ - 1) / (1 - δ * σ))

/-- Acemoglu, (15.38), MS p. 587: the long-run relative wage
`ω* = η^{(σ−1)/(1−δσ)} γ^{(1−δ)ε/(1−δσ)} h^{(σ−2+δ)/(1−δσ)}`. -/
noncomputable def spilloverDTC_omegaStar (η γ ε σ δ h : ℝ) : ℝ :=
  η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) *
    h ^ ((σ - 2 + δ) / (1 - δ * σ))

/-- The technology-market-clearing ratio `η N^δ π_H/π_L = (η_H N_H^δ π_H)/(η_L N_L^δ π_L)`;
(15.36) says it equals `1`. -/
noncomputable def spilloverDTC_clearing (η γ ε β σ δ N h : ℝ) : ℝ :=
  η * N ^ δ * spilloverDTC_relProfit γ ε β σ N h

theorem spilloverDTC_Nstar_pos {η γ ε σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) :
    0 < spilloverDTC_Nstar η γ ε σ δ h := by
  unfold spilloverDTC_Nstar; positivity

theorem spilloverDTC_omegaStar_pos {η γ ε σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) :
    0 < spilloverDTC_omegaStar η γ ε σ δ h := by
  unfold spilloverDTC_omegaStar; positivity

/-- The key identity behind (15.37) and Proposition 15.7:
`η N^δ π_H/π_L = (N*/N)^{(1−δσ)/σ}`. -/
theorem spilloverDTC_clearing_eq {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_clearing η γ ε β σ δ N h =
      (spilloverDTC_Nstar η γ ε σ δ h / N) ^ ((1 - δ * σ) / σ) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  unfold spilloverDTC_clearing
  rw [spilloverDTC_relProfit_eq hγ hN hh hβ hσ]
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_Nstar at hS ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.37), MS p. 587: when `δσ ≠ 1`, technology market clearing (15.36) holds iff
the relative technology is `N*`. -/
theorem equation_15_37 {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_clearing η γ ε β σ δ N h = 1 ↔ N = spilloverDTC_Nstar η γ ε σ δ h := by
  rw [spilloverDTC_clearing_eq hη hγ hN hh hβ hσ hds]
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  have he : (1 - δ * σ) / σ ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hds)) hσ
  constructor
  · intro h1
    have h2 : spilloverDTC_Nstar η γ ε σ δ h / N = 1 := by
      have := congrArg (fun y => y ^ ((1 - δ * σ) / σ)⁻¹) h1
      simp only [Real.one_rpow] at this
      rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ he, Real.rpow_one] at this
    field_simp at h2
    exact h2.symm
  · intro h1
    rw [← h1, div_self hN.ne', Real.one_rpow]

/-- Acemoglu, Exercise 15.9, MS p. 605: derive (15.37) (see `equation_15_37`). -/
theorem exercise_15_9 {η γ ε β σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_clearing η γ ε β σ δ (spilloverDTC_Nstar η γ ε σ δ h) h = 1 :=
  (equation_15_37 hη hγ (spilloverDTC_Nstar_pos hη hγ hh) hh hβ hσ hds).2 rfl

/-- Acemoglu, §15.4, MS p. 587 (the knife edge `δσ = 1`, not treated in the text): then
`η N^δ π_H/π_L = η γ^{ε/σ} h^{(σ−1)/σ}` does not depend on `N`, so (15.36) either holds for every
relative technology or for none. -/
theorem equation_15_37_knife_edge {η γ ε β σ δ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ = 1) :
    spilloverDTC_clearing η γ ε β σ δ N h = η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) := by
  unfold spilloverDTC_clearing
  rw [spilloverDTC_relProfit_eq hγ hN hh hβ hσ]
  have hδ : δ = 1 / σ := by field_simp; linarith
  have : N ^ δ * N ^ (-1 / σ) = 1 := by
    rw [← Real.rpow_add hN, hδ, show 1 / σ + -1 / σ = 0 by ring, Real.rpow_zero]
  calc η * N ^ δ * (γ ^ (ε / σ) * N ^ (-1 / σ) * h ^ ((σ - 1) / σ))
      = η * (N ^ δ * N ^ (-1 / σ)) * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) := by ring
    _ = _ := by rw [this, mul_one]

/-- Acemoglu, §15.4, MS p. 587: with no state dependence (`δ = 0`), (15.37) reduces to the
lab-equipment relative technology (15.27), `N* = η^σ γ^ε h^{σ−1}`. -/
theorem equation_15_37_delta_zero (η γ ε σ h : ℝ) :
    spilloverDTC_Nstar η γ ε σ 0 h = η ^ σ * γ ^ ε * h ^ (σ - 1) := by
  simp [spilloverDTC_Nstar]

/-- Acemoglu, (15.38), MS p. 587: substituting (15.37) into (15.19) gives the long-run relative
wage `ω*`. -/
theorem equation_15_38 {η γ ε β σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h) h =
      spilloverDTC_omegaStar η γ ε σ δ h := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  rw [spilloverDTC_relWage_eq hγ hS hh hβ hσ]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (spilloverDTC_omegaStar_pos hη hγ hh)) ?_
  unfold spilloverDTC_Nstar at hS ⊢
  unfold spilloverDTC_omegaStar
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

end SpilloverRelativeTechnology

section SpilloverBGP

/-- Acemoglu, (15.40), MS p. 587: the BGP growth rate
`g* = η_L η_H N^{(δ−1)/2} S / (η_H N^{δ−1} + η_L)`. -/
noncomputable def spilloverDTC_gstar (ηL ηH δ S N : ℝ) : ℝ :=
  ηL * ηH * N ^ ((δ - 1) / 2) * S / (ηH * N ^ (δ - 1) + ηL)

/-- BGP scientists in the `L` line: `S_L = S η N^{δ−1}/(1 + η N^{δ−1})`. -/
noncomputable def spilloverDTC_SLstar (ηL ηH δ S N : ℝ) : ℝ :=
  S * (ηH / ηL * N ^ (δ - 1)) / (1 + ηH / ηL * N ^ (δ - 1))

/-- BGP scientists in the `H` line: `S_H = S/(1 + η N^{δ−1})`. -/
noncomputable def spilloverDTC_SHstar (ηL ηH δ S N : ℝ) : ℝ :=
  S / (1 + ηH / ηL * N ^ (δ - 1))

theorem spilloverDTC_half_sq {N δ : ℝ} (hN : 0 < N) :
    N ^ ((δ - 1) / 2) * N ^ ((δ - 1) / 2) = N ^ (δ - 1) ∧
      N ^ ((1 - δ) / 2) * N ^ ((δ - 1) / 2) = 1 := by
  constructor
  · rw [← Real.rpow_add hN]; ring_nf
  · rw [← Real.rpow_add hN]; ring_nf; exact Real.rpow_zero N

/-- Acemoglu, Proposition 15.6 and (15.40), MS p. 587 (Exercise 15.10): **uniqueness of the BGP
with knowledge spillovers.** Suppose `δσ ≠ 1`. Any BGP — a relative technology `N > 0`
satisfying (15.36), an allocation `S_L + S_H = S` of scientists with both lines growing at a common
rate `g` — has `N = N*` from (15.37), the allocation `S_L*`, `S_H*`, and `g = g*` from (15.40). -/
theorem proposition_15_6 {ηL ηH γ ε β σ δ S h : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) {N SL SH g : ℝ} (hN : 0 < N)
    (hsum : SL + SH = S) (hclear : spilloverDTC_clearing (ηH / ηL) γ ε β σ δ N h = 1)
    (hgL : ηL * N ^ ((1 - δ) / 2) * SL = g) (hgH : ηH * N ^ ((δ - 1) / 2) * SH = g) :
    N = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧ SL = spilloverDTC_SLstar ηL ηH δ S N ∧
      SH = spilloverDTC_SHstar ηL ηH δ S N ∧ g = spilloverDTC_gstar ηL ηH δ S N := by
  have hNe : N = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h :=
    (equation_15_37 (div_pos hηH hηL) hγ hN hh hβ hσ hds).1 hclear
  obtain ⟨hsq, hone⟩ := spilloverDTC_half_sq (δ := δ) hN
  have hD : 0 < 1 + ηH / ηL * N ^ (δ - 1) := by positivity
  have h2 : ηL * SL = ηH * N ^ (δ - 1) * SH := by
    have h1 : ηL * N ^ ((1 - δ) / 2) * SL * N ^ ((δ - 1) / 2) =
        ηH * N ^ ((δ - 1) / 2) * SH * N ^ ((δ - 1) / 2) := by rw [hgL, hgH]
    rw [← hsq]
    calc ηL * SL = ηL * SL * (N ^ ((1 - δ) / 2) * N ^ ((δ - 1) / 2)) := by rw [hone, mul_one]
      _ = ηL * N ^ ((1 - δ) / 2) * SL * N ^ ((δ - 1) / 2) := by ring
      _ = _ := by rw [h1]; ring
  have hSL : SL = ηH / ηL * N ^ (δ - 1) * SH := by
    field_simp
    linarith
  have hSH : SH = spilloverDTC_SHstar ηL ηH δ S N := by
    unfold spilloverDTC_SHstar
    rw [eq_div_iff hD.ne', ← hsum, hSL]; ring
  refine ⟨hNe, ?_, hSH, ?_⟩
  · unfold spilloverDTC_SLstar
    rw [hSL, hSH]; unfold spilloverDTC_SHstar; field_simp
  · rw [← hgH, hSH]
    unfold spilloverDTC_SHstar spilloverDTC_gstar
    field_simp
    ring

/-- Acemoglu, Proposition 15.6 and (15.40), MS p. 587 (Exercise 15.10): **existence of the BGP**.
At `N = N*` the allocation `S_L*`, `S_H*` uses all scientists, both lines are active and grow at
the common rate `g*` of (15.40), and `g* > 0`. -/
theorem proposition_15_6_exists {ηL ηH δ S N : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hS : 0 < S)
    (hN : 0 < N) :
    0 < spilloverDTC_SLstar ηL ηH δ S N ∧ 0 < spilloverDTC_SHstar ηL ηH δ S N ∧
      spilloverDTC_SLstar ηL ηH δ S N + spilloverDTC_SHstar ηL ηH δ S N = S ∧
      ηL * N ^ ((1 - δ) / 2) * spilloverDTC_SLstar ηL ηH δ S N =
        spilloverDTC_gstar ηL ηH δ S N ∧
      ηH * N ^ ((δ - 1) / 2) * spilloverDTC_SHstar ηL ηH δ S N =
        spilloverDTC_gstar ηL ηH δ S N ∧
      0 < spilloverDTC_gstar ηL ηH δ S N := by
  obtain ⟨hsq, hone⟩ := spilloverDTC_half_sq (δ := δ) hN
  have hD : 0 < 1 + ηH / ηL * N ^ (δ - 1) := by positivity
  unfold spilloverDTC_SLstar spilloverDTC_SHstar spilloverDTC_gstar
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, by positivity⟩
  · field_simp; ring
  · have hk : N ^ ((1 - δ) / 2) * N ^ (δ - 1) = N ^ ((δ - 1) / 2) := by
      rw [← Real.rpow_add hN]; ring_nf
    calc ηL * N ^ ((1 - δ) / 2) * (S * (ηH / ηL * N ^ (δ - 1)) / (1 + ηH / ηL * N ^ (δ - 1)))
        = ηL * ηH * (N ^ ((1 - δ) / 2) * N ^ (δ - 1)) * S / (ηH * N ^ (δ - 1) + ηL) := by
          field_simp; ring
      _ = _ := by rw [hk]
  · field_simp
    rw [← hsq]; ring

/-- Acemoglu, (15.40), MS p. 587: the BGP growth rate evaluated at `N*`. -/
theorem equation_15_40 {ηL ηH γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hS : 0 < S) :
    ηH * spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ^ ((δ - 1) / 2) *
        spilloverDTC_SHstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) =
      spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) :=
  (proposition_15_6_exists hηL hηH hS (spilloverDTC_Nstar_pos (div_pos hηH hηL) hγ hh)).2.2.2.2.1

/-- Acemoglu, (15.39), MS p. 587, **corrected**: in the BGP,
`S_L*/(S − S_L*) = η^{(1−σ)/(1−δσ)} γ^{−ε(1−δ)/(1−δσ)} h^{−(σ−1)(1−δ)/(1−δσ)}` with
`γ = γ_H/γ_L`. -/
theorem equation_15_39 {ηL ηH γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hS : 0 < S) (hds : δ * σ ≠ 1) :
    spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) /
        (S - spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) =
      (ηH / ηL) ^ ((1 - σ) / (1 - δ * σ)) * γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) *
        h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hη : 0 < ηH / ηL := div_pos hηH hηL
  set N := spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h with hNdef
  have hN : 0 < N := spilloverDTC_Nstar_pos hη hγ hh
  have hD : 0 < 1 + ηH / ηL * N ^ (δ - 1) := by positivity
  have hratio : spilloverDTC_SLstar ηL ηH δ S N / (S - spilloverDTC_SLstar ηL ηH δ S N) =
      ηH / ηL * N ^ (δ - 1) := by
    unfold spilloverDTC_SLstar
    have : S - S * (ηH / ηL * N ^ (δ - 1)) / (1 + ηH / ηL * N ^ (δ - 1)) =
        S / (1 + ηH / ηL * N ^ (δ - 1)) := by field_simp; ring
    rw [this]; field_simp
  rw [hratio]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  rw [hNdef]
  unfold spilloverDTC_Nstar
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.39), MS p. 587, **printed form refuted**. The book prints the `γ` factor as
`((1−γ)/γ)^{−ε(1−δ)/(1−δσ)}`, which is meaningful only when `γ_H = γ` and `γ_L = 1 − γ` (the
notation of Proposition 15.5). Even in that reading it is wrong: at `δ = 0`, `η = h = 1`, `ε = 2`,
`γ_H = 2/3`, `γ_L = 1/3` the true ratio is `(γ_H/γ_L)^{−2} = 1/4`, the printed one `4`. -/
theorem equation_15_39_printed_false :
    ¬ ∀ ηL ηH γ ε σ δ S h : ℝ, 0 < ηL → 0 < ηH → 0 < γ → γ < 1 → 0 < h → 0 < S → δ ≤ 1 →
      δ * σ ≠ 1 →
      spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) (γ / (1 - γ)) ε σ δ h) /
          (S - spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) (γ / (1 - γ)) ε σ δ h)) =
        (ηH / ηL) ^ ((1 - σ) / (1 - δ * σ)) * ((1 - γ) / γ) ^ (-(ε * (1 - δ)) / (1 - δ * σ)) *
          h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
  intro H
  have h1 := H 1 1 (2 / 3) 2 2 0 1 1 one_pos one_pos (by norm_num) (by norm_num) one_pos one_pos
    (by norm_num) (by norm_num)
  rw [equation_15_39 one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)] at h1
  norm_num at h1

/-- Acemoglu, Proposition 15.6, MS p. 587: **the transversality condition**. On the BGP the
interest rate is `r = ρ + θg` (Euler equation) and the value of assets grows at `g`; the
discounted value `e^{−rt}e^{gt}` tends to zero iff `(1 − θ)g < ρ`, the condition of the
proposition. -/
theorem spilloverDTC_tvc_iff {θ ρ g : ℝ} :
    Tendsto (fun t => Real.exp (-(ρ + θ * g) * t) * Real.exp (g * t)) atTop (𝓝 0) ↔
      (1 - θ) * g < ρ := by
  have hfun : (fun t => Real.exp (-(ρ + θ * g) * t) * Real.exp (g * t)) =
      fun t => Real.exp (((1 - θ) * g - ρ) * t) := by
    funext t; rw [← Real.exp_add]; ring_nf
  rw [hfun]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hge : ∀ t, 0 ≤ t → 1 ≤ Real.exp (((1 - θ) * g - ρ) * t) := fun t ht =>
      Real.one_le_exp (mul_nonneg (by linarith) ht)
    have := ge_of_tendsto h (eventually_atTop.2 ⟨0, fun t ht => hge t ht⟩)
    norm_num at this
  · intro h
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : (1 - θ) * g - ρ < 0))

/-- Acemoglu, Proposition 15.6, MS p. 587: under the condition `(1 − θ)g* < ρ` the BGP of
`proposition_15_6` satisfies the transversality condition. -/
theorem proposition_15_6_tvc {ηL ηH δ S N θ ρ : ℝ}
    (hcond : (1 - θ) * spilloverDTC_gstar ηL ηH δ S N < ρ) :
    Tendsto (fun t => Real.exp (-(ρ + θ * spilloverDTC_gstar ηL ηH δ S N) * t) *
      Real.exp (spilloverDTC_gstar ηL ηH δ S N * t)) atTop (𝓝 0) :=
  spilloverDTC_tvc_iff.2 hcond

/-- Acemoglu, Exercise 15.10, MS p. 605: prove Proposition 15.6 — a BGP is unique
(`proposition_15_6`), it exists with growth rate `g* > 0` (`proposition_15_6_exists`), and under
`(1 − θ)g* < ρ` the transversality condition holds (`spilloverDTC_tvc_iff`). -/
theorem exercise_15_10 {ηL ηH γ ε β σ δ S h θ ρ : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hS : 0 < S) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1)
    (hcond : (1 - θ) * spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) < ρ) :
    (∀ N SL SH g, 0 < N → SL + SH = S → spilloverDTC_clearing (ηH / ηL) γ ε β σ δ N h = 1 →
        ηL * N ^ ((1 - δ) / 2) * SL = g → ηH * N ^ ((δ - 1) / 2) * SH = g →
        N = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧ g = spilloverDTC_gstar ηL ηH δ S N) ∧
      0 < spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) ∧
      Tendsto (fun t => Real.exp (-(ρ + θ * spilloverDTC_gstar ηL ηH δ S
          (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) * t) *
        Real.exp (spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) * t))
        atTop (𝓝 0) := by
  refine ⟨fun N SL SH g hN hsum hclear hgL hgH => ?_, ?_, proposition_15_6_tvc hcond⟩
  · have := proposition_15_6 hηL hηH hγ hh hβ hσ hds hN hsum hclear hgL hgH
    exact ⟨this.1, this.2.2.2⟩
  · exact (proposition_15_6_exists hηL hηH hS
      (spilloverDTC_Nstar_pos (div_pos hηH hηL) hγ hh)).2.2.2.2.2

end SpilloverBGP

section SpilloverScientists

/-- `η N*^{δ−1} = η^{(1−σ)/(1−δσ)} C` with `C = γ^{−ε(1−δ)/(1−δσ)} h^{−(σ−1)(1−δ)/(1−δσ)}`. -/
theorem spilloverDTC_eta_Nstar {η γ ε σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h)
    (hds : δ * σ ≠ 1) :
    η * spilloverDTC_Nstar η γ ε σ δ h ^ (δ - 1) =
      η ^ ((1 - σ) / (1 - δ * σ)) *
        (γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ))) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hN := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_Nstar at hN ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, Exercise 15.11, MS p. 605: if `1 < σ` and `δσ < 1`, the number of BGP scientists in
`H`-augmenting research, `S_H*`, is strictly increasing in `η_H`. -/
theorem exercise_15_11_mono {ηL γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hγ : 0 < γ) (hh : 0 < h)
    (hS : 0 < S) (hσ1 : 1 < σ) (hds : δ * σ < 1) :
    StrictMonoOn (fun ηH => spilloverDTC_SHstar ηL ηH δ S
      (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have e : ∀ x, 0 < x → spilloverDTC_SHstar ηL x δ S (spilloverDTC_Nstar (x / ηL) γ ε σ δ h) =
      S / (1 + (x / ηL) ^ ((1 - σ) / (1 - δ * σ)) *
        (γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)))) := by
    intro x hx
    unfold spilloverDTC_SHstar
    rw [spilloverDTC_eta_Nstar (div_pos hx hηL) hγ hh hds.ne]
  simp only
  rw [e a ha, e b hb]
  have hC : 0 < γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
    positivity
  have hexp : (1 - σ) / (1 - δ * σ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hlt : (b / ηL) ^ ((1 - σ) / (1 - δ * σ)) < (a / ηL) ^ ((1 - σ) / (1 - δ * σ)) :=
    Real.rpow_lt_rpow_of_neg (div_pos ha hηL) (div_lt_div_of_pos_right hab hηL) hexp
  apply div_lt_div_of_pos_left hS (by positivity)
  nlinarith

/-- Acemoglu, Exercise 15.11, MS p. 605: if `σ < 1` (and `δσ < 1`), `S_H*` is strictly
decreasing in `η_H`. -/
theorem exercise_15_11_anti {ηL γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hγ : 0 < γ) (hh : 0 < h)
    (hS : 0 < S) (hσ1 : σ < 1) (hds : δ * σ < 1) :
    StrictAntiOn (fun ηH => spilloverDTC_SHstar ηL ηH δ S
      (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have e : ∀ x, 0 < x → spilloverDTC_SHstar ηL x δ S (spilloverDTC_Nstar (x / ηL) γ ε σ δ h) =
      S / (1 + (x / ηL) ^ ((1 - σ) / (1 - δ * σ)) *
        (γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)))) := by
    intro x hx
    unfold spilloverDTC_SHstar
    rw [spilloverDTC_eta_Nstar (div_pos hx hηL) hγ hh hds.ne]
  simp only
  rw [e a ha, e b hb]
  have hC : 0 < γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
    positivity
  have hexp : 0 < (1 - σ) / (1 - δ * σ) := div_pos (by linarith) (by linarith)
  have hlt : (a / ηL) ^ ((1 - σ) / (1 - δ * σ)) < (b / ηL) ^ ((1 - σ) / (1 - δ * σ)) :=
    Real.rpow_lt_rpow (div_pos ha hηL).le (div_lt_div_of_pos_right hab hηL) hexp
  apply div_lt_div_of_pos_left hS (by positivity)
  nlinarith

end SpilloverScientists

section SpilloverBias

/-- `η N^δ π_H/π_L = η γ^{ε/σ} h^{(σ−1)/σ} N^{δ − 1/σ}` as a function of `N > 0`. -/
theorem spilloverDTC_clearing_pow {η γ ε β σ δ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_clearing η γ ε β σ δ N h =
      η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ) := by
  unfold spilloverDTC_clearing
  rw [spilloverDTC_relProfit_eq hγ hN hh hβ hσ, show δ - 1 / σ = δ + -1 / σ by ring,
    Real.rpow_add hN]
  ring

/-- Acemoglu, Exercise 15.12(2), MS p. 605: the derivative of `η N^δ V_H/V_L` (that is,
`N_H^δ V_H/(N_L^δ V_L)` up to the constant `η`) with respect to `N = N_H/N_L` is
`c(δ − 1/σ)N^{δ−1/σ−1}`, which is negative iff `δσ < 1` (for `σ > 0`). -/
theorem exercise_15_12_2 {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ) :
    HasDerivAt (fun x => spilloverDTC_clearing η γ ε β σ δ x h)
        (η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1))) N ∧
      (η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1)) < 0 ↔
        δ * σ < 1) := by
  constructor
  · have hd : HasDerivAt (fun x => η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * x ^ (δ - 1 / σ))
        (η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1))) N :=
      (Real.hasDerivAt_rpow_const (Or.inl hN.ne')).const_mul _
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hN] with x hx
    exact spilloverDTC_clearing_pow hγ hx hh hβ hσ.ne'
  · have hc : 0 < η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ - 1) := by positivity
    have key : δ - 1 / σ < 0 ↔ δ * σ < 1 := by
      rw [sub_neg, lt_div_iff₀ hσ]
    rw [← key]
    constructor
    · intro hlt
      by_contra hc'
      push Not at hc'
      have : 0 ≤ η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1)) := by
        have := mul_nonneg hc.le hc'
        linarith [show η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) *
          N ^ (δ - 1 / σ - 1)) = η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ - 1) *
          (δ - 1 / σ) by ring]
      linarith
    · intro hlt
      have := mul_neg_of_pos_of_neg hc hlt
      linarith [show η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) *
        N ^ (δ - 1 / σ - 1)) = η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ - 1) *
        (δ - 1 / σ) by ring]

/-- The relative wage at the technology induced by `h'`, evaluated at factor ratio `x`:
`ω(N*(h'), x) = η^{(σ−1)/(1−δσ)} γ^{(1−δ)ε/(1−δσ)} h'^{(σ−1)²/(σ(1−δσ))} x^{−1/σ}`. -/
theorem spilloverDTC_relWage_Nstar {η γ ε β σ δ h' x : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hh' : 0 < h') (hx : 0 < x) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h') x =
      η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) *
        h' ^ ((σ - 1) ^ 2 / (σ * (1 - δ * σ))) * x ^ (-1 / σ) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh'
  rw [spilloverDTC_relWage_eq hγ hS hx hβ hσ]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_Nstar at hS ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, §15.2 and §15.4, MS pp. 569, 588: **weak equilibrium (relative) bias**: a rise in
`H/L` from `h₁` to `h₂` induces a change in BGP technology that raises the relative marginal
product of `H` at every factor ratio `x`. -/
def spilloverDTC_WeakBias (η γ ε β σ δ : ℝ) : Prop :=
  ∀ h₁ h₂ x, 0 < h₁ → h₁ < h₂ → 0 < x →
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₁) x ≤
      spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₂) x

/-- Acemoglu, §15.2 and §15.4, MS pp. 569, 589: **strong equilibrium (relative) bias**: the
long-run relative wage `ω*` is strictly increasing in `H/L`. -/
def spilloverDTC_StrongBias (η γ ε σ δ : ℝ) : Prop :=
  StrictMonoOn (fun h => spilloverDTC_omegaStar η γ ε σ δ h) (Ioi 0)

/-- Acemoglu, Proposition 15.8, MS p. 588, **corrected** (Exercise 15.13): with `σ > 0` and
`δσ < 1` there is weak equilibrium bias, strictly so (`ω(N*(h₁), x) < ω(N*(h₂), x)`) when
`σ ≠ 1`. The hypothesis `δσ < 1` (`σ < 1/δ`) is missing in the book. -/
theorem proposition_15_8 {η γ ε β σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) :
    spilloverDTC_WeakBias η γ ε β σ δ ∧
      (σ ≠ 1 → ∀ h₁ h₂ x, 0 < h₁ → h₁ < h₂ → 0 < x →
        spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₁) x <
          spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₂) x) := by
  have he : 0 ≤ (σ - 1) ^ 2 / (σ * (1 - δ * σ)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hσ.le (by linarith))
  constructor
  · intro h₁ h₂ x h1 h12 hx
    rw [spilloverDTC_relWage_Nstar hη hγ h1 hx hβ hσ.ne' hds.ne,
      spilloverDTC_relWage_Nstar hη hγ (h1.trans h12) hx hβ hσ.ne' hds.ne]
    have := Real.rpow_le_rpow h1.le h12.le he
    have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
    have hX : 0 < x ^ (-1 / σ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hA.le) hX.le
  · intro hσ1 h₁ h₂ x h1 h12 hx
    rw [spilloverDTC_relWage_Nstar hη hγ h1 hx hβ hσ.ne' hds.ne,
      spilloverDTC_relWage_Nstar hη hγ (h1.trans h12) hx hβ hσ.ne' hds.ne]
    have he' : 0 < (σ - 1) ^ 2 / (σ * (1 - δ * σ)) :=
      div_pos (by positivity [sub_ne_zero.2 hσ1]) (mul_pos hσ (by linarith))
    have := Real.rpow_lt_rpow h1.le h12 he'
    have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
    have hX : 0 < x ^ (-1 / σ) := by positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left this hA) hX

/-- Acemoglu, Exercise 15.13, MS p. 605: prove Proposition 15.8 (see `proposition_15_8`). -/
theorem exercise_15_13 {η γ ε β σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) : spilloverDTC_WeakBias η γ ε β σ δ :=
  (proposition_15_8 hη hγ hβ hσ hds).1

/-- `2^e < 1` for `e < 0`. -/
theorem spilloverDTC_two_rpow_lt_one {e : ℝ} (he : e < 0) : (2 : ℝ) ^ e < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he

/-- Acemoglu, Proposition 15.8, MS p. 588, **printed version false**: "there is always weak
equilibrium bias" fails at `δ = 0.9`, `σ = 1.5` (`ε = 2`, `β = 1/2`, `η = γ = 1`), where
`δσ = 1.35 > 1`: raising `H/L` from `1` to `2` lowers the relative marginal product of `H` at the
factor ratio `1`. -/
theorem proposition_15_8_printed_false :
    ¬ ∀ η γ ε β σ δ : ℝ, 0 < η → 0 < γ → 0 < β → β < 1 → σ = 1 + (ε - 1) * β → δ ≤ 1 →
      spilloverDTC_WeakBias η γ ε β σ δ := by
  intro H
  have h := H 1 1 2 (1 / 2) (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 2 1 one_pos (by norm_num) one_pos
  rw [spilloverDTC_relWage_Nstar one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num),
    spilloverDTC_relWage_Nstar one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num)] at h
  simp only [Real.one_rpow, one_mul, mul_one] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 1) ^ 2 / (3 / 2 * (1 - 9 / 10 * (3 / 2)))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

/-- Acemoglu, Proposition 15.9, MS p. 589, **corrected**: if `2 − δ < σ` and `δσ < 1` there is
strong equilibrium bias. The hypothesis `δσ < 1` is missing in the book. -/
theorem proposition_15_9 {η γ ε σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hds : δ * σ < 1)
    (hσ : 2 - δ < σ) : spilloverDTC_StrongBias η γ ε σ δ := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold spilloverDTC_omegaStar
  have he : 0 < (σ - 2 + δ) / (1 - δ * σ) := div_pos (by linarith) (by linarith)
  have := Real.rpow_lt_rpow ha.le hab he
  have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
  exact mul_lt_mul_of_pos_left this hA

/-- Acemoglu, Proposition 15.9, MS p. 589: conversely, with `δσ < 1` and `σ < 2 − δ` the long-run
relative wage is strictly decreasing in `H/L` (no strong bias). -/
theorem proposition_15_9_converse {η γ ε σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hds : δ * σ < 1)
    (hσ : σ < 2 - δ) :
    StrictAntiOn (fun h => spilloverDTC_omegaStar η γ ε σ δ h) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold spilloverDTC_omegaStar
  have he : (σ - 2 + δ) / (1 - δ * σ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have := Real.rpow_lt_rpow_of_neg ha hab he
  have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
  exact mul_lt_mul_of_pos_left this hA

/-- Acemoglu, Proposition 15.9, MS p. 589, **printed version false**: "if `σ > 2 − δ` there is
strong bias" fails at `δ = 0.9`, `σ = 1.5 > 1.1 = 2 − δ` (`η = γ = 1`): `ω*(2) < ω*(1)`. -/
theorem proposition_15_9_printed_false :
    ¬ ∀ η γ ε σ δ : ℝ, 0 < η → 0 < γ → 0 < σ → δ ≤ 1 → 2 - δ < σ →
      spilloverDTC_StrongBias η γ ε σ δ := by
  intro H
  have h := H 1 1 2 (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2)) (by norm_num : (1 : ℝ) < 2)
  simp only [spilloverDTC_omegaStar, Real.one_rpow, one_mul] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 2 + 9 / 10) / (1 - 9 / 10 * (3 / 2))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

/-- Acemoglu, Proposition 15.9, MS p. 589: for `δ = 1` the region `2 − δ < σ < 1/δ` is empty. -/
theorem proposition_15_9_delta_one_empty {σ : ℝ} : ¬ (2 - 1 < σ ∧ 1 * σ < 1) := by
  rintro ⟨h1, h2⟩; linarith

/-- Acemoglu, Proposition 15.9, MS p. 589: with extreme state dependence `δ = 1` and `σ ≠ 1`,
`ω* = η^{(σ−1)/(1−σ)} h^{−1}` is strictly decreasing in `H/L`: there is never strong bias. -/
theorem proposition_15_9_delta_one {η γ ε σ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ : σ ≠ 1) :
    StrictAntiOn (fun h => spilloverDTC_omegaStar η γ ε σ 1 h) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold spilloverDTC_omegaStar
  have h1 : 1 - 1 * σ ≠ 0 := by intro h; apply hσ; linarith
  have he : (σ - 2 + 1) / (1 - 1 * σ) = -1 := by field_simp; ring
  rw [he]
  have := Real.rpow_lt_rpow_of_neg ha hab (by norm_num : (-1 : ℝ) < 0)
  have hA : 0 < η ^ ((σ - 1) / (1 - 1 * σ)) * γ ^ ((1 - 1) * ε / (1 - 1 * σ)) := by positivity
  exact mul_lt_mul_of_pos_left this hA

end SpilloverBias

end Acemoglu.DirectedTechnicalChange
