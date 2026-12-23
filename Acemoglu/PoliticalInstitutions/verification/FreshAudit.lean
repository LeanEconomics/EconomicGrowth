import AcemogluPoliticalEconomy.OligarchyGames
import AcemogluPoliticalEconomy.EliteCompetition
import Mathlib
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Political regimes and economic policy (Acemoglu, §23.2)

Acemoglu, *Introduction to Modern Economic Growth*, §23.2, MS pp. 1029–1034, and Exercises
23.2–23.4 (MS p. 1091). The environment is the Cobb–Douglas model of §22.3 (our
`AcemogluPoliticalEconomy`), with political power held by the middle class (§23.2.1) or by the
workers (§23.2.2).

* Proposition 23.1 / Exercise 23.2 (dictatorship of the middle class) is Proposition 22.6 with
  the roles of the two producer groups exchanged. Corrected as Proposition 22.6 is (the middle
  class does not tax itself, the cap does not bind): `proposition_23_1`, and the unique SPE (=
  MPE) `proposition_23_1_spe`. As printed it fails in the same two ways
  (`proposition_23_1_printed_false`, `proposition_23_1_printed_false_cap`).
* Proposition 23.2 / Exercise 23.3(1): with `θ^e = θ^m` the dictatorship of the middle class gives
  higher output per capita iff `A^m > A^e` (`proposition_23_2`); the general inequality for
  `θ^e ≠ θ^m` (Exercise 23.3(2)): `exercise_23_3_2`.
* Proposition 23.3 / Exercise 23.4 (workers in power).
  - (1) Without Condition 22.1 (zero wages) and with `φ > 0`, the unique maximiser is
    `τ^e = τ^m = min(1 − α, τ̄)` (`proposition_23_3_1`); the hypothesis `φ > 0`, omitted in the
    book, is needed (`proposition_23_3_1_printed_false`).
  - (2) With Condition 22.1, `θ^e = θ^m`, `φ > 0`, `A^m > A^e`: the unique maximiser is
    `τ^e = 0`, `τ^m = min(1 − α, τ̄, τ^{Dm})`, `(1 − τ^{Dm})^{1/(1−α)}A^m = A^e`
    (`proposition_23_3_2a`); the mirror case `proposition_23_3_2b`. The book ignores the cap
    `τ̄` (`proposition_23_3_2_printed_false`). At a tie in net productivities the labour-market
    allocation is indeterminate; the workers' payoff is the best over the equilibrium
    allocations (`polInst_workerPayoff_isSup`).
  - MS p. 1033: under Condition 22.1 democracy taxes less than either dictatorship
    (`polInst_democracy_taxes_less`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Real Acemoglu.PoliticalEconomy Miao.DynamicGames

section MiddleClassDictatorship

/-- Acemoglu, Proposition 23.1 and Exercise 23.2, MS p. 1030 (corrected as Proposition 22.6 is).
With the middle class in power, Condition 22.1, `θ^mL̄ < 1`, `φ > 0`, (23.1)
`A^m ≥ φα^{α/(1−α)}A^eθ^e/θ^m` and `τ̄ ≥ τ^COM`, where `τ^COM = κ(L̄, θ^m, α, φ)/(1 + κ)`, the
middle class's per-period payoff with `τ^m = 0` has the unique maximiser `τ^e = τ^COM` on
`[0, τ̄]`, and at it the elite's net revenue is below the middle class's. -/
theorem proposition_23_1 {α β φ θe θm Lbar Ae Am RN τbar τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae) (hAm : 0 < Am)
    (h231 : φ * α ^ (α / (1 - α)) * Ae * θe / θm ≤ Am)
    (hτbar : elite_tauCOM α φ θm Lbar ≤ τbar) (hτbar1 : τbar ≤ 1) (hτ : τ ∈ Icc 0 τbar)
    (hne : τ ≠ elite_tauCOM α φ θm Lbar) :
    elite_tauCOM α φ θm Lbar ∈ Icc 0 τbar ∧
    elite_netRev α β Ae (elite_tauCOM α φ θm Lbar) < elite_netRev α β Am 0 ∧
    elite_payoffCOM α β φ θm θe Lbar Am Ae RN 0 τ <
      elite_payoffCOM α β φ θm θe Lbar Am Ae RN 0 (elite_tauCOM α φ θm Lbar) :=
  proposition_22_6 hα0 hα1 hβ hφ hθm hθe hL hm (by rw [add_comm]; exact hC) hAm hAe h231 hτbar
    hτbar1 hτ hne

/-- Acemoglu, (23.2), MS p. 1030: `τ^COM = κ(L̄, θ^m, α, φ)/(1 + κ(L̄, θ^m, α, φ))`. -/
theorem equation_23_2 {α φ θm Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hθm : 0 < θm) (hL : 0 < Lbar) (hm : θm * Lbar < 1) :
    elite_tauCOM α φ θm Lbar = equation_22_29 Lbar θm α φ / (1 + equation_22_29 Lbar θm α φ) :=
  elite_tauCOM_eq hα0 hα1 hφ hθm hL hm

/-- Acemoglu, Proposition 23.1, MS p. 1030, "unique Markov perfect equilibrium" (as Proposition
22.7 for Proposition 22.6): in the repeated game in which the middle class sets `τ^e ∈ [0, τ̄]`
each period (`τ^m = 0`), a profile is subgame perfect iff it prescribes `τ^COM` after every
history; so the unique SPE is the Markov strategy `τ^e ≡ τ^COM`. -/
theorem proposition_23_1_spe {α β φ θe θm Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae)
    (hAm : 0 < Am) (h231 : φ * α ^ (α / (1 - α)) * Ae * θe / θm ≤ Am)
    (hτbar : elite_tauCOM α φ θm Lbar ≤ τbar) (hτbar1 : τbar ≤ 1)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ (y : ↥(Icc (0 : ℝ) τbar)) =>
      elite_payoffCOM α β φ θm θe Lbar Am Ae RN 0 y) univ σ ↔
      ∀ h, ((σ h).2 : ℝ) = elite_tauCOM α φ θm Lbar :=
  proposition_22_7_COM hα0 hα1 hβ hβ1 hφ hθm hθe hL hm he (by rw [add_comm]; exact hC) hAm hAe
    h231 hτbar hτbar1 σ

/-- Acemoglu, Proposition 23.1, MS p. 1030, as printed (`τ̄ = 1`): the middle class's best policy
is `τ^m = 0`, `τ^e = τ^COM`. False when the middle class may also tax itself (the mirror of
`proposition_22_6_printed_false`). -/
theorem proposition_23_1_printed_false :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → θe * Lbar < 1 → θm * Lbar < 1 → 1 < (θe + θm) * Lbar →
      0 < Ae → 0 < Am → φ * α ^ (α / (1 - α)) * Ae * θe / θm ≤ Am →
      ∀ τm ∈ Icc (0 : ℝ) 1, ∀ τe ∈ Icc (0 : ℝ) 1,
        elite_payoffCOM α β φ θm θe Lbar Am Ae RN τm τe ≤
          elite_payoffCOM α β φ θm θe Lbar Am Ae RN 0 (elite_tauCOM α φ θm Lbar) := by
  intro h
  apply proposition_22_6_printed_false
  intro α β φ θe θm Lbar Ae Am RN h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact h α β φ θm θe Lbar Am Ae RN h1 h2 h3 h4 h5 h6 h8 h7 h9 h11 h10
    (by rw [add_comm]; exact h12) h14 h13 h15

/-- Acemoglu, (23.2), MS p. 1030, as printed with a binding cap: `τ^e = min(τ^COM, τ̄)` is not
the middle class's best tax when `τ̄ < τ^COM` (the mirror of
`proposition_22_6_printed_false_cap`). -/
theorem proposition_23_1_printed_false_cap :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN τbar : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → θe * Lbar < 1 → θm * Lbar < 1 → 1 < (θe + θm) * Lbar →
      0 < Ae → 0 < Am → φ * α ^ (α / (1 - α)) * Ae * θe / θm ≤ Am → 0 < τbar → τbar ≤ 1 →
      ∀ τe ∈ Icc (0 : ℝ) τbar,
        elite_payoffCOM α β φ θm θe Lbar Am Ae RN 0 τe ≤
          elite_payoffCOM α β φ θm θe Lbar Am Ae RN 0 (min (elite_tauCOM α φ θm Lbar) τbar) := by
  intro h
  apply proposition_22_6_printed_false_cap
  intro α β φ θe θm Lbar Ae Am RN τbar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  exact h α β φ θm θe Lbar Am Ae RN τbar h1 h2 h3 h4 h5 h6 h8 h7 h9 h11 h10
    (by rw [add_comm]; exact h12) h14 h13 h15 h16 h17

end MiddleClassDictatorship

section OutputComparison

/-- Output per capita when each elite entrepreneur employs `L^e` and each middle-class
entrepreneur `L^m` workers, at taxes `τ^e`, `τ^m`: `θ^eL^e f_e(k̂_e) + θ^mL^m f_m(k̂_m)`. -/
noncomputable def polInst_output (α β θe θm Ae Am τe τm Le Lm : ℝ) : ℝ :=
  θe * Le * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe) +
    θm * Lm * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τm)

/-- In a labour-market equilibrium in which the first group's net revenue is the larger, it
employs `L̄` per entrepreneur and the other group the rest: output is
`θ^gL̄ f_g + (1 − θ^gL̄) f_o`. -/
theorem polInst_output_eqm {α β θe θm Lbar Ae Am τe τm w Le Lm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae)
    (hAm : 0 < Am) (hτe : τe < 1) (hτm : τm < 1)
    (hlt : elite_netRev α β Am τm < elite_netRev α β Ae τe)
    (h : elite_IsLabourEqm θe θm Lbar (elite_netRev α β Ae τe) (elite_netRev α β Am τm) w Le Lm) :
    polInst_output α β θe θm Ae Am τe τm Le Lm =
      θe * Lbar * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe) +
        (1 - θe * Lbar) * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τm) := by
  have hpe := elite_netRev_pos hα0 hα1 hβ hAe hτe
  have hpm := elite_netRev_pos hα0 hα1 hβ hAm hτm
  have hw := (proposition_22_3 hθe hθm hL he hm hC hpe hpm).2 w Le Lm h
  rw [min_eq_right hlt.le] at hw
  have hLe : Le = Lbar := h.2.2.2.2.1 (by rw [hw]; exact hlt)
  have hfull := h.2.2.2.2.2.2.2.2 (by rw [hw]; exact hpm)
  have hLm : θm * Lm = 1 - θe * Lbar := by rw [hLe] at hfull; linarith
  unfold polInst_output
  rw [hLe, hLm]

/-- Acemoglu, Proposition 23.2 and Exercise 23.3(1), MS p. 1031. Let `θ^e = θ^m = θ`, Condition
22.1 (`2θL̄ > 1`), `θL̄ < 1`, `φ > 0`, (22.27) and (23.1), and caps `τ̄ ≥ τ^COM` (as needed for
Propositions 22.6 and 23.1). In any labour-market equilibrium at the elite's policy
`(τ^e, τ^m) = (0, τ^COM)` and any at the middle class's policy `(τ^COM, 0)`, the dictatorship of
the middle class gives higher output per capita iff `A^m > A^e` (and lower iff `A^m < A^e`). -/
theorem proposition_23_2 {α β φ θ Lbar Ae Am τbar w Le Lm w' Le' Lm' : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ : 0 < φ) (hθ : 0 < θ) (hL : 0 < Lbar) (hθL : θ * Lbar < 1)
    (hC : 1 < (θ + θ) * Lbar) (hAe : 0 < Ae) (hAm : 0 < Am)
    (h2227 : φ * α ^ (α / (1 - α)) * Am * θ / θ ≤ Ae)
    (h231 : φ * α ^ (α / (1 - α)) * Ae * θ / θ ≤ Am)
    (hτbar : elite_tauCOM α φ θ Lbar ≤ τbar) (hτbar1 : τbar ≤ 1)
    (hE : elite_IsLabourEqm θ θ Lbar (elite_netRev α β Ae 0)
      (elite_netRev α β Am (elite_tauCOM α φ θ Lbar)) w Le Lm)
    (hM : elite_IsLabourEqm θ θ Lbar (elite_netRev α β Am 0)
      (elite_netRev α β Ae (elite_tauCOM α φ θ Lbar)) w' Lm' Le') :
    (Ae < Am → polInst_output α β θ θ Ae Am 0 (elite_tauCOM α φ θ Lbar) Le Lm <
        polInst_output α β θ θ Ae Am (elite_tauCOM α φ θ Lbar) 0 Le' Lm') ∧
      (Am < Ae → polInst_output α β θ θ Ae Am (elite_tauCOM α φ θ Lbar) 0 Le' Lm' <
        polInst_output α β θ θ Ae Am 0 (elite_tauCOM α φ θ Lbar) Le Lm) := by
  set tc := elite_tauCOM α φ θ Lbar with htc
  have hk := elite_kappa_facts hα0 hα1 hφ hθ hL hθL
  rw [← htc] at hk
  have htc1 : tc < 1 := hk.2.2
  have htc0 : 0 ≤ tc := by linarith [hk.2.1]
  -- the elite's equilibrium: middle class less productive at `τ^COM`
  have hP := proposition_22_6 (β := β) (Ae := Ae) (Am := Am) (θm := θ) (RN := 0) hα0 hα1 hβ hφ
    hθ hθ hL hθL hC hAe hAm h2227 hτbar hτbar1 (τ := 0) ⟨le_rfl, hτbar.trans' htc0⟩
    (by rw [← htc]; exact (ne_of_lt (by linarith [hk.2.1])))
  have hP' := proposition_22_6 (β := β) (Ae := Am) (Am := Ae) (θm := θ) (RN := 0) hα0 hα1 hβ hφ
    hθ hθ hL hθL hC hAm hAe h231 hτbar hτbar1 (τ := 0) ⟨le_rfl, hτbar.trans' htc0⟩
    (by rw [← htc]; exact (ne_of_lt (by linarith [hk.2.1])))
  rw [← htc] at hP hP'
  have hYE := polInst_output_eqm (β := β) (θe := θ) (θm := θ) (Ae := Ae) (Am := Am) hα0 hα1 hβ
    hθ hθ hL hθL hθL hC hAe hAm one_pos htc1 hP.2.1 hE
  have hYM := polInst_output_eqm (β := β) (θe := θ) (θm := θ) (Ae := Am) (Am := Ae) hα0 hα1 hβ
    hθ hθ hL hθL hθL hC hAm hAe one_pos htc1 hP'.2.1 hM
  have hsw : polInst_output α β θ θ Ae Am tc 0 Le' Lm' =
      polInst_output α β θ θ Am Ae 0 tc Lm' Le' := by unfold polInst_output; ring
  rw [hsw, hYM, hYE]
  rw [elite_output_eq hβ hAe (by norm_num : (0 : ℝ) ≤ 1), elite_output_eq hβ hAm htc1.le,
    elite_output_eq hβ hAm (by norm_num : (0 : ℝ) ≤ 1), elite_output_eq hβ hAe htc1.le]
  simp only [sub_zero, Real.one_rpow]
  set K := β ^ (α / (1 - α)) / α
  have hK : 0 < K := by positivity
  set q := (1 - tc) ^ (α / (1 - α))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (div_pos hα0 (by linarith)).le
  have hgap : 0 < θ * Lbar - (1 - θ * Lbar) * q := by nlinarith
  constructor
  · intro hlt
    have : 0 < K * ((Am - Ae) * (θ * Lbar - (1 - θ * Lbar) * q)) :=
      mul_pos hK (mul_pos (by linarith) hgap)
    nlinarith
  · intro hlt
    have : 0 < K * ((Ae - Am) * (θ * Lbar - (1 - θ * Lbar) * q)) :=
      mul_pos hK (mul_pos (by linarith) hgap)
    nlinarith

/-- Acemoglu, Exercise 23.3(2), MS p. 1091: the generalisation to `θ^e ≠ θ^m`. Under the
hypotheses of Propositions 22.6 and 23.1, in any labour-market equilibria at the two
dictatorships' policies, the elite's dictatorship gives higher output per capita than the middle
class's iff
`θ^eL̄A^e + (1 − θ^eL̄)(1 − τ^COM_e)^{α/(1−α)}A^m >
θ^mL̄A^m + (1 − θ^mL̄)(1 − τ^COM_m)^{α/(1−α)}A^e`,
with `τ^COM_g = κ(L̄, θ^g, α, φ)/(1 + κ)`. -/
theorem exercise_23_3_2 {α β φ θe θm Lbar Ae Am τbar w Le Lm w' Le' Lm' : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae)
    (hAm : 0 < Am) (h2227 : φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae)
    (h231 : φ * α ^ (α / (1 - α)) * Ae * θe / θm ≤ Am)
    (hτe : elite_tauCOM α φ θe Lbar ≤ τbar) (hτm : elite_tauCOM α φ θm Lbar ≤ τbar)
    (hτbar1 : τbar ≤ 1)
    (hE : elite_IsLabourEqm θe θm Lbar (elite_netRev α β Ae 0)
      (elite_netRev α β Am (elite_tauCOM α φ θe Lbar)) w Le Lm)
    (hM : elite_IsLabourEqm θm θe Lbar (elite_netRev α β Am 0)
      (elite_netRev α β Ae (elite_tauCOM α φ θm Lbar)) w' Lm' Le') :
    polInst_output α β θe θm Ae Am (elite_tauCOM α φ θm Lbar) 0 Le' Lm' <
        polInst_output α β θe θm Ae Am 0 (elite_tauCOM α φ θe Lbar) Le Lm ↔
      θm * Lbar * Am + (1 - θm * Lbar) * (1 - elite_tauCOM α φ θm Lbar) ^ (α / (1 - α)) * Ae <
        θe * Lbar * Ae + (1 - θe * Lbar) * (1 - elite_tauCOM α φ θe Lbar) ^ (α / (1 - α)) * Am := by
  have hke := elite_kappa_facts hα0 hα1 hφ hθe hL he
  have hkm := elite_kappa_facts hα0 hα1 hφ hθm hL hm
  have hP := proposition_22_6 (β := β) (RN := 0) hα0 hα1 hβ hφ hθe hθm hL he hC hAe hAm h2227
    hτe hτbar1 (τ := 0) ⟨le_rfl, hτe.trans' (by linarith [hke.2.1])⟩
    (ne_of_lt (by linarith [hke.2.1]))
  have hP' := proposition_23_1 (β := β) (RN := 0) hα0 hα1 hβ hφ hθe hθm hL hm hC hAe hAm h231
    hτm hτbar1 (τ := 0) ⟨le_rfl, hτm.trans' (by linarith [hkm.2.1])⟩
    (ne_of_lt (by linarith [hkm.2.1]))
  have hYE := polInst_output_eqm (β := β) hα0 hα1 hβ hθe hθm hL he hm hC hAe hAm one_pos
    hke.2.2 hP.2.1 hE
  have hYM := polInst_output_eqm (β := β) hα0 hα1 hβ hθm hθe hL hm he (by rw [add_comm]; exact hC)
    hAm hAe one_pos hkm.2.2 hP'.2.1 hM
  have hsw : polInst_output α β θe θm Ae Am (elite_tauCOM α φ θm Lbar) 0 Le' Lm' =
      polInst_output α β θm θe Am Ae 0 (elite_tauCOM α φ θm Lbar) Lm' Le' := by
    unfold polInst_output; ring
  rw [hsw, hYM, hYE]
  rw [elite_output_eq hβ hAe (by norm_num : (0 : ℝ) ≤ 1), elite_output_eq hβ hAm hke.2.2.le,
    elite_output_eq hβ hAm (by norm_num : (0 : ℝ) ≤ 1), elite_output_eq hβ hAe hkm.2.2.le]
  simp only [sub_zero, Real.one_rpow]
  have hK : 0 < β ^ (α / (1 - α)) / α := by positivity
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hK.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hK]

end OutputComparison

section WorkersInPower

/-- `x ↦ a x^{q+1} + b x^q` is strictly increasing on `[0, 1]` when `q > 0`, `b ≥ 0` and
`a(q + 1) + bq > 0` (its derivative is `x^{q−1}(a(q + 1)x + bq)`). -/
theorem polInst_powMono {a b q : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (h1 : 0 < a * (q + 1) + b * q) :
    StrictMonoOn (fun x : ℝ => a * x ^ (q + 1) + b * x ^ q) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · have c1 : Continuous fun x : ℝ => x ^ (q + 1) := Real.continuous_rpow_const (by linarith)
    have c2 : Continuous fun x : ℝ => x ^ q := Real.continuous_rpow_const hq.le
    exact ((continuous_const.mul c1).add (continuous_const.mul c2)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x : ℝ => a * x ^ (q + 1) + b * x ^ q)
        (a * ((q + 1) * x ^ (q + 1 - 1)) + b * (q * x ^ (q - 1))) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul a).add
        ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul b)
    rw [hd.deriv]
    have e1 : x ^ (q + 1 - 1) = x ^ (q - 1) * x := by
      rw [show q + 1 - 1 = (q - 1) + 1 by ring, Real.rpow_add_one' hx.1.le (by linarith)]
    rw [e1]
    have hp : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx.1 _
    have hlin : 0 < a * (q + 1) * x + b * q := by nlinarith [hx.1, hx.2, mul_nonneg hb hq.le]
    have := mul_pos hp hlin
    calc (0 : ℝ) < x ^ (q - 1) * (a * (q + 1) * x + b * q) := this
      _ = _ := by ring

/-- The workers' payoff when the elite's net revenue is the lower one (the wage is `π^e`): the
middle class employ `L̄` each and the elite the remaining `1 − θL̄` workers; the redistributed
share `φ` of tax revenue and `R^N` go to the workers (unit mass). -/
noncomputable def polInst_workerV1 (α β φ θ Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  elite_netRev α β Ae τe + φ * ((1 - θ * Lbar) * taxGrowth_cdRevenue α β Ae τe +
    θ * Lbar * taxGrowth_cdRevenue α β Am τm) + RN

/-- The workers' payoff when the middle class's net revenue is the lower one (wage `π^m`). -/
noncomputable def polInst_workerV2 (α β φ θ Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  polInst_workerV1 α β φ θ Lbar Am Ae RN τm τe

/-- Acemoglu, §23.2.2, MS p. 1033 (Exercise 23.4 hint): the workers' per-period payoff under
Condition 22.1 with `θ^e = θ^m = θ`: wage `min(π^e, π^m)` plus transfers. At a tie
`π^e = π^m` the split of employment is indeterminate; the payoff is the best for the workers
among the equilibrium allocations (`polInst_workerPayoff_isSup`). -/
noncomputable def polInst_workerPayoff (α β φ θ Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  if elite_netRev α β Ae τe < elite_netRev α β Am τm then
    polInst_workerV1 α β φ θ Lbar Ae Am RN τe τm
  else if elite_netRev α β Am τm < elite_netRev α β Ae τe then
    polInst_workerV2 α β φ θ Lbar Ae Am RN τe τm
  else max (polInst_workerV1 α β φ θ Lbar Ae Am RN τe τm)
    (polInst_workerV2 α β φ θ Lbar Ae Am RN τe τm)

/-- The workers' payoff is symmetric in the two producer groups. -/
theorem polInst_workerPayoff_swap (α β φ θ Lbar Ae Am RN τe τm : ℝ) :
    polInst_workerPayoff α β φ θ Lbar Ae Am RN τe τm =
      polInst_workerPayoff α β φ θ Lbar Am Ae RN τm τe := by
  unfold polInst_workerPayoff polInst_workerV2
  split_ifs <;> first | rfl | exact max_comm _ _ | (exfalso; linarith)

/-- The workers' payoff is the best workers' value over all labour-market equilibria at the
given taxes (Proposition 22.3 fixes the wage at `min(π^e, π^m)`), and it is attained. -/
theorem polInst_workerPayoff_isSup {α β φ θ Lbar Ae Am RN τe τm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hθ : 0 < θ) (hL : 0 < Lbar) (hθL : θ * Lbar < 1)
    (hC : 1 < (θ + θ) * Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτe : τe < 1) (hτm : τm < 1) :
    (∀ w Le Lm, elite_IsLabourEqm θ θ Lbar (elite_netRev α β Ae τe) (elite_netRev α β Am τm)
      w Le Lm → w + φ * (θ * Le * taxGrowth_cdRevenue α β Ae τe +
        θ * Lm * taxGrowth_cdRevenue α β Am τm) + RN ≤
          polInst_workerPayoff α β φ θ Lbar Ae Am RN τe τm) ∧
    ∃ w Le Lm, elite_IsLabourEqm θ θ Lbar (elite_netRev α β Ae τe) (elite_netRev α β Am τm)
      w Le Lm ∧ w + φ * (θ * Le * taxGrowth_cdRevenue α β Ae τe +
        θ * Lm * taxGrowth_cdRevenue α β Am τm) + RN =
          polInst_workerPayoff α β φ θ Lbar Ae Am RN τe τm := by
  have hpe := elite_netRev_pos hα0 hα1 hβ hAe hτe
  have hpm := elite_netRev_pos hα0 hα1 hβ hAm hτm
  have hwage := (proposition_22_3 hθ hθ hL hθL hθL hC hpe hpm)
  unfold polInst_workerPayoff polInst_workerV2 polInst_workerV1
  set pe := elite_netRev α β Ae τe
  set pm := elite_netRev α β Am τm
  set Re := taxGrowth_cdRevenue α β Ae τe
  set Rm := taxGrowth_cdRevenue α β Am τm
  have hrest : 0 ≤ (1 - θ * Lbar) / θ := div_nonneg (by linarith) hθ.le
  have hrest' : (1 - θ * Lbar) / θ ≤ Lbar := by rw [div_le_iff₀ hθ]; nlinarith
  have hθrest : θ * ((1 - θ * Lbar) / θ) = 1 - θ * Lbar := by field_simp
  -- the value in an equilibrium in each case
  have key : ∀ w Le Lm, elite_IsLabourEqm θ θ Lbar pe pm w Le Lm →
      w = min pe pm ∧ θ * Le + θ * Lm = 1 ∧ (pe < pm → Lm = Lbar) ∧ (pm < pe → Le = Lbar) ∧
        Le ≤ Lbar ∧ Lm ≤ Lbar := by
    intro w Le Lm h
    have hw := hwage.2 w Le Lm h
    obtain ⟨_, hLe, hLm, _, h2, _, h4, _, h5⟩ := h
    refine ⟨hw, h5 (by rw [hw]; exact lt_min hpe hpm), fun c => h4 ?_, fun c => h2 ?_, hLe.2,
      hLm.2⟩
    · rw [hw, min_eq_left c.le]; exact c
    · rw [hw, min_eq_right c.le]; exact c
  constructor
  · intro w Le Lm h
    obtain ⟨hw, hfull, hc1, hc2, hLe, hLm⟩ := key w Le Lm h
    split_ifs with c1 c2
    · rw [min_eq_left c1.le] at hw
      have h' := hc1 c1
      rw [h'] at hfull
      rw [hw, h']
      apply le_of_eq
      linear_combination (φ * Re) * hfull
    · rw [min_eq_right c2.le] at hw
      have h' := hc2 c2
      rw [h'] at hfull
      rw [hw, h']
      apply le_of_eq
      linear_combination (φ * Rm) * hfull
    · have heq : pe = pm := le_antisymm (not_lt.1 c2) (not_lt.1 c1)
      rw [hw, heq, min_self]
      have e : φ * (θ * Le * Re + θ * Lm * Rm) = φ * Rm + θ * Le * (φ * (Re - Rm)) := by
        linear_combination (φ * Rm) * hfull
      rw [e]
      rcases le_total 0 (φ * (Re - Rm)) with hs | hs
      · apply le_max_of_le_right
        have hs2 : θ * Le * (φ * (Re - Rm)) ≤ θ * Lbar * (φ * (Re - Rm)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hs
        nlinarith
      · apply le_max_of_le_left
        rw [← heq]
        have hs2 : θ * Le * (φ * (Re - Rm)) ≤ (1 - θ * Lbar) * (φ * (Re - Rm)) :=
          mul_le_mul_of_nonpos_right (by nlinarith) hs
        nlinarith
  · split_ifs with c1 c2
    · refine ⟨pe, (1 - θ * Lbar) / θ, Lbar, ⟨hpe.le, ⟨hrest, hrest'⟩, ⟨hL.le, le_rfl⟩,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _),
        fun h => absurd (h.trans c1) (lt_irrefl _), fun _ => rfl, by rw [hθrest]; linarith,
        fun _ => by rw [hθrest]; ring⟩, ?_⟩
      rw [hθrest]
    · refine ⟨pm, Lbar, (1 - θ * Lbar) / θ, ⟨hpm.le, ⟨hL.le, le_rfl⟩, ⟨hrest, hrest'⟩,
        fun h => absurd (h.trans c2) (lt_irrefl _), fun _ => rfl,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _),
        by rw [hθrest]; linarith, fun _ => by rw [hθrest]; ring⟩, ?_⟩
      rw [hθrest]
      ring
    · have heq : pe = pm := le_antisymm (not_lt.1 c2) (not_lt.1 c1)
      by_cases hV : pm + φ * ((1 - θ * Lbar) * Rm + θ * Lbar * Re) + RN ≤
          pe + φ * ((1 - θ * Lbar) * Re + θ * Lbar * Rm) + RN
      · refine ⟨pe, (1 - θ * Lbar) / θ, Lbar, ⟨hpe.le, ⟨hrest, hrest'⟩, ⟨hL.le, le_rfl⟩,
          fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _),
          fun h => absurd (heq ▸ h) (lt_irrefl _), fun h => absurd (heq ▸ h) (lt_irrefl _),
          by rw [hθrest]; linarith, fun _ => by rw [hθrest]; ring⟩, ?_⟩
        rw [max_eq_left hV, hθrest]
      · push Not at hV
        refine ⟨pe, Lbar, (1 - θ * Lbar) / θ, ⟨hpe.le, ⟨hL.le, le_rfl⟩, ⟨hrest, hrest'⟩,
          fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _),
          fun h => absurd (heq ▸ h) (lt_irrefl _), fun h => absurd (heq ▸ h) (lt_irrefl _),
          by rw [hθrest]; linarith, fun _ => by rw [hθrest]; ring⟩, ?_⟩
        rw [max_eq_right hV.le, hθrest, ← heq]
        ring

/-- The workers' payoff without Condition 22.1 (`w = 0`, every entrepreneur employs `L̄`):
the redistributed revenue `φL̄(θ^eτ^ef_e + θ^mτ^mf_m)` plus `R^N`. -/
noncomputable def polInst_workerPayoffRE (α β φ θe θm Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  φ * (θe * Lbar * taxGrowth_cdRevenue α β Ae τe + θm * Lbar * taxGrowth_cdRevenue α β Am τm) +
    RN

/-- Without Condition 22.1 every labour-market equilibrium has `w = 0` and `L^e = L^m = L̄`, so the
workers' value is `polInst_workerPayoffRE`. -/
theorem polInst_workerPayoffRE_eqm {α β φ θe θm Lbar Ae Am RN τe τm w Le Lm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (hC : (θe + θm) * Lbar < 1) (hAe : 0 < Ae) (hAm : 0 < Am) (hτe : τe < 1) (hτm : τm < 1)
    (h : elite_IsLabourEqm θe θm Lbar (elite_netRev α β Ae τe) (elite_netRev α β Am τm) w Le Lm) :
    w + φ * (θe * Le * taxGrowth_cdRevenue α β Ae τe + θm * Lm * taxGrowth_cdRevenue α β Am τm) +
      RN = polInst_workerPayoffRE α β φ θe θm Lbar Ae Am RN τe τm := by
  have hpe := elite_netRev_pos hα0 hα1 hβ hAe hτe
  have hpm := elite_netRev_pos hα0 hα1 hβ hAm hτm
  have hw := (proposition_22_3_no_condition hθe hθm hL hC hpe hpm).2 w Le Lm h
  have hLe : Le = Lbar := h.2.2.2.2.1 (by rw [hw]; exact hpe)
  have hLm : Lm = Lbar := h.2.2.2.2.2.2.1 (by rw [hw]; exact hpm)
  rw [hw, hLe, hLm, polInst_workerPayoffRE]
  ring

/-- Acemoglu, Proposition 23.3(1) and Exercise 23.4, MS p. 1033 (with `φ > 0`). If Condition
22.1 fails, the workers' payoff on `[0, τ̄]²` (`0 ≤ τ̄ ≤ 1`) has the unique maximiser
`τ^e = τ^m = τ^RE = min(1 − α, τ̄)`. -/
theorem proposition_23_3_1 {α β φ θe θm Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) (he : τe ∈ Icc 0 τbar)
    (hm : τm ∈ Icc 0 τbar) (hne : (τe, τm) ≠ (min (1 - α) τbar, min (1 - α) τbar)) :
    polInst_workerPayoffRE α β φ θe θm Lbar Ae Am RN τe τm <
      polInst_workerPayoffRE α β φ θe θm Lbar Ae Am RN (min (1 - α) τbar) (min (1 - α) τbar) := by
  set τRE := min (1 - α) τbar
  have hRE1 : τRE ≤ 1 := (min_le_right _ _).trans hτ1
  have key : ∀ A τ, 0 < A → τ ∈ Icc 0 τbar →
      taxGrowth_cdRevenue α β A τ ≤ taxGrowth_cdRevenue α β A τRE ∧
        (τ ≠ τRE → taxGrowth_cdRevenue α β A τ < taxGrowth_cdRevenue α β A τRE) := by
    intro A τ hA hτ
    have hc : 0 < β ^ (α / (1 - α)) * A / α := by positivity
    rw [taxGrowth_cdRevenue_eq hβ hA (hτ.2.trans hτ1), taxGrowth_cdRevenue_eq hβ hA hRE1]
    have hs : ∀ h : τ ≠ τRE, τ * (1 - τ) ^ (α / (1 - α)) < τRE * (1 - τRE) ^ (α / (1 - α)) :=
      fun h => taxGrowth_laffer_lt hα0 hα1 hτ0 hτ1 hτ h
    refine ⟨?_, fun h => mul_lt_mul_of_pos_left (hs h) hc⟩
    by_cases h : τ = τRE
    · rw [h]
    · exact (mul_lt_mul_of_pos_left (hs h) hc).le
  have ce : 0 < φ * (θe * Lbar) := by positivity
  have cm : 0 < φ * (θm * Lbar) := by positivity
  obtain ⟨ke, ke'⟩ := key Ae τe hAe he
  obtain ⟨km, km'⟩ := key Am τm hAm hm
  unfold polInst_workerPayoffRE
  by_cases h : τe = τRE
  · have h' : τm ≠ τRE := fun h' => hne (by rw [h, h'])
    nlinarith [mul_lt_mul_of_pos_left (km' h') cm, mul_le_mul_of_nonneg_left ke ce.le]
  · nlinarith [mul_lt_mul_of_pos_left (ke' h) ce, mul_le_mul_of_nonneg_left km cm.le]

/-- Acemoglu, Proposition 23.3(1), MS p. 1033, as printed (no restriction on `φ ∈ [0, 1]`): false
for `φ = 0`, when the workers get no revenue and every tax pair is optimal (instance
`α = β = 1/2`, `θ^e = θ^m = 1/4`, `L̄ = 1`, `A^e = A^m = 1`, `τ̄ = 1`, `τ^e = τ^m = 0`). -/
theorem proposition_23_3_1_printed_false :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN τbar : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 ≤ φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → (θe + θm) * Lbar < 1 → 0 < Ae → 0 < Am → 0 < τbar →
      τbar ≤ 1 → ∀ τe ∈ Icc (0 : ℝ) τbar, ∀ τm ∈ Icc (0 : ℝ) τbar,
        (τe, τm) ≠ (min (1 - α) τbar, min (1 - α) τbar) →
        polInst_workerPayoffRE α β φ θe θm Lbar Ae Am RN τe τm <
          polInst_workerPayoffRE α β φ θe θm Lbar Ae Am RN (min (1 - α) τbar)
            (min (1 - α) τbar) := by
  intro h
  have h1 := h (1 / 2) (1 / 2) 0 (1 / 4) (1 / 4) 1 1 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl 0 ⟨le_rfl, zero_le_one⟩ 0
    ⟨le_rfl, zero_le_one⟩ (by norm_num)
  simp [polInst_workerPayoffRE] at h1

/-- The net-productivity-equalising tax: `τ^{eq} = 1 − (A^e/A^m)^{1−α}`. -/
noncomputable def polInst_tauEq (α Ae Am : ℝ) : ℝ := 1 - (Ae / Am) ^ (1 - α)

/-- Acemoglu, Proposition 23.3(2a), MS p. 1033: `(1 − τ^{eq})^{1/(1−α)}A^m = A^e`, and
`τ^{eq} ≥ 1 − α` iff `α^{1/(1−α)}A^m ≥ A^e`. -/
theorem polInst_tauEq_spec {α Ae Am : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hAe : 0 < Ae) (hAm : 0 < Am) :
    (1 - polInst_tauEq α Ae Am) ^ (1 / (1 - α)) * Am = Ae ∧
      (1 - α ≤ polInst_tauEq α Ae Am ↔ Ae ≤ α ^ (1 / (1 - α)) * Am) := by
  have h1 : 1 - α ≠ 0 := by linarith
  have hr : 0 ≤ Ae / Am := by positivity
  have hx : 1 - polInst_tauEq α Ae Am = (Ae / Am) ^ (1 - α) := by unfold polInst_tauEq; ring
  rw [hx, ← Real.rpow_mul hr, show (1 - α) * (1 / (1 - α)) = 1 by field_simp, Real.rpow_one,
    div_mul_cancel₀ _ hAm.ne']
  refine ⟨rfl, ?_⟩
  unfold polInst_tauEq
  have hp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  constructor
  · intro h
    have h' : (Ae / Am) ^ (1 - α) ≤ α := by linarith
    have := Real.rpow_le_rpow (Real.rpow_nonneg hr _) h' hp.le
    rw [← Real.rpow_mul hr, show (1 - α) * (1 / (1 - α)) = 1 by field_simp, Real.rpow_one,
      div_le_iff₀ hAm] at this
    exact this
  · intro h
    have h' : Ae / Am ≤ α ^ (1 / (1 - α)) := by rw [div_le_iff₀ hAm]; exact h
    have := Real.rpow_le_rpow hr h' (by linarith : (0 : ℝ) ≤ 1 - α)
    rw [← Real.rpow_mul hα0.le, show 1 / (1 - α) * (1 - α) = 1 by field_simp, Real.rpow_one]
      at this
    linarith

/-- The workers' tax on the more productive group, with the cap: `τ^D = min(1 − α, τ̄, τ^{eq})`. -/
noncomputable def polInst_tauD (α τbar Ae Am : ℝ) : ℝ :=
  min (min (1 - α) τbar) (polInst_tauEq α Ae Am)

/-- Acemoglu, Proposition 23.3(2a) and Exercise 23.4, MS p. 1033 (corrected: with the cap `τ̄`
and `φ > 0`). Suppose Condition 22.1, `θ^e = θ^m = θ`, `θL̄ < 1`, `0 < φ ≤ 1`, `A^m > A^e` and
`τ̄ < 1`. The workers' payoff on `[0, τ̄]²` has the unique maximiser `τ^e = 0`,
`τ^m = τ^D = min(1 − α, τ̄, τ^{eq})`: the middle class is taxed up to the point where its net
productivity falls to the elite's (`polInst_tauEq_spec`), or to the peak `1 − α` of the Laffer
curve, or to the cap. -/
theorem proposition_23_3_2a {α β φ θ Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθ : 0 < θ) (hL : 0 < Lbar)
    (hθL : θ * Lbar < 1) (hC : 1 < (θ + θ) * Lbar) (hAe : 0 < Ae) (hAA : Ae < Am)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar < 1) (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar)
    (hne : (τe, τm) ≠ (0, polInst_tauD α τbar Ae Am)) :
    polInst_workerPayoff α β φ θ Lbar Ae Am RN τe τm <
      polInst_workerPayoff α β φ θ Lbar Ae Am RN 0 (polInst_tauD α τbar Ae Am) := by
  have hAm : 0 < Am := by linarith
  have h1α : 0 < 1 - α := by linarith
  set γ := α / (1 - α) with hγ
  have hγ0 : 0 < γ := div_pos hα0 h1α
  have hγ1 : (1 - α) * (γ + 1) = 1 := by rw [hγ]; field_simp; ring
  set K := β ^ γ / α with hKdef
  have hK : 0 < K := by positivity
  set s := θ * Lbar with hsdef
  have hs1 : 1 < 2 * s := by rw [hsdef]; linarith
  have hs2 : s < 1 := hθL
  set b0 := φ * (1 - s) with hb0
  have hb00 : 0 ≤ b0 := mul_nonneg hφ0.le (by linarith)
  have hb01 : b0 < 1 := by rw [hb0]; nlinarith
  -- closed forms
  have hpeq : ∀ A τ, 0 < A → τ ≤ 1 →
      elite_netRev α β A τ = K * ((1 - α) * A * (1 - τ) ^ (γ + 1)) := by
    intro A τ hA hτ
    rw [elite_netRev_eq' hα0 hα1 hβ hA hτ]
    ring
  have hReq : ∀ A τ, 0 < A → τ ≤ 1 →
      taxGrowth_cdRevenue α β A τ = K * (A * ((1 - τ) ^ γ - (1 - τ) ^ (γ + 1))) := by
    intro A τ hA hτ
    rw [taxGrowth_cdRevenue_eq hβ hA hτ, Real.rpow_add_one' (by linarith) (by linarith)]
    ring
  have hPG : ∀ x : ℝ, 0 ≤ x → x ^ (γ + 1) = x ^ γ * x := fun x hx =>
    Real.rpow_add_one' hx (by linarith)
  -- the two monotone functions
  have hEmono : StrictMonoOn (fun x : ℝ => (1 - α - b0) * x ^ (γ + 1) + b0 * x ^ γ)
      (Icc 0 1) := by
    apply polInst_powMono hγ0 hb00
    have : (1 - α - b0) * (γ + 1) + b0 * γ = 1 - b0 := by linear_combination hγ1
    rw [this]; linarith
  set xq := (Ae / Am) ^ (1 - α) with hxqdef
  have hr0 : 0 ≤ Ae / Am := by positivity
  have hxq0 : 0 < xq := Real.rpow_pos_of_pos (by positivity) _
  have hxq1 : xq < 1 := Real.rpow_lt_one hr0 (by rw [div_lt_one hAm]; exact hAA) h1α
  have hxqp : xq ^ (γ + 1) = Ae / Am := by
    rw [hxqdef, ← Real.rpow_mul hr0, hγ1, Real.rpow_one]
  have hxqg : xq ^ γ = Ae / Am / xq := by
    rw [← hxqp, hPG xq hxq0.le]; field_simp
  have hinv : 1 < 1 / xq := by rw [lt_div_iff₀ hxq0]; linarith
  set c := (1 - s) + s / xq with hcdef
  have hHmono : StrictMonoOn (fun y : ℝ => (1 - α - φ) * y ^ (γ + 1) + φ * c * y ^ γ)
      (Icc 0 1) := by
    apply polInst_powMono hγ0 (by positivity)
    have e : (1 - α - φ) * (γ + 1) + φ * c * γ = (1 - φ) + φ * γ * (s * (1 / xq - 1)) := by
      rw [hcdef]; field_simp; linear_combination xq * hγ1
    rw [e]
    have : 0 < φ * γ * (s * (1 / xq - 1)) := by
      apply mul_pos (mul_pos hφ0 hγ0) (mul_pos (by linarith) (by linarith))
    linarith
  set E : ℝ → ℝ := fun x => (1 - α - b0) * x ^ (γ + 1) + b0 * x ^ γ with hE
  set H : ℝ → ℝ := fun y => (1 - α - φ) * y ^ (γ + 1) + φ * c * y ^ γ with hH
  set τq := polInst_tauEq α Ae Am with hτq
  have hτqx : 1 - τq = xq := by rw [hτq]; unfold polInst_tauEq; ring
  have hτq0 : 0 < τq := by linarith
  set τs := polInst_tauD α τbar Ae Am with hτs
  have hτs_le : τs ≤ τq := min_le_right _ _
  have hτs_bar : τs ≤ τbar := (min_le_left _ _).trans (min_le_right _ _)
  have hτs0 : 0 ≤ τs := le_min (le_min (by linarith) hτ0) hτq0.le
  have hE1 : E 1 = 1 - α := by simp only [hE, Real.one_rpow]; ring
  -- the region-1 value `W₁ = A^e E(1 − τ^e) + φs A^m τ^m(1 − τ^m)^γ`
  set Rs := Ae * E 1 + φ * s * (Am * (τs * (1 - τs) ^ γ)) with hRs
  have hφsA : 0 < φ * s * Am := by positivity
  -- Claim A1: τm ≤ τeq
  have hA1 : ∀ te tm, te ∈ Icc 0 τbar → tm ∈ Icc 0 τbar → tm ≤ τq →
      Ae * E (1 - te) + φ * s * (Am * (tm * (1 - tm) ^ γ)) ≤ Rs ∧
      ((te, tm) ≠ (0, τs) →
        Ae * E (1 - te) + φ * s * (Am * (tm * (1 - tm) ^ γ)) < Rs) := by
    intro te tm hte htm hq
    have hte1 : 1 - te ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hte.2], by linarith [hte.1]⟩
    have hEle : E (1 - te) ≤ E 1 :=
      hEmono.monotoneOn hte1 ⟨zero_le_one, le_rfl⟩ (by linarith [hte.1])
    have hEne : te ≠ 0 → E (1 - te) < E 1 := fun h =>
      hEmono hte1 ⟨zero_le_one, le_rfl⟩ (by have := lt_of_le_of_ne hte.1 (Ne.symm h); linarith)
    have hc0 : 0 ≤ min τbar τq := le_min hτ0 hτq0.le
    have hc1 : min τbar τq ≤ 1 := (min_le_left _ _).trans hτ1.le
    have htm' : tm ∈ Icc 0 (min τbar τq) := ⟨htm.1, le_min htm.2 hq⟩
    have hmin : min (1 - α) (min τbar τq) = τs := by rw [hτs]; unfold polInst_tauD; rw [min_assoc]
    have hlaf : tm ≠ τs → tm * (1 - tm) ^ γ < τs * (1 - τs) ^ γ := fun h => by
      have := taxGrowth_laffer_lt hα0 hα1 hc0 hc1 htm' (by rw [hmin]; exact h)
      rw [hmin] at this; exact this
    have hlafle : tm * (1 - tm) ^ γ ≤ τs * (1 - τs) ^ γ := by
      by_cases h : tm = τs
      · rw [h]
      · exact (hlaf h).le
    have a1 := mul_assoc (φ * s) Am (tm * (1 - tm) ^ γ)
    have a2 := mul_assoc (φ * s) Am (τs * (1 - τs) ^ γ)
    refine ⟨?_, fun hne' => ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hEle hAe.le,
        mul_le_mul_of_nonneg_left hlafle hφsA.le]
    · by_cases h : te = 0
      · have h' : tm ≠ τs := fun h' => hne' (by rw [h, h'])
        linarith [mul_le_mul_of_nonneg_left hEle hAe.le, mul_lt_mul_of_pos_left (hlaf h') hφsA]
      · linarith [mul_lt_mul_of_pos_left (hEne h) hAe,
          mul_le_mul_of_nonneg_left hlafle hφsA.le]
  -- value at `(0, τ^{eq})`
  have hW0q : Ae * E (1 - 0) + φ * s * (Am * (τq * (1 - τq) ^ γ)) = Ae * H 1 := by
    rw [sub_zero, hE1]
    simp only [hH, Real.one_rpow]
    rw [hτqx, show τq = 1 - xq by linarith, hxqg, hcdef]
    field_simp
    ring
  have hq_le : ∀ tm, tm ∈ Icc 0 τbar → τq ≤ tm →
      Ae * E (1 - 0) + φ * s * (Am * (τq * (1 - τq) ^ γ)) ≤ Rs := fun tm htm h =>
    (hA1 0 τq ⟨le_rfl, hτ0⟩ ⟨hτq0.le, h.trans htm.2⟩ le_rfl).1
  -- Claim A2: region 1 with τm > τeq
  have hA2 : ∀ te tm, te ∈ Icc 0 τbar → tm ∈ Icc 0 τbar → τq < tm →
      Ae * (1 - te) ^ (γ + 1) ≤ Am * (1 - tm) ^ (γ + 1) →
      Ae * E (1 - te) + φ * s * (Am * (tm * (1 - tm) ^ γ)) < Rs := by
    intro te tm hte htm hq hcon
    set xm := 1 - tm
    have hxm0 : 0 ≤ xm := by linarith [htm.2]
    have hxmq : xm < xq := by linarith
    set y := xm / xq with hy
    have hy0 : 0 ≤ y := div_nonneg hxm0 hxq0.le
    have hy1 : y < 1 := by rw [hy, div_lt_one hxq0]; exact hxmq
    have hxm_eq : xm = xq * y := by rw [hy]; field_simp
    have hyP : y ^ (γ + 1) = xm ^ (γ + 1) * (Am / Ae) := by
      rw [hy, Real.div_rpow hxm0 hxq0.le, hxqp]; field_simp
    have hxe : 1 - te ≤ y := by
      have hp : (1 - te) ^ (γ + 1) ≤ y ^ (γ + 1) := by
        rw [hyP, mul_div_assoc', le_div_iff₀ hAe]
        linarith [mul_comm Ae ((1 - te) ^ (γ + 1)), mul_comm Am (xm ^ (γ + 1))]
      exact (Real.rpow_le_rpow_iff (by linarith [hte.2]) hy0 (by linarith)).1 hp
    have hEle : E (1 - te) ≤ E y :=
      hEmono.monotoneOn ⟨by linarith [hte.2], by linarith [hte.1]⟩ ⟨hy0, hy1.le⟩ hxe
    have hAmr : Am * (tm * (1 - tm) ^ γ) = Ae * (y ^ γ / xq - y ^ (γ + 1)) := by
      have e1 : tm * (1 - tm) ^ γ = xm ^ γ - xm ^ (γ + 1) := by
        rw [hPG xm hxm0]; ring
      rw [e1, hxm_eq, Real.mul_rpow hxq0.le hy0, Real.mul_rpow hxq0.le hy0, hxqp, hxqg]
      field_simp
    have hHy : Ae * E y + φ * s * (Ae * (y ^ γ / xq - y ^ (γ + 1))) = Ae * H y := by
      simp only [hE, hH]; rw [hcdef, hb0]; field_simp; ring
    have hHlt : H y < H 1 := hHmono ⟨hy0, hy1.le⟩ ⟨zero_le_one, le_rfl⟩ hy1
    calc Ae * E (1 - te) + φ * s * (Am * (tm * (1 - tm) ^ γ))
        ≤ Ae * E y + φ * s * (Ae * (y ^ γ / xq - y ^ (γ + 1))) := by
          rw [hAmr]; linarith [mul_le_mul_of_nonneg_left hEle hAe.le]
      _ = Ae * H y := hHy
      _ < Ae * H 1 := mul_lt_mul_of_pos_left hHlt hAe
      _ = _ := hW0q.symm
      _ ≤ Rs := hq_le tm htm hq.le
  -- Claim B: region 2
  have hB : ∀ te tm, te ∈ Icc 0 τbar → tm ∈ Icc 0 τbar →
      Am * (1 - tm) ^ (γ + 1) ≤ Ae * (1 - te) ^ (γ + 1) →
      Am * E (1 - tm) + φ * s * (Ae * (te * (1 - te) ^ γ)) < Rs := by
    intro te tm hte htm hcon
    set xe := 1 - te
    have hxe0 : 0 < xe := by linarith [hte.2]
    have hxe1 : xe ≤ 1 := by linarith [hte.1]
    have hxm0 : 0 ≤ 1 - tm := by linarith [htm.2]
    have hxm : 1 - tm ≤ xq * xe := by
      have hp : (1 - tm) ^ (γ + 1) ≤ (xq * xe) ^ (γ + 1) := by
        rw [Real.mul_rpow hxq0.le hxe0.le, hxqp, div_mul_eq_mul_div, le_div_iff₀ hAm]
        linarith
      exact (Real.rpow_le_rpow_iff hxm0 (by positivity) (by linarith)).1 hp
    have hxqxe : xq * xe ≤ xq := mul_le_of_le_one_right hxq0.le hxe1
    have hq : τq ≤ tm := by linarith
    have hEle : E (1 - tm) ≤ E (xq * xe) :=
      hEmono.monotoneOn ⟨hxm0, by linarith [htm.1]⟩ ⟨by positivity, by linarith⟩ hxm
    have hJ : Am * E (xq * xe) + φ * s * (Ae * (te * (1 - te) ^ γ)) =
        Ae * ((1 - α - φ) * xe ^ (γ + 1) + (b0 / xq + φ * s) * xe ^ γ) := by
      have e1 : te * (1 - te) ^ γ = xe ^ γ - xe ^ (γ + 1) := by rw [hPG xe hxe0.le]; ring
      simp only [hE]
      rw [e1, Real.mul_rpow hxq0.le hxe0.le, Real.mul_rpow hxq0.le hxe0.le, hxqp, hxqg, hb0]
      field_simp
      ring
    have hJH : (1 - α - φ) * xe ^ (γ + 1) + (b0 / xq + φ * s) * xe ^ γ < H xe := by
      simp only [hH]
      have hg : 0 < xe ^ γ := Real.rpow_pos_of_pos hxe0 _
      have : 0 < φ * (2 * s - 1) * (1 / xq - 1) * xe ^ γ :=
        mul_pos (mul_pos (mul_pos hφ0 (by linarith)) (by linarith)) hg
      have e : φ * c - (b0 / xq + φ * s) = φ * (2 * s - 1) * (1 / xq - 1) := by
        rw [hcdef, hb0]; field_simp; ring
      have h2 : 0 < (φ * c - (b0 / xq + φ * s)) * xe ^ γ := by rw [e]; exact this
      linarith [sub_mul (φ * c) (b0 / xq + φ * s) (xe ^ γ)]
    have hHle : H xe ≤ H 1 := hHmono.monotoneOn ⟨hxe0.le, hxe1⟩ ⟨zero_le_one, le_rfl⟩ hxe1
    calc Am * E (1 - tm) + φ * s * (Ae * (te * (1 - te) ^ γ))
        ≤ Am * E (xq * xe) + φ * s * (Ae * (te * (1 - te) ^ γ)) := by
          linarith [mul_le_mul_of_nonneg_left hEle hAm.le]
      _ = _ := hJ
      _ < Ae * H xe := mul_lt_mul_of_pos_left hJH hAe
      _ ≤ Ae * H 1 := mul_le_mul_of_nonneg_left hHle hAe.le
      _ = _ := hW0q.symm
      _ ≤ Rs := hq_le tm htm hq
  -- the values in the two regimes
  have hV1 : ∀ te tm, te ≤ 1 → tm ≤ 1 → polInst_workerV1 α β φ θ Lbar Ae Am RN te tm =
      K * (Ae * E (1 - te) + φ * s * (Am * (tm * (1 - tm) ^ γ))) + RN := by
    intro te tm hte htm
    unfold polInst_workerV1
    rw [hpeq Ae te hAe hte, hReq Ae te hAe hte, hReq Am tm hAm htm,
      Real.rpow_add_one' (by linarith : (0 : ℝ) ≤ 1 - tm) (by linarith)]
    simp only [hE]
    rw [hb0]
    ring
  have hV2 : ∀ te tm, te ≤ 1 → tm ≤ 1 → polInst_workerV2 α β φ θ Lbar Ae Am RN te tm =
      K * (Am * E (1 - tm) + φ * s * (Ae * (te * (1 - te) ^ γ))) + RN := by
    intro te tm hte htm
    unfold polInst_workerV2 polInst_workerV1
    rw [hpeq Am tm hAm htm, hReq Am tm hAm htm, hReq Ae te hAe hte,
      Real.rpow_add_one' (by linarith : (0 : ℝ) ≤ 1 - te) (by linarith)]
    simp only [hE]
    rw [hb0]
    ring
  have hτe1 : τe ≤ 1 := he.2.trans hτ1.le
  have hτm1 : τm ≤ 1 := hm.2.trans hτ1.le
  have hτs1 : τs ≤ 1 := hτs_bar.trans hτ1.le
  have hcoef : 0 < K * (1 - α) := mul_pos hK h1α
  have hreg : ∀ A A' te tm, 0 < A → 0 < A' → te ≤ 1 → tm ≤ 1 →
      (elite_netRev α β A te ≤ elite_netRev α β A' tm ↔
        A * (1 - te) ^ (γ + 1) ≤ A' * (1 - tm) ^ (γ + 1)) := by
    intro A A' te tm hA hA' hte htm
    rw [hpeq A te hA hte, hpeq A' tm hA' htm]
    have e1 : K * ((1 - α) * A * (1 - te) ^ (γ + 1)) = K * (1 - α) * (A * (1 - te) ^ (γ + 1)) :=
      by ring
    have e2 : K * ((1 - α) * A' * (1 - tm) ^ (γ + 1)) = K * (1 - α) * (A' * (1 - tm) ^ (γ + 1)) :=
      by ring
    rw [e1, e2]
    exact mul_le_mul_iff_right₀ hcoef
  -- lower bound for the payoff at the optimum
  have hopt : K * Rs + RN ≤ polInst_workerPayoff α β φ θ Lbar Ae Am RN 0 τs := by
    have hV := hV1 0 τs zero_le_one hτs1
    rw [sub_zero] at hV
    unfold polInst_workerPayoff
    split_ifs with c1 c2
    · rw [hV]
    · exfalso
      have hge : Ae * (1 - 0) ^ (γ + 1) ≤ Am * (1 - τs) ^ (γ + 1) := by
        rw [sub_zero, Real.one_rpow, mul_one]
        have : xq ^ (γ + 1) ≤ (1 - τs) ^ (γ + 1) :=
          Real.rpow_le_rpow hxq0.le (by linarith) (by linarith)
        rw [hxqp] at this
        rw [div_le_iff₀ hAm] at this
        linarith
      exact absurd ((hreg Ae Am 0 τs hAe hAm zero_le_one hτs1).2 hge) (not_le.2 c2)
    · rw [hV]; exact le_max_left _ _
  refine lt_of_lt_of_le ?_ hopt
  have hlt1 : Ae * (1 - τe) ^ (γ + 1) ≤ Am * (1 - τm) ^ (γ + 1) →
      polInst_workerV1 α β φ θ Lbar Ae Am RN τe τm < K * Rs + RN := by
    intro hcon
    rw [hV1 τe τm hτe1 hτm1]
    have : Ae * E (1 - τe) + φ * s * (Am * (τm * (1 - τm) ^ γ)) < Rs := by
      by_cases hq : τm ≤ τq
      · exact (hA1 τe τm he hm hq).2 hne
      · exact hA2 τe τm he hm (not_le.1 hq) hcon
    linarith [mul_lt_mul_of_pos_left this hK]
  have hlt2 : Am * (1 - τm) ^ (γ + 1) ≤ Ae * (1 - τe) ^ (γ + 1) →
      polInst_workerV2 α β φ θ Lbar Ae Am RN τe τm < K * Rs + RN := by
    intro hcon
    rw [hV2 τe τm hτe1 hτm1]
    linarith [mul_lt_mul_of_pos_left (hB τe τm he hm hcon) hK]
  unfold polInst_workerPayoff
  split_ifs with c1 c2
  · exact hlt1 ((hreg Ae Am τe τm hAe hAm hτe1 hτm1).1 c1.le)
  · exact hlt2 ((hreg Am Ae τm τe hAm hAe hτm1 hτe1).1 c2.le)
  · exact max_lt (hlt1 ((hreg Ae Am τe τm hAe hAm hτe1 hτm1).1 (not_lt.1 c2)))
      (hlt2 ((hreg Am Ae τm τe hAm hAe hτm1 hτe1).1 (not_lt.1 c1)))

/-- Acemoglu, Proposition 23.3(2b), MS p. 1033 (corrected): the mirror case `A^e > A^m`; the
unique maximiser is `τ^m = 0`, `τ^e = min(1 − α, τ̄, 1 − (A^m/A^e)^{1−α})`. -/
theorem proposition_23_3_2b {α β φ θ Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθ : 0 < θ) (hL : 0 < Lbar)
    (hθL : θ * Lbar < 1) (hC : 1 < (θ + θ) * Lbar) (hAm : 0 < Am) (hAA : Am < Ae)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar < 1) (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar)
    (hne : (τe, τm) ≠ (polInst_tauD α τbar Am Ae, 0)) :
    polInst_workerPayoff α β φ θ Lbar Ae Am RN τe τm <
      polInst_workerPayoff α β φ θ Lbar Ae Am RN (polInst_tauD α τbar Am Ae) 0 := by
  rw [polInst_workerPayoff_swap, polInst_workerPayoff_swap α β φ θ Lbar Ae Am RN]
  exact proposition_23_3_2a hα0 hα1 hβ hφ0 hφ1 hθ hL hθL hC hAm hAA hτ0 hτ1 hm he
    (fun h => hne (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩))

/-- Acemoglu, Proposition 23.3(2a), MS p. 1033, as printed (the cap `τ̄` ignored): the claimed
policy `(0, min(1 − α, τ^{eq}))` need not be feasible, so it is not the maximiser on `[0, τ̄]²`.
Instance `α = β = 1/2`, `φ = 1`, `θ = 3/4`, `L̄ = 1`, `A^e = 1/4`, `A^m = 1`, `τ̄ = 1/4`: the
printed
tax is `1/2 > τ̄`. -/
theorem proposition_23_3_2_printed_false :
    ¬ ∀ α β φ θ Lbar Ae Am RN τbar : ℝ, 0 < α → α < 1 → 0 < β → 0 < φ → φ ≤ 1 → 0 < θ →
      0 < Lbar → θ * Lbar < 1 → 1 < (θ + θ) * Lbar → 0 < Ae → Ae < Am → 0 ≤ τbar → τbar < 1 →
      min (1 - α) (polInst_tauEq α Ae Am) ∈ Icc 0 τbar ∧
      ∀ τe ∈ Icc (0 : ℝ) τbar, ∀ τm ∈ Icc (0 : ℝ) τbar,
        (τe, τm) ≠ (0, min (1 - α) (polInst_tauEq α Ae Am)) →
        polInst_workerPayoff α β φ θ Lbar Ae Am RN τe τm <
          polInst_workerPayoff α β φ θ Lbar Ae Am RN 0 (min (1 - α) (polInst_tauEq α Ae Am)) := by
  intro h
  have h1 := (h (1 / 2) (1 / 2) 1 (3 / 4) 1 (1 / 4) 1 0 (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hq : polInst_tauEq (1 / 2) (1 / 4) 1 = 1 / 2 := by
    unfold polInst_tauEq
    rw [show (1 / 4 : ℝ) / 1 = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hq] at h1
  norm_num at h1

/-- Acemoglu, MS p. 1033: under Condition 22.1 democracy (the workers) taxes less than either
dictatorship: `τ^D ≤ 1 − α < τ^COM = κ/(1 + κ)` for both producer groups' size `θ`. -/
theorem polInst_democracy_taxes_less {α φ θ Lbar τbar Ae Am : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hφ : 0 < φ) (hθ : 0 < θ) (hL : 0 < Lbar) (hθL : θ * Lbar < 1) :
    polInst_tauD α τbar Ae Am ≤ 1 - α ∧ 1 - α < elite_tauCOM α φ θ Lbar :=
  ⟨(min_le_left _ _).trans (min_le_left _ _), (elite_kappa_facts hα0 hα1 hφ hθ hL hθL).2.1⟩

end WorkersInPower

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Entry barriers and multiple equilibrium wages; Exercises 23.1, 23.6, 23.13 (Acemoglu, §23.8)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 23.1, 23.6 and 23.13
(MS pp. 1090–1093).

* Exercise 23.13 (two-period entry model; each entrepreneur hires one worker and earns `ca` from
  talent `a`, entry cost `b`, talent CDF `G`).
  - (1) One period: with `G` continuous and strictly increasing the equilibrium wage exists and is
    unique (`exercise_23_13_1`). For a merely continuous CDF it need not be unique
    (`exercise_23_13_1_printed_false`: a CDF flat at the median).
  - (2) Second period without deaths: the equilibrium wages form the interval
    `[(cā − b)/2, cā/2]` (`exercise_23_13_2`); the first-period wage that makes the marginal type
    indifferent depends strictly on the selected second-period wage (`exercise_23_13_2_initial`).
  - (3) With deaths `ε ∈ (0, 1)` the second-period wage is unique, `(cā − b)/2`
    (`exercise_23_13_3`).
  - (4) The `ε → 0` limit selects the lower end, the only lower-hemicontinuous point
    (`exercise_23_13_4`).
* Exercise 23.6 (partial): with unbounded firm size, maximal profits are linear in `l`, unbounded
  above whenever `w < π` (`exercise_23_6_1`); with `l ∈ [L̲, L̄]` an operating firm hires `L̄`
  whenever `w < π` and does not operate when `w > π` (`exercise_23_6_3`).
* Exercise 23.1 (partial): a group facing expected tax share `s < 1` invests less and produces less
  than at the first best (`exercise_23_1_1_underinvest`, strict under first-order conditions:
  `exercise_23_1_1_strict`); without expropriation the asset stocks, hence output, are constant
  (`exercise_23_1_1_constant`); with expropriation the total stock is conserved
  (`exercise_23_1_2_conserved`); the group in power taxes the other at the cap
  (`exercise_23_1_1_tax`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Real Filter Topology Acemoglu.PoliticalEconomy

section OnePeriod

/-- Exercise 23.13(1): one-period equilibrium. Agents with talent `a` become entrepreneurs iff
`ca − w − b ≥ w`, i.e. `a ≥ (2w + b)/c`; their mass is `1 − G((2w + b)/c)`; each hires one worker
from the remaining agents. Labour demand at most supply, and a positive wage clears the market. -/
def entryBarrier_IsEqm1 (G : ℝ → ℝ) (c b w : ℝ) : Prop :=
  0 ≤ w ∧ 2 * (1 - G ((2 * w + b) / c)) ≤ 1 ∧ (0 < w → 2 * (1 - G ((2 * w + b) / c)) = 1)

/-- Acemoglu, Exercise 23.13(1), MS p. 1092: with `G` continuous and strictly increasing and some
talent level above the median, there is a unique equilibrium wage. -/
theorem exercise_23_13_1 {G : ℝ → ℝ} {c b : ℝ} (hc : 0 < c) (hG : StrictMono G)
    (hGc : Continuous G) (hhi : ∃ a, 1 / 2 ≤ G a) :
    (∃ w, entryBarrier_IsEqm1 G c b w) ∧
      ∀ w1 w2, entryBarrier_IsEqm1 G c b w1 → entryBarrier_IsEqm1 G c b w2 → w1 = w2 := by
  constructor
  · by_cases h0 : 1 / 2 ≤ G (b / c)
    · refine ⟨0, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
      rw [mul_zero, zero_add]; linarith
    · push Not at h0
      obtain ⟨a, ha⟩ := hhi
      have hab : b / c ≤ a := by
        by_contra hn; push Not at hn; linarith [hG hn]
      obtain ⟨x, hx, hGx⟩ := intermediate_value_Icc hab hGc.continuousOn ⟨h0.le, ha⟩
      have hxb : b / c < x := lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hGx; linarith)
      have hw : 0 < (c * x - b) / 2 := by
        rw [div_lt_iff₀ hc] at hxb; linarith
      have hx' : (2 * ((c * x - b) / 2) + b) / c = x := by field_simp; ring
      refine ⟨(c * x - b) / 2, hw.le, ?_, fun _ => ?_⟩ <;> rw [hx', hGx] <;> norm_num
  · intro w1 w2 h1 h2
    have key : ∀ u v, entryBarrier_IsEqm1 G c b u → entryBarrier_IsEqm1 G c b v → u < v →
        False := by
      intro u v hu hv huv
      have hv0 : 0 < v := lt_of_le_of_lt hu.1 huv
      have hGv := hv.2.2 hv0
      have hlt : (2 * u + b) / c < (2 * v + b) / c := by
        apply div_lt_div_of_pos_right _ hc; linarith
      have := hG hlt
      linarith [hu.2.1]
    rcases lt_trichotomy w1 w2 with h | h | h
    · exact (key _ _ h1 h2 h).elim
    · exact h
    · exact (key _ _ h2 h1 h).elim

/-- The CDF with no mass on `[1, 2]`: uniform half-mass on `[0, 1]` and on `[2, 3]`. -/
noncomputable def entryBarrier_flatG (a : ℝ) : ℝ :=
  min (max a 0) 1 / 2 + min (max (a - 2) 0) 1 / 2

/-- Acemoglu, Exercise 23.13(1), MS p. 1092, as printed ("a continuous cumulative density
function"; uniqueness claimed): false. For the continuous CDF `entryBarrier_flatG`, flat at the
median on `[1, 2]`, with `c = 1`, `b = 0`, both `w = 1/2` and `w = 1` are equilibrium wages. -/
theorem exercise_23_13_1_printed_false :
    ¬ ∀ G : ℝ → ℝ, Continuous G → Monotone G → (∀ a ≤ 0, G a = 0) → (∀ a ≥ 3, G a = 1) →
      ∀ w1 w2, entryBarrier_IsEqm1 G 1 0 w1 → entryBarrier_IsEqm1 G 1 0 w2 → w1 = w2 := by
  intro h
  have hc : Continuous entryBarrier_flatG := by
    unfold entryBarrier_flatG
    fun_prop
  have hm : Monotone entryBarrier_flatG := by
    intro x y hxy
    unfold entryBarrier_flatG
    gcongr
  have h0 : ∀ a ≤ 0, entryBarrier_flatG a = 0 := by
    intro a ha
    unfold entryBarrier_flatG
    rw [max_eq_right ha, max_eq_right (by linarith)]
    norm_num
  have h3 : ∀ a ≥ 3, entryBarrier_flatG a = 1 := by
    intro a ha
    unfold entryBarrier_flatG
    rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
      min_eq_right (by linarith)]
    norm_num
  have e1 : entryBarrier_IsEqm1 entryBarrier_flatG 1 0 (1 / 2) := by
    refine ⟨by norm_num, ?_, fun _ => ?_⟩ <;> norm_num [entryBarrier_flatG]
  have e2 : entryBarrier_IsEqm1 entryBarrier_flatG 1 0 1 := by
    refine ⟨by norm_num, ?_, fun _ => ?_⟩ <;> norm_num [entryBarrier_flatG]
  have := h _ hc hm h0 h3 _ _ e1 e2
  norm_num at this

end OnePeriod

section TwoPeriods

/-- Exercise 23.13(2)–(3): second-period mass of entrepreneurs at wage `w`, when first-period
entrants are the agents with talent `≥ ā`, a fraction `ε` died and was replaced by newborns of
talent distribution `G`: surviving incumbents stay iff `a ≥ 2w/c`, surviving outsiders and
newborns enter iff `a ≥ (2w + b)/c`. -/
noncomputable def entryBarrier_E2 (G : ℝ → ℝ) (c b abar ε w : ℝ) : ℝ :=
  (1 - ε) * ((1 - G (max abar (2 * w / c))) + max 0 (G abar - G ((2 * w + b) / c))) +
    ε * (1 - G ((2 * w + b) / c))

/-- Second-period labour-market equilibrium. -/
def entryBarrier_IsEqm2 (G : ℝ → ℝ) (c b abar ε w : ℝ) : Prop :=
  0 ≤ w ∧ 2 * entryBarrier_E2 G c b abar ε w ≤ 1 ∧ (0 < w → 2 * entryBarrier_E2 G c b abar ε w = 1)

/-- The excess demand at the three kinds of wages, for `ε ∈ [0, 1)`, `G` strictly increasing,
`G(ā) = 1/2`. -/
theorem entryBarrier_E2_cases {G : ℝ → ℝ} {c b abar ε w : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (w < (c * abar - b) / 2 → 1 < 2 * entryBarrier_E2 G c b abar ε w) ∧
      (w ∈ Icc ((c * abar - b) / 2) (c * abar / 2) →
        2 * entryBarrier_E2 G c b abar ε w = 1 - ε + 2 * ε * (1 - G ((2 * w + b) / c))) ∧
      (c * abar / 2 < w → 2 * entryBarrier_E2 G c b abar ε w < 1) := by
  unfold entryBarrier_E2
  refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · have hx : (2 * w + b) / c < abar := by rw [div_lt_iff₀ hc]; linarith
    have hi : 2 * w / c ≤ abar := by rw [div_le_iff₀ hc]; linarith
    have hGx := hG hx
    rw [max_eq_left hi, max_eq_right (by linarith), hmed]
    nlinarith
  · have hx : abar ≤ (2 * w + b) / c := by rw [le_div_iff₀ hc]; linarith [hw.1]
    have hi : 2 * w / c ≤ abar := by rw [div_le_iff₀ hc]; linarith [hw.2]
    have hGx := hG.monotone hx
    rw [max_eq_left hi, max_eq_left (by linarith), hmed]
    ring
  · have hx : abar < (2 * w + b) / c := by rw [lt_div_iff₀ hc]; linarith
    have hi : abar < 2 * w / c := by rw [lt_div_iff₀ hc]; linarith
    have hGx := hG hx
    have hGi := hG hi
    rw [hmed] at hGx hGi
    rw [max_eq_right hi.le, max_eq_left (by linarith)]
    nlinarith

/-- Acemoglu, Exercise 23.13(2), MS p. 1092: without deaths the second-period equilibrium wages
are exactly the interval `[(cā − b)/2, cā/2]` (nondegenerate for `b > 0`): incumbents stay and
outsiders stay out for every wage in it. -/
theorem exercise_23_13_2 {G : ℝ → ℝ} {c b abar : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hpos : b < c * abar) (w : ℝ) :
    entryBarrier_IsEqm2 G c b abar 0 w ↔ w ∈ Icc ((c * abar - b) / 2) (c * abar / 2) := by
  obtain ⟨h1, h2, h3⟩ := entryBarrier_E2_cases (w := w) hc hb hG hmed le_rfl one_pos
  constructor
  · rintro ⟨hw0, hle, hfull⟩
    refine ⟨?_, ?_⟩
    · by_contra hn; push Not at hn; linarith [h1 hn]
    · by_contra hn; push Not at hn
      have := hfull (by linarith)
      linarith [h3 hn]
  · intro hw
    have := h2 hw
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at this
    exact ⟨by linarith [hw.1], by linarith, fun _ => this⟩

/-- Acemoglu, Exercise 23.13(2), MS p. 1092, first period: for a second-period wage `w₂` in the
equilibrium interval, the marginal first-period type `ā` (enter: `cā − w₁ − b + β·max(cā − w₂, w₂)`;
stay out: `w₁ + β·max(cā − w₂ − b, w₂)`) is indifferent iff
`w₁ = (cā − b + β(cā − 2w₂))/2`; this is strictly decreasing in `w₂`, so distinct second-period
equilibrium wages give distinct first-period wages. -/
theorem exercise_23_13_2_initial {c b abar β w2 w2' : ℝ} (hβ : 0 < β)
    (hw : w2 ∈ Icc ((c * abar - b) / 2) (c * abar / 2)) (hlt : w2 < w2') :
    (∀ w1, c * abar - w1 - b + β * max (c * abar - w2) w2 = w1 + β * max (c * abar - w2 - b) w2 ↔
      w1 = (c * abar - b + β * (c * abar - 2 * w2)) / 2) ∧
      (c * abar - b + β * (c * abar - 2 * w2')) / 2 <
        (c * abar - b + β * (c * abar - 2 * w2)) / 2 := by
  have m1 : max (c * abar - w2) w2 = c * abar - w2 := max_eq_left (by linarith [hw.2])
  have m2 : max (c * abar - w2 - b) w2 = w2 := max_eq_right (by linarith [hw.1])
  refine ⟨fun w1 => ?_, by nlinarith⟩
  rw [m1, m2]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 23.13(3), MS p. 1093: with deaths `ε ∈ (0, 1)` (newborns pay the entry
cost) the second-period equilibrium wage is unique: `(cā − b)/2`. -/
theorem exercise_23_13_3 {G : ℝ → ℝ} {c b abar ε : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hpos : b < c * abar) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (w : ℝ) : entryBarrier_IsEqm2 G c b abar ε w ↔ w = (c * abar - b) / 2 := by
  obtain ⟨h1, h2, h3⟩ := entryBarrier_E2_cases (w := w) hc hb hG hmed hε.1.le hε.2
  constructor
  · rintro ⟨hw0, hle, hfull⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · linarith [h1 hl]
    · have hf := hfull (by linarith)
      by_cases hw2 : w ≤ c * abar / 2
      · have e := h2 ⟨hg.le, hw2⟩
        have hx : abar < (2 * w + b) / c := by rw [lt_div_iff₀ hc]; linarith
        have := hG hx
        rw [hmed] at this
        nlinarith [hε.1]
      · push Not at hw2
        linarith [h3 hw2]
  · rintro rfl
    have e := h2 ⟨le_rfl, by linarith⟩
    have hx : (2 * ((c * abar - b) / 2) + b) / c = abar := by field_simp; ring
    rw [hx, hmed] at e
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩

/-- Acemoglu, Exercise 23.13(4), MS p. 1093: the limit `ε → 0` selects the lower end
`(cā − b)/2` of the interval of equilibrium wages at `ε = 0`; it is the only point at which the
equilibrium correspondence is lower hemicontinuous. -/
theorem exercise_23_13_4 {G : ℝ → ℝ} {c b abar : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hpos : b < c * abar) (w : ℝ) :
    sclerosis_IsLhcPoint (fun ε => {x | entryBarrier_IsEqm2 G c b abar ε x}) w ↔
      w = (c * abar - b) / 2 := by
  apply sclerosis_lhc_selection
  intro ε hε
  ext x
  exact exercise_23_13_3 hc hb hG hmed hpos hε x

end TwoPeriods

section FirmSize

/-- Acemoglu, Exercise 23.6(1), MS p. 1091: with firm size `l` unbounded, the maximal profit at
size `l` is `l(π − w)` (constant returns), so whenever `w < π` profits are unbounded and labour
demand is infinite: no equilibrium can have `w < π` for an active type. -/
theorem exercise_23_6_1 {α β τ w a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ha : 0 < a)
    (hτ : τ < 1) :
    (∀ l, 0 < l → sclerosis_profit α β τ w l a (sclerosis_kStar α β τ l a) =
      l * (elite_netRev α β a τ - w)) ∧
      (w < elite_netRev α β a τ → ∀ B, ∃ l, 0 < l ∧
        B < sclerosis_profit α β τ w l a (sclerosis_kStar α β τ l a)) := by
  have hl : ∀ l, 0 < l → sclerosis_profit α β τ w l a (sclerosis_kStar α β τ l a) =
      l * (elite_netRev α β a τ - w) := fun l hl => (equation_23_10 hα0 hα1 hβ ha hl hτ).1
  refine ⟨hl, fun hw B => ?_⟩
  have hd : 0 < elite_netRev α β a τ - w := by linarith
  refine ⟨max 1 (B / (elite_netRev α β a τ - w) + 1), by positivity, ?_⟩
  rw [hl _ (by positivity)]
  have h1 : B / (elite_netRev α β a τ - w) + 1 ≤ max 1 (B / (elite_netRev α β a τ - w) + 1) :=
    le_max_right _ _
  have h2 : B < (B / (elite_netRev α β a τ - w) + 1) * (elite_netRev α β a τ - w) := by
    rw [add_mul, div_mul_cancel₀ _ hd.ne']; linarith
  nlinarith

/-- Acemoglu, Exercise 23.6(3), MS p. 1091: with `l ∈ [L̲, L̄]`, `0 < L̲`, and the option not to
operate (profit 0), the best profit is `L̄ max(π − w, 0)`: an operating firm hires `L̄` when
`w < π`, and when `w > π` not operating is strictly better than any size. -/
theorem exercise_23_6_3 {Llow Lbar p w l : ℝ} (hlow : 0 < Llow) (hl : l ∈ Icc Llow Lbar) :
    l * (p - w) ≤ Lbar * max (p - w) 0 ∧ (w < p → l < Lbar → l * (p - w) < Lbar * (p - w)) ∧
      (p < w → l * (p - w) < 0) := by
  have hl0 : 0 < l := lt_of_lt_of_le hlow hl.1
  refine ⟨?_, fun h h' => mul_lt_mul_of_pos_right h' (by linarith),
    fun h => mul_neg_of_pos_of_neg hl0 (by linarith)⟩
  rcases le_total 0 (p - w) with h | h
  · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_right hl.2 h
  · rw [max_eq_right h, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos hl0.le h

end FirmSize

section Expropriation

/-- Acemoglu, Exercise 23.1(1), MS p. 1090 (partial): a group that keeps a share `s < 1` of its
output in expectation (taxed with some probability) chooses investment `I_s` maximising
`sAf(I) − I`; the first best `I*` maximises `Af(I) − I`. Then `I_s ≤ I*` and output is lower:
`f(I_s) ≤ f(I*)`. -/
theorem exercise_23_1_1_underinvest {f : ℝ → ℝ} {A s Is Istar : ℝ} (hA : 0 < A) (hs : s < 1)
    (hIs : s * A * f Istar - Istar ≤ s * A * f Is - Is)
    (hIstar : A * f Is - Is ≤ A * f Istar - Istar) (hs0 : 0 ≤ s) :
    f Is ≤ f Istar ∧ Is ≤ Istar := by
  have h1 : f Is ≤ f Istar := by
    by_contra hn
    push Not at hn
    nlinarith [mul_lt_mul_of_pos_left hn (mul_pos (by linarith : (0 : ℝ) < 1 - s) hA)]
  refine ⟨h1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hs0 hA.le)]

/-- Acemoglu, Exercise 23.1(1) (partial): output is strictly below the first best when `f` is
strictly increasing and differentiable at an interior first best `I* > 0` with `I_s ≥ 0` also
optimal (first-order conditions `Af'(I*) = 1`, and `sAf'(I*) = 1` if `I_s = I*`). -/
theorem exercise_23_1_1_strict {f : ℝ → ℝ} {A s Is Istar d : ℝ} (hA : 0 < A) (hs0 : 0 ≤ s)
    (hs : s < 1) (hf : StrictMono f) (hd : HasDerivAt f d Istar) (hpos : 0 < Istar)
    (hIs0 : 0 ≤ Is) (hIs : ∀ I, 0 ≤ I → s * A * f I - I ≤ s * A * f Is - Is)
    (hIstar : ∀ I, 0 ≤ I → A * f I - I ≤ A * f Istar - Istar) : f Is < f Istar := by
  have hle := (exercise_23_1_1_underinvest hA hs (hIs Istar hpos.le) (hIstar Is hIs0) hs0).1
  refine lt_of_le_of_ne hle fun heq => ?_
  have hI : Is = Istar := hf.injective heq
  have hloc : ∀ c : ℝ, (∀ I, 0 ≤ I → c * f I - I ≤ c * f Istar - Istar) → c * d - 1 = 0 := by
    intro c hc
    have hmax : IsLocalMax (fun I => c * f I - I) Istar := by
      filter_upwards [Ioi_mem_nhds hpos] with I hI using hc I (le_of_lt hI)
    have hD : HasDerivAt (fun I => c * f I - I) (c * d - 1) Istar :=
      (hd.const_mul c).sub (hasDerivAt_id Istar)
    exact hmax.hasDerivAt_eq_zero hD
  have e1 := hloc A hIstar
  have e2 := hloc (s * A) (fun I hI0 => by rw [← hI]; exact hIs I hI0)
  have : (1 - s) * (A * d) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- Acemoglu, Exercise 23.1(1), MS p. 1090: the group in power taxes the other group at the
highest feasible rate `τ` (hiding caps the tax): revenue `τ'Af(I)` with `Af(I) > 0` is strictly
increasing in `τ' ∈ [0, τ]`. -/
theorem exercise_23_1_1_tax {τ τ' Y : ℝ} (hY : 0 < Y) (hτ : τ' ∈ Icc 0 τ) (hne : τ' ≠ τ) :
    τ' * Y < τ * Y :=
  mul_lt_mul_of_pos_right (lt_of_le_of_ne hτ.2 hne) hY

/-- The asset law of motion of Exercise 23.1: `A₁(t) = A₁(t − 1) − e₁A₁(t − 1) + e₂A₂(t − 1)`. -/
def entryBarrier_assets (e1 e2 : ℕ → ℝ) (A0 : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => A0
  | t + 1 => ((entryBarrier_assets e1 e2 A0 t).1 - e1 (t + 1) * (entryBarrier_assets e1 e2 A0 t).1 +
      e2 (t + 1) * (entryBarrier_assets e1 e2 A0 t).2,
    (entryBarrier_assets e1 e2 A0 t).2 - e2 (t + 1) * (entryBarrier_assets e1 e2 A0 t).2 +
      e1 (t + 1) * (entryBarrier_assets e1 e2 A0 t).1)

/-- Acemoglu, Exercise 23.1(1), MS p. 1090: without expropriation the asset stocks stay at their
initial levels, so (with stationary Markov investment rules) output is constant over time. -/
theorem exercise_23_1_1_constant (A0 : ℝ × ℝ) (t : ℕ) :
    entryBarrier_assets (fun _ => 0) (fun _ => 0) A0 t = A0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [entryBarrier_assets, ih]

/-- Acemoglu, Exercise 23.1(2), MS p. 1090: expropriation only redistributes assets: the total
stock `A₁(t) + A₂(t)` is constant. -/
theorem exercise_23_1_2_conserved (e1 e2 : ℕ → ℝ) (A0 : ℝ × ℝ) (t : ℕ) :
    (entryBarrier_assets e1 e2 A0 t).1 + (entryBarrier_assets e1 e2 A0 t).2 = A0.1 + A0.2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [entryBarrier_assets]; linarith

end Expropriation

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# First thoughts on regime change (Acemoglu, §23.3.5)

Acemoglu, *Introduction to Modern Economic Growth*, §23.3.5, MS pp. 1054–1057, and Exercises
23.11(3) and 23.14 (MS pp. 1092–1093). The current elite may vote `d(t) = 1` to disband
oligarchy; democracy is then permanent.

* The regime law of motion `D(t) = 0` iff `d(t − n) = 0` for all `n ≥ 0`
  (`regimeDynamics_D`, `regimeDynamics_D_eq_zero_iff`, `regimeDynamics_D_eq_one_iff`,
  `regimeDynamics_D_succ`, `regimeDynamics_D_absorbing`).
* The elite vote (`regimeDynamics_democratise`): democracy wins iff a group of elite mass at least
  `1/2` strictly prefers it (ties at `μ = 1/2` go to the low-skill elite, as in the book's
  `μ(t̃) ≤ 1/2`).
* Proposition 23.8 / Exercises 23.11(3), 23.14: without (23.32) the society stays oligarchic for
  ever (`proposition_23_8_1`); with the corrected (23.32) and `M < 1/2` the first date
  `t̃ = min{t : μ(t) ≤ 1/2}` exists and the oligarchy disbands exactly at `t̃`
  (`proposition_23_8_2`, `regimeDynamics_ttilde_spec`). The threshold `β̄`
  (`regimeDynamics_betaBar`):
  for `β ≤ β̄` the current wage cost to a high-skill incumbent of admitting entrants exceeds any
  discounted gain from delaying democracy (`regimeDynamics_no_deviation`). As in the book, only
  the existence of `β̄` (with an explicit formula here) is shown; the full Markov perfect
  equilibrium with barrier deviations is not formalised (see the notes).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology Acemoglu.PoliticalEconomy

section RegimeDynamicsLaw

/-- Acemoglu, MS p. 1055: the regime, `D(t) = 1` (democracy) iff `d(t − n) = 1` for some `n ≥ 0`
(with `t − n ≥ 0`), and `D(t) = 0` (oligarchy) otherwise. -/
noncomputable def regimeDynamics_D (d : ℕ → Prop) (t : ℕ) : ℕ := by
  classical exact if ∃ n ≤ t, d n then 1 else 0

theorem regimeDynamics_D_eq_one_iff (d : ℕ → Prop) (t : ℕ) :
    regimeDynamics_D d t = 1 ↔ ∃ n ≤ t, d n := by
  unfold regimeDynamics_D
  split_ifs with h <;> simp [h]

theorem regimeDynamics_D_eq_zero_iff (d : ℕ → Prop) (t : ℕ) :
    regimeDynamics_D d t = 0 ↔ ∀ n ≤ t, ¬ d n := by
  unfold regimeDynamics_D
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨n, hn, hd⟩ := h
    exact ⟨n, hn, hd⟩
  · push Not at h
    simpa using h

/-- The recursive form `D(t + 1) = max{D(t), d(t + 1)}`. -/
theorem regimeDynamics_D_succ (d : ℕ → Prop) [DecidablePred d] (t : ℕ) :
    regimeDynamics_D d (t + 1) = max (regimeDynamics_D d t) (if d (t + 1) then 1 else 0) := by
  by_cases h : ∃ n ≤ t, d n
  · have h1 : regimeDynamics_D d (t + 1) = 1 :=
      (regimeDynamics_D_eq_one_iff d _).2 (by obtain ⟨n, hn, hd⟩ := h; exact ⟨n, by omega, hd⟩)
    rw [h1, (regimeDynamics_D_eq_one_iff d t).2 h]
    split_ifs <;> simp
  · have h0 : regimeDynamics_D d t = 0 := (regimeDynamics_D_eq_zero_iff d t).2 (by
      push Not at h; exact h)
    rw [h0]
    by_cases ht : d (t + 1)
    · simp only [ht, ↓reduceIte, (regimeDynamics_D_eq_one_iff d _).2 ⟨t + 1, le_rfl, ht⟩]; rfl
    · simp only [ht, ↓reduceIte]
      rw [(regimeDynamics_D_eq_zero_iff d _).2 (by
        intro n hn
        rcases Nat.lt_or_ge n (t + 1) with h' | h'
        · push Not at h; exact h n (by omega)
        · have : n = t + 1 := by omega
          subst this; exact ht)]
      rfl

/-- Democracy is absorbing: `D(t) = 1` implies `D(t + k) = 1`. -/
theorem regimeDynamics_D_absorbing (d : ℕ → Prop) {t : ℕ} (h : regimeDynamics_D d t = 1)
    (k : ℕ) : regimeDynamics_D d (t + k) = 1 := by
  rw [regimeDynamics_D_eq_one_iff] at *
  obtain ⟨n, hn, hd⟩ := h
  exact ⟨n, by omega, hd⟩

end RegimeDynamicsLaw

section RegimeDynamicsVote

/-- The elite vote over `d(t)` when a share `μ` of the elite is high skill: democracy is chosen iff
the high-skill elite (mass share `μ ≥ 1/2`) or the low-skill elite (`μ ≤ 1/2`) strictly prefers
the democratic value `W` to its oligarchic value. -/
def regimeDynamics_democratise (μ VH VL W : ℝ) : Prop :=
  (VH < W ∧ 1 / 2 ≤ μ) ∨ (VL < W ∧ μ ≤ 1 / 2)

/-- The first date of an oligarchic `μ` path with `μ(t) ≤ 1/2`, when it exists. -/
noncomputable def regimeDynamics_ttilde (σH σL μ0 : ℝ) : ℕ := by
  classical exact
    if h : ∃ t, oligDemoc_mu σH σL μ0 t ≤ 1 / 2 then Nat.find h else 0

/-- With `M < 1/2`, `t̃ = min{t : μ(t) ≤ 1/2}` exists: `μ(t̃) ≤ 1/2` and `μ(t) > 1/2` before;
if `μ(0) = 1`, `t̃ ≥ 1`. -/
theorem regimeDynamics_ttilde_spec {σH σL μ0 : ℝ} (hσH0 : 0 < σH) (hσH1 : σH < 1)
    (hσL0 : 0 < σL) (hσL1 : σL < 1) (hM : oligDemoc_M σH σL < 1 / 2) :
    oligDemoc_mu σH σL μ0 (regimeDynamics_ttilde σH σL μ0) ≤ 1 / 2 ∧
    ∀ t < regimeDynamics_ttilde σH σL μ0, 1 / 2 < oligDemoc_mu σH σL μ0 t := by
  classical
  have hev : ∃ t, oligDemoc_mu σH σL μ0 t ≤ 1 / 2 :=
    ((oligDemoc_mu_tendsto hσH0 hσH1 hσL0 hσL1).eventually (ge_mem_nhds hM)).exists
  have e : regimeDynamics_ttilde σH σL μ0 = Nat.find hev := by
    unfold regimeDynamics_ttilde; simp only [hev, ↓reduceDIte]
  rw [e]
  exact ⟨Nat.find_spec hev, fun t ht => not_le.1 (Nat.find_min hev ht)⟩

/-- Acemoglu, Proposition 23.8, first part, and Exercises 23.11(3), 23.14, MS p. 1056: if (23.32)
fails (`W^L ≤ Ṽ^L`), no elite group strictly prefers democracy (high-skill elites never do,
`oligDemoc_WD_lt_VH`), so `d(t) = 0` and `D(t) = 0` at every date along the Proposition 23.5
path. -/
theorem proposition_23_8_1 {α β σH σL AH AL Lbar τh μ0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hML : 1 < oligDemoc_M σH σL * Lbar) (hτh1 : τh < 1)
    (h : ¬ oligDemoc_eq2332 α β σH σL AH AL Lbar τh) :
    (∀ t, ¬ regimeDynamics_democratise (oligDemoc_mu σH σL μ0 t)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH)) ∧
    ∀ t, regimeDynamics_D (fun s => regimeDynamics_democratise (oligDemoc_mu σH σL μ0 s)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH)) t = 0 := by
  rw [← proposition_23_7_iff hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hτh1, not_lt] at h
  have hH := oligDemoc_WD_lt_VH hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hML hτh1
  have hno : ∀ t, ¬ regimeDynamics_democratise (oligDemoc_mu σH σL μ0 t)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH) := by
    intro t hd
    rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  exact ⟨hno, fun t => (regimeDynamics_D_eq_zero_iff _ t).2 fun n _ => hno n⟩

/-- Acemoglu, Proposition 23.8, second part (vote timing), and Exercises 23.11(3), 23.14,
MS p. 1056: if the corrected (23.32) holds (low-skill elites prefer democracy; the printed
(23.32) suffices, `proposition_23_7`), `M < 1/2`, and the high-skill elites keep the barrier
`b^E` (see `regimeDynamics_no_deviation`), then along the oligarchic path from `μ(0) = 1` the
elite votes `d(t) = 0` for `t < t̃` and `d(t̃) = 1`; the regime (with votes held only while the
society is oligarchic) is `D(t) = 0` for `t < t̃` and `D(t) = 1` for `t ≥ t̃`. -/
theorem proposition_23_8_2 {α β σH σL AH AL Lbar τh : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hML : 1 < oligDemoc_M σH σL * Lbar)
    (hτh1 : τh < 1) (h : oligDemoc_eq2332 α β σH σL AH AL Lbar τh)
    (hM : oligDemoc_M σH σL < 1 / 2) :
    1 ≤ regimeDynamics_ttilde σH σL 1 ∧
    (∀ t, t ≤ regimeDynamics_ttilde σH σL 1 →
      (regimeDynamics_democratise (oligDemoc_mu σH σL 1 t)
        (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
        (oligDemoc_WD α β τh AH) ↔ t = regimeDynamics_ttilde σH σL 1)) ∧
    ∀ t, regimeDynamics_D (fun s => s ≤ regimeDynamics_ttilde σH σL 1 ∧
      regimeDynamics_democratise (oligDemoc_mu σH σL 1 s)
        (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
        (oligDemoc_WD α β τh AH)) t = if t < regimeDynamics_ttilde σH σL 1 then 0 else 1 := by
  rw [← proposition_23_7_iff hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hτh1] at h
  have hH := oligDemoc_WD_lt_VH hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hML hτh1
  obtain ⟨hlast, hbefore⟩ := regimeDynamics_ttilde_spec (μ0 := 1) hσH0 hσH1 hσL0 hσL1 hM
  set tt := regimeDynamics_ttilde σH σL 1 with htt
  have h1 : 1 ≤ tt := by
    by_contra hc
    have h0 : tt = 0 := by omega
    rw [h0] at hlast
    simp only [oligDemoc_mu] at hlast
    linarith
  have hvote : ∀ t, t ≤ tt → (regimeDynamics_democratise (oligDemoc_mu σH σL 1 t)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH) ↔ t = tt) := by
    intro t ht
    constructor
    · intro hd
      by_contra hne
      have hlt : t < tt := lt_of_le_of_ne ht hne
      have := hbefore t hlt
      rcases hd with ⟨h2, _⟩ | ⟨_, h3⟩ <;> linarith
    · intro he
      rw [he]
      exact Or.inr ⟨h, hlast⟩
  refine ⟨h1, hvote, fun t => ?_⟩
  split_ifs with ht
  · rw [regimeDynamics_D_eq_zero_iff]
    rintro n hn ⟨hn', hd⟩
    have := (hvote n hn').1 hd
    omega
  · rw [regimeDynamics_D_eq_one_iff]
    exact ⟨tt, by omega, le_rfl, (hvote tt le_rfl).2 rfl⟩

end RegimeDynamicsVote

section RegimeDynamicsDeviation

/-- The discount-factor threshold of Proposition 23.8,
`β̄ = (L̄ − 1)A^L/(2[(L̄ − 1)A^L + L̄A^H])`. -/
noncomputable def regimeDynamics_betaBar (Lbar AH AL : ℝ) : ℝ :=
  (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) / 2

theorem regimeDynamics_betaBar_mem {Lbar AH AL : ℝ} (hAL : 0 < AL) (hAH : 0 < AH)
    (hL : 1 < Lbar) : regimeDynamics_betaBar Lbar AH AL ∈ Ioo (0 : ℝ) 1 := by
  unfold regimeDynamics_betaBar
  have h1 : 0 < (Lbar - 1) * AL := mul_pos (by linarith) hAL
  have h2 : 0 < Lbar * AH := mul_pos (by linarith) hAH
  have h3 : (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h4 : 0 < (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) := div_pos h1 (by linarith)
  constructor <;> linarith

/-- `Ṽ^H ≤ (1 − α)α⁻¹β^{α/(1−α)}A^H L̄/(1 − β)`: the value of staying a high-skill entrepreneur
for ever is at most that of producing with `A^H` for ever. -/
theorem regimeDynamics_VH_le {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hA : AL < AH)
    (hL : 0 < Lbar) :
    oligDemoc_VH α β σH σL AH AL Lbar ≤ oligDemoc_coef α β * AH * Lbar / (1 - β) := by
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have h1β : 0 < 1 - β := by linarith
  unfold oligDemoc_VH
  rw [show 1 / (1 - β) * (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) /
      (1 - β * (σH - σL)) * (oligDemoc_coef α β * Lbar)) =
      (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (1 - β * (σH - σL))) *
      (oligDemoc_coef α β * Lbar) / (1 - β) by ring,
    show oligDemoc_coef α β * AH * Lbar / (1 - β) = AH * (oligDemoc_coef α β * Lbar) / (1 - β)
      by ring]
  apply div_le_div_of_nonneg_right _ h1β.le
  apply mul_le_mul_of_nonneg_right _ (mul_pos hc hL).le
  rw [div_le_iff₀ hden]
  nlinarith [mul_pos (mul_pos hβ0 (show 0 < 1 - σH by linarith)) (sub_pos.2 hA)]

/-- Acemoglu, Proposition 23.8, MS p. 1056, the role of `β ≤ β̄`. To keep a high-skill majority a
high-skill incumbent would have to lower the barrier so that low-skill incumbents exit, which
needs a wage at least the low-skill incumbents' per-worker profit `π^L` (`w^L ≥ π^L`, (23.17));
on its `L̄ − 1` hired workers this costs at least `(L̄ − 1)π^L` now. The gain, delaying
democracy, accrues from next period and is at most `βṼ^H`. For `β ≤ β̄` the cost exceeds the
gain, whatever the other parameters. -/
theorem regimeDynamics_no_deviation {α β σH σL AH AL Lbar w G : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hL : 1 < Lbar) (hβ : β ≤ regimeDynamics_betaBar Lbar AH AL)
    (hw : elite_netRev α β AL 0 ≤ w) (hG : G ≤ β * oligDemoc_VH α β σH σL AH AL Lbar) :
    G < (Lbar - 1) * w := by
  have hAH : 0 < AH := hAL.trans hA
  have hb := regimeDynamics_betaBar_mem hAL hAH hL
  have hβ1 : β < 1 := hβ.trans_lt hb.2
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hVH := regimeDynamics_VH_le (σH := σH) (σL := σL) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hA
    (by linarith : (0 : ℝ) < Lbar)
  rw [oligDemoc_netRev_zero hα0 hα1 hβ0 hAL] at hw
  have h1β : 0 < 1 - β := by linarith
  -- `β L̄ A^H < (1 − β)(L̄ − 1)A^L`
  have hkey : β * (Lbar * AH) < (1 - β) * ((Lbar - 1) * AL) := by
    unfold regimeDynamics_betaBar at hβ
    have hS : 0 < (Lbar - 1) * AL + Lbar * AH := by
      have := mul_pos (show 0 < Lbar - 1 by linarith) hAL
      have := mul_pos (show 0 < Lbar by linarith) hAH
      linarith
    have hβ' : β * ((Lbar - 1) * AL + Lbar * AH) ≤ (Lbar - 1) * AL / 2 := by
      have := mul_le_mul_of_nonneg_right hβ hS.le
      rw [show (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) / 2 *
        ((Lbar - 1) * AL + Lbar * AH) = (Lbar - 1) * AL / 2 by field_simp] at this
      exact this
    have := mul_pos (show 0 < Lbar - 1 by linarith) hAL
    nlinarith
  have hGle : G ≤ β * (oligDemoc_coef α β * AH * Lbar / (1 - β)) :=
    hG.trans (mul_le_mul_of_nonneg_left hVH hβ0.le)
  have e : β * (oligDemoc_coef α β * AH * Lbar / (1 - β)) =
      oligDemoc_coef α β * (β * (Lbar * AH)) / (1 - β) := by ring
  rw [e, le_div_iff₀ h1β] at hGle
  have hw' : (Lbar - 1) * (oligDemoc_coef α β * AL) ≤ (Lbar - 1) * w :=
    mul_le_mul_of_nonneg_left hw (by linarith)
  have : G * (1 - β) < (Lbar - 1) * (oligDemoc_coef α β * AL) * (1 - β) := by
    nlinarith [mul_lt_mul_of_pos_left hkey hc]
  have h2 : G < (Lbar - 1) * (oligDemoc_coef α β * AL) := lt_of_mul_lt_mul_right this h1β.le
  linarith

end RegimeDynamicsDeviation

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# De jure and de facto power: the abstract framework of Section 23.4.3 (Acemoglu, pp. 1061–1063)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.4.3, MS pp. 1061–1063. The state
variables are political institutions `P(t) ∈ Pol` and the distribution of resources `W(t) ∈ Res`;
shocks `z(t) ∈ Shk`. Mappings: `ϕ : Pol × Shk → Jur` (de jure power),
`φ : Res × Shk → Fac` (de facto power),
`ι : Jur × Fac → Eco × Pol` (economic institutions today, political institutions tomorrow),
`ρ : Eco → Prf × Res` (performance today, resources tomorrow).

* One period of the diagram on MS p. 1063: `deJure_step`, `deJure_economicInstitutions`,
  `deJure_performance`; the induced path `deJure_path` (`deJure_path_succ`).
* `(P, W)` is a Markov state: the future depends on the past only through the current
  `(P(t), W(t))` and future shocks (`deJure_path_markov`).
* If the political system is self-perpetuating whatever the balance of power, `P(t)` is
  constant (`deJure_persistence`).
* If de facto power is irrelevant for `ι` (only de jure power matters), political institutions
  evolve independently of the distribution of resources (`deJure_politics_autonomous`): the
  framework needs de facto power for resources to feed back into political change.
-/

namespace Acemoglu.PoliticalInstitutions

section Framework

variable {Pol Res Shk Jur Fac Eco Prf : Type*}

/-- Acemoglu, MS p. 1062: economic institutions at `t`,
`R(t) = ι(ϕ(P(t), z(t)), φ(W(t), z(t)))₁`. -/
def deJure_economicInstitutions (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac)
    (ι : Jur → Fac → Eco × Pol)
    (s : Pol × Res) (z : Shk) : Eco :=
  (ι (ϕ s.1 z) (φ s.2 z)).1

/-- Acemoglu, MS p. 1063: economic performance at `t`, `Y(t) = ρ(R(t))₁`. -/
def deJure_performance (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (s : Pol × Res) (z : Shk) : Prf :=
  (ρ (deJure_economicInstitutions ϕ φ ι s z)).1

/-- Acemoglu, MS pp. 1062–1063: the state next period,
`(P(t + 1), W(t + 1)) = (ι(J(t), F(t))₂, ρ(R(t))₂)`. -/
def deJure_step (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res)
    (s : Pol × Res) (z : Shk) : Pol × Res :=
  ((ι (ϕ s.1 z) (φ s.2 z)).2, (ρ (deJure_economicInstitutions ϕ φ ι s z)).2)

/-- The path of the state variables from `s₀` under the shock sequence `z`. -/
def deJure_path (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res)
    (s₀ : Pol × Res) (z : ℕ → Shk) : ℕ → Pol × Res
  | 0 => s₀
  | n + 1 => deJure_step ϕ φ ι ρ (deJure_path ϕ φ ι ρ s₀ z n) (z n)

theorem deJure_path_succ (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (s₀ : Pol × Res) (z : ℕ → Shk) (n : ℕ) :
    deJure_path ϕ φ ι ρ s₀ z (n + 1) = deJure_step ϕ φ ι ρ (deJure_path ϕ φ ι ρ s₀ z n) (z n) :=
  rfl

/-- `(P(t), W(t))` are the Markov state variables of the framework (MS p. 1062): the path from
date `n` on is the path started at `(P(n), W(n))` with the shifted shocks. -/
theorem deJure_path_markov (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (s₀ : Pol × Res) (z : ℕ → Shk) (n k : ℕ) :
    deJure_path ϕ φ ι ρ s₀ z (n + k) =
      deJure_path ϕ φ ι ρ (deJure_path ϕ φ ι ρ s₀ z n) (fun j => z (n + j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, deJure_path_succ, ih, deJure_path_succ]

/-- If whoever holds power always reproduces the current political institutions, they never
change: `P(t) = P(0)` for all `t` (persistence of political institutions). -/
theorem deJure_persistence (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (hself : ∀ p w z, (ι (ϕ p z) (φ w z)).2 = p) (s₀ : Pol × Res)
    (z : ℕ → Shk)
    (n : ℕ) : (deJure_path ϕ φ ι ρ s₀ z n).1 = s₀.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [deJure_path_succ]; simp only [deJure_step]; rw [hself, ih]

/-- If de facto power plays no role in `ι` (`ι j F = g j`), political institutions follow the
autonomous recursion `P(t + 1) = g(ϕ(P(t), z(t)))₂`, whatever the distribution of resources:
two economies with the same initial institutions and shocks have the same political path. -/
theorem deJure_politics_autonomous (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac)
    (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (g : Jur → Eco × Pol) (hg : ∀ j F, ι j F = g j) (s₀ s₀' : Pol × Res)
    (h₀ : s₀.1 = s₀'.1) (z : ℕ → Shk) (n : ℕ) :
    (deJure_path ϕ φ ι ρ s₀ z n).1 = (deJure_path ϕ φ ι ρ s₀' z n).1 := by
  induction n with
  | zero => exact h₀
  | succ n ih => simp only [deJure_path_succ, deJure_step, hg]; rw [ih]

end Framework

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# De jure and de facto power: the model of Section 23.5.1 (Acemoglu, pp. 1069–1076)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1 (the Acemoglu–Robinson
"persistence of power" model), MS pp. 1069–1076: primitives, factor prices, power
probabilities, Bellman objectives and first-order conditions.

* Factor prices (23.34)–(23.39): `deFacto_wc`, `deFacto_Rc`, `deFacto_we`, `deFacto_Re`,
  `equation_23_38`, `equation_23_39`.
* The economy `PersistenceEconomy` (distribution `F` with density `f`, technologies of de facto
  power `φ^E_s, φ^C_s`, de jure bonus `η`, group sizes `M, L`, discount factor `β`, factor
  prices `R^e, R^c, w^e, w^c`).
* Power indices (23.42)–(23.43), (23.47): `deFacto_eliteIndexN`, `deFacto_eliteIndexD`,
  `deFacto_citizenIndexN`, `deFacto_citizenIndexD`; at the symmetric point they coincide
  (`deFacto_eliteIndexN_self`, …), which gives (23.53).
* One-period objective of (23.44), (23.46), (23.49), (23.51): `deFacto_stagePayoff`.
* Symmetric MPE (p. 1076), with best responses as *global* maximisers over `θ_i ≥ 0`
  (one-stage deviation form of (23.44)–(23.52)): `IsSymmetricMPEWith`, `IsSymmetricMPE`.
* First-order conditions (23.45), (23.48), (23.50), (23.52) as derivatives:
  `equation_23_45`, `equation_23_48`; necessary conditions at a maximum
  (`deFacto_deriv_nonpos_of_max`, `deFacto_deriv_eq_zero_of_max`); the "second-order"
  requirement as membership in the decreasing branch of `f` (`deFacto_on_decreasing_branch`).
* Sufficiency (correction to the FOC + local SOC definition of `Γ^E`, `Γ^C`): an elite
  FOC point is a global best response when the marginal benefit is above one on the whole
  path from `θ_i = 0` to it and below one after it (`deFacto_elite_global_max`); a citizen
  never gains by investing when `φ^C · (Lipschitz bound of F) · (Δw + βΔV^C) ≤ 1`
  (`deFacto_citizen_global_max`).
* Value differences in a two-state Markov chain: `deFacto_value_diff`.
* A concrete distribution satisfying all the shape assumptions (the logistic):
  `deFacto_logisticF`, `deFacto_logisticDensity`, `deFacto_logistic_shape`,
  `deFacto_logistic_lipschitz`.
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology

section FactorPrices

/-- Acemoglu, (23.34), MS p. 1070: competitive wage `w^c = A`. -/
def deFacto_wc (A : ℝ) : ℝ := A

/-- Acemoglu, (23.35), MS p. 1070: elite return under competitive institutions `R^c = 0`. -/
def deFacto_Rc : ℝ := 0

/-- Acemoglu, (23.36), MS p. 1070: wage under labour repression `w^e = λ(1 − δ)A`. -/
def deFacto_we (lam δ A : ℝ) : ℝ := lam * (1 - δ) * A

/-- Acemoglu, (23.37), MS p. 1070: elite return under labour repression
`R^e = (1 − λ)(1 − δ)AL/M`. -/
noncomputable def deFacto_Re (lam δ A L M : ℝ) : ℝ := (1 - lam) * (1 - δ) * A * L / M

/-- Acemoglu, (23.38), MS p. 1071: `ΔR = R^e − R^c = (1 − λ)(1 − δ)AL/M > 0`. -/
theorem equation_23_38 {lam δ A L M : ℝ} (hlam : lam < 1) (hδ : δ < 1) (hA : 0 < A)
    (hL : 0 < L) (hM : 0 < M) :
    deFacto_Re lam δ A L M - deFacto_Rc = (1 - lam) * (1 - δ) * A * L / M ∧
      0 < deFacto_Re lam δ A L M - deFacto_Rc := by
  refine ⟨by unfold deFacto_Re deFacto_Rc; ring, ?_⟩
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 0 < 1 - δ := by linarith
  simp only [deFacto_Re, deFacto_Rc, sub_zero]
  positivity

/-- Acemoglu, (23.39), MS p. 1071: `Δw = w^c − w^e = (1 − λ(1 − δ))A > 0` (for `λ < 1`,
`δ ∈ [0, 1)`, `A > 0`; the book only needs `λ(1 − δ) < 1`). -/
theorem equation_23_39 {lam δ A : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1) (hδ0 : 0 ≤ δ)
    (hA : 0 < A) :
    deFacto_wc A - deFacto_we lam δ A = (1 - lam * (1 - δ)) * A ∧
      0 < deFacto_wc A - deFacto_we lam δ A := by
  refine ⟨by simp only [deFacto_wc, deFacto_we]; ring, ?_⟩
  have : lam * (1 - δ) < 1 := by nlinarith
  simp only [deFacto_wc, deFacto_we]
  nlinarith

end FactorPrices

section Model

/-- Acemoglu, Section 23.5.1, MS pp. 1069–1072: the persistence-of-power economy. `F` is the
distribution of the citizens' collective-action shock `ω` with density `f`; `φEN, φED`
(`φCN, φCD`) are the elite's (citizens') technologies of de facto power in nondemocracy and
democracy ((23.40)–(23.41)); `η` is the citizens' de jure advantage in democracy; `M` elites,
`L` citizens; `β` the discount factor; `Re, Rc, we, wc` the factor prices (23.34)–(23.37). -/
structure PersistenceEconomy where
  F : ℝ → ℝ
  f : ℝ → ℝ
  φEN : ℝ
  φED : ℝ
  φCN : ℝ
  φCD : ℝ
  η : ℝ
  M : ℝ
  L : ℝ
  β : ℝ
  Re : ℝ
  Rc : ℝ
  we : ℝ
  wc : ℝ

/-- Acemoglu, (23.42)–(23.43), MS pp. 1073–1074, state `N`: the elite hold power iff
`ω ≤ φ^E_N((M − 1)θ^E_N + θ_i) − φ^C_N L θ^C_N`; this is the right-hand side when elite `i`
invests `t`. -/
def deFacto_eliteIndexN (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φEN * ((E.M - 1) * θE + t) - E.φCN * E.L * θC

/-- Acemoglu, (23.43), MS p. 1074, state `D` (citizens' de jure bonus `η`). -/
def deFacto_eliteIndexD (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φED * ((E.M - 1) * θE + t) - E.φCD * E.L * θC - E.η

/-- Acemoglu, (23.47), MS p. 1075, state `N`: the index when citizen `i` invests `t`. -/
def deFacto_citizenIndexN (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φEN * E.M * θE - E.φCN * ((E.L - 1) * θC + t)

/-- Acemoglu, (23.47), MS p. 1075, state `D`. -/
def deFacto_citizenIndexD (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φED * E.M * θE - E.φCD * ((E.L - 1) * θC + t) - E.η

theorem deFacto_eliteIndexN_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_eliteIndexN E θE θC θE = E.φEN * E.M * θE - E.φCN * E.L * θC := by
  unfold deFacto_eliteIndexN; ring

theorem deFacto_eliteIndexD_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_eliteIndexD E θE θC θE = E.φED * E.M * θE - E.φCD * E.L * θC - E.η := by
  unfold deFacto_eliteIndexD; ring

theorem deFacto_citizenIndexN_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_citizenIndexN E θE θC θC = E.φEN * E.M * θE - E.φCN * E.L * θC := by
  unfold deFacto_citizenIndexN; ring

theorem deFacto_citizenIndexD_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_citizenIndexD E θE θC θC = E.φED * E.M * θE - E.φCD * E.L * θC - E.η := by
  unfold deFacto_citizenIndexD; ring

/-- The one-period objective inside the maximisations (23.44), (23.46), (23.49), (23.51),
MS pp. 1074–1076: cost `t`, payoff `hi` with probability `F x` (the elite keep power) and
`lo` otherwise. -/
def deFacto_stagePayoff (F : ℝ → ℝ) (x t hi lo : ℝ) : ℝ := -t + F x * hi + (1 - F x) * lo

theorem deFacto_stagePayoff_eq (F : ℝ → ℝ) (x t hi lo : ℝ) :
    deFacto_stagePayoff F x t hi lo = lo - t + F x * (hi - lo) := by
  unfold deFacto_stagePayoff; ring

/-- Acemoglu, Section 23.5.1, MS pp. 1073–1076: a symmetric Markov perfect equilibrium with
values `VN, VD` (elite) and `UN, UD` (citizens). Each investment level is a best response
over all `θ_i ≥ 0` given the continuation values (the one-stage deviation form of
(23.44), (23.46), (23.49), (23.51)); after power is decided, `I(e) = e`, `s'(e) = N`,
`I(c) = c`, `s'(c) = D` are built in. Unlike the book's sets `Γ^E`, `Γ^C` (FOC plus strict
local SOC, footnote 6) this requires *global* optimality. -/
def IsSymmetricMPEWith (E : PersistenceEconomy) (θEN θED θCN θCD VN VD UN UD : ℝ) : Prop :=
  0 ≤ θEN ∧ 0 ≤ θED ∧ 0 ≤ θCN ∧ 0 ≤ θCD ∧
  VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E θEN θCN θEN) θEN
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ∧
  VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E θED θCD θED) θED
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ∧
  UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E θEN θCN θCN) θCN
      (E.we + E.β * UN) (E.wc + E.β * UD) ∧
  UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E θED θCD θCD) θCD
      (E.we + E.β * UN) (E.wc + E.β * UD) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexN E θEN θCN t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VN) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexD E θED θCD t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VD) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_citizenIndexN E θEN θCN t) t
      (E.we + E.β * UN) (E.wc + E.β * UD) ≤ UN) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_citizenIndexD E θED θCD t) t
      (E.we + E.β * UN) (E.wc + E.β * UD) ≤ UD)

/-- Acemoglu, Section 23.5.1, MS p. 1076: symmetric MPE (some equilibrium values exist). -/
def IsSymmetricMPE (E : PersistenceEconomy) (θEN θED θCN θCD : ℝ) : Prop :=
  ∃ VN VD UN UD, IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD

/-- The shape assumptions on `F` of Section 23.5.1, MS p. 1072, on the support `(ωlo, ∞)`:
`F' = f`, `f > 0`, `0 < F < 1`, `f` continuous, single peaked at `ωs` (strictly increasing
on `(ωlo, ωs]`, strictly decreasing on `[ωs, ∞)`), `f → 0` at infinity. -/
def deFacto_ShapeAssumptions (F f : ℝ → ℝ) (ωlo ωs : ℝ) : Prop :=
  (∀ x, ωlo < x → HasDerivAt F (f x) x) ∧ (∀ x, ωlo < x → 0 < f x) ∧
  (∀ x, ωlo < x → 0 < F x ∧ F x < 1) ∧ ContinuousOn f (Ioi ωlo) ∧
  StrictMonoOn f (Ioc ωlo ωs) ∧ StrictAntiOn f (Ici ωs) ∧ Tendsto f atTop (𝓝 0)

end Model

section Calculus

/-- Derivative of the one-period objective when the power index is affine in own investment:
`d/dt [−t + F(a + c t)·hi + (1 − F(a + c t))·lo] = −1 + c f(a + c t)(hi − lo)`. -/
theorem deFacto_hasDerivAt_payoff {F f : ℝ → ℝ} {x : ℝ → ℝ} {a c hi lo t : ℝ}
    (hx : ∀ s, x s = a + c * s) (hF : HasDerivAt F (f (x t)) (x t)) :
    HasDerivAt (fun s => deFacto_stagePayoff F (x s) s hi lo)
      (-1 + c * f (x t) * (hi - lo)) t := by
  have hxfun : x = fun s => a + c * s := funext hx
  have hlin : HasDerivAt (fun s => a + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have hF' : HasDerivAt F (f (a + c * t)) (a + c * t) := by rw [← hx t]; exact hF
  have hcomp : HasDerivAt (fun s => F (a + c * s)) (f (a + c * t) * c) t := hF'.comp t hlin
  have h := ((hcomp.mul_const (hi - lo)).const_add (lo)).sub (hasDerivAt_id t)
  have heq : (fun s => deFacto_stagePayoff F (x s) s hi lo) =
      fun s => lo + F (a + c * s) * (hi - lo) - id s := by
    funext s; rw [deFacto_stagePayoff_eq, hx s]; simp only [id]; ring
  rw [heq, hx t]
  convert h using 1
  ring

/-- Acemoglu, (23.45), MS p. 1074: the derivative of elite `i`'s objective in (23.44) is
`−1 + φ^E_N f[φ^E_N((M − 1)θ^E_N + θ_i) − φ^C_N Lθ^C_N](ΔR + βΔV^E)`. -/
theorem equation_23_45 (E : PersistenceEconomy) (θE θC VN VD t : ℝ)
    (hF : HasDerivAt E.F (E.f (deFacto_eliteIndexN E θE θC t)) (deFacto_eliteIndexN E θE θC t)) :
    HasDerivAt (fun s => deFacto_stagePayoff E.F (deFacto_eliteIndexN E θE θC s) s
        (E.Re + E.β * VN) (E.Rc + E.β * VD))
      (-1 + E.φEN * E.f (deFacto_eliteIndexN E θE θC t) * ((E.Re - E.Rc) + E.β * (VN - VD)))
      t := by
  have h := deFacto_hasDerivAt_payoff (F := E.F) (f := E.f) (hi := E.Re + E.β * VN)
    (lo := E.Rc + E.β * VD) (a := E.φEN * ((E.M - 1) * θE) - E.φCN * E.L * θC) (c := E.φEN)
    (x := deFacto_eliteIndexN E θE θC) (fun s => by unfold deFacto_eliteIndexN; ring) hF
  convert h using 1
  ring

/-- Acemoglu, (23.48), MS p. 1075: the derivative of citizen `i`'s objective in (23.46) is
`−1 + φ^C_N f[φ^E_N Mθ^E_N − φ^C_N((L − 1)θ^C_N + θ_i)](Δw + βΔV^C)` with
`ΔV^C = V^C(D) − V^C(N)` (printed `V^C(D) − V^C(E)`, a misprint). -/
theorem equation_23_48 (E : PersistenceEconomy) (θE θC UN UD t : ℝ)
    (hF : HasDerivAt E.F (E.f (deFacto_citizenIndexN E θE θC t))
      (deFacto_citizenIndexN E θE θC t)) :
    HasDerivAt (fun s => deFacto_stagePayoff E.F (deFacto_citizenIndexN E θE θC s) s
        (E.we + E.β * UN) (E.wc + E.β * UD))
      (-1 + E.φCN * E.f (deFacto_citizenIndexN E θE θC t) *
        ((E.wc - E.we) + E.β * (UD - UN))) t := by
  have h := deFacto_hasDerivAt_payoff (F := E.F) (f := E.f) (hi := E.we + E.β * UN)
    (lo := E.wc + E.β * UD) (a := E.φEN * E.M * θE - E.φCN * ((E.L - 1) * θC)) (c := -E.φCN)
    (x := deFacto_citizenIndexN E θE θC) (fun s => by unfold deFacto_citizenIndexN; ring) hF
  convert h using 1
  ring

/-- Necessary condition at a maximum over `[0, ∞)`: the derivative is `≤ 0` (complementary
slackness form of (23.45), (23.48), (23.50), (23.52)). -/
theorem deFacto_deriv_nonpos_of_max {g : ℝ → ℝ} {g' t0 : ℝ} (ht0 : 0 ≤ t0)
    (hmax : ∀ t, 0 ≤ t → g t ≤ g t0) (hg : HasDerivAt g g' t0) : g' ≤ 0 := by
  have hloc : IsLocalMaxOn g (Ici 0) t0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => hmax t ht)
  have hy : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) t0 := by
    apply mem_posTangentConeAt_of_segment_subset
    intro z hz
    rw [segment_eq_Icc (by linarith)] at hz
    exact le_trans ht0 hz.1
  have := hloc.hasFDerivWithinAt_nonpos hg.hasFDerivAt.hasFDerivWithinAt hy
  simpa using this

/-- Necessary condition at an interior maximum: the derivative vanishes. -/
theorem deFacto_deriv_eq_zero_of_max {g : ℝ → ℝ} {g' t0 : ℝ} (ht0 : 0 < t0)
    (hmax : ∀ t, 0 ≤ t → g t ≤ g t0) (hg : HasDerivAt g g' t0) : g' = 0 := by
  have hloc : IsLocalMax g t0 :=
    Filter.eventually_of_mem (Ici_mem_nhds ht0) (fun t ht => hmax t ht)
  exact hloc.hasDerivAt_eq_zero hg

/-- Quasi-concavity of a single-peaked density: on `[y₁, y₂] ⊆ (ωlo, ∞)`,
`f ≥ min (f y₁) (f y₂)`. -/
theorem deFacto_singlePeaked_ge_min {f : ℝ → ℝ} {ωlo ωs y₁ y₂ y : ℝ}
    (hmono : StrictMonoOn f (Ioc ωlo ωs)) (hanti : StrictAntiOn f (Ici ωs))
    (h₁ : ωlo < y₁) (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) : min (f y₁) (f y₂) ≤ f y := by
  rcases le_total y ωs with h | h
  · exact le_trans (min_le_left _ _)
      (hmono.monotoneOn ⟨h₁, le_trans hy₁ h⟩ ⟨lt_of_lt_of_le h₁ hy₁, h⟩ hy₁)
  · exact le_trans (min_le_right _ _)
      (hanti.antitoneOn (mem_Ici.2 h) (mem_Ici.2 (le_trans h hy₂)) hy₂)

/-- Sufficiency for the elite (correction to footnote 6, MS p. 1075): if the marginal benefit
`c f(y) B` is at least one on the whole path of indices from `θ_i = 0` to the candidate and at
most one beyond it, the candidate is a global best response over `θ_i ≥ 0`. -/
theorem deFacto_elite_global_max {F f : ℝ → ℝ} {x : ℝ → ℝ} {a c B t0 hi lo : ℝ}
    (hx : ∀ t, x t = a + c * t) (hc : 0 < c) (hB : hi - lo = B) (ht0 : 0 ≤ t0)
    (hF : ∀ y, a ≤ y → HasDerivAt F (f y) y)
    (hlow : ∀ y, a ≤ y → y ≤ x t0 → 1 ≤ c * f y * B)
    (hhigh : ∀ y, x t0 ≤ y → c * f y * B ≤ 1) :
    ∀ t, 0 ≤ t → deFacto_stagePayoff F (x t) t hi lo ≤ deFacto_stagePayoff F (x t0) t0 hi lo := by
  set g := fun s => deFacto_stagePayoff F (x s) s hi lo with hg
  have hxa : ∀ s, 0 ≤ s → a ≤ x s := fun s hs => by rw [hx s]; nlinarith
  have hder : ∀ s, 0 ≤ s → HasDerivAt g (-1 + c * f (x s) * B) s := fun s hs => by
    have := deFacto_hasDerivAt_payoff (hi := hi) (lo := lo) hx (hF _ (hxa s hs))
    rw [hB] at this; exact this
  have hcont : ContinuousOn g (Ici 0) := fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Icc 0 t0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t0)
      (hcont.mono Icc_subset_Ici_self)
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs.1.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : x s ≤ x t0 := by rw [hx s, hx t0]; nlinarith [hs.2]
      linarith [hlow (x s) (hxa s hs.1.le) h1]
  have hanti : AntitoneOn g (Ici t0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t0)
      (hcont.mono (Ici_subset_Ici.2 ht0))
    · intro s hs
      rw [interior_Ici] at hs
      exact (hder s (le_trans ht0 (le_of_lt hs))).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have h1 : x t0 ≤ x s := by rw [hx s, hx t0]; nlinarith [mem_Ioi.1 hs]
      linarith [hhigh (x s) h1]
  intro t ht
  rcases le_total t t0 with h | h
  · exact hmono ⟨ht, h⟩ ⟨ht0, le_refl _⟩ h
  · exact hanti (mem_Ici.2 (le_refl _)) (mem_Ici.2 h) h

/-- Sufficiency for a citizen at `θ_i = 0`: if `F` grows at most at rate `fbar` and
`c · fbar · B ≤ 1` (with `B = lo − hi = Δw + βΔV^C ≥ 0`), investing never pays. This replaces
the local condition behind Proposition 23.9 by a global one. -/
theorem deFacto_citizen_global_max {F : ℝ → ℝ} {x : ℝ → ℝ} {x0 c B fbar hi lo : ℝ}
    (hx : ∀ t, x t = x0 - c * t) (hc : 0 ≤ c) (hB : lo - hi = B) (hB0 : 0 ≤ B)
    (hlip : ∀ y z, z ≤ y → F y - F z ≤ fbar * (y - z)) (hbound : c * fbar * B ≤ 1) :
    ∀ t, 0 ≤ t → deFacto_stagePayoff F (x t) t hi lo ≤ deFacto_stagePayoff F (x 0) 0 hi lo := by
  intro t ht
  rw [deFacto_stagePayoff_eq, deFacto_stagePayoff_eq, hx t, hx 0]
  have hl := hlip x0 (x0 - c * t) (by nlinarith)
  have h1 : (F x0 - F (x0 - c * t)) * B ≤ fbar * (x0 - (x0 - c * t)) * B :=
    mul_le_mul_of_nonneg_right hl hB0
  have h2 : fbar * (x0 - (x0 - c * t)) * B = t * (c * fbar * B) := by ring
  have h3 : t * (c * fbar * B) ≤ t := by nlinarith
  have h4 : hi - lo = -B := by linarith
  rw [h4]
  simp only [mul_zero, sub_zero]
  nlinarith

/-- Necessity of the decreasing branch (the content of the book's second-order condition): at
an interior global best response the index lies weakly above the mode `ωs` of `f`. -/
theorem deFacto_on_decreasing_branch {F f : ℝ → ℝ} {x : ℝ → ℝ} {a c B t0 hi lo ωlo ωs : ℝ}
    (hx : ∀ t, x t = a + c * t) (hc : 0 < c) (hB : hi - lo = B) (hB0 : 0 < B) (ht0 : 0 ≤ t0)
    (hmax : ∀ t, 0 ≤ t → deFacto_stagePayoff F (x t) t hi lo ≤
      deFacto_stagePayoff F (x t0) t0 hi lo)
    (hF : ∀ y, ωlo < y → HasDerivAt F (f y) y) (hxt0 : ωlo < x t0)
    (hfoc : c * f (x t0) * B = 1) (hmono : StrictMonoOn f (Ioc ωlo ωs)) : ωs ≤ x t0 := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set t1 := t0 + (ωs - x t0) / c with ht1
  have hd : 0 < (ωs - x t0) / c := div_pos (by linarith) hc
  have ht01 : t0 < t1 := by linarith
  have hxt1 : x t1 = ωs := by
    have h := hx t0
    rw [hx t1, ht1, mul_add, mul_div_cancel₀ _ hc.ne']; linarith
  set g := fun s => deFacto_stagePayoff F (x s) s hi lo
  have hxin : ∀ s, t0 ≤ s → s ≤ t1 → x t0 ≤ x s ∧ x s ≤ ωs := fun s h1 h2 => by
    constructor
    · rw [hx s, hx t0]; nlinarith
    · rw [← hxt1, hx s, hx t1]; nlinarith
  have hder : ∀ s, t0 ≤ s → s ≤ t1 → HasDerivAt g (-1 + c * f (x s) * B) s := fun s h1 h2 => by
    have := deFacto_hasDerivAt_payoff (hi := hi) (lo := lo) hx
      (hF _ (lt_of_lt_of_le hxt0 (hxin s h1 h2).1))
    rw [hB] at this; exact this
  have hsm : StrictMonoOn g (Icc t0 t1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t0 t1)
    · exact fun s hs => (hder s hs.1 hs.2).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs.1.le hs.2.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hlt' : x t0 < x s := by rw [hx s, hx t0]; nlinarith [hs.1]
      have hle : x s ≤ ωs := (hxin s hs.1.le hs.2.le).2
      have hfs : f (x t0) < f (x s) := hmono ⟨hxt0, hlt.le⟩ ⟨lt_trans hxt0 hlt', hle⟩ hlt'
      have : c * f (x t0) * B < c * f (x s) * B := by
        have := mul_lt_mul_of_pos_left hfs hc
        exact mul_lt_mul_of_pos_right this hB0
      linarith
  have := hsm ⟨le_refl _, ht01.le⟩ ⟨ht01.le, le_refl _⟩ ht01
  have h2 := hmax t1 (by linarith)
  exact absurd h2 (not_le.2 this)

/-- Value differences in the two-state chain: if `V_s = lo − θ_s + p_s B` with
`B = hi − lo`, then `ΔV = V_N − V_D = θ_D − θ_N + (p_N − p_D) B`. -/
theorem deFacto_value_diff {F : ℝ → ℝ} {xN xD θN θD hi lo VN VD : ℝ}
    (hVN : VN = deFacto_stagePayoff F xN θN hi lo)
    (hVD : VD = deFacto_stagePayoff F xD θD hi lo) :
    VN - VD = θD - θN + (F xN - F xD) * (hi - lo) := by
  rw [hVN, hVD, deFacto_stagePayoff_eq, deFacto_stagePayoff_eq]; ring

end Calculus

section Logistic

/-- The logistic distribution `F(x) = 1/(1 + e^{−x})`: a concrete `F` satisfying the shape
assumptions of MS p. 1072 (with any `ωlo`, mode `0`). -/
noncomputable def deFacto_logisticF (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- Its density `f(x) = 1/(e^x + 2 + e^{−x})`. -/
noncomputable def deFacto_logisticDensity (x : ℝ) : ℝ := 1 / (Real.exp x + 2 + Real.exp (-x))

theorem deFacto_logistic_hasDerivAt (x : ℝ) :
    HasDerivAt deFacto_logisticF (deFacto_logisticDensity x) x := by
  have h1 : HasDerivAt (fun y => 1 + Real.exp (-y)) (-Real.exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_add 1
    simpa using this
  have hpos : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h2 := h1.inv hpos
  have heq : (fun y => 1 + Real.exp (-y))⁻¹ = deFacto_logisticF := by
    funext y; simp [deFacto_logisticF]
  rw [heq] at h2
  convert h2 using 1
  unfold deFacto_logisticDensity
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos2 : Real.exp x + 2 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  nlinarith [hx]

theorem deFacto_logisticDensity_pos (x : ℝ) : 0 < deFacto_logisticDensity x := by
  unfold deFacto_logisticDensity; positivity

theorem deFacto_logisticDensity_eq_cosh (x : ℝ) :
    deFacto_logisticDensity x = 1 / (2 * Real.cosh x + 2) := by
  unfold deFacto_logisticDensity; rw [Real.cosh_eq]; ring_nf

theorem deFacto_logisticDensity_le (x : ℝ) : deFacto_logisticDensity x ≤ 1 / 4 := by
  rw [deFacto_logisticDensity_eq_cosh]
  have := Real.one_le_cosh x
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem deFacto_logisticF_bounds (x : ℝ) : 0 < deFacto_logisticF x ∧ deFacto_logisticF x < 1 := by
  unfold deFacto_logisticF
  have he := Real.exp_pos (-x)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

/-- The logistic distribution satisfies the shape assumptions with mode `0`, for every `ωlo`. -/
theorem deFacto_logistic_shape (ωlo : ℝ) :
    deFacto_ShapeAssumptions deFacto_logisticF deFacto_logisticDensity ωlo 0 := by
  refine ⟨fun x _ => deFacto_logistic_hasDerivAt x, fun x _ => deFacto_logisticDensity_pos x,
    fun x _ => deFacto_logisticF_bounds x, ?_, ?_, ?_, ?_⟩
  · have : Continuous deFacto_logisticDensity :=
      continuous_const.div (by fun_prop) (fun x => by positivity)
    exact this.continuousOn
  · intro x hx y hy hxy
    rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
    have : Real.cosh y < Real.cosh x := by
      rw [Real.cosh_lt_cosh, abs_of_nonpos hx.2, abs_of_nonpos hy.2]; linarith
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  · intro x hx y hy hxy
    rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
    have : Real.cosh x < Real.cosh y := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg (mem_Ici.1 hx), abs_of_nonneg (mem_Ici.1 hy)]
      exact hxy
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  · have hle : ∀ x, deFacto_logisticDensity x ≤ Real.exp (-x) := fun x => by
      unfold deFacto_logisticDensity
      rw [div_le_iff₀ (by positivity), Real.exp_neg]
      have := Real.exp_pos x
      have hx : (Real.exp x)⁻¹ * Real.exp x = 1 := inv_mul_cancel₀ this.ne'
      have : 0 < (Real.exp x)⁻¹ := inv_pos.2 this
      nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      Real.tendsto_exp_neg_atTop_nhds_zero (fun x => (deFacto_logisticDensity_pos x).le) hle

/-- The logistic `F` is `1/4`-Lipschitz (its density is at most `1/4`). -/
theorem deFacto_logistic_lipschitz (y z : ℝ) (hzy : z ≤ y) :
    deFacto_logisticF y - deFacto_logisticF z ≤ 1 / 4 * (y - z) := by
  have hd : Differentiable ℝ deFacto_logisticF :=
    fun x => (deFacto_logistic_hasDerivAt x).differentiableAt
  apply image_sub_le_mul_sub_of_deriv_le hd _ hzy
  intro x
  rw [(deFacto_logistic_hasDerivAt x).deriv]
  exact deFacto_logisticDensity_le x

end Logistic

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Persistence of de facto power: Propositions 23.9–23.12 (Acemoglu, pp. 1076–1080)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1, MS pp. 1076–1080, and
Exercises 23.16, 23.18 (MS p. 1094).

* Exercise 23.16 / Proposition 23.9: with the threshold `L̄` of (23.70)
  (`institutionsPersist_Lbar`, `equation_23_70`) and `L > L̄`, citizens never invest in a
  symmetric MPE in which the elite prefer nondemocracy (`ΔV^E ≥ 0`):
  `exercise_23_16_1`, `proposition_23_9`, `exercise_23_16_2`. The citizens' value
  difference is at most `Δw/(1 − β)` (`institutionsPersist_citizen_value_diff_le`).
* Necessary conditions in any symmetric MPE with `θ^C = 0` and `ΔV^E ≥ 0` under
  Condition 23.3: interior investments, (23.54)–(23.55), and both indices on the decreasing
  branch of `f` (`institutionsPersist_mpe_foc`).
* A sufficient set of conditions for a symmetric MPE (global optimality checked; the book's
  FOC + local SOC is not enough): `institutionsPersist_mpe_of_foc`.
* Proposition 23.10 (`φ^E_N = φ^E_D`): characterisation (23.56)–(23.57), (23.60), `p_D = p_N`
  (`proposition_23_10`), uniqueness among MPE with `ΔV^E ≥ 0` (`proposition_23_10_unique`),
  existence (`proposition_23_10_exists`), the weak Pareto ranking of the text
  (`institutionsPersist_pareto`), and a concrete instance with the logistic distribution and
  the book's factor prices (`proposition_23_10_instance`).
* Proposition 23.11 (`φ^E_N > φ^E_D`): `p_D < p_N`, both in `(0, 1)` (`proposition_23_11`);
  a concrete MPE with `φ^E_N > φ^E_D` (`proposition_23_11_instance`).
* Proposition 23.12 = Exercise 23.18 (absorbing democracy): `proposition_23_12`,
  `exercise_23_18`, with an extra no-large-deviation condition for the elite in democracy;
  a concrete instance with a shifted exponential distribution
  (`proposition_23_12_instance`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology

section Threshold

/-- Acemoglu, (23.70), MS p. 1094: `L̄ = max{φ^C_D/φ^E_D, φ^C_N/φ^E_N} ·
(1 − λ(1 − δ)) / ((1 − β)(1 − λ)(1 − δ)) · M`. -/
noncomputable def institutionsPersist_Lbar (φCD φED φCN φEN β lam δ M : ℝ) : ℝ :=
  max (φCD / φED) (φCN / φEN) * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M

/-- Acemoglu, (23.70), MS p. 1094: `L̄ ∈ (0, ∞)`, and `L > L̄` is equivalent to the citizens'
maximal gain from investing being below the elite's, `φ^C_s Δw < φ^E_s ΔR (1 − β)` in both
states, with the factor prices (23.36)–(23.39). (The exercise states `L ≥ L̄`; the strict
version is what the proof gives.) -/
theorem equation_23_70 {φCD φED φCN φEN β lam δ A L M : ℝ} (hφCD : 0 < φCD) (hφED : 0 < φED)
    (hφCN : 0 < φCN) (hφEN : 0 < φEN) (hβ : β < 1) (hlam0 : 0 ≤ lam) (hlam : lam < 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : 0 < A) (hM : 0 < M)
    (hL : institutionsPersist_Lbar φCD φED φCN φEN β lam δ M < L) :
    0 < institutionsPersist_Lbar φCD φED φCN φEN β lam δ M ∧
      φCN * (deFacto_wc A - deFacto_we lam δ A) <
        φEN * (deFacto_Re lam δ A L M - deFacto_Rc) * (1 - β) ∧
      φCD * (deFacto_wc A - deFacto_we lam δ A) <
        φED * (deFacto_Re lam δ A L M - deFacto_Rc) * (1 - β) := by
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 0 < 1 - δ := by linarith
  have h3 : 0 < 1 - β := by linarith
  have hw : 0 < 1 - lam * (1 - δ) := by nlinarith
  have hK : 0 < (1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ)) := by positivity
  have hmax : 0 < max (φCD / φED) (φCN / φEN) := lt_max_of_lt_left (by positivity)
  have hD : 0 < (1 - β) * (1 - lam) * (1 - δ) := by positivity
  refine ⟨by unfold institutionsPersist_Lbar; positivity, ?_, ?_⟩
  · have hle : φCN / φEN * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M < L :=
      lt_of_le_of_lt (by unfold institutionsPersist_Lbar; gcongr; exact le_max_right _ _) hL
    have hid : φCN / φEN * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M *
        (φEN * ((1 - β) * (1 - lam) * (1 - δ))) = φCN * ((1 - lam * (1 - δ)) * M) := by
      field_simp
    have key : φCN * ((1 - lam * (1 - δ)) * M) < L * (φEN * ((1 - β) * (1 - lam) * (1 - δ))) := by
      rw [← hid]; exact mul_lt_mul_of_pos_right hle (by positivity)
    simp only [deFacto_wc, deFacto_we, deFacto_Re, deFacto_Rc, sub_zero]
    rw [show φEN * ((1 - lam) * (1 - δ) * A * L / M) * (1 - β) =
      (L * (φEN * ((1 - β) * (1 - lam) * (1 - δ)))) * A / M by ring]
    rw [lt_div_iff₀ hM]
    have : φCN * ((1 - lam * (1 - δ)) * A) * M = (φCN * ((1 - lam * (1 - δ)) * M)) * A := by ring
    rw [show A - lam * (1 - δ) * A = (1 - lam * (1 - δ)) * A by ring, this]
    exact mul_lt_mul_of_pos_right key hA
  · have hle : φCD / φED * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M < L :=
      lt_of_le_of_lt (by unfold institutionsPersist_Lbar; gcongr; exact le_max_left _ _) hL
    have hid : φCD / φED * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M *
        (φED * ((1 - β) * (1 - lam) * (1 - δ))) = φCD * ((1 - lam * (1 - δ)) * M) := by
      field_simp
    have key : φCD * ((1 - lam * (1 - δ)) * M) < L * (φED * ((1 - β) * (1 - lam) * (1 - δ))) := by
      rw [← hid]; exact mul_lt_mul_of_pos_right hle (by positivity)
    simp only [deFacto_wc, deFacto_we, deFacto_Re, deFacto_Rc, sub_zero]
    rw [show φED * ((1 - lam) * (1 - δ) * A * L / M) * (1 - β) =
      (L * (φED * ((1 - β) * (1 - lam) * (1 - δ)))) * A / M by ring]
    rw [lt_div_iff₀ hM]
    have : φCD * ((1 - lam * (1 - δ)) * A) * M = (φCD * ((1 - lam * (1 - δ)) * M)) * A := by ring
    rw [show A - lam * (1 - δ) * A = (1 - lam * (1 - δ)) * A by ring, this]
    exact mul_lt_mul_of_pos_right key hA

end Threshold

section CitizensDoNotInvest

theorem institutionsPersist_convex_le_max {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * a + (1 - p) * b ≤ max a b := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left a b) hp0
  have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) (by linarith : 0 ≤ 1 - p)
  nlinarith

theorem institutionsPersist_min_le_convex {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min a b ≤ p * a + (1 - p) * b := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left a b) hp0
  have h2 := mul_le_mul_of_nonneg_left (min_le_right a b) (by linarith : 0 ≤ 1 - p)
  nlinarith

/-- In any symmetric MPE the citizens' value difference satisfies
`ΔV^C = V^C(D) − V^C(N) ≤ Δw/(1 − β)` (the bound behind (23.70)). -/
theorem institutionsPersist_citizen_value_diff_le (E : PersistenceEconomy)
    {θEN θED θCN θCD VN VD UN UD : ℝ} (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1) (hw : E.we ≤ E.wc) :
    (UD - UN) * (1 - E.β) ≤ E.wc - E.we := by
  obtain ⟨-, -, hθCN, hθCD, -, -, hUN, hUD, -, -, hoCN, hoCD⟩ := h
  set hi := E.we + E.β * UN
  set lo := E.wc + E.β * UD
  -- upper bound on both values
  have hup : ∀ x θ, 0 ≤ θ → deFacto_stagePayoff E.F x θ hi lo ≤ E.wc + E.β * max UN UD := by
    intro x θ hθ
    unfold deFacto_stagePayoff
    have := institutionsPersist_convex_le_max (a := hi) (b := lo) (hF01 x).1 (hF01 x).2
    have hhi : hi ≤ E.wc + E.β * max UN UD := by
      have := mul_le_mul_of_nonneg_left (le_max_left UN UD) hβ0; simp only [hi]; linarith
    have hlo : lo ≤ E.wc + E.β * max UN UD := by
      have := mul_le_mul_of_nonneg_left (le_max_right UN UD) hβ0; simp only [lo]; linarith
    have : max hi lo ≤ E.wc + E.β * max UN UD := max_le hhi hlo
    linarith
  have hmax : max UN UD ≤ E.wc + E.β * max UN UD :=
    max_le (hUN.le.trans (hup _ _ hθCN)) (hUD.le.trans (hup _ _ hθCD))
  -- lower bound on both values (deviate to zero investment)
  have hdown : ∀ x, E.we + E.β * min UN UD ≤ deFacto_stagePayoff E.F x 0 hi lo := by
    intro x
    unfold deFacto_stagePayoff
    have := institutionsPersist_min_le_convex (a := hi) (b := lo) (hF01 x).1 (hF01 x).2
    have hhi : E.we + E.β * min UN UD ≤ hi := by
      have := mul_le_mul_of_nonneg_left (min_le_left UN UD) hβ0; simp only [hi]; linarith
    have hlo : E.we + E.β * min UN UD ≤ lo := by
      have := mul_le_mul_of_nonneg_left (min_le_right UN UD) hβ0; simp only [lo]; linarith
    have : E.we + E.β * min UN UD ≤ min hi lo := le_min hhi hlo
    linarith
  have hmin : E.we + E.β * min UN UD ≤ min UN UD :=
    le_min (le_trans (hdown _) (hoCN 0 le_rfl)) (le_trans (hdown _) (hoCD 0 le_rfl))
  have h1 : UD ≤ max UN UD := le_max_right _ _
  have h2 : min UN UD ≤ UN := min_le_left _ _
  nlinarith

/-- Acemoglu, Exercise 23.16(1), MS p. 1094: if `φ^C_s Δw < φ^E_s ΔR (1 − β)` in both
states (i.e. `L > L̄`, `equation_23_70`), any symmetric MPE in which the elite weakly prefer
nondemocracy (`ΔV^E = V^E(N) − V^E(D) ≥ 0`, used implicitly by the book) has
`θ^C_D = θ^C_N = 0`. -/
theorem exercise_23_16_1 (E : PersistenceEconomy) {θEN θED θCN θCD VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hF : ∀ x, HasDerivAt E.F (E.f x) x) (hf0 : ∀ x, 0 ≤ E.f x)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1) (hw : E.we ≤ E.wc)
    (hφEN : 0 < E.φEN) (hφED : 0 < E.φED) (hφCN : 0 < E.φCN) (hφCD : 0 < E.φCD)
    (hΔV : 0 ≤ VN - VD)
    (hN : E.φCN * (E.wc - E.we) < E.φEN * (E.Re - E.Rc) * (1 - E.β))
    (hD : E.φCD * (E.wc - E.we) < E.φED * (E.Re - E.Rc) * (1 - E.β)) :
    θCN = 0 ∧ θCD = 0 := by
  have hdiff := institutionsPersist_citizen_value_diff_le E h hF01 hβ0 hβ1 hw
  obtain ⟨hθEN, hθED, hθCN, hθCD, hVN, hVD, hUN, hUD, hoEN, hoED, hoCN, hoCD⟩ := h
  have hBE : E.Re - E.Rc ≤ (E.Re - E.Rc) + E.β * (VN - VD) := by nlinarith
  have h1β : 0 < 1 - E.β := by linarith
  constructor
  · by_contra hne
    have hpos : 0 < θCN := lt_of_le_of_ne hθCN (Ne.symm hne)
    -- citizen: interior FOC
    have hc := deFacto_deriv_eq_zero_of_max hpos (fun t ht => by rw [← hUN]; exact hoCN t ht)
      (equation_23_48 E θEN θCN UN UD θCN (hF _))
    -- elite: FOC with complementary slackness
    have he := deFacto_deriv_nonpos_of_max hθEN (fun t ht => by rw [← hVN]; exact hoEN t ht)
      (equation_23_45 E θEN θCN VN VD θEN (hF _))
    rw [deFacto_citizenIndexN_self] at hc
    rw [deFacto_eliteIndexN_self] at he
    set x := E.φEN * E.M * θEN - E.φCN * E.L * θCN
    have hfx : 0 < E.f x := by
      rcases (hf0 x).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero, zero_mul] at hc; linarith
    have key : E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD)) ≤
        E.φCN * ((E.wc - E.we) + E.β * (UD - UN)) := by
      have : E.f x * (E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD))) ≤
          E.f x * (E.φCN * ((E.wc - E.we) + E.β * (UD - UN))) := by
        have e1 : E.f x * (E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD))) =
            E.φEN * E.f x * ((E.Re - E.Rc) + E.β * (VN - VD)) := by ring
        have e2 : E.f x * (E.φCN * ((E.wc - E.we) + E.β * (UD - UN))) =
            E.φCN * E.f x * ((E.wc - E.we) + E.β * (UD - UN)) := by ring
        rw [e1, e2]; linarith
      exact le_of_mul_le_mul_left this hfx
    have hBC : ((E.wc - E.we) + E.β * (UD - UN)) * (1 - E.β) ≤ E.wc - E.we := by nlinarith
    have : E.φEN * (E.Re - E.Rc) * (1 - E.β) ≤ E.φCN * (E.wc - E.we) := by
      have h1 : E.φEN * (E.Re - E.Rc) * (1 - E.β) ≤
          E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD)) * (1 - E.β) := by
        apply mul_le_mul_of_nonneg_right _ h1β.le
        exact mul_le_mul_of_nonneg_left hBE hφEN.le
      have h2 := mul_le_mul_of_nonneg_right key h1β.le
      have h3 := mul_le_mul_of_nonneg_left hBC hφCN.le
      nlinarith
    linarith
  · by_contra hne
    have hpos : 0 < θCD := lt_of_le_of_ne hθCD (Ne.symm hne)
    have hxC : ∀ s, deFacto_citizenIndexD E θED θCD s =
        (E.φED * E.M * θED - E.φCD * ((E.L - 1) * θCD) - E.η) + (-E.φCD) * s := fun s => by
      unfold deFacto_citizenIndexD; ring
    have hxE : ∀ s, deFacto_eliteIndexD E θED θCD s =
        (E.φED * ((E.M - 1) * θED) - E.φCD * E.L * θCD - E.η) + E.φED * s := fun s => by
      unfold deFacto_eliteIndexD; ring
    have hc := deFacto_deriv_eq_zero_of_max hpos (fun t ht => by rw [← hUD]; exact hoCD t ht)
      (deFacto_hasDerivAt_payoff (x := deFacto_citizenIndexD E θED θCD) (t := θCD)
        (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD) hxC (hF _))
    have he := deFacto_deriv_nonpos_of_max hθED (fun t ht => by rw [← hVD]; exact hoED t ht)
      (deFacto_hasDerivAt_payoff (x := deFacto_eliteIndexD E θED θCD) (t := θED)
        (hi := E.Re + E.β * VN) (lo := E.Rc + E.β * VD) hxE (hF _))
    rw [deFacto_citizenIndexD_self] at hc
    rw [deFacto_eliteIndexD_self] at he
    set x := E.φED * E.M * θED - E.φCD * E.L * θCD - E.η
    have hfx : 0 < E.f x := by
      rcases (hf0 x).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero, zero_mul] at hc; linarith
    have key : E.φED * ((E.Re - E.Rc) + E.β * (VN - VD)) ≤
        E.φCD * ((E.wc - E.we) + E.β * (UD - UN)) := by
      have : E.f x * (E.φED * ((E.Re - E.Rc) + E.β * (VN - VD))) ≤
          E.f x * (E.φCD * ((E.wc - E.we) + E.β * (UD - UN))) := by
        have e1 : E.f x * (E.φED * ((E.Re - E.Rc) + E.β * (VN - VD))) =
            E.φED * E.f x * ((E.Re - E.Rc) + E.β * (VN - VD)) := by ring
        have e2 : E.f x * (E.φCD * ((E.wc - E.we) + E.β * (UD - UN))) =
            E.φCD * E.f x * ((E.wc - E.we) + E.β * (UD - UN)) := by ring
        rw [e1, e2]; linarith
      exact le_of_mul_le_mul_left this hfx
    have hBC : ((E.wc - E.we) + E.β * (UD - UN)) * (1 - E.β) ≤ E.wc - E.we := by nlinarith
    have : E.φED * (E.Re - E.Rc) * (1 - E.β) ≤ E.φCD * (E.wc - E.we) := by
      have h1 : E.φED * (E.Re - E.Rc) * (1 - E.β) ≤
          E.φED * ((E.Re - E.Rc) + E.β * (VN - VD)) * (1 - E.β) := by
        apply mul_le_mul_of_nonneg_right _ h1β.le
        exact mul_le_mul_of_nonneg_left hBE hφED.le
      have h2 := mul_le_mul_of_nonneg_right key h1β.le
      have h3 := mul_le_mul_of_nonneg_left hBC hφCD.le
      nlinarith
    linarith

/-- Acemoglu, Proposition 23.9, MS p. 1076, with the book's factor prices (23.34)–(23.37) and
`L > L̄` of (23.70) in place of "`L >> M`": any symmetric MPE with `ΔV^E ≥ 0` has
`θ^C_D = θ^C_N = 0`. -/
theorem proposition_23_9 (E : PersistenceEconomy) {lam δ A : ℝ} {θEN θED θCN θCD VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hRe : E.Re = deFacto_Re lam δ A E.L E.M) (hRc : E.Rc = deFacto_Rc)
    (hwe : E.we = deFacto_we lam δ A) (hwc : E.wc = deFacto_wc A)
    (hF : ∀ x, HasDerivAt E.F (E.f x) x) (hf0 : ∀ x, 0 ≤ E.f x)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1)
    (hφEN : 0 < E.φEN) (hφED : 0 < E.φED) (hφCN : 0 < E.φCN) (hφCD : 0 < E.φCD)
    (hlam0 : 0 ≤ lam) (hlam : lam < 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : 0 < A) (hM : 0 < E.M)
    (hL : institutionsPersist_Lbar E.φCD E.φED E.φCN E.φEN E.β lam δ E.M < E.L)
    (hΔV : 0 ≤ VN - VD) : θCN = 0 ∧ θCD = 0 := by
  obtain ⟨-, hN, hD⟩ := equation_23_70 hφCD hφED hφCN hφEN hβ1 hlam0 hlam hδ0 hδ hA hM hL
  have hw := (equation_23_39 hlam0 hlam hδ0 hA).2
  rw [← hRe, ← hRc, ← hwe, ← hwc] at *
  exact exercise_23_16_1 E h hF hf0 hF01 hβ0 hβ1 (by linarith) hφEN hφED hφCN hφCD hΔV hN hD

/-- Acemoglu, Exercise 23.16(2), MS p. 1094: Proposition 23.9 from part (1). -/
theorem exercise_23_16_2 (E : PersistenceEconomy) {lam δ A : ℝ} {θEN θED θCN θCD VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hRe : E.Re = deFacto_Re lam δ A E.L E.M) (hRc : E.Rc = deFacto_Rc)
    (hwe : E.we = deFacto_we lam δ A) (hwc : E.wc = deFacto_wc A)
    (hF : ∀ x, HasDerivAt E.F (E.f x) x) (hf0 : ∀ x, 0 ≤ E.f x)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1)
    (hφEN : 0 < E.φEN) (hφED : 0 < E.φED) (hφCN : 0 < E.φCN) (hφCD : 0 < E.φCD)
    (hlam0 : 0 ≤ lam) (hlam : lam < 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : 0 < A) (hM : 0 < E.M)
    (hL : institutionsPersist_Lbar E.φCD E.φED E.φCN E.φEN E.β lam δ E.M < E.L)
    (hΔV : 0 ≤ VN - VD) : θCN = 0 ∧ θCD = 0 :=
  proposition_23_9 E h hRe hRc hwe hwc hF hf0 hF01 hβ0 hβ1 hφEN hφED hφCN hφCD hlam0 hlam hδ0
    hδ hA hM hL hΔV

end CitizensDoNotInvest

section Characterisation

/-- `F` is strictly increasing on its support (from `F' = f > 0`). -/
theorem deFacto_F_strictMonoOn {F f : ℝ → ℝ} {ωlo : ℝ} (hF : ∀ x, ωlo < x → HasDerivAt F (f x) x)
    (hf : ∀ x, ωlo < x → 0 < f x) : StrictMonoOn F (Ioi ωlo) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi ωlo)
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
  · intro x hx; rw [interior_Ioi] at hx; exact (hF x hx).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact hf x hx

/-- Acemoglu, Propositions 23.10–23.11 (common part of the proofs), MS pp. 1077–1079: in any
symmetric MPE with `θ^C = 0` in which the elite weakly prefer nondemocracy (`ΔV^E ≥ 0`),
Condition 23.3 forces interior investments `θ^E_N, θ^E_D > 0`, the FOCs (23.54)–(23.55) hold
with equality, and both indices lie on the decreasing branch of `f` (the second-order
condition). The hypothesis `ΔV^E ≥ 0` is used by the book without proof; without it
Condition 23.3 does not exclude corner equilibria. -/
theorem institutionsPersist_mpe_foc (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφD : 0 < E.φED)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    0 < θEN ∧ 0 < θED ∧
      E.φEN * E.f (E.φEN * E.M * θEN) * ((E.Re - E.Rc) + E.β * (VN - VD)) = 1 ∧
      E.φED * E.f (E.φED * E.M * θED - E.η) * ((E.Re - E.Rc) + E.β * (VN - VD)) = 1 ∧
      ωs ≤ E.φEN * E.M * θEN ∧ ωs ≤ E.φED * E.M * θED - E.η := by
  obtain ⟨hF, hfpos, -, -, hmono, -, -⟩ := hshape
  obtain ⟨hθEN, hθED, -, -, hVN, hVD, -, -, hoEN, hoED, -, -⟩ := h
  set B := (E.Re - E.Rc) + E.β * (VN - VD) with hBdef
  have hBR : E.Re - E.Rc ≤ B := by nlinarith
  have hB0 : 0 < B := by linarith
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by rw [hBdef]; ring
  have hωlo0 : ωlo < 0 := by linarith
  -- state N
  have hxN : ∀ t, deFacto_eliteIndexN E θEN 0 t = E.φEN * ((E.M - 1) * θEN) + E.φEN * t :=
    fun t => by unfold deFacto_eliteIndexN; ring
  have hxNge : ∀ t, 0 ≤ t → 0 ≤ deFacto_eliteIndexN E θEN 0 t := fun t ht => by
    rw [hxN]; have : 0 ≤ (E.M - 1) * θEN := mul_nonneg (by linarith) hθEN; positivity
  have hmaxN : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexN E θEN 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ deFacto_stagePayoff E.F
      (deFacto_eliteIndexN E θEN 0 θEN) θEN (E.Re + E.β * VN) (E.Rc + E.β * VD) :=
    fun t ht => by rw [← hVN]; exact hoEN t ht
  have hderN : ∀ t, 0 ≤ t → HasDerivAt (fun s => deFacto_stagePayoff E.F
      (deFacto_eliteIndexN E θEN 0 s) s (E.Re + E.β * VN) (E.Rc + E.β * VD))
      (-1 + E.φEN * E.f (deFacto_eliteIndexN E θEN 0 t) * B) t := fun t ht => by
    have := deFacto_hasDerivAt_payoff (x := deFacto_eliteIndexN E θEN 0) (t := t)
      (hi := E.Re + E.β * VN) (lo := E.Rc + E.β * VD) hxN
      (hF _ (lt_of_lt_of_le hωlo0 (hxNge t ht)))
    rwa [hB] at this
  have hθENpos : 0 < θEN := by
    rcases hθEN.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hd := deFacto_deriv_nonpos_of_max (le_refl 0) hmaxN (hderN 0 le_rfl)
      rw [hxN] at hd
      simp only [mul_zero, add_zero] at hd
      have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφN (hfpos 0 hωlo0)))
      linarith
  have hfocN : E.φEN * E.f (deFacto_eliteIndexN E θEN 0 θEN) * B = 1 := by
    have := deFacto_deriv_eq_zero_of_max hθENpos hmaxN (hderN θEN hθEN); linarith
  have hselfN : deFacto_eliteIndexN E θEN 0 θEN = E.φEN * E.M * θEN := by
    unfold deFacto_eliteIndexN; ring
  have hbrN := deFacto_on_decreasing_branch hxN hφN hB hB0 hθEN hmaxN hF
    (lt_of_lt_of_le hωlo0 (hxNge θEN hθEN)) hfocN hmono
  -- state D
  have hxD : ∀ t, deFacto_eliteIndexD E θED 0 t =
      (E.φED * ((E.M - 1) * θED) - E.η) + E.φED * t :=
    fun t => by unfold deFacto_eliteIndexD; ring
  have hxDge : ∀ t, 0 ≤ t → -E.η ≤ deFacto_eliteIndexD E θED 0 t := fun t ht => by
    rw [hxD]; have : 0 ≤ (E.M - 1) * θED := mul_nonneg (by linarith) hθED
    have : 0 ≤ E.φED * ((E.M - 1) * θED) := by positivity
    have : 0 ≤ E.φED * t := by positivity
    linarith
  have hmaxD : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexD E θED 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ deFacto_stagePayoff E.F
      (deFacto_eliteIndexD E θED 0 θED) θED (E.Re + E.β * VN) (E.Rc + E.β * VD) :=
    fun t ht => by rw [← hVD]; exact hoED t ht
  have hderD : ∀ t, 0 ≤ t → HasDerivAt (fun s => deFacto_stagePayoff E.F
      (deFacto_eliteIndexD E θED 0 s) s (E.Re + E.β * VN) (E.Rc + E.β * VD))
      (-1 + E.φED * E.f (deFacto_eliteIndexD E θED 0 t) * B) t := fun t ht => by
    have := deFacto_hasDerivAt_payoff (x := deFacto_eliteIndexD E θED 0) (t := t)
      (hi := E.Re + E.β * VN) (lo := E.Rc + E.β * VD) hxD
      (hF _ (lt_of_lt_of_le hωη (hxDge t ht)))
    rwa [hB] at this
  have hθEDpos : 0 < θED := by
    rcases hθED.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hd := deFacto_deriv_nonpos_of_max (le_refl 0) hmaxD (hderD 0 le_rfl)
      rw [hxD] at hd
      simp only [mul_zero, add_zero, zero_sub] at hd
      have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφD (hfpos _ hωη)))
      linarith
  have hfocD : E.φED * E.f (deFacto_eliteIndexD E θED 0 θED) * B = 1 := by
    have := deFacto_deriv_eq_zero_of_max hθEDpos hmaxD (hderD θED hθED); linarith
  have hselfD : deFacto_eliteIndexD E θED 0 θED = E.φED * E.M * θED - E.η := by
    unfold deFacto_eliteIndexD; ring
  have hbrD := deFacto_on_decreasing_branch hxD hφD hB hB0 hθED hmaxD hF
    (lt_of_lt_of_le hωη (hxDge θED hθED)) hfocD hmono
  rw [hselfN] at hfocN hbrN
  rw [hselfD] at hfocD hbrD
  exact ⟨hθENpos, hθEDpos, hfocN, hfocD, hbrN, hbrD⟩

/-- The elite's value difference in a symmetric MPE with `θ^C = 0`:
`ΔV^E = θ^E_D − θ^E_N + (p_N − p_D)(ΔR + βΔV^E)` (from (23.44) and (23.49)). -/
theorem institutionsPersist_deltaV (E : PersistenceEconomy) {θEN θED VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD) :
    VN - VD = θED - θEN + (E.F (E.φEN * E.M * θEN) - E.F (E.φED * E.M * θED - E.η)) *
      ((E.Re - E.Rc) + E.β * (VN - VD)) := by
  obtain ⟨-, -, -, -, hVN, hVD, -⟩ := h
  have := deFacto_value_diff hVN hVD
  rw [deFacto_eliteIndexN_self, deFacto_eliteIndexD_self] at this
  simp only [mul_zero, sub_zero] at this
  linear_combination this

end Characterisation

section Proposition10

/-- Acemoglu, Proposition 23.10 and (23.56)–(23.57), (23.60), MS pp. 1077–1080: with
`φ^E_N = φ^E_D = φ`, in any symmetric MPE with `θ^C = 0` and `ΔV^E ≥ 0` (Condition 23.3,
shape assumptions on `F`): `θ^E_D = θ^E_N + η/(φM)`, `p_D = p_N ∈ (0, 1)`, and
`ΔV^E = η/(φM)`. -/
theorem proposition_23_10 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    θED = θEN + E.η / (E.φEN * E.M) ∧
      E.F (E.φEN * E.M * θEN) = E.F (E.φED * E.M * θED - E.η) ∧
      0 < E.F (E.φEN * E.M * θEN) ∧ E.F (E.φEN * E.M * θEN) < 1 ∧
      VN - VD = E.η / (E.φEN * E.M) := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨hθN, hθD, hfocN, hfocD, hbrN, hbrD⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  have hdv := institutionsPersist_deltaV E h
  obtain ⟨-, -, hFb, -, -, hanti, -⟩ := hshape
  set B := (E.Re - E.Rc) + E.β * (VN - VD)
  rw [← hφ] at hfocD hbrD hdv
  have hfeq : E.f (E.φEN * E.M * θEN) = E.f (E.φEN * E.M * θED - E.η) := by
    have hB : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hfocN; exact one_ne_zero hfocN.symm
    have : E.φEN * B ≠ 0 := mul_ne_zero hφN.ne' hB
    have h1 : E.φEN * B * E.f (E.φEN * E.M * θEN) = E.φEN * B * E.f (E.φEN * E.M * θED - E.η) := by
      linarith
    exact mul_left_cancel₀ this h1
  have hxeq : E.φEN * E.M * θEN = E.φEN * E.M * θED - E.η :=
    hanti.injOn (mem_Ici.2 hbrN) (mem_Ici.2 hbrD) hfeq
  have hφM : 0 < E.φEN * E.M := by positivity
  have hθ : θED = θEN + E.η / (E.φEN * E.M) := by
    field_simp; linarith
  have hωlo0 : ωlo < 0 := by linarith
  have hx : ωlo < E.φEN * E.M * θEN := by
    have : 0 < E.φEN * E.M * θEN := by positivity
    linarith
  refine ⟨hθ, by rw [← hφ, hxeq], (hFb _ hx).1, (hFb _ hx).2, ?_⟩
  rw [hdv, ← hxeq, sub_self, zero_mul, add_zero, hθ]; ring

/-- Acemoglu, Proposition 23.10 (uniqueness), MS p. 1077: two symmetric MPE with `θ^C = 0` and
`ΔV^E ≥ 0` have the same elite investments. (Without `ΔV^E ≥ 0` the book's uniqueness
argument does not go through; see the notes.) -/
theorem proposition_23_10_unique (E : PersistenceEconomy)
    {θEN θED VN VD UN UD θEN' θED' VN' VD' UN' UD' ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (h' : IsSymmetricMPEWith E θEN' θED' 0 0 VN' VD' UN' UD')
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD) (hΔV' : 0 ≤ VN' - VD')
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    θEN = θEN' ∧ θED = θED' := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨hθ1, -, -, -, hdv1⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  obtain ⟨hθ2, -, -, -, hdv2⟩ :=
    proposition_23_10 E h' hshape hφ hωη hη hM hφN hβ hR hΔV' hcondN hcondD
  obtain ⟨hp1, -, hfoc1, -, hbr1, -⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  obtain ⟨hp2, -, hfoc2, -, hbr2, -⟩ :=
    institutionsPersist_mpe_foc E h' hshape hωη hη hM hφN hφD hβ hR hΔV' hcondN hcondD
  obtain ⟨-, -, -, -, -, hanti, -⟩ := hshape
  rw [hdv1] at hfoc1
  rw [hdv2] at hfoc2
  set B := (E.Re - E.Rc) + E.β * (E.η / (E.φEN * E.M))
  have hB : E.φEN * B ≠ 0 := by
    intro h0
    have e : E.φEN * E.f (E.φEN * E.M * θEN) * B = E.f (E.φEN * E.M * θEN) * (E.φEN * B) := by
      ring
    rw [e, h0, mul_zero] at hfoc1; exact one_ne_zero hfoc1.symm
  have hfeq : E.f (E.φEN * E.M * θEN) = E.f (E.φEN * E.M * θEN') := by
    have h1 : E.φEN * B * E.f (E.φEN * E.M * θEN) = E.φEN * B * E.f (E.φEN * E.M * θEN') := by
      linarith
    exact mul_left_cancel₀ hB h1
  have hx := hanti.injOn (mem_Ici.2 hbr1) (mem_Ici.2 hbr2) hfeq
  have hφM : E.φEN * E.M ≠ 0 := by positivity
  have hN : θEN = θEN' := by
    have := mul_left_cancel₀ hφM hx
    exact this
  exact ⟨hN, by rw [hθ1, hθ2, hN]⟩

end Proposition10

section Sufficiency

/-- A sufficient set of conditions for a symmetric MPE with `θ^C = 0` (any `φ^E_N, φ^E_D`):
the elite FOCs (23.54)–(23.55) at indices `x_N = φ^E_N Mθ^E_N`, `x_D = φ^E_D Mθ^E_D − η` on the
decreasing branch of `f`, marginal benefit at least one at the deviation points `0` and `−η`,
the fixed point `B = ΔR + βΔV^E` for the continuation benefit, and the citizens' global
no-investment condition `φ^C_s · fbar · B^C ≤ 1` with `B^C = Δw/(1 − β(p_N − p_D))`. The
values are given explicitly by the linear Bellman system. -/
theorem institutionsPersist_mpe_of_foc (E : PersistenceEconomy) {xN xD B BC fbar ωlo ωs : ℝ}
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs)
    (hβ1 : E.β < 1) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφD : 0 < E.φED)
    (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hωlo0 : ωlo < 0) (hωη : ωlo < -E.η)
    (hxN0 : 0 ≤ xN) (hxD : -E.η ≤ xD)
    (hfocN : E.φEN * E.f xN * B = 1) (hfocD : E.φED * E.f xD * B = 1)
    (hbrN : ωs ≤ xN) (hbrD : ωs ≤ xD)
    (h0 : 1 ≤ E.φEN * E.f 0 * B) (hη' : 1 ≤ E.φED * E.f (-E.η) * B)
    (hBfix : B = (E.Re - E.Rc) + E.β * ((xD + E.η) / (E.φED * E.M) - xN / (E.φEN * E.M) +
      (E.F xN - E.F xD) * B))
    (hBC : BC * (1 - E.β * (E.F xN - E.F xD)) = E.wc - E.we) (hBC0 : 0 ≤ BC)
    (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcitN : E.φCN * fbar * BC ≤ 1) (hcitD : E.φCD * fbar * BC ≤ 1) :
    ∃ VN VD UN UD, IsSymmetricMPEWith E (xN / (E.φEN * E.M)) ((xD + E.η) / (E.φED * E.M)) 0 0
      VN VD UN UD ∧ VN - VD = (xD + E.η) / (E.φED * E.M) - xN / (E.φEN * E.M) +
        (E.F xN - E.F xD) * B ∧ UD - UN = (E.F xN - E.F xD) * BC := by
  obtain ⟨hF, hfpos, -, -, hmono, hanti, -⟩ := hshape
  have hM0 : 0 < E.M := by linarith
  obtain ⟨θN, hθN⟩ : ∃ v, v = xN / (E.φEN * E.M) := ⟨_, rfl⟩
  obtain ⟨θD, hθD⟩ : ∃ v, v = (xD + E.η) / (E.φED * E.M) := ⟨_, rfl⟩
  obtain ⟨pN, hpN⟩ : ∃ v, v = E.F xN := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ v, v = E.F xD := ⟨_, rfl⟩
  obtain ⟨ΔV, hΔV⟩ : ∃ v, v = θD - θN + (pN - pD) * B := ⟨_, rfl⟩
  have hβ1' : 0 < 1 - E.β := by linarith
  obtain ⟨VD, hVDdef⟩ : ∃ v, v = (-θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV) / (1 - E.β) :=
    ⟨_, rfl⟩
  obtain ⟨VN, hVNdef⟩ : ∃ v, v = VD + ΔV := ⟨_, rfl⟩
  obtain ⟨UD, hUDdef⟩ : ∃ v, v = (E.wc - pD * BC) / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨UN, hUNdef⟩ : ∃ v, v = UD - (pN - pD) * BC := ⟨_, rfl⟩
  rw [← hθN, ← hθD, ← hpN, ← hpD]
  rw [← hθN, ← hθD, ← hpN, ← hpD, ← hΔV] at hBfix
  rw [← hpN, ← hpD] at hBC
  have hVD1 : (1 - E.β) * VD = -θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV := by
    rw [hVDdef]; field_simp
  have hUD1 : (1 - E.β) * UD = E.wc - pD * BC := by rw [hUDdef]; field_simp
  have hθN0 : 0 ≤ θN := by rw [hθN]; positivity
  have hθD0 : 0 ≤ θD := by rw [hθD]; exact div_nonneg (by linarith) (by positivity)
  have hselfN : E.φEN * E.M * θN = xN := by rw [hθN]; field_simp
  have hselfD : E.φED * E.M * θD - E.η = xD := by rw [hθD]; field_simp; ring
  have hBpos : 0 < B := by
    by_contra hneg
    have : E.φEN * E.f xN * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hφN (hfpos xN (by linarith))).le (not_lt.1 hneg)
    linarith
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by
    rw [hVNdef]; linear_combination -hBfix
  -- elite, state N
  have hxN' : ∀ t, deFacto_eliteIndexN E θN 0 t = E.φEN * ((E.M - 1) * θN) + E.φEN * t :=
    fun t => by unfold deFacto_eliteIndexN; ring
  have ha0 : 0 ≤ E.φEN * ((E.M - 1) * θN) := by
    have := mul_nonneg (by linarith : 0 ≤ E.M - 1) hθN0; positivity
  have hxtN : deFacto_eliteIndexN E θN 0 θN = xN := by
    unfold deFacto_eliteIndexN; rw [← hselfN]; ring
  have hVNeq : VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E θN 0 θN) θN
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtN]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hVNdef + hVD1 + hΔV + (pN - pD) * hBfix
  have hoEN := deFacto_elite_global_max hxN' hφN hB hθN0 (fun y hy => hF y (by linarith))
    (fun y hy1 hy2 => by
      rw [hxtN] at hy2
      have hm := deFacto_singlePeaked_ge_min hmono hanti hωlo0 (le_trans ha0 hy1) hy2
      have hfy : E.φEN * min (E.f 0) (E.f xN) * B ≤ E.φEN * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφN.le) hBpos.le
      rcases min_choice (E.f 0) (E.f xN) with hc | hc <;> rw [hc] at hfy <;> linarith)
    (fun y hy => by
      rw [hxtN] at hy
      have hfy : E.f y ≤ E.f xN :=
        hanti.antitoneOn (mem_Ici.2 hbrN) (mem_Ici.2 (le_trans hbrN hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφN.le) hBpos.le
      linarith)
  -- elite, state D
  have hxD' : ∀ t, deFacto_eliteIndexD E θD 0 t =
      (E.φED * ((E.M - 1) * θD) - E.η) + E.φED * t :=
    fun t => by unfold deFacto_eliteIndexD; ring
  have haD : -E.η ≤ E.φED * ((E.M - 1) * θD) - E.η := by
    have := mul_nonneg (by linarith : 0 ≤ E.M - 1) hθD0
    have : 0 ≤ E.φED * ((E.M - 1) * θD) := by positivity
    linarith
  have hxtD : deFacto_eliteIndexD E θD 0 θD = xD := by
    unfold deFacto_eliteIndexD; rw [← hselfD]; ring
  have hVDeq : VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E θD 0 θD) θD
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtD]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (-E.β * pD) * hVNdef + hVD1
  have hoED := deFacto_elite_global_max hxD' hφD hB hθD0 (fun y hy => hF y (by linarith))
    (fun y hy1 hy2 => by
      rw [hxtD] at hy2
      have hm := deFacto_singlePeaked_ge_min hmono hanti hωη (le_trans haD hy1) hy2
      have hfy : E.φED * min (E.f (-E.η)) (E.f xD) * B ≤ E.φED * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφD.le) hBpos.le
      rcases min_choice (E.f (-E.η)) (E.f xD) with hc | hc <;> rw [hc] at hfy <;> linarith)
    (fun y hy => by
      rw [hxtD] at hy
      have hfy : E.f y ≤ E.f xD :=
        hanti.antitoneOn (mem_Ici.2 hbrD) (mem_Ici.2 (le_trans hbrD hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφD.le) hBpos.le
      linarith)
  -- citizens
  have hBCeq : (E.wc + E.β * UD) - (E.we + E.β * UN) = BC := by
    rw [hUNdef]; linear_combination -hBC
  have hxCN : ∀ t, deFacto_citizenIndexN E θN 0 t = xN - E.φCN * t := fun t => by
    unfold deFacto_citizenIndexN; rw [← hselfN]; ring
  have hxCD : ∀ t, deFacto_citizenIndexD E θD 0 t = xD - E.φCD * t := fun t => by
    unfold deFacto_citizenIndexD; rw [← hselfD]; ring
  have hUNeq : UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E θN 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCN, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hUNdef + hUD1 - pN * hBC
  have hUDeq : UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E θD 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCD, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (- E.β * pD) * hUNdef + hUD1 - pD * hBC
  have hoCN := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCN hφCN hBCeq hBC0 hlip hcitN
  have hoCD := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCD hφCD hBCeq hBC0 hlip hcitD
  refine ⟨VN, VD, UN, UD, ⟨hθN0, hθD0, le_rfl, le_rfl, hVNeq, hVDeq, hUNeq, hUDeq,
    fun t ht => (hoEN t ht).trans_eq hVNeq.symm, fun t ht => (hoED t ht).trans_eq hVDeq.symm,
    fun t ht => (hoCN t ht).trans_eq hUNeq.symm, fun t ht => (hoCD t ht).trans_eq hUDeq.symm⟩,
    by rw [hVNdef, hΔV]; ring, by rw [hUNdef]; ring⟩

end Sufficiency

section Proposition10Existence

/-- Acemoglu, Proposition 23.10 (existence), MS p. 1077: with `φ^E_N = φ^E_D = φ`, the shape
assumptions, Condition 23.3 and the citizens' global no-investment condition
`φ^C_s · fbar · Δw ≤ 1` (`fbar` a Lipschitz bound of `F`, replacing "`L >> M`"), there is a
symmetric MPE with `θ^C = 0`, `θ^E_N > 0`, `θ^E_D = θ^E_N + η/(φM)` (23.57) and
`ΔV^E = η/(φM)` (23.60); the citizens' values coincide. The FOC point is found by the
intermediate value theorem on the decreasing branch of `f`. -/
theorem proposition_23_10_exists (E : PersistenceEconomy) {fbar ωlo ωs : ℝ}
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hη : 0 < E.η) (hωη : ωlo < -E.η)
    (hR : 0 < E.Re - E.Rc) (hw : E.we ≤ E.wc)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc))
    (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcitN : E.φCN * fbar * (E.wc - E.we) ≤ 1) (hcitD : E.φCD * fbar * (E.wc - E.we) ≤ 1) :
    ∃ θEN θED VN VD UN UD, IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD ∧ 0 < θEN ∧
      θED = θEN + E.η / (E.φEN * E.M) ∧ VN - VD = E.η / (E.φEN * E.M) ∧ UN = UD := by
  have hshape' := hshape
  obtain ⟨-, hfpos, -, hcont, hmono, hanti, hlim⟩ := hshape'
  have hM0 : 0 < E.M := by linarith
  have hωlo0 : ωlo < 0 := by linarith
  set B := (E.Re - E.Rc) + E.β * (E.η / (E.φEN * E.M)) with hBdef
  have hBR : E.Re - E.Rc ≤ B := by
    have : 0 ≤ E.β * (E.η / (E.φEN * E.M)) := by positivity
    linarith
  have hB0 : 0 < B := by linarith
  set c := 1 / (E.φEN * B) with hc
  have hc0 : 0 < c := by positivity
  have hf0 : c < E.f 0 := by
    rw [hc, div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφN (hfpos 0 hωlo0)))
    nlinarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hc0))
  set X := max N 0
  have hX0 : 0 ≤ X := le_max_right _ _
  have hfX : E.f X < c := hN X (le_max_left _ _)
  have hcontX : ContinuousOn E.f (Icc 0 X) :=
    hcont.mono (fun y hy => mem_Ioi.2 (lt_of_lt_of_le hωlo0 hy.1))
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hX0 hcontX ⟨hfX.le, hf0.le⟩
  have hx0 : 0 ≤ x := hx.1
  have hbr : ωs ≤ x := by
    by_contra hlt
    have := hmono.monotoneOn ⟨hωlo0, le_trans hx0 (not_le.1 hlt).le⟩
      ⟨lt_of_lt_of_le hωlo0 hx0, (not_le.1 hlt).le⟩ hx0
    linarith
  have hxpos : 0 < x := by
    rcases hx0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hfx; linarith
  have hfoc : E.φEN * E.f x * B = 1 := by rw [hfx, hc]; field_simp
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, hdU⟩ := institutionsPersist_mpe_of_foc E (xN := x) (xD := x)
    (B := B) (BC := E.wc - E.we) hshape hβ1 hM hφN hφD hφCN hφCD hωlo0 hωη hx0 (by linarith)
    hfoc (by rw [← hφ]; exact hfoc) hbr hbr
    (by have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφN (hfpos 0 hωlo0)))
        linarith)
    (by have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφD (hfpos _ hωη)))
        linarith)
    (by rw [sub_self, zero_mul, add_zero, ← hφ, hBdef]; field_simp; ring)
    (by ring) (by linarith) hlip hcitN hcitD
  refine ⟨_, _, VN, VD, UN, UD, hmpe, by positivity, by rw [← hφ]; field_simp, ?_, ?_⟩
  · rw [hdV, sub_self, zero_mul, add_zero, ← hφ]; field_simp; ring
  · rw [sub_self, zero_mul] at hdU; linarith

/-- Acemoglu, discussion after Proposition 23.10, MS p. 1078: in the symmetric MPE of
Proposition 23.10 the citizens are equally well off starting in either regime, while the elite
are strictly better off starting in nondemocracy (`V^E(N) − V^E(D) = η/(φM) > 0`): the
allocation starting from nondemocracy weakly Pareto dominates the one starting from
democracy. -/
theorem institutionsPersist_pareto (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    0 < VN - VD ∧ UN = UD := by
  obtain ⟨hθ, hp, -, -, hdv⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  refine ⟨by rw [hdv]; have : 0 < E.M := by linarith
             positivity, ?_⟩
  obtain ⟨-, -, -, -, -, -, hUN, hUD, -⟩ := h
  have := deFacto_value_diff hUN hUD
  rw [deFacto_citizenIndexN_self, deFacto_citizenIndexD_self] at this
  simp only [mul_zero, sub_zero] at this
  rw [hp, sub_self, zero_mul, add_zero] at this
  linarith

/-- A concrete economy for Proposition 23.10: logistic `F`, `φ = φ^C = 1`, `η = 1`, `M = 1`,
`L = 20`, `β = 1/2`, and the book's factor prices with `λ = 1/2`, `δ = 0`, `A = 1`
(`R^e = 10`, `R^c = 0`, `w^e = 1/2`, `w^c = 1`). -/
noncomputable def institutionsPersist_exampleEconomy : PersistenceEconomy where
  F := deFacto_logisticF
  f := deFacto_logisticDensity
  φEN := 1
  φED := 1
  φCN := 1
  φCD := 1
  η := 1
  M := 1
  L := 20
  β := 1 / 2
  Re := 10
  Rc := 0
  we := 1 / 2
  wc := 1

theorem institutionsPersist_exampleEconomy_prices :
    institutionsPersist_exampleEconomy.Re = deFacto_Re (1 / 2) 0 1 20 1 ∧
      institutionsPersist_exampleEconomy.Rc = deFacto_Rc ∧
      institutionsPersist_exampleEconomy.we = deFacto_we (1 / 2) 0 1 ∧
      institutionsPersist_exampleEconomy.wc = deFacto_wc 1 ∧
      institutionsPersist_Lbar 1 1 1 1 (1 / 2) (1 / 2) 0 1 < 20 := by
  refine ⟨by norm_num [institutionsPersist_exampleEconomy, deFacto_Re],
    by simp [institutionsPersist_exampleEconomy, deFacto_Rc],
    by norm_num [institutionsPersist_exampleEconomy, deFacto_we],
    by simp [institutionsPersist_exampleEconomy, deFacto_wc], ?_⟩
  norm_num [institutionsPersist_Lbar]

theorem deFacto_logisticDensity_zero : deFacto_logisticDensity 0 = 1 / 4 := by
  unfold deFacto_logisticDensity; simp; norm_num

theorem institutionsPersist_exampleEconomy_condition :
    1 < institutionsPersist_exampleEconomy.φEN * institutionsPersist_exampleEconomy.f 0 *
        (institutionsPersist_exampleEconomy.Re - institutionsPersist_exampleEconomy.Rc) ∧
      1 < institutionsPersist_exampleEconomy.φED *
        institutionsPersist_exampleEconomy.f (-institutionsPersist_exampleEconomy.η) *
        (institutionsPersist_exampleEconomy.Re - institutionsPersist_exampleEconomy.Rc) := by
  simp only [institutionsPersist_exampleEconomy, deFacto_logisticDensity_zero]
  refine ⟨by norm_num, ?_⟩
  unfold deFacto_logisticDensity
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h3 : 0 < Real.exp (-1) := Real.exp_pos _
  simp only [neg_neg]
  rw [one_mul, sub_zero, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
  norm_num at h1 ⊢
  linarith

/-- Acemoglu, Proposition 23.10, MS p. 1077 (non-vacuity): the example economy (Condition 23.3
holds, `L = 20 > L̄ = 2`) has a symmetric MPE with `θ^C = 0`, `ΔV^E = η/(φM) = 1 > 0`,
`θ^E_D = θ^E_N + 1`. -/
theorem proposition_23_10_instance :
    ∃ θEN θED VN VD UN UD, IsSymmetricMPEWith institutionsPersist_exampleEconomy θEN θED 0 0
      VN VD UN UD ∧ 0 < θEN ∧ θED = θEN + 1 ∧ VN - VD = 1 ∧ UN = UD := by
  obtain ⟨hc1, hc2⟩ := institutionsPersist_exampleEconomy_condition
  obtain ⟨θEN, θED, VN, VD, UN, UD, h, h1, h2, h3, h4⟩ :=
    proposition_23_10_exists institutionsPersist_exampleEconomy (fbar := 1 / 4)
      (deFacto_logistic_shape (-2)) rfl (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy]) hc1 hc2
      deFacto_logistic_lipschitz
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
  refine ⟨θEN, θED, VN, VD, UN, UD, h, h1, ?_, ?_, h4⟩
  · rw [h2]; norm_num [institutionsPersist_exampleEconomy]
  · rw [h3]; norm_num [institutionsPersist_exampleEconomy]

end Proposition10Existence

section Proposition11

/-- Acemoglu, Proposition 23.11, MS p. 1079: with `φ^E_N > φ^E_D`, any symmetric MPE with
`θ^C = 0` and `ΔV^E ≥ 0` (Condition 23.3, shape assumptions) is a regime-switching chain with
`p_N, p_D ∈ (0, 1)` and state dependence `p_D < p_N`. -/
theorem proposition_23_11 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φED < E.φEN)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφD : 0 < E.φED)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    0 < E.F (E.φEN * E.M * θEN) ∧ E.F (E.φEN * E.M * θEN) < 1 ∧
      0 < E.F (E.φED * E.M * θED - E.η) ∧ E.F (E.φED * E.M * θED - E.η) < 1 ∧
      E.F (E.φED * E.M * θED - E.η) < E.F (E.φEN * E.M * θEN) := by
  have hφN : 0 < E.φEN := lt_trans hφD hφ
  obtain ⟨hθN, hθD, hfocN, hfocD, hbrN, hbrD⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  obtain ⟨hF, hfpos, hFb, -, -, hanti, -⟩ := hshape
  have hM0 : 0 < E.M := by linarith
  have hxN : ωlo < E.φEN * E.M * θEN := by
    have : 0 < E.φEN * E.M * θEN := by positivity
    linarith
  have hxD : ωlo < E.φED * E.M * θED - E.η := by
    have : 0 < E.φED * E.M * θED := by positivity
    linarith
  set B := (E.Re - E.Rc) + E.β * (VN - VD)
  have hB : 0 < B := by
    have : 0 ≤ E.β * (VN - VD) := mul_nonneg hβ hΔV
    linarith
  have hlt : E.φED * E.M * θED - E.η < E.φEN * E.M * θEN := by
    by_contra hle
    have hle := not_lt.1 hle
    have hf : E.f (E.φED * E.M * θED - E.η) ≤ E.f (E.φEN * E.M * θEN) :=
      hanti.antitoneOn (mem_Ici.2 hbrN) (mem_Ici.2 hbrD) hle
    have h1 : E.φED * E.f (E.φED * E.M * θED - E.η) * B ≤ E.φED * E.f (E.φEN * E.M * θEN) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hφD.le) hB.le
    have h2 : E.φED * E.f (E.φEN * E.M * θEN) * B < E.φEN * E.f (E.φEN * E.M * θEN) * B :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hφ (hfpos _ hxN)) hB
    linarith
  exact ⟨(hFb _ hxN).1, (hFb _ hxN).2, (hFb _ hxD).1, (hFb _ hxD).2,
    deFacto_F_strictMonoOn hF hfpos hxD hxN hlt⟩

/-- A concrete economy with `φ^E_N = 32/27 > φ^E_D = 1` (logistic `F`, `η = log(3/2)`,
`M = 1`, `β = 1/2`, `R^e = 69/16 − (5/64) log 3`, `R^c = 0`, `w^e = 0`, `w^c = 1/2`). -/
noncomputable def institutionsPersist_switchingEconomy : PersistenceEconomy where
  F := deFacto_logisticF
  f := deFacto_logisticDensity
  φEN := 32 / 27
  φED := 1
  φCN := 1
  φCD := 1
  η := Real.log (3 / 2)
  M := 1
  L := 20
  β := 1 / 2
  Re := 69 / 16 - 5 / 64 * Real.log 3
  Rc := 0
  we := 0
  wc := 1 / 2

theorem deFacto_logisticF_log {k : ℝ} (hk : 0 < k) :
    deFacto_logisticF (Real.log k) = k / (k + 1) := by
  unfold deFacto_logisticF
  rw [Real.exp_neg, Real.exp_log hk]
  field_simp

theorem deFacto_logisticDensity_log {k : ℝ} (hk : 0 < k) :
    deFacto_logisticDensity (Real.log k) = k / (k + 1) ^ 2 := by
  unfold deFacto_logisticDensity
  rw [Real.exp_neg, Real.exp_log hk]
  field_simp
  ring

theorem institutionsPersist_log_three_lt : Real.log 3 < 28 / 15 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (13 / 15)
  have : Real.exp (28 / 15) = Real.exp 1 * Real.exp (13 / 15) := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  have h3 : 0 < Real.exp (13 / 15) := Real.exp_pos _
  nlinarith

/-- Acemoglu, Proposition 23.11, MS p. 1079 (non-vacuity): the switching economy satisfies
Condition 23.3 and has a symmetric MPE with `θ^C = 0` and `ΔV^E > 0`; there
`p_N = 3/4 > p_D = 2/3`. -/
theorem proposition_23_11_instance :
    let E := institutionsPersist_switchingEconomy
    (1 < E.φEN * E.f 0 * (E.Re - E.Rc) ∧ 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) ∧
    ∃ θEN θED VN VD UN UD, IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD ∧ 0 < VN - VD ∧
      E.F (E.φEN * E.M * θEN) = 3 / 4 ∧ E.F (E.φED * E.M * θED - E.η) = 2 / 3 := by
  intro E
  have hl3 := institutionsPersist_log_three_lt
  have hl3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hηpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hηlt : Real.log (3 / 2) < 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  have hfη : deFacto_logisticDensity (-Real.log (3 / 2)) = 6 / 25 := by
    rw [← Real.log_inv, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hf0 := deFacto_logisticDensity_zero
  have hF3 := deFacto_logisticF_log (by norm_num : (0 : ℝ) < 3)
  have hF2 := deFacto_logisticF_log (by norm_num : (0 : ℝ) < 2)
  have hf3 := deFacto_logisticDensity_log (by norm_num : (0 : ℝ) < 3)
  have hf2 := deFacto_logisticDensity_log (by norm_num : (0 : ℝ) < 2)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [E, institutionsPersist_switchingEconomy, hf0]; nlinarith
  · simp only [E, institutionsPersist_switchingEconomy, hfη]; nlinarith
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, -⟩ := institutionsPersist_mpe_of_foc E
    (xN := Real.log 3) (xD := Real.log 2) (B := 9 / 2) (BC := 12 / 23) (fbar := 1 / 4)
    (ωlo := -2) (ωs := 0)
    (deFacto_logistic_shape (-2)) (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy]) (by norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy]; linarith) hl3p.le
    (by simp only [E, institutionsPersist_switchingEconomy]; linarith)
    (by simp only [E, institutionsPersist_switchingEconomy, hf3]; norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy, hf2]; norm_num)
    hl3p.le hl2p.le
    (by simp only [E, institutionsPersist_switchingEconomy, hf0]; norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy, hfη]; norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy, hF3, hF2, hη]; ring)
    (by simp only [E, institutionsPersist_switchingEconomy, hF3, hF2]; norm_num)
    (by norm_num) deFacto_logistic_lipschitz
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
  refine ⟨_, _, VN, VD, UN, UD, hmpe, ?_, ?_, ?_⟩
  · rw [hdV]; simp only [E, institutionsPersist_switchingEconomy, hF3, hF2, hη]
    norm_num
    linarith
  · simp only [E, institutionsPersist_switchingEconomy]; field_simp; rw [hF3]; norm_num
  · simp only [E, institutionsPersist_switchingEconomy]
    rw [show (1 : ℝ) * 1 * ((Real.log 2 + Real.log (3 / 2)) / (1 * 1)) - Real.log (3 / 2) =
      Real.log 2 by ring, hF2]
    norm_num

end Proposition11

section Proposition12

/-- Acemoglu, Proposition 23.12, MS p. 1080, corrected: if `θ̄ > 0` solves (23.58),
`φ^E_N f[φ^E_N Mθ̄] (ΔR − βθ̄)/(1 − βF[φ^E_N Mθ̄]) = 1`, with the index on the decreasing
branch, and (23.59) `η > −ω̲` holds (so `F(−η) = 0`), then there is a symmetric MPE with
`θ^E_N = θ̄`, `θ^E_D = θ^C = 0`, `p_N ∈ (0, 1)` and `p_D = 0` (democracy absorbing), PROVIDED
two global conditions the book does not check hold: the marginal benefit is at least one at
the deviation point `φ^E_N(M − 1)θ̄` (`hstart`), and no single elite gains by a large
investment in democracy, `F(φ^E_D t − η)·B ≤ t` for all `t ≥ 0` (`hdev`); and the citizens'
global no-investment condition (`hcit`). Here `B = (ΔR − βθ̄)/(1 − βp_N) = ΔR + βΔV^E`. -/
theorem proposition_23_12 (E : PersistenceEconomy) {θ fbar ωlo ωs : ℝ}
    (hF : ∀ x, ωlo < x → HasDerivAt E.F (E.f x) x) (hfpos : ∀ x, ωlo < x → 0 < E.f x)
    (hFb : ∀ x, ωlo < x → 0 < E.F x ∧ E.F x < 1) (hF0 : ∀ x, x ≤ ωlo → E.F x = 0)
    (hmono : StrictMonoOn E.f (Ioc ωlo ωs)) (hanti : StrictAntiOn E.f (Ici ωs))
    (hωlo0 : ωlo < 0) (h2359 : -E.η < ωlo) (hβ1 : E.β < 1)
    (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hθ : 0 < θ)
    (h2358 : E.φEN * E.f (E.φEN * E.M * θ) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) = 1)
    (hbr : ωs ≤ E.φEN * E.M * θ)
    (hstart : 1 ≤ E.φEN * E.f (E.φEN * ((E.M - 1) * θ)) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))))
    (hdev : ∀ t, 0 ≤ t → E.F (E.φED * t - E.η) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ t)
    (hw : E.we ≤ E.wc) (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcit : E.φCN * fbar * ((E.wc - E.we) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ 1) :
    IsSymmetricMPE E θ 0 0 0 ∧ 0 < E.F (E.φEN * E.M * θ) ∧ E.F (E.φEN * E.M * θ) < 1 ∧
      E.F (-E.η) = 0 := by
  have hM0 : 0 < E.M := by linarith
  obtain ⟨x, hxdef⟩ : ∃ v, v = E.φEN * E.M * θ := ⟨_, rfl⟩
  rw [← hxdef] at h2358 hbr hstart hdev hcit ⊢
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hxlo : ωlo < x := by linarith
  obtain ⟨p, hpdef⟩ : ∃ v, v = E.F x := ⟨_, rfl⟩
  have hp := hFb x hxlo
  rw [← hpdef] at h2358 hstart hdev hcit hp ⊢
  have hβp : 0 < 1 - E.β * p := by nlinarith
  have hβ1' : 0 < 1 - E.β := by linarith
  have hFη : E.F (-E.η) = 0 := hF0 _ h2359.le
  obtain ⟨B, hBdef⟩ : ∃ v, v = (E.Re - E.Rc - E.β * θ) / (1 - E.β * p) := ⟨_, rfl⟩
  rw [← hBdef] at h2358 hstart hdev
  have hB0 : 0 < B := by
    by_contra hneg
    have : E.φEN * E.f x * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hφN (hfpos x hxlo)).le (not_lt.1 hneg)
    linarith
  obtain ⟨VD, hVD⟩ : ∃ v, v = E.Rc / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨ΔV, hΔV⟩ : ∃ v, v = (p * (E.Re - E.Rc) - θ) / (1 - E.β * p) := ⟨_, rfl⟩
  obtain ⟨VN, hVN⟩ : ∃ v, v = VD + ΔV := ⟨_, rfl⟩
  obtain ⟨UD, hUD⟩ : ∃ v, v = E.wc / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨BC, hBC⟩ : ∃ v, v = (E.wc - E.we) / (1 - E.β * p) := ⟨_, rfl⟩
  rw [← hBC] at hcit
  obtain ⟨UN, hUN⟩ : ∃ v, v = UD - p * BC := ⟨_, rfl⟩
  have hVD1 : (1 - E.β) * VD = E.Rc := by rw [hVD]; field_simp
  have hUD1 : (1 - E.β) * UD = E.wc := by rw [hUD]; field_simp
  have hΔV1 : (1 - E.β * p) * ΔV = p * (E.Re - E.Rc) - θ := by rw [hΔV]; field_simp
  have hB1 : (1 - E.β * p) * B = E.Re - E.Rc - E.β * θ := by rw [hBdef]; field_simp
  have hBC1 : (1 - E.β * p) * BC = E.wc - E.we := by rw [hBC]; field_simp
  have hBC0 : 0 ≤ BC := by rw [hBC]; exact div_nonneg (by linarith) hβp.le
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by
    have h1 : (1 - E.β * p) * ((E.Re + E.β * VN) - (E.Rc + E.β * VD)) = (1 - E.β * p) * B := by
      rw [hVN]; linear_combination E.β * hΔV1 - hB1
    exact mul_left_cancel₀ hβp.ne' h1
  -- elite, nondemocracy
  have hxN' : ∀ t, deFacto_eliteIndexN E θ 0 t = E.φEN * ((E.M - 1) * θ) + E.φEN * t :=
    fun t => by unfold deFacto_eliteIndexN; ring
  have ha0 : 0 ≤ E.φEN * ((E.M - 1) * θ) := by
    have := mul_nonneg (by linarith : 0 ≤ E.M - 1) hθ.le; positivity
  have hxt : deFacto_eliteIndexN E θ 0 θ = x := by unfold deFacto_eliteIndexN; rw [hxdef]; ring
  have hVNeq : VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E θ 0 θ) θ
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxt]; unfold deFacto_stagePayoff; rw [← hpdef]
    rw [hVN]; linear_combination hVD1 + hΔV1
  have hoEN := deFacto_elite_global_max hxN' hφN hB hθ.le (fun y hy => hF y (by linarith))
    (fun y hy1 hy2 => by
      rw [hxt] at hy2
      have hm := deFacto_singlePeaked_ge_min hmono hanti (lt_of_lt_of_le hωlo0 ha0) hy1 hy2
      have hfy : E.φEN * min (E.f (E.φEN * ((E.M - 1) * θ))) (E.f x) * B ≤ E.φEN * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφN.le) hB0.le
      rcases min_choice (E.f (E.φEN * ((E.M - 1) * θ))) (E.f x) with hc | hc <;>
        rw [hc] at hfy <;> linarith)
    (fun y hy => by
      rw [hxt] at hy
      have hfy : E.f y ≤ E.f x := hanti.antitoneOn (mem_Ici.2 hbr) (mem_Ici.2 (le_trans hbr hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφN.le) hB0.le
      linarith)
  -- elite, democracy
  have hxD : ∀ t, deFacto_eliteIndexD E 0 0 t = E.φED * t - E.η := fun t => by
    unfold deFacto_eliteIndexD; ring
  have hVDeq : VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E 0 0 0) 0
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxD, mul_zero, zero_sub]; unfold deFacto_stagePayoff; rw [hFη]
    linear_combination hVD1
  have hoED : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexD E 0 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VD := fun t ht => by
    have hVDlo : VD = E.Rc + E.β * VD := by linear_combination hVD1
    rw [deFacto_stagePayoff_eq, hxD, hB]
    have := hdev t ht
    linarith
  -- citizens
  have hBCeq : (E.wc + E.β * UD) - (E.we + E.β * UN) = BC := by
    rw [hUN]; linear_combination -hBC1
  have hxCN : ∀ t, deFacto_citizenIndexN E θ 0 t = x - E.φCN * t := fun t => by
    unfold deFacto_citizenIndexN; rw [hxdef]; ring
  have hUNeq : UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E θ 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCN, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpdef]
    linear_combination (1 - E.β * p) * hUN + hUD1 - p * hBC1
  have hoCN := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCN hφCN hBCeq hBC0 hlip hcit
  have hxCD : ∀ t, deFacto_citizenIndexD E 0 0 t = -E.φCD * t - E.η := fun t => by
    unfold deFacto_citizenIndexD; ring
  have hUDeq : UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E 0 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCD, mul_zero, zero_sub]; unfold deFacto_stagePayoff; rw [hFη]
    linear_combination hUD1
  have hoCD : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_citizenIndexD E 0 0 t) t
      (E.we + E.β * UN) (E.wc + E.β * UD) ≤ UD := fun t ht => by
    have hz : E.F (deFacto_citizenIndexD E 0 0 t) = 0 := hF0 _ (by
      rw [hxCD]; have : 0 ≤ E.φCD * t := mul_nonneg hφCD ht; linarith)
    have hUDlo : UD = E.wc + E.β * UD := by linear_combination hUD1
    unfold deFacto_stagePayoff; rw [hz]; linarith
  refine ⟨⟨VN, VD, UN, UD, hθ.le, le_rfl, le_rfl, le_rfl, hVNeq, hVDeq, hUNeq, hUDeq,
    fun t ht => (hoEN t ht).trans_eq hVNeq.symm, hoED,
    fun t ht => (hoCN t ht).trans_eq hUNeq.symm, hoCD⟩, hp.1, hp.2, hFη⟩

/-- Acemoglu, Exercise 23.18, MS p. 1094: Proposition 23.12. -/
theorem exercise_23_18 (E : PersistenceEconomy) {θ fbar ωlo ωs : ℝ}
    (hF : ∀ x, ωlo < x → HasDerivAt E.F (E.f x) x) (hfpos : ∀ x, ωlo < x → 0 < E.f x)
    (hFb : ∀ x, ωlo < x → 0 < E.F x ∧ E.F x < 1) (hF0 : ∀ x, x ≤ ωlo → E.F x = 0)
    (hmono : StrictMonoOn E.f (Ioc ωlo ωs)) (hanti : StrictAntiOn E.f (Ici ωs))
    (hωlo0 : ωlo < 0) (h2359 : -E.η < ωlo) (hβ1 : E.β < 1)
    (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hθ : 0 < θ)
    (h2358 : E.φEN * E.f (E.φEN * E.M * θ) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) = 1)
    (hbr : ωs ≤ E.φEN * E.M * θ)
    (hstart : 1 ≤ E.φEN * E.f (E.φEN * ((E.M - 1) * θ)) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))))
    (hdev : ∀ t, 0 ≤ t → E.F (E.φED * t - E.η) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ t)
    (hw : E.we ≤ E.wc) (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcit : E.φCN * fbar * ((E.wc - E.we) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ 1) :
    IsSymmetricMPE E θ 0 0 0 ∧ 0 < E.F (E.φEN * E.M * θ) ∧ E.F (E.φEN * E.M * θ) < 1 ∧
      E.F (-E.η) = 0 :=
  proposition_23_12 E hF hfpos hFb hF0 hmono hanti hωlo0 h2359 hβ1 hM hφN hφCN hφCD hθ h2358
    hbr hstart hdev hw hlip hcit

/-- A shifted exponential distribution on `(ωlo, ∞)`: `F(x) = 1 − e^{−(x − ωlo)}` for
`x > ωlo`, `0` otherwise (density decreasing everywhere on the support). -/
noncomputable def deFacto_expF (ωlo x : ℝ) : ℝ := if x ≤ ωlo then 0 else 1 - Real.exp (-(x - ωlo))

/-- Its density `e^{−(x − ωlo)}` (on the support). -/
noncomputable def deFacto_expDensity (ωlo x : ℝ) : ℝ := Real.exp (-(x - ωlo))

theorem deFacto_expF_of_lt {ωlo x : ℝ} (hx : ωlo < x) :
    deFacto_expF ωlo x = 1 - Real.exp (-(x - ωlo)) := by
  simp [deFacto_expF, not_le.2 hx]

theorem deFacto_expF_hasDerivAt {ωlo x : ℝ} (hx : ωlo < x) :
    HasDerivAt (deFacto_expF ωlo) (deFacto_expDensity ωlo x) x := by
  have h1 : HasDerivAt (fun y => -(y - ωlo)) (-1) x := by
    have := ((hasDerivAt_id x).sub_const ωlo).neg
    exact this
  have h : HasDerivAt (fun y => 1 - Real.exp (-(y - ωlo))) (Real.exp (-(x - ωlo))) x := by
    have := (h1.exp).const_sub 1
    convert this using 1; ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact deFacto_expF_of_lt hy

theorem deFacto_expF_le {ωlo y : ℝ} : deFacto_expF ωlo y ≤ max 0 (y - ωlo) := by
  unfold deFacto_expF
  split_ifs with h
  · exact le_max_left _ _
  · have := Real.add_one_le_exp (-(y - ωlo)); exact le_trans (by linarith) (le_max_right _ _)

theorem deFacto_expF_lipschitz (ωlo y z : ℝ) (hzy : z ≤ y) :
    deFacto_expF ωlo y - deFacto_expF ωlo z ≤ 1 * (y - z) := by
  unfold deFacto_expF
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · have := Real.add_one_le_exp (-(y - ωlo)); linarith
  · have hz : 0 < z - ωlo := by linarith
    have e1 := Real.add_one_le_exp (-(y - z))
    have e2 : Real.exp (-(z - ωlo)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e3 : Real.exp (-(y - ωlo)) = Real.exp (-(z - ωlo)) * Real.exp (-(y - z)) := by
      rw [← Real.exp_add]; ring_nf
    have e4 : 0 < Real.exp (-(z - ωlo)) := Real.exp_pos _
    rw [e3]
    nlinarith

/-- An economy for Proposition 23.12: shifted exponential `F` with `ω̲ = −log 2`,
`φ^E_N = 4`, `φ^E_D = 1`, `φ^C = 1`, `η = 1`, `M = 1`, `β = 1/2`,
`R^e = 5/8 + (log 2)/8`, `R^c = 0`, `w^e = 0`, `w^c = 1/2`. -/
noncomputable def institutionsPersist_absorbingEconomy : PersistenceEconomy where
  F := deFacto_expF (-Real.log 2)
  f := deFacto_expDensity (-Real.log 2)
  φEN := 4
  φED := 1
  φCN := 1
  φCD := 1
  η := 1
  M := 1
  L := 20
  β := 1 / 2
  Re := 5 / 8 + Real.log 2 / 8
  Rc := 0
  we := 0
  wc := 1 / 2

/-- Acemoglu, Proposition 23.12, MS p. 1080 (non-vacuity): the absorbing economy, with
`θ̄ = (log 2)/4`, satisfies all hypotheses of `proposition_23_12`, so it has a symmetric MPE
with `p_N = 3/4` and `p_D = 0`. -/
theorem proposition_23_12_instance :
    IsSymmetricMPE institutionsPersist_absorbingEconomy (Real.log 2 / 4) 0 0 0 ∧
      institutionsPersist_absorbingEconomy.F
        (institutionsPersist_absorbingEconomy.φEN * institutionsPersist_absorbingEconomy.M *
          (Real.log 2 / 4)) = 3 / 4 ∧
      institutionsPersist_absorbingEconomy.F (-institutionsPersist_absorbingEconomy.η) = 0 := by
  have hl2 := Real.log_two_lt_d9
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (4 : ℝ) * 1 * (Real.log 2 / 4) = Real.log 2 := by ring
  have hexp : Real.exp (-(Real.log 2 - -Real.log 2)) = 1 / 4 := by
    rw [show -(Real.log 2 - -Real.log 2) = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg,
      Real.exp_add, Real.exp_log two_pos]; norm_num
  have hexp0 : Real.exp (-(4 * ((1 - 1) * (Real.log 2 / 4)) - -Real.log 2)) = 1 / 2 := by
    rw [show -(4 * ((1 - 1) * (Real.log 2 / 4)) - -Real.log 2) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hFx : deFacto_expF (-Real.log 2) (Real.log 2) = 3 / 4 := by
    rw [deFacto_expF_of_lt (by linarith), hexp]; norm_num
  have hB : (5 / 8 + Real.log 2 / 8 - 0 - 1 / 2 * (Real.log 2 / 4)) / (1 - 1 / 2 * (3 / 4)) =
      (1 : ℝ) := by
    field_simp; ring
  have h := proposition_23_12 institutionsPersist_absorbingEconomy (θ := Real.log 2 / 4)
    (fbar := 1) (ωlo := -Real.log 2) (ωs := -Real.log 2)
    (fun x hx => deFacto_expF_hasDerivAt hx) (fun x _ => Real.exp_pos _)
    (fun x hx => by
      simp only [institutionsPersist_absorbingEconomy]
      rw [deFacto_expF_of_lt hx]
      have : Real.exp (-(x - -Real.log 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      exact ⟨by linarith, by linarith [Real.exp_pos (-(x - -Real.log 2))]⟩)
    (fun x hx => by simp [institutionsPersist_absorbingEconomy, deFacto_expF, hx])
    (by simp only [institutionsPersist_absorbingEconomy, Ioc_self]
        intro a ha; simp at ha)
    (fun a _ b _ hab => by
      simp only [institutionsPersist_absorbingEconomy, deFacto_expDensity]
      exact Real.exp_lt_exp.2 (by linarith))
    (by linarith) (by simp only [institutionsPersist_absorbingEconomy]; linarith)
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy]) (by positivity)
    (by simp only [institutionsPersist_absorbingEconomy, deFacto_expDensity]
        rw [hx, hFx, hexp, hB]; norm_num)
    (by simp only [institutionsPersist_absorbingEconomy]; rw [hx]; linarith)
    (by simp only [institutionsPersist_absorbingEconomy, deFacto_expDensity]
        rw [hx, hFx, hexp0, hB]; norm_num)
    (fun t ht => by
      simp only [institutionsPersist_absorbingEconomy]
      rw [hx, hFx, hB, mul_one]
      have := (deFacto_expF_le (ωlo := -Real.log 2) (y := 1 * t - 1))
      have : max 0 (1 * t - 1 - -Real.log 2) ≤ t := max_le ht (by linarith)
      linarith)
    (by norm_num [institutionsPersist_absorbingEconomy])
    (fun y z hzy => deFacto_expF_lipschitz _ y z hzy)
    (by simp only [institutionsPersist_absorbingEconomy]; rw [hx, hFx]; norm_num)
  obtain ⟨hmpe, -, -, hD⟩ := h
  refine ⟨hmpe, ?_, hD⟩
  simp only [institutionsPersist_absorbingEconomy]; rw [hx, hFx]

end Proposition12

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Comparative statics of the persistence model: Proposition 23.13 (Acemoglu, pp. 1080–1082)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1, MS pp. 1080–1082, and
Exercises 23.19–23.20 (MS p. 1094).

With `φ^E_N = φ^E_D = φ` the equilibrium index `x* = φMθ*_N` solves (23.61)
`φ f[x*](ΔR + βη/(φM)) = 1` on the decreasing branch of `f`, and `θ*_D = (x* + η)/(φM)` (23.62),
`p* = F[x*]` (`equation_23_61`, `equation_23_62`, from `proposition_23_10`).

* The decreasing-branch solution of `c f(x) = 1` is strictly increasing in `c`
  (`institutionsPersist_branch_lt`); with `c = φΔR + βη/M` this gives all of Proposition 23.13:
  `proposition_23_13_deltaR`, `proposition_23_13_beta`, `proposition_23_13_eta`,
  `proposition_23_13_M` (direct effect, `ΔR` fixed), `proposition_23_13_phi` (for `p*`).
  Exercise 23.19: `exercise_23_19` (the four monotonicity claims for `p*` at once, via `c`).
* The text's corollaries `∂p*/∂λ < 0`, `∂p*/∂δ < 0` with `ΔR` of (23.38)
  (`institutionsPersist_p_anti_lambda`, `institutionsPersist_p_anti_delta`), and the total
  effect of `M` including `ΔR = (1 − λ)(1 − δ)AL/M` (`institutionsPersist_p_anti_M_total`).
* Exercise 23.20 (partial): with `φ^E_N > φ^E_D`, the elite's investments and both
  probabilities are strictly increasing in the equilibrium continuation benefit
  `B = ΔR + βΔV^E` (`exercise_23_20_partial`); how `B` itself moves with `ΔR`, `β`, `M` is a
  fixed-point question not formalised.
-/

namespace Acemoglu.PoliticalInstitutions

open Set

section Branch

/-- On the decreasing branch of `f`, the solution of `c f(x) = 1` is strictly increasing in
`c > 0`. -/
theorem institutionsPersist_branch_lt {f : ℝ → ℝ} {ωs x₁ x₂ c₁ c₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (h₁ : ωs ≤ x₁) (h₂ : ωs ≤ x₂) (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) (hf₁ : c₁ * f x₁ = 1) (hf₂ : c₂ * f x₂ = 1) : x₁ < x₂ := by
  by_contra hle
  have hle := not_lt.1 hle
  have hf : f x₁ ≤ f x₂ := hanti.antitoneOn (mem_Ici.2 h₂) (mem_Ici.2 h₁) hle
  have hfpos : 0 < f x₂ := by
    by_contra hneg
    have : c₂ * f x₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hneg)
    linarith
  have : c₁ * f x₁ < c₂ * f x₂ := by
    calc c₁ * f x₁ ≤ c₁ * f x₂ := mul_le_mul_of_nonneg_left hf hc₁.le
      _ < c₂ * f x₂ := mul_lt_mul_of_pos_right hc hfpos
  linarith

/-- The equilibrium index of Proposition 23.10: `x` lies on the decreasing branch and solves
(23.61), `φ f[x](ΔR + βη/(φM)) = 1`. -/
def institutionsPersist_IsEqmIndex (f : ℝ → ℝ) (ωs ΔR β η φ M x : ℝ) : Prop :=
  ωs ≤ x ∧ φ * f x * (ΔR + β * (η / (φ * M))) = 1

/-- Acemoglu, (23.61), MS p. 1081: in the symmetric MPE of Proposition 23.10,
`x* = φMθ*_N` is an equilibrium index. -/
theorem equation_23_61 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    institutionsPersist_IsEqmIndex E.f ωs (E.Re - E.Rc) E.β E.η E.φEN E.M
      (E.φEN * E.M * θEN) := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨-, -, -, -, hdv⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  obtain ⟨-, -, hfoc, -, hbr, -⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  rw [hdv] at hfoc
  exact ⟨hbr, hfoc⟩

/-- Acemoglu, (23.62), MS p. 1081: `φMθ*_D − η` is the same equilibrium index. -/
theorem equation_23_62 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    institutionsPersist_IsEqmIndex E.f ωs (E.Re - E.Rc) E.β E.η E.φEN E.M
      (E.φEN * E.M * θED - E.η) := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨-, -, -, -, hdv⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  obtain ⟨-, -, -, hfoc, -, hbr⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  rw [hdv, ← hφ] at hfoc
  rw [← hφ] at hbr
  exact ⟨hbr, hfoc⟩

/-- The equilibrium index is strictly increasing in `c = φΔR + βη/M`. -/
theorem institutionsPersist_index_lt {f : ℝ → ℝ} {ωs ΔR₁ β₁ η₁ φ₁ M₁ ΔR₂ β₂ η₂ φ₂ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs))
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR₁ β₁ η₁ φ₁ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR₂ β₂ η₂ φ₂ M₂ x₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hpos : 0 < φ₁ * ΔR₁ + β₁ * η₁ / M₁)
    (hc : φ₁ * ΔR₁ + β₁ * η₁ / M₁ < φ₂ * ΔR₂ + β₂ * η₂ / M₂) : x₁ < x₂ := by
  obtain ⟨hb₁, hf₁⟩ := h₁
  obtain ⟨hb₂, hf₂⟩ := h₂
  have e₁ : φ₁ * f x₁ * (ΔR₁ + β₁ * (η₁ / (φ₁ * M₁))) = (φ₁ * ΔR₁ + β₁ * η₁ / M₁) * f x₁ := by
    field_simp
  have e₂ : φ₂ * f x₂ * (ΔR₂ + β₂ * (η₂ / (φ₂ * M₂))) = (φ₂ * ΔR₂ + β₂ * η₂ / M₂) * f x₂ := by
    field_simp
  rw [e₁] at hf₁
  rw [e₂] at hf₂
  exact institutionsPersist_branch_lt hanti hb₁ hb₂ hpos hc hf₁ hf₂

end Branch

section Proposition13

/-- Acemoglu, Proposition 23.13 (`ΔR`), MS p. 1081: `θ*_N`, `θ*_D` and `p*` are strictly
increasing in `ΔR` (equilibrium indices `x = φMθ*_N` of (23.61)). -/
theorem proposition_23_13_deltaR {F f : ℝ → ℝ} {ωlo ωs ΔR₁ ΔR₂ β η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR₁ β η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR₂ β η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hR : 0 < ΔR₁) (hlt : ΔR₁ < ΔR₂) :
    x₁ / (φ * M) < x₂ / (φ * M) ∧ (x₁ + η) / (φ * M) < (x₂ + η) / (φ * M) ∧ F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ hφ hM hM
    (by positivity) (by have := mul_lt_mul_of_pos_left hlt hφ; linarith)
  have hφM : 0 < φ * M := by positivity
  exact ⟨div_lt_div_of_pos_right hlt' hφM, div_lt_div_of_pos_right (by linarith) hφM,
    hF hx₁ (lt_trans hx₁ hlt') hlt'⟩

/-- Acemoglu, Proposition 23.13 (`β`), MS p. 1081: `θ*_N`, `θ*_D`, `p*` strictly increase
in `β`. -/
theorem proposition_23_13_beta {F f : ℝ → ℝ} {ωlo ωs ΔR β₁ β₂ η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β₁ η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β₂ η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β₁) (hη : 0 < η) (hR : 0 < ΔR) (hlt : β₁ < β₂) :
    x₁ / (φ * M) < x₂ / (φ * M) ∧ (x₁ + η) / (φ * M) < (x₂ + η) / (φ * M) ∧ F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ hφ hM hM
    (by positivity) (by
      have : β₁ * η / M < β₂ * η / M :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hη) hM
      linarith)
  have hφM : 0 < φ * M := by positivity
  exact ⟨div_lt_div_of_pos_right hlt' hφM, div_lt_div_of_pos_right (by linarith) hφM,
    hF hx₁ (lt_trans hx₁ hlt') hlt'⟩

/-- Acemoglu, Proposition 23.13 (`η`), MS p. 1081: `θ*_N`, `θ*_D`, `p*` strictly increase
in the citizens' de jure advantage `η` (for `β > 0`). -/
theorem proposition_23_13_eta {F f : ℝ → ℝ} {ωlo ωs ΔR β η₁ η₂ φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β η₁ φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β η₂ φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 < β) (hη : 0 ≤ η₁) (hR : 0 < ΔR) (hlt : η₁ < η₂) :
    x₁ / (φ * M) < x₂ / (φ * M) ∧ (x₁ + η₁) / (φ * M) < (x₂ + η₂) / (φ * M) ∧ F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ hφ hM hM
    (by positivity) (by
      have : β * η₁ / M < β * η₂ / M :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hβ) hM
      linarith)
  have hφM : 0 < φ * M := by positivity
  exact ⟨div_lt_div_of_pos_right hlt' hφM, div_lt_div_of_pos_right (by linarith) hφM,
    hF hx₁ (lt_trans hx₁ hlt') hlt'⟩

/-- Acemoglu, Proposition 23.13 (`M`), MS p. 1081: `θ*_N`, `θ*_D`, `p*` strictly decrease in
the number of elites `M` (direct effect, `ΔR` held fixed; needs `β η > 0`). -/
theorem proposition_23_13_M {F f : ℝ → ℝ} {ωlo ωs ΔR β η φ M₁ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (hx₂0 : 0 ≤ x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ M₂ x₂)
    (hφ : 0 < φ) (hM : 0 < M₁) (hβ : 0 < β) (hη : 0 < η) (hR : 0 < ΔR) (hlt : M₁ < M₂) :
    x₂ / (φ * M₂) < x₁ / (φ * M₁) ∧ (x₂ + η) / (φ * M₂) < (x₁ + η) / (φ * M₁) ∧
      F x₂ < F x₁ := by
  have hM₂ : 0 < M₂ := lt_trans hM hlt
  have hlt' : x₂ < x₁ := institutionsPersist_index_lt hanti h₂ h₁ hφ hφ hM₂ hM
    (by positivity) (by
      have : β * η / M₂ < β * η / M₁ := div_lt_div_of_pos_left (by positivity) hM hlt
      linarith)
  have hφM₁ : 0 < φ * M₁ := by positivity
  have hφM : φ * M₁ < φ * M₂ := mul_lt_mul_of_pos_left hlt hφ
  refine ⟨?_, ?_, hF hx₂ (lt_trans hx₂ hlt') hlt'⟩
  · calc x₂ / (φ * M₂) ≤ x₂ / (φ * M₁) := div_le_div_of_nonneg_left hx₂0 hφM₁ hφM.le
      _ < x₁ / (φ * M₁) := div_lt_div_of_pos_right hlt' hφM₁
  · calc (x₂ + η) / (φ * M₂) ≤ (x₂ + η) / (φ * M₁) :=
          div_le_div_of_nonneg_left (by linarith) hφM₁ hφM.le
      _ < (x₁ + η) / (φ * M₁) := div_lt_div_of_pos_right (by linarith) hφM₁

/-- Acemoglu, Proposition 23.13 (`φ^E`), MS p. 1081: `p*` is strictly increasing in `φ^E`. -/
theorem proposition_23_13_phi {F f : ℝ → ℝ} {ωlo ωs ΔR β η φ₁ φ₂ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ₁ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ₂ M x₂)
    (hφ : 0 < φ₁) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hR : 0 < ΔR) (hlt : φ₁ < φ₂) :
    F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ (lt_trans hφ hlt) hM hM
    (by positivity) (by have := mul_lt_mul_of_pos_right hlt hR; linarith)
  exact hF hx₁ (lt_trans hx₁ hlt') hlt'

/-- Acemoglu, Exercise 23.19, MS p. 1094 (Proposition 23.13 for `p*`): `p* = F[x*]` is a
strictly increasing function of `c = φΔR + βη/M` alone; hence it increases with `ΔR`, `β`,
`η`, `φ` and decreases with `M` (`proposition_23_13_*` give the investments as well). -/
theorem exercise_23_19 {F f : ℝ → ℝ} {ωlo ωs ΔR₁ β₁ η₁ φ₁ M₁ ΔR₂ β₂ η₂ φ₂ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR₁ β₁ η₁ φ₁ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR₂ β₂ η₂ φ₂ M₂ x₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hpos : 0 < φ₁ * ΔR₁ + β₁ * η₁ / M₁)
    (hc : φ₁ * ΔR₁ + β₁ * η₁ / M₁ < φ₂ * ΔR₂ + β₂ * η₂ / M₂) : F x₁ < F x₂ := by
  have := institutionsPersist_index_lt hanti h₁ h₂ hφ₁ hφ₂ hM₁ hM₂ hpos hc
  exact hF hx₁ (lt_trans hx₁ this) this

/-- Acemoglu, MS p. 1081: with `ΔR = (1 − λ)(1 − δ)AL/M` (23.38), `∂p*/∂λ < 0`. -/
theorem institutionsPersist_p_anti_lambda {F f : ℝ → ℝ} {ωlo ωs lam₁ lam₂ δ A L β η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam₁ δ A L M - deFacto_Rc) β η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam₂ δ A L M - deFacto_Rc) β η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hlam : lam₂ < 1) (hδ : δ < 1)
    (hA : 0 < A) (hL : 0 < L) (hlt : lam₁ < lam₂) : F x₂ < F x₁ := by
  have hR₂ := (equation_23_38 hlam hδ hA hL hM).2
  have hlt' : deFacto_Re lam₂ δ A L M - deFacto_Rc < deFacto_Re lam₁ δ A L M - deFacto_Rc := by
    simp only [deFacto_Re, deFacto_Rc, sub_zero]
    have h2 : 0 < 1 - δ := by linarith
    apply div_lt_div_of_pos_right _ hM
    have : 0 < (1 - δ) * A * L := by positivity
    nlinarith
  exact proposition_23_13_deltaR hanti hF hx₂ h₂ h₁ hφ hM hβ hη hR₂ hlt' |>.2.2

/-- Acemoglu, MS p. 1081: with `ΔR` of (23.38), `∂p*/∂δ < 0`. -/
theorem institutionsPersist_p_anti_delta {F f : ℝ → ℝ} {ωlo ωs lam δ₁ δ₂ A L β η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ₁ A L M - deFacto_Rc) β η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ₂ A L M - deFacto_Rc) β η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hlam : lam < 1) (hδ : δ₂ < 1)
    (hA : 0 < A) (hL : 0 < L) (hlt : δ₁ < δ₂) : F x₂ < F x₁ := by
  have hR₂ := (equation_23_38 hlam hδ hA hL hM).2
  have hlt' : deFacto_Re lam δ₂ A L M - deFacto_Rc < deFacto_Re lam δ₁ A L M - deFacto_Rc := by
    simp only [deFacto_Re, deFacto_Rc, sub_zero]
    have h2 : 0 < 1 - lam := by linarith
    apply div_lt_div_of_pos_right _ hM
    have : 0 < (1 - lam) * A * L := by positivity
    nlinarith
  exact proposition_23_13_deltaR hanti hF hx₂ h₂ h₁ hφ hM hβ hη hR₂ hlt' |>.2.2

/-- Acemoglu, MS p. 1081: the total effect of `M` (direct, and through `ΔR = (1 − λ)(1 − δ)AL/M`)
on `p*` is negative. -/
theorem institutionsPersist_p_anti_M_total {F f : ℝ → ℝ}
    {ωlo ωs lam δ A L β η φ M₁ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ A L M₁ - deFacto_Rc) β η φ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ A L M₂ - deFacto_Rc) β η φ M₂ x₂)
    (hφ : 0 < φ) (hM : 0 < M₁) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hlam : lam < 1) (hδ : δ < 1)
    (hA : 0 < A) (hL : 0 < L) (hlt : M₁ < M₂) : F x₂ < F x₁ := by
  have hM₂ : 0 < M₂ := lt_trans hM hlt
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 0 < 1 - δ := by linarith
  have hK : 0 < (1 - lam) * (1 - δ) * A * L := by positivity
  have hlt' : x₂ < x₁ := by
    apply institutionsPersist_index_lt hanti h₂ h₁ hφ hφ hM₂ hM
    · simp only [deFacto_Re, deFacto_Rc, sub_zero]; positivity
    · simp only [deFacto_Re, deFacto_Rc, sub_zero]
      have e : ∀ m : ℝ, 0 < m → φ * ((1 - lam) * (1 - δ) * A * L / m) + β * η / m =
          (φ * ((1 - lam) * (1 - δ) * A * L) + β * η) / m := fun m hm => by field_simp
      rw [e M₂ hM₂, e M₁ hM]
      exact div_lt_div_of_pos_left (by positivity) hM hlt
  exact hF hx₂ (lt_trans hx₂ hlt') hlt'

end Proposition13

section Exercise20

/-- Acemoglu, Exercise 23.20 (partial), MS p. 1094: with `φ^E_N > φ^E_D` the FOCs (23.54)–(23.55)
read `φ^E_s f[x_s] B = 1` with the common continuation benefit `B = ΔR + βΔV^E`; both indices,
the investments `θ^E_N = x_N/(φ^E_N M)`, `θ^E_D = (x_D + η)/(φ^E_D M)` and both probabilities
`p_s = F[x_s]` are strictly increasing in `B`. (That the equilibrium `B` increases with `ΔR`
and `β` and decreases with `M` is a fixed-point statement that is not formalised.) -/
theorem exercise_23_20_partial {F f : ℝ → ℝ} {ωlo ωs φN φD η M B₁ B₂ xN₁ xN₂ xD₁ xD₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo))
    (hxN : ωlo < xN₁) (hxD : ωlo < xD₁)
    (hbN₁ : ωs ≤ xN₁) (hbN₂ : ωs ≤ xN₂) (hbD₁ : ωs ≤ xD₁) (hbD₂ : ωs ≤ xD₂)
    (hN₁ : φN * f xN₁ * B₁ = 1) (hN₂ : φN * f xN₂ * B₂ = 1)
    (hD₁ : φD * f xD₁ * B₁ = 1) (hD₂ : φD * f xD₂ * B₂ = 1)
    (hφN : 0 < φN) (hφD : 0 < φD) (hM : 0 < M) (hB : 0 < B₁) (hlt : B₁ < B₂) :
    xN₁ / (φN * M) < xN₂ / (φN * M) ∧ (xD₁ + η) / (φD * M) < (xD₂ + η) / (φD * M) ∧
      F xN₁ < F xN₂ ∧ F xD₁ < F xD₂ := by
  have hN : xN₁ < xN₂ := institutionsPersist_branch_lt hanti hbN₁ hbN₂ (by positivity)
    (mul_lt_mul_of_pos_left hlt hφN) (by linarith) (by linarith)
  have hD : xD₁ < xD₂ := institutionsPersist_branch_lt hanti hbD₁ hbD₂ (by positivity)
    (mul_lt_mul_of_pos_left hlt hφD) (by linarith) (by linarith)
  exact ⟨div_lt_div_of_pos_right hN (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity),
    hF hxN (lt_trans hxN hN) hN, hF hxD (lt_trans hxD hD) hD⟩

end Exercise20

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Captured democracy: Proposition 23.14 (Acemoglu, pp. 1082–1086)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.2, MS pp. 1082–1086. Political
institutions are durable: overturning the regime needs an extra margin `ξ > 0` of de facto power.

* The elite's objectives (23.64) and (23.67) (`capturedDemocracy_payoff`, with `σ = −ξ` in
  democracy and `σ = ξ` in nondemocracy) and their first-order conditions (23.65), (23.68):
  `equation_23_65`, `equation_23_68`.
* Proposition 23.14 (`proposition_23_14`): from the interior FOCs, with `f` strictly decreasing
  on the support, `ΔR > 0`, `ξ > 0` and `ΔV^E > 0`, we get the regime-switching structure
  `1 > p̂_N > p̂_D > 0` and captured democracy `0 < p_N < p_D < 1`. The book's proof uses
  `ΔV^E > 0` without establishing it; without it the FOC system can give `p_D < p_N`
  (`proposition_23_14_needs_deltaV_pos`, exponential density, `ΔV^E = −1`).
* `p̂_N > p_N` and `p̂_D < p_D` (`capturedDemocracy_hat_vs_plain`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set

section Objectives

/-- Acemoglu, (23.64) and (23.67), MS p. 1084: the elite agent's one-period objective in the
durable-institutions model. With index `x`, the elite get `R^e` with probability `F[x]` and
keep or gain the political system with probability `F[x + σ]` (`σ = −ξ` in democracy, (23.63);
`σ = ξ` in nondemocracy, (23.66)). -/
def capturedDemocracy_payoff (F : ℝ → ℝ) (x σ t Re Rc β VN VD : ℝ) : ℝ :=
  -t + F x * Re + (1 - F x) * Rc + F (x + σ) * (β * VN) + (1 - F (x + σ)) * (β * VD)

theorem capturedDemocracy_hasDerivAt {F f : ℝ → ℝ} {a φ σ Re Rc β VN VD t : ℝ}
    (hF1 : HasDerivAt F (f (a + φ * t)) (a + φ * t))
    (hF2 : HasDerivAt F (f (a + φ * t + σ)) (a + φ * t + σ)) :
    HasDerivAt (fun s => capturedDemocracy_payoff F (a + φ * s) σ s Re Rc β VN VD)
      (-1 + φ * f (a + φ * t) * (Re - Rc) + β * φ * f (a + φ * t + σ) * (VN - VD)) t := by
  have hlin : HasDerivAt (fun s => a + φ * s) φ t := by
    simpa using ((hasDerivAt_id t).const_mul φ).const_add a
  have hlin2 : HasDerivAt (fun s => a + φ * s + σ) φ t := hlin.add_const σ
  have h1 : HasDerivAt (fun s => F (a + φ * s)) (f (a + φ * t) * φ) t := hF1.comp t hlin
  have h2 : HasDerivAt (fun s => F (a + φ * s + σ)) (f (a + φ * t + σ) * φ) t := hF2.comp t hlin2
  have h := ((((h1.mul_const (Re - Rc)).add (h2.mul_const (β * VN - β * VD))).const_add
    (Rc + β * VD)).sub (hasDerivAt_id t))
  have heq : (fun s => capturedDemocracy_payoff F (a + φ * s) σ s Re Rc β VN VD) =
      fun s => Rc + β * VD + (F (a + φ * s) * (Re - Rc) + F (a + φ * s + σ) * (β * VN - β * VD))
        - id s := by
    funext s; unfold capturedDemocracy_payoff; simp only [id]; ring
  rw [heq]
  convert h using 1
  ring

/-- Acemoglu, (23.65), MS p. 1084: the derivative of (23.64) in own investment is
`−1 + φ^E f[φ^E((M − 1)θ^E_D + θ_i) − η] ΔR + βφ^E f[φ^E((M − 1)θ^E_D + θ_i) − η − ξ] ΔV^E`;
at the symmetric point it vanishes iff (23.65) holds. -/
theorem equation_23_65 {F f : ℝ → ℝ} {φ M θD η ξ Re Rc β VN VD t : ℝ}
    (hF1 : HasDerivAt F (f (φ * ((M - 1) * θD + t) - η)) (φ * ((M - 1) * θD + t) - η))
    (hF2 : HasDerivAt F (f (φ * ((M - 1) * θD + t) - η - ξ)) (φ * ((M - 1) * θD + t) - η - ξ)) :
    HasDerivAt (fun s => capturedDemocracy_payoff F (φ * ((M - 1) * θD + s) - η) (-ξ) s Re Rc β
        VN VD)
      (-1 + φ * f (φ * ((M - 1) * θD + t) - η) * (Re - Rc) +
        β * φ * f (φ * ((M - 1) * θD + t) - η - ξ) * (VN - VD)) t := by
  have e : ∀ s, φ * ((M - 1) * θD + s) - η = (φ * ((M - 1) * θD) - η) + φ * s := fun s => by
    ring
  simp only [e] at hF1 hF2 ⊢
  exact capturedDemocracy_hasDerivAt hF1 hF2

/-- Acemoglu, (23.68), MS p. 1084: the derivative of (23.67) in own investment is
`−1 + φ^E f[φ^E((M − 1)θ^E_N + θ_i)] ΔR + βφ^E f[φ^E((M − 1)θ^E_N + θ_i) + ξ] ΔV^E`. -/
theorem equation_23_68 {F f : ℝ → ℝ} {φ M θN ξ Re Rc β VN VD t : ℝ}
    (hF1 : HasDerivAt F (f (φ * ((M - 1) * θN + t))) (φ * ((M - 1) * θN + t)))
    (hF2 : HasDerivAt F (f (φ * ((M - 1) * θN + t) + ξ)) (φ * ((M - 1) * θN + t) + ξ)) :
    HasDerivAt (fun s => capturedDemocracy_payoff F (φ * ((M - 1) * θN + s)) ξ s Re Rc β VN VD)
      (-1 + φ * f (φ * ((M - 1) * θN + t)) * (Re - Rc) +
        β * φ * f (φ * ((M - 1) * θN + t) + ξ) * (VN - VD)) t := by
  have e : ∀ s, φ * ((M - 1) * θN + s) = φ * ((M - 1) * θN) + φ * s := fun s => by ring
  simp only [e] at hF1 hF2 ⊢
  exact capturedDemocracy_hasDerivAt hF1 hF2

end Objectives

section Proposition14

/-- Acemoglu, Proposition 23.14, MS p. 1085, corrected: suppose the interior FOCs (23.65) at
`x_D = φMθ^E_D − η` and (23.68) at `x_N = φMθ^E_N` hold, `f` is strictly decreasing on the
support `(ωlo, ∞)` (the assumption `f' < 0` of Section 23.5.2), `F` is strictly increasing
with values in `(0, 1)` there, `x_N`, `x_D − ξ` lie in the support, `ξ > 0`, `ΔR > 0`, and
`ΔV^E > 0` (assumed, not derived, in the book). Then `1 > p̂_N > p̂_D > 0` and
`0 < p_N < p_D < 1`, where `p_s = F[x_s]`, `p̂_N = F[x_N + ξ]`, `p̂_D = F[x_D − ξ]`. -/
theorem proposition_23_14 {F f : ℝ → ℝ} {ωlo φ ξ β ΔR ΔV xN xD : ℝ}
    (hanti : StrictAntiOn f (Ioi ωlo)) (hF : StrictMonoOn F (Ioi ωlo))
    (hFb : ∀ x, ωlo < x → 0 < F x ∧ F x < 1)
    (hxN : ωlo < xN) (hxD : ωlo < xD - ξ) (hξ : 0 < ξ) (hφ : 0 < φ) (hβ : 0 < β)
    (hR : 0 < ΔR) (hΔV : 0 < ΔV)
    (h2365 : φ * f xD * ΔR + β * φ * f (xD - ξ) * ΔV = 1)
    (h2368 : φ * f xN * ΔR + β * φ * f (xN + ξ) * ΔV = 1) :
    F (xN + ξ) < 1 ∧ F (xD - ξ) < F (xN + ξ) ∧ 0 < F (xD - ξ) ∧
      0 < F xN ∧ F xN < F xD ∧ F xD < 1 := by
  have hxD' : ωlo < xD := by linarith
  have hxNξ : ωlo < xN + ξ := by linarith
  have hc : 0 < β * φ * ΔV := by positivity
  have hd : 0 < φ * ΔR := by positivity
  -- p_D > p_N
  have hlt : xN < xD := by
    by_contra hle
    have hle := not_lt.1 hle
    have h1 : f xN ≤ f xD := hanti.antitoneOn hxD' hxN hle
    have h2 : f (xD - ξ) ≤ f (xN + ξ) := by
      have : φ * ΔR * (f xN - f xD) = β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) := by linarith
      have h3 : φ * ΔR * (f xN - f xD) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
      by_contra h4
      have : 0 < β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) := mul_pos hc (by linarith)
      linarith
    have h5 : xN + ξ ≤ xD - ξ := by
      by_contra h6
      have := hanti hxD hxNξ (not_le.1 h6)
      linarith
    linarith
  -- p̂_N > p̂_D
  have hlt2 : xD - ξ < xN + ξ := by
    have h1 : f xD < f xN := hanti hxN hxD' hlt
    have h2 : f (xN + ξ) < f (xD - ξ) := by
      have : φ * ΔR * (f xN - f xD) = β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) := by linarith
      have h3 : 0 < φ * ΔR * (f xN - f xD) := mul_pos hd (by linarith)
      by_contra h4
      have : β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
      linarith
    by_contra h6
    have := hanti.antitoneOn hxNξ hxD (not_lt.1 h6)
    linarith
  exact ⟨(hFb _ hxNξ).2, hF hxD hxNξ hlt2, (hFb _ hxD).1, (hFb _ hxN).1, hF hxN hxD' hlt,
    (hFb _ hxD').2⟩

/-- The probability of keeping the political system exceeds that of controlling economic
institutions in nondemocracy, and falls short of it in democracy: `p̂_N > p_N`, `p̂_D < p_D`. -/
theorem capturedDemocracy_hat_vs_plain {F : ℝ → ℝ} {ωlo ξ xN xD : ℝ}
    (hF : StrictMonoOn F (Ioi ωlo)) (hxN : ωlo < xN) (hxD : ωlo < xD - ξ) (hξ : 0 < ξ) :
    F xN < F (xN + ξ) ∧ F (xD - ξ) < F xD :=
  ⟨hF hxN (show ωlo < xN + ξ by linarith) (by linarith),
    hF hxD (show ωlo < xD by linarith) (by linarith)⟩

/-- The hypothesis `ΔV^E > 0` cannot be dropped from the proof of Proposition 23.14: with the
strictly decreasing density `f(x) = e^{−x}`, `φ = 1`, `β = 1/2`, `ΔR = 3`, `ξ = log 2` and
`ΔV^E = −1`, the FOCs (23.65), (23.68) hold at `x_D = log 2`, `x_N = log(11/4)`, and
`x_D < x_N` (so `p_D < p_N` for any strictly increasing `F`: no capture). -/
theorem proposition_23_14_needs_deltaV_pos :
    let f := fun x : ℝ => Real.exp (-x)
    1 * f (Real.log 2) * 3 + 1 / 2 * 1 * f (Real.log 2 - Real.log 2) * (-1) = 1 ∧
      1 * f (Real.log (11 / 4)) * 3 + 1 / 2 * 1 * f (Real.log (11 / 4) + Real.log 2) * (-1) = 1 ∧
      Real.log 2 < Real.log (11 / 4) := by
  intro f
  refine ⟨?_, ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · simp only [f, sub_self, Real.exp_zero, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · simp only [f]
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.exp_neg, Real.exp_neg,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num

end Proposition14

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Acemoglu–Robinson model of democratisation: Exercise 23.15 (partial)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 23.15, MS pp. 1093–1094 (the
verbal model of Section 23.4.4, MS pp. 1064–1068). A share `λ < 1/2` of rich agents with income
`θ/λ`, poor agents with income `(1 − θ)/(1 − λ)` (`θ > λ`); a linear tax `τ` redistributed
lump sum; income can be hidden at a loss `φ`; after a revolution the poor get `μ/(1 − λ)` each
and the rich nothing.

* Net income `democratisation_netIncome` (nobody hides iff `τ ≤ φ`): the poor's preferred tax
  is `φ` (`exercise_23_15_2_poor_tax`), the rich's is `0` (`exercise_23_15_2_rich_tax`).
* Part (2), `μ^l < 1 − θ`: no revolution threat even without taxes, and the rich strictly lose
  from extending the franchise (`exercise_23_15_2`).
* Part (3), `μ^l ∈ (1 − θ, (1 − φ)(1 − θ) + φ(1 − λ))`: revolution beats the untaxed status
  quo but not permanent redistribution at `τ = φ` (`exercise_23_15_3`); above the upper bound
  no tax prevents revolution (`exercise_23_15_3_bound_needed`).
* Part (6): values of temporary (Markov) concessions in a two-state `μ` process
  (`democratisation_concession_bellman`); when the concession value is below the revolution
  value and democracy's is not, only franchise extension prevents revolution and the rich
  prefer it (`exercise_23_15_6`); a parameter instance (`exercise_23_15_6_instance`).
* Not formalised: the definition of MPE in part (1) as a game object, the non-Markovian
  (subgame perfect) constructions of parts (4) and (7), and the discussions (5), (8).
-/

namespace Acemoglu.PoliticalInstitutions

section Democratisation

/-- Net income of an agent with pre-tax income `y` under the tax `τ` when income can be hidden
at cost `φ`: if `τ ≤ φ` nobody hides and the lump-sum transfer is `τ` (average income is `1`);
otherwise everyone hides and there is no revenue. -/
noncomputable def democratisation_netIncome (φ τ y : ℝ) : ℝ :=
  if τ ≤ φ then (1 - τ) * y + τ else (1 - φ) * y

/-- Poor income `(1 − θ)/(1 − λ)`. -/
noncomputable def democratisation_poorIncome (θ lam : ℝ) : ℝ := (1 - θ) / (1 - lam)

/-- Rich income `θ/λ`. -/
noncomputable def democratisation_richIncome (θ lam : ℝ) : ℝ := θ / lam

theorem democratisation_poorIncome_lt_one {θ lam : ℝ} (hlam : lam < 1) (hθ : lam < θ) :
    democratisation_poorIncome θ lam < 1 := by
  unfold democratisation_poorIncome; rw [div_lt_one (by linarith)]; linarith

theorem democratisation_richIncome_gt_one {θ lam : ℝ} (hlam : 0 < lam) (hθ : lam < θ) :
    1 < democratisation_richIncome θ lam := by
  unfold democratisation_richIncome; rw [one_lt_div hlam]; exact hθ

theorem democratisation_netIncome_of_le {φ τ y : ℝ} (h : τ ≤ φ) :
    democratisation_netIncome φ τ y = (1 - τ) * y + τ := by
  simp [democratisation_netIncome, h]

theorem democratisation_netIncome_of_lt {φ τ y : ℝ} (h : φ < τ) :
    democratisation_netIncome φ τ y = (1 - φ) * y := by
  simp [democratisation_netIncome, not_le.2 h]

/-- Acemoglu, Exercise 23.15(2), MS p. 1093: an agent with income `y < 1` (a poor agent)
strictly prefers `τ = φ` to any other `τ ∈ [0, 1]` (`φ ∈ (0, 1)`). -/
theorem exercise_23_15_2_poor_tax {φ τ y : ℝ} (hφ0 : 0 < φ) (hy : y < 1) (hτφ : τ ≠ φ) :
    democratisation_netIncome φ τ y < democratisation_netIncome φ φ y := by
  rw [democratisation_netIncome_of_le le_rfl]
  rcases le_or_gt τ φ with h | h
  · rw [democratisation_netIncome_of_le h]
    have : τ < φ := lt_of_le_of_ne h hτφ
    nlinarith
  · rw [democratisation_netIncome_of_lt h]
    nlinarith

/-- Acemoglu, Exercise 23.15(2), MS p. 1093: an agent with income `y ≥ 1` (a rich agent)
prefers `τ = 0` to any `τ ∈ [0, 1]`. -/
theorem exercise_23_15_2_rich_tax {φ τ y : ℝ} (hφ0 : 0 ≤ φ) (hy : 1 ≤ y) (hτ0 : 0 ≤ τ) :
    democratisation_netIncome φ τ y ≤ democratisation_netIncome φ 0 y := by
  rw [democratisation_netIncome_of_le hφ0]
  rcases le_or_gt τ φ with h | h
  · rw [democratisation_netIncome_of_le h]; nlinarith
  · rw [democratisation_netIncome_of_lt h]; nlinarith

/-- Acemoglu, Exercise 23.15(2), MS p. 1093: if `μ^l < 1 − θ`, a revolution is worse for the
poor than the untaxed status quo forever, `μ^l/((1 − λ)(1 − β)) < y^p/(1 − β)`, so there is no
threat; and the rich strictly lose from extending the franchise (then `τ = φ` forever):
`(y^r(φ))/(1 − β) < y^r/(1 − β)`. Hence in the MPE there is no taxation and no extension. -/
theorem exercise_23_15_2 {θ lam φ β μl : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2)
    (hθ : lam < θ) (hφ0 : 0 < φ) (hβ : β < 1) (hμ : μl < 1 - θ) :
    μl / (1 - lam) / (1 - β) < democratisation_netIncome φ 0 (democratisation_poorIncome θ lam) /
        (1 - β) ∧
      democratisation_netIncome φ φ (democratisation_richIncome θ lam) / (1 - β) <
        democratisation_netIncome φ 0 (democratisation_richIncome θ lam) / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  have h1l : 0 < 1 - lam := by linarith
  have hr := democratisation_richIncome_gt_one hlam0 hθ
  constructor
  · apply div_lt_div_of_pos_right _ h1β
    rw [democratisation_netIncome_of_le hφ0.le]
    unfold democratisation_poorIncome
    simp only [sub_zero, one_mul, add_zero]
    exact div_lt_div_of_pos_right hμ h1l
  · apply div_lt_div_of_pos_right _ h1β
    rw [democratisation_netIncome_of_le le_rfl, democratisation_netIncome_of_le hφ0.le]
    nlinarith

/-- Acemoglu, Exercise 23.15(3), MS p. 1093: for `1 − θ < μ^l < (1 − φ)(1 − θ) + φ(1 − λ)` the
poor would revolt against the untaxed status quo, but permanent redistribution at `τ = φ`
(by the rich, or by the poor after extension of the franchise) gives them more than a
revolution. -/
theorem exercise_23_15_3 {θ lam φ μl : ℝ} (hlam : lam < 1) (hφ0 : 0 < φ)
    (hlo : 1 - θ < μl) (hhi : μl < (1 - φ) * (1 - θ) + φ * (1 - lam)) :
    democratisation_netIncome φ 0 (democratisation_poorIncome θ lam) < μl / (1 - lam) ∧
      μl / (1 - lam) < democratisation_netIncome φ φ (democratisation_poorIncome θ lam) := by
  have h1l : 0 < 1 - lam := by linarith
  rw [democratisation_netIncome_of_le hφ0.le, democratisation_netIncome_of_le le_rfl]
  unfold democratisation_poorIncome
  simp only [sub_zero, one_mul, add_zero]
  refine ⟨div_lt_div_of_pos_right hlo h1l, ?_⟩
  rw [div_lt_iff₀ h1l]
  have : ((1 - φ) * ((1 - θ) / (1 - lam)) + φ) * (1 - lam) =
      (1 - φ) * (1 - θ) + φ * (1 - lam) := by field_simp
  linarith

/-- Acemoglu, Exercise 23.15(3), MS p. 1093 (why the upper bound is needed): if
`μ^l ≥ (1 − φ)(1 − θ) + φ(1 − λ)`, no tax rate `τ ∈ [0, 1]` gives the poor more than a
revolution. -/
theorem exercise_23_15_3_bound_needed {θ lam φ τ μl : ℝ} (hlam : lam < 1) (hθ : lam < θ)
    (hφ0 : 0 < φ)
    (hhi : (1 - φ) * (1 - θ) + φ * (1 - lam) ≤ μl) :
    democratisation_netIncome φ τ (democratisation_poorIncome θ lam) ≤ μl / (1 - lam) := by
  have h1l : 0 < 1 - lam := by linarith
  have hle : democratisation_netIncome φ τ (democratisation_poorIncome θ lam) ≤
      democratisation_netIncome φ φ (democratisation_poorIncome θ lam) := by
    rcases eq_or_ne τ φ with h | h
    · rw [h]
    · exact (exercise_23_15_2_poor_tax hφ0 (democratisation_poorIncome_lt_one hlam hθ) h).le
  refine le_trans hle ?_
  rw [democratisation_netIncome_of_le le_rfl]
  unfold democratisation_poorIncome
  rw [le_div_iff₀ h1l]
  have : ((1 - φ) * ((1 - θ) / (1 - lam)) + φ) * (1 - lam) =
      (1 - φ) * (1 - θ) + φ * (1 - lam) := by field_simp
  linarith

/-- Acemoglu, Exercise 23.15(6), MS p. 1094: values of a Markov concession (tax `φ` only when
`μ = μ^h`, which arrives with probability `q`): with `W = (q y_φ + (1 − q) y_0)/(1 − β)`,
`V_h = y_φ + βW` and `V_l = y_0 + βW` solve the poor's Bellman equations. -/
theorem democratisation_concession_bellman {β q yφ y0 : ℝ} (hβ : β < 1) :
    let W := (q * yφ + (1 - q) * y0) / (1 - β)
    yφ + β * W = yφ + β * (q * (yφ + β * W) + (1 - q) * (y0 + β * W)) ∧
      y0 + β * W = y0 + β * (q * (yφ + β * W) + (1 - q) * (y0 + β * W)) := by
  intro W
  have hβ' : 1 - β ≠ 0 := by linarith
  have h1 : (1 - β) * W = q * yφ + (1 - q) * y0 := by
    simp only [W]; field_simp
  clear_value W
  constructor <;> linear_combination β * h1

/-- Acemoglu, Exercise 23.15(6), MS p. 1094: in the high state, if the value of a temporary
(Markov) concession `V_h` is below the poor's revolution value `R = μ^h/((1 − λ)(1 − β))` while
the value of democracy (`τ = φ` forever) is not, then only extending the franchise prevents a
revolution, and the rich prefer extension (positive income forever) to revolution (zero). -/
theorem exercise_23_15_6 {θ lam φ β q μh : ℝ} (hlam0 : 0 < lam) (hθ : lam < θ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hβ : β < 1)
    (hconc : democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
      β * ((q * democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
        (1 - q) * democratisation_netIncome φ 0 (democratisation_poorIncome θ lam)) / (1 - β)) <
      μh / ((1 - lam) * (1 - β)))
    (hdem : μh / ((1 - lam) * (1 - β)) ≤
      democratisation_netIncome φ φ (democratisation_poorIncome θ lam) / (1 - β)) :
    (democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
      β * ((q * democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
        (1 - q) * democratisation_netIncome φ 0 (democratisation_poorIncome θ lam)) / (1 - β)) <
      μh / ((1 - lam) * (1 - β))) ∧
    μh / ((1 - lam) * (1 - β)) ≤
      democratisation_netIncome φ φ (democratisation_poorIncome θ lam) / (1 - β) ∧
    0 < democratisation_netIncome φ φ (democratisation_richIncome θ lam) / (1 - β) := by
  refine ⟨hconc, hdem, ?_⟩
  have hr := democratisation_richIncome_gt_one hlam0 hθ
  rw [democratisation_netIncome_of_le le_rfl]
  apply div_pos _ (by linarith)
  nlinarith

/-- Acemoglu, Exercise 23.15(6) (non-vacuity): with `λ = 1/4`, `θ = 1/2`, `φ = 1/2`,
`β = 9/10`, `q = 1/10`, `μ^h = 3/5` (and `μ^l = 1/10`, so `μ^h > 1 − θ > μ^l`) the hypotheses
hold: `V_h = 419/60 < R = 8 ≤ D = 25/3`. -/
theorem exercise_23_15_6_instance :
    democratisation_netIncome (1 / 2) (1 / 2) (democratisation_poorIncome (1 / 2) (1 / 4)) +
      9 / 10 * ((1 / 10 * democratisation_netIncome (1 / 2) (1 / 2)
        (democratisation_poorIncome (1 / 2) (1 / 4)) + (1 - 1 / 10) *
        democratisation_netIncome (1 / 2) 0 (democratisation_poorIncome (1 / 2) (1 / 4))) /
        (1 - 9 / 10)) < 3 / 5 / ((1 - 1 / 4) * (1 - 9 / 10)) ∧
    3 / 5 / ((1 - 1 / 4) * (1 - 9 / 10)) ≤
      democratisation_netIncome (1 / 2) (1 / 2) (democratisation_poorIncome (1 / 2) (1 / 4)) /
        (1 - 9 / 10) ∧
    (3 : ℝ) / 5 > 1 - 1 / 2 ∧ (1 : ℝ) - 1 / 2 > 1 / 10 := by
  norm_num [democratisation_netIncome, democratisation_poorIncome]

end Democratisation

end Acemoglu.PoliticalInstitutions

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Propositions 23.10 and 23.11 are false as printed for `M > 1` (Acemoglu, pp. 1077–1080)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1, MS pp. 1077–1080
(Correction 20 of this project). The proofs of Propositions 23.10–23.11 rule out
`θ^E_N = 0` using Condition 23.3, which presumes `ΔR + βΔV^E ≥ ΔR`. When `ΔV^E < 0` and
`M > 1` there is a *corner* symmetric MPE: the elite do not invest in nondemocracy
(`θ^E_N = 0`, below the mode of `f`), while in democracy the other elites' investments put the
power index beyond the mode, where the FOC holds.

* Shifted distributions keep the shape assumptions: `deFacto_shape_shift`.
* The logistic density compared with its value at `log q`: `deFacto_logisticDensity_le_log`,
  `deFacto_logisticDensity_ge_log`.
* A three-piece sign argument for the derivative: `institutionsPersist_threePiece`; for the
  logistic shifted by `log(5/2)`: `F(u) − F(0) ≤ (12/49)u` for `u ≥ 0`
  (`institutionsPersist_cornerF_secant`), although `max f = 1/4 > 12/49`.
* Sufficient conditions for a corner symmetric MPE with `θ^E_N = θ^C = 0`, `θ^E_D ≥ 0`
  (global optimality of every action): `institutionsPersist_corner_mpe`.
* The counterexample to Proposition 23.10 (`φ^E_N = φ^E_D = 1`, `M = 50`, logistic `F`
  shifted by `log(5/2)`, `η = log(51/50)`, `β = 9/10`): Condition 23.3 holds, the corner MPE
  has `p_N = 2/7 ≠ p_D = 4/7` and `ΔV^E < 0` (`proposition_23_10_corner_instance`); the
  printed statement is false (`proposition_23_10_printed_false`), and the MPE is not unique,
  since the interior MPE of `proposition_23_10_exists` also exists
  (`proposition_23_10_printed_not_unique`).
* The counterexample to Proposition 23.11 (`φ^E_N = 245/243 > φ^E_D = 1`): a corner MPE with
  `p_D = 5/9 > p_N = 2/7` (`proposition_23_11_corner_instance`,
  `proposition_23_11_printed_false`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology

section ShiftedLogistic

/-- The shape assumptions of MS p. 1072 are invariant under shifting the distribution:
`x ↦ F(x − c)` has support `(ωlo + c, ∞)` and mode `ωs + c`. -/
theorem deFacto_shape_shift {F f : ℝ → ℝ} {ωlo ωs : ℝ} (c : ℝ)
    (h : deFacto_ShapeAssumptions F f ωlo ωs) :
    deFacto_ShapeAssumptions (fun x => F (x - c)) (fun x => f (x - c)) (ωlo + c) (ωs + c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun x hx => (h1 (x - c) (by linarith)).comp_sub_const x c,
    fun x hx => h2 (x - c) (by linarith), fun x hx => h3 (x - c) (by linarith), ?_, ?_, ?_, ?_⟩
  · exact h4.comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx => mem_Ioi.2 (by have := mem_Ioi.1 hx; linarith))
  · intro x hx y hy hxy
    exact h5 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  · intro x hx y hy hxy
    exact h6 (mem_Ici.2 (by linarith [mem_Ici.1 hx])) (mem_Ici.2 (by linarith [mem_Ici.1 hy]))
      (by linarith)
  · have : Tendsto (fun x : ℝ => x - c) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
    exact h7.comp this

/-- The logistic density is at most its value at `log q` (`q ≥ 1`) when `|x| ≥ log q`. -/
theorem deFacto_logisticDensity_le_log {x q : ℝ} (hq : 1 ≤ q) (h : Real.log q ≤ |x|) :
    deFacto_logisticDensity x ≤ deFacto_logisticDensity (Real.log q) := by
  rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
  have : Real.cosh (Real.log q) ≤ Real.cosh x := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.log_nonneg hq)]; exact h
  apply one_div_le_one_div_of_le (by positivity); linarith

/-- The logistic density is at least its value at `log q` (`q ≥ 1`) when `|x| ≤ log q`. -/
theorem deFacto_logisticDensity_ge_log {x q : ℝ} (hq : 1 ≤ q) (h : |x| ≤ Real.log q) :
    deFacto_logisticDensity (Real.log q) ≤ deFacto_logisticDensity x := by
  rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
  have : Real.cosh x ≤ Real.cosh (Real.log q) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.log_nonneg hq)]; exact h
  apply one_div_le_one_div_of_le (by positivity); linarith

/-- A function whose derivative is `≤ 0` on `[0, a₁]`, `≥ 0` on `[a₁, a₂]` and `≤ 0` on
`[a₂, ∞)` is bounded on `[0, ∞)` by its value at `0`, provided `h a₂ ≤ h 0`. -/
theorem institutionsPersist_threePiece {h h' : ℝ → ℝ} {a1 a2 : ℝ} (h0 : 0 ≤ a1)
    (h12 : a1 ≤ a2) (hd : ∀ x, HasDerivAt h (h' x) x)
    (hA : ∀ x, 0 ≤ x → x ≤ a1 → h' x ≤ 0) (hB : ∀ x, a1 ≤ x → x ≤ a2 → 0 ≤ h' x)
    (hC : ∀ x, a2 ≤ x → h' x ≤ 0) (hend : h a2 ≤ h 0) : ∀ u, 0 ≤ u → h u ≤ h 0 := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hAn : AntitoneOn h (Icc 0 a1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a1) hcont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx; rw [interior_Icc] at hx; exact hA x hx.1.le hx.2.le
  have hBm : MonotoneOn h (Icc a1 a2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a1 a2) hcont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx; rw [interior_Icc] at hx; exact hB x hx.1.le hx.2.le
  have hCa : AntitoneOn h (Ici a2) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a2) hcont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx; rw [interior_Ici] at hx; exact hC x (le_of_lt hx)
  intro u hu
  rcases le_total u a1 with h1 | h1
  · exact hAn ⟨le_refl 0, h0⟩ ⟨hu, h1⟩ hu
  rcases le_total u a2 with h2 | h2
  · exact le_trans (hBm ⟨h1, h2⟩ ⟨h12, le_refl a2⟩ h2) hend
  · exact le_trans (hCa (mem_Ici.2 (le_refl a2)) (mem_Ici.2 h2) h2) hend

theorem institutionsPersist_log_ten_thirds : 7 / 6 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 6) (by norm_num) (by norm_num)
  have : Real.exp (7 / 6) = Real.exp 1 * Real.exp (1 / 6) := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  have h3 : 0 < Real.exp (1 / 6) := Real.exp_pos _
  norm_num at h1 h2 ⊢
  nlinarith

theorem institutionsPersist_log_split :
    Real.log (15 / 8) = Real.log (5 / 2) - Real.log (4 / 3) ∧
      Real.log (10 / 3) = Real.log (5 / 2) + Real.log (4 / 3) ∧
      (0 : ℝ) - Real.log (5 / 2) = Real.log (2 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [zero_sub, ← Real.log_inv]; norm_num

/-- The secant bound behind the corner `θ^E_N = 0`: for the logistic shifted by `c = log(5/2)`,
`F(u) − F(0) ≤ (12/49) u` for all `u ≥ 0`, although `f` exceeds `12/49` on
`(log(15/8), log(10/3))`. -/
theorem institutionsPersist_cornerF_secant (u : ℝ) (hu : 0 ≤ u) :
    deFacto_logisticF (u - Real.log (5 / 2)) - deFacto_logisticF (0 - Real.log (5 / 2)) ≤
      12 / 49 * u := by
  obtain ⟨h15, h10, h0⟩ := institutionsPersist_log_split
  have hq : (1 : ℝ) ≤ 4 / 3 := by norm_num
  have hk : deFacto_logisticDensity (Real.log (4 / 3)) = 12 / 49 := by
    rw [deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hl43 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg hq
  set c := Real.log (5 / 2)
  set g := fun x => deFacto_logisticF (x - c) - 12 / 49 * x with hg
  have hd : ∀ x, HasDerivAt g (deFacto_logisticDensity (x - c) - 12 / 49) x := fun x => by
    have h1 := (deFacto_logistic_hasDerivAt (x - c)).comp_sub_const x c
    have h2 := (hasDerivAt_id x).const_mul (12 / 49 : ℝ)
    have h3 := h1.sub h2
    simp only [id, mul_one] at h3
    exact h3
  have key := institutionsPersist_threePiece (h := g) (a1 := Real.log (15 / 8))
    (a2 := Real.log (10 / 3)) (Real.log_nonneg (by norm_num))
    (Real.log_le_log (by norm_num) (by norm_num)) hd
    (fun x _ hx => by
      have := deFacto_logisticDensity_le_log hq (x := x - c)
        (le_abs.2 (Or.inr (by rw [h15] at hx; linarith)))
      linarith)
    (fun x hx1 hx2 => by
      have := deFacto_logisticDensity_ge_log hq (x := x - c)
        (abs_le.2 ⟨by rw [h15] at hx1; linarith, by rw [h10] at hx2; linarith⟩)
      linarith)
    (fun x hx => by
      have := deFacto_logisticDensity_le_log hq (x := x - c)
        (le_abs.2 (Or.inl (by rw [h10] at hx; linarith)))
      linarith)
    (by
      simp only [hg]
      rw [h0, h10, add_sub_cancel_left, deFacto_logisticF_log (by norm_num),
        deFacto_logisticF_log (by norm_num), ← h10]
      have := institutionsPersist_log_ten_thirds
      norm_num
      linarith) u hu
  simp only [hg, mul_zero, sub_zero] at key
  linarith

/-- The logistic shifted by `c` is `1/4`-Lipschitz. -/
theorem deFacto_logistic_shift_lipschitz (c y z : ℝ) (hzy : z ≤ y) :
    deFacto_logisticF (y - c) - deFacto_logisticF (z - c) ≤ 1 / 4 * (y - z) := by
  calc _ ≤ 1 / 4 * ((y - c) - (z - c)) := deFacto_logistic_lipschitz _ _ (by linarith)
    _ = _ := by ring

end ShiftedLogistic

section CornerMPE

/-- Sufficient conditions for a *corner* symmetric MPE with `θ^E_N = θ^C_N = θ^C_D = 0` and
`θ^E_D = (x_D + η)/(φ^E_D M)` (Acemoglu, Section 23.5.1, MS pp. 1074–1077). In democracy: the
FOC (23.55) at `x_D` on the decreasing branch, with marginal benefit at least one at the
deviation point `x_D − φ^E_D θ^E_D = φ^E_D(M − 1)θ^E_D − η`. In nondemocracy: the global
no-investment condition `(F(φ^E_N t) − F(0)) B ≤ t`. `B = ΔR + βΔV^E` solves the fixed point
with `ΔV^E = θ^E_D + (p_N − p_D) B`; the citizens' condition is as in
`institutionsPersist_mpe_of_foc`. Every action is checked against all deviations `t ≥ 0`. -/
theorem institutionsPersist_corner_mpe (E : PersistenceEconomy) {xD B BC fbar ωlo ωs : ℝ}
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs)
    (hβ1 : E.β < 1) (hM : 1 ≤ E.M) (hφD : 0 < E.φED)
    (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hxD : -E.η ≤ xD)
    (hdev : ωlo < xD - (xD + E.η) / E.M)
    (hfocD : E.φED * E.f xD * B = 1) (hbrD : ωs ≤ xD)
    (hdevD : 1 ≤ E.φED * E.f (xD - (xD + E.η) / E.M) * B)
    (hN : ∀ t, 0 ≤ t → (E.F (E.φEN * t) - E.F 0) * B ≤ t)
    (hBfix : B = (E.Re - E.Rc) + E.β * ((xD + E.η) / (E.φED * E.M) + (E.F 0 - E.F xD) * B))
    (hBC : BC * (1 - E.β * (E.F 0 - E.F xD)) = E.wc - E.we) (hBC0 : 0 ≤ BC)
    (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcitN : E.φCN * fbar * BC ≤ 1) (hcitD : E.φCD * fbar * BC ≤ 1) :
    ∃ VN VD UN UD, IsSymmetricMPEWith E 0 ((xD + E.η) / (E.φED * E.M)) 0 0 VN VD UN UD ∧
      VN - VD = (xD + E.η) / (E.φED * E.M) + (E.F 0 - E.F xD) * B ∧
      UD - UN = (E.F 0 - E.F xD) * BC := by
  obtain ⟨hF, hfpos, -, -, hmono, hanti, -⟩ := hshape
  have hM0 : 0 < E.M := by linarith
  have hdevle : xD - (xD + E.η) / E.M ≤ xD := by
    have : 0 ≤ (xD + E.η) / E.M := div_nonneg (by linarith) hM0.le
    linarith
  obtain ⟨θD, hθD⟩ : ∃ v, v = (xD + E.η) / (E.φED * E.M) := ⟨_, rfl⟩
  obtain ⟨pN, hpN⟩ : ∃ v, v = E.F 0 := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ v, v = E.F xD := ⟨_, rfl⟩
  obtain ⟨ΔV, hΔV⟩ : ∃ v, v = θD + (pN - pD) * B := ⟨_, rfl⟩
  have hβ1' : 0 < 1 - E.β := by linarith
  obtain ⟨VD, hVDdef⟩ : ∃ v, v = (-θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV) / (1 - E.β) :=
    ⟨_, rfl⟩
  obtain ⟨VN, hVNdef⟩ : ∃ v, v = VD + ΔV := ⟨_, rfl⟩
  obtain ⟨UD, hUDdef⟩ : ∃ v, v = (E.wc - pD * BC) / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨UN, hUNdef⟩ : ∃ v, v = UD - (pN - pD) * BC := ⟨_, rfl⟩
  rw [← hθD, ← hpN, ← hpD]
  rw [← hθD, ← hpN, ← hpD, ← hΔV] at hBfix
  rw [← hpN, ← hpD] at hBC
  simp only [← hpN] at hN
  have hVD1 : (1 - E.β) * VD = -θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV := by
    rw [hVDdef]; field_simp
  have hUD1 : (1 - E.β) * UD = E.wc - pD * BC := by rw [hUDdef]; field_simp
  have hθD0 : 0 ≤ θD := by rw [hθD]; exact div_nonneg (by linarith) (by positivity)
  have hselfD : E.φED * E.M * θD - E.η = xD := by rw [hθD]; field_simp; ring
  have hdevpt : E.φED * ((E.M - 1) * θD) - E.η = xD - (xD + E.η) / E.M := by
    rw [hθD]; field_simp; ring
  have hBpos : 0 < B := by
    by_contra hneg
    have : E.φED * E.f xD * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hφD (hfpos xD (by linarith))).le (not_lt.1 hneg)
    linarith
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by
    rw [hVNdef]; linear_combination -hBfix
  -- elite, state N (corner)
  have hxtN : ∀ t, deFacto_eliteIndexN E 0 0 t = E.φEN * t := fun t => by
    unfold deFacto_eliteIndexN; ring
  have hVNeq : VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E 0 0 0) 0
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtN, mul_zero]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hVNdef + hVD1 + hΔV + (pN - pD) * hBfix
  have hoEN : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexN E 0 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VN := fun t ht => by
    have hv := hVNeq
    rw [hxtN, mul_zero, deFacto_stagePayoff_eq, hB, ← hpN] at hv
    rw [hxtN, deFacto_stagePayoff_eq, hB]
    have := hN t ht
    linarith
  -- elite, state D
  have hxD' : ∀ t, deFacto_eliteIndexD E θD 0 t =
      (E.φED * ((E.M - 1) * θD) - E.η) + E.φED * t :=
    fun t => by unfold deFacto_eliteIndexD; ring
  have hxtD : deFacto_eliteIndexD E θD 0 θD = xD := by
    unfold deFacto_eliteIndexD; rw [← hselfD]; ring
  have hVDeq : VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E θD 0 θD) θD
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtD]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (-E.β * pD) * hVNdef + hVD1
  have hoED := deFacto_elite_global_max hxD' hφD hB hθD0
    (fun y hy => hF y (by rw [hdevpt] at hy; linarith))
    (fun y hy1 hy2 => by
      rw [hxtD] at hy2
      rw [hdevpt] at hy1
      have hm := deFacto_singlePeaked_ge_min hmono hanti hdev hy1 hy2
      have hfy : E.φED * min (E.f (xD - (xD + E.η) / E.M)) (E.f xD) * B ≤ E.φED * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφD.le) hBpos.le
      rcases min_choice (E.f (xD - (xD + E.η) / E.M)) (E.f xD) with hc | hc <;> rw [hc] at hfy <;>
        linarith)
    (fun y hy => by
      rw [hxtD] at hy
      have hfy : E.f y ≤ E.f xD :=
        hanti.antitoneOn (mem_Ici.2 hbrD) (mem_Ici.2 (le_trans hbrD hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφD.le) hBpos.le
      linarith)
  -- citizens
  have hBCeq : (E.wc + E.β * UD) - (E.we + E.β * UN) = BC := by
    rw [hUNdef]; linear_combination -hBC
  have hxCN : ∀ t, deFacto_citizenIndexN E 0 0 t = 0 - E.φCN * t := fun t => by
    unfold deFacto_citizenIndexN; ring
  have hxCD : ∀ t, deFacto_citizenIndexD E θD 0 t = xD - E.φCD * t := fun t => by
    unfold deFacto_citizenIndexD; rw [← hselfD]; ring
  have hUNeq : UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E 0 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCN, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hUNdef + hUD1 - pN * hBC
  have hUDeq : UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E θD 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCD, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (- E.β * pD) * hUNdef + hUD1 - pD * hBC
  have hoCN := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCN hφCN hBCeq hBC0 hlip hcitN
  have hoCD := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCD hφCD hBCeq hBC0 hlip hcitD
  refine ⟨VN, VD, UN, UD, ⟨le_rfl, hθD0, le_rfl, le_rfl, hVNeq, hVDeq, hUNeq, hUDeq,
    hoEN, fun t ht => (hoED t ht).trans_eq hVDeq.symm,
    fun t ht => (hoCN t ht).trans_eq hUNeq.symm, fun t ht => (hoCD t ht).trans_eq hUDeq.symm⟩,
    by rw [hVNdef, hΔV]; ring, by rw [hUNdef]; ring⟩

end CornerMPE

section Counterexample10

/-- The counterexample economy for Proposition 23.10: logistic `F` shifted by `log(5/2)` (mode
`log(5/2)`, so `F(0) = 2/7`), `φ^E_N = φ^E_D = φ^C_N = φ^C_D = 1`, `η = log(51/50)`, `M = 50`,
`L = 1000`, `β = 9/10`, `R^e = 77/15 − (9/500) log(17/5)`, `R^c = 0`, `w^e = 1/2`, `w^c = 1`. -/
noncomputable def institutionsPersist_cornerEconomy : PersistenceEconomy where
  F := fun x => deFacto_logisticF (x - Real.log (5 / 2))
  f := fun x => deFacto_logisticDensity (x - Real.log (5 / 2))
  φEN := 1
  φED := 1
  φCN := 1
  φCD := 1
  η := Real.log (51 / 50)
  M := 50
  L := 1000
  β := 9 / 10
  Re := 77 / 15 - 9 / 500 * Real.log (17 / 5)
  Rc := 0
  we := 1 / 2
  wc := 1

/-- Logarithm facts used by the counterexamples. -/
theorem institutionsPersist_corner_logs :
    Real.log (10 / 3) + Real.log (51 / 50) = Real.log (17 / 5) ∧
      Real.log (25 / 8) + Real.log (51 / 50) = Real.log (51 / 16) ∧
      -Real.log (51 / 50) - Real.log (5 / 2) = Real.log (20 / 51) ∧
      Real.log (25 / 8) - Real.log (5 / 2) = Real.log (5 / 4) ∧
      Real.log (10 / 3) - Real.log (5 / 2) = Real.log (4 / 3) ∧
      -2 + Real.log (5 / 2) < -Real.log (51 / 50) ∧ 0 < Real.log (51 / 50) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Real.log_pos (by norm_num)⟩
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← neg_add', ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
  · rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  · rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  · have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 50)
    linarith

/-- Acemoglu, Proposition 23.10, MS p. 1077 (counterexample for `M > 1`): in the corner economy
the shape assumptions hold with mode `log(5/2)` and `ω̲ = log(5/2) − 2 < −η`, Condition 23.3
holds, `φ^E_N = φ^E_D`, the citizens' global no-investment condition holds, and there is a
symmetric MPE with `θ^C = 0`, `θ^E_N = 0`, `θ^E_D > 0`, `ΔV^E < 0`, `p_N = 2/7`, `p_D = 4/7`. -/
theorem proposition_23_10_corner_instance :
    let E := institutionsPersist_cornerEconomy
    deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) ∧
    -2 + Real.log (5 / 2) < -E.η ∧ 0 < E.η ∧ E.φEN = E.φED ∧
    (1 < E.φEN * E.f 0 * (E.Re - E.Rc) ∧ 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) ∧
    (∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z)) ∧
    E.φCN * (1 / 4) * (E.wc - E.we) ≤ 1 ∧ E.φCD * (1 / 4) * (E.wc - E.we) ≤ 1 ∧
    ∃ θED VN VD UN UD, IsSymmetricMPEWith E 0 θED 0 0 VN VD UN UD ∧ 0 < θED ∧ VN - VD < 0 ∧
      E.F (E.φEN * E.M * 0) = 2 / 7 ∧ E.F (E.φED * E.M * θED - E.η) = 4 / 7 := by
  intro E
  obtain ⟨hs1, -, hs3, -, hs5, hωη, hη⟩ := institutionsPersist_corner_logs
  obtain ⟨-, -, h0⟩ := institutionsPersist_log_split
  have hl17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 5)
  have hl17p : 0 < Real.log (17 / 5) := Real.log_pos (by norm_num)
  have hl43 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hF0 : E.F 0 = 2 / 7 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [h0, deFacto_logisticF_log (by norm_num)]; norm_num
  have hFD : E.F (Real.log (10 / 3)) = 4 / 7 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [hs5, deFacto_logisticF_log (by norm_num)]; norm_num
  have hf0 : E.f 0 = 10 / 49 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [h0, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfη : E.f (-E.η) = 1020 / 5041 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [hs3, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfD : E.f (Real.log (10 / 3)) = 12 / 49 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [hs5, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hshape : deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) :=
    deFacto_shape_shift (Real.log (5 / 2)) (deFacto_logistic_shape (-2))
  have hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z) :=
    fun y z h => deFacto_logistic_shift_lipschitz _ y z h
  have hR : E.Re - E.Rc = 77 / 15 - 9 / 500 * Real.log (17 / 5) := by
    simp only [E, institutionsPersist_cornerEconomy, sub_zero]
  have hdevpt : Real.log (10 / 3) - (Real.log (10 / 3) + E.η) / E.M - Real.log (5 / 2) =
      Real.log (4 / 3) - Real.log (17 / 5) / 50 := by
    simp only [E, institutionsPersist_cornerEconomy]; rw [hs1, ← hs5]; ring
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, -⟩ := institutionsPersist_corner_mpe E
    (xD := Real.log (10 / 3)) (B := 49 / 12) (BC := 35 / 88) (fbar := 1 / 4) hshape
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by simp only [E, institutionsPersist_cornerEconomy]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 10 / 3); linarith)
    (by
      have h1 : Real.log (10 / 3) - (Real.log (10 / 3) + E.η) / E.M =
          Real.log (10 / 3) - Real.log (17 / 5) / 50 := by
        simp only [E, institutionsPersist_cornerEconomy]; rw [hs1]
      rw [h1]
      have h2 : Real.log (5 / 2) ≤ Real.log (10 / 3) := Real.log_le_log (by norm_num) (by norm_num)
      linarith)
    (by simp only [E, institutionsPersist_cornerEconomy] at hfD ⊢; rw [hfD]; norm_num)
    (by rw [zero_add]; exact Real.log_le_log (by norm_num) (by norm_num))
    (by
      have hge := deFacto_logisticDensity_ge_log (by norm_num : (1 : ℝ) ≤ 4 / 3)
        (x := Real.log (4 / 3) - Real.log (17 / 5) / 50)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [deFacto_logisticDensity_log (by norm_num)] at hge
      have : E.f (Real.log (10 / 3) - (Real.log (10 / 3) + E.η) / E.M) =
          deFacto_logisticDensity (Real.log (4 / 3) - Real.log (17 / 5) / 50) := by
        rw [← hdevpt]; rfl
      rw [this]
      simp only [E, institutionsPersist_cornerEconomy]
      norm_num at hge ⊢
      linarith)
    (fun t ht => by
      have := institutionsPersist_cornerF_secant t ht
      simp only [E, institutionsPersist_cornerEconomy, one_mul]
      linarith)
    (by
      rw [hF0, hFD, hR]
      simp only [E, institutionsPersist_cornerEconomy]
      rw [hs1]; ring)
    (by rw [hF0, hFD]; norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num) hlip
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
  refine ⟨hshape, by simpa [E, institutionsPersist_cornerEconomy] using hωη,
    by simpa [E, institutionsPersist_cornerEconomy] using hη,
    by simp [E, institutionsPersist_cornerEconomy], ⟨?_, ?_⟩, hlip,
    by norm_num [E, institutionsPersist_cornerEconomy],
    by norm_num [E, institutionsPersist_cornerEconomy], _, VN, VD, UN, UD, hmpe, ?_, ?_, ?_, ?_⟩
  · rw [hf0, hR]; simp only [E, institutionsPersist_cornerEconomy]; nlinarith
  · rw [hfη, hR]; simp only [E, institutionsPersist_cornerEconomy]; nlinarith
  · simp only [E, institutionsPersist_cornerEconomy]; rw [hs1]; positivity
  · rw [hdV, hF0, hFD]; simp only [E, institutionsPersist_cornerEconomy]; rw [hs1]; nlinarith
  · rw [mul_zero]; exact hF0
  · have : E.φED * E.M * ((Real.log (10 / 3) + E.η) / (E.φED * E.M)) - E.η =
        Real.log (10 / 3) := by
      simp only [E, institutionsPersist_cornerEconomy]; field_simp; ring
    rw [this, hFD]

/-- Acemoglu, Proposition 23.10, MS p. 1077, as printed (restricted to MPE with `θ^C = 0`, and
with the citizens' global no-investment condition standing in for `L ≫ M`): "in any symmetric
MPE `p_D = p_N`" is false. Counterexample: `proposition_23_10_corner_instance`, where
`p_N = 2/7` and `p_D = 4/7`. -/
theorem proposition_23_10_printed_false :
    ¬ ∀ (E : PersistenceEconomy) (ωlo ωs fbar θEN θED VN VD UN UD : ℝ),
      deFacto_ShapeAssumptions E.F E.f ωlo ωs → E.φEN = E.φED → ωlo < -E.η → 0 < E.η →
      1 ≤ E.M → 0 < E.φEN → 0 ≤ E.β → E.β < 1 → 0 < E.Re - E.Rc → E.we ≤ E.wc →
      1 < E.φEN * E.f 0 * (E.Re - E.Rc) → 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc) →
      (∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z)) →
      E.φCN * fbar * (E.wc - E.we) ≤ 1 → E.φCD * fbar * (E.wc - E.we) ≤ 1 →
      IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD →
      E.F (E.φEN * E.M * θEN) = E.F (E.φED * E.M * θED - E.η) := by
  intro h
  obtain ⟨hshape, hωη, hη, hφ, ⟨hc1, hc2⟩, hlip, hcit1, hcit2, θED, VN, VD, UN, UD, hmpe, -, -,
    hpN, hpD⟩ := proposition_23_10_corner_instance
  have hl17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 5)
  have := h _ _ _ _ 0 θED VN VD UN UD hshape hφ hωη hη
    (by norm_num [institutionsPersist_cornerEconomy])
    (by norm_num [institutionsPersist_cornerEconomy])
    (by norm_num [institutionsPersist_cornerEconomy])
    (by norm_num [institutionsPersist_cornerEconomy])
    (by simp only [institutionsPersist_cornerEconomy]; linarith)
    (by norm_num [institutionsPersist_cornerEconomy]) hc1 hc2 hlip hcit1 hcit2 hmpe
  rw [hpN, hpD] at this
  norm_num at this

/-- Acemoglu, Proposition 23.10, MS p. 1077, as printed: "there exists a unique symmetric MPE"
is false. The corner economy has the corner MPE (`θ^E_N = 0`) and the interior MPE of
`proposition_23_10_exists` (`θ^E_N > 0`, `p_D = p_N`), both with `θ^C = 0`. -/
theorem proposition_23_10_printed_not_unique :
    let E := institutionsPersist_cornerEconomy
    ∃ θEN θED VN VD UN UD θEN' θED' VN' VD' UN' UD',
      IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD ∧
      IsSymmetricMPEWith E θEN' θED' 0 0 VN' VD' UN' UD' ∧ θEN ≠ θEN' ∧
      E.F (E.φEN * E.M * θEN) ≠ E.F (E.φED * E.M * θED - E.η) ∧
      E.F (E.φEN * E.M * θEN') = E.F (E.φED * E.M * θED' - E.η) := by
  intro E
  obtain ⟨hshape, hωη, hη, hφ, ⟨hc1, hc2⟩, hlip, hcit1, hcit2, θED, VN, VD, UN, UD, hmpe, -, -,
    hpN, hpD⟩ := proposition_23_10_corner_instance
  have hl17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 5)
  obtain ⟨θEN', θED', VN', VD', UN', UD', hmpe', hpos', hθ', -, -⟩ :=
    proposition_23_10_exists E hshape hφ
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy]) hη hωη
      (by simp only [E, institutionsPersist_cornerEconomy]; linarith)
      (by norm_num [E, institutionsPersist_cornerEconomy]) hc1 hc2 hlip hcit1 hcit2
  refine ⟨0, θED, VN, VD, UN, UD, θEN', θED', VN', VD', UN', UD', hmpe, hmpe', hpos'.ne,
    by rw [hpN, hpD]; norm_num, ?_⟩
  rw [hθ', ← hφ]
  congr 1
  simp only [E, institutionsPersist_cornerEconomy]
  ring

end Counterexample10

section Counterexample11

/-- The counterexample economy for Proposition 23.11: as `institutionsPersist_cornerEconomy`
but `φ^E_N = 245/243 > φ^E_D = 1` and `R^e = 7047/1400 − (9/500) log(51/16)`. -/
noncomputable def institutionsPersist_cornerSwitchingEconomy : PersistenceEconomy where
  F := fun x => deFacto_logisticF (x - Real.log (5 / 2))
  f := fun x => deFacto_logisticDensity (x - Real.log (5 / 2))
  φEN := 245 / 243
  φED := 1
  φCN := 1
  φCD := 1
  η := Real.log (51 / 50)
  M := 50
  L := 1000
  β := 9 / 10
  Re := 7047 / 1400 - 9 / 500 * Real.log (51 / 16)
  Rc := 0
  we := 1 / 2
  wc := 1

/-- Acemoglu, Proposition 23.11, MS p. 1079 (counterexample for `M > 1`): with
`φ^E_N = 245/243 > φ^E_D = 1`, the shape assumptions and Condition 23.3 hold, and there is a
symmetric MPE with `θ^C = 0`, `θ^E_N = 0`, `θ^E_D > 0`, `ΔV^E < 0`, `p_N = 2/7 < p_D = 5/9`. -/
theorem proposition_23_11_corner_instance :
    let E := institutionsPersist_cornerSwitchingEconomy
    deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) ∧
    -2 + Real.log (5 / 2) < -E.η ∧ 0 < E.η ∧ E.φED < E.φEN ∧
    (1 < E.φEN * E.f 0 * (E.Re - E.Rc) ∧ 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) ∧
    (∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z)) ∧
    E.φCN * (1 / 4) * (E.wc - E.we) ≤ 1 ∧ E.φCD * (1 / 4) * (E.wc - E.we) ≤ 1 ∧
    ∃ θED VN VD UN UD, IsSymmetricMPEWith E 0 θED 0 0 VN VD UN UD ∧ 0 < θED ∧ VN - VD < 0 ∧
      E.F (E.φEN * E.M * 0) = 2 / 7 ∧ E.F (E.φED * E.M * θED - E.η) = 5 / 9 := by
  intro E
  obtain ⟨-, hs2, hs3, hs4, -, hωη, hη⟩ := institutionsPersist_corner_logs
  obtain ⟨-, -, h0⟩ := institutionsPersist_log_split
  have hl51 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 16)
  have hl51p : 0 < Real.log (51 / 16) := Real.log_pos (by norm_num)
  have hl54 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have hF0 : E.F 0 = 2 / 7 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [h0, deFacto_logisticF_log (by norm_num)]; norm_num
  have hFD : E.F (Real.log (25 / 8)) = 5 / 9 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [hs4, deFacto_logisticF_log (by norm_num)]; norm_num
  have hf0 : E.f 0 = 10 / 49 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [h0, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfη : E.f (-E.η) = 1020 / 5041 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [hs3, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfD : E.f (Real.log (25 / 8)) = 20 / 81 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [hs4, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hshape : deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) :=
    deFacto_shape_shift (Real.log (5 / 2)) (deFacto_logistic_shape (-2))
  have hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z) :=
    fun y z h => deFacto_logistic_shift_lipschitz _ y z h
  have hR : E.Re - E.Rc = 7047 / 1400 - 9 / 500 * Real.log (51 / 16) := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy, sub_zero]
  have hdevpt : Real.log (25 / 8) - (Real.log (25 / 8) + E.η) / E.M - Real.log (5 / 2) =
      Real.log (5 / 4) - Real.log (51 / 16) / 50 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2, ← hs4]; ring
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, -⟩ := institutionsPersist_corner_mpe E
    (xD := Real.log (25 / 8)) (B := 81 / 20) (BC := 35 / 87) (fbar := 1 / 4) hshape
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by simp only [E, institutionsPersist_cornerSwitchingEconomy]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 25 / 8); linarith)
    (by
      have h1 : Real.log (25 / 8) - (Real.log (25 / 8) + E.η) / E.M =
          Real.log (25 / 8) - Real.log (51 / 16) / 50 := by
        simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2]
      rw [h1]
      have h2 : Real.log (5 / 2) ≤ Real.log (25 / 8) := Real.log_le_log (by norm_num) (by norm_num)
      linarith)
    (by simp only [E, institutionsPersist_cornerSwitchingEconomy] at hfD ⊢; rw [hfD]; norm_num)
    (by rw [zero_add]; exact Real.log_le_log (by norm_num) (by norm_num))
    (by
      have hge := deFacto_logisticDensity_ge_log (by norm_num : (1 : ℝ) ≤ 5 / 4)
        (x := Real.log (5 / 4) - Real.log (51 / 16) / 50)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [deFacto_logisticDensity_log (by norm_num)] at hge
      have : E.f (Real.log (25 / 8) - (Real.log (25 / 8) + E.η) / E.M) =
          deFacto_logisticDensity (Real.log (5 / 4) - Real.log (51 / 16) / 50) := by
        rw [← hdevpt]; rfl
      rw [this]
      simp only [E, institutionsPersist_cornerSwitchingEconomy]
      norm_num at hge ⊢
      linarith)
    (fun t ht => by
      have := institutionsPersist_cornerF_secant (245 / 243 * t) (by positivity)
      simp only [E, institutionsPersist_cornerSwitchingEconomy]
      linarith)
    (by
      rw [hF0, hFD, hR]
      simp only [E, institutionsPersist_cornerSwitchingEconomy]
      rw [hs2]; ring)
    (by rw [hF0, hFD]; norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num) hlip
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
  refine ⟨hshape, by simpa [E, institutionsPersist_cornerSwitchingEconomy] using hωη,
    by simpa [E, institutionsPersist_cornerSwitchingEconomy] using hη,
    by norm_num [E, institutionsPersist_cornerSwitchingEconomy], ⟨?_, ?_⟩, hlip,
    by norm_num [E, institutionsPersist_cornerSwitchingEconomy],
    by norm_num [E, institutionsPersist_cornerSwitchingEconomy], _, VN, VD, UN, UD, hmpe,
    ?_, ?_, ?_, ?_⟩
  · rw [hf0, hR]; simp only [E, institutionsPersist_cornerSwitchingEconomy]; nlinarith
  · rw [hfη, hR]; simp only [E, institutionsPersist_cornerSwitchingEconomy]; nlinarith
  · simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2]; positivity
  · rw [hdV, hF0, hFD]; simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2]
    nlinarith
  · rw [mul_zero]; exact hF0
  · have : E.φED * E.M * ((Real.log (25 / 8) + E.η) / (E.φED * E.M)) - E.η =
        Real.log (25 / 8) := by
      simp only [E, institutionsPersist_cornerSwitchingEconomy]; field_simp; ring
    rw [this, hFD]

/-- Acemoglu, Proposition 23.11, MS p. 1079, as printed (restricted to MPE with `θ^C = 0`, the
citizens' global condition standing in for `L ≫ M`): "if `φ^E_N > φ^E_D` then `p_D < p_N` in
any symmetric MPE" is false. Counterexample: `proposition_23_11_corner_instance`
(`p_D = 5/9 > p_N = 2/7`). -/
theorem proposition_23_11_printed_false :
    ¬ ∀ (E : PersistenceEconomy) (ωlo ωs fbar θEN θED VN VD UN UD : ℝ),
      deFacto_ShapeAssumptions E.F E.f ωlo ωs → E.φED < E.φEN → ωlo < -E.η → 0 < E.η →
      1 ≤ E.M → 0 < E.φED → 0 ≤ E.β → E.β < 1 → 0 < E.Re - E.Rc → E.we ≤ E.wc →
      1 < E.φEN * E.f 0 * (E.Re - E.Rc) → 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc) →
      (∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z)) →
      E.φCN * fbar * (E.wc - E.we) ≤ 1 → E.φCD * fbar * (E.wc - E.we) ≤ 1 →
      IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD →
      E.F (E.φED * E.M * θED - E.η) < E.F (E.φEN * E.M * θEN) := by
  intro h
  obtain ⟨hshape, hωη, hη, hφ, ⟨hc1, hc2⟩, hlip, hcit1, hcit2, θED, VN, VD, UN, UD, hmpe, -, -,
    hpN, hpD⟩ := proposition_23_11_corner_instance
  have hl51 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 16)
  have := h _ _ _ _ 0 θED VN VD UN UD hshape hφ hωη hη
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by simp only [institutionsPersist_cornerSwitchingEconomy]; linarith)
    (by norm_num [institutionsPersist_cornerSwitchingEconomy]) hc1 hc2 hlip hcit1 hcit2 hmpe
  rw [hpN, hpD] at this
  norm_num at this

end Counterexample11

end Acemoglu.PoliticalInstitutions

set_option linter.style.longLine false
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_1
#print axioms Acemoglu.PoliticalInstitutions.equation_23_2
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_1_spe
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_1_printed_false
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_1_printed_false_cap
#print axioms Acemoglu.PoliticalInstitutions.polInst_output
#print axioms Acemoglu.PoliticalInstitutions.polInst_output_eqm
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_2
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_3_2
#print axioms Acemoglu.PoliticalInstitutions.polInst_powMono
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerV1
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerV2
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerPayoff
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerPayoff_swap
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerPayoff_isSup
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerPayoffRE
#print axioms Acemoglu.PoliticalInstitutions.polInst_workerPayoffRE_eqm
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_3_1
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_3_1_printed_false
#print axioms Acemoglu.PoliticalInstitutions.polInst_tauEq
#print axioms Acemoglu.PoliticalInstitutions.polInst_tauEq_spec
#print axioms Acemoglu.PoliticalInstitutions.polInst_tauD
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_3_2a
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_3_2b
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_3_2_printed_false
#print axioms Acemoglu.PoliticalInstitutions.polInst_democracy_taxes_less
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_profit
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_kStar
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_profit_eq
#print axioms Acemoglu.PoliticalInstitutions.equation_23_9
#print axioms Acemoglu.PoliticalInstitutions.equation_23_10
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_printedGain
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_printedGain_lt
#print axioms Acemoglu.PoliticalInstitutions.equation_23_10_printed_false
#print axioms Acemoglu.PoliticalInstitutions.equation_23_11
#print axioms Acemoglu.PoliticalInstitutions.equation_23_11_integral
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_M
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_step
#print axioms Acemoglu.PoliticalInstitutions.equation_23_8
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_step_sub
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_7
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_iterate_sub
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_7_converges
#print axioms Acemoglu.PoliticalInstitutions.equation_23_20_monotone
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_IsValue
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_nonneg_of_rec
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_clamp_diff
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_max_sub
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_5
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_NV_order
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_5_current
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_isValue_instance
#print axioms Acemoglu.PoliticalInstitutions.equation_23_16_17
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_exercise_23_5_nonvacuous
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_IsLabourEqm
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_res
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_wage_ge
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_entry_unique
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_sclerotic_wages
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_deaths_unique
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_deaths_share
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_masses
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_masses_spec
#print axioms Acemoglu.PoliticalInstitutions.equation_23_19
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_wageSet
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_IsLhcPoint
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_lhc_selection
#print axioms Acemoglu.PoliticalInstitutions.footnote_23_4
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_deaths_mu
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_4_tax
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_transfer
#print axioms Acemoglu.PoliticalInstitutions.equation_23_21
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_4_barrier
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_4_thresholds
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_netRev_lt
#print axioms Acemoglu.PoliticalInstitutions.equation_23_23
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_4
#print axioms Acemoglu.PoliticalInstitutions.equation_23_22
#print axioms Acemoglu.PoliticalInstitutions.equation_23_23_printed_false
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_printedWage_noEqm
#print axioms Acemoglu.PoliticalInstitutions.equation_23_24
#print axioms Acemoglu.PoliticalInstitutions.sclerosis_netOutput_democracy
#print axioms Acemoglu.PoliticalInstitutions.entryBarrier_IsEqm1
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_13_1
#print axioms Acemoglu.PoliticalInstitutions.entryBarrier_flatG
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_13_1_printed_false
#print axioms Acemoglu.PoliticalInstitutions.entryBarrier_E2
#print axioms Acemoglu.PoliticalInstitutions.entryBarrier_IsEqm2
#print axioms Acemoglu.PoliticalInstitutions.entryBarrier_E2_cases
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_13_2
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_13_2_initial
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_13_3
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_13_4
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_6_1
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_6_3
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_1_1_underinvest
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_1_1_strict
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_1_1_tax
#print axioms Acemoglu.PoliticalInstitutions.entryBarrier_assets
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_1_1_constant
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_1_2_conserved
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_coef
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_coef_pos
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_netRev_zero
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_taxPayoff
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_cond231
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_tax_zero_iff
#print axioms Acemoglu.PoliticalInstitutions.condition_23_1
#print axioms Acemoglu.PoliticalInstitutions.condition_23_1_iff
#print axioms Acemoglu.PoliticalInstitutions.condition_23_1_printed_false
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VL
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VH
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_den_pos
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_bellman_iff
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VH_eq
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VL_eq
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VL_pos
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VH_pos
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VL_lt_VH
#print axioms Acemoglu.PoliticalInstitutions.equation_23_26_27
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_workers_zero
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_workers_unique
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_value_wage
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_value_wage_strictAnti
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_bE
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_wH
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_wL
#print axioms Acemoglu.PoliticalInstitutions.equation_23_25
#print axioms Acemoglu.PoliticalInstitutions.equation_23_28
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_bE2325_printed
#print axioms Acemoglu.PoliticalInstitutions.equation_23_25_printed_false
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_bE2328_printed
#print axioms Acemoglu.PoliticalInstitutions.equation_23_28_printed_false
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_sclerotic
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_M
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mu
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YE
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_M_mem
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_M_fixed
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mu_eq
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mu_mem
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mu_tendsto
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mu_antitone
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mu_strictAnti
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YE_strictMono
#print axioms Acemoglu.PoliticalInstitutions.equation_23_29
#print axioms Acemoglu.PoliticalInstitutions.equation_23_30
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YE_mu_antitone
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YE_mu_strictAnti
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_5
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_5_barrier_not_unique
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_5_printed_false
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_10_tax
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_10_output
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YD
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mubar
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_cond232
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YD_eq
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mubar_eq
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YE_lt_YD_iff
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_YD_lt_YE_iff
#print axioms Acemoglu.PoliticalInstitutions.equation_23_31
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_mubar_gt_M_iff
#print axioms Acemoglu.PoliticalInstitutions.condition_23_2
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_cond232_mono
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_cutoff
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_6_2_above
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_6_1
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_6_2_below
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_6_2_printed_false
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_6_2_corrected
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_6_2_eventually
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_WD
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_WD_eq
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_wD_zero_rent
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_WD_pos
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_democ_factor_le
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_WD_lt_VH
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_X
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_eq2332
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_eq2332_printed
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_7_iff
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_7
#print axioms Acemoglu.PoliticalInstitutions.equation_23_32_printed_false
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_11_2
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VH_scale
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_VL_scale
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_Enew
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_psibar
#print axioms Acemoglu.PoliticalInstitutions.oligDemoc_Enew_pos
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_12_1
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_12_2
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_12_2_instance
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_12_3
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_12_4
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_D
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_D_eq_one_iff
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_D_eq_zero_iff
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_D_succ
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_D_absorbing
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_democratise
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_ttilde
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_ttilde_spec
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_8_1
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_8_2
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_betaBar
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_betaBar_mem
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_VH_le
#print axioms Acemoglu.PoliticalInstitutions.regimeDynamics_no_deviation
#print axioms Acemoglu.PoliticalInstitutions.deJure_economicInstitutions
#print axioms Acemoglu.PoliticalInstitutions.deJure_performance
#print axioms Acemoglu.PoliticalInstitutions.deJure_step
#print axioms Acemoglu.PoliticalInstitutions.deJure_path
#print axioms Acemoglu.PoliticalInstitutions.deJure_path_succ
#print axioms Acemoglu.PoliticalInstitutions.deJure_path_markov
#print axioms Acemoglu.PoliticalInstitutions.deJure_persistence
#print axioms Acemoglu.PoliticalInstitutions.deJure_politics_autonomous
#print axioms Acemoglu.PoliticalInstitutions.deFacto_wc
#print axioms Acemoglu.PoliticalInstitutions.deFacto_Rc
#print axioms Acemoglu.PoliticalInstitutions.deFacto_we
#print axioms Acemoglu.PoliticalInstitutions.deFacto_Re
#print axioms Acemoglu.PoliticalInstitutions.equation_23_38
#print axioms Acemoglu.PoliticalInstitutions.equation_23_39
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.mk
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.F
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.f
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.φEN
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.φED
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.φCN
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.φCD
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.η
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.M
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.L
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.β
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.Re
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.Rc
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.we
#print axioms Acemoglu.PoliticalInstitutions.PersistenceEconomy.wc
#print axioms Acemoglu.PoliticalInstitutions.deFacto_eliteIndexN
#print axioms Acemoglu.PoliticalInstitutions.deFacto_eliteIndexD
#print axioms Acemoglu.PoliticalInstitutions.deFacto_citizenIndexN
#print axioms Acemoglu.PoliticalInstitutions.deFacto_citizenIndexD
#print axioms Acemoglu.PoliticalInstitutions.deFacto_eliteIndexN_self
#print axioms Acemoglu.PoliticalInstitutions.deFacto_eliteIndexD_self
#print axioms Acemoglu.PoliticalInstitutions.deFacto_citizenIndexN_self
#print axioms Acemoglu.PoliticalInstitutions.deFacto_citizenIndexD_self
#print axioms Acemoglu.PoliticalInstitutions.deFacto_stagePayoff
#print axioms Acemoglu.PoliticalInstitutions.deFacto_stagePayoff_eq
#print axioms Acemoglu.PoliticalInstitutions.IsSymmetricMPEWith
#print axioms Acemoglu.PoliticalInstitutions.IsSymmetricMPE
#print axioms Acemoglu.PoliticalInstitutions.deFacto_ShapeAssumptions
#print axioms Acemoglu.PoliticalInstitutions.deFacto_hasDerivAt_payoff
#print axioms Acemoglu.PoliticalInstitutions.equation_23_45
#print axioms Acemoglu.PoliticalInstitutions.equation_23_48
#print axioms Acemoglu.PoliticalInstitutions.deFacto_deriv_nonpos_of_max
#print axioms Acemoglu.PoliticalInstitutions.deFacto_deriv_eq_zero_of_max
#print axioms Acemoglu.PoliticalInstitutions.deFacto_singlePeaked_ge_min
#print axioms Acemoglu.PoliticalInstitutions.deFacto_elite_global_max
#print axioms Acemoglu.PoliticalInstitutions.deFacto_citizen_global_max
#print axioms Acemoglu.PoliticalInstitutions.deFacto_on_decreasing_branch
#print axioms Acemoglu.PoliticalInstitutions.deFacto_value_diff
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticF
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logistic_hasDerivAt
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_pos
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_eq_cosh
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_le
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticF_bounds
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logistic_shape
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logistic_lipschitz
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_Lbar
#print axioms Acemoglu.PoliticalInstitutions.equation_23_70
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_convex_le_max
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_min_le_convex
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_citizen_value_diff_le
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_16_1
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_9
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_16_2
#print axioms Acemoglu.PoliticalInstitutions.deFacto_F_strictMonoOn
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_mpe_foc
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_deltaV
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10_unique
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_mpe_of_foc
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10_exists
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_pareto
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_exampleEconomy
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_exampleEconomy_prices
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_zero
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_exampleEconomy_condition
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10_instance
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_11
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_switchingEconomy
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticF_log
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_log
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_log_three_lt
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_11_instance
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_12
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_18
#print axioms Acemoglu.PoliticalInstitutions.deFacto_expF
#print axioms Acemoglu.PoliticalInstitutions.deFacto_expDensity
#print axioms Acemoglu.PoliticalInstitutions.deFacto_expF_of_lt
#print axioms Acemoglu.PoliticalInstitutions.deFacto_expF_hasDerivAt
#print axioms Acemoglu.PoliticalInstitutions.deFacto_expF_le
#print axioms Acemoglu.PoliticalInstitutions.deFacto_expF_lipschitz
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_absorbingEconomy
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_12_instance
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_branch_lt
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_IsEqmIndex
#print axioms Acemoglu.PoliticalInstitutions.equation_23_61
#print axioms Acemoglu.PoliticalInstitutions.equation_23_62
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_index_lt
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_13_deltaR
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_13_beta
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_13_eta
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_13_M
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_13_phi
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_19
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_p_anti_lambda
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_p_anti_delta
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_p_anti_M_total
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_20_partial
#print axioms Acemoglu.PoliticalInstitutions.capturedDemocracy_payoff
#print axioms Acemoglu.PoliticalInstitutions.capturedDemocracy_hasDerivAt
#print axioms Acemoglu.PoliticalInstitutions.equation_23_65
#print axioms Acemoglu.PoliticalInstitutions.equation_23_68
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_14
#print axioms Acemoglu.PoliticalInstitutions.capturedDemocracy_hat_vs_plain
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_14_needs_deltaV_pos
#print axioms Acemoglu.PoliticalInstitutions.democratisation_netIncome
#print axioms Acemoglu.PoliticalInstitutions.democratisation_poorIncome
#print axioms Acemoglu.PoliticalInstitutions.democratisation_richIncome
#print axioms Acemoglu.PoliticalInstitutions.democratisation_poorIncome_lt_one
#print axioms Acemoglu.PoliticalInstitutions.democratisation_richIncome_gt_one
#print axioms Acemoglu.PoliticalInstitutions.democratisation_netIncome_of_le
#print axioms Acemoglu.PoliticalInstitutions.democratisation_netIncome_of_lt
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_2_poor_tax
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_2_rich_tax
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_2
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_3
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_3_bound_needed
#print axioms Acemoglu.PoliticalInstitutions.democratisation_concession_bellman
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_6
#print axioms Acemoglu.PoliticalInstitutions.exercise_23_15_6_instance
#print axioms Acemoglu.PoliticalInstitutions.deFacto_shape_shift
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_le_log
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logisticDensity_ge_log
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_threePiece
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_log_ten_thirds
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_log_split
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_cornerF_secant
#print axioms Acemoglu.PoliticalInstitutions.deFacto_logistic_shift_lipschitz
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_corner_mpe
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_cornerEconomy
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_corner_logs
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10_corner_instance
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10_printed_false
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_10_printed_not_unique
#print axioms Acemoglu.PoliticalInstitutions.institutionsPersist_cornerSwitchingEconomy
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_11_corner_instance
#print axioms Acemoglu.PoliticalInstitutions.proposition_23_11_printed_false
