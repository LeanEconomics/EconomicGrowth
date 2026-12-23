/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.OligarchyGames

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
