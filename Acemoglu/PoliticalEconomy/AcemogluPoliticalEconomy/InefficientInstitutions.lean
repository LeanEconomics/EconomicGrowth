/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.PowerProducts

/-!
# Inefficient economic institutions: a first pass (Acemoglu, §22.4)

Acemoglu, *Introduction to Modern Economic Growth*, §22.4, MS pp. 964–969, and Exercises
22.12–22.15. The canonical Cobb–Douglas model of §22.3, with the elite choosing at `t = 0` a
constitutional cap `τ̄ ≤ τ̄^H` on future taxes (§22.4.1) or a technology policy `g ∈ {0, 1}`
with `A^m(1) > A^m(0)` (§22.4.2).

The equilibrium objects of §22.3 enter in reduced form, each stated where it is used:
* the elite's per-period payoff when the tax `τ` is anticipated (no holdup) in the competition
  regime of Proposition 22.6 is `commitment_eliteCOM` (the consistent-timing version of (22.24));
  `commitment_eliteCOM_eq_Pi` writes it as `commitment_Pi α p q C`, and
  `commitment_kappa_eq_book` shows that its peak is `τ^COM = κ/(1+κ)` with `κ` exactly (22.29);
* with holdup the tax is set after investment, so the elite's payoff `a + (φ/θ^e) τ Y` is
  strictly increasing in the actual tax (`commitment_holdup_unique_br`).

Results.
* `proposition_22_12`: without holdup or technology adoption the elite's value is weakly
  increasing in the cap, so they prefer `τ̄ = τ̄^H`; `proposition_22_12_competition`: the
  Cobb–Douglas instance (value `Π(min(τ̄, τ^COM))`).
* `proposition_22_13` (= `exercise_22_12`): with holdup the unique MPE tax is the cap, and if
  `τ^COM < τ̄^H` the elite strictly prefer the cap `τ̄ = τ^COM`, which maximises their payoff.
* `proposition_22_14` (= `exercise_22_13`): with technology adoption the MPE tax under a cap
  `c` is `min(c, τ^COM)` whatever the productivity; if the technology-adjusted committed optimum
  `τ^TA` lies below `τ^COM` the elite prefer the cap `τ̄ = τ^TA`.
  `proposition_22_14_instance`: a quadratic adoption cost with pure revenue extraction gives
  `τ^TA = (1−α)/2 < 1 − α = τ^COM`.
* `proposition_22_15`: with zero wages (Condition 22.1 fails) and `φ > 0` the elite prefer
  `g = 1`; `commitment_wage_zero` is the labour-market step (demand below supply).
* `proposition_22_16` (= `exercise_22_14`): factor price manipulation (`φ = 0`, Conditions 22.1
  and 22.2, `τ̄ < 1`): whatever tax the elite set under `g = 1`, they get strictly less than
  under `g = 0`.
* `proposition_22_17` (= `exercise_22_15_1`): political replacement: the elite's value
  `V^e(E) = (π + β η V^e(M)) / (1 − β (1 − η))` is strictly decreasing in the replacement
  probability `η` when `V^e(M) < V^e(E)`, and `η` rises with `A^m`, so they prefer `g = 0`.
  The strict preference needs `V^e(M) < V^e(E)` (see the corrections).
* `exercise_22_15_2`, `exercise_22_15_3`: numerical examples with transfers (`φ > 0`) and with
  capped lump-sum taxes in which the elite still prefer `g = 0`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section PropertyRights

/-- (22.20): the capital–labour ratio `k̂_i(τ) = (β (1−τ))^{1/(1−α)} A_i` chosen by an
entrepreneur of productivity `A_i` when the tax `τ` is anticipated. -/
noncomputable def commitment_capitalLabour (α β A τ : ℝ) : ℝ := (β * (1 - τ)) ^ (1 / (1 - α)) * A

/-- The elite's per-period payoff in the competition regime of Proposition 22.6 as a function of
the anticipated tax `τ` on the middle class, with production-date timing throughout: elite
profits `((1−α)/α) (k^e − k^m(τ)) L̄` (the wage equals the middle class's net revenue per worker)
plus the discounted transfer `β (φ/θ^e) [τ (β(1−τ))^{α/(1−α)} A^m (1 − θ^e L̄)/α + R^N]`. -/
noncomputable def commitment_eliteCOM (α β Ae Am θe Lbar φ RN τ : ℝ) : ℝ :=
  (1 - α) / α * (commitment_capitalLabour α β Ae 0 - commitment_capitalLabour α β Am τ) * Lbar +
    β * (φ / θe) * (τ / α * (β * (1 - τ)) ^ (α / (1 - α)) * Am * (1 - θe * Lbar) + RN)

/-- (22.29): `κ(L̄, θ^e, α, φ) = ((1−α)/α) (1 + θ^e L̄ / ((1 − θ^e L̄) φ))`. -/
noncomputable def commitment_kappaBook (Lbar θe α φ : ℝ) : ℝ :=
  (1 - α) / α * (1 + θe * Lbar / ((1 - θe * Lbar) * φ))

/-- The two coefficients of the reduced form. -/
noncomputable def commitment_pCOM (α β Am Lbar : ℝ) : ℝ :=
  (1 - α) / α * β ^ (1 / (1 - α)) * Am * Lbar

noncomputable def commitment_qCOM (α β Am θe Lbar φ : ℝ) : ℝ :=
  φ / (θe * α) * β ^ (1 / (1 - α)) * Am * (1 - θe * Lbar)

/-- The competition objective is of the reduced form `commitment_Pi`. -/
theorem commitment_eliteCOM_eq_Pi {α β Ae Am θe Lbar φ RN : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {τ : ℝ} (hτ : τ ≤ 1) :
    commitment_eliteCOM α β Ae Am θe Lbar φ RN τ =
      commitment_Pi α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ)
        ((1 - α) / α * commitment_capitalLabour α β Ae 0 * Lbar + β * (φ / θe) * RN) τ := by
  have hα' : 0 < 1 - α := by linarith
  have h1 : 0 ≤ 1 - τ := by linarith
  have e1 : (β * (1 - τ)) ^ (1 / (1 - α)) = β ^ (1 / (1 - α)) * (1 - τ) ^ (1 / (1 - α)) :=
    Real.mul_rpow hβ.le h1
  have e2 : (β * (1 - τ)) ^ (α / (1 - α)) = β ^ (α / (1 - α)) * (1 - τ) ^ (α / (1 - α)) :=
    Real.mul_rpow hβ.le h1
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  unfold commitment_eliteCOM commitment_Pi commitment_pCOM commitment_qCOM
  rw [commitment_capitalLabour, commitment_capitalLabour, e1, e2, e3]
  field_simp
  ring

/-- The peak of the reduced form is `τ^COM`: `commitment_kappa α p q` is exactly (22.29). -/
theorem commitment_kappa_eq_book {α β Am θe Lbar φ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAm : 0 < Am) (hθe : 0 < θe) (hφ : 0 < φ) (hθL : θe * Lbar < 1) :
    commitment_kappa α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ) =
      commitment_kappaBook Lbar θe α φ := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hb : 0 < β ^ (1 / (1 - α)) := by positivity
  have h1 : (1 - θe * Lbar) ≠ 0 := by linarith
  unfold commitment_kappa commitment_pCOM commitment_qCOM commitment_kappaBook
  congr 2
  field_simp

/-- The competition tax `τ^COM = κ/(1+κ)` of (22.28) (before the cap). -/
noncomputable def commitment_tauCOM (Lbar θe α φ : ℝ) : ℝ :=
  commitment_kappaBook Lbar θe α φ / (1 + commitment_kappaBook Lbar θe α φ)

theorem commitment_qCOM_pos {α β Am θe Lbar φ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hAm : 0 < Am)
    (hθe : 0 < θe) (hφ : 0 < φ) (hθL : θe * Lbar < 1) : 0 < commitment_qCOM α β Am θe Lbar φ := by
  unfold commitment_qCOM
  have : 0 < 1 - θe * Lbar := by linarith
  positivity

theorem commitment_pCOM_nonneg {α β Am Lbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAm : 0 < Am) (hL : 0 ≤ Lbar) : 0 ≤ commitment_pCOM α β Am Lbar := by
  unfold commitment_pCOM
  have : 0 < 1 - α := by linarith
  positivity

/-- Acemoglu, Proposition 22.12, MS p. 965 (general form): without holdup or technology
adoption the elite solve the same static problem every period, so a cap `c ≤ τ̄^H` only shrinks
their choice set: if `τ_c` is optimal under the cap `c` and `τ_H` under `τ̄^H`, the elite's value
(stationary, `π/(1−β)`) is no larger under `c`. -/
theorem proposition_22_12 {pE : ℝ → ℝ} {β c τH τc τh : ℝ} (hβ : β < 1) (hc : c ≤ τH)
    (hτc : τc ∈ Icc 0 c) (hτh : ∀ τ ∈ Icc 0 τH, pE τ ≤ pE τh) :
    pE τc / (1 - β) ≤ pE τh / (1 - β) := by
  have h1 : 0 < 1 - β := by linarith
  exact div_le_div_of_nonneg_right (hτh τc ⟨hτc.1, hτc.2.trans hc⟩) h1.le

/-- Acemoglu, Proposition 22.12, Cobb–Douglas competition instance: under a cap `c` the elite
set `min(c, τ^COM)` (`commitment_capped_max`), so their per-period payoff is
`Π(min(c, τ^COM))`, which is weakly increasing in the cap: `τ̄ = τ̄^H` is preferred. -/
theorem proposition_22_12_competition {α p q C c τH : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) (hc : 0 ≤ c) (hcH : c ≤ τH) (hH1 : τH ≤ 1) :
    commitment_Pi α p q C (min c (commitment_kappa α p q / (1 + commitment_kappa α p q))) ≤
      commitment_Pi α p q C (min τH (commitment_kappa α p q / (1 + commitment_kappa α p q))) := by
  set τs := commitment_kappa α p q / (1 + commitment_kappa α p q)
  have hpk := commitment_peak_lt_one (commitment_kappa_pos hα hα1 hp hq)
  by_cases h : min c τs = min τH τs
  · rw [h]
  · exact (commitment_capped_max hpk.1.le hpk.2.le (hc.trans hcH) hH1
      (commitment_Pi_strictMonoOn hα hα1 hp hq) (commitment_Pi_strictAntiOn hα hα1 hp hq)
      ⟨le_min hc hpk.1.le, (min_le_left _ _).trans hcH⟩ h).le

/-- The holdup stage (Proposition 22.8): with investment sunk and middle-class output `Y > 0`,
the elite's current payoff `a + (φ/θ^e) τ Y` is strictly increasing in the tax, so under a cap
`c` their unique best response is `τ = c`. -/
theorem commitment_holdup_unique_br {a φ θe Y c τ : ℝ} (hφ : 0 < φ) (hθe : 0 < θe) (hY : 0 < Y)
    (hτ : τ ∈ Icc 0 c) (hne : τ ≠ c) : a + φ / θe * τ * Y < a + φ / θe * c * Y := by
  have hlt : τ < c := lt_of_le_of_ne hτ.2 hne
  have : 0 < φ / θe := div_pos hφ hθe
  have := mul_lt_mul_of_pos_left hlt this
  nlinarith

/-- Acemoglu, Proposition 22.13, MS p. 965 (Exercise 22.12): consider the holdup game in the
competition regime (Conditions 22.1 and 22.2, `φ > 0`). (1) For any sunk middle-class output
`Y > 0` the elite's unique best response is the cap, so the unique MPE has `τ^m(t) = τ̄^H`.
(2) In an MPE under a cap `c` the anticipated and actual taxes coincide and equal `c`, so the
elite's payoff is the commitment payoff `Π(c)` (the consistent-timing (22.24)); if
`τ^COM < τ̄^H`, the cap `τ̄ = τ^COM` maximises `Π` over all caps in `[0, τ̄^H]` and is strictly
better than no cap. -/
theorem proposition_22_13 {α β Ae Am θe Lbar φ RN τH : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAm : 0 < Am) (hθe : 0 < θe) (hφ : 0 < φ) (hL : 0 ≤ Lbar)
    (hθL : θe * Lbar < 1) (hH1 : τH ≤ 1) :
    (∀ a Y τ, 0 < Y → τ ∈ Icc 0 τH → τ ≠ τH → a + φ / θe * τ * Y < a + φ / θe * τH * Y) ∧
    (commitment_tauCOM Lbar θe α φ < τH →
      commitment_eliteCOM α β Ae Am θe Lbar φ RN τH <
        commitment_eliteCOM α β Ae Am θe Lbar φ RN (commitment_tauCOM Lbar θe α φ) ∧
      ∀ c ∈ Icc 0 τH, commitment_eliteCOM α β Ae Am θe Lbar φ RN c ≤
        commitment_eliteCOM α β Ae Am θe Lbar φ RN (commitment_tauCOM Lbar θe α φ)) := by
  refine ⟨fun a Y τ hY hτ hne => commitment_holdup_unique_br hφ hθe hY hτ hne, fun hlt => ?_⟩
  have hp := commitment_pCOM_nonneg (β := β) (Am := Am) hα hα1 hβ hAm hL
  have hq := commitment_qCOM_pos (α := α) hα hβ hAm hθe hφ hθL
  have hk := commitment_kappa_eq_book hα hα1 hβ hAm hθe hφ hθL
  have hpk := commitment_peak_lt_one (commitment_kappa_pos hα hα1 hp hq)
  have hτc : commitment_tauCOM Lbar θe α φ =
      commitment_kappa α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ) /
        (1 + commitment_kappa α (commitment_pCOM α β Am Lbar)
          (commitment_qCOM α β Am θe Lbar φ)) := by
    rw [hk]; rfl
  have hτc1 : commitment_tauCOM Lbar θe α φ ≤ 1 := by rw [hτc]; exact hpk.2.le
  rw [commitment_eliteCOM_eq_Pi hα hα1 hβ hH1, commitment_eliteCOM_eq_Pi hα hα1 hβ hτc1, hτc]
  refine ⟨commitment_Pi_lt_peak hα hα1 hp hq ⟨hpk.1.le.trans (hτc ▸ hlt.le), hH1⟩
    (by rw [← hτc]; exact hlt.ne'), fun c hc => ?_⟩
  rw [commitment_eliteCOM_eq_Pi hα hα1 hβ (hc.2.trans hH1)]
  by_cases h : c = commitment_kappa α (commitment_pCOM α β Am Lbar)
      (commitment_qCOM α β Am θe Lbar φ) / (1 + commitment_kappa α (commitment_pCOM α β Am Lbar)
        (commitment_qCOM α β Am θe Lbar φ))
  · rw [h]
  · exact (commitment_Pi_lt_peak hα hα1 hp hq ⟨hc.1, hc.2.trans hH1⟩ h).le

/-- Acemoglu, Exercise 22.12, MS p. 1015: prove Proposition 22.13. -/
theorem exercise_22_12 {α β Ae Am θe Lbar φ RN τH : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAm : 0 < Am) (hθe : 0 < θe) (hφ : 0 < φ) (hL : 0 ≤ Lbar)
    (hθL : θe * Lbar < 1) (hH1 : τH ≤ 1) (hlt : commitment_tauCOM Lbar θe α φ < τH) :
    ∀ c ∈ Icc 0 τH, commitment_eliteCOM α β Ae Am θe Lbar φ RN c ≤
      commitment_eliteCOM α β Ae Am θe Lbar φ RN (commitment_tauCOM Lbar θe α φ) :=
  ((proposition_22_13 (Ae := Ae) (RN := RN) hα hα1 hβ hAm hθe hφ hL hθL hH1).2 hlt).2

/-- The competition tax does not depend on the middle class's productivity `A^m` (the ratio
`p/q` is free of `A^m`): this is why, once `A^m` is sunk, the MPE tax is `τ^COM` for every
technology choice. -/
theorem commitment_tauCOM_indep_Am {α β Am Am' θe Lbar φ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAm : 0 < Am) (hAm' : 0 < Am') (hθe : 0 < θe) (hφ : 0 < φ)
    (hθL : θe * Lbar < 1) :
    commitment_kappa α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ) =
      commitment_kappa α (commitment_pCOM α β Am' Lbar) (commitment_qCOM α β Am' θe Lbar φ) := by
  rw [commitment_kappa_eq_book hα hα1 hβ hAm hθe hφ hθL,
    commitment_kappa_eq_book hα hα1 hβ hAm' hθe hφ hθL]

/-- Acemoglu, Proposition 22.14, MS p. 966 (Exercise 22.13), technology-adoption game. Once the
productivity is sunk the per-period problem is the commitment problem, which rises strictly up
to `τ^COM` and falls after it; so under a cap `c ∈ [0, 1]` the unique MPE tax is
`min(c, τ^COM)` (part 1), and with `c = 1` it is `τ^COM`. Let `W(τ)` be the elite's payoff from
a constant anticipated tax `τ` when the middle class's technology responds to it, and let
`τ^TA ≤ τ^COM` maximise `W` on `[0, 1]`. Then the cap `τ̄ = τ^TA` is optimal among all caps
(part 2), strictly better than no cap if `τ^TA` is the unique maximiser and `τ^TA < τ^COM`
(part 3). -/
theorem proposition_22_14 {Pc W : ℝ → ℝ} {τCOM τTA : ℝ} (h0 : 0 ≤ τCOM) (h1 : τCOM ≤ 1)
    (hinc : StrictMonoOn Pc (Icc 0 τCOM)) (hdec : StrictAntiOn Pc (Icc τCOM 1))
    (hTA : τTA ∈ Icc 0 τCOM) (hW : ∀ τ ∈ Icc (0 : ℝ) 1, W τ ≤ W τTA) :
    (∀ c ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 c, τ ≠ min c τCOM → Pc τ < Pc (min c τCOM)) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, W (min c τCOM) ≤ W (min τTA τCOM)) ∧
    ((∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ τTA → W τ < W τTA) → τTA < τCOM →
      W (min 1 τCOM) < W (min τTA τCOM)) := by
  have hm : min τTA τCOM = τTA := min_eq_left hTA.2
  refine ⟨fun c hc τ hτ hne => commitment_capped_max h0 h1 hc.1 hc.2 hinc hdec hτ hne,
    fun c hc => ?_, fun hstrict hlt => ?_⟩
  · rw [hm]
    exact hW _ ⟨le_min hc.1 h0, (min_le_left _ _).trans hc.2⟩
  · rw [hm, min_eq_right h1]
    exact hstrict τCOM ⟨h0, h1⟩ hlt.ne'

/-- Acemoglu, Exercise 22.13, MS p. 1015: prove Proposition 22.14 (the cap `τ^TA` is optimal). -/
theorem exercise_22_13 {Pc W : ℝ → ℝ} {τCOM τTA : ℝ} (h0 : 0 ≤ τCOM) (h1 : τCOM ≤ 1)
    (hinc : StrictMonoOn Pc (Icc 0 τCOM)) (hdec : StrictAntiOn Pc (Icc τCOM 1))
    (hTA : τTA ∈ Icc 0 τCOM) (hW : ∀ τ ∈ Icc (0 : ℝ) 1, W τ ≤ W τTA) :
    ∀ c ∈ Icc (0 : ℝ) 1, W (min c τCOM) ≤ W (min τTA τCOM) :=
  (proposition_22_14 h0 h1 hinc hdec hTA hW).2.1

/-- With a quadratic adoption cost `Γ(A) = A²/(2γ)` and marginal private return
`M (1−τ)^{1/(1−α)}` per unit of `A`, the middle class's technology choice is
`A(τ) = γ M (1−τ)^{1/(1−α)}` (the first-order condition (22.33) in this case): it is the unique
maximiser of `M (1−τ)^{1/(1−α)} A − A²/(2γ)`. -/
theorem commitment_technology_choice {γ M x A : ℝ} (hγ : 0 < γ) :
    M * x * A - A ^ 2 / (2 * γ) ≤ M * x * (γ * M * x) - (γ * M * x) ^ 2 / (2 * γ) := by
  have : 0 ≤ (A - γ * M * x) ^ 2 / (2 * γ) := by positivity
  have e : M * x * (γ * M * x) - (γ * M * x) ^ 2 / (2 * γ) - (M * x * A - A ^ 2 / (2 * γ)) =
      (A - γ * M * x) ^ 2 / (2 * γ) := by field_simp; ring
  linarith

/-- Acemoglu, Proposition 22.14, a concrete instance (pure revenue extraction, quadratic
adoption cost). The per-period objective is `τ (1−τ)^{α/(1−α)}` times a positive constant, with
peak `τ^COM = 1 − α`; with the technology response `A(τ) ∝ (1−τ)^{1/(1−α)}` the committed
objective is `τ (1−τ)^{(1+α)/(1−α)}`, with unique peak `τ^TA = (1−α)/2 < 1 − α`. So the
hypotheses of `proposition_22_14` hold and the elite strictly prefer the cap `τ̄ = (1−α)/2`. -/
theorem proposition_22_14_instance {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ (1 - α) / 2 →
      commitment_powProd 1 ((1 + α) / (1 - α)) τ <
        commitment_powProd 1 ((1 + α) / (1 - α)) ((1 - α) / 2)) ∧
    (1 - α) / 2 < 1 - α ∧
    StrictMonoOn (commitment_powProd 1 (α / (1 - α))) (Icc 0 (1 - α)) ∧
    StrictAntiOn (commitment_powProd 1 (α / (1 - α))) (Icc (1 - α) 1) := by
  have hα' : 0 < 1 - α := by linarith
  have hpk1 : (1 : ℝ) / (1 + (1 + α) / (1 - α)) = (1 - α) / 2 := by field_simp; ring
  have hpk2 : (1 : ℝ) / (1 + α / (1 - α)) = 1 - α := by field_simp; ring
  have hb1 : 0 < (1 + α) / (1 - α) := by positivity
  have hb2 : 0 < α / (1 - α) := by positivity
  refine ⟨fun τ hτ hne => ?_, by linarith, ?_, ?_⟩
  · have := commitment_powProd_lt_peak one_pos hb1 hτ (by rw [hpk1]; exact hne)
    rwa [hpk1] at this
  · have := commitment_powProd_strictMonoOn one_pos hb2; rwa [hpk2] at this
  · have := commitment_powProd_strictAntiOn one_pos hb2; rwa [hpk2] at this

end PropertyRights

section BlockingDevelopment

/-- Labour market when Condition 22.1 fails (`(θ^e + θ^m) L̄ < 1`): each entrepreneur hires at
most `L̄`, so employment is below the inelastic labour supply `1` at any wage; market clearing
then forces `w = 0`. -/
theorem commitment_wage_zero {θe θm Lbar L : ℝ} (hcond : (θe + θm) * Lbar < 1)
    (hL : L ≤ (θe + θm) * Lbar) : L < 1 := lt_of_le_of_lt hL hcond

/-- Acemoglu, Proposition 22.15, MS p. 967: suppose Condition 22.1 fails (so `w = 0`) and
`φ > 0`. The elite's per-period payoff is `E₀ + A^m M τ (1−τ)^{α/(1−α)}` (own profits, which do
not depend on `A^m`, plus transfers `M > 0` per unit of middle-class productivity); under a cap
`τ̄ ∈ (0, 1]` they tax at `τ_RE = min(τ̄, 1−α)` (Proposition 22.4). The resulting value is
strictly higher with the better technology `A^m(1) > A^m(0)`, so the elite choose `g = 1`. -/
theorem proposition_22_15 {α E0 M A0 A1 τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hM : 0 < M)
    (hA : A0 < A1) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1) :
    E0 + A0 * M * commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) <
      E0 + A1 * M * commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) ∧
    ∀ τ ∈ Icc 0 τbar, E0 + A0 * M * commitment_powProd 1 (α / (1 - α)) τ ≤
      E0 + A0 * M * commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) ∨ A0 < 0 := by
  have hα' : 0 < 1 - α := by linarith
  have hb2 : 0 < α / (1 - α) := by positivity
  have hpk2 : (1 : ℝ) / (1 + α / (1 - α)) = 1 - α := by field_simp; ring
  have hm0 : 0 < min τbar (1 - α) := lt_min hτ0 hα'
  have hm1 : min τbar (1 - α) < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hu := commitment_powProd_pos (a := 1) (b := α / (1 - α)) hm0 hm1
  refine ⟨by nlinarith [mul_pos hM hu], fun τ hτ => ?_⟩
  rcases lt_or_ge A0 0 with h | h
  · exact Or.inr h
  · left
    have hinc := commitment_powProd_strictMonoOn one_pos hb2
    have hdec := commitment_powProd_strictAntiOn one_pos hb2
    rw [hpk2] at hinc hdec
    have hle : commitment_powProd 1 (α / (1 - α)) τ ≤
        commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) := by
      by_cases hne : τ = min τbar (1 - α)
      · rw [hne]
      · exact (commitment_capped_max hα'.le (by linarith) hτ0.le hτ1 hinc hdec hτ hne).le
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg h hM.le)
    nlinarith

/-- The elite's factor-price-manipulation payoff (`φ = 0`, Condition 22.1 holds): profits
`K (A^e − min(A^e, (1−τ)^{1/(1−α)} A^m))`, where `K > 0` collects `((1−α)/α) β^{1/(1−α)} L̄`;
the wage is set by the less productive group's net productivity (Proposition 22.3). -/
noncomputable def commitment_eliteFPM (α K Ae Am τ : ℝ) : ℝ :=
  K * (Ae - min Ae ((1 - τ) ^ (1 / (1 - α)) * Am))

/-- Acemoglu, Proposition 22.16, MS p. 968 (Exercise 22.14): suppose Condition 22.1 holds,
`φ = 0`, `τ̄ < 1` and Condition 22.2 holds with `A^m(0)`: `A^e > (1−τ̄)^{1/(1−α)} A^m(0)`.
Under `g = 0` the elite's best tax is `τ̄` (part 1); and under `g = 1` (productivity
`A^m(1) > A^m(0)`) every tax `τ ∈ [0, τ̄]` gives them strictly less than they get under `g = 0`
(part 2). Hence in any MPE or SPE the elite choose `g = 0`. -/
theorem proposition_22_16 {α K Ae A0 A1 τbar : ℝ} (hα1 : α < 1) (hK : 0 < K) (hA0 : 0 < A0)
    (hA : A0 < A1) (hτ1 : τbar < 1) (hcond : (1 - τbar) ^ (1 / (1 - α)) * A0 < Ae) :
    (∀ τ ∈ Icc 0 τbar, commitment_eliteFPM α K Ae A0 τ ≤ commitment_eliteFPM α K Ae A0 τbar) ∧
    ∀ τ ∈ Icc 0 τbar, commitment_eliteFPM α K Ae A1 τ < commitment_eliteFPM α K Ae A0 τbar := by
  have hα0 : 0 < 1 - α := by linarith
  have hα' : 0 < 1 / (1 - α) := by positivity
  have hpos : 0 < (1 - τbar) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (by linarith) _
  have hmono : ∀ τ ∈ Icc 0 τbar, (1 - τbar) ^ (1 / (1 - α)) ≤ (1 - τ) ^ (1 / (1 - α)) :=
    fun τ hτ => Real.rpow_le_rpow (by linarith) (by linarith [hτ.2]) hα'.le
  constructor
  · intro τ hτ
    unfold commitment_eliteFPM
    have h1 := mul_le_mul_of_nonneg_right (hmono τ hτ) hA0.le
    have : min Ae ((1 - τbar) ^ (1 / (1 - α)) * A0) ≤ min Ae ((1 - τ) ^ (1 / (1 - α)) * A0) :=
      min_le_min le_rfl h1
    nlinarith
  · intro τ hτ
    unfold commitment_eliteFPM
    rw [min_eq_right hcond.le]
    have h1 : (1 - τbar) ^ (1 / (1 - α)) * A0 < (1 - τ) ^ (1 / (1 - α)) * A1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hA hpos)
        (mul_le_mul_of_nonneg_right (hmono τ hτ) (hA0.trans hA).le)
    have : (1 - τbar) ^ (1 / (1 - α)) * A0 < min Ae ((1 - τ) ^ (1 / (1 - α)) * A1) :=
      lt_min hcond h1
    nlinarith

/-- Acemoglu, Exercise 22.14, MS p. 1015: prove Proposition 22.16. -/
theorem exercise_22_14 {α K Ae A0 A1 τbar : ℝ} (hα1 : α < 1) (hK : 0 < K) (hA0 : 0 < A0)
    (hA : A0 < A1) (hτ1 : τbar < 1) (hcond : (1 - τbar) ^ (1 / (1 - α)) * A0 < Ae) :
    ∀ τ ∈ Icc 0 τbar, commitment_eliteFPM α K Ae A1 τ < commitment_eliteFPM α K Ae A0 τbar :=
  (proposition_22_16 hα1 hK hA0 hA hτ1 hcond).2

/-- The elite's value in the political replacement model when in power:
`V^e(E) = (π + β η V^e(M)) / (1 − β (1 − η))`, the solution of
`V = π + β ((1 − η) V + η V^e(M))`. -/
noncomputable def commitment_VE (β pE η VM : ℝ) : ℝ := (pE + β * η * VM) / (1 - β * (1 - η))

theorem commitment_VE_rec {β pE η VM : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) (hη0 : 0 ≤ η) :
    commitment_VE β pE η VM = pE + β * ((1 - η) * commitment_VE β pE η VM + η * VM) := by
  have h : 0 < 1 - β * (1 - η) := by nlinarith [mul_nonneg hβ0 hη0]
  unfold commitment_VE
  field_simp
  ring

/-- `V^e(E) > V^e(M)` is equivalent to `V^e(M) < π/(1−β)`: the elite gain from staying in power
exactly when their payoff under middle-class rule is below their payoff from permanent power. -/
theorem commitment_VE_gt_iff {β pE η VM : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) (hη0 : 0 ≤ η) :
    VM < commitment_VE β pE η VM ↔ VM * (1 - β) < pE := by
  have h : 0 < 1 - β * (1 - η) := by nlinarith [mul_nonneg hβ0 hη0]
  unfold commitment_VE
  rw [lt_div_iff₀ h]
  constructor <;> intro hh <;> nlinarith

/-- `V^e(E)` is strictly decreasing in the replacement probability when `V^e(M) (1−β) < π`. -/
theorem commitment_VE_strictAnti {β pE VM : ℝ} (hβ0 : 0 < β) (hβ : β < 1)
    (hVM : VM * (1 - β) < pE) :
    StrictAntiOn (fun η => commitment_VE β pE η VM) (Icc 0 1) := by
  intro η₁ h₁ η₂ h₂ hlt
  have d1 : 0 < 1 - β * (1 - η₁) := by nlinarith [mul_nonneg hβ0.le h₁.1]
  have d2 : 0 < 1 - β * (1 - η₂) := by nlinarith [mul_nonneg hβ0.le h₂.1]
  simp only [commitment_VE]
  rw [div_lt_div_iff₀ d2 d1]
  have : 0 < (η₂ - η₁) * β * (pE - VM * (1 - β)) := by
    apply mul_pos (mul_pos (by linarith) hβ0); linarith
  nlinarith

/-- Acemoglu, Proposition 22.17, MS p. 968 (Exercise 22.15(1)): political replacement with
Condition 22.1 failing and `φ = 0`. The elite's per-period payoff `π` (own profits) does not
depend on `A^m`; the replacement probability is `η(θ^m C^m)` with `η` strictly increasing and
middle-class net income `C^m = c A^m`, `c > 0` (positive at any tax `τ̄ < 1`). With
`A^m(1) > A^m(0)` the replacement probability is higher under `g = 1`, so, provided the elite
lose from replacement (`V^e(M) < V^e(E)`, equivalently `V^e(M)(1−β) < π`), they strictly prefer
`g = 0`. -/
theorem proposition_22_17 {β pE VM θm c A0 A1 : ℝ} {η : ℝ → ℝ} (hβ0 : 0 < β) (hβ : β < 1)
    (hVM : VM * (1 - β) < pE) (hη : StrictMono η) (hηr : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hθm : 0 < θm) (hc : 0 < c) (hA : A0 < A1) :
    commitment_VE β pE (η (θm * (c * A1))) VM < commitment_VE β pE (η (θm * (c * A0))) VM := by
  apply commitment_VE_strictAnti hβ0 hβ hVM (hηr _) (hηr _)
  apply hη
  have := mul_lt_mul_of_pos_left hA hc
  exact mul_lt_mul_of_pos_left this hθm

/-- Acemoglu, Exercise 22.15(1), MS p. 1015: prove Proposition 22.17. -/
theorem exercise_22_15_1 {β pE VM θm c A0 A1 : ℝ} {η : ℝ → ℝ} (hβ0 : 0 < β) (hβ : β < 1)
    (hVM : VM * (1 - β) < pE) (hη : StrictMono η) (hηr : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hθm : 0 < θm) (hc : 0 < c) (hA : A0 < A1) :
    commitment_VE β pE (η (θm * (c * A1))) VM < commitment_VE β pE (η (θm * (c * A0))) VM :=
  proposition_22_17 hβ0 hβ hVM hη hηr hθm hc hA

/-- Acemoglu, Exercise 22.15(2), MS p. 1015: with `φ > 0` the better technology raises the
elite's per-period payoff (`π(1) = 11/10 > π(0) = 1`, the extra transfers) but also the
replacement probability (`η(1) = 1/2 > η(0) = 0`); with `β = 1/2` and `V^e(M) = 0` the elite's
value is `22/15` under `g = 1` and `2` under `g = 0`, so they still prefer `g = 0`. -/
theorem exercise_22_15_2 :
    commitment_VE (1 / 2) (11 / 10) (1 / 2) 0 = 22 / 15 ∧ commitment_VE (1 / 2) 1 0 0 = 2 ∧
      commitment_VE (1 / 2) (11 / 10) (1 / 2) 0 < commitment_VE (1 / 2) 1 0 0 := by
  unfold commitment_VE; norm_num

/-- Acemoglu, Exercise 22.15(3), MS p. 1015: lump-sum taxes capped at a fraction `s` of
middle-class income `y(g)` (`y(0) = 1`, `y(1) = 2`, `s = 1/2`): the elite's payoff is their
own profit `1` plus `s y(g)`, and the replacement probability is `η = C^m/4` with
`C^m = (1 − s) y(g)`. With `β = 9/10` and `V^e(M) = 0`, the elite's value is `120/17` under
`g = 0` (`η = 1/8`) and `80/13` under `g = 1` (`η = 1/4`): they still prefer `g = 0`. -/
theorem exercise_22_15_3 :
    commitment_VE (9 / 10) (1 + 1 / 2 * 1) ((1 - 1 / 2) * 1 / 4) 0 = 120 / 17 ∧
      commitment_VE (9 / 10) (1 + 1 / 2 * 2) ((1 - 1 / 2) * 2 / 4) 0 = 80 / 13 ∧
      commitment_VE (9 / 10) (1 + 1 / 2 * 2) ((1 - 1 / 2) * 2 / 4) 0 <
        commitment_VE (9 / 10) (1 + 1 / 2 * 1) ((1 - 1 / 2) * 1 / 4) 0 := by
  unfold commitment_VE; norm_num

end BlockingDevelopment

end Acemoglu.PoliticalEconomy
