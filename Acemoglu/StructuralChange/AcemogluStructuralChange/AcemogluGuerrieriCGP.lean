/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriGrowth

/-!
# Acemoglu–Guerrieri: the constant growth path (Acemoglu §20.2.2, Proposition 20.11)

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 832–835, and Exercises
20.14–20.15 (MS p. 846).

* The asymptotic system of a constant growth path in which sector `d` is dominant (`g* = g_d*`,
  `n_d* = n`, `z_d* = g*`) has the unique solution (20.65)–(20.68)
  (`acemogluGuerrieri_dominant_rates`): `g* = n + a_d/(1−α_d)`,
  `z_o* = n − (1−ε)a_o + (1+(1−ε)(1−α_o))a_d/(1−α_d)`,
  `g_o* = n + εa_o + (1−ε(1−α_o))a_d/(1−α_d)`, `n_o* = n − (1−ε)(1−α_o)(a_o/(1−α_o) − a_d/(1−α_d))`.
* Condition (20.64) (`equation_20_64`) and its consequence `(1−ε)(a₂/(1−α₂) − a₁/(1−α₁)) > 0`.
* (20.65)–(20.68) with sector 1 dominant: `equation_20_65`, `equation_20_66`, `equation_20_68`;
  (20.67) corrected (`equation_20_67`: `g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))`, so
  `g₂* > g*` in case (i) of (20.64) but `g₂* < g*` in case (ii)); as printed false
  (`equation_20_67_printed_false`).
* The proof's configuration (1) (sector 2 dominant): the corrected (20.70)
  (`equation_20_70`; printed with `a₁/(1−α₁)` in place of `a₂/(1−α₂)`,
  `equation_20_70_printed_false`), and its inconsistency with Proposition 20.10 under (20.64)
  (`acemogluGuerrieri_sector2_dominance_impossible`).
* The transversality condition: (20.69) sufficient (`equation_20_69`); at equality it can fail
  (`equation_20_69_equality_fails`); TVC forces `z* ≤ r*`
  (`acemogluGuerrieri_tvc_rate_le`); the condition for the CGP is
  `(1−θ)a₁/(1−α₁) < ρ − n`, implied by (20.63) with strict inequality when `θ ≤ 1` or `ρ ≥ n`
  (`equation_20_63`); the printed `r* = θg* + ρ` is wrong when `n ≠ 0`
  (`acemogluGuerrieri_r_star_printed_false`).
* Proposition 20.11 for equilibrium paths (`proposition_20_11`): along any equilibrium path whose
  growth rates converge, under (20.37), (20.64), with `ε ≠ 1`, sector 1 is dominant, `κ → 1`,
  `λ → 1`, `σ_K → α₁`, the limits are (20.65)–(20.68), `ċ/c → a₁/(1−α₁)` and
  `r → r* = ρ + θa₁/(1−α₁)` (Exercise 20.15, `exercise_20_15`). Existence of such a path is not
  proved (Exercise 20.16; programme decision 6).
* Exercise 20.14: (1) the case `ε > 1` (`exercise_20_14_1`); (2) under the converse of (20.64)
  sector 2 is dominant (`exercise_20_14_2`).
* The balanced configuration is excluded by (20.64) (`acemogluGuerrieri_balanced_impossible`);
  "both sectors always grow faster than `n`" (MS p. 835) fails asymptotically in case (ii)
  (`acemogluGuerrieri_sector2_growth_below_n`).
* Path-level tools: `acemogluGuerrieri_cd_growth` (log-differentiating (20.36)),
  `acemogluGuerrieri_sum_growth`, `acemogluGuerrieri_rate_eq_of_ratio_tendsto`,
  `acemogluGuerrieri_kappa_tendsto'`; the book's argument for `g_C* = g*` ("capital would grow
  more than exponentially") is replaced by `C/K → r*/α₁ − g* > 0`, which uses the TVC.
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set AcemogluGuerrieri

section AcemogluGuerrieriCGP

/-- The asymptotic system when sector `d` (with `a_d, α_d`) is dominant and `o` is the other
sector: (20.36) log-differentiated, (20.60), (20.61), `g* = g_d*`, `n_d* = n`, `z_d* = g*`. Its
unique solution is (20.65)–(20.68) (with `d = 1`, `o = 2`) or the formulas of configuration (1)
of the proof (with `d = 2`, `o = 1`). -/
theorem acemogluGuerrieri_dominant_rates {ε n a_d a_o α_d α_o g g_d g_o n_d n_o z_d z_o : ℝ}
    (hε : 0 < ε) (hαd : α_d < 1) (hαo : α_o < 1)
    (hd : g_d = a_d + α_d * z_d + (1 - α_d) * n_d)
    (ho : g_o = a_o + α_o * z_o + (1 - α_o) * n_o)
    (h60 : g / ε + (ε - 1) / ε * g_d - n_d = g / ε + (ε - 1) / ε * g_o - n_o)
    (h61 : g / ε + (ε - 1) / ε * g_d - z_d = g / ε + (ε - 1) / ε * g_o - z_o)
    (hdom : g = g_d) (hn : n_d = n) (hz : z_d = g) :
    g = n + a_d / (1 - α_d) ∧
      z_o = n - (1 - ε) * a_o + (1 + (1 - ε) * (1 - α_o)) * (a_d / (1 - α_d)) ∧
      g_o = n + ε * a_o + (1 - ε * (1 - α_o)) * (a_d / (1 - α_d)) ∧
      n_o = n - (1 - ε) * (1 - α_o) * (a_o / (1 - α_o) - a_d / (1 - α_d)) := by
  have hd1 : (1 - α_d) ≠ 0 := by linarith
  have ho1 : (1 - α_o) ≠ 0 := by linarith
  subst hn
  rw [hz, ← hdom] at hd
  rw [hz, ← hdom] at h61
  have e1 : (1 - α_d) * (g - n_d) = a_d := by linear_combination hd
  have hG : g = n_d + a_d / (1 - α_d) := by
    field_simp; linear_combination e1
  have e2 : ε * z_o = g + (ε - 1) * g_o := by
    field_simp at h61; linear_combination h61
  have e3 : n_o = z_o - g + n_d := by
    have := h60; rw [← hdom] at this; linarith
  have e4 : g_o = ε * a_o + g - ε * (1 - α_o) * (g - n_d) := by
    linear_combination ε * ho + ε * (1 - α_o) * e3 + e2
  have hgo : g_o = n_d + ε * a_o + (1 - ε * (1 - α_o)) * (a_d / (1 - α_d)) := by
    rw [e4, hG]; ring
  have hzo : z_o = n_d - (1 - ε) * a_o + (1 + (1 - ε) * (1 - α_o)) * (a_d / (1 - α_d)) := by
    have : z_o = (g + (ε - 1) * g_o) / ε := by field_simp; linear_combination e2
    rw [this, hgo, hG]; field_simp; ring
  refine ⟨hG, hzo, hgo, ?_⟩
  rw [e3, hzo, hG]; field_simp; ring

/-- The asymptotic relations of a constant growth path: (20.36) log-differentiated in the
limit for both sectors and the limits of (20.60)–(20.61). -/
structure AcemogluGuerrieriAsymptotic (ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ) : Prop where
  h36₁ : g₁ = a₁ + α₁ * z₁ + (1 - α₁) * n₁
  h36₂ : g₂ = a₂ + α₂ * z₂ + (1 - α₂) * n₂
  h60 : g / ε + (ε - 1) / ε * g₁ - n₁ = g / ε + (ε - 1) / ε * g₂ - n₂
  h61 : g / ε + (ε - 1) / ε * g₁ - z₁ = g / ε + (ε - 1) / ε * g₂ - z₂

/-- Acemoglu, (20.64), MS p. 832: either `a₁/(1−α₁) < a₂/(1−α₂)` and `ε < 1`, or
`a₁/(1−α₁) > a₂/(1−α₂)` and `ε > 1`. -/
def equation_20_64 (ε a₁ a₂ α₁ α₂ : ℝ) : Prop :=
  (a₁ / (1 - α₁) < a₂ / (1 - α₂) ∧ ε < 1) ∨ (a₂ / (1 - α₂) < a₁ / (1 - α₁) ∧ 1 < ε)

/-- Under (20.64), `(1 − ε)(a₂/(1−α₂) − a₁/(1−α₁)) > 0`. -/
theorem acemogluGuerrieri_64_pos {ε a₁ a₂ α₁ α₂ : ℝ} (h : equation_20_64 ε a₁ a₂ α₁ α₂) :
    0 < (1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem acemogluGuerrieri_64_ne_one {ε a₁ a₂ α₁ α₂ : ℝ} (h : equation_20_64 ε a₁ a₂ α₁ α₂) :
    ε ≠ 1 := by
  rintro rfl
  have := acemogluGuerrieri_64_pos h
  simp at this

/-- Acemoglu, Proposition 20.11, (20.65)–(20.68), MS p. 833, with sector 1 dominant (`g* = g₁*`,
`n₁* = n`, `z₁* = g*`): `g* = g₁* = z₁* = n + a₁/(1−α₁)` (20.65); `z₂*` as in (20.66) and
`z₂* < g*`; `g₂*` as in (20.67), with `g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))` (so
`g₂* > g*` in case (i) of (20.64) and `g₂* < g*` in case (ii)); `n₂*` as in (20.68) and
`n₂* < n₁* = n`. The dominance is consistent with Proposition 20.10: `g* = min{g₁*, g₂*}` if
`ε < 1`, `max` if `ε > 1`. -/
theorem acemogluGuerrieri_sector1_cgp {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε)
    (hα₁ : α₁ < 1) (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    (g = n + a₁ / (1 - α₁) ∧ g₁ = g ∧ z₁ = g) ∧
      (z₂ = n - (1 - ε) * a₂ + (1 + (1 - ε) * (1 - α₂)) * (a₁ / (1 - α₁)) ∧ z₂ < g) ∧
      (g₂ = n + ε * a₂ + (1 - ε * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
        g₂ - g = ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧
        (a₁ / (1 - α₁) < a₂ / (1 - α₂) ∧ ε < 1 → g < g₂) ∧
        (a₂ / (1 - α₂) < a₁ / (1 - α₁) ∧ 1 < ε → g₂ < g)) ∧
      (n₁ = n ∧ n₂ = n - (1 - ε) * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧ n₂ < n₁) ∧
      (ε < 1 → g = min g₁ g₂) ∧ (1 < ε → g = max g₁ g₂) := by
  obtain ⟨e65, e66, e67, e68⟩ := acemogluGuerrieri_dominant_rates hε hα₁ hα₂ hs.h36₁ hs.h36₂
    hs.h60 hs.h61 hdom hn hz
  have hpos := acemogluGuerrieri_64_pos h64
  have ho : 0 < 1 - α₂ := by linarith
  have hd : g₂ - g = ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) := by
    rw [e67, e65]; field_simp; ring
  have hzn : z₂ - g = -((1 - α₂) * ((1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)))) := by
    rw [e66, e65]; field_simp; ring
  refine ⟨⟨e65, hdom.symm, hz⟩, ⟨e66, ?_⟩, ⟨e67, hd, fun ⟨h1, _⟩ => ?_, fun ⟨h1, _⟩ => ?_⟩,
    ⟨hn, e68, ?_⟩, fun hlt => ?_, fun hgt => ?_⟩
  · have : 0 < (1 - α₂) * ((1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁))) := mul_pos ho hpos
    linarith
  · have : 0 < ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) :=
      mul_pos (mul_pos hε ho) (by linarith)
    linarith
  · have : ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hε ho) (by linarith)
    linarith
  · rw [hn, e68]
    have : 0 < (1 - α₂) * ((1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁))) := mul_pos ho hpos
    nlinarith
  · have : a₁ / (1 - α₁) < a₂ / (1 - α₂) := by
      rcases h64 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    have : 0 < g₂ - g := by rw [hd]; exact mul_pos (mul_pos hε ho) (by linarith)
    rw [← hdom, min_eq_left (by linarith)]
  · have : a₂ / (1 - α₂) < a₁ / (1 - α₁) := by
      rcases h64 with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    have : g₂ - g < 0 := by rw [hd]; exact mul_neg_of_pos_of_neg (mul_pos hε ho) (by linarith)
    rw [← hdom, max_eq_left (by linarith)]

/-- Acemoglu, (20.65), MS p. 833: `g* = g_C* = g₁* = z₁* = n + a₁/(1−α₁)`. -/
theorem equation_20_65 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    g = n + a₁ / (1 - α₁) ∧ g₁ = g ∧ z₁ = g :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).1

/-- Acemoglu, (20.66), MS p. 833: `z₂* = n − (1−ε)a₂ + (1+(1−ε)(1−α₂))a₁/(1−α₁) < g*`. -/
theorem equation_20_66 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    z₂ = n - (1 - ε) * a₂ + (1 + (1 - ε) * (1 - α₂)) * (a₁ / (1 - α₁)) ∧ z₂ < g :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).2.1

/-- Acemoglu, (20.67), MS p. 833, corrected: `g₂* = n + εa₂ + (1−ε(1−α₂))a₁/(1−α₁)` with
`g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))`: `g₂* > g*` in case (i) of (20.64), `g₂* < g*` in
case (ii). -/
theorem equation_20_67 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    g₂ = n + ε * a₂ + (1 - ε * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
      g₂ - g = ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧
      (a₁ / (1 - α₁) < a₂ / (1 - α₂) ∧ ε < 1 → g < g₂) ∧
      (a₂ / (1 - α₂) < a₁ / (1 - α₁) ∧ 1 < ε → g₂ < g) :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).2.2.1

/-- Acemoglu, (20.68), MS p. 833: `n₁* = n`,
`n₂* = n − (1−ε)(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁)) < n₁*`. -/
theorem equation_20_68 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    n₁ = n ∧ n₂ = n - (1 - ε) * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧ n₂ < n₁ :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).2.2.2.1

/-- A concrete solution in case (ii) of (20.64): `ε = 2`, `α₁ = 1/3`, `α₂ = 2/3`, `a₁ = 1`,
`a₂ = 1/4`, `n = 1/100`; `g* = 151/100`, `g₂* = 101/100`, `z₂* = 126/100`, `n₂* = −24/100`. -/
theorem acemogluGuerrieri_case_ii_instance :
    AcemogluGuerrieriAsymptotic 2 1 (1 / 4) (1 / 3) (2 / 3) (151 / 100) (151 / 100) (101 / 100)
      (1 / 100) (-24 / 100) (151 / 100) (126 / 100) ∧ equation_20_64 2 1 (1 / 4) (1 / 3) (2 / 3) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩⟩

/-- (20.67) as printed ("`g₂* > g*`" under (20.37), (20.63), (20.64)) is false: in case (ii)
(`ε = 2`, `α₁ = 1/3`, `α₂ = 2/3`, `a₁ = 1`, `a₂ = 1/4`, `n = 1/100`, `θ = ρ = 1`) the CGP has
`g₂* = 101/100 < g* = 151/100`. -/
theorem equation_20_67_printed_false :
    ¬ ∀ ε n a₁ a₂ α₁ α₂ θ ρ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ, 0 < ε → 0 < α₁ → α₁ < α₂ → α₂ < 1 →
      (1 - θ) * max (a₁ / (1 - α₁)) (a₂ / (1 - α₂)) ≤ ρ - n → equation_20_64 ε a₁ a₂ α₁ α₂ →
      AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ → g = g₁ → n₁ = n →
      z₁ = g → g < g₂ := by
  intro h
  have := h 2 (1 / 100) 1 (1 / 4) (1 / 3) (2 / 3) 1 1 (151 / 100) (151 / 100) (101 / 100)
    (1 / 100) (-24 / 100) (151 / 100) (126 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) acemogluGuerrieri_case_ii_instance.2
    acemogluGuerrieri_case_ii_instance.1 rfl rfl rfl
  norm_num at this

/-- Acemoglu, (20.70), MS p. 834, corrected: in configuration (1) of the proof (sector 2
dominant: `g* = g₂*`, `n₂* = n`, `z₂* = g*`) the unique solution is `g* = n + a₂/(1−α₂)`,
`z₁* = n − (1−ε)a₁ + (1+(1−ε)(1−α₁))a₂/(1−α₂)`, `g₁* = n + εa₁ + (1−ε(1−α₁))a₂/(1−α₂)` (printed
with `a₁/(1−α₁)` in the last terms) and `n₁* = n − (1−ε)(1−α₁)(a₁/(1−α₁) − a₂/(1−α₂))`; moreover
`g₁* − g₂* = ε(1−α₁)(a₁/(1−α₁) − a₂/(1−α₂))`. -/
theorem equation_20_70 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₂) (hn : n₂ = n) (hz : z₂ = g) :
    g = n + a₂ / (1 - α₂) ∧
      z₁ = n - (1 - ε) * a₁ + (1 + (1 - ε) * (1 - α₁)) * (a₂ / (1 - α₂)) ∧
      g₁ = n + ε * a₁ + (1 - ε * (1 - α₁)) * (a₂ / (1 - α₂)) ∧
      n₁ = n - (1 - ε) * (1 - α₁) * (a₁ / (1 - α₁) - a₂ / (1 - α₂)) ∧
      g₁ - g₂ = ε * (1 - α₁) * (a₁ / (1 - α₁) - a₂ / (1 - α₂)) := by
  obtain ⟨e1, e2, e3, e4⟩ := acemogluGuerrieri_dominant_rates hε hα₂ hα₁ hs.h36₂ hs.h36₁
    hs.h60.symm hs.h61.symm hdom hn hz
  refine ⟨e1, e2, e3, e4, ?_⟩
  rw [e3, ← hdom, e1]
  have : (1 - α₁) ≠ 0 := by linarith
  field_simp; ring

/-- (20.70) as printed (`g₁* = n + εa₁ + (1−ε(1−α₁))a₁/(1−α₁)`) is false: with `ε = 1/2`,
`α₁ = 1/3`, `α₂ = 2/3`, `a₁ = a₂ = 1`, `n = 0` the sector-2-dominant solution has `g₁* = 5/2`,
while the printed formula gives `3/2`. -/
theorem equation_20_70_printed_false :
    ¬ ∀ ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ, 0 < ε → α₁ < 1 → α₂ < 1 →
      AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ → g = g₂ → n₂ = n →
      z₂ = g → g₁ = n + ε * a₁ + (1 - ε * (1 - α₁)) * (a₁ / (1 - α₁)) := by
  intro h
  have := h (1 / 2) 0 1 1 (1 / 3) (2 / 3) 3 (5 / 2) 3 (1 / 2) 0 (7 / 2) 3 (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ rfl rfl rfl
  norm_num at this

/-- Configuration (1) of the proof is impossible: under (20.64), a CGP in which sector 2 is
dominant violates Proposition 20.10 (`g* = min{g₁*, g₂*}` for `ε < 1`, `max` for `ε > 1`). -/
theorem acemogluGuerrieri_sector2_dominance_impossible
    {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1) (hα₂ : α₂ < 1)
    (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₂) (hn : n₂ = n) (hz : z₂ = g)
    (h10 : (ε < 1 → g = min g₁ g₂) ∧ (1 < ε → g = max g₁ g₂)) : False := by
  have hd := (equation_20_70 hε hα₁ hα₂ hs hdom hn hz).2.2.2.2
  have ho : 0 < 1 - α₁ := by linarith
  rcases h64 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hneg : g₁ - g₂ < 0 := by
      rw [hd]; exact mul_neg_of_pos_of_neg (mul_pos hε ho) (by linarith)
    have := h10.1 h2
    rw [hdom] at this
    have := min_le_left g₁ g₂
    linarith
  · have hpos : 0 < g₁ - g₂ := by
      rw [hd]; exact mul_pos (mul_pos hε ho) (by linarith)
    have := h10.2 h2
    rw [hdom] at this
    have := le_max_left g₁ g₂
    linarith

/-- The balanced configuration `g₁* = g₂*` with `n₁* = n₂* = n` and `z₁* = z₂* = g*` requires
`a₁/(1−α₁) = a₂/(1−α₂)`, which (20.64) excludes. -/
theorem acemogluGuerrieri_balanced_impossible {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ}
    (hα₁ : α₁ < 1) (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (h1 : g₁ = g) (h2 : g₂ = g) (hn₁ : n₁ = n) (hn₂ : n₂ = n) (hz₁ : z₁ = g) (hz₂ : z₂ = g) :
    False := by
  have e1 := hs.h36₁; have e2 := hs.h36₂
  rw [h1, hz₁, hn₁] at e1; rw [h2, hz₂, hn₂] at e2
  have k1 : a₁ / (1 - α₁) = g - n := by
    rw [div_eq_iff (by linarith)]; linarith
  have k2 : a₂ / (1 - α₂) = g - n := by
    rw [div_eq_iff (by linarith)]; linarith
  have := acemogluGuerrieri_64_pos h64
  rw [k1, k2, sub_self, mul_zero] at this
  exact lt_irrefl _ this

/-- `t ↦ log K(t) − ∫₀ᵗ r` has derivative `z − r` (`K̇ = zK`, `r` continuous). -/
theorem acemogluGuerrieri_hasDerivAt_log_discount {K z r : ℝ → ℝ} (hK : ∀ t, 0 < K t)
    (hKd : ∀ t, HasDerivAt K (z t * K t) t) (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun τ => log (K τ) - ∫ s in (0 : ℝ)..τ, r s) (z t - r t) t :=
  (acemogluGuerrieri_hasDerivAt_log_path hK hKd t).sub
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt)

/-- Acemoglu, (20.69), MS p. 833: if `K̇/K → z*` and `r → r*` with `z* < r*`, the transversality
condition (20.59) `K(t) exp(−∫₀ᵗ r) → 0` holds. -/
theorem equation_20_69 {K z r : ℝ → ℝ} {zs rs : ℝ} (hK : ∀ t, 0 < K t)
    (hKd : ∀ t, HasDerivAt K (z t * K t) t) (hr : Continuous r) (hz : Tendsto z atTop (𝓝 zs))
    (hrl : Tendsto r atTop (𝓝 rs)) (hlt : zs < rs) :
    Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0) := by
  have h := acemogluGuerrieri_tendsto_atBot_of_deriv
    (acemogluGuerrieri_hasDerivAt_log_discount hK hKd hr) (hz.sub hrl) (by linarith)
  refine (tendsto_exp_atBot.comp h).congr fun t => ?_
  simp only [Function.comp_apply, sub_eq_add_neg, exp_add, exp_log (hK t)]

/-- The transversality condition forces `z* ≤ r*`. -/
theorem acemogluGuerrieri_tvc_rate_le {K z r : ℝ → ℝ} {zs rs : ℝ} (hK : ∀ t, 0 < K t)
    (hKd : ∀ t, HasDerivAt K (z t * K t) t) (hr : Continuous r) (hz : Tendsto z atTop (𝓝 zs))
    (hrl : Tendsto r atTop (𝓝 rs))
    (htvc : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0)) : zs ≤ rs := by
  by_contra hc
  have hc := not_le.mp hc
  have h := acemogluGuerrieri_tendsto_atTop_of_deriv
    (acemogluGuerrieri_hasDerivAt_log_discount hK hKd hr) (hz.sub hrl) (by linarith)
  have h2 : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop atTop := by
    refine (tendsto_exp_atTop.comp h).congr fun t => ?_
    simp only [Function.comp_apply, sub_eq_add_neg, exp_add, exp_log (hK t)]
  exact not_tendsto_nhds_of_tendsto_atTop h2 0 htvc

/-- (20.69) cannot be weakened to `≤`: with `r ≡ r*` and `K(t) = e^{r*t}` the growth rate of `K`
equals `r*` and `K(t) exp(−∫₀ᵗ r) = 1` does not tend to `0` (so with equality in (20.63) the
TVC fails). -/
theorem equation_20_69_equality_fails (rs : ℝ) :
    (∀ t, HasDerivAt (fun τ => exp (rs * τ)) (rs * exp (rs * t)) t) ∧
      ¬ Tendsto (fun t => exp (rs * t) * exp (-∫ _ in (0 : ℝ)..t, rs)) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, ?_⟩
  · have := ((hasDerivAt_id t).const_mul rs).exp
    simpa [mul_comm] using this
  · have e : (fun t => exp (rs * t) * exp (-∫ _ in (0 : ℝ)..t, rs)) = fun _ => 1 := by
      funext t
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← exp_add]
      ring_nf; exact exp_zero
    rw [e]
    intro h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

/-- Acemoglu, (20.63), MS p. 832: `ρ − n ≥ (1 − θ) max{a₁/(1−α₁), a₂/(1−α₂)}`. -/
def equation_20_63 (ρ n θ a₁ a₂ α₁ α₂ : ℝ) : Prop :=
  (1 - θ) * max (a₁ / (1 - α₁)) (a₂ / (1 - α₂)) ≤ ρ - n

/-- What the CGP of Proposition 20.11 needs for (20.69) is `(1−θ)a₁/(1−α₁) < ρ − n`
(`z* = n + a₁/(1−α₁) < r* = ρ + θa₁/(1−α₁)`). It follows from (20.63) with strict inequality
when `θ ≤ 1` or `ρ ≥ n` (with `a₁ > 0`, `α₁ < 1`); as printed (`≥`) it is not enough
(`equation_20_69_equality_fails`). -/
theorem equation_20_63_strict {ρ n θ a₁ a₂ α₁ α₂ : ℝ} (ha₁ : 0 < a₁) (hα₁ : α₁ < 1)
    (h63 : (1 - θ) * max (a₁ / (1 - α₁)) (a₂ / (1 - α₂)) < ρ - n) (hθ : θ ≤ 1 ∨ n ≤ ρ) :
    (1 - θ) * (a₁ / (1 - α₁)) < ρ - n ∧
      n + a₁ / (1 - α₁) < ρ + θ * (a₁ / (1 - α₁)) := by
  have hG : 0 < a₁ / (1 - α₁) := div_pos ha₁ (by linarith)
  have key : (1 - θ) * (a₁ / (1 - α₁)) < ρ - n := by
    rcases hθ with hθ | hρ
    · have := mul_le_mul_of_nonneg_left (le_max_left (a₁ / (1 - α₁)) (a₂ / (1 - α₂)))
        (by linarith : 0 ≤ 1 - θ)
      linarith
    · rcases le_or_gt θ 1 with hθ | hθ
      · have := mul_le_mul_of_nonneg_left (le_max_left (a₁ / (1 - α₁)) (a₂ / (1 - α₂)))
          (by linarith : 0 ≤ 1 - θ)
        linarith
      · have : (1 - θ) * (a₁ / (1 - α₁)) < 0 := mul_neg_of_neg_of_pos (by linarith) hG
        linarith
  exact ⟨key, by linarith⟩

/-- Without `θ ≤ 1` or `ρ ≥ n`, (20.63) (even strict) does not give the TVC: `θ = 2`,
`a₁/(1−α₁) = 1`, `a₂/(1−α₂) = 3`, `ρ − n = −2`. -/
theorem equation_20_63_insufficient :
    (1 - 2) * max ((1 / 2 : ℝ) / (1 - 1 / 2)) ((3 / 2) / (1 - 1 / 2)) < (0 : ℝ) - 2 ∧
      ¬ ((1 - 2) * ((1 / 2 : ℝ) / (1 - 1 / 2)) < (0 : ℝ) - 2) := by
  norm_num

/-- The asymptotic interest rate from the Euler equation (20.58): if `ċ/c = (r − ρ)/θ` and
`ċ/c → g_c*` then `r → ρ + θ g_c*`. -/
theorem acemogluGuerrieri_r_tendsto {r gc : ℝ → ℝ} {ρ θ gcs : ℝ} (hθ : 0 < θ)
    (heuler : ∀ t, gc t = (r t - ρ) / θ) (hgc : Tendsto gc atTop (𝓝 gcs)) :
    Tendsto r atTop (𝓝 (ρ + θ * gcs)) := by
  have e : r = fun t => ρ + θ * gc t := funext fun t => by rw [heuler t]; field_simp; ring
  rw [e]
  exact (hgc.const_mul θ).const_add ρ

/-- The proof of Proposition 20.11 writes `r* = θg* + ρ`; with `g*` the growth rate of total
output and per-capita consumption growing at `g* − n`, the Euler equation gives
`r* = θ(g* − n) + ρ`, which differs from `θg* + ρ` whenever `θn ≠ 0`. -/
theorem acemogluGuerrieri_r_star_printed_false {ρ θ n gs : ℝ} (hθ : θ ≠ 0) (hn : n ≠ 0) :
    θ * (gs - n) + ρ ≠ θ * gs + ρ := by
  intro h
  have : θ * n = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hθ h
  · exact hn h

variable {E : AcemogluGuerrieri}

/-- Log-differentiating `Y = A K^α L^{1−α}` along paths: `g = a + αz + (1−α)n`. -/
theorem acemogluGuerrieri_cd_growth {A K L Y z n g : ℝ → ℝ} {a α : ℝ} (hA : ∀ t, 0 < A t)
    (hK : ∀ t, 0 < K t) (hL : ∀ t, 0 < L t) (hY : ∀ t, Y t = A t * K t ^ α * L t ^ (1 - α))
    (dA : ∀ t, HasDerivAt A (a * A t) t) (dK : ∀ t, HasDerivAt K (z t * K t) t)
    (dL : ∀ t, HasDerivAt L (n t * L t) t) (dY : ∀ t, HasDerivAt Y (g t * Y t) t) (t : ℝ) :
    g t = a + α * z t + (1 - α) * n t := by
  have pY : ∀ t, 0 < Y t := fun t => by
    rw [hY t]; have := hA t; have := hK t; have := hL t; positivity
  have e : (fun τ => log (Y τ)) = fun τ => log (A τ) + α * log (K τ) + (1 - α) * log (L τ) := by
    funext τ
    have := hA τ; have := hK τ; have := hL τ
    rw [hY τ, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow (hK τ), log_rpow (hL τ)]
  have h1 := acemogluGuerrieri_hasDerivAt_log_path pY dY t
  rw [e] at h1
  have h2 := ((acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => a) hA dA t).add
    ((acemogluGuerrieri_hasDerivAt_log_path hK dK t).const_mul α)).add
    ((acemogluGuerrieri_hasDerivAt_log_path hL dL t).const_mul (1 - α))
  exact h1.unique h2

/-- Growth of a sum: `X = X₁ + X₂` gives `xX = x₁X₁ + x₂X₂`. -/
theorem acemogluGuerrieri_sum_growth {X X₁ X₂ x x₁ x₂ : ℝ → ℝ} (hs : ∀ t, X₁ t + X₂ t = X t)
    (dX : ∀ t, HasDerivAt X (x t * X t) t) (d1 : ∀ t, HasDerivAt X₁ (x₁ t * X₁ t) t)
    (d2 : ∀ t, HasDerivAt X₂ (x₂ t * X₂ t) t) (t : ℝ) :
    x t * X t = x₁ t * X₁ t + x₂ t * X₂ t := by
  have h := (d1 t).add (d2 t)
  have e : X₁ + X₂ = X := funext hs
  rw [e] at h
  exact (dX t).unique h

/-- Two positive quantities whose ratio converges to `c > 0` have the same asymptotic growth
rate. -/
theorem acemogluGuerrieri_rate_eq_of_ratio_tendsto {X Y gX gY : ℝ → ℝ} {a b c : ℝ}
    (hX : ∀ t, 0 < X t) (hY : ∀ t, 0 < Y t) (hXd : ∀ t, HasDerivAt X (gX t * X t) t)
    (hYd : ∀ t, HasDerivAt Y (gY t * Y t) t) (ha : Tendsto gX atTop (𝓝 a))
    (hb : Tendsto gY atTop (𝓝 b)) (hc : 0 < c) (hr : Tendsto (fun t => X t / Y t) atTop (𝓝 c)) :
    a = b := by
  refine acemogluGuerrieri_growth_eq_of_ratio_bounded (m := c / 2) (M := 2 * c) hX hY hXd hYd ha
    hb (by linarith) ?_
  filter_upwards [hr.eventually (Ioo_mem_nhds (by linarith : c / 2 < c)
    (by linarith : c < 2 * c))] with t ht
  exact ⟨ht.1.le, ht.2.le⟩

/-- (20.46) asymptotically, in the form used for Proposition 20.11: if `β log(Y₁/Y₂) → −∞` then
`κ → 1`; if it tends to `+∞` then `κ → 0`. -/
theorem acemogluGuerrieri_kappa_tendsto' (hv : E.Valid) {κ X : ℝ → ℝ} (hX : ∀ t, 0 < X t)
    (hκ : ∀ t, κ t = (1 + E.B * X t ^ E.β)⁻¹) :
    (Tendsto (fun t => E.β * log (X t)) atTop atBot → Tendsto κ atTop (𝓝 1)) ∧
      (Tendsto (fun t => E.β * log (X t)) atTop atTop → Tendsto κ atTop (𝓝 0)) := by
  have hB := acemogluGuerrieri_B_pos hv
  have hrp : ∀ t, X t ^ E.β = exp (E.β * log (X t)) := fun t => by
    rw [rpow_def_of_pos (hX t), mul_comm]
  constructor
  · intro h
    have h1 : Tendsto (fun t => X t ^ E.β) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp h).congr fun t => (hrp t).symm
    have h2 := ((h1.const_mul E.B).const_add 1).inv₀ (by norm_num)
    rw [mul_zero, add_zero, inv_one] at h2
    exact h2.congr fun t => (hκ t).symm
  · intro h
    have h1 : Tendsto (fun t => X t ^ E.β) atTop atTop :=
      (tendsto_exp_atTop.comp h).congr fun t => (hrp t).symm
    have h2 := (tendsto_atTop_add_const_left atTop 1 (h1.const_mul_atTop hB)).inv_tendsto_atTop
    exact h2.congr fun t => (hκ t).symm

/-- Two convergent functions that agree everywhere have the same limit. -/
theorem acemogluGuerrieri_lim_eq {f h : ℝ → ℝ} {a b : ℝ} (hfh : ∀ t, f t = h t)
    (hf : Tendsto f atTop (𝓝 a)) (hh : Tendsto h atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique (hf.congr hfh) hh

/-- Acemoglu, Proposition 20.11, MS p. 833, for equilibrium paths. Consider an equilibrium path
of the Acemoglu–Guerrieri economy (sectoral technologies (20.36), market clearing (20.39)–(20.40),
the allocation conditions (20.42)–(20.43) with `Y` from (20.34), the interest rate (20.45), the
resource constraint (20.35) with equality, the Euler equation (20.58) and the transversality
condition (20.59)) along which the growth rates `n_s, z_s, K̇/K, ċ/c` converge and the limiting
interest rate `ρ + θ g_c*` is positive. Under (20.37) and (20.64): sector 1 is asymptotically
dominant, `κ → 1`, `λ → 1`, the capital share tends to `σ_K* = α₁`, the limits are
(20.65)–(20.68), per-capita consumption grows at `a₁/(1−α₁)` (so `g_C* = g*`), and
`r → ρ + θa₁/(1−α₁)` (Exercise 20.15). The book's uniqueness argument (configurations (1)–(2)) is
the case analysis of the proof; existence of such a path is Exercise 20.16 (not proved here,
programme decision 6). -/
theorem proposition_20_11 (hv : E.Valid) {n a₁ a₂ ρ θ : ℝ}
    {L K K₁ K₂ L₁ L₂ Y₁ Y₂ A₁ A₂ c r n₁ n₂ z₁ z₂ g₁ g₂ z g gc : ℝ → ℝ}
    {n₁s n₂s z₁s z₂s zs gcs : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ)
    (pL : ∀ t, 0 < L t) (pK₁ : ∀ t, 0 < K₁ t) (pK₂ : ∀ t, 0 < K₂ t) (pL₁ : ∀ t, 0 < L₁ t)
    (pL₂ : ∀ t, 0 < L₂ t) (pA₁ : ∀ t, 0 < A₁ t) (pA₂ : ∀ t, 0 < A₂ t) (pc : ∀ t, 0 < c t)
    (dL : ∀ t, HasDerivAt L (n * L t) t) (dA₁ : ∀ t, HasDerivAt A₁ (a₁ * A₁ t) t)
    (dA₂ : ∀ t, HasDerivAt A₂ (a₂ * A₂ t) t) (dK : ∀ t, HasDerivAt K (z t * K t) t)
    (dK₁ : ∀ t, HasDerivAt K₁ (z₁ t * K₁ t) t) (dK₂ : ∀ t, HasDerivAt K₂ (z₂ t * K₂ t) t)
    (dL₁ : ∀ t, HasDerivAt L₁ (n₁ t * L₁ t) t) (dL₂ : ∀ t, HasDerivAt L₂ (n₂ t * L₂ t) t)
    (dY₁ : ∀ t, HasDerivAt Y₁ (g₁ t * Y₁ t) t) (dY₂ : ∀ t, HasDerivAt Y₂ (g₂ t * Y₂ t) t)
    (dY : ∀ t, HasDerivAt (fun τ => E.cesOutput (Y₁ τ) (Y₂ τ))
      (g t * E.cesOutput (Y₁ t) (Y₂ t)) t)
    (dc : ∀ t, HasDerivAt c (gc t * c t) t)
    (e36₁ : ∀ t, Y₁ t = A₁ t * K₁ t ^ E.α₁ * L₁ t ^ (1 - E.α₁))
    (e36₂ : ∀ t, Y₂ t = A₂ t * K₂ t ^ E.α₂ * L₂ t ^ (1 - E.α₂))
    (e39 : ∀ t, L₁ t + L₂ t = L t) (e40 : ∀ t, K₁ t + K₂ t = K t)
    (e42 : ∀ t, E.γ * (1 - E.α₁) * (E.cesOutput (Y₁ t) (Y₂ t) / Y₁ t) ^ (1 / E.ε) *
        (Y₁ t / L₁ t) =
      (1 - E.γ) * (1 - E.α₂) * (E.cesOutput (Y₁ t) (Y₂ t) / Y₂ t) ^ (1 / E.ε) * (Y₂ t / L₂ t))
    (e43 : ∀ t, E.γ * E.α₁ * (E.cesOutput (Y₁ t) (Y₂ t) / Y₁ t) ^ (1 / E.ε) * (Y₁ t / K₁ t) =
      (1 - E.γ) * E.α₂ * (E.cesOutput (Y₁ t) (Y₂ t) / Y₂ t) ^ (1 / E.ε) * (Y₂ t / K₂ t))
    (e45 : ∀ t, r t = E.γ * E.α₁ * (E.cesOutput (Y₁ t) (Y₂ t) / Y₁ t) ^ (1 / E.ε) *
      (Y₁ t / K₁ t))
    (e35 : ∀ t, z t * K t = E.cesOutput (Y₁ t) (Y₂ t) - L t * c t)
    (e58 : ∀ t, gc t = (r t - ρ) / θ) (hr : Continuous r)
    (e59 : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0))
    (ln₁ : Tendsto n₁ atTop (𝓝 n₁s)) (ln₂ : Tendsto n₂ atTop (𝓝 n₂s))
    (lz₁ : Tendsto z₁ atTop (𝓝 z₁s)) (lz₂ : Tendsto z₂ atTop (𝓝 z₂s))
    (lz : Tendsto z atTop (𝓝 zs)) (lgc : Tendsto gc atTop (𝓝 gcs))
    (hrs : 0 < ρ + θ * gcs) :
    Tendsto (fun t => K₁ t / K t) atTop (𝓝 1) ∧ Tendsto (fun t => L₁ t / L t) atTop (𝓝 1) ∧
      Tendsto g atTop (𝓝 (n + a₁ / (1 - E.α₁))) ∧ Tendsto g₁ atTop (𝓝 (n + a₁ / (1 - E.α₁))) ∧
      z₁s = n + a₁ / (1 - E.α₁) ∧ zs = n + a₁ / (1 - E.α₁) ∧ n₁s = n ∧
      z₂s = n - (1 - E.ε) * a₂ + (1 + (1 - E.ε) * (1 - E.α₂)) * (a₁ / (1 - E.α₁)) ∧
      Tendsto g₂ atTop (𝓝 (n + E.ε * a₂ + (1 - E.ε * (1 - E.α₂)) * (a₁ / (1 - E.α₁)))) ∧
      n₂s = n - (1 - E.ε) * (1 - E.α₂) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁)) ∧
      Tendsto (fun t => r t * K t / E.cesOutput (Y₁ t) (Y₂ t)) atTop (𝓝 E.α₁) ∧
      gcs = a₁ / (1 - E.α₁) ∧ Tendsto r atTop (𝓝 (ρ + θ * (a₁ / (1 - E.α₁)))) := by
  -- basic facts
  have he := hv.ε_pos
  have hε1 := acemogluGuerrieri_64_ne_one h64
  have hα₁ := hv.α₁_pos
  have hα₁1 : E.α₁ < 1 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have hα₂1 := hv.α₂_lt_one
  have pY₁ : ∀ t, 0 < Y₁ t := fun t => by
    rw [e36₁ t]; have := pA₁ t; have := pK₁ t; have := pL₁ t; positivity
  have pY₂ : ∀ t, 0 < Y₂ t := fun t => by
    rw [e36₂ t]; have := pA₂ t; have := pK₂ t; have := pL₂ t; positivity
  have pY : ∀ t, 0 < E.cesOutput (Y₁ t) (Y₂ t) := fun t =>
    acemogluGuerrieri_cesOutput_pos hv (pY₁ t) (pY₂ t)
  have pK : ∀ t, 0 < K t := fun t => by rw [← e40 t]; linarith [pK₁ t, pK₂ t]
  -- sectoral growth rates
  have hg₁ := acemogluGuerrieri_cd_growth pA₁ pK₁ pL₁ e36₁ dA₁ dK₁ dL₁ dY₁
  have hg₂ := acemogluGuerrieri_cd_growth pA₂ pK₂ pL₂ e36₂ dA₂ dK₂ dL₂ dY₂
  set g₁s := a₁ + E.α₁ * z₁s + (1 - E.α₁) * n₁s with hg₁s
  set g₂s := a₂ + E.α₂ * z₂s + (1 - E.α₂) * n₂s with hg₂s
  have lg₁ : Tendsto g₁ atTop (𝓝 g₁s) :=
    (((lz₁.const_mul E.α₁).const_add a₁).add (ln₁.const_mul (1 - E.α₁))).congr
      fun t => (hg₁ t).symm
  have lg₂ : Tendsto g₂ atTop (𝓝 g₂s) :=
    (((lz₂.const_mul E.α₂).const_add a₂).add (ln₂.const_mul (1 - E.α₂))).congr
      fun t => (hg₂ t).symm
  -- Proposition 20.10
  have h10 := proposition_20_10 hv pY₁ pY₂ dY₁ dY₂ lg₁ lg₂ dY
  obtain ⟨gs, lg, hrule⟩ : ∃ gs, Tendsto g atTop (𝓝 gs) ∧
      ((E.ε < 1 → gs = min g₁s g₂s) ∧ (1 < E.ε → gs = max g₁s g₂s)) := by
    rcases lt_or_gt_of_ne hε1 with h | h
    · exact ⟨_, h10.1 h, fun _ => rfl, fun h' => absurd h' (by linarith)⟩
    · exact ⟨_, h10.2 h, fun h' => absurd h' (by linarith), fun _ => rfl⟩
  -- (20.60), (20.61) in the limit
  have pYf : ∀ τ, 0 < (fun s => E.cesOutput (Y₁ s) (Y₂ s)) τ := pY
  have h60 : gs / E.ε + (E.ε - 1) / E.ε * g₁s - n₁s = gs / E.ε + (E.ε - 1) / E.ε * g₂s - n₂s :=
    acemogluGuerrieri_lim_eq (fun t => equation_20_60 hv pYf pY₁ pY₂ pL₁ pL₂ dY dY₁ dY₂ dL₁ dL₂
      e42) (((lg.div_const _).add (lg₁.const_mul _)).sub ln₁)
      (((lg.div_const _).add (lg₂.const_mul _)).sub ln₂)
  have h61 : gs / E.ε + (E.ε - 1) / E.ε * g₁s - z₁s = gs / E.ε + (E.ε - 1) / E.ε * g₂s - z₂s :=
    acemogluGuerrieri_lim_eq (fun t => equation_20_61 hv pYf pY₁ pY₂ pK₁ pK₂ dY dY₁ dY₂ dK₁ dK₂
      e43) (((lg.div_const _).add (lg₁.const_mul _)).sub lz₁)
      (((lg.div_const _).add (lg₂.const_mul _)).sub lz₂)
  have hs : AcemogluGuerrieriAsymptotic E.ε a₁ a₂ E.α₁ E.α₂ gs g₁s g₂s n₁s n₂s z₁s z₂s :=
    ⟨rfl, rfl, h60, h61⟩
  -- the static equilibrium at each date
  have hst : ∀ t, L₁ t / L t = E.lam (K₁ t / K t) ∧ E.StaticEqm (K t) (L t) (A₁ t) (A₂ t)
      (K₁ t / K t) := fun t => by
    have := equation_20_46_47 hv (Y := E.cesOutput (Y₁ t) (Y₂ t)) (pY t) (pA₁ t) (pA₂ t) (pK₁ t)
      (pK₂ t) (pL₁ t) (pL₂ t) (by rw [← e36₁ t, ← e36₂ t]; exact e42 t)
      (by rw [← e36₁ t, ← e36₂ t]; exact e43 t)
    rwa [e39 t, e40 t] at this
  set κ : ℝ → ℝ := fun t => K₁ t / K t with hκdef
  have κ0 : ∀ t, 0 < κ t := fun t => div_pos (pK₁ t) (pK t)
  have κ1 : ∀ t, κ t < 1 := fun t => by
    simp only [hκdef]; rw [div_lt_one (pK t), ← e40 t]; linarith [pK₂ t]
  have hκK : ∀ t, κ t * K t = K₁ t := fun t => by simp only [hκdef]; field_simp [(pK t).ne']
  have hκK2 : ∀ t, (1 - κ t) * K t = K₂ t := fun t => by
    simp only [hκdef]; field_simp [(pK t).ne']; linarith [e40 t]
  have hlamL : ∀ t, E.lam (κ t) * L t = L₁ t := fun t => by
    rw [← (hst t).1]; field_simp [(pL t).ne']
  have hlamL2 : ∀ t, (1 - E.lam (κ t)) * L t = L₂ t := fun t => by
    rw [← (hst t).1]; field_simp [(pL t).ne']; linarith [e39 t]
  have hY₁eq : ∀ t, E.Y₁ (A₁ t) (K t) (L t) (κ t) (E.lam (κ t)) = Y₁ t := fun t => by
    unfold AcemogluGuerrieri.Y₁; rw [hκK, hlamL, e36₁ t]
  have hY₂eq : ∀ t, E.Y₂ (A₂ t) (K t) (L t) (κ t) (E.lam (κ t)) = Y₂ t := fun t => by
    unfold AcemogluGuerrieri.Y₂; rw [hκK2, hlamL2, e36₂ t]
  have hκform : ∀ t, κ t = (1 + E.B * (Y₁ t / Y₂ t) ^ E.β)⁻¹ := fun t => by
    have := (hst t).2.2.2
    rwa [hY₁eq, hY₂eq] at this
  have hσ : ∀ t, r t * K t / E.cesOutput (Y₁ t) (Y₂ t) = E.sigmaK (κ t) := fun t => by
    have h51 := equation_20_51 hv hε1 (pK t) (pL t) (pA₁ t) (pA₂ t) (hst t).2
    rw [hY₁eq, hY₂eq] at h51
    rw [← h51.2, ← h51.1, e45 t, hκK]
  -- the interest rate and `z* = g*`
  set rs := ρ + θ * gcs with hrsdef
  have lr : Tendsto r atTop (𝓝 rs) := acemogluGuerrieri_r_tendsto hθ e58 lgc
  have hgz : gs = zs := by
    have hev := lr.eventually (Ioo_mem_nhds (by linarith : rs / 2 < rs) (by linarith : rs < 2 * rs))
    refine acemogluGuerrieri_growth_eq_of_ratio_bounded (m := rs / 2 / E.α₂)
      (M := 2 * rs / E.α₁) pY pK dY dK lg lz
      (div_pos (by linarith) (by linarith [hv.α₁_lt_α₂])) ?_
    filter_upwards [hev] with t ht
    obtain ⟨b1, b2⟩ := acemogluGuerrieri_sigmaK_bounds hv (κ0 t) (κ1 t)
    have hYK : E.cesOutput (Y₁ t) (Y₂ t) / K t = r t / E.sigmaK (κ t) := by
      rw [← hσ t]; field_simp [(pK t).ne', (pY t).ne']
      have : 0 < r t := by linarith [ht.1]
      field_simp
    have hs0 : 0 < E.sigmaK (κ t) := by linarith
    rw [hYK]
    constructor
    · rw [div_le_div_iff₀ (by linarith [hv.α₁_lt_α₂]) hs0]
      nlinarith [ht.1]
    · rw [div_le_div_iff₀ hs0 hα₁]
      nlinarith [ht.2]
  -- growth of `β log(Y₁/Y₂)` and of the sector shares
  have hlogX : ∀ t, HasDerivAt (fun τ => E.β * log (Y₁ τ / Y₂ τ)) (E.β * (g₁ t - g₂ t)) t :=
    fun t => by
      have e : (fun τ => E.β * log (Y₁ τ / Y₂ τ)) =
          fun τ => E.β * (log (Y₁ τ) - log (Y₂ τ)) := by
        funext τ; rw [log_div (pY₁ τ).ne' (pY₂ τ).ne']
      rw [e]
      exact ((acemogluGuerrieri_hasDerivAt_log_path pY₁ dY₁ t).sub
        (acemogluGuerrieri_hasDerivAt_log_path pY₂ dY₂ t)).const_mul E.β
  have llogX : Tendsto (fun t => E.β * (g₁ t - g₂ t)) atTop (𝓝 (E.β * (g₁s - g₂s))) :=
    (lg₁.sub lg₂).const_mul E.β
  have pX : ∀ t, 0 < Y₁ t / Y₂ t := fun t => div_pos (pY₁ t) (pY₂ t)
  obtain ⟨hκ1, hκ0⟩ := acemogluGuerrieri_kappa_tendsto' hv pX hκform
  have dLc : ∀ t, HasDerivAt (fun τ => L τ * c τ) ((n + gc t) * (L t * c t)) t := fun t => by
    have := (dL t).mul (dc t)
    exact this.congr_deriv (by ring)
  have pLc : ∀ t, 0 < L t * c t := fun t => mul_pos (pL t) (pc t)
  have lconst : Tendsto (fun _ : ℝ => n) atTop (𝓝 n) := tendsto_const_nhds
  have hβ0 : E.β ≠ 0 := by
    unfold AcemogluGuerrieri.β; exact div_ne_zero (sub_ne_zero.2 (Ne.symm hε1)) he.ne'
  rcases lt_trichotomy (E.β * (g₁s - g₂s)) 0 with hneg | hzero | hpos
  · -- sector 1 dominant
    have lκ := hκ1 (acemogluGuerrieri_tendsto_atBot_of_deriv hlogX llogX hneg)
    have llam : Tendsto (fun t => L₁ t / L t) atTop (𝓝 1) :=
      (acemogluGuerrieri_lam_tendsto_one lκ).congr fun t => ((hst t).1).symm
    have hn₁ : n₁s = n := acemogluGuerrieri_rate_eq_of_ratio_tendsto pL₁ pL dL₁ dL ln₁ lconst
      one_pos llam
    have hz₁ : z₁s = zs := acemogluGuerrieri_rate_eq_of_ratio_tendsto pK₁ pK dK₁ dK lz₁ lz
      one_pos lκ
    have hdom : gs = g₁s := by
      rcases lt_or_gt_of_ne hε1 with h | h
      · have hb : 0 < E.β := (acemogluGuerrieri_β_pos_iff hv).2 h
        have : g₁s < g₂s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.1 h, min_eq_left this.le]
      · have hb : E.β < 0 := (acemogluGuerrieri_β_neg_iff hv).2 h
        have : g₂s < g₁s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.2 h, max_eq_left this.le]
    obtain ⟨⟨e65, -, -⟩, ⟨e66, -⟩, ⟨e67, -⟩, ⟨-, e68, -⟩, -⟩ :=
      acemogluGuerrieri_sector1_cgp he hα₁1 hα₂1 h64 hs hdom hn₁ (by rw [hz₁, hgz])
    -- consumption and the interest rate
    have lσ : Tendsto (fun t => r t * K t / E.cesOutput (Y₁ t) (Y₂ t)) atTop (𝓝 E.α₁) :=
      (acemogluGuerrieri_sigmaK_tendsto hv lκ).congr fun t => (hσ t).symm
    have hzr : zs ≤ rs := acemogluGuerrieri_tvc_rate_le pK dK hr lz lr e59
    have lYK : Tendsto (fun t => E.cesOutput (Y₁ t) (Y₂ t) / K t) atTop (𝓝 (rs / E.α₁)) := by
      have := lr.div lσ hα₁.ne'
      refine this.congr' ?_
      filter_upwards [lr.eventually (lt_mem_nhds hrs)] with t ht
      have : 0 < r t := ht
      simp only [Pi.div_apply]
      field_simp [(pK t).ne', (pY t).ne']
    have lcK : Tendsto (fun t => L t * c t / K t) atTop (𝓝 (rs / E.α₁ - zs)) := by
      refine (lYK.sub lz).congr fun t => ?_
      have := e35 t
      field_simp [(pK t).ne']
      linarith
    have hcpos : 0 < rs / E.α₁ - zs := by
      have : rs < rs / E.α₁ := by rw [lt_div_iff₀ hα₁]; nlinarith
      linarith
    have hgc : n + gcs = zs := acemogluGuerrieri_rate_eq_of_ratio_tendsto pLc pK dLc dK
      (lgc.const_add n) lz hcpos lcK
    have hgcs : gcs = a₁ / (1 - E.α₁) := by linarith
    refine ⟨lκ, llam, ?_, ?_, ?_, ?_, hn₁, ?_, ?_, ?_, lσ, hgcs, ?_⟩
    · rw [← e65]; exact lg
    · rw [← e65, hdom]; exact lg₁
    · rw [hz₁, ← hgz, e65]
    · rw [← hgz, e65]
    · exact e66
    · rw [← e67]; exact lg₂
    · exact e68
    · rw [← hgcs]; exact lr
  · -- balanced case: impossible
    exfalso
    have hgg : g₁s = g₂s := by
      rcases mul_eq_zero.1 hzero with h | h
      · exact absurd h hβ0
      · linarith
    have hgs : gs = g₁s := by
      rcases lt_or_gt_of_ne hε1 with h | h
      · rw [hrule.1 h, hgg, min_self]
      · rw [hrule.2 h, hgg, max_self]
    have hnn : n₁s = n₂s := by rw [hgg] at h60; linarith
    have hzz : z₁s = z₂s := by rw [hgg] at h61; linarith
    have hnw : ∀ t, n = L₁ t / L t * n₁ t + (1 - L₁ t / L t) * n₂ t := fun t => by
      have := acemogluGuerrieri_sum_growth e39 dL dL₁ dL₂ t
      have h2 : L₂ t = L t - L₁ t := by linarith [e39 t]
      rw [h2] at this
      field_simp [(pL t).ne']
      linarith
    have hzw : ∀ t, z t = κ t * z₁ t + (1 - κ t) * z₂ t := fun t => by
      have := acemogluGuerrieri_sum_growth e40 dK dK₁ dK₂ t
      have h2 : K₂ t = K t - K₁ t := by linarith [e40 t]
      rw [h2] at this
      simp only [hκdef]
      field_simp [(pK t).ne']
      linarith
    have hn : n = n₁s := acemogluGuerrieri_lim_eq hnw lconst
      (acemogluGuerrieri_weighted_tendsto_eq (fun t => ⟨(div_pos (pL₁ t) (pL t)).le,
        by rw [div_le_one (pL t), ← e39 t]; linarith [pL₂ t]⟩) ln₁ (hnn ▸ ln₂))
    have hz : zs = z₁s := acemogluGuerrieri_lim_eq hzw lz
      (acemogluGuerrieri_weighted_tendsto_eq (fun t => ⟨(κ0 t).le, (κ1 t).le⟩) lz₁ (hzz ▸ lz₂))
    exact acemogluGuerrieri_balanced_impossible hα₁1 hα₂1 h64 hs hgs.symm (hgg ▸ hgs.symm)
      hn.symm (hnn ▸ hn.symm) (by rw [← hz, ← hgz]) (by rw [← hzz, ← hz, ← hgz])
  · -- sector 2 dominant: impossible
    exfalso
    have lκ := hκ0 (acemogluGuerrieri_tendsto_atTop_of_deriv hlogX llogX hpos)
    have llam : Tendsto (fun t => L₂ t / L t) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (acemogluGuerrieri_lam_tendsto_zero hv κ0 lκ)
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      rw [← (hst t).1]
      field_simp [(pL t).ne']
      linarith [e39 t]
    have lκ2 : Tendsto (fun t => K₂ t / K t) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub lκ
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      simp only [hκdef]
      field_simp [(pK t).ne']
      linarith [e40 t]
    have hn₂ : n₂s = n := acemogluGuerrieri_rate_eq_of_ratio_tendsto pL₂ pL dL₂ dL ln₂ lconst
      one_pos llam
    have hz₂ : z₂s = zs := acemogluGuerrieri_rate_eq_of_ratio_tendsto pK₂ pK dK₂ dK lz₂ lz
      one_pos lκ2
    have hdom : gs = g₂s := by
      rcases lt_or_gt_of_ne hε1 with h | h
      · have hb : 0 < E.β := (acemogluGuerrieri_β_pos_iff hv).2 h
        have : g₂s < g₁s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.1 h, min_eq_right this.le]
      · have hb : E.β < 0 := (acemogluGuerrieri_β_neg_iff hv).2 h
        have : g₁s < g₂s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.2 h, max_eq_right this.le]
    exact acemogluGuerrieri_sector2_dominance_impossible he hα₁1 hα₂1 h64 hs hdom hn₂
      (by rw [hz₂, hgz]) hrule

/-- Acemoglu, Exercise 20.14(1), MS p. 846: the case `ε > 1` with `g₁* ≥ g₂*`: if
`a₂/(1−α₂) < a₁/(1−α₁)` and sector 1 is dominant, the rates are (20.65)–(20.68),
`g₂* < g*` and `g* = max{g₁*, g₂*}`. -/
theorem exercise_20_14_1 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 1 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (ha : a₂ / (1 - α₂) < a₁ / (1 - α₁))
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    g = n + a₁ / (1 - α₁) ∧
      z₂ = n - (1 - ε) * a₂ + (1 + (1 - ε) * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
      g₂ = n + ε * a₂ + (1 - ε * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
      n₂ = n - (1 - ε) * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧ g₂ < g ∧
      g = max g₁ g₂ := by
  have h := acemogluGuerrieri_sector1_cgp (by linarith) hα₁ hα₂ (Or.inr ⟨ha, hε⟩) hs hdom hn hz
  exact ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.2.1, h.2.2.1.2.2.2 ⟨ha, hε⟩, h.2.2.2.2.2 hε⟩

/-- Acemoglu, Exercise 20.14(2), MS p. 846: under the converse of (20.64)
(`a₂/(1−α₂) < a₁/(1−α₁)` and `ε < 1`, or `a₁/(1−α₁) < a₂/(1−α₂)` and `ε > 1`) sector 2 is the
dominant sector: a sector-2-dominant CGP has `g* = n + a₂/(1−α₂)`,
`z₁* = n − (1−ε)a₁ + (1+(1−ε)(1−α₁))a₂/(1−α₂) < g*`,
`g₁* = n + εa₁ + (1−ε(1−α₁))a₂/(1−α₂)`, `n₁* = n − (1−ε)(1−α₁)(a₁/(1−α₁) − a₂/(1−α₂)) < n`, and
the dominance agrees with Proposition 20.10; a sector-1-dominant CGP is impossible. (The capital
share then tends to `α₂`: `acemogluGuerrieri_sigmaK_tendsto_zero`.) -/
theorem exercise_20_14_2 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (hconv : equation_20_64 ε a₂ a₁ α₂ α₁)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂) :
    ((g = g₂ → n₂ = n → z₂ = g →
      g = n + a₂ / (1 - α₂) ∧
        (z₁ = n - (1 - ε) * a₁ + (1 + (1 - ε) * (1 - α₁)) * (a₂ / (1 - α₂)) ∧ z₁ < g) ∧
        g₁ = n + ε * a₁ + (1 - ε * (1 - α₁)) * (a₂ / (1 - α₂)) ∧
        (n₁ = n - (1 - ε) * (1 - α₁) * (a₁ / (1 - α₁) - a₂ / (1 - α₂)) ∧ n₁ < n₂) ∧
        (ε < 1 → g = min g₂ g₁) ∧ (1 < ε → g = max g₂ g₁))) ∧
      (g = g₁ → n₁ = n → z₁ = g → ((ε < 1 → g = min g₁ g₂) ∧ (1 < ε → g = max g₁ g₂)) →
        False) := by
  have hs' : AcemogluGuerrieriAsymptotic ε a₂ a₁ α₂ α₁ g g₂ g₁ n₂ n₁ z₂ z₁ :=
    ⟨hs.h36₂, hs.h36₁, hs.h60.symm, hs.h61.symm⟩
  refine ⟨fun hdom hn hz => ?_, fun hdom hn hz h10 => ?_⟩
  · have h := acemogluGuerrieri_sector1_cgp hε hα₂ hα₁ hconv hs' hdom hn hz
    exact ⟨h.1.1, h.2.1, h.2.2.1.1, h.2.2.2.1.2, h.2.2.2.2⟩
  · exact acemogluGuerrieri_sector2_dominance_impossible hε hα₂ hα₁ hconv hs' hdom hn hz
      ⟨fun h => by rw [h10.1 h, min_comm], fun h => by rw [h10.2 h, max_comm]⟩

/-- Acemoglu, Exercise 20.15, MS p. 846: in the CGP of Proposition 20.11 per-capita consumption
grows at `a₁/(1−α₁)`, so by the Euler equation (20.58) the interest rate converges to the constant
`r* = ρ + θa₁/(1−α₁)`; it exceeds the growth rate of capital `g* = n + a₁/(1−α₁)` exactly when
`(1−θ)a₁/(1−α₁) < ρ − n`. (The full path-level derivation is the last two conclusions of
`proposition_20_11`.) -/
theorem exercise_20_15 {r gc : ℝ → ℝ} {ρ θ n a₁ α₁ : ℝ} (hθ : 0 < θ)
    (heuler : ∀ t, gc t = (r t - ρ) / θ) (hgc : Tendsto gc atTop (𝓝 (a₁ / (1 - α₁)))) :
    Tendsto r atTop (𝓝 (ρ + θ * (a₁ / (1 - α₁)))) ∧
      (n + a₁ / (1 - α₁) < ρ + θ * (a₁ / (1 - α₁)) ↔ (1 - θ) * (a₁ / (1 - α₁)) < ρ - n) := by
  refine ⟨acemogluGuerrieri_r_tendsto hθ heuler hgc, ?_⟩
  constructor <;> intro h <;> linarith

/-- MS p. 835 says that "at all times both sectors grow at rates greater than the rate of
population growth". Asymptotically this fails in case (ii) of (20.64): with `ε = 4`, `α₁ = 2/5`,
`α₂ = 1/2`, `a₁ = 3/5`, `a₂ = 1/10`, `n = 1/100` the sector-1-dominant CGP has
`g₂* = −59/100 < n` (sector 2 shrinks in absolute terms). -/
theorem acemogluGuerrieri_sector2_growth_below_n :
    AcemogluGuerrieriAsymptotic 4 (3 / 5) (1 / 10) (2 / 5) (1 / 2) (101 / 100) (101 / 100)
      (-59 / 100) (1 / 100) (-119 / 100) (101 / 100) (-19 / 100) ∧
    equation_20_64 4 (3 / 5) (1 / 10) (2 / 5) (1 / 2) ∧ (-59 / 100 : ℝ) < 1 / 100 :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩,
    by norm_num⟩

end AcemogluGuerrieriCGP

end Acemoglu.StructuralChange
