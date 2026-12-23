/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDevelopmentTraps.BigPush

/-! # Distance to the frontier (Acemoglu, §21.4, MS pp. 876–886; Exercise 21.7)

Acemoglu–Aghion–Zilibotti reduced form: limit pricing against a fringe with cost `χ`, the
linear catch-up map (21.38), the two regimes (21.39) and the four equilibrium configurations.

* Monopoly power `δ = (χ−1)χ^{−1/(1−α)}α^{1/(1−α)}` and profits (21.34):
  `equation_21_34`; limit pricing is optimal for `χ ≤ 1/α`: `section_21_4_limit_price`;
  `δ` strictly increasing on `(0, 1/α]`: `section_21_4_delta_strictMonoOn`.
* (21.38) from (21.35)–(21.37): `equation_21_38`; closed form `equation_21_38_closed`;
  convergence to `η/(1+g−γ)` for `γ < 1+g`: `equation_21_38_tendsto`; divergence for
  `γ > 1+g`: `equation_21_38_diverges`; the limit is `1` iff `γ = γ̄`: `equation_21_38_limit_one`.
  Printed "γ > 1+g ⇒ a(t) → 1" refuted: `equation_21_38_printed_false`.
* (21.41) threshold `â`: `equation_21_41`; `â ∈ (0,1)` needs `η̄ − η < γ̄ − γ`:
  `equation_21_41_mem`, `equation_21_41_printed_false`.
* `a_trap = η̄/(1+g−γ)`: `section_21_4_atrap_fixed`, `section_21_4_atrap_lt_one`,
  `section_21_4_ahat_lt_atrap`.
* Threshold policies `R(t) = 1 ⇔ a(t−1) < a_r` (`frontierThresholdIter`):
  convergence to the frontier when `a_r < a_trap` (`section_21_4_threshold_tendsto_one`);
  non-convergence trap when `a_trap ≤ a_r` (`section_21_4_threshold_trap`).
* The four configurations: growth-maximising `section_21_4_growth_maximizing` (upper envelope,
  growth above `g`, convergence to `1`), underinvestment `section_21_4_underinvestment`,
  sclerotic `section_21_4_sclerotic`, trap `section_21_4_nonconvergence_trap`.
* Exercise 21.7 (vertical integration vs outsourcing): `exercise_21_7_1`,
  `exercise_21_7_1_always_integrate`, `exercise_21_7_2`.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section DistanceToFrontier

/-- Acemoglu, §21.4, MS p. 877: the monopoly-power index `δ = (χ−1)χ^{−1/(1−α)}α^{1/(1−α)}`. -/
noncomputable def frontierDelta (α χ : ℝ) : ℝ :=
  (χ - 1) * χ ^ (-(1 / (1 - α))) * α ^ (1 / (1 - α))

/-- Acemoglu, (21.34), MS p. 877: with final-good demand `x = (α/p)^{1/(1−α)} A` (the first-order
condition `α A^{1−α} x^{α−1} = p` of (21.32)) and the limit price `p = χ` with unit cost, the
monopolist's profit is `(χ − 1) x = δ A`. -/
theorem equation_21_34 {α χ A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hχ : 0 < χ) (hA : 0 < A) :
    α * A ^ (1 - α) * ((α / χ) ^ (1 / (1 - α)) * A) ^ (α - 1) = χ ∧
      (χ - 1) * ((α / χ) ^ (1 / (1 - α)) * A) = frontierDelta α χ * A := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hq : 0 < α / χ := div_pos hα0 hχ
  constructor
  · rw [Real.mul_rpow (Real.rpow_pos_of_pos hq _).le hA.le, ← Real.rpow_mul hq.le]
    have e : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [e, Real.rpow_neg_one]
    have e2 : A ^ (1 - α) * A ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hA]; simp
    calc α * A ^ (1 - α) * ((α / χ)⁻¹ * A ^ (α - 1))
        = α * (α / χ)⁻¹ * (A ^ (1 - α) * A ^ (α - 1)) := by ring
      _ = χ := by rw [e2]; field_simp
  · unfold frontierDelta
    rw [Real.div_rpow hα0.le hχ.le, Real.rpow_neg hχ.le]
    ring

/-- Acemoglu, limit pricing (21.33), MS p. 877: facing demand `(α/p)^{1/(1−α)} A` and the fringe
at `χ ≤ 1/α`, every price `p ∈ (0, χ]` earns at most the limit-price profit. -/
theorem section_21_4_limit_price {α χ A p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hχ : χ ≤ 1 / α)
    (hA : 0 < A) (hp : 0 < p) (hpχ : p ≤ χ) :
    (p - 1) * ((α / p) ^ (1 / (1 - α)) * A) ≤ (χ - 1) * ((α / χ) ^ (1 / (1 - α)) * A) := by
  have hχ0 : 0 < χ := hp.trans_le hpχ
  rw [(equation_21_34 hα0 hα1 hχ0 hA).2, (equation_21_34 hα0 hα1 hp hA).2]
  apply mul_le_mul_of_nonneg_right _ hA.le
  unfold frontierDelta
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hα0 _).le
  have hε : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hpm : 1 / (1 - α) * 1 / (1 / (1 - α) - 1) = 1 / α := by
    have : (1 - α) ≠ 0 := by linarith
    have hα0' : α ≠ 0 := hα0.ne'
    field_simp; ring_nf; exact mul_inv_cancel₀ hα0'
  have hmono := (bigPush_markup_strictMonoOn (c := 1) hε).monotoneOn
  rw [hpm] at hmono
  exact hmono ⟨hp, hpχ.trans hχ⟩ ⟨hχ0, hχ⟩ hpχ

/-- Acemoglu, §21.4, MS p. 877: `δ` is strictly increasing in `χ` on `(0, 1/α]`. -/
theorem section_21_4_delta_strictMonoOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (frontierDelta α) (Ioc 0 (1 / α)) := by
  have hε : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hpm : 1 / (1 - α) * 1 / (1 / (1 - α) - 1) = 1 / α := by
    have : (1 - α) ≠ 0 := by linarith
    have hα0' : α ≠ 0 := hα0.ne'
    field_simp; ring_nf; exact mul_inv_cancel₀ hα0'
  have hmono := bigPush_markup_strictMonoOn (c := 1) hε
  rw [hpm] at hmono
  intro x hx y hy hxy
  unfold frontierDelta
  exact mul_lt_mul_of_pos_right (hmono hx hy hxy) (Real.rpow_pos_of_pos hα0 _)

/-- Acemoglu, (21.38), MS p. 878: integrating (21.37) over `ν ∈ [0,1]` with mean-zero shocks and
dividing by `Ā(t) = (1+g)Ā(t−1)` (21.35) gives `a(t) = (η + γ a(t−1))/(1+g)`. -/
theorem equation_21_38 {η γ g Abar A : ℝ} {e : ℝ → ℝ}
    (he : IntervalIntegrable e MeasureTheory.volume 0 1) (he0 : ∫ ν in (0 : ℝ)..1, e ν = 0)
    (hAbar : Abar ≠ 0) (hg : 1 + g ≠ 0) :
    (∫ ν in (0 : ℝ)..1, (η * Abar + γ * A + e ν)) / ((1 + g) * Abar) =
      (η + γ * (A / Abar)) / (1 + g) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const he, he0,
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul, add_zero]
  field_simp

/-- The linear distance-to-frontier map `a ↦ (η + γa)/(1+g)` of (21.38)/(21.39). -/
noncomputable def frontierLine (η γ g a : ℝ) : ℝ := (η + γ * a) / (1 + g)

/-- Iterates of (21.38) from `a(0) = a0`. -/
noncomputable def frontierIter (η γ g a0 : ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 => frontierLine η γ g (frontierIter η γ g a0 t)

theorem frontierLine_sub_fixed {η γ g a : ℝ} (hg : 1 + g ≠ 0) (hgγ : 1 + g - γ ≠ 0) :
    frontierLine η γ g a - η / (1 + g - γ) = γ / (1 + g) * (a - η / (1 + g - γ)) := by
  unfold frontierLine
  field_simp
  ring

/-- Acemoglu, (21.38), MS p. 878: `a(t) − a* = (γ/(1+g))^t (a(0) − a*)`, `a* = η/(1+g−γ)`. -/
theorem equation_21_38_closed {η γ g a0 : ℝ} (hg : 1 + g ≠ 0) (hgγ : 1 + g - γ ≠ 0) (t : ℕ) :
    frontierIter η γ g a0 t = η / (1 + g - γ) + (γ / (1 + g)) ^ t * (a0 - η / (1 + g - γ)) := by
  induction t with
  | zero => simp [frontierIter]
  | succ t ih =>
    have := frontierLine_sub_fixed (η := η) (a := frontierIter η γ g a0 t) hg hgγ
    simp only [frontierIter]
    rw [ih, pow_succ]
    rw [ih] at this
    linear_combination this

/-- Acemoglu, (21.38), MS p. 879 (corrected): for `0 ≤ γ < 1 + g`, `a(t) → η/(1+g−γ)`. -/
theorem equation_21_38_tendsto {η γ g a0 : ℝ} (hγ : 0 ≤ γ) (hγg : γ < 1 + g) :
    Tendsto (frontierIter η γ g a0) atTop (𝓝 (η / (1 + g - γ))) := by
  have hg : 0 < 1 + g := hγ.trans_lt hγg
  have hgγ : 1 + g - γ ≠ 0 := by linarith
  have hc : Tendsto (fun t : ℕ => (γ / (1 + g)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ hg.le) ((div_lt_one hg).mpr hγg)
  have := (hc.mul_const (a0 - η / (1 + g - γ))).const_add (η / (1 + g - γ))
  simp only [zero_mul, add_zero] at this
  exact this.congr fun t => (equation_21_38_closed hg.ne' hgγ t).symm

/-- Acemoglu, (21.38), MS p. 879: for `0 < 1 + g < γ` the map is expanding: unless
`a(0) = η/(1+g−γ)`, `|a(t) − η/(1+g−γ)| → ∞`. -/
theorem equation_21_38_diverges {η γ g a0 : ℝ} (hg : 0 < 1 + g) (hγg : 1 + g < γ)
    (ha0 : a0 ≠ η / (1 + g - γ)) :
    Tendsto (fun t => |frontierIter η γ g a0 t - η / (1 + g - γ)|) atTop atTop := by
  have hgγ : 1 + g - γ ≠ 0 := by linarith
  have hc : Tendsto (fun t : ℕ => (γ / (1 + g)) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hg).mpr hγg)
  have hd : 0 < |a0 - η / (1 + g - γ)| := abs_pos.mpr (sub_ne_zero.mpr ha0)
  refine (hc.atTop_mul_const hd).congr fun t => ?_
  rw [equation_21_38_closed hg.ne' hgγ t, add_sub_cancel_left, abs_mul,
    abs_of_pos (pow_pos (div_pos (hg.trans hγg) hg) t)]

/-- Acemoglu, (21.38) with (21.36), MS p. 879: when `g = η + γ̄ − 1`, the limit `η/(1+g−γ)` is
the frontier `1` iff `γ = γ̄`. -/
theorem equation_21_38_limit_one {η γ γbar g : ℝ} (hg : g = η + γbar - 1)
    (hgγ : 1 + g - γ ≠ 0) : η / (1 + g - γ) = 1 ↔ γ = γbar := by
  rw [div_eq_one_iff_eq hgγ]
  constructor <;> intro h <;> linarith

/-- Acemoglu, (21.38), MS p. 879: the printed claim "as long as `γ > 1 + g`, `a(t)` converges
to `1`" is false: `η = 1/2`, `γ = 2`, `g = 0`, `a(0) = 1/2` gives a diverging path. -/
theorem equation_21_38_printed_false :
    ¬ ∀ η γ g a0 : ℝ, 0 < η → 0 < γ → 0 < 1 + g → 1 + g < γ → 0 ≤ a0 → a0 ≤ 1 →
      Tendsto (frontierIter η γ g a0) atTop (𝓝 1) := by
  intro h
  have h1 := h (1 / 2) 2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := equation_21_38_diverges (η := 1 / 2) (γ := 2) (g := 0) (a0 := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 : Tendsto (fun t => |frontierIter (1 / 2) 2 0 (1 / 2) t - 1 / 2 / (1 + 0 - 2)|)
      atTop (𝓝 |1 - 1 / 2 / (1 + 0 - 2)|) :=
    (h1.sub_const _).abs
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h3

/-- Acemoglu, (21.41), MS p. 880: the growth-maximising threshold `â = (η̄ − η)/(γ̄ − γ)`. -/
noncomputable def frontierAhat (η ηbar γ γbar : ℝ) : ℝ := (ηbar - η) / (γbar - γ)

/-- Acemoglu, (21.41), MS p. 880: with `γ < γ̄`, the imitation regime `R = 1` gives the larger
`a(t)` iff `a(t−1) < â`. -/
theorem equation_21_41 {η ηbar γ γbar g a : ℝ} (hγ : γ < γbar) (hg : 0 < 1 + g) :
    frontierLine η γbar g a < frontierLine ηbar γ g a ↔ a < frontierAhat η ηbar γ γbar := by
  unfold frontierLine frontierAhat
  rw [div_lt_div_iff_of_pos_right hg, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Acemoglu, (21.41), MS p. 880: the innovation regime `R = 0` gives the larger `a(t)` iff
`a(t−1) > â`. -/
theorem equation_21_41_gt {η ηbar γ γbar g a : ℝ} (hγ : γ < γbar) (hg : 0 < 1 + g) :
    frontierLine ηbar γ g a < frontierLine η γbar g a ↔ frontierAhat η ηbar γ γbar < a := by
  unfold frontierLine frontierAhat
  rw [div_lt_div_iff_of_pos_right hg, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Acemoglu, (21.41), MS p. 880 (corrected): `â ∈ (0,1)` when `η < η̄`, `γ < γ̄` and
`η̄ − η < γ̄ − γ`. -/
theorem equation_21_41_mem {η ηbar γ γbar : ℝ} (hη : η < ηbar)
    (hlt : ηbar - η < γbar - γ) :
    0 < frontierAhat η ηbar γ γbar ∧ frontierAhat η ηbar γ γbar < 1 := by
  unfold frontierAhat
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hlt⟩

/-- Acemoglu, (21.41), MS p. 880: "`â ∈ (0,1)`" does not follow from (21.36) and (21.40):
`η = 1/10`, `γ̄ = 19/20` (so `g = 1/20`), `γ = 9/10`, `η̄ = 1/2` satisfy them and `â = 8`. -/
theorem equation_21_41_printed_false :
    ¬ ∀ η ηbar γ γbar g : ℝ, 0 < η → 0 < γ → g = η + γbar - 1 → γ < γbar → γ < 1 + g →
      η < ηbar → frontierAhat η ηbar γ γbar < 1 := by
  intro h
  have := h (1 / 10) (1 / 2) (9 / 10) (19 / 20) (1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold frontierAhat at this
  norm_num at this

/-- Acemoglu, §21.4, MS p. 884: the trap level `a_trap = η̄/(1+g−γ)`. -/
noncomputable def frontierAtrap (ηbar γ g : ℝ) : ℝ := ηbar / (1 + g - γ)

/-- Acemoglu, §21.4, MS p. 884: `a_trap` is the fixed point of the `R = 1` branch of (21.39). -/
theorem section_21_4_atrap_fixed {ηbar γ g : ℝ} (hg : 1 + g ≠ 0) (hgγ : 1 + g - γ ≠ 0) :
    frontierLine ηbar γ g (frontierAtrap ηbar γ g) = frontierAtrap ηbar γ g := by
  have := frontierLine_sub_fixed (η := ηbar) (a := ηbar / (1 + g - γ)) hg hgγ
  unfold frontierAtrap
  linarith [show ηbar / (1 + g - γ) - ηbar / (1 + g - γ) = 0 from sub_self _,
    show γ / (1 + g) * (ηbar / (1 + g - γ) - ηbar / (1 + g - γ)) = 0 by simp]

/-- Acemoglu, §21.4, MS p. 884: under (21.36), `a_trap < 1` iff `η̄ − η < γ̄ − γ` (iff `â < 1`). -/
theorem section_21_4_atrap_lt_one {η ηbar γ γbar g : ℝ} (hg : g = η + γbar - 1)
    (hpos : 0 < η + γbar - γ) : frontierAtrap ηbar γ g < 1 ↔ ηbar - η < γbar - γ := by
  unfold frontierAtrap
  rw [show 1 + g - γ = η + γbar - γ by rw [hg]; ring, div_lt_one hpos]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Figures 21.4 and 21.7, MS pp. 880–885: `â < a_trap` (when `â < 1`). -/
theorem section_21_4_ahat_lt_atrap {η ηbar γ γbar g : ℝ} (hg : g = η + γbar - 1) (hη : 0 < η)
    (hγ : γ < γbar) (hlt : ηbar - η < γbar - γ) :
    frontierAhat η ηbar γ γbar < frontierAtrap ηbar γ g := by
  unfold frontierAhat frontierAtrap
  rw [show 1 + g - γ = η + γbar - γ by rw [hg]; ring,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- One step of a threshold policy: `R = 1` (imitation, `(η̄, γ)`) when `a < a_r`, else `R = 0`
(innovation, `(η, γ̄)`), as in (21.39) and the configurations on MS pp. 881–885. -/
noncomputable def frontierThresholdStep (η ηbar γ γbar g ar a : ℝ) : ℝ :=
  if a < ar then frontierLine ηbar γ g a else frontierLine η γbar g a

/-- Iterates of a threshold policy from `a(0) = a0`. -/
noncomputable def frontierThresholdIter (η ηbar γ γbar g ar a0 : ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 =>
    frontierThresholdStep η ηbar γ γbar g ar (frontierThresholdIter η ηbar γ γbar g ar a0 t)

theorem frontierThresholdStep_of_lt {η ηbar γ γbar g ar a : ℝ} (h : a < ar) :
    frontierThresholdStep η ηbar γ γbar g ar a = frontierLine ηbar γ g a := by
  simp [frontierThresholdStep, h]

theorem frontierThresholdStep_of_le {η ηbar γ γbar g ar a : ℝ} (h : ar ≤ a) :
    frontierThresholdStep η ηbar γ γbar g ar a = frontierLine η γbar g a := by
  simp [frontierThresholdStep, not_lt.mpr h]

theorem frontierThresholdIter_succ {η ηbar γ γbar g ar a0 : ℝ} (t : ℕ) :
    frontierThresholdIter η ηbar γ γbar g ar a0 (t + 1) =
      frontierThresholdStep η ηbar γ γbar g ar (frontierThresholdIter η ηbar γ γbar g ar a0 t) :=
  rfl

/-- The innovation branch raises `a` towards `1` without overshooting, under (21.36). -/
theorem frontier_line0_bounds {η γbar g a : ℝ} (hg : g = η + γbar - 1) (hη : 0 < η)
    (hγb : 0 < γbar) (ha : a < 1) :
    a < frontierLine η γbar g a ∧ frontierLine η γbar g a < 1 := by
  unfold frontierLine
  have h1 : 0 < 1 + g := by rw [hg]; linarith
  rw [lt_div_iff₀ h1, div_lt_one h1, hg]
  constructor <;> nlinarith

/-- The imitation branch contracts towards `a_trap`; below `a_trap` it stays below `a_trap`. -/
theorem frontier_line1_lt_atrap {ηbar γ g a : ℝ} (hγ : 0 < γ) (hg : 0 < 1 + g)
    (hgγ : 0 < 1 + g - γ) (ha : a < frontierAtrap ηbar γ g) :
    frontierLine ηbar γ g a < frontierAtrap ηbar γ g := by
  have e := frontierLine_sub_fixed (η := ηbar) (a := a) hg.ne' hgγ.ne'
  have hc : 0 < γ / (1 + g) := div_pos hγ hg
  have := mul_neg_of_pos_of_neg hc (show a - frontierAtrap ηbar γ g < 0 by linarith)
  unfold frontierAtrap at *
  linarith

/-- A threshold path with `a_r ≤ a_trap` started below the frontier stays below it. -/
theorem frontier_threshold_lt_one {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar ≤ frontierAtrap ηbar γ g) (ha0 : a0 < 1) (t : ℕ) :
    frontierThresholdIter η ηbar γ γbar g ar a0 t < 1 := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  have hgγ : 0 < 1 + g - γ := by rw [hg]; linarith
  have htrap1 : frontierAtrap ηbar γ g < 1 :=
    (section_21_4_atrap_lt_one hg (by linarith)).mpr hlt
  induction t with
  | zero => exact ha0
  | succ t ih =>
    rw [frontierThresholdIter_succ]
    rcases lt_or_ge (frontierThresholdIter η ηbar γ γbar g ar a0 t) ar with h | h
    · rw [frontierThresholdStep_of_lt h]
      exact (frontier_line1_lt_atrap hγ hg1 hgγ (h.trans_le har)).trans htrap1
    · rw [frontierThresholdStep_of_le h]
      exact (frontier_line0_bounds hg hη (by linarith) ih).2

/-- Acemoglu, configurations (1)–(3), MS pp. 881–884: under (21.36), (21.40) and
`η̄ − η < γ̄ − γ`, any threshold policy with `a_r < a_trap` started below the frontier converges to
the frontier `a = 1`. -/
theorem section_21_4_threshold_tendsto_one {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar < frontierAtrap ηbar γ g) (ha0 : a0 < 1) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) := by
  have hlt1 := frontier_threshold_lt_one hg hη hγ hγb hlt har.le ha0
  -- phase 1: the threshold is eventually reached
  have hreach : ∃ T, ar ≤ frontierThresholdIter η ηbar γ γbar g ar a0 T := by
    by_contra hno
    have hno' : ∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t < ar :=
      fun t => not_le.mp fun h => hno ⟨t, h⟩
    have heq : ∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t = frontierIter ηbar γ g a0 t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [frontierThresholdIter_succ, frontierThresholdStep_of_lt (hno' t), ih]; rfl
    have hlim := equation_21_38_tendsto (η := ηbar) (a0 := a0) hγ.le
      (show γ < 1 + g by rw [hg]; linarith)
    obtain ⟨T, hT⟩ := (hlim.eventually (lt_mem_nhds har)).exists
    have := hno' T
    rw [heq T] at this
    exact absurd hT (not_lt.mpr this.le)
  obtain ⟨T, hT⟩ := hreach
  -- phase 2: after `T` the path follows the innovation branch
  have hafter : ∀ n, ar ≤ frontierThresholdIter η ηbar γ γbar g ar a0 (T + n) ∧
      frontierThresholdIter η ηbar γ γbar g ar a0 (T + n) =
        frontierIter η γbar g (frontierThresholdIter η ηbar γ γbar g ar a0 T) n := by
    intro n
    induction n with
    | zero => exact ⟨hT, rfl⟩
    | succ n ih =>
      have hs : frontierThresholdIter η ηbar γ γbar g ar a0 (T + (n + 1)) =
          frontierLine η γbar g (frontierThresholdIter η ηbar γ γbar g ar a0 (T + n)) := by
        rw [← add_assoc, frontierThresholdIter_succ, frontierThresholdStep_of_le ih.1]
      have hb := frontier_line0_bounds hg hη (by linarith) (hlt1 (T + n))
      refine ⟨?_, ?_⟩
      · rw [hs]; linarith [ih.1, hb.1]
      · rw [hs, ih.2]; rfl
  have hlim0 := equation_21_38_tendsto (η := η)
    (a0 := frontierThresholdIter η ηbar γ γbar g ar a0 T) (by linarith)
    (show γbar < 1 + g by rw [hg]; linarith)
  rw [(equation_21_38_limit_one hg (by rw [hg]; linarith)).mpr rfl] at hlim0
  rw [← tendsto_add_atTop_iff_nat T]
  exact hlim0.congr fun n => by rw [add_comm]; exact (hafter n).2.symm

/-- Acemoglu, configuration (4), MS pp. 884–885: if `a_trap ≤ a_r` and `a(0) < a_r`, the economy
keeps `R = 1` forever and converges to `a_trap < 1`: it never reaches the frontier. -/
theorem section_21_4_threshold_trap {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : frontierAtrap ηbar γ g ≤ ar) (ha0 : a0 < ar) :
    (∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t < ar) ∧
      Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop
        (𝓝 (frontierAtrap ηbar γ g)) ∧ frontierAtrap ηbar γ g < 1 := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  have hgγ : 0 < 1 + g - γ := by rw [hg]; linarith
  have hc1 : 0 < γ / (1 + g) := div_pos hγ hg1
  have hc1' : γ / (1 + g) < 1 := (div_lt_one hg1).mpr (by rw [hg]; linarith)
  have hbelow : ∀ t, frontierThresholdIter η ηbar γ γbar g ar a0 t < ar ∧
      frontierThresholdIter η ηbar γ γbar g ar a0 t = frontierIter ηbar γ g a0 t := by
    intro t
    induction t with
    | zero => exact ⟨ha0, rfl⟩
    | succ t ih =>
      have hs : frontierThresholdIter η ηbar γ γbar g ar a0 (t + 1) =
          frontierLine ηbar γ g (frontierThresholdIter η ηbar γ γbar g ar a0 t) := by
        rw [frontierThresholdIter_succ, frontierThresholdStep_of_lt ih.1]
      have e := frontierLine_sub_fixed (η := ηbar)
        (a := frontierThresholdIter η ηbar γ γbar g ar a0 t) hg1.ne' hgγ.ne'
      refine ⟨?_, by rw [hs, ih.2]; rfl⟩
      rw [hs]
      unfold frontierAtrap at har
      have h1 := ih.1
      nlinarith
  refine ⟨fun t => (hbelow t).1, ?_, (section_21_4_atrap_lt_one hg (by linarith)).mpr hlt⟩
  exact (equation_21_38_tendsto (η := ηbar) (a0 := a0) hγ.le
    (show γ < 1 + g by rw [hg]; linarith)).congr fun t => (hbelow t).2.symm

/-- Acemoglu, configuration (1), MS p. 881: the growth-maximising policy (`a_r = â`) picks the
upper envelope of the two lines in Figure 21.4, gives growth above `g` (`a(t) > a(t−1)`) at every
date, and converges to the frontier. -/
theorem section_21_4_growth_maximizing {η ηbar γ γbar g a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ) (ha0 : a0 < 1) :
    (∀ a, frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a =
        max (frontierLine ηbar γ g a) (frontierLine η γbar g a)) ∧
      (∀ t, frontierThresholdIter η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a0 t <
        frontierThresholdIter η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a0 (t + 1)) ∧
      Tendsto (frontierThresholdIter η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a0) atTop
        (𝓝 1) := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  have hat := section_21_4_ahat_lt_atrap hg hη hγb hlt
  have hmax : ∀ a, frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a =
      max (frontierLine ηbar γ g a) (frontierLine η γbar g a) := by
    intro a
    rcases lt_or_ge a (frontierAhat η ηbar γ γbar) with h | h
    · rw [frontierThresholdStep_of_lt h]
      exact (max_eq_left ((equation_21_41 hγb hg1).mpr h).le).symm
    · rw [frontierThresholdStep_of_le h]
      exact (max_eq_right (not_lt.mp fun h' => absurd ((equation_21_41 hγb hg1).mp h')
        (not_lt.mpr h))).symm
  have hlt1 := frontier_threshold_lt_one hg hη hγ hγb hlt hat.le ha0
  refine ⟨hmax, fun t => ?_, section_21_4_threshold_tendsto_one hg hη hγ hγb hlt hat ha0⟩
  rw [frontierThresholdIter_succ, hmax]
  exact lt_of_lt_of_le (frontier_line0_bounds hg hη (by linarith) (hlt1 t)).1 (le_max_right _ _)

/-- Acemoglu, configuration (2) (underinvestment), MS pp. 882–883: with `a_r < â` the economy
still converges to the frontier, but for `a ∈ [a_r, â)` it grows strictly slower than under the
growth-maximising policy. -/
theorem section_21_4_underinvestment {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar < frontierAhat η ηbar γ γbar) (ha0 : a0 < 1) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) ∧
      ∀ a, ar ≤ a → a < frontierAhat η ηbar γ γbar →
        frontierThresholdStep η ηbar γ γbar g ar a <
          frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  refine ⟨section_21_4_threshold_tendsto_one hg hη hγ hγb hlt
    (har.trans (section_21_4_ahat_lt_atrap hg hη hγb hlt)) ha0, fun a h1 h2 => ?_⟩
  rw [frontierThresholdStep_of_le h1, frontierThresholdStep_of_lt h2]
  exact (equation_21_41 hγb hg1).mpr h2

/-- Acemoglu, configuration (3) (sclerotic), MS pp. 883–884: with `â < a_r < a_trap` the economy
converges to the frontier, but for `a ∈ (â, a_r)` it keeps `R = 1` and grows strictly slower
than under the growth-maximising policy. -/
theorem section_21_4_sclerotic {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : ar < frontierAtrap ηbar γ g) (ha0 : a0 < 1) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) ∧
      ∀ a, frontierAhat η ηbar γ γbar < a → a < ar →
        frontierThresholdStep η ηbar γ γbar g ar a <
          frontierThresholdStep η ηbar γ γbar g (frontierAhat η ηbar γ γbar) a := by
  have hg1 : 0 < 1 + g := by rw [hg]; linarith
  refine ⟨section_21_4_threshold_tendsto_one hg hη hγ hγb hlt har ha0, fun a h1 h2 => ?_⟩
  rw [frontierThresholdStep_of_lt h2, frontierThresholdStep_of_le h1.le]
  exact (equation_21_41_gt hγb hg1).mpr h1

/-- Acemoglu, configuration (4) (non-convergence trap), MS pp. 884–885 and Figure 21.7: with
`a_trap ≤ a_r`, an economy starting below `a_r` converges to `a_trap < 1`. -/
theorem section_21_4_nonconvergence_trap {η ηbar γ γbar g ar a0 : ℝ} (hg : g = η + γbar - 1)
    (hη : 0 < η) (hγ : 0 < γ) (hγb : γ < γbar) (hlt : ηbar - η < γbar - γ)
    (har : frontierAtrap ηbar γ g ≤ ar) (ha0 : a0 < ar) :
    Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 (frontierAtrap ηbar γ g)) ∧
      ¬ Tendsto (frontierThresholdIter η ηbar γ γbar g ar a0) atTop (𝓝 1) := by
  obtain ⟨-, hlim, h1⟩ := section_21_4_threshold_trap hg hη hγ hγb hlt har ha0
  exact ⟨hlim, fun h => absurd (tendsto_nhds_unique hlim h) h1.ne⟩

/-- Non-vacuity of the §21.4 hypotheses: `η = 1/5`, `γ̄ = 9/10`, `g = 1/10`, `γ = 1/2`,
`η̄ = 2/5` satisfy (21.36), (21.40) and `η̄ − η < γ̄ − γ`. -/
theorem section_21_4_instance :
    (1 / 10 : ℝ) = 1 / 5 + 9 / 10 - 1 ∧ (0 : ℝ) < 1 / 5 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < 9 / 10 ∧ (1 / 5 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) - 1 / 5 < 9 / 10 - 1 / 2 := by
  norm_num

/-- Acemoglu, Exercise 21.7(1), MS p. 917: with profits `δA(ν,t)` (21.34), outsourcing
(`γ + θ`, keeping `1 − β` of profits) beats vertical integration (`γ`, keeping everything) iff
`a > ā = βη/((1−β)(γ+θ) − γ)`, when `(1−β)(γ+θ) > γ`. -/
theorem exercise_21_7_1 {δ η γ θ β Abar a : ℝ} (hδ : 0 < δ) (hAbar : 0 < Abar)
    (hκ : 0 < (1 - β) * (γ + θ) - γ) :
    δ * (η * Abar + γ * (a * Abar)) < (1 - β) * (δ * (η * Abar + (γ + θ) * (a * Abar))) ↔
      β * η / ((1 - β) * (γ + θ) - γ) < a := by
  rw [div_lt_iff₀ hκ]
  have hp : 0 < δ * Abar := mul_pos hδ hAbar
  constructor
  · intro h
    have : δ * Abar * (β * η) < δ * Abar * (a * ((1 - β) * (γ + θ) - γ)) := by nlinarith
    exact lt_of_mul_lt_mul_left this hp.le
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hp]

/-- Acemoglu, Exercise 21.7(1), MS p. 917: if `(1−β)(γ+θ) ≤ γ` (and `β, η > 0`) vertical
integration is strictly preferred at every `a ≥ 0` (the threshold is `ā = ∞`). -/
theorem exercise_21_7_1_always_integrate {δ η γ θ β Abar a : ℝ} (hδ : 0 < δ) (hAbar : 0 < Abar)
    (hη : 0 < η) (hβ : 0 < β) (hκ : (1 - β) * (γ + θ) - γ ≤ 0) (ha : 0 ≤ a) :
    (1 - β) * (δ * (η * Abar + (γ + θ) * (a * Abar))) < δ * (η * Abar + γ * (a * Abar)) := by
  have hp : 0 < δ * Abar := mul_pos hδ hAbar
  have : (1 - β) * (η + (γ + θ) * a) < η + γ * a := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left this hp]

/-- Acemoglu, Exercise 21.7(2), MS p. 918: growth maximisation always calls for outsourcing
(`θ > 0` raises `A(ν,t)` whenever `a > 0`), so on `(0, ā]` the equilibrium choice of vertical
integration is not growth maximising; `ā > 0`. -/
theorem exercise_21_7_2 {η γ θ β Abar a : ℝ} (hθ : 0 < θ) (hAbar : 0 < Abar) (ha : 0 < a)
    (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < (1 - β) * (γ + θ) - γ) :
    η * Abar + γ * (a * Abar) < η * Abar + (γ + θ) * (a * Abar) ∧
      0 < β * η / ((1 - β) * (γ + θ) - γ) := by
  exact ⟨by nlinarith [mul_pos ha hAbar], div_pos (mul_pos hβ hη) hκ⟩

end DistanceToFrontier

end Acemoglu.DevelopmentTraps
