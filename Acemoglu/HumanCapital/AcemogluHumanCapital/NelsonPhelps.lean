/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.LinearODE

/-! # The Nelson–Phelps model of human capital (Acemoglu, §10.8)

Acemoglu, *Introduction to Modern Economic Growth*, §10.8 (MS pp. 408–411). Output is
`Y = A L` (10.43); the frontier grows at rate `g_F`, `A_F' = g_F A_F`; technology in use follows
`A' = g A + φ(h) A_F` with `g < g_F`.

* Frontier `A_F(t) = A_F(0) e^{g_F t}`: `nelsonPhelps_frontier`.
* Corrected solution (MS p. 410) `A(t) = (A(0) − C) e^{gt} + C e^{g_F t}`,
  `C = φ(h) A_F(0)/(g_F − g)`: `nelsonPhelps_solution_hasDerivAt` (it solves the equation),
  `nelsonPhelps_solution` (every solution has this form). The printed coefficient
  `A(0)/g − C` is false: `nelsonPhelps_solution_printed_false`.
* `A(t)/A_F(t) → φ(h)/(g_F − g)`: `nelsonPhelps_ratio_tendsto`.
* Higher `φ(h)` gives faster growth: `nelsonPhelps_growth_rate_strictMono` (the growth rate
  `A'(t)/A(t)` at each `t > 0` is strictly increasing in `φ`), `nelsonPhelps_level_strictMono`
  (the level `A(t)`, `t > 0`).
* The two polar cases of `φ`: `nelsonPhelps_phi_zero` (`φ(h) = 0`: `A` grows at rate `g`) and
  `nelsonPhelps_phi_full` (`φ(h) = g_F − g`: `A(t)/A_F(t) → 1`).
-/

namespace Acemoglu.HumanCapital

open Set Filter Topology Acemoglu.DifferentialEquations

section NelsonPhelps

/-- The corrected Nelson–Phelps solution `(A(0) − C) e^{gt} + C e^{g_F t}` with
`C = φ A_F(0)/(g_F − g)` (Acemoglu, MS p. 410). -/
noncomputable def nelsonPhelpsPath (g gF φ AF0 A0 t : ℝ) : ℝ :=
  (A0 - φ * AF0 / (gF - g)) * Real.exp (g * t) + φ * AF0 / (gF - g) * Real.exp (gF * t)

/-- Acemoglu, §10.8, MS p. 409: the frontier `A_F' = g_F A_F` is `A_F(t) = A_F(0) e^{g_F t}`
(Appendix B, `equation_B_6_unique`). -/
theorem nelsonPhelps_frontier {gF : ℝ} {AF : ℝ → ℝ} (hAF : ∀ t, HasDerivAt AF (gF * AF t) t)
    (t : ℝ) : AF t = AF 0 * Real.exp (gF * t) :=
  equation_B_6_unique gF AF hAF t

/-- Acemoglu, §10.8, MS p. 410 (corrected): the path `nelsonPhelpsPath` solves
`A' = g A + φ A_F(0) e^{g_F t}` and starts at `A(0)`. -/
theorem nelsonPhelps_solution_hasDerivAt {g gF : ℝ} (hg : g ≠ gF) (φ AF0 A0 t : ℝ) :
    HasDerivAt (nelsonPhelpsPath g gF φ AF0 A0)
      (g * nelsonPhelpsPath g gF φ AF0 A0 t + φ * AF0 * Real.exp (gF * t)) t ∧
      nelsonPhelpsPath g gF φ AF0 A0 0 = A0 := by
  have hne : gF - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  refine ⟨?_, by simp [nelsonPhelpsPath]⟩
  have h1 := equation_B_6 g (A0 - φ * AF0 / (gF - g)) t
  have h2 := equation_B_6 gF (φ * AF0 / (gF - g)) t
  refine (h1.add h2).congr_deriv ?_
  unfold nelsonPhelpsPath
  field_simp
  ring

/-- Acemoglu, §10.8, MS p. 410 (corrected): every solution of `A' = g A + φ A_F` with
`A_F' = g_F A_F`, `g ≠ g_F`, is `A(t) = (A(0) − C) e^{gt} + C e^{g_F t}`,
`C = φ A_F(0)/(g_F − g)`. -/
theorem nelsonPhelps_solution {g gF φ : ℝ} (hg : g ≠ gF) {A AF : ℝ → ℝ}
    (hAF : ∀ t, HasDerivAt AF (gF * AF t) t) (hA : ∀ t, HasDerivAt A (g * A t + φ * AF t) t)
    (t : ℝ) : A t = nelsonPhelpsPath g gF φ (AF 0) (A 0) t := by
  set P := nelsonPhelpsPath g gF φ (AF 0) (A 0)
  have hD : ∀ s, HasDerivAt (fun s => A s - P s) (g * (A s - P s)) s := by
    intro s
    refine ((hA s).sub (nelsonPhelps_solution_hasDerivAt hg φ (AF 0) (A 0) s).1).congr_deriv ?_
    rw [nelsonPhelps_frontier hAF s]
    ring
  have h := equation_B_6_unique g _ hD t
  have hP0 : P 0 = A 0 := (nelsonPhelps_solution_hasDerivAt hg φ (AF 0) (A 0) 0).2
  simp only [hP0, sub_self, zero_mul] at h
  linarith

/-- Acemoglu, §10.8, MS p. 410, as printed: the coefficient of `e^{gt}` is printed
`A(0)/g − φ A_F(0)/(g_F − g)`. This path does not start at `A(0)`: with `g = 1/100`,
`g_F = 2/100`, `A(0) = 1/2` it starts at `50`, so the printed formula is not the solution. -/
theorem nelsonPhelps_solution_printed_false :
    ¬ ∀ g gF φ AF0 A0 : ℝ, g < gF →
      (A0 / g - φ * AF0 / (gF - g)) * Real.exp (g * 0) +
        φ * AF0 / (gF - g) * Real.exp (gF * 0) = A0 := by
  intro h
  have := h (1 / 100) (2 / 100) 0 1 (1 / 2) (by norm_num)
  norm_num at this

/-- Acemoglu, §10.8, MS p. 410: with `g < g_F`, `A(t)/A_F(t) → φ(h)/(g_F − g)`. -/
theorem nelsonPhelps_ratio_tendsto {g gF φ : ℝ} (hg : g < gF) {A AF : ℝ → ℝ}
    (hAF : ∀ t, HasDerivAt AF (gF * AF t) t) (hAF0 : 0 < AF 0)
    (hA : ∀ t, HasDerivAt A (g * A t + φ * AF t) t) :
    Tendsto (fun t => A t / AF t) atTop (𝓝 (φ / (gF - g))) := by
  have hne : gF - g ≠ 0 := (sub_pos.mpr hg).ne'
  have heq : ∀ t, A t / AF t =
      (A 0 - φ * AF 0 / (gF - g)) / AF 0 * Real.exp ((g - gF) * t) + φ / (gF - g) := by
    intro t
    rw [nelsonPhelps_solution hg.ne hAF hA t, nelsonPhelps_frontier hAF t, nelsonPhelpsPath,
      show (g - gF) * t = g * t - gF * t by ring, Real.exp_sub]
    field_simp
  simp only [heq]
  have he : Tendsto (fun t => Real.exp ((g - gF) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hg))
  have := (he.const_mul ((A 0 - φ * AF 0 / (gF - g)) / AF 0)).add_const (φ / (gF - g))
  simpa using this

/-- Acemoglu, §10.8, MS p. 410 ("the growth rate of `A(t)` is faster when `φ(h)` is higher"):
for `t > 0`, `A(0) > 0`, `A_F(0) > 0`, `g < g_F`, the growth rate `A'(t)/A(t) =
g + φ A_F(0) e^{g_F t}/A(t)` of the solution is strictly increasing in `φ ≥ 0`. -/
theorem nelsonPhelps_growth_rate_strictMono {g gF AF0 A0 t : ℝ} (hg : g < gF) (hAF0 : 0 < AF0)
    (hA0 : 0 < A0) (ht : 0 < t) :
    StrictMonoOn (fun φ => g + φ * AF0 * Real.exp (gF * t) / nelsonPhelpsPath g gF φ AF0 A0 t)
      (Ici 0) := by
  have hd : 0 < gF - g := sub_pos.mpr hg
  have hD : 0 < (Real.exp (gF * t) - Real.exp (g * t)) / (gF - g) :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hd
  have hpath : ∀ φ, nelsonPhelpsPath g gF φ AF0 A0 t =
      A0 * Real.exp (g * t) + φ * AF0 * ((Real.exp (gF * t) - Real.exp (g * t)) / (gF - g)) := by
    intro φ
    unfold nelsonPhelpsPath
    field_simp
    ring
  intro φ₁ h₁ φ₂ h₂ hlt
  have h₁' : (0 : ℝ) ≤ φ₁ := h₁
  simp only [hpath]
  set D := (Real.exp (gF * t) - Real.exp (g * t)) / (gF - g)
  have he := Real.exp_pos (g * t)
  have hF := Real.exp_pos (gF * t)
  have hp1 : 0 < A0 * Real.exp (g * t) + φ₁ * AF0 * D := by positivity
  have hp2 : 0 < A0 * Real.exp (g * t) + φ₂ * AF0 * D := by
    have : 0 ≤ φ₂ := h₁'.trans hlt.le
    positivity
  rw [add_lt_add_iff_left, div_lt_div_iff₀ hp1 hp2]
  have : 0 < (φ₂ - φ₁) * AF0 * Real.exp (gF * t) * (A0 * Real.exp (g * t)) := by
    have := sub_pos.mpr hlt
    positivity
  nlinarith

/-- Acemoglu, §10.8, MS p. 410: for `t > 0` and `g < g_F`, the level `A(t)` is strictly
increasing in `φ`. -/
theorem nelsonPhelps_level_strictMono {g gF AF0 A0 t : ℝ} (hg : g < gF) (hAF0 : 0 < AF0)
    (ht : 0 < t) : StrictMono (fun φ => nelsonPhelpsPath g gF φ AF0 A0 t) := by
  have hd : 0 < gF - g := sub_pos.mpr hg
  have hD : 0 < (Real.exp (gF * t) - Real.exp (g * t)) / (gF - g) :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hd
  intro φ₁ φ₂ hlt
  have hpath : ∀ φ, nelsonPhelpsPath g gF φ AF0 A0 t =
      A0 * Real.exp (g * t) + φ * AF0 * ((Real.exp (gF * t) - Real.exp (g * t)) / (gF - g)) := by
    intro φ
    unfold nelsonPhelpsPath
    field_simp
    ring
  simp only [hpath, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hAF0) hD

/-- Acemoglu, §10.8, MS p. 409: with no human capital, `φ(0) = 0`, technology grows at rate
`g`: `A(t) = A(0) e^{gt}`. -/
theorem nelsonPhelps_phi_zero (g gF AF0 A0 t : ℝ) :
    nelsonPhelpsPath g gF 0 AF0 A0 t = A0 * Real.exp (g * t) := by
  simp [nelsonPhelpsPath]

/-- Acemoglu, §10.8, MS pp. 409–410: for `h ≥ h̄`, `φ(h) = g_F − g`, and then
`A(t)/A_F(t) → 1`. -/
theorem nelsonPhelps_phi_full {g gF : ℝ} (hg : g < gF) {A AF : ℝ → ℝ}
    (hAF : ∀ t, HasDerivAt AF (gF * AF t) t) (hAF0 : 0 < AF 0)
    (hA : ∀ t, HasDerivAt A (g * A t + (gF - g) * AF t) t) :
    Tendsto (fun t => A t / AF t) atTop (𝓝 1) := by
  have := nelsonPhelps_ratio_tendsto hg hAF hAF0 hA
  rwa [div_self (sub_pos.mpr hg).ne'] at this

end NelsonPhelps

end Acemoglu.HumanCapital
