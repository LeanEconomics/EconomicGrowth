/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDevelopmentTraps.Malthus

/-!
# The demographic transition (Acemoglu §21.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §21.2.2, MS pp. 861–865. Parents choose
unskilled children (cost `η₀ n²/2`, child income `w_U = (1 − α)U^{−α}` (21.15)) or skilled ones
(cost `η₁ X n²/2`, child income `w_S = X` (21.16)) in the preferences (21.13); both brackets are
`malthus_bracket`.

* (21.17) `n^U = w_U/η₀` and (21.18) `n^S = 1/η₁` (`equation_21_17`, `equation_21_18`); skilled
  parents have fewer children iff `w_U > η₀/η₁` (`section_21_2_2_quality_quantity`).
* Values: `V^U = w_U²/(2η₀) − w_U` and `V^S = X(1/(2η₁) − 1)` (`section_21_2_2_VU`,
  `section_21_2_2_VS`). The printed `V^U = (1−α)²U^{−2α}/(2η₀)` and `V^S = X/(2η₁)` drop the `−y`
  term of (21.13) (`section_21_2_2_VU_printed_false`, `section_21_2_2_VS_printed_false`).
* "Never all skilled": `V^U → ∞` as `U → 0` (`section_21_2_2_VU_tendsto`,
  `section_21_2_2_never_all_skilled`); this survives the correction.
* `V^U ≥ −η₀/2`, with equality only at `U = L*` (`section_21_2_2_VU_ge`). Corrected (21.20): if
  `X(0)(1/(2η₁) − 1) < −η₀/2` nobody ever invests in skills, whatever the population
  (`equation_21_20`); the condition is sharp: if `X(0)(1/(2η₁) − 1) > −η₀/2` the Malthusian path
  eventually makes skills strictly better (`equation_21_20_sharp`). The printed (21.20)
  `X(0)/η₁ < (1−α)²(L*)^{−2α}/η₀` does not guarantee this (`equation_21_20_printed_false`); the
  same instance refutes the printed strict condition before (21.20).
* (21.21): `U(t+1) = u n^U L(t)` solves to `U(t+1) = (u(1−α)L(t)/η₀)^{1/(1+α)}`
  (`equation_21_21`, `equation_21_21_book_form`); the printed exponent `2/(1+α)` on `(1 − α)` is
  wrong (`equation_21_21_printed_false`). The printed first lines of (21.21)–(21.22) use `n − 1`,
  contradicting (21.8) (`section_21_2_2_first_lines_printed_false`, `equation_21_22`,
  `equation_21_22_printed_false`).
* (21.23): with the book's (½-free) indifference and the corrected (21.21) the factor is
  `(1−α)^{2/(1+α)}`, not `(1−α)^{2(1−α)/(1+α)}` (`equation_21_23_book_indifference`,
  `equation_21_23_printed_false`); with the corrected values the indifference condition reads
  `X(t+1)(1/(2η₁) − 1) = ŷ²/(2η₀) − ŷ`, `ŷ = (1−α)^{1/(1+α)}(η₀/(uL(t)))^{α/(1+α)}`
  (`equation_21_23`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section DemographicTransition

/-- Acemoglu, (21.17), MS p. 863: with `e = 0` the optimal fertility is
`n^U = w_U/η₀ = (1 − α)U(t+1)^{−α}/η₀`, the unique maximiser of the bracket. -/
theorem equation_21_17 {α η₀ U : ℝ} (hη₀ : 0 < η₀) (n : ℝ) :
    malthus_bracket η₀ (malthus_wage α U) n ≤
      malthus_bracket η₀ (malthus_wage α U) ((1 - α) * U ^ (-α) / η₀) ∧
    (malthus_bracket η₀ (malthus_wage α U) n =
      malthus_bracket η₀ (malthus_wage α U) ((1 - α) * U ^ (-α) / η₀) →
        n = (1 - α) * U ^ (-α) / η₀) :=
  section_21_2_1_fertility hη₀ n

/-- Acemoglu, (21.18), MS p. 863: with `e = 1` (cost `η₁ X`, child income `w_S = X`) the optimal
fertility is `n^S = X/(η₁ X) = 1/η₁`. -/
theorem equation_21_18 {η₁ X : ℝ} (hη₁ : 0 < η₁) (hX : 0 < X) (n : ℝ) :
    malthus_bracket (η₁ * X) X n ≤ malthus_bracket (η₁ * X) X η₁⁻¹ ∧
      (malthus_bracket (η₁ * X) X n = malthus_bracket (η₁ * X) X η₁⁻¹ → n = η₁⁻¹) := by
  have e : X / (η₁ * X) = η₁⁻¹ := by field_simp
  have := section_21_2_1_fertility (y := X) (mul_pos hη₁ hX) n
  rwa [e] at this

/-- Acemoglu, §21.2.2, MS p. 863 (quality–quantity trade-off): skilled parents have fewer
children, `n^S < n^U`, iff the unskilled wage exceeds `η₀/η₁`. -/
theorem section_21_2_2_quality_quantity {η₀ η₁ wU : ℝ} (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) :
    η₁⁻¹ < wU / η₀ ↔ η₀ / η₁ < wU := by
  rw [lt_div_iff₀ hη₀, div_lt_iff₀ hη₁, inv_mul_eq_div, div_lt_iff₀ hη₁]

/-- The value `V^U` of unskilled children (the bracket at `n^U`). -/
noncomputable def demogTransition_VU (α η₀ U : ℝ) : ℝ :=
  malthus_bracket η₀ (malthus_wage α U) (malthus_wage α U / η₀)

/-- The value `V^S` of skilled children (the bracket at `n^S = 1/η₁`). -/
noncomputable def demogTransition_VS (η₁ X : ℝ) : ℝ := malthus_bracket (η₁ * X) X η₁⁻¹

/-- Acemoglu, §21.2.2, MS p. 863, corrected: `V^U = w_U²/(2η₀) − w_U`. -/
theorem section_21_2_2_VU {α η₀ U : ℝ} (hη₀ : 0 < η₀) :
    demogTransition_VU α η₀ U = malthus_wage α U ^ 2 / (2 * η₀) - malthus_wage α U :=
  malthus_bracket_max hη₀

/-- Acemoglu, §21.2.2, MS p. 863, corrected: `V^S = X/(2η₁) − X`. -/
theorem section_21_2_2_VS {η₁ X : ℝ} (hη₁ : 0 < η₁) :
    demogTransition_VS η₁ X = X * (1 / (2 * η₁) - 1) := by
  unfold demogTransition_VS malthus_bracket
  field_simp
  ring

/-- Acemoglu, §21.2.2, MS p. 863: the printed `V^U = (1−α)²U^{−2α}/(2η₀)` is false (it drops the
`−w_U` coming from `y(n − 1)`): at `U = 1` the two differ by `1 − α ≠ 0`. -/
theorem section_21_2_2_VU_printed_false {α η₀ : ℝ} (hα1 : α < 1) (hη₀ : 0 < η₀) :
    demogTransition_VU α η₀ 1 ≠ 1 / 2 * (1 - α) ^ 2 * (1 : ℝ) ^ (-2 * α) * η₀⁻¹ := by
  rw [section_21_2_2_VU hη₀]
  unfold malthus_wage
  simp only [Real.one_rpow, mul_one]
  intro h
  have : 1 - α = 0 := by
    field_simp at h
    nlinarith
  linarith

/-- Acemoglu, §21.2.2, MS p. 863: the printed `V^S = X/(2η₁)` is false (the `−X` is dropped). -/
theorem section_21_2_2_VS_printed_false {η₁ X : ℝ} (hη₁ : 0 < η₁) (hX : 0 < X) :
    demogTransition_VS η₁ X ≠ 1 / 2 * X * η₁⁻¹ := by
  rw [section_21_2_2_VS hη₁]
  intro h
  have : X = 0 := by
    field_simp at h
    linarith
  linarith

/-- Acemoglu, §21.2.2, MS p. 863: `V^U → ∞` as the unskilled population `U → 0⁺` (still true with
the corrected `V^U`). -/
theorem section_21_2_2_VU_tendsto {α η₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀) :
    Tendsto (demogTransition_VU α η₀) (𝓝[>] 0) atTop := by
  have hw : Tendsto (fun U => malthus_wage α U) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -α < 0)).const_mul_atTop (by linarith)
  have hφ : Tendsto (fun y : ℝ => y ^ 2 / (2 * η₀) - y) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (4 * η₀)] with y hy
    simp only [id]
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  have := hφ.comp hw
  refine this.congr (fun U => ?_)
  simp only [Function.comp, section_21_2_2_VU hη₀]

/-- Acemoglu, §21.2.2, MS p. 863: there is never an equilibrium in which (almost) all offspring
are skilled: for every `X` there is `Ū > 0` with `V^S(X) < V^U(U)` whenever `0 < U < Ū`. -/
theorem section_21_2_2_never_all_skilled {α η₀ η₁ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη₀ : 0 < η₀) (X : ℝ) :
    ∃ Ubar > 0, ∀ U, 0 < U → U < Ubar → demogTransition_VS η₁ X < demogTransition_VU α η₀ U := by
  have h := (section_21_2_2_VU_tendsto hα hα1 hη₀).eventually_gt_atTop (demogTransition_VS η₁ X)
  obtain ⟨Ubar, hU, hball⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  exact ⟨Ubar, hU, fun U h0 h1 => hball ⟨h0, h1⟩⟩

/-- Acemoglu, §21.2.2, MS p. 864: `V^U ≥ −η₀/2` for every `U > 0`, with equality iff `U = L*`
(where `w_U = η₀`). -/
theorem section_21_2_2_VU_ge {α η₀ U : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hU : 0 < U) :
    -η₀ / 2 ≤ demogTransition_VU α η₀ U ∧
      (demogTransition_VU α η₀ U = -η₀ / 2 ↔ U = malthus_steady α η₀) := by
  rw [section_21_2_2_VU hη₀]
  set w := malthus_wage α U
  have key : w ^ 2 / (2 * η₀) - w - -η₀ / 2 = (w - η₀) ^ 2 / (2 * η₀) := by
    field_simp
    ring
  have hsq : 0 ≤ (w - η₀) ^ 2 / (2 * η₀) := div_nonneg (sq_nonneg _) (by linarith)
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (w - η₀) ^ 2 / (2 * η₀) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    have hw : w = η₀ := by
      rcases h0 with h0 | h0
      · nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0]
      · linarith
    have hs := section_21_2_1_consumption_steady hα hα1 hη₀
    rcases lt_trichotomy U (malthus_steady α η₀) with hl | he | hg
    · have := malthus_wage_strictAnti hα hα1 hU hl
      simp only [w] at hw
      linarith
    · exact he
    · have := malthus_wage_strictAnti hα hα1 (malthus_steady_pos hα1 hη₀) hg
      simp only [w] at hw
      linarith
  · have hw : w = η₀ := by
      simp only [w]
      rw [h]
      exact section_21_2_1_consumption_steady hα hα1 hη₀
    rw [hw] at key
    have : (η₀ - η₀) ^ 2 / (2 * η₀) = 0 := by simp
    rw [hw]
    linarith

/-- Acemoglu, (21.20), MS p. 864, corrected: if `X(0)(1/(2η₁) − 1) < −η₀/2`, i.e.
`X(0)(1 − 1/(2η₁)) > η₀/2`, then `V^S(X(0)) < V^U(U)` at every `U > 0`: nobody ever invests in
skills, `X` stays at `X(0)` and the economy is purely Malthusian. -/
theorem equation_21_20 {α η₀ η₁ X₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hη₁ : 0 < η₁) (h : X₀ * (1 / (2 * η₁) - 1) < -η₀ / 2) (U : ℝ) (hU : 0 < U) :
    demogTransition_VS η₁ X₀ < demogTransition_VU α η₀ U := by
  rw [section_21_2_2_VS hη₁]
  linarith [(section_21_2_2_VU_ge hα hα1 hη₀ hU).1]

/-- Acemoglu, (21.20), MS p. 864, sharpness of the corrected condition: if
`X(0)(1/(2η₁) − 1) > −η₀/2`, then along the Malthusian path from any `L(0) > 0` skills eventually
become strictly better than unskilled children (`V^U(L(t)) → −η₀/2`). -/
theorem equation_21_20_sharp {α η₀ η₁ X₀ L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hη₁ : 0 < η₁) (h : -η₀ / 2 < X₀ * (1 / (2 * η₁) - 1)) (hL₀ : 0 < L₀) :
    ∀ᶠ t in atTop, demogTransition_VU α η₀ (malthus_path α η₀ L₀ t) <
      demogTransition_VS η₁ X₀ := by
  have hw := section_21_2_1_consumption_tendsto hα hα1 hη₀ hL₀
  have hφ : Tendsto (fun y : ℝ => y ^ 2 / (2 * η₀) - y) (𝓝 η₀)
      (𝓝 (η₀ ^ 2 / (2 * η₀) - η₀)) :=
    ((continuous_pow 2).div_const _ |>.sub continuous_id).tendsto η₀
  have hv : η₀ ^ 2 / (2 * η₀) - η₀ = -η₀ / 2 := by field_simp; ring
  rw [hv] at hφ
  have hlt : -η₀ / 2 < demogTransition_VS η₁ X₀ := by rwa [section_21_2_2_VS hη₁]
  have := (hφ.comp hw).eventually_lt_const hlt
  filter_upwards [this] with t ht
  simpa only [Function.comp, section_21_2_2_VU hη₀] using ht

theorem demogTransition_rpow_half {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) :
    a ^ (1 / 2 : ℝ) = b := by
  rw [← Real.sqrt_eq_rpow, h, Real.sqrt_sq hb]

/-- Acemoglu, (21.20), MS p. 864, as printed, is not sufficient for a pure Malthusian economy.
With `α = 1/2`, `η₀ = 1`, `η₁ = 2`, `X(0) = 3/5` the standing assumption `X(0)η₁ > η₀` and the
printed (21.20) `X(0)η₁⁻¹ < (1−α)²(L*)^{−2α}η₀⁻¹` hold (`L* = 1/4`), yet at `U = 100/441 < L*`
(reached by the rising Malthusian population) `V^U < V^S`, so parents would invest in skills.
The same numbers refute the printed strict condition before (21.20) with `L(1) = 100/441`. -/
theorem equation_21_20_printed_false :
    (3 / 5 : ℝ) * 2 > 1 ∧
      (3 / 5 : ℝ) * 2⁻¹ < (1 - 1 / 2) ^ 2 * malthus_steady (1 / 2) 1 ^ (-2 * (1 / 2 : ℝ)) * 1⁻¹ ∧
      (3 / 5 : ℝ) * 2⁻¹ < (1 - 1 / 2) ^ 2 * (100 / 441 : ℝ) ^ (-2 * (1 / 2 : ℝ)) * 1⁻¹ ∧
      (100 / 441 : ℝ) < malthus_steady (1 / 2) 1 ∧
      demogTransition_VU (1 / 2) 1 (100 / 441) < demogTransition_VS 2 (3 / 5) := by
  have hL : malthus_steady (1 / 2) 1 = 1 / 4 := by
    unfold malthus_steady
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hU : (100 / 441 : ℝ) ^ (-(1 / 2 : ℝ)) = 21 / 10 := by
    rw [Real.rpow_neg (by norm_num), demogTransition_rpow_half (b := 10 / 21) (by norm_num)
      (by norm_num)]
    norm_num
  have e1 : (-2 * (1 / 2 : ℝ)) = -1 := by norm_num
  refine ⟨by norm_num, ?_, ?_, by rw [hL]; norm_num, ?_⟩
  · rw [hL, e1, Real.rpow_neg_one]
    norm_num
  · rw [e1, Real.rpow_neg_one]
    norm_num
  · rw [section_21_2_2_VU one_pos, section_21_2_2_VS two_pos]
    unfold malthus_wage
    rw [hU]
    norm_num

/-- Acemoglu, (21.21), MS p. 864, corrected: with a fraction `u` of parents choosing unskilled
children, `U(t+1) = u n^U(t+1) L(t)` (by (21.8)) and `n^U = (1−α)U(t+1)^{−α}/η₀` give
`U(t+1) = (u(1−α)L(t)/η₀)^{1/(1+α)}`. -/
theorem equation_21_21 {α η₀ u L U' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hu : 0 ≤ u) (hL : 0 < L) (hU' : 0 < U') :
    U' = u * ((1 - α) * U' ^ (-α) / η₀) * L ↔ U' = (u * (1 - α) * L / η₀) ^ (1 / (1 + α)) := by
  have hA : 0 ≤ u * (1 - α) * L / η₀ :=
    div_nonneg (mul_nonneg (mul_nonneg hu (by linarith)) hL.le) hη₀.le
  have e : u * ((1 - α) * U' ^ (-α) / η₀) * L = u * (1 - α) * L / η₀ * U' ^ (-α) := by ring
  rw [e, malthus_rpow_neg_fixed_iff hU', malthus_rpow_root_iff hU' hA (by linarith)]

/-- Acemoglu, (21.21), MS p. 864, the corrected solution in the book's factorised form
`u^{1/(1+α)}(1−α)^{1/(1+α)}η₀^{−1/(1+α)}L^{1/(1+α)}`. -/
theorem equation_21_21_book_form {α η₀ u L : ℝ} (hα1 : α < 1) (hη₀ : 0 < η₀) (hu : 0 ≤ u)
    (hL : 0 ≤ L) :
    (u * (1 - α) * L / η₀) ^ (1 / (1 + α)) = u ^ (1 / (1 + α)) * (1 - α) ^ (1 / (1 + α)) *
      η₀ ^ (-(1 / (1 + α))) * L ^ (1 / (1 + α)) := by
  have h1α : 0 ≤ 1 - α := by linarith
  rw [Real.div_rpow (mul_nonneg (mul_nonneg hu h1α) hL) hη₀.le, Real.mul_rpow
    (mul_nonneg hu h1α) hL, Real.mul_rpow hu h1α, Real.rpow_neg hη₀.le]
  ring

theorem demogTransition_rpow_ne {b p r : ℝ} (hb : 0 < b) (hb1 : b < 1) (h : p ≠ r) :
    b ^ p ≠ b ^ r := by
  rcases h.lt_or_gt with h | h
  · exact (Real.rpow_lt_rpow_of_exponent_gt hb hb1 h).ne'
  · exact (Real.rpow_lt_rpow_of_exponent_gt hb hb1 h).ne

/-- Acemoglu, (21.21), MS p. 864, as printed (exponent `2/(1+α)` on `1 − α`) is false: at
`u = η₀ = L(t) = 1` the printed value `(1−α)^{2/(1+α)}` does not solve
`U(t+1) = u n^U(t+1) L(t)`. -/
theorem equation_21_21_printed_false {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ¬ ((1 - α) ^ (2 / (1 + α)) = 1 * ((1 - α) * ((1 - α) ^ (2 / (1 + α))) ^ (-α) / 1) * 1) := by
  rw [equation_21_21 hα hα1 one_pos zero_le_one one_pos (Real.rpow_pos_of_pos (by linarith) _),
    one_mul, mul_one, div_one]
  exact demogTransition_rpow_ne (by linarith) (by linarith)
    (by intro h; field_simp at h; linarith)

/-- Acemoglu, (21.21)–(21.22), MS p. 864: the printed first lines `u(n^U − 1)L` and
`(1 − u)(n^S − 1)L` contradict (21.8): their sum is total population `(u n^U + (1−u)n^S)L` minus
`L(t)`, so they cannot both hold with (21.8) when `L(t) ≠ 0`. -/
theorem section_21_2_2_first_lines_printed_false {u nU nS L : ℝ} (hL : L ≠ 0) :
    u * (nU - 1) * L + (1 - u) * (nS - 1) * L = (u * nU + (1 - u) * nS) * L - L ∧
      u * (nU - 1) * L + (1 - u) * (nS - 1) * L ≠ (u * nU + (1 - u) * nS) * L := by
  refine ⟨by ring, fun h => hL ?_⟩
  linarith

/-- Acemoglu, (21.22), MS p. 864 (second line, correct): `S(t+1) = (1 − u) n^S L(t)` with the
optimal `n^S = X/(η₁ X)` (21.18) equals `(1 − u)η₁⁻¹ L(t)`. -/
theorem equation_21_22 {η₁ X u L : ℝ} (hη₁ : 0 < η₁) (hX : 0 < X) :
    (1 - u) * (X / (η₁ * X)) * L = (1 - u) * η₁⁻¹ * L := by
  field_simp

/-- Acemoglu, (21.22), MS p. 864: the printed first line `(1 − u)(n^S − 1)L` differs from the
(correct) second line `(1 − u)η₁⁻¹L` whenever `u < 1` and `L > 0`. -/
theorem equation_21_22_printed_false {η₁ u L : ℝ} (hu : u < 1) (hL : 0 < L) :
    (1 - u) * (η₁⁻¹ - 1) * L ≠ (1 - u) * η₁⁻¹ * L := by
  intro h
  have : (1 - u) * L = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> linarith

/-- The unskilled wage at the corrected (21.21):
`(1−α)U^{−α} = (1−α)^{1/(1+α)} (η₀/(uL))^{α/(1+α)}`. -/
theorem demogTransition_wage_at_U {α η₀ u L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hu : 0 < u) (hL : 0 < L) :
    malthus_wage α ((u * (1 - α) * L / η₀) ^ (1 / (1 + α))) =
      (1 - α) ^ (1 / (1 + α)) * (η₀ / (u * L)) ^ (α / (1 + α)) := by
  have h1α : 0 < 1 - α := by linarith
  have huL : 0 < u * L := mul_pos hu hL
  unfold malthus_wage
  rw [← Real.rpow_mul (by positivity),
    show u * (1 - α) * L / η₀ = (1 - α) * (u * L / η₀) by ring,
    Real.mul_rpow h1α.le (by positivity), ← mul_assoc]
  have e1 : (1 - α) * (1 - α) ^ (1 / (1 + α) * -α) = (1 - α) ^ (1 / (1 + α)) := by
    have := Real.rpow_add h1α 1 (1 / (1 + α) * -α)
    rw [Real.rpow_one] at this
    rw [← this]
    congr 1
    field_simp
    ring
  have e2 : (u * L / η₀) ^ (1 / (1 + α) * -α) = (η₀ / (u * L)) ^ (α / (1 + α)) := by
    rw [show 1 / (1 + α) * -α = -(α / (1 + α)) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div]
  rw [e1, e2]

/-- Acemoglu, (21.23), MS p. 864, with the book's indifference condition
`(1−α)²U^{−2α}/η₀ = X/η₁` and the corrected (21.21): the factor on `1 − α` is `(1−α)^{2/(1+α)}`,
i.e. `X/η₁ = u^{−2α/(1+α)}(1−α)^{2/(1+α)}η₀^{−(1−α)/(1+α)}L^{−2α/(1+α)}`. -/
theorem equation_21_23_book_indifference {α η₀ u L : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη₀ : 0 < η₀) (hu : 0 < u) (hL : 0 < L) :
    malthus_wage α ((u * (1 - α) * L / η₀) ^ (1 / (1 + α))) ^ 2 / η₀ =
      u ^ (-(2 * α / (1 + α))) * (1 - α) ^ (2 / (1 + α)) * η₀ ^ (-((1 - α) / (1 + α))) *
        L ^ (-(2 * α / (1 + α))) := by
  have h1α : 0 < 1 - α := by linarith
  rw [demogTransition_wage_at_U hα hα1 hη₀ hu hL, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul h1α.le, ← Real.rpow_mul (by positivity),
    Real.div_rpow hη₀.le (by positivity), Real.mul_rpow hu.le hL.le]
  have ea : (1 / (1 + α) * ((2 : ℕ) : ℝ)) = 2 / (1 + α) := by push_cast; ring
  have eb : (α / (1 + α) * ((2 : ℕ) : ℝ)) = 2 * α / (1 + α) := by push_cast; ring
  rw [ea, eb, Real.rpow_neg hu.le, Real.rpow_neg hL.le, Real.rpow_neg hη₀.le]
  have ec : η₀ ^ (2 * α / (1 + α)) / η₀ = (η₀ ^ ((1 - α) / (1 + α)))⁻¹ := by
    rw [← Real.rpow_neg hη₀.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hη₀]
    congr 1
    field_simp
    ring
  rw [show (1 - α) ^ (2 / (1 + α)) * (η₀ ^ (2 * α / (1 + α)) / (u ^ (2 * α / (1 + α)) *
      L ^ (2 * α / (1 + α)))) / η₀ = (1 - α) ^ (2 / (1 + α)) * (η₀ ^ (2 * α / (1 + α)) / η₀) /
      (u ^ (2 * α / (1 + α)) * L ^ (2 * α / (1 + α))) by ring, ec]
  field_simp

/-- Acemoglu, (21.23), MS p. 864, as printed (`(1−α)^{2(1−α)/(1+α)}`) is false even with the book's
indifference condition: at `u = η₀ = L(t) = 1`, where (21.21) gives `U = (1−α)^{1/(1+α)}`, the
left side is `(1−α)^{2/(1+α)}`. -/
theorem equation_21_23_printed_false {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    malthus_wage α ((1 * (1 - α) * 1 / 1) ^ (1 / (1 + α))) ^ 2 / 1 ≠
      (1 : ℝ) ^ (-(2 * α / (1 + α))) * (1 - α) ^ (2 * (1 - α) / (1 + α)) *
        (1 : ℝ) ^ (-((1 - α) / (1 + α))) * (1 : ℝ) ^ (-(2 * α / (1 + α))) := by
  rw [equation_21_23_book_indifference hα hα1 one_pos one_pos one_pos]
  simp only [Real.one_rpow, one_mul, mul_one]
  exact demogTransition_rpow_ne (by linarith) (by linarith)
    (by intro h; field_simp at h; linarith)

/-- Acemoglu, (21.23), MS p. 864, fully corrected: with the corrected `V^U`, `V^S` and (21.21),
interior investment `V^U = V^S` holds iff `X(t+1)(1/(2η₁) − 1) = ŷ²/(2η₀) − ŷ`, where
`ŷ = (1−α)^{1/(1+α)} (η₀/(u(t+1)L(t)))^{α/(1+α)}` is the unskilled wage. -/
theorem equation_21_23 {α η₀ η₁ u L X : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη₀ : 0 < η₀)
    (hη₁ : 0 < η₁) (hu : 0 < u) (hL : 0 < L) :
    demogTransition_VU α η₀ ((u * (1 - α) * L / η₀) ^ (1 / (1 + α))) =
        demogTransition_VS η₁ X ↔
      X * (1 / (2 * η₁) - 1) =
        ((1 - α) ^ (1 / (1 + α)) * (η₀ / (u * L)) ^ (α / (1 + α))) ^ 2 / (2 * η₀) -
          (1 - α) ^ (1 / (1 + α)) * (η₀ / (u * L)) ^ (α / (1 + α)) := by
  rw [section_21_2_2_VU hη₀, section_21_2_2_VS hη₁, demogTransition_wage_at_U hα hα1 hη₀ hu hL]
  exact eq_comm

end DemographicTransition

end Acemoglu.DevelopmentTraps
