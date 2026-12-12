/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolowData.AugmentedSolow

/-! # The augmented Solow model with Cobb–Douglas technology (Acemoglu, Example 3.2, §3.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, Example 3.2 (MS pp. 103–104) and
the Mankiw–Romer–Weil algebra of §3.4 (MS pp. 104–110).

With `F = K^α H^β (AL)^{1−α−β}` (`augmentedCD α β`), write `σ_k = s_k/(n + g + δ_k)`,
`σ_h = s_h/(n + g + δ_h)` and `D = 1 − α − β`.

* (3.19): `cdSteadyK`, `cdSteadyH` and `equation_3_19` (they solve (3.14)–(3.15) and are the only
  positive steady state).
* (3.20): steady-state output per effective worker is `σ_k^{α/D} σ_h^{β/D}`: `equation_3_20`.
  The printed exponents are swapped (`σ_k^{β/D} σ_h^{α/D}`): `equation_3_20_printed_false`.
  Higher saving in either form raises `k*` and `h*`: `example_3_2_comparative_statics`.
* The text's "nests the basic Solow model when `α = 0`" (MS pp. 105, 107) should read `β = 0`:
  `section_3_4_nesting`, `section_3_4_nesting_printed_false`.
* (3.21)–(3.23): `equation_3_21`, `equation_3_22`, `equation_3_23`, and the restricted
  regression with `β = 0`: `section_3_4_basic_regression`.
* Implied shares: `section_3_4_implied_alpha` (`α = c/(1+c)` from `c = α/(1−α)`),
  `section_3_4_implied_alpha_beta`; the number `1.42 ↦ 0.587`: `section_3_4_implied_alpha_value`
  (the text's "around 2/3" is off; Table 3.1's `.59` is right).
* The schooling calculation on MS p. 110 multiplies `ln 12 − ln 0.4` by the `ln s_h` coefficient
  `0.66`, which in (3.23) is `β/(1−α−β)`, not the printed `α/(1−α−β)`:
  `section_3_4_schooling_coefficient`, `section_3_4_schooling_coefficient_printed_false`.
* Numerical claims of MS pp. 110–112: `section_3_4_log_gap` (`0.66 ln 30 ≈ 2.24`),
  `section_3_4_income_ratio` (`e^{2.24} − 1 ≈ 8.39`, text `≈ 8.5`), `section_3_4_mincer_ratio`
  (`e^{1.2} ≈ 3.3`, `e^{0.72} ≈ 2.05`).
-/

namespace Acemoglu.SolowData

open Set Filter Topology Real

section AugmentedCobbDouglas

/-- Acemoglu, (3.19), MS p. 104: `k* = (σ_k^{1−β} σ_h^β)^{1/(1−α−β)}`. -/
noncomputable def cdSteadyK (α β σk σh : ℝ) : ℝ := (σk ^ (1 - β) * σh ^ β) ^ (1 / (1 - α - β))

/-- Acemoglu, (3.19), MS p. 104: `h* = (σ_k^α σ_h^{1−α})^{1/(1−α−β)}`. -/
noncomputable def cdSteadyH (α β σk σh : ℝ) : ℝ := (σk ^ α * σh ^ (1 - α)) ^ (1 / (1 - α - β))

theorem cdSteadyK_pos {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    0 < cdSteadyK α β σk σh := by unfold cdSteadyK; positivity

theorem cdSteadyH_pos {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    0 < cdSteadyH α β σk σh := by unfold cdSteadyH; positivity

theorem cdSteadyK_log {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    log (cdSteadyK α β σk σh) = ((1 - β) * log σk + β * log σh) / (1 - α - β) := by
  unfold cdSteadyK
  rw [log_rpow (by positivity), log_mul (by positivity) (by positivity), log_rpow hk, log_rpow hh]
  ring

theorem cdSteadyH_log {α β σk σh : ℝ} (hk : 0 < σk) (hh : 0 < σh) :
    log (cdSteadyH α β σk σh) = (α * log σk + (1 - α) * log σh) / (1 - α - β) := by
  unfold cdSteadyH
  rw [log_rpow (by positivity), log_mul (by positivity) (by positivity), log_rpow hk, log_rpow hh]
  ring

/-- Equality of positive reals from equality of logarithms. -/
theorem augmentedCD_eq_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log x = log y) : x = y :=
  log_injOn_pos (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h

/-- Acemoglu, (3.19), MS p. 104: with Cobb–Douglas technology the pair `(k*, h*)` of (3.19)
solves (3.14)–(3.15), and it is the only steady state with `k, h > 0`. -/
theorem equation_3_19 {α β sk sh δk δh g n : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n) (hb : 0 < δh + g + n) :
    let ks := cdSteadyK α β (sk / (δk + g + n)) (sh / (δh + g + n))
    let hs := cdSteadyH α β (sk / (δk + g + n)) (sh / (δh + g + n))
    0 < ks ∧ 0 < hs ∧ equation_3_14 (augmentedCD α β) sk δk g n ks hs ∧
      equation_3_15 (augmentedCD α β) sh δh g n ks hs ∧
      ∀ k h, 0 < k → 0 < h → equation_3_14 (augmentedCD α β) sk δk g n k h →
        equation_3_15 (augmentedCD α β) sh δh g n k h → k = ks ∧ h = hs := by
  intro ks hs
  set a := δk + g + n
  set b := δh + g + n
  have hσk : 0 < sk / a := div_pos hsk ha
  have hσh : 0 < sh / b := div_pos hsh hb
  have hD : (1 - α - β) ≠ 0 := by linarith
  have hks : 0 < ks := cdSteadyK_pos hσk hσh
  have hhs : 0 < hs := cdSteadyH_pos hσk hσh
  have lk := cdSteadyK_log (α := α) (β := β) hσk hσh
  have lh := cdSteadyH_log (α := α) (β := β) hσk hσh
  have k1 : ks ^ α * hs ^ β * (sk / a) = ks := by
    refine augmentedCD_eq_of_log (by positivity) hks ?_
    rw [log_mul (by positivity) hσk.ne', log_mul (by positivity) (by positivity),
      log_rpow hks, log_rpow hhs, lk, lh]
    field_simp
    ring
  have h1 : ks ^ α * hs ^ β * (sh / b) = hs := by
    refine augmentedCD_eq_of_log (by positivity) hhs ?_
    rw [log_mul (by positivity) hσh.ne', log_mul (by positivity) (by positivity),
      log_rpow hks, log_rpow hhs, lk, lh]
    field_simp
    ring
  have e : equation_3_14 (augmentedCD α β) sk δk g n ks hs := by
    unfold equation_3_14 augmentedCD
    rw [one_rpow, mul_one]
    have : sk * (ks ^ α * hs ^ β) = a * (ks ^ α * hs ^ β * (sk / a)) := by field_simp
    rw [this, k1]
    ring
  have f : equation_3_15 (augmentedCD α β) sh δh g n ks hs := by
    unfold equation_3_15 augmentedCD
    rw [one_rpow, mul_one]
    have : sh * (ks ^ α * hs ^ β) = b * (ks ^ α * hs ^ β * (sh / b)) := by field_simp
    rw [this, h1]
    ring
  refine ⟨hks, hhs, e, f, fun k h hk _ ek fk => ?_⟩
  exact proposition_3_1_unique (example_3_2_assumption_1_prime hα hβ hαβ).monotoneCRS hsk hsh
    ha hb hk hks ek fk e f

/-- Acemoglu, (3.20), MS p. 104, corrected: steady-state output per effective worker is
`ŷ* = σ_k^{α/(1−α−β)} σ_h^{β/(1−α−β)}`. -/
theorem equation_3_20 {α β σk σh : ℝ} (hαβ : α + β < 1) (hk : 0 < σk) (hh : 0 < σh) :
    augmentedCD α β (cdSteadyK α β σk σh) (cdSteadyH α β σk σh) 1 =
      σk ^ (α / (1 - α - β)) * σh ^ (β / (1 - α - β)) := by
  have hD : (1 - α - β) ≠ 0 := by linarith
  have hks := cdSteadyK_pos (α := α) (β := β) hk hh
  have hhs := cdSteadyH_pos (α := α) (β := β) hk hh
  unfold augmentedCD
  rw [one_rpow, mul_one]
  refine augmentedCD_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hks, log_rpow hhs, log_rpow hk, log_rpow hh, cdSteadyK_log hk hh, cdSteadyH_log hk hh]
  field_simp
  ring

/-- Acemoglu, (3.20), MS p. 104, is false as printed: the exponents of `σ_k` and `σ_h` are
swapped. With `α = 1/2`, `β = 1/4`, `s_k = 1/5`, `s_h = 1/10`, `δ_k = δ_h = 1/10`, `g = n = 0`
(so `σ_k = 2`, `σ_h = 1`), steady-state output is `2² = 4`, while the printed formula gives
`2¹ = 2`. (The book's gloss "the larger is `β`, the more important is `s_k`" inherits the
swap; (3.21)–(3.22) use the correct exponents.) -/
theorem equation_3_20_printed_false :
    ¬ ∀ α β sk sh δk δh g n : ℝ, 0 < α → 0 < β → α + β < 1 → 0 < sk → 0 < sh →
      0 < δk + g + n → 0 < δh + g + n →
      augmentedCD α β (cdSteadyK α β (sk / (δk + g + n)) (sh / (δh + g + n)))
          (cdSteadyH α β (sk / (δk + g + n)) (sh / (δh + g + n))) 1 =
        (sk / (n + g + δk)) ^ (β / (1 - α - β)) * (sh / (n + g + δh)) ^ (α / (1 - α - β)) := by
  intro H
  have h := H (1 / 2) (1 / 4) (1 / 5) (1 / 10) (1 / 10) (1 / 10) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equation_3_20 (by norm_num) (by norm_num) (by norm_num)] at h
  have e1 : (1 / 5 : ℝ) / (1 / 10 + 0 + 0) = 2 := by norm_num
  have e2 : (1 / 10 : ℝ) / (1 / 10 + 0 + 0) = 1 := by norm_num
  have e3 : (1 / 5 : ℝ) / (0 + 0 + 1 / 10) = 2 := by norm_num
  have e4 : (1 / 10 : ℝ) / (0 + 0 + 1 / 10) = 1 := by norm_num
  have e5 : (1 / 2 : ℝ) / (1 - 1 / 2 - 1 / 4) = 2 := by norm_num
  have e6 : (1 / 4 : ℝ) / (1 - 1 / 2 - 1 / 4) = 1 := by norm_num
  rw [e1, e2, e3, e4, e5, e6, one_rpow, one_rpow, rpow_one, mul_one, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at h
  norm_num at h

/-- Acemoglu, Example 3.2, MS p. 104: a higher saving rate in either form of capital raises
both `k*` and `h*` (from `exercise_3_7_sk`, `exercise_3_7_sh`). -/
theorem example_3_2_comparative_statics {α β sk sk' sh δk δh g n : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hsk : 0 < sk) (hsh : 0 < sh) (hlt : sk < sk') (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) :
    cdSteadyK α β (sk / (δk + g + n)) (sh / (δh + g + n)) <
        cdSteadyK α β (sk' / (δk + g + n)) (sh / (δh + g + n)) ∧
      cdSteadyH α β (sk / (δk + g + n)) (sh / (δh + g + n)) <
        cdSteadyH α β (sk' / (δk + g + n)) (sh / (δh + g + n)) := by
  obtain ⟨hk1, hh1, e1, f1, _⟩ := equation_3_19 hα hβ hαβ hsk hsh ha hb
  obtain ⟨hk2, hh2, e2, f2, _⟩ := equation_3_19 hα hβ hαβ (hsk.trans hlt) hsh ha hb
  obtain ⟨r1, r2⟩ := exercise_3_7_sk (example_3_2_assumption_1_prime hα hβ hαβ) hsk hsh hlt
    hk1 hh1 hk2 hh2 e1 f1 e2 f2
  exact ⟨r1, r2⟩

/-- Acemoglu, MS p. 105: the augmented production function nests the basic Solow model
(Cobb–Douglas in `K` and `AL` only) when `β = 0`. -/
theorem section_3_4_nesting (α K H X : ℝ) : augmentedCD α 0 K H X = K ^ α * X ^ (1 - α) := by
  simp [augmentedCD]

/-- Acemoglu, MS pp. 105 and 107, as printed ("nests the basic Solow model ... when `α = 0`",
"imposing `α = 0`"): with `α = 0` output still depends on human capital (`1 ≠ 2^β`), so the
restriction meant is `β = 0` (`section_3_4_nesting`), as the displayed regression confirms. -/
theorem section_3_4_nesting_printed_false {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ K H H' X : ℝ, augmentedCD 0 β K H X = augmentedCD 0 β K H' X := by
  intro h
  have h1 := h 1 1 2 1
  simp only [augmentedCD, one_rpow, one_mul, mul_one] at h1
  have : (1 : ℝ) < 2 ^ β := one_lt_rpow (by norm_num) hβ
  linarith

/-- Acemoglu, (3.21), MS p. 105: on the balanced growth path, income per capita is
`y* = Y/L = A · σ_k^{α/(1−α−β)} σ_h^{β/(1−α−β)}`. -/
theorem equation_3_21 {α β σk σh A L Y : ℝ} (hαβ : α + β < 1) (hk : 0 < σk) (hh : 0 < σh)
    (hA : 0 < A) (hL : 0 < L)
    (hY : Y / (A * L) = augmentedCD α β (cdSteadyK α β σk σh) (cdSteadyH α β σk σh) 1) :
    Y / L = A * (σk ^ (α / (1 - α - β)) * σh ^ (β / (1 - α - β))) := by
  rw [← equation_3_20 hαβ hk hh, ← hY]
  field_simp

/-- Acemoglu, (3.22), MS p. 106: with common technology growth `A(t) = Ā e^{gt}`,
`ln y* = ln Ā + g t + (α/(1−α−β)) ln σ_k + (β/(1−α−β)) ln σ_h`. -/
theorem equation_3_22 {α β σk σh Abar g t : ℝ} (hk : 0 < σk) (hh : 0 < σh) (hA : 0 < Abar) :
    log (Abar * exp (g * t) * (σk ^ (α / (1 - α - β)) * σh ^ (β / (1 - α - β)))) =
      log Abar + g * t + α / (1 - α - β) * log σk + β / (1 - α - β) * log σh := by
  rw [log_mul (by positivity) (by positivity), log_mul hA.ne' (exp_pos _).ne', log_exp,
    log_mul (by positivity) (by positivity), log_rpow hk, log_rpow hh]
  ring

/-- Acemoglu, (3.23), MS p. 108: separating `ln s` from `ln(n + g + δ)`, the right-hand side of
(3.22) has coefficients `±α/(1−α−β)` on `ln s_k, ln(n+g+δ_k)` and `±β/(1−α−β)` on
`ln s_h, ln(n+g+δ_h)`. -/
theorem equation_3_23 {α β sk sh ak ah : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hak : 0 < ak)
    (hah : 0 < ah) :
    α / (1 - α - β) * log (sk / ak) + β / (1 - α - β) * log (sh / ah) =
      α / (1 - α - β) * log sk - α / (1 - α - β) * log ak + β / (1 - α - β) * log sh -
        β / (1 - α - β) * log ah := by
  rw [log_div hsk.ne' hak.ne', log_div hsh.ne' hah.ne']
  ring

/-- Acemoglu, MS p. 107: the basic-Solow regression is (3.22)–(3.23) with `β = 0`: the
coefficients on `ln s_k` and `ln(n + g + δ_k)` are `±α/(1−α)`. -/
theorem section_3_4_basic_regression (α : ℝ) :
    α / (1 - α - 0) = α / (1 - α) ∧ (0 : ℝ) / (1 - α - 0) = 0 := by
  simp

/-- Acemoglu, MS p. 107 and Table 3.1: from the coefficient `c = α/(1−α)` the implied share is
`α = c/(1 + c)`. -/
theorem section_3_4_implied_alpha {α c : ℝ} (hα : α < 1) (hc : c = α / (1 - α)) :
    α = c / (1 + c) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  rw [hc]
  field_simp
  ring

/-- Acemoglu, MS p. 108 and Table 3.2: from `c_k = α/(1−α−β)` and `c_h = β/(1−α−β)`,
`α = c_k/(1 + c_k + c_h)` and `β = c_h/(1 + c_k + c_h)`. -/
theorem section_3_4_implied_alpha_beta {α β ck ch : ℝ} (hαβ : α + β < 1)
    (hk : ck = α / (1 - α - β)) (hh : ch = β / (1 - α - β)) :
    α = ck / (1 + ck + ch) ∧ β = ch / (1 + ck + ch) := by
  have h1 : (1 - α - β) ≠ 0 := by linarith
  have h2 : 1 + ck + ch = 1 / (1 - α - β) := by rw [hk, hh]; field_simp; ring
  constructor
  · rw [h2, hk]; field_simp
  · rw [h2, hh]; field_simp

/-- Acemoglu, MS p. 107: the coefficient `1.42` gives `α = 1.42/2.42 ≈ 0.587` (Table 3.1's
`.59`), not the text's "around 2/3" (which would need a coefficient of `2`). -/
theorem section_3_4_implied_alpha_value :
    (0.58 : ℝ) < 1.42 / (1 + 1.42) ∧ (1.42 : ℝ) / (1 + 1.42) < 0.59 ∧
      (2 / 3 : ℝ) - 1.42 / (1 + 1.42) > 0.07 := by
  norm_num

/-- Acemoglu, (3.23) and MS p. 110: the effect on `ln y*` of `ln s_h` is `β/(1−α−β)`; with the
implied `α = 0.30`, `β = 0.28` of Table 3.2 this is about `0.67`, the `0.66` used in the text. -/
theorem section_3_4_schooling_coefficient {α β sk sh ak ah : ℝ} (hah : 0 < ah) :
    HasDerivAt (fun ls => α / (1 - α - β) * log (sk / ak) + β / (1 - α - β) * log (exp ls / ah))
      (β / (1 - α - β)) (log sh) ∧
      (0.66 : ℝ) < 0.28 / (1 - 0.30 - 0.28) ∧ (0.28 : ℝ) / (1 - 0.30 - 0.28) < 0.67 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have he : ∀ ls, log (exp ls / ah) = ls - log ah := fun ls => by
    rw [log_div (exp_pos _).ne' hah.ne', log_exp]
  simp only [he]
  have := (((hasDerivAt_id (log sh)).sub_const (log ah)).const_mul (β / (1 - α - β))).const_add
    (α / (1 - α - β) * log (sk / ak))
  simpa using this

/-- Acemoglu, MS p. 110, as printed: the text writes the schooling coefficient as
`α/(1−α−β)`; at the implied `α = 0.30`, `β = 0.28` this is about `0.71`, not the `0.66` used. -/
theorem section_3_4_schooling_coefficient_printed_false :
    (0.30 : ℝ) / (1 - 0.30 - 0.28) ≠ 0.66 ∧ (0.71 : ℝ) < 0.30 / (1 - 0.30 - 0.28) := by
  norm_num

/-! ### Numerical claims of MS pp. 110–112 -/

/-- A lower bound for `exp x` from `n x = m` and Mathlib's `e > 2.7182818283`. -/
theorem augmented_exp_gt {x lo : ℝ} (n m : ℕ) (hx : (n : ℝ) * x = m)
    (h : lo ^ n < 2.7182818283 ^ m) : lo < exp x := by
  have h1 : exp x ^ n = exp 1 ^ m := by rw [← exp_nat_mul, hx, ← exp_nat_mul, mul_one]
  have h2 : (2.7182818283 : ℝ) ^ m ≤ exp 1 ^ m :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le m
  exact lt_of_pow_lt_pow_left₀ n (exp_pos x).le (by rw [h1]; linarith)

/-- An upper bound for `exp x` from `n x = m` and Mathlib's `e < 2.7182818286`. -/
theorem augmented_exp_lt {x hi : ℝ} (n m : ℕ) (hx : (n : ℝ) * x = m) (hhi : 0 ≤ hi)
    (h : 2.7182818286 ^ m < hi ^ n) : exp x < hi := by
  have h1 : exp x ^ n = exp 1 ^ m := by rw [← exp_nat_mul, hx, ← exp_nat_mul, mul_one]
  have h2 : exp 1 ^ m ≤ (2.7182818286 : ℝ) ^ m :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le m
  exact lt_of_pow_lt_pow_left₀ n hhi (by rw [h1]; linarith)

/-- Acemoglu, MS p. 110: the predicted log income gap `0.66 (ln 12 − ln 0.4)` lies in
`(2.244, 2.26)` (the text's `≈ 2.24`). -/
theorem section_3_4_log_gap :
    (2.244 : ℝ) < 0.66 * (log 12 - log 0.4) ∧ 0.66 * (log 12 - log 0.4) < (2.26 : ℝ) := by
  have hl : log 12 - log 0.4 = log 30 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have h1 : (3.4 : ℝ) < log 30 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact augmented_exp_lt 5 17 (by norm_num) (by norm_num) (by norm_num)
  have h2 : log 30 < (3.42 : ℝ) := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    exact augmented_exp_gt 50 171 (by norm_num) (by norm_num)
  rw [hl]
  constructor <;> linarith

/-- Acemoglu, MS p. 110: `exp(2.24) − 1` lies in `(8.39, 8.4)` (the text says `≈ 8.5`). -/
theorem section_3_4_income_ratio : (8.39 : ℝ) < exp 2.24 - 1 ∧ exp 2.24 - 1 < 8.4 := by
  have h1 : (9.39 : ℝ) < exp 2.24 := augmented_exp_gt 25 56 (by norm_num) (by norm_num)
  have h2 : exp 2.24 < (9.4 : ℝ) := augmented_exp_lt 25 56 (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Acemoglu, MS p. 112: twelve more years of schooling multiply human capital by
`exp(0.10 × 12) ∈ (3.3, 3.33)` or `exp(0.06 × 12) ∈ (2.05, 2.06)` (the text's `≃ 3.3`,
`≃ 2.05`). -/
theorem section_3_4_mincer_ratio :
    (3.3 : ℝ) < exp (0.10 * 12) ∧ exp (0.10 * 12) < 3.33 ∧ (2.05 : ℝ) < exp (0.06 * 12) ∧
      exp (0.06 * 12) < 2.06 := by
  refine ⟨augmented_exp_gt 5 6 (by norm_num) (by norm_num),
    augmented_exp_lt 5 6 (by norm_num) (by norm_num) (by norm_num),
    augmented_exp_gt 25 18 (by norm_num) (by norm_num),
    augmented_exp_lt 25 18 (by norm_num) (by norm_num) (by norm_num)⟩

end AugmentedCobbDouglas

end Acemoglu.SolowData
