/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDirectedTechnicalChange.SpilloverDTC

/-! # Directed technical change without scale effects (Acemoglu, §15.5)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.5 (MS pp. 589–590), with
Exercises 15.15–15.17. The innovation possibilities frontier (15.41) is `Ṅ_f = η_f N_f^λ S_f`,
`λ ∈ (0, 1]`, and the number of scientists grows at rate `n`. The relative-technology algebra is
that of §15.4 with `δ` replaced by `λ`, so the results reuse `spilloverDTC_*`.

* (15.42) (**Exercise 15.15**): along a BGP with `S(t) = S₀e^{nt}` the number of varieties grows at
  `n/(1−λ)` (`equation_15_42`, `exercise_15_15`); such a path exists (`semiEndogDTC_bgp_exists`).
  Output, homogeneous of degree one in `(N_L L, N_H H)`, grows at `n/(1−λ) + m` when workers grow
  at `m` and output per worker at `n/(1−λ)` (`semiEndogDTC_output_growth`): the book's "aggregate
  output grows at `n/(1−λ)`" holds only with a constant workforce.
* **Exercise 15.16**: with `λ = 1` the unique solution is
  `N(t) = N(0) exp(ηS₀(e^{nt} − 1)/n)` (`exercise_15_16_solution`, `exercise_15_16_unique`); there
  is no BGP (`exercise_15_16`); `N` grows faster than every exponential
  (`exercise_15_16_superexponential`) but is finite at every date, so the book's "output would reach
  infinity in finite time" is false (`exercise_15_16_printed_false`).
* (15.43)–(15.44) (**Exercise 15.17**): technology market clearing and the relative technology
  (`equation_15_43`, `equation_15_44`, `exercise_15_17`); (15.45) (`equation_15_45`).
* **Proposition 15.10**, corrected: weak bias when `λσ < 1` (`proposition_15_10`), the printed
  version false (`proposition_15_10_printed_false`); **Proposition 15.11**, corrected: strong bias
  when `2 − λ < σ < 1/λ` (`proposition_15_11`), printed version false
  (`proposition_15_11_printed_false`).
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set

section SemiEndogBGP

/-- `t ↦ e^{kt}` has derivative `k e^{kt}`. -/
theorem semiEndogDTC_hasDerivAt_exp_lin (k t : ℝ) :
    HasDerivAt (fun t => Real.exp (k * t)) (k * Real.exp (k * t)) t := by
  have := ((hasDerivAt_id' t).const_mul k).exp
  convert this using 1; ring

/-- `t ↦ N₀ e^{gt}` has derivative `g N₀ e^{gt}`. -/
theorem semiEndogDTC_hasDerivAt_exp (N0 g t : ℝ) :
    HasDerivAt (fun t => N0 * Real.exp (g * t)) (g * (N0 * Real.exp (g * t))) t := by
  have := (semiEndogDTC_hasDerivAt_exp_lin g t).const_mul N0
  convert this using 1; ring

/-- Acemoglu, (15.42), MS p. 590: if `N(t) = N₀e^{gt}` (`N₀ > 0`) solves
`Ṅ = η N^λ S₀e^{nt}` with `λ < 1`, then `g = n/(1 − λ)`. -/
theorem equation_15_42 {η lam S0 n N0 g : ℝ} (hη : 0 < η) (hS0 : 0 < S0) (hN0 : 0 < N0)
    (hlam : lam < 1)
    (hode : ∀ t, HasDerivAt (fun t => N0 * Real.exp (g * t))
      (η * (N0 * Real.exp (g * t)) ^ lam * (S0 * Real.exp (n * t))) t) :
    g = n / (1 - lam) := by
  have key : ∀ t, g * (N0 * Real.exp (g * t)) =
      η * N0 ^ lam * S0 * Real.exp ((lam * g + n) * t) := by
    intro t
    rw [(semiEndogDTC_hasDerivAt_exp N0 g t).unique (hode t), Real.mul_rpow hN0.le
      (Real.exp_pos _).le, ← Real.exp_mul, add_mul, Real.exp_add]
    ring_nf
  have h0 := key 0
  have h1 := key 1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have hc : 0 < η * N0 ^ lam * S0 := by positivity
  have he : Real.exp g = Real.exp (lam * g + n) := by
    have : (η * N0 ^ lam * S0) * Real.exp g = (η * N0 ^ lam * S0) * Real.exp (lam * g + n) := by
      rw [← h1, ← h0]; ring
    exact mul_left_cancel₀ hc.ne' this
  have := Real.exp_injective he
  have h1l : (1 - lam) ≠ 0 := by linarith
  field_simp
  linarith

/-- Acemoglu, Exercise 15.15, MS p. 605: derive (15.42) (see `equation_15_42`). -/
theorem exercise_15_15 {η lam S0 n N0 g : ℝ} (hη : 0 < η) (hS0 : 0 < S0) (hN0 : 0 < N0)
    (hlam : lam < 1)
    (hode : ∀ t, HasDerivAt (fun t => N0 * Real.exp (g * t))
      (η * (N0 * Real.exp (g * t)) ^ lam * (S0 * Real.exp (n * t))) t) :
    g = n / (1 - lam) :=
  equation_15_42 hη hS0 hN0 hlam hode

/-- Acemoglu, (15.42), MS p. 590: the BGP exists: with `g = n/(1−λ) > 0` and
`N₀ = (ηS₀/g)^{1/(1−λ)}`, `N(t) = N₀e^{gt}` solves `Ṅ = ηN^λS₀e^{nt}`. -/
theorem semiEndogDTC_bgp_exists {η lam S0 n : ℝ} (hη : 0 < η) (hS0 : 0 < S0) (hn : 0 < n)
    (hlam : lam < 1) :
    ∀ t, HasDerivAt (fun t => (η * S0 / (n / (1 - lam))) ^ (1 / (1 - lam)) *
        Real.exp (n / (1 - lam) * t))
      (η * ((η * S0 / (n / (1 - lam))) ^ (1 / (1 - lam)) *
        Real.exp (n / (1 - lam) * t)) ^ lam * (S0 * Real.exp (n * t))) t := by
  intro t
  have h1l : 0 < 1 - lam := by linarith
  set g := n / (1 - lam) with hg
  have hgpos : 0 < g := div_pos hn h1l
  set N0 := (η * S0 / g) ^ (1 / (1 - lam)) with hN0
  have hN0pos : 0 < N0 := by positivity
  have hpow : N0 ^ (1 - lam) = η * S0 / g := by
    rw [hN0, ← Real.rpow_mul (by positivity), one_div_mul_cancel h1l.ne', Real.rpow_one]
  have hlev : g * N0 = η * N0 ^ lam * S0 := by
    have : N0 = N0 ^ lam * N0 ^ (1 - lam) := by
      rw [← Real.rpow_add hN0pos]; simp
    rw [hpow] at this
    calc g * N0 = g * (N0 ^ lam * (η * S0 / g)) := by rw [← this]
      _ = _ := by field_simp
  have hexp : g = lam * g + n := by rw [hg]; field_simp; ring
  convert semiEndogDTC_hasDerivAt_exp N0 g t using 1
  rw [Real.mul_rpow hN0pos.le (Real.exp_pos _).le, ← Real.exp_mul]
  calc η * (N0 ^ lam * Real.exp (g * t * lam)) * (S0 * Real.exp (n * t))
      = η * N0 ^ lam * S0 * Real.exp ((lam * g + n) * t) := by
        rw [add_mul, Real.exp_add]; ring_nf
    _ = g * (N0 * Real.exp (g * t)) := by rw [← hexp, ← hlev]; ring

/-- Acemoglu, (15.42), MS p. 590: output `Y = F(N_L L, N_H H)` with `F` homogeneous of degree one.
If both technologies grow at `g` and both kinds of workers at `m`, output grows at `g + m` and
output per worker at `g`. With `g = n/(1−λ)`: aggregate output grows at `n/(1−λ) + m`, which is
`n/(1−λ)` only for a constant workforce (`m = 0`); income per worker grows at `n/(1−λ)`. -/
theorem semiEndogDTC_output_growth {F : ℝ → ℝ → ℝ}
    (hF : ∀ c x y, 0 < c → F (c * x) (c * y) = c * F x y) {NL0 NH0 L0 H0 g m : ℝ}
    (hL0 : 0 < L0) (t : ℝ) :
    F (NL0 * Real.exp (g * t) * (L0 * Real.exp (m * t)))
        (NH0 * Real.exp (g * t) * (H0 * Real.exp (m * t))) =
      Real.exp ((g + m) * t) * F (NL0 * L0) (NH0 * H0) ∧
      F (NL0 * Real.exp (g * t) * (L0 * Real.exp (m * t)))
          (NH0 * Real.exp (g * t) * (H0 * Real.exp (m * t))) / (L0 * Real.exp (m * t)) =
        Real.exp (g * t) * (F (NL0 * L0) (NH0 * H0) / L0) := by
  have e : ∀ X Z : ℝ, X * Real.exp (g * t) * (Z * Real.exp (m * t)) =
      Real.exp ((g + m) * t) * (X * Z) := by
    intro X Z; rw [add_mul, Real.exp_add]; ring
  rw [e, e, hF _ _ _ (Real.exp_pos _)]
  refine ⟨rfl, ?_⟩
  rw [add_mul, Real.exp_add]
  field_simp

end SemiEndogBGP

section SemiEndogLambdaOne

/-- Acemoglu, Exercise 15.16, MS p. 605: with `λ = 1`, `N(t) = N₀ exp(ηS₀(e^{nt} − 1)/n)` solves
`Ṅ = η N S₀ e^{nt}` (`n ≠ 0`). -/
theorem exercise_15_16_solution {η S0 n N0 : ℝ} (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n))
      (η * (N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n)) * (S0 * Real.exp (n * t))) t := by
  have h2 := ((((semiEndogDTC_hasDerivAt_exp_lin n t).sub_const 1).const_mul
    (η * S0)).div_const n).exp.const_mul N0
  convert h2 using 1
  field_simp

/-- Acemoglu, Exercise 15.16, MS p. 605: the solution of `Ṅ = η N S₀ e^{nt}` with `N(0) = N₀` is
unique: it is `N₀ exp(ηS₀(e^{nt} − 1)/n)`. -/
theorem exercise_15_16_unique {η S0 n : ℝ} {N : ℝ → ℝ} (hn : n ≠ 0)
    (hode : ∀ t, HasDerivAt N (η * N t * (S0 * Real.exp (n * t))) t) (t : ℝ) :
    N t = N 0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) := by
  set E : ℝ → ℝ := fun t => Real.exp (-(η * S0 * (Real.exp (n * t) - 1) / n)) with hE
  have hEd : ∀ t, HasDerivAt E (-(η * S0 * Real.exp (n * t)) * E t) t := by
    intro t
    have := (((((semiEndogDTC_hasDerivAt_exp_lin n t).sub_const 1).const_mul
      (η * S0)).div_const n).neg).exp
    convert this using 1
    simp only [hE, Pi.neg_apply]
    field_simp
  have hM : ∀ t, HasDerivAt (fun t => N t * E t) 0 t := by
    intro t
    convert (hode t).mul (hEd t) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hM t).differentiableAt) (fun t => (hM t).deriv) t 0
  simp only [hE, mul_zero, Real.exp_zero, sub_self, zero_div, neg_zero, mul_one] at hconst
  have hpos : 0 < Real.exp (-(η * S0 * (Real.exp (n * t) - 1) / n)) := Real.exp_pos _
  calc N t = N t * Real.exp (-(η * S0 * (Real.exp (n * t) - 1) / n)) *
        Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) := by
          rw [mul_assoc, ← Real.exp_add]; simp
    _ = _ := by rw [hconst]

/-- Acemoglu, Exercise 15.16, MS p. 605: with `λ = 1` and growing scientists (`n ≠ 0`,
`ηS₀ ≠ 0`) there is no BGP: no exponential path `N₀e^{gt}` (`N₀ ≠ 0`) solves
`Ṅ = η N S₀ e^{nt}`. -/
theorem exercise_15_16 {η S0 n : ℝ} (hn : n ≠ 0) (hηS : η * S0 ≠ 0) :
    ¬ ∃ N0 g : ℝ, N0 ≠ 0 ∧ ∀ t, HasDerivAt (fun t => N0 * Real.exp (g * t))
      (η * (N0 * Real.exp (g * t)) * (S0 * Real.exp (n * t))) t := by
  rintro ⟨N0, g, hN0, hode⟩
  have key : ∀ t, g = η * S0 * Real.exp (n * t) := by
    intro t
    have h := (semiEndogDTC_hasDerivAt_exp N0 g t).unique (hode t)
    have hne : N0 * Real.exp (g * t) ≠ 0 := mul_ne_zero hN0 (Real.exp_pos _).ne'
    have : g * (N0 * Real.exp (g * t)) = (η * S0 * Real.exp (n * t)) * (N0 * Real.exp (g * t)) :=
      by rw [h]; ring
    exact mul_right_cancel₀ hne this
  have h0 := key 0
  have h1 := key 1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have : Real.exp n = 1 := by
    have := h0.symm.trans h1
    have h2 : η * S0 * 1 = η * S0 * Real.exp n := by rw [mul_one]; exact this
    exact (mul_left_cancel₀ hηS h2).symm
  exact hn (by simpa using this)

/-- Acemoglu, §15.5, MS p. 590 and Exercise 15.16: with `λ = 1`, `n > 0`, `ηS₀ > 0`, the stock of
varieties grows faster than any exponential: `N(t)e^{−ct} → ∞` for every `c`. -/
theorem exercise_15_16_superexponential {η S0 n N0 : ℝ} (hn : 0 < n) (hηS : 0 < η * S0)
    (hN0 : 0 < N0) (c : ℝ) :
    Tendsto (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) * Real.exp (-c * t))
      atTop atTop := by
  have hfun : (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) * Real.exp (-c * t)) =
      fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n - c * t) := by
    funext t; rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [hfun]
  refine Tendsto.const_mul_atTop hN0 (Real.tendsto_exp_atTop.comp ?_)
  set a := η * S0 / n with ha
  have hapos : 0 < a := div_pos hηS hn
  -- lower bound by a quadratic minus a linear term
  have hbound : ∀ t, 0 ≤ t → a * (n * t) ^ 2 / 2 - c * t - a ≤
      η * S0 * (Real.exp (n * t) - 1) / n - c * t := by
    intro t ht
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hn.le ht)
    have : η * S0 * (Real.exp (n * t) - 1) / n = a * (Real.exp (n * t) - 1) := by
      rw [ha]; field_simp
    rw [this]
    nlinarith [mul_nonneg hapos.le (mul_nonneg hn.le ht)]
  refine tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨0, hbound⟩) ?_
  refine tendsto_atTop_atTop.2 fun b => ⟨max 1 ((|b| + |c| + a + 1) * 2 / (a * n ^ 2)),
    fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht2 : (|b| + |c| + a + 1) * 2 / (a * n ^ 2) ≤ t := (le_max_right _ _).trans ht
  have han : 0 < a * n ^ 2 := by positivity
  rw [div_le_iff₀ han] at ht2
  have hb := le_abs_self b
  have hc := neg_abs_le c
  have hct : c * t ≤ |c| * t := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  nlinarith [abs_nonneg b, abs_nonneg c]

/-- Acemoglu, §15.5, MS p. 590, **printed claim false**: "when `λ = 1` … output would reach
infinity in finite time". The solution `N(t) = N₀ exp(ηS₀(e^{nt} − 1)/n)` of `Ṅ = ηNS₀e^{nt}`
is continuous on all of `ℝ`, so it does not tend to infinity at any finite date. -/
theorem exercise_15_16_printed_false {η S0 n N0 : ℝ} (hn : n ≠ 0) :
    ¬ ∃ T : ℝ, Tendsto (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n))
      (𝓝[<] T) atTop := by
  rintro ⟨T, hT⟩
  have hc := ((exercise_15_16_solution (η := η) (S0 := S0) (N0 := N0) hn T).continuousAt)
  exact not_tendsto_atTop_of_tendsto_nhds (hc.tendsto.mono_left nhdsWithin_le_nhds) hT

end SemiEndogLambdaOne

section SemiEndogBias

/-- Acemoglu, (15.43), MS p. 590 (Exercise 15.17): when both free-entry conditions
`η_f N_f^λ V_f = w_S` hold, `η_L N_L^λ V_L = η_H N_H^λ V_H`; with `V_f` proportional to `π_f`
this is the technology-market-clearing condition `η N^λ π_H/π_L = 1`. -/
theorem equation_15_43 {ηL ηH lam NL NH VL VH wS : ℝ} (hL : ηL * NL ^ lam * VL = wS)
    (hH : ηH * NH ^ lam * VH = wS) : ηL * NL ^ lam * VL = ηH * NH ^ lam * VH :=
  hL.trans hH.symm

/-- Acemoglu, (15.43)–(15.44), MS p. 590: with relative profits `π_H/π_L` as in §15.3,
`η_L N_L^λ π_L = η_H N_H^λ π_H` holds iff `N_H/N_L = η^{σ/(1−λσ)}γ^{ε/(1−λσ)}h^{(σ−1)/(1−λσ)}`
(for `λσ ≠ 1`). -/
theorem equation_15_44 {ηL ηH γ ε β σ lam NL NH h πL : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hγ : 0 < γ) (hL : 0 < NL) (hH : 0 < NH) (hh : 0 < h) (hπL : 0 < πL) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hls : lam * σ ≠ 1) :
    ηL * NL ^ lam * πL = ηH * NH ^ lam * (πL * spilloverDTC_relProfit γ ε β σ (NH / NL) h) ↔
      NH / NL = spilloverDTC_Nstar (ηH / ηL) γ ε σ lam h := by
  rw [← equation_15_37 (div_pos hηH hηL) hγ (div_pos hH hL) hh hβ hσ hls]
  unfold spilloverDTC_clearing
  rw [Real.div_rpow hH.le hL.le]
  have hNL : 0 < NL ^ lam := by positivity
  constructor
  · intro h1
    field_simp
    exact mul_right_cancel₀ hπL.ne' (by linear_combination -h1)
  · intro h1
    field_simp at h1
    linear_combination (-πL) * h1

/-- Acemoglu, Exercise 15.17, MS p. 605: derive (15.43) and (15.44): free entry in both lines and
`V_H/V_L = π_H/π_L` give the relative technology (15.44). -/
theorem exercise_15_17 {ηL ηH γ ε β σ lam NL NH h VL wS : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hγ : 0 < γ) (hL : 0 < NL) (hH : 0 < NH) (hh : 0 < h) (hVL : 0 < VL) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hls : lam * σ ≠ 1) (hEL : ηL * NL ^ lam * VL = wS)
    (hEH : ηH * NH ^ lam * (VL * spilloverDTC_relProfit γ ε β σ (NH / NL) h) = wS) :
    NH / NL = spilloverDTC_Nstar (ηH / ηL) γ ε σ lam h :=
  (equation_15_44 hηL hηH hγ hL hH hh hVL hβ hσ hls).1 (equation_15_43 hEL hEH)

/-- Acemoglu, (15.45), MS p. 590: the long-run relative wage without scale effects,
`ω* = η^{(σ−1)/(1−λσ)}γ^{(1−λ)ε/(1−λσ)}h^{(σ−2+λ)/(1−λσ)}`. -/
theorem equation_15_45 {η γ ε β σ lam h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hls : lam * σ ≠ 1) :
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ lam h) h =
      spilloverDTC_omegaStar η γ ε σ lam h :=
  equation_15_38 hη hγ hh hβ hσ hls

/-- Acemoglu, Proposition 15.10, MS p. 590, **corrected**: with `σ > 0` and `λσ < 1` there is weak
equilibrium bias (strict for `σ ≠ 1`). The hypothesis `λσ < 1` is missing in the book. (The book's
proof reference "Exercise 15.8" should be to Exercise 15.17.) -/
theorem proposition_15_10 {η γ ε β σ lam : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : β ≠ 0)
    (hσ : 0 < σ) (hls : lam * σ < 1) : spilloverDTC_WeakBias η γ ε β σ lam :=
  (proposition_15_8 hη hγ hβ hσ hls).1

/-- Acemoglu, Proposition 15.10, MS p. 590, **printed version false**: "there is always weak
bias" fails at `λ = 0.9 ∈ (0, 1]`, `σ = 1.5` (`ε = 2`, `β = 1/2`), where `λσ > 1`. -/
theorem proposition_15_10_printed_false :
    ¬ ∀ η γ ε β σ lam : ℝ, 0 < η → 0 < γ → 0 < β → β < 1 → σ = 1 + (ε - 1) * β → 0 < lam →
      lam ≤ 1 → spilloverDTC_WeakBias η γ ε β σ lam := by
  intro H
  have h := H 1 1 2 (1 / 2) (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 1 2 1 one_pos (by norm_num) one_pos
  rw [spilloverDTC_relWage_Nstar one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num),
    spilloverDTC_relWage_Nstar one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num)] at h
  simp only [Real.one_rpow, one_mul, mul_one] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 1) ^ 2 / (3 / 2 * (1 - 9 / 10 * (3 / 2)))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

/-- Acemoglu, Proposition 15.11, MS p. 590, **corrected**: if `2 − λ < σ` and `λσ < 1` there is
strong equilibrium bias. -/
theorem proposition_15_11 {η γ ε σ lam : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hls : lam * σ < 1)
    (hσ : 2 - lam < σ) : spilloverDTC_StrongBias η γ ε σ lam :=
  proposition_15_9 hη hγ hls hσ

/-- Acemoglu, Proposition 15.11, MS p. 590, **printed version false**: at `λ = 0.9`, `σ = 1.5`
(`σ > 2 − λ`) the long-run relative wage falls with `H/L`. -/
theorem proposition_15_11_printed_false :
    ¬ ∀ η γ ε σ lam : ℝ, 0 < η → 0 < γ → 0 < σ → 0 < lam → lam ≤ 1 → 2 - lam < σ →
      spilloverDTC_StrongBias η γ ε σ lam := by
  intro H
  have h := H 1 1 2 (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (1 : ℝ) < 2)
  simp only [spilloverDTC_omegaStar, Real.one_rpow, one_mul] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 2 + 9 / 10) / (1 - 9 / 10 * (3 / 2))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

end SemiEndogBias

end Acemoglu.DirectedTechnicalChange
