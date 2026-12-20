/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.IncumbentsEntrants
import AKMMGrowth.RomerPlanner

/-! # Incumbents and entrants: numbers, policy and exercises (Acemoglu, §§14.3.3–14.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §§14.3.3–14.3.4
(MS pp. 532–535), with Exercises 14.23–14.26.

* **§14.3.3, some numbers** (`g* = 0.02`, `ρ = 0.01`, `r* = 0.05`, `φ = 0.4`, `L = 1`,
  `β = 2/3`, `κ = 3`, `λ = 1.2`): exact values `θ = 2`, the drastic bound `√3 ∈ (1.7, κ)`,
  `ẑ*η(ẑ*) = 1/300`, `(κ−1)ẑ*η(ẑ*) = 1/150`, incumbents' contribution `1/75` (exactly two
  thirds of growth), `φz* = 1/15`, (14.56) holds, and with `η(z) = Bz^{−1/2}`: `ẑ* = 1/8`
  (`section_14_3_3_numbers`, `section_14_3_3_eta`). Corrections: the mean time between
  entries is `1/(ẑ*η(ẑ*)) = 300` years and `r*/(ẑ*η(ẑ*)) = 15` (printed: 7.5 years, `≈ 7.46`);
  incumbents innovate once every `15` years and `r*/(φz*) = 3/4` (printed: 1.2 per year,
  `≈ 1.2`); the share of incumbents is exactly, not "over", two thirds
  (`section_14_3_3_printed_false`).
* **§14.3.4**: taxes `τ_e`, `τ_i` on entrants' and incumbents' R&D: (14.62)–(14.66)
  (`equation_14_62`, `equation_14_63`, `equation_14_64`, `equation_14_65`, `equation_14_66`);
  **Proposition 14.7**: `g*` is strictly decreasing in `τ_i` and strictly increasing in `τ_e`
  (`proposition_14_7`).
* **Exercise 14.23** (planner): the planner's machine choice and net output
  `β(1−β)^{−1/β}qL` (`exercise_14_23_static`, from AKMM `eq_13_A_16`, `eq_13_A_17`); the planner's
  allocation reduces to an AK economy `Q̇ = R(ẑ)Q − (λ−1)φC` with
  `R(ẑ) = (λ−1)φ(β(1−β)^{−1/β}L − ẑ) + (κ−1)ẑη(ẑ)` (`exercise_14_23_reduction`); at the
  equilibrium `ẑ*` the planner's return exceeds `r*` because it avoids the markup
  (`exercise_14_23_2`); with `zη(z)` concave and `η` decreasing, the planner chooses less
  entry, `ẑ^S < ẑ*` (`exercise_14_23_3`); and in the interior regime the planner's growth is
  strictly higher (`exercise_14_23_4_interior`).
* **Exercise 14.24(1)**: with a concave incumbent technology `φ(z)`, the interior first-order
  condition is `φ'(z*)(λ−1)v = 1` (`exercise_14_24_1`); the printed `(λ−1)v = φ'(z*)` is false
  (`exercise_14_24_1_printed_false`).
* **Exercise 14.25(1)**: whatever the distribution of incumbent efforts across qualities, the
  quality-weighted average effort equals `z*` on the BGP (`exercise_14_25_1`).
* **Exercise 14.25(2)**: on the BGP incumbents are indifferent over effort
  (`exercise_14_25_2_indifference`); with the size-dependent efforts (14.71), choosing
  `z̄* = (z* − z̄⁺S)/(1 − S)` (`S` the quality share of lines with `q̃ ≤ ε`) makes the average
  effort `z*` and growth `g*`, so the BGP of Proposition 14.6 applies (`exercise_14_25_2`).
* **Exercise 14.26**: with `Y = (1−β)⁻¹∫qx^{1−β}Lᵝ` and unit cost `ψq`, the monopolist sells
  `x = L` (independent of `q`) at price `q` with profit `βqL` as in (14.40), so the BGP and the
  decomposition are unchanged but firm sizes (quantities) do not move (`exercise_14_26`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory AKMM.Growth

section IncumbentEntrantNumbers

/-- Acemoglu, §14.3.3, MS pp. 532–533: **the benchmark numbers**, exactly. With `g* = 1/50`,
`ρ = 1/100`, `r* = 1/20`, `φ = 2/5`, `L = 1`, `β = 2/3`, `κ = 3`, `λ = 6/5`: the Euler equation
`r* = ρ + θg*` gives `θ = 2`; the drastic bound (14.37) is `(1/(1−β))^{(1−β)/β} = √3`, with
`1.7 < √3 < κ`; (14.50) gives `ẑ*η(ẑ*) = φ(λ−1)βL − r* = 1/300`, so `(κ−1)ẑ*η(ẑ*) = 1/150`;
(14.57) gives the incumbents' contribution `(λ−1)φz* = 1/75`, exactly two thirds of `g*`,
and `φz* = 1/15`; and (14.56) holds. -/
theorem section_14_3_3_numbers :
    ((1 : ℝ) / 20 - 1 / 100) / (1 / 50) = 2 ∧
      ((1 : ℝ) / (1 - 2 / 3)) ^ ((1 - 2 / 3) / (2 / 3) : ℝ) = Real.sqrt 3 ∧
      (17 : ℝ) / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 3 ∧
      equation_14_50 (2 / 3) 1 (2 / 5) (6 / 5) (1 / 300) = 1 / 20 ∧
      ((3 : ℝ) - 1) * (1 / 300) = 1 / 150 ∧
      (1 : ℝ) / 50 - (3 - 1) * (1 / 300) = 1 / 75 ∧
      ((1 : ℝ) / 75) / (1 / 50) = 2 / 3 ∧
      ((1 : ℝ) / 75) / (6 / 5 - 1) = 1 / 15 ∧
      equation_14_51 (2 / 3) 1 (2 / 5) (6 / 5) 2 (1 / 100) (1 / 300) = 1 / 50 ∧
      ((2 : ℝ) / 5 * (6 / 5 - 1) * (2 / 3) * 1 - (2 * (3 - 1) + 1) * (1 / 300) > 1 / 100 ∧
        (1 : ℝ) / 100 > (1 - 2) * (2 / 5 * (6 / 5 - 1) * (2 / 3) * 1 - 1 / 300)) := by
  have hs3 : (17 : ℝ) / 10 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3' : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, hs3, hs3', by unfold equation_14_50; norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by unfold equation_14_51; norm_num, by norm_num,
    by norm_num⟩
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Acemoglu, §14.3.3, MS p. 533: with `η(z) = Bz^{−1/2}` (`α = 1/2`) and
`B = (2/75)(1/8)^{1/2}`, the entrants' effort `ẑ* = 1/8` solves (14.49), `κη(ẑ*) = φ(λ−1)`
(i.e. `η(ẑ*) = 2/75`), and gives `ẑ*η(ẑ*) = 1/300`. -/
theorem section_14_3_3_eta :
    3 * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
        2 / 5 * (6 / 5 - 1) ∧
      (1 / 8 : ℝ) * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
        1 / 300 := by
  have h : (1 / 8 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  constructor
  · rw [show 3 * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
      3 * (2 / 75) * ((1 / 8 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) by ring, h]
    norm_num
  · rw [show (1 / 8 : ℝ) * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
      1 / 8 * (2 / 75) * ((1 / 8 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) by ring, h]
    norm_num

/-- Acemoglu, §14.3.3, MS p. 533: **the printed arithmetic is wrong**. At the benchmark,
`ẑ*η(ẑ*) = 1/300` and `φz* = 1/15`: the mean time between entries on a line is
`1/(ẑ*η(ẑ*)) = 300` years, not about 7.5, and `r*/(ẑ*η(ẑ*)) = 15`, not `≈ 7.46`; an incumbent
innovates on average once every `1/(φz*) = 15` years (rate `1/15 < 1.2` per year) and
`r*/(φz*) = 3/4`, not `≈ 1.2`; and the incumbents' share is exactly `2/3`, not over two thirds. -/
theorem section_14_3_3_printed_false :
    (1 : ℝ) / (1 / 300) = 300 ∧ ¬ |(1 : ℝ) / (1 / 300) - 15 / 2| < 1 ∧
      (1 : ℝ) / 20 / (1 / 300) = 15 ∧ ¬ |(1 : ℝ) / 20 / (1 / 300) - 746 / 100| < 1 ∧
      (1 : ℝ) / (1 / 15) = 15 ∧ (1 : ℝ) / 15 < 12 / 10 ∧
      (1 : ℝ) / 20 / (1 / 15) = 3 / 4 ∧ ¬ |(1 : ℝ) / 20 / (1 / 15) - 12 / 10| < 1 / 4 ∧
      ¬ ((1 : ℝ) / 75) / (1 / 50) > 2 / 3 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  · rw [abs_lt]; norm_num
  · rw [abs_lt]; norm_num
  · rw [abs_lt]; norm_num

end IncumbentEntrantNumbers

section IncumbentEntrantPolicy

/-- Acemoglu, (14.62), MS p. 534: with a tax `τ_e > −1` on entrants' R&D and `V(q) = vq`, free
entry `η(ẑ)V(κq) = (1+τ_e)q` at `q > 0` gives `v = (1+τ_e)/(κη(ẑ))`. -/
theorem equation_14_62 {κ e v q τe : ℝ} (hq : 0 < q) (hκe : 0 < κ * e)
    (hfree : e * (v * (κ * q)) = (1 + τe) * q) : v = (1 + τe) / (κ * e) := by
  rw [eq_div_iff hκe.ne']
  have : q * (v * (κ * e) - (1 + τe)) = 0 := by linear_combination hfree
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- Acemoglu, (14.63), MS p. 534: with a tax `τ_i` on incumbents' R&D, the interior condition
`φ(V(λq) − V(q)) = (1+τ_i)q` at `q > 0` gives `v = (1+τ_i)/(φ(λ−1))`. -/
theorem equation_14_63 {φ lam v q τi : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (h : φ * (v * (lam * q) - v * q) = (1 + τi) * q) : v = (1 + τi) / (φ * (lam - 1)) := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  rw [eq_div_iff hl.ne']
  have : q * (v * (φ * (lam - 1)) - (1 + τi)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Acemoglu, (14.64), MS p. 534: combining (14.62) and (14.63),
`φ(λ−1)(1+τ_e)/(κη(ẑ*)(1+τ_i)) = 1`, i.e. `η(ẑ*) = φ(λ−1)(1+τ_e)/(κ(1+τ_i))`. -/
theorem equation_14_64 {φ lam κ e τe τi : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hκe : 0 < κ * e)
    (hτi : -1 < τi) (h : (1 + τe) / (κ * e) = (1 + τi) / (φ * (lam - 1))) :
    φ * (lam - 1) * (1 + τe) / (κ * e * (1 + τi)) = 1 ∧
      e = φ * (lam - 1) * (1 + τe) / (κ * (1 + τi)) := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hτ : 0 < 1 + τi := by linarith
  have hκ : κ ≠ 0 := by rintro rfl; simp at hκe
  rw [div_eq_div_iff hκe.ne' hl.ne'] at h
  constructor
  · rw [div_eq_one_iff_eq (by positivity)]; linarith
  · rw [eq_div_iff (mul_ne_zero hκ hτ.ne')]
    have : κ * e * (1 + τi) = φ * (lam - 1) * (1 + τe) := by linarith
    linarith

/-- Acemoglu, (14.65), MS p. 534: with taxes, the HJB equation
`rV = βqL − (1+τ_i)zq + φz(V(λq) − V(q)) − sV` and (14.63) give `v = βL/(r + s)`; with
`v = (1+τ_i)/(φ(λ−1))` the interest rate is `r* = φ(λ−1)βL/(1+τ_i) − s`. -/
theorem equation_14_65 {β L φ lam v q r z s τi : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (hτi : -1 < τi) (hrs : 0 < r + s) (h63 : φ * (v * (lam * q) - v * q) = (1 + τi) * q)
    (hjb : r * (v * q) =
      β * q * L - (1 + τi) * z * q + φ * z * (v * (lam * q) - v * q) - s * (v * q)) :
    v = β * L / (r + s) ∧ r = φ * (lam - 1) * β * L / (1 + τi) - s := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hτ : 0 < 1 + τi := by linarith
  have h2 : φ * z * (v * (lam * q) - v * q) = (1 + τi) * z * q := by
    rw [show φ * z * (v * (lam * q) - v * q) = z * (φ * (v * (lam * q) - v * q)) by ring, h63]
    ring
  rw [h2] at hjb
  have hv : v = β * L / (r + s) := by
    rw [eq_div_iff hrs.ne']
    have : q * (v * (r + s) - β * L) = 0 := by linear_combination hjb
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  refine ⟨hv, ?_⟩
  have hv2 := equation_14_63 hφ hlam hq h63
  rw [hv2, div_eq_div_iff hl.ne' hrs.ne'] at hv
  rw [eq_sub_iff_add_eq, eq_div_iff hτ.ne']
  linarith

/-- Acemoglu, (14.66), MS p. 534: the BGP growth rate with taxes,
`g* = (φ(λ−1)βL/(1+τ_i) − ẑ*η(ẑ*) − ρ)/θ`. -/
noncomputable def equation_14_66 (β L φ lam θ ρ τi s : ℝ) : ℝ :=
  (φ * (lam - 1) * β * L / (1 + τi) - s - ρ) / θ

/-- Acemoglu, Proposition 14.7, MS p. 534: **taxes and growth**. Let `η` be strictly decreasing
and `zη(z)` strictly increasing on `(0, ∞)`, `θ > 0`, `φ(λ−1)βL > 0`, `φ(λ−1)/κ > 0`. Write
`ẑ(τ_e, τ_i) > 0` for the solution of (14.64). (1) If `−1 < τ_i < τ_i'` (same `τ_e > −1`), then
`g*(τ_i') < g*(τ_i)`. (2) If `−1 < τ_e < τ_e'` (same `τ_i > −1`), then `g*(τ_e) < g*(τ_e')`. -/
theorem proposition_14_7 {β L φ lam κ θ ρ : ℝ} {η : ℝ → ℝ} (hθ : 0 < θ)
    (hanti : StrictAntiOn η (Ioi 0)) (hmono : StrictMonoOn (fun z => z * η z) (Ioi 0))
    (hA : 0 < φ * (lam - 1) * β * L) (hc : 0 < φ * (lam - 1) / κ) :
    (∀ {τe τi τi' z z' : ℝ}, -1 < τe → -1 < τi → τi < τi' → 0 < z → 0 < z' →
        η z = φ * (lam - 1) / κ * ((1 + τe) / (1 + τi)) →
        η z' = φ * (lam - 1) / κ * ((1 + τe) / (1 + τi')) →
        equation_14_66 β L φ lam θ ρ τi' (z' * η z') < equation_14_66 β L φ lam θ ρ τi (z * η z)) ∧
      (∀ {τe τe' τi z z' : ℝ}, -1 < τi → -1 < τe → τe < τe' → 0 < z → 0 < z' →
        η z = φ * (lam - 1) / κ * ((1 + τe) / (1 + τi)) →
        η z' = φ * (lam - 1) / κ * ((1 + τe') / (1 + τi)) →
        equation_14_66 β L φ lam θ ρ τi (z * η z) <
          equation_14_66 β L φ lam θ ρ τi (z' * η z')) := by
  -- a lower target value of `η` means a larger `ẑ`, hence a larger `ẑη(ẑ)`
  have key : ∀ {z z' : ℝ}, 0 < z → 0 < z' → η z' < η z → z * η z < z' * η z' := by
    intro z z' hz hz' hη
    have hzz : z < z' := by
      by_contra hle
      have hle := not_lt.mp hle
      have := hanti.antitoneOn hz' hz hle
      linarith
    exact hmono hz hz' hzz
  refine ⟨?_, ?_⟩
  · intro τe τi τi' z z' hτe hτi hτ hz hz' h1 h2
    have hτi' : -1 < τi' := by linarith
    have hη : η z' < η z := by
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ hc
      exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
    have hs := key hz hz' hη
    have hfrac : φ * (lam - 1) * β * L / (1 + τi') < φ * (lam - 1) * β * L / (1 + τi) :=
      div_lt_div_of_pos_left hA (by linarith) (by linarith)
    unfold equation_14_66
    exact div_lt_div_of_pos_right (by linarith) hθ
  · intro τe τe' τi z z' hτi hτe hτ hz hz' h1 h2
    -- a larger `τ_e` raises the target value of `η`, which lowers `ẑ` and `ẑη(ẑ)`
    have hη : η z < η z' := by
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ hc
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    have hs := key hz' hz hη
    unfold equation_14_66
    exact div_lt_div_of_pos_right (by linarith) hθ

end IncumbentEntrantPolicy

section IncumbentEntrantPolicyExercises

/-- Acemoglu, Exercise 14.23(2), MS p. 560: **the planner's static problem**. On a line of
quality `q > 0`, net output `(1−β)⁻¹qᵝLᵝx^{1−β} − (1−β)x` is maximised over `x ≥ 0` at
`x^S = (qᵝ/(1−β))^{1/β}L = (1−β)^{−1/β}qL > qL` (the planner avoids the monopoly markup), and
its maximum is `β(1−β)^{−1/β}qL`. From AKMM
`eq_13_A_16`, `eq_13_A_17` with `(A, φ, ψ) = (qᵝ, β, 1 − β)`. -/
theorem exercise_14_23_static {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    q ^ β / (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        q ^ β / (1 - β) * L ^ β * ((q ^ β / (1 - β)) ^ (1 / β) * L) ^ (1 - β) -
          (1 - β) * ((q ^ β / (1 - β)) ^ (1 / β) * L) ∧
      q ^ β / (1 - β) * L ^ β * ((q ^ β / (1 - β)) ^ (1 / β) * L) ^ (1 - β) -
          (1 - β) * ((q ^ β / (1 - β)) ^ (1 / β) * L) =
        β * (1 - β) ^ (-(1 / β)) * q * L := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨(eq_13_A_16 (A := q ^ β) (by positivity) hβ0 hβ1 h1β hL hx).1, ?_⟩
  have h := eq_13_A_17 (A := q ^ β) (φ := β) (ψ := 1 - β) (Ly := L) (N := 1) (by positivity)
    hβ0 hβ1 h1β hL
  simp only [one_mul, mul_one] at h
  have hpow : (q ^ β / (1 - β)) ^ (1 / β) = q * (1 - β) ^ (-(1 / β)) := by
    rw [Real.div_rpow (by positivity) h1β.le, ← Real.rpow_mul hq.le,
      mul_one_div_cancel hβ0.ne', Real.rpow_one, Real.rpow_neg h1β.le, div_eq_mul_inv]
  rw [h, hpow]
  field_simp

/-- Acemoglu, Exercise 14.23(1), MS p. 560: **the planner's allocation is an AK economy**. With
net output `A_SQL` per unit of `Q`, consumption `C = (A_SL − z − ẑ)Q` and
`Q̇ = ((λ−1)φz + (κ−1)ẑη(ẑ))Q`, eliminating incumbents' effort `z` gives
`Q̇ = R(ẑ)Q − (λ−1)φC` with `R(ẑ) = (λ−1)φ(A_SL − ẑ) + (κ−1)ẑη(ẑ)`. -/
theorem exercise_14_23_reduction {AS L φ lam κ z zh e Q C Qdot : ℝ}
    (hC : C = (AS * L - z - zh) * Q) (hQ : Qdot = ((lam - 1) * φ * z + (κ - 1) * (zh * e)) * Q) :
    Qdot = ((lam - 1) * φ * (AS * L - zh) + (κ - 1) * (zh * e)) * Q - (lam - 1) * φ * C := by
  rw [hQ, hC]; ring

/-- Acemoglu, Exercise 14.23(2), MS p. 560: **the planner's return at the equilibrium entry
rate**. With `b = (λ−1)φ > 0`, `κη(ẑ*) = b` (14.49) and `A_S = β(1−β)^{−1/β} > β`, the AK return
`R(ẑ*) = b(A_SL − ẑ*) + (κ−1)ẑ*η(ẑ*)` equals `r* + bL(A_S − β)` and so exceeds the equilibrium
`r* = bβL − ẑ*η(ẑ*)` (14.50): the planner avoids the monopoly markup on machines. -/
theorem exercise_14_23_2 {β L φ lam κ zs e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hb : 0 < (lam - 1) * φ) (hκη : κ * e = (lam - 1) * φ) :
    (lam - 1) * φ * (β * (1 - β) ^ (-(1 / β)) * L - zs) + (κ - 1) * (zs * e) =
        equation_14_50 β L φ lam (zs * e) +
          (lam - 1) * φ * L * (β * (1 - β) ^ (-(1 / β)) - β) ∧
      equation_14_50 β L φ lam (zs * e) <
        (lam - 1) * φ * (β * (1 - β) ^ (-(1 / β)) * L - zs) + (κ - 1) * (zs * e) := by
  have h1β : 0 < 1 - β := by linarith
  have hA : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  have e1 : (lam - 1) * φ * (β * (1 - β) ^ (-(1 / β)) * L - zs) + (κ - 1) * (zs * e) =
      equation_14_50 β L φ lam (zs * e) +
        (lam - 1) * φ * L * (β * (1 - β) ^ (-(1 / β)) - β) := by
    unfold equation_14_50
    have : (lam - 1) * φ * zs = κ * e * zs := by rw [hκη]
    linear_combination (-1 : ℝ) * this
  refine ⟨e1, ?_⟩
  rw [e1]
  have : 0 < (lam - 1) * φ * L * (β * (1 - β) ^ (-(1 / β)) - β) := by
    have : 0 < β * (1 - β) ^ (-(1 / β)) - β := by nlinarith
    positivity
  linarith

/-- Acemoglu, Exercise 14.23(3), MS p. 560: **the planner chooses less entry**. Let `D(ẑ)` be
the derivative of `ẑη(ẑ)`, antitone on `(0, ∞)` (`ẑη(ẑ)` concave), with `D(ẑ*) < η(ẑ*)`
(`η' < 0`). If the planner's interior condition is `(κ−1)D(ẑ^S) = (λ−1)φ` and the equilibrium
satisfies `κη(ẑ*) = (λ−1)φ` with `η(ẑ*) > 0`, `κ > 1`, then `ẑ^S < ẑ*`. -/
theorem exercise_14_23_3 {φ lam κ zs zS : ℝ} {η D : ℝ → ℝ} (hκ : 1 < κ)
    (hD : AntitoneOn D (Ioi 0)) (hzs : 0 < zs) (hzS : 0 < zS) (hDs : D zs < η zs)
    (hηs : 0 < η zs) (hS : (κ - 1) * D zS = (lam - 1) * φ) (hE : κ * η zs = (lam - 1) * φ) :
    zS < zs := by
  by_contra hle
  have hle := not_lt.mp hle
  have h1 : D zS ≤ D zs := hD hzs hzS hle
  have h2 : (κ - 1) * D zS < (κ - 1) * η zs :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hDs) (by linarith)
  nlinarith

/-- Acemoglu, Exercise 14.23(4), MS p. 560: **interior planner growth is higher**. In the AK
reduction, the planner's growth is `g^S = (R* − ρ)/θ` with `R* = max R ≥ R(ẑ*)`, while
`g* = (r* − ρ)/θ`; since `R(ẑ*) > r*` (`exercise_14_23_2`), `g^S > g*` whenever the planner's
solution is interior. (So an example with `g^S < g*`, asked for in part (4), needs a corner
`z^S = 0`.) -/
theorem exercise_14_23_4_interior {θ ρ Rstar Rz rstar : ℝ} (hθ : 0 < θ) (hmax : Rz ≤ Rstar)
    (hR : rstar < Rz) : (rstar - ρ) / θ < (Rstar - ρ) / θ :=
  div_lt_div_of_pos_right (by linarith) hθ

/-- Acemoglu, Exercise 14.24(1), MS p. 560: **concave incumbent R&D**. If an incumbent spending
`zq` innovates at the rate `φ(z)` (`φ` differentiable), with `V(q) = vq`, its objective per unit
of quality is `−z + φ(z)(λ−1)v`; at an interior optimum `φ'(z*)(λ−1)v = 1`. -/
theorem exercise_14_24_1 {φf : ℝ → ℝ} {dφ lam v zs : ℝ} (hd : HasDerivAt φf dφ zs)
    (hmax : IsLocalMax (fun z => -z + φf z * ((lam - 1) * v)) zs) :
    dφ * ((lam - 1) * v) = 1 := by
  have h : HasDerivAt (fun z => -z + φf z * ((lam - 1) * v)) (-1 + dφ * ((lam - 1) * v)) zs :=
    (hasDerivAt_neg zs).add (hd.mul_const _)
  have := hmax.hasDerivAt_eq_zero h
  linarith

/-- Acemoglu, Exercise 14.24(1), MS p. 560: **the printed condition `(λ−1)v = φ'(z*)` is wrong**.
With `φ(z) = 2√z`, `λ = 2`, `v = 2`: the printed condition holds at `z = 1/4`
(`φ'(1/4) = 1/√(1/4) = 2 = (λ−1)v`), but the objective `−z + 4√z` is larger at `z = 4`
(where `φ'(4)(λ−1)v = 1`): `7/4 < 4`. -/
theorem exercise_14_24_1_printed_false :
    HasDerivAt (fun z => 2 * Real.sqrt z) 2 (1 / 4) ∧
      HasDerivAt (fun z => 2 * Real.sqrt z) (1 / 2) 4 ∧
      -(1 / 4 : ℝ) + 2 * Real.sqrt (1 / 4) * ((2 - 1) * 2) <
        -(4 : ℝ) + 2 * Real.sqrt 4 * ((2 - 1) * 2) := by
  have h14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have := (Real.hasDerivAt_sqrt (by norm_num : (1 / 4 : ℝ) ≠ 0)).const_mul 2
    convert this using 1
    rw [h14]; norm_num
  · have := (Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0)).const_mul 2
    convert this using 1
    rw [h4]; norm_num
  · rw [h14, h4]; norm_num

/-- Acemoglu, Exercise 14.25(1), MS p. 560: **only average incumbent effort is pinned down**.
Whatever the incumbent efforts `z(ν)` across lines, (14.52)–(14.54) involve them only through
the quality-weighted average `z̄ = ∫z(ν)q(ν)dν/Q` (14.53); on the BGP the growth rate is `g*`
and entry is `ẑ*`, so `g* = (λ−1)φz̄ + (κ−1)ẑ*η(ẑ*)` forces `z̄ = z*` of (14.57). -/
theorem exercise_14_25_1 {φ lam κ zbar s g : ℝ} (hφ : 0 < φ) (hlam : 1 < lam)
    (hg : g = (lam - 1) * φ * zbar + (κ - 1) * s) :
    zbar = (g - (κ - 1) * s) / ((lam - 1) * φ) :=
  (equation_14_55_57 hφ hlam hg).2

/-- Acemoglu, Exercise 14.25(2), MS p. 561: **incumbents are indifferent on the BGP**. With
`V(q) = vq` and `φ(λ−1)v = 1` (14.47), an incumbent's R&D objective `−zq + φz(V(λq) − V(q))`
is `0` for every effort `z`, so any effort profile across qualities, in particular the
size-dependent one (14.71), is individually optimal. -/
theorem exercise_14_25_2_indifference {φ lam v q : ℝ} (h47 : φ * (lam - 1) * v = 1) (z : ℝ) :
    -(z * q) + φ * z * (v * (lam * q) - v * q) = 0 := by
  linear_combination z * q * h47

/-- Acemoglu, Exercise 14.25(2) with (14.71), MS pp. 538, 561: **the BGP with size-dependent
incumbent effort**. Lines `ν` (finite measure `μ`) have relative quality `q̃(ν) = q(ν)/Q`,
`∫q̃ dμ = 1`; incumbents choose `z̄*` if `q̃ > ε` and `z̄⁺` if `q̃ ≤ ε` (14.71). The
quality-weighted average effort (14.53) is `z̄* + (z̄⁺ − z̄*)S`, where `S = ∫_{q̃ ≤ ε} q̃ dμ` is the
quality share of small lines. Hence, with `S < 1` and `z̄* = (z* − z̄⁺S)/(1 − S)`, the average is
`z*` of (14.57), and the growth rate `(λ−1)φ·z̄ + (κ−1)ẑ*η(ẑ*)` is `g*`: the BGP of
Proposition 14.6 applies (by `exercise_14_25_2_indifference` the efforts are optimal; entry,
`V`, `r*` and `g*` are unchanged). Moreover `z̄* > 0` iff `z̄⁺S < z*`, and `z̄⁺ > z̄*` iff
`z̄⁺ > z*`. -/
theorem exercise_14_25_2 {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    {qt : I → ℝ} {ε zstar zplus zs φ lam κ s g : ℝ} (hqm : Measurable qt)
    (hqi : Integrable qt μ) (hQ : ∫ ν, qt ν ∂μ = 1)
    (hS1 : ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ < 1)
    (hzstar : zstar = (zs - zplus * ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ) /
      (1 - ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ))
    (hg : g = (lam - 1) * φ * zs + (κ - 1) * s) :
    ∫ ν, (if qt ν ≤ ε then zplus else zstar) * qt ν ∂μ = zs ∧
      g = (lam - 1) * φ * (∫ ν, (if qt ν ≤ ε then zplus else zstar) * qt ν ∂μ) +
        (κ - 1) * s ∧
      (0 < zstar ↔ zplus * ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ < zs) ∧
      (zstar < zplus ↔ zs < zplus) := by
  set S := ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ with hSdef
  have h1S : 0 < 1 - S := by linarith
  have hmeas : MeasurableSet {ν | qt ν ≤ ε} := measurableSet_le hqm measurable_const
  have hsplit : (fun ν => (if qt ν ≤ ε then zplus else zstar) * qt ν) =
      fun ν => zstar * qt ν + (zplus - zstar) * Set.indicator {ν | qt ν ≤ ε} qt ν := by
    funext ν
    by_cases h : qt ν ≤ ε
    · simp [Set.indicator, h]; ring
    · simp [Set.indicator, h]
  have hint : ∫ ν, (if qt ν ≤ ε then zplus else zstar) * qt ν ∂μ = zstar + (zplus - zstar) * S := by
    rw [hsplit, integral_add (hqi.const_mul _) ((hqi.indicator hmeas).const_mul _),
      integral_const_mul, integral_const_mul, hQ, mul_one]
  have havg : zstar + (zplus - zstar) * S = zs := by
    rw [hzstar]; field_simp; ring
  refine ⟨hint.trans havg, by rw [hint, havg]; exact hg, ?_, ?_⟩
  · rw [hzstar, div_pos_iff_of_pos_right h1S, sub_pos]
  · constructor
    · intro h; nlinarith
    · intro h
      by_contra hle
      have hle := not_lt.mp hle
      nlinarith

/-- Acemoglu, Exercise 14.26, MS p. 561: **a linear-in-quality technology**. With
`Y = (1−β)⁻¹(∫qx^{1−β})Lᵝ` and a machine of quality `q` costing `ψq = (1−β)q`, the monopolist's
profit `qLᵝx^{1−β} − (1−β)qx` is maximised at `x = L`, independent of `q`; the price is `q` and the
profit `βqL`, as in (14.40). So `V`, the BGP and the decomposition are those of §14.3, but the
quantity sold, the measure of firm size, does not change with innovations. From AKMM
`eq_13_65` with `(A, φ, ψ) = (1, β, 1 − β)`. -/
theorem exercise_14_26 {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L)
    (hx : 0 ≤ x) :
    1 * q * L ^ β * x ^ (1 - β) - (1 - β) * q * x ≤
        1 * q * L ^ β * L ^ (1 - β) - (1 - β) * q * L ∧
      1 * q * L ^ β * L ^ (-β) = (1 - β) * q / (1 - β) ∧
      (1 - β) * q / (1 - β) * L - (1 - β) * q * L = β * q * L := by
  have h1β : 0 < 1 - β := by linarith
  have hX : romerXMon 1 β (1 - β) L = L := by
    unfold romerXMon romerX
    rw [one_mul, div_self h1β.ne', Real.one_rpow, one_mul]
  have h := eq_13_65 (A := 1) (φ := β) (ψ := 1 - β) (q := q) (L := L) one_pos hβ0 hβ1 h1β hq hL hx
  rw [hX] at h
  refine ⟨h.1, h.2.1, ?_⟩
  field_simp
  ring

end IncumbentEntrantPolicyExercises

end Acemoglu.Schumpeterian
