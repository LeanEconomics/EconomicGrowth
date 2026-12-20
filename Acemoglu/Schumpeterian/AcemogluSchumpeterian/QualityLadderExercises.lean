/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.QualityLadderPlanner

/-! # Exercises on the baseline quality-ladder model

Acemoglu, Exercises 14.5, 14.8, 14.9, 14.10, 14.12 and 14.14 (MS pp. 556–558), each at the level
of the static block and the balanced-growth algebra.

* A comparison lemma: if `(λ−1)a > λ` and `ρ < λK`, the equilibrium rate
  `(λK − ρ)/(θ + (λ−1)⁻¹)` is below the planner's `((λ−1)aK − ρ)/θ`
  (`qualityLadder_growth_comparison`).
* Ex 14.5: with `q^{ζ₁}x^{1−β}`, cost `ψq^{ζ₂}` and R&D rate `η/q^{ζ₃}`, the monopolist's price,
  quantity and profit (`exercise_14_5_static`); the flow-to-value ratio `π(q)/V(q)` is
  `ηβLλ^{ζ₃}q^{ζ₂ + (ζ₁−ζ₂)/β − ζ₃}` (`exercise_14_5_ratio`), the same on every line iff
  `ζ₃ = ζ₂ + (ζ₁−ζ₂)/β` (`exercise_14_5`).
* Ex 14.8 (λ below (14.5)): (1) the limit price is the best feasible price
  (`exercise_14_8_1`); (2) its profit per unit of quality `π̃` and the BGP growth rate
  (`exercise_14_8_2`); (3) **the equilibrium still grows more slowly than the optimum**:
  `λπ̃ < (λ−1)aβL` for every `λ > 1` (`exercise_14_8_3`); (4) with the monopoly markup instead,
  profit and growth are strictly higher (`exercise_14_8_4`); (5) an incumbent with a large R&D
  advantage does R&D (`exercise_14_8_5`).
* Ex 14.9 (1): with `(qx)^{1−β}`, the monopoly quantity is `L/q`, profit is `βL` and output is
  `L/(1−β)` whatever the qualities: quality improvements do not raise output, so no balanced path
  with growth exists (`exercise_14_9_1`).
* Ex 14.10: with R&D rate `η/q^φ` (`φ > 1`) and labour growing at `n`, free entry and (14.12) give
  `r + z = λ^φηβLq^{1−φ}` (`exercise_14_10_rate`), constant on a balanced path iff
  `g = n/(φ−1)` (`exercise_14_10`): no scale effect.
* Ex 14.12 (cost-reducing innovations): the monopolist's problem with marginal cost `MC`
  (`exercise_14_12_static`); profit is linear in `q̃ = MC^{−(1−β)/β}` and an innovation multiplies
  `q̃` by `λ̃ = λ^{(1−β)/β}` (`exercise_14_12_step`); innovations are drastic iff `λ ≥ 1/(1−β)` iff
  `λ̃` satisfies (14.5) (`exercise_14_12_drastic`); the BGP rate (`exercise_14_12_bgp`); no
  excessive innovation under drastic innovations (`exercise_14_12_4`).
* Ex 14.14 (random step `λ ~ H`): `E[λ]` is at least the lower end of the support
  (`exercise_14_14_mean`); the BGP rate with `E[λ]` in place of `λ` (`exercise_14_14_bgp`); no
  transitional dynamics (`exercise_14_14_4`); and
  no excessive innovation when the support lies above the drastic threshold
  (`exercise_14_14_5`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory

section QualityLadderExercises

/-- **Growth comparison**: if `(λ−1)a > λ`, `K > 0`, `θ > 0` and `ρ < λK`, then
`(λK − ρ)/(θ + (λ−1)⁻¹) < ((λ−1)aK − ρ)/θ`. -/
theorem qualityLadder_growth_comparison {K lam a θ ρ : ℝ} (hK : 0 < K) (hlam : 1 < lam)
    (hθ : 0 < θ) (hgap : lam < (lam - 1) * a) (hgrow : ρ < lam * K) :
    (lam * K - ρ) / (θ + 1 / (lam - 1)) < ((lam - 1) * a * K - ρ) / θ := by
  have hl : 0 < lam - 1 := by linarith
  have hnum : lam * K - ρ < (lam - 1) * a * K - ρ := by nlinarith
  have h1 : 0 < 1 / (lam - 1) := by positivity
  calc (lam * K - ρ) / (θ + 1 / (lam - 1)) < (lam * K - ρ) / θ :=
        div_lt_div_of_pos_left (by linarith) hθ (by linarith)
    _ < _ := div_lt_div_of_pos_right hnum hθ

/-- Acemoglu, Exercise 14.5, MS p. 556: **the monopolist with general exponents**. With inverse
demand from `(1−β)⁻¹q^{ζ₁}x^{1−β}L^β` and marginal cost `(1−β)q^{ζ₂}`, the profit
`q^{ζ₁}L^βx^{1−β} − (1−β)q^{ζ₂}x` is maximised over `x ≥ 0` at
`x* = (q^{ζ₁}/q^{ζ₂})^{1/β}L = q^{(ζ₁−ζ₂)/β}L`, the price is `q^{ζ₂}`, and profit is
`βq^{ζ₂}x* = βq^{ζ₂+(ζ₁−ζ₂)/β}L` (AKMM `eq_13_33`). -/
theorem exercise_14_5_static {β ζ1 ζ2 q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    q ^ ζ1 * L ^ β * x ^ (1 - β) - (1 - β) * q ^ ζ2 * x ≤
        q ^ ζ1 * L ^ β * (q ^ ((ζ1 - ζ2) / β) * L) ^ (1 - β) -
          (1 - β) * q ^ ζ2 * (q ^ ((ζ1 - ζ2) / β) * L) ∧
      q ^ ζ1 * L ^ β * (q ^ ((ζ1 - ζ2) / β) * L) ^ (-β) = q ^ ζ2 ∧
      q ^ ζ2 * (q ^ ((ζ1 - ζ2) / β) * L) - (1 - β) * q ^ ζ2 * (q ^ ((ζ1 - ζ2) / β) * L) =
        β * q ^ (ζ2 + (ζ1 - ζ2) / β) * L := by
  have h1β : 0 < 1 - β := by linarith
  have hm : AKMM.Growth.romerXMon (q ^ ζ1) β ((1 - β) * q ^ ζ2) L = q ^ ((ζ1 - ζ2) / β) * L := by
    unfold AKMM.Growth.romerXMon AKMM.Growth.romerX
    have : q ^ ζ1 * (1 - β) / ((1 - β) * q ^ ζ2) = q ^ (ζ1 - ζ2) := by
      rw [Real.rpow_sub hq]; field_simp
    rw [this, ← Real.rpow_mul hq.le, mul_one_div]
  have h := AKMM.Growth.eq_13_33 (A := q ^ ζ1) (φ := β) (ψ := (1 - β) * q ^ ζ2) (Ly := L)
    (x := x) (by positivity) hβ0 hβ1 (by positivity) hL hx
  rw [hm] at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2]; field_simp
  · rw [Real.rpow_add hq]; ring

/-- Acemoglu, Exercise 14.5, MS p. 556: **the flow-to-value ratio**. With free entry for a line
of target quality `q` (R&D rate `η/(q/λ)^{ζ₃}` per unit), `V(q) = (q/λ)^{ζ₃}/η`, and the HJB
equation (14.12) on a balanced path makes `r + z = π(q)/V(q)`; this ratio is
`ηβLλ^{ζ₃}q^{ζ₂+(ζ₁−ζ₂)/β−ζ₃}`. -/
theorem exercise_14_5_ratio {β ζ1 ζ2 ζ3 q L η lam : ℝ} (hq : 0 < q) (hη : 0 < η)
    (hlam : 0 < lam) :
    β * q ^ (ζ2 + (ζ1 - ζ2) / β) * L / ((q / lam) ^ ζ3 / η) =
      η * β * L * lam ^ ζ3 * q ^ (ζ2 + (ζ1 - ζ2) / β - ζ3) := by
  rw [Real.div_rpow hq.le hlam.le, Real.rpow_sub hq]
  have : 0 < q ^ ζ3 := by positivity
  have : 0 < lam ^ ζ3 := by positivity
  field_simp

/-- Acemoglu, Exercise 14.5, MS p. 556: **balanced growth**. The ratio `π(q)/V(q)` (hence
`r + z`) is the same on every line, for all qualities `q > 0`, iff the exponent
`ζ₂ + (ζ₁−ζ₂)/β − ζ₃` vanishes, i.e. `βζ₃ = ζ₁ − (1−β)ζ₂`; the baseline `ζ₁ = ζ₂ = ζ₃ = 1` is
such a case. -/
theorem exercise_14_5 {β ζ1 ζ2 ζ3 : ℝ} :
    (∀ q : ℝ, 0 < q → q ^ (ζ2 + (ζ1 - ζ2) / β - ζ3) = 1) ↔ ζ2 + (ζ1 - ζ2) / β - ζ3 = 0 := by
  constructor
  · intro h
    have h2 := h 2 two_pos
    have := congrArg Real.log h2
    rw [Real.log_rpow two_pos, Real.log_one] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' (Real.log_pos one_lt_two).ne'
  · intro h q _
    rw [h, Real.rpow_zero]

/-- Acemoglu, Exercise 14.5, MS p. 556: the baseline exponents `ζ₁ = ζ₂ = ζ₃ = 1` satisfy the
balanced-growth restriction. -/
theorem exercise_14_5_baseline (β : ℝ) : (1 : ℝ) + (1 - 1) / β - 1 = 0 := by ring

/-- The limit-price profit per unit of quality and labour,
`π̃ = (1−β)^{1−1/β}(μ_L − 1)μ_L^{−1/β}` with the limit markup `μ_L = λ^{β/(1−β)}`, times `L`. -/
noncomputable def qualityLadder_limitProfit (β lam L : ℝ) : ℝ :=
  (1 - β) ^ (1 - 1 / β) * AKMM.Growth.qlMarkupProfit β (lam ^ (β / (1 - β))) * L

/-- Acemoglu, Exercise 14.8 (1), MS p. 556: **monopolists set the limit price**. If (14.5) fails,
`1 ≤ λ < (1/(1−β))^{(1−β)/β}`, then the limit markup `λ^{β/(1−β)}` lies in `[1, 1/(1−β))`; a
markup `μ` keeps the previous vintage (sold at cost) out iff `μ ≤ λ^{β/(1−β)}` (AKMM
`eq_13_A_26`); and since profit `∝ (μ−1)μ^{−1/β}` is strictly increasing on `[1, 1/(1−β)]`
(AKMM `eq_13_A_27`), the limit markup is the best feasible one. -/
theorem exercise_14_8_1 {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 ≤ lam)
    (hnd : lam < (1 / (1 - β)) ^ ((1 - β) / β)) :
    1 ≤ lam ^ (β / (1 - β)) ∧ lam ^ (β / (1 - β)) < 1 / (1 - β) ∧
      ∀ μ, 1 ≤ μ → μ < lam ^ (β / (1 - β)) →
        AKMM.Growth.qlMarkupProfit β μ < AKMM.Growth.qlMarkupProfit β (lam ^ (β / (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hlam0 : 0 < lam := by linarith
  have hlt : lam ^ (β / (1 - β)) < 1 / (1 - β) := by
    by_contra hc
    push Not at hc
    exact absurd ((AKMM.Growth.eq_13_64 hβ0 hβ1 hlam0).mp hc) (not_le.mpr hnd)
  have h1 : 1 ≤ lam ^ (β / (1 - β)) := Real.one_le_rpow hlam (by positivity)
  refine ⟨h1, hlt, fun μ hμ hμl => ?_⟩
  exact (AKMM.Growth.eq_13_A_27 hβ0 hβ1).1 ⟨hμ, by linarith⟩ ⟨h1, hlt.le⟩ hμl

/-- Acemoglu, Exercise 14.8 (2), MS p. 556: **profit under the limit price and the BGP**. At
the price `p = (1−β)μq` with markup `μ > 0`, demand `x = (q/p)^{1/β}L` (14.4) gives profit
`(p − (1−β)q)x = (1−β)^{1−1/β}(μ−1)μ^{−1/β}qL`; with `μ = λ^{β/(1−β)}` this is `π̃q`. If
`r + z = ληπ̃`, `r = θg + ρ` and `g = (λ−1)z`, then `g = (ληπ̃ − ρ)/(θ + (λ−1)⁻¹)` (AKMM
`eq_13_66`). -/
theorem exercise_14_8_2 {β μ q L : ℝ} (hβ1 : β < 1) (hμ : 0 < μ) (hq : 0 < q) :
    ((1 - β) * μ * q - (1 - β) * q) * ((q / ((1 - β) * μ * q)) ^ (1 / β) * L) =
      (1 - β) ^ (1 - 1 / β) * AKMM.Growth.qlMarkupProfit β μ * q * L ∧
    ∀ {lam η ρ θ rs zs gs : ℝ}, 1 < lam → 0 < θ →
      rs + zs = lam * η * qualityLadder_limitProfit β lam L → rs = θ * gs + ρ →
        gs = (lam - 1) * zs →
          gs = (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, fun hlam hθ h18 h19 h20 => (AKMM.Growth.eq_13_66 hlam hθ h18 h19 h20).1⟩
  have e : q / ((1 - β) * μ * q) = ((1 - β) * μ)⁻¹ := by field_simp
  rw [e, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    Real.mul_rpow h1β.le hμ.le]
  unfold AKMM.Growth.qlMarkupProfit
  rw [Real.rpow_sub h1β, Real.rpow_one, Real.rpow_neg h1β.le]
  field_simp

/-- `λπ̃ = (1−β)aL(1 − λ^{−β/(1−β)})`. -/
theorem qualityLadder_limitProfit_closed {β lam L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    lam * qualityLadder_limitProfit β lam L =
      (1 - β) * qualityLadder_a β * L * (1 - lam ^ (-(β / (1 - β)))) := by
  have h1β : 0 < 1 - β := by linarith
  have h1β' : (1 - β) ≠ 0 := h1β.ne'
  set k := β / (1 - β) with hk
  unfold qualityLadder_limitProfit AKMM.Growth.qlMarkupProfit qualityLadder_a
  have e1 : (lam ^ k) ^ (-(1 / β)) = lam ^ (-(1 / (1 - β))) := by
    rw [← Real.rpow_mul hlam.le]
    congr 1
    simp only [hk]
    field_simp
  have e2 : lam * lam ^ (-(1 / (1 - β))) = lam ^ (-k) := by
    nth_rewrite 1 [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam]
    congr 1
    simp only [hk]
    field_simp
    ring
  have e3 : lam ^ k * lam ^ (-k) = 1 := by
    rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
  have e4 : (1 - β) ^ (1 - 1 / β) = (1 - β) * (1 - β) ^ (-(1 / β)) := by
    rw [Real.rpow_sub h1β, Real.rpow_one, Real.rpow_neg h1β.le, div_eq_mul_inv]
  rw [e1, e4]
  calc lam * ((1 - β) * (1 - β) ^ (-(1 / β)) * ((lam ^ k - 1) * lam ^ (-(1 / (1 - β)))) * L)
      = (1 - β) * (1 - β) ^ (-(1 / β)) * L * ((lam ^ k - 1) *
          (lam * lam ^ (-(1 / (1 - β))))) := by ring
    _ = (1 - β) * (1 - β) ^ (-(1 / β)) * L * (lam ^ k * lam ^ (-k) - lam ^ (-k)) := by
          rw [e2]; ring
    _ = _ := by rw [e3]

/-- Acemoglu, Exercise 14.8 (3), MS p. 556: **the comparison does not change**. The planner's
problem is the same as in the drastic case, and for every `λ > 1` (drastic or not)
`λπ̃ < (λ−1)aβL`, since `1 − λ^{−k} < k(λ−1)` with `k = β/(1−β)` (`λ^{−k} ≥ 1 − k log λ` and
`log λ < λ − 1`). Hence with limit pricing too the equilibrium grows strictly more slowly than
the optimum whenever it grows (`ρ < ληπ̃`). -/
theorem exercise_14_8_3 {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ)
    (hgrow : ρ < lam * η * qualityLadder_limitProfit β lam L) :
    lam * qualityLadder_limitProfit β lam L < (lam - 1) * qualityLadder_a β * β * L ∧
      (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) <
        qualityLadder_gS β lam η L ρ θ := by
  have h1β : 0 < 1 - β := by linarith
  have hlam0 : 0 < lam := by linarith
  set k := β / (1 - β) with hk
  have hk0 : 0 < k := by positivity
  have hbern : 1 - lam ^ (-k) < k * (lam - 1) := by
    have h1 : 1 - k * Real.log lam ≤ lam ^ (-k) := by
      rw [Real.rpow_def_of_pos hlam0]
      have := Real.add_one_le_exp (Real.log lam * -k)
      linarith
    have h2 : Real.log lam < lam - 1 := Real.log_lt_sub_one_of_pos hlam0 (by linarith)
    nlinarith
  have ha := qualityLadder_a_gt_one hβ0 hβ1
  have hclosed := qualityLadder_limitProfit_closed (L := L) hβ0 hβ1 hlam0
  have hmain : lam * qualityLadder_limitProfit β lam L < (lam - 1) * qualityLadder_a β * β * L := by
    rw [hclosed]
    have : (1 - β) * (1 - lam ^ (-k)) < (lam - 1) * β := by
      have e : (1 - β) * (k * (lam - 1)) = (lam - 1) * β := by
        simp only [hk]; field_simp
      nlinarith
    have hp : 0 < qualityLadder_a β * L := by positivity
    nlinarith
  refine ⟨hmain, ?_⟩
  unfold qualityLadder_gS
  have hl : 0 < lam - 1 := by linarith
  have h1 : 0 < 1 / (lam - 1) := by positivity
  have hnum : lam * η * qualityLadder_limitProfit β lam L - ρ <
      η * (lam - 1) * qualityLadder_a β * β * L - ρ := by nlinarith
  calc (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) <
        (lam * η * qualityLadder_limitProfit β lam L - ρ) / θ :=
        div_lt_div_of_pos_left (by linarith) hθ (by linarith)
    _ < _ := div_lt_div_of_pos_right hnum hθ

/-- Acemoglu, Exercise 14.8 (4), MS p. 556: **removing the previous vintage raises growth**. If
(14.5) fails (`1 < λ < (1/(1−β))^{(1−β)/β}`), the limit-price profit is strictly below the
monopoly profit, `π̃ < βL`, so the BGP growth rate with the monopoly markup,
`(ληβL − ρ)/(θ + (λ−1)⁻¹)`, is strictly higher than with the limit price. -/
theorem exercise_14_8_4 {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hnd : lam < (1 / (1 - β)) ^ ((1 - β) / β)) :
    qualityLadder_limitProfit β lam L < β * L ∧
      (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) <
        qualityLadder_g β lam η L ρ θ := by
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨h1, hlt, -⟩ := exercise_14_8_1 hβ0 hβ1 hlam.le hnd
  have hm : (1 : ℝ) ≤ 1 / (1 - β) := by rw [le_div_iff₀ h1β]; linarith
  have hP := (AKMM.Growth.eq_13_A_27 hβ0 hβ1).1 ⟨h1, hlt.le⟩ ⟨hm, le_rfl⟩ hlt
  have hmon : (1 - β) ^ (1 - 1 / β) * AKMM.Growth.qlMarkupProfit β (1 / (1 - β)) = β := by
    unfold AKMM.Growth.qlMarkupProfit
    rw [one_div (1 - β), Real.inv_rpow h1β.le, ← Real.rpow_neg h1β.le, neg_neg,
      Real.rpow_sub h1β, Real.rpow_one]
    have : 0 < (1 - β) ^ (1 / β) := by positivity
    field_simp
    ring
  have hc : 0 < (1 - β) ^ (1 - 1 / β) := by positivity
  have hπ : qualityLadder_limitProfit β lam L < β * L := by
    unfold qualityLadder_limitProfit
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hP hc) hL
    rw [hmon] at this
    exact this
  refine ⟨hπ, ?_⟩
  unfold qualityLadder_g
  have hl : 0 < lam - 1 := by linarith
  apply div_lt_div_of_pos_right _ (by positivity)
  have : lam * η * qualityLadder_limitProfit β lam L < lam * η * (β * L) :=
    mul_lt_mul_of_pos_left hπ (by positivity)
  linarith

/-- Acemoglu, Exercise 14.8 (5), MS p. 556: **an incumbent with a large R&D advantage does
R&D**. If entrants are indifferent (`ηλV/q = 1`, `V > 0`) and an incumbent's own innovation is
worth at least `(λ−1)V` (it moves at least one rung ahead of its own current value), then with
success rate `φη/q`, `φ > λ/(λ−1)`, every `Z > 0` earns a strictly positive return. -/
theorem exercise_14_8_5 {η lam V q φ G : ℝ} (hη : 0 < η) (hlam : 1 < lam) (hq : 0 < q)
    (hfoc : η / q * lam * V = 1) (hG : (lam - 1) * V ≤ G) (hφ : lam / (lam - 1) < φ) :
    ∀ Z, 0 < Z → 0 < φ * η * Z / q * G - Z := by
  intro Z hZ
  have hφ0 : 0 < φ := lt_trans (by have : 0 < lam - 1 := by linarith
                                   positivity) hφ
  have h := (exercise_14_1_2 (φ := φ) hlam hfoc).2 hφ Z hZ
  have hmono : φ * η * Z / q * ((lam - 1) * V) ≤ φ * η * Z / q * G :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have e : φ * η * Z / q * (lam - 1) * V = φ * η * Z / q * ((lam - 1) * V) := by ring
  linarith

/-- Acemoglu, Exercise 14.9 (1), MS pp. 556–557: **no balanced growth with `(qx)^{1−β}`**. With
inverse demand from `(1−β)⁻¹(qx)^{1−β}L^β` and cost `(1−β)q`, the monopolist's profit
`q^{1−β}L^βx^{1−β} − (1−β)qx` is maximised at `x = L/q` (AKMM `eq_13_33`), where profit is `βL`
and the line's output term `(qx)^{1−β}L^β = L` does not depend on `q`; so output
`Y = (1−β)⁻¹∫_0^1 (q x)^{1−β}L^β = L/(1−β)` is the same for every quality profile, and no
balanced path with growing output exists. -/
theorem exercise_14_9_1 {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L)
    (hx : 0 ≤ x) :
    q ^ (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * q * x ≤
        q ^ (1 - β) * L ^ β * (L / q) ^ (1 - β) - (1 - β) * q * (L / q) ∧
      q * (L / q) - (1 - β) * q * (L / q) = β * L ∧
      (q * (L / q)) ^ (1 - β) * L ^ β = L ∧
      (∀ Y0 g : ℝ, (∀ t : ℝ, Y0 * Real.exp (g * t) = L / (1 - β)) → g = 0) := by
  have h1β : 0 < 1 - β := by linarith
  have hm : AKMM.Growth.romerXMon (q ^ (1 - β)) β ((1 - β) * q) L = L / q := by
    unfold AKMM.Growth.romerXMon AKMM.Growth.romerX
    have : q ^ (1 - β) * (1 - β) / ((1 - β) * q) = q ^ (-β) := by
      rw [show -β = (1 - β) - 1 by ring, Real.rpow_sub_one hq.ne']; field_simp
    rw [this, ← Real.rpow_mul hq.le, show -β * (1 / β) = -1 by field_simp, Real.rpow_neg_one]
    ring
  have h := AKMM.Growth.eq_13_33 (A := q ^ (1 - β)) (φ := β) (ψ := (1 - β) * q) (Ly := L)
    (x := x) (by positivity) hβ0 hβ1 (by positivity) hL hx
  rw [hm] at h
  refine ⟨h.1, by field_simp; ring, ?_, fun Y0 g hY => ?_⟩
  · rw [show q * (L / q) = L by field_simp, ← Real.rpow_add hL, show 1 - β + β = 1 by ring,
      Real.rpow_one]
  · have h0 := hY 0
    have h1 := hY 1
    simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
    rw [h0] at h1
    have hne : L / (1 - β) ≠ 0 := by positivity
    have : Real.exp g = 1 := by
      have := mul_left_cancel₀ hne (h1.trans (mul_one _).symm)
      exact this
    exact Real.exp_eq_one_iff g |>.mp this

/-- Acemoglu, Exercise 14.10, MS p. 557: **the replacement rate with `η/q^φ`**. Free entry for a
line of target quality `q` (R&D rate `η/(q/λ)^φ` per unit) gives `V(q) = (q/λ)^φ/η`, and with
`V` constant for the incumbent, (14.12) gives `r + z = βqL/V(q) = λ^φηβLq^{1−φ}`. -/
theorem exercise_14_10_rate {β q L η lam φ : ℝ} (hq : 0 < q) (hη : 0 < η) (hlam : 0 < lam) :
    β * q * L / ((q / lam) ^ φ / η) = lam ^ φ * η * β * L * q ^ (1 - φ) := by
  rw [Real.div_rpow hq.le hlam.le, Real.rpow_sub hq, Real.rpow_one]
  have : 0 < q ^ φ := by positivity
  have : 0 < lam ^ φ := by positivity
  field_simp

/-- Acemoglu, Exercise 14.10, MS p. 557: **no scale effect**. With `φ > 1`, labour
`L = L₀e^{nt}` and quality `Q = Q₀e^{gt}` (`L₀, Q₀ > 0`), the replacement rate
`λ^φηβLQ^{1−φ}` is constant over time iff `g = n/(φ−1)`: growth is pinned down by population
growth, not by the scale `L₀`, and per-capita income (∝ `Q`) grows iff `n > 0`. -/
theorem exercise_14_10 {n g φ L0 Q0 : ℝ} (hφ : 1 < φ) (hL0 : 0 < L0) (hQ0 : 0 < Q0) :
    (∀ t : ℝ, L0 * Real.exp (n * t) * (Q0 * Real.exp (g * t)) ^ (1 - φ) = L0 * Q0 ^ (1 - φ)) ↔
      g = n / (φ - 1) := by
  have hφ1 : (φ - 1) ≠ 0 := by linarith
  have e : ∀ t : ℝ, L0 * Real.exp (n * t) * (Q0 * Real.exp (g * t)) ^ (1 - φ) =
      L0 * Q0 ^ (1 - φ) * Real.exp ((n + (1 - φ) * g) * t) := fun t => by
    rw [Real.mul_rpow hQ0.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      mul_left_comm (Real.exp (n * t)), ← Real.exp_add]
    ring_nf
  have hc : 0 < L0 * Q0 ^ (1 - φ) := by positivity
  simp only [e]
  constructor
  · intro h
    have h1 := h 1
    rw [mul_one] at h1
    have : Real.exp (n + (1 - φ) * g) = 1 := by
      have := mul_left_cancel₀ hc.ne' (h1.trans (mul_one _).symm)
      exact this
    have h0 := (Real.exp_eq_one_iff _).mp this
    field_simp
    linarith
  · intro h t
    have : n + (1 - φ) * g = 0 := by rw [h]; field_simp; ring
    rw [this, zero_mul, Real.exp_zero, mul_one]

/-- Acemoglu, Exercise 14.12, MS p. 557: **the monopolist with cost-reducing innovations**. With
inverse demand from `(1−β)⁻¹x^{1−β}L^β` and marginal cost `MC > 0`, the profit
`L^βx^{1−β} − MC·x` is maximised at `x = ((1−β)/MC)^{1/β}L`, the price is `MC/(1−β)`, and
profit is `β((1−β)/MC)^{(1−β)/β}L` (AKMM `eq_13_33`, `eq_13_34` with `A = 1`, `ψ = MC`). -/
theorem exercise_14_12_static {β MC L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hMC : 0 < MC)
    (hL : 0 < L) (hx : 0 ≤ x) :
    1 * L ^ β * x ^ (1 - β) - MC * x ≤
        1 * L ^ β * AKMM.Growth.romerXMon 1 β MC L ^ (1 - β) -
          MC * AKMM.Growth.romerXMon 1 β MC L ∧
      1 * L ^ β * AKMM.Growth.romerXMon 1 β MC L ^ (-β) = MC / (1 - β) ∧
      MC / (1 - β) * AKMM.Growth.romerXMon 1 β MC L - MC * AKMM.Growth.romerXMon 1 β MC L =
        β * ((1 - β) / MC) ^ ((1 - β) / β) * L := by
  have h := AKMM.Growth.eq_13_33 (A := 1) (φ := β) (ψ := MC) (Ly := L) (x := x) one_pos hβ0
    hβ1 hMC hL hx
  refine ⟨h.1, h.2, ?_⟩
  rw [AKMM.Growth.eq_13_34 one_pos hβ1 hMC]
  unfold AKMM.Growth.romerX
  rw [show 1 / β - 1 = (1 - β) / β by field_simp]
  ring_nf

/-- Acemoglu, Exercise 14.12, MS p. 557: **cost reduction as quality**. With
`q̃ = MC^{−(1−β)/β}`, monopoly profit `β((1−β)/MC)^{(1−β)/β}L` equals
`β(1−β)^{(1−β)/β}q̃L` (linear in `q̃`), and an innovation `MC ↦ MC/λ` multiplies `q̃` by
`λ̃ = λ^{(1−β)/β}`. -/
theorem exercise_14_12_step {β MC L lam : ℝ} (hβ1 : β < 1) (hMC : 0 < MC)
    (hlam : 0 < lam) :
    β * ((1 - β) / MC) ^ ((1 - β) / β) * L =
        β * (1 - β) ^ ((1 - β) / β) * MC ^ (-((1 - β) / β)) * L ∧
      (MC / lam) ^ (-((1 - β) / β)) = lam ^ ((1 - β) / β) * MC ^ (-((1 - β) / β)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_⟩
  · rw [Real.div_rpow h1β.le hMC.le, Real.rpow_neg hMC.le]
    ring
  · rw [Real.div_rpow hMC.le hlam.le, Real.rpow_neg hlam.le, div_inv_eq_mul, mul_comm]

/-- Acemoglu, Exercise 14.12, MS p. 557: **drastic cost reductions**. The innovator's monopoly
price `(MC/λ)/(1−β)` is at most the previous producer's marginal cost `MC` (so it can charge
the monopoly price) iff `λ ≥ 1/(1−β)`, iff `λ̃ = λ^{(1−β)/β}` satisfies (14.5). -/
theorem exercise_14_12_drastic {β MC lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hMC : 0 < MC)
    (hlam : 0 < lam) :
    (MC / lam / (1 - β) ≤ MC ↔ 1 / (1 - β) ≤ lam) ∧
      (1 / (1 - β) ≤ lam ↔ (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam ^ ((1 - β) / β)) := by
  have h1β : 0 < 1 - β := by linarith
  have he : 0 < (1 - β) / β := by positivity
  refine ⟨?_, ⟨fun h => Real.rpow_le_rpow (by positivity) h he.le, fun h => ?_⟩⟩
  · rw [div_div, div_le_iff₀ (by positivity), div_le_iff₀ h1β]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · by_contra hc
    push Not at hc
    exact absurd h (not_le.mpr (Real.rpow_lt_rpow hlam.le hc he))

/-- Acemoglu, Exercise 14.12 (3), MS p. 557: **the BGP growth rate**. With profit `π̄q̃`,
`π̄ = β(1−β)^{(1−β)/β}L`, step `λ̃ > 1` and an innovation possibilities frontier with rate
`ηZ/q̃`, free entry and (14.12) give `r + z = λ̃ηπ̄`; with the Euler equation and
`g = (λ̃−1)z`, `g = (λ̃ηπ̄ − ρ)/(θ + (λ̃−1)⁻¹)` (AKMM `eq_13_66`). -/
theorem exercise_14_12_bgp {lt η πb θ ρ rs zs gs : ℝ} (hlt : 1 < lt) (hθ : 0 < θ)
    (h18 : rs + zs = lt * η * πb) (h19 : rs = θ * gs + ρ) (h20 : gs = (lt - 1) * zs) :
    gs = (lt * η * πb - ρ) / (θ + 1 / (lt - 1)) :=
  (AKMM.Growth.eq_13_66 hlt hθ h18 h19 h20).1

/-- Acemoglu, Exercise 14.12 (4), MS p. 557: **no excessive innovation** with drastic cost
reductions. The planner's net output per unit of `q̃` is `βL/(1−β) = aπ̄` (with
`π̄ = β(1−β)^{(1−β)/β}L`), so the planner grows at `(η(λ̃−1)aπ̄ − ρ)/θ`; under (14.5) for `λ̃`
and `ρ < λ̃ηπ̄`, this exceeds the equilibrium rate. -/
theorem exercise_14_12_4 {β lt η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlt : 1 < lt)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ lt)
    (hgrow : ρ < lt * (η * (β * (1 - β) ^ ((1 - β) / β) * L))) :
    qualityLadder_a β * (β * (1 - β) ^ ((1 - β) / β) * L) = β * L / (1 - β) ∧
      (lt * (η * (β * (1 - β) ^ ((1 - β) / β) * L)) - ρ) / (θ + 1 / (lt - 1)) <
        ((lt - 1) * qualityLadder_a β * (η * (β * (1 - β) ^ ((1 - β) / β) * L)) - ρ) / θ := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, qualityLadder_growth_comparison (by positivity) hlt hθ
    (qualityLadder_drastic_gap hβ0 hβ1 hdr) hgrow⟩
  rw [qualityLadder_a_eq hβ1, one_div (1 - β), Real.inv_rpow h1β.le]
  have e : (1 - β) ^ ((1 - β) / β) = (1 - β) ^ (1 / β) / (1 - β) := by
    rw [show (1 - β) / β = 1 / β - 1 by field_simp, Real.rpow_sub_one h1β.ne']
  rw [e]
  have : 0 < (1 - β) ^ (1 / β) := by positivity
  field_simp

/-- Acemoglu, Exercise 14.14, MS p. 558: **the mean step**. If the step `λ` is distributed by a
probability measure `H` with `λ ≥ λ_min` almost surely and `λ` integrable, then
`E[λ] = ∫λ dH ≥ λ_min`. -/
theorem exercise_14_14_mean {H : Measure ℝ} [IsProbabilityMeasure H] {lmin : ℝ}
    (hint : Integrable (fun l : ℝ => l) H) (hsupp : ∀ᵐ l ∂H, lmin ≤ l) :
    lmin ≤ ∫ l, l ∂H := by
  have h := integral_mono_ae (integrable_const lmin) hint hsupp
  simpa using h

/-- Acemoglu, Exercise 14.14 (2), MS p. 558: **the BGP with a random step**. With `V(q) = vq`, an
entrant on a line of quality `q` expects `E[V(λq)] = E[λ]vq`; free entry gives `ηE[λ]v = 1`,
(14.12) on a balanced path gives `(r + z)v = βL`, and expected quality grows at `(E[λ]−1)z`.
With the Euler equation, `g = (E[λ]ηβL − ρ)/(θ + (E[λ]−1)⁻¹)` (AKMM `eq_13_66`). -/
theorem exercise_14_14_bgp {Elam η β L θ ρ v rs zs gs : ℝ} (hE : 1 < Elam) (hη : 0 < η)
    (hθ : 0 < θ) (hfe : η * Elam * v = 1) (hhjb : (rs + zs) * v = β * L)
    (h19 : rs = θ * gs + ρ) (h20 : gs = (Elam - 1) * zs) :
    rs + zs = Elam * η * (β * L) ∧
      gs = (Elam * η * (β * L) - ρ) / (θ + 1 / (Elam - 1)) := by
  have hv : v = 1 / (η * Elam) := by
    rw [eq_div_iff (by positivity)]; linarith
  have h18 : rs + zs = Elam * η * (β * L) := by
    rw [hv] at hhjb
    field_simp at hhjb
    linarith
  exact ⟨h18, (AKMM.Growth.eq_13_66 hE hθ h18 h19 h20).1⟩

/-- Acemoglu, Exercise 14.14 (5), MS p. 558: **no excessive innovation with random steps**. If
every step is drastic (`λ ≥ (1/(1−β))^{(1−β)/β}` on the support), then so is `E[λ]`
(`exercise_14_14_mean`); the planner grows at `(η(E[λ]−1)aβL − ρ)/θ`, which exceeds the
equilibrium rate whenever `ρ < E[λ]ηβL`. -/
theorem exercise_14_14_5 {β Elam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 1 < Elam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ Elam)
    (hgrow : ρ < Elam * η * β * L) :
    qualityLadder_g β Elam η L ρ θ < qualityLadder_gS β Elam η L ρ θ :=
  proposition_14_3 hβ0 hβ1 hE hη hL hθ hdr hgrow

/-- Acemoglu, Exercise 14.14 (4), MS p. 558: **no transitional dynamics with random steps**. The
equilibrium conditions of the random-step economy are those of `QualityLadderEquilibrium` with
`E[λ]` in place of `λ` (expected quality grows at `(E[λ]−1)z`, free entry is `ηE[λ]v ≤ 1`), so
Proposition 14.2 applies: every equilibrium is on the balanced path from `t = 0`. -/
theorem exercise_14_14_4 {β Elam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 1 < Elam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < Elam * η * β * L) (htvc : (1 - θ) * (Elam - 1) * (η * β * L) < ρ)
    {Q C z r v : ℝ → ℝ} (hEq : QualityLadderEquilibrium β Elam η L ρ θ Q0 Q C z r v) :
    ∀ t, 0 ≤ t → z t = qualityLadder_z β Elam η L ρ θ ∧
      Q t = Q0 * Real.exp (qualityLadder_g β Elam η L ρ θ * t) := by
  intro t ht
  obtain ⟨-, -, hz, hQ, -⟩ :=
    (proposition_14_2 hβ0 hβ1 hE hη hL hρ hθ hQ0 hgrow htvc).2 Q C z r v hEq t ht
  exact ⟨hz, hQ⟩

end QualityLadderExercises

end Acemoglu.Schumpeterian
