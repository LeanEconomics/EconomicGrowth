/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import TIOProductDifferentiation.CircularCity

/-! # The Salop circular city (Acemoglu, Exercise 12.14)

Acemoglu, *Introduction to Modern Economic Growth*, §12.4.5 and Exercise 12.14,
MS pp. 466, 471–472.

Consumers are uniform on a circle of perimeter `1`; a consumer at `x` buying good `z` at price
`p` gets `R − t|z − x| − p`; firms have unit cost `ψ`.

* (1) the indifferent consumer between neighbours `z₂ < x < z₁`:
  `p₁ − p₂ = (2x − z₁ − z₂)t` (`exercise_12_14_1`);
* (2) consumers on either side strictly prefer the nearer firm (`exercise_12_14_2`);
* (3) firm 2's demand and profit with three firms, and its unique profit-maximising price
  (`exercise_12_14_3`, `exercise_12_14_3_price`);
* (4) with `p₁ = p₃` firm 2's profit does not depend on its location `z₂` (at fixed prices), so
  the midpoint is an optimal location but not a strictly preferred one
  (`exercise_12_14_4`, `exercise_12_14_4_printed_false`);
* (5) equal spacing means distance `1/N` (`exercise_12_14_5`);
* (6) the symmetric equilibrium price `p = ψ + t/N`, as the fixed point of (3)'s best response
  (`exercise_12_14_6`) and, via Tirole's `claim_7_1_k` and `claim_7_1_k_unique`, as the unique
  symmetric equilibrium of the full circular-city game (`exercise_12_14_6_salop`).
-/

namespace Acemoglu.TechnologicalChange

open Set

/-- Acemoglu, Exercise 12.14(1), MS p. 472: for neighbouring firms `z₂ < x < z₁`, the consumer
at `x` is indifferent between them iff `p₁ − p₂ = (2x − z₁ − z₂)t`; buying from firm 1 is then
worthwhile iff `t(z₁ − x) + p₁ ≤ R`. -/
theorem exercise_12_14_1 {R t x z₁ z₂ p₁ p₂ : ℝ} (h1 : x < z₁) (h2 : z₂ < x) :
    (R - t * |z₁ - x| - p₁ = R - t * |z₂ - x| - p₂ ↔ p₁ - p₂ = (2 * x - z₁ - z₂) * t) ∧
      (0 ≤ R - t * |z₁ - x| - p₁ ↔ t * (z₁ - x) + p₁ ≤ R) := by
  rw [abs_of_pos (by linarith : 0 < z₁ - x), abs_of_neg (by linarith : z₂ - x < 0)]
  constructor <;> constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 12.14(2), MS p. 472: if the consumer at `x` (with `z₂ ≤ x ≤ z₁`) is
indifferent and `t > 0`, every consumer in `[z₂, x)` strictly prefers firm 2 and every consumer
in `(x, z₁]` strictly prefers firm 1. -/
theorem exercise_12_14_2 {R t x z₁ z₂ p₁ p₂ : ℝ} (ht : 0 < t) (h1 : x ≤ z₁) (h2 : z₂ ≤ x)
    (hind : p₁ - p₂ = (2 * x - z₁ - z₂) * t) :
    (∀ x' ∈ Ico z₂ x, R - t * |z₁ - x'| - p₁ < R - t * |z₂ - x'| - p₂) ∧
      ∀ x' ∈ Ioc x z₁, R - t * |z₂ - x'| - p₂ < R - t * |z₁ - x'| - p₁ := by
  refine ⟨fun x' hx' => ?_, fun x' hx' => ?_⟩
  · have hxz : x' < z₁ := by
      by_contra h
      push Not at h
      linarith [hx'.2, hx'.1]
    rw [abs_of_pos (by linarith : 0 < z₁ - x'), abs_of_nonpos (by linarith [hx'.1] :
      z₂ - x' ≤ 0)]
    nlinarith [hx'.2]
  · have hxz : z₂ < x' := by
      by_contra h
      push Not at h
      linarith [hx'.2, hx'.1]
    rw [abs_of_nonneg (by linarith [hx'.2] : 0 ≤ z₁ - x'), abs_of_neg (by linarith :
      z₂ - x' < 0)]
    nlinarith [hx'.1]

/-- The consumer indifferent between firms at `zₐ > z_b` with prices `pₐ`, `p_b`:
`x = (zₐ + z_b)/2 + (pₐ − p_b)/(2t)`. -/
noncomputable def salopIndiff (t za zb pa pb : ℝ) : ℝ := (za + zb) / 2 + (pa - pb) / (2 * t)

/-- Acemoglu, Exercise 12.14(3), MS p. 472: with three firms `z₁ > z₂ > z₃`, firm 2 serves the
consumers between `x₂₃` and `x₁₂` (the indifferent consumers of part (1)), so its demand is
`(p₁ − p₂)/(2t) + (z₁ − z₂)/2 + (p₃ − p₂)/(2t) + (z₂ − z₃)/2` and its profit is `(p₂ − ψ)` times
that. -/
theorem exercise_12_14_3 {t z₁ z₂ z₃ p₁ p₂ p₃ : ℝ} (ht : 0 < t) :
    p₁ - p₂ = (2 * salopIndiff t z₁ z₂ p₁ p₂ - z₁ - z₂) * t ∧
      p₂ - p₃ = (2 * salopIndiff t z₂ z₃ p₂ p₃ - z₂ - z₃) * t ∧
      salopIndiff t z₁ z₂ p₁ p₂ - salopIndiff t z₂ z₃ p₂ p₃ =
        (p₁ - p₂) / (2 * t) + (z₁ - z₂) / 2 + (p₃ - p₂) / (2 * t) + (z₂ - z₃) / 2 := by
  unfold salopIndiff
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Acemoglu, Exercise 12.14(3), MS p. 472, the profit-maximising price: firm 2's profit
`π₂(p₂) = (p₂ − ψ)((p₁ − p₂)/(2t) + (z₁ − z₂)/2 + (p₃ − p₂)/(2t) + (z₂ − z₃)/2)` is uniquely
maximised at `p₂* = (ψ + (p₁ + p₃)/2 + t(z₁ − z₃)/2)/2`. -/
theorem exercise_12_14_3_price {t ψ z₁ z₂ z₃ p₁ p₃ : ℝ} (ht : 0 < t) :
    let π₂ := fun p₂ : ℝ =>
      (p₂ - ψ) * ((p₁ - p₂) / (2 * t) + (z₁ - z₂) / 2 + (p₃ - p₂) / (2 * t) + (z₂ - z₃) / 2)
    let ps := (ψ + (p₁ + p₃) / 2 + t * (z₁ - z₃) / 2) / 2
    ∀ p₂, p₂ ≠ ps → π₂ p₂ < π₂ ps := by
  intro π₂ ps p₂ hne
  have key : ∀ q, π₂ q = π₂ ps - (q - ps) ^ 2 / t := by
    intro q
    simp only [π₂, ps]
    field_simp
    ring
  rw [key p₂]
  have : 0 < (p₂ - ps) ^ 2 / t := div_pos (by positivity) ht
  linarith

/-- Acemoglu, Exercise 12.14(4), MS p. 472, at fixed prices `p₁ = p₃`: firm 2's profit from (3)
does not depend on its location `z₂`, so locating halfway between `z₁` and `z₃` is optimal (as
is every other location for which the formula applies). With `p₁ = p₂ = p₃` the formula applies
at every `z₂ ∈ (z₃, z₁)`: both indifferent consumers lie between the neighbours. -/
theorem exercise_12_14_4 {t ψ z₁ z₃ p p₂ : ℝ} :
    (∀ z₂ z₂' : ℝ,
      (p₂ - ψ) * ((p - p₂) / (2 * t) + (z₁ - z₂) / 2 + (p - p₂) / (2 * t) + (z₂ - z₃) / 2) =
        (p₂ - ψ) * ((p - p₂) / (2 * t) + (z₁ - z₂') / 2 + (p - p₂) / (2 * t) + (z₂' - z₃) / 2)) ∧
      ∀ z₂ ∈ Ioo z₃ z₁, z₂ ≤ salopIndiff t z₁ z₂ p p ∧ salopIndiff t z₁ z₂ p p ≤ z₁ ∧
        z₃ ≤ salopIndiff t z₂ z₃ p p ∧ salopIndiff t z₂ z₃ p p ≤ z₂ := by
  refine ⟨fun z₂ z₂' => by ring, fun z₂ hz => ?_⟩
  unfold salopIndiff
  simp only [sub_self, zero_div, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2]

/-- Acemoglu, Exercise 12.14(4), MS p. 472, the strict reading is false: with `p₁ = p₃` the
midpoint is not strictly better than other locations (`t = 1`, `ψ = 0`, `z₁ = 1`, `z₃ = 0`,
`p₁ = p₂ = p₃ = 1`: the profit is `1/2` at `z₂ = 1/4` and at the midpoint `1/2`). -/
theorem exercise_12_14_4_printed_false :
    ¬ ∀ z₂ : ℝ, z₂ ≠ (1 + 0) / 2 →
      (1 - 0) * ((1 - 1) / (2 * 1) + (1 - z₂) / 2 + (1 - 1) / (2 * 1) + (z₂ - 0) / 2) <
        (1 - 0) * ((1 - 1) / (2 * 1) + (1 - (1 + 0) / 2) / 2 + (1 - 1) / (2 * 1) +
          ((1 + 0) / 2 - 0) / 2 : ℝ) := by
  intro h
  have := h (1 / 4) (by norm_num)
  norm_num at this

/-- Acemoglu, Exercise 12.14(5), MS p. 472: in a symmetric configuration of `N ≥ 1` firms the
`N` arcs between neighbours are equal and add up to the perimeter `1`, so each is `1/N`. -/
theorem exercise_12_14_5 {N : ℕ} (hN : 1 ≤ N) {d : Fin N → ℝ} {δ : ℝ} (heq : ∀ k, d k = δ)
    (hsum : ∑ k, d k = 1) : δ = 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_congr rfl fun k _ => heq k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [eq_div_iff hNr.ne']
  linarith

/-- Acemoglu, Exercise 12.14(6), MS p. 472: with neighbours at distance `1/N` on both sides
charging `p`, firm 2's best response from (3) is `(ψ + p + t/N)/2`; it equals `p` iff
`p = ψ + t/N`. -/
theorem exercise_12_14_6 {t ψ p : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    let ps := (ψ + (p + p) / 2 + t * ((1 / N + 1 / N : ℝ)) / 2) / 2
    ps = (ψ + p + t / N) / 2 ∧ (ps = p ↔ p = ψ + t / N) := by
  intro ps
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ps = (ψ + p + t / N) / 2 := by simp only [ps]; field_simp; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h' <;> linarith

/-- Acemoglu, Exercise 12.14(6), MS p. 472, in the full Salop game (Tirole's circular city with
gross surplus `R`, `N ≥ 2` equally spaced firms, unit cost `ψ`, fixed cost `f`): when the market
is covered (`ψ + 3t/(2N) ≤ R`), `p = ψ + t/N` is a best response to all rivals charging it, with
demand `1/N` and profit `t/N² − f` (Tirole's `claim_7_1_k`), and it is the only symmetric
equilibrium price at which nearby consumers buy (`claim_7_1_k_unique`); the markup `t/N`
falls with `N`. -/
theorem exercise_12_14_6_salop {t ψ f R : ℝ} {N : ℕ} (ht : 0 < t) (hN : 2 ≤ N)
    (hR : ψ + 3 * t / (2 * N) ≤ R) :
    TIO.ShortRunPriceCompetition.IsBestResp
        (TIO.ProductDifferentiation.salopProfit (TIO.ProductDifferentiation.linT t) R N ψ f)
        (ψ + t / N) (ψ + t / N) ∧
      TIO.ProductDifferentiation.salopDemand (TIO.ProductDifferentiation.linT t) R N
          (ψ + t / N) (ψ + t / N) = 1 / N ∧
      (∀ p, p + t / N ≤ R → TIO.ShortRunPriceCompetition.IsBestResp
          (TIO.ProductDifferentiation.salopProfit (TIO.ProductDifferentiation.linT t) R N ψ f)
          p p → p = ψ + t / N) ∧
      ∀ N' : ℕ, N < N' → t / N' < t / N := by
  obtain ⟨h1, h2, -⟩ := TIO.ProductDifferentiation.claim_7_1_k (f := f) ht hN hR
  refine ⟨h1, h2, fun p hp hbr => TIO.ProductDifferentiation.claim_7_1_k_unique ht hN hp hbr,
    fun N' hN' => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact div_lt_div_of_pos_left ht hNr (by exact_mod_cast hN')

end Acemoglu.TechnologicalChange
