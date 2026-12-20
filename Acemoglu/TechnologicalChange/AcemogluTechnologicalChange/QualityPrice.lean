/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Quality improvements as price reductions (Acemoglu, Example 12.1)

Acemoglu, *Introduction to Modern Economic Growth*, §12.1.1, Example 12.1, MS p. 446.

A household consumes `c` units of a good of quality `q > 0` at price `p` and a generic good `y`
(price `1`), with income `m`; utility depends on effective units `x = qc`. In effective units the
budget is `(p/q)x + y ≤ m`, so only the quality-adjusted price `p/q` matters:

* `example_12_1`: `(c, y)` is affordable iff `(qc, y)` is affordable in effective units, so the
  attainable utilities coincide (`example_12_1_welfare`); raising quality by the factor `1 + s`
  is the same as multiplying the price by `1/(1 + s)`.
* `example_12_1_first_order`: an `s%` rise in quality and an `s%` fall in price change the
  quality-adjusted price at the same rate `−p/q` at `s = 0` (the book's "same effect" holds
  exactly for the factors `1 + s` and `1/(1 + s)`, and to first order for `1 − s`).
-/

namespace Acemoglu.TechnologicalChange

open Set

/-- The budget set in physical units: `p c + y ≤ m` (Acemoglu, Example 12.1, p. 446). -/
def qualityBudget (p m : ℝ) : Set (ℝ × ℝ) := {cy | p * cy.1 + cy.2 ≤ m}

/-- The budget set in effective units `x = qc`: `(p/q)x + y ≤ m`. -/
def effectiveBudget (p q m : ℝ) : Set (ℝ × ℝ) := {xy | p / q * xy.1 + xy.2 ≤ m}

/-- Acemoglu, Example 12.1, MS p. 446: for `q > 0`, `(c, y)` satisfies `pc + y ≤ m` iff
`(qc, y)` satisfies `(p/q)x + y ≤ m`; and a quality `(1 + s)q` (`s > −1`) gives the same
effective budget as the price `p/(1 + s)` at quality `q`. -/
theorem example_12_1 {p q m : ℝ} (hq : 0 < q) :
    (∀ c y, (c, y) ∈ qualityBudget p m ↔ (q * c, y) ∈ effectiveBudget p q m) ∧
      ∀ s, -1 < s → effectiveBudget p ((1 + s) * q) m = effectiveBudget (p / (1 + s)) q m := by
  refine ⟨fun c y => ?_, fun s hs => ?_⟩
  · simp only [qualityBudget, effectiveBudget, mem_ofPred_eq]
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']
  · ext xy
    simp only [effectiveBudget, mem_ofPred_eq]
    rw [div_div, mul_comm (1 + s) q]

/-- Acemoglu, Example 12.1, MS p. 446 (welfare): for any utility `U` of effective units and
the generic good, the utilities attainable in physical units equal those attainable in
effective units. -/
theorem example_12_1_welfare {p q m : ℝ} (hq : 0 < q) (U : ℝ → ℝ → ℝ) :
    (fun cy : ℝ × ℝ => U (q * cy.1) cy.2) '' qualityBudget p m =
      (fun xy : ℝ × ℝ => U xy.1 xy.2) '' effectiveBudget p q m := by
  ext v
  constructor
  · rintro ⟨⟨c, y⟩, hcy, rfl⟩
    exact ⟨(q * c, y), ((example_12_1 hq).1 c y).1 hcy, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    refine ⟨(x / q, y), ((example_12_1 hq).1 (x / q) y).2 ?_, ?_⟩
    · rwa [mul_div_cancel₀ _ hq.ne']
    · simp only [mul_div_cancel₀ _ hq.ne']

/-- Acemoglu, Example 12.1, MS p. 446 ("an `s%` increase in quality and an `s%` decline in the
price have the same effect"), to first order: at `s = 0` the quality-adjusted price
`p/((1 + s)q)` and `(1 − s)p/q` have the same derivative `−p/q`. -/
theorem example_12_1_first_order {p q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun s => p / ((1 + s) * q)) (-(p / q)) 0 ∧
      HasDerivAt (fun s => (1 - s) * p / q) (-(p / q)) 0 := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => (1 + s) * q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const q
    have h2 := (hasDerivAt_const (0 : ℝ) p).div h1 (by simp [hq.ne'])
    convert h2 using 1
    field_simp
    ring
  · have h : HasDerivAt (fun s : ℝ => (1 - s) * p / q) (-1 * p / q) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const p).div_const q
    convert h using 1
    ring

end Acemoglu.TechnologicalChange
