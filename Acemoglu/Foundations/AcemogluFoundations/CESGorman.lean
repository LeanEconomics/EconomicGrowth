/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# CES (Stone-Geary) preferences and the Gorman form (Acemoglu Example 5.1, Exercise 5.6)

Household `i` has `U(x) = (∑ⱼ (xⱼ - ξⱼ)^{(σ-1)/σ})^{σ/(σ-1)}` (5.4), `σ ∈ (0, ∞)`, `σ ≠ 1`
(at `σ = 1` the printed exponents are undefined), prices `p ≫ 0` and income `y > p · ξ`.
* `ces_holder_gt`, `ces_holder_lt`: the two Hölder inequalities (`σ > 1` and `σ < 1`).
* `exercise_5_6_1`: the demands `xⱼ = ξⱼ + pⱼ^{-σ}(y - p·ξ)/∑ₖ pₖ^{1-σ}` exhaust the budget, give
  utility `(y - p·ξ)/(∑ⱼ pⱼ^{1-σ})^{1/(1-σ)}` (5.5), and no affordable bundle with `x ≫ ξ`
  does better: (5.5) is the indirect utility.
* `example_5_1_gorman`: (5.5) has the Gorman form `aⁱ(p) + b(p) yⁱ` with a common `b`, and the
  sum over households is the representative's indirect utility with `ξ = ∑ᵢ ξⁱ`, `y = ∑ᵢ yⁱ`;
  `exercise_5_6_2`: maximising (5.6) (`ξ = ∑ᵢ ξⁱ`) gives that representative indirect utility.
* `exercise_5_6_3`: without the outer power, the indirect utility `ṽ = v^{(σ-1)/σ}` (`σ > 1`) is
  homogeneous of degree zero, is not of the Gorman form (not affine in income), and its monotone
  transformation `ṽ^{σ/(σ-1)} = v` is.
-/

namespace Acemoglu.Foundations

open Finset

section CESGorman

variable {N : ℕ}

/-- Acemoglu, (5.4), MS p. 185: `U(x) = (∑ⱼ (xⱼ - ξⱼ)^{(σ-1)/σ})^{σ/(σ-1)}`. -/
noncomputable def ces_utility (σ : ℝ) (ξ x : Fin N → ℝ) : ℝ :=
  (∑ j, (x j - ξ j) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- `D(p) = ∑ⱼ pⱼ^{1-σ}`. -/
noncomputable def ces_priceSum (σ : ℝ) (p : Fin N → ℝ) : ℝ := ∑ j, p j ^ (1 - σ)

/-- Acemoglu, (5.5), MS p. 185: `v(p, y) = (y - ∑ⱼ pⱼξⱼ)/(∑ⱼ pⱼ^{1-σ})^{1/(1-σ)}`. -/
noncomputable def ces_indirect (σ : ℝ) (ξ p : Fin N → ℝ) (y : ℝ) : ℝ :=
  (y - p ⬝ᵥ ξ) / ces_priceSum σ p ^ (1 / (1 - σ))

/-- Acemoglu, Exercise 5.6(1), MS p. 212: the CES Stone-Geary demands
`xⱼ = ξⱼ + pⱼ^{-σ}(y - p·ξ)/∑ₖ pₖ^{1-σ}`. -/
noncomputable def ces_demand (σ : ℝ) (ξ p : Fin N → ℝ) (y : ℝ) (j : Fin N) : ℝ :=
  ξ j + p j ^ (-σ) * (y - p ⬝ᵥ ξ) / ces_priceSum σ p

theorem ces_holder {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (f g : Fin N → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    ∑ j, f j * g j ≤ (∑ j, f j ^ (1 / a)) ^ a * (∑ j, g j ^ (1 / b)) ^ b := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ (Real.holderConjugate_one_div ha hb hab)
    (fun j _ => hf j) (fun j _ => hg j)
  rwa [one_div_one_div, one_div_one_div] at h

/-- Hölder's inequality for `σ > 1`, `r = (σ-1)/σ`:
`∑ⱼ x̂ⱼ^r ≤ (∑ⱼ pⱼx̂ⱼ)^r (∑ⱼ pⱼ^{1-σ})^{1-r}`. -/
theorem ces_holder_gt {σ : ℝ} (hσ : 1 < σ) {p xh : Fin N → ℝ} (hp : ∀ j, 0 < p j)
    (hx : ∀ j, 0 ≤ xh j) :
    ∑ j, xh j ^ ((σ - 1) / σ) ≤
      (∑ j, p j * xh j) ^ ((σ - 1) / σ) * ces_priceSum σ p ^ (1 - (σ - 1) / σ) := by
  set r := (σ - 1) / σ with hr
  have hσ0 : 0 < σ := by linarith
  have hr0 : 0 < r := div_pos (by linarith) hσ0
  have hr1 : 0 < 1 - r := by rw [hr, one_sub_div hσ0.ne']; simp [hσ0]
  have h := ces_holder hr0 hr1 (by ring) (fun j => (p j * xh j) ^ r) (fun j => p j ^ (-r))
    (fun j => Real.rpow_nonneg (mul_nonneg (hp j).le (hx j)) r)
    (fun j => Real.rpow_nonneg (hp j).le _)
  have e1 : ∀ j, (p j * xh j) ^ r * p j ^ (-r) = xh j ^ r := by
    intro j
    rw [Real.mul_rpow (hp j).le (hx j), Real.rpow_neg (hp j).le]
    field_simp [(Real.rpow_pos_of_pos (hp j) r).ne']
  have e2 : ∀ j, ((p j * xh j) ^ r) ^ (1 / r) = p j * xh j := by
    intro j
    rw [← Real.rpow_mul (mul_nonneg (hp j).le (hx j)), mul_one_div_cancel hr0.ne',
      Real.rpow_one]
  have e3 : ∀ j, (p j ^ (-r)) ^ (1 / (1 - r)) = p j ^ (1 - σ) := by
    intro j
    rw [← Real.rpow_mul (hp j).le]
    congr 1
    rw [hr]; field_simp; ring
  simp only [e1, e2, e3] at h
  exact h

/-- Hölder's inequality for `0 < σ < 1`, `r = (σ-1)/σ`:
`∑ⱼ pⱼ^{1-σ} ≤ (∑ⱼ pⱼx̂ⱼ)^{1-σ} (∑ⱼ x̂ⱼ^r)^σ` (for `x̂ ≫ 0`). -/
theorem ces_holder_lt {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {p xh : Fin N → ℝ}
    (hp : ∀ j, 0 < p j) (hx : ∀ j, 0 < xh j) :
    ces_priceSum σ p ≤
      (∑ j, p j * xh j) ^ (1 - σ) * (∑ j, xh j ^ ((σ - 1) / σ)) ^ σ := by
  have h := ces_holder (sub_pos.2 hσ1) hσ0 (by ring) (fun j => (p j * xh j) ^ (1 - σ))
    (fun j => xh j ^ (σ - 1))
    (fun j => Real.rpow_nonneg (mul_nonneg (hp j).le (hx j).le) _)
    (fun j => Real.rpow_nonneg (hx j).le _)
  have e1 : ∀ j, (p j * xh j) ^ (1 - σ) * xh j ^ (σ - 1) = p j ^ (1 - σ) := by
    intro j
    rw [Real.mul_rpow (hp j).le (hx j).le, mul_assoc, ← Real.rpow_add (hx j)]
    simp
  have e2 : ∀ j, ((p j * xh j) ^ (1 - σ)) ^ (1 / (1 - σ)) = p j * xh j := by
    intro j
    rw [← Real.rpow_mul (mul_nonneg (hp j).le (hx j).le),
      mul_one_div_cancel (sub_pos.2 hσ1).ne', Real.rpow_one]
  have e3 : ∀ j, (xh j ^ (σ - 1)) ^ (1 / σ) = xh j ^ ((σ - 1) / σ) := by
    intro j
    rw [← Real.rpow_mul (hx j).le, mul_one_div]
  simp only [e1, e2, e3] at h
  exact h

theorem ces_priceSum_pos [NeZero N] {σ : ℝ} {p : Fin N → ℝ} (hp : ∀ j, 0 < p j) :
    0 < ces_priceSum σ p :=
  sum_pos (fun j _ => Real.rpow_pos_of_pos (hp j) _) univ_nonempty

theorem ces_indirect_eq {σ : ℝ} (hσ1 : σ ≠ 1) {ξ p : Fin N → ℝ} (hD : 0 < ces_priceSum σ p)
    (y : ℝ) : ces_indirect σ ξ p y = (y - p ⬝ᵥ ξ) * ces_priceSum σ p ^ (1 / (σ - 1)) := by
  rw [ces_indirect, div_eq_mul_inv, ← Real.rpow_neg hD.le]
  congr 2
  have : (1 : ℝ) - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ1)
  have : σ - 1 ≠ 0 := sub_ne_zero.2 hσ1
  field_simp
  ring

/-- Acemoglu, Example 5.1 and Exercise 5.6(1), MS pp. 185, 212. For `σ > 0`, `σ ≠ 1`, `p ≫ 0`
and `y > p · ξ`: the CES Stone-Geary demand satisfies `xⱼ > ξⱼ` and exhausts the budget, it
attains the utility (5.5), and every bundle with `x ≫ ξ` and `p · x ≤ y` has utility at most
(5.5). So (5.5) is the indirect utility function (on bundles with `x ≫ ξ`). -/
theorem exercise_5_6_1 [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) {ξ p : Fin N → ℝ}
    (hp : ∀ j, 0 < p j) {y : ℝ} (hy : p ⬝ᵥ ξ < y) :
    (∀ j, ξ j < ces_demand σ ξ p y j) ∧ p ⬝ᵥ ces_demand σ ξ p y = y ∧
      ces_utility σ ξ (ces_demand σ ξ p y) = ces_indirect σ ξ p y ∧
      ∀ x : Fin N → ℝ, (∀ j, ξ j < x j) → p ⬝ᵥ x ≤ y →
        ces_utility σ ξ x ≤ ces_indirect σ ξ p y := by
  set D := ces_priceSum σ p with hDdef
  have hD : 0 < D := ces_priceSum_pos hp
  have hDsum : ∑ i, p i ^ (1 - σ) = D := rfl
  set m := y - p ⬝ᵥ ξ with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set r := (σ - 1) / σ with hr
  have hσ1' : σ - 1 ≠ 0 := sub_ne_zero.2 hσ1
  have hr0 : r ≠ 0 := div_ne_zero hσ1' hσ0.ne'
  have hinv : σ / (σ - 1) = 1 / r := by rw [hr, one_div_div]
  rw [ces_indirect_eq hσ1 hD]
  have hxh : ∀ j, ces_demand σ ξ p y j - ξ j = p j ^ (-σ) * m / D := by
    intro j; simp only [ces_demand, hm, hDdef]; ring
  refine ⟨fun j => ?_, ?_, ?_, fun x hx hbud => ?_⟩
  · have := hxh j
    have hpos : 0 < p j ^ (-σ) * m / D := by
      have := Real.rpow_pos_of_pos (hp j) (-σ); positivity
    linarith
  · have hdem : ces_demand σ ξ p y = ξ + fun j => p j ^ (-σ) * m / D := rfl
    have hsplit : p ⬝ᵥ (fun j => p j ^ (-σ) * m / D) = (∑ j, p j ^ (1 - σ)) * m / D := by
      simp only [dotProduct, sum_mul, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [show (1 : ℝ) - σ = 1 + -σ by ring, Real.rpow_add (hp j), Real.rpow_one]
      ring
    rw [hdem, dotProduct_add, hsplit, hDsum]
    field_simp
    rw [hm]; ring
  · have hterm : ∀ j, (ces_demand σ ξ p y j - ξ j) ^ r = p j ^ (1 - σ) * (m / D) ^ r := by
      intro j
      rw [hxh j, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg (hp j).le _)
        (div_nonneg hm0.le hD.le), ← Real.rpow_mul (hp j).le]
      congr 2
      rw [hr]; field_simp; ring
    rw [ces_utility, hinv]
    simp only [← hr, hterm, ← sum_mul]
    rw [hDsum, Real.mul_rpow hD.le (Real.rpow_nonneg (div_nonneg hm0.le hD.le) _), one_div,
      Real.rpow_rpow_inv (div_nonneg hm0.le hD.le) hr0]
    have h1r : r⁻¹ = 1 / (σ - 1) + 1 := by rw [hr]; field_simp; ring
    rw [h1r, Real.rpow_add hD, Real.rpow_one, ← hDdef, ← hm]
    field_simp
  · set xh : Fin N → ℝ := fun j => x j - ξ j with hxhdef
    have hxh0 : ∀ j, 0 < xh j := fun j => sub_pos.2 (hx j)
    set A := ∑ j, p j * xh j with hA
    have hA0 : 0 < A := sum_pos (fun j _ => mul_pos (hp j) (hxh0 j)) univ_nonempty
    have hAm : A ≤ m := by
      have : A = p ⬝ᵥ x - p ⬝ᵥ ξ := by
        simp only [hA, hxhdef, dotProduct, mul_sub, sum_sub_distrib]
      rw [this, hm]; linarith
    set S := ∑ j, xh j ^ r with hS
    have hS0 : 0 < S := sum_pos (fun j _ => Real.rpow_pos_of_pos (hxh0 j) r) univ_nonempty
    have hkey : ces_utility σ ξ x ≤ A * D ^ (1 / (σ - 1)) := by
      rw [ces_utility, hinv]
      change S ^ (1 / r) ≤ A * D ^ (1 / (σ - 1))
      rcases lt_or_gt_of_ne hσ1 with hlt | hgt
      · -- `σ < 1`
        have hH := ces_holder_lt hσ0 hlt hp hxh0
        rw [← hDdef] at hH
        change D ≤ A ^ (1 - σ) * S ^ σ at hH
        have hAp : 0 < A ^ (1 - σ) := Real.rpow_pos_of_pos hA0 _
        have hlow : D / A ^ (1 - σ) ≤ S ^ σ := by rw [div_le_iff₀ hAp]; linarith
        have hexp : 1 / r = σ * (1 / (σ - 1)) := by rw [hr]; field_simp
        rw [hexp, Real.rpow_mul hS0.le]
        have hneg : 1 / (σ - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
          (by linarith)
        refine (Real.rpow_le_rpow_of_nonpos (div_pos hD hAp) hlow hneg).trans (le_of_eq ?_)
        rw [Real.div_rpow hD.le hAp.le, ← Real.rpow_mul hA0.le]
        have : (1 - σ) * (1 / (σ - 1)) = -1 := by field_simp; ring
        rw [this, Real.rpow_neg_one]
        field_simp
      · -- `σ > 1`
        have hH := ces_holder_gt hgt hp (fun j => (hxh0 j).le)
        rw [← hDdef] at hH
        change S ≤ A ^ r * D ^ (1 - r) at hH
        have hr0' : 0 < r := div_pos (by linarith) hσ0
        refine (Real.rpow_le_rpow hS0.le hH (by positivity)).trans (le_of_eq ?_)
        rw [Real.mul_rpow (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg hD.le _),
          ← Real.rpow_mul hA0.le, ← Real.rpow_mul hD.le, mul_one_div_cancel hr0,
          Real.rpow_one]
        congr 2
        rw [hr]; field_simp; ring
    exact hkey.trans (mul_le_mul_of_nonneg_right hAm (Real.rpow_nonneg hD.le _))

/-- Acemoglu, (5.5), MS p. 185: the CES indirect utility is homogeneous of degree zero in
`(p, y)`. -/
theorem ces_indirect_homogeneous {σ : ℝ} (hσ1 : σ ≠ 1) {ξ p : Fin N → ℝ} (hp : ∀ j, 0 < p j)
    (y : ℝ) {t : ℝ} (ht : 0 < t) : ces_indirect σ ξ (t • p) (t * y) = ces_indirect σ ξ p y := by
  have hD : ces_priceSum σ (t • p) = t ^ (1 - σ) * ces_priceSum σ p := by
    simp only [ces_priceSum, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => Real.mul_rpow ht.le (hp j).le
  have h1 : (1 : ℝ) - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ1)
  have hD0 : 0 ≤ ces_priceSum σ p := sum_nonneg fun j _ => Real.rpow_nonneg (hp j).le _
  rw [ces_indirect, ces_indirect, hD, Real.mul_rpow (Real.rpow_nonneg ht.le _) hD0,
    ← Real.rpow_mul ht.le,
    mul_one_div_cancel h1, Real.rpow_one, smul_dotProduct, smul_eq_mul, ← mul_sub,
    mul_div_mul_left _ _ ht.ne']

/-- Acemoglu, Example 5.1, MS p. 185: the indirect utility (5.5) has the Gorman form
`vⁱ(p, yⁱ) = aⁱ(p) + b(p) yⁱ` with `aⁱ(p) = -p · ξⁱ/P(p)` and the common `b(p) = 1/P(p)`,
`P(p) = (∑ⱼ pⱼ^{1-σ})^{1/(1-σ)}`; summing over households gives the representative indirect
utility `v(p, y)` with `ξ = ∑ᵢ ξⁱ` and `y = ∑ᵢ yⁱ`. -/
theorem example_5_1_gorman {I : Type*} [Fintype I] (σ : ℝ) (ξ : I → Fin N → ℝ)
    (p : Fin N → ℝ) (y : I → ℝ) :
    (∀ i w, ces_indirect σ (ξ i) p w = -(p ⬝ᵥ ξ i) / ces_priceSum σ p ^ (1 / (1 - σ)) +
      (1 / ces_priceSum σ p ^ (1 / (1 - σ))) * w) ∧
    ∑ i, ces_indirect σ (ξ i) p (y i) = ces_indirect σ (∑ i, ξ i) p (∑ i, y i) := by
  refine ⟨fun i w => by rw [ces_indirect]; ring, ?_⟩
  simp only [ces_indirect, ← sum_div, dotProduct_sum, sum_sub_distrib]

/-- Acemoglu, Exercise 5.6(2), MS p. 213: maximising the representative utility (5.6), the CES
Stone-Geary utility with `ξ = ∑ᵢ ξⁱ`, subject to `p · x ≤ y = ∑ᵢ yⁱ` gives the indirect utility
`∑ᵢ vⁱ(p, yⁱ)`, the sum of the households' indirect utilities (5.5). -/
theorem exercise_5_6_2 [NeZero N] {I : Type*} [Fintype I] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (ξ : I → Fin N → ℝ) {p : Fin N → ℝ} (hp : ∀ j, 0 < p j) (y : I → ℝ)
    (hy : p ⬝ᵥ ∑ i, ξ i < ∑ i, y i) :
    ces_utility σ (∑ i, ξ i) (ces_demand σ (∑ i, ξ i) p (∑ i, y i)) =
        ∑ i, ces_indirect σ (ξ i) p (y i) ∧
      ∀ x : Fin N → ℝ, (∀ j, (∑ i, ξ i) j < x j) → p ⬝ᵥ x ≤ ∑ i, y i →
        ces_utility σ (∑ i, ξ i) x ≤ ∑ i, ces_indirect σ (ξ i) p (y i) := by
  obtain ⟨-, -, hval, hbound⟩ := exercise_5_6_1 hσ0 hσ1 hp hy
  rw [(example_5_1_gorman σ ξ p y).2]
  exact ⟨hval, hbound⟩

/-- Acemoglu, Exercise 5.6(3), MS p. 213: `Ũ(x) = ∑ⱼ (xⱼ - ξⱼ)^{(σ-1)/σ}` (no outer power). -/
noncomputable def ces_utilityNoPower (σ : ℝ) (ξ x : Fin N → ℝ) : ℝ :=
  ∑ j, (x j - ξ j) ^ ((σ - 1) / σ)

/-- Acemoglu, Exercise 5.6(3), MS p. 213, for `σ > 1`: with `Ũ = ∑ⱼ (xⱼ - ξⱼ)^r`,
`r = (σ-1)/σ`, (a) the demand attains `ṽ = v^r` and no affordable `x ≫ ξ` does better, so
`ṽ(p, y) = v(p, y)^r` is the indirect utility; (b) `ṽ` is homogeneous of degree zero; (c) `ṽ` is
not of the Gorman form `A(p) + B(p) y`; (d) its monotone transformation `ṽ^{1/r} = v` is. -/
theorem exercise_5_6_3 [NeZero N] {σ : ℝ} (hσ : 1 < σ) {ξ p : Fin N → ℝ} (hp : ∀ j, 0 < p j) :
    (∀ y, p ⬝ᵥ ξ < y →
      ces_utilityNoPower σ ξ (ces_demand σ ξ p y) = ces_indirect σ ξ p y ^ ((σ - 1) / σ) ∧
      ∀ x : Fin N → ℝ, (∀ j, ξ j < x j) → p ⬝ᵥ x ≤ y →
        ces_utilityNoPower σ ξ x ≤ ces_indirect σ ξ p y ^ ((σ - 1) / σ)) ∧
    (∀ y t, 0 < t → ces_indirect σ ξ (t • p) (t * y) ^ ((σ - 1) / σ) =
      ces_indirect σ ξ p y ^ ((σ - 1) / σ)) ∧
    (¬ ∃ A B : ℝ, ∀ y, p ⬝ᵥ ξ < y → ces_indirect σ ξ p y ^ ((σ - 1) / σ) = A + B * y) ∧
    (∀ y, p ⬝ᵥ ξ < y → (ces_indirect σ ξ p y ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)) =
      ces_indirect σ ξ p y) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ ≠ 1 := by linarith
  set r := (σ - 1) / σ with hr
  have hr0 : 0 < r := div_pos (by linarith) hσ0
  have hr1 : r < 1 := by rw [hr, div_lt_one hσ0]; linarith
  have hinv : σ / (σ - 1) = r⁻¹ := by rw [hr, inv_div]
  have hD := ces_priceSum_pos (σ := σ) hp
  have hPpos : 0 < ces_priceSum σ p ^ (1 / (1 - σ)) := Real.rpow_pos_of_pos hD _
  have hv0 : ∀ y, p ⬝ᵥ ξ < y → 0 < ces_indirect σ ξ p y := fun y hy =>
    div_pos (by linarith) hPpos
  -- `Ũ = U^r`
  have hUt : ∀ x : Fin N → ℝ, (∀ j, ξ j < x j) →
      ces_utilityNoPower σ ξ x = ces_utility σ ξ x ^ r := by
    intro x hx
    rw [ces_utility, hinv, ← hr, Real.rpow_inv_rpow (sum_nonneg fun j _ =>
      Real.rpow_nonneg (sub_pos.2 (hx j)).le _) hr0.ne', ces_utilityNoPower]
  refine ⟨fun y hy => ?_, fun y t ht => by rw [ces_indirect_homogeneous hσ1 hp y ht], ?_,
    fun y hy => by rw [hinv, Real.rpow_rpow_inv (hv0 y hy).le hr0.ne']⟩
  · obtain ⟨hdem, -, hval, hbound⟩ := exercise_5_6_1 hσ0 hσ1 hp hy
    refine ⟨by rw [hUt _ hdem, hval], fun x hx hbud => ?_⟩
    rw [hUt x hx]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun j _ =>
      Real.rpow_nonneg (sub_pos.2 (hx j)).le _) _) (hbound x hx hbud) hr0.le
  · rintro ⟨A, B, hAB⟩
    set c := p ⬝ᵥ ξ
    set P := ces_priceSum σ p ^ (1 / (1 - σ))
    have hval : ∀ k : ℝ, 0 < k → ces_indirect σ ξ p (c + k) ^ r = k ^ r / P ^ r := by
      intro k hk
      rw [ces_indirect, add_sub_cancel_left, Real.div_rpow hk.le hPpos.le]
    have h1 := hAB (c + 1) (by linarith)
    have h2 := hAB (c + 2) (by linarith)
    have h3 := hAB (c + 3) (by linarith)
    rw [hval 1 one_pos] at h1
    rw [hval 2 two_pos] at h2
    rw [hval 3 (by norm_num)] at h3
    have hconc := (Real.strictConcaveOn_rpow hr0 hr1).2 (Set.mem_Ici.2 zero_le_one)
      (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 3)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    norm_num at hconc
    have hPr : 0 < P ^ r := Real.rpow_pos_of_pos hPpos r
    have e : (1 : ℝ) ^ r / P ^ r + (3 : ℝ) ^ r / P ^ r = 2 * ((2 : ℝ) ^ r / P ^ r) := by
      rw [h1, h2, h3]; ring
    rw [Real.one_rpow] at e
    field_simp at e
    linarith

end CESGorman

end Acemoglu.Foundations
