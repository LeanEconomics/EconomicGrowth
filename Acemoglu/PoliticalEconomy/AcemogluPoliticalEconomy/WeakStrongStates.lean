/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.PowerProducts

/-!
# The provision of public goods: weak versus strong states (Acemoglu, §22.8)

Acemoglu, *Introduction to Modern Economic Growth*, §22.8, MS pp. 1001–1007 (based on Acemoglu,
2005), and Exercise 22.36. Yeoman citizens produce `Y_i = (1/α) K_i^α A^{1−α}` (22.56); the elite
tax output at `τ ≤ τ̄` after investment (holdup timing) and buy next period's public good
`A(t+1) = [α φ G(t)/(1−α)]^{1/φ}` (22.58), `φ > 1`. Parameters: `α ∈ (0, 1)`, `β ∈ (0, 1)`,
`φ > 1`; `e = α/(1−α)`.

* `equation_22_58`: `G = ((1−α)/(αφ)) A^φ` inverts (22.58) (`stateCapacity_G`).
* `equation_22_59`: first-best public good `A^fb = β^{1/((φ−1)(1−α))}` is the unique maximiser
  of the surplus `β^{1/(1−α)} ((1−α)/α) A − G(A)`; `equation_22_59_k`, `equation_22_59_Y`: the
  first-best capital `k^fb` and output `Y^fb`; `stateCapacity_netReturn`: the surplus per unit
  of `A` when citizens invest optimally.
* `equation_22_60`: the unique MPE tax is `τ̄` (revenue `τ Y` up to `τ̄`, zero above).
* `equation_22_61`: the citizens' unique investment `k = (β(1−τ̄))^{1/(1−α)} A`;
  `stateCapacity_output_eq`: the implied output; `equation_22_62`: tax revenue `T(A)`.
* `equation_22_63`, `equation_22_66`, `equation_22_67`: the affine value
  `V^e(A) = T'(A) A + D` solves the elite's Bellman equation (22.63), the optimal public good is
  `A[τ̄]` of (22.66), uniquely, and `V^e` has the closed form (22.67);
  `equation_22_64_65`: the first-order condition (22.64) with the envelope value (22.65).
  `stateCapacity_bellman_unique`: (22.63) has no other solution.
* `proposition_22_24` (= `exercise_22_36_1`): the unique MPE; `equation_22_68`: output `Y[τ̄]`.
* `stateCapacity_Y_eq`, `stateCapacity_elite_eq`, `stateCapacity_citizen_eq`: steady-state output,
  elite payoff and citizen payoff are positive multiples of `τ̄^a (1−τ̄)^b`.
* `equation_22_69` (= `exercise_22_36_2`): output is maximised uniquely at
  `τ̄* = (1−α)/(1−α+αφ)`; `proposition_22_25` (= `exercise_22_36_3`): `τ̄^e = 1 − α`,
  `τ̄^c = (1−α)/φ`, `0 < τ̄^c < τ̄* < τ̄^e < 1`, and every maximiser `τ̄^wm` of the equally
  weighted sum of elite and citizen payoffs (one exists) satisfies `τ̄^c < τ̄^wm < τ̄^e`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section Model

/-- Government spending needed for public good `A`: the inverse of (22.58). -/
noncomputable def stateCapacity_G (α φ A : ℝ) : ℝ := (1 - α) / (α * φ) * A ^ φ

/-- Acemoglu, (22.58), MS p. 1002: `A = [αφ G/(1−α)]^{1/φ}` exactly when `G = ((1−α)/(αφ)) A^φ`
(for `A ≥ 0`). -/
theorem equation_22_58 {α φ A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) (hA : 0 ≤ A) :
    (α * φ / (1 - α) * stateCapacity_G α φ A) ^ (1 / φ) = A := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  unfold stateCapacity_G
  have : α * φ / (1 - α) * ((1 - α) / (α * φ) * A ^ φ) = A ^ φ := by
    field_simp
  rw [this, one_div, Real.rpow_rpow_inv hA hφ0]

/-- The first-best public good (22.59). -/
noncomputable def stateCapacity_Afb (α β φ : ℝ) : ℝ := β ^ (1 / ((φ - 1) * (1 - α)))

/-- The net return per unit of public good when citizens invest optimally without taxes:
investing `k = β^{1/(1−α)} A` at `t` returns `β Y = β (1/α) β^{α/(1−α)} A` at `t+1`, a net
`β^{1/(1−α)} ((1−α)/α) A`. -/
theorem stateCapacity_netReturn {α β A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    -(β ^ (1 / (1 - α)) * A) + β * (1 / α * β ^ (α / (1 - α)) * A) =
      β ^ (1 / (1 - α)) * ((1 - α) / α) * A := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  rw [e3]; field_simp; ring

/-- Acemoglu, (22.59), MS p. 1003: the first-best public good `A^fb = β^{1/((φ−1)(1−α))}` is the
unique maximiser over `A ≥ 0` of the surplus `β^{1/(1−α)} ((1−α)/α) A − G(A)`. -/
theorem equation_22_59 {α β φ A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hA : 0 ≤ A) (hne : A ≠ stateCapacity_Afb α β φ) :
    β ^ (1 / (1 - α)) * ((1 - α) / α) * A - stateCapacity_G α φ A <
      β ^ (1 / (1 - α)) * ((1 - α) / α) * stateCapacity_Afb α β φ -
        stateCapacity_G α φ (stateCapacity_Afb α β φ) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  have hc : 0 < β ^ (1 / (1 - α)) * ((1 - α) / α) := by positivity
  have hd : 0 < (1 - α) / (α * φ) := by positivity
  have hAs : (β ^ (1 / (1 - α)) * ((1 - α) / α) / ((1 - α) / (α * φ) * φ)) ^ (1 / (φ - 1)) =
      stateCapacity_Afb α β φ := by
    have : β ^ (1 / (1 - α)) * ((1 - α) / α) / ((1 - α) / (α * φ) * φ) = β ^ (1 / (1 - α)) := by
      field_simp
    rw [this, ← Real.rpow_mul hβ.le, stateCapacity_Afb]
    congr 1; field_simp
  have := commitment_linPow_max hφ hc hd hA (by rw [hAs]; exact hne)
  rw [hAs] at this
  unfold stateCapacity_G
  linarith

/-- Acemoglu, (22.59), MS p. 1003: first-best capital
`k^fb = β^{1/(1−α)} A^fb = β^{φ/((φ−1)(1−α))}`. -/
theorem equation_22_59_k {α β φ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) :
    β ^ (1 / (1 - α)) * stateCapacity_Afb α β φ = β ^ (φ / ((φ - 1) * (1 - α))) := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  rw [stateCapacity_Afb, ← Real.rpow_add hβ]
  congr 1; field_simp; ring

/-- Acemoglu, (22.59), MS p. 1003: first-best output
`Y^fb = (1/α) (k^fb)^α (A^fb)^{1−α} = (1/α) β^{(φα+1−α)/((φ−1)(1−α))}`. -/
theorem equation_22_59_Y {α β φ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) :
    1 / α * (β ^ (φ / ((φ - 1) * (1 - α)))) ^ α * (stateCapacity_Afb α β φ) ^ (1 - α) =
      1 / α * β ^ ((φ * α + 1 - α) / ((φ - 1) * (1 - α))) := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  rw [stateCapacity_Afb, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le, mul_assoc,
    ← Real.rpow_add hβ]
  congr 2; field_simp; ring

/-- Tax revenue when the elite announce `τ` and the state's strength is `τ̄`: producers move to
the informal sector above `τ̄`. -/
noncomputable def stateCapacity_revenue (τbar Y τ : ℝ) : ℝ := if τ ≤ τbar then τ * Y else 0

/-- Acemoglu, (22.60), MS p. 1003: with investment sunk and output `Y > 0`, the unique
revenue-maximising tax is `τ̄` (for `τ̄ > 0`). -/
theorem equation_22_60 {τbar Y τ : ℝ} (hY : 0 < Y) (hτb : 0 < τbar)
    (hne : τ ≠ τbar) : stateCapacity_revenue τbar Y τ < stateCapacity_revenue τbar Y τbar := by
  unfold stateCapacity_revenue
  simp only [le_refl, ite_true]
  split_ifs with h
  · exact mul_lt_mul_of_pos_right (lt_of_le_of_ne h hne) hY
  · positivity

/-- The citizens' investment (22.61). -/
noncomputable def stateCapacity_k (α β τbar A : ℝ) : ℝ := (β * (1 - τbar)) ^ (1 / (1 - α)) * A

/-- Acemoglu, (22.61), MS p. 1003: given the anticipated tax `τ̄ < 1` and public good `A > 0`,
`k = (β(1−τ̄))^{1/(1−α)} A` is the unique maximiser over `k ≥ 0` of
`−k + β (1−τ̄) (1/α) k^α A^{1−α}`. -/
theorem equation_22_61 {α β τbar A k : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ1 : τbar < 1) (hA : 0 < A) (hk : 0 ≤ k) (hne : k ≠ stateCapacity_k α β τbar A) :
    -k + β * (1 - τbar) * (1 / α * k ^ α * A ^ (1 - α)) <
      -stateCapacity_k α β τbar A +
        β * (1 - τbar) * (1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α)) := by
  have hα' : 0 < 1 - α := by linarith
  have h1 : 0 < 1 - τbar := by linarith
  have hc : 0 < β * (1 - τbar) * A ^ (1 - α) / α := by positivity
  have hks : (β * (1 - τbar) * A ^ (1 - α) / α * α) ^ (1 / (1 - α)) =
      stateCapacity_k α β τbar A := by
    have : β * (1 - τbar) * A ^ (1 - α) / α * α = (β * (1 - τbar)) * A ^ (1 - α) := by
      field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
      show (1 - α) * (1 / (1 - α)) = 1 by field_simp, Real.rpow_one, stateCapacity_k]
  have := commitment_invest_max hα hα1 hc hk (by rw [hks]; exact hne)
  rw [hks] at this
  have e : ∀ x : ℝ, β * (1 - τbar) * A ^ (1 - α) / α * x ^ α - x =
      -x + β * (1 - τbar) * (1 / α * x ^ α * A ^ (1 - α)) := fun x => by ring
  rw [e, e] at this
  exact this

/-- Output when citizens invest (22.61): `Y = (1/α) k^α A^{1−α} = (1/α) (β(1−τ̄))^{α/(1−α)} A`. -/
theorem stateCapacity_output_eq {α β τbar A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ1 : τbar ≤ 1)
    (hA : 0 ≤ A) :
    1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α) =
      1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * A := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hb : 0 ≤ β * (1 - τbar) := mul_nonneg hβ.le (by linarith)
  unfold stateCapacity_k
  rw [Real.mul_rpow (by positivity) hA, ← Real.rpow_mul hb]
  have hA1 : A ^ α * A ^ (1 - α) = A := by
    rcases hA.lt_or_eq with h | h
    · rw [← Real.rpow_add h]; simp
    · subst h; rw [Real.zero_rpow hα.ne', zero_mul]
  rw [show 1 / (1 - α) * α = α / (1 - α) by field_simp]
  calc 1 / α * ((β * (1 - τbar)) ^ (α / (1 - α)) * A ^ α) * A ^ (1 - α)
      = 1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * (A ^ α * A ^ (1 - α)) := by ring
    _ = _ := by rw [hA1]

/-- The marginal tax revenue from public goods, `T'(A) = (β(1−τ̄))^{α/(1−α)} τ̄ / α`. -/
noncomputable def stateCapacity_c (α β τbar : ℝ) : ℝ := (β * (1 - τbar)) ^ (α / (1 - α)) * τbar / α

/-- Acemoglu, (22.62), MS p. 1004: tax revenue `T(A) = τ̄ Y = (β(1−τ̄))^{α/(1−α)} τ̄ A / α`. -/
theorem equation_22_62 {α β τbar A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ1 : τbar ≤ 1) (hA : 0 ≤ A) :
    τbar * (1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α)) =
      stateCapacity_c α β τbar * A := by
  rw [stateCapacity_output_eq hα hα1 hβ hτ1 hA, stateCapacity_c]; ring

/-- The MPE public good (22.66):
`A[τ̄] = (β^{1/(1−α)} (1−α)^{−1} (1−τ̄)^{α/(1−α)} τ̄)^{1/(φ−1)}`. -/
noncomputable def stateCapacity_Abar (α β φ τbar : ℝ) : ℝ :=
  (β ^ (1 / (1 - α)) / (1 - α) * ((1 - τbar) ^ (α / (1 - α)) * τbar)) ^ (1 / (φ - 1))

/-- The constant of the elite's value function. -/
noncomputable def stateCapacity_D (α β φ τbar : ℝ) : ℝ :=
  β * stateCapacity_c α β τbar * stateCapacity_Abar α β φ τbar * (1 - 1 / φ) / (1 - β)

/-- The elite's value function: `V^e(A) = T'(A) A + D`. -/
noncomputable def stateCapacity_Ve (α β φ τbar A : ℝ) : ℝ :=
  stateCapacity_c α β τbar * A + stateCapacity_D α β φ τbar

theorem stateCapacity_Abar_eq {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hφ : 1 < φ) (hτ1 : τbar ≤ 1) :
    (β * stateCapacity_c α β τbar / ((1 - α) / (α * φ) * φ)) ^ (1 / (φ - 1)) =
      stateCapacity_Abar α β φ τbar := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  unfold stateCapacity_c stateCapacity_Abar
  congr 1
  rw [Real.mul_rpow hβ.le (by linarith), e3]
  field_simp

/-- Acemoglu, (22.63) and (22.66), MS p. 1004: with `V^e(A) = T'(A) A + D`, for every state `A`
and every choice `A' ≥ 0` the right-hand side of (22.63),
`T(A) − G(A') + β V^e(A')`, is at most `V^e(A)`, with equality exactly at `A' = A[τ̄]`
(for `0 < τ̄ < 1`). So `V^e` solves the Bellman equation and `A[τ̄]` is the unique optimal
public good. -/
theorem equation_22_63 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) (A A' : ℝ) (hA' : 0 ≤ A') :
    (stateCapacity_c α β τbar * A - stateCapacity_G α φ A' + β * stateCapacity_Ve α β φ τbar A'
        ≤ stateCapacity_Ve α β φ τbar A) ∧
    (stateCapacity_c α β τbar * A - stateCapacity_G α φ (stateCapacity_Abar α β φ τbar) +
        β * stateCapacity_Ve α β φ τbar (stateCapacity_Abar α β φ τbar) =
      stateCapacity_Ve α β φ τbar A) ∧
    (A' ≠ stateCapacity_Abar α β φ τbar →
      stateCapacity_c α β τbar * A - stateCapacity_G α φ A' + β * stateCapacity_Ve α β φ τbar A'
        < stateCapacity_Ve α β φ τbar A) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  have h1 : 0 < 1 - τbar := by linarith
  have hc : 0 < stateCapacity_c α β τbar := by unfold stateCapacity_c; positivity
  have hβc : 0 < β * stateCapacity_c α β τbar := mul_pos hβ hc
  have hd : 0 < (1 - α) / (α * φ) := by positivity
  have hAb := stateCapacity_Abar_eq hα hα1 hβ hφ hτ1.le
  set Ab := stateCapacity_Abar α β φ τbar
  have hAb0 : 0 < Ab := by
    rw [← hAb]; apply Real.rpow_pos_of_pos; positivity
  have hfoc : (1 - α) / (α * φ) * φ * Ab ^ (φ - 1) = β * stateCapacity_c α β τbar := by
    rw [← hAb, ← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel (by linarith : (φ - 1) ≠ 0), Real.rpow_one]
    field_simp
  have hAphi : Ab ^ φ = Ab * Ab ^ (φ - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hAb0.ne']; ring_nf
  -- value of the maximisation
  have hmax : β * stateCapacity_c α β τbar * Ab - (1 - α) / (α * φ) * Ab ^ φ =
      β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ) := by
    rw [hAphi]
    have : (1 - α) / (α * φ) * (Ab * Ab ^ (φ - 1)) = Ab * (β * stateCapacity_c α β τbar) / φ := by
      rw [← hfoc]; field_simp
    rw [this]; field_simp
  have hβ' : (1 - β) ≠ 0 := by linarith
  have hD : stateCapacity_D α β φ τbar * (1 - β) = β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ)
      := by simp only [Ab, stateCapacity_D]; field_simp
  have key : ∀ x : ℝ, stateCapacity_c α β τbar * A - stateCapacity_G α φ x +
      β * stateCapacity_Ve α β φ τbar x - stateCapacity_Ve α β φ τbar A =
      (β * stateCapacity_c α β τbar * x - (1 - α) / (α * φ) * x ^ φ) -
        β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ) := by
    intro x
    unfold stateCapacity_Ve stateCapacity_G
    have : β * stateCapacity_D α β φ τbar - stateCapacity_D α β φ τbar =
        -(β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ)) := by linarith
    linarith
  have hle := commitment_linPow_max_le hφ hβc hd hA'
  rw [hAb] at hle
  refine ⟨?_, ?_, fun hne => ?_⟩
  · have := key A'; linarith
  · have := key Ab; linarith
  · have hlt := commitment_linPow_max hφ hβc hd hA' (by rw [hAb]; exact hne)
    rw [hAb] at hlt
    have := key A'; linarith

/-- Acemoglu, (22.64)–(22.65), MS p. 1004: the first-order condition
`((1−α)/α) A(t+1)^{φ−1} = β (V^e)'(A(t+1))` with the envelope value `(V^e)' = T'(A)` holds at
`A[τ̄]`, and `V^e` has derivative `T'(A)` everywhere. -/
theorem equation_22_64_65 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 < τbar) (hτ1 : τbar < 1) :
    (1 - α) / α * stateCapacity_Abar α β φ τbar ^ (φ - 1) = β * stateCapacity_c α β τbar ∧
    ∀ A, HasDerivAt (stateCapacity_Ve α β φ τbar) (stateCapacity_c α β τbar) A := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  have h1 : 0 < 1 - τbar := by linarith
  have hc : 0 < stateCapacity_c α β τbar := by unfold stateCapacity_c; positivity
  have hAb := stateCapacity_Abar_eq hα hα1 hβ hφ hτ1.le
  refine ⟨?_, fun A => ?_⟩
  · rw [← hAb, ← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel (by linarith : (φ - 1) ≠ 0), Real.rpow_one]
    field_simp
  · unfold stateCapacity_Ve
    simpa using ((hasDerivAt_id A).const_mul (stateCapacity_c α β τbar)).add_const
      (stateCapacity_D α β φ τbar)

/-- Acemoglu, (22.66), MS p. 1004: `A[τ̄]` is the unique optimal public good. -/
theorem equation_22_66 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) {A A' : ℝ} (hA' : 0 ≤ A')
    (hopt : stateCapacity_c α β τbar * A - stateCapacity_G α φ A' +
      β * stateCapacity_Ve α β φ τbar A' = stateCapacity_Ve α β φ τbar A) :
    A' = stateCapacity_Abar α β φ τbar := by
  by_contra hne
  have := (equation_22_63 hα hα1 hβ hβ1 hφ hτ0 hτ1 A A' hA').2.2 hne
  linarith

/-- Acemoglu, (22.67), MS p. 1004: the closed form of the elite's value,
`V^e(A) = (β(1−τ̄))^{α/(1−α)} τ̄ A / α +
  β^{1/(1−α)} (φ−1) (1−τ̄)^{α/(1−α)} τ̄ A[τ̄] / ((1−β) φ α)`. -/
theorem equation_22_67 {α β φ τbar A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 1 < φ) (hτ1 : τbar ≤ 1) :
    stateCapacity_Ve α β φ τbar A = (β * (1 - τbar)) ^ (α / (1 - α)) * τbar * A / α +
      β ^ (1 / (1 - α)) * (φ - 1) * (1 - τbar) ^ (α / (1 - α)) * τbar /
        ((1 - β) * φ * α) * stateCapacity_Abar α β φ τbar := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  have hβ' : (1 - β) ≠ 0 := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  unfold stateCapacity_Ve stateCapacity_D stateCapacity_c
  rw [Real.mul_rpow hβ.le (by linarith), e3]
  field_simp

/-- Uniqueness of the elite's value: any `V` such that for every `A ≥ 0`, `V A` is the
greatest value of `T'(A) A − G(A') + β V(A')` over `A' ≥ 0`, equals `V^e` on `A ≥ 0`. (The
maximisation does not depend on the state, so `V − T` is a constant, which the Bellman
equation pins down.) -/
theorem stateCapacity_bellman_unique {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) {V : ℝ → ℝ}
    (hV : ∀ A, 0 ≤ A → IsGreatest ((fun A' => stateCapacity_c α β τbar * A -
      stateCapacity_G α φ A' + β * V A') '' Ici 0) (V A)) :
    ∀ A, 0 ≤ A → V A = stateCapacity_Ve α β φ τbar A := by
  set c := stateCapacity_c α β τbar
  -- `s` is the common value of `V A − c A`
  have hshift : ∀ A, 0 ≤ A → V A - c * A = V 0 := by
    intro A hA
    have h0 := hV 0 le_rfl
    have hA' := hV A hA
    apply le_antisymm
    · obtain ⟨x, hx, hxe⟩ := hA'.1
      have := h0.2 ⟨x, hx, rfl⟩
      simp only at hxe this
      linarith
    · obtain ⟨x, hx, hxe⟩ := h0.1
      have := hA'.2 ⟨x, hx, rfl⟩
      simp only at hxe this
      linarith
  have hVform : ∀ A, 0 ≤ A → V A = c * A + V 0 := fun A hA => by linarith [hshift A hA]
  -- the Bellman equation at the optimum
  have hall := equation_22_63 hα hα1 hβ hβ1 hφ hτ0 hτ1 0
  have hAb0 : 0 ≤ stateCapacity_Abar α β φ τbar := by
    unfold stateCapacity_Abar
    apply Real.rpow_nonneg
    have : 0 ≤ 1 - τbar := by linarith
    have : 0 < 1 - α := by linarith
    positivity
  have h0 := hV 0 le_rfl
  have hup : V 0 ≤ stateCapacity_D α β φ τbar := by
    obtain ⟨x, hx, hxe⟩ := h0.1
    have hxe' : c * 0 - stateCapacity_G α φ x + β * (c * x + V 0) = V 0 := by
      rw [← hVform x hx]; exact hxe
    have := (hall x hx).1
    unfold stateCapacity_Ve at this
    nlinarith
  have hlow : stateCapacity_D α β φ τbar ≤ V 0 := by
    have hmem := h0.2 ⟨_, hAb0, rfl⟩
    simp only at hmem
    rw [hVform _ hAb0] at hmem
    have := (hall _ hAb0).2.1
    unfold stateCapacity_Ve at this
    nlinarith
  intro A hA
  rw [hVform A hA, le_antisymm hup hlow]
  rfl

/-- Acemoglu, Proposition 22.24, MS p. 1005 (Exercise 22.36(1)): in the economy of §22.8 with
`0 < τ̄ < 1` there is a unique MPE: (1) the tax is `τ̄` (unique best response to any sunk output
`Y > 0`); (2) each citizen invests `k = (β(1−τ̄))^{1/(1−α)} A`, uniquely; (3) the elite's value is
`V^e` (the unique solution of (22.63)) and their unique public good choice is `A[τ̄]`; (4)
output for `t > 0` is `Y[τ̄] = (1/α) (β(1−τ̄))^{α/(1−α)} A[τ̄]` (22.68). -/
theorem proposition_22_24 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) :
    (∀ Y τ, 0 < Y → τ ≠ τbar →
      stateCapacity_revenue τbar Y τ < stateCapacity_revenue τbar Y τbar) ∧
    (∀ A k, 0 < A → 0 ≤ k → k ≠ stateCapacity_k α β τbar A →
      -k + β * (1 - τbar) * (1 / α * k ^ α * A ^ (1 - α)) <
        -stateCapacity_k α β τbar A +
          β * (1 - τbar) * (1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α))) ∧
    (∀ V : ℝ → ℝ, (∀ A, 0 ≤ A → IsGreatest ((fun A' => stateCapacity_c α β τbar * A -
      stateCapacity_G α φ A' + β * V A') '' Ici 0) (V A)) →
        ∀ A, 0 ≤ A → V A = stateCapacity_Ve α β φ τbar A) ∧
    (∀ A A', 0 ≤ A' → stateCapacity_c α β τbar * A - stateCapacity_G α φ A' +
      β * stateCapacity_Ve α β φ τbar A' = stateCapacity_Ve α β φ τbar A →
        A' = stateCapacity_Abar α β φ τbar) ∧
    1 / α * stateCapacity_k α β τbar (stateCapacity_Abar α β φ τbar) ^ α *
        (stateCapacity_Abar α β φ τbar) ^ (1 - α) =
      1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * stateCapacity_Abar α β φ τbar := by
  have hAb0 : 0 ≤ stateCapacity_Abar α β φ τbar := by
    unfold stateCapacity_Abar
    apply Real.rpow_nonneg
    have : 0 ≤ 1 - τbar := by linarith
    have : 0 < 1 - α := by linarith
    positivity
  exact ⟨fun Y τ hY hne => equation_22_60 hY hτ0 hne,
    fun A k hA hk hne => equation_22_61 hα hα1 hβ hτ1 hA hk hne,
    fun V hV => stateCapacity_bellman_unique hα hα1 hβ hβ1 hφ hτ0 hτ1 hV,
    fun A A' hA' hopt => equation_22_66 hα hα1 hβ hβ1 hφ hτ0 hτ1 hA' hopt,
    stateCapacity_output_eq hα hα1 hβ hτ1.le hAb0⟩

/-- Acemoglu, Exercise 22.36(1), MS p. 1021: prove Proposition 22.24 (the unique optimal public
good and the unique value function). -/
theorem exercise_22_36_1 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) {A A' : ℝ} (hA' : 0 ≤ A')
    (hopt : stateCapacity_c α β τbar * A - stateCapacity_G α φ A' +
      β * stateCapacity_Ve α β φ τbar A' = stateCapacity_Ve α β φ τbar A) :
    A' = stateCapacity_Abar α β φ τbar :=
  (proposition_22_24 hα hα1 hβ hβ1 hφ hτ0 hτ1).2.2.2.1 A A' hA' hopt

/-- Steady-state output `Y[τ̄]` of (22.68). -/
noncomputable def stateCapacity_Y (α β φ τbar : ℝ) : ℝ :=
  1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * stateCapacity_Abar α β φ τbar

/-- Acemoglu, (22.68), MS p. 1005: output in the MPE for `t > 0`. -/
theorem equation_22_68 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ0 : 0 ≤ τbar)
    (hτ1 : τbar ≤ 1) :
    1 / α * stateCapacity_k α β τbar (stateCapacity_Abar α β φ τbar) ^ α *
        (stateCapacity_Abar α β φ τbar) ^ (1 - α) = stateCapacity_Y α β φ τbar := by
  have hAb0 : 0 ≤ stateCapacity_Abar α β φ τbar := by
    unfold stateCapacity_Abar
    apply Real.rpow_nonneg
    have : 0 ≤ 1 - τbar := by linarith
    have : 0 < 1 - α := by linarith
    positivity
  rw [stateCapacity_output_eq hα hα1 hβ hτ1 hAb0]; rfl

/-- The elite's steady-state per-period payoff `τ̄ Y[τ̄] − G(A[τ̄])`. -/
noncomputable def stateCapacity_eliteSS (α β φ τbar : ℝ) : ℝ :=
  τbar * stateCapacity_Y α β φ τbar - stateCapacity_G α φ (stateCapacity_Abar α β φ τbar)

/-- The citizens' steady-state per-period payoff `(1 − τ̄) Y[τ̄] − k`. -/
noncomputable def stateCapacity_citizenSS (α β φ τbar : ℝ) : ℝ :=
  (1 - τbar) * stateCapacity_Y α β φ τbar - stateCapacity_k α β τbar (stateCapacity_Abar α β φ τbar)

end Model

section Representation

variable {α β φ τbar : ℝ}

/-- The constant `B^{1/(φ−1)}`, `B = β^{1/(1−α)}/(1−α)`. -/
noncomputable def stateCapacity_B (α β φ : ℝ) : ℝ := (β ^ (1 / (1 - α)) / (1 - α)) ^ (1 / (φ - 1))

theorem stateCapacity_B_pos (hα1 : α < 1) (hβ : 0 < β) : 0 < stateCapacity_B α β φ := by
  unfold stateCapacity_B
  have : 0 < 1 - α := by linarith
  positivity

theorem stateCapacity_Abar_rep (hα1 : α < 1) (hβ : 0 < β) (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_Abar α β φ τbar =
      stateCapacity_B α β φ * (τbar ^ (1 / (φ - 1)) * (1 - τbar) ^ (α / (1 - α) / (φ - 1))) := by
  have hα' : 0 < 1 - α := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  unfold stateCapacity_Abar stateCapacity_B
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hτ0,
    ← Real.rpow_mul h1, div_eq_mul_one_div (α / (1 - α)) (φ - 1)]
  ring

/-- `Y[τ̄] = (1/α) β^{α/(1−α)} B · τ̄^{1/(φ−1)} (1−τ̄)^{eφ/(φ−1)}`, `e = α/(1−α)`. -/
theorem stateCapacity_Y_eq (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_Y α β φ τbar = 1 / α * β ^ (α / (1 - α)) * stateCapacity_B α β φ *
      commitment_powProd (1 / (φ - 1)) (α / (1 - α) * φ / (φ - 1)) τbar := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  unfold stateCapacity_Y commitment_powProd
  rw [stateCapacity_Abar_rep hα1 hβ hτ0 hτ1, Real.mul_rpow hβ.le h1]
  have e : (1 - τbar) ^ (α / (1 - α) * φ / (φ - 1)) =
      (1 - τbar) ^ (α / (1 - α)) * (1 - τbar) ^ (α / (1 - α) / (φ - 1)) := by
    rw [← Real.rpow_add' h1 (by positivity)]
    congr 1; field_simp; ring
  rw [e]; ring

/-- The elite's steady-state payoff is `(1/α) β^{α/(1−α)} (1 − β/φ) B · τ̄^{φ/(φ−1)}
(1−τ̄)^{eφ/(φ−1)}`. -/
theorem stateCapacity_elite_eq (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_eliteSS α β φ τbar =
      1 / α * β ^ (α / (1 - α)) * (1 - β / φ) * stateCapacity_B α β φ *
        commitment_powProd (φ / (φ - 1)) (α / (1 - α) * φ / (φ - 1)) τbar := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have hφ0 : 0 < φ := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  have hx : 0 ≤ β ^ (1 / (1 - α)) / (1 - α) * ((1 - τbar) ^ (α / (1 - α)) * τbar) := by
    positivity
  -- `A^φ = A · B x`
  have hAphi : stateCapacity_Abar α β φ τbar ^ φ = stateCapacity_Abar α β φ τbar *
      (β ^ (1 / (1 - α)) / (1 - α) * ((1 - τbar) ^ (α / (1 - α)) * τbar)) := by
    unfold stateCapacity_Abar
    rw [← Real.rpow_mul hx, show 1 / (φ - 1) * φ = 1 / (φ - 1) + 1 by field_simp; ring,
      Real.rpow_add' hx (by positivity), Real.rpow_one]
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  have step : stateCapacity_eliteSS α β φ τbar = 1 / α * β ^ (α / (1 - α)) * (1 - β / φ) *
      (stateCapacity_Abar α β φ τbar * ((1 - τbar) ^ (α / (1 - α)) * τbar)) := by
    unfold stateCapacity_eliteSS stateCapacity_Y stateCapacity_G
    rw [hAphi, Real.mul_rpow hβ.le h1, e3]
    field_simp
  rw [step, stateCapacity_Abar_rep hα1 hβ hτ0 hτ1]
  unfold commitment_powProd
  have ea : τbar ^ (φ / (φ - 1)) = τbar ^ (1 / (φ - 1)) * τbar := by
    rw [show φ / (φ - 1) = 1 / (φ - 1) + 1 by field_simp; ring,
      Real.rpow_add' hτ0 (by positivity), Real.rpow_one]
  have eb : (1 - τbar) ^ (α / (1 - α) * φ / (φ - 1)) =
      (1 - τbar) ^ (α / (1 - α) / (φ - 1)) * (1 - τbar) ^ (α / (1 - α)) := by
    rw [← Real.rpow_add' h1 (by positivity)]
    congr 1; field_simp; ring
  rw [ea, eb]; ring

/-- The citizens' steady-state payoff is `β^{α/(1−α)} (1/α − β) B · τ̄^{1/(φ−1)}
(1−τ̄)^{e/(φ−1) + 1/(1−α)}`. -/
theorem stateCapacity_citizen_eq (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_citizenSS α β φ τbar =
      β ^ (α / (1 - α)) * (1 / α - β) * stateCapacity_B α β φ *
        commitment_powProd (1 / (φ - 1)) (α / (1 - α) / (φ - 1) + 1 / (1 - α)) τbar := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  have e4 : (1 - τbar) ^ (1 / (1 - α)) = (1 - τbar) * (1 - τbar) ^ (α / (1 - α)) := by
    rw [show 1 / (1 - α) = 1 + α / (1 - α) by field_simp; ring,
      Real.rpow_add' h1 (by positivity), Real.rpow_one]
  have step : stateCapacity_citizenSS α β φ τbar = β ^ (α / (1 - α)) * (1 / α - β) *
      (stateCapacity_Abar α β φ τbar * (1 - τbar) ^ (1 / (1 - α))) := by
    unfold stateCapacity_citizenSS stateCapacity_Y stateCapacity_k
    rw [Real.mul_rpow hβ.le h1, Real.mul_rpow hβ.le h1, e3, e4]
    ring
  rw [step, stateCapacity_Abar_rep hα1 hβ hτ0 hτ1]
  unfold commitment_powProd
  have eb : (1 - τbar) ^ (α / (1 - α) / (φ - 1) + 1 / (1 - α)) =
      (1 - τbar) ^ (α / (1 - α) / (φ - 1)) * (1 - τbar) ^ (1 / (1 - α)) :=
    Real.rpow_add' h1 (by positivity)
  rw [eb]; ring

end Representation

section WeakStrong

variable {α β φ : ℝ}

/-- The output-maximising strength of the state (22.69). -/
noncomputable def stateCapacity_tauStar (α φ : ℝ) : ℝ := (1 - α) / (1 - α + α * φ)

theorem stateCapacity_peak_Y (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    1 / (φ - 1) / (1 / (φ - 1) + α / (1 - α) * φ / (φ - 1)) = stateCapacity_tauStar α φ := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  have : 1 - α + α * φ ≠ 0 := by nlinarith
  unfold stateCapacity_tauStar
  field_simp

theorem stateCapacity_peak_elite (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    φ / (φ - 1) / (φ / (φ - 1) + α / (1 - α) * φ / (φ - 1)) = 1 - α := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

theorem stateCapacity_peak_citizen (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    1 / (φ - 1) / (1 / (φ - 1) + (α / (1 - α) / (φ - 1) + 1 / (1 - α))) = (1 - α) / φ := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

/-- Acemoglu, (22.69), MS p. 1005 (Exercise 22.36(2)): steady-state output `Y[τ̄]` is maximised
over `τ̄ ∈ [0, 1]` uniquely at `τ̄* = (1−α)/(1−α+αφ)`. -/
theorem equation_22_69 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) {τbar : ℝ}
    (hτ : τbar ∈ Icc (0 : ℝ) 1) (hne : τbar ≠ stateCapacity_tauStar α φ) :
    stateCapacity_Y α β φ τbar < stateCapacity_Y α β φ (stateCapacity_tauStar α φ) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have ha : 0 < 1 / (φ - 1) := by positivity
  have hb : 0 < α / (1 - α) * φ / (φ - 1) := by have : 0 < φ := by linarith
                                                positivity
  have hpk := commitment_peak_mem ha hb
  rw [stateCapacity_peak_Y hα hα1 hφ] at hpk
  rw [stateCapacity_Y_eq hα hα1 hβ hφ hτ.1 hτ.2,
    stateCapacity_Y_eq hα hα1 hβ hφ hpk.1.le hpk.2.le]
  have hK : 0 < 1 / α * β ^ (α / (1 - α)) * stateCapacity_B α β φ := by
    have := stateCapacity_B_pos (φ := φ) hα1 hβ; positivity
  apply mul_lt_mul_of_pos_left _ hK
  have := commitment_powProd_lt_peak ha hb hτ (by rw [stateCapacity_peak_Y hα hα1 hφ]; exact hne)
  rwa [stateCapacity_peak_Y hα hα1 hφ] at this

/-- Acemoglu, Exercise 22.36(2), MS p. 1021: derive (22.69). -/
theorem exercise_22_36_2 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) {τbar : ℝ}
    (hτ : τbar ∈ Icc (0 : ℝ) 1) (hne : τbar ≠ stateCapacity_tauStar α φ) :
    stateCapacity_Y α β φ τbar < stateCapacity_Y α β φ (stateCapacity_tauStar α φ) :=
  equation_22_69 hα hα1 hβ hφ hτ hne

/-- The derivative of `K₁ u₁ + K₂ u₂` (two power products) at an interior point. -/
theorem stateCapacity_sum_hasDerivAt {K1 K2 a1 b1 a2 b2 τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasDerivAt (fun t => K1 * commitment_powProd a1 b1 t + K2 * commitment_powProd a2 b2 t)
      (K1 * (τ ^ (a1 - 1) * (1 - τ) ^ (b1 - 1) * (a1 * (1 - τ) - b1 * τ)) +
        K2 * (τ ^ (a2 - 1) * (1 - τ) ^ (b2 - 1) * (a2 * (1 - τ) - b2 * τ))) τ :=
  ((commitment_powProd_hasDerivAt a1 b1 h0 h1).const_mul K1).add
    ((commitment_powProd_hasDerivAt a2 b2 h0 h1).const_mul K2)

/-- Acemoglu, Proposition 22.25, MS p. 1006 (Exercise 22.36(3)). For `α, β ∈ (0, 1)` and
`φ > 1`: (1) the elite's steady-state payoff is maximised uniquely at `τ̄^e = 1 − α`; (2) the
citizens' uniquely at `τ̄^c = (1−α)/φ`; (3) `0 < τ̄^c < τ̄* < τ̄^e < 1`; (4) the equally weighted
sum of the two payoffs has a maximiser on `[0, 1]`, and every maximiser `τ̄^wm` satisfies
`τ̄^c < τ̄^wm < τ̄^e`. -/
theorem proposition_22_25 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hφ : 1 < φ) :
    (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 1 - α →
      stateCapacity_eliteSS α β φ τ < stateCapacity_eliteSS α β φ (1 - α)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ (1 - α) / φ →
      stateCapacity_citizenSS α β φ τ < stateCapacity_citizenSS α β φ ((1 - α) / φ)) ∧
    (0 < (1 - α) / φ ∧ (1 - α) / φ < stateCapacity_tauStar α φ ∧
      stateCapacity_tauStar α φ < 1 - α ∧ 1 - α < 1) ∧
    (∃ τwm ∈ Icc (0 : ℝ) 1, IsMaxOn (fun τ => stateCapacity_eliteSS α β φ τ +
      stateCapacity_citizenSS α β φ τ) (Icc 0 1) τwm) ∧
    (∀ τwm ∈ Icc (0 : ℝ) 1, IsMaxOn (fun τ => stateCapacity_eliteSS α β φ τ +
      stateCapacity_citizenSS α β φ τ) (Icc 0 1) τwm → (1 - α) / φ < τwm ∧ τwm < 1 - α) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have hφ0 : 0 < φ := by linarith
  set e := α / (1 - α) with he
  have he0 : 0 < e := by positivity
  -- exponents
  have ha1 : 0 < φ / (φ - 1) := by positivity
  have hb1 : 0 < e * φ / (φ - 1) := by positivity
  have ha2 : 0 < 1 / (φ - 1) := by positivity
  have hb2 : 0 < e / (φ - 1) + 1 / (1 - α) := by positivity
  have pe := stateCapacity_peak_elite hα hα1 hφ
  have pc := stateCapacity_peak_citizen hα hα1 hφ
  have hB := stateCapacity_B_pos (φ := φ) hα1 hβ
  have hbφ : 0 < 1 - β / φ := by
    have : β / φ < 1 := by rw [div_lt_one hφ0]; linarith
    linarith
  have hαβ : 0 < 1 / α - β := by
    have : 1 < 1 / α := by rw [lt_div_iff₀ hα]; linarith
    linarith
  set KE := 1 / α * β ^ e * (1 - β / φ) * stateCapacity_B α β φ with hKE
  set KC := β ^ e * (1 / α - β) * stateCapacity_B α β φ with hKC
  have hKE0 : 0 < KE := by positivity
  have hKC0 : 0 < KC := by positivity
  have hEr : ∀ τ ∈ Icc (0 : ℝ) 1, stateCapacity_eliteSS α β φ τ =
      KE * commitment_powProd (φ / (φ - 1)) (e * φ / (φ - 1)) τ :=
    fun τ hτ => stateCapacity_elite_eq hα hα1 hβ hφ hτ.1 hτ.2
  have hCr : ∀ τ ∈ Icc (0 : ℝ) 1, stateCapacity_citizenSS α β φ τ =
      KC * commitment_powProd (1 / (φ - 1)) (e / (φ - 1) + 1 / (1 - α)) τ :=
    fun τ hτ => stateCapacity_citizen_eq hα hα1 hβ hφ hτ.1 hτ.2
  have hpe := commitment_peak_mem ha1 hb1
  have hpc := commitment_peak_mem ha2 hb2
  rw [pe] at hpe
  rw [pc] at hpc
  have hτe : (1 - α) ∈ Icc (0 : ℝ) 1 := ⟨hpe.1.le, hpe.2.le⟩
  have hτc : (1 - α) / φ ∈ Icc (0 : ℝ) 1 := ⟨hpc.1.le, hpc.2.le⟩
  -- (3) the ordering
  have hord : 0 < (1 - α) / φ ∧ (1 - α) / φ < stateCapacity_tauStar α φ ∧
      stateCapacity_tauStar α φ < 1 - α ∧ 1 - α < 1 := by
    unfold stateCapacity_tauStar
    have hden : 0 < 1 - α + α * φ := by nlinarith
    refine ⟨hpc.1, ?_, ?_, by linarith⟩
    · rw [div_lt_div_iff₀ hφ0 hden]
      nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]
    · rw [div_lt_iff₀ hden]; nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]
  refine ⟨fun τ hτ hne => ?_, fun τ hτ hne => ?_, hord, ?_, ?_⟩
  · rw [hEr τ hτ, hEr _ hτe]
    apply mul_lt_mul_of_pos_left _ hKE0
    have := commitment_powProd_lt_peak ha1 hb1 hτ (by rw [pe]; exact hne)
    rwa [pe] at this
  · rw [hCr τ hτ, hCr _ hτc]
    apply mul_lt_mul_of_pos_left _ hKC0
    have := commitment_powProd_lt_peak ha2 hb2 hτ (by rw [pc]; exact hne)
    rwa [pc] at this
  · -- existence by compactness
    have hcont : ContinuousOn (fun τ => KE * commitment_powProd (φ / (φ - 1)) (e * φ / (φ - 1)) τ
        + KC * commitment_powProd (1 / (φ - 1)) (e / (φ - 1) + 1 / (1 - α)) τ) (Icc 0 1) :=
      ((commitment_powProd_continuousOn ha1 hb1).const_smul KE).add
        ((commitment_powProd_continuousOn ha2 hb2).const_smul KC)
    obtain ⟨τm, hτm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
    refine ⟨τm, hτm, fun τ hτ => ?_⟩
    have := hmax hτ
    simp only [mem_ofPred_eq] at this ⊢
    rw [hEr τ hτ, hCr τ hτ, hEr τm hτm, hCr τm hτm]
    exact this
  · intro τ hτ hmax
    -- the sum in power-product form
    set S := fun t => KE * commitment_powProd (φ / (φ - 1)) (e * φ / (φ - 1)) t +
      KC * commitment_powProd (1 / (φ - 1)) (e / (φ - 1) + 1 / (1 - α)) t with hS
    have hmaxS : ∀ t ∈ Icc (0 : ℝ) 1, S t ≤ S τ := by
      intro t ht
      have := hmax ht
      simp only [mem_ofPred_eq] at this
      rw [hEr t ht, hCr t ht, hEr τ hτ, hCr τ hτ] at this
      exact this
    -- the endpoints are not maximisers: `S` vanishes there and is positive inside
    have hSpos : 0 < S ((1 - α) / φ) := by
      have h1 := commitment_powProd_pos (a := φ / (φ - 1)) (b := e * φ / (φ - 1)) hpc.1 hpc.2
      have h2 := commitment_powProd_pos (a := 1 / (φ - 1)) (b := e / (φ - 1) + 1 / (1 - α))
        hpc.1 hpc.2
      simp only [hS]; positivity
    have hS0 : S 0 = 0 := by
      simp only [hS]; rw [commitment_powProd_zero ha1, commitment_powProd_zero ha2]; ring
    have hS1 : S 1 = 0 := by
      simp only [hS]; rw [commitment_powProd_one hb1, commitment_powProd_one hb2]; ring
    have hτ0 : τ ≠ 0 := by
      rintro rfl; have := hmaxS _ hτc; linarith
    have hτ1 : τ ≠ 1 := by
      rintro rfl; have := hmaxS _ hτc; linarith
    have hin0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    have hin1 : τ < 1 := lt_of_le_of_ne hτ.2 hτ1
    -- interior maximiser: zero derivative
    have hloc : IsLocalMax S τ := by
      apply Filter.mem_of_superset (Icc_mem_nhds hin0 hin1)
      intro t ht; exact hmaxS t ht
    have hd := stateCapacity_sum_hasDerivAt (K1 := KE) (K2 := KC) (a1 := φ / (φ - 1))
      (b1 := e * φ / (φ - 1)) (a2 := 1 / (φ - 1)) (b2 := e / (φ - 1) + 1 / (1 - α)) hin0 hin1
    have hzero := hloc.hasDerivAt_eq_zero hd
    have hp1 : 0 < τ ^ (φ / (φ - 1) - 1) * (1 - τ) ^ (e * φ / (φ - 1) - 1) := by
      have : 0 < 1 - τ := by linarith
      positivity
    have hp2 : 0 < τ ^ (1 / (φ - 1) - 1) * (1 - τ) ^ (e / (φ - 1) + 1 / (1 - α) - 1) := by
      have : 0 < 1 - τ := by linarith
      positivity
    -- signs of the two linear factors relative to the peaks
    rw [← he] at pe pc
    have lin1p := commitment_lin_pos_iff (t := τ) ha1 hb1
    have lin1n := commitment_lin_neg_iff (t := τ) ha1 hb1
    have lin2p := commitment_lin_pos_iff (t := τ) ha2 hb2
    have lin2n := commitment_lin_neg_iff (t := τ) ha2 hb2
    rw [pe] at lin1p lin1n
    rw [pc] at lin2p lin2n
    set D1 := φ / (φ - 1) * (1 - τ) - e * φ / (φ - 1) * τ
    set D2 := 1 / (φ - 1) * (1 - τ) - (e / (φ - 1) + 1 / (1 - α)) * τ
    have hsum : KE * (τ ^ (φ / (φ - 1) - 1) * (1 - τ) ^ (e * φ / (φ - 1) - 1) * D1) +
        KC * (τ ^ (1 / (φ - 1) - 1) * (1 - τ) ^ (e / (φ - 1) + 1 / (1 - α) - 1) * D2) = 0 :=
      hzero
    constructor
    · by_contra hle
      push Not at hle
      have hA : 0 < D1 := lin1p.2 (hle.trans_lt (hord.2.1.trans hord.2.2.1))
      have hB2 : 0 ≤ D2 := by
        by_contra h; push Not at h
        exact absurd (lin2n.1 h) (not_lt.2 hle)
      have := mul_pos hKE0 (mul_pos hp1 hA)
      have := mul_nonneg hKC0.le (mul_nonneg hp2.le hB2)
      linarith
    · by_contra hle
      push Not at hle
      have hC : D2 < 0 := lin2n.2 (lt_of_lt_of_le (hord.2.1.trans hord.2.2.1) hle)
      have hA' : D1 ≤ 0 := by
        by_contra h; push Not at h
        exact absurd (lin1p.1 h) (not_lt.2 hle)
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hKE0.le hp1.le) hA'
      have := mul_neg_of_pos_of_neg (mul_pos hKC0 hp2) hC
      nlinarith

/-- Acemoglu, Exercise 22.36(3), MS p. 1021: the ordering of Proposition 22.25. -/
theorem exercise_22_36_3 (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    0 < (1 - α) / φ ∧ (1 - α) / φ < stateCapacity_tauStar α φ ∧
      stateCapacity_tauStar α φ < 1 - α ∧ 1 - α < 1 := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  unfold stateCapacity_tauStar
  have hden : 0 < 1 - α + α * φ := by nlinarith
  refine ⟨by positivity, ?_, ?_, by linarith⟩
  · rw [div_lt_div_iff₀ hφ0 hden]
    nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]
  · rw [div_lt_iff₀ hden]; nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]

end WeakStrong

end Acemoglu.PoliticalEconomy
