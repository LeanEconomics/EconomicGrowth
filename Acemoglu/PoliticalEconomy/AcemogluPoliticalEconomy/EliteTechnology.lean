/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.EliteCompetition

/-!
# Technology adoption and commitment (Acemoglu, §22.3.5)

Acemoglu, *Introduction to Modern Economic Growth*, §22.3.5, MS pp. 962–964. At `t = 0` the
middle class choose productivity `A^m` at cost `Γ(A^m)`; afterwards the game is as before (so the
MPE/SPE taxes are those of Propositions 22.4–22.5, see `proposition_22_7_RE`,
`proposition_22_7_FPM`). The question is what the elite would choose if they could commit at
`t = 0`.

* (22.33): with zero wages and a constant tax, a middle-class entrepreneur's discounted net
  revenue per worker is `(1 − αβ)/((1 − β)αβ) · (β(1 − τ))^{1/(1−α)} A`, linear in `A`
  (`elite_tech_value`); an interior optimum satisfies `Γ'(A) = L̄(1 − αβ)/((1 − β)αβ) ·
  (β(1 − τ))^{1/(1−α)}` (`equation_22_33`).
* `dA^m/dτ`: differentiating (22.33) gives
  `Γ''(A)·A' = −L̄(1 − αβ)β^{1/(1−α)}(1 − τ)^{α/(1−α)}/((1 − β)αβ(1 − α))` (`elite_tech_dA`),
  negative when `Γ'' > 0` (a hypothesis the book weakens to convexity). The printed formula
  omits the factor `(1 − αβ)L̄/(β(1 − α))` (`elite_tech_dA_printed_false`, with `Γ = A²/2`).
* Proposition 22.10: with `φ = 0`, any technology response that is antitone in `τ`, and
  Condition 22.2 at `τ̄`, the elite's commitment payoff is uniquely maximised at `τ̄`
  (`proposition_22_10`).
* Proposition 22.11 (the garbled hypothesis "and that 1" read as `τ̄ = 1`): with zero wages and
  a technology response `A(τ)` antitone, positive, with `A'(1 − α) < 0`, every maximiser of the
  commitment revenue `τ(1 − τ)^{α/(1−α)}A(τ)` on `[0, 1]` is strictly below `τ^RE = 1 − α`
  (`proposition_22_11`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter

section Technology

/-- Acemoglu, (22.33), MS p. 963: with a constant tax `τ < 1` and zero wages, the middle-class
entrepreneur's discounted net revenue per worker, `∑ β^t ((1 − τ) f(k̂) − k̂)`, equals
`(1 − αβ)/((1 − β)αβ) · (β(1 − τ))^{1/(1−α)} A`. -/
theorem elite_tech_value {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hA : 0 < A) (hτ : τ < 1) :
    ∑' t : ℕ, β ^ t * ((1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) -
        taxGrowth_cdKhat α β A τ) =
      (1 - α * β) / ((1 - β) * α * β) * ((β * (1 - τ)) ^ (1 / (1 - α)) * A) := by
  have hn := elite_netRev_eq hα0 hα1 hβ hA hτ.le
  unfold elite_netRev at hn
  have hf : (1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) =
      taxGrowth_cdKhat α β A τ / (α * β) := by
    field_simp at hn ⊢; linarith
  rw [hf, tsum_mul_right, tsum_geometric_of_lt_one hβ.le hβ1]
  unfold taxGrowth_cdKhat
  have : 1 - β ≠ 0 := by linarith
  field_simp

/-- Acemoglu, (22.33), MS p. 963: if `A* > 0` maximises the middle class's net value
`L̄ s A − Γ(A)` over `A > 0` (with `s` the coefficient of `elite_tech_value`) and `Γ` has
derivative `g` at `A*`, then `g = L̄ s`. -/
theorem equation_22_33 {α β τ Lbar Astar g : ℝ} {Γ : ℝ → ℝ} (hA : 0 < Astar)
    (hmax : ∀ A, 0 < A → Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α)))
      * A - Γ A ≤ Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α))) *
        Astar - Γ Astar)
    (hΓ : HasDerivAt Γ g Astar) :
    g = Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α))) := by
  set s := Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α)))
  have hloc : IsLocalMax (fun A => s * A - Γ A) Astar :=
    Filter.eventually_of_mem (Ioi_mem_nhds hA) (fun A hA' => hmax A hA')
  have hd : HasDerivAt (fun A => s * A - Γ A) (s - g) Astar := by
    have := ((hasDerivAt_id Astar).const_mul s).sub hΓ
    simp only [mul_one] at this
    exact this
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Acemoglu, MS p. 963 (corrected): differentiating (22.33). If
`Γ'(A(τ)) = S(1 − τ)^{1/(1−α)}` near `τ₀ < 1`, `A` has derivative `A'` at `τ₀` and `Γ'` has
derivative `Γ'' > 0` at `A(τ₀)`, then `Γ''·A' = −S/(1 − α)·(1 − τ₀)^{α/(1−α)}`, so `A' < 0`
for `S > 0`. With `S = L̄(1 − αβ)β^{1/(1−α)}/((1 − β)αβ)` this is the response of technology to
expected taxes. -/
theorem elite_tech_dA {α S τ0 A' G2 : ℝ} {A dΓ : ℝ → ℝ} (hα1 : α < 1) (hτ : τ0 < 1)
    (hfoc : ∀ᶠ τ in nhds τ0, dΓ (A τ) = S * (1 - τ) ^ (1 / (1 - α)))
    (hA : HasDerivAt A A' τ0) (hΓ : HasDerivAt dΓ G2 (A τ0)) :
    G2 * A' = -(S / (1 - α)) * (1 - τ0) ^ (α / (1 - α)) := by
  have h1 : HasDerivAt (fun τ => dΓ (A τ)) (G2 * A') τ0 := hΓ.comp τ0 hA
  have hne : (1 - τ0) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun τ => S * (1 - τ) ^ (1 / (1 - α)))
      (S * (-1 * (1 / (1 - α)) * (1 - τ0) ^ (1 / (1 - α) - 1))) τ0 := by
    have := (((hasDerivAt_id τ0).const_sub 1).rpow_const (p := 1 / (1 - α)) (Or.inl hne))
    simpa using this.const_mul S
  have h3 := h1.congr_of_eventuallyEq (hfoc.mono fun τ h => h.symm)
  have he : 1 / (1 - α) - 1 = α / (1 - α) := by
    field_simp [show 1 - α ≠ 0 by linarith]; ring
  rw [h3.unique h2, he]
  ring

/-- Acemoglu, MS p. 963, as printed: `dA^m/dτ^m = −β^{1/(1−α)}(1 − τ)^{α/(1−α)}/((1 − β)α Γ'')`.
False: with `Γ(A) = A²/2` (`Γ'' = 1`), `α = β = 1/2`, `L̄ = 1`, (22.33) gives
`A(τ) = (3/2)(1 − τ)²`, whose derivative at `τ = 0` is `−3`, not the printed `−1`. -/
theorem elite_tech_dA_printed_false :
    ¬ ∀ (α β Lbar τ0 A' : ℝ) (A : ℝ → ℝ), 0 < α → α < 1 → 0 < β → β < 1 → 0 < Lbar → τ0 < 1 →
      (∀ τ, A τ = Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α)))) →
      HasDerivAt A A' τ0 →
      A' = -(β ^ (1 / (1 - α)) * (1 - τ0) ^ (α / (1 - α)) / ((1 - β) * α * 1)) := by
  intro h
  have hA : HasDerivAt (fun τ : ℝ => 3 / 2 * (1 - τ) ^ 2) (-3) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2 |>.const_mul (3 / 2 : ℝ)
    convert this using 1
    · funext τ; simp
    · norm_num
  have e1 : (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) := by norm_num
  have e2 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hfun : ∀ τ : ℝ, 3 / 2 * (1 - τ) ^ 2 = 1 * ((1 - 1 / 2 * (1 / 2)) /
      ((1 - 1 / 2) * (1 / 2) * (1 / 2)) * (1 / 2 * (1 - τ)) ^ (1 / (1 - 1 / 2 : ℝ))) := by
    intro τ
    rw [e1, Real.rpow_natCast]
    ring
  have := h (1 / 2) (1 / 2) 1 0 (-3) (fun τ => 3 / 2 * (1 - τ) ^ 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num) hfun hA
  rw [e1, e2, Real.rpow_natCast, Real.rpow_one] at this
  norm_num at this

/-- Acemoglu, Proposition 22.10, MS p. 962 (commitment part). With `φ = 0` (and Condition 22.1,
so the elite earn `L̄ max(π^e − π^m, 0)`), let the middle class's technology respond to the
committed tax by an antitone `A(τ) > 0` with Condition 22.2 at `(A(τ̄), τ̄)`. Then the elite's
commitment payoff is uniquely maximised at `τ̄`: committing to lower taxes would only raise the
middle class's labour demand. -/
theorem proposition_22_10 {α β θe Lbar Ae RN τbar τ : ℝ} {A : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hL : 0 < Lbar) (hAe : 0 < Ae) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hApos : ∀ τ ∈ Icc 0 τbar, 0 < A τ) (hAanti : AntitoneOn A (Icc 0 τbar))
    (h22 : condition_22_2 α Ae (A τbar) τbar) (hτ : τ ∈ Icc 0 τbar) (hne : τ ≠ τbar) :
    elite_payoffFPM α β θe Lbar Ae (A τ) RN 0 τ < elite_payoffFPM α β θe Lbar Ae (A τbar) RN 0 τbar
    := by
  have hbar : τbar ∈ Icc 0 τbar := ⟨hτ0.le, le_rfl⟩
  have hAt := hApos τ hτ
  have hAb := hApos τbar hbar
  have hc := (condition_22_2_iff hα0 hα1 hβ hAe hAb hτ1).1 h22
  have hlt : τ < τbar := lt_of_le_of_ne hτ.2 hne
  -- `π^m` with technology `A(τ)` at `τ` exceeds `π^m` with `A(τ̄)` at `τ̄`
  have hπ : elite_netRev α β (A τbar) τbar < elite_netRev α β (A τ) τ := by
    rw [elite_netRev_eq' hα0 hα1 hβ hAb hτ1, elite_netRev_eq' hα0 hα1 hβ hAt (hτ.2.trans hτ1)]
    have hu : 0 < β ^ (α / (1 - α)) / α * (1 - α) := by
      have : 0 < 1 - α := by linarith
      positivity
    have hγ : 0 < α / (1 - α) + 1 := by have := div_pos hα0 (by linarith : 0 < 1 - α); linarith
    have h1 : (1 - τbar) ^ (α / (1 - α) + 1) < (1 - τ) ^ (α / (1 - α) + 1) :=
      Real.rpow_lt_rpow (by linarith) (by linarith) hγ
    have h2 : A τbar ≤ A τ := hAanti hτ hbar hτ.2
    have h0 : 0 ≤ (1 - τbar) ^ (α / (1 - α) + 1) := Real.rpow_nonneg (by linarith) _
    have : (1 - τbar) ^ (α / (1 - α) + 1) * A τbar < (1 - τ) ^ (α / (1 - α) + 1) * A τ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 h0) (mul_lt_mul_of_pos_right h1 hAt)
    nlinarith [mul_lt_mul_of_pos_left this hu]
  unfold elite_payoffFPM
  have hpos : 0 < elite_netRev α β Ae 0 - elite_netRev α β (A τbar) τbar := by linarith
  rw [max_eq_left hpos.le]
  have : max (elite_netRev α β Ae 0 - elite_netRev α β (A τ) τ) 0 <
      elite_netRev α β Ae 0 - elite_netRev α β (A τbar) τbar := max_lt (by linarith) hpos
  nlinarith

/-- Acemoglu, Proposition 22.11, MS p. 964 (with `τ̄ = 1`; the printed hypothesis "and that 1."
is garbled). If the technology response `A(τ)` to a committed tax is antitone and positive on
`[0, 1]` with `A'(1 − α) < 0`, every maximiser of the commitment revenue `τ(1 − τ)^{α/(1−α)}A(τ)`
on `[0, 1]` satisfies `τ^TA < τ^RE = 1 − α`. -/
theorem proposition_22_11 {α A' τTA : ℝ} {A : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hApos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < A τ) (hAanti : AntitoneOn A (Icc 0 1))
    (hd : HasDerivAt A A' (1 - α)) (hd' : A' < 0)
    (hmax : IsMaxOn (fun τ => τ * (1 - τ) ^ (α / (1 - α)) * A τ) (Icc 0 1) τTA)
    (hmem : τTA ∈ Icc (0 : ℝ) 1) : τTA < 1 - α := by
  have hRE : 1 - α ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
  have hle : τTA ≤ 1 - α := by
    by_contra h
    push Not at h
    have hl := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hmem (by rw [hm]; exact h.ne')
    rw [hm] at hl
    have hA1 : A τTA ≤ A (1 - α) := hAanti hRE hmem h.le
    have h0 : 0 ≤ τTA * (1 - τTA) ^ (α / (1 - α)) :=
      mul_nonneg hmem.1 (Real.rpow_nonneg (by linarith [hmem.2]) _)
    have h3 : (1 - α) * (1 - (1 - α)) ^ (α / (1 - α)) * A (1 - α) ≤
        τTA * (1 - τTA) ^ (α / (1 - α)) * A τTA := hmax hRE
    have := mul_le_mul_of_nonneg_left hA1 h0
    nlinarith [mul_lt_mul_of_pos_right hl (hApos _ hRE)]
  refine lt_of_le_of_ne hle (fun heq => ?_)
  rw [heq] at hmax
  have hloc : IsLocalMax (fun τ => τ * (1 - τ) ^ (α / (1 - α)) * A τ) (1 - α) :=
    hmax.isLocalMax (Icc_mem_nhds (by linarith) (by linarith))
  have hG := taxGrowth_G_hasDerivAt (c := 0) (b := 1) (γ := α / (1 - α))
    (by linarith : 1 - α < 1)
  have hW : HasDerivAt (fun τ => τ * (1 - τ) ^ (α / (1 - α)) * A τ)
      ((1 - (1 - α)) ^ (α / (1 - α) - 1) * ((0 * (α / (1 - α) + 1) + 1) * (1 - (1 - α)) -
        1 * (α / (1 - α)) * (1 - α)) * A (1 - α) +
        taxGrowth_G 0 1 (α / (1 - α)) (1 - α) * A') (1 - α) := by
    have := hG.mul hd
    convert this using 1
    funext τ; simp [taxGrowth_G]
  have h0 := hloc.hasDerivAt_eq_zero hW
  have hz : (0 * (α / (1 - α) + 1) + 1) * (1 - (1 - α)) - 1 * (α / (1 - α)) * (1 - α) = 0 := by
    field_simp [show 1 - α ≠ 0 by linarith]; ring
  rw [hz, mul_zero, zero_mul, zero_add, taxGrowth_G_zero] at h0
  have hpos : 0 < 1 * (1 - α) * (1 - (1 - α)) ^ (α / (1 - α)) := by
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - (1 - α)) (α / (1 - α))
    have : 0 < 1 - α := by linarith
    positivity
  nlinarith [mul_neg_of_pos_of_neg hpos hd']

end Technology

end Acemoglu.PoliticalEconomy
