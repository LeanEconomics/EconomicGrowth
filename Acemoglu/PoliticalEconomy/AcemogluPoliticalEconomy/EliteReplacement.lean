/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.EliteCompetition

/-!
# Political competition: the political replacement effect (Acemoglu, §22.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §22.3.2, MS pp. 956–959, and Exercises
22.7–22.8 (MS p. 1014). Condition 22.1 fails (zero wages); the elite lose power for ever with
probability `η`, which depends on the middle class's income and hence on the tax `τ^m`.

The elite's objective when choosing `τ^m` is
`J(τ) = own + Kτ(1 − τ)^γ + β[(1 − η(τ))V^e(E) + η(τ)V^e(M)]` (`elite_replacementJ`), with
`K = φβ^γA^mθ^mL̄/(αθ^e)`, `γ = α/(1 − α)`.

* (22.30): `η` strictly increasing in middle-class income, which is strictly decreasing in the
  tax, so `η` is decreasing in `τ` (`elite_eta_antitone`).
* FOC, MS p. 957: `J'(τ) = K(1 − τ)^{γ−1}((1 − τ) − γτ) − βη'(τ)(V^e(E) − V^e(M))`
  (`elite_replacement_foc`); with `η' = 0` it gives `τ^RE`.
* MS p. 958: with `V^e(E) ≥ V^e(M)` every maximiser of `J` is at least `τ^RE = min(1 − α, τ̄)`
  (`elite_replacement_ge`), and with `η' < 0` at `1 − α < τ̄` and `V^e(E) > V^e(M)` it is strictly
  above: `τ^PC > τ^RE` (`elite_replacement_gt`).
* Exercise 22.7: the middle class in power set `τ^m = 0`, `τ^e = τ^RE` (`exercise_22_7_mpe`);
  with a constant replacement probability, `V^e(E) − V^e(M) = (u_E − u_M)/(1 − β(1 − η)) > 0`
  (`exercise_22_7_gap`), strictly increasing in `R^N` and in `φ` (`exercise_22_7_statics`), the
  "dark side of state capacity" of MS p. 958.
* Exercise 22.8: if `η` increases with the tax (`η' < 0` in income), every maximiser is at most
  `τ^RE`, and strictly below `1 − α` when `η'(1 − α) > 0` (`exercise_22_8_le`,
  `exercise_22_8_lt`); the elite's payoff is strictly increasing in middle-class productivity,
  so they never block technology (`exercise_22_8_noBlock`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter

section Replacement

/-- The elite's objective with political replacement (MS p. 957). -/
noncomputable def elite_replacementJ (own K γ β VE VM : ℝ) (η : ℝ → ℝ) (τ : ℝ) : ℝ :=
  own + K * τ * (1 - τ) ^ γ + β * ((1 - η τ) * VE + η τ * VM)

/-- Acemoglu, (22.30), MS p. 957: with `η` strictly increasing in middle-class income and that
income strictly decreasing in the tax, the replacement probability is decreasing in the tax. -/
theorem elite_eta_antitone {ηt Y : ℝ → ℝ} {s : Set ℝ} (hη : StrictMono ηt)
    (hY : StrictAntiOn Y s) : StrictAntiOn (fun τ => ηt (Y τ)) s :=
  fun _ hx _ hy hxy => hη (hY hx hy hxy)

/-- Acemoglu, MS p. 957: the first-order condition of the elite's problem,
`J'(τ) = K(1 − τ)^{γ−1}((1 − τ) − γτ) − βη'(τ)(V^e(E) − V^e(M))`. -/
theorem elite_replacement_foc {own K γ β VE VM η' τ : ℝ} {η : ℝ → ℝ} (hτ : τ < 1)
    (hη : HasDerivAt η η' τ) :
    HasDerivAt (elite_replacementJ own K γ β VE VM η)
      ((1 - τ) ^ (γ - 1) * (K * (1 - τ) - K * γ * τ) - β * η' * (VE - VM)) τ := by
  have hG := taxGrowth_G_hasDerivAt (c := 0) (b := K) (γ := γ) hτ
  have hT : HasDerivAt (fun x => β * ((1 - η x) * VE + η x * VM)) (β * (-η' * VE + η' * VM)) τ :=
    (((hη.const_sub 1).mul_const VE).add (hη.mul_const VM)).const_mul β
  have hsum := (hG.const_add own).add hT
  convert hsum using 1
  · funext x; simp [elite_replacementJ, taxGrowth_G]
  · ring

/-- The Laffer part `Kτ(1 − τ)^γ` has zero derivative at `1 − α` (`γ = α/(1 − α)`). -/
theorem elite_laffer_deriv_zero {α K : ℝ} (hα1 : α < 1) :
    (1 - (1 - α)) ^ (α / (1 - α) - 1) * (K * (1 - (1 - α)) - K * (α / (1 - α)) * (1 - α)) = 0 := by
  have : K * (1 - (1 - α)) - K * (α / (1 - α)) * (1 - α) = 0 := by
    field_simp [show 1 - α ≠ 0 by linarith]; ring
  rw [this, mul_zero]

/-- Acemoglu, MS p. 958: if `η` is antitone in the tax on `[0, τ̄]` and `V^e(E) ≥ V^e(M)`, then
every tax below `τ^RE = min(1 − α, τ̄)` does strictly worse than `τ^RE`: maximisers of `J` are
`≥ τ^RE`. -/
theorem elite_replacement_ge {α own K β VE VM τbar τ : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 ≤ β) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (hη : AntitoneOn η (Icc 0 τbar)) (hV : VM ≤ VE) (hτ : τ ∈ Icc 0 τbar)
    (hlt : τ < min (1 - α) τbar) :
    elite_replacementJ own K (α / (1 - α)) β VE VM η τ <
      elite_replacementJ own K (α / (1 - α)) β VE VM η (min (1 - α) τbar) := by
  have hRE : min (1 - α) τbar ∈ Icc 0 τbar := ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩
  have hlaf := taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hτ hlt.ne
  have hηle : η (min (1 - α) τbar) ≤ η τ := hη hτ hRE hlt.le
  unfold elite_replacementJ
  have h1 := mul_lt_mul_of_pos_left hlaf hK
  have h2 : β * ((1 - η τ) * VE + η τ * VM) ≤
      β * ((1 - η (min (1 - α) τbar)) * VE + η (min (1 - α) τbar) * VM) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    nlinarith
  nlinarith

/-- Acemoglu, MS p. 958: the political replacement effect, `τ^PC > τ^RE`. If `1 − α < τ̄`,
`η` is antitone with `η'(1 − α) < 0` (richer middle classes are more likely to take power),
`β > 0` and `V^e(E) > V^e(M)`, every maximiser of `J` on `[0, τ̄]` lies strictly above
`τ^RE = 1 − α`: the elite tax beyond the peak of the Laffer curve. -/
theorem elite_replacement_gt {α own K β VE VM τbar η' τPC : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 < β) (hτ : 1 - α < τbar) (hτ1 : τbar ≤ 1)
    (hη : AntitoneOn η (Icc 0 τbar)) (hd : HasDerivAt η η' (1 - α)) (hd' : η' < 0)
    (hV : VM < VE) (hmax : IsMaxOn (elite_replacementJ own K (α / (1 - α)) β VE VM η)
      (Icc 0 τbar) τPC) (hmem : τPC ∈ Icc 0 τbar) :
    1 - α < τPC := by
  have hm : min (1 - α) τbar = 1 - α := min_eq_left hτ.le
  have hτ0 : 0 < τbar := by linarith
  have hge : 1 - α ≤ τPC := by
    by_contra h
    push Not at h
    have := elite_replacement_ge hα0 hα1 hK hβ.le hτ0 hτ1 hη hV.le (own := own) hmem
      (by rw [hm]; exact h)
    rw [hm] at this
    have h2 : elite_replacementJ own K (α / (1 - α)) β VE VM η (1 - α) ≤
        elite_replacementJ own K (α / (1 - α)) β VE VM η τPC :=
      hmax (show 1 - α ∈ Icc 0 τbar from ⟨by linarith, hτ.le⟩)
    linarith
  refine lt_of_le_of_ne hge (fun heq => ?_)
  have hloc : IsLocalMax (elite_replacementJ own K (α / (1 - α)) β VE VM η) (1 - α) := by
    rw [heq] at hmax ⊢
    exact hmax.isLocalMax (Icc_mem_nhds (by linarith) (by rw [← heq]; exact hτ))
  have hder := elite_replacement_foc (own := own) (K := K) (γ := α / (1 - α)) (β := β)
    (VE := VE) (VM := VM) (by linarith : 1 - α < 1) hd
  have h0 := hloc.hasDerivAt_eq_zero hder
  rw [elite_laffer_deriv_zero hα1] at h0
  nlinarith [mul_pos hβ (mul_pos (neg_pos.2 hd') (sub_pos.2 hV))]

end Replacement

section Exercises

/-- Acemoglu, Exercise 22.7, MS p. 1014 (static part): with the middle class in power and zero
wages, their per-period payoff (`elite_payoffRE` with the groups' roles exchanged) has the
unique maximiser `τ^m = 0`, `τ^e = min(1 − α, τ̄)`. -/
theorem exercise_22_7_mpe {α β φ θe θm Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar) (hne : (τm, τe) ≠ (0, min (1 - α) τbar)) :
    elite_payoffRE α β φ θm θe Lbar Am Ae RN τm τe <
      elite_payoffRE α β φ θm θe Lbar Am Ae RN 0 (min (1 - α) τbar) :=
  proposition_22_4 hα0 hα1 hβ hφ0 hφ1 hθm hθe hL hAm hAe hτ0 hτ1 hm he hne

/-- The elite's value in power with a constant replacement probability `η`: the solution of
`V_E = u_E + β((1 − η)V_E + ηV_M)` with `V_M = u_M/(1 − β)`. -/
noncomputable def elite_VE (uE uM β η : ℝ) : ℝ := (uE + β * η * (uM / (1 - β))) / (1 - β * (1 - η))

/-- Acemoglu, Exercise 22.7, MS p. 1014: `V_E` solves the Bellman equation, and
`V^e(E) − V^e(M) = (u_E − u_M)/(1 − β(1 − η))`, positive when `u_E > u_M`. -/
theorem exercise_22_7_gap {uE uM β η : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη0 : 0 ≤ η) :
    elite_VE uE uM β η = uE + β * ((1 - η) * elite_VE uE uM β η + η * (uM / (1 - β))) ∧
      elite_VE uE uM β η - uM / (1 - β) = (uE - uM) / (1 - β * (1 - η)) ∧
      (uM < uE → uM / (1 - β) < elite_VE uE uM β η) := by
  have hb : 0 < 1 - β := by linarith
  have hd : 0 < 1 - β * (1 - η) := by nlinarith
  unfold elite_VE
  refine ⟨by field_simp; ring, by field_simp; ring, fun h => ?_⟩
  have : (uE + β * η * (uM / (1 - β))) / (1 - β * (1 - η)) - uM / (1 - β) =
      (uE - uM) / (1 - β * (1 - η)) := by field_simp; ring
  have : 0 < (uE - uM) / (1 - β * (1 - η)) := div_pos (by linarith) hd
  linarith

/-- Acemoglu, Exercise 22.7 and MS p. 958: the elite's per-period payoff in power is
`u_E = L̄π^e(0) + φθ^mL̄τ^RE f_m/θ^e + R^N/θ^e`, out of power `u_M = L̄π^e(τ^RE)`. The stake
`V^e(E) − V^e(M)` is positive and strictly increasing in natural-resource rents `R^N` and in
state capacity `φ`. -/
theorem exercise_22_7_statics {α β φ φ' θe θm Lbar Ae Am RN RN' η τRE : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 ≤ φ) (hφφ : φ < φ') (hθe : 0 < θe)
    (hθm : 0 < θm) (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hRN : 0 ≤ RN)
    (hRR : RN < RN') (hη0 : 0 ≤ η) (hτ0 : 0 < τRE) (hτ1 : τRE < 1) :
    let uE := fun (f r : ℝ) => Lbar * elite_netRev α β Ae 0 +
      f / θe * (θm * Lbar * τRE * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE)) + r / θe
    let uM := Lbar * elite_netRev α β Ae τRE
    uM < uE φ RN ∧
      elite_VE (uE φ RN) uM β η - uM / (1 - β) < elite_VE (uE φ RN') uM β η - uM / (1 - β) ∧
      elite_VE (uE φ RN) uM β η - uM / (1 - β) < elite_VE (uE φ' RN) uM β η - uM / (1 - β) := by
  intro uE uM
  have hd : 0 < 1 - β * (1 - η) := by nlinarith
  have hf := elite_output_nonneg hα0 hβ hAm hτ1.le (α := α) (β := β) (A := Am)
  have hpos : 0 < taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE) := by
    rw [taxGrowth_cdF_khat hβ hAm hτ1.le]
    have := Real.rpow_pos_of_pos (mul_pos hβ (by linarith : (0 : ℝ) < 1 - τRE)) (α / (1 - α))
    positivity
  have hnet := elite_netRev_strictAnti hα0 hα1 hβ hAe ⟨le_rfl, zero_le_one⟩ ⟨hτ0.le, hτ1.le⟩ hτ0
  have hu : uM < uE φ RN := by
    simp only [uE, uM]
    have : 0 ≤ φ / θe * (θm * Lbar * τRE * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE)) := by
      positivity
    have : 0 ≤ RN / θe := by positivity
    nlinarith [mul_lt_mul_of_pos_left hnet hL]
  refine ⟨hu, ?_, ?_⟩
  · rw [(exercise_22_7_gap (uE := uE φ RN) (uM := uM) hβ.le hβ1 hη0).2.1,
      (exercise_22_7_gap (uE := uE φ RN') (uM := uM) hβ.le hβ1 hη0).2.1]
    apply div_lt_div_of_pos_right _ hd
    simp only [uE]
    have := div_lt_div_of_pos_right hRR hθe
    linarith
  · rw [(exercise_22_7_gap (uE := uE φ RN) (uM := uM) hβ.le hβ1 hη0).2.1,
      (exercise_22_7_gap (uE := uE φ' RN) (uM := uM) hβ.le hβ1 hη0).2.1]
    apply div_lt_div_of_pos_right _ hd
    simp only [uE]
    have h1 : 0 < θm * Lbar * τRE * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE) := by
      positivity
    have := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hφφ hθe) h1
    linarith

/-- Acemoglu, Exercise 22.8, MS p. 1014: if richer middle classes are *less* likely to take
power (`η' < 0` in income), `η` is monotone increasing in the tax, and with `V^e(E) ≥ V^e(M)`
every tax above `τ^RE` does strictly worse than `τ^RE`: maximisers are `≤ τ^RE`. -/
theorem exercise_22_8_le {α own K β VE VM τbar τ : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 ≤ β) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (hη : MonotoneOn η (Icc 0 τbar)) (hV : VM ≤ VE) (hτ : τ ∈ Icc 0 τbar)
    (hgt : min (1 - α) τbar < τ) :
    elite_replacementJ own K (α / (1 - α)) β VE VM η τ <
      elite_replacementJ own K (α / (1 - α)) β VE VM η (min (1 - α) τbar) := by
  have hRE : min (1 - α) τbar ∈ Icc 0 τbar := ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩
  have hlaf := taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hτ hgt.ne'
  have hηle : η (min (1 - α) τbar) ≤ η τ := hη hRE hτ hgt.le
  unfold elite_replacementJ
  have h1 := mul_lt_mul_of_pos_left hlaf hK
  have h2 : β * ((1 - η τ) * VE + η τ * VM) ≤
      β * ((1 - η (min (1 - α) τbar)) * VE + η (min (1 - α) τbar) * VM) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    nlinarith
  nlinarith

/-- Acemoglu, Exercise 22.8, MS p. 1014: with `η'(1 − α) > 0` (in the tax), `β > 0`,
`V^e(E) > V^e(M)` and `1 − α < τ̄`, every maximiser of `J` on `[0, τ̄]` lies strictly below
`1 − α`. -/
theorem exercise_22_8_lt {α own K β VE VM τbar η' τ' : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 < β) (hτ : 1 - α < τbar) (hτ1 : τbar ≤ 1)
    (hη : MonotoneOn η (Icc 0 τbar)) (hd : HasDerivAt η η' (1 - α)) (hd' : 0 < η')
    (hV : VM < VE) (hmax : IsMaxOn (elite_replacementJ own K (α / (1 - α)) β VE VM η)
      (Icc 0 τbar) τ') (hmem : τ' ∈ Icc 0 τbar) :
    τ' < 1 - α := by
  have hm : min (1 - α) τbar = 1 - α := min_eq_left hτ.le
  have hτ0 : 0 < τbar := by linarith
  have hle : τ' ≤ 1 - α := by
    by_contra h
    push Not at h
    have := exercise_22_8_le hα0 hα1 hK hβ.le hτ0 hτ1 hη hV.le (own := own) hmem
      (by rw [hm]; exact h)
    rw [hm] at this
    have h2 : elite_replacementJ own K (α / (1 - α)) β VE VM η (1 - α) ≤
        elite_replacementJ own K (α / (1 - α)) β VE VM η τ' :=
      hmax (show 1 - α ∈ Icc 0 τbar from ⟨by linarith, hτ.le⟩)
    linarith
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hloc : IsLocalMax (elite_replacementJ own K (α / (1 - α)) β VE VM η) (1 - α) := by
    rw [heq] at hmax
    exact hmax.isLocalMax (Icc_mem_nhds (by linarith) hτ)
  have hder := elite_replacement_foc (own := own) (K := K) (γ := α / (1 - α)) (β := β)
    (VE := VE) (VM := VM) (by linarith : 1 - α < 1) hd
  have h0 := hloc.hasDerivAt_eq_zero hder
  rw [elite_laffer_deriv_zero hα1] at h0
  nlinarith [mul_pos hβ (mul_pos hd' (sub_pos.2 hV))]

/-- Acemoglu, Exercise 22.8, MS p. 1014: no blocking of technology. If tax revenue `R(A)` is
strictly increasing in middle-class productivity `A` and the replacement probability `η(A)` is
antitone in `A` (richer middle classes are less likely to take power), then with
`V^e(E) ≥ V^e(M)` the elite's payoff is strictly increasing in `A`. -/
theorem exercise_22_8_noBlock {own β VE VM : ℝ} {R η : ℝ → ℝ} {s : Set ℝ} (hβ : 0 ≤ β)
    (hR : StrictMonoOn R s) (hη : AntitoneOn η s) (hV : VM ≤ VE) :
    StrictMonoOn (fun A => own + R A + β * ((1 - η A) * VE + η A * VM)) s := by
  intro x hx y hy hxy
  have h1 := hR hx hy hxy
  have h2 := hη hx hy hxy.le
  have : β * ((1 - η x) * VE + η x * VM) ≤ β * ((1 - η y) * VE + η y * VM) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    nlinarith
  simp only
  linarith

end Exercises

end Acemoglu.PoliticalEconomy
