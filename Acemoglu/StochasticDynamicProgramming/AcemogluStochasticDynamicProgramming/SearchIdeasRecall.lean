/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.SearchForIdeas

/-!
# Search for ideas with recall and quitting (Acemoglu, Exercise 16.11)

In Exercise 16.11 the entrepreneur may produce with any technique found so far and may stop
producing to search again. Since producing with a technique below the best one `m` found so far
gives less today and leaves the same options tomorrow, the state is the best technique `m`, and
the Bellman equation is
`W(m) = max{m + βW(m), β∫W(max{m, a′}) dH(a′)}` (produce now and keep the option, or search).
`ideaSearch_recallT` is this operator on `C([0, ā])`.

* `exercise_16_11_contraction`: Blackwell's conditions make it a contraction of modulus `β`.
* `exercise_16_11_3`: its unique fixed point is the text's `V(m) = max{m, R}/(1 − β)`, so the
  problem with recall and quitting has the same value as the text's formulation (16.26).
* `exercise_16_11_1`: a technique `a′ < R` (one the entrepreneur turned down) is never worth
  producing with later: `a′ + βW(m) < W(m)` in every state `m ≥ a′`; `exercise_16_11_1_tie`:
  at `a′ = R` rejecting and accepting are both optimal, so "never" holds only up to ties.
* `exercise_16_11_2`: once producing with `m ≥ R`, continuing attains `W(m)`, and for `m > R`
  quitting to search is strictly worse.
* `exercise_16_11_4`: with income `b` while searching, `V(a) = max{a/(1 − β), b + β∫V dH}`,
  `R − b = β/(1 − β)∫(a − R)⁺ dH`, and `R` is strictly increasing in `b` (Ljungqvist–Sargent
  McCall results, reused).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open Acemoglu.DynamicProgramming (definition_6_1 theorem_6_7 theorem_6_9_continuous)
open LS.SearchUnemployment (mcVal eq_6_3_1 eq_6_3_3 mc_bellman_unique mc_wstar_strictMono
  mc_integrable_posPart)
open SargentStachurski.AdditionalApplications (wstar)

section SearchIdeasRecall

variable {H : Measure ℝ} [IsProbabilityMeasure H] {abar β : ℝ}

/-- The value of searching from best technique `m`: `∫ W(max{m, a′}) dH(a′)`. -/
noncomputable def ideaSearch_recallEV (H : Measure ℝ) (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ)
    (m : Icc 0 abar) : ℝ :=
  ∫ x, W (projIcc 0 abar hā (max m.1 x)) ∂H

theorem ideaSearch_recall_integrable (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) (m : Icc 0 abar) :
    Integrable (fun x => W (projIcc 0 abar hā (max m.1 x))) H :=
  (W.compContinuous ⟨fun x => projIcc 0 abar hā (max m.1 x),
    continuous_projIcc.comp (continuous_const.max continuous_id)⟩).integrable H

theorem ideaSearch_recallEV_continuous (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) :
    Continuous (ideaSearch_recallEV H hā W) := by
  refine continuous_of_dominated (bound := fun _ => ‖W‖) (fun m => ?_) (fun m => ?_)
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  · exact (W.continuous.comp (continuous_projIcc.comp
      (continuous_const.max continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun x => W.norm_coe_le_norm _
  · exact W.continuous.comp
      (continuous_projIcc.comp (continuous_subtype_val.max continuous_const))

/-- Exercise 16.11, MS p. 642: the Bellman operator with recall and quitting,
`TW(m) = max{m + βW(m), β∫W(max{m, a′}) dH}`. -/
noncomputable def ideaSearch_recallT (H : Measure ℝ) [IsProbabilityMeasure H] (hā : 0 ≤ abar)
    (β : ℝ) (W : Icc 0 abar →ᵇ ℝ) : Icc 0 abar →ᵇ ℝ :=
  mkOfCompact ⟨fun m => max (m.1 + β * W m) (β * ideaSearch_recallEV H hā W m),
    (continuous_subtype_val.add (continuous_const.mul W.continuous)).max
      (continuous_const.mul (ideaSearch_recallEV_continuous hā W))⟩

theorem ideaSearch_recallT_apply (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) (m : Icc 0 abar) :
    ideaSearch_recallT H hā β W m = max (m.1 + β * W m) (β * ideaSearch_recallEV H hā W m) :=
  rfl

theorem ideaSearch_recallEV_add_const (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) (c : ℝ)
    (m : Icc 0 abar) :
    ideaSearch_recallEV H hā (W + const _ c) m = ideaSearch_recallEV H hā W m + c := by
  unfold ideaSearch_recallEV
  simp only [coe_add, Pi.add_apply, const_apply]
  rw [integral_add (ideaSearch_recall_integrable hā W m) (integrable_const c), integral_const]
  simp

/-- Exercise 16.11: Blackwell's conditions hold, so the operator with recall and quitting is a
contraction of modulus `β` on `C([0, ā])` (Theorem 6.9). -/
theorem exercise_16_11_contraction (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    definition_6_1 (ideaSearch_recallT H hā β) β := by
  refine theorem_6_9_continuous hβ0 hβ1 (fun f g hfg m => ?_) (fun f c hc m => ?_)
  · exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hfg m) hβ0.le))
      (mul_le_mul_of_nonneg_left (integral_mono (ideaSearch_recall_integrable hā f m)
        (ideaSearch_recall_integrable hā g m) fun _ => hfg _) hβ0.le)
  · change max _ _ ≤ max _ _ + β * c
    rw [ideaSearch_recallEV_add_const]
    simp only [coe_add, Pi.add_apply, const_apply]
    rw [mul_add, mul_add, ← add_assoc, max_add_add_right]

/-- With `M = max{m, R}`: `∫ V(max{m, a′}) dH(a′) = (M + ∫ (a′ − M)⁺ dH)/(1 − β)`. -/
theorem ideaSearch_recallEV_V (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (m : Icc 0 abar) :
    ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m =
      (max m.1 (ideaSearch_R H hi hβ0 hβ1) +
        ∫ x, max (x - max m.1 (ideaSearch_R H hi hβ0 hβ1)) 0 ∂H) / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set M := max m.1 (ideaSearch_R H hi hβ0 hβ1)
  have hpt : ∀ x : ℝ, max x M = M + max (x - M) 0 := fun x => by
    rcases le_total x M with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  have hae : ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m =
      ∫ x, (M + max (x - M) 0) / (1 - β) ∂H := by
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with x hx
    have hmx : max m.1 x ∈ Icc 0 abar := ⟨le_max_of_le_right hx.1, max_le m.2.2 hx.2⟩
    rw [projIcc_of_mem hā hmx, ideaSearch_V_apply, max_div_div_right hp.le, ← hpt]
    congr 1
    simp only [M]
    ac_rfl
  rw [hae, integral_div, integral_add (integrable_const _) (mc_integrable_posPart hi M),
    integral_const]
  simp

theorem ideaSearch_V_eq_max (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1)
    (m : Icc 0 abar) :
    ideaSearch_V H abar hi hβ0 hβ1 m = max m.1 (ideaSearch_R H hi hβ0 hβ1) / (1 - β) := by
  rw [ideaSearch_V_apply, max_div_div_right (sub_pos.2 hβ1).le]

/-- `β ∫ (a − M)⁺ dH ≤ (1 − β)M` for `M ≥ R`, with equality at `M = R` ((16.31)). -/
theorem ideaSearch_posPart_le (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℝ}
    (hM : ideaSearch_R H hi hβ0 hβ1 ≤ M) :
    β * ∫ x, max (x - M) 0 ∂H ≤ (1 - β) * ideaSearch_R H hi hβ0 hβ1 := by
  have e := ideaSearch_R_mul hi hβ0 hβ1
  have := mul_le_mul_of_nonneg_left (ideaSearch_posPart_antitone hi hM) hβ0.le
  linarith

/-- Exercise 16.11(3), MS p. 642: the problem with recall and quitting has the unique solution
`W(m) = max{m, R}/(1 − β)` in `C([0, ā])`, the text's value function; so the formulation
(16.26) loses no generality. -/
theorem exercise_16_11_3 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_recallT H hā β (ideaSearch_V H abar hi hβ0 hβ1) = ideaSearch_V H abar hi hβ0 hβ1 ∧
      ∀ W, ideaSearch_recallT H hā β W = W → W = ideaSearch_V H abar hi hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hR0 := ideaSearch_R_nonneg hi hβ0 hβ1
  have hfix : ideaSearch_recallT H hā β (ideaSearch_V H abar hi hβ0 hβ1) =
      ideaSearch_V H abar hi hβ0 hβ1 := by
    ext m
    rw [ideaSearch_recallT_apply, ideaSearch_recallEV_V hā hsupp, ideaSearch_V_eq_max]
    set R := ideaSearch_R H hi hβ0 hβ1
    rcases le_total R m.1 with hm | hm
    · rw [max_eq_left hm]
      have hJ := ideaSearch_posPart_le hi hβ0 hβ1 hm
      have e1 : m.1 + β * (m.1 / (1 - β)) = m.1 / (1 - β) := by
        field_simp
        ring
      rw [e1]
      refine max_eq_left ?_
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
      nlinarith
    · rw [max_eq_right hm]
      have e := ideaSearch_R_mul hi hβ0 hβ1
      have e2 : β * ((R + ∫ x, max (x - R) 0 ∂H) / (1 - β)) = R / (1 - β) := by
        rw [eq_div_iff hp.ne']
        field_simp
        linarith
      rw [e2]
      refine max_eq_right ?_
      rw [le_div_iff₀ hp]
      field_simp
      nlinarith
  refine ⟨hfix, fun W hW => ?_⟩
  obtain ⟨V, -, hV⟩ := theorem_6_7 (exercise_16_11_contraction (H := H) hā hβ0 hβ1)
  exact (hV W hW).trans (hV _ hfix).symm

/-- Exercise 16.11(1), MS p. 642: a turned-down technique `a′ < R` is never used later; in every
state `m ≥ a′`, producing with `a′` (value `a′ + βW(m)`) is strictly worse than `W(m)`. -/
theorem exercise_16_11_1 (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) {a' : ℝ}
    (ha' : a' < ideaSearch_R H hi hβ0 hβ1) (m : Icc 0 abar) :
    a' + β * ideaSearch_V H abar hi hβ0 hβ1 m < ideaSearch_V H abar hi hβ0 hβ1 m := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [ideaSearch_V_eq_max]
  have : a' < max m.1 (ideaSearch_R H hi hβ0 hβ1) := lt_max_of_lt_right ha'
  rw [← sub_pos]
  have e : max m.1 (ideaSearch_R H hi hβ0 hβ1) / (1 - β) -
      (a' + β * (max m.1 (ideaSearch_R H hi hβ0 hβ1) / (1 - β))) =
      max m.1 (ideaSearch_R H hi hβ0 hβ1) - a' := by
    field_simp
    ring
  rw [e]
  linarith

/-- Exercise 16.11(1) at a tie: at `a′ = m = R` both rejecting (searching) and producing attain
`W(R)`, so a technique turned down at `R` may be accepted later; "never" holds up to ties. -/
theorem exercise_16_11_1_tie (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (m : Icc 0 abar)
    (hm : m.1 = ideaSearch_R H hi hβ0 hβ1) :
    m.1 + β * ideaSearch_V H abar hi hβ0 hβ1 m = ideaSearch_V H abar hi hβ0 hβ1 m ∧
      β * ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m =
        ideaSearch_V H abar hi hβ0 hβ1 m := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have e := ideaSearch_R_mul hi hβ0 hβ1
  rw [ideaSearch_recallEV_V hā hsupp, ideaSearch_V_eq_max, hm, max_self]
  constructor
  · field_simp
    ring
  · rw [eq_div_iff hp.ne']
    field_simp
    linarith

/-- Exercise 16.11(2), MS p. 642: a technique `m ≥ R` in use is kept: producing again attains
`W(m)`, and for `m > R` stopping to search is strictly worse. -/
theorem exercise_16_11_2 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (m : Icc 0 abar)
    (hm : ideaSearch_R H hi hβ0 hβ1 ≤ m.1) :
    m.1 + β * ideaSearch_V H abar hi hβ0 hβ1 m = ideaSearch_V H abar hi hβ0 hβ1 m ∧
      (ideaSearch_R H hi hβ0 hβ1 < m.1 →
        β * ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m <
          ideaSearch_V H abar hi hβ0 hβ1 m) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [ideaSearch_recallEV_V hā hsupp, ideaSearch_V_eq_max, max_eq_left hm]
  refine ⟨by field_simp; ring, fun hlt => ?_⟩
  have hJ := ideaSearch_posPart_le hi hβ0 hβ1 hm
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hp]
  nlinarith

/-- Exercise 16.11(4), MS p. 642: with income `b` while searching, the Bellman equation is
`V(a) = max{a/(1 − β), b + β∫V dH}` (solved by `V = max{a/(1 − β), R/(1 − β)}` with `R` the
reservation level, its only solution), `R − b = β/(1 − β)∫(a − R)⁺ dH`, and `R` is strictly
increasing in `b`. -/
theorem exercise_16_11_4 (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ b a, mcVal H hi b hβ0.le hβ1 a =
      max (a / (1 - β)) (b + β * ∫ x, mcVal H hi b hβ0.le hβ1 x ∂H)) ∧
    (∀ b (v : ℝ → ℝ), (∀ a, v a = max (a / (1 - β)) (b + β * ∫ x, v x ∂H)) →
      v = mcVal H hi b hβ0.le hβ1) ∧
    (∀ b, wstar H hi b hβ0.le hβ1 - b =
      β / (1 - β) * ∫ x, max (x - wstar H hi b hβ0.le hβ1) 0 ∂H) ∧
    StrictMono fun b => wstar H hi b hβ0.le hβ1 :=
  ⟨fun b a => eq_6_3_1 hi b hβ0.le hβ1 a, fun b _ hv => mc_bellman_unique hi b hβ0.le hβ1 hv,
    fun b => eq_6_3_3 hi b hβ0.le hβ1, mc_wstar_strictMono hi hβ0.le hβ1⟩

/-- With `b = 0`, Exercise 16.11(4)'s reservation level is the text's cutoff `R`. -/
theorem exercise_16_11_4_zero (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    wstar H hi 0 hβ0.le hβ1 = ideaSearch_R H hi hβ0 hβ1 := rfl

end SearchIdeasRecall

end Acemoglu.StochasticDynamicProgramming
