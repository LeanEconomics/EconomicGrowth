/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.SearchForIdeas
import LSSearchUnemployment.WaitingTimes

/-!
# The McCall search model (Acemoglu, Exercise 16.12)

An unemployed worker samples wages from a stationary distribution `H` (a probability measure on
`ℝ` with integrable mean), receives `b` while unemployed (the exercise has `b = 0`), and
maximises the expected discounted income. The results are Ljungqvist–Sargent's McCall theorems
(`LSSearchUnemployment`), restated in the exercise's terms.

* (1) `exercise_16_12_1`: `V(w) = max{w/(1 − β), b + β∫V dH}` is solved by `V = mcVal`, its only
  solution.
* (2) `exercise_16_12_2`: allowing the worker to quit (employed value
  `E(w) = max{w + βE(w), U}`, unemployed value `U = b + β∫max{E, U} dH`), the system has exactly
  one solution, `E = V`, `U = R/(1 − β)`; at an accepted wage `w ≥ R` working on attains `E(w)`
  (`mcCall_quit_scalar` is the pointwise step).
* (3) `exercise_16_12_3`: the reservation wage `R`: accepting `w` is optimal iff `w ≥ R`.
* (4) `exercise_16_12_4`: with rejection of offers `w ≤ R`, the probability that the first
  acceptance is the `(n + 1)`-st draw is `H(R)ⁿ(1 − H(R))`, and the expected duration of
  unemployment is `1/(1 − H(R))` (when `H(R) < 1`).
* (5) `exercise_16_12_5`: a firm with productivity `y > R` that knows workers accept exactly the
  wages `w ≥ R` earns strictly less at any wage `w ≠ R`; `exercise_16_12_5_ae`: if every offered
  wage is profit-maximising, `H`-almost every offer is `R`; `exercise_16_12_5_diamond`: if all
  offers equal one wage `w₀` that is the reservation wage, then `w₀ = b` (and `w₀ = b` is
  consistent), the Diamond paradox. The interpretation is not formalised.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Set
open LS.SearchUnemployment (lsCdf mcVal eq_6_3_1 eq_6_3_2 eq_6_3_3 mc_bellman_unique
  mc_eq_6_3_3_iff mc_hstar_eq wait_prob_first_accept wait_mean)
open SargentStachurski.AdditionalApplications (gfun hstar wstar hstar_unique)

section McCallSearch

variable {H : Measure ℝ} [IsProbabilityMeasure H] {β : ℝ}

/-- Acemoglu, Exercise 16.12(1), MS p. 642: the recursive form of the worker's problem (no
quitting), `V(w) = max{w/(1 − β), b + β∫V dH}`, and its uniqueness. -/
theorem exercise_16_12_1 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w, mcVal H hi b hβ0 hβ1 w = max (w / (1 - β)) (b + β * ∫ x, mcVal H hi b hβ0 hβ1 x ∂H)) ∧
    ∀ v : ℝ → ℝ, (∀ w, v w = max (w / (1 - β)) (b + β * ∫ x, v x ∂H)) →
      v = mcVal H hi b hβ0 hβ1 :=
  ⟨eq_6_3_1 hi b hβ0 hβ1, fun _ hv => mc_bellman_unique hi b hβ0 hβ1 hv⟩

/-- The pointwise step of Exercise 16.12(2):
`E = max{w + βE, U}` (with `β < 1`) iff `E = max{w/(1 − β), U}`. -/
theorem mcCall_quit_scalar (hβ1 : β < 1) (w U E : ℝ) :
    E = max (w + β * E) U ↔ E = max (w / (1 - β)) U := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  constructor
  · intro h
    rcases le_total (w + β * E) U with hle | hle
    · rw [max_eq_right hle] at h
      subst h
      refine (max_eq_right ?_).symm
      rw [div_le_iff₀ hp]
      linarith
    · rw [max_eq_left hle] at h
      have hE : E = w / (1 - β) := by
        rw [eq_div_iff hp.ne']
        linarith
      rw [← hE]
      exact (max_eq_left (by linarith)).symm
  · intro h
    rcases le_total (w / (1 - β)) U with hle | hle
    · rw [max_eq_right hle] at h
      subst h
      refine (max_eq_right ?_).symm
      rw [div_le_iff₀ hp] at hle
      nlinarith
    · rw [max_eq_left hle] at h
      subst h
      have e : w + β * (w / (1 - β)) = w / (1 - β) := by
        field_simp
        ring
      rw [e, max_eq_left hle]

/-- Acemoglu, Exercise 16.12(2), MS p. 642: the worker never quits. With quitting allowed, the
employed value `E` and unemployed value `U` solve `E(w) = max{w + βE(w), U}` and
`U = b + β∫max{E, U} dH`; the no-quit values `E = V`, `U = R/(1 − β)` solve this system, it is
the only solution, and at any wage `w ≥ R` working on attains `E(w)`. -/
theorem exercise_16_12_2 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ((∀ w, mcVal H hi b hβ0 hβ1 w = max (w + β * mcVal H hi b hβ0 hβ1 w) (hstar H hi b hβ0 hβ1)) ∧
      hstar H hi b hβ0 hβ1 =
        b + β * ∫ x, max (mcVal H hi b hβ0 hβ1 x) (hstar H hi b hβ0 hβ1) ∂H) ∧
    (∀ (E : ℝ → ℝ) (U : ℝ), (∀ w, E w = max (w + β * E w) U) →
      U = b + β * ∫ x, max (E x) U ∂H → E = mcVal H hi b hβ0 hβ1 ∧ U = hstar H hi b hβ0 hβ1) ∧
    ∀ w, wstar H hi b hβ0 hβ1 ≤ w → w + β * mcVal H hi b hβ0 hβ1 w = mcVal H hi b hβ0 hβ1 w := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hmaxU : ∀ x, max (mcVal H hi b hβ0 hβ1 x) (hstar H hi b hβ0 hβ1) = mcVal H hi b hβ0 hβ1 x :=
    fun x => max_eq_left (le_max_right _ _)
  refine ⟨⟨fun w => (mcCall_quit_scalar hβ1 w _ _).2 rfl, ?_⟩, fun E U hE hU => ?_,
    fun w hw => ?_⟩
  · simp_rw [hmaxU]
    exact mc_hstar_eq hi b hβ0 hβ1
  · have hE' : ∀ w, E w = max (w / (1 - β)) U := fun w => (mcCall_quit_scalar hβ1 w U _).1
      (hE w)
    have hmax : ∀ x, max (E x) U = max (x / (1 - β)) U := fun x => by
      rw [hE' x, max_assoc, max_self]
    have hfix : gfun H id b β U = U := by
      rw [gfun]
      simp_rw [hmax] at hU
      exact hU.symm
    have hUs := hstar_unique H hi b hβ0 hβ1 hfix
    refine ⟨funext fun w => ?_, hUs⟩
    rw [hE', hUs]
    rfl
  · have := (eq_6_3_2 hi b hβ0 hβ1).2 w hw
    rw [this]
    field_simp
    ring

/-- Acemoglu, Exercise 16.12(3), MS p. 642: the worker uses the reservation wage `R`: accepting
`w` is optimal (`w/(1 − β) ≥ U`) iff `w ≥ R`, and `V` is flat below `R`, linear above. -/
theorem exercise_16_12_3 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w, hstar H hi b hβ0 hβ1 ≤ w / (1 - β) ↔ wstar H hi b hβ0 hβ1 ≤ w) ∧
    (∀ w ≤ wstar H hi b hβ0 hβ1, mcVal H hi b hβ0 hβ1 w = wstar H hi b hβ0 hβ1 / (1 - β)) ∧
    ∀ w ≥ wstar H hi b hβ0 hβ1, mcVal H hi b hβ0 hβ1 w = w / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hw : hstar H hi b hβ0 hβ1 = wstar H hi b hβ0 hβ1 / (1 - β) := by
    rw [wstar, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨fun w => ?_, fun w h => ((eq_6_3_2 hi b hβ0 hβ1).1 w h).1, (eq_6_3_2 hi b hβ0 hβ1).2⟩
  rw [hw, div_le_div_iff_of_pos_right hp]

/-- Acemoglu, Exercise 16.12(4), MS p. 642: rejecting offers `w ≤ R`, the probability that the
first acceptance comes at draw `n + 1` is `H(R)ⁿ(1 − H(R))` (draws i.i.d. under the product
measure), and the expected duration of unemployment is `∑ (n + 1)H(R)ⁿ(1 − H(R)) =
1/(1 − H(R))`, provided `H(R) < 1`. -/
theorem exercise_16_12_4 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlt : lsCdf H (wstar H hi b hβ0 hβ1) < 1) :
    (∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => H).real
      ((↑(Finset.range (n + 1)) : Set ℕ).pi fun i => if i < n then Iic (wstar H hi b hβ0 hβ1)
        else Ioi (wstar H hi b hβ0 hβ1)) =
      lsCdf H (wstar H hi b hβ0 hβ1) ^ n * (1 - lsCdf H (wstar H hi b hβ0 hβ1))) ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) *
      (lsCdf H (wstar H hi b hβ0 hβ1) ^ n * (1 - lsCdf H (wstar H hi b hβ0 hβ1))))
      (1 - lsCdf H (wstar H hi b hβ0 hβ1))⁻¹ := by
  refine ⟨fun n => wait_prob_first_accept H _ n, ?_⟩
  have := wait_mean (LS.SearchUnemployment.lsCdf_nonneg H (wstar H hi b hβ0 hβ1)) hlt
  simp_rw [mul_comm (lsCdf H (wstar H hi b hβ0 hβ1) ^ _)]
  exact this

/-- The profit of a firm with productivity `y` offering `w` when workers accept exactly the
wages `w ≥ R`. -/
noncomputable def mcCall_profit (R y w : ℝ) : ℝ := if R ≤ w then y - w else 0

/-- Acemoglu, Exercise 16.12(5), MS p. 643: for `y > R`, every wage `w ≠ R` earns strictly less
than `R`. -/
theorem exercise_16_12_5 {R y : ℝ} (hy : R < y) {w : ℝ} (hw : w ≠ R) :
    mcCall_profit R y w < mcCall_profit R y R := by
  have hR : mcCall_profit R y R = y - R := by simp [mcCall_profit]
  rw [hR]
  unfold mcCall_profit
  split_ifs with h
  · exact sub_lt_sub_left (lt_of_le_of_ne h (Ne.symm hw)) y
  · linarith

omit [IsProbabilityMeasure H] in
/-- Acemoglu, Exercise 16.12(5): if `H`-almost every offered wage is profit-maximising (for firms
with productivity `y > R`), then `H`-almost every offer equals `R`. -/
theorem exercise_16_12_5_ae {R y : ℝ} (hy : R < y)
    (hmax : ∀ᵐ w ∂H, ∀ w', mcCall_profit R y w' ≤ mcCall_profit R y w) : ∀ᵐ w ∂H, w = R := by
  filter_upwards [hmax] with w hw
  by_contra hne
  exact absurd (hw R) (not_le.2 (exercise_16_12_5 hy hne))

/-- A point mass has an integrable mean. -/
theorem mcCall_integrable_dirac {w₀ : ℝ} (h0 : 0 ≤ w₀) : Integrable id (Measure.dirac w₀) :=
  ideaSearch_integrable_id (abar := w₀) ((ae_dirac_iff measurableSet_Icc).2 ⟨h0, le_rfl⟩)

/-- Acemoglu, Exercise 16.12(5) (the Diamond paradox): if every firm offers the same wage `w₀`
and `w₀` is the workers' reservation wage, then `w₀ = b`; conversely `w₀ = b` is the reservation
wage of the point mass at `b`. -/
theorem exercise_16_12_5_diamond (hβ0 : 0 ≤ β) (hβ1 : β < 1) (b w₀ : ℝ)
    (hi : Integrable id (Measure.dirac w₀)) :
    (wstar (Measure.dirac w₀) hi b hβ0 hβ1 = w₀ → w₀ = b) ∧
      (w₀ = b → wstar (Measure.dirac w₀) hi b hβ0 hβ1 = w₀) := by
  have hroot : w₀ - b = β / (1 - β) * ∫ x, max (x - w₀) 0 ∂(Measure.dirac w₀) ↔ w₀ = b := by
    rw [integral_dirac, sub_self, max_self, mul_zero, sub_eq_zero]
  constructor
  · intro h
    have := eq_6_3_3 hi b hβ0 hβ1
    rw [h] at this
    exact hroot.1 this
  · intro h
    exact ((mc_eq_6_3_3_iff hi b hβ0 hβ1 w₀).1 (hroot.2 h)).symm

end McCallSearch

end Acemoglu.StochasticDynamicProgramming
