import Mathlib
import MWGAggregateDemand
import MWGPositiveEquilibriumTheory
import MWGProduction
import ParetoOptimaEquilibria.WelfareSecond
import ParetoOptimaEquilibria.SequenceSupport
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Preferences over time: exponential discounting and time consistency (Acemoglu §5.1,
Exercises 5.1, 5.2, 5.8(2))

* `equation_5_1`: the exponentially discounted objective `∑ βᵗ uᵢ(cᵢ(t))` (5.1).
* `timeCons_IsOptimalFrom`, `timeCons_TimeConsistent`: the definition of time consistency
  (MS p. 180): an optimal plan from `t = 0` stays optimal for the continuation problem that
  starts at any `t₀`, with the earlier choices fixed.
* `exercise_5_1_1_general`: every optimal plan of a finite-horizon problem
  `max ∑_{t ≤ T} βᵗ u_t(x(t))` on an arbitrary feasible set is time consistent (`β > 0`);
  `exercise_5_1_1`: the book's problem with `x(t) ∈ [0, x̄]`, `G(x(0), …, x(T)) ≤ 0` (no convexity
  or continuity needed); `exercise_5_1_1_infinite`: the same for `T = ∞` under summability.
* `exercise_5_1_3`: quasi-hyperbolic ("hyperbolic") discounting
  `u(x(0)) + δ ∑_{t ≥ 1} βᵗ u(x(t))`: an explicit problem whose optimal plan is not optimal
  for the re-optimisation at `t = 1`.
* `exercise_5_8_2_weights`, `exercise_5_8_2`: a dynasty in which each generation weights the
  utility of its child by `β` and of its grandchild by `δ`: the implied weights are not
  geometric when `δ ≠ 0`, and the dynasty is time inconsistent (explicit example).
* Exercise 5.2: `exercise_5_2_felicity_neg` (the printed felicity `(c^{1-θ} - 1)/(1-θ)` is
  negative for `c < 1`, so its real power `(α-1)/α` is undefined there);
  `exercise_5_2_monotone_transform` (with deterministic wealth, the preferences are an increasing
  transformation of the time-separable `g(c₁) + βg(c₂)`, `g = f^{(α-1)/α}`);
  `exercise_5_2_1` (the Euler equation at an interior optimum).
-/

namespace Acemoglu.Foundations

open Finset Filter Topology

section TimeConsistency

/-- Acemoglu, equation (5.1), MS p. 180: the exponentially discounted objective of household
`i`, `∑_{t ≥ 0} βᵢᵗ uᵢ(cᵢ(t))`. -/
noncomputable def equation_5_1 (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑' t, β ^ t * u (c t)

/-- The finite-horizon objective from date `t₀`, `∑_{t = t₀}^{T} β^{t - t₀} u_t(x(t))`, with
date-dependent felicities `u_t`. -/
noncomputable def timeCons_value (β : ℝ) (u : ℕ → ℝ → ℝ) (T t0 : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Ico t0 (T + 1), β ^ (t - t0) * u t (x t)

/-- The continuation problem from `t₀`: `x⋆` is feasible and maximises the objective from `t₀`
among feasible plans that agree with `x⋆` before `t₀`. -/
def timeCons_IsOptimalFrom (β : ℝ) (u : ℕ → ℝ → ℝ) (T : ℕ) (S : Set (ℕ → ℝ)) (t0 : ℕ)
    (xs : ℕ → ℝ) : Prop :=
  xs ∈ S ∧ ∀ x ∈ S, (∀ t < t0, x t = xs t) → timeCons_value β u T t0 x ≤ timeCons_value β u T t0 xs

/-- Acemoglu, §5.1, MS p. 180: a solution `x⋆` is time consistent if, being optimal from
`t = 0`, it is optimal for the continuation problem from every `t₀ ∈ [0, T]`. -/
def timeCons_TimeConsistent (β : ℝ) (u : ℕ → ℝ → ℝ) (T : ℕ) (S : Set (ℕ → ℝ))
    (xs : ℕ → ℝ) : Prop :=
  timeCons_IsOptimalFrom β u T S 0 xs → ∀ t0 ≤ T, timeCons_IsOptimalFrom β u T S t0 xs

theorem timeCons_value_split (β : ℝ) (u : ℕ → ℝ → ℝ) {T t0 : ℕ} (ht : t0 ≤ T + 1)
    (x : ℕ → ℝ) :
    timeCons_value β u T 0 x =
      ∑ t ∈ range t0, β ^ t * u t (x t) + β ^ t0 * timeCons_value β u T t0 x := by
  unfold timeCons_value
  rw [← sum_Ico_consecutive _ (Nat.zero_le t0) ht, range_eq_Ico, mul_sum]
  simp only [Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun t ht' => ?_
  have h := (mem_Ico.1 ht').1
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- Acemoglu, Exercise 5.1(1), MS p. 211, general form: with `β > 0`, any plan that is optimal
from `t = 0` for `max ∑_{t ≤ T} βᵗ u_t(x(t))` over an arbitrary feasible set `S` is optimal for
every continuation problem: exponential discounting is time consistent. -/
theorem exercise_5_1_1_general {β : ℝ} (hβ : 0 < β) (u : ℕ → ℝ → ℝ) (T : ℕ)
    (S : Set (ℕ → ℝ)) (xs : ℕ → ℝ) : timeCons_TimeConsistent β u T S xs := by
  intro hopt t0 ht0
  refine ⟨hopt.1, fun x hx hagree => ?_⟩
  have h := hopt.2 x hx (fun t ht => absurd ht (Nat.not_lt_zero t))
  rw [timeCons_value_split β u (T := T) (t0 := t0) (by omega) x,
    timeCons_value_split β u (T := T) (t0 := t0) (by omega) xs] at h
  have heq : ∑ t ∈ range t0, β ^ t * u t (x t) = ∑ t ∈ range t0, β ^ t * u t (xs t) :=
    sum_congr rfl fun t ht => by rw [hagree t (mem_range.1 ht)]
  rw [heq] at h
  exact le_of_mul_le_mul_left (by linarith) (pow_pos hβ t0)

/-- Acemoglu, Exercise 5.1(1), MS p. 211: every solution of
`max ∑_{t ≤ T} βᵗ u(x(t))` subject to `x(t) ∈ [0, x̄]` and `G(x(0), …, x(T)) ≤ 0` is time
consistent (the suggested continuity/convexity of `G` and `u` is not needed). -/
theorem exercise_5_1_1 {β : ℝ} (hβ : 0 < β) (u : ℝ → ℝ) (T : ℕ) (xbar : ℝ)
    (G : (ℕ → ℝ) → ℝ) (xs : ℕ → ℝ) :
    timeCons_TimeConsistent β (fun _ => u) T
      {x | (∀ t ≤ T, x t ∈ Set.Icc 0 xbar) ∧ G x ≤ 0} xs :=
  exercise_5_1_1_general hβ _ T _ xs

/-- Acemoglu, (5.1) and Exercise 5.1(1) with `T = ∞`, MS pp. 180, 211: if every feasible plan has
a summable discounted felicity series and `β > 0`, a plan maximising `∑_t βᵗ u_t(x(t))` from
`t = 0` also maximises `∑_s βˢ u_{t₀+s}(x(t₀+s))` among feasible plans agreeing with it before
`t₀`. -/
theorem exercise_5_1_1_infinite {β : ℝ} (hβ : 0 < β) (u : ℕ → ℝ → ℝ) (S : Set (ℕ → ℝ))
    (hS : ∀ x ∈ S, Summable fun t => β ^ t * u t (x t)) {xs : ℕ → ℝ} (hxs : xs ∈ S)
    (hopt : ∀ x ∈ S, ∑' t, β ^ t * u t (x t) ≤ ∑' t, β ^ t * u t (xs t)) (t0 : ℕ) :
    ∀ x ∈ S, (∀ t < t0, x t = xs t) →
      ∑' s, β ^ s * u (t0 + s) (x (t0 + s)) ≤ ∑' s, β ^ s * u (t0 + s) (xs (t0 + s)) := by
  intro x hx hagree
  have hsplit : ∀ y ∈ S, ∑' t, β ^ t * u t (y t) =
      ∑ t ∈ range t0, β ^ t * u t (y t) + β ^ t0 * ∑' s, β ^ s * u (t0 + s) (y (t0 + s)) := by
    intro y hy
    rw [← (hS y hy).sum_add_tsum_nat_add t0, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun s => ?_
    rw [add_comm s t0, pow_add]; ring
  have h := hopt x hx
  rw [hsplit x hx, hsplit xs hxs] at h
  have heq : ∑ t ∈ range t0, β ^ t * u t (x t) = ∑ t ∈ range t0, β ^ t * u t (xs t) :=
    sum_congr rfl fun t ht => by rw [hagree t (mem_range.1 ht)]
  rw [heq] at h
  exact le_of_mul_le_mul_left (by linarith) (pow_pos hβ t0)

/-- Acemoglu, Exercise 5.1(2), MS p. 211: the quasi-hyperbolic objective at `t = 0`,
`u(x(0)) + δ ∑_{t=1}^{T} βᵗ u(x(t))`. -/
noncomputable def timeCons_qhValue0 (β δ : ℝ) (u : ℝ → ℝ) (T : ℕ) (x : ℕ → ℝ) : ℝ :=
  u (x 0) + δ * ∑ t ∈ Ico 1 (T + 1), β ^ t * u (x t)

/-- Acemoglu, Exercise 5.1(2)-(3), MS pp. 211-212: the objective of the same individual at
`t = 1`, `u(x(1)) + δ ∑_{t=2}^{T} β^{t-1} u(x(t))`. -/
noncomputable def timeCons_qhValue1 (β δ : ℝ) (u : ℝ → ℝ) (T : ℕ) (x : ℕ → ℝ) : ℝ :=
  u (x 1) + δ * ∑ t ∈ Ico 2 (T + 1), β ^ (t - 1) * u (x t)

/-- Acemoglu, Exercise 5.1(3), MS p. 212: quasi-hyperbolic discounting is time inconsistent.
With `T = 2`, `u(x) = x`, `β = 9/10`, `δ = 1/2`, `x̄ = 1` and
`G(x) = x(0) + x(1) + x(2)/2 - 3/2`, the plan `x⋆ = (1, 0, 1)` is optimal at `t = 0`, but at
`t = 1`, with `x(0) = x⋆(0)` fixed, the feasible plan `(1, 1/2, 0)` is strictly better. -/
theorem exercise_5_1_3 :
    ∃ (β δ xbar : ℝ) (u : ℝ → ℝ) (G : (ℕ → ℝ) → ℝ) (xs : ℕ → ℝ),
      0 < β ∧ β < 1 ∧ 0 < δ ∧ δ < 1 ∧
      xs ∈ {x : ℕ → ℝ | (∀ t ≤ 2, x t ∈ Set.Icc 0 xbar) ∧ G x ≤ 0} ∧
      (∀ x ∈ {x : ℕ → ℝ | (∀ t ≤ 2, x t ∈ Set.Icc 0 xbar) ∧ G x ≤ 0},
        timeCons_qhValue0 β δ u 2 x ≤ timeCons_qhValue0 β δ u 2 xs) ∧
      ∃ x ∈ {x : ℕ → ℝ | (∀ t ≤ 2, x t ∈ Set.Icc 0 xbar) ∧ G x ≤ 0},
        x 0 = xs 0 ∧ timeCons_qhValue1 β δ u 2 xs < timeCons_qhValue1 β δ u 2 x := by
  refine ⟨9 / 10, 1 / 2, 1, id, fun x => x 0 + x 1 + x 2 / 2 - 3 / 2,
    fun t => if t = 1 then 0 else 1, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨fun t _ => by dsimp only; split_ifs <;> norm_num, by norm_num⟩, ?_,
    fun t => if t = 0 then 1 else if t = 1 then 1 / 2 else 0,
    ⟨fun t _ => by dsimp only; split_ifs <;> norm_num, by norm_num⟩, by norm_num, ?_⟩
  · rintro x ⟨hbox, hG⟩
    have h0 := hbox 0 (by norm_num)
    have h1 := hbox 1 (by norm_num)
    have h2 := hbox 2 (by norm_num)
    simp only [Set.mem_Icc] at h0 h1 h2
    simp only [timeCons_qhValue0, id, Finset.sum_Ico_succ_top (show 1 ≤ 2 by norm_num),
      Finset.Ico_self, Finset.sum_empty, Finset.sum_Ico_succ_top (show 1 ≤ 1 by norm_num)]
    norm_num
    linarith [h0.2, h1.1, h2.2]
  · simp only [timeCons_qhValue1, id, Finset.sum_Ico_succ_top (show 2 ≤ 2 by norm_num),
      Finset.Ico_self, Finset.sum_empty]
    norm_num

/-- Acemoglu, Exercise 5.8(2), MS p. 213: utilities in a three-generation dynasty in which each
generation weights its child's utility by `β` and its grandchild's by `δ`:
`U₂ = u(c₂)`, `U₁ = u(c₁) + βU₂`, `U₀ = u(c₀) + βU₁ + δU₂`. -/
noncomputable def timeCons_dynastyU1 (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  u (c 1) + β * u (c 2)

/-- Generation 0's utility in the dynasty of `timeCons_dynastyU1`. -/
noncomputable def timeCons_dynastyU0 (β δ : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  u (c 0) + β * timeCons_dynastyU1 β u c + δ * u (c 2)

/-- Acemoglu, Exercise 5.8(2), MS p. 213: generation 0 puts weights `β` and `β² + δ` on
`u(c₁)`, `u(c₂)`, while generation 1 puts `1` and `β`; the relative weight of `c₂` is the same
for both iff `δ = 0` (for `β > 0`): two-generation altruism destroys geometric discounting. -/
theorem exercise_5_8_2_weights (β δ : ℝ) (hβ : 0 < β) (u : ℝ → ℝ) (c : ℕ → ℝ) :
    timeCons_dynastyU0 β δ u c = u (c 0) + β * u (c 1) + (β ^ 2 + δ) * u (c 2) ∧
    ((β ^ 2 + δ) / β = β / 1 ↔ δ = 0) := by
  refine ⟨by unfold timeCons_dynastyU0 timeCons_dynastyU1; ring, ?_⟩
  rw [div_eq_iff hβ.ne', div_one]
  constructor <;> intro h <;> nlinarith

/-- Acemoglu, Exercise 5.8(2), MS p. 213: with `β = 1/2`, `δ = 1/4`, `u(c) = c`, `c(t) ∈ [0, 1]`
and the resource constraint `c(0) + c(1) + (3/4)c(2) ≤ 7/4`, generation 0's optimal plan
`(1, 0, 1)` is not optimal for generation 1 (given `c(0) = 1`): `(1, 3/4, 0)` gives generation 1
strictly more. The dynasty's choices are time inconsistent. -/
theorem exercise_5_8_2 :
    let S := {c : ℕ → ℝ | (∀ t ≤ 2, c t ∈ Set.Icc 0 1) ∧ c 0 + c 1 + 3 / 4 * c 2 ≤ 7 / 4}
    let cs : ℕ → ℝ := fun t => if t = 1 then 0 else 1
    cs ∈ S ∧ (∀ c ∈ S, timeCons_dynastyU0 (1 / 2) (1 / 4) id c ≤
        timeCons_dynastyU0 (1 / 2) (1 / 4) id cs) ∧
      ∃ c ∈ S, c 0 = cs 0 ∧ timeCons_dynastyU1 (1 / 2) id cs < timeCons_dynastyU1 (1 / 2) id c := by
  refine ⟨⟨fun t _ => by dsimp only; split_ifs <;> norm_num, by norm_num⟩, ?_,
    fun t => if t = 0 then 1 else if t = 1 then 3 / 4 else 0,
    ⟨fun t _ => by dsimp only; split_ifs <;> norm_num, by norm_num⟩, by norm_num, ?_⟩
  · rintro c ⟨hbox, hb⟩
    have h0 := hbox 0 (by norm_num)
    have h1 := hbox 1 (by norm_num)
    have h2 := hbox 2 (by norm_num)
    simp only [Set.mem_Icc] at h0 h1 h2
    simp only [timeCons_dynastyU0, timeCons_dynastyU1, id]
    norm_num
    linarith [h0.2, h1.1]
  · simp only [timeCons_dynastyU1, id]
    norm_num

/-- Acemoglu, Exercise 5.2, MS p. 212: the printed felicity `f(c) = (c^{1-θ} - 1)/(1-θ)` is
negative for `0 < c < 1` (any `θ ≠ 1`), so the real power `f(c)^{(α-1)/α}` in the printed `V`
is undefined there: the formula only makes sense for `c > 1` (or without the `-1`). -/
theorem exercise_5_2_felicity_neg {θ c : ℝ} (hθ : θ ≠ 1) (hc0 : 0 < c) (hc1 : c < 1) :
    (c ^ (1 - θ) - 1) / (1 - θ) < 0 := by
  rcases lt_or_gt_of_ne hθ with h | h
  · have hpos : (0 : ℝ) < 1 - θ := by linarith
    have hlt := Real.rpow_lt_one hc0.le hc1 hpos
    exact div_neg_of_neg_of_pos (by linarith) hpos
  · have hneg : 1 - θ < 0 := by linarith
    have hgt := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hc0 hc1 hneg
    exact div_neg_of_pos_of_neg (by linarith) hneg

/-- Acemoglu, Exercise 5.2(1), MS p. 212: with deterministic wealth, `V(c₁, c₂) =
(g₁ + βg₂)^{α/(α-1)}` where `gᵢ = f(cᵢ)^{(α-1)/α}`; on the region where these are positive,
`V` is an increasing transformation of the time-separable `g₁ + βg₂` when `α > 1`, and of
`-(g₁ + βg₂)` when `0 < α < 1`. So the maximisers are those of a time-separable problem. -/
theorem exercise_5_2_monotone_transform {α z z' : ℝ} (hz : 0 < z) (hz' : 0 < z') :
    (1 < α → (z ^ (α / (α - 1)) ≤ z' ^ (α / (α - 1)) ↔ z ≤ z')) ∧
    (0 < α → α < 1 → (z ^ (α / (α - 1)) ≤ z' ^ (α / (α - 1)) ↔ z' ≤ z)) := by
  refine ⟨fun hα => Real.rpow_le_rpow_iff hz.le hz'.le (div_pos (by linarith) (by linarith)),
    fun hα0 hα1 => Real.rpow_le_rpow_iff_of_neg hz hz' (div_neg_of_pos_of_neg hα0 (by linarith))⟩

theorem timeCons_felicity_hasDerivAt {θ c : ℝ} (hθ : θ ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun x : ℝ => (x ^ (1 - θ) - 1) / (1 - θ)) (c ^ (-θ)) c := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hc.ne')).sub_const 1).div_const
    (1 - θ)
  convert h using 1
  have h1 : (1 - θ) ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  rw [show 1 - θ - 1 = -θ by ring]
  field_simp

/-- Acemoglu, Exercise 5.2(1), MS p. 212 (Euler equation): with deterministic wealth `W`,
interest rate `r > -1`, `f(c) = (c^{1-θ} - 1)/(1-θ)`, `k = (α-1)/α ≠ 0` and `g = f^k`, if `c₁`
is a local maximiser of `g(c₁) + βg((1+r)(W - c₁))` (consumption on the budget line) with
`c₁, c₂ = (1+r)(W - c₁)` in the region `f > 0`, then
`f(c₁)^{k-1} c₁^{-θ} = β(1+r) f(c₂)^{k-1} c₂^{-θ}`. -/
theorem exercise_5_2_1 {θ α β r W c1 : ℝ} (hθ : θ ≠ 1) (hk : (α - 1) / α ≠ 0)
    (hc1 : 0 < c1) (hc2 : 0 < (1 + r) * (W - c1))
    (hf1 : 0 < (c1 ^ (1 - θ) - 1) / (1 - θ))
    (hf2 : 0 < (((1 + r) * (W - c1)) ^ (1 - θ) - 1) / (1 - θ))
    (hmax : IsLocalMax (fun x : ℝ => ((x ^ (1 - θ) - 1) / (1 - θ)) ^ ((α - 1) / α) +
      β * ((((1 + r) * (W - x)) ^ (1 - θ) - 1) / (1 - θ)) ^ ((α - 1) / α)) c1) :
    ((c1 ^ (1 - θ) - 1) / (1 - θ)) ^ ((α - 1) / α - 1) * c1 ^ (-θ) =
      β * (1 + r) * ((((1 + r) * (W - c1)) ^ (1 - θ) - 1) / (1 - θ)) ^ ((α - 1) / α - 1) *
        ((1 + r) * (W - c1)) ^ (-θ) := by
  set k := (α - 1) / α
  set c2 := (1 + r) * (W - c1)
  have hd1 := (timeCons_felicity_hasDerivAt hθ hc1).rpow_const (p := k) (Or.inl hf1.ne')
  have hlin : HasDerivAt (fun x : ℝ => (1 + r) * (W - x)) (-(1 + r)) c1 := by
    simpa using ((hasDerivAt_id c1).const_sub W).const_mul (1 + r)
  have hd2 := ((timeCons_felicity_hasDerivAt hθ hc2).rpow_const (p := k)
    (Or.inl hf2.ne')).comp c1 hlin
  have hsum := hd1.add (hd2.const_mul β)
  have h0 := hmax.hasDerivAt_eq_zero hsum
  have : k * (((c1 ^ (1 - θ) - 1) / (1 - θ)) ^ (k - 1) * c1 ^ (-θ) -
      β * (1 + r) * (((c2 ^ (1 - θ) - 1) / (1 - θ)) ^ (k - 1) * c2 ^ (-θ))) = 0 := by
    linear_combination h0
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hk
  · linear_combination h

end TimeConsistency

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The representative household (Acemoglu §5.2, Exercises 5.3, 5.4, 5.5, 5.11)

Positive representative household.
* `theorem_5_1` (Debreu-Mantel-Sonnenschein): any continuous `x : P_ε → ℝᴺ`, homogeneous of
  degree zero and satisfying Walras' law, is the aggregate **excess** demand on `P_ε` of an
  exchange economy with `N` households (MWG `proposition_17_E_3`).
  `theorem_5_1_printed_codomain_trivial`: with the printed codomain `ℝᴺ₊`, Walras' law forces
  `x = 0` on `P_ε`, so the printed theorem only covers the zero function.
* `theorem_5_2` (Gorman, finitely many households; = `exercise_5_3`): with Gorman indirect
  utilities `vᵢ(p, yᵢ) = aᵢ(p) + b(p) yᵢ` (MWG's hypotheses for Roy's identity), aggregate demand is
  the Roy's-identity demand `-(∇_p v)/(∂_y v)` of `v(p, y) = ∑ᵢ aᵢ(p) + b(p) y` at aggregate
  income `y = ∑ᵢ yᵢ`, and is invariant to redistributions (MWG `roy_gorman`,
  `proposition_4_B_1_sufficiency`).
* `theorem_5_2_continuum`: the book's version for a measure space `H` of households
  (`∫ aⁱ di`), with integrability of individual incomes and of `∇aⁱ(p)`, and (for the
  representative's Roy identity) differentiation under the integral sign;
  `theorem_5_2_continuum_gradient_instance`: that hypothesis holds for `aⁱ = cⁱ a₀`.
* `theorem_5_2_converse`: the converse stated in the text (MWG Proposition 4.B.1 necessity):
  if aggregate demand depends only on aggregate income for every income distribution (two or
  more households, demands differentiable in income), indirect utilities have the Gorman form
  with a common positive `b` (up to monotone transformations).

Normative representative household (Theorem 5.3, restated; see the notes).
* `theorem_5_3_1`: any outcome maximising `v = ∑ᵢ aⁱ(p) + b(p) ∑ᵢ yⁱ` over a feasible set of
  (price, income distribution) pairs is Pareto optimal.
* `theorem_5_3_2`: if `aⁱ(p) = aⁱ` is constant, `b > 0`, and the feasible set depends on
  incomes only through `y = ∑ᵢ yⁱ` (with `yⁱ ≥ 0`) -- as the book's market-clearing constraints
  do -- every Pareto optimal outcome maximises `v`.
  `theorem_5_3_2_nonconstant_a_fails`: without constant `aⁱ` this fails.
  `theorem_5_3_book`, `exercise_5_4`, `exercise_5_5`: the book's exchange economy, the version
  with production, and a continuum of commodities are instances.

* `exercise_5_11`: two groups with discount factors `β_A ≠ β_B` and log utility: aggregate
  saving is not a function of aggregate income, so the economy admits no (positive)
  representative household; with `β_A = β_B` it does (`exercise_5_11_equal_discount`).
-/

namespace Acemoglu.Foundations

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.AggregateDemand MWG.PositiveEquilibriumTheory
open MWG.GeneralEquilibriumExamples MeasureTheory Finset

section RepresentativeHousehold

/-! ### Theorem 5.1 (Debreu-Mantel-Sonnenschein) -/

/-- Acemoglu, Theorem 5.1 (Debreu-Mantel-Sonnenschein), MS p. 183, corrected codomain: for
`ε > 0`, any `x : P_ε → ℝᴺ` continuous on `P_ε = {p ∈ ℝᴺ₊ : p_j/p_{j'} ≥ ε}`, homogeneous of
degree zero and satisfying Walras' law is the aggregate excess demand on `P_ε` of an exchange
economy with `N < ∞` commodities and `N` households (consumption sets `ℝᴺ₊`, endowments `≫ 0`,
continuous, convex, strongly monotone preferences, single-valued demands). From MWG Proposition
17.E.3. -/
theorem theorem_5_1 {N : ℕ} {ε : ℝ} (hε : 0 < ε) {x : (Fin N → ℝ) → Fin N → ℝ}
    (hc : ContinuousOn x (pEps N ε)) (hH : ∀ p ∈ pEps N ε, ∀ α : ℝ, 0 < α → x (α • p) = x p)
    (hW : ∀ p ∈ pEps N ε, p ⬝ᵥ x p = 0) :
    ∃ E : ExchangeEconomy (Fin N) N, (∀ i, E.X i = nonnegOrthant N) ∧
      (∀ i, StrictlyPositive (E.ω i)) ∧
      (∀ i, Continuous (E.u i) ∧ UtilityStronglyMonotone (E.u i) ∧
        PrefConvex (nonnegOrthant N) (utilityPref (E.u i))) ∧
      ∀ p ∈ pEps N ε, (∀ i, ∃ y, E.demand i p = {y}) ∧ excessDemand E p = x p :=
  proposition_17_E_3 hε hc hH hW

/-- Acemoglu, Theorem 5.1, MS p. 183, **as printed** (codomain `ℝᴺ₊`): a function on `P_ε`
with nonnegative values that satisfies Walras' law vanishes on `P_ε`, because prices in `P_ε`
are strictly positive. So the printed theorem says nothing beyond `x = 0`. -/
theorem theorem_5_1_printed_codomain_trivial {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : (Fin N → ℝ) → Fin N → ℝ} (hpos : ∀ p ∈ pEps N ε, ∀ j, 0 ≤ x p j)
    (hW : ∀ p ∈ pEps N ε, p ⬝ᵥ x p = 0) : ∀ p ∈ pEps N ε, x p = 0 := by
  intro p hp
  have hterm : ∀ j, 0 ≤ p j * x p j := fun j =>
    mul_nonneg (pEps_pos hε hp j).le (hpos p hp j)
  have hsum : ∑ j, p j * x p j = 0 := hW p hp
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 hsum j (mem_univ j)
  exact (mul_eq_zero.1 this).resolve_left (pEps_pos hε hp j).ne'

/-! ### Theorem 5.2 (Gorman aggregation) -/

/-- Roy's-identity demand of an indirect utility `v(p, y) = A(p) + b(p) y`:
`x(p, y) = -(∇A(p) + y ∇b(p))/b(p)`. -/
noncomputable def repHH_royDemand {L : ℕ} (A b : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (y : ℝ) :
    Fin L → ℝ :=
  -(b p)⁻¹ • (gradientVec (fderiv ℝ A p) + y • gradientVec (fderiv ℝ b p))

theorem repHH_gradientVec_sum {L I : ℕ} (f : Fin I → (Fin L → ℝ) →L[ℝ] ℝ) :
    gradientVec (∑ i, f i) = ∑ i, gradientVec (f i) := by
  funext n
  simp [gradientVec]

/-- Acemoglu, Theorem 5.2 (Gorman's aggregation theorem), MS p. 184, for finitely many households
(this is also `exercise_5_3`). Suppose household `i`'s utility `uᵢ` (continuous on `ℝᴺ₊`,
locally nonsatiated, strictly convex preferences) has the Gorman indirect utility
`vᵢ(p, yᵢ) = aᵢ(p) + b(p) yᵢ` with `aᵢ`, `b` differentiable at `p ≫ 0` and `b ≠ 0`, and `xᵢ` is a
demand function generated by `uᵢ`. Then aggregate demand at any `p ≫ 0` and incomes `yᵢ > 0` is
the Roy's-identity demand of the representative indirect utility `v(p, y) = ∑ᵢ aᵢ(p) + b(p) y`
at `y = ∑ᵢ yᵢ`, and aggregate demand is invariant to redistributions. -/
theorem theorem_5_2 {N I : ℕ} {us : Fin I → (Fin N → ℝ) → ℝ}
    {rs : Fin I → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i))
    {a : Fin I → (Fin N → ℝ) → ℝ} {b : (Fin N → ℝ) → ℝ}
    (hG : ∀ i, GormanForm (indirectUtility (us i)) (a i) b)
    (ha : ∀ i p, StrictlyPositive p → DifferentiableAt ℝ (a i) p)
    (hb : ∀ p, StrictlyPositive p → DifferentiableAt ℝ b p) (hb0 : ∀ p, b p ≠ 0)
    {xs : Fin I → DemandFunction N}
    (hxs : ∀ i p w, PWDomain p w → xs i p w ∈ walrasianDemand (us i) p w) :
    (∀ p ys, StrictlyPositive p → (∀ i, 0 < ys i) →
      aggDemand xs p ys = repHH_royDemand (fun q => ∑ i, a i q) b p (∑ i, ys i)) ∧
    RedistributionInvariant xs := by
  refine ⟨fun p ys hp hys => ?_,
    (proposition_4_B_1_sufficiency hrep hu hlns hsc hG ha hb hb0 hxs).2⟩
  have hind : ∀ i, xs i p (ys i) =
      -(b p)⁻¹ • (gradientVec (fderiv ℝ (a i) p) + ys i • gradientVec (fderiv ℝ b p)) :=
    fun i => roy_gorman (hrep i) (hu i) (hlns i) (hsc i) (hG i) ⟨hp, hys i⟩
      (ha i p hp).hasFDerivAt (hb p hp).hasFDerivAt (hb0 p) (hxs i p (ys i) ⟨hp, hys i⟩)
  have hsum : HasFDerivAt (fun q => ∑ i, a i q) (∑ i, fderiv ℝ (a i) p) p :=
    HasFDerivAt.fun_sum fun i _ => (ha i p hp).hasFDerivAt
  unfold aggDemand repHH_royDemand
  rw [hsum.fderiv, repHH_gradientVec_sum, sum_congr rfl fun i _ => hind i, ← smul_sum,
    sum_add_distrib, sum_smul]

/-- Acemoglu, Exercise 5.3, MS p. 212: prove Theorem 5.2 (see `theorem_5_2`). -/
theorem exercise_5_3 {N I : ℕ} {us : Fin I → (Fin N → ℝ) → ℝ}
    {rs : Fin I → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i))
    {a : Fin I → (Fin N → ℝ) → ℝ} {b : (Fin N → ℝ) → ℝ}
    (hG : ∀ i, GormanForm (indirectUtility (us i)) (a i) b)
    (ha : ∀ i p, StrictlyPositive p → DifferentiableAt ℝ (a i) p)
    (hb : ∀ p, StrictlyPositive p → DifferentiableAt ℝ b p) (hb0 : ∀ p, b p ≠ 0)
    {xs : Fin I → DemandFunction N}
    (hxs : ∀ i p w, PWDomain p w → xs i p w ∈ walrasianDemand (us i) p w) :
    (∀ p ys, StrictlyPositive p → (∀ i, 0 < ys i) →
      aggDemand xs p ys = repHH_royDemand (fun q => ∑ i, a i q) b p (∑ i, ys i)) ∧
    RedistributionInvariant xs :=
  theorem_5_2 hrep hu hlns hsc hG ha hb hb0 hxs

/-- Acemoglu, Theorem 5.2, MS p. 184, for a measure space `(H, μ)` of households (the book's
`∫_{i ∈ H}`). Fix `p ≫ 0`. Each household has MWG's hypotheses for Roy's identity, the Gorman
form `vⁱ(p, yⁱ) = aⁱ(p) + b(p) yⁱ` with `aⁱ`, `b` differentiable at `p`, `b(p) ≠ 0`, income
`yⁱ > 0` and demand `xⁱ`. If `i ↦ ∇aⁱ(p)` and `i ↦ yⁱ` are integrable, aggregate demand is
`∫ xⁱ = -(∫ ∇aⁱ(p) + (∫ yⁱ) ∇b(p))/b(p)`, a function of aggregate income only; and if
`A = ∫ aⁱ` has gradient `∫ ∇aⁱ(p)` at `p` (differentiation under the integral), this is the
Roy's-identity demand of `v(p, y) = ∫ aⁱ(p) di + b(p) y` at `y = ∫ yⁱ di`. -/
theorem theorem_5_2_continuum {N : ℕ} {H : Type*} [MeasurableSpace H] (μ : Measure H)
    {us : H → (Fin N → ℝ) → ℝ} {rs : H → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i))
    {a : H → (Fin N → ℝ) → ℝ} {b : (Fin N → ℝ) → ℝ}
    (hG : ∀ i, GormanForm (indirectUtility (us i)) (a i) b) {p : Fin N → ℝ}
    (hp : StrictlyPositive p) (ha : ∀ i, DifferentiableAt ℝ (a i) p)
    (hb : DifferentiableAt ℝ b p) (hb0 : b p ≠ 0) {y : H → ℝ} (hy : ∀ i, 0 < y i)
    {x : H → Fin N → ℝ} (hx : ∀ i, x i ∈ walrasianDemand (us i) p (y i))
    (hgi : Integrable (fun i => gradientVec (fderiv ℝ (a i) p)) μ) (hyi : Integrable y μ) :
    ∫ i, x i ∂μ = -(b p)⁻¹ • (∫ i, gradientVec (fderiv ℝ (a i) p) ∂μ +
        (∫ i, y i ∂μ) • gradientVec (fderiv ℝ b p)) ∧
    ∀ A' : (Fin N → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun q => ∫ i, a i q ∂μ) A' p →
      gradientVec A' = ∫ i, gradientVec (fderiv ℝ (a i) p) ∂μ →
      ∫ i, x i ∂μ = repHH_royDemand (fun q => ∫ i, a i q ∂μ) b p (∫ i, y i ∂μ) := by
  have hind : ∀ i, x i =
      -(b p)⁻¹ • (gradientVec (fderiv ℝ (a i) p) + y i • gradientVec (fderiv ℝ b p)) :=
    fun i => roy_gorman (hrep i) (hu i) (hlns i) (hsc i) (hG i) ⟨hp, hy i⟩
      (ha i).hasFDerivAt hb.hasFDerivAt hb0 (hx i)
  have hmain : ∫ i, x i ∂μ = -(b p)⁻¹ • (∫ i, gradientVec (fderiv ℝ (a i) p) ∂μ +
      (∫ i, y i ∂μ) • gradientVec (fderiv ℝ b p)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hind), integral_smul,
      integral_add hgi (hyi.smul_const _), integral_smul_const]
  refine ⟨hmain, fun A' hA hAg => ?_⟩
  rw [hmain, repHH_royDemand, hA.fderiv, hAg]

/-- Acemoglu, Theorem 5.2, MS p. 184, non-vacuity of the differentiation-under-the-integral
hypothesis of `theorem_5_2_continuum`: if `aⁱ(q) = cⁱ a₀(q)` and `a₀` is
differentiable at `p`, then `A = ∫ aⁱ` has derivative `(∫ c) a₀'(p)` at `p`, whose gradient is
`∫ ∇aⁱ(p)`. -/
theorem theorem_5_2_continuum_gradient_instance {N : ℕ} {H : Type*} [MeasurableSpace H]
    (μ : Measure H) (c : H → ℝ) {a0 : (Fin N → ℝ) → ℝ} {p : Fin N → ℝ}
    (ha0 : DifferentiableAt ℝ a0 p) :
    HasFDerivAt (fun q => ∫ i, c i * a0 q ∂μ) ((∫ i, c i ∂μ) • fderiv ℝ a0 p) p ∧
    gradientVec ((∫ i, c i ∂μ) • fderiv ℝ a0 p) =
      ∫ i, gradientVec (fderiv ℝ (fun q => c i * a0 q) p) ∂μ := by
  have hsmul : ∀ (r : ℝ) (f : (Fin N → ℝ) →L[ℝ] ℝ), gradientVec (r • f) = r • gradientVec f := by
    intro r f; funext n; simp [gradientVec]
  refine ⟨?_, ?_⟩
  · have h := ha0.hasFDerivAt.const_mul (∫ i, c i ∂μ)
    simp_rw [integral_mul_const]
    exact h
  · simp_rw [fderiv_const_mul ha0, hsmul]
    rw [integral_smul_const]

/-- Acemoglu, §5.2, MS p. 186 (the converse of Theorem 5.2, stated in the text): with at least
two households whose demands (generated by utilities as in MWG) are differentiable in income, if
aggregate demand is invariant to every redistribution of income, then the indirect utilities
have (up to increasing transformations) the Gorman form `Aᵢ(p) + B(p) y` with a common `B > 0`.
From MWG Proposition 4.B.1 (necessity) and the invariance-implies-parallel-Engel-curves step. -/
theorem theorem_5_2_converse {N I : ℕ} (hI : 2 ≤ I) {us : Fin I → (Fin N → ℝ) → ℝ}
    {rs : Fin I → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i)) {xs : Fin I → DemandFunction N}
    (hxs : ∀ i p w, PWDomain p w → xs i p w ∈ walrasianDemand (us i) p w)
    (hdiff : ∀ i p, StrictlyPositive p → ∀ w, 0 < w → DifferentiableAt ℝ (xs i p) w)
    (hinv : RedistributionInvariant xs) :
    ∃ (A : Fin I → (Fin N → ℝ) → ℝ) (B : (Fin N → ℝ) → ℝ), (∀ p, StrictlyPositive p → 0 < B p) ∧
      ∀ i p w p' w', PWDomain p w → PWDomain p' w' →
        (indirectUtility (us i) p w ≤ indirectUtility (us i) p' w' ↔
          A i p + B p * w ≤ A i p' + B p' * w') :=
  proposition_4_B_1_necessity hrep hu hlns hsc hxs (parallel_of_invariant hI hdiff hinv)

/-! ### Theorem 5.3 (normative representative household), restated -/

variable {H P : Type*}

/-- Utility of household `i` at the outcome `(p, y)` (prices, income distribution) under Gorman
preferences: `vⁱ(p, yⁱ) = aⁱ(p) + b(p) yⁱ`. -/
def repHH_gormanUtility (a : H → P → ℝ) (b : P → ℝ) (i : H) (ω : P × (H → ℝ)) : ℝ :=
  a i ω.1 + b ω.1 * ω.2 i

/-- The representative household's indirect utility `v(p, y) = ∑ᵢ aⁱ(p) + b(p) ∑ᵢ yⁱ`. -/
def repHH_repUtility [Fintype H] (a : H → P → ℝ) (b : P → ℝ) (ω : P × (H → ℝ)) : ℝ :=
  ∑ i, a i ω.1 + b ω.1 * ∑ i, ω.2 i

/-- Pareto optimality of an outcome in a feasible set `Ω` for the utilities `v`. -/
def repHH_ParetoOptimal (v : H → P × (H → ℝ) → ℝ) (Ω : Set (P × (H → ℝ)))
    (ω : P × (H → ℝ)) : Prop :=
  ω ∈ Ω ∧ ¬ ∃ ω' ∈ Ω, (∀ i, v i ω ≤ v i ω') ∧ ∃ i, v i ω < v i ω'

/-- Acemoglu, Theorem 5.3(1), MS p. 186, restated: with Gorman preferences and finitely many
households, any feasible outcome maximising the representative household's
`v(p, y) = ∑ᵢ aⁱ(p) + b(p) ∑ᵢ yⁱ` over the feasible set is Pareto optimal (since `v = ∑ᵢ vⁱ`). -/
theorem theorem_5_3_1 [Fintype H] (a : H → P → ℝ) (b : P → ℝ) (Ω : Set (P × (H → ℝ)))
    {ω : P × (H → ℝ)} (hω : ω ∈ Ω)
    (hmax : ∀ ω' ∈ Ω, repHH_repUtility a b ω' ≤ repHH_repUtility a b ω) :
    repHH_ParetoOptimal (repHH_gormanUtility a b) Ω ω := by
  refine ⟨hω, ?_⟩
  rintro ⟨ω', hω', hle, i, hlt⟩
  have hsum : ∀ ω'', repHH_repUtility a b ω'' = ∑ j, repHH_gormanUtility a b j ω'' := by
    intro ω''
    simp [repHH_repUtility, repHH_gormanUtility, sum_add_distrib, mul_sum]
  have := sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
  rw [← hsum, ← hsum] at this
  linarith [hmax ω' hω']

/-- The feasible outcomes when the constraints restrict incomes only through their total:
`{(p, y) : yⁱ ≥ 0 for all i, C(p, ∑ᵢ yⁱ)}` (the book's observation below (5.7)). -/
def repHH_totalConstraintSet [Fintype H] (C : P → ℝ → Prop) : Set (P × (H → ℝ)) :=
  {ω | (∀ i, 0 ≤ ω.2 i) ∧ C ω.1 (∑ i, ω.2 i)}

/-- Acemoglu, Theorem 5.3(2), MS p. 186, restated and with the hypothesis `b > 0` that the proof
needs: if `aⁱ(p) = aⁱ` does not depend on prices, `b(p) > 0`, and the feasible set depends on
incomes `yⁱ ≥ 0` only through their total, then every Pareto optimal outcome maximises the
representative household's `v(p, y) = ∑ᵢ aⁱ + b(p) ∑ᵢ yⁱ` over the feasible set. (If some
outcome had a higher `b(p')y'`, redistributing `y'` at `p'` would make everyone better off.) -/
theorem theorem_5_3_2 [Fintype H] [Nonempty H] (a : H → ℝ) (b : P → ℝ) (hb : ∀ p, 0 < b p)
    (C : P → ℝ → Prop) {ω : P × (H → ℝ)}
    (hPO : repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b)
      (repHH_totalConstraintSet C) ω) :
    ∀ ω' ∈ repHH_totalConstraintSet C,
      repHH_repUtility (fun i _ => a i) b ω' ≤ repHH_repUtility (fun i _ => a i) b ω := by
  classical
  intro ω' hω'
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨⟨hy0, -⟩, hnot⟩ := hPO
  obtain ⟨p, y⟩ := ω
  obtain ⟨p', y'⟩ := ω'
  simp only [repHH_repUtility] at hlt
  set n : ℝ := (Fintype.card H : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set ε := (b p' * ∑ i, y' i - b p * ∑ i, y i) / n with hε
  have hε0 : 0 < ε := div_pos (by linarith) hn0
  set y'' : H → ℝ := fun i => (b p * y i + ε) / b p' with hy''
  have hb' := hb p'
  have hsum'' : ∑ i, y'' i = ∑ i, y' i := by
    simp only [hy'', ← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    rw [← hn, hε]
    field_simp
    ring
  refine hnot ⟨(p', y''), ⟨fun i => ?_, ?_⟩, fun i => ?_, ?_⟩
  · exact div_nonneg (by nlinarith [hy0 i, hb p]) hb'.le
  · simp only
    rw [hsum'']
    exact hω'.2
  · simp only [repHH_gormanUtility, hy'']
    rw [mul_div_cancel₀ _ hb'.ne']
    linarith
  · obtain ⟨i⟩ := ‹Nonempty H›
    refine ⟨i, ?_⟩
    simp only [repHH_gormanUtility, hy'']
    rw [mul_div_cancel₀ _ hb'.ne']
    linarith

/-- Acemoglu, Theorem 5.3(2), MS p. 186: the hypothesis that `aⁱ` does not depend on prices
cannot be dropped. Two households, two price vectors (`false`, `true`), `b = 1`, aggregate income
`1`; `a(false) = (0, 0)`, `a(true) = (10, -5)`. The outcome `(false, (0, 1))` is Pareto optimal,
but the representative's utility there (`1`) is below that at `(true, (1, 0))` (`6`). -/
theorem theorem_5_3_2_nonconstant_a_fails :
    ∃ (a : Fin 2 → Bool → ℝ) (b : Bool → ℝ) (C : Bool → ℝ → Prop) (ω ω' : Bool × (Fin 2 → ℝ)),
      (∀ p, 0 < b p) ∧
      repHH_ParetoOptimal (repHH_gormanUtility a b) (repHH_totalConstraintSet C) ω ∧
      ω' ∈ repHH_totalConstraintSet C ∧ repHH_repUtility a b ω < repHH_repUtility a b ω' := by
  refine ⟨fun i p => if p then (if i = 0 then 10 else -5) else 0, fun _ => 1,
    fun _ Y => Y = 1, (false, ![0, 1]), (true, ![1, 0]), fun _ => one_pos, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨⟨p', y'⟩, ⟨hy0, hC⟩, hle, i, hlt⟩
    simp only [Fin.sum_univ_two] at hC
    have h0 := hle 0
    have h1 := hle 1
    cases p' <;> simp [repHH_gormanUtility] at h0 h1 hlt
    · fin_cases i <;> simp at hlt <;> linarith
    · have := hy0 0
      simp only at this
      linarith
  · refine ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
  · simp [repHH_repUtility, Fin.sum_univ_two]
    norm_num

/-- Acemoglu, Theorem 5.3, MS p. 186, proof: the book's constraint set for an exchange economy
with endowment `ω`, written on `(p, y)`: `p ≥ 0`, market clearing via Roy's identity
`-(∑ᵢ ∂aⁱ/∂p_j + (∂b/∂p_j) y) = b(p) ω_j`, and `p · ω = y`. It depends on incomes only through
`y = ∑ᵢ yⁱ`. -/
def repHH_bookConstraint {N : ℕ} {I : Type*} [Fintype I] (a : I → (Fin N → ℝ) → ℝ)
    (b : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ) (p : Fin N → ℝ) (Y : ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧
    (∀ j, -(∑ i, fderiv ℝ (a i) p (Pi.single j 1) + fderiv ℝ b p (Pi.single j 1) * Y) =
      b p * ω j) ∧ p ⬝ᵥ ω = Y

/-- Acemoglu, Theorem 5.3, MS p. 186, for the book's exchange economy with price-independent
`aⁱ` and `b > 0`: an outcome maximising `v` on the book's constraint set is Pareto optimal, and
every Pareto optimum maximises `v`. -/
theorem theorem_5_3_book {N : ℕ} {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
    (b : (Fin N → ℝ) → ℝ) (hb : ∀ p, 0 < b p) (ω₀ : Fin N → ℝ) (o : (Fin N → ℝ) × (I → ℝ)) :
    let Ω := repHH_totalConstraintSet (repHH_bookConstraint (fun i _ => a i) b ω₀)
    (o ∈ Ω → (∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤
        repHH_repUtility (fun i _ => a i) b o) →
      repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o) ∧
    (repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o →
      ∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) :=
  ⟨fun ho hmax => theorem_5_3_1 _ b _ ho hmax, fun hPO => theorem_5_3_2 a b hb _ hPO⟩

/-- Acemoglu, Exercise 5.4, MS p. 212: Theorem 5.3 with production. With a production set
`Yₚ`, the constraints become market clearing `-(∂b/∂p_j) y = b(p)(ω_j + z_j)` (Roy's identity;
`∂aⁱ/∂p_j = 0` as `aⁱ` is constant) for some feasible net supply `z`, and `y = p · (ω + z)`;
they still restrict incomes only through their total, so both parts of `theorem_5_3_book`
hold. -/
theorem exercise_5_4 {N : ℕ} {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
    (b : (Fin N → ℝ) → ℝ) (hb : ∀ p, 0 < b p) (ω₀ : Fin N → ℝ) (Yp : Set (Fin N → ℝ))
    (o : (Fin N → ℝ) × (I → ℝ)) :
    let C : (Fin N → ℝ) → ℝ → Prop := fun p Y => (∀ j, 0 ≤ p j) ∧ ∃ z ∈ Yp,
      (∀ j, -(fderiv ℝ b p (Pi.single j 1) * Y) = b p * (ω₀ j + z j)) ∧
        p ⬝ᵥ (ω₀ + z) = Y
    let Ω := repHH_totalConstraintSet (H := I) C
    (o ∈ Ω → (∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤
        repHH_repUtility (fun i _ => a i) b o) →
      repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o) ∧
    (repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o →
      ∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) :=
  ⟨fun ho hmax => theorem_5_3_1 _ b _ ho hmax, fun hPO => theorem_5_3_2 a b hb _ hPO⟩

/-- Acemoglu, Exercise 5.5, MS p. 212 (partial): Theorem 5.3 with a continuum of commodities.
Prices are functions `p : [0, 1] → ℝ` (any price space works); for any market-clearing
predicate `C(p, y)` that restricts incomes only through their total, both parts of Theorem 5.3
hold. (Deriving `C` from Roy's identity in a function space is not formalised.) -/
theorem exercise_5_5 {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
    (b : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ) (hb : ∀ p, 0 < b p)
    (C : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ → Prop) (o : (Set.Icc (0 : ℝ) 1 → ℝ) × (I → ℝ)) :
    (o ∈ repHH_totalConstraintSet C → (∀ o' ∈ repHH_totalConstraintSet C,
        repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) →
      repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b)
        (repHH_totalConstraintSet C) o) ∧
    (repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b)
        (repHH_totalConstraintSet C) o →
      ∀ o' ∈ repHH_totalConstraintSet C,
        repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) :=
  ⟨fun ho hmax => theorem_5_3_1 _ b _ ho hmax, fun hPO => theorem_5_3_2 a b hb _ hPO⟩

/-! ### Exercise 5.11 -/

/-- Optimal saving `s ∈ (0, y)` of a household with log utility `log(y - s) + β log(R s)`. -/
def repHH_IsOptSaving (β R y s : ℝ) : Prop :=
  0 < s ∧ s < y ∧ ∀ s' : ℝ, 0 < s' → s' < y →
    Real.log (y - s') + β * Real.log (R * s') ≤ Real.log (y - s) + β * Real.log (R * s)

/-- Acemoglu, Exercise 5.11, MS p. 213: with log utility, `β, R, y > 0`, the optimal saving is
unique and equals `s = β y/(1 + β)`. -/
theorem repHH_isOptSaving_iff {β R y : ℝ} (hβ : 0 < β) (hR : 0 < R) (hy : 0 < y) (s : ℝ) :
    repHH_IsOptSaving β R y s ↔ s = β * y / (1 + β) := by
  set ss := β * y / (1 + β) with hss
  have hss0 : 0 < ss := by positivity
  have hssy : ss < y := by rw [hss, div_lt_iff₀ (by linarith)]; nlinarith
  -- the value at any `s'` is at most the value at `ss`, strictly if `s' ≠ ss`
  have key : ∀ s', 0 < s' → s' < y → s' ≠ ss →
      Real.log (y - s') + β * Real.log (R * s') < Real.log (y - ss) + β * Real.log (R * ss) := by
    intro s' h0 h1 hne
    have hA : Real.log ((y - s') / (y - ss)) ≤ (y - s') / (y - ss) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have hB : Real.log (s' / ss) < s' / ss - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos h0 hss0) (by
        intro h; exact hne (by field_simp at h; linarith))
    rw [Real.log_div (by linarith) (by linarith)] at hA
    rw [Real.log_div h0.ne' hss0.ne'] at hB
    have hlogR : Real.log (R * s') - Real.log (R * ss) = Real.log s' - Real.log ss := by
      rw [Real.log_mul hR.ne' h0.ne', Real.log_mul hR.ne' hss0.ne']; ring
    have hiden : (y - s') / (y - ss) - 1 + β * (s' / ss - 1) = 0 := by
      rw [hss]; field_simp; ring
    nlinarith
  constructor
  · rintro ⟨h0, h1, hopt⟩
    by_contra hne
    exact absurd (hopt ss hss0 hssy) (not_le.2 (key s h0 h1 hne))
  · rintro rfl
    refine ⟨hss0, hssy, fun s' h0 h1 => ?_⟩
    by_cases h : s' = ss
    · rw [h]
    · exact (key s' h0 h1 h).le

/-- Acemoglu, Exercise 5.11, MS p. 213: `N_A` households with discount factor `β_A` and `N_B`
with `β_B ≠ β_A`, log utility, incomes `y_A`, `y_B` and gross return `R`. Whatever optimal
savings the households choose, aggregate saving `N_A s_A + N_B s_B` is not a function of aggregate
income `N_A y_A + N_B y_B`: the economy admits no representative household. -/
theorem exercise_5_11 {βA βB R NA NB : ℝ} (hA : 0 < βA) (hB : 0 < βB) (hne : βB ≠ βA)
    (hR : 0 < R) (hNA : 0 < NA) (hNB : 0 < NB) (sA sB : ℝ → ℝ)
    (hsA : ∀ y, 0 < y → repHH_IsOptSaving βA R y (sA y))
    (hsB : ∀ y, 0 < y → repHH_IsOptSaving βB R y (sB y)) :
    ¬ ∃ Φ : ℝ → ℝ, ∀ yA yB, 0 < yA → 0 < yB → NA * sA yA + NB * sB yB = Φ (NA * yA + NB * yB) := by
  rintro ⟨Φ, hΦ⟩
  have e := fun y hy => (repHH_isOptSaving_iff hA hR hy (sA y)).1 (hsA y hy)
  have f := fun y hy => (repHH_isOptSaving_iff hB hR hy (sB y)).1 (hsB y hy)
  have h1 := hΦ (2 / NA) (1 / NB) (by positivity) (by positivity)
  have h2 := hΦ (1 / NA) (2 / NB) (by positivity) (by positivity)
  have htot : NA * (2 / NA) + NB * (1 / NB) = NA * (1 / NA) + NB * (2 / NB) := by
    field_simp; ring
  rw [htot, ← h2, e _ (by positivity), f _ (by positivity), e _ (by positivity),
    f _ (by positivity)] at h1
  have hkey : βA / (1 + βA) = βB / (1 + βB) := by
    field_simp at h1 ⊢
    nlinarith
  apply hne
  field_simp at hkey
  linarith

/-- Acemoglu, Exercise 5.11, MS p. 213, the positive case: with a common discount factor,
aggregate saving is the function `Y ↦ βY/(1 + β)` of aggregate income. -/
theorem exercise_5_11_equal_discount {β R NA NB : ℝ} (hβ : 0 < β) (hR : 0 < R) (sA sB : ℝ → ℝ)
    (hsA : ∀ y, 0 < y → repHH_IsOptSaving β R y (sA y))
    (hsB : ∀ y, 0 < y → repHH_IsOptSaving β R y (sB y)) :
    ∀ yA yB, 0 < yA → 0 < yB →
      NA * sA yA + NB * sB yB = β * (NA * yA + NB * yB) / (1 + β) := by
  intro yA yB hyA hyB
  rw [(repHH_isOptSaving_iff hβ hR hyA _).1 (hsA yA hyA),
    (repHH_isOptSaving_iff hβ hR hyB _).1 (hsB yB hyB)]
  field_simp

end RepresentativeHousehold

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Infinite planning horizon (Acemoglu §5.3, Exercises 5.7 and 5.8(1))

Random death in discrete time.
* `infHor_survival_sum`: the finite summation-by-parts identity behind (5.9).
* `equation_5_9`: with a constant death probability `ν ∈ (0, 1]`, pure discount factor
  `β̂ ∈ [0, 1)`, `u(0) = 0` as the utility of death, and bounded felicity, expected lifetime
  utility `∑_s ν(1-ν)^s ∑_{t ≤ s} β̂ᵗ u(c(t))` (death after period `s` with probability
  `ν(1-ν)^s`) equals `∑_t (β̂(1-ν))ᵗ u(c(t))`: the effective discount factor is `β̂(1-ν)`.
* `equation_5_9_printed_false`: the first line of (5.9) as printed (consumption `c(t-1)` dated
  one period late) is not equal to the second line.

Random death in continuous time.
* `exercise_5_7`: with a Poisson death rate `ν > 0` (death time with density `ν e^{-νs}`) and
  discount rate `ρ ≥ 0`, expected utility `E ∫₀^τ e^{-ρt} u(c(t)) dt` equals
  `∫₀^∞ e^{-(ρ+ν)t} u(c(t)) dt`: the effective discount **rate** is `ρ + ν`.

Dynastic altruism.
* `section_5_3_dynastic_bellman`: if a bounded `V` solves the dynasty's Bellman equation
  `V(y) = max_{c + b ≤ y} {u(c) + βV(b + w)}` (with a maximising policy), then `V(y₀)` is the
  maximal value of `∑_t βᵗ u(c(t))` over feasible dynastic plans, attained by the policy plan.
  `section_5_3_dynastic_bellman_unique`: hence there is at most one bounded solution.
  `section_5_3_dynastic_bellman_instance`: `u(c) = min(c, 1)`, `w ≥ 1`,
  `V(y) = min(y, 1) + β/(1-β)` is a solution (non-vacuity).
* `exercise_5_8_1`: generation-specific felicities `u_t`: recursive (purely altruistic)
  utilities `U_t = u_t(c_t) + βU_{t+1}` that are bounded equal `∑_s βˢ u_{t+s}(c_{t+s})`, an
  infinite-horizon objective.
-/

namespace Acemoglu.Foundations

open Filter Topology MeasureTheory Set Finset

section InfiniteHorizon

/-! ### Random death in discrete time: (5.9) -/

/-- Acemoglu, §5.3, MS p. 189: realised lifetime utility `∑_{t ≤ s} β̂ᵗ u(c(t))` of an individual
alive in periods `0, …, s` and dead afterwards (death has utility `u(0) = 0`). -/
noncomputable def infHor_lifetimeUtility (βh : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ range (s + 1), βh ^ t * u (c t)

/-- Summation by parts behind (5.9): with survival probability `q` per period,
`∑_{s ≤ N} (1-q) qˢ ∑_{t ≤ s} a_t = ∑_{t ≤ N} qᵗ a_t - q^{N+1} ∑_{t ≤ N} a_t`. -/
theorem infHor_survival_sum (q : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ range (N + 1), (1 - q) * q ^ s * ∑ t ∈ range (s + 1), a t =
      ∑ t ∈ range (N + 1), q ^ t * a t - q ^ (N + 1) * ∑ t ∈ range (N + 1), a t := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun t => q ^ t * a t) (N + 1),
      sum_range_succ a (N + 1)]
    ring

theorem infHor_partial_bound {βh : ℝ} (hβ0 : 0 ≤ βh) (hβ1 : βh < 1) {f : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (n : ℕ) :
    |∑ t ∈ range n, βh ^ t * f t| ≤ M / (1 - βh) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hgeo : ∑ t ∈ range n, βh ^ t ≤ (1 - βh)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hβ0 hβ1]
    exact (summable_geometric_of_lt_one hβ0 hβ1).sum_le_tsum _ fun t _ => pow_nonneg hβ0 t
  calc |∑ t ∈ range n, βh ^ t * f t| ≤ ∑ t ∈ range n, |βh ^ t * f t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ range n, M * βh ^ t := by
        refine sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hβ0 t)
    _ = M * ∑ t ∈ range n, βh ^ t := (mul_sum _ _ _).symm
    _ ≤ M * (1 - βh)⁻¹ := mul_le_mul_of_nonneg_left hgeo hM0
    _ = M / (1 - βh) := (div_eq_mul_inv _ _).symm

theorem infHor_geom_summable {βh : ℝ} (hβ0 : 0 ≤ βh) (hβ1 : βh < 1) {f : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) : Summable fun t => βh ^ t * f t := by
  refine Summable.of_norm_bounded (g := fun t => M * βh ^ t)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hβ0 t)

/-- Acemoglu, equation (5.9), MS p. 189 (corrected): with death probability `ν ∈ (0, 1]` per
period, pure discount factor `β̂ ∈ [0, 1)`, utility of death `u(0) = 0` and bounded felicity,
the expected utility `∑_s ν(1-ν)^s ∑_{t ≤ s} β̂ᵗ u(c(t))` is `∑_t (β̂(1-ν))ᵗ u(c(t))`. -/
theorem equation_5_9 {βh ν : ℝ} (hβ0 : 0 ≤ βh) (hβ1 : βh < 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {u : ℝ → ℝ} {c : ℕ → ℝ} {M : ℝ} (hM : ∀ t, |u (c t)| ≤ M) :
    HasSum (fun s => ν * (1 - ν) ^ s * infHor_lifetimeUtility βh u c s)
      (∑' t, (βh * (1 - ν)) ^ t * u (c t)) := by
  set q := 1 - ν with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B := M / (1 - βh) with hB
  have hS : ∀ s, |infHor_lifetimeUtility βh u c s| ≤ B := fun s =>
    infHor_partial_bound hβ0 hβ1 hM (s + 1)
  have hsum : Summable fun s => ν * q ^ s * infHor_lifetimeUtility βh u c s := by
    refine Summable.of_norm_bounded (g := fun s => ν * B * q ^ s)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hν0, abs_of_nonneg (pow_nonneg hq0 s)]
    calc ν * q ^ s * |infHor_lifetimeUtility βh u c s| ≤ ν * q ^ s * B :=
          mul_le_mul_of_nonneg_left (hS s) (mul_nonneg hν0.le (pow_nonneg hq0 s))
      _ = ν * B * q ^ s := by ring
  have hβq0 : 0 ≤ βh * q := mul_nonneg hβ0 hq0
  have hβq1 : βh * q < 1 := by nlinarith
  have hA := (infHor_geom_summable hβq0 hβq1 hM).hasSum.tendsto_sum_nat
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  have hrew : ∀ N, ∑ s ∈ range (N + 1), ν * q ^ s * infHor_lifetimeUtility βh u c s =
      ∑ t ∈ range (N + 1), (βh * q) ^ t * u (c t) -
        q ^ (N + 1) * infHor_lifetimeUtility βh u c N := by
    intro N
    have h := infHor_survival_sum q (fun t => βh ^ t * u (c t)) N
    have hν : ν = 1 - q := by rw [hq]; ring
    simp only [infHor_lifetimeUtility]
    rw [hν]
    convert h using 2
    refine sum_congr rfl fun t _ => ?_
    rw [mul_pow]; ring
  simp_rw [hrew]
  have hzero : Tendsto (fun N => q ^ (N + 1) * infHor_lifetimeUtility βh u c N) atTop (𝓝 0) := by
    have hg : Tendsto (fun N : ℕ => B * q ^ (N + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul B
    refine squeeze_zero_norm (fun N => ?_) hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS N) (pow_nonneg hq0 _)
  simpa using ((tendsto_add_atTop_iff_nat 1).2 hA).sub hzero

/-- Acemoglu, (5.9), MS p. 189, the first line **as printed**: `u(c(0)) + β̂(1-ν)u(c(0)) +
β̂νu(0) + β̂²(1-ν)²u(c(1)) + β̂²(1-ν)νu(0) + ⋯`, i.e. the consumption paired with
`(β̂(1-ν))^{t+1}` is `c(t)` instead of `c(t+1)`. -/
noncomputable def equation_5_9_printed (βh ν : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  u (c 0) + ∑' t, ((βh * (1 - ν)) ^ (t + 1) * u (c t) + βh ^ (t + 1) * (1 - ν) ^ t * ν * u 0)

/-- Acemoglu, (5.9), MS p. 189: the printed first line does not equal `∑ (β̂(1-ν))ᵗ u(c(t))`,
even with `u(0) = 0`: with `β̂ = ν = 1/2`, `u = id`, `c = (1, 0, 0, …)` it is `5/4`, not `1`. -/
theorem equation_5_9_printed_false :
    ¬ ∀ (βh ν : ℝ), 0 < βh → βh < 1 → 0 < ν → ν < 1 → ∀ (u : ℝ → ℝ) (c : ℕ → ℝ), u 0 = 0 →
      equation_5_9_printed βh ν u c = ∑' t, (βh * (1 - ν)) ^ t * u (c t) := by
  intro h
  have hc := h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) id
    (Pi.single 0 1) rfl
  simp only [equation_5_9_printed, id] at hc
  rw [tsum_eq_single 0 (fun t ht => by simp [ht]),
    tsum_eq_single 0 (fun t ht => by simp [ht])] at hc
  norm_num at hc

/-! ### Random death in continuous time: Exercise 5.7 -/

/-- Acemoglu, Exercise 5.7, MS p. 213: with a constant (Poisson) death rate `ν > 0`, so that the
death time has density `ν e^{-νs}`, and a discount rate `ρ ≥ 0`, expected utility
`∫₀^∞ ν e^{-νs} (∫₀^s e^{-ρt} u(c(t)) dt) ds` equals `∫₀^∞ e^{-(ρ+ν)t} u(c(t)) dt`: the
individual behaves as an infinitely lived one with discount **rate** `ρ + ν` (the book says
"discount factor"). Here `f = u ∘ c` is continuous and bounded. -/
theorem exercise_5_7 {ρ ν : ℝ} (hρ : 0 ≤ ρ) (hν : 0 < ν) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    ∫ s in Ioi 0, ν * Real.exp (-ν * s) * ∫ t in Ioc 0 s, Real.exp (-ρ * t) * f t =
      ∫ t in Ioi 0, Real.exp (-(ρ + ν) * t) * f t := by
  set g : ℝ → ℝ := fun t => Real.exp (-ρ * t) * f t with hg
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hgb : ∀ t, 0 < t → |g t| ≤ M := by
    intro t ht
    rw [hg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-ρ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-ρ * t) * |f t| ≤ 1 * |f t| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM t
  set H : ℝ → ℝ → ℝ := fun s t => if 0 < t ∧ t < s then ν * Real.exp (-ν * s) * g t else 0
    with hH
  -- step 1: the inner integral
  have h1 : ∀ s, ∫ t in Ioi 0, H s t = ν * Real.exp (-ν * s) * ∫ t in Ioc 0 s, g t := by
    intro s
    have : (fun t => H s t) = (Ioo 0 s).indicator (fun t => ν * Real.exp (-ν * s) * g t) := by
      funext t
      simp only [hH, Set.indicator_apply, Set.mem_Ioo]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ioi_self, integral_const_mul,
      integral_Ioc_eq_integral_Ioo]
  -- step 3: the swapped inner integral
  have h3 : ∀ t ∈ Ioi (0 : ℝ), ∫ s in Ioi 0, H s t = Real.exp (-(ρ + ν) * t) * f t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have : (fun s => H s t) = (Ioi t).indicator (fun s => ν * Real.exp (-ν * s) * g t) := by
      funext s
      simp only [hH, Set.indicator_apply, Set.mem_Ioi, ht', true_and]
    rw [this, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi ht'.le), integral_mul_const, integral_const_mul]
    have hint := integral_exp_mul_Ioi (a := -ν) (by linarith) t
    rw [hint, hg]
    have hexp : Real.exp (-(ρ + ν) * t) = Real.exp (-ν * t) * Real.exp (-ρ * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    field_simp
  -- integrability on the product
  have hmeas : Measurable (Function.uncurry H) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul (hgc.comp continuous_snd) |>.measurable
  have hbound : Integrable
      (fun p : ℝ × ℝ => (ν * M * Real.exp (-(ν / 2) * p.1)) * Real.exp (-(ν / 2) * p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Integrable.mul_prod (f := fun s => ν * M * Real.exp (-(ν / 2) * s))
      (g := fun t => Real.exp (-(ν / 2) * t)) ?_ ?_
    · exact (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
    · exact exp_neg_integrableOn_Ioi 0 (by linarith)
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine hbound.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hH]
    split_ifs with hp
    · obtain ⟨ht, hts⟩ := hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hν, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-ν * p.1) ≤ Real.exp (-(ν / 2) * p.1) * Real.exp (-(ν / 2) * p.2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hgt := hgb p.2 ht
      have he0 := Real.exp_pos (-ν * p.1)
      calc ν * Real.exp (-ν * p.1) * |g p.2| ≤ ν * Real.exp (-ν * p.1) * M :=
            mul_le_mul_of_nonneg_left hgt (by positivity)
        _ ≤ ν * (Real.exp (-(ν / 2) * p.1) * Real.exp (-(ν / 2) * p.2)) * M := by
            gcongr
        _ = ν * M * Real.exp (-(ν / 2) * p.1) * Real.exp (-(ν / 2) * p.2) := by ring
    · simp only [norm_zero]; positivity
  calc ∫ s in Ioi 0, ν * Real.exp (-ν * s) * ∫ t in Ioc 0 s, Real.exp (-ρ * t) * f t
      = ∫ s in Ioi 0, ∫ t in Ioi 0, H s t := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [h1 s, hg]
    _ = ∫ t in Ioi 0, ∫ s in Ioi 0, H s t := integral_integral_swap hint
    _ = ∫ t in Ioi 0, Real.exp (-(ρ + ν) * t) * f t := setIntegral_congr_fun measurableSet_Ioi h3

/-! ### Dynastic altruism -/

/-- Income of the generation living at date `t` when bequests are `b` and each generation also
earns `w`: `y(0) = y₀`, `y(t+1) = b(t) + w` (Acemoglu, §5.3, MS p. 190). -/
def infHor_income (w y0 : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => b t + w

/-- A feasible dynastic plan: `c(t), b(t) ≥ 0` and `c(t) + b(t) ≤ y(t)` at every date. -/
def infHor_feasiblePlan (w y0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ c t ∧ 0 ≤ b t ∧ c t + b t ≤ infHor_income w y0 b t

/-- Incomes along the plan generated by a policy `g : y ↦ (c, b)`. -/
def infHor_policyIncome (g : ℝ → ℝ × ℝ) (w y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => (g (infHor_policyIncome g w y0 t)).2 + w

theorem infHor_income_nonneg {w y0 : ℝ} (hw : 0 ≤ w) (hy0 : 0 ≤ y0) {c b : ℕ → ℝ}
    (hplan : infHor_feasiblePlan w y0 c b) : ∀ t, 0 ≤ infHor_income w y0 b t
  | 0 => hy0
  | t + 1 => add_nonneg (hplan t).2.1 hw

/-- Acemoglu, §5.3, MS p. 190 (dynastic altruism): suppose `V` is bounded on `[0, ∞)`, `u` is
bounded on `[0, ∞)`, `β ∈ [0, 1)`, `w ≥ 0`, and `V` solves the Bellman equation
`V(y) = max_{c + b ≤ y} {u(c) + βV(b + w)}` with maximising policy `g`. Then for `y₀ ≥ 0`, the
plan generated by `g` is feasible and attains `∑ βᵗ u(c(t)) = V(y₀)`, and every feasible plan
has `∑ βᵗ u(c(t)) ≤ V(y₀)`: the dynasty maximises an infinite-horizon objective. -/
theorem section_5_3_dynastic_bellman {β w M K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hw : 0 ≤ w)
    {u V : ℝ → ℝ} (hu : ∀ c, 0 ≤ c → |u c| ≤ M) (hV : ∀ y, 0 ≤ y → |V y| ≤ K)
    (hBle : ∀ y c b, 0 ≤ c → 0 ≤ b → c + b ≤ y → u c + β * V (b + w) ≤ V y)
    {g : ℝ → ℝ × ℝ}
    (hg : ∀ y, 0 ≤ y → 0 ≤ (g y).1 ∧ 0 ≤ (g y).2 ∧ (g y).1 + (g y).2 ≤ y ∧
      V y = u (g y).1 + β * V ((g y).2 + w))
    {y0 : ℝ} (hy0 : 0 ≤ y0) :
    (infHor_feasiblePlan w y0 (fun t => (g (infHor_policyIncome g w y0 t)).1)
        (fun t => (g (infHor_policyIncome g w y0 t)).2) ∧
      ∑' t, β ^ t * u (g (infHor_policyIncome g w y0 t)).1 = V y0) ∧
    ∀ c b, infHor_feasiblePlan w y0 c b → ∑' t, β ^ t * u (c t) ≤ V y0 := by
  have hdisc : ∀ {x : ℕ → ℝ}, (∀ t, 0 ≤ x t) →
      Tendsto (fun T => β ^ T * V (x T)) atTop (𝓝 0) := by
    intro x hx
    have hK : Tendsto (fun T : ℕ => K * β ^ T) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul K
    refine squeeze_zero_norm (fun T => ?_) hK
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 T), mul_comm]
    exact mul_le_mul_of_nonneg_right (hV _ (hx T)) (pow_nonneg hβ0 T)
  set y := infHor_policyIncome g w y0 with hy
  have hynn : ∀ t, 0 ≤ y t := by
    intro t
    induction t with
    | zero => exact hy0
    | succ t ih => exact add_nonneg (hg _ ih).2.1 hw
  refine ⟨⟨fun t => ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hg (y t) (hynn t)
    refine ⟨h1, h2, ?_⟩
    cases t with
    | zero => exact h3
    | succ t => exact h3
  · have hiter : ∀ T, ∑ t ∈ range T, β ^ t * u (g (y t)).1 + β ^ T * V (y T) = V y0 := by
      intro T
      induction T with
      | zero => simp [hy, infHor_policyIncome]
      | succ T ih =>
        rw [sum_range_succ, ← ih, (hg (y T) (hynn T)).2.2.2]
        have : y (T + 1) = (g (y T)).2 + w := rfl
        rw [this]; ring
    have hsum := infHor_geom_summable hβ0 hβ1
      (fun t => hu _ (hg (y t) (hynn t)).1)
    have hlim := hsum.hasSum.tendsto_sum_nat.add (hdisc hynn)
    rw [add_zero] at hlim
    exact tendsto_nhds_unique hlim (by simp_rw [hiter]; exact tendsto_const_nhds)
  · intro c b hplan
    have hinc := infHor_income_nonneg hw hy0 hplan
    have hiter : ∀ T, ∑ t ∈ range T, β ^ t * u (c t) +
        β ^ T * V (infHor_income w y0 b T) ≤ V y0 := by
      intro T
      induction T with
      | zero => simp [infHor_income]
      | succ T ih =>
        refine le_trans ?_ ih
        rw [sum_range_succ]
        have hb := hBle (infHor_income w y0 b T) (c T) (b T) (hplan T).1 (hplan T).2.1
          (hplan T).2.2
        have hpow := pow_nonneg hβ0 T
        have : infHor_income w y0 b (T + 1) = b T + w := rfl
        rw [this, pow_succ]
        nlinarith
    have hsum := infHor_geom_summable hβ0 hβ1 (fun t => hu _ (hplan t).1)
    have hlim := hsum.hasSum.tendsto_sum_nat.add (hdisc hinc)
    rw [add_zero] at hlim
    exact le_of_tendsto' hlim hiter

/-- Acemoglu, §5.3, MS p. 190: a bounded solution of the dynasty's Bellman equation (with a
maximising policy) is unique on `[0, ∞)`, since it equals the maximal infinite-horizon value. -/
theorem section_5_3_dynastic_bellman_unique {β w M K K' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hw : 0 ≤ w) {u V V' : ℝ → ℝ} (hu : ∀ c, 0 ≤ c → |u c| ≤ M)
    (hV : ∀ y, 0 ≤ y → |V y| ≤ K) (hV' : ∀ y, 0 ≤ y → |V' y| ≤ K')
    (hBle : ∀ y c b, 0 ≤ c → 0 ≤ b → c + b ≤ y → u c + β * V (b + w) ≤ V y)
    (hBle' : ∀ y c b, 0 ≤ c → 0 ≤ b → c + b ≤ y → u c + β * V' (b + w) ≤ V' y)
    {g g' : ℝ → ℝ × ℝ}
    (hg : ∀ y, 0 ≤ y → 0 ≤ (g y).1 ∧ 0 ≤ (g y).2 ∧ (g y).1 + (g y).2 ≤ y ∧
      V y = u (g y).1 + β * V ((g y).2 + w))
    (hg' : ∀ y, 0 ≤ y → 0 ≤ (g' y).1 ∧ 0 ≤ (g' y).2 ∧ (g' y).1 + (g' y).2 ≤ y ∧
      V' y = u (g' y).1 + β * V' ((g' y).2 + w))
    {y0 : ℝ} (hy0 : 0 ≤ y0) : V y0 = V' y0 := by
  obtain ⟨⟨hp, hv⟩, hle⟩ := section_5_3_dynastic_bellman hβ0 hβ1 hw hu hV hBle hg hy0
  obtain ⟨⟨hp', hv'⟩, hle'⟩ := section_5_3_dynastic_bellman hβ0 hβ1 hw hu hV' hBle' hg' hy0
  exact le_antisymm (hv ▸ hle' _ _ hp) (hv' ▸ hle _ _ hp')

/-- Acemoglu, §5.3, MS p. 190, non-vacuity of `section_5_3_dynastic_bellman`: with
`u(c) = min(c, 1)` and `w ≥ 1`, `V(y) = min(y, 1) + β/(1-β)` solves the Bellman equation, with
policy "consume `min(y, 1)`, bequeath the rest". -/
theorem section_5_3_dynastic_bellman_instance {β w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hw : 1 ≤ w) :
    (∀ c : ℝ, 0 ≤ c → |min c 1| ≤ 1) ∧
    (∀ y : ℝ, 0 ≤ y → |min y 1 + β / (1 - β)| ≤ 1 + β / (1 - β)) ∧
    (∀ y c b : ℝ, 0 ≤ c → 0 ≤ b → c + b ≤ y →
      min c 1 + β * (min (b + w) 1 + β / (1 - β)) ≤ min y 1 + β / (1 - β)) ∧
    (∀ y : ℝ, 0 ≤ y → 0 ≤ min y 1 ∧ 0 ≤ y - min y 1 ∧ min y 1 + (y - min y 1) ≤ y ∧
      min y 1 + β / (1 - β) =
        min (min y 1) 1 + β * (min (y - min y 1 + w) 1 + β / (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hkey : β * (1 + β / (1 - β)) = β / (1 - β) := by field_simp; ring
  have hq : 0 ≤ β / (1 - β) := div_nonneg hβ0 h1β.le
  refine ⟨fun c hc => ?_, fun y hy => ?_, fun y c b hc hb hcb => ?_, fun y hy => ?_⟩
  · rw [abs_of_nonneg (le_min hc zero_le_one)]; exact min_le_right _ _
  · rw [abs_of_nonneg (add_nonneg (le_min hy zero_le_one) hq)]
    linarith [min_le_right y 1]
  · rw [min_eq_right (by linarith : (1 : ℝ) ≤ b + w), hkey]
    linarith [min_le_min_right 1 (show c ≤ y by linarith)]
  · refine ⟨le_min hy zero_le_one, by linarith [min_le_left y 1], by linarith, ?_⟩
    rw [min_eq_left (min_le_right y 1),
      min_eq_right (by linarith [min_le_left y 1] : (1 : ℝ) ≤ y - min y 1 + w), hkey]

/-- Acemoglu, Exercise 5.8(1), MS p. 213: if the felicity `u_t` of generation `t` may differ
across generations, purely altruistic recursive utilities `U_t = u_t(c_t) + βU_{t+1}` that are
bounded (with bounded felicities, `β ∈ [0, 1)`) are still infinite-horizon objectives:
`U_t = ∑_s βˢ u_{t+s}(c_{t+s})`. -/
theorem exercise_5_8_1 {β M K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u : ℕ → ℝ → ℝ} {c U : ℕ → ℝ}
    (hrec : ∀ t, U t = u t (c t) + β * U (t + 1)) (hU : ∀ t, |U t| ≤ K)
    (hu : ∀ t, |u t (c t)| ≤ M) (t : ℕ) :
    U t = ∑' s, β ^ s * u (t + s) (c (t + s)) := by
  have hiter : ∀ T, ∑ s ∈ range T, β ^ s * u (t + s) (c (t + s)) + β ^ T * U (t + T) = U t := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, ← ih, hrec (t + T), ← add_assoc t T 1, pow_succ]
      ring
  have hsum := infHor_geom_summable hβ0 hβ1 (fun s => hu (t + s))
  have hdisc : Tendsto (fun T => β ^ T * U (t + T)) atTop (𝓝 0) := by
    have hK : Tendsto (fun T : ℕ => K * β ^ T) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul K
    refine squeeze_zero_norm (fun T => ?_) hK
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 T), mul_comm]
    exact mul_le_mul_of_nonneg_right (hU _) (pow_nonneg hβ0 T)
  have hlim := hsum.hasSum.tendsto_sum_nat.add hdisc
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (by simp_rw [hiter]; exact tendsto_const_nhds) hlim

end InfiniteHorizon

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The representative firm (Acemoglu §5.4, Theorem 5.4)

* `theorem_5_4`: finitely many firms and `N < ∞` commodities, from MWG Proposition 5.E.1(ii)
  (`MWG.Production.proposition_5_E_1_ii`): the profit-maximising net supplies of the aggregate
  production set `Y = ∑_f Yᶠ` are exactly the sums of the firms' profit-maximising net supplies.
  No convexity is needed.
* `theorem_5_4_countable`: countably (indeed arbitrarily) many firms in a topological vector
  space of commodities, with a continuous linear price functional `p` and the aggregate set
  defined by **summable** families (`repFirm_aggSet`). Summability and continuity of `p` are the
  hypotheses the book omits when it swaps `p · ∑_f yᶠ = ∑_f p · yᶠ`.
* `theorem_5_4_countable_finiteDim`: the case `N < ∞`, countable `F`, `p·y` the dot product.
* `theorem_5_4_printed_false`: with `N = ∞` (sequences, coordinatewise convergence of `∑_f yᶠ`)
  and `p · y = ∑_j p_j y_j`, the "if" direction fails, even with convex production sets: the
  firms `Yᶠ = [0, e_f - e_{f+1}]` each earn zero profit everywhere at `p = (1, 1, …)`, so
  `0 = ∑_f 0` is a sum of profit maximisers, but `e₀ = ∑_f (e_f - e_{f+1}) ∈ Y` earns `1`.
-/

namespace Acemoglu.Foundations

open Filter Topology

section RepresentativeFirm

/-- Acemoglu, Theorem 5.4 (representative firm), MS p. 191, for finitely many firms `J` and
`N < ∞` commodities. With `Y = ∑_f Yᶠ`, for every price vector `p` a net supply `ŷ` maximises
profit on `Y` iff `ŷ = ∑_f ŷᶠ` with each `ŷᶠ` maximising profit on `Yᶠ`. (MWG Proposition
5.E.1(ii); convexity of `Yᶠ`, assumed in the book, is not used.) -/
theorem theorem_5_4 {N J : ℕ} (Ys : Fin J → Set (Fin N → ℝ)) (p : Fin N → ℝ) (ŷ : Fin N → ℝ) :
    ŷ ∈ MWG.Production.supply (MWG.Production.aggSet Ys) p ↔
      ∃ ys : Fin J → Fin N → ℝ, (∀ f, ys f ∈ MWG.Production.supply (Ys f) p) ∧
        ŷ = ∑ f, ys f := by
  rw [MWG.Production.proposition_5_E_1_ii]
  rfl

variable {F E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- Acemoglu, Theorem 5.4, MS p. 191 (proof): the aggregate production set
`Y = {∑_f yᶠ : yᶠ ∈ Yᶠ}`, read with the sum required to converge (unconditionally). -/
def repFirm_aggSet (Ys : F → Set E) : Set E :=
  {y | ∃ ys : F → E, (∀ f, ys f ∈ Ys f) ∧ HasSum ys y}

/-- Acemoglu, Theorem 5.4, MS p. 191: the profit-maximising net supplies `Ŷ(p)` of a production
set `Y` at the continuous linear price functional `p`. -/
def repFirm_supply (p : E →L[ℝ] ℝ) (Y : Set E) : Set E :=
  {y | y ∈ Y ∧ ∀ y' ∈ Y, p y' ≤ p y}

/-- Acemoglu, Theorem 5.4, MS p. 191: the set of (convergent) sums of profit maximisers. -/
def repFirm_aggSupply (p : E →L[ℝ] ℝ) (Ys : F → Set E) : Set E :=
  {y | ∃ ys : F → E, (∀ f, ys f ∈ repFirm_supply p (Ys f)) ∧ HasSum ys y}

/-- Acemoglu, Theorem 5.4 (representative firm), MS p. 191, corrected for countably many firms:
with commodities in a topological vector space, a **continuous** linear price functional `p`, and
`Y` the set of sums of **summable** families `yᶠ ∈ Yᶠ`, a net supply maximises profit on `Y` iff
it is the sum of a summable family of firm-level profit maximisers. -/
theorem theorem_5_4_countable [T2Space E] (Ys : F → Set E) (p : E →L[ℝ] ℝ) :
    repFirm_supply p (repFirm_aggSet Ys) = repFirm_aggSupply p Ys := by
  classical
  ext y
  constructor
  · rintro ⟨⟨ys, hys, hsum⟩, hmax⟩
    refine ⟨ys, fun k => ⟨hys k, fun y' hy' => ?_⟩, hsum⟩
    have hmem : y' - ys k + y ∈ repFirm_aggSet Ys := by
      refine ⟨Function.update ys k y', fun f => ?_, hsum.update k y'⟩
      by_cases hf : f = k
      · subst hf; simpa using hy'
      · simpa [Function.update_of_ne hf] using hys f
    have h := hmax _ hmem
    simp only [map_add, map_sub] at h
    linarith
  · rintro ⟨ys, hys, hsum⟩
    refine ⟨⟨ys, fun f => (hys f).1, hsum⟩, ?_⟩
    rintro y' ⟨ys', hys', hsum'⟩
    exact hasSum_le (fun f => (hys f).2 _ (hys' f)) (hsum'.mapL p) (hsum.mapL p)

/-- The dot product with a fixed price vector as a continuous linear functional. -/
noncomputable def repFirm_dotCLM {N : ℕ} (p : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => p ⬝ᵥ y
      map_add' := fun y y' => dotProduct_add p y y'
      map_smul' := fun c y => by simp [dotProduct_smul] }

/-- Acemoglu, Theorem 5.4, MS p. 191, for `N < ∞` commodities and a countable set `F` of
firms (with `∑_f yᶠ` required to converge): `ŷ ∈ Ŷ(p)` iff `ŷ = ∑_f ŷᶠ` with `ŷᶠ ∈ Ŷᶠ(p)`. -/
theorem theorem_5_4_countable_finiteDim {N : ℕ} [Countable F] (Ys : F → Set (Fin N → ℝ))
    (p : Fin N → ℝ) :
    repFirm_supply (repFirm_dotCLM p) (repFirm_aggSet Ys) =
      repFirm_aggSupply (repFirm_dotCLM p) Ys :=
  theorem_5_4_countable Ys _

/-- The pairing `p · y = ∑_j p_j y_j` with infinitely many commodities, as printed. -/
noncomputable def repFirm_seqPairing (p y : ℕ → ℝ) : ℝ := ∑' j, p j * y j

/-- Profit maximisers for the sequence pairing. -/
def repFirm_seqSupply (p : ℕ → ℝ) (Y : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {y | y ∈ Y ∧ ∀ y' ∈ Y, repFirm_seqPairing p y' ≤ repFirm_seqPairing p y}

/-- Sums (coordinatewise convergent) of profit maximisers for the sequence pairing. -/
def repFirm_seqAggSupply (p : ℕ → ℝ) (Ys : ℕ → Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {y | ∃ ys : ℕ → ℕ → ℝ, (∀ f, ys f ∈ repFirm_seqSupply p (Ys f)) ∧ HasSum ys y}

/-- The vector `e_f - e_{f+1}`. -/
noncomputable def repFirm_step (f : ℕ) : ℕ → ℝ :=
  Pi.single f (1 : ℝ) - Pi.single (f + 1) (1 : ℝ)

theorem repFirm_pairing_single (j : ℕ) :
    repFirm_seqPairing (fun _ => 1) (Pi.single j (1 : ℝ)) = 1 := by
  simp only [repFirm_seqPairing, one_mul]
  exact tsum_pi_single j 1

theorem repFirm_pairing_smul_step (t : ℝ) (f : ℕ) :
    repFirm_seqPairing (fun _ => 1) (t • repFirm_step f) = 0 := by
  simp only [repFirm_seqPairing, one_mul, repFirm_step, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, mul_sub]
  rw [((hasSum_pi_single f (1 : ℝ)).mul_left t).sub
    ((hasSum_pi_single (f + 1) (1 : ℝ)).mul_left t) |>.tsum_eq]
  ring

theorem repFirm_hasSum_step : HasSum repFirm_step (Pi.single 0 (1 : ℝ)) := by
  rw [Pi.hasSum]
  intro j
  have h : HasSum (fun f => repFirm_step f j)
      (∑ f ∈ Finset.range (j + 1), repFirm_step f j) := by
    refine hasSum_sum_of_ne_finset_zero fun f hf => ?_
    simp only [Finset.mem_range, not_lt] at hf
    simp [repFirm_step, show j ≠ f by omega, show j ≠ f + 1 by omega]
  have htel : ∑ f ∈ Finset.range (j + 1), repFirm_step f j =
      (Pi.single 0 (1 : ℝ) : ℕ → ℝ) j - (Pi.single (j + 1) (1 : ℝ) : ℕ → ℝ) j := by
    simp only [repFirm_step, Pi.sub_apply]
    exact Finset.sum_range_sub' (fun f => Pi.single f (1 : ℝ) j) (j + 1)
  rw [htel, Pi.single_eq_of_ne (show j ≠ j + 1 by omega), sub_zero] at h
  exact h

/-- Acemoglu, Theorem 5.4, MS p. 191, **printed version false** for `N = ∞`. With sequences of
commodities, `∑_f yᶠ` converging coordinatewise and profits `p · y = ∑_j p_j y_j`, the "if"
direction fails even for convex `Yᶠ`: there are convex production sets and `p ≥ 0` such that
some sum of firm-level profit maximisers is not profit maximising on `Y = ∑_f Yᶠ`. -/
theorem theorem_5_4_printed_false :
    ¬ ∀ (Ys : ℕ → Set (ℕ → ℝ)), (∀ f, Convex ℝ (Ys f)) → ∀ p : ℕ → ℝ, (∀ j, 0 ≤ p j) →
      repFirm_seqAggSupply p Ys ⊆
        repFirm_seqSupply p {y | ∃ ys : ℕ → ℕ → ℝ, (∀ f, ys f ∈ Ys f) ∧ HasSum ys y} := by
  intro h
  let Ys : ℕ → Set (ℕ → ℝ) := fun f => segment ℝ 0 (repFirm_step f)
  have hzero : ∀ f, ∀ y ∈ Ys f, repFirm_seqPairing (fun _ => 1) y = 0 := by
    intro f y hy
    obtain ⟨t, -, hty⟩ : y ∈ AffineMap.lineMap (0 : ℕ → ℝ) (repFirm_step f) ''
        Set.Icc (0 : ℝ) 1 := by
      rw [← segment_eq_image_lineMap ℝ (0 : ℕ → ℝ)]; exact hy
    rw [← hty, AffineMap.lineMap_apply_module, smul_zero, zero_add]
    exact repFirm_pairing_smul_step t f
  have h0 : (0 : ℕ → ℝ) ∈ repFirm_seqAggSupply (fun _ => 1) Ys := by
    refine ⟨fun _ => 0, fun f => ⟨left_mem_segment ℝ _ _, fun y' hy' => ?_⟩, hasSum_zero⟩
    rw [hzero f y' hy', hzero f 0 (left_mem_segment ℝ _ _)]
  have hmem := h Ys (fun f => convex_segment _ _) (fun _ => 1) (fun _ => zero_le_one) h0
  have hle := hmem.2 (Pi.single 0 1)
    ⟨repFirm_step, fun f => right_mem_segment ℝ _ _, repFirm_hasSum_step⟩
  rw [repFirm_pairing_single] at hle
  simp [repFirm_seqPairing] at hle
  linarith

end RepresentativeFirm

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Problem formulation and continuous compounding (Acemoglu §5.5)

* `equation_5_11`, `equation_5_11_summable`: the discrete-time objective `∑ βᵗ u(c(t))` (5.11)
  and its summability for bounded felicity and `β ∈ [0, 1)`.
* `equation_5_12`, `equation_5_12_integrable`: the continuous-time objective
  `∫₀^∞ e^{-ρt} u(c(t)) dt` (5.12) and its integrability for bounded measurable felicity, `ρ > 0`.
* `compound_exp_rate_eq_pow`: at integer dates `e^{-ρt} = βᵗ` with `β = e^{-ρ}`.
* `section_5_5_compounding_limit`: `(1 + Δ r)^{T/Δ} → e^{rT}` as `Δ ↓ 0` (real exponents, the
  book's limit); `section_5_5_log_limit`: the logarithmic step `(T/Δ) ln(1 + Δ r) → rT`;
  `section_5_5_compounding_limit_nat`: the version with `n = T/Δ` integer steps;
  `section_5_5_discount_limit`: `(1 + Δ ρ)^{-T/Δ} → e^{-ρT}`.
-/

namespace Acemoglu.Foundations

open Filter Topology MeasureTheory Set

section ContinuousCompounding

/-- Acemoglu, equation (5.11), MS p. 192: the representative household's discrete-time
objective `∑_{t ≥ 0} βᵗ u(c(t))`. -/
noncomputable def equation_5_11 (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑' t, β ^ t * u (c t)

/-- Acemoglu, (5.11), MS p. 192: with `β ∈ [0, 1)` and a bounded felicity path the series is
(absolutely) summable, so the objective is a genuine infinite sum. -/
theorem equation_5_11_summable {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u : ℝ → ℝ} {c : ℕ → ℝ}
    {M : ℝ} (hM : ∀ t, |u (c t)| ≤ M) : Summable fun t => β ^ t * u (c t) := by
  refine Summable.of_norm_bounded (g := fun t => M * β ^ t)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hβ0 t)

/-- Acemoglu, equation (5.12), MS p. 193: the continuous-time objective
`∫₀^∞ e^{-ρt} u(c(t)) dt`. -/
noncomputable def equation_5_12 (ρ : ℝ) (u : ℝ → ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-ρ * t) * u (c t)

/-- Acemoglu, (5.12), MS p. 193: for `ρ > 0` and a bounded, measurable felicity path the
integrand is integrable on `(0, ∞)`. -/
theorem equation_5_12_integrable {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    IntegrableOn (fun t => Real.exp (-ρ * t) * f t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t => Real.exp (-ρ * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hρ
  refine Integrable.mono' (hexp.const_mul M) ((hexp.aestronglyMeasurable).mul hf) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (Real.exp_pos _).le

/-- Acemoglu, §5.5, MS p. 193: exponential discounting at rate `ρ` evaluated at integer dates
is geometric discounting with factor `β = e^{-ρ}`. -/
theorem compound_exp_rate_eq_pow (ρ : ℝ) (t : ℕ) :
    Real.exp (-ρ * t) = Real.exp (-ρ) ^ t := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- Acemoglu, §5.5, MS p. 193: the value of one dollar after `T > 0` periods when each of the
`T/Δ` subintervals pays interest `Δ r` tends to `e^{rT}` as `Δ ↓ 0`:
`(1 + Δ r)^{T/Δ} → e^{rT}`. -/
theorem section_5_5_compounding_limit (r : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun Δ : ℝ => (1 + Δ * r) ^ (T / Δ)) (𝓝[>] 0) (𝓝 (Real.exp (r * T))) := by
  have hlim : Tendsto (fun Δ : ℝ => T / Δ) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hT
    simpa [div_eq_mul_inv] using this
  refine ((Real.tendsto_one_add_div_rpow_exp (r * T)).comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔ0 : (Δ : ℝ) ≠ 0 := (ne_of_gt hΔ)
  simp only [Function.comp_apply]
  congr 2
  field_simp

/-- Acemoglu, §5.5, MS p. 193: with `T = 0` the compounded value is `1 = e^{r·0}` for every
`Δ`. -/
theorem section_5_5_compounding_zero (r Δ : ℝ) :
    (1 + Δ * r) ^ ((0 : ℝ) / Δ) = Real.exp (r * 0) := by
  simp

/-- Acemoglu, §5.5, MS p. 193 (the L'Hospital step): `(T/Δ) ln(1 + Δ r) → rT` as `Δ ↓ 0`. -/
theorem section_5_5_log_limit (r : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun Δ : ℝ => T / Δ * Real.log (1 + Δ * r)) (𝓝[>] 0) (𝓝 (r * T)) := by
  have h := ((Real.continuousAt_log (Real.exp_pos (r * T)).ne').tendsto).comp
    (section_5_5_compounding_limit r hT)
  rw [Real.log_exp] at h
  refine h.congr' ?_
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 0 < 1 + Δ * r := by
    have hc : Tendsto (fun Δ : ℝ => 1 + Δ * r) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun Δ : ℝ => 1 + Δ * r) (𝓝 0) (𝓝 (1 + 0 * r)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hc.eventually (eventually_gt_nhds one_pos)
  filter_upwards [hev] with Δ hΔ
  simp only [Function.comp_apply]
  rw [Real.log_rpow hΔ]

/-- Acemoglu, §5.5, MS p. 193, with an integer number `n = T/Δ` of compounding steps:
`(1 + rT/n)^n → e^{rT}` (Mathlib's `Real.tendsto_one_add_div_pow_exp`). -/
theorem section_5_5_compounding_limit_nat (r T : ℝ) :
    Tendsto (fun n : ℕ => (1 + r * T / n) ^ n) atTop (𝓝 (Real.exp (r * T))) :=
  Real.tendsto_one_add_div_pow_exp (r * T)

/-- Acemoglu, §5.5, MS p. 193: conversely one dollar `T` periods ahead is worth
`(1 + Δ ρ)^{-T/Δ} → e^{-ρT}` today. -/
theorem section_5_5_discount_limit (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun Δ : ℝ => (1 + Δ * ρ) ^ (-(T / Δ))) (𝓝[>] 0) (𝓝 (Real.exp (-(ρ * T)))) := by
  have h := (section_5_5_compounding_limit ρ hT).inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg] at h
  refine h.congr' ?_
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 0 ≤ 1 + Δ * ρ := by
    have hc : Tendsto (fun Δ : ℝ => 1 + Δ * ρ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun Δ : ℝ => 1 + Δ * ρ) (𝓝 0) (𝓝 (1 + 0 * ρ)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact (hc.eventually (eventually_gt_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [hev] with Δ hΔ
  rw [Real.rpow_neg hΔ]

end ContinuousCompounding

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The economy of §5.6 and the First Welfare Theorems (Acemoglu, §5.6)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, §5.6, MS pp. 193–199.

An economy `E = (H, F, u, ω, Y, X, θ)` (`WelfareEconomy`) has households `i : H`, firms `f : F`
(finitely many), and commodities `j : G` (the book: `G = ℕ`). Bundles are functions `G → ℝ`,
consumption sets lie in the nonnegative orthant, production sets are cones, and the shares
`θᵢ_f ≥ 0` sum to one over households (`WelfareEconomy.WellFormed`). The value of a bundle at
prices `p` is the series `p · x = Σ_j p_j x_j` (`welfareValue`).

* Feasibility `Σᵢ xᵢⱼ ≤ Σᵢ ωᵢⱼ + Σ_f y_fⱼ` (`welfareFeasible`; with countably many households
  the column sums must converge). Definition 5.1 (competitive equilibrium): `definition_5_1`.
  Definition 5.2 (Pareto optimality): `definition_5_2`. Definition 5.3 (local nonsatiation at a
  bundle: `u` strictly increasing in some commodity at that bundle): `definition_5_3`.
* In an equilibrium of a cone economy profits are zero (`welfare_profit_zero`).
* **Theorem 5.5 is false as printed** (`theorem_5_5_printed_false`): local nonsatiation only
  at the equilibrium bundles does not give Pareto optimality (two goods, two households). The
  same economy padded with countably many households holding nothing refutes Theorem 5.6 as
  printed, although `Σ_j p_j = 2 < ∞` (`theorem_5_6_printed_false`).
* The corrected First Welfare Theorem, for any set of households, with local nonsatiation at
  every bundle weakly preferred to the equilibrium bundle, a finite value of the aggregate
  endowment and finite values of production plans: `welfare_first_welfare`. Its two book
  forms: **Theorem 5.5** (finitely many households, `theorem_5_5`) and **Theorem 5.6**
  (`Σ_j p_j < ∞`, with a bounded aggregate endowment and bounded production plans,
  `theorem_5_6`). Non-vacuity: `theorem_5_5_instance`.
-/

namespace Acemoglu.Foundations

open Filter Topology

section FirstWelfare

variable {H F G : Type*}

/-- Acemoglu, §5.6, MS p. 195: the value `p · x = Σ_j p_j x_j` of a bundle (a series; the book's
footnote 2 notes that it need not converge in general). -/
noncomputable def welfareValue (p x : G → ℝ) : ℝ := ∑' j, p j * x j

/-- Acemoglu, §5.6, MS pp. 194–195: the economy `E = (H, F, u, ω, Y, X, θ)`: consumption sets
`Xᵢ`, utility functions `uᵢ`, endowments `ωᵢ`, production sets `Y_f` and profit shares `θᵢ_f`. -/
structure WelfareEconomy (H F G : Type*) where
  /-- consumption sets -/
  X : H → Set (G → ℝ)
  /-- utility functions -/
  u : H → (G → ℝ) → ℝ
  /-- endowments -/
  ω : H → G → ℝ
  /-- production sets -/
  Y : F → Set (G → ℝ)
  /-- profit shares -/
  θ : H → F → ℝ

/-- Acemoglu, §5.6, MS pp. 194–195: the standing assumptions on `E`: consumption sets in the
nonnegative orthant `ℝ^∞₊`, nonnegative endowments, production sets that are cones, and
shares `θᵢ_f ≥ 0` with `Σᵢ θᵢ_f = 1`. -/
def WelfareEconomy.WellFormed (E : WelfareEconomy H F G) : Prop :=
  (∀ i, ∀ x ∈ E.X i, ∀ j, 0 ≤ x j) ∧ (∀ i j, 0 ≤ E.ω i j) ∧
    (∀ f, ∀ y ∈ E.Y f, ∀ c : ℝ, 0 ≤ c → c • y ∈ E.Y f) ∧ (∀ i f, 0 ≤ E.θ i f) ∧
    ∀ f, ∑' i, E.θ i f = 1

/-- Acemoglu, §5.6, MS p. 195: an allocation `(x, y)` is feasible if `xᵢ ∈ Xᵢ`, `y_f ∈ Y_f` and
`Σᵢ xᵢⱼ ≤ Σᵢ ωᵢⱼ + Σ_f y_fⱼ` for every commodity `j` (the household sums are series, required
to converge). -/
def welfareFeasible [Fintype F] (E : WelfareEconomy H F G) (x : H → G → ℝ) (y : F → G → ℝ) :
    Prop :=
  (∀ i, x i ∈ E.X i) ∧ (∀ f, y f ∈ E.Y f) ∧
    ∀ j, Summable (fun i => x i j) ∧ ∑' i, x i j ≤ ∑' i, E.ω i j + ∑ f, y f j

/-- Acemoglu, Definition 5.1, MS pp. 195–196: `(x*, y*, p*)` is a competitive equilibrium: `p*`
is a price system (`p*_j ≥ 0`), (1) the allocation is feasible, (2) every firm maximises profit
`p* · y`, (3) every household maximises utility on its budget set
`{x ∈ Xᵢ : p* · x ≤ p* · (ωᵢ + Σ_f θᵢ_f y_f*)}`. -/
def definition_5_1 [Fintype F] (E : WelfareEconomy H F G) (x : H → G → ℝ) (y : F → G → ℝ)
    (p : G → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ welfareFeasible E x y ∧
    (∀ f, ∀ w ∈ E.Y f, welfareValue p w ≤ welfareValue p (y f)) ∧
    ∀ i, ∀ z ∈ E.X i, welfareValue p z ≤ welfareValue p (E.ω i + ∑ f, E.θ i f • y f) →
      E.u i z ≤ E.u i (x i)

/-- Acemoglu, Definition 5.2, MS p. 196: a feasible allocation is Pareto optimal if no feasible
allocation gives every household at least its utility and some household more. -/
def definition_5_2 [Fintype F] (E : WelfareEconomy H F G) (x : H → G → ℝ) (y : F → G → ℝ) :
    Prop :=
  welfareFeasible E x y ∧ ¬ ∃ x' y', welfareFeasible E x' y' ∧
    (∀ i, E.u i (x i) ≤ E.u i (x' i)) ∧ ∃ i, E.u i (x i) < E.u i (x' i)

/-- Acemoglu, Definition 5.3, MS p. 196: the household is locally nonsatiated at `z` if its
utility is strictly increasing in at least one commodity `j` at `z`: for all small `ε > 0`,
`z + ε eⱼ ∈ X` and `u(z + ε eⱼ) > u(z)`. (The book's second requirement `u(z) < ∞` is automatic
for a real-valued `u`.) -/
def definition_5_3 [DecidableEq G] (X : Set (G → ℝ)) (u : (G → ℝ) → ℝ) (z : G → ℝ) : Prop :=
  ∃ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    z + ε • (Pi.single j (1 : ℝ) : G → ℝ) ∈ X ∧ u z < u (z + ε • (Pi.single j (1 : ℝ) : G → ℝ))

/-- The value is homogeneous: `p · (c x) = c (p · x)`. -/
theorem welfareValue_smul (p x : G → ℝ) (c : ℝ) :
    welfareValue p (c • x) = c * welfareValue p x := by
  unfold welfareValue
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The value is additive on bundles of finite value. -/
theorem welfareValue_add {p x z : G → ℝ} (hx : Summable fun j => p j * x j)
    (hz : Summable fun j => p j * z j) :
    welfareValue p (x + z) = welfareValue p x + welfareValue p z := by
  unfold welfareValue
  rw [← hx.tsum_add hz]
  exact tsum_congr fun j => by simp only [Pi.add_apply]; ring

/-- `p · (x + ε eⱼ) = p · x + ε pⱼ` for a bundle of finite value. -/
theorem welfareValue_add_single [DecidableEq G] {p x : G → ℝ} (hx : Summable fun j => p j * x j)
    (j : G) (ε : ℝ) :
    welfareValue p (x + ε • (Pi.single j (1 : ℝ) : G → ℝ)) = welfareValue p x + ε * p j := by
  have hs : Summable fun k => p k * (ε • (Pi.single j (1 : ℝ) : G → ℝ)) k := by
    refine summable_of_ne_finset_zero (s := {j}) fun k hk => ?_
    simp [Finset.mem_singleton.not.mp hk]
  rw [welfareValue_add hx hs]
  congr 1
  unfold welfareValue
  rw [tsum_eq_single j fun k hk => by simp [hk]]
  simp [mul_comm]

/-- In a competitive equilibrium of an economy whose production sets are cones, every firm makes
zero profit. -/
theorem welfare_profit_zero [Fintype F] {E : WelfareEconomy H F G} {x : H → G → ℝ}
    {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed) (hCE : definition_5_1 E x y p) (f : F) :
    welfareValue p (y f) = 0 := by
  have hy := hCE.2.1.2.1 f
  have h0 := hCE.2.2.1 f _ (hE.2.2.1 f _ hy 0 le_rfl)
  have h2 := hCE.2.2.1 f _ (hE.2.2.1 f _ hy 2 zero_le_two)
  rw [welfareValue_smul] at h0 h2
  linarith

/-- Interchanging the sums of a nonnegative double series whose iterated sum (first over `i`)
converges. -/
theorem welfare_tsum_swap {f : H → G → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hcol : ∀ j, Summable fun i => f i j) (hs : Summable fun j => ∑' i, f i j) :
    (∀ i, Summable (f i)) ∧ Summable (fun i => ∑' j, f i j) ∧
      ∑' i, ∑' j, f i j = ∑' j, ∑' i, f i j := by
  have hg : Summable fun q : G × H => f q.2 q.1 :=
    (summable_prod_of_nonneg fun q => hf q.2 q.1).2 ⟨hcol, hs⟩
  have hg' : Summable (Function.uncurry f) := hg.prod_symm
  exact ⟨fun i => hg'.prod_factor i, hg'.prod, (hg'.tsum_comm' (fun i => hg'.prod_factor i)
    hcol).symm⟩

/-- **The First Welfare Theorem, corrected** (Acemoglu, Theorems 5.5 and 5.6, MS pp. 197–198,
for any set of households): if `(x*, y*, p*)` is a competitive equilibrium of a well-formed
economy, every household is locally nonsatiated at every bundle it weakly prefers to `xᵢ*`, the
aggregate endowment has a finite value `Σ_j p_j Σᵢ ωᵢⱼ < ∞`, and every production plan has a
finite value, then `(x*, y*)` is Pareto optimal. -/
theorem welfare_first_welfare [Fintype F] [DecidableEq G] {E : WelfareEconomy H F G}
    {x : H → G → ℝ} {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed)
    (hCE : definition_5_1 E x y p)
    (hLNS : ∀ i, ∀ z ∈ E.X i, E.u i (x i) ≤ E.u i z → definition_5_3 (E.X i) (E.u i) z)
    (hωs : ∀ j, Summable fun i => E.ω i j)
    (hωv : Summable fun j => p j * ∑' i, E.ω i j)
    (hYv : ∀ f, ∀ w ∈ E.Y f, Summable fun j => p j * w j) :
    definition_5_2 E x y := by
  obtain ⟨hp, hF, hprof, hopt⟩ := hCE
  refine ⟨hF, ?_⟩
  rintro ⟨x', y', hF', hge, i₀, hlt⟩
  have hzero := welfare_profit_zero hE ⟨hp, hF, hprof, hopt⟩
  have hx'0 : ∀ i j, 0 ≤ x' i j := fun i j => hE.1 i _ (hF'.1 i) j
  -- the double series of the values of `x'`
  have hbound : ∀ j, ∑' i, p j * x' i j ≤ p j * ∑' i, E.ω i j + ∑ f, p j * y' f j := by
    intro j
    rw [tsum_mul_left, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hF'.2.2 j).2 (hp j)
  have hRHS : Summable fun j => p j * ∑' i, E.ω i j + ∑ f, p j * y' f j :=
    hωv.add (summable_sum fun f _ => hYv f _ (hF'.2.1 f))
  obtain ⟨hxs, hxsum, hxswap⟩ := welfare_tsum_swap (f := fun i j => p j * x' i j)
    (fun i j => mul_nonneg (hp j) (hx'0 i j)) (fun j => (hF'.2.2 j).1.mul_left (p j))
    (hRHS.of_nonneg_of_le (fun j => tsum_nonneg fun i => mul_nonneg (hp j) (hx'0 i j)) hbound)
  obtain ⟨hωi, hωsum, hωswap⟩ := welfare_tsum_swap (f := fun i j => p j * E.ω i j)
    (fun i j => mul_nonneg (hp j) (hE.2.1 i j)) (fun j => (hωs j).mul_left (p j))
    (by simpa only [tsum_mul_left] using hωv)
  -- the value of each household's income is the value of its endowment
  have hinc : ∀ i, welfareValue p (E.ω i + ∑ f, E.θ i f • y f) = welfareValue p (E.ω i) := by
    intro i
    have hyf : ∀ f, Summable fun j => p j * (E.θ i f • y f) j := fun f =>
      hYv f _ (hE.2.2.1 f _ (hF.2.1 f) _ (hE.2.2.2.1 i f))
    have hsum : Summable fun j => p j * (∑ f, E.θ i f • y f) j := by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact summable_sum fun f _ => hyf f
    rw [welfareValue_add (hωi i) hsum]
    have : welfareValue p (∑ f, E.θ i f • y f) = 0 := by
      unfold welfareValue
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun f _ => hyf f]
      refine Finset.sum_eq_zero fun f _ => ?_
      have := welfareValue_smul p (y f) (E.θ i f)
      rw [hzero f, mul_zero] at this
      exact this
    rw [this, add_zero]
  -- every household spends at least its income on `x'`
  have hcost_ge : ∀ i, welfareValue p (E.ω i) ≤ welfareValue p (x' i) := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hLNS i _ (hF'.1 i) (hge i)
    have hcont : Tendsto (fun ε : ℝ => welfareValue p (x' i) + ε * p j) (𝓝[>] 0)
        (𝓝 (welfareValue p (x' i))) := by
      have hc : Continuous fun ε : ℝ => welfareValue p (x' i) + ε * p j := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨hmem, hu⟩, hcheap⟩ := (hj.and (hcont.eventually (gt_mem_nhds hcon))).exists
    rw [← welfareValue_add_single (hxs i)] at hcheap
    have := hopt i _ hmem (by rw [hinc]; exact hcheap.le)
    linarith [hge i]
  have hcost_gt : welfareValue p (E.ω i₀) < welfareValue p (x' i₀) := by
    by_contra hcon
    push Not at hcon
    have := hopt i₀ _ (hF'.1 i₀) (by rw [hinc]; exact hcon)
    linarith
  have hlt_sum : ∑' i, welfareValue p (E.ω i) < ∑' i, welfareValue p (x' i) :=
    Summable.tsum_lt_tsum hcost_ge hcost_gt hωsum hxsum
  -- but feasibility and profit maximisation bound the value of `x'`
  have hle : ∑' i, welfareValue p (x' i) ≤ ∑' i, welfareValue p (E.ω i) := by
    unfold welfareValue
    rw [hxswap, hωswap]
    calc ∑' j, ∑' i, p j * x' i j
        ≤ ∑' j, (p j * ∑' i, E.ω i j + ∑ f, p j * y' f j) :=
          Summable.tsum_le_tsum hbound (hRHS.of_nonneg_of_le
            (fun j => tsum_nonneg fun i => mul_nonneg (hp j) (hx'0 i j)) hbound) hRHS
      _ = ∑' j, p j * ∑' i, E.ω i j + ∑ f, welfareValue p (y' f) := by
          rw [hωv.tsum_add (summable_sum fun f _ => hYv f _ (hF'.2.1 f)),
            Summable.tsum_finsetSum fun f _ => hYv f _ (hF'.2.1 f)]
          rfl
      _ ≤ ∑' j, p j * ∑' i, E.ω i j + ∑ f, welfareValue p (y f) := by
          gcongr with f
          exact hprof f _ (hF'.2.1 f)
      _ = ∑' j, ∑' i, p j * E.ω i j := by
          simp only [hzero, Finset.sum_const_zero, add_zero, tsum_mul_left]
  linarith

/-- **Theorem 5.5** (First Welfare Theorem I, Acemoglu, MS p. 197), corrected: finitely many
households, each locally nonsatiated at every bundle it weakly prefers to its equilibrium
bundle (the book: only at `x*`), a finite value of the aggregate endowment, and production plans
of finite value. Then a competitive equilibrium allocation is Pareto optimal. -/
theorem theorem_5_5 [Fintype H] [Fintype F] [DecidableEq G] {E : WelfareEconomy H F G}
    {x : H → G → ℝ} {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed)
    (hCE : definition_5_1 E x y p)
    (hLNS : ∀ i, ∀ z ∈ E.X i, E.u i (x i) ≤ E.u i z → definition_5_3 (E.X i) (E.u i) z)
    (hωv : Summable fun j => p j * ∑ i, E.ω i j)
    (hYv : ∀ f, ∀ w ∈ E.Y f, Summable fun j => p j * w j) :
    definition_5_2 E x y :=
  welfare_first_welfare hE hCE hLNS (fun _ => Summable.of_finite)
    (by simpa only [tsum_fintype] using hωv) hYv

/-- **Theorem 5.6** (First Welfare Theorem II, Acemoglu, MS p. 198), corrected: any (e.g.
countably infinite) set of households, `Σ_j p*_j < ∞`, local nonsatiation at every weakly
preferred bundle, a **bounded aggregate endowment** `Σᵢ ωᵢⱼ ≤ M` (the book: "endowments are
finite", which does not bound the sums over infinitely many households) and bounded production
plans. Then a competitive equilibrium allocation is Pareto optimal. -/
theorem theorem_5_6 [Fintype F] [DecidableEq G] {E : WelfareEconomy H F G}
    {x : H → G → ℝ} {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed)
    (hCE : definition_5_1 E x y p)
    (hLNS : ∀ i, ∀ z ∈ E.X i, E.u i (x i) ≤ E.u i z → definition_5_3 (E.X i) (E.u i) z)
    (hpsum : Summable p) (hωs : ∀ j, Summable fun i => E.ω i j)
    (hωM : ∃ M, ∀ j, ∑' i, E.ω i j ≤ M)
    (hYb : ∀ f, ∀ w ∈ E.Y f, ∃ M, ∀ j, |w j| ≤ M) :
    definition_5_2 E x y := by
  have hp := hCE.1
  obtain ⟨M, hM⟩ := hωM
  refine welfare_first_welfare hE hCE hLNS hωs ?_ fun f w hw => ?_
  · refine (hpsum.mul_right M).of_nonneg_of_le
      (fun j => mul_nonneg (hp j) (tsum_nonneg fun i => hE.2.1 i j)) fun j => ?_
    exact mul_le_mul_of_nonneg_left (hM j) (hp j)
  · obtain ⟨M', hM'⟩ := hYb f w hw
    refine (hpsum.mul_right M').of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp j)]
    exact mul_le_mul_of_nonneg_left (hM' j) (hp j)

/-! ### Theorem 5.5 as printed is false -/

/-- The utilities of the counterexample: household 0 has `u₀(x) = max(x₀, 5 min(x₁, 1))`,
household 1 has `u₁(x) = x₀ + x₁`. -/
noncomputable def welfareCexU (i : Fin 2) (x : ℕ → ℝ) : ℝ :=
  if i = 0 then max (x 0) (5 * min (x 1) 1) else x 0 + x 1

/-- The endowments of the counterexample: `ω₀ = (5, 0, 0, …)`, `ω₁ = (1, 1, 0, …)`. -/
def welfareCexω (i : Fin 2) (j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then 5 else 0) else (if j = 0 ∨ j = 1 then 1 else 0)

/-- The exchange economy of the counterexample to Theorem 5.5 (no firms, `Xᵢ = ℝ^∞₊`). -/
noncomputable def welfareCexEconomy : WelfareEconomy (Fin 2) Empty ℕ where
  X := fun _ => {x | ∀ j, 0 ≤ x j}
  u := welfareCexU
  ω := welfareCexω
  Y := fun f => f.elim
  θ := fun _ f => f.elim

/-- The prices of the counterexample: `p = (1, 1, 0, 0, …)`. -/
def welfareCexPrice (j : ℕ) : ℝ := if j < 2 then 1 else 0

/-- At the counterexample's prices, `p · x = x₀ + x₁`. -/
theorem welfareCex_value (x : ℕ → ℝ) : welfareValue welfareCexPrice x = x 0 + x 1 := by
  unfold welfareValue
  rw [tsum_eq_sum (s := Finset.range 2) fun j hj => by
    simp [welfareCexPrice, Finset.mem_range.not.mp hj]]
  simp [Finset.sum_range_succ, welfareCexPrice]

theorem welfareCex_ω_nonneg (i : Fin 2) (j : ℕ) : 0 ≤ welfareCexω i j := by
  unfold welfareCexω
  split_ifs <;> norm_num

theorem welfareCex_wellFormed : welfareCexEconomy.WellFormed :=
  ⟨fun _ _ hx j => hx j, welfareCex_ω_nonneg, fun f => f.elim, fun _ f => f.elim,
    fun f => f.elim⟩

/-- `(ω, p)` is a competitive equilibrium of the counterexample economy. -/
theorem welfareCex_equilibrium :
    definition_5_1 welfareCexEconomy welfareCexω (fun f => f.elim) welfareCexPrice := by
  refine ⟨fun j => by unfold welfareCexPrice; split_ifs <;> norm_num,
    ⟨welfareCex_ω_nonneg, fun f => f.elim, fun j => ⟨Summable.of_finite, by
      simp [welfareCexEconomy]⟩⟩,
    fun f => f.elim, fun i z hz hbud => ?_⟩
  simp only [welfareCexEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    welfareCex_value] at hbud
  have h0 := hz 0
  have h1 := hz 1
  fin_cases i <;> simp [welfareCexEconomy, welfareCexU, welfareCexω] at hbud ⊢ <;>
    linarith [min_le_right (z 1) 1]

/-- Both households are locally nonsatiated at `ω` (in good 0). -/
theorem welfareCex_lns (i : Fin 2) :
    definition_5_3 (welfareCexEconomy.X i) (welfareCexEconomy.u i) (welfareCexω i) := by
  refine ⟨0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨fun j => ?_, ?_⟩⟩
  · have := welfareCex_ω_nonneg i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith
  · fin_cases i <;> simp [welfareCexEconomy, welfareCexU, welfareCexω, hε]

/-- The counterexample allocation is not Pareto optimal. -/
theorem welfareCex_not_pareto :
    ¬ definition_5_2 welfareCexEconomy welfareCexω (fun f => f.elim) := by
  rintro ⟨-, h⟩
  refine h ⟨fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 6 else 0),
    fun f => f.elim, ⟨fun i j => ?_, fun f => f.elim, fun j => ⟨Summable.of_finite, ?_⟩⟩,
    fun i => ?_, 1, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [tsum_fintype, Fin.sum_univ_two, welfareCexEconomy, welfareCexω,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j <;> norm_num
    · have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      simp [h0, h1]
  · fin_cases i
    · simp [welfareCexEconomy, welfareCexU, welfareCexω]
    · simp [welfareCexEconomy, welfareCexU, welfareCexω]; norm_num
  · simp [welfareCexEconomy, welfareCexU, welfareCexω]
    norm_num

/-- **Theorem 5.5 is false as printed** (Acemoglu, MS p. 197: local nonsatiation only at `x*`).
In `welfareCexEconomy` at prices `(1, 1, 0, …)` with `x* = ω`, both households are locally
nonsatiated at `x*` (good 0), `(x*, p)` is a competitive equilibrium, but
`x̂ = ((0, 1, 0, …), (6, 0, 0, …))` is feasible, leaves household 0 at utility 5 and raises
household 1 from 2 to 6. (Household 0 is satiated at `x̂₀ = (0, 1, 0, …)`, where the book's proof
perturbs.) -/
theorem theorem_5_5_printed_false :
    ¬ ∀ (H F : Type) [Fintype H] [Fintype F] (E : WelfareEconomy H F ℕ) (x : H → ℕ → ℝ)
      (y : F → ℕ → ℝ) (p : ℕ → ℝ), E.WellFormed → definition_5_1 E x y p →
        (∀ i, definition_5_3 (E.X i) (E.u i) (x i)) → definition_5_2 E x y := fun h =>
  welfareCex_not_pareto (h (Fin 2) Empty welfareCexEconomy welfareCexω (fun f => f.elim)
    welfareCexPrice welfareCex_wellFormed welfareCex_equilibrium welfareCex_lns)

/-! ### Theorem 5.6 as printed is false -/

/-- A series over `ℕ` whose terms vanish from index 2 on sums to its first two terms. -/
theorem welfare_tsum_two {f : ℕ → ℝ} (hf : ∀ i, 2 ≤ i → f i = 0) : ∑' i, f i = f 0 + f 1 := by
  rw [tsum_eq_sum (s := Finset.range 2) fun i hi =>
    hf i (by have := Finset.mem_range.not.mp hi; omega)]
  simp [Finset.sum_range_succ]

/-- The counterexample to Theorem 5.5 with countably many households: households `0` and `1` as
in `welfareCexEconomy`, every other household with `u(x) = x₀ + x₁` and nothing. -/
noncomputable def welfareCexNEconomy : WelfareEconomy ℕ Empty ℕ where
  X := fun _ => {x | ∀ j, 0 ≤ x j}
  u := fun i x => if i = 0 then max (x 0) (5 * min (x 1) 1) else x 0 + x 1
  ω := fun i j => if i = 0 then (if j = 0 then 5 else 0) else
    if i = 1 then (if j = 0 ∨ j = 1 then 1 else 0) else 0
  Y := fun f => f.elim
  θ := fun _ f => f.elim

theorem welfareCexN_ω_nonneg (i j : ℕ) : 0 ≤ welfareCexNEconomy.ω i j := by
  simp only [welfareCexNEconomy]
  split_ifs <;> norm_num

theorem welfareCexN_ω_zero (i j : ℕ) (hi : 2 ≤ i) : welfareCexNEconomy.ω i j = 0 := by
  simp [welfareCexNEconomy, show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem welfareCexN_u (i : ℕ) (hi : 1 ≤ i) (x : ℕ → ℝ) : welfareCexNEconomy.u i x = x 0 + x 1 := by
  simp [welfareCexNEconomy, show i ≠ 0 by omega]

theorem welfareCexN_equilibrium :
    definition_5_1 welfareCexNEconomy welfareCexNEconomy.ω (fun f => f.elim) welfareCexPrice := by
  have hsumω : ∀ j, Summable fun i => welfareCexNEconomy.ω i j := fun j =>
    summable_of_ne_finset_zero (s := Finset.range 2) fun i hi =>
      welfareCexN_ω_zero i j (by have := Finset.mem_range.not.mp hi; omega)
  refine ⟨fun j => by unfold welfareCexPrice; split_ifs <;> norm_num,
    ⟨welfareCexN_ω_nonneg, fun f => f.elim, fun j => ⟨hsumω j, by simp⟩⟩,
    fun f => f.elim, fun i z hz hbud => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, welfareCex_value] at hbud
  have h0 := hz 0
  have h1 := hz 1
  rcases Nat.lt_or_ge i 1 with hi | hi
  · have hi0 : i = 0 := by omega
    subst hi0
    simp [welfareCexNEconomy] at hbud ⊢
    linarith [min_le_right (z 1) 1]
  · rw [welfareCexN_u i hi, welfareCexN_u i hi]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · have hi1 : i = 1 := by omega
      subst hi1
      simp [welfareCexNEconomy] at hbud ⊢
      linarith
    · rw [welfareCexN_ω_zero i 0 hi2, welfareCexN_ω_zero i 1 hi2] at hbud ⊢
      linarith

theorem welfareCexN_lns (i : ℕ) :
    definition_5_3 (welfareCexNEconomy.X i) (welfareCexNEconomy.u i) (welfareCexNEconomy.ω i) := by
  refine ⟨0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨fun j => ?_, ?_⟩⟩
  · have := welfareCexN_ω_nonneg i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith
  · rcases Nat.lt_or_ge i 1 with hi | hi
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [welfareCexNEconomy, hε]
    · rw [welfareCexN_u i hi, welfareCexN_u i hi]
      simp [hε]

/-- **Theorem 5.6 is false as printed** (Acemoglu, MS p. 198: countably many households, local
nonsatiation only at `x*`, `Σ_j p*_j < ∞`). The economy `welfareCexNEconomy` at prices
`(1, 1, 0, …)` (so `Σ_j p_j = 2`) with `x* = ω` is a competitive equilibrium, every household is
locally nonsatiated at `x*`, but `x*` is not Pareto optimal (households 0 and 1 trade as in
`theorem_5_5_printed_false`). -/
theorem theorem_5_6_printed_false :
    ¬ ∀ (H F : Type) [Countable H] [Infinite H] [Fintype F] (E : WelfareEconomy H F ℕ)
      (x : H → ℕ → ℝ) (y : F → ℕ → ℝ) (p : ℕ → ℝ), E.WellFormed → definition_5_1 E x y p →
        (∀ i, definition_5_3 (E.X i) (E.u i) (x i)) → Summable p → definition_5_2 E x y := by
  intro h
  have hWF : welfareCexNEconomy.WellFormed :=
    ⟨fun _ _ hx j => hx j, welfareCexN_ω_nonneg, fun f => f.elim, fun _ f => f.elim,
      fun f => f.elim⟩
  have hp : Summable welfareCexPrice := summable_of_ne_finset_zero (s := Finset.range 2)
    fun j hj => by simp [welfareCexPrice, Finset.mem_range.not.mp hj]
  obtain ⟨-, hno⟩ := h ℕ Empty welfareCexNEconomy welfareCexNEconomy.ω (fun f => f.elim)
    welfareCexPrice hWF welfareCexN_equilibrium welfareCexN_lns hp
  set xh : ℕ → ℕ → ℝ := fun i j => if i = 0 then (if j = 1 then 1 else 0) else
    if i = 1 then (if j = 0 then 6 else 0) else 0 with hxh
  have hxh0 : ∀ i j, 2 ≤ i → xh i j = 0 := fun i j hi => by
    simp [hxh, show i ≠ 0 by omega, show i ≠ 1 by omega]
  refine hno ⟨xh, fun f => f.elim,
    ⟨fun i j => by simp only [hxh]; split_ifs <;> norm_num, fun f => f.elim,
      fun j => ⟨summable_of_ne_finset_zero (s := Finset.range 2) fun i hi =>
        hxh0 i j (by have := Finset.mem_range.not.mp hi; omega), ?_⟩⟩, fun i => ?_, 1, ?_⟩
  · rw [welfare_tsum_two fun i hi => hxh0 i j hi,
      welfare_tsum_two fun i hi => welfareCexN_ω_zero i j hi]
    simp only [hxh, welfareCexNEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j <;> norm_num
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  · rcases Nat.lt_or_ge i 1 with hi | hi
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [hxh, welfareCexNEconomy]
    · rw [welfareCexN_u i hi, welfareCexN_u i hi]
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · have hi1 : i = 1 := by omega
        subst hi1
        simp [hxh, welfareCexNEconomy]
        norm_num
      · rw [hxh0 i 0 hi2, hxh0 i 1 hi2, welfareCexN_ω_zero i 0 hi2, welfareCexN_ω_zero i 1 hi2]
  · rw [welfareCexN_u 1 le_rfl, welfareCexN_u 1 le_rfl]
    simp [hxh, welfareCexNEconomy]
    norm_num

/-! ### Non-vacuity of the corrected Theorem 5.5 -/

/-- One household, `u(x) = x₀`, endowment and price `(1, 0, 0, …)`, no firms: every hypothesis of
the corrected Theorem 5.5 holds, so the theorem applies (`theorem_5_5_instance`). -/
noncomputable def welfareOneEconomy : WelfareEconomy (Fin 1) Empty ℕ where
  X := fun _ => {x | ∀ j, 0 ≤ x j}
  u := fun _ x => x 0
  ω := fun _ => Pi.single 0 1
  Y := fun f => f.elim
  θ := fun _ f => f.elim

/-- The hypotheses of the corrected Theorem 5.5 are satisfiable (and its conclusion follows). -/
theorem theorem_5_5_instance :
    welfareOneEconomy.WellFormed ∧
    definition_5_1 welfareOneEconomy welfareOneEconomy.ω (fun f => f.elim) (Pi.single 0 1) ∧
    (∀ i, ∀ z ∈ welfareOneEconomy.X i, welfareOneEconomy.u i (welfareOneEconomy.ω i) ≤
      welfareOneEconomy.u i z → definition_5_3 (welfareOneEconomy.X i) (welfareOneEconomy.u i) z) ∧
    (Summable fun j => (Pi.single 0 1 : ℕ → ℝ) j * ∑ i, welfareOneEconomy.ω i j) ∧
    definition_5_2 welfareOneEconomy welfareOneEconomy.ω (fun f => f.elim) := by
  have hval : ∀ z : ℕ → ℝ, welfareValue (Pi.single 0 1) z = z 0 := fun z => by
    unfold welfareValue
    rw [tsum_eq_single 0 fun k hk => by simp [hk]]
    simp
  have hWF : welfareOneEconomy.WellFormed :=
    ⟨fun _ _ hx j => hx j, fun _ j => by
      simp only [welfareOneEconomy, Pi.single_apply]; split_ifs <;> norm_num,
      fun f => f.elim, fun _ f => f.elim, fun f => f.elim⟩
  have hCE : definition_5_1 welfareOneEconomy welfareOneEconomy.ω (fun f => f.elim)
      (Pi.single 0 1) :=
    ⟨fun j => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
      ⟨hWF.2.1, fun f => f.elim, fun j => ⟨Summable.of_finite, by simp⟩⟩, fun f => f.elim,
      fun i z _ hbud => by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hval] at hbud
        simpa [welfareOneEconomy] using hbud⟩
  have hLNS : ∀ i, ∀ z ∈ welfareOneEconomy.X i, welfareOneEconomy.u i
      (welfareOneEconomy.ω i) ≤ welfareOneEconomy.u i z →
      definition_5_3 (welfareOneEconomy.X i) (welfareOneEconomy.u i) z :=
    fun i z hz _ => ⟨0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨fun j => by
      have := hz j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith, by simp [welfareOneEconomy]; linarith⟩⟩
  have hωv : Summable fun j => (Pi.single 0 1 : ℕ → ℝ) j * ∑ i, welfareOneEconomy.ω i j :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by
      simp [Finset.mem_singleton.not.mp hj]
  exact ⟨hWF, hCE, hLNS, hωv, theorem_5_5 hWF hCE hLNS hωv fun f => f.elim⟩

end FirstWelfare

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Second Welfare Theorem in `ℓ∞` (Acemoglu, §§5.6–5.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, Theorem 5.7 (MS pp. 199–200) and
its proof sketch in §5.7 (MS pp. 201–203).

The commodity space is `ℓ∞(ℝᴷ)` (`SWTSpace K`, SLP's `BddSeq (Fin K → ℝ)`): bounded sequences
`x = (x₀, x₁, …)` with `x_t ∈ ℝᴷ` the bundle at date `t`; `x[T] = (x₀, …, x_T, 0, …)` is SLP's
`seqTrunc T x`. There are finitely many households `i : ι` and firms `f : κ`, an aggregate
endowment `ω ≥ 0`, and feasibility is `Σᵢ xᵢ ≤ ω + Σ_f y_f` coordinatewise (`swtFeasible`,
`swtParetoOptimal`). Local nonsatiation (Definition 5.3) in this space: `swtLNS`.

* **Theorem 5.7** (`theorem_5_7`), with the book's hypotheses (convex consumption and production
  sets, cones, continuous quasi-concave utilities, local nonsatiation, `0 ∈ Xᵢ`), endowment
  `ω ≥ 0`, any shares `θ`, and the truncation hypotheses in SLP's form (Assumptions 15.6–15.7:
  `x[T] ∈ Xᵢ` and `y[T] ∈ Y_f` for large `T`, and `uᵢ(x) > uᵢ(x′) ⇒ uᵢ(x[T]) > uᵢ(x′)` for large
  `T`). The conclusion: a price sequence `p_{t,k} ≥ 0` with `Σ_t Σ_k p_{t,k} < ∞`, whose inner
  product `p · x` is a continuous linear functional, and endowments `ω**ᵢ` with `Σᵢ ω**ᵢ = ω`,
  such that (2) firms maximise profit, (3) preferred bundles cost at least `p · w**ᵢ`, and, if
  every `p · w**ᵢ > 0`, `(x**, y**, p)` is a competitive equilibrium.
* §5.7, Part 1, (5.17) (`section_5_7_part1`): separation of the preferred sets from the
  production set **with free disposal** `Σ_f Y_f + {ω} − ℓ∞₊`, which always has an interior
  point (`swt_interior_nonempty`). The book's set `Σ_f Y_f + {ω}` need not have one, although
  the book says it does because the `Y_f` are cones (`section_5_7_interior_printed_false`).
* §5.7, Part 2: the bound `Σ_{t ≤ T} |φ(x̄_t)| ≤ ‖φ‖ ‖x‖` (`section_5_7_part2_bound`, SLP
  Lemma 15.5) and the regular part `φ̄(x) = lim_T φ(x[T]) = Σ_t p_t · x_t`
  (`section_5_7_part2`, SLP Lemma 15.5 and (3)).

The proof follows the book's two parts, but where the book needs semistrict quasi-concavity (SLP
Assumption 15.2) it uses local nonsatiation: every weakly preferred bundle is a limit of strictly
preferred ones (`swt_lns_mem_closure`).
-/

namespace Acemoglu.Foundations

open Filter Topology StokeyLucasPrescott.ParetoOptimaEquilibria
open scoped ENNReal

section SecondWelfare

/-- The commodity space `ℓ∞(ℝᴷ)` of §5.6 (MS p. 199): bounded sequences of `ℝᴷ` bundles. -/
abbrev SWTSpace (K : ℕ) : Type := BddSeq (Fin K → ℝ)

variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinatewise nonnegativity `v ≥ 0` in `ℓ∞(ℝᴷ)`. -/
def swtNonneg (v : SWTSpace K) : Prop := ∀ t k, 0 ≤ v t k

/-- The unit bundle: one unit of good `k` at date `t`. -/
noncomputable def swtUnit (t : ℕ) (k : Fin K) : SWTSpace K := lp.single ∞ t (Pi.single k 1)

/-- Acemoglu, §5.6, MS p. 195, in `ℓ∞(ℝᴷ)`: feasibility `xᵢ ∈ Xᵢ`, `y_f ∈ Y_f`,
`Σᵢ xᵢ ≤ ω + Σ_f y_f`. -/
def swtFeasible (X : ι → Set (SWTSpace K)) (Y : κ → Set (SWTSpace K)) (ω : SWTSpace K)
    (x : ι → SWTSpace K) (y : κ → SWTSpace K) : Prop :=
  (∀ i, x i ∈ X i) ∧ (∀ f, y f ∈ Y f) ∧ swtNonneg (ω + ∑ f, y f - ∑ i, x i)

/-- Acemoglu, Definition 5.2, MS p. 196, in `ℓ∞(ℝᴷ)`. -/
def swtParetoOptimal (X : ι → Set (SWTSpace K)) (u : ι → SWTSpace K → ℝ)
    (Y : κ → Set (SWTSpace K)) (ω : SWTSpace K) (x : ι → SWTSpace K) (y : κ → SWTSpace K) :
    Prop :=
  swtFeasible X Y ω x y ∧ ¬ ∃ x' y', swtFeasible X Y ω x' y' ∧
    (∀ i, u i (x i) ≤ u i (x' i)) ∧ ∃ i, u i (x i) < u i (x' i)

/-- Acemoglu, Definition 5.3, MS p. 196, in `ℓ∞(ℝᴷ)`: `u` is strictly increasing in some good
`k` at some date `t` at `z`. -/
def swtLNS (X : Set (SWTSpace K)) (u : SWTSpace K → ℝ) (z : SWTSpace K) : Prop :=
  ∃ t k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + ε • swtUnit t k ∈ X ∧ u z < u (z + ε • swtUnit t k)

/-- Acemoglu, Definition 5.1, MS pp. 195–196, in `ℓ∞(ℝᴷ)`, for the economy with endowments `ω'ᵢ`
and shares `θ`, with the price system given by a functional `ψ` (the value `p · x`). -/
def swtCompetitiveEq (X : ι → Set (SWTSpace K)) (u : ι → SWTSpace K → ℝ)
    (Y : κ → Set (SWTSpace K)) (ω' : ι → SWTSpace K) (θ : ι → κ → ℝ) (x : ι → SWTSpace K)
    (y : κ → SWTSpace K) (ψ : StrongDual ℝ (SWTSpace K)) : Prop :=
  swtFeasible X Y (∑ i, ω' i) x y ∧ (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
    ∀ i, ∀ z ∈ X i, ψ z ≤ ψ (ω' i + ∑ f, θ i f • y f) → u i z ≤ u i (x i)

/-- Coordinates of a sum. -/
theorem swt_sum_apply {α : Type*} (s : Finset α) (v : α → SWTSpace K) (t : ℕ) (k : Fin K) :
    (∑ a ∈ s, v a) t k = ∑ a ∈ s, v a t k := by
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]

/-- Under local nonsatiation at `z`, `z` is a limit of strictly preferred bundles. -/
theorem swt_lns_mem_closure {X : Set (SWTSpace K)} {u : SWTSpace K → ℝ} {z : SWTSpace K}
    (h : swtLNS X u z) : z ∈ closure {v | v ∈ X ∧ u z < u v} := by
  obtain ⟨t, k, hev⟩ := h
  have hc : Continuous fun ε : ℝ => z + ε • swtUnit t k := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => z + ε • swtUnit t k) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim hev

/-- The production set with free disposal, `Σ_f Y_f + {ω} − ℓ∞₊` (the set `Y′` of §5.7, Part 1,
corrected): the bundles `b ≤ ω + Σ_f y_f` with `y_f ∈ Y_f`. -/
def swtDisposalSet (Y : κ → Set (SWTSpace K)) (ω : SWTSpace K) : Set (SWTSpace K) :=
  {b | ∃ y' : κ → SWTSpace K, (∀ f, y' f ∈ Y f) ∧ swtNonneg (ω + ∑ f, y' f - b)}

theorem swt_disposal_convex {Y : κ → Set (SWTSpace K)} (hY : ∀ f, Convex ℝ (Y f))
    (ω : SWTSpace K) : Convex ℝ (swtDisposalSet Y ω) := by
  rintro b₁ ⟨y₁, hy₁, hn₁⟩ b₂ ⟨y₂, hy₂, hn₂⟩ a b ha hb hab
  refine ⟨fun f => a • y₁ f + b • y₂ f, fun f => hY f (hy₁ f) (hy₂ f) ha hb hab, fun t k => ?_⟩
  have e : ω + ∑ f, (a • y₁ f + b • y₂ f) - (a • b₁ + b • b₂) =
      a • (ω + ∑ f, y₁ f - b₁) + b • (ω + ∑ f, y₂ f - b₂) := by
    have hω : ω = a • ω + b • ω := by rw [← add_smul, hab, one_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    conv_lhs => rw [hω]
    module
  rw [e, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hn₁ t k)) (mul_nonneg hb (hn₂ t k))

/-- The constant bundle `(c, c, …)` with every good equal to `c`. -/
noncomputable def swtConst (c : ℝ) : SWTSpace K :=
  BddSeq.mk (fun _ _ => c) |c| fun _ =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg c)).2 fun _ => by simp

theorem swtConst_apply (c : ℝ) (t : ℕ) (k : Fin K) : (swtConst c : SWTSpace K) t k = c := rfl

/-- §5.7, Part 1, corrected: when every `Y_f` contains `0` (e.g. is a cone), the production set
with free disposal has an interior point, `ω − (1, 1, …)`. -/
theorem swt_interior_nonempty {Y : κ → Set (SWTSpace K)} (hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f)
    (ω : SWTSpace K) : (interior (swtDisposalSet Y ω)).Nonempty := by
  refine ⟨ω - swtConst 1, interior_mono (s := Metric.ball (ω - swtConst 1) (1 / 2)) ?_
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by norm_num))⟩
  intro b hb
  refine ⟨fun _ => 0, hY0, fun t k => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hb
  set c : SWTSpace K := b - (ω - swtConst 1) with hc
  have h1 : |c t k| ≤ ‖c‖ := (norm_le_pi_norm (c t) k).trans (norm_seq_coord_le c t)
  rw [hc] at h1
  rw [lp.coeFn_sub, lp.coeFn_sub] at h1
  simp only [Pi.sub_apply, swtConst_apply] at h1
  simp only [Finset.sum_const_zero, add_zero, lp.coeFn_sub, Pi.sub_apply]
  have := (abs_le.1 (h1.trans hb.le)).2
  linarith

/-- **§5.7, Part 1, the interior-point claim is false as printed** (Acemoglu, MS p. 201: "since
each production set is a cone, `Y′ = Σ_f Y_f + {ω}` has an interior point"). With one firm,
`Y = {0}` (a convex cone) and `ω = 0`, `Y′ = {0}` has empty interior in `ℓ∞(ℝ)`. (With free
disposal the set does have interior points: `swt_interior_nonempty`.) -/
theorem section_5_7_interior_printed_false :
    ¬ ∀ (Y : Unit → Set (SWTSpace 1)) (ω : SWTSpace 1), (∀ f, Convex ℝ (Y f)) →
      (∀ f, ∀ v ∈ Y f, ∀ c : ℝ, 0 ≤ c → c • v ∈ Y f) →
      (interior {b | ∃ y' : Unit → SWTSpace 1, (∀ f, y' f ∈ Y f) ∧
        b = ω + ∑ f, y' f}).Nonempty := by
  intro hall
  obtain ⟨b, hb⟩ := hall (fun _ => {0}) 0 (fun _ => convex_singleton 0)
    (fun _ v hv c _ => by rw [Set.mem_singleton_iff.1 hv, smul_zero]; rfl)
  have hS : {b : SWTSpace 1 | ∃ y' : Unit → SWTSpace 1, (∀ f, y' f ∈ ({0} : Set (SWTSpace 1))) ∧
      b = 0 + ∑ f, y' f} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_add]
    exact ⟨fun ⟨y', hy', hv⟩ => by simp [hv, hy'],
      fun hv => ⟨fun _ => 0, fun _ => rfl, by simp [hv]⟩⟩
  rw [hS] at hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b hb
  have hb0 : b = 0 := Set.mem_singleton_iff.1 (interior_subset hb)
  subst hb0
  set v : SWTSpace 1 := (r / 2) • swtUnit 0 0 with hv
  have hvn : ‖v‖ < r := by
    rw [hv, norm_smul, swtUnit, lp.norm_single (by norm_num), Pi.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hmem : v ∈ ({0} : Set (SWTSpace 1)) :=
    interior_subset (hball (by rwa [Metric.mem_ball, dist_zero_right]))
  have h00 : v 0 0 = r / 2 := by
    rw [hv, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, swtUnit, lp.single_apply_self]
    simp
  rw [Set.mem_singleton_iff.1 hmem] at h00
  simp at h00
  linarith

/-- §5.7, Part 1, corrected: at a Pareto optimum, the set of sums of weakly preferred bundles
with one strictly preferred (`preferredSum`, SLP) misses the production set with free disposal,
and some nonzero continuous linear functional separates them (Theorem A.25 / SLP). -/
theorem swt_separation {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hYc : ∀ f, Convex ℝ (Y f))
    (hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f) (hPO : swtParetoOptimal X u Y ω x y) {h : ι}
    {xhat : SWTSpace K} (hxhat : xhat ∈ X h) (hsat : u h (x h) < u h xhat) :
    ∃ φ : StrongDual ℝ (SWTSpace K), φ ≠ 0 ∧
      ∀ a ∈ preferredSum X u x h, ∀ b ∈ swtDisposalSet Y ω, φ b ≤ φ a := by
  classical
  have hA : Convex ℝ (preferredSum X u x h) := by
    rintro _ ⟨z, hz, hzh, rfl⟩ _ ⟨z', hz', hzh', rfl⟩ a b ha hb hab
    refine ⟨fun i => a • z i + b • z' i, fun i => ?_, ?_, ?_⟩
    · exact (hqc i (u i (x i))) ⟨(hz i).1, (hz i).2⟩ ⟨(hz' i).1, (hz' i).2⟩ ha hb hab
    · exact ((hqc h).convex_gt (u h (x h)) ⟨(hz h).1, hzh⟩ ⟨(hz' h).1, hzh'⟩ ha hb hab).2
    · rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
  have hdisj : Disjoint (preferredSum X u x h) (swtDisposalSet Y ω) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, hzh, rfl⟩ ⟨y', hy', hn⟩
    exact hPO.2 ⟨z, y', ⟨fun i => (hz i).1, hy', hn⟩, fun i => (hz i).2, h, hzh⟩
  exact exists_separating_of_interior hA (swt_disposal_convex hYc ω)
    (preferredSum_nonempty hPO.1.1 hxhat hsat) (swt_interior_nonempty hY0 ω) hdisj

/-- §5.7, Part 1, the separation extended to every profile of weakly preferred bundles (the
book's `x ∈ P̄`): by local nonsatiation each weakly preferred bundle is a limit of strictly
preferred ones (replacing SLP's use of Assumption 15.2). -/
theorem swt_le_of_weaklyPreferred {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {B : Set (SWTSpace K)} {x : ι → SWTSpace K} {h : ι}
    (hlns : ∀ z ∈ X h, swtLNS (X h) (u h) z) {φ : StrongDual ℝ (SWTSpace K)}
    (hsep : ∀ a ∈ preferredSum X u x h, ∀ b ∈ B, φ b ≤ φ a) (z : ι → SWTSpace K)
    (hz : ∀ i, z i ∈ X i ∧ u i (x i) ≤ u i (z i)) {b : SWTSpace K} (hb : b ∈ B) :
    φ b ≤ φ (∑ i, z i) := by
  classical
  set R := ∑ i ∈ Finset.univ \ {h}, z i with hR
  have hstrict : {v | v ∈ X h ∧ u h (x h) < u h v} ⊆ {v | φ b ≤ φ (v + R)} := by
    rintro v ⟨hv, hvlt⟩
    have hmem : ∑ i, Function.update z h v i ∈ preferredSum X u x h := by
      refine ⟨Function.update z h v, fun i => ?_, by simpa using hvlt, rfl⟩
      rcases eq_or_ne i h with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hv, hvlt.le⟩
      · simp only [Function.update_of_ne hi]
        exact hz i
    have := hsep _ hmem b hb
    rwa [Finset.sum_update_of_mem (Finset.mem_univ h)] at this
  have hclosed : IsClosed {v | φ b ≤ φ (v + R)} :=
    isClosed_le continuous_const (φ.continuous.comp (continuous_id.add continuous_const))
  have hcl : z h ∈ closure {v | v ∈ X h ∧ u h (x h) < u h v} :=
    closure_mono (s := {v | v ∈ X h ∧ u h (z h) < u h v})
      (fun v (hv : v ∈ X h ∧ u h (z h) < u h v) =>
        (⟨hv.1, (hz h).2.trans_lt hv.2⟩ : v ∈ X h ∧ u h (x h) < u h v))
      (swt_lns_mem_closure (hlns _ (hz h).1))
  have hzh : z h ∈ {v | φ b ≤ φ (v + R)} := closure_minimal hstrict hclosed hcl
  rwa [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ h)]

/-- Truncations of a nonnegative bundle are nonnegative, and `v − v[T] ≥ 0`. -/
theorem swt_trunc_nonneg {v : SWTSpace K} (hv : swtNonneg v) (T : ℕ) :
    swtNonneg (seqTrunc T v) ∧ swtNonneg (v - seqTrunc T v) := by
  refine ⟨fun t k => ?_, fun t k => ?_⟩
  · rw [seqTrunc_apply]
    split_ifs
    · exact hv t k
    · simp
  · rw [lp.coeFn_sub, Pi.sub_apply, seqTrunc_apply]
    split_ifs
    · simp
    · simpa using hv t k

/-- **§5.7, Part 1** (Acemoglu, (5.17), MS p. 202), corrected: at a Pareto optimum (convex
production sets containing `0`, quasi-concave utilities, local nonsatiation everywhere) some
continuous linear functional `φ` is nonnegative on `ℓ∞₊`, vanishes on the unused resources
`d = ω + Σ_f y_f** − Σᵢ xᵢ**`, makes each `xᵢ**` cost-minimising on the weakly preferred set and
each `y_f**` profit-maximising. (The separating functional is nonzero; it is the separation of
the preferred sets from `Σ_f Y_f + {ω} − ℓ∞₊`.) -/
theorem section_5_7_part1 [Nonempty ι] {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hYc : ∀ f, Convex ℝ (Y f)) (hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f)
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z)
    (hPO : swtParetoOptimal X u Y ω x y) :
    ∃ φ : StrongDual ℝ (SWTSpace K), φ ≠ 0 ∧ (∀ v, swtNonneg v → 0 ≤ φ v) ∧
      φ (ω + ∑ f, y f - ∑ i, x i) = 0 ∧
      (∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → φ (x i) ≤ φ z) ∧
      ∀ f, ∀ w ∈ Y f, φ w ≤ φ (y f) := by
  classical
  obtain ⟨⟨hxX, hyY, hd⟩, -⟩ := id hPO
  obtain ⟨h⟩ := ‹Nonempty ι›
  obtain ⟨tt, kk, hev⟩ := hlns h _ (hxX h)
  obtain ⟨ε, hε⟩ := hev.exists
  obtain ⟨φ, hφ0, hsep⟩ := swt_separation hqc hYc hY0 hPO hε.1 hε.2
  have hext := swt_le_of_weaklyPreferred (hlns h) hsep
  have hB : ∀ b, swtNonneg (ω + ∑ f, y f - b) → φ b ≤ φ (∑ i, x i) := fun b hb =>
    hext x (fun i => ⟨hxX i, le_rfl⟩) ⟨y, hyY, hb⟩
  have hpos : ∀ v, swtNonneg v → 0 ≤ φ v := by
    intro v hv
    have := hB (∑ i, x i - v) fun t k => by
      have h1 := hd t k
      have e : ω + ∑ f, y f - (∑ i, x i - v) = (ω + ∑ f, y f - ∑ i, x i) + v := by abel
      rw [e, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
      exact add_nonneg h1 (hv t k)
    rw [map_sub] at this
    linarith
  have e : ∑ i, x i = ω + ∑ f, y f - (ω + ∑ f, y f - ∑ i, x i) := by abel
  have hφd : φ (ω + ∑ f, y f - ∑ i, x i) = 0 := by
    have h1 := hB (ω + ∑ f, y f) fun t k => by simp
    have h2 := hpos _ hd
    rw [e, map_sub] at h1
    linarith
  have hφsum : φ (∑ i, x i) = φ (ω + ∑ f, y f) := by
    rw [e, map_sub, hφd, sub_zero]
  refine ⟨φ, hφ0, hpos, hφd, fun i z hz hle => ?_, fun f w hw => ?_⟩
  · have key := hext (Function.update x i z) (fun i' => by
      rcases eq_or_ne i' i with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hz, hle⟩
      · simp only [Function.update_of_ne hi]
        exact ⟨hxX i', le_rfl⟩) (b := ∑ i, x i) ⟨y, hyY, hd⟩
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) x, map_add,
      map_add] at key
    linarith
  · have key := hext x (fun i => ⟨hxX i, le_rfl⟩)
      (b := ω + ∑ f', Function.update y f w f') ⟨Function.update y f w, fun f' => by
        rcases eq_or_ne f' f with rfl | hf
        · simp only [Function.update_self]
          exact hw
        · simp only [Function.update_of_ne hf]
          exact hyY f', fun t k => by simp⟩
    rw [hφsum, Finset.sum_update_of_mem (Finset.mem_univ f),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ f) y, map_add, map_add,
      map_add, map_add] at key
    linarith

/-- **§5.7, Part 2** (Acemoglu, MS pp. 202–203), corrected: under the truncation hypotheses
(SLP Assumptions 15.6–15.7), local nonsatiation, `ω ≥ 0` and feasibility, the regular part
`φ̄ = seqRegularPart φ` (`φ̄(x) = lim_T φ(x[T])`) of a functional `φ` as in Part 1 can replace
`φ`: it is nonnegative, vanishes on the unused resources, makes each `xᵢ**` cost-minimising on
the weakly preferred set and each `y_f**` profit-maximising. The book's argument ("not taking
limits") compares truncations of both bundles; the proof here compares `φ(xᵢ**)` with
`φ(z[T])` and uses that `φ̄` and `φ` agree on the allocation, as in SLP Theorem 15.6. -/
theorem section_5_7_part2 {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z)
    (hXT : ∀ i, SeqTruncClosed (X i)) (htail : ∀ i, SeqTailInsensitive (X i) (u i))
    (hYT : ∀ f, SeqTruncClosed (Y f)) (hω : swtNonneg ω) (hF : swtFeasible X Y ω x y)
    {φ : StrongDual ℝ (SWTSpace K)} (hpos : ∀ v, swtNonneg v → 0 ≤ φ v)
    (hφd : φ (ω + ∑ f, y f - ∑ i, x i) = 0)
    (hcons : ∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → φ (x i) ≤ φ z)
    (hfirm : ∀ f, ∀ w ∈ Y f, φ w ≤ φ (y f)) :
    (∀ v, swtNonneg v → 0 ≤ seqRegularPart φ v) ∧
      seqRegularPart φ (ω + ∑ f, y f - ∑ i, x i) = 0 ∧
      (∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → seqRegularPart φ (x i) ≤ seqRegularPart φ z) ∧
      (∀ f, ∀ w ∈ Y f, seqRegularPart φ w ≤ seqRegularPart φ (y f)) := by
  obtain ⟨hxX, hyY, hd⟩ := hF
  set d := ω + ∑ f, y f - ∑ i, x i with hd_def
  set ψ := seqRegularPart φ with hψ
  have hψcons : ∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → φ (x i) ≤ ψ z := by
    intro i z hz hle
    have key : ∀ v ∈ X i, u i (x i) < u i v → φ (x i) ≤ ψ v := fun v hv hlt =>
      ge_of_tendsto (tendsto_apply_seqTrunc φ v)
        (((htail i).eventually (hXT i) hv (hxX i) hlt).mono fun _ hT =>
          hcons i _ hT.1 hT.2.le)
    have hcl : z ∈ closure {v | v ∈ X i ∧ u i (x i) < u i v} :=
      closure_mono (s := {v | v ∈ X i ∧ u i z < u i v})
        (fun v (hv : v ∈ X i ∧ u i z < u i v) =>
          (⟨hv.1, hle.trans_lt hv.2⟩ : v ∈ X i ∧ u i (x i) < u i v))
        (swt_lns_mem_closure (hlns i z hz))
    exact closure_minimal (fun v hv => key v hv.1 hv.2)
      (isClosed_le continuous_const ψ.continuous) hcl
  have hψfirm : ∀ f, ∀ w ∈ Y f, ψ w ≤ φ (y f) := fun f =>
    seq_support_step1_firm (hYT f) (hfirm f)
  have hψpos : ∀ v, swtNonneg v → 0 ≤ ψ v := fun v hv =>
    ge_of_tendsto (tendsto_apply_seqTrunc φ v)
      (Eventually.of_forall fun T => hpos _ (swt_trunc_nonneg hv T).1)
  have hψω : ψ ω ≤ φ ω := le_of_tendsto (tendsto_apply_seqTrunc φ ω)
    (Eventually.of_forall fun T => by
      have := hpos _ (swt_trunc_nonneg hω T).2
      rw [map_sub] at this
      linarith)
  have eφ : ∑ i, φ (x i) + φ d = φ ω + ∑ f, φ (y f) := by
    rw [← map_sum, ← map_sum, ← map_add, ← map_add, hd_def]; congr 1; abel
  have eψ : ∑ i, ψ (x i) + ψ d = ψ ω + ∑ f, ψ (y f) := by
    rw [← map_sum, ← map_sum, ← map_add, ← map_add, hd_def]; congr 1; abel
  have hS1 : ∀ i ∈ Finset.univ, 0 ≤ ψ (x i) - φ (x i) := fun i _ =>
    sub_nonneg.2 (hψcons i _ (hxX i) le_rfl)
  have hS2 : ∀ f ∈ Finset.univ, 0 ≤ φ (y f) - ψ (y f) := fun f _ =>
    sub_nonneg.2 (hψfirm f _ (hyY f))
  have htot : ∑ i, (ψ (x i) - φ (x i)) + ψ d + ∑ f, (φ (y f) - ψ (y f)) + (φ ω - ψ ω) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hs1 := Finset.sum_nonneg hS1
  have hs2 := Finset.sum_nonneg hS2
  have hψd0 := hψpos d hd
  have hS1z : ∑ i, (ψ (x i) - φ (x i)) = 0 := by linarith
  have hS2z : ∑ f, (φ (y f) - ψ (y f)) = 0 := by linarith
  have hψx : ∀ i, ψ (x i) = φ (x i) := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg hS1).1 hS1z i (Finset.mem_univ i)
    linarith
  have hψy : ∀ f, ψ (y f) = φ (y f) := fun f => by
    have := (Finset.sum_eq_zero_iff_of_nonneg hS2).1 hS2z f (Finset.mem_univ f)
    linarith
  refine ⟨hψpos, by linarith, fun i z hz hle => ?_, fun f w hw => ?_⟩
  · rw [hψx]
    exact hψcons i z hz hle
  · rw [hψy]
    exact hψfirm f w hw

/-- **§5.7, Part 2, the bound** (Acemoglu, MS p. 202): `Σ_{t < n} |φ(x̄_t)| ≤ ‖φ‖ ‖x‖`, where
`x̄_t` is `x` with zeros everywhere except date `t` (SLP Lemma 15.5, `coordFunctional`). -/
theorem section_5_7_part2_bound (φ : StrongDual ℝ (SWTSpace K)) (x : SWTSpace K) (n : ℕ) :
    ∑ t ∈ Finset.range n, |φ (lp.single ∞ t (x t))| ≤ ‖φ‖ * ‖x‖ :=
  sum_abs_coordFunctional_le φ x n

/-- **§5.7, Part 2, the inner product** (Acemoglu, MS pp. 202–203): `φ̄(x) = lim_T φ(x[T])`
exists, is a continuous linear functional with `‖φ̄‖ ≤ ‖φ‖`, and equals `Σ_t p_t · x_t` with
`p_{t,k} = φ(e_{t,k})` and `Σ_t Σ_k |p_{t,k}| ≤ ‖φ‖` (SLP Lemma 15.5 and (3)). -/
theorem section_5_7_part2_prices (φ : StrongDual ℝ (SWTSpace K)) :
    (∀ x : SWTSpace K, Tendsto (fun T => φ (seqTrunc T x)) atTop (𝓝 (seqRegularPart φ x))) ∧
      ‖seqRegularPart φ‖ ≤ ‖φ‖ ∧
      Summable (fun t => ∑ k, |φ (swtUnit t k)|) ∧ ∑' t, ∑ k, |φ (swtUnit t k)| ≤ ‖φ‖ ∧
      ∀ x : SWTSpace K,
        HasSum (fun t => ∑ k, φ (swtUnit t k) * x t k) (seqRegularPart φ x) :=
  ⟨(lemma_15_5 φ).1, (lemma_15_5 φ).2.2.2.1, seqRegularPart_euclid φ⟩

/-- Assembling Theorem 5.7 from a price `ψ` with an inner-product form that supports the
allocation: the endowments `ω**ᵢ = xᵢ** − Σ_f θᵢ_f y_f**`, plus the unused resources
`ω + Σ_f y_f** − Σᵢ xᵢ**` for household `h`, sum to `ω` and give incomes `ψ(w**ᵢ) = ψ(xᵢ**)`;
with positive incomes, `0 ∈ Xᵢ` is a cheaper point and the budget maximisation follows
(the Remark after SLP Theorem 15.4). -/
theorem swt_assemble {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hXc : ∀ i, Convex ℝ (X i)) (hcont : ∀ i, ContinuousOn (u i) (X i))
    (h0 : ∀ i, (0 : SWTSpace K) ∈ X i) (hF : swtFeasible X Y ω x y) (θ : ι → κ → ℝ)
    (hθ : ∀ f, ∑ i, θ i f = 1) (h : ι) {ψ : StrongDual ℝ (SWTSpace K)}
    (hψd : ψ (ω + ∑ f, y f - ∑ i, x i) = 0)
    (hψcons : ∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → ψ (x i) ≤ ψ z)
    (hψfirm : ∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) (p : ℕ → Fin K → ℝ) (hp0 : ∀ t k, 0 ≤ p t k)
    (hps : Summable fun t => ∑ k, p t k)
    (hrep : ∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) :
    ∃ (p : ℕ → Fin K → ℝ) (ψ : StrongDual ℝ (SWTSpace K)) (ω' : ι → SWTSpace K),
      (∀ t k, 0 ≤ p t k) ∧ Summable (fun t => ∑ k, p t k) ∧
      (∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) ∧
      ∑ i, ω' i = ω ∧
      (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
      (∀ i, ∀ z ∈ X i, u i (x i) < u i z → ψ (ω' i + ∑ f, θ i f • y f) ≤ ψ z) ∧
      ((∀ i, 0 < ψ (ω' i + ∑ f, θ i f • y f)) → swtCompetitiveEq X u Y ω' θ x y ψ) := by
  classical
  obtain ⟨hxX, hyY, hd⟩ := hF
  set d := ω + ∑ f, y f - ∑ i, x i with hd_def
  obtain ⟨ω', hω'⟩ : ∃ ω' : ι → SWTSpace K,
      ∀ i, ω' i = x i - ∑ f, θ i f • y f + if i = h then d else 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, ω' i + ∑ f, θ i f • y f = x i + if i = h then d else 0 := fun i => by
    rw [hω']; abel
  have hψw : ∀ i, ψ (ω' i + ∑ f, θ i f • y f) = ψ (x i) := fun i => by
    rw [hw, map_add]
    split_ifs
    · rw [hψd, add_zero]
    · rw [ψ.map_zero, add_zero]
  have hsumω : ∑ i, ω' i = ω := by
    have e1 : ∑ i, ∑ f, θ i f • y f = ∑ f, y f := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => by rw [← Finset.sum_smul, hθ, one_smul]
    have e2 : ∑ i, (if i = h then d else 0) = d := by
      rw [Finset.sum_ite_eq' Finset.univ h, ite_eq_left (Finset.mem_univ h)]
    rw [Finset.sum_congr rfl fun i _ => hω' i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      e1, e2, hd_def]
    abel
  refine ⟨p, ψ, ω', hp0, hps, hrep, hsumω, hψfirm, fun i z hz hlt => ?_, fun hinc => ?_⟩
  · rw [hψw]
    exact hψcons i z hz hlt.le
  · refine ⟨⟨hxX, hyY, by rwa [hsumω]⟩, hψfirm, fun i z hz hbud => ?_⟩
    rw [hψw] at hbud
    have hcheap : ψ 0 < ψ (x i) := by
      rw [ψ.map_zero, ← hψw]
      exact hinc i
    exact seq_budget_max_of_cheaper (hXc i) (hcont i) (hψcons i) (h0 i) hcheap z hz hbud

/-- **Theorem 5.7** (Second Welfare Theorem, Acemoglu, MS pp. 199–200), corrected. Let
`(x**, y**)` be Pareto optimal in `ℓ∞(ℝᴷ)` with finitely many households and firms. Assume
convex consumption and production sets, production sets that are cones, continuous
quasi-concave utilities that are locally nonsatiated at every bundle, `0 ∈ Xᵢ`, an endowment
`ω ≥ 0`, and the truncation hypotheses (SLP Assumptions 15.6–15.7; the book's form differs, see
the notes). Let `θ` be any shares. Then there are prices `p_{t,k} ≥ 0` with
`Σ_t Σ_k p_{t,k} < ∞`, whose value `ψ(v) = Σ_t Σ_k p_{t,k} v_{t,k}` is a continuous linear
functional, and endowments `ω**` with
(1) `Σᵢ ω**ᵢ = ω`, (2) `ψ(y) ≤ ψ(y_f**)` for `y ∈ Y_f`, (3) `uᵢ(z) > uᵢ(xᵢ**)` implies
`ψ(z) ≥ ψ(w**ᵢ)`, `w**ᵢ = ω**ᵢ + Σ_f θᵢ_f y_f**`; and if `ψ(w**ᵢ) > 0` for every `i`, then
`(x**, y**, ψ)` is a competitive equilibrium of the economy with endowments `ω**` and shares
`θ`. -/
theorem theorem_5_7 [Nonempty ι] {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hXc : ∀ i, Convex ℝ (X i)) (hYc : ∀ f, Convex ℝ (Y f))
    (hYcone : ∀ f, ∀ v ∈ Y f, ∀ c : ℝ, 0 ≤ c → c • v ∈ Y f)
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hcont : ∀ i, ContinuousOn (u i) (X i))
    (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z) (h0 : ∀ i, (0 : SWTSpace K) ∈ X i)
    (hXT : ∀ i, SeqTruncClosed (X i)) (htail : ∀ i, SeqTailInsensitive (X i) (u i))
    (hYT : ∀ f, SeqTruncClosed (Y f)) (hω : swtNonneg ω) (θ : ι → κ → ℝ)
    (hθ : ∀ f, ∑ i, θ i f = 1) (hPO : swtParetoOptimal X u Y ω x y) :
    ∃ (p : ℕ → Fin K → ℝ) (ψ : StrongDual ℝ (SWTSpace K)) (ω' : ι → SWTSpace K),
      (∀ t k, 0 ≤ p t k) ∧ Summable (fun t => ∑ k, p t k) ∧
      (∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) ∧
      ∑ i, ω' i = ω ∧
      (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
      (∀ i, ∀ z ∈ X i, u i (x i) < u i z → ψ (ω' i + ∑ f, θ i f • y f) ≤ ψ z) ∧
      ((∀ i, 0 < ψ (ω' i + ∑ f, θ i f • y f)) → swtCompetitiveEq X u Y ω' θ x y ψ) := by
  classical
  have hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f := fun f => by
    simpa using hYcone f _ (hPO.1.2.1 f) 0 le_rfl
  obtain ⟨φ, -, hpos, hφd, hcons, hfirm⟩ := section_5_7_part1 hYc hY0 hqc hlns hPO
  obtain ⟨-, hψd, hψcons, hψfirm⟩ :=
    section_5_7_part2 hlns hXT htail hYT hω hPO.1 hpos hφd hcons hfirm
  obtain ⟨-, -, hsumm, -, hrep⟩ := section_5_7_part2_prices φ
  obtain ⟨h⟩ := ‹Nonempty ι›
  have hp0 : ∀ t k, 0 ≤ φ (swtUnit t k) := fun t k => hpos _ fun t' k' => by
    rw [swtUnit, lp.single_apply]
    by_cases h1 : t' = t
    · subst h1
      simp only [Pi.single_eq_same, Pi.single_apply]
      split_ifs <;> norm_num
    · simp [Pi.single_eq_of_ne h1]
  exact swt_assemble hXc hcont h0 hPO.1 θ hθ h hψd hψcons hψfirm
    (fun t k => φ (swtUnit t k)) hp0 (by simpa only [abs_of_nonneg (hp0 _ _)] using hsumm) hrep

end SecondWelfare

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 5.13 and 5.14: the hypotheses of the Second Welfare Theorem

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, Exercises 5.13–5.14, MS p. 214.

* **Exercise 5.13 (1)** (`exercise_5_13_1`): discounted utility `Σ_t βᵗ u(x_t)` with `u`
  continuous on a compact `X ∋ 0` and `0 ≤ β < 1` satisfies the book's truncation hypothesis
  `u(x) > u(x′) ⇒ u(x[T]) > u(x′[T])` for large `T`, and also the form used by `theorem_5_7`
  (SLP Assumption 15.7), and truncations stay in `X × X × ⋯` (via SLP Exercise 15.10).
* **Exercise 5.13 (2)** (`exercise_5_13_2`): if date-`t + 1` production depends only on the
  date-`t` plan and producing nothing is always possible (free disposal), then `y[T] ∈ Y` for every
  `T`. A neoclassical instance: `exercise_5_13_2_neoclassical`.
* **Exercise 5.14 (1)** (`exercise_5_14_1`): CRRA utility `(c^{1−θ} − 1)/(1 − θ)` with `θ ≥ 1`
  (`log c` at `θ = 1`, `crraUtility`) tends to `−∞` at `0` (`crra_tendsto_atBot`), so no
  real-valued utility continuous at `0` extends it, and `0` cannot be in the consumption set as
  Theorem 5.7 requires.
* **Exercise 5.14 (2)** (`exercise_5_14_2`): Theorem 5.7 with a bundle `e = (ε, …, ε) ∈ Xᵢ` in
  place of `0 ∈ Xᵢ`, truncations padded with `e` (`e + (x − e)[T] ∈ Xᵢ`), and an aggregate
  endowment `ω ≥ |H| e`; the equilibrium conclusion holds when `p · w**ᵢ > p · e` (the book's "`ε`
  sufficiently small"). Proof: translate the economy by `e` and apply `theorem_5_7`
  (`swt_translate_pareto`).
* **Exercise 5.14 (3)** (`exercise_5_14_3`): for `θ > 1` the one-good CRRA economy with
  consumption bounded below by `ε > 0` satisfies the household hypotheses of the modified theorem
  (`crra_concaveOn`, `crra_strictMonoOn`, `crra_abs_le`). The case `θ = 1` (log utility, unbounded
  above) is not covered here.
-/

namespace Acemoglu.Foundations

open Filter Topology Set StokeyLucasPrescott.ParetoOptimaEquilibria
open scoped ENNReal

section SecondWelfareExercises

variable {K : ℕ}

/-! ### Exercise 5.13 -/

/-- **Exercise 5.13 (1)**: for `u` continuous on a compact `C ⊆ ℝᴷ` with `0 ∈ C` and
`0 ≤ β < 1`, the discounted utility `U(x) = Σ_t βᵗ u(x_t)` on `C × C × ⋯` satisfies the book's
hypothesis of Theorem 5.7 (`U(x) > U(x′)` implies `U(x[T]) > U(x′[T])` for all large `T`), SLP's
Assumption 15.7 (used by `theorem_5_7`) and truncation closure. -/
theorem exercise_5_13_1 {C : Set (Fin K → ℝ)} (hC : IsCompact C) (h0 : (0 : Fin K → ℝ) ∈ C)
    {u : (Fin K → ℝ) → ℝ} (hu : ContinuousOn u C) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ x ∈ seqSet C, ∀ x' ∈ seqSet C, discountedUtility β u x' < discountedUtility β u x →
      ∀ᶠ T in atTop, discountedUtility β u (seqTrunc T x') <
        discountedUtility β u (seqTrunc T x)) ∧
    SeqTailInsensitive (seqSet C) (discountedUtility β u) ∧ SeqTruncClosed (seqSet C) := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hu
  have hM' : ∀ c ∈ C, |u c| ≤ M := fun c hc => by simpa [Real.norm_eq_abs] using hM c hc
  refine ⟨fun x hx x' hx' hlt => ?_, ex_15_10b_tail hβ0 hβ1 h0 hM',
    fun x hx => Eventually.of_forall (seqTrunc_mem_seqSet h0 hx)⟩
  exact (tendsto_discountedUtility_seqTrunc hβ0 hβ1 h0 hM' hx').eventually_lt
    (tendsto_discountedUtility_seqTrunc hβ0 hβ1 h0 hM' hx) hlt

/-- The production plans of a date-separable technology: `y₀ ∈ Φ₀` and `y_{t+1} ∈ Φ(y_t)` (the
date-`t + 1` net output depends only on the date-`t` plan, e.g. on the capital chosen at `t`). -/
def separablePlans (Φ₀ : Set (Fin K → ℝ)) (Φ : (Fin K → ℝ) → Set (Fin K → ℝ)) :
    Set (SWTSpace K) :=
  {y | y 0 ∈ Φ₀ ∧ ∀ t, y (t + 1) ∈ Φ (y t)}

/-- **Exercise 5.13 (2)**: if producing nothing is always possible (`0 ∈ Φ(a)` for every `a`,
free disposal), the truncation of a plan of a date-separable technology is a plan, for every `T`;
so the hypothesis of Theorem 5.7 on `Y_f` holds (SLP Assumption 15.6, with `T̃ = 0`). -/
theorem exercise_5_13_2 {Φ₀ : Set (Fin K → ℝ)} {Φ : (Fin K → ℝ) → Set (Fin K → ℝ)}
    (hΦ : ∀ a, (0 : Fin K → ℝ) ∈ Φ a) :
    (∀ y ∈ separablePlans Φ₀ Φ, ∀ T, seqTrunc T y ∈ separablePlans Φ₀ Φ) ∧
      SeqTruncClosed (separablePlans Φ₀ Φ) := by
  have key : ∀ y ∈ separablePlans Φ₀ Φ, ∀ T, seqTrunc T y ∈ separablePlans Φ₀ Φ := by
    rintro y ⟨hy0, hy⟩ T
    refine ⟨by rw [seqTrunc_apply, ite_eq_left (Nat.zero_le T)]; exact hy0, fun t => ?_⟩
    rw [seqTrunc_apply, seqTrunc_apply]
    by_cases h : t + 1 ≤ T
    · rw [ite_eq_left h, ite_eq_left (by omega : t ≤ T)]
      exact hy t
    · rw [ite_eq_right h]
      exact hΦ _
  exact ⟨key, fun y hy => Eventually.of_forall (key y hy)⟩

/-- A neoclassical instance of Exercise 5.13 (2) with goods `(output, capital)`: the date-`t + 1`
output is at most `F` of the capital installed at `t` (recorded as `−y_t(1) ≥ 0`), and capital
inputs are nonpositive entries; with `F ≥ 0`, producing nothing is always possible. -/
theorem exercise_5_13_2_neoclassical {F : ℝ → ℝ} (hF : ∀ k, 0 ≤ F k) (Φ₀ : Set (Fin 2 → ℝ)) :
    SeqTruncClosed (separablePlans Φ₀ fun a => {b : Fin 2 → ℝ | b 0 ≤ F (-a 1) ∧ b 1 ≤ 0}) :=
  (exercise_5_13_2 fun a => (⟨by simpa using hF (-a 1), le_rfl⟩ :
    (0 : Fin 2 → ℝ) 0 ≤ F (-a 1) ∧ (0 : Fin 2 → ℝ) 1 ≤ 0)).2

/-! ### Exercise 5.14 (1): CRRA utility at zero -/

/-- CRRA utility `(c^{1−θ} − 1)/(1 − θ)`, and `log c` at `θ = 1`. -/
noncomputable def crraUtility (θ c : ℝ) : ℝ :=
  if θ = 1 then Real.log c else (c ^ (1 - θ) - 1) / (1 - θ)

/-- For `θ ≥ 1`, CRRA utility tends to `−∞` as `c ↓ 0`. -/
theorem crra_tendsto_atBot {θ : ℝ} (hθ : 1 ≤ θ) :
    Tendsto (crraUtility θ) (𝓝[>] 0) atBot := by
  by_cases h1 : θ = 1
  · have e : crraUtility θ = Real.log := funext fun c => by simp [crraUtility, h1]
    rw [e]
    exact Real.tendsto_log_nhdsGT_zero
  · have hlt : 1 - θ < 0 := by
      have : 1 < θ := lt_of_le_of_ne hθ (Ne.symm h1)
      linarith
    have h := ((tendsto_atTop_add_const_right _ (-1)
      (tendsto_rpow_neg_nhdsGT_zero hlt))).atTop_mul_const_of_neg (inv_lt_zero.2 hlt)
    refine h.congr fun c => ?_
    simp [crraUtility, h1, div_eq_mul_inv, sub_eq_add_neg]

/-- **Exercise 5.14 (1)**: for `θ ≥ 1` no real-valued function continuous at `0` (within
`c ≥ 0`) agrees with CRRA utility on `c > 0`. So a consumption set containing `0` with a
continuous real-valued utility, as Theorem 5.7 requires, cannot carry these preferences. -/
theorem exercise_5_14_1 {θ : ℝ} (hθ : 1 ≤ θ) :
    ¬ ∃ U : ℝ → ℝ, ContinuousWithinAt U (Ici 0) 0 ∧ ∀ c, 0 < c → U c = crraUtility θ c := by
  rintro ⟨U, hU, hUc⟩
  have h1 : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := (hU.mono Ioi_subset_Ici_self).tendsto
  have h2 : Tendsto U (𝓝[>] 0) atBot :=
    (crra_tendsto_atBot hθ).congr' (eventually_nhdsWithin_of_forall fun c hc => (hUc c hc).symm)
  exact not_tendsto_atBot_of_tendsto_nhds h1 h2

/-! ### Exercise 5.14 (2): Theorem 5.7 with `(ε, …, ε) ∈ Xᵢ` -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Translating an economy by a bundle `e`: `(x, y)` is Pareto optimal for `(X, u, ω)` iff
`(x − e, y)` is for the consumption sets `Xᵢ − e`, utilities `uᵢ(e + ·)` and endowment
`ω − |H| e` (one direction). -/
theorem swt_translate_pareto {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (e : SWTSpace K) (hPO : swtParetoOptimal X u Y ω x y) :
    swtParetoOptimal (fun i => (fun v => e + v) ⁻¹' X i) (fun i v => u i (e + v)) Y
      (ω - (Fintype.card ι : ℝ) • e) (fun i => x i - e) y := by
  have hsum : ∀ z : ι → SWTSpace K, ∑ i, (z i - e) = ∑ i, z i - (Fintype.card ι : ℝ) • e :=
    fun z => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hsum' : ∀ z : ι → SWTSpace K, ∑ i, (e + z i) = ∑ i, z i + (Fintype.card ι : ℝ) • e :=
    fun z => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      abel
  obtain ⟨⟨hx, hy, hd⟩, hno⟩ := hPO
  refine ⟨⟨fun i => by simpa using hx i, hy, ?_⟩, ?_⟩
  · have e1 : ω - (Fintype.card ι : ℝ) • e + ∑ f, y f - ∑ i, (x i - e) = ω + ∑ f, y f - ∑ i, x i :=
      by rw [hsum]; abel
    rw [e1]
    exact hd
  · rintro ⟨x', y', ⟨hx', hy', hd'⟩, hge, i, hlt⟩
    refine hno ⟨fun i => e + x' i, y', ⟨fun i => hx' i, hy', ?_⟩, fun i => ?_, i, ?_⟩
    · have e1 : ω + ∑ f, y' f - ∑ i, (e + x' i) =
          ω - (Fintype.card ι : ℝ) • e + ∑ f, y' f - ∑ i, x' i := by rw [hsum']; abel
      rw [e1]
      exact hd'
    · simpa using hge i
    · simpa using hlt

/-- **Exercise 5.14 (2)**: Theorem 5.7 with `0 ∈ Xᵢ` replaced by a bundle `e ∈ Xᵢ` for every
household (the book: `e = (ε, …, ε)` with `ε` small), the truncation hypotheses stated for
truncations padded with `e` (`e + (x − e)[T]`: `x` up to `T`, then `e`), and `ω ≥ |H| e`. Then
the conclusions (1)–(3) of Theorem 5.7 hold, and `(x**, y**, p)` is a competitive equilibrium
when every income exceeds the value of `e`, `p · w**ᵢ > p · e`. -/
theorem exercise_5_14_2 [Nonempty ι] {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (e : SWTSpace K) (he : ∀ i, e ∈ X i)
    (hXc : ∀ i, Convex ℝ (X i)) (hYc : ∀ f, Convex ℝ (Y f))
    (hYcone : ∀ f, ∀ v ∈ Y f, ∀ c : ℝ, 0 ≤ c → c • v ∈ Y f)
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hcont : ∀ i, ContinuousOn (u i) (X i))
    (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z)
    (hXT : ∀ i, SeqTruncClosed ((fun v => e + v) ⁻¹' X i))
    (htail : ∀ i, SeqTailInsensitive ((fun v => e + v) ⁻¹' X i) (fun v => u i (e + v)))
    (hYT : ∀ f, SeqTruncClosed (Y f)) (hω : swtNonneg (ω - (Fintype.card ι : ℝ) • e))
    (θ : ι → κ → ℝ) (hθ : ∀ f, ∑ i, θ i f = 1) (hPO : swtParetoOptimal X u Y ω x y) :
    ∃ (p : ℕ → Fin K → ℝ) (ψ : StrongDual ℝ (SWTSpace K)) (ω' : ι → SWTSpace K),
      (∀ t k, 0 ≤ p t k) ∧ Summable (fun t => ∑ k, p t k) ∧
      (∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) ∧
      ∑ i, ω' i = ω ∧
      (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
      (∀ i, ∀ z ∈ X i, u i (x i) < u i z → ψ (ω' i + ∑ f, θ i f • y f) ≤ ψ z) ∧
      ((∀ i, ψ e < ψ (ω' i + ∑ f, θ i f • y f)) → swtCompetitiveEq X u Y ω' θ x y ψ) := by
  have hlns' : ∀ i, ∀ z ∈ (fun v => e + v) ⁻¹' X i,
      swtLNS ((fun v => e + v) ⁻¹' X i) (fun v => u i (e + v)) z := by
    intro i z hz
    obtain ⟨t, k, hev⟩ := hlns i _ hz
    exact ⟨t, k, hev.mono fun ε h => by simpa [Set.mem_preimage, add_assoc] using h⟩
  obtain ⟨p, ψ, ω'', hp0, hps, hrep, hsum, hfirm, hcons, hce⟩ := theorem_5_7
    (fun i => (hXc i).translate_preimage_right e) hYc hYcone
    (fun i r => (hqc i r).translate_preimage_right e)
    (fun i => (hcont i).comp (continuousOn_const.add continuousOn_id) fun v hv => hv) hlns'
    (fun i => by simpa using he i) hXT htail hYT hω θ hθ (swt_translate_pareto e hPO)
  have hw : ∀ i, ω'' i + e + ∑ f, θ i f • y f = (ω'' i + ∑ f, θ i f • y f) + e := fun i => by
    abel
  refine ⟨p, ψ, fun i => ω'' i + e, hp0, hps, hrep, ?_, hfirm, fun i z hz hlt => ?_,
    fun hinc => ?_⟩
  · rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  · have h := hcons i (z - e) (by simpa using hz) (by simpa using hlt)
    rw [hw, map_add]
    rw [map_sub] at h
    linarith
  · have hpos : ∀ i, 0 < ψ (ω'' i + ∑ f, θ i f • y f) := fun i => by
      have := hinc i
      rw [hw, map_add] at this
      linarith
    obtain ⟨-, -, hmax⟩ := hce hpos
    refine ⟨⟨hPO.1.1, hPO.1.2.1, ?_⟩, hfirm, fun i z hz hbud => ?_⟩
    · have : ∑ i, (ω'' i + e) = ω := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ]
        abel
      rw [this]
      exact hPO.1.2.2
    · have h := hmax i (z - e) (by simpa using hz) (by
        rw [hw, map_add] at hbud
        rw [map_sub]
        linarith)
      simpa using h

/-! ### Exercise 5.14 (3): the CRRA economy with `θ > 1` -/

/-- `c ↦ c^p` is convex on `(0, ∞)` for `p ≤ 0` (second-derivative test). -/
theorem crra_rpow_convexOn {p : ℝ} (hp : p ≤ 0) : ConvexOn ℝ (Ioi 0) fun c : ℝ => c ^ p := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) (f' := fun c => p * c ^ (p - 1))
    (f'' := fun c => p * ((p - 1) * c ^ (p - 1 - 1)))
    (fun c hc => (Real.continuousAt_rpow_const c p (Or.inl (ne_of_gt hc))).continuousWithinAt)
    (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
  · rw [interior_Ioi] at hc
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))).hasDerivWithinAt
  · rw [interior_Ioi] at hc
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))).const_mul p).hasDerivWithinAt
  · rw [interior_Ioi] at hc
    have := Real.rpow_pos_of_pos hc (p - 1 - 1)
    have h2 : 0 ≤ p * (p - 1) := mul_nonneg_of_nonpos_of_nonpos hp (by linarith)
    rw [← mul_assoc]
    positivity

/-- For `θ > 1`, CRRA utility is concave on `(0, ∞)`. -/
theorem crra_concaveOn {θ : ℝ} (hθ : 1 < θ) : ConcaveOn ℝ (Ioi 0) (crraUtility θ) := by
  have hne : θ ≠ 1 := ne_of_gt hθ
  have hd : 1 - θ < 0 := by linarith
  refine ⟨convex_Ioi 0, fun c hc c' hc' a b ha hb hab => ?_⟩
  have hf := (crra_rpow_convexOn hd.le).2 hc hc' ha hb hab
  simp only [smul_eq_mul] at hf ⊢
  simp only [crraUtility, hne, ↓reduceIte]
  have key : a * ((c ^ (1 - θ) - 1) / (1 - θ)) + b * ((c' ^ (1 - θ) - 1) / (1 - θ)) =
      (a * c ^ (1 - θ) + b * c' ^ (1 - θ) - (a + b)) / (1 - θ) := by ring
  rw [key, hab]
  exact div_le_div_of_nonpos_of_le hd.le (by linarith)

/-- For `θ > 1`, CRRA utility is strictly increasing on `(0, ∞)`. -/
theorem crra_strictMonoOn {θ : ℝ} (hθ : 1 < θ) : StrictMonoOn (crraUtility θ) (Ioi 0) := by
  intro c hc c' _ hlt
  have hne : θ ≠ 1 := ne_of_gt hθ
  have hd : 1 - θ < 0 := by linarith
  simp only [crraUtility, hne, ↓reduceIte]
  have := Real.rpow_lt_rpow_of_neg hc hlt hd
  exact div_lt_div_of_neg_of_lt hd (by linarith)

/-- For `θ > 1` and `c ≥ ε > 0`, `|u(c)| ≤ (1 + ε^{1−θ})/(θ − 1)`. -/
theorem crra_abs_le {θ ε c : ℝ} (hθ : 1 < θ) (hε : 0 < ε) (hc : ε ≤ c) :
    |crraUtility θ c| ≤ (1 + ε ^ (1 - θ)) / (θ - 1) := by
  have hne : θ ≠ 1 := ne_of_gt hθ
  have hd : 0 < θ - 1 := by linarith
  simp only [crraUtility, hne, ↓reduceIte]
  have h1 : c ^ (1 - θ) ≤ ε ^ (1 - θ) := Real.rpow_le_rpow_of_nonpos hε hc (by linarith)
  have h2 : 0 < c ^ (1 - θ) := Real.rpow_pos_of_pos (hε.trans_le hc) _
  have e : (c ^ (1 - θ) - 1) / (1 - θ) = (1 - c ^ (1 - θ)) / (θ - 1) := by
    rw [← neg_sub θ 1, div_neg, ← neg_div, neg_sub]
  rw [e, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right hd]
    linarith
  · rw [div_le_div_iff_of_pos_right hd]
    linarith

/-- The one-good consumption set `{c ≥ ε}` of Exercise 5.14 (3). -/
def crraSet (ε : ℝ) : Set (Fin 1 → ℝ) := {a | ε ≤ a 0}

/-- Coordinates of `z + c eₜ₀,ₖ₀`. -/
theorem swt_add_unit_apply (z : SWTSpace K) (c : ℝ) (t₀ : ℕ) (k₀ : Fin K) (t : ℕ) (k : Fin K) :
    (z + c • swtUnit t₀ k₀) t k = z t k + if t = t₀ ∧ k = k₀ then c else 0 := by
  rw [lp.coeFn_add, lp.coeFn_smul, swtUnit, lp.coeFn_single]
  by_cases ht : t = t₀
  · subst ht
    by_cases hk : k = k₀
    · subst hk
      simp
    · simp [hk]
  · simp [ht]

theorem crraSet_convex (ε : ℝ) : Convex ℝ (crraSet ε) := fun a ha b hb s t hs ht hst => by
  simp only [crraSet, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
  have e : s * ε + t * ε = ε := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

/-- The period utility `a ↦ u(a₀)` is bounded on `{a₀ ≥ ε}` for `θ > 1`. -/
theorem crra_period_bound {θ ε : ℝ} (hθ : 1 < θ) (hε : 0 < ε) :
    ∀ a ∈ crraSet ε, |crraUtility θ (a 0)| ≤ (1 + ε ^ (1 - θ)) / (θ - 1) :=
  fun _ ha => crra_abs_le hθ hε ha

theorem crra_period_concaveOn {θ ε : ℝ} (hθ : 1 < θ) (hε : 0 < ε) :
    ConcaveOn ℝ (crraSet ε) fun a : Fin 1 → ℝ => crraUtility θ (a 0) :=
  ⟨crraSet_convex ε, fun a ha b hb s t hs ht hst => by
    have h := (crra_concaveOn hθ).2 (show (0 : ℝ) < a 0 from hε.trans_le ha)
      (show (0 : ℝ) < b 0 from hε.trans_le hb) hs ht hst
    simpa using h⟩

theorem crra_period_continuousOn {θ ε : ℝ} (hθ : 1 < θ) (hε : 0 < ε) :
    ContinuousOn (fun a : Fin 1 → ℝ => crraUtility θ (a 0)) (crraSet ε) := by
  have hne : θ ≠ 1 := ne_of_gt hθ
  intro a ha
  have hpos : a 0 ≠ 0 := ne_of_gt (hε.trans_le ha)
  have hc : ContinuousAt (fun b : Fin 1 → ℝ => b 0) a := (continuous_apply 0).continuousAt
  have h1 : ContinuousAt (fun a : Fin 1 → ℝ => (a 0 ^ (1 - θ) - 1) / (1 - θ)) a :=
    ((hc.rpow_const (Or.inl hpos)).sub continuousAt_const).div_const _
  refine (h1.congr (Eventually.of_forall fun b => ?_)).continuousWithinAt
  simp [crraUtility, hne]

/-- Local nonsatiation of the CRRA economy at every bundle (in good 0 at date 0). -/
theorem crra_seq_lns {θ ε β : ℝ} (hθ : 1 < θ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ z ∈ seqSet (crraSet ε), swtLNS (seqSet (crraSet ε))
      (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z := by
  intro z hz
  have hU := crra_period_bound hθ hε
  refine ⟨0, 0, eventually_nhdsWithin_of_forall fun c (hc : 0 < c) => ?_⟩
  set z' : SWTSpace 1 := z + c • swtUnit 0 0 with hz'
  have hmem : z' ∈ seqSet (crraSet ε) := fun t => by
    have := hz t
    simp only [crraSet, mem_ofPred_eq] at this ⊢
    rw [hz', swt_add_unit_apply]
    split_ifs <;> linarith
  refine ⟨hmem, ?_⟩
  have hs := summable_discounted hβ0 hβ1 hU hz
  have hs' := summable_discounted hβ0 hβ1 hU hmem
  have hcoord : ∀ t, t ≠ 0 → z' t = z t := fun t ht => funext fun k => by
    rw [hz', swt_add_unit_apply, ite_eq_right (fun h => ht h.1), add_zero]
  have hd : discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z' -
      discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z =
      crraUtility θ (z' 0 0) - crraUtility θ (z 0 0) := by
    unfold discountedUtility
    rw [← hs'.tsum_sub hs, tsum_eq_single 0 fun t ht => by rw [hcoord t ht, sub_self]]
    simp
  have h0 := hz 0
  simp only [crraSet, mem_ofPred_eq] at h0
  have e1 : z' 0 0 = z 0 0 + c := by rw [hz', swt_add_unit_apply, ite_eq_left ⟨rfl, rfl⟩]
  have hlt := crra_strictMonoOn hθ (show (0 : ℝ) < z 0 0 from hε.trans_le h0)
    (show (0 : ℝ) < z' 0 0 by rw [e1]; linarith) (by rw [e1]; linarith)
  linarith

/-- Translating the CRRA consumption set by `e = (ε, ε, …)`: `X − e = {v : v_t ≥ 0}`. -/
theorem crra_translate_set (ε : ℝ) :
    (fun v => (swtConst ε : SWTSpace 1) + v) ⁻¹' seqSet (crraSet ε) = seqSet {a | 0 ≤ a 0} := by
  ext v
  simp only [mem_preimage, seqSet, crraSet, mem_ofPred_eq]
  refine forall_congr' fun t => ?_
  rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, swtConst_apply]
  constructor <;> intro h <;> linarith

/-- Translating the CRRA utility by `e`: `u(e + v) = Σ_t βᵗ u(ε + v_t)`. -/
theorem crra_translate_utility (θ ε β : ℝ) :
    (fun v => discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0))
      ((swtConst ε : SWTSpace 1) + v)) =
      discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (ε + a 0) := by
  funext v
  unfold discountedUtility
  refine tsum_congr fun t => ?_
  simp only [lp.coeFn_add, Pi.add_apply, swtConst_apply]

/-- **Exercise 5.14 (3)**: for `θ > 1`, `0 < ε` and `0 ≤ β < 1`, the one-good CRRA economy with
consumption set `X = {x ∈ ℓ∞ : x_t ≥ ε}` and utility `Σ_t βᵗ (x_t^{1−θ} − 1)/(1 − θ)` satisfies
every household hypothesis of the modified Theorem 5.7 (`exercise_5_14_2`) with
`e = (ε, ε, …)`: `e ∈ X`, `X` convex, utility quasi-concave (indeed concave), continuous, locally
nonsatiated everywhere, and the padded truncation hypotheses. (Theorem 5.7 itself does not apply,
`exercise_5_14_1`.) -/
theorem exercise_5_14_3 {θ ε β : ℝ} (hθ : 1 < θ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (swtConst ε : SWTSpace 1) ∈ seqSet (crraSet ε) ∧ Convex ℝ (seqSet (crraSet ε)) ∧
      QuasiconcaveOn ℝ (seqSet (crraSet ε))
        (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0)) ∧
      ContinuousOn (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0))
        (seqSet (crraSet ε)) ∧
      (∀ z ∈ seqSet (crraSet ε), swtLNS (seqSet (crraSet ε))
        (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z) ∧
      SeqTruncClosed ((fun v => (swtConst ε : SWTSpace 1) + v) ⁻¹' seqSet (crraSet ε)) ∧
      SeqTailInsensitive ((fun v => (swtConst ε : SWTSpace 1) + v) ⁻¹' seqSet (crraSet ε))
        (fun v => discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0))
          ((swtConst ε : SWTSpace 1) + v)) := by
  have hU := crra_period_bound hθ hε
  have hXcv : Convex ℝ (seqSet (crraSet ε)) := convex_seqSet (crraSet_convex ε)
  have hU' : ∀ a ∈ {a : Fin 1 → ℝ | 0 ≤ a 0}, |crraUtility θ (ε + a 0)| ≤
      (1 + ε ^ (1 - θ)) / (θ - 1) := fun a ha => crra_abs_le hθ hε (by
    simp only [mem_ofPred_eq] at ha
    linarith)
  have hC' : Convex ℝ {a : Fin 1 → ℝ | 0 ≤ a 0} := fun a ha b hb s t hs ht hst => by
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    positivity
  refine ⟨fun t => by simp [crraSet, swtConst_apply], hXcv,
    ConcaveOn.quasiconcaveOn ⟨hXcv, fun x hx x' hx' a b ha hb hab => ?_⟩,
    ex_15_10b_continuousOn hβ0 hβ1 hU (crra_period_continuousOn hθ hε),
    crra_seq_lns hθ hε hβ0 hβ1, ?_, ?_⟩
  · have h := discountedUtility_concave hβ0 hβ1 hU (crra_period_concaveOn hθ hε) hx hx' ha
      (by linarith)
    rw [show 1 - a = b by linarith] at h
    simpa [smul_eq_mul] using h
  · rw [crra_translate_set]
    exact (ex_15_10a hC' (by simp)).2
  · rw [crra_translate_set, crra_translate_utility]
    exact ex_15_10b_tail hβ0 hβ1 (by simp) hU'

end SecondWelfareExercises

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Arrow–Debreu and sequential trading (Acemoglu, §5.8)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, §5.8, MS pp. 203–207, and
Exercises 5.9–5.10.

A deterministic exchange economy with households `h : Hh` (finitely many), `N` perishable goods
`i : Fin N` per date, and dates `t : τ` with an initial date `t₀` (the book: `t = 0, …, T`,
possibly `T = ∞`; take `τ = Fin (T + 1)` or `τ = ℕ`). Preferences are arbitrary functions
`U h` of the consumption stream (the book's `Σ_t β_hᵗ u_h(x_t)` is a special case).

* Arrow–Debreu budget `Σ_t p_t · x_t ≤ Σ_t p_t · ω_t` (`adBudgetSet`) and equilibrium
  (`adEquilibrium`, with `p_{t₀, g₀} = 1`, the numeraire `g₀`, the book's good 1).
* **(5.18) is wrong as printed** (MS p. 206). It charges nothing at `t₀` for bond purchases and
  pays `q_t b_t` instead of `b_t` at `t`, so a household can buy unboundedly many bonds for free
  and no budget-constrained optimum exists. In a one-household economy with an Arrow–Debreu
  equilibrium, no sequential equilibrium with the printed budgets exists:
  `theorem_5_8_printed_false` (via `seqTrade_printed_no_max`).
* The corrected sequential budget (`seqBudgetSet`): at `t₀`, `p₀ · x₀ + Σ_t q_t b_t ≤ p₀ · ω₀`;
  at `t ≠ t₀`, `p_t · x_t ≤ p_t · ω_t + b_t` (with `b_{t₀} = 0`), and the sequential equilibrium
  (`seqEquilibrium`, with `p_{t, g₀} = 1` at every date and zero net supply of bonds).
* The two budget sets describe the same consumption plans when `p^{AD}_{t,i} = q_t p_{t,i}`
  (`seqTrade_ad_to_seq`, `seqTrade_seq_to_ad`).
* **Theorem 5.8** (= **Exercise 5.9**), both directions: `theorem_5_8_ad_to_seq` (with
  `p_{t,g₀} > 0`, which the book divides by) and `theorem_5_8_seq_to_ad`.
* **Exercise 5.10**: bonds `q_{t,t′}` traded at every date `t` for delivery at `t′ > t`
  (finite horizon `T`). (1) The budget at date `t` (`exercise_5_10_1`). (2) With the no-arbitrage
  prices `q_{t,t′} = q_{t′}/q_t`, the consumption plans affordable with the extended set of bonds
  are exactly the Arrow–Debreu affordable ones (`exercise_5_10_2`), so Theorem 5.8 holds verbatim
  in this environment.
-/

namespace Acemoglu.Foundations

open Finset

section SequentialTrading

variable {τ Hh : Type*} {N : ℕ}

/-- The value `p_t · x_t = Σ_i p_{t,i} x_{t,i}` of the date-`t` bundle. -/
def seqDateValue (p x : τ → Fin N → ℝ) (t : τ) : ℝ := ∑ i, p t i * x t i

/-- Nonnegative consumption. -/
def seqNonneg (x : τ → Fin N → ℝ) : Prop := ∀ t i, 0 ≤ x t i

/-- Acemoglu, §5.8, MS p. 205: the Arrow–Debreu budget set
`{x ≥ 0 : Σ_t p_t · x_t ≤ Σ_t p_t · ω_t}` (the value of `x` must be finite). -/
def adBudgetSet (p ω : τ → Fin N → ℝ) : Set (τ → Fin N → ℝ) :=
  {x | seqNonneg x ∧ Summable (seqDateValue p x) ∧
    ∑' t, seqDateValue p x t ≤ ∑' t, seqDateValue p ω t}

/-- Acemoglu, §5.8, MS p. 205: an Arrow–Debreu equilibrium `(p*, x*)`: nonnegative prices with
`p*_{t₀, g₀} = 1`, every household maximises utility on its budget set, and every market
clears. -/
def adEquilibrium [Fintype Hh] (U : Hh → (τ → Fin N → ℝ) → ℝ) (ω : Hh → τ → Fin N → ℝ)
    (t₀ : τ) (g₀ : Fin N) (p : τ → Fin N → ℝ) (x : Hh → τ → Fin N → ℝ) : Prop :=
  (∀ t i, 0 ≤ p t i) ∧ p t₀ g₀ = 1 ∧
    (∀ h, x h ∈ adBudgetSet p (ω h) ∧ ∀ x' ∈ adBudgetSet p (ω h), U h x' ≤ U h (x h)) ∧
    ∀ t i, ∑ h, x h t i = ∑ h, ω h t i

/-- Acemoglu, (5.18), MS p. 206, **corrected**: the sequential budget set for date prices `p`
(in units of the date's numeraire) and bond prices `q`: `b_{t₀} = 0`,
`p_{t₀} · x_{t₀} + Σ_t q_t b_t ≤ p_{t₀} · ω_{t₀}` and `p_t · x_t ≤ p_t · ω_t + b_t` for
`t ≠ t₀`. -/
def seqBudgetSet [DecidableEq τ] (t₀ : τ) (p : τ → Fin N → ℝ) (q : τ → ℝ)
    (ω : τ → Fin N → ℝ) : Set ((τ → Fin N → ℝ) × (τ → ℝ)) :=
  {xb | seqNonneg xb.1 ∧ xb.2 t₀ = 0 ∧ Summable (fun t => q t * xb.2 t) ∧
    seqDateValue p xb.1 t₀ + ∑' t, q t * xb.2 t ≤ seqDateValue p ω t₀ ∧
    ∀ t, t ≠ t₀ → seqDateValue p xb.1 t ≤ seqDateValue p ω t + xb.2 t}

/-- Acemoglu, §5.8, MS p. 206: a sequential trading equilibrium `(p**, q**, x**, b**)`, with the
corrected budgets: nonnegative prices, the numeraire `p**_{t, g₀} = 1` at every date,
`q** ≥ 0` with `q**_{t₀} = 1`, utility maximisation on the sequential budget sets, goods market
clearing and zero net supply of bonds. -/
def seqEquilibrium [Fintype Hh] [DecidableEq τ] (U : Hh → (τ → Fin N → ℝ) → ℝ)
    (ω : Hh → τ → Fin N → ℝ) (t₀ : τ) (g₀ : Fin N) (p : τ → Fin N → ℝ) (q : τ → ℝ)
    (x : Hh → τ → Fin N → ℝ) (b : Hh → τ → ℝ) : Prop :=
  (∀ t i, 0 ≤ p t i) ∧ (∀ t, p t g₀ = 1) ∧ (∀ t, 0 ≤ q t) ∧ q t₀ = 1 ∧
    (∀ h, (x h, b h) ∈ seqBudgetSet t₀ p q (ω h) ∧
      ∀ xb ∈ seqBudgetSet t₀ p q (ω h), U h xb.1 ≤ U h (x h)) ∧
    (∀ t i, ∑ h, x h t i = ∑ h, ω h t i) ∧ ∀ t, ∑ h, b h t = 0

/-- The bond holdings that finance `x` date by date: `b_t = p_t · (x_t − ω_t)` for `t ≠ t₀`. -/
def seqBonds [DecidableEq τ] (t₀ : τ) (p x ω : τ → Fin N → ℝ) (t : τ) : ℝ :=
  if t = t₀ then 0 else seqDateValue p x t - seqDateValue p ω t

/-- If `P_{t,i} = q_t p_{t,i}` with `q_{t₀} = 1`, an Arrow–Debreu affordable plan `x` is
sequentially affordable with the bonds `seqBonds`. -/
theorem seqTrade_ad_to_seq [DecidableEq τ] {t₀ : τ} {p P : τ → Fin N → ℝ} {q : τ → ℝ}
    (hP : ∀ t i, P t i = q t * p t i) (hq₀ : q t₀ = 1) {ω : τ → Fin N → ℝ}
    (hω : Summable (seqDateValue P ω)) {x : τ → Fin N → ℝ} (hx : x ∈ adBudgetSet P ω) :
    (x, seqBonds t₀ p x ω) ∈ seqBudgetSet t₀ p q ω := by
  obtain ⟨hx0, hxs, hxle⟩ := hx
  have hval : ∀ y t, seqDateValue P y t = q t * seqDateValue p y t := fun y t => by
    simp only [seqDateValue, hP, Finset.mul_sum, mul_assoc]
  have hterm : ∀ t, q t * seqBonds t₀ p x ω t =
      seqDateValue P x t - seqDateValue P ω t -
        (if t = t₀ then seqDateValue P x t - seqDateValue P ω t else 0) := fun t => by
    unfold seqBonds
    split_ifs
    · simp
    · rw [hval, hval]; ring
  have hs : Summable fun t => seqDateValue P x t - seqDateValue P ω t := hxs.sub hω
  have hs' : Summable fun t => q t * seqBonds t₀ p x ω t := by
    simp only [hterm]
    exact hs.sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
      simp [Finset.mem_singleton.not.mp ht])
  refine ⟨hx0, by simp [seqBonds], hs', ?_, fun t ht => ?_⟩
  · have e : ∑' t, q t * seqBonds t₀ p x ω t =
        (∑' t, seqDateValue P x t - ∑' t, seqDateValue P ω t) -
          (seqDateValue P x t₀ - seqDateValue P ω t₀) := by
      simp only [hterm]
      rw [hs.tsum_sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
        simp [Finset.mem_singleton.not.mp ht]), hxs.tsum_sub hω, tsum_ite_eq]
    have h1 := hval x t₀
    have h2 := hval ω t₀
    rw [hq₀, one_mul] at h1 h2
    rw [e, ← h1, ← h2]
    linarith
  · simp [seqBonds, ht]

/-- If `P_{t,i} = q_t p_{t,i}` with `q ≥ 0`, `q_{t₀} = 1` and `p ≥ 0`, a sequentially affordable
plan is Arrow–Debreu affordable: multiply the date-`t` budget by `q_t` and add. -/
theorem seqTrade_seq_to_ad [DecidableEq τ] {t₀ : τ} {p P : τ → Fin N → ℝ} {q : τ → ℝ}
    (hP : ∀ t i, P t i = q t * p t i) (hq : ∀ t, 0 ≤ q t) (hq₀ : q t₀ = 1)
    (hp : ∀ t i, 0 ≤ p t i) {ω : τ → Fin N → ℝ} (hω : Summable (seqDateValue P ω))
    {xb : (τ → Fin N → ℝ) × (τ → ℝ)} (hxb : xb ∈ seqBudgetSet t₀ p q ω) :
    xb.1 ∈ adBudgetSet P ω := by
  obtain ⟨hx0, hb0, hbs, h₀, hdate⟩ := hxb
  have hval : ∀ y t, seqDateValue P y t = q t * seqDateValue p y t := fun y t => by
    simp only [seqDateValue, hP, Finset.mul_sum, mul_assoc]
  set c : τ → ℝ := fun t => seqDateValue P ω t + q t * xb.2 t -
    (if t = t₀ then ∑' s, q s * xb.2 s else 0) with hc
  have hcs : Summable c := (hω.add hbs).sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
    simp [Finset.mem_singleton.not.mp ht])
  have hcsum : ∑' t, c t = ∑' t, seqDateValue P ω t := by
    rw [hc, (hω.add hbs).tsum_sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
      simp [Finset.mem_singleton.not.mp ht]), hω.tsum_add hbs, tsum_ite_eq]
    ring
  have hle : ∀ t, seqDateValue P xb.1 t ≤ c t := by
    intro t
    simp only [hc]
    by_cases ht : t = t₀
    · subst ht
      rw [ite_eq_left rfl, hb0, mul_zero, add_zero, hval, hval, hq₀, one_mul, one_mul]
      linarith
    · rw [ite_eq_right ht, sub_zero, hval, hval, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hdate t ht) (hq t)
  have hnn : ∀ t, 0 ≤ seqDateValue P xb.1 t := fun t =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by rw [hP]; exact mul_nonneg (hq t) (hp t i))
      (hx0 t i)
  have hxs : Summable (seqDateValue P xb.1) := hcs.of_nonneg_of_le hnn hle
  exact ⟨hx0, hxs, (hxs.tsum_le_tsum hle hcs).trans hcsum.le⟩

/-- The bonds `seqBonds` of all households sum to zero when the goods markets clear. -/
theorem seqTrade_bonds_clear [Fintype Hh] [DecidableEq τ] {t₀ : τ} {p : τ → Fin N → ℝ}
    {x ω : Hh → τ → Fin N → ℝ} (hclear : ∀ t i, ∑ h, x h t i = ∑ h, ω h t i) (t : τ) :
    ∑ h, seqBonds t₀ p (x h) (ω h) t = 0 := by
  unfold seqBonds seqDateValue
  split_ifs
  · simp
  · rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun h i => p t i * ω h t i)]
    simp only [← Finset.mul_sum, hclear, sub_self]

/-- **Theorem 5.8** (Sequential Trading, Acemoglu, MS p. 206; **Exercise 5.9**), Arrow–Debreu
to sequential, with the corrected budgets (5.18). If `(p*, x*)` is an Arrow–Debreu equilibrium
with `p*_{t, g₀} > 0` at every date and endowments of finite value, then
`(p*_{t,i}/p*_{t,g₀}, p*_{t,g₀}, x*, b)` is a sequential equilibrium, `b` the bonds financing
`x*`. -/
theorem theorem_5_8_ad_to_seq [Fintype Hh] [DecidableEq τ] {U : Hh → (τ → Fin N → ℝ) → ℝ}
    {ω : Hh → τ → Fin N → ℝ} {t₀ : τ} {g₀ : Fin N} {p : τ → Fin N → ℝ}
    {x : Hh → τ → Fin N → ℝ} (hAD : adEquilibrium U ω t₀ g₀ p x) (hpos : ∀ t, 0 < p t g₀)
    (hω : ∀ h, Summable (seqDateValue p (ω h))) :
    seqEquilibrium U ω t₀ g₀ (fun t i => p t i / p t g₀) (fun t => p t g₀) x
      (fun h => seqBonds t₀ (fun t i => p t i / p t g₀) (x h) (ω h)) := by
  obtain ⟨hp, hp₀, hopt, hclear⟩ := hAD
  have hP : ∀ t i, p t i = p t g₀ * (p t i / p t g₀) := fun t i => by
    field_simp [(hpos t).ne']
  refine ⟨fun t i => div_nonneg (hp t i) (hpos t).le, fun t => div_self (hpos t).ne',
    fun t => (hpos t).le, hp₀, fun h => ⟨seqTrade_ad_to_seq hP hp₀ (hω h) (hopt h).1,
      fun xb hxb => (hopt h).2 _ (seqTrade_seq_to_ad hP (fun t => (hpos t).le) hp₀
        (fun t i => div_nonneg (hp t i) (hpos t).le) (hω h) hxb)⟩, hclear,
    seqTrade_bonds_clear hclear⟩

/-- **Theorem 5.8** (Sequential Trading, Acemoglu, MS p. 206; **Exercise 5.9**), sequential to
Arrow–Debreu, with the corrected budgets (5.18). If `(p**, q**, x**, b**)` is a sequential
equilibrium and endowments have finite value at `p*_{t,i} = q**_t p**_{t,i}`, then `(p*, x**)`
is an Arrow–Debreu equilibrium, with `p*_{t, g₀} = q**_t`. -/
theorem theorem_5_8_seq_to_ad [Fintype Hh] [DecidableEq τ] {U : Hh → (τ → Fin N → ℝ) → ℝ}
    {ω : Hh → τ → Fin N → ℝ} {t₀ : τ} {g₀ : Fin N} {p : τ → Fin N → ℝ} {q : τ → ℝ}
    {x : Hh → τ → Fin N → ℝ} {b : Hh → τ → ℝ} (hS : seqEquilibrium U ω t₀ g₀ p q x b)
    (hω : ∀ h, Summable (seqDateValue (fun t i => q t * p t i) (ω h))) :
    adEquilibrium U ω t₀ g₀ (fun t i => q t * p t i) x ∧ ∀ t, q t * p t g₀ = q t := by
  obtain ⟨hp, hpg, hq, hq₀, hopt, hclear, -⟩ := hS
  have hP : ∀ t i, (fun t i => q t * p t i) t i = q t * p t i := fun _ _ => rfl
  refine ⟨⟨fun t i => mul_nonneg (hq t) (hp t i), by simp [hq₀, hpg], fun h => ⟨?_, ?_⟩,
    hclear⟩, fun t => by rw [hpg, mul_one]⟩
  · exact seqTrade_seq_to_ad (xb := (x h, b h)) hP hq hq₀ hp (hω h) (hopt h).1
  · intro x' hx'
    exact (hopt h).2 _ (seqTrade_ad_to_seq hP hq₀ (hω h) hx')

/-! ### (5.18) as printed -/

/-- Acemoglu, (5.18), MS p. 206, **as printed**: `p_t · x_t ≤ p_t · ω_t + q_t b_t` at every date,
with `b_{t₀} = 0` (no bond is traded for the initial date) and no payment for bonds at `t₀`. -/
def printedSeqBudgetSet [DecidableEq τ] (t₀ : τ) (p : τ → Fin N → ℝ) (q : τ → ℝ)
    (ω : τ → Fin N → ℝ) : Set ((τ → Fin N → ℝ) × (τ → ℝ)) :=
  {xb | seqNonneg xb.1 ∧ xb.2 t₀ = 0 ∧
    ∀ t, seqDateValue p xb.1 t ≤ seqDateValue p ω t + q t * xb.2 t}

/-- With the printed budgets (5.18), a bond with a positive price at a date `t₁ ≠ t₀` at which the
numeraire has price `1` lets the household buy one more unit of the numeraire at `t₁` for free;
if that raises utility, no plan in the printed budget set is optimal. -/
theorem seqTrade_printed_no_max [DecidableEq τ] {t₀ t₁ : τ} (ht : t₁ ≠ t₀) {g₀ : Fin N}
    {p : τ → Fin N → ℝ} (hp1 : p t₁ g₀ = 1) {q : τ → ℝ} (hq : 0 < q t₁)
    {ω : τ → Fin N → ℝ} {V : (τ → Fin N → ℝ) → ℝ}
    (hV : ∀ x, V x < V (x + Pi.single t₁ (Pi.single g₀ 1))) :
    ¬ ∃ xb ∈ printedSeqBudgetSet t₀ p q ω,
      ∀ xb' ∈ printedSeqBudgetSet t₀ p q ω, V xb'.1 ≤ V xb.1 := by
  rintro ⟨⟨x, b⟩, ⟨hx0, hb0, hbud⟩, hmax⟩
  set e : τ → Fin N → ℝ := Pi.single t₁ (Pi.single g₀ 1) with he
  have hmem : (x + e, b + Pi.single t₁ (1 / q t₁)) ∈ printedSeqBudgetSet t₀ p q ω := by
    refine ⟨fun t i => ?_, ?_, fun t => ?_⟩
    · simp only [Pi.add_apply, he]
      have := hx0 t i
      by_cases h1 : t = t₁
      · subst h1
        simp only [Pi.single_eq_same, Pi.single_apply]
        split_ifs <;> linarith
      · simp [Pi.single_eq_of_ne h1, this]
    · change b t₀ + (Pi.single t₁ (1 / q t₁) : τ → ℝ) t₀ = 0
      rw [Pi.single_eq_of_ne ht.symm, add_zero]
      exact hb0
    · have h := hbud t
      by_cases h1 : t = t₁
      · subst h1
        have hv : seqDateValue p (x + e) t = seqDateValue p x t + 1 := by
          simp only [seqDateValue, he, Pi.add_apply, Pi.single_eq_same, mul_add,
            Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp1]
        rw [hv]
        dsimp only
        rw [Pi.add_apply, Pi.single_eq_same, mul_add, mul_one_div_cancel hq.ne']
        linarith
      · have hv : seqDateValue p (x + e) t = seqDateValue p x t := by
          simp [seqDateValue, he, Pi.single_eq_of_ne h1]
        rw [hv]
        dsimp only
        rw [Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
        exact h
  have := hmax _ hmem
  have := hV x
  linarith

/-- The one-household, one-good, two-date economy of the counterexample: `ω = (1, 1)`,
`U(x) = x₀ + x₁`. -/
def seqTradeCexU (x : Fin 2 → Fin 1 → ℝ) : ℝ := x 0 0 + x 1 0

/-- The constant bundle (and price system) `1` of the counterexample. -/
def seqTradeCexOne : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

/-- **Theorem 5.8 is false with (5.18) as printed** (Acemoglu, MS p. 206). In the economy with one
household, one good, dates `0, 1`, `ω = (1, 1)` and `U(x) = x₀ + x₁`, `(p*, x*) = ((1, 1), ω)`
is an Arrow–Debreu equilibrium, but with the printed budgets there is no sequential equilibrium
with the prices the theorem names (`p** = 1`, `q**₁ = p*_{1,1} = 1`): the household could buy
bonds for free. -/
theorem theorem_5_8_printed_false :
    adEquilibrium (fun _ : Unit => seqTradeCexU) (fun _ => seqTradeCexOne) 0 0 seqTradeCexOne
        (fun _ => seqTradeCexOne) ∧
      ¬ ∃ b : Unit → Fin 2 → ℝ, ∀ h, (seqTradeCexOne, b h) ∈
        printedSeqBudgetSet 0 seqTradeCexOne (fun _ => 1) seqTradeCexOne ∧
        ∀ xb ∈ printedSeqBudgetSet 0 seqTradeCexOne (fun _ => 1) seqTradeCexOne,
          seqTradeCexU xb.1 ≤ seqTradeCexU seqTradeCexOne := by
  have hval : ∀ x : Fin 2 → Fin 1 → ℝ, ∑' t, seqDateValue seqTradeCexOne x t = x 0 0 + x 1 0 :=
    fun x => by simp [tsum_fintype, seqDateValue, Fin.sum_univ_two, seqTradeCexOne]
  refine ⟨⟨fun _ _ => zero_le_one, rfl, fun _ => ⟨⟨fun _ _ => zero_le_one, Summable.of_finite,
    le_rfl⟩, fun x' hx' => ?_⟩, fun _ _ => rfl⟩, ?_⟩
  · have := hx'.2.2
    rw [hval, hval] at this
    change seqTradeCexU x' ≤ seqTradeCexU seqTradeCexOne
    simpa [seqTradeCexU, seqTradeCexOne] using this
  · rintro ⟨b, hb⟩
    refine seqTrade_printed_no_max (t₀ := 0) (t₁ := 1) (by decide) (g₀ := 0) rfl one_pos
      (V := seqTradeCexU) (fun x => ?_) ⟨_, (hb ()).1, (hb ()).2⟩
    simp [seqTradeCexU]

/-! ### Exercise 5.10: bonds traded at every date -/

/-- **Exercise 5.10 (1)**: with bonds `b_{t,t′}` bought at date `t` at price `q_{t,t′}` (in units
of the date-`t` numeraire) for delivery of one unit of the numeraire at `t′ > t`, and horizon
`T`, the date-`t` budget is `p_t · x_t + Σ_{t < t′ ≤ T} q_{t,t′} b_{t,t′} ≤
p_t · ω_t + Σ_{s < t} b_{s,t}`. -/
def exercise_5_10_1 (T : ℕ) (p : ℕ → Fin N → ℝ) (Q : ℕ → ℕ → ℝ) (ω : ℕ → Fin N → ℝ)
    (x : ℕ → Fin N → ℝ) (b : ℕ → ℕ → ℝ) (t : ℕ) : Prop :=
  seqDateValue p x t + ∑ t' ∈ Ioc t T, Q t t' * b t t' ≤
    seqDateValue p ω t + ∑ s ∈ range t, b s t

/-- The bond payments telescope: `Σ_t q_t Σ_{t′ > t} (q_{t′}/q_t) b_{t,t′} =
Σ_t q_t Σ_{s < t} b_{s,t}` (both are `Σ_{s < t ≤ T} q_t b_{s,t}`). -/
theorem seqTrade_bond_telescope (T : ℕ) (q : ℕ → ℝ) (hq : ∀ t, q t ≠ 0) (b : ℕ → ℕ → ℝ) :
    ∑ t ∈ range (T + 1), q t * ∑ t' ∈ Ioc t T, q t' / q t * b t t' =
      ∑ t ∈ range (T + 1), q t * ∑ s ∈ range t, b s t := by
  simp only [Finset.mul_sum]
  have h1 : ∀ t t', q t * (q t' / q t * b t t') = q t' * b t t' := fun t t' => by
    field_simp [hq t]
  simp only [h1]
  exact Finset.sum_comm' fun t t' => by
    simp only [mem_range, mem_Ioc]
    omega

/-- **Exercise 5.10 (2)**: with finite horizon `T`, prices `p ≥ 0`, positive `q_t` (`q₀ = 1`,
the Arrow–Debreu price of the numeraire at `t`), and the no-arbitrage bond prices
`q_{t,t′} = q_{t′}/q_t`, a consumption plan `x ≥ 0` can be financed with the extended set of bonds
(`exercise_5_10_1` at every date `t ≤ T`) iff it satisfies the Arrow–Debreu budget at prices
`q_t p_{t,i}`. So the extended bond market adds nothing, and Theorem 5.8 holds in this
environment. -/
theorem exercise_5_10_2 (T : ℕ) {p : ℕ → Fin N → ℝ} {q : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hq₀ : q 0 = 1) (ω x : ℕ → Fin N → ℝ) :
    (∃ b : ℕ → ℕ → ℝ, ∀ t ∈ range (T + 1),
      exercise_5_10_1 T p (fun t t' => q t' / q t) ω x b t) ↔
    ∑ t ∈ range (T + 1), q t * seqDateValue p x t ≤
      ∑ t ∈ range (T + 1), q t * seqDateValue p ω t := by
  constructor
  · rintro ⟨b, hb⟩
    have hsum := Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hb t ht) (hq t).le
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    rw [seqTrade_bond_telescope T q (fun t => (hq t).ne')] at hsum
    linarith
  · intro had
    -- buy at date 0 the bonds that finance each later date's net purchases
    refine ⟨fun s t => if s = 0 then seqDateValue p x t - seqDateValue p ω t else 0,
      fun t ht => ?_⟩
    unfold exercise_5_10_1
    dsimp only
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [range_zero, Finset.sum_empty, add_zero, ↓reduceIte, hq₀, div_one]
      have hsplit := Finset.sum_range_succ' (fun t => q t * seqDateValue p x t) T
      have hsplit' := Finset.sum_range_succ' (fun t => q t * seqDateValue p ω t) T
      have hI : ∀ g : ℕ → ℝ, ∀ n, ∑ t' ∈ Ioc 0 n, g t' = ∑ t ∈ range n, g (t + 1) := by
        intro g n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Finset.sum_range_succ]
      rw [hI]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hq₀, one_mul] at hsplit hsplit'
      linarith
    · have ht0 : t ≠ 0 := htpos.ne'
      simp only [ht0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_ite_eq' (range t) 0, ite_eq_left (mem_range.2 htpos)]
      linarith

end SequentialTrading

end Acemoglu.Foundations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The optimal growth problems and the cake-eating economy (Acemoglu, §§5.9–5.10, Ex 5.12)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, §5.9–5.10 (MS pp. 207–208) and
Exercise 5.12 (MS p. 214).

* §5.9: the discrete-time optimal growth problem (5.19)–(5.20): `equation_5_20` (feasible paths
  `k(t + 1) = f(k(t)) + (1 − δ)k(t) − c(t)`, `k ≥ 0`, `k(0) = k₀`), `equation_5_19` (the
  objective `Σ_t βᵗ u(c(t))`) and `equation_5_19_optimal`; the household's flow budget (5.21),
  `equation_5_21`, with the gross return `1 + r(t)` (the book prints `r(t)`, which with the
  net rate of Chapter 2 would destroy assets at `r = 0`: `equation_5_21_printed_ne`).
* §5.10: the continuous-time problem (5.22)–(5.23): `equation_5_23`, `equation_5_22`,
  `equation_5_22_optimal`.
* **Exercise 5.12** (cake eating, `N` households, a cake `Y` that can be stored without loss):
  (1) the Arrow–Debreu commodities are consumption at each date, and storage makes the plans
  feasible exactly when `Σ_t Σᵢ cᵢ(t) ≤ Y` (`exercise_5_12_1`); (2) with a strictly increasing
  bounded `u`, a Pareto optimal allocation eats the whole cake (`exercise_5_12_2`); (4) with
  `u = log` and the constant price `p_t = 1`, consumption `cᵢ(t) = (1 − β)βᵗ yᵢ` is optimal on the
  budget set and exhausts `yᵢ` (`exercise_5_12_4`), so the allocation of the cake `Σ yᵢ = Y`
  clears the market (`exercise_5_12_4_clearing`).
-/

namespace Acemoglu.Foundations

open Finset Filter Topology MeasureTheory

section OptimalGrowthProblems

/-- Acemoglu, (5.20), MS p. 207: a feasible path of the discrete-time growth model:
`k(0) = k₀`, `k(t) ≥ 0` and `k(t + 1) = f(k(t)) + (1 − δ)k(t) − c(t)`. -/
def equation_5_20 (f : ℝ → ℝ) (δ k₀ : ℝ) (c k : ℕ → ℝ) : Prop :=
  k 0 = k₀ ∧ ∀ t, 0 ≤ k t ∧ k (t + 1) = f (k t) + (1 - δ) * k t - c t

/-- Acemoglu, (5.19), MS p. 207: the objective `Σ_t βᵗ u(c(t))`. -/
noncomputable def equation_5_19 (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ := ∑' t, β ^ t * u (c t)

/-- Acemoglu, (5.19)–(5.20), MS p. 207: `(c, k)` solves the optimal growth problem (with
summable objectives). -/
def equation_5_19_optimal (f u : ℝ → ℝ) (β δ k₀ : ℝ) (c k : ℕ → ℝ) : Prop :=
  equation_5_20 f δ k₀ c k ∧ Summable (fun t => β ^ t * u (c t)) ∧
    ∀ c' k', equation_5_20 f δ k₀ c' k' → Summable (fun t => β ^ t * u (c' t)) →
      equation_5_19 β u c' ≤ equation_5_19 β u c

/-- Acemoglu, (5.21), MS p. 208: the household's flow budget, written with the gross return
`1 + r(t)` on assets: `a(t + 1) = (1 + r(t)) (a(t) − c(t) + w(t))`. -/
def equation_5_21 (r w c a : ℕ → ℝ) : Prop :=
  ∀ t, a (t + 1) = (1 + r t) * (a t - c t + w t)

/-- (5.21) as printed, `a(t + 1) = r(t)[a(t) − c(t) + w(t)]`, differs from the gross-return form
when `r` is a net rate: at `r = 0`, `a = 1`, `c = w = 0` the printed law gives `a(1) = 0`. -/
theorem equation_5_21_printed_ne :
    (0 : ℝ) * (1 - 0 + 0) ≠ (1 + 0) * (1 - 0 + 0) := by norm_num

/-- Acemoglu, (5.23), MS p. 208: a feasible path of the continuous-time growth model:
`k(0) = k₀`, `k ≥ 0` and `k̇(t) = f(k(t)) − c(t) − δk(t)` for `t ≥ 0` (one-sided at `0`). -/
def equation_5_23 (f : ℝ → ℝ) (δ k₀ : ℝ) (c k : ℝ → ℝ) : Prop :=
  k 0 = k₀ ∧ ∀ t, 0 ≤ t → 0 ≤ k t ∧
    HasDerivWithinAt k (f (k t) - c t - δ * k t) (Set.Ici 0) t

/-- Acemoglu, (5.22), MS p. 208: the objective `∫₀^∞ e^{−ρt} u(c(t)) dt`. -/
noncomputable def equation_5_22 (ρ : ℝ) (u : ℝ → ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, Real.exp (-ρ * t) * u (c t)

/-- Acemoglu, (5.22)–(5.23), MS p. 208: `(c, k)` solves the continuous-time optimal growth
problem (among paths with integrable objectives). -/
def equation_5_22_optimal (f u : ℝ → ℝ) (ρ δ k₀ : ℝ) (c k : ℝ → ℝ) : Prop :=
  equation_5_23 f δ k₀ c k ∧
    IntegrableOn (fun t => Real.exp (-ρ * t) * u (c t)) (Set.Ioi 0) ∧
    ∀ c' k', equation_5_23 f δ k₀ c' k' →
      IntegrableOn (fun t => Real.exp (-ρ * t) * u (c' t)) (Set.Ioi 0) →
      equation_5_22 ρ u c' ≤ equation_5_22 ρ u c

/-! ### Exercise 5.12: the cake-eating economy -/

variable {N : ℕ}

/-- Exercise 5.12: consumption plans `cᵢ(t) ≥ 0` that can be financed by storing the cake: the
stock left after date-`t` consumption, `S(t)`, is nonnegative, with
`S(0) = Y − Σᵢ cᵢ(0)` and `S(t + 1) = S(t) − Σᵢ cᵢ(t + 1)` (storage neither depreciates nor
earns interest). -/
def cakeStorageFeasible (Y : ℝ) (c : Fin N → ℕ → ℝ) : Prop :=
  (∀ i t, 0 ≤ c i t) ∧ ∃ S : ℕ → ℝ, (∀ t, 0 ≤ S t) ∧ S 0 = Y - ∑ i, c i 0 ∧
    ∀ t, S (t + 1) = S t - ∑ i, c i (t + 1)

/-- **Exercise 5.12 (1)**: the Arrow–Debreu commodities are consumption at each date `t`, and a
plan is feasible with storage iff it is feasible in the Arrow–Debreu sense with a single
resource constraint `Σ_t Σᵢ cᵢ(t) ≤ Y`. -/
theorem exercise_5_12_1 (Y : ℝ) (c : Fin N → ℕ → ℝ) :
    cakeStorageFeasible Y c ↔ (∀ i t, 0 ≤ c i t) ∧ Summable (fun t => ∑ i, c i t) ∧
      ∑' t, ∑ i, c i t ≤ Y := by
  have hS : ∀ S : ℕ → ℝ, S 0 = Y - ∑ i, c i 0 → (∀ t, S (t + 1) = S t - ∑ i, c i (t + 1)) →
      ∀ T, S T = Y - ∑ t ∈ range (T + 1), ∑ i, c i t := by
    intro S h0 hs T
    induction T with
    | zero => simp [h0]
    | succ T ih => rw [hs, ih, Finset.sum_range_succ _ (T + 1)]; ring
  constructor
  · rintro ⟨hc, S, hS0, h0, hs⟩
    have hpart : ∀ T, ∑ t ∈ range T, ∑ i, c i t ≤ Y := by
      intro T
      rcases T with _ | T
      · have h00 := hS0 0
        rw [h0] at h00
        have := Finset.sum_nonneg fun i (_ : i ∈ univ) => hc i 0
        simp only [range_zero, Finset.sum_empty]
        linarith
      · have := hS0 T
        rw [hS S h0 hs T] at this
        linarith
    have hnn : ∀ t, 0 ≤ ∑ i, c i t := fun t => Finset.sum_nonneg fun i _ => hc i t
    have hsum := summable_of_sum_range_le hnn hpart
    exact ⟨hc, hsum, hsum.tsum_le_of_sum_range_le hpart⟩
  · rintro ⟨hc, hsum, hle⟩
    refine ⟨hc, fun T => Y - ∑ t ∈ range (T + 1), ∑ i, c i t, fun T => ?_, by simp,
      fun T => by simp only [Finset.sum_range_succ _ (T + 1)]; ring⟩
    have := hsum.sum_le_tsum (range (T + 1)) fun t _ => Finset.sum_nonneg fun i _ => hc i t
    linarith

/-- Exercise 5.12: the utility `Σ_t βᵗ u(cᵢ(t))` of household `i`. -/
noncomputable def cakeUtility (β : ℝ) (u : ℝ → ℝ) (ci : ℕ → ℝ) : ℝ := ∑' t, β ^ t * u (ci t)

/-- Exercise 5.12: Pareto optimality of a feasible plan. -/
def cakeParetoOptimal (β Y : ℝ) (u : ℝ → ℝ) (c : Fin N → ℕ → ℝ) : Prop :=
  cakeStorageFeasible Y c ∧ ¬ ∃ c', cakeStorageFeasible Y c' ∧
    (∀ i, cakeUtility β u (c i) ≤ cakeUtility β u (c' i)) ∧
    ∃ i, cakeUtility β u (c i) < cakeUtility β u (c' i)

/-- **Exercise 5.12 (2)**, the necessary condition: if `u` is strictly increasing and bounded on
`[0, ∞)` and `0 ≤ β < 1`, every Pareto optimal allocation eats the whole cake,
`Σ_t Σᵢ cᵢ(t) = Y` (otherwise the rest could be given to a household at date 0). -/
theorem exercise_5_12_2 [NeZero N] {β Y M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u : ℝ → ℝ}
    (hu : StrictMonoOn u (Set.Ici 0)) (hM : ∀ x, 0 ≤ x → |u x| ≤ M) {c : Fin N → ℕ → ℝ}
    (hPO : cakeParetoOptimal β Y u c) : ∑' t, ∑ i, c i t = Y := by
  obtain ⟨hc, hsum, hle⟩ := (exercise_5_12_1 Y c).1 hPO.1
  by_contra hne
  have hlt : ∑' t, ∑ i, c i t < Y := lt_of_le_of_ne hle hne
  set s := Y - ∑' t, ∑ i, c i t with hs
  have hspos : 0 < s := by linarith
  set c' : Fin N → ℕ → ℝ := fun i t => c i t + if i = 0 ∧ t = 0 then s else 0 with hc'
  have hc'nn : ∀ i t, 0 ≤ c' i t := fun i t => by
    simp only [hc']
    have := hc i t
    split_ifs <;> linarith
  have hsum' : ∀ t, ∑ i, c' i t = ∑ i, c i t + if t = 0 then s else 0 := fun t => by
    simp only [hc', Finset.sum_add_distrib]
    congr 1
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht]
  have hfin : Summable fun t : ℕ => if t = 0 then s else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun t ht => by simp [Finset.mem_singleton.not.mp ht]
  have hfeas : cakeStorageFeasible Y c' := by
    refine (exercise_5_12_1 Y c').2 ⟨hc'nn, ?_, ?_⟩
    · simp only [hsum']
      exact hsum.add hfin
    · simp only [hsum']
      rw [hsum.tsum_add hfin, tsum_ite_eq]
      linarith
  have hsumm : ∀ ci : ℕ → ℝ, (∀ t, 0 ≤ ci t) → Summable fun t => β ^ t * u (ci t) := by
    intro ci hci
    refine ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M).of_norm_bounded fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (hci t)) (pow_nonneg hβ0 t)
  refine hPO.2 ⟨c', hfeas, fun i => ?_, 0, ?_⟩
  · unfold cakeUtility
    refine (hsumm _ (hc i)).tsum_le_tsum (fun t => ?_) (hsumm _ (hc'nn i))
    refine mul_le_mul_of_nonneg_left (hu.monotoneOn (hc i t) (hc'nn i t) ?_) (pow_nonneg hβ0 t)
    simp only [hc']
    split_ifs <;> linarith
  · unfold cakeUtility
    refine (hsumm _ (hc 0)).tsum_lt_tsum (i := 0) (fun t => ?_) ?_ (hsumm _ (hc'nn 0))
    · refine mul_le_mul_of_nonneg_left (hu.monotoneOn (hc 0 t) (hc'nn 0 t) ?_) (pow_nonneg hβ0 t)
      simp only [hc']
      split_ifs <;> linarith
    · have e : c' 0 0 = c 0 0 + s := by simp [hc']
      simp only [pow_zero, one_mul]
      rw [e]
      exact hu (hc 0 0) (by rw [← e]; exact hc'nn 0 0) (by linarith)

/-- **Exercise 5.12 (4)**, log utility: at the constant price `p_t = 1` (storage earns nothing,
so any other price path would give the storage technology unbounded profits or leave the cake
unused), household `i` with endowment `yᵢ > 0` maximises `Σ_t βᵗ log cᵢ(t)` subject to
`Σ_t cᵢ(t) ≤ yᵢ` (among positive plans with a convergent objective) at
`cᵢ(t) = (1 − β)βᵗ yᵢ`, and this plan spends exactly `yᵢ`. -/
theorem exercise_5_12_4 {β y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    (Summable fun t => β ^ t * Real.log ((1 - β) * β ^ t * y)) ∧
    ∑' t : ℕ, (1 - β) * β ^ t * y = y ∧
    ∀ c : ℕ → ℝ, (∀ t, 0 < c t) → Summable c → ∑' t, c t ≤ y →
      Summable (fun t => β ^ t * Real.log (c t)) →
      ∑' t, β ^ t * Real.log (c t) ≤ ∑' t, β ^ t * Real.log ((1 - β) * β ^ t * y) := by
  have h1β : 0 < 1 - β := by linarith
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hstar : ∀ t : ℕ, 0 < (1 - β) * β ^ t * y := fun t => by positivity
  have hlogstar : ∀ t : ℕ, β ^ t * Real.log ((1 - β) * β ^ t * y) =
      Real.log ((1 - β) * y) * β ^ t + Real.log β * ((t : ℝ) ^ 1 * β ^ t) := fun t => by
    rw [show (1 - β) * β ^ t * y = ((1 - β) * y) * β ^ t by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have hS : Summable fun t => β ^ t * Real.log ((1 - β) * β ^ t * y) := by
    simp only [hlogstar]
    have hn : ‖β‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hβ0]; exact hβ1
    exact (hgeo.mul_left (Real.log ((1 - β) * y))).add
      ((summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hn).mul_left (Real.log β))
  have hsumstar : ∑' t : ℕ, (1 - β) * β ^ t * y = y := by
    simp only [mul_assoc]
    rw [tsum_mul_left, show (fun t : ℕ => β ^ t * y) = fun t => β ^ t * y from rfl, tsum_mul_right,
      tsum_geometric_of_lt_one hβ0.le hβ1]
    field_simp
  refine ⟨hS, hsumstar, fun c hc hcs hbud hlog => ?_⟩
  -- `log x ≤ x − 1` termwise
  have hterm : ∀ t, β ^ t * Real.log (c t) ≤ β ^ t * Real.log ((1 - β) * β ^ t * y) +
      (c t / ((1 - β) * y) - β ^ t) := fun t => by
    have hl := Real.log_le_sub_one_of_pos (div_pos (hc t) (hstar t))
    rw [Real.log_div (hc t).ne' (hstar t).ne'] at hl
    have hb : 0 < β ^ t := pow_pos hβ0 t
    have e : β ^ t * (c t / ((1 - β) * β ^ t * y) - 1) = c t / ((1 - β) * y) - β ^ t := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl hb.le]
  have hR : Summable fun t => β ^ t * Real.log ((1 - β) * β ^ t * y) +
      (c t / ((1 - β) * y) - β ^ t) := hS.add ((hcs.div_const _).sub hgeo)
  have hle := hlog.tsum_le_tsum hterm hR
  rw [hS.tsum_add ((hcs.div_const _).sub hgeo), (hcs.div_const _).tsum_sub hgeo,
    tsum_div_const, tsum_geometric_of_lt_one hβ0.le hβ1] at hle
  have hk : (∑' t, c t) / ((1 - β) * y) - (1 - β)⁻¹ ≤ 0 := by
    rw [div_sub' (by positivity), div_nonpos_iff]
    right
    refine ⟨?_, by positivity⟩
    have : (1 - β)⁻¹ * ((1 - β) * y) = y := by field_simp
    linarith
  linarith

/-- **Exercise 5.12 (4)**, market clearing: if the cake is divided as `Σᵢ yᵢ = Y`, the demands
`cᵢ(t) = (1 − β)βᵗ yᵢ` eat the whole cake. -/
theorem exercise_5_12_4_clearing {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (y : Fin N → ℝ)
    (hy : ∀ i, 0 < y i) :
    ∑' t, ∑ i, (1 - β) * β ^ t * y i = ∑ i, y i := by
  rw [Summable.tsum_finsetSum fun i _ => ?_]
  · exact Finset.sum_congr rfl fun i _ => (exercise_5_12_4 hβ0 hβ1 (hy i)).2.1
  · exact ((summable_geometric_of_lt_one hβ0.le hβ1).mul_left (1 - β)).mul_right (y i)

end OptimalGrowthProblems

end Acemoglu.Foundations

set_option linter.style.longLine false
#print axioms Acemoglu.Foundations.equation_5_1
#print axioms Acemoglu.Foundations.timeCons_value
#print axioms Acemoglu.Foundations.timeCons_IsOptimalFrom
#print axioms Acemoglu.Foundations.timeCons_TimeConsistent
#print axioms Acemoglu.Foundations.timeCons_value_split
#print axioms Acemoglu.Foundations.exercise_5_1_1_general
#print axioms Acemoglu.Foundations.exercise_5_1_1
#print axioms Acemoglu.Foundations.exercise_5_1_1_infinite
#print axioms Acemoglu.Foundations.timeCons_qhValue0
#print axioms Acemoglu.Foundations.timeCons_qhValue1
#print axioms Acemoglu.Foundations.exercise_5_1_3
#print axioms Acemoglu.Foundations.timeCons_dynastyU1
#print axioms Acemoglu.Foundations.timeCons_dynastyU0
#print axioms Acemoglu.Foundations.exercise_5_8_2_weights
#print axioms Acemoglu.Foundations.exercise_5_8_2
#print axioms Acemoglu.Foundations.exercise_5_2_felicity_neg
#print axioms Acemoglu.Foundations.exercise_5_2_monotone_transform
#print axioms Acemoglu.Foundations.timeCons_felicity_hasDerivAt
#print axioms Acemoglu.Foundations.exercise_5_2_1
#print axioms Acemoglu.Foundations.theorem_5_1
#print axioms Acemoglu.Foundations.theorem_5_1_printed_codomain_trivial
#print axioms Acemoglu.Foundations.repHH_royDemand
#print axioms Acemoglu.Foundations.repHH_gradientVec_sum
#print axioms Acemoglu.Foundations.theorem_5_2
#print axioms Acemoglu.Foundations.exercise_5_3
#print axioms Acemoglu.Foundations.theorem_5_2_continuum
#print axioms Acemoglu.Foundations.theorem_5_2_continuum_gradient_instance
#print axioms Acemoglu.Foundations.theorem_5_2_converse
#print axioms Acemoglu.Foundations.repHH_gormanUtility
#print axioms Acemoglu.Foundations.repHH_repUtility
#print axioms Acemoglu.Foundations.repHH_ParetoOptimal
#print axioms Acemoglu.Foundations.theorem_5_3_1
#print axioms Acemoglu.Foundations.repHH_totalConstraintSet
#print axioms Acemoglu.Foundations.theorem_5_3_2
#print axioms Acemoglu.Foundations.theorem_5_3_2_nonconstant_a_fails
#print axioms Acemoglu.Foundations.repHH_bookConstraint
#print axioms Acemoglu.Foundations.theorem_5_3_book
#print axioms Acemoglu.Foundations.exercise_5_4
#print axioms Acemoglu.Foundations.exercise_5_5
#print axioms Acemoglu.Foundations.repHH_IsOptSaving
#print axioms Acemoglu.Foundations.repHH_isOptSaving_iff
#print axioms Acemoglu.Foundations.exercise_5_11
#print axioms Acemoglu.Foundations.exercise_5_11_equal_discount
#print axioms Acemoglu.Foundations.ces_utility
#print axioms Acemoglu.Foundations.ces_priceSum
#print axioms Acemoglu.Foundations.ces_indirect
#print axioms Acemoglu.Foundations.ces_demand
#print axioms Acemoglu.Foundations.ces_holder
#print axioms Acemoglu.Foundations.ces_holder_gt
#print axioms Acemoglu.Foundations.ces_holder_lt
#print axioms Acemoglu.Foundations.ces_priceSum_pos
#print axioms Acemoglu.Foundations.ces_indirect_eq
#print axioms Acemoglu.Foundations.exercise_5_6_1
#print axioms Acemoglu.Foundations.ces_indirect_homogeneous
#print axioms Acemoglu.Foundations.example_5_1_gorman
#print axioms Acemoglu.Foundations.exercise_5_6_2
#print axioms Acemoglu.Foundations.ces_utilityNoPower
#print axioms Acemoglu.Foundations.exercise_5_6_3
#print axioms Acemoglu.Foundations.infHor_lifetimeUtility
#print axioms Acemoglu.Foundations.infHor_survival_sum
#print axioms Acemoglu.Foundations.infHor_partial_bound
#print axioms Acemoglu.Foundations.infHor_geom_summable
#print axioms Acemoglu.Foundations.equation_5_9
#print axioms Acemoglu.Foundations.equation_5_9_printed
#print axioms Acemoglu.Foundations.equation_5_9_printed_false
#print axioms Acemoglu.Foundations.exercise_5_7
#print axioms Acemoglu.Foundations.infHor_income
#print axioms Acemoglu.Foundations.infHor_feasiblePlan
#print axioms Acemoglu.Foundations.infHor_policyIncome
#print axioms Acemoglu.Foundations.infHor_income_nonneg
#print axioms Acemoglu.Foundations.section_5_3_dynastic_bellman
#print axioms Acemoglu.Foundations.section_5_3_dynastic_bellman_unique
#print axioms Acemoglu.Foundations.section_5_3_dynastic_bellman_instance
#print axioms Acemoglu.Foundations.exercise_5_8_1
#print axioms Acemoglu.Foundations.theorem_5_4
#print axioms Acemoglu.Foundations.repFirm_aggSet
#print axioms Acemoglu.Foundations.repFirm_supply
#print axioms Acemoglu.Foundations.repFirm_aggSupply
#print axioms Acemoglu.Foundations.theorem_5_4_countable
#print axioms Acemoglu.Foundations.repFirm_dotCLM
#print axioms Acemoglu.Foundations.theorem_5_4_countable_finiteDim
#print axioms Acemoglu.Foundations.repFirm_seqPairing
#print axioms Acemoglu.Foundations.repFirm_seqSupply
#print axioms Acemoglu.Foundations.repFirm_seqAggSupply
#print axioms Acemoglu.Foundations.repFirm_step
#print axioms Acemoglu.Foundations.repFirm_pairing_single
#print axioms Acemoglu.Foundations.repFirm_pairing_smul_step
#print axioms Acemoglu.Foundations.repFirm_hasSum_step
#print axioms Acemoglu.Foundations.theorem_5_4_printed_false
#print axioms Acemoglu.Foundations.equation_5_11
#print axioms Acemoglu.Foundations.equation_5_11_summable
#print axioms Acemoglu.Foundations.equation_5_12
#print axioms Acemoglu.Foundations.equation_5_12_integrable
#print axioms Acemoglu.Foundations.compound_exp_rate_eq_pow
#print axioms Acemoglu.Foundations.section_5_5_compounding_limit
#print axioms Acemoglu.Foundations.section_5_5_compounding_zero
#print axioms Acemoglu.Foundations.section_5_5_log_limit
#print axioms Acemoglu.Foundations.section_5_5_compounding_limit_nat
#print axioms Acemoglu.Foundations.section_5_5_discount_limit
#print axioms Acemoglu.Foundations.welfareValue
#print axioms Acemoglu.Foundations.WelfareEconomy
#print axioms Acemoglu.Foundations.WelfareEconomy.mk
#print axioms Acemoglu.Foundations.WelfareEconomy.X
#print axioms Acemoglu.Foundations.WelfareEconomy.u
#print axioms Acemoglu.Foundations.WelfareEconomy.ω
#print axioms Acemoglu.Foundations.WelfareEconomy.Y
#print axioms Acemoglu.Foundations.WelfareEconomy.θ
#print axioms Acemoglu.Foundations.WelfareEconomy.WellFormed
#print axioms Acemoglu.Foundations.welfareFeasible
#print axioms Acemoglu.Foundations.definition_5_1
#print axioms Acemoglu.Foundations.definition_5_2
#print axioms Acemoglu.Foundations.definition_5_3
#print axioms Acemoglu.Foundations.welfareValue_smul
#print axioms Acemoglu.Foundations.welfareValue_add
#print axioms Acemoglu.Foundations.welfareValue_add_single
#print axioms Acemoglu.Foundations.welfare_profit_zero
#print axioms Acemoglu.Foundations.welfare_tsum_swap
#print axioms Acemoglu.Foundations.welfare_first_welfare
#print axioms Acemoglu.Foundations.theorem_5_5
#print axioms Acemoglu.Foundations.theorem_5_6
#print axioms Acemoglu.Foundations.welfareCexU
#print axioms Acemoglu.Foundations.welfareCexω
#print axioms Acemoglu.Foundations.welfareCexEconomy
#print axioms Acemoglu.Foundations.welfareCexPrice
#print axioms Acemoglu.Foundations.welfareCex_value
#print axioms Acemoglu.Foundations.welfareCex_ω_nonneg
#print axioms Acemoglu.Foundations.welfareCex_wellFormed
#print axioms Acemoglu.Foundations.welfareCex_equilibrium
#print axioms Acemoglu.Foundations.welfareCex_lns
#print axioms Acemoglu.Foundations.welfareCex_not_pareto
#print axioms Acemoglu.Foundations.theorem_5_5_printed_false
#print axioms Acemoglu.Foundations.welfare_tsum_two
#print axioms Acemoglu.Foundations.welfareCexNEconomy
#print axioms Acemoglu.Foundations.welfareCexN_ω_nonneg
#print axioms Acemoglu.Foundations.welfareCexN_ω_zero
#print axioms Acemoglu.Foundations.welfareCexN_u
#print axioms Acemoglu.Foundations.welfareCexN_equilibrium
#print axioms Acemoglu.Foundations.welfareCexN_lns
#print axioms Acemoglu.Foundations.theorem_5_6_printed_false
#print axioms Acemoglu.Foundations.welfareOneEconomy
#print axioms Acemoglu.Foundations.theorem_5_5_instance
#print axioms Acemoglu.Foundations.SWTSpace
#print axioms Acemoglu.Foundations.swtNonneg
#print axioms Acemoglu.Foundations.swtUnit
#print axioms Acemoglu.Foundations.swtFeasible
#print axioms Acemoglu.Foundations.swtParetoOptimal
#print axioms Acemoglu.Foundations.swtLNS
#print axioms Acemoglu.Foundations.swtCompetitiveEq
#print axioms Acemoglu.Foundations.swt_sum_apply
#print axioms Acemoglu.Foundations.swt_lns_mem_closure
#print axioms Acemoglu.Foundations.swtDisposalSet
#print axioms Acemoglu.Foundations.swt_disposal_convex
#print axioms Acemoglu.Foundations.swtConst
#print axioms Acemoglu.Foundations.swtConst_apply
#print axioms Acemoglu.Foundations.swt_interior_nonempty
#print axioms Acemoglu.Foundations.section_5_7_interior_printed_false
#print axioms Acemoglu.Foundations.swt_separation
#print axioms Acemoglu.Foundations.swt_le_of_weaklyPreferred
#print axioms Acemoglu.Foundations.swt_trunc_nonneg
#print axioms Acemoglu.Foundations.section_5_7_part1
#print axioms Acemoglu.Foundations.section_5_7_part2
#print axioms Acemoglu.Foundations.section_5_7_part2_bound
#print axioms Acemoglu.Foundations.section_5_7_part2_prices
#print axioms Acemoglu.Foundations.swt_assemble
#print axioms Acemoglu.Foundations.theorem_5_7
#print axioms Acemoglu.Foundations.exercise_5_13_1
#print axioms Acemoglu.Foundations.separablePlans
#print axioms Acemoglu.Foundations.exercise_5_13_2
#print axioms Acemoglu.Foundations.exercise_5_13_2_neoclassical
#print axioms Acemoglu.Foundations.crraUtility
#print axioms Acemoglu.Foundations.crra_tendsto_atBot
#print axioms Acemoglu.Foundations.exercise_5_14_1
#print axioms Acemoglu.Foundations.swt_translate_pareto
#print axioms Acemoglu.Foundations.exercise_5_14_2
#print axioms Acemoglu.Foundations.crra_rpow_convexOn
#print axioms Acemoglu.Foundations.crra_concaveOn
#print axioms Acemoglu.Foundations.crra_strictMonoOn
#print axioms Acemoglu.Foundations.crra_abs_le
#print axioms Acemoglu.Foundations.crraSet
#print axioms Acemoglu.Foundations.swt_add_unit_apply
#print axioms Acemoglu.Foundations.crraSet_convex
#print axioms Acemoglu.Foundations.crra_period_bound
#print axioms Acemoglu.Foundations.crra_period_concaveOn
#print axioms Acemoglu.Foundations.crra_period_continuousOn
#print axioms Acemoglu.Foundations.crra_seq_lns
#print axioms Acemoglu.Foundations.crra_translate_set
#print axioms Acemoglu.Foundations.crra_translate_utility
#print axioms Acemoglu.Foundations.exercise_5_14_3
#print axioms Acemoglu.Foundations.seqDateValue
#print axioms Acemoglu.Foundations.seqNonneg
#print axioms Acemoglu.Foundations.adBudgetSet
#print axioms Acemoglu.Foundations.adEquilibrium
#print axioms Acemoglu.Foundations.seqBudgetSet
#print axioms Acemoglu.Foundations.seqEquilibrium
#print axioms Acemoglu.Foundations.seqBonds
#print axioms Acemoglu.Foundations.seqTrade_ad_to_seq
#print axioms Acemoglu.Foundations.seqTrade_seq_to_ad
#print axioms Acemoglu.Foundations.seqTrade_bonds_clear
#print axioms Acemoglu.Foundations.theorem_5_8_ad_to_seq
#print axioms Acemoglu.Foundations.theorem_5_8_seq_to_ad
#print axioms Acemoglu.Foundations.printedSeqBudgetSet
#print axioms Acemoglu.Foundations.seqTrade_printed_no_max
#print axioms Acemoglu.Foundations.seqTradeCexU
#print axioms Acemoglu.Foundations.seqTradeCexOne
#print axioms Acemoglu.Foundations.theorem_5_8_printed_false
#print axioms Acemoglu.Foundations.exercise_5_10_1
#print axioms Acemoglu.Foundations.seqTrade_bond_telescope
#print axioms Acemoglu.Foundations.exercise_5_10_2
#print axioms Acemoglu.Foundations.equation_5_20
#print axioms Acemoglu.Foundations.equation_5_19
#print axioms Acemoglu.Foundations.equation_5_19_optimal
#print axioms Acemoglu.Foundations.equation_5_21
#print axioms Acemoglu.Foundations.equation_5_21_printed_ne
#print axioms Acemoglu.Foundations.equation_5_23
#print axioms Acemoglu.Foundations.equation_5_22
#print axioms Acemoglu.Foundations.equation_5_22_optimal
#print axioms Acemoglu.Foundations.cakeStorageFeasible
#print axioms Acemoglu.Foundations.exercise_5_12_1
#print axioms Acemoglu.Foundations.cakeUtility
#print axioms Acemoglu.Foundations.cakeParetoOptimal
#print axioms Acemoglu.Foundations.exercise_5_12_2
#print axioms Acemoglu.Foundations.exercise_5_12_4
#print axioms Acemoglu.Foundations.exercise_5_12_4_clearing
