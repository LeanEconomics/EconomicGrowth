/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
