/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Exercise C.1: the common-pool (tragedy of the commons) game (Acemoglu, §C.4)

`N + 1` players with utility `∑ βᵗ log cᵢ(t)` share a stock `K(t + 1) = AK(t) − ∑ᵢ cᵢ(t)`; each
period they announce consumptions, which are honoured if they sum to at most `AK` and replaced
by the equal split `AK/(N + 1)` otherwise (`commonPool_alloc`, `commonPool_next`). Throughout
`0 < β < 1`, `A > 0`, `n = N + 1`.

* `commonPool_log_max`: `log(Y − S) + κ log S` is maximised on `(0, Y)` exactly at
  `S = κY/(1 + κ)`; `commonPool_log_increase`: it increases in `c = Y − S` below `Y/(1 + κ)`.
* Part 1 (planner): the equal split is optimal (`exercise_C_1_1_equal_split`); the log-linear
  `V(K) = n/(1 − β) log K + b` satisfies the planner's Bellman equation with the unique
  maximiser `π(K) = βAK` (`exercise_C_1_1`); `V` is continuous, concave and differentiable on
  `K > 0` with `V'(K) = n/((1 − β)K)` (`exercise_C_1_1_properties`); the plan `K(t) = (βA)ᵗK(0)`
  with equal consumption `(1 − β)AK/n` attains `V(K(0))` (`exercise_C_1_1_plan_value`).
* Part 2: when the other players announce at least `AK/N` each, the stock is exhausted whatever
  player `i` announces, and `K = 0` is absorbing (`exercise_C_1_2`), so (with `log 0 = −∞`) no
  deviation is profitable.
* Part 3: choosing consumption `c` and choosing saving `S = AK − NcN(K) − c` are the same
  problem (`exercise_C_1_3`).
* Part 4: the symmetric linear MPE: `cN(K) = (1 − β)AK/(1 + N − βN)`, value
  `log K/(1 − β) + b_N`, aggregate saving `π(K) = βAK/(1 + N − βN)` (`exercise_C_1_4`); it is
  below the planner's `βAK` when `N ≥ 1` and decreases in `N` (`exercise_C_1_4_compare`).
* Part 5: if `βA > 1 > βA/(1 + N − βN)` the planner's stock grows without bound and the MPE stock
  shrinks to zero (`exercise_C_1_5`, an instance `exercise_C_1_5_instance`).
* Part 6: the trigger profile (planner consumption on path; everyone announces `AK` after a
  deviation) follows the planner path and any deviation exhausts the stock the next period
  (`exercise_C_1_6`).
* Part 7: the printed strategy `βAK/(1 + N)` does not implement the planner
  (`exercise_C_1_7_printed_false`); with `(1 − β)AK/(N + 1)` above `K(0)` it does when `βA = 1`
  (`exercise_C_1_7_path`), and no plan of a single deviator that keeps the stock at least `K(0)`
  improves any partial sum of her utility (`exercise_C_1_7_best_response`); when `βA < 1` the
  planner path enters the punishment region (`exercise_C_1_7_low`), and when `βA > 1` a
  deviator gains by consuming more (`exercise_C_1_7_high`).
-/

namespace Acemoglu.DynamicGames

open Real Finset Filter

section CommonPoolLog

/-- **The log maximisation behind Exercise C.1.** For `Y, κ > 0` and `0 < S < Y`,
`log(Y − S) + κ log S ≤ log(Y/(1 + κ)) + κ log(κY/(1 + κ))`, strictly unless
`S = κY/(1 + κ)`. -/
theorem commonPool_log_max {Y κ S : ℝ} (hY : 0 < Y) (hκ : 0 < κ) (hS0 : 0 < S) (hSY : S < Y) :
    Real.log (Y - S) + κ * Real.log S ≤ Real.log (Y / (1 + κ)) + κ * Real.log (κ * Y / (1 + κ))
    ∧ (S ≠ κ * Y / (1 + κ) →
      Real.log (Y - S) + κ * Real.log S < Real.log (Y / (1 + κ)) +
        κ * Real.log (κ * Y / (1 + κ))) := by
  set R := Y / (1 + κ) with hR
  set Ss := κ * Y / (1 + κ) with hSs
  have h1κ : 0 < 1 + κ := by linarith
  have hR0 : 0 < R := div_pos hY h1κ
  have hSs0 : 0 < Ss := div_pos (mul_pos hκ hY) h1κ
  have hYS : 0 < Y - S := by linarith
  have hl1 : Real.log (Y - S) - Real.log R = Real.log ((Y - S) / R) :=
    (Real.log_div hYS.ne' hR0.ne').symm
  have hl2 : Real.log S - Real.log Ss = Real.log (S / Ss) :=
    (Real.log_div hS0.ne' hSs0.ne').symm
  have hsum : ((Y - S) / R - 1) + κ * (S / Ss - 1) = 0 := by
    rw [hR, hSs]; field_simp; ring
  have b1 := Real.log_le_sub_one_of_pos (div_pos hYS hR0)
  have b2 := Real.log_le_sub_one_of_pos (div_pos hS0 hSs0)
  refine ⟨?_, fun hne => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left b2 hκ.le]
  · have hne' : S / Ss ≠ 1 := by
      intro h; exact hne ((div_eq_one_iff_eq hSs0.ne').1 h)
    have b2' := Real.log_lt_sub_one_of_pos (div_pos hS0 hSs0) hne'
    nlinarith [mul_lt_mul_of_pos_left b2' hκ]

/-- **Below the unconstrained optimum, consuming more pays.** If `0 < c₀ < c < Y`, `κ ≥ 0` and
`(1 + κ)c ≤ Y`, then `log c₀ + κ log(Y − c₀) < log c + κ log(Y − c)`. -/
theorem commonPool_log_increase {Y κ c₀ c : ℝ} (hκ : 0 ≤ κ) (hc₀ : 0 < c₀) (hc : c₀ < c)
    (hcY : c < Y) (hopt : (1 + κ) * c ≤ Y) :
    Real.log c₀ + κ * Real.log (Y - c₀) < Real.log c + κ * Real.log (Y - c) := by
  have hc0 : 0 < c := by linarith
  have hYc : 0 < Y - c := by linarith
  have hYc₀ : 0 < Y - c₀ := by linarith
  -- `log(c₀/c) < c₀/c − 1` and `log((Y − c₀)/(Y − c)) ≤ (Y − c₀)/(Y − c) − 1`
  have b1 := Real.log_lt_sub_one_of_pos (div_pos hc₀ hc0)
    (by intro h; rw [div_eq_one_iff_eq hc0.ne'] at h; linarith)
  have b2 := Real.log_le_sub_one_of_pos (div_pos hYc₀ hYc)
  rw [Real.log_div hc₀.ne' hc0.ne'] at b1
  rw [Real.log_div hYc₀.ne' hYc.ne'] at b2
  have key : (c₀ / c - 1) + κ * ((Y - c₀) / (Y - c) - 1) ≤ 0 := by
    have e : (c₀ / c - 1) + κ * ((Y - c₀) / (Y - c) - 1) =
        (c - c₀) * (κ * c - (Y - c)) / (c * (Y - c)) := by
      field_simp; ring
    rw [e]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left b2 hκ]

/-- `∑ βᵗ(x + t y) = x/(1 − β) + yβ/(1 − β)²` for `0 ≤ β < 1`. -/
theorem commonPool_tsum_affine {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x y : ℝ) :
    ∑' t : ℕ, β ^ t * (x + t * y) = x / (1 - β) + y * β / (1 - β) ^ 2 := by
  have hn : ‖β‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hβ0]; exact hβ1
  have hs1 : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have hs2 : Summable fun t : ℕ => (t : ℝ) * β ^ t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have e : (fun t : ℕ => β ^ t * (x + t * y)) =
      fun t : ℕ => x * β ^ t + y * ((t : ℝ) * β ^ t) := by
    funext t; ring
  rw [e, (hs1.mul_left x).tsum_add (hs2.mul_left y), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hβ0 hβ1, tsum_coe_mul_geometric_of_norm_lt_one hn]
  ring

/-- The payoff of a geometric consumption path: for `x, g, K > 0`,
`∑ βᵗ log(x gᵗ K) = (log x + log K)/(1 − β) + β log g/(1 − β)²`. -/
theorem commonPool_tsum_log_geom {β x g K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : 0 < x)
    (hg : 0 < g) (hK : 0 < K) :
    ∑' t : ℕ, β ^ t * Real.log (x * g ^ t * K) =
      (Real.log x + Real.log K) / (1 - β) + β * Real.log g / (1 - β) ^ 2 := by
  have e : ∀ t : ℕ, Real.log (x * g ^ t * K) = (Real.log x + Real.log K) + t * Real.log g := by
    intro t
    rw [Real.log_mul (by positivity) hK.ne', Real.log_mul hx.ne' (by positivity), Real.log_pow]
    ring
  simp only [e]
  rw [commonPool_tsum_affine hβ0 hβ1]
  ring

end CommonPoolLog

section CommonPoolGame

/-- The consumption of player `i` given announcements `c`: honoured if they sum to at most `AK`,
else the equal split `AK/(N + 1)` (Acemoglu, Exercise C.1, MS p. 1189). -/
noncomputable def commonPool_alloc (N : ℕ) (A K : ℝ) (c : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ℝ :=
  if ∑ j, c j ≤ A * K then c i else A * K / (N + 1)

/-- Next period's stock `AK − ∑ consumption`. -/
noncomputable def commonPool_next (N : ℕ) (A K : ℝ) (c : Fin (N + 1) → ℝ) : ℝ :=
  A * K - ∑ j, commonPool_alloc N A K c j

theorem commonPool_next_eq (N : ℕ) (A K : ℝ) (c : Fin (N + 1) → ℝ) :
    commonPool_next N A K c = if ∑ j, c j ≤ A * K then A * K - ∑ j, c j else 0 := by
  unfold commonPool_next commonPool_alloc
  split_ifs
  · rfl
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-- The planner's value `V(K) = n/(1 − β) log K + b` with `n = N + 1` and
`(1 − β)b = n log((1 − β)A/n) + nβ/(1 − β) log(βA)`. -/
noncomputable def commonPool_plannerB (A β n : ℝ) : ℝ :=
  (n * Real.log ((1 - β) * A / n) + n * (β / (1 - β)) * Real.log (β * A)) / (1 - β)

noncomputable def commonPool_plannerV (A β n K : ℝ) : ℝ :=
  n / (1 - β) * Real.log K + commonPool_plannerB A β n

/-- **Exercise C.1(1): the equal split is optimal** (Acemoglu, MS p. 1189). For positive
consumptions summing to `C`, `∑ᵢ log cᵢ ≤ n log(C/n)`. -/
theorem exercise_C_1_1_equal_split {N : ℕ} (c : Fin (N + 1) → ℝ) (hc : ∀ i, 0 < c i) :
    ∑ i, Real.log (c i) ≤ (N + 1) * Real.log ((∑ i, c i) / (N + 1)) := by
  set C := ∑ i, c i with hC
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hC0 : 0 < C := sum_pos (fun i _ => hc i) univ_nonempty
  have hm : 0 < C / (N + 1) := div_pos hC0 hn
  have hb : ∀ i, Real.log (c i) - Real.log (C / (N + 1)) ≤ c i / (C / (N + 1)) - 1 := by
    intro i
    rw [← Real.log_div (hc i).ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hc i) hm)
  have hs := sum_le_sum fun i (_ : i ∈ univ) => hb i
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have e : C / (C / (N + 1)) = N + 1 := by field_simp
  rw [← hC, e] at hs
  linarith

/-- The planner's objective in terms of saving `S`. -/
theorem commonPool_planner_rhs_eq {A β n K S : ℝ} (hβ1 : β < 1) (hn : 0 < n)
    (hSY : S < A * K) :
    n * Real.log ((A * K - S) / n) + β * commonPool_plannerV A β n S =
      n * (Real.log (A * K - S) + β / (1 - β) * Real.log S) +
        (β * commonPool_plannerB A β n - n * Real.log n) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [Real.log_div (by linarith) hn.ne', commonPool_plannerV]
  field_simp
  ring

/-- **Exercise C.1(1): the planner's Bellman equation** (Acemoglu, MS p. 1189). With `n = N + 1`
equal shares, the log-linear `V` satisfies, for `K > 0` and every saving `S ∈ (0, AK)`,
`n log((AK − S)/n) + βV(S) ≤ V(K)`, with equality at the saving function `π(K) = βAK`, and
strict inequality for every other `S`. -/
theorem exercise_C_1_1 {A β K : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) :
    (∀ S, 0 < S → S < A * K →
      (N + 1) * Real.log ((A * K - S) / (N + 1)) + β * commonPool_plannerV A β (N + 1) S ≤
        commonPool_plannerV A β (N + 1) K) ∧
    (N + 1) * Real.log ((A * K - β * A * K) / (N + 1)) +
        β * commonPool_plannerV A β (N + 1) (β * A * K) = commonPool_plannerV A β (N + 1) K ∧
    (∀ S, 0 < S → S < A * K → S ≠ β * A * K →
      (N + 1) * Real.log ((A * K - S) / (N + 1)) + β * commonPool_plannerV A β (N + 1) S <
        commonPool_plannerV A β (N + 1) K) := by
  set n : ℝ := N + 1 with hndef
  have hn : 0 < n := by positivity
  have h1 : 0 < 1 - β := by linarith
  set κ := β / (1 - β) with hκ
  have hκ0 : 0 < κ := div_pos hβ0 h1
  have hY : 0 < A * K := mul_pos hA hK
  have e1 : A * K / (1 + κ) = (1 - β) * A * K := by rw [hκ]; field_simp; ring
  have e2 : κ * (A * K) / (1 + κ) = β * A * K := by rw [hκ]; field_simp; ring
  -- the value at the optimum
  have hV : n * (Real.log ((1 - β) * A * K) + κ * Real.log (β * A * K)) +
      (β * commonPool_plannerB A β n - n * Real.log n) = commonPool_plannerV A β n K := by
    have l1 : Real.log ((1 - β) * A * K) = Real.log ((1 - β) * A) + Real.log K :=
      Real.log_mul (by positivity) hK.ne'
    have l2 : Real.log (β * A * K) = Real.log (β * A) + Real.log K :=
      Real.log_mul (by positivity) hK.ne'
    have l3 : Real.log ((1 - β) * A / n) = Real.log ((1 - β) * A) - Real.log n :=
      Real.log_div (by positivity) hn.ne'
    rw [l1, l2, commonPool_plannerV, commonPool_plannerB, l3, hκ]
    field_simp
    ring
  have hSs0 : 0 < β * A * K := by positivity
  have hSsY : β * A * K < A * K := by nlinarith
  refine ⟨fun S hS0 hSY => ?_, ?_, fun S hS0 hSY hne => ?_⟩
  · rw [commonPool_planner_rhs_eq hβ1 hn hSY, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).1
    rw [e1, e2] at this
    nlinarith
  · rw [commonPool_planner_rhs_eq hβ1 hn hSsY, ← hV,
      show A * K - β * A * K = (1 - β) * A * K by ring]
  · rw [commonPool_planner_rhs_eq hβ1 hn hSY, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).2 (by rw [e2]; exact hne)
    rw [e1, e2] at this
    nlinarith

/-- **Exercise C.1(1): properties of `V`** (Acemoglu, MS p. 1189): on `K > 0` the planner's
value is continuous, concave and differentiable, with `V'(K) = n/((1 − β)K)`. -/
theorem exercise_C_1_1_properties {A β n : ℝ} (hβ1 : β < 1) (hn : 0 < n) :
    ContinuousOn (commonPool_plannerV A β n) (Set.Ioi 0) ∧
    ConcaveOn ℝ (Set.Ioi 0) (commonPool_plannerV A β n) ∧
    ∀ K, 0 < K → HasDerivAt (commonPool_plannerV A β n) (n / (1 - β) / K) K := by
  have hc : 0 ≤ n / (1 - β) := div_nonneg hn.le (by linarith)
  refine ⟨?_, ?_, fun K hK => ?_⟩
  · refine ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
    exact Real.continuousOn_log.mono fun x hx => (ne_of_gt (Set.mem_Ioi.1 hx))
  · have := (strictConcaveOn_log_Ioi.concaveOn.smul hc).add_const (commonPool_plannerB A β n)
    exact this
  · have := ((Real.hasDerivAt_log hK.ne').const_mul (n / (1 - β))).add_const
      (commonPool_plannerB A β n)
    rw [div_eq_mul_inv]
    exact this

/-- **Exercise C.1(1): the planner's plan attains `V`** (Acemoglu, MS p. 1189). Saving `βAK`
gives `K(t) = (βA)ᵗK(0)`; equal consumption `(1 − β)AK(t)/n` for the `n` agents gives the total
discounted utility `V(K(0))`. -/
theorem exercise_C_1_1_plan_value {A β K₀ : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hK : 0 < K₀) :
    ∑' t : ℕ, β ^ t * ((N + 1) * Real.log ((1 - β) * A * ((β * A) ^ t * K₀) / (N + 1))) =
      commonPool_plannerV A β (N + 1) K₀ := by
  set n : ℝ := N + 1 with hndef
  have hn : 0 < n := by positivity
  have h1 : 0 < 1 - β := by linarith
  have e : ∀ t : ℕ, β ^ t * (n * Real.log ((1 - β) * A * ((β * A) ^ t * K₀) / n)) =
      n * (β ^ t * Real.log ((1 - β) * A / n * (β * A) ^ t * K₀)) := by
    intro t
    rw [show (1 - β) * A * ((β * A) ^ t * K₀) / n = (1 - β) * A / n * (β * A) ^ t * K₀ by ring]
    ring
  simp only [e]
  rw [tsum_mul_left, commonPool_tsum_log_geom hβ0.le hβ1 (by positivity) (by positivity) hK,
    commonPool_plannerV, commonPool_plannerB]
  field_simp
  ring

/-- **Exercise C.1(2): the uninteresting MPEs** (Acemoglu, MS p. 1189). With `N ≥ 1`, if every
player other than `i` announces at least `AK/N` (e.g. `AK`), then whatever `cᵢ ≥ 0` player `i`
announces the stock is exhausted, `K(t + 1) = 0`; and `K = 0` is absorbing, every announcement
then yields zero consumption. So all continuation payoffs are `−∞` (`log 0`) whatever `i`
does, and no deviation is profitable. -/
theorem exercise_C_1_2 {N : ℕ} (hN : 1 ≤ N) {A K : ℝ} (hA : 0 < A)
    (c : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (hci : 0 ≤ c i)
    (hothers : ∀ j, j ≠ i → A * K / N ≤ c j) :
    commonPool_next N A K c = 0 ∧
      ∀ c' : Fin (N + 1) → ℝ, (∀ j, 0 ≤ c' j) →
        (∀ j, commonPool_alloc N A 0 c' j = 0) ∧ commonPool_next N A 0 c' = 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, fun c' hc' => ?_⟩
  · have hsum : A * K ≤ ∑ j, c j := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      have hcard : (univ.erase i).card = N := by simp
      have : ∑ j ∈ univ.erase i, A * K / N ≤ ∑ j ∈ univ.erase i, c j :=
        sum_le_sum fun j hj => hothers j (ne_of_mem_erase hj)
      rw [sum_const, hcard, nsmul_eq_mul] at this
      have e : (N : ℝ) * (A * K / N) = A * K := by field_simp
      linarith
    rw [commonPool_next_eq]
    split_ifs with h
    · linarith
    · rfl
  · have hall : ∀ j, commonPool_alloc N A 0 c' j = 0 := by
      intro j
      unfold commonPool_alloc
      split_ifs with h
      · have hz := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) => hc' j).1
          (le_antisymm (by simpa using h) (sum_nonneg fun j _ => hc' j))
        exact hz j (mem_univ j)
      · simp
    refine ⟨hall, ?_⟩
    simp [commonPool_next, hall]

/-- **Exercise C.1(3): consumption and saving** (Acemoglu, MS p. 1190, (C.5)). When the other
`N` players consume `cN(K)` and player `i` consumes `c`, the saving is
`S = AK − NcN(K) − c`, so player `i`'s problem `max_c log c + βVᴺ(AK − NcN(K) − c)` is the
problem `max_S log(AK − NcN(K) − S) + βVᴺ(S)` of (C.5). -/
theorem exercise_C_1_3 (N : ℕ) (A K β cN c : ℝ) (VN : ℝ → ℝ) :
    let S := A * K - N * cN - c
    c = A * K - N * cN - S ∧
      Real.log c + β * VN (A * K - N * cN - c) =
        Real.log (A * K - N * cN - S) + β * VN S := by
  intro S
  have e : A * K - N * cN - S = c := by simp only [S]; ring
  exact ⟨e.symm, by rw [e]⟩

/-- The symmetric MPE consumption rate `γ = (1 − β)A/(1 + N − βN)`. -/
noncomputable def commonPool_mpeGamma (A β : ℝ) (N : ℕ) : ℝ := (1 - β) * A / (1 + N - β * N)

/-- The symmetric MPE saving rate `s = βA/(1 + N − βN)`. -/
noncomputable def commonPool_mpeSave (A β : ℝ) (N : ℕ) : ℝ := β * A / (1 + N - β * N)

/-- The individual MPE value `Vᴺ(K) = log K/(1 − β) + b_N`, with
`(1 − β)b_N = log γ + β/(1 − β) log s`. -/
noncomputable def commonPool_mpeV (A β : ℝ) (N : ℕ) (K : ℝ) : ℝ :=
  Real.log K / (1 - β) +
    (Real.log (commonPool_mpeGamma A β N) +
      β / (1 - β) * Real.log (commonPool_mpeSave A β N)) / (1 - β)

theorem commonPool_mpe_den_pos {β : ℝ} (hβ1 : β < 1) (N : ℕ) : 0 < 1 + (N : ℝ) - β * N := by
  have : 0 ≤ (N : ℝ) * (1 - β) := mul_nonneg (Nat.cast_nonneg N) (by linarith)
  nlinarith

/-- **Exercise C.1(4): the symmetric continuous MPE** (Acemoglu, MS p. 1190). Let the other `N`
players consume `γK` with `γ = (1 − β)A/(1 + N − βN)` and take `Vᴺ(K) = log K/(1 − β) + b_N`.
For `K > 0`, player `i`'s resources are `(A − Nγ)K > 0`, the right side of (C.5) is at most
`Vᴺ(K)` for every saving `S ∈ (0, (A − Nγ)K)`, with equality exactly at
`S = π(K) = βAK/(1 + N − βN)`; there player `i` consumes `γK` (the guess is consistent), and
aggregate saving is `AK − (N + 1)γK = π(K)`. -/
theorem exercise_C_1_4 {A β K : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) :
    let γ := commonPool_mpeGamma A β N
    let s := commonPool_mpeSave A β N
    0 < (A - N * γ) * K ∧
    (∀ S, 0 < S → S < (A - N * γ) * K →
      Real.log ((A - N * γ) * K - S) + β * commonPool_mpeV A β N S ≤ commonPool_mpeV A β N K) ∧
    Real.log ((A - N * γ) * K - s * K) + β * commonPool_mpeV A β N (s * K) =
      commonPool_mpeV A β N K ∧
    (∀ S, 0 < S → S < (A - N * γ) * K → S ≠ s * K →
      Real.log ((A - N * γ) * K - S) + β * commonPool_mpeV A β N S < commonPool_mpeV A β N K) ∧
    (A - N * γ) * K - s * K = γ * K ∧
    A * K - (N + 1) * (γ * K) = β * A * K / (1 + N - β * N) := by
  intro γ s
  have hD := commonPool_mpe_den_pos hβ1 N
  set D := 1 + (N : ℝ) - β * N with hDdef
  have h1 : 0 < 1 - β := by linarith
  have hγ : γ = (1 - β) * A / D := rfl
  have hs : s = β * A / D := rfl
  have hAN : A - N * γ = A / D := by rw [hγ]; field_simp; rw [hDdef]; ring
  have hY : 0 < (A - N * γ) * K := by rw [hAN]; positivity
  set κ := β / (1 - β) with hκ
  have hκ0 : 0 < κ := div_pos hβ0 h1
  have e1 : (A - N * γ) * K / (1 + κ) = γ * K := by
    rw [hAN, hγ, hκ]; field_simp; ring
  have e2 : κ * ((A - N * γ) * K) / (1 + κ) = s * K := by
    rw [hAN, hs, hκ]; field_simp; ring
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hrhs : ∀ S, 0 < S → Real.log ((A - N * γ) * K - S) + β * commonPool_mpeV A β N S =
      (Real.log ((A - N * γ) * K - S) + κ * Real.log S) +
        β * ((Real.log γ + κ * Real.log s) / (1 - β)) := by
    intro S _
    simp only [commonPool_mpeV, hκ]
    change _ + β * (_ + (Real.log γ + _ * Real.log s) / _) = _
    field_simp
    ring
  have hV : Real.log (γ * K) + κ * Real.log (s * K) +
      β * ((Real.log γ + κ * Real.log s) / (1 - β)) = commonPool_mpeV A β N K := by
    rw [Real.log_mul hγ0.ne' hK.ne', Real.log_mul hs0.ne' hK.ne']
    simp only [commonPool_mpeV, hκ]
    change _ = _ + (Real.log γ + _ * Real.log s) / _
    field_simp
    ring
  have hsK : 0 < s * K := by positivity
  have hsKY : s * K < (A - N * γ) * K := by
    rw [← e2]
    have : κ / (1 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    rw [mul_div_right_comm]
    exact mul_lt_of_lt_one_left hY this
  refine ⟨hY, fun S hS0 hSY => ?_, ?_, fun S hS0 hSY hne => ?_, ?_, ?_⟩
  · rw [hrhs S hS0, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).1
    rw [e1, e2] at this
    linarith
  · rw [hrhs _ hsK, ← hV, ← e1, ← e2]
    congr 3
    rw [e1, e2]
    linarith [e1, e2, show (A - N * γ) * K - s * K = γ * K by
      rw [← e1, ← e2]; field_simp; ring]
  · rw [hrhs S hS0, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).2 (by rw [e2]; exact hne)
    rw [e1, e2] at this
    linarith
  · rw [← e1, ← e2]; field_simp; ring
  · rw [hγ]; field_simp; rw [hDdef]; ring

/-- **Exercise C.1(4): comparison with Part 1** (Acemoglu, MS p. 1190; the printed "Part 2" is
Part 1). The MPE saving rate `βA/(1 + N − βN)` is below the planner's `βA` when `N ≥ 1`, and it
decreases strictly in the number of players. -/
theorem exercise_C_1_4_compare {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ N : ℕ, 1 ≤ N → commonPool_mpeSave A β N < β * A) ∧
    ∀ N N' : ℕ, N < N' → commonPool_mpeSave A β N' < commonPool_mpeSave A β N := by
  have h1 : 0 < 1 - β := by linarith
  refine ⟨fun N hN => ?_, fun N N' hNN' => ?_⟩
  · have hD := commonPool_mpe_den_pos hβ1 N
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    unfold commonPool_mpeSave
    rw [div_lt_iff₀ hD]
    have : 0 < β * A * (N * (1 - β)) := by positivity
    nlinarith
  · have hD := commonPool_mpe_den_pos hβ1 N
    have hD' := commonPool_mpe_den_pos hβ1 N'
    have hlt : (N : ℝ) < N' := by exact_mod_cast hNN'
    unfold commonPool_mpeSave
    rw [div_lt_div_iff_of_pos_left (by positivity) hD' hD]
    nlinarith

/-- **Exercise C.1(5): growth versus shrinkage** (Acemoglu, MS p. 1190). If
`βA > 1 > βA/(1 + N − βN)`, the planner's stock `K(t) = (βA)ᵗK(0)` rises strictly and without
bound, while the MPE stock `K(t) = π(K(t − 1))` falls strictly to zero. -/
theorem exercise_C_1_5 {A β K₀ : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K₀)
    (hplan : 1 < β * A) (hmpe : commonPool_mpeSave A β N < 1) :
    StrictMono (fun t : ℕ => (β * A) ^ t * K₀) ∧
    Tendsto (fun t : ℕ => (β * A) ^ t * K₀) atTop atTop ∧
    StrictAnti (fun t : ℕ => commonPool_mpeSave A β N ^ t * K₀) ∧
    Tendsto (fun t : ℕ => commonPool_mpeSave A β N ^ t * K₀) atTop (nhds 0) := by
  have hs0 : 0 < commonPool_mpeSave A β N :=
    div_pos (by positivity) (commonPool_mpe_den_pos hβ1 N)
  refine ⟨fun s t hst => ?_, ?_, fun s t hst => ?_, ?_⟩
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hplan hst) hK
  · exact (tendsto_pow_atTop_atTop_of_one_lt hplan).atTop_mul_const hK
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hs0 hmpe hst) hK
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hmpe).mul_const K₀
    simpa using this

/-- **Exercise C.1(5), an instance**: `A = 3`, `β = 1/2`, `N = 2` gives `βA = 3/2 > 1` and the
MPE saving rate `3/4 < 1`, so the hypotheses of Part 5 can hold. -/
theorem exercise_C_1_5_instance :
    1 < (1 / 2 : ℝ) * 3 ∧ commonPool_mpeSave 3 (1 / 2) 2 = 3 / 4 ∧
      commonPool_mpeSave 3 (1 / 2) 2 < 1 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [commonPool_mpeSave]

/-- **Exercise C.1(6): an SPE implementing the planner** (Acemoglu, MS p. 1190). Trigger
profile: each player announces the planner's `(1 − β)AK/(N + 1)` as long as nobody has
deviated, and `AK` after any deviation. On the path the announcements are honoured, positive,
and the stock follows `K' = βAK`; after a deviation (`N ≥ 1`) the stock is exhausted the next
period whatever the deviator announces, and stays at zero, so the deviator's payoff is `−∞`
(`log 0`), below the finite payoff of cooperating, for every `β ∈ (0, 1)`. -/
theorem exercise_C_1_6 {N : ℕ} (hN : 1 ≤ N) {A β K : ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hK : 0 < K) :
    (∀ i, commonPool_alloc N A K (fun _ => (1 - β) * A * K / (N + 1)) i =
        (1 - β) * A * K / (N + 1)) ∧
    0 < (1 - β) * A * K / (N + 1) ∧
    commonPool_next N A K (fun _ => (1 - β) * A * K / (N + 1)) = β * A * K ∧
    (∀ (K' : ℝ), 0 ≤ K' → ∀ (i : Fin (N + 1)) (c : ℝ), 0 ≤ c →
      commonPool_next N A K' (Function.update (fun _ => A * K') i c) = 0) := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hsum : ∑ _j : Fin (N + 1), (1 - β) * A * K / (N + 1) = (1 - β) * A * K := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hle : ∑ _j : Fin (N + 1), (1 - β) * A * K / (N + 1) ≤ A * K := by
    rw [hsum]; nlinarith [mul_pos (mul_pos hβ0 hA) hK]
  refine ⟨fun i => by simp only [commonPool_alloc, hle, ↓reduceIte], by
    have : 0 < 1 - β := by linarith
    positivity, ?_, fun K' hK' i c hc => ?_⟩
  · rw [commonPool_next_eq]; simp only [hle, ↓reduceIte]; rw [hsum]; ring
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine (exercise_C_1_2 (K := K') hN hA _ i (by simpa using hc) fun j hj => ?_).1
    rw [Function.update_of_ne hj]
    have hAK : 0 ≤ A * K' := by positivity
    rw [div_le_iff₀ hN0]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith

/-- **Exercise C.1(7) as printed fails** (Acemoglu, MS p. 1190). With `βA = 1`, the printed
strategy `cᵢ(K) = βAK/(1 + N)` above `K(0)` leaves the aggregate saving `AK − βAK`, which is the
planner's `βAK` only if `A = 2`: for `A = 3`, `β = 1/3`, `N = 1`, `K = 1` it is `2 ≠ 1`. -/
theorem exercise_C_1_7_printed_false :
    ¬ ∀ (A β K : ℝ) (N : ℕ), 0 < β → β < 1 → β * A = 1 → 0 < K →
      A * K - (N + 1) * (β * A * K / (1 + N)) = β * A * K := by
  intro H
  have := H 3 (1 / 3) 1 1 (by norm_num) (by norm_num) (by norm_num) one_pos
  norm_num at this

/-- The corrected discontinuous Markov strategy of Exercise C.1(7): the planner's per-capita
consumption `(1 − β)AK/(N + 1)` if `K ≥ K(0)`, and `K` (grab) if `K < K(0)`. -/
noncomputable def commonPool_trigger7 (A β K₀ : ℝ) (N : ℕ) (K : ℝ) : ℝ :=
  if K₀ ≤ K then (1 - β) * A * K / (N + 1) else K

/-- **Exercise C.1(7), corrected: the path** (Acemoglu, MS p. 1190). With `βA = 1`, if all
players use `commonPool_trigger7` starting from `K(0)`, each consumes the planner's
`(1 − β)AK(0)/(N + 1)` and the stock stays at `K(0) = βAK(0)`, the planner's path. -/
theorem exercise_C_1_7_path {A β K₀ : ℝ} (N : ℕ) (hA : 0 < A) (hβA : β * A = 1)
    (hK : 0 < K₀) :
    (∀ i, commonPool_alloc N A K₀ (fun _ => commonPool_trigger7 A β K₀ N K₀) i =
      (1 - β) * A * K₀ / (N + 1)) ∧
    commonPool_next N A K₀ (fun _ => commonPool_trigger7 A β K₀ N K₀) = K₀ ∧
    β * A * K₀ = K₀ := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hsum : ∑ _j : Fin (N + 1), (1 - β) * A * K₀ / (N + 1) = (1 - β) * A * K₀ := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hle : ∑ _j : Fin (N + 1), (1 - β) * A * K₀ / (N + 1) ≤ A * K₀ := by
    rw [hsum]
    have : 0 < β := by by_contra h0; push Not at h0; nlinarith
    nlinarith
  have htr : commonPool_trigger7 A β K₀ N K₀ = (1 - β) * A * K₀ / (N + 1) := by
    simp [commonPool_trigger7]
  refine ⟨fun i => by rw [htr]; simp only [commonPool_alloc, hle, ↓reduceIte], ?_,
    by rw [hβA]; ring⟩
  rw [htr, commonPool_next_eq]
  simp only [hle, ↓reduceIte]
  rw [hsum]
  linear_combination K₀ * hβA

/-- **Exercise C.1(7), corrected: no gain from deviating** (Acemoglu, MS p. 1190). Let `βA = 1`
and the other `N` players consume `γK` with `γ = (1 − β)A/(N + 1)` (their strategy while
`K ≥ K(0)`), so player `i` faces `K(t + 1) = (A − Nγ)K(t) − c(t)`. For every plan of player `i`
with positive consumption that keeps the stock at least `K(0)` (avoiding the grab), every partial
sum of her discounted utility is at most that of the equilibrium consumption `γK(0)`. The
reason: `β(A − Nγ) ≤ 1`, so saving beyond `K(0)` does not pay. -/
theorem exercise_C_1_7_best_response {A β K₀ : ℝ} (N : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβA : β * A = 1) (hK₀ : 0 < K₀) (K c : ℕ → ℝ) (hK0 : K 0 = K₀)
    (hlaw : ∀ t, K (t + 1) = (A - N * ((1 - β) * A / (N + 1))) * K t - c t)
    (hstay : ∀ t, K₀ ≤ K t) (hc : ∀ t, 0 < c t) (T : ℕ) :
    ∑ t ∈ range T, β ^ t * Real.log (c t) ≤
      ∑ t ∈ range T, β ^ t * Real.log ((1 - β) * A / (N + 1) * K₀) := by
  set γ := (1 - β) * A / (N + 1) with hγ
  set B := A - N * γ with hB
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hA1 : 1 < A := by nlinarith
  have hγ0 : 0 < γ := by rw [hγ]; apply div_pos _ hn; nlinarith
  have hγN : ((N : ℝ) + 1) * γ = (1 - β) * A := by rw [hγ]; field_simp
  have hBγ : B - 1 = γ := by
    rw [hB]; linear_combination hβA - hγN
  have hβB : β * B ≤ 1 := by
    have : β * B = 1 - β * N * γ := by rw [hB]; linear_combination hβA
    rw [this]
    have : 0 ≤ β * N * γ := by positivity
    linarith
  set cs := γ * K₀ with hcs
  have hcs0 : 0 < cs := by positivity
  -- the potential `H(T) = ∑_{t<T} β^{t+1}(c t − cs) + β^T (K T − K₀) ≤ 0`
  have hpot : ∀ T, ∑ t ∈ range T, β ^ (t + 1) * (c t - cs) + β ^ T * (K T - K₀) ≤ 0 := by
    intro T
    induction T with
    | zero => simp [hK0]
    | succ T ih =>
      rw [sum_range_succ]
      have hlawT := hlaw T
      have hD : 0 ≤ K T - K₀ := by linarith [hstay T]
      have hstep : β ^ (T + 1) * (c T - cs) + β ^ (T + 1) * (K (T + 1) - K₀) =
          β ^ T * (K T - K₀) * (β * B) := by
        rw [hlawT, hcs, ← hBγ, pow_succ]; ring
      have : β ^ T * (K T - K₀) * (β * B) ≤ β ^ T * (K T - K₀) :=
        mul_le_of_le_one_right (by positivity) hβB
      nlinarith
  have hsum0 : ∑ t ∈ range T, β ^ t * (c t - cs) ≤ 0 := by
    have h1 := hpot T
    have hKT : 0 ≤ β ^ T * (K T - K₀) := by have := hstay T; positivity
    have e : ∑ t ∈ range T, β ^ (t + 1) * (c t - cs) = β * ∑ t ∈ range T, β ^ t * (c t - cs) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_; ring
    rw [e] at h1
    have : β * ∑ t ∈ range T, β ^ t * (c t - cs) ≤ 0 := by linarith
    by_contra hpos
    push Not at hpos
    have := mul_pos hβ0 hpos
    linarith
  have hterm : ∀ t, β ^ t * Real.log (c t) ≤ β ^ t * Real.log cs + β ^ t * (c t - cs) / cs := by
    intro t
    have hb := Real.log_le_sub_one_of_pos (div_pos (hc t) hcs0)
    rw [Real.log_div (hc t).ne' hcs0.ne'] at hb
    have e : (c t - cs) / cs = c t / cs - 1 := by field_simp
    have : Real.log (c t) ≤ Real.log cs + (c t - cs) / cs := by rw [e]; linarith
    have := mul_le_mul_of_nonneg_left this (pow_nonneg hβ0.le t)
    rw [mul_add, mul_div_assoc'] at this
    exact this
  calc ∑ t ∈ range T, β ^ t * Real.log (c t)
      ≤ ∑ t ∈ range T, (β ^ t * Real.log cs + β ^ t * (c t - cs) / cs) :=
        sum_le_sum fun t _ => hterm t
    _ = ∑ t ∈ range T, β ^ t * Real.log cs + (∑ t ∈ range T, β ^ t * (c t - cs)) / cs := by
        rw [sum_add_distrib, sum_div]
    _ ≤ ∑ t ∈ range T, β ^ t * Real.log cs := by
        have : (∑ t ∈ range T, β ^ t * (c t - cs)) / cs ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsum0 hcs0.le
        linarith

/-- **Exercise C.1(7): the grab exhausts the stock** (Acemoglu, MS p. 1190). Below `K(0)` the
others announce `K` each; if `A ≤ N` this alone exceeds `AK`, so the stock is exhausted whatever
the deviator announces. -/
theorem exercise_C_1_7_grab {N : ℕ} (hN : 1 ≤ N) {A K : ℝ} (hA : 0 < A) (hAN : A ≤ N)
    (hK : 0 ≤ K) (i : Fin (N + 1)) (c : ℝ) (hc : 0 ≤ c) :
    commonPool_next N A K (Function.update (fun _ => K) i c) = 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (exercise_C_1_2 (K := K) hN hA _ i (by simpa using hc) fun j hj => ?_).1
  rw [Function.update_of_ne hj, div_le_iff₀ hN0]
  nlinarith

/-- **Exercise C.1(7) fails when `βA < 1`** (Acemoglu, MS p. 1190): the planner's stock
`βAK(0)` falls below `K(0)` immediately, into the region where the strategy prescribes the
grab instead of the planner's consumption. -/
theorem exercise_C_1_7_low {A β K₀ : ℝ} (hβA : β * A < 1) (hK : 0 < K₀) : β * A * K₀ < K₀ := by
  nlinarith

/-- **Exercise C.1(7) fails when `βA > 1`** (Acemoglu, MS p. 1190). Let the others consume
`γK` with `γ = (1 − β)A/(N + 1)` (`N ≥ 1`) and suppose everyone cooperates from any stock at
least `K(0)`; since the cooperative stock `(βA)ᵗK'` grows, the continuation value of
cooperating from `K' ≥ K(0)` is `W(K') = ∑ βᵗ log(γ(βA)ᵗK')`. At `K = K(0)` player `i` has a
consumption `c > γK(0)` that keeps the stock at least `K(0)` and gives a strictly higher payoff
`log c + βW(K')`, so the strategy is not an equilibrium. -/
theorem exercise_C_1_7_high {A β K₀ : ℝ} (N : ℕ) (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβA : 1 < β * A) (hK : 0 < K₀) :
    let γ := (1 - β) * A / (N + 1)
    let Y := (A - N * γ) * K₀
    let W := fun K' : ℝ => ∑' t : ℕ, β ^ t * Real.log (γ * (β * A) ^ t * K')
    ∃ c, γ * K₀ < c ∧ K₀ ≤ Y - c ∧
      Real.log (γ * K₀) + β * W (Y - γ * K₀) < Real.log c + β * W (Y - c) := by
  intro γ Y W
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < 1 - β := by linarith
  have hA : 0 < A := by nlinarith
  have hγ0 : 0 < γ := by positivity
  have hγN : ((N : ℝ) + 1) * γ = (1 - β) * A := by simp only [γ]; field_simp
  have hYeq : Y - γ * K₀ = β * A * K₀ := by
    simp only [Y]; linear_combination (-K₀) * hγN
  set κ := β / (1 - β) with hκ
  have hκ0 : 0 < κ := div_pos hβ0 h1
  -- the unconstrained optimum `c* = (1 − β)Y` exceeds `γK₀`
  have hY : 0 < Y := by
    have : γ * K₀ < Y := by nlinarith
    nlinarith
  have hcstar : γ * K₀ < (1 - β) * Y := by
    have e : (1 - β) * Y - γ * K₀ = β * N * γ * K₀ := by
      simp only [Y]; linear_combination (-K₀) * hγN
    have : 0 < β * N * γ * K₀ := by
      have : (0 : ℝ) < N := by linarith
      positivity
    linarith
  set c := min ((1 - β) * Y) (Y - K₀) with hc
  have hc1 : γ * K₀ < c := lt_min hcstar (by nlinarith)
  have hc2 : c ≤ Y - K₀ := min_le_right _ _
  have hcY : c < Y := by linarith
  have hopt : (1 + κ) * c ≤ Y := by
    have : c ≤ (1 - β) * Y := min_le_left _ _
    have e : (1 + κ) * ((1 - β) * Y) = Y := by rw [hκ]; field_simp; ring
    nlinarith
  have hinc := commonPool_log_increase hκ0.le (by positivity) hc1 hcY hopt
  have hW : ∀ K', 0 < K' → β * W K' = κ * Real.log K' +
      β * (Real.log γ / (1 - β) + β * Real.log (β * A) / (1 - β) ^ 2) := by
    intro K' hK'
    simp only [W]
    rw [commonPool_tsum_log_geom hβ0.le hβ1 hγ0 (by positivity) hK', hκ]
    field_simp
    ring
  refine ⟨c, hc1, by linarith, ?_⟩
  rw [hW _ (by linarith), hW _ (by linarith)]
  linarith

end CommonPoolGame

end Acemoglu.DynamicGames
