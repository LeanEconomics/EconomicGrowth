/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
