/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Redistribution exercises of §22.7 (Acemoglu, Exercises 22.31, 22.34, 22.35)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 22 exercises, MS pp. 1018–1020.

* Exercise 22.31(1) (one-period voting over a distortionary linear income tax, revenue
  `(τ − v(τ)) Ȳ` rebated lump sum): `exercise_22_31_concave` (utility concave in `τ` when `v`
  is convex: single-peaked preferences); `exercise_22_31_zero` (voters with income at least the
  mean want `τ = 0`); `exercise_22_31_pos` (with `v'(0) = 0`, voters below the mean want a
  positive tax); `exercise_22_31_mono` (ideal taxes fall with income).
* Exercise 22.34 (three income groups, mean–median gap): `redistribution_IsMPS` (mean
  preserving spread via the integrated distribution function, Rothschild–Stiglitz);
  `exercise_22_34_1` (a mean-preserving change that widens the gap but is not a mean
  preserving spread); `exercise_22_34_2` (a mean preserving spread that closes the gap).
* Exercise 22.35 (Alesina and Rodrik): `redistribution_factorPrices` (with `G = τ K̄` the
  marginal product of capital is `(1−α) A τ^α` and the wage `α A τ^α K̄`);
  `exercise_22_35_1` (log-utility consumption rule, budget, Euler equation, growth factor
  `β R(τ)`, positive growth iff `A` large, human wealth `ω K̄/(1−β)`); `exercise_22_35_2`
  (`K_i(t) = θ_i K̄(t)`); `exercise_22_35_3` (lifetime utility; preferred tax maximises
  `J_θ(τ) = ln(θ R + ω/(1−β)) + (β/(1−β)) ln R`); `exercise_22_35_4` (strict concavity of `J_θ`
  — single-peakedness — and the most preferred tax falls with the capital share `θ`; it is never
  below the growth-maximising tax, so a lower median share lowers growth).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter Topology

section Exercise31

/-- The voter's utility in Exercise 22.31(1): `(1 − τ) y + (τ − v(τ)) Ȳ`. -/
noncomputable def redistribution_W (v : ℝ → ℝ) (Ybar y τ : ℝ) : ℝ := (1 - τ) * y + (τ - v τ) * Ybar

/-- Exercise 22.31(1), MS p. 1018: with `v` convex and `Ȳ ≥ 0` the utility is concave in `τ`,
so preferences over `τ ∈ [0, 1]` are single-peaked (quasi-concave). -/
theorem exercise_22_31_concave {v : ℝ → ℝ} {Ybar y : ℝ} (hv : ConvexOn ℝ (Icc 0 1) v)
    (hY : 0 ≤ Ybar) : ConcaveOn ℝ (Icc 0 1) (redistribution_W v Ybar y) := by
  have h1 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun τ => (1 - τ) * y + τ * Ybar) := by
    have : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun τ => y + τ * (Ybar - y)) :=
      (LinearMap.mulRight ℝ (Ybar - y)).concaveOn (convex_Icc 0 1) |>.add_const y |>.congr
        (fun x _ => by simp [add_comm])
    exact this.congr fun x _ => by ring
  have h2 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun τ => -(v τ * Ybar)) := by
    have := (hv.smul hY).neg
    exact this.congr fun x _ => by simp [smul_eq_mul, mul_comm]
  exact (h1.add h2).congr fun x _ => by simp [redistribution_W]; ring

/-- Exercise 22.31(1): with `v ≥ 0` on `[0, 1]` (as `v(0) = 0` and `v` increasing), a voter
whose income is at least the mean prefers `τ = 0`. -/
theorem exercise_22_31_zero {v : ℝ → ℝ} {Ybar y : ℝ} (hv0 : v 0 = 0)
    (hvnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ v τ) (hY : 0 ≤ Ybar) (hy : Ybar ≤ y) :
    ∀ τ ∈ Icc (0 : ℝ) 1, redistribution_W v Ybar y τ ≤ redistribution_W v Ybar y 0 := by
  intro τ hτ
  unfold redistribution_W
  rw [hv0]
  have := hvnn τ hτ
  nlinarith [mul_nonneg this hY, mul_nonneg hτ.1 (sub_nonneg.2 hy)]

/-- Exercise 22.31(1): if `v(τ)/τ → 0` as `τ ↓ 0` (that is `v(0) = v'(0) = 0`), a voter with
income below the mean `Ȳ > 0` strictly prefers some positive tax to `τ = 0`. -/
theorem exercise_22_31_pos {v : ℝ → ℝ} {Ybar y : ℝ} (hv0 : v 0 = 0)
    (hlim : Tendsto (fun τ => v τ / τ) (𝓝[>] 0) (𝓝 0)) (hY : 0 < Ybar) (hy : y < Ybar) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, redistribution_W v Ybar y 0 < redistribution_W v Ybar y τ := by
  have hε : 0 < (Ybar - y) / Ybar := div_pos (by linarith) hY
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), v τ / τ < (Ybar - y) / Ybar ∧ τ ∈ Ioo (0 : ℝ) 1 :=
    (hlim.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨τ, h1, h2⟩ := hev.exists
  refine ⟨τ, h2, ?_⟩
  unfold redistribution_W
  rw [hv0]
  have hτ := h2.1
  rw [div_lt_div_iff₀ hτ hY] at h1
  nlinarith

/-- Exercise 22.31(1): ideal taxes are decreasing in income (decreasing differences in
`(τ, y)`): if `y₁ < y₂` and `τ_j` is an ideal tax of the voter with income `y_j`, then
`τ₂ ≤ τ₁`. -/
theorem exercise_22_31_mono {v : ℝ → ℝ} {Ybar y₁ y₂ τ₁ τ₂ : ℝ} (hy : y₁ < y₂)
    (h₁ : ∀ τ ∈ Icc (0 : ℝ) 1, redistribution_W v Ybar y₁ τ ≤ redistribution_W v Ybar y₁ τ₁)
    (h₂ : ∀ τ ∈ Icc (0 : ℝ) 1, redistribution_W v Ybar y₂ τ ≤ redistribution_W v Ybar y₂ τ₂)
    (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Icc (0 : ℝ) 1) : τ₂ ≤ τ₁ := by
  by_contra h
  push Not at h
  have a := h₁ τ₂ hτ₂
  have b := h₂ τ₁ hτ₁
  unfold redistribution_W at a b
  nlinarith

end Exercise31

section Exercise34

/-- Mean income with group shares `θ_p`, `θ_m`, `1 − θ_p − θ_m`. -/
def redistribution_mean (θp θm yp ym yr : ℝ) : ℝ := θp * yp + θm * ym + (1 - θp - θm) * yr

/-- The integrated distribution function `S(t) = E max(t − y, 0)`. -/
noncomputable def redistribution_S (θp θm yp ym yr t : ℝ) : ℝ :=
  θp * max (t - yp) 0 + θm * max (t - ym) 0 + (1 - θp - θm) * max (t - yr) 0

/-- `(yp', ym', yr')` is a mean preserving spread of `(yp, ym, yr)` (same shares): equal means
and a pointwise larger integrated distribution function (Rothschild–Stiglitz). -/
def redistribution_IsMPS (θp θm yp ym yr yp' ym' yr' : ℝ) : Prop :=
  redistribution_mean θp θm yp ym yr = redistribution_mean θp θm yp' ym' yr' ∧
    ∀ t, redistribution_S θp θm yp ym yr t ≤ redistribution_S θp θm yp' ym' yr' t

/-- Acemoglu, Exercise 22.34(1), MS p. 1019: equal thirds with incomes `(1, 2, 6)` (median
`2`, mean `3`). Moving to `(8/5, 9/5, 28/5)` keeps the mean, widens the mean–median gap from
`1` to `6/5`, and is not a mean preserving spread. -/
theorem exercise_22_34_1 :
    redistribution_mean (1 / 3) (1 / 3) 1 2 6 = redistribution_mean (1 / 3) (1 / 3) (8 / 5) (9 / 5)
      (28 / 5) ∧
    redistribution_mean (1 / 3) (1 / 3) 1 2 6 - 2 <
      redistribution_mean (1 / 3) (1 / 3) (8 / 5) (9 / 5) (28 / 5) - 9 / 5 ∧
    ¬ redistribution_IsMPS (1 / 3) (1 / 3) 1 2 6 (8 / 5) (9 / 5) (28 / 5) := by
  refine ⟨by unfold redistribution_mean; norm_num, by unfold redistribution_mean; norm_num, ?_⟩
  rintro ⟨-, h⟩
  have := h (8 / 5)
  unfold redistribution_S at this
  norm_num at this

/-- Acemoglu, Exercise 22.34(2), MS p. 1019: from `(1, 2, 6)`, lowering the poor's income to `0`
and raising the middle class's to `3` (holding the rich at `6`) is a mean preserving spread
that closes the mean–median gap (from `1` to `0`). -/
theorem exercise_22_34_2 :
    redistribution_IsMPS (1 / 3) (1 / 3) 1 2 6 0 3 6 ∧
    redistribution_mean (1 / 3) (1 / 3) 0 3 6 - 3 < redistribution_mean (1 / 3) (1 / 3) 1 2 6 - 2
    := by
  refine ⟨⟨by unfold redistribution_mean; norm_num, fun t => ?_⟩,
    by unfold redistribution_mean; norm_num⟩
  unfold redistribution_S
  simp only [max_def]
  split_ifs <;> linarith

end Exercise34

section Exercise35

variable {α A β τ : ℝ}

/-- The gross return on capital net of the tax, `R(τ) = 1 + (1−α) A τ^α − τ`. -/
noncomputable def redistribution_R (α A τ : ℝ) : ℝ := 1 + (1 - α) * A * τ ^ α - τ

/-- The wage per unit of average capital, `ω(τ) = α A τ^α`. -/
noncomputable def redistribution_ω (α A τ : ℝ) : ℝ := α * A * τ ^ α

/-- Exercise 22.35, MS p. 1020: with `Y_i = A K_i^{1−α} G^α L_i^α`, `G = τ K̄` and the common
capital–labour ratio `K̄`, the marginal product of capital is `(1−α) A τ^α` and the wage is
`α A τ^α K̄`: an AK structure in which the tax rate sets the return. -/
theorem redistribution_factorPrices {K : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) :
    (1 - α) * A * K ^ (-α) * (τ * K) ^ α = (1 - α) * A * τ ^ α ∧
      α * A * K ^ (1 - α) * (τ * K) ^ α = redistribution_ω α A τ * K := by
  rw [Real.mul_rpow hτ hK.le]
  have e1 : K ^ (-α) * K ^ α = 1 := by rw [← Real.rpow_add hK]; simp
  have e2 : K ^ (1 - α) * K ^ α = K := by rw [← Real.rpow_add hK]; simp
  unfold redistribution_ω
  constructor
  · calc (1 - α) * A * K ^ (-α) * (τ ^ α * K ^ α) = (1 - α) * A * τ ^ α * (K ^ (-α) * K ^ α)
          := by ring
      _ = _ := by rw [e1, mul_one]
  · calc α * A * K ^ (1 - α) * (τ ^ α * K ^ α) = α * A * τ ^ α * (K ^ (1 - α) * K ^ α) := by ring
      _ = _ := by rw [e2]

/-- Average capital on the balanced growth path. -/
noncomputable def redistribution_Kbar (β R K0 : ℝ) (t : ℕ) : ℝ := K0 * (β * R) ^ t

/-- Consumption of an individual with capital `k` when average capital is `K̄`:
`c = (1 − β) (R k + ω K̄/(1−β))`, a fraction `1 − β` of total (financial plus human) wealth. -/
noncomputable def redistribution_c (β R ω k Kb : ℝ) : ℝ := (1 - β) * (R * k + ω * Kb / (1 - β))

/-- Exercise 22.35(1), MS p. 1020: with log utility and a constant tax, (a) human wealth, the
value of current and future wages `ω K̄(t+s)` discounted at `R`, is `ω K̄(t)/(1−β)` when `K̄`
grows at the factor `β R`; (b) the consumption rule `c = (1−β)(R k + ω K̄/(1−β))` implies
`k(t+1) = β R k(t)` for every individual, whatever their capital, (c) satisfies the Euler
equation `c(t+1) = β R c(t)`; (d) aggregate capital grows at the factor `β R(τ)`, independent
of the distribution; (e) growth is positive (`β R > 1`) iff
`A > (1/β − 1 + τ)/((1−α) τ^α)`. -/
theorem exercise_22_35_1 {ω K0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hα1 : α < 1) (hτ : 0 < τ)
    (hR : 0 < redistribution_R α A τ) :
    (∀ t : ℕ, HasSum (fun s : ℕ => ω * redistribution_Kbar β (redistribution_R α A τ) K0 (t + s) /
      redistribution_R α A τ ^ s) (ω * redistribution_Kbar β (redistribution_R α A τ) K0 t /
        (1 - β))) ∧
    (∀ k Kb R', R' = redistribution_R α A τ →
      R' * k + ω * Kb - redistribution_c β R' ω k Kb = β * R' * k) ∧
    (∀ θ : ℝ, ∀ t : ℕ, redistribution_c β (redistribution_R α A τ) ω
        (θ * redistribution_Kbar β (redistribution_R α A τ) K0 (t + 1))
        (redistribution_Kbar β (redistribution_R α A τ) K0 (t + 1)) =
      β * redistribution_R α A τ * redistribution_c β (redistribution_R α A τ) ω
        (θ * redistribution_Kbar β (redistribution_R α A τ) K0 t)
        (redistribution_Kbar β (redistribution_R α A τ) K0 t)) ∧
    (∀ t : ℕ, redistribution_Kbar β (redistribution_R α A τ) K0 (t + 1) =
      β * redistribution_R α A τ * redistribution_Kbar β (redistribution_R α A τ) K0 t) ∧
    (1 < β * redistribution_R α A τ ↔ (1 / β - 1 + τ) / ((1 - α) * τ ^ α) < A) := by
  set R := redistribution_R α A τ with hRdef
  have hβ' : 0 < 1 - β := by linarith
  refine ⟨fun t => ?_, fun k Kb R' hR' => ?_, fun θ t => ?_, fun t => ?_, ?_⟩
  · have hg := hasSum_geometric_of_lt_one hβ0.le hβ1
    have := hg.mul_left (ω * K0 * (β * R) ^ t)
    convert this using 1
    · funext s
      unfold redistribution_Kbar
      rw [pow_add, mul_pow]
      field_simp
      ring
    · unfold redistribution_Kbar; field_simp
  · subst hR'; unfold redistribution_c; field_simp; ring
  · unfold redistribution_c redistribution_Kbar; rw [pow_succ]; field_simp
  · unfold redistribution_Kbar; rw [pow_succ]; ring
  · have hα' : 0 < 1 - α := by linarith
    have hp : 0 < (1 - α) * τ ^ α := by positivity
    rw [div_lt_iff₀ hp]
    simp only [hRdef, redistribution_R]
    constructor
    · intro h
      have : 1 / β < 1 + (1 - α) * A * τ ^ α - τ := by
        rw [div_lt_iff₀ hβ0]; linarith
      nlinarith
    · intro h
      have : 1 / β < 1 + (1 - α) * A * τ ^ α - τ := by nlinarith
      rw [div_lt_iff₀ hβ0] at this; linarith

/-- Exercise 22.35(2), MS p. 1020: an individual who starts with `K_i(0) = θ_i K̄(0)` and follows
the consumption rule keeps `K_i(t) = θ_i K̄(t)` for all `t`. -/
theorem exercise_22_35_2 {θ ω K0 R : ℝ} (hβ1 : β < 1) (k : ℕ → ℝ) (hk0 : k 0 = θ * K0)
    (hk : ∀ t, k (t + 1) = R * k t + ω * redistribution_Kbar β R K0 t -
      redistribution_c β R ω (k t) (redistribution_Kbar β R K0 t)) :
    ∀ t, k t = θ * redistribution_Kbar β R K0 t := by
  have hβ' : (1 - β) ≠ 0 := by linarith
  intro t
  induction t with
  | zero => simp [redistribution_Kbar, hk0]
  | succ n ih =>
    rw [hk n, ih]
    unfold redistribution_c redistribution_Kbar
    rw [pow_succ]; field_simp; ring

/-- The objective `J_θ(τ) = ln(θ R(τ) + ω(τ)/(1−β)) + (β/(1−β)) ln R(τ)` whose maximiser is the
most preferred constant tax of an individual with capital share `θ`. -/
noncomputable def redistribution_J (α A β θ τ : ℝ) : ℝ :=
  Real.log (θ * redistribution_R α A τ + redistribution_ω α A τ / (1 - β)) +
    β / (1 - β) * Real.log (redistribution_R α A τ)

/-- Exercise 22.35(3), MS p. 1020: with `K̄(0) = K₀ > 0`, an individual with share `θ` has
consumption `c(t) = (1−β) K₀ (θ R + ω/(1−β)) (β R)^t` and lifetime utility
`Σ β^t ln c(t) = [ln((1−β) K₀) + J_θ(τ) − (β/(1−β)) ln R]/(1−β) + β ln(β R)/(1−β)²`,
which up to terms independent of `τ` is `J_θ(τ)/(1−β) + β ln β/(1−β)²`; the most preferred
tax maximises `J_θ`. -/
theorem exercise_22_35_3 {θ K0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK0 : 0 < K0)
    (hR : 0 < redistribution_R α A τ)
    (hW : 0 < θ * redistribution_R α A τ + redistribution_ω α A τ / (1 - β)) :
    HasSum (fun t : ℕ => β ^ t * Real.log (redistribution_c β (redistribution_R α A τ)
      (redistribution_ω α A τ) (θ * redistribution_Kbar β (redistribution_R α A τ) K0 t)
      (redistribution_Kbar β (redistribution_R α A τ) K0 t)))
      ((Real.log ((1 - β) * K0) + redistribution_J α A β θ τ) / (1 - β) +
        β * Real.log β / (1 - β) ^ 2) := by
  set R := redistribution_R α A τ
  set ω := redistribution_ω α A τ
  have hβ' : 0 < 1 - β := by linarith
  set C := (1 - β) * K0 * (θ * R + ω / (1 - β)) with hC
  have hCpos : 0 < C := by positivity
  have hc : ∀ t : ℕ, redistribution_c β R ω (θ * redistribution_Kbar β R K0 t)
      (redistribution_Kbar β R K0 t) = C * (β * R) ^ t := by
    intro t; unfold redistribution_c redistribution_Kbar; rw [hC]; field_simp
  have hlog : ∀ t : ℕ, β ^ t * Real.log (C * (β * R) ^ t) =
      Real.log C * β ^ t + Real.log (β * R) * ((t : ℝ) * β ^ t) := by
    intro t
    rw [Real.log_mul hCpos.ne' (by positivity), Real.log_pow]; ring
  simp only [hc, hlog]
  have h1 := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left (Real.log C)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_pos hβ0]; exact hβ1)).mul_left (Real.log (β * R))
  convert h1.add h2 using 1
  rw [hC, Real.log_mul (by positivity) hW.ne', Real.log_mul hβ0.ne' hR.ne']
  unfold redistribution_J
  field_simp
  ring

/-- `log ∘ g` is strictly concave when `g` is strictly concave and positive. -/
theorem redistribution_log_strictConcave {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ s g)
    (hpos : ∀ x ∈ s, 0 < g x) : StrictConcaveOn ℝ s (fun x => Real.log (g x)) := by
  refine ⟨hg.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 (hpos x hx)) (mem_Ioi.2 (hpos y hy))
    ha.le hb.le hab
  have h2 := hg.2 hx hy hxy ha hb hab
  have hpos' : 0 < a • g x + b • g y := by
    simp only [smul_eq_mul]; have := hpos x hx; have := hpos y hy; positivity
  have h3 := Real.log_lt_log hpos' h2
  simp only [smul_eq_mul] at h1 h3 ⊢
  linarith

/-- `R` is positive on `[0, 1]`. -/
theorem redistribution_R_pos (hα1 : α < 1) (hA : 0 < A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < redistribution_R α A t := by
  unfold redistribution_R
  have hα' : 0 < 1 - α := by linarith
  rcases lt_or_eq_of_le ht.2 with h | h
  · have : 0 ≤ (1 - α) * A * t ^ α := by have := Real.rpow_nonneg ht.1 α; positivity
    linarith
  · subst h
    simp only [one_rpow, mul_one, add_sub_cancel_left]
    positivity

/-- A positive multiple of `τ^α` plus an affine function is strictly concave on `[0, 1]`. -/
theorem redistribution_affine_rpow_strictConcave (hα : 0 < α) (hα1 : α < 1) {c a b : ℝ}
    (hc : 0 < c) : StrictConcaveOn ℝ (Icc 0 1) (fun t => a + b * t + c * t ^ α) := by
  have h1 : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => t ^ α) :=
    (Real.strictConcaveOn_rpow hα hα1).subset Icc_subset_Ici_self (convex_Icc 0 1)
  have h2 : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => c * t ^ α) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h1.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    nlinarith [mul_lt_mul_of_pos_left this hc]
  have h3 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => a + b * t) :=
    ((LinearMap.mulRight ℝ b).concaveOn (convex_Icc 0 1)).add_const a |>.congr
      (fun x _ => by simp [add_comm, mul_comm])
  exact (h2.add_concaveOn h3).congr fun x _ => by simp; ring

/-- `ω/R` is strictly increasing on `(0, 1]`: `ω/R = α A/(τ^{−α}(1−τ) + (1−α) A)`. -/
theorem redistribution_ratio_strictMono (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) :
    StrictMonoOn (fun t => redistribution_ω α A t / redistribution_R α A t) (Ioc 0 1) := by
  have hα' : 0 < 1 - α := by linarith
  intro x hx y hy hxy
  have hRx := redistribution_R_pos hα1 hA ⟨hx.1.le, hx.2⟩
  have hRy := redistribution_R_pos hα1 hA ⟨hy.1.le, hy.2⟩
  simp only
  rw [div_lt_div_iff₀ hRx hRy]
  unfold redistribution_ω redistribution_R
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
  have hya : 0 < y ^ α := Real.rpow_pos_of_pos hy.1 α
  have hmono : x ^ α < y ^ α := Real.rpow_lt_rpow hx.1.le hxy hα
  -- `x^α (1 − y) < y^α (1 − x)`
  have key : x ^ α * (1 - y) < y ^ α * (1 - x) := by
    have h1 : x ^ α * (1 - y) ≤ x ^ α * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith) hxa.le
    have h2 : x ^ α * (1 - x) < y ^ α * (1 - x) ∨ x = 1 := by
      rcases lt_or_eq_of_le hx.2 with h | h
      · left; exact mul_lt_mul_of_pos_right hmono (by linarith)
      · right; exact h
    rcases h2 with h2 | h2
    · linarith
    · exfalso; linarith [hy.2]
  have hαA : 0 < α * A := mul_pos hα hA
  nlinarith [mul_lt_mul_of_pos_left key hαA]

/-- Acemoglu, Exercise 22.35(4), MS p. 1020: for `α, β ∈ (0, 1)`, `A > 0` and capital share
`θ > 0`: (1) `J_θ` is strictly concave on `[0, 1]`, so preferences over the constant tax are
single-peaked; (2) if `0 ≤ θ₁ < θ₂` and `τ_j ∈ (0, 1]` maximises `J_{θ_j}` on `[0, 1]`, then
`τ₂ ≤ τ₁`: the lower the capital share, the higher the preferred tax (so the median voter's
tax rises as the median share falls); (3) every maximiser of `J_θ` lies weakly above any
growth-maximising tax `τ_g` (maximiser of `R`), and on `[τ_g, 1]` the growth factor `β R` is
non-increasing in `τ`: a lower median share lowers growth. -/
theorem exercise_22_35_4 (hα : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) :
    (∀ θ, 0 < θ → StrictConcaveOn ℝ (Icc 0 1) (redistribution_J α A β θ)) ∧
    (∀ θ₁ θ₂ τ₁ τ₂, 0 ≤ θ₁ → θ₁ < θ₂ → τ₁ ∈ Ioc (0 : ℝ) 1 → τ₂ ∈ Ioc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_J α A β θ₁ t ≤ redistribution_J α A β θ₁ τ₁) →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_J α A β θ₂ t ≤ redistribution_J α A β θ₂ τ₂) →
      τ₂ ≤ τ₁) ∧
    (∀ θ τg τs, 0 ≤ θ → τg ∈ Ioc (0 : ℝ) 1 → τs ∈ Ioc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_R α A t ≤ redistribution_R α A τg) →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_J α A β θ t ≤ redistribution_J α A β θ τs) →
      τg ≤ τs) ∧
    (∀ τg t₁ t₂, τg ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_R α A t ≤ redistribution_R α A τg) →
      τg ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
      β * redistribution_R α A t₂ ≤ β * redistribution_R α A t₁) := by
  have hα' : 0 < 1 - α := by linarith
  have hβ' : 0 < 1 - β := by linarith
  have hb : 0 ≤ β / (1 - β) := by positivity
  -- `R` strictly concave on `[0, 1]`
  have hRc : StrictConcaveOn ℝ (Icc 0 1) (redistribution_R α A) := by
    have := redistribution_affine_rpow_strictConcave hα hα1 (a := 1) (b := -1)
      (mul_pos hα' hA)
    exact this.congr fun x _ => by simp [redistribution_R]; ring
  have hRpos := fun t (ht : t ∈ Icc (0 : ℝ) 1) => redistribution_R_pos hα1 hA ht
  -- `J = (1 + b) ln R + ln(θ + ω̃/R)` on `(0, 1]`
  have hJsplit : ∀ θ t, 0 ≤ θ → t ∈ Ioc (0 : ℝ) 1 → redistribution_J α A β θ t =
      (1 + β / (1 - β)) * Real.log (redistribution_R α A t) +
        Real.log (θ + redistribution_ω α A t / redistribution_R α A t / (1 - β)) := by
    intro θ t hθ ht
    have hR := hRpos t ⟨ht.1.le, ht.2⟩
    have hω : 0 < redistribution_ω α A t := by
      unfold redistribution_ω; have := Real.rpow_pos_of_pos ht.1 α; positivity
    unfold redistribution_J
    have : θ * redistribution_R α A t + redistribution_ω α A t / (1 - β) =
        redistribution_R α A t * (θ + redistribution_ω α A t / redistribution_R α A t / (1 - β))
        := by field_simp
    rw [this, Real.log_mul hR.ne' (by positivity)]
    ring
  refine ⟨fun θ hθ => ?_, fun θ₁ θ₂ τ₁ τ₂ hθ₁0 hθ h₁ h₂ hm₁ hm₂ => ?_,
    fun θ τg τs hθ hg hs hRmax hJmax => ?_, fun τg t₁ t₂ hg hRmax h1 h2 h3 => ?_⟩
  · -- (1) strict concavity
    have hg1 : StrictConcaveOn ℝ (Icc 0 1) (fun t => θ * redistribution_R α A t +
        redistribution_ω α A t / (1 - β)) := by
      have := redistribution_affine_rpow_strictConcave hα hα1 (a := θ) (b := -θ)
        (c := (θ * (1 - α) + α / (1 - β)) * A) (by positivity)
      exact this.congr fun x _ => by simp [redistribution_R, redistribution_ω]; ring
    have hpos1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < θ * redistribution_R α A t +
        redistribution_ω α A t / (1 - β) := by
      intro t ht
      have := hRpos t ht
      have : 0 ≤ redistribution_ω α A t := by
        unfold redistribution_ω; have := Real.rpow_nonneg ht.1 α; positivity
      positivity
    have hL1 := redistribution_log_strictConcave hg1 hpos1
    have hL2 := ((redistribution_log_strictConcave hRc hRpos).concaveOn).smul hb
    exact (hL1.add_concaveOn hL2).congr fun x _ => by simp [redistribution_J, smul_eq_mul]
  · -- (2) decreasing differences in `(τ, θ)`
    by_contra h
    push Not at h
    have hθ₂0 : 0 ≤ θ₂ := hθ₁0.trans hθ.le
    have a := hm₁ τ₂ ⟨h₂.1.le, h₂.2⟩
    have b := hm₂ τ₁ ⟨h₁.1.le, h₁.2⟩
    rw [hJsplit θ₁ τ₂ hθ₁0 h₂, hJsplit θ₁ τ₁ hθ₁0 h₁] at a
    rw [hJsplit θ₂ τ₁ hθ₂0 h₁, hJsplit θ₂ τ₂ hθ₂0 h₂] at b
    set x₁ := redistribution_ω α A τ₁ / redistribution_R α A τ₁ / (1 - β)
    set x₂ := redistribution_ω α A τ₂ / redistribution_R α A τ₂ / (1 - β)
    have hx : x₁ < x₂ :=
      div_lt_div_of_pos_right (redistribution_ratio_strictMono hα hα1 hA h₁ h₂ h) hβ'
    have hx1 : 0 < x₁ := by
      have := hRpos τ₁ ⟨h₁.1.le, h₁.2⟩
      have : 0 < redistribution_ω α A τ₁ := by
        unfold redistribution_ω; have := Real.rpow_pos_of_pos h₁.1 α; positivity
      positivity
    have key : Real.log (θ₂ + x₂) - Real.log (θ₂ + x₁) <
        Real.log (θ₁ + x₂) - Real.log (θ₁ + x₁) := by
      have p1 : 0 < θ₁ + x₁ := by linarith
      have p2 : 0 < θ₂ + x₁ := by linarith
      have p3 : 0 < θ₁ + x₂ := by linarith
      have p4 : 0 < θ₂ + x₂ := by linarith
      rw [← Real.log_div p4.ne' p2.ne', ← Real.log_div p3.ne' p1.ne']
      apply Real.log_lt_log (div_pos p4 p2)
      rw [div_lt_div_iff₀ p2 p1]
      nlinarith [mul_pos (sub_pos.2 hθ) (sub_pos.2 hx)]
    linarith
  · -- (3) never below the growth-maximising tax
    by_contra h
    push Not at h
    have hRle : redistribution_R α A τs ≤ redistribution_R α A τg := hRmax τs ⟨hs.1.le, hs.2⟩
    have hrat := redistribution_ratio_strictMono hα hα1 hA hs hg h
    have hJ := hJmax τg ⟨hg.1.le, hg.2⟩
    rw [hJsplit θ τg hθ hg, hJsplit θ τs hθ hs] at hJ
    have hRs := hRpos τs ⟨hs.1.le, hs.2⟩
    have hωs : 0 < redistribution_ω α A τs := by
      unfold redistribution_ω; have := Real.rpow_pos_of_pos hs.1 α; positivity
    have l1 : Real.log (redistribution_R α A τs) ≤ Real.log (redistribution_R α A τg) :=
      Real.log_le_log hRs hRle
    have l2 : Real.log (θ + redistribution_ω α A τs / redistribution_R α A τs / (1 - β)) <
        Real.log (θ + redistribution_ω α A τg / redistribution_R α A τg / (1 - β)) := by
      apply Real.log_lt_log (by positivity)
      have := div_lt_div_of_pos_right hrat hβ'
      linarith
    have : 0 ≤ 1 + β / (1 - β) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 this]
  · -- (4) `R` is non-increasing to the right of its maximiser (concavity)
    have ht1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hg.1.trans h1, h2.trans h3⟩
    have ht2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨hg.1.trans (h1.trans h2), h3⟩
    rcases eq_or_lt_of_le h2 with h | h
    · rw [h]
    rcases eq_or_lt_of_le h1 with h' | h'
    · subst h'; exact mul_le_mul_of_nonneg_left (hRmax t₂ ht2) hβ0.le
    -- `t₁` is a convex combination of `τg` and `t₂`
    set a := (t₂ - t₁) / (t₂ - τg)
    set b := (t₁ - τg) / (t₂ - τg)
    have hd : 0 < t₂ - τg := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
    have hb' : 0 ≤ b := div_nonneg (by linarith) hd.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hmix : a • τg + b • t₂ = t₁ := by
      simp only [a, b, smul_eq_mul]; field_simp; ring
    have := hRc.concaveOn.2 hg ht2 ha hb' hab
    rw [hmix] at this
    simp only [smul_eq_mul] at this
    have hle := hRmax t₂ ht2
    apply mul_le_mul_of_nonneg_left _ hβ0.le
    have hb'' : b = 1 - a := by linarith
    rw [hb''] at this
    nlinarith [mul_nonneg ha (sub_nonneg.2 hle)]

end Exercise35

end Acemoglu.PoliticalEconomy
