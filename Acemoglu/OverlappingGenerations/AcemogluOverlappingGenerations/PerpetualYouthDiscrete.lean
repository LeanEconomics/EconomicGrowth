/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! # Discrete-time perpetual youth (Acemoglu §9.7)

Acemoglu, *Introduction to Modern Economic Growth*, §9.7, MS pp. 364–368, and Exercises 9.15,
9.21. Each period an individual dies with probability `ν ∈ (0, 1)`.

* (9.31): expected life `Σ_{s≥1} s(1−ν)^{s−1}ν = 1/ν` (`equation_9_31`, with the life-length
  probabilities summing to one, `youthDiscrete_life_probabilities`); Exercise 9.15
  (`exercise_9_15`).
* (9.33): zero profits of the annuity company, `−(1−ν)z(a) + νa = 0`, give `z(a) = νa/(1−ν)`
  (`equation_9_33`); substituting into (9.32) gives the flow budget (9.35)
  (`equation_9_35`).
* (9.36): the gross return `1 + r + ν/(1−ν)` times the effective discount factor `β(1−ν)` is
  `β[(1+r)(1−ν) + ν]` (`youthDiscrete_euler_factor`), which differs from `β(1+r)` by `βrν`
  (`youthDiscrete_factor_approx`). The Euler equation is proved as a
  necessary condition of optimality: a two-period variation is budget-feasible and changes the
  objective by two terms (`youthDiscrete_variation_budget`, `youthDiscrete_variation_objective`),
  hence `u′(c(t)) = β[(1 + r(t+2))(1−ν) + ν]u′(c(t+1))` (`equation_9_36`). **Correction:** with
  the budget (9.32)/(9.35) as printed (`a(t)` earns `1 + r(t+1)`), the return in (9.36) is the
  one earned on `a(t+1)`, `r(t+2)`, not `r(t+1)`; the printed form holds only if
  `r(t+1) = r(t+2)` (`equation_9_36_printed_iff`). For log utility, (9.37)
  `c(t+1)/c(t) = β[(1 + r(t+2))(1−ν) + ν]` (`equation_9_37`).
* (9.34): `L(t+1) = (1+n−ν)L(t)`, `L(0) = 1` gives `L(t) = (1+n−ν)ᵗ` (`equation_9_34`).
* Exercise 9.21: there are `n(1+n−ν)^{t−s}(1−ν)^{s−1}` individuals of age `s` at date `t`, for
  every `1 ≤ s ≤ t` (the book states `s ≤ t − 1`; `s = t` holds too) (`exercise_9_21`); these
  cohorts and the `(1−ν)ᵗ` survivors of the date-0 population add up to `L(t)`
  (`youthDiscrete_cohorts_sum`).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology

section ExpectedLife

/-- The life-length probabilities `(1−ν)^{s}ν` (life of length `s + 1`) sum to one. -/
theorem youthDiscrete_life_probabilities {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HasSum (fun s : ℕ => (1 - ν) ^ s * ν) 1 := by
  have h := (hasSum_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ν)
    (by linarith : 1 - ν < 1)).mul_right ν
  have e : (1 - (1 - ν))⁻¹ * ν = 1 := by
    rw [sub_sub_cancel]; field_simp
  rwa [e] at h

/-- Acemoglu, (9.31), MS p. 364: expected life `ν + 2(1−ν)ν + 3(1−ν)²ν + ⋯ = 1/ν` (finite),
indexing the life of length `s + 1` by `s`. -/
theorem equation_9_31 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HasSum (fun s : ℕ => ((s : ℝ) + 1) * ((1 - ν) ^ s * ν)) (1 / ν) := by
  have hr0 : (0 : ℝ) ≤ 1 - ν := by linarith
  have hr1 : 1 - ν < 1 := by linarith
  have hn : ‖(1 - ν : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have h := (h1.add h2).mul_right ν
  have e : ((1 - ν) / (1 - (1 - ν)) ^ 2 + (1 - (1 - ν))⁻¹) * ν = 1 / ν := by
    rw [sub_sub_cancel]; field_simp; ring
  rw [e] at h
  convert h using 1
  funext s
  ring

/-- Acemoglu, Exercise 9.15, MS p. 379: derive (9.31); the series converges and its sum is
`1/ν`. -/
theorem exercise_9_15 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    Summable (fun s : ℕ => ((s : ℝ) + 1) * ((1 - ν) ^ s * ν)) ∧
      ∑' s : ℕ, ((s : ℝ) + 1) * ((1 - ν) ^ s * ν) = 1 / ν :=
  ⟨(equation_9_31 hν0 hν1).summable, (equation_9_31 hν0 hν1).tsum_eq⟩

end ExpectedLife

section Annuities

/-- Acemoglu, (9.33), MS p. 366: the insurance company's profit `−(1−ν)z + νa` is zero iff
`z = νa/(1−ν)`. -/
theorem equation_9_33 {ν a z : ℝ} (hν1 : ν < 1) :
    -(1 - ν) * z + ν * a = 0 ↔ z = ν / (1 - ν) * a := by
  have h : (1 - ν) ≠ 0 := (sub_pos.2 hν1).ne'
  constructor
  · intro hz; field_simp; linarith
  · intro hz; rw [hz]; field_simp; ring

/-- Acemoglu, (9.35), MS p. 367: the flow budget (9.32)
`a(t+1) = (1 + r(t+1))a(t) − c(t) + w(t) + z(t)` with the annuity `z(t) = νa(t)/(1−ν)` is
`a(t+1) = (1 + r(t+1) + ν/(1−ν))a(t) − c(t) + w(t)`. -/
theorem equation_9_35 {ν r a a' c w : ℝ} :
    a' = (1 + r) * a - c + w + ν / (1 - ν) * a ↔ a' = (1 + r + ν / (1 - ν)) * a - c + w := by
  constructor <;> intro h <;> rw [h] <;> ring

/-- Acemoglu, MS p. 367: the gross return on saving `1 + r + ν/(1−ν)` times the effective
discount factor `β(1−ν)` is `β[(1+r)(1−ν) + ν]`. -/
theorem youthDiscrete_euler_factor {β ν r : ℝ} (hν1 : ν < 1) :
    β * (1 - ν) * (1 + r + ν / (1 - ν)) = β * ((1 + r) * (1 - ν) + ν) := by
  have h : (1 - ν) ≠ 0 := (sub_pos.2 hν1).ne'
  field_simp

/-- Acemoglu, MS p. 367: `(1+r)(1−ν) + ν = 1 + r − rν`, so it is close to `1 + r` when `r` and
`ν` are small (the error is the product `rν`). -/
theorem youthDiscrete_factor_approx (r ν : ℝ) : (1 + r) * (1 - ν) + ν - (1 + r) = -(r * ν) := by
  ring

end Annuities

section Euler

/-- The flow budget (9.35) for every date, with `G(t+1) = 1 + r(t+1) + ν/(1−ν)`. -/
def YouthDiscreteBudget (ν : ℝ) (r w a c : ℕ → ℝ) : Prop :=
  ∀ t, a (t + 1) = (1 + r (t + 1) + ν / (1 - ν)) * a t - c t + w t

/-- The individual's objective terms `(β(1−ν))ᵗ u(c(t))` (Acemoglu, MS p. 364). -/
noncomputable def youthDiscreteObjective (u : ℝ → ℝ) (β ν : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  (β * (1 - ν)) ^ t * u (c t)

/-- An optimal consumption plan: it satisfies the budget, has positive consumption and a
summable objective, and no plan with the same initial assets, eventually the same assets (so any
terminal or no-Ponzi condition is unaffected), positive consumption and a summable objective
does better. -/
def YouthDiscreteOptimal (u : ℝ → ℝ) (β ν : ℝ) (r w a c : ℕ → ℝ) : Prop :=
  YouthDiscreteBudget ν r w a c ∧ (∀ t, 0 < c t) ∧ Summable (youthDiscreteObjective u β ν c) ∧
    ∀ a' c' : ℕ → ℝ, YouthDiscreteBudget ν r w a' c' → a' 0 = a 0 → (∀ t, 0 < c' t) →
      (∃ T, ∀ t, T ≤ t → a' t = a t) → Summable (youthDiscreteObjective u β ν c') →
        ∑' t, youthDiscreteObjective u β ν c' t ≤ ∑' t, youthDiscreteObjective u β ν c t

/-- The two-period variation's assets: `a(t+1) + ε`. -/
def youthDiscreteVarA (a : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t + 1 then a (t + 1) + ε else a s

/-- The two-period variation's consumption: `c(t) − ε`, `c(t+1) + G(t+2)ε`. -/
noncomputable def youthDiscreteVarC (ν : ℝ) (r c : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t then c t - ε else
    if s = t + 1 then c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε else c s

/-- The variation satisfies the budget (9.35) at every date. -/
theorem youthDiscrete_variation_budget {ν ε : ℝ} {r w a c : ℕ → ℝ} (t : ℕ)
    (h : YouthDiscreteBudget ν r w a c) :
    YouthDiscreteBudget ν r w (youthDiscreteVarA a ε t) (youthDiscreteVarC ν r c ε t) := by
  intro s
  unfold youthDiscreteVarA youthDiscreteVarC
  by_cases h1 : s = t
  · subst h1
    simp only [show s ≠ s + 1 by omega, ↓reduceIte]
    rw [h s]; ring
  · by_cases h2 : s = t + 1
    · subst h2
      simp only [show t + 1 + 1 ≠ t + 1 by omega, h1, ↓reduceIte]
      rw [h (t + 1)]; ring
    · simp only [show s + 1 ≠ t + 1 by omega, h1, h2, ↓reduceIte]
      exact h s

/-- The variation changes the objective at dates `t` and `t + 1` only, by `(β(1−ν))ᵗ ψ(ε)`. -/
theorem youthDiscrete_variation_objective {u : ℝ → ℝ} {β ν ε : ℝ} {r c : ℕ → ℝ} (t : ℕ) :
    youthDiscreteObjective u β ν (youthDiscreteVarC ν r c ε t) =
      fun s => youthDiscreteObjective u β ν c s +
        ((if s = t then (β * (1 - ν)) ^ t * (u (c t - ε) - u (c t)) else 0) +
          if s = t + 1 then (β * (1 - ν)) ^ (t + 1) *
            (u (c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε) - u (c (t + 1))) else 0) := by
  funext s
  unfold youthDiscreteObjective youthDiscreteVarC
  by_cases h1 : s = t
  · subst h1
    simp only [show s ≠ s + 1 by omega, ↓reduceIte, add_zero]
    ring
  · by_cases h2 : s = t + 1
    · subst h2
      simp only [h1, ↓reduceIte, zero_add]
      ring
    · simp only [h1, h2, ↓reduceIte, add_zero]

/-- Acemoglu, (9.36), MS p. 367, as a necessary condition of optimality with the budget (9.35):
`u′(c(t)) = β[(1 + r(t+2))(1−ν) + ν]u′(c(t+1))`; the return is the one earned on `a(t+1)`. -/
theorem equation_9_36 {u up : ℝ → ℝ} {β ν : ℝ} {r w a c : ℕ → ℝ} (t : ℕ) (hβ : 0 < β)
    (hν1 : ν < 1) (hopt : YouthDiscreteOptimal u β ν r w a c)
    (hu1 : HasDerivAt u (up (c t)) (c t)) (hu2 : HasDerivAt u (up (c (t + 1))) (c (t + 1))) :
    up (c t) = β * ((1 + r (t + 2)) * (1 - ν) + ν) * up (c (t + 1)) := by
  obtain ⟨hbud, hpos, hsum, hmax⟩ := hopt
  set G := 1 + r (t + 2) + ν / (1 - ν) with hG
  set D := β * (1 - ν) with hD
  have hDpos : 0 < D := mul_pos hβ (sub_pos.2 hν1)
  set ψ : ℝ → ℝ := fun ε => u (c t - ε) - u (c t) + D * (u (c (t + 1) + G * ε) - u (c (t + 1)))
    with hψ
  have hc1 : HasDerivAt (fun ε : ℝ => c t - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c t)
  have hc2 : HasDerivAt (fun ε : ℝ => c (t + 1) + G * ε) G 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul G).const_add (c (t + 1))
  have hd1 := hu1.comp_of_eq 0 hc1 (by simp)
  have hd2 := hu2.comp_of_eq 0 hc2 (by simp)
  have hψd : HasDerivAt ψ (up (c t) * (-1) + D * (up (c (t + 1)) * G)) 0 :=
    (hd1.sub_const (u (c t))).add ((hd2.sub_const (u (c (t + 1)))).const_mul D)
  have hloc : IsLocalMax ψ 0 := by
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < c (t + 1) + G * ε :=
      hc2.continuousAt.eventually (lt_mem_nhds (by simpa using hpos (t + 1)))
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c t := eventually_lt_nhds (hpos t)
    filter_upwards [e1, e2] with ε h1 h2
    have hb' := youthDiscrete_variation_budget (ε := ε) t hbud
    have hp' : ∀ s, 0 < youthDiscreteVarC ν r c ε t s := by
      intro s
      unfold youthDiscreteVarC
      split_ifs
      · linarith
      · exact h1
      · exact hpos s
    have hev : ∃ T, ∀ s, T ≤ s → youthDiscreteVarA a ε t s = a s :=
      ⟨t + 2, fun s hs => by unfold youthDiscreteVarA; simp [show s ≠ t + 1 by omega]⟩
    have hW := youthDiscrete_variation_objective (u := u) (β := β) (ν := ν) (ε := ε) (r := r)
      (c := c) t
    have hs1 := (hasSum_ite_eq t ((β * (1 - ν)) ^ t * (u (c t - ε) - u (c t)))).summable
    have hs2 := (hasSum_ite_eq (t + 1) ((β * (1 - ν)) ^ (t + 1) *
      (u (c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε) - u (c (t + 1))))).summable
    have hsum' : Summable (youthDiscreteObjective u β ν (youthDiscreteVarC ν r c ε t)) := by
      rw [hW]; exact hsum.add (hs1.add hs2)
    have hle := hmax _ _ hb' (by simp [youthDiscreteVarA]) hp' hev hsum'
    rw [hW, hsum.tsum_add (hs1.add hs2), hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq] at hle
    have hpow : 0 < D ^ t := pow_pos hDpos t
    have e : (β * (1 - ν)) ^ t * (u (c t - ε) - u (c t)) + (β * (1 - ν)) ^ (t + 1) *
        (u (c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε) - u (c (t + 1))) = D ^ t * ψ ε := by
      rw [hψ, pow_succ]; ring
    have : D ^ t * ψ ε ≤ 0 := by linarith
    have hψ0 : ψ 0 = 0 := by simp [hψ]
    rw [hψ0]
    by_contra hc
    push Not at hc
    have := mul_pos hpow hc
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hψd
  have hfac := youthDiscrete_euler_factor (β := β) (r := r (t + 2)) hν1
  rw [← hfac]
  linarith

/-- **Correction** (Acemoglu, (9.36), MS p. 367): given the Euler equation of the budget (9.35)
(`equation_9_36`), the printed `u′(c(t)) = β[(1 + r(t+1))(1−ν) + ν]u′(c(t+1))` holds iff
`r(t+1) = r(t+2)`; it fails whenever the interest rate changes between `t+1` and `t+2`. -/
theorem equation_9_36_printed_iff {β ν rt1 rt2 u1 u2 : ℝ} (hβ : 0 < β) (hν1 : ν < 1)
    (hu2 : 0 < u2) (heul : u1 = β * ((1 + rt2) * (1 - ν) + ν) * u2) :
    u1 = β * ((1 + rt1) * (1 - ν) + ν) * u2 ↔ rt1 = rt2 := by
  rw [heul]
  constructor
  · intro h
    have h' : (β * u2) * ((1 + rt2) * (1 - ν) + ν) = (β * u2) * ((1 + rt1) * (1 - ν) + ν) := by
      linarith
    have := mul_left_cancel₀ (mul_pos hβ hu2).ne' h'
    have hν : (1 - ν) ≠ 0 := (sub_pos.2 hν1).ne'
    have : (rt2 - rt1) * (1 - ν) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hν
  · intro h; rw [h]

/-- Acemoglu, (9.37), MS p. 368: with `u = log` (`u′(c) = 1/c`), consumption grows at
`c(t+1)/c(t) = β[(1 + r(t+2))(1−ν) + ν]` (index as in `equation_9_36`), the same for every
cohort. -/
theorem equation_9_37 {β ν : ℝ} {r w a c : ℕ → ℝ} (t : ℕ) (hβ : 0 < β) (hν1 : ν < 1)
    (hopt : YouthDiscreteOptimal Real.log β ν r w a c) :
    c (t + 1) / c t = β * ((1 + r (t + 2)) * (1 - ν) + ν) := by
  have hpos := hopt.2.1
  have h := equation_9_36 (up := fun x => x⁻¹) t hβ hν1 hopt
    (Real.hasDerivAt_log (hpos t).ne') (Real.hasDerivAt_log (hpos (t + 1)).ne')
  have h1 := hpos t
  have h2 := hpos (t + 1)
  field_simp at h
  rw [div_eq_iff h1.ne']
  linarith

end Euler

section Demographics

/-- Acemoglu, (9.34), MS p. 366: `L(t+1) = (1+n−ν)L(t)` with `L(0) = 1` gives
`L(t) = (1+n−ν)ᵗ`. -/
theorem equation_9_34 {n ν : ℝ} {L : ℕ → ℝ} (h0 : L 0 = 1)
    (h : ∀ t, L (t + 1) = (1 + n - ν) * L t) (t : ℕ) : L t = (1 + n - ν) ^ t := by
  induction t with
  | zero => rw [h0, pow_zero]
  | succ t ih => rw [h, ih, pow_succ]; ring

/-- Acemoglu, Exercise 9.21, MS p. 379: with `nL(t)` newborns entering at age 1 at `t + 1`
and survival probability `1 − ν`, at date `t` there are `n(1+n−ν)^{t−s}(1−ν)^{s−1}` individuals
of age `s`, for every `1 ≤ s ≤ t`. -/
theorem exercise_9_21 {n ν : ℝ} {L : ℕ → ℝ} {N : ℕ → ℕ → ℝ} (hL : ∀ t, L t = (1 + n - ν) ^ t)
    (hbirth : ∀ t, N (t + 1) 1 = n * L t)
    (hsurv : ∀ t s, 1 ≤ s → N (t + 1) (s + 1) = (1 - ν) * N t s) :
    ∀ s t, 1 ≤ s → s ≤ t → N t s = n * (1 + n - ν) ^ (t - s) * (1 - ν) ^ (s - 1) := by
  intro s
  induction s with
  | zero => intro t h; omega
  | succ s ih =>
    intro t h1 h2
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      rw [hbirth, hL]
      simp
    · rw [hsurv t' s hs, ih t' hs (by omega)]
      have e1 : t' + 1 - (s + 1) = t' - s := by omega
      have e2 : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [e1, e2, pow_succ]
      ring

/-- Acemoglu, MS p. 366: the cohorts of ages `1, …, t` at date `t` together with the
`(1−ν)ᵗ` survivors of the date-0 population add up to `L(t) = (1+n−ν)ᵗ`:
`n Σ_{i<t} (1+n−ν)^i (1−ν)^{t−1−i} + (1−ν)ᵗ = (1+n−ν)ᵗ`. -/
theorem youthDiscrete_cohorts_sum (n ν : ℝ) (t : ℕ) :
    n * ∑ i ∈ Finset.range t, (1 + n - ν) ^ i * (1 - ν) ^ (t - 1 - i) + (1 - ν) ^ t =
      (1 + n - ν) ^ t := by
  have h := geom_sum₂_mul (1 + n - ν) (1 - ν) t
  have e : (1 + n - ν) - (1 - ν) = n := by ring
  rw [e] at h
  linarith [h, mul_comm n (∑ i ∈ Finset.range t, (1 + n - ν) ^ i * (1 - ν) ^ (t - 1 - i))]

end Demographics

end Acemoglu.OverlappingGenerations
