/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.AZEfficiency

/-! # Acemoglu Ch. 17.6: Exercises 17.22 and 17.30, and Proposition 17.13

Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 687–688, 693–695.

* `exercise_17_22_i`: for given savings, expected next-period capital is at most `Q s`, the
  capital under full diversification (all savings in risky sectors, all sectors open); it is
  strictly lower whenever some savings are held in the safe asset.
* `exercise_17_22_leontief_limit`: in the extreme-risk-aversion (min-utility) limit, where
  equilibrium requires `c₁ = c₂ = α K'^α`, the economy with only the safe technology `q` ends
  with *less* capital than the fully diversified one (`w = K'/q + α K'^α` versus
  `w = K'/Q + α K'^α`). The counterexample asked for in the hint is not constructed (see the
  notes).
* `exercise_17_30_1`: Bertrand competition between intermediaries forces the share price of every
  active project to `1`.
* `azEx_expectedUtility`, `azEx_expectedUtility_swap`, `exercise_17_30_2`: with `N` projects
  paying `Q` independently with probability `pr ∈ (0, 1)` and strictly concave `v`, any optimal
  portfolio invests equally in all projects.
* `proposition_17_13_complex_security`: what the text defines of §17.6.5 — a coalition offering
  a complex security paying `q X' + Q I'(j)` in state `j` can make every saver better off than in
  equilibrium. The intermediation game of Proposition 17.13 is not defined in the text and is
  not formalised.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Finset

section AZExercises

/-- Acemoglu, Exercise 17.22, first step of the hint, MS p. 694: for given savings `s`, a
portfolio with safe holding `X ≥ 0` and risky holding `I ≥ 0` in each of `n ∈ [0, 1]` open
sectors (`X + n I ≤ s`) produces expected capital `n (q X + Q I) + (1 − n) q X ≤ Q s`, the
capital under full diversification; the inequality is strict if `X > 0`. -/
theorem exercise_17_22_i {q Q n s X I : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hX : 0 ≤ X) (hbud : X + n * I ≤ s) :
    n * (q * X + Q * I) + (1 - n) * (q * X) ≤ Q * s ∧
      (0 < X → n * (q * X + Q * I) + (1 - n) * (q * X) < Q * s) := by
  have hQ : 0 < Q := by linarith
  have e : n * (q * X + Q * I) + (1 - n) * (q * X) = q * X + Q * (n * I) := by ring
  rw [e]
  have h1 : Q * (X + n * I) ≤ Q * s := mul_le_mul_of_nonneg_left hbud hQ.le
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hqQ.le hX], fun hXp => ?_⟩
  nlinarith [mul_lt_mul_of_pos_right hqQ hXp]

/-- Acemoglu, Exercise 17.22, MS p. 694, extreme risk aversion: in the min-utility limit the
equilibrium conditions are `w = K'/ρ + α K'^α` (consumption equalised, `c₂ = α K'^α`), with
`ρ = Q` under full diversification and `ρ = q` when only the safe technology is held (extremely
risk-averse households hold no risky asset when `n < 1`). Then the limited-diversification
economy accumulates strictly less capital. -/
theorem exercise_17_22_leontief_limit {q Q α w kF kL : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hα : 0 < α) (hkF : 0 < kF) (hkL : 0 < kL) (hF : w = kF / Q + α * kF ^ α)
    (hL : w = kL / q + α * kL ^ α) : kL < kF := by
  by_contra hle
  push Not at hle
  have hQ : 0 < Q := by linarith
  have h1 : kF / Q ≤ kL / Q := div_le_div_of_nonneg_right hle hQ.le
  have h2 : kL / Q < kL / q := div_lt_div_of_pos_left hkL hq hqQ
  have h3 : kF ^ α ≤ kL ^ α := Real.rpow_le_rpow hkF.le hle hα.le
  nlinarith

/-- Acemoglu, Exercise 17.30(1), MS p. 695: with Bertrand competition and free entry among
intermediaries, an active project (`K > 0`) has share price `p = 1`: a price below `1` makes
losses, and at a price above `1` a rival could undercut at any `p' ∈ (1, p)` and make positive
profits `(p' − 1) K`. -/
theorem exercise_17_30_1 {p K : ℝ} (hK : 0 < K) (hloss : 0 ≤ (p - 1) * K)
    (hnodev : ∀ p', 1 < p' → p' < p → (p' - 1) * K ≤ 0) : p = 1 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    push Not at h
    nlinarith
  rcases hp1.lt_or_eq with hlt | heq
  · have := hnodev ((1 + p) / 2) (by linarith) (by linarith)
    nlinarith
  · exact heq.symm

/-- Expected utility from a portfolio over `N` projects that pay `Q` per unit independently with
probability `pr` (states `ξ : Fin N → Bool`), plus `q X` from the safe technology. -/
noncomputable def azEx_expectedUtility (N : ℕ) (pr q Q X : ℝ) (v : ℝ → ℝ) (K : Fin N → ℝ) : ℝ :=
  ∑ ξ : Fin N → Bool, (∏ i, if ξ i then pr else 1 - pr) *
    v (q * X + Q * ∑ i, if ξ i then K i else 0)

/-- Expected utility is invariant under relabelling the (symmetric, independent) projects. -/
theorem azEx_expectedUtility_swap {N : ℕ} (pr q Q X : ℝ) (v : ℝ → ℝ) (K : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    azEx_expectedUtility N pr q Q X v (K ∘ σ) = azEx_expectedUtility N pr q Q X v K := by
  unfold azEx_expectedUtility
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun η => η ∘ σ.symm
      invFun := fun η => η ∘ σ
      left_inv := fun η => by funext k; simp
      right_inv := fun η => by funext k; simp }
  refine Fintype.sum_equiv e _ _ (fun ξ => ?_)
  have h1 : (∏ i, if ξ i then pr else 1 - pr) = ∏ i, if (e ξ) i then pr else 1 - pr := by
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    exact (Equiv.prod_comp σ.symm (fun i => if ξ i then pr else 1 - pr)).symm
  have h2 : (∑ i, if ξ i then (K ∘ σ) i else 0) = ∑ i, if (e ξ) i then K i else 0 := by
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun i => if ξ (σ.symm i) then K i else 0)]
    simp
  rw [h1, h2]

/-- Acemoglu, Exercise 17.30(2), MS p. 695 (finitely many projects): if project returns are
independent and identically distributed (pay `Q` with probability `pr ∈ (0, 1)`) and `v` is strictly
concave, then any optimal allocation `K` of a given total across the projects is balanced,
`K(j) = K(j')`. -/
theorem exercise_17_30_2 {N : ℕ} {pr q Q X : ℝ} {v : ℝ → ℝ} (hp0 : 0 < pr) (hp1 : pr < 1)
    (hQ : Q ≠ 0) (hv : StrictConcaveOn ℝ univ v) (K : Fin N → ℝ)
    (hopt : ∀ K' : Fin N → ℝ, ∑ i, K' i = ∑ i, K i →
      azEx_expectedUtility N pr q Q X v K' ≤ azEx_expectedUtility N pr q Q X v K) :
    ∀ i j, K i = K j := by
  intro i j
  by_contra hne
  set σ := Equiv.swap i j with hσ
  set K' : Fin N → ℝ := K ∘ σ with hK'
  set M : Fin N → ℝ := fun k => (K k + K' k) / 2 with hM
  have hsumK' : ∑ k, K' k = ∑ k, K k := Equiv.sum_comp σ K
  have hsumM : ∑ k, M k = ∑ k, K k := by
    simp only [hM, ← Finset.sum_div, Finset.sum_add_distrib, hsumK']
    ring
  have hEU' : azEx_expectedUtility N pr q Q X v K' = azEx_expectedUtility N pr q Q X v K :=
    azEx_expectedUtility_swap pr q Q X v K σ
  have hw : ∀ ξ : Fin N → Bool, 0 < ∏ i, if ξ i then pr else 1 - pr := fun ξ =>
    Finset.prod_pos fun i _ => by split_ifs <;> linarith
  have hmid : ∀ ξ : Fin N → Bool,
      (v (q * X + Q * ∑ k, if ξ k then K k else 0) +
        v (q * X + Q * ∑ k, if ξ k then K' k else 0)) / 2 ≤
      v (q * X + Q * ∑ k, if ξ k then M k else 0) := by
    intro ξ
    have e : q * X + Q * ∑ k, (if ξ k then M k else 0) =
        (1 / 2 : ℝ) • (q * X + Q * ∑ k, if ξ k then K k else 0) +
          (1 / 2 : ℝ) • (q * X + Q * ∑ k, if ξ k then K' k else 0) := by
      simp only [hM, smul_eq_mul]
      have : ∀ k, (if ξ k then (K k + K' k) / 2 else 0) =
          ((if ξ k then K k else 0) + (if ξ k then K' k else 0)) / 2 := fun k => by
        split_ifs <;> ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    rw [e]
    have := hv.concaveOn.2 (mem_univ (q * X + Q * ∑ k, if ξ k then K k else 0))
      (mem_univ (q * X + Q * ∑ k, if ξ k then K' k else 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this ⊢
    linarith
  -- strict at the state where only project `i` pays off
  set ξ₀ : Fin N → Bool := fun k => decide (k = i) with hξ₀
  have hs1 : (∑ k, if ξ₀ k then K k else 0) = K i := by
    simp [hξ₀]
  have hs2 : (∑ k, if ξ₀ k then K' k else 0) = K j := by
    simp [hξ₀, hK', hσ]
  have hstrict : (v (q * X + Q * ∑ k, if ξ₀ k then K k else 0) +
        v (q * X + Q * ∑ k, if ξ₀ k then K' k else 0)) / 2 <
      v (q * X + Q * ∑ k, if ξ₀ k then M k else 0) := by
    have e : q * X + Q * ∑ k, (if ξ₀ k then M k else 0) =
        (1 / 2 : ℝ) • (q * X + Q * K i) + (1 / 2 : ℝ) • (q * X + Q * K j) := by
      have : (∑ k, if ξ₀ k then M k else 0) = M i := by simp [hξ₀]
      rw [this]
      simp only [hM, hK', Function.comp_apply, hσ, Equiv.swap_apply_left, smul_eq_mul]
      ring
    rw [hs1, hs2, e]
    have hneq : q * X + Q * K i ≠ q * X + Q * K j := by
      intro h
      apply hne
      have : Q * K i = Q * K j := by linarith
      exact mul_left_cancel₀ hQ this
    have := hv.2 (mem_univ (q * X + Q * K i)) (mem_univ (q * X + Q * K j)) hneq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this ⊢
    linarith
  have hgt : azEx_expectedUtility N pr q Q X v K < azEx_expectedUtility N pr q Q X v M := by
    have hsum : (azEx_expectedUtility N pr q Q X v K + azEx_expectedUtility N pr q Q X v K') / 2 <
        azEx_expectedUtility N pr q Q X v M := by
      unfold azEx_expectedUtility
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_lt_sum
      · intro ξ _
        have := mul_le_mul_of_nonneg_left (hmid ξ) (hw ξ).le
        linarith
      · exact ⟨ξ₀, mem_univ _, by
          have := mul_lt_mul_of_pos_left hstrict (hw ξ₀)
          linarith⟩
    rw [hEU'] at hsum
    linarith
  have := hopt M hsumM
  linarith

/-- Acemoglu, §17.6.5 and Proposition 17.13, MS pp. 687–688, the part defined in the text: when
`s < D` (and `γ > 0`), a financial coalition collecting all savings could offer a complex security
paying `q X' + Q I'(j)` in state `j` that every saver prefers to the equilibrium portfolio (the
planner's improvement of Proposition 17.12). The intermediation game and its equilibria
(Proposition 17.13 proper, Acemoglu–Zilibotti 1997) are not defined in the book and are not
formalised. -/
theorem proposition_17_13_complex_security {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (hsD : s < D) :
    ∃ n' X' : ℝ, ∃ I' : ℝ → ℝ, azPlanner_Feasible q Q D γ s n' X' I' ∧
      azPlanner_objective q Q (azModel_nStar q Q D γ s)
          (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
          (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) <
        azPlanner_objective q Q n' X' I' :=
  (exercise_17_29 hq hqQ hγ0 hγ1 hD hQ hs hsD).2.1

end AZExercises

end Acemoglu.StochasticGrowth
