/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.AghionHowitt

/-! # The one-sector model in discrete time (Acemoglu, Exercise 14.17)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 14.17 (MS pp. 558–559), in the
setting of §14.2: risk-neutral households with discount factor `δ = 1/(1+ρ) ∈ (0, 1)`, the
final good (14.25), and a deterministic innovation each period whose size `λ(L_R)` depends on
research employment (`λ` increasing, concave, differentiable). Reading of the exercise used here:
the period-`t` research firm hires `L_R` workers at the wage `w(q) = βq/(1−β)` and owns next
period's machine `λ(L_R)q`, which earns `βλ(L_R)q(L − L_R)` for one period before it is replaced.

* The research firm's interior optimum satisfies
  `δβλ'(L_R)q(L − L_R) = βq/(1−β)`, i.e. `δ(1−β)λ'(L_R)(L − L_R) = 1` (`exercise_14_17_foc`).
* On the BGP with constant `L_R`, quality grows by the factor `λ(L_R)` and the household's
  discounted expected wealth vanishes iff `δλ(L_R) < 1` (`exercise_14_17_tvc`).
* The planner maximises `Σδᵗq_t(L − L_R) = q₀(L − L_R)/(1 − δλ(L_R))` (constant `L_R`, up to the
  net-output constant). Its objective is strictly increasing on `[0, L_R^e]`, and any maximiser
  over `[0, L)` exceeds the equilibrium `L_R^e`: **innovations are too small in equilibrium**
  (`exercise_14_17_3`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section AghionHowittDiscreteTime

/-- Acemoglu, Exercise 14.17(2), MS p. 559: the research firm hiring `L_R` at the wage
`βq/(1−β)` and receiving next period's profit `βλ(L_R)q(L − L_R)` discounted by `δ` satisfies,
at an interior optimum, `δβλ'(L_R)q(L − L_R) = βq/(1−β)`; with `β, q > 0` this is
`δ(1−β)λ'(L_R)(L − L_R) = 1`. -/
theorem exercise_14_17_foc {lam : ℝ → ℝ} {dlam δ β q L LR : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) (hd : HasDerivAt lam dlam LR)
    (hmax : IsLocalMax (fun x => δ * (β * lam x * q * (L - LR)) - β * q / (1 - β) * x) LR) :
    δ * (1 - β) * dlam * (L - LR) = 1 := by
  have h1β : 0 < 1 - β := by linarith
  have h : HasDerivAt (fun x => δ * (β * lam x * q * (L - LR)) - β * q / (1 - β) * x)
      (δ * (β * dlam * q * (L - LR)) - β * q / (1 - β) * 1) LR := by
    have h1 := ((((hd.const_mul β).mul_const q).mul_const (L - LR)).const_mul δ)
    exact h1.sub ((hasDerivAt_id LR).const_mul _)
  have h0 := hmax.hasDerivAt_eq_zero h
  have hb : 0 < β * q := mul_pos hβ0 hq
  field_simp at h0
  nlinarith

/-- Acemoglu, Exercise 14.17(2), MS p. 559: on the BGP, wealth (the value of the current
machine) is proportional to `q_t = λ(L_R)ᵗq₀`; the discounted value `δᵗa₀λᵗ` tends to `0` iff
`δλ(L_R) < 1` (for `δ, λ > 0`, `a₀ > 0`). -/
theorem exercise_14_17_tvc {δ lamR a0 : ℝ} (hδ : 0 < δ) (hl : 0 < lamR) (ha0 : 0 < a0) :
    Tendsto (fun t : ℕ => δ ^ t * (a0 * lamR ^ t)) atTop (𝓝 0) ↔ δ * lamR < 1 := by
  have e : (fun t : ℕ => δ ^ t * (a0 * lamR ^ t)) = fun t : ℕ => a0 * (δ * lamR) ^ t := by
    funext t; rw [mul_pow]; ring
  rw [e]
  have hp : 0 < δ * lamR := mul_pos hδ hl
  constructor
  · intro h
    by_contra hk
    have hk := not_lt.mp hk
    have hge : ∀ t : ℕ, a0 ≤ a0 * (δ * lamR) ^ t := fun t => by
      have : 1 ≤ (δ * lamR) ^ t := one_le_pow₀ hk
      nlinarith
    have : a0 ≤ 0 := ge_of_tendsto' h hge
    linarith
  · intro hk
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hk).const_mul a0

/-- Acemoglu, Exercise 14.17(3), MS p. 559: **innovations are too small in equilibrium**. Let
`λ > 0` be differentiable with derivative `λ'` antitone on `[0, L_R^e]` (concavity), `δ ∈ (0, 1)`,
`δλ < 1` on `[0, L)`, `0 < β < 1`, and let the equilibrium `L_R^e ∈ (0, L)` satisfy
`δ(1−β)λ'(L_R^e)(L − L_R^e) = 1` (`exercise_14_17_foc`). The planner's objective
`W(x) = (L − x)/(1 − δλ(x))` is strictly increasing on `[0, L_R^e]`, and every maximiser
`L_R^S ∈ [0, L)` of `W` over `[0, L)` satisfies `L_R^S > L_R^e`. -/
theorem exercise_14_17_3 {lam dlam : ℝ → ℝ} {δ β L Le : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hLe0 : 0 < Le) (hLe : Le < L) (hd : ∀ x, HasDerivAt lam (dlam x) x)
    (hanti : AntitoneOn dlam (Icc 0 Le)) (hpos : ∀ x, 0 < lam x)
    (hδl : ∀ x ∈ Ico 0 L, δ * lam x < 1) (heq : δ * (1 - β) * dlam Le * (L - Le) = 1) :
    StrictMonoOn (fun x => (L - x) / (1 - δ * lam x)) (Icc 0 Le) ∧
      ∀ LS ∈ Ico 0 L, (∀ x ∈ Ico 0 L, (L - x) / (1 - δ * lam x) ≤ (L - LS) / (1 - δ * lam LS)) →
        Le < LS := by
  have h1β : 0 < 1 - β := by linarith
  set W : ℝ → ℝ := fun x => (L - x) / (1 - δ * lam x) with hW
  -- the derivative of `W`
  have hWd : ∀ x ∈ Ico 0 L, HasDerivAt W
      ((-1 * (1 - δ * lam x) - (L - x) * (-(δ * dlam x))) / (1 - δ * lam x) ^ 2) x := by
    intro x hx
    have hden : 1 - δ * lam x ≠ 0 := by have := hδl x hx; linarith
    have hn : HasDerivAt (fun y => L - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub L
    have hdn : HasDerivAt (fun y => 1 - δ * lam y) (-(δ * dlam x)) x := by
      simpa using ((hd x).const_mul δ).const_sub 1
    exact hn.div hdn hden
  -- positivity of the derivative on `[0, L_R^e]`
  have hdLe : 0 < dlam Le := by
    have : 0 < δ * (1 - β) * (L - Le) := by
      have : 0 < L - Le := by linarith
      positivity
    by_contra hneg
    have hneg := not_lt.mp hneg
    have : δ * (1 - β) * dlam Le * (L - Le) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0.le h1β.le) hneg
      exact mul_nonpos_of_nonpos_of_nonneg this (by linarith)
    linarith
  have hnum : ∀ x ∈ Icc 0 Le,
      0 < -1 * (1 - δ * lam x) - (L - x) * (-(δ * dlam x)) := by
    intro x hx
    have hdx : dlam Le ≤ dlam x := hanti hx ⟨hLe0.le, le_rfl⟩ hx.2
    have hLx : L - Le ≤ L - x := by linarith [hx.2]
    have key : 1 / (1 - β) ≤ δ * dlam x * (L - x) := by
      have e : 1 / (1 - β) = δ * dlam Le * (L - Le) := by
        rw [div_eq_iff h1β.ne']; linarith
      rw [e]
      have h1 : δ * dlam Le ≤ δ * dlam x := mul_le_mul_of_nonneg_left hdx hδ0.le
      have h2 : 0 ≤ δ * dlam Le := by positivity
      calc δ * dlam Le * (L - Le) ≤ δ * dlam Le * (L - x) :=
            mul_le_mul_of_nonneg_left hLx h2
        _ ≤ δ * dlam x * (L - x) := mul_le_mul_of_nonneg_right h1 (by linarith [hx.2])
    have hgt : 1 < 1 / (1 - β) := by rw [lt_div_iff₀ h1β]; linarith
    have hl := hpos x
    nlinarith
  have hderiv_pos : ∀ x ∈ Icc 0 Le, 0 < (-1 * (1 - δ * lam x) - (L - x) * (-(δ * dlam x))) /
      (1 - δ * lam x) ^ 2 := fun x hx => by
    have hden : 1 - δ * lam x ≠ 0 := by
      have := hδl x ⟨hx.1, lt_of_le_of_lt hx.2 hLe⟩; linarith
    exact div_pos (hnum x hx) (by positivity)
  have hmono : StrictMonoOn W (Icc 0 Le) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Le)
    · intro x hx
      exact (hWd x ⟨hx.1, lt_of_le_of_lt hx.2 hLe⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxI : x ∈ Icc 0 Le := ⟨hx.1.le, hx.2.le⟩
      rw [(hWd x ⟨hxI.1, lt_of_le_of_lt hxI.2 hLe⟩).deriv]
      exact hderiv_pos x hxI
  refine ⟨hmono, fun LS hLS hmax => ?_⟩
  by_contra hle
  have hle := not_lt.mp hle
  rcases lt_or_eq_of_le hle with hlt | heq'
  · have := hmono ⟨hLS.1, hle⟩ ⟨hLe0.le, le_rfl⟩ hlt
    have := hmax Le ⟨hLe0.le, hLe⟩
    simp only [hW] at *
    linarith
  · subst heq'
    have hloc : IsLocalMax W LS := by
      filter_upwards [Ioo_mem_nhds hLe0 hLe] with x hx
      exact hmax x ⟨hx.1.le, hx.2⟩
    have h0 := hloc.hasDerivAt_eq_zero (hWd LS hLS)
    have := hderiv_pos LS ⟨hLS.1, le_rfl⟩
    linarith

end AghionHowittDiscreteTime

end Acemoglu.Schumpeterian
