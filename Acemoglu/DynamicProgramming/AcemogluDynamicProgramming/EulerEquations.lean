/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import DeterministicDP.EulerEquations
import DeterministicDP.Assumption42
import EulerTransversality.Counterexample
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Euler equations and the transversality condition (Acemoglu §6.5.1–§6.5.2)

States lie in `ℝᴷ` (`Fin K → ℝ`, ordered coordinatewise) or `ℝ`; `U` has derivative `D` at
`(x, y)`, with partial derivatives `D_xU = D(·, 0)` (`Fx`) and `D_yU = D(0, ·)` (`Fy`) from SLP
`DeterministicDP`.

* `equation_6_21`: the first-order condition (6.19) and the envelope condition (6.20) give the
  functional Euler equation (6.21); `equation_6_22`: (6.22) at an interior maximizer (Fermat);
  `equation_6_24`: the scalar Euler equation (6.24) along the policy.
* `theorem_6_10`: **Euler equations and the transversality condition are sufficient** on
  `X ⊂ ℝᴷ₊` (from SLP `theorem_4_15`).
* `exercise_6_10`: an Euler path violating the transversality condition can be suboptimal.
* `exercise_6_11`: the sufficiency result with a time-varying constraint `G(x, t)`.
* `equation_6_32_euler`, `equation_6_32`: in the finite-horizon problem the interior first-order
  conditions are the Euler equations, and the boundary condition (6.32) holds:
  `x*(T+1) ≥ 0`, `D_yU ≤ 0` and `βᵀ D_yU(x*(T), x*(T+1)) x*(T+1) = 0`.
* `example_6_6`: in the growth model `k*(T+1) = 0`.
* `equation_6_26_alt`: under the Euler equations the two transversality conditions of
  pp. 244–245 are equivalent.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology
open StokeyLucasPrescott.DeterministicDP

section EulerEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Acemoglu, (6.18)–(6.21), MS pp. 236–237.** If the policy `π` satisfies the first-order
condition (6.19) `D_yU(x, π(x)) + βDV(π(x)) = 0` and the envelope condition (6.20)
`DV(x) = D_xU(x, π(x))` (Theorem 6.6), then (6.21)
`D_yU(x, π(x)) + βD_xU(π(x), π(π(x))) = 0` holds for every `x`. Here `DU x` is the derivative of
`U` at `(x, π(x))`. -/
theorem equation_6_21 {β : ℝ} {π : E → E} {DU : E → E × E →L[ℝ] ℝ} {DV : E → E →L[ℝ] ℝ}
    (hfoc : ∀ x v, Fy (DU x) v + β * DV (π x) v = 0) (henv : ∀ x v, DV x v = Fx (DU x) v)
    (x v : E) : Fy (DU x) v + β * Fx (DU (π x)) v = 0 := by
  rw [← henv]
  exact hfoc x v

/-- **Acemoglu, (6.22), MS p. 237.** In the scalar case, at a maximizer `y*` of
`U(x, y) + βV(y)` lying in the interior of `G(x)`, the first-order condition
`∂U(x, y*)/∂y + βV'(y*) = 0` holds. -/
theorem equation_6_22 {β : ℝ} {U V : ℝ → ℝ → ℝ} {x ystar Uy dV : ℝ} {Gx : Set ℝ}
    (hint : Gx ∈ 𝓝 ystar) (hmax : ∀ y ∈ Gx, U x y + β * V x y ≤ U x ystar + β * V x ystar)
    (hU : HasDerivAt (U x) Uy ystar) (hV : HasDerivAt (V x) dV ystar) :
    Uy + β * dV = 0 := by
  have hloc : IsLocalMax (fun y => U x y + β * V x y) ystar :=
    Filter.mem_of_superset hint fun y hy => hmax y hy
  exact hloc.hasDerivAt_eq_zero (hU.add (hV.const_mul β))

/-- **Acemoglu, (6.23)–(6.24), MS p. 237.** In the scalar case, with partial derivatives
`Ux`, `Uy`, the first-order condition (6.22) `Uy(x, π(x)) + βV'(π(x)) = 0` and the envelope
condition (6.23) `V'(x) = Ux(x, π(x))` give `Uy(x, π(x)) + βUx(π(x), π(π(x))) = 0`, and along
the path `x(t+1) = π(x(t))` the Euler equation (6.24). -/
theorem equation_6_24 {β : ℝ} {π dV : ℝ → ℝ} {Ux Uy : ℝ → ℝ → ℝ}
    (hfoc : ∀ x, Uy x (π x) + β * dV (π x) = 0) (henv : ∀ x, dV x = Ux x (π x))
    {x : ℕ → ℝ} (hx : ∀ t, x (t + 1) = π (x t)) (t : ℕ) :
    Uy (x t) (x (t + 1)) + β * Ux (x (t + 1)) (x (t + 2)) = 0 := by
  rw [hx (t + 1), hx t, ← henv]
  exact hfoc (x t)

/-- Assumption 4.2 of SLP from a bound on the graph of `G`. -/
theorem euler_assumption42_of_bdd {X : Type*} {G : X → Set X} {U : X → X → ℝ} {β M : ℝ}
    (hU : ∀ x, ∀ y ∈ G x, U x y ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Assumption42 G U β :=
  assumption42_of_summable_pos fun _ x hx =>
    summable_max_of_le_geometric hβ0 hβ1 (le_max_right M 0) fun t => by
      rw [mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left ((hU _ _ (hx.2 t)).trans (le_max_left _ _))
        (pow_nonneg hβ0 t)

/-- **Acemoglu, Theorem 6.10 (Euler equations and the transversality condition), MS p. 238.**
Let the graph of `G` lie in `ℝᴷ₊ × ℝᴷ₊`, `U` be bounded above on it and concave there
(Assumptions 6.2–6.3), `0 < β < 1`, `U` differentiable along `x*` (Assumption 6.5) with
`D_xU ≥ 0` (Assumption 6.4). A feasible `x*` satisfying the Euler equations (6.21)
`D_yU(x*(t), x*(t+1)) + βD_xU(x*(t+1), x*(t+2)) = 0` and the transversality condition (6.25)
`βᵗ D_xU(x*(t), x*(t+1))·x*(t) → 0` is optimal: its value is `V*(x(0))`. (Interiority
`x*(t+1) ∈ Int G(x*(t))` is not needed for sufficiency.) -/
theorem theorem_6_10 {K : ℕ} {G : (Fin K → ℝ) → Set (Fin K → ℝ)}
    {U : (Fin K → ℝ) × (Fin K → ℝ) → ℝ} {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hX : ∀ x, ∀ y ∈ G x, 0 ≤ x ∧ 0 ≤ y) (hbdd : ∀ x, ∀ y ∈ G x, U (x, y) ≤ M)
    (hconc : ConcaveOn ℝ {p | p.2 ∈ G p.1} U) {x₀ : Fin K → ℝ} {xs : ℕ → Fin K → ℝ}
    (hxs : xs ∈ Feasible G x₀) (D : ℕ → (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] ℝ)
    (hd : ∀ t, HasFDerivAt U (D t) (xs t, xs (t + 1))) (hFx : ∀ t v, 0 ≤ v → 0 ≤ Fx (D t) v)
    (heuler : ∀ t v, Fy (D t) v + β * Fx (D (t + 1)) v = 0)
    (htvc : Tendsto (fun t => β ^ t * Fx (D t) (xs t)) atTop (𝓝 0)) :
    total (fun x y => U (x, y)) β xs = vstar G (fun x y => U (x, y)) β x₀ := by
  have hpos : ∀ x₀, ∀ x ∈ Feasible G x₀, ∀ t, 0 ≤ x t := fun _ x hx t => by
    rcases t with _ | t
    · exact (hX _ _ (hx.2 0)).1
    · exact (hX _ _ (hx.2 t)).2
  exact theorem_4_15 (euler_assumption42_of_bdd (fun x y hy => hbdd x y hy) hβ0.le hβ1)
    hβ0.le hconc hpos hxs D hd hFx heuler htvc

/-- **Acemoglu, Exercise 6.10, MS p. 256.** An Euler path that violates the transversality
condition can be suboptimal: with `u(c) = c` and `k(t+1) = k(t)/β − c(t)`, the path that never
consumes, `k(t) = k(0)/βᵗ`, is feasible and satisfies the Euler equation
`u'(c(t)) = βu'(c(t+1))f'(k(t+1))` (`1 = β·1·(1/β)`), but `βᵗu'(c(t))f'(k(t))k(t) = k(0)/β`
does not tend to `0` and the path is not optimal (it is beaten by eating everything at once). -/
theorem exercise_6_10 {β k₀ : ℝ} (hβ : 0 < β) (hk₀ : 0 < k₀) :
    let M := DPExtensions.EulerTransversality.linearModel β hβ
    let k := DPExtensions.EulerTransversality.hoarding β k₀
    (∀ t, (k t, k (t + 1)) ∈ M.G) ∧ (∀ t, HasDerivAt M.u 1 (M.c k t)) ∧
    (∀ t, HasDerivAt M.f (1 / β) (k t)) ∧ (1 : ℝ) = β * 1 * (1 / β) ∧
    ¬ Tendsto (fun t => β ^ t * (1 * (1 / β) * k t)) atTop (𝓝 0) ∧
    ¬ DPExtensions.EulerTransversality.CatchingUp M.G M.F β k :=
  DPExtensions.EulerTransversality.euler_not_sufficient hβ hk₀

/-- **Acemoglu, Exercise 6.11, MS p. 256: Euler + transversality with a time-varying constraint
`G(x, t)`.** Let `G(x, t) ⊆ ℝᴷ₊`, `x(0) ≥ 0`, and `U` concave on `ℝᴷ₊ × ℝᴷ₊`, differentiable
along `x*` with `D_xU ≥ 0`. If `x*` is feasible and satisfies (6.21) and (6.25), then no feasible
plan is eventually ahead of `x*` by any `ε > 0`, and `x*` has the largest value among feasible
plans whenever the values are finite. (Concavity of `U` on the whole orthant makes the result
hold even against all nonnegative plans; continuity and convexity of `G` are not needed.) -/
theorem exercise_6_11 {K : ℕ} {G : (Fin K → ℝ) → ℕ → Set (Fin K → ℝ)}
    {U : (Fin K → ℝ) × (Fin K → ℝ) → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hconc : ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2} U)
    (hG : ∀ x t, ∀ y ∈ G x t, 0 ≤ y) {xs : ℕ → Fin K → ℝ} (hxs0 : 0 ≤ xs 0)
    (hxs : ∀ t, xs (t + 1) ∈ G (xs t) t) (D : ℕ → (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] ℝ)
    (hd : ∀ t, HasFDerivAt U (D t) (xs t, xs (t + 1))) (hFx : ∀ t v, 0 ≤ v → 0 ≤ Fx (D t) v)
    (heuler : ∀ t v, Fy (D t) v + β * Fx (D (t + 1)) v = 0)
    (htvc : Tendsto (fun t => β ^ t * Fx (D t) (xs t)) atTop (𝓝 0)) :
    ∀ x : ℕ → Fin K → ℝ, x 0 = xs 0 → (∀ t, x (t + 1) ∈ G (x t) t) →
      (∀ ε > 0, ∀ᶠ T in atTop,
        DPExtensions.EulerTransversality.partialValue (fun a b => U (a, b)) β x T ≤
          DPExtensions.EulerTransversality.partialValue (fun a b => U (a, b)) β xs T + ε) ∧
      ((Summable fun t => β ^ t * U (x t, x (t + 1))) →
        (Summable fun t => β ^ t * U (xs t, xs (t + 1))) →
        ∑' t, β ^ t * U (x t, x (t + 1)) ≤ ∑' t, β ^ t * U (xs t, xs (t + 1))) := by
  set O : Set ((Fin K → ℝ) × (Fin K → ℝ)) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  have hfeas : ∀ x : ℕ → Fin K → ℝ, x 0 = xs 0 → (∀ t, x (t + 1) ∈ G (x t) t) →
      DPExtensions.EulerTransversality.Feasible O (xs 0) x := fun x h0 hx => by
    refine ⟨h0, fun t => ⟨?_, hG _ _ _ (hx t)⟩⟩
    rcases t with _ | t
    · rw [h0]; exact hxs0
    · exact hG _ _ _ (hx t)
  have hxsO : ∀ t, (xs t, xs (t + 1)) ∈ O := (hfeas xs rfl hxs).2
  set p : ℕ → (Fin K → ℝ) →ₗ[ℝ] ℝ := fun t =>
    (D t).toLinearMap.comp (LinearMap.inl ℝ (Fin K → ℝ) (Fin K → ℝ))
  set q : ℕ → (Fin K → ℝ) →ₗ[ℝ] ℝ := fun t =>
    (D t).toLinearMap.comp (LinearMap.inr ℝ (Fin K → ℝ) (Fin K → ℝ))
  have hp : ∀ t v, p t v = Fx (D t) v := fun _ _ => rfl
  have hq : ∀ t v, q t v = Fy (D t) v := fun _ _ => rfl
  have hmain := DPExtensions.EulerTransversality.euler_tvc_sufficient (G := O)
    (F := fun a b => U (a, b)) hβ (xs := xs) (p := p) (q := q) (fun t a b hab => ?_)
    (fun t v => by rw [hp, hq]; exact heuler t v) (fun x hx t => ?_)
    (by simpa only [hp] using htvc)
  · intro x h0 hx
    exact ⟨fun ε hε => hmain.1 x (hfeas x h0 hx) ε hε, hmain.2 x (hfeas x h0 hx)⟩
  · have h := concave_le_fderiv hconc (hxsO t) hab (hd t)
    have e : D t ((a, b) - (xs t, xs (t + 1))) = Fx (D t) (a - xs t) + Fy (D t) (b - xs (t + 1)) :=
      by rw [← apply_eq_Fx_add_Fy]; rfl
    rw [e] at h
    rw [hp, hq]
    linarith
  · rw [hp]
    exact hFx t _ (hx.2 t).1

/-- The finite-horizon objective `Σ_{t ≤ T} βᵗ U(x(t), x(t+1))` of §6.5.2. -/
noncomputable def eulerFinObj (U : ℝ → ℝ → ℝ) (β : ℝ) (T : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), β ^ t * U (x t) (x (t + 1))

/-- A maximizer of the finite-horizon problem of §6.5.2 (`x(t+1) ≥ 0`, `x(0)` given). -/
def IsEulerFinMax (U : ℝ → ℝ → ℝ) (β x₀ : ℝ) (T : ℕ) (x : ℕ → ℝ) : Prop :=
  x 0 = x₀ ∧ (∀ t, 0 ≤ x (t + 1)) ∧
    ∀ x' : ℕ → ℝ, x' 0 = x₀ → (∀ t, 0 ≤ x' (t + 1)) → eulerFinObj U β T x' ≤ eulerFinObj U β T x

/-- Changing `x(s)` for one `1 ≤ s ≤ T` changes only the terms at `s − 1` and `s`. -/
theorem eulerFinObj_update (U : ℝ → ℝ → ℝ) (β : ℝ) {T t : ℕ} (ht : t < T) (x : ℕ → ℝ) (y : ℝ) :
    eulerFinObj U β T (Function.update x (t + 1) y) = eulerFinObj U β T x +
      (β ^ t * U (x t) y + β ^ (t + 1) * U y (x (t + 2)) -
        (β ^ t * U (x t) (x (t + 1)) + β ^ (t + 1) * U (x (t + 1)) (x (t + 2)))) := by
  simp only [eulerFinObj]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add_of_mem t (t + 1) (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega)) (by omega)]
  · rw [Function.update_of_ne (show t ≠ t + 1 by omega), Function.update_self,
      Function.update_of_ne (show t + 1 + 1 ≠ t + 1 by omega)]
    ring
  · intro c _ hc
    rw [Function.update_of_ne (show c ≠ t + 1 from hc.2),
      Function.update_of_ne (show c + 1 ≠ t + 1 by omega), sub_self]

/-- **Acemoglu, MS p. 244: the interior first-order conditions of the finite-horizon problem are
the Euler equations.** At a maximizer, for `0 ≤ t ≤ T − 1` with `x*(t+1) > 0`,
`∂U(x*(t), x*(t+1))/∂x(t+1) + β∂U(x*(t+1), x*(t+2))/∂x(t+1) = 0`. -/
theorem equation_6_32_euler {U : ℝ → ℝ → ℝ} {β x₀ : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (hx : IsEulerFinMax U β x₀ T x) {t : ℕ} (ht : t < T) (hpos : 0 < x (t + 1)) {Uy Ux : ℝ}
    (hUy : HasDerivAt (U (x t)) Uy (x (t + 1)))
    (hUx : HasDerivAt (fun y => U y (x (t + 2))) Ux (x (t + 1))) (hβ : 0 < β) :
    Uy + β * Ux = 0 := by
  set g : ℝ → ℝ := fun y => β ^ t * U (x t) y + β ^ (t + 1) * U y (x (t + 2))
  have hloc : IsLocalMax g (x (t + 1)) := by
    filter_upwards [lt_mem_nhds hpos] with y hy
    have h := hx.2.2 (Function.update x (t + 1) y)
      (by rw [Function.update_of_ne (by omega)]; exact hx.1) (fun s => by
        by_cases hs : s + 1 = t + 1
        · rw [hs, Function.update_self]; exact hy.le
        · rw [Function.update_of_ne hs]; exact hx.2.1 s)
    rw [eulerFinObj_update U β ht] at h
    simp only [g]
    linarith
  have hg : HasDerivAt g (β ^ t * Uy + β ^ (t + 1) * Ux) (x (t + 1)) :=
    (hUy.const_mul _).add (hUx.const_mul _)
  have h0 := hloc.hasDerivAt_eq_zero hg
  have hbt : 0 < β ^ t := pow_pos hβ t
  rw [pow_succ] at h0
  have : β ^ t * (Uy + β * Ux) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hbt.ne'
  · exact h

/-- **Acemoglu, (6.32), MS p. 244: the finite-horizon boundary condition.** At a maximizer,
`x*(T+1) ≥ 0`, `∂U(x*(T), x*(T+1))/∂x(T+1) ≤ 0`, and
`βᵀ ∂U(x*(T), x*(T+1))/∂x(T+1) · x*(T+1) = 0`. -/
theorem equation_6_32 {U : ℝ → ℝ → ℝ} {β x₀ : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (hx : IsEulerFinMax U β x₀ T x) {Uy : ℝ} (hUy : HasDerivAt (U (x T)) Uy (x (T + 1)))
    (hβ : 0 < β) : 0 ≤ x (T + 1) ∧ Uy ≤ 0 ∧ β ^ T * Uy * x (T + 1) = 0 := by
  -- only the last term depends on `x(T+1)`
  have hlast : ∀ y, 0 ≤ y → U (x T) y ≤ U (x T) (x (T + 1)) := fun y hy => by
    have h := hx.2.2 (Function.update x (T + 1) y)
      (by rw [Function.update_of_ne (by omega)]; exact hx.1) (fun s => by
        by_cases hs : s + 1 = T + 1
        · rw [hs, Function.update_self]; exact hy
        · rw [Function.update_of_ne hs]; exact hx.2.1 s)
    simp only [eulerFinObj, Finset.sum_range_succ] at h
    have hsame : ∑ t ∈ Finset.range T, β ^ t * U (Function.update x (T + 1) y t)
        (Function.update x (T + 1) y (t + 1)) = ∑ t ∈ Finset.range T, β ^ t * U (x t) (x (t + 1)) :=
      Finset.sum_congr rfl fun t ht => by
        have := Finset.mem_range.1 ht
        rw [Function.update_of_ne (show t ≠ T + 1 by omega),
          Function.update_of_ne (show t + 1 ≠ T + 1 by omega)]
    rw [hsame, Function.update_self, Function.update_of_ne (show T ≠ T + 1 by omega)] at h
    have hb := pow_pos hβ T
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hb
    linarith
  have hy0 := hx.2.1 T
  -- `Uy ≤ 0`: otherwise increasing `x(T+1)` helps
  have hle : Uy ≤ 0 := by
    by_contra hc
    push Not at hc
    have hslope := hUy.tendsto_slope_zero_right
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s⁻¹ • (U (x T) (x (T + 1) + s) - U (x T) (x (T + 1))) :=
      hslope.eventually (lt_mem_nhds hc)
    obtain ⟨s, hs, hspos⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1 := hlast (x (T + 1) + s) (by linarith [show (0 : ℝ) < s from hspos])
    have : s⁻¹ • (U (x T) (x (T + 1) + s) - U (x T) (x (T + 1))) ≤ 0 := by
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt hspos)) (by linarith)
    linarith
  refine ⟨hy0, hle, ?_⟩
  rcases eq_or_lt_of_le hy0 with h | h
  · rw [← h, mul_zero]
  · -- interior: Fermat
    have hloc : IsLocalMax (U (x T)) (x (T + 1)) := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact hlast y hy.le
    rw [hloc.hasDerivAt_eq_zero hUy, mul_zero, zero_mul]

/-- **Acemoglu, Example 6.6, MS p. 244.** In the finite-horizon growth model
`U(k, k') = u(f(k) + (1 − δ)k − k')`, `∂U/∂k' = −u'(c) < 0`, so by (6.32) `k*(T+1) = 0`. -/
theorem example_6_6 {u F : ℝ → ℝ} {β x₀ : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (hx : IsEulerFinMax (fun k k' => u (F k - k')) β x₀ T x) {du : ℝ}
    (hdu : HasDerivAt u du (F (x T) - x (T + 1))) (hdu0 : 0 < du) (hβ : 0 < β) :
    x (T + 1) = 0 := by
  have hd : HasDerivAt (fun k' => u (F (x T) - k')) (-du) (x (T + 1)) := by
    have := hdu.comp (x (T + 1)) ((hasDerivAt_id (x (T + 1))).const_sub (F (x T)))
    convert this using 1
    · rfl
    · ring
  obtain ⟨-, -, h⟩ := equation_6_32 hx hd hβ
  have hb := pow_pos hβ T
  have : β ^ T * (-du) ≠ 0 := mul_ne_zero hb.ne' (by linarith)
  exact (mul_eq_zero.1 h).resolve_left this

/-- **Acemoglu, MS pp. 244–245: the two forms of the transversality condition.** If the Euler
equations `Uy(t) + βUx(t+1) = 0` hold, then `βᵀ Uy(T) x(T+1) → 0` if and only if
`βᵀ Ux(T) x(T) → 0` (the form (6.26), after a change of timing). -/
theorem equation_6_26_alt {β : ℝ} {Ux Uy x : ℕ → ℝ} (heuler : ∀ t, Uy t + β * Ux (t + 1) = 0) :
    Tendsto (fun T => β ^ T * Uy T * x (T + 1)) atTop (𝓝 0) ↔
      Tendsto (fun T => β ^ T * Ux T * x T) atTop (𝓝 0) := by
  have e : ∀ T, β ^ T * Uy T * x (T + 1) = -(β ^ (T + 1) * Ux (T + 1) * x (T + 1)) := fun T => by
    have := heuler T
    rw [pow_succ]
    linear_combination (β ^ T * x (T + 1)) * this
  simp only [e]
  have hneg : ∀ g : ℕ → ℝ, Tendsto (fun T => -g T) atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 0) :=
    fun g => by
      constructor
      · intro h; simpa using h.neg
      · intro h; simpa using h.neg
  rw [hneg (fun T => β ^ (T + 1) * Ux (T + 1) * x (T + 1))]
  exact tendsto_add_atTop_iff_nat (f := fun T => β ^ T * Ux T * x T) 1

end EulerEquations

end Acemoglu.DynamicProgramming
