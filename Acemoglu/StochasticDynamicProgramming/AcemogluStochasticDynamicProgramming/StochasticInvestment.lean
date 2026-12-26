/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Investment with adjustment costs under uncertainty (Acemoglu, Exercise 16.14)

A discrete, stochastic version of the q-theory of §7.8: the firm earns
`f(k, z) − i − φ(i)`, capital moves by `k′ = (1 − δ)k + i`, the discount factor is `(1 + r)⁻¹`,
and `z` is a Markov chain on a finite set (transition `Q`).

* (2) `stochInvest_rhs`: the Bellman right side
  `f(k, z) − i − φ(i) + (1 + r)⁻¹∑_{z′} Q(z, z′)V((1 − δ)k + i, z′)`.
* (4) `exercise_16_14_4`: the stochastic Euler equation
  `1 + φ′(iₜ) = (1 + r)⁻¹E[f_k(kₜ₊₁, zₜ₊₁) + (1 − δ)(1 + φ′(iₜ₊₁)) | zₜ]`, from the first-order
  condition (`stochInvest_foc`) and the envelope condition `V_k = f_k + (1 − δ)(1 + φ′(i))`
  (`stochInvest_envelope`), for a value function that bounds every choice, is attained at the
  policy and is differentiable at next period's capital.
* Comparison with §7.8 (`exercise_16_14_4_compare`): with `q = 1 + φ′(i)` (cf. (7.62)) the
  deterministic Euler equation reads `f_k = (r + δ)qₜ − (1 − δ)(qₜ₊₁ − qₜ)`, the discrete
  analogue of `f′(k) = (r + δ)q − q̇` behind (7.64).
* `stochInvest_example`: a linear–quadratic instance (`f = k`, `φ(i) = i²/2`, `δ = 1/2`, `r = 1`,
  one state) whose value function `V(k) = 4k/3 + 1/9` and policy `i = −1/3` satisfy every
  hypothesis of `exercise_16_14_4`.

Not formalised: parts (1) and (3), the sequence formulation and its equivalence with the
recursive one (Theorems 16.1–16.2 for this problem).
-/

namespace Acemoglu.StochasticDynamicProgramming

open Filter Topology

section StochasticInvestment

variable {ι : Type*} [Fintype ι]

/-- Acemoglu, Exercise 16.14(2), MS p. 644: the right side of the Bellman equation,
`f(k, z) − i − φ(i) + (1 + r)⁻¹ E[V((1 − δ)k + i, z′) | z]`. -/
noncomputable def stochInvest_rhs (f : ℝ → ι → ℝ) (φ : ℝ → ℝ) (δ r : ℝ) (Q : ι → ι → ℝ)
    (V : ℝ → ι → ℝ) (k : ℝ) (s : ι) (inv : ℝ) : ℝ :=
  f k s - inv - φ inv + (1 + r)⁻¹ * ∑ t, Q s t * V ((1 - δ) * k + inv) t

/-- The envelope condition of Exercise 16.14(4): if `V(k′) ≥ F(k′) − i(k′) − Φ(i(k′)) + K` with
`i(k′) = i + (1 − δ)(k − k′)` (the investment that reaches the same capital tomorrow), with
equality at `k`, then `V′(k) = F′(k) + (1 − δ)(1 + Φ′(i))`. -/
theorem stochInvest_envelope {F Φ V : ℝ → ℝ} {δ k inv K dF dΦ Vk : ℝ} (hF : HasDerivAt F dF k)
    (hΦ : HasDerivAt Φ dΦ inv) (hV : HasDerivAt V Vk k)
    (hge : ∀ k', F k' - (inv + (1 - δ) * (k - k')) - Φ (inv + (1 - δ) * (k - k')) + K ≤ V k')
    (heq : V k = F k - inv - Φ inv + K) : Vk = dF + (1 - δ) * (1 + dΦ) := by
  have hin : HasDerivAt (fun k' => inv + (1 - δ) * (k - k')) (-(1 - δ)) k := by
    have e : (fun k' => inv + (1 - δ) * (k - k')) = fun k' => (inv + (1 - δ) * k) +
        (-(1 - δ)) * k' := by
      funext k'
      ring
    rw [e]
    simpa using ((hasDerivAt_id k).const_mul (-(1 - δ))).const_add (inv + (1 - δ) * k)
  have hΦ' : HasDerivAt (fun k' => Φ (inv + (1 - δ) * (k - k'))) (dΦ * (-(1 - δ))) k := by
    have h := hΦ
    rw [show inv = inv + (1 - δ) * (k - k) by ring] at h
    exact h.comp k hin
  have hW := ((hF.sub hin).sub hΦ').add_const K
  have hmin : IsLocalMin (fun k' => V k' -
      (F k' - (inv + (1 - δ) * (k - k')) - Φ (inv + (1 - δ) * (k - k')) + K)) k := by
    refine Eventually.of_forall fun k' => ?_
    have h0 : V k - (F k - (inv + (1 - δ) * (k - k)) - Φ (inv + (1 - δ) * (k - k)) + K) = 0 := by
      rw [heq, sub_self, mul_zero, add_zero]
      ring
    simp only
    rw [h0]
    exact sub_nonneg.2 (hge k')
  have := hmin.hasDerivAt_eq_zero (hV.sub hW)
  linarith

/-- The first-order condition of Exercise 16.14(4): if `inv` maximises `c − i − Φ(i) + G(i)`
over all `i`, then `1 + Φ′(inv) = G′(inv)`. -/
theorem stochInvest_foc {Φ G : ℝ → ℝ} {inv dΦ dG M c : ℝ} (hΦ : HasDerivAt Φ dΦ inv)
    (hG : HasDerivAt G dG inv) (hle : ∀ i', c - i' - Φ i' + G i' ≤ M)
    (heq : M = c - inv - Φ inv + G inv) : 1 + dΦ = dG := by
  have hF := (((hasDerivAt_id inv).const_sub c).sub hΦ).add hG
  have hmax : IsLocalMax (fun i' => c - id i' - Φ i' + G i') inv :=
    Eventually.of_forall fun i' => by
      simp only [id]
      rw [← heq]
      exact hle i'
  have := hmax.hasDerivAt_eq_zero hF
  linarith

/-- Acemoglu, Exercise 16.14(4), MS p. 644: the stochastic Euler equation for investment,
`1 + φ′(iₜ) = (1 + r)⁻¹∑_{z′} Q(z, z′)[f_k(kₜ₊₁, z′) + (1 − δ)(1 + φ′(iₜ₊₁))]`. Hypotheses: `V`
bounds the Bellman right side for every investment and is attained at the policy `g`, and
`V(·, z′)` is differentiable at `kₜ₊₁ = (1 − δ)k + g(k, z)`. -/
theorem exercise_16_14_4 {f fk : ℝ → ι → ℝ} {φ dφ : ℝ → ℝ} {δ r : ℝ} (Q : ι → ι → ℝ)
    (V g : ℝ → ι → ℝ) (Vk : ι → ℝ)
    (hf : ∀ k s, HasDerivAt (fun k => f k s) (fk k s) k) (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hge : ∀ s k inv, stochInvest_rhs f φ δ r Q V k s inv ≤ V k s)
    (heq : ∀ s k, V k s = stochInvest_rhs f φ δ r Q V k s (g k s)) (s : ι) (k : ℝ)
    (hV : ∀ t, HasDerivAt (fun k' => V k' t) (Vk t) ((1 - δ) * k + g k s)) :
    1 + dφ (g k s) = (1 + r)⁻¹ * ∑ t, Q s t * (fk ((1 - δ) * k + g k s) t +
      (1 - δ) * (1 + dφ (g ((1 - δ) * k + g k s) t))) := by
  set k' := (1 - δ) * k + g k s
  have hG : HasDerivAt (fun x => (1 + r)⁻¹ * ∑ t, Q s t * V ((1 - δ) * k + x) t)
      ((1 + r)⁻¹ * ∑ t, Q s t * Vk t) (g k s) := by
    refine (HasDerivAt.fun_sum fun t _ => ?_).const_mul _
    have hsh : HasDerivAt (fun x => (1 - δ) * k + x) 1 (g k s) := by
      simpa using (hasDerivAt_id (g k s)).const_add ((1 - δ) * k)
    have h := (hV t).comp (g k s) hsh
    rw [mul_one] at h
    exact h.const_mul (Q s t)
  have hfoc := stochInvest_foc (c := f k s) (hφ (g k s)) hG (fun x => hge s k x) (heq s k)
  have henv : ∀ t, Vk t = fk k' t + (1 - δ) * (1 + dφ (g k' t)) := fun t => by
    refine stochInvest_envelope (F := fun x => f x t) (K := (1 + r)⁻¹ *
      ∑ u, Q t u * V ((1 - δ) * k' + g k' t) u) (hf k' t) (hφ (g k' t)) (hV t)
      (fun x => ?_) (heq t k')
    have h := hge t x (g k' t + (1 - δ) * (k' - x))
    have e : (1 - δ) * x + (g k' t + (1 - δ) * (k' - x)) = (1 - δ) * k' + g k' t := by ring
    rw [stochInvest_rhs, e] at h
    exact h
  rw [hfoc]
  simp_rw [henv]

/-- Exercise 16.14(4), comparison with §7.8: writing `q = 1 + φ′(i)` (as in (7.62)), the
deterministic Euler equation `qₜ = (1 + r)⁻¹(f_k + (1 − δ)qₜ₊₁)` is
`f_k = (r + δ)qₜ − (1 − δ)(qₜ₊₁ − qₜ)`, the discrete form of `f′(k) = (r + δ)q − q̇`. -/
theorem exercise_16_14_4_compare {r δ fk q q' : ℝ} (hr : 0 < 1 + r)
    (h : q = (1 + r)⁻¹ * (fk + (1 - δ) * q')) : fk = (r + δ) * q - (1 - δ) * (q' - q) := by
  rw [inv_mul_eq_div, eq_div_iff hr.ne'] at h
  linarith

/-- A linear–quadratic instance of Exercise 16.14: one state, `f(k) = k`, `φ(i) = i²/2`,
`δ = 1/2`, `r = 1`; `V(k) = 4k/3 + 1/9` and `i = −1/3` satisfy the Bellman bound and attain it,
so the hypotheses of `exercise_16_14_4` hold, and so does its Euler equation. -/
theorem stochInvest_example :
    (∀ s k inv, stochInvest_rhs (fun k (_ : Unit) => k) (fun x => x ^ 2 / 2) (1 / 2) 1
      (fun _ _ => 1) (fun k _ => 4 / 3 * k + 1 / 9) k s inv ≤ 4 / 3 * k + 1 / 9) ∧
    (∀ s k, 4 / 3 * k + 1 / 9 = stochInvest_rhs (fun k (_ : Unit) => k) (fun x => x ^ 2 / 2)
      (1 / 2) 1 (fun _ _ => 1) (fun k _ => 4 / 3 * k + 1 / 9) k s (-1 / 3)) ∧
    (1 : ℝ) + (-1 / 3) = (1 + 1)⁻¹ * (1 + (1 - 1 / 2) * (1 + (-1 / 3))) := by
  refine ⟨fun s k inv => ?_, fun s k => ?_, by norm_num⟩
  · simp only [stochInvest_rhs, Finset.univ_unique, Finset.sum_singleton]
    nlinarith [sq_nonneg (inv + 1 / 3)]
  · simp only [stochInvest_rhs, Finset.univ_unique, Finset.sum_singleton]
    ring

end StochasticInvestment

end Acemoglu.StochasticDynamicProgramming
