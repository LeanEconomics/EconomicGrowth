/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import LeanEconomics.DynamicProgramming.Bellman

/-!
# Distributional conflict and growth with concave preferences (Acemoglu, §22.5*)

Acemoglu, *Introduction to Modern Economic Growth*, §22.5, MS pp. 969–975, and Exercises
22.16–22.18. Entrepreneurs and the elite have a strictly increasing, strictly concave utility
`U`; there are no financial markets, the elite cannot save, and capital fully depreciates.

The two recursive problems are parametric dynamic programs, conditioned on an arbitrary
best-response function `κ(k, τ, τ')` of the other entrepreneurs and an arbitrary elite policy
function `P(k)`. They are built as `LeanEconomics.DynamicProgram`s (bounded continuous reward on
a compact state space, Blackwell contraction, Berge's maximum theorem).

* `equation_22_35`: the Euler equation `U'(C_t) = β (1 − τ_{t+1}) f'(k_{t+1}) U'(C_{t+1})` at an
  interior optimum.
* `persistence_entrepreneurDP`: the problem (22.36)–(22.37), state `(k_i, k, τ, τ') ∈
  [0, k̄]² × [0, 1]²`, choice `k' ∈ [0, k̄]`, consumption `(1−τ) f(k_i) − k' − w(k, τ)`, next
  state `(k', κ(k, τ, τ'), τ', P(κ(k, τ, τ')))`.
* `proposition_22_18` (= `exercise_22_16`): for any continuous `κ` and `P`, the value function
  `V` exists, is the unique bounded continuous solution of (22.36), is continuous in all its
  arguments, and an optimal `k'` exists; `proposition_22_18_policy`: if moreover `U` is
  increasing and strictly concave and `f` concave, `V` is concave in own capital `k_i` and the
  optimal `k'(k_i, k, τ, τ')` is unique and continuous in all four arguments.
* `persistence_eliteDP`: the elite's problem (22.38), state `(k, τ)`, choice `τ' ∈ [0, 1]`;
  `proposition_22_19` (= `exercise_22_17`): `W` is uniquely defined and continuous.
* `equation_22_38_foc`, `equation_22_38_envelope_k`, `equation_22_38_envelope_tau`,
  `equation_22_38_euler`: the elite's first-order condition, the (corrected) envelope
  conditions and the combined condition, under the book's differentiability assumptions;
  `equation_22_38_envelope_printed_false`: the printed envelope condition for `W₁` (with
  `W₂ κ₁` in the continuation term) is false.
* `exercise_22_18`: log utility, `Y = A K^α`, yeoman producers: entrepreneurs save the fraction
  `αβ` of net output whatever the future taxes (budget and Euler equation verified), and the
  elite's Bellman equation `V(K) = max_τ ln(τ A K^α) + β V(αβ (1−τ) A K^α)` is solved by
  `V(K) = a + (α/(1−αβ)) ln K` with the unique optimal tax `τ = 1 − αβ` (guess and verify).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real LeanEconomics BoundedContinuousFunction
open scoped NNReal

section Euler

/-- Acemoglu, (22.35), MS p. 970: if `k'` is an interior maximiser of
`x ↦ U(C₀ − x) + β U((1 − τ') f(x) + Z)` (the terms of the entrepreneur's sequence problem that
involve `k_{t+1}`) and `U`, `f` are differentiable, then
`U'(C_t) = β (1 − τ') f'(k') U'(C_{t+1})` with `C_t = C₀ − k'`, `C_{t+1} = (1−τ') f(k') + Z`. -/
theorem equation_22_35 {U f : ℝ → ℝ} {β τ' C0 Z k' : ℝ}
    (hU1 : DifferentiableAt ℝ U (C0 - k')) (hU2 : DifferentiableAt ℝ U ((1 - τ') * f k' + Z))
    (hf : DifferentiableAt ℝ f k')
    (hmax : IsLocalMax (fun x => U (C0 - x) + β * U ((1 - τ') * f x + Z)) k') :
    deriv U (C0 - k') = β * (1 - τ') * deriv f k' * deriv U ((1 - τ') * f k' + Z) := by
  have h1 : HasDerivAt (fun x => U (C0 - x)) (deriv U (C0 - k') * (-1)) k' :=
    hU1.hasDerivAt.comp k' ((hasDerivAt_id k').const_sub C0)
  have h2 : HasDerivAt (fun x => U ((1 - τ') * f x + Z))
      (deriv U ((1 - τ') * f k' + Z) * ((1 - τ') * deriv f k')) k' :=
    hU2.hasDerivAt.comp k' ((hf.hasDerivAt.const_mul (1 - τ')).add_const Z)
  have := hmax.hasDerivAt_eq_zero (h1.add (h2.const_mul β))
  linarith

end Euler

section Entrepreneur

/-- Capital (and capital–labour ratio) values `[0, k̄]`. -/
abbrev persistence_I (kb : ℝ) : Type := ↥(Icc (0 : ℝ) kb)

/-- Tax rates `[0, 1]`. -/
abbrev persistence_J : Type := ↥(Icc (0 : ℝ) 1)

/-- The entrepreneur's state `(k_i, k, τ, τ')`. -/
abbrev persistence_S (kb : ℝ) : Type :=
  persistence_I kb × persistence_I kb × persistence_J × persistence_J

/-- Consumption (22.37) of an entrepreneur at state `s` choosing `k'`:
`(1 − τ) f(k_i) − k' − w(k, τ)` (the book divides by `θ^m`; that constant is absorbed in `w`
and `f`). -/
def persistence_cons {kb : ℝ} (f : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : persistence_S kb)
    (a : persistence_I kb) : ℝ :=
  (1 - s.2.2.1.val) * f s.1.val - a.val - w s.2.1.val s.2.2.1.val

/-- The entrepreneur's next state: `(k', κ(k, τ, τ'), τ', P(κ(k, τ, τ')))`. -/
def persistence_next {kb : ℝ}
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (s : persistence_S kb) (a : persistence_I kb) :
    persistence_S kb :=
  (a, κ (s.2.1, s.2.2.1, s.2.2.2), s.2.2.2, P (κ (s.2.1, s.2.2.1, s.2.2.2)))

/-- Acemoglu, (22.36)–(22.37), MS p. 972: the entrepreneur's problem as a dynamic program,
for given continuous `U`, `f`, `w`, best-response function `κ` and elite policy `P`. -/
noncomputable def persistence_entrepreneurDP (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P) :
    DynamicProgram (persistence_S kb) (persistence_I kb) where
  feasible _ := univ
  isCompact_feasible _ := isCompact_univ
  feasible_nonempty _ := ⟨⟨0, le_rfl, hkb⟩, trivial⟩
  upperHemicontinuous_feasible := upperHemicontinuous_const _
  lowerHemicontinuous_feasible := lowerHemicontinuous_const _
  reward := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => U (persistence_cons f w p.1 p.2), by
      have hw' : Continuous fun p : persistence_S kb × persistence_I kb =>
          w p.1.2.1.val p.1.2.2.1.val :=
        hw.comp ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
          continuous_fst))).prodMk (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
      unfold persistence_cons
      exact hU.comp ((((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))))).mul
        (hf.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).sub
        (continuous_subtype_val.comp continuous_snd)).sub hw')⟩
  transition := ⟨fun p => persistence_next κ P p.1 p.2, by
    have hk : Continuous fun p : persistence_S kb × persistence_I kb =>
        κ (p.1.2.1, p.1.2.2.1, p.1.2.2.2) :=
      hκ.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
    unfold persistence_next
    exact continuous_snd.prodMk (hk.prodMk
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        (hP.comp hk)))⟩
  discount := ⟨β, hβ0⟩
  discount_lt_one := by
    exact hβ1

/-- Acemoglu, Proposition 22.18, MS p. 973 (Exercise 22.16), existence part, with the missing
hypothesis added: `κ` and `P` continuous (the book says "for any `κ(·)` and `P(·)`"; without
continuity the right-hand side of (22.36) need not be continuous in the state). Then the value
function `V` solves (22.36), is the unique bounded continuous solution, is continuous in all its
arguments `(k_i, k, τ, τ')`, and an optimal `k'` exists at every state. -/
theorem proposition_22_18 (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P) :
    let D := persistence_entrepreneurDP kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP
    D.bellman D.valueFunction = D.valueFunction ∧
    (∀ v, D.bellman v = v → v = D.valueFunction) ∧ Continuous D.valueFunction ∧
    ∀ s, ∃ a, D.valueFunction s = U (persistence_cons f w s a) +
      β * D.valueFunction (persistence_next κ P s a) := by
  intro D
  refine ⟨D.bellman_valueFunction, fun v hv => D.eq_valueFunction hv,
    D.valueFunction.continuous, fun s => ?_⟩
  obtain ⟨a, -, ha⟩ := D.exists_optimal_policy s
  exact ⟨a, ha⟩

/-- Acemoglu, Exercise 22.16, MS p. 1015: prove Proposition 22.18 (existence and uniqueness). -/
theorem exercise_22_16 (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P) :
    let D := persistence_entrepreneurDP kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP
    ∀ v, D.bellman v = v → v = D.valueFunction :=
  (proposition_22_18 kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP).2.1

/-- The slice through own capital: `e ↦ (proj e, k, τ, τ')`. -/
noncomputable def persistence_slice {kb : ℝ} (hkb : 0 ≤ kb)
    (i : persistence_I kb × persistence_J × persistence_J) (e : ℝ) : persistence_S kb :=
  (projIcc 0 kb hkb e, i)

/-- Acemoglu, Proposition 22.18, MS p. 973, policy part, with the hypotheses that make it true:
`U` increasing and strictly concave, `f` concave on `[0, k̄]`. Then (1) `V` is concave in own
capital `k_i` for every `(k, τ, τ')`; (2) the optimal `k'` is unique at every state, and (3) the
optimal policy `k'(k_i, k, τ, τ')` is continuous in all its arguments (Berge's theorem with a
singleton argmax). -/
theorem proposition_22_18_policy (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P)
    (hUm : Monotone U) (hUc : StrictConcaveOn ℝ univ U) (hfc : ConcaveOn ℝ (Icc 0 kb) f) :
    let D := persistence_entrepreneurDP kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP
    (∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => D.valueFunction (persistence_slice hkb i e)) ∧
    ∃ pol : persistence_S kb → persistence_I kb, Continuous pol ∧
      ∀ s a, D.objective D.valueFunction s a ≤ D.objective D.valueFunction s (pol s) ∧
        (D.objective D.valueFunction s a = D.objective D.valueFunction s (pol s) → a = pol s) := by
  intro D
  -- the objective in terms of the real choice `x`
  have hobj : ∀ (v : persistence_S kb →ᵇ ℝ) s a, D.objective v s a =
      U (persistence_cons f w s a) + β * v (persistence_next κ P s a) := fun _ _ _ => rfl
  have hproj : ∀ a : persistence_I kb, projIcc 0 kb hkb a.val = a := fun a => projIcc_val _ a
  -- the Bellman operator preserves concavity along own-capital slices
  have hT : ∀ v : persistence_S kb →ᵇ ℝ,
      (∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => v (persistence_slice hkb i e)) →
      ∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => (D.bellman v) (persistence_slice hkb i e) := by
    intro v hv i
    refine ⟨convex_Icc 0 kb, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨ax, -, hax, -⟩ := D.exists_optimal_action v (persistence_slice hkb i x)
    obtain ⟨ay, -, hay, -⟩ := D.exists_optimal_action v (persistence_slice hkb i y)
    have hmix : a * ax.val + b * ay.val ∈ Icc (0 : ℝ) kb := by
      constructor
      · have := ax.2.1; have := ay.2.1; positivity
      · have := ax.2.2; have := ay.2.2; nlinarith
    set am : persistence_I kb := ⟨a * ax.val + b * ay.val, hmix⟩
    have hle : D.objective v (persistence_slice hkb i (a • x + b • y)) am ≤
        D.bellman v (persistence_slice hkb i (a • x + b • y)) := D.le_bellmanFn v trivial
    dsimp only
    rw [hax, hay]
    refine le_trans ?_ hle
    simp only [smul_eq_mul, hobj]
    -- consumption is jointly concave in `(k_i, k')`
    have hxm : a * x + b * y ∈ Icc (0 : ℝ) kb := (convex_Icc 0 kb) hx hy ha hb hab
    have hc : a * persistence_cons f w (persistence_slice hkb i x) ax +
        b * persistence_cons f w (persistence_slice hkb i y) ay ≤
        persistence_cons f w (persistence_slice hkb i (a * x + b * y)) am := by
      unfold persistence_cons persistence_slice
      simp only [projIcc_of_mem _ hx, projIcc_of_mem _ hy, projIcc_of_mem _ hxm, am]
      have hf' := hfc.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hf'
      have h1τ : 0 ≤ 1 - i.2.1.val := by linarith [i.2.1.2.2]
      have := mul_le_mul_of_nonneg_left hf' h1τ
      have hab' : b = 1 - a := by linarith
      subst hab'
      nlinarith
    have hU1 := hUc.concaveOn.2 (mem_univ (persistence_cons f w (persistence_slice hkb i x) ax))
      (mem_univ (persistence_cons f w (persistence_slice hkb i y) ay)) ha hb hab
    simp only [smul_eq_mul] at hU1
    have hU2 := hUm hc
    -- the continuation value is concave in the choice
    have hnext : ∀ (z : ℝ) (az : persistence_I kb), persistence_next κ P
        (persistence_slice hkb i z) az = persistence_slice hkb
          (κ (i.1, i.2.1, i.2.2), i.2.2, P (κ (i.1, i.2.1, i.2.2))) az.val := by
      intro z az
      unfold persistence_next persistence_slice; rw [hproj]
    have hv' := (hv (κ (i.1, i.2.1, i.2.2), i.2.2, P (κ (i.1, i.2.1, i.2.2)))).2 ax.2 ay.2 ha hb
      hab
    simp only [smul_eq_mul] at hv'
    simp only [hnext]
    have hβv := mul_le_mul_of_nonneg_left hv' hβ0
    nlinarith
  have hconc : ∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => D.valueFunction (persistence_slice hkb i e) :=
    Blackwell.forall_concaveOn_valueFunction (convex_Icc 0 kb)
      (persistence_slice hkb) D.blackwell D.discount_lt_one hT
  refine ⟨hconc, ?_⟩
  -- uniqueness of the maximiser: the objective is strictly concave in the choice
  have huniq : ∀ s (a₁ a₂ : persistence_I kb),
      (∀ a, D.objective D.valueFunction s a ≤ D.objective D.valueFunction s a₁) →
      D.objective D.valueFunction s a₂ = D.objective D.valueFunction s a₁ → a₂ = a₁ := by
    intro s a₁ a₂ hmax heq
    by_contra hne
    have hne' : a₁.val ≠ a₂.val := fun h => hne (Subtype.ext h).symm
    have hmix : (1 / 2 : ℝ) * a₁.val + 1 / 2 * a₂.val ∈ Icc (0 : ℝ) kb := by
      constructor
      · have := a₁.2.1; have := a₂.2.1; positivity
      · have := a₁.2.2; have := a₂.2.2; linarith
    set am : persistence_I kb := ⟨1 / 2 * a₁.val + 1 / 2 * a₂.val, hmix⟩
    have h := hmax am
    rw [hobj, hobj] at h heq
    -- strict concavity of `U` in consumption
    have hcm : persistence_cons f w s am = 1 / 2 * persistence_cons f w s a₁ +
        1 / 2 * persistence_cons f w s a₂ := by
      unfold persistence_cons; simp only [am]; ring
    have hcne : persistence_cons f w s a₁ ≠ persistence_cons f w s a₂ := by
      unfold persistence_cons; intro h'; apply hne'; linarith
    have hUs := hUc.2 (mem_univ _) (mem_univ _) hcne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hUs
    rw [← hcm] at hUs
    -- concavity of the continuation value in the choice
    have hnext : ∀ az : persistence_I kb, persistence_next κ P s az = persistence_slice hkb
        (κ (s.2.1, s.2.2.1, s.2.2.2), s.2.2.2, P (κ (s.2.1, s.2.2.1, s.2.2.2))) az.val := by
      intro az; unfold persistence_next persistence_slice; rw [hproj]
    have hv := (hconc (κ (s.2.1, s.2.2.1, s.2.2.2), s.2.2.2, P (κ (s.2.1, s.2.2.1, s.2.2.2)))).2
      a₁.2 a₂.2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hv
    simp only [hnext] at h heq
    have : (1 / 2 : ℝ) * a₁.val + 1 / 2 * a₂.val = am.val := rfl
    rw [this] at hv
    have hβv := mul_le_mul_of_nonneg_left hv hβ0
    nlinarith
  -- the policy
  choose pol hpol using fun s => D.exists_optimal_action D.valueFunction s
  refine ⟨pol, ?_, fun s a => ⟨(hpol s).2.2 a trivial, fun heq => huniq s (pol s) a
    (fun a' => (hpol s).2.2 a' trivial) heq⟩⟩
  apply continuous_of_upperHemicontinuous_singleton (D.upperHemicontinuous_argmax D.valueFunction)
  intro s
  ext a
  simp only [argmax, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨-, ha⟩
    apply huniq s (pol s) a (fun a' => (hpol s).2.2 a' trivial)
    exact le_antisymm ((hpol s).2.2 a trivial) (ha (mem_univ (pol s)))
  · rintro rfl
    exact ⟨trivial, fun a' _ => (hpol s).2.2 a' trivial⟩

/-- Non-vacuity of `proposition_22_18_policy`: `U(c) = −exp(−c)` is increasing and strictly
concave, `f(k) = k` is concave, with any continuous `w`, `κ`, `P`. -/
theorem proposition_22_18_instance :
    Monotone (fun c : ℝ => -Real.exp (-c)) ∧ StrictConcaveOn ℝ univ (fun c : ℝ => -Real.exp (-c)) ∧
    ConcaveOn ℝ (Icc 0 1) (fun k : ℝ => k) := by
  refine ⟨fun x y h => by simp only [neg_le_neg_iff]; exact Real.exp_le_exp.2 (by linarith), ?_,
    concaveOn_id (convex_Icc 0 1)⟩
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have h := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) (by intro h; apply hxy; linarith)
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * -x + b * -y = -(a * x + b * y) := by ring
  rw [e] at h
  linarith

end Entrepreneur

section Elite

/-- The elite's state `(k, τ)`. -/
abbrev persistence_T (kb : ℝ) : Type := persistence_I kb × persistence_J

/-- Acemoglu, (22.38), MS p. 974: the elite's problem
`W(k, τ | κ) = max_{τ'} U(τ f(k)) + β W(κ(k, τ, τ'), τ' | κ)` as a dynamic program (elite of
size one, no saving). -/
noncomputable def persistence_eliteDP (kb β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (U f : ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (hU : Continuous U) (hf : Continuous f) (hκ : Continuous κ) :
    DynamicProgram (persistence_T kb) persistence_J where
  feasible _ := univ
  isCompact_feasible _ := isCompact_univ
  feasible_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩, trivial⟩
  upperHemicontinuous_feasible := upperHemicontinuous_const _
  lowerHemicontinuous_feasible := lowerHemicontinuous_const _
  reward := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => U (p.1.2.val * f p.1.1.val), hU.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (hf.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))⟩
  transition := ⟨fun p => (κ (p.1.1, p.1.2, p.2), p.2),
    (hκ.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).prodMk continuous_snd⟩
  discount := ⟨β, hβ0⟩
  discount_lt_one := hβ1

/-- Acemoglu, Proposition 22.19, MS p. 974 (Exercise 22.17): for a continuous best-response
function `κ` (missing hypothesis: the book allows any `κ`) and continuous `U` on the relevant
consumption range (so `U(0)` must be finite, which fails for `U = ln`), the elite's value
function `W` of (22.38) is the unique bounded continuous solution and is continuous in
`(k, τ)`; an optimal announced tax `τ'` exists at every state. -/
theorem proposition_22_19 (kb β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (U f : ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (hU : Continuous U) (hf : Continuous f) (hκ : Continuous κ) :
    let D := persistence_eliteDP kb β hβ0 hβ1 U f κ hU hf hκ
    D.bellman D.valueFunction = D.valueFunction ∧
    (∀ v, D.bellman v = v → v = D.valueFunction) ∧ Continuous D.valueFunction ∧
    ∀ s : persistence_T kb, ∃ τ' : persistence_J, D.valueFunction s =
      U (s.2.val * f s.1.val) + β * D.valueFunction (κ (s.1, s.2, τ'), τ') := by
  intro D
  refine ⟨D.bellman_valueFunction, fun v hv => D.eq_valueFunction hv,
    D.valueFunction.continuous, fun s => ?_⟩
  obtain ⟨a, -, ha⟩ := D.exists_optimal_policy s
  exact ⟨a, ha⟩

/-- Acemoglu, Exercise 22.17, MS p. 1015: prove Proposition 22.19. -/
theorem exercise_22_17 (kb β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (U f : ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (hU : Continuous U) (hf : Continuous f) (hκ : Continuous κ) :
    let D := persistence_eliteDP kb β hβ0 hβ1 U f κ hU hf hκ
    ∀ v, D.bellman v = v → v = D.valueFunction :=
  (proposition_22_19 kb β hβ0 hβ1 U f κ hU hf hκ).2.1

/-- Acemoglu, MS p. 974, the elite's first-order condition: if the announced tax `τ'₀` is an
interior (local) maximiser of `τ' ↦ U(τ f(k)) + β W(κ(k, τ, τ'), τ')`, `W` is differentiable at
`(κ(k, τ, τ'₀), τ'₀)` with partial derivatives `W₁ = L(1, 0)`, `W₂ = L(0, 1)`, and `κ` has
derivative `κ₃` in `τ'`, then `W₂ + W₁ κ₃ = 0` (for `β > 0`). -/
theorem equation_22_38_foc {U f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ}
    {β k τ τ' κ3 : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} (hβ : 0 < β)
    (hW : HasFDerivAt (fun p : ℝ × ℝ => W p.1 p.2) L (κ k τ τ', τ'))
    (hκ : HasDerivAt (κ k τ) κ3 τ')
    (hmax : IsLocalMax (fun t => U (τ * f k) + β * W (κ k τ t) t) τ') :
    L (0, 1) + L (1, 0) * κ3 = 0 := by
  have hpath : HasDerivAt (fun t => (κ k τ t, t)) (κ3, 1) τ' := hκ.prodMk (hasDerivAt_id τ')
  have hcomp : HasDerivAt (fun t => W (κ k τ t) t) (L (κ3, 1)) τ' := by
    have := HasFDerivAt.comp_hasDerivAt (f := fun t => (κ k τ t, t)) τ' hW hpath
    exact this
  have hd := (hcomp.const_mul β).const_add (U (τ * f k))
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hL : L (κ3, 1) = L (1, 0) * κ3 + L (0, 1) := by
    have : ((κ3, 1) : ℝ × ℝ) = κ3 • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [this, L.map_add, L.map_smul, smul_eq_mul]; ring
  rw [hL] at h0
  have : β * (L (1, 0) * κ3 + L (0, 1)) = 0 := h0
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hβ.ne'
  · linarith

/-- Acemoglu, MS p. 974, the envelope condition for `W₁`, corrected. Suppose that at every
capital `x` near `k` announcing `τ'₀` is feasible, so
`W(x, τ) ≥ U(τ f(x)) + β W(κ(x, τ, τ'₀), τ'₀)`, with equality at `k` (where `τ'₀` is optimal).
If both sides are differentiable in the capital at `k` then
`W₁(k, τ) = τ f'(k) U'(τ f(k)) + β W₁(κ(k, τ, τ'₀), τ'₀) κ₁(k, τ, τ'₀)`, where `W₁` at the
continuation point is the derivative of `x ↦ W(x, τ'₀)` (the second argument `τ'₀` does not move
with `k`; the book writes `W₂` here). -/
theorem equation_22_38_envelope_k {U f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ}
    {β k τ τ' W1 W1' U' f' κ1 : ℝ} (hWk : HasDerivAt (fun x => W x τ) W1 k)
    (hU : HasDerivAt U U' (τ * f k)) (hf : HasDerivAt f f' k)
    (hκ : HasDerivAt (fun x => κ x τ τ') κ1 k) (hW' : HasDerivAt (fun x => W x τ') W1' (κ k τ τ'))
    (hge : ∀ᶠ x in nhds k, U (τ * f x) + β * W (κ x τ τ') τ' ≤ W x τ)
    (heq : W k τ = U (τ * f k) + β * W (κ k τ τ') τ') :
    W1 = τ * f' * U' + β * W1' * κ1 := by
  have hc : HasDerivAt (fun x => W (κ x τ τ') τ') (W1' * κ1) k :=
    HasDerivAt.comp (h := fun x => κ x τ τ') k hW' hκ
  have hu : HasDerivAt (fun x => U (τ * f x)) (U' * (τ * f')) k := hU.comp k (hf.const_mul τ)
  have hg : HasDerivAt (fun x => U (τ * f x) + β * W (κ x τ τ') τ')
      (U' * (τ * f') + β * (W1' * κ1)) k := hu.add (hc.const_mul β)
  have hmin : IsLocalMin (fun x => W x τ - (U (τ * f x) + β * W (κ x τ τ') τ')) k := by
    filter_upwards [hge] with x hx
    simp only [heq, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero (hWk.sub hg)
  linarith

/-- Acemoglu, MS p. 974, the envelope condition for `W₂`, corrected:
`W₂(k, τ) = f(k) U'(τ f(k)) + β W₁(κ(k, τ, τ'₀), τ'₀) κ₂(k, τ, τ'₀)` (the book writes `W₁` here
correctly but `W₂` in the other condition). -/
theorem equation_22_38_envelope_tau {U f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ}
    {β k τ τ' W2 W1' U' κ2 : ℝ} (hWt : HasDerivAt (fun t => W k t) W2 τ)
    (hU : HasDerivAt U U' (τ * f k))
    (hκ : HasDerivAt (fun t => κ k t τ') κ2 τ) (hW' : HasDerivAt (fun x => W x τ') W1' (κ k τ τ'))
    (hge : ∀ᶠ t in nhds τ, U (t * f k) + β * W (κ k t τ') τ' ≤ W k t)
    (heq : W k τ = U (τ * f k) + β * W (κ k τ τ') τ') :
    W2 = f k * U' + β * W1' * κ2 := by
  have hc : HasDerivAt (fun t => W (κ k t τ') τ') (W1' * κ2) τ :=
    HasDerivAt.comp (h := fun t => κ k t τ') τ hW' hκ
  have hu : HasDerivAt (fun t => U (t * f k)) (U' * (1 * f k)) τ :=
    hU.comp τ ((hasDerivAt_id τ).mul_const (f k))
  have hg : HasDerivAt (fun t => U (t * f k) + β * W (κ k t τ') τ')
      (U' * (1 * f k) + β * (W1' * κ2)) τ := hu.add (hc.const_mul β)
  have hmin : IsLocalMin (fun t => W k t - (U (t * f k) + β * W (κ k t τ') τ')) τ := by
    filter_upwards [hge] with t ht
    simp only [heq, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero (hWt.sub hg)
  linarith

/-- Acemoglu, MS p. 974–975, the combined condition for the elite's tax, corrected: with
`k₁ = κ(k, τ, τ')`, `k₂ = κ(k₁, τ', τ'')`, the first-order condition at `t` and the envelope
conditions at `(k₁, τ')` give
`[f(k₁) + τ' f'(k₁) κ₃(k, τ, τ')] U'(τ' f(k₁)) +
  β W₁(k₂, τ'') [κ₂(k₁, τ', τ'') + κ₁(k₁, τ', τ'') κ₃(k, τ, τ')] = 0`.
(The book prints `U'(τ f(k))` and `W₃`, an argument `W` does not have; the correct terms are
`U'(τ' f(k₁))` and `W₁`.) -/
theorem equation_22_38_euler {W1 W2 κ3 fk1 f'k1 U'1 τ' β W1n κ1n κ2n : ℝ}
    (hfoc : W2 + W1 * κ3 = 0) (henvk : W1 = τ' * f'k1 * U'1 + β * W1n * κ1n)
    (henvt : W2 = fk1 * U'1 + β * W1n * κ2n) :
    (fk1 + τ' * f'k1 * κ3) * U'1 + β * W1n * (κ2n + κ1n * κ3) = 0 := by
  rw [henvk, henvt] at hfoc; linarith

/-- The utility of the counterexample, `U(c) = c − c²/4` (increasing and strictly concave on
`[0, 2]`). -/
noncomputable def persistence_Uex (c : ℝ) : ℝ := c - c ^ 2 / 4

/-- The elite's value in the counterexample (`f(k) = k`, `κ(k, τ, τ') = k`, `β = 1/2`):
`W(k, τ) = U(τ k) + U(k)`. -/
noncomputable def persistence_Wex (k τ : ℝ) : ℝ := persistence_Uex (τ * k) + persistence_Uex k

theorem persistence_Uex_hasDerivAt (c : ℝ) : HasDerivAt persistence_Uex (1 - c / 2) c := by
  have h : HasDerivAt (fun x : ℝ => x - x ^ 2 / 4) (1 - (2 : ℕ) * c ^ (2 - 1) / 4) c :=
    (hasDerivAt_id c).sub ((hasDerivAt_pow 2 c).div_const 4)
  exact h.congr_deriv (by norm_num; ring)

/-- In the counterexample `W` solves (22.38) on `[0, 1]²`: announcing `τ' = 1` is optimal. -/
theorem persistence_Wex_bellman {k τ : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun t => persistence_Uex (τ * k) + 1 / 2 * persistence_Wex k t) '' Icc 0 1)
      (persistence_Wex k τ) := by
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
  · simp only [persistence_Wex, one_mul]; ring
  · rintro _ ⟨t, ht, rfl⟩
    simp only [persistence_Wex, persistence_Uex]
    have h1 : t * k ≤ k := by nlinarith [ht.2, hk.1]
    have h2 : 0 ≤ t * k := mul_nonneg ht.1 hk.1
    nlinarith [hk.2]

/-- Acemoglu, MS p. 974: the printed envelope condition
`W₁(k, τ) = τ f'(k) U'(τ f(k)) + β W₂(κ(k, τ, τ'), τ') κ₁(k, τ, τ')` is false. In the example
(`U(c) = c − c²/4`, `f(k) = k`, `κ = k`, `β = 1/2`, `W(k, τ) = U(τk) + U(k)`, optimal `τ' = 1`)
at `k = τ = 1/2` the left side is `19/16` and the printed right side `5/8`; the corrected
condition (`equation_22_38_envelope_k`, with `W₁`) gives `19/16`. -/
theorem equation_22_38_envelope_printed_false :
    deriv (fun x => persistence_Wex x (1 / 2)) (1 / 2) = 19 / 16 ∧
    1 / 2 * 1 * deriv persistence_Uex (1 / 2 * (1 / 2)) +
        1 / 2 * deriv (fun y => persistence_Wex (1 / 2) y) 1 * 1 = 5 / 8 ∧
    1 / 2 * 1 * deriv persistence_Uex (1 / 2 * (1 / 2)) +
        1 / 2 * deriv (fun x => persistence_Wex x 1) (1 / 2) * 1 = 19 / 16 := by
  have hW1 : ∀ τ k : ℝ, HasDerivAt (fun x => persistence_Wex x τ)
      ((1 - τ * k / 2) * τ + (1 - k / 2)) k := by
    intro τ k
    have h : HasDerivAt (fun x => persistence_Uex (τ * x) + persistence_Uex x)
        ((1 - τ * k / 2) * (τ * 1) + (1 - k / 2)) k :=
      ((persistence_Uex_hasDerivAt (τ * k)).comp k ((hasDerivAt_id k).const_mul τ)).add
        (persistence_Uex_hasDerivAt k)
    exact h.congr_deriv (by ring)
  have hW2 : ∀ τ k : ℝ, HasDerivAt (fun t => persistence_Wex k t) ((1 - τ * k / 2) * k) τ := by
    intro τ k
    have h : HasDerivAt (fun t => persistence_Uex (t * k) + persistence_Uex k)
        ((1 - τ * k / 2) * k + 0) τ :=
      (HasDerivAt.comp (h := fun t => t * k) τ (persistence_Uex_hasDerivAt (τ * k))
        (hasDerivAt_mul_const k)).add (hasDerivAt_const τ (persistence_Uex k))
    exact h.congr_deriv (by ring)
  rw [(hW1 (1 / 2) (1 / 2)).deriv, (hW2 1 (1 / 2)).deriv, (hW1 1 (1 / 2)).deriv,
    (persistence_Uex_hasDerivAt _).deriv]
  norm_num

end Elite

section LogCobbDouglas

variable {α β A : ℝ}

/-- Exercise 22.18: capital accumulation when producers save the fraction `αβ` of net output:
`K(t+1) = αβ (1 − τ(t)) A K(t)^α`. -/
noncomputable def persistence_K (α β A K0 : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => α * β * (1 - τ t) * A * persistence_K α β A K0 τ t ^ α

/-- Exercise 22.18, MS p. 1015, producers: for any tax sequence `τ(t) < 1` and `K(0) > 0`,
saving the fraction `αβ` of net output `Y^N(t) = (1 − τ(t)) A K(t)^α` satisfies the budget
constraint and the log-utility Euler equation
`1/C(t) = β (1 − τ(t+1)) α A K(t+1)^{α−1} / C(t+1)`, with `C(t) = (1 − αβ) Y^N(t)`: the
saving rate does not depend on future taxes. -/
theorem exercise_22_18_producers {K0 : ℝ} {τ : ℕ → ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hA : 0 < A) (hK0 : 0 < K0) (hτ : ∀ t, τ t < 1) (t : ℕ) :
    let K := persistence_K α β A K0 τ
    let C := fun s => (1 - α * β) * ((1 - τ s) * A * K s ^ α)
    0 < K t ∧ C t + K (t + 1) = (1 - τ t) * A * K t ^ α ∧
      C (t + 1) = β * (1 - τ (t + 1)) * α * A * K (t + 1) ^ (α - 1) * C t := by
  intro K C
  have hpos : ∀ s, 0 < K s := by
    intro s
    induction s with
    | zero => exact hK0
    | succ n ih =>
      simp only [K, persistence_K]
      have := hτ n
      have : 0 < 1 - τ n := by linarith
      have : 0 < persistence_K α β A K0 τ n ^ α := Real.rpow_pos_of_pos ih α
      positivity
  refine ⟨hpos t, ?_, ?_⟩
  · simp only [C, K, persistence_K]; ring
  · have hK1 : K (t + 1) = α * β * (1 - τ t) * A * K t ^ α := rfl
    have e : K (t + 1) ^ α = K (t + 1) ^ (α - 1) * K (t + 1) := by
      rw [← Real.rpow_add_one (hpos (t + 1)).ne']; ring_nf
    have e2 : K (t + 1) ^ (α - 1) * K (t + 1) =
        K (t + 1) ^ (α - 1) * (α * β * (1 - τ t) * A * K t ^ α) :=
      congrArg (K (t + 1) ^ (α - 1) * ·) hK1
    simp only [C]
    rw [e, e2]
    ring

/-- The elite's value in Exercise 22.18: `V(K) = a + b ln K`, `b = α/(1−αβ)`,
`a = [ln((1−αβ) A) + β b ln((αβ)² A)]/(1−β)`. -/
noncomputable def persistence_Vlog (α β A K : ℝ) : ℝ :=
  (Real.log ((1 - α * β) * A) + β * (α / (1 - α * β)) * Real.log ((α * β) ^ 2 * A)) / (1 - β) +
    α / (1 - α * β) * Real.log K

/-- Exercise 22.18, MS p. 1015, elite: the guess `V(K) = a + (α/(1−αβ)) ln K` solves the elite's
Bellman equation `V(K) = max_{τ ∈ (0, 1)} ln(τ A K^α) + β V(αβ (1−τ) A K^α)` (they consume the
revenue `τ A K^α`; next period's capital is the producers' saving), with the unique optimal tax
`τ = 1 − αβ`, constant (trivially a function of `Y^N`). -/
theorem exercise_22_18 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hA : 0 < A)
    {K : ℝ} (hK : 0 < K) :
    Real.log ((1 - α * β) * A * K ^ α) +
        β * persistence_Vlog α β A (α * β * (1 - (1 - α * β)) * A * K ^ α) =
      persistence_Vlog α β A K ∧
    ∀ τ ∈ Ioo (0 : ℝ) 1, τ ≠ 1 - α * β →
      Real.log (τ * A * K ^ α) + β * persistence_Vlog α β A (α * β * (1 - τ) * A * K ^ α) <
        persistence_Vlog α β A K := by
  have hab : 0 < α * β := mul_pos hα hβ
  have hab1 : α * β < 1 := by nlinarith
  have hs : 0 < 1 - α * β := by linarith
  have hβ' : 0 < 1 - β := by linarith
  have hKa : 0 < K ^ α := Real.rpow_pos_of_pos hK α
  set b := α / (1 - α * β) with hb
  have hbeq : b = α + α * β * b := by rw [hb]; field_simp; ring
  have hlogK : Real.log (K ^ α) = α * Real.log K := Real.log_rpow hK α
  -- objective = ln τ + βb ln(1−τ) + M
  set M := Real.log A + α * Real.log K + β * ((Real.log ((1 - α * β) * A) +
      β * b * Real.log ((α * β) ^ 2 * A)) / (1 - β)) +
      β * b * (Real.log (α * β) + Real.log A + α * Real.log K) with hM
  have hobj : ∀ τ ∈ Ioo (0 : ℝ) 1, Real.log (τ * A * K ^ α) +
      β * persistence_Vlog α β A (α * β * (1 - τ) * A * K ^ α) =
      Real.log τ + β * b * Real.log (1 - τ) + M := by
    intro τ hτ
    have h1 : 0 < 1 - τ := by linarith [hτ.2]
    have L1 : Real.log (τ * A * K ^ α) = Real.log τ + Real.log A + α * Real.log K := by
      rw [Real.log_mul (mul_pos hτ.1 hA).ne' hKa.ne', Real.log_mul hτ.1.ne' hA.ne', hlogK]
    have L2 : Real.log (α * β * (1 - τ) * A * K ^ α) =
        Real.log (α * β) + Real.log (1 - τ) + Real.log A + α * Real.log K := by
      rw [Real.log_mul (mul_pos (mul_pos hab h1) hA).ne' hKa.ne',
        Real.log_mul (mul_pos hab h1).ne' hA.ne', Real.log_mul hab.ne' h1.ne', hlogK]
    unfold persistence_Vlog
    rw [← hb, L1, L2, hM]
    ring
  have hV : persistence_Vlog α β A K =
      Real.log (1 - α * β) + β * b * Real.log (1 - (1 - α * β)) + M := by
    have q1 : Real.log ((1 - α * β) * A) = Real.log (1 - α * β) + Real.log A :=
      Real.log_mul hs.ne' hA.ne'
    have q2 : Real.log ((α * β) ^ 2 * A) = 2 * Real.log (α * β) + Real.log A := by
      rw [Real.log_mul (by positivity) hA.ne', Real.log_pow]; push_cast; ring
    have hbK : b * Real.log K = α * Real.log K + α * β * b * Real.log K := by
      linear_combination Real.log K * hbeq
    unfold persistence_Vlog
    rw [← hb, hbK, hM, show (1 : ℝ) - (1 - α * β) = α * β by ring, q1, q2]
    field_simp
    ring
  have hτs : (1 - α * β) ∈ Ioo (0 : ℝ) 1 := ⟨hs, by linarith⟩
  refine ⟨by rw [hobj _ hτs, hV], fun τ hτ hne => ?_⟩
  rw [hobj τ hτ, hV]
  -- `ln τ + βb ln(1−τ)` is maximised uniquely at `τ = 1 − αβ`
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  have hsne : (1 - α * β) ≠ 0 := hs.ne'
  have l1 := Real.log_lt_sub_one_of_pos (div_pos hτ.1 hs) (by
    intro h; apply hne; rw [div_eq_one_iff_eq hsne] at h; exact h)
  have l2 := Real.log_le_sub_one_of_pos (div_pos h1 hab)
  rw [Real.log_div hτ.1.ne' hs.ne'] at l1
  rw [Real.log_div h1.ne' hab.ne'] at l2
  have hβb : 0 ≤ β * b := by rw [hb]; positivity
  have key : β * b * ((1 - τ) / (α * β) - 1) + (τ / (1 - α * β) - 1) = 0 := by
    have := hα.ne'; have := hβ.ne'
    have h' : 1 - β * α ≠ 0 := by rw [mul_comm]; exact hsne
    rw [hb]; field_simp; ring
  have := mul_le_mul_of_nonneg_left l2 hβb
  rw [show (1 : ℝ) - (1 - α * β) = α * β by ring]
  nlinarith

end LogCobbDouglas

end Acemoglu.PoliticalEconomy
