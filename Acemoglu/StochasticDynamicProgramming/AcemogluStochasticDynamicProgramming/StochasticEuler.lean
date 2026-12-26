/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import StochasticDP
import DeterministicDP.EulerEquations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Stochastic Euler equations (Acemoglu §16.3)

The shock `z` follows a Markov chain on a finite set `Z` with transition kernel `Q`
(`Q z {z'} = q_{z'z}`). Plans are SLP's history-indexed plans `x̃[zᵗ]`
(`StokeyLucasPrescott.StochasticDP.Plan`): `π t h` is the choice `x(t+1)` after the history
`h = (z(1), …, z(t))` (with `z(0)` given), and the book's Problem B1 is
`Model.first Q G U β` with expected values `uN`, `planValue` and the supremum `vStar`
(expectations are integrals against SLP's history measures `hist Q t z₀`; for a finite chain
they are finite sums). `D_xU` and `D_yU` are `Fx D` and `Fy D` of the derivative `D` of
`U(·, ·, z)` (SLP `DeterministicDP`).

* `equation_16_16`: the first-order condition (16.16) at an interior maximizer of the Bellman
  objective, differentiating under the (finite) expectation.
* `equation_16_18`: (16.16) and the envelope condition (16.17) give the canonical stochastic
  Euler equation; the envelope condition (16.17) is `equation_16_17` (from `theorem_16_13`) in
  the module `GeneralMarkov`.
* `theorem_16_8`: **Euler equations (16.18) and the transversality condition (16.19) are
  sufficient** for optimality in Problem B1, when `X ⊂ ℝᴷ₊` (corrected).
* `theorem_16_8_printed_false`: without `X ⊂ ℝᴷ₊` the theorem is false, even with all of
  Assumptions 16.1–16.5: a deterministic (one-state) cake-eating problem on `X = [−1, 1]` with a
  strictly concave, strictly increasing, bounded, `C¹` payoff has an interior plan satisfying
  (16.18) and (16.19) that a feasible plan going into negative states beats.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Filter Topology Set
open StokeyLucasPrescott.StochasticDP StokeyLucasPrescott.DeterministicDP

section StochasticEuler

variable {Z : Type*} [MeasurableSpace Z] [Finite Z] [MeasurableSingletonClass Z]

/-- **Acemoglu, (16.16), MS p. 627.** Let `Z` be finite and `y*` maximize
`y ↦ U(x, y, z) + βE[V(y, z′) | z]` over `G(x, z)`, with `G(x, z)` a neighbourhood of `y*`.
If `U(x, ·, z)` has derivative `D_yU` and each `V(·, z′)` has derivative `D_xV(y*, z′)` at
`y*`, then `D_yU(x, y*, z) + βE[D_xV(y*, z′) | z] = 0`. -/
theorem equation_16_16 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Kernel Z Z) [IsMarkovKernel Q] {β : ℝ} {U : E → ℝ} {V : E × Z → ℝ} {z : Z}
    {ystar : E} {Gxz : Set E} (hint : Gxz ∈ 𝓝 ystar)
    (hmax : ∀ y ∈ Gxz, U y + β * ∫ z', V (y, z') ∂Q z ≤ U ystar + β * ∫ z', V (ystar, z') ∂Q z)
    {DyU : E →L[ℝ] ℝ} (hU : HasFDerivAt U DyU ystar) {DV : Z → E →L[ℝ] ℝ}
    (hV : ∀ z', HasFDerivAt (fun y => V (y, z')) (DV z') ystar) (v : E) :
    DyU v + β * ∫ z', DV z' v ∂Q z = 0 := by
  have : Fintype Z := Fintype.ofFinite Z
  have hsum : ∀ y : E, ∫ z', V (y, z') ∂Q z = ∑ z', (Q z).real {z'} * V (y, z') := fun y => by
    rw [integral_fintype Integrable.of_finite]
    rfl
  have hD : HasFDerivAt (fun y => U y + β * ∑ z', (Q z).real {z'} * V (y, z'))
      (DyU + β • ∑ z', (Q z).real {z'} • DV z') ystar := by
    refine hU.add ?_
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun z' _ => ?_) β
    exact (hV z').const_mul _
  have hloc : IsLocalMax (fun y => U y + β * ∑ z', (Q z).real {z'} * V (y, z')) ystar :=
    Filter.mem_of_superset hint fun y hy => by
      simp only [mem_ofPred_eq, ← hsum]
      exact hmax y hy
  have h0 := congrArg (fun L : E →L[ℝ] ℝ => L v) (hloc.hasFDerivAt_eq_zero hD)
  simp only [add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    zero_apply] at h0
  rw [integral_fintype Integrable.of_finite]
  simpa only [smul_eq_mul] using h0

omit [Finite Z] [MeasurableSingletonClass Z] in
/-- **Acemoglu, (16.16)–(16.18), MS p. 627.** If the policy `π` satisfies the first-order
condition (16.16) `D_yU(x, π(x, z), z) + βE[D_xV(π(x, z), z′) | z] = 0` and the envelope condition
(16.17) `D_xV(x, z) = D_xU(x, π(x, z), z)` (Theorem 16.6), then the canonical stochastic Euler
equation `D_yU(x, π(x, z), z) + βE[D_xU(π(x, z), π(π(x, z), z′), z′) | z] = 0` holds. Here
`DU s` is the derivative of `U(·, ·, z)` at `(x, π(x, z))`, `s = (x, z)`. -/
theorem equation_16_18 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Kernel Z Z) {β : ℝ} {pol : E × Z → E} {DU : E × Z → E × E →L[ℝ] ℝ}
    {DV : E × Z → E →L[ℝ] ℝ}
    (hfoc : ∀ s v, Fy (DU s) v + β * ∫ z', DV (pol s, z') v ∂Q s.2 = 0)
    (henv : ∀ s v, DV s v = Fx (DU s) v) (s : E × Z) (v : E) :
    Fy (DU s) v + β * ∫ z', Fx (DU (pol s, z')) v ∂Q s.2 = 0 := by
  simp only [← henv]
  exact hfoc s v

variable {K : ℕ}

/-- The finite-horizon bound behind Theorem 16.8: with supergradients `D t h` along `x*` and
the Euler equations (16.18), every feasible plan `x` satisfies
`∑_{t<T} βᵗE[U(x)] − ∑_{t<T} βᵗE[U(x*)] ≤ −βᵀE[D_xU(x*_T) · (x_T − x*_T)]`. -/
theorem stochEuler_bound (Q : Kernel Z Z) [IsMarkovKernel Q]
    (G : (Fin K → ℝ) × Z → Set (Fin K → ℝ)) (U : (Fin K → ℝ) × (Fin K → ℝ) × Z → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (s₀ : (Fin K → ℝ) × Z) (xs π : Plan (Fin K → ℝ) Z)
    (D : (t : ℕ) → (Fin t → Z) → (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] ℝ)
    (hsup : ∀ t h, ret (Model.first Q G U β) s₀ π t h ≤ ret (Model.first Q G U β) s₀ xs t h +
      D t h (xState (Model.first Q G U β) s₀ π t h - xState (Model.first Q G U β) s₀ xs t h,
        π t h - xs t h))
    (heuler : ∀ t (h : Fin t → Z) v,
      Fy (D t h) v + β * ∫ z', Fx (D (t + 1) (Fin.snoc h z')) v ∂Q (lastState s₀.2 h) = 0)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret (Model.first Q G U β) s₀ π t h ∂hist Q t s₀.2 -
      ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret (Model.first Q G U β) s₀ xs t h ∂hist Q t s₀.2 ≤
      -(β ^ T * ∫ h, Fx (D T h) (xState (Model.first Q G U β) s₀ π T h -
        xState (Model.first Q G U β) s₀ xs T h) ∂hist Q T s₀.2) := by
  set M := Model.first Q G U β
  induction T with
  | zero =>
    have h0 : ∀ h : Fin 0 → Z, xState M s₀ π 0 h - xState M s₀ xs 0 h = 0 := fun h => by
      simp [xState]
    simp [h0, Fx, Prod.mk_zero_zero]
  | succ T ih =>
    have := ex_8_8a Q T
    have := ex_8_8a Q (T + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set dT : (Fin T → Z) → ℝ := fun h => Fx (D T h) (xState M s₀ π T h - xState M s₀ xs T h)
    set eT : (Fin T → Z) → ℝ := fun h => Fy (D T h) (π T h - xs T h)
    -- integrate the supergradient inequality
    have hstep : ∫ h, ret M s₀ π T h ∂hist Q T s₀.2 - ∫ h, ret M s₀ xs T h ∂hist Q T s₀.2 ≤
        ∫ h, dT h ∂hist Q T s₀.2 + ∫ h, eT h ∂hist Q T s₀.2 := by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite,
        ← integral_add Integrable.of_finite Integrable.of_finite]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun h => ?_
      have := hsup T h
      rw [apply_eq_Fx_add_Fy] at this
      simp only [dT, eT]
      linarith
    -- the Euler equation and the last-date decomposition
    have heul : ∫ h, eT h ∂hist Q T s₀.2 =
        -(β * ∫ h, Fx (D (T + 1) h) (xState M s₀ π (T + 1) h - xState M s₀ xs (T + 1) h)
          ∂hist Q (T + 1) s₀.2) := by
      rw [ex_8_8c_last Q T s₀.2 Integrable.of_finite, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      have := heuler T h (π T h - xs T h)
      simp only [eT]
      have hx : ∀ (ρ : Plan (Fin K → ℝ) Z) (z' : Z),
          xState M s₀ ρ (T + 1) (Fin.snoc h z') = ρ T h := fun ρ z' => by
        simp [M, xState, Fin.init_snoc]
      simp only [hx]
      linarith
    have hb : 0 ≤ β ^ T := pow_nonneg hβ T
    have h1 := mul_le_mul_of_nonneg_left hstep hb
    rw [heul] at h1
    rw [pow_succ]
    nlinarith

/-- **Acemoglu, Theorem 16.8 (Euler equations and the transversality condition), MS p. 628,
corrected.** Let `Z` be finite, `X ⊂ ℝᴷ₊` (all choices `G(x, z)` and `x(0)` nonnegative: the
corrected hypothesis), `U(·, ·, z)` concave on the graph of `G(·, z)` (Assumption 16.3),
differentiable along the feasible plan `x*` with derivative `D t h` at
`(x̃*[zᵗ⁻¹], x̃*[zᵗ], z(t))` (Assumption 16.5) and `D_xU ≥ 0` (Assumption 16.4). If `x*`
satisfies the stochastic Euler equations (16.18) after every history and the transversality
condition (16.19) from `z(0)`, then no feasible plan is eventually ahead of `x*` by more than
any `ε > 0`; if every feasible plan has a finite expected value (Assumption 16.1), `x*` is
optimal: its value is the supremum `V*(x(0), z(0))` of Problem B1. (Interiority
`x̃*[zᵗ] ∈ Int G` is not needed for sufficiency.) -/
theorem theorem_16_8 (Q : Kernel Z Z) [IsMarkovKernel Q]
    (G : (Fin K → ℝ) × Z → Set (Fin K → ℝ)) (U : (Fin K → ℝ) × (Fin K → ℝ) × Z → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (s₀ : (Fin K → ℝ) × Z) (hX0 : 0 ≤ s₀.1) (hX : ∀ s, ∀ y ∈ G s, 0 ≤ y)
    (hconc : ∀ z, ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) | p.2 ∈ G (p.1, z)}
      fun p => U (p.1, p.2, z))
    {xs : Plan (Fin K → ℝ) Z} (hxs : IsFeasible (Model.first Q G U β) s₀ xs)
    (D : (t : ℕ) → (Fin t → Z) → (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] ℝ)
    (hd : ∀ t h, HasFDerivAt (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      U (p.1, p.2, lastState s₀.2 h)) (D t h) (xState (Model.first Q G U β) s₀ xs t h, xs t h))
    (hFx : ∀ t h v, 0 ≤ v → 0 ≤ Fx (D t h) v)
    (heuler : ∀ t (h : Fin t → Z) v,
      Fy (D t h) v + β * ∫ z', Fx (D (t + 1) (Fin.snoc h z')) v ∂Q (lastState s₀.2 h) = 0)
    (htvc : Tendsto (fun t => β ^ t * ∫ h, Fx (D t h) (xState (Model.first Q G U β) s₀ xs t h)
      ∂hist Q t s₀.2) atTop (𝓝 0)) :
    (∀ π, IsFeasible (Model.first Q G U β) s₀ π → ∀ ε > 0, ∀ᶠ n in atTop,
      uN (Model.first Q G U β) s₀ π n ≤ uN (Model.first Q G U β) s₀ xs n + ε) ∧
    ((∀ π, IsFeasible (Model.first Q G U β) s₀ π →
        ∃ L : ℝ, Tendsto (uN (Model.first Q G U β) s₀ π) atTop (𝓝 L)) →
      (∀ π, IsFeasible (Model.first Q G U β) s₀ π →
        planValue (Model.first Q G U β) s₀ π ≤ planValue (Model.first Q G U β) s₀ xs) ∧
      vStar (Model.first Q G U β) s₀ = planValue (Model.first Q G U β) s₀ xs) := by
  set M := Model.first Q G U β
  -- states of feasible plans are nonnegative
  have hpos : ∀ π, IsFeasible M s₀ π → ∀ t h, 0 ≤ xState M s₀ π t h := fun π hπ t h => by
    rcases t with _ | t
    · exact hX0
    · exact hX _ _ (hπ.2 t (Fin.init h))
  -- the bound `S(x, T) ≤ S(x*, T) + βᵀE[D_xU(x*_T) · x*_T]`
  have hbound : ∀ π, IsFeasible M s₀ π → ∀ T,
      ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret M s₀ π t h ∂hist Q t s₀.2 ≤
        ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret M s₀ xs t h ∂hist Q t s₀.2 +
          β ^ T * ∫ h, Fx (D T h) (xState M s₀ xs T h) ∂hist Q T s₀.2 := fun π hπ T => by
    have := ex_8_8a Q T
    have hsup : ∀ t h, ret M s₀ π t h ≤ ret M s₀ xs t h +
        D t h (xState M s₀ π t h - xState M s₀ xs t h, π t h - xs t h) := fun t h => by
      have hmem : ∀ ρ : Plan (Fin K → ℝ) Z, IsFeasible M s₀ ρ →
          (xState M s₀ ρ t h, ρ t h) ∈
            {p : (Fin K → ℝ) × (Fin K → ℝ) | p.2 ∈ G (p.1, lastState s₀.2 h)} :=
        fun ρ hρ => hρ.2 t h
      have := concave_le_fderiv (hconc (lastState s₀.2 h)) (hmem xs hxs) (hmem π hπ) (hd t h)
      simpa [ret, state, M] using this
    have h1 := stochEuler_bound Q G U hβ s₀ xs π D hsup heuler T
    have h2 : 0 ≤ β ^ T * ∫ h, Fx (D T h) (xState M s₀ π T h) ∂hist Q T s₀.2 :=
      mul_nonneg (pow_nonneg hβ T) (integral_nonneg fun h => hFx T h _ (hpos π hπ T h))
    have h3 : ∫ h, Fx (D T h) (xState M s₀ π T h - xState M s₀ xs T h) ∂hist Q T s₀.2 =
        ∫ h, Fx (D T h) (xState M s₀ π T h) ∂hist Q T s₀.2 -
          ∫ h, Fx (D T h) (xState M s₀ xs T h) ∂hist Q T s₀.2 := by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp [Fx, ← map_sub]
    rw [h3, mul_sub] at h1
    linarith
  have hcatch : ∀ π, IsFeasible M s₀ π → ∀ ε > 0, ∀ᶠ n in atTop,
      uN M s₀ π n ≤ uN M s₀ xs n + ε := fun π hπ ε hε => by
    have ht := (htvc.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hε)
    filter_upwards [ht] with n hn
    simp only [Function.comp_apply] at hn
    have := hbound π hπ (n + 1)
    simp only [uN, M] at this ⊢
    linarith
  refine ⟨hcatch, fun hconv => ?_⟩
  have hle : ∀ π, IsFeasible M s₀ π → planValue M s₀ π ≤ planValue M s₀ xs := fun π hπ => by
    obtain ⟨L, hL⟩ := hconv π hπ
    obtain ⟨L', hL'⟩ := hconv xs hxs
    rw [planValue_eq M ((continuous_coe_real_ereal.tendsto _).comp hL),
      planValue_eq M ((continuous_coe_real_ereal.tendsto _).comp hL')]
    refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε => ?_)
    exact le_of_tendsto_of_tendsto hL (hL'.add_const ε) (hcatch π hπ ε hε)
  refine ⟨hle, le_antisymm (iSup₂_le hle) ?_⟩
  exact le_iSup₂ (f := fun π (_ : IsFeasible M s₀ π) => planValue M s₀ π) xs hxs

end StochasticEuler

section StochasticEulerCounterexample

/-- The payoff of the counterexample to the printed Theorem 16.8:
`U(x, y) = 4√(x − y) − (x − y)²/20 − (21/80)x²` (consumption `c = x − y` out of a cake `x`). -/
noncomputable def stochEuler_U (x y : ℝ) : ℝ :=
  4 * √(x - y) - (x - y) ^ 2 / 20 - 21 / 80 * x ^ 2

/-- `D_xU(x, y) = 2/√(x − y) − (x − y)/10 − (21/40)x`. -/
noncomputable def stochEuler_Ux (x y : ℝ) : ℝ := 2 / √(x - y) - (x - y) / 10 - 21 / 40 * x

/-- `D_yU(x, y) = −2/√(x − y) + (x − y)/10`. -/
noncomputable def stochEuler_Uy (x y : ℝ) : ℝ := -(2 / √(x - y)) + (x - y) / 10

/-- The Euler path `x*(t) = (1/3)(1/4)ᵗ`, consuming `c*(t) = (1/4)ᵗ⁺¹`. -/
noncomputable def stochEuler_xstar (t : ℕ) : ℝ := 1 / 3 * (1 / 4) ^ t

/-- The better plan: consume `3/4` more at date `0`, then follow `x*` shifted down by `3/4`. -/
noncomputable def stochEuler_xhat : ℕ → ℝ
  | 0 => 1 / 3
  | t + 1 => stochEuler_xstar (t + 1) - 3 / 4

theorem stochEuler_xstar_pow (t : ℕ) :
    stochEuler_xstar t = 1 / 3 * ((1 / 2 : ℝ) ^ t) ^ 2 := by
  have h4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [stochEuler_xstar, h4, ← pow_mul, ← pow_mul, mul_comm 2 t]

theorem stochEuler_cons (t : ℕ) :
    stochEuler_xstar t - stochEuler_xstar (t + 1) = ((1 / 2 : ℝ) ^ t / 2) ^ 2 := by
  rw [stochEuler_xstar_pow, stochEuler_xstar_pow, pow_succ]
  ring

theorem stochEuler_sqrt_cons (t : ℕ) :
    √(stochEuler_xstar t - stochEuler_xstar (t + 1)) = (1 / 2 : ℝ) ^ t / 2 := by
  rw [stochEuler_cons, Real.sqrt_sq (by positivity)]

theorem stochEuler_xstar_nonneg (t : ℕ) : 0 ≤ stochEuler_xstar t := by
  unfold stochEuler_xstar; positivity

theorem stochEuler_xstar_le (t : ℕ) : stochEuler_xstar t ≤ 1 / 3 := by
  unfold stochEuler_xstar
  have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem stochEuler_xstar_succ_lt (t : ℕ) : stochEuler_xstar (t + 1) < stochEuler_xstar t := by
  have h := stochEuler_cons t
  have : 0 < ((1 / 2 : ℝ) ^ t / 2) ^ 2 := by positivity
  linarith

/-- `√c ≤ 3/2` for `0 ≤ c ≤ 2`. -/
theorem stochEuler_sqrt_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) : √c ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt hc0, Real.sqrt_nonneg c]

/-- The partial derivatives of `U` where `x > y`. -/
theorem stochEuler_hasDerivAt {x y : ℝ} (hxy : y < x) :
    HasDerivAt (fun x' => stochEuler_U x' y) (stochEuler_Ux x y) x ∧
      HasDerivAt (fun y' => stochEuler_U x y') (stochEuler_Uy x y) y := by
  have hc : x - y ≠ 0 := by linarith
  have hs : √(x - y) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  constructor
  · have h1 : HasDerivAt (fun x' => x' - y) 1 x := (hasDerivAt_id x).sub_const y
    have h2 := (Real.hasDerivAt_sqrt hc).comp x h1
    have h3 := (h2.const_mul 4).sub ((h1.pow 2).div_const 20) |>.sub
      ((hasDerivAt_pow 2 x).const_mul (21 / 80))
    convert h3 using 1
    · funext x'; rfl
    · simp only [stochEuler_Ux]
      field_simp
      ring
  · have h1 : HasDerivAt (fun y' => x - y') (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    have h2 := (Real.hasDerivAt_sqrt hc).comp y h1
    have h3 := ((h2.const_mul 4).sub ((h1.pow 2).div_const 20)).sub_const (21 / 80 * x ^ 2)
    convert h3 using 1
    · funext y'; rfl
    · simp only [stochEuler_Uy]
      field_simp
      ring

/-- `D_xU > 0` on the interior of the graph: `U` is strictly increasing in `x`. -/
theorem stochEuler_Ux_pos {x y : ℝ} (hxy : y < x) (hx : x ≤ 1) (hy : -1 ≤ y) :
    0 < stochEuler_Ux x y := by
  have hc : 0 < x - y := by linarith
  have hs := stochEuler_sqrt_le hc.le (by linarith)
  have hs0 : 0 < √(x - y) := Real.sqrt_pos.2 hc
  have h43 : 4 / 3 ≤ 2 / √(x - y) := by
    rw [div_le_div_iff₀ (by norm_num) hs0]; linarith
  unfold stochEuler_Ux
  nlinarith

/-- The book's strict concavity (Assumption 16.3) for `U` on all `x ≥ y`. -/
theorem stochEuler_concave {x y x' y' α : ℝ} (hxy : y ≤ x) (hxy' : y' ≤ x') (hα0 : 0 < α)
    (hα1 : α < 1) :
    α * stochEuler_U x y + (1 - α) * stochEuler_U x' y' ≤
        stochEuler_U (α * x + (1 - α) * x') (α * y + (1 - α) * y') ∧
      (x ≠ x' → α * stochEuler_U x y + (1 - α) * stochEuler_U x' y' <
        stochEuler_U (α * x + (1 - α) * x') (α * y + (1 - α) * y')) := by
  have hsq := Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.2 (sub_nonneg.2 hxy))
    (Set.mem_Ici.2 (sub_nonneg.2 hxy')) hα0.le (by linarith : (0 : ℝ) ≤ 1 - α) (by ring)
  simp only [smul_eq_mul] at hsq
  have he : α * (x - y) + (1 - α) * (x' - y') = α * x + (1 - α) * x' - (α * y + (1 - α) * y') :=
    by ring
  rw [he] at hsq
  have hc : α * (x - y) ^ 2 + (1 - α) * (x' - y') ^ 2 -
      (α * x + (1 - α) * x' - (α * y + (1 - α) * y')) ^ 2 =
      α * (1 - α) * ((x - y) - (x' - y')) ^ 2 := by ring
  have hk : α * x ^ 2 + (1 - α) * x' ^ 2 - (α * x + (1 - α) * x') ^ 2 =
      α * (1 - α) * (x - x') ^ 2 := by ring
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have h1 : 0 ≤ α * (1 - α) * ((x - y) - (x' - y')) ^ 2 := by positivity
  unfold stochEuler_U
  refine ⟨?_, fun hne => ?_⟩
  · have h2 : 0 ≤ α * (1 - α) * (x - x') ^ 2 := by positivity
    nlinarith
  · have h2 : 0 < α * (1 - α) * (x - x') ^ 2 :=
      mul_pos hαα (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne))))
    nlinarith

/-- `|U| ≤ 7` on the graph of `G(x) = [−1, x]` over `X = [−1, 1]`. -/
theorem stochEuler_U_bound {x y : ℝ} (hx : x ≤ 1) (hy : -1 ≤ y) (hxy : y ≤ x) :
    |stochEuler_U x y| ≤ 7 := by
  have hc0 : 0 ≤ x - y := by linarith
  have hs := stochEuler_sqrt_le hc0 (by linarith)
  have hs0 := Real.sqrt_nonneg (x - y)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hc2 : (x - y) ^ 2 ≤ 4 := by nlinarith
  unfold stochEuler_U
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - y)]

/-- Every plan in `[−1, 1]` has a summable discounted payoff (Assumption 16.1). -/
theorem stochEuler_summable {x : ℕ → ℝ} (hX : ∀ t, x t ∈ Icc (-1 : ℝ) 1)
    (hG : ∀ t, x (t + 1) ≤ x t) :
    Summable fun t => (1 / 2 : ℝ) ^ t * stochEuler_U (x t) (x (t + 1)) := by
  refine Summable.of_norm_bounded ((summable_geometric_two).mul_left 7) fun t => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_comm 7]
  exact mul_le_mul_of_nonneg_left (stochEuler_U_bound (hX t).2 (hX (t + 1)).1 (hG t))
    (by positivity)

theorem stochEuler_xhat_mem (t : ℕ) : stochEuler_xhat t ∈ Icc (-1 : ℝ) 1 := by
  rcases t with _ | t
  · simp only [stochEuler_xhat]; constructor <;> norm_num
  · simp only [stochEuler_xhat]
    have := stochEuler_xstar_nonneg (t + 1)
    have := stochEuler_xstar_le (t + 1)
    constructor <;> linarith

theorem stochEuler_xhat_succ_le (t : ℕ) : stochEuler_xhat (t + 1) ≤ stochEuler_xhat t := by
  rcases t with _ | t
  · simp only [stochEuler_xhat]
    have := stochEuler_xstar_le 1
    linarith
  · simp only [stochEuler_xhat]
    have := stochEuler_xstar_succ_lt (t + 1)
    linarith

theorem stochEuler_xstar_mem (t : ℕ) : stochEuler_xstar t ∈ Icc (-1 : ℝ) 1 := by
  have := stochEuler_xstar_nonneg t
  have := stochEuler_xstar_le t
  constructor <;> linarith

/-- The Euler equation (16.18) along `x*` with `β = 1/2`. -/
theorem stochEuler_euler (t : ℕ) :
    stochEuler_Uy (stochEuler_xstar t) (stochEuler_xstar (t + 1)) +
      1 / 2 * stochEuler_Ux (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 2)) = 0 := by
  have h1 := stochEuler_sqrt_cons t
  have h2 := stochEuler_sqrt_cons (t + 1)
  have hc1 := stochEuler_cons t
  have hc2 := stochEuler_cons (t + 1)
  have hx := stochEuler_xstar_pow (t + 1)
  unfold stochEuler_Uy stochEuler_Ux
  rw [h1, h2, hc1, hc2, hx]
  have ha : (0 : ℝ) < (1 / 2) ^ t := by positivity
  rw [pow_succ]
  field_simp
  ring

/-- The transversality condition (16.19) along `x*`. -/
theorem stochEuler_tvc :
    Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t *
      stochEuler_Ux (stochEuler_xstar t) (stochEuler_xstar (t + 1)) * stochEuler_xstar t)
      atTop (𝓝 0) := by
  have ha : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hf : Tendsto (fun a : ℝ => 4 / 3 * a ^ 2 - a ^ 5 / 15) (𝓝 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => 4 / 3 * a ^ 2 - a ^ 5 / 15 := by fun_prop
    simpa using this.tendsto 0
  refine (hf.comp ha).congr fun t => ?_
  have h1 := stochEuler_sqrt_cons t
  have hc1 := stochEuler_cons t
  have hx := stochEuler_xstar_pow t
  simp only [Function.comp_apply]
  unfold stochEuler_Ux
  rw [h1, hc1, hx]
  have ha0 : (0 : ℝ) < (1 / 2) ^ t := by positivity
  field_simp
  ring

/-- The plan `x̂` does strictly better than `x*`. -/
theorem stochEuler_better :
    ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xstar t) (stochEuler_xstar (t + 1)) <
      ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xhat t) (stochEuler_xhat (t + 1)) := by
  have hs1 := stochEuler_summable stochEuler_xstar_mem fun t => (stochEuler_xstar_succ_lt t).le
  have hs2 := stochEuler_summable stochEuler_xhat_mem stochEuler_xhat_succ_le
  rw [← sub_pos, ← hs2.tsum_sub hs1, (hs2.sub hs1).tsum_eq_zero_add]
  -- date 0
  have h0 : stochEuler_U (stochEuler_xhat 0) (stochEuler_xhat 1) -
      stochEuler_U (stochEuler_xstar 0) (stochEuler_xstar 1) = 125 / 64 := by
    have e1 : stochEuler_xhat 0 - stochEuler_xhat 1 = 1 := by
      simp only [stochEuler_xhat, stochEuler_xstar]; norm_num
    have e2 : stochEuler_xstar 0 - stochEuler_xstar 1 = 1 / 4 := by
      simp only [stochEuler_xstar]; norm_num
    have e3 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold stochEuler_U
    rw [e1, e2, e3, Real.sqrt_one]
    simp only [stochEuler_xhat, stochEuler_xstar]
    norm_num
  -- later dates
  have hlater : ∀ t : ℕ, -(189 / 1280) * (1 / 2 : ℝ) ^ (t + 1) ≤
      (1 / 2 : ℝ) ^ (t + 1) * stochEuler_U (stochEuler_xhat (t + 1)) (stochEuler_xhat (t + 1 + 1)) -
        (1 / 2 : ℝ) ^ (t + 1) *
          stochEuler_U (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 1 + 1)) := fun t => by
    have hx := stochEuler_xstar_nonneg (t + 1)
    have e : stochEuler_xhat (t + 1) - stochEuler_xhat (t + 1 + 1) =
        stochEuler_xstar (t + 1) - stochEuler_xstar (t + 1 + 1) := by
      simp only [stochEuler_xhat]; ring
    have hd : stochEuler_U (stochEuler_xhat (t + 1)) (stochEuler_xhat (t + 1 + 1)) -
        stochEuler_U (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 1 + 1)) =
        -(21 / 80) * (9 / 16 - 3 / 2 * stochEuler_xstar (t + 1)) := by
      unfold stochEuler_U
      rw [e]
      simp only [stochEuler_xhat]
      ring
    have hp : (0 : ℝ) < (1 / 2) ^ (t + 1) := by positivity
    rw [← mul_sub, hd]
    nlinarith
  have hsg : Summable fun t : ℕ => -(189 / 1280) * (1 / 2 : ℝ) ^ (t + 1) :=
    ((summable_geometric_two).mul_left (1 / 2)).mul_left (-(189 / 1280)) |>.congr fun t => by
      ring
  have hle := Summable.tsum_le_tsum hlater hsg ((summable_nat_add_iff 1).2 (hs2.sub hs1))
  have hg : ∑' t : ℕ, -(189 / 1280) * (1 / 2 : ℝ) ^ (t + 1) = -(189 / 1280) := by
    rw [tsum_mul_left]
    have : ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) = 1 := by
      simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
    rw [this]; ring
  rw [hg] at hle
  simp only [pow_zero, one_mul, zero_add] at hle ⊢
  rw [h0]
  linarith

/-- **Acemoglu, Theorem 16.8, MS p. 628, printed with `X ⊂ ℝᴷ`: false.** Take one shock state
(a deterministic problem, a special case of a finite Markov chain), `K = 1` (`ℝ¹ = ℝ`),
`β = 1/2`, `X = [−1, 1]`, `G(x) = [−1, x]` and
`U(x, y) = 4√(x − y) − (x − y)²/20 − (21/80)x²`. All of Assumptions 16.1–16.5 hold: `X` and
each `G(x)` are compact and nonempty, `G` has a convex graph and is monotone, `U` is continuous
and bounded (`|U| ≤ 7`) on the graph so every feasible plan has a finite value, `U` is strictly
concave in the book's sense, strictly increasing in `x`, and has partial derivatives (16.18)'s
`D_xU`, `D_yU` (continuous) wherever `x > y`. The plan `x*(t) = (1/3)(1/4)ᵗ` is feasible and
interior, satisfies the Euler equation (16.18) and the transversality condition (16.19), but the
feasible plan `x̂` (which uses the negative states) has a strictly larger value. The proof of the
book breaks where it signs `βᵀD_xU · x̃[zᵀ]` using `x ≥ 0`. -/
theorem theorem_16_8_printed_false :
    let X : Set ℝ := Icc (-1) 1
    let G : ℝ → Set ℝ := fun x => Icc (-1) x
    IsCompact X ∧ (∀ x ∈ X, (G x).Nonempty ∧ IsCompact (G x) ∧ G x ⊆ X) ∧
    (∀ x x' y y' α : ℝ, 0 ≤ α → α ≤ 1 → y ∈ G x → y' ∈ G x' →
      α * y + (1 - α) * y' ∈ G (α * x + (1 - α) * x')) ∧
    (∀ x x' : ℝ, x ≤ x' → G x ⊆ G x') ∧
    Continuous (fun p : ℝ × ℝ => stochEuler_U p.1 p.2) ∧
    (∀ x ∈ X, ∀ y ∈ G x, |stochEuler_U x y| ≤ 7) ∧
    (∀ x y x' y' α : ℝ, y ≤ x → y' ≤ x' → 0 < α → α < 1 → x ≠ x' →
      α * stochEuler_U x y + (1 - α) * stochEuler_U x' y' <
        stochEuler_U (α * x + (1 - α) * x') (α * y + (1 - α) * y')) ∧
    (∀ y ∈ X, StrictMonoOn (fun x => stochEuler_U x y) {x | x ∈ X ∧ y ∈ G x}) ∧
    (∀ x y : ℝ, y < x → HasDerivAt (fun x' => stochEuler_U x' y) (stochEuler_Ux x y) x ∧
      HasDerivAt (fun y' => stochEuler_U x y') (stochEuler_Uy x y) y) ∧
    ContinuousOn (fun p : ℝ × ℝ => (stochEuler_Ux p.1 p.2, stochEuler_Uy p.1 p.2))
      {p | p.2 < p.1} ∧
    (∀ x : ℕ → ℝ, (∀ t, x t ∈ X) → (∀ t, x (t + 1) ∈ G (x t)) →
      Summable fun t => (1 / 2 : ℝ) ^ t * stochEuler_U (x t) (x (t + 1))) ∧
    (∀ t, stochEuler_xstar t ∈ X ∧
      stochEuler_xstar (t + 1) ∈ interior (G (stochEuler_xstar t))) ∧
    (∀ t, stochEuler_Uy (stochEuler_xstar t) (stochEuler_xstar (t + 1)) +
      1 / 2 * stochEuler_Ux (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 2)) = 0) ∧
    Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t *
      stochEuler_Ux (stochEuler_xstar t) (stochEuler_xstar (t + 1)) * stochEuler_xstar t)
      atTop (𝓝 0) ∧
    stochEuler_xhat 0 = stochEuler_xstar 0 ∧
    (∀ t, stochEuler_xhat t ∈ X ∧ stochEuler_xhat (t + 1) ∈ G (stochEuler_xhat t)) ∧
    ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xstar t) (stochEuler_xstar (t + 1)) <
      ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xhat t) (stochEuler_xhat (t + 1)) := by
  intro X G
  refine ⟨isCompact_Icc, fun x hx => ⟨⟨-1, ⟨le_rfl, hx.1⟩⟩, isCompact_Icc,
    fun y hy => ⟨hy.1, hy.2.trans hx.2⟩⟩, fun x x' y y' α h0 h1 hy hy' => ⟨?_, ?_⟩,
    fun x x' hxx y hy => ⟨hy.1, hy.2.trans hxx⟩, ?_, fun x hx y hy => ?_,
    fun x y x' y' α hxy hxy' h0 h1 hne => (stochEuler_concave hxy hxy' h0 h1).2 hne,
    fun y hy => ?_, fun x y hxy => stochEuler_hasDerivAt hxy, ?_,
    fun x hX hG => stochEuler_summable hX fun t => (hG t).2, fun t => ⟨stochEuler_xstar_mem t, ?_⟩,
    stochEuler_euler, stochEuler_tvc, by simp [stochEuler_xhat, stochEuler_xstar],
    fun t => ⟨stochEuler_xhat_mem t,
      (stochEuler_xhat_mem (t + 1)).1, stochEuler_xhat_succ_le t⟩, stochEuler_better⟩
  · have := hy.1; have := hy'.1; nlinarith
  · have := hy.2; have := hy'.2; nlinarith
  · unfold stochEuler_U; fun_prop
  · exact stochEuler_U_bound hx.2 hy.1 hy.2
  · have hD : {x | x ∈ X ∧ y ∈ G x} = Icc y 1 := by
      ext x
      simp only [X, G, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, _, h4⟩; exact ⟨h4, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hy.1.trans h1, h2⟩, hy.1, h1⟩
    rw [hD]
    refine strictMonoOn_of_deriv_pos (convex_Icc y 1) ?_ fun x hx => ?_
    · have : Continuous fun x => stochEuler_U x y := by unfold stochEuler_U; fun_prop
      exact this.continuousOn
    · rw [interior_Icc] at hx
      rw [(stochEuler_hasDerivAt hx.1).1.deriv]
      exact stochEuler_Ux_pos hx.1 hx.2.le hy.1
  · unfold stochEuler_Ux stochEuler_Uy
    refine ContinuousOn.prodMk ?_ ?_ <;>
    · intro p hp
      have hs : √(p.1 - p.2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
      fun_prop (disch := exact hs)
  · simp only [G, interior_Icc]
    have := stochEuler_xstar_nonneg (t + 1)
    exact ⟨by linarith, stochEuler_xstar_succ_lt t⟩

end StochasticEulerCounterexample

end Acemoglu.StochasticDynamicProgramming
