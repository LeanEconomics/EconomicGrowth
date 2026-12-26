/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.FiniteChain

/-!
# Problems B1 and B2 on a finite Markov chain (Acemoglu §16.1–16.2)

The state `x ∈ X`, the shock `z ∈ Z = Fin N` with transition matrix `q`, the payoff
`U(x, y, z)`, the constraint `y ∈ G(x, z)` and the discount factor `β`. A **plan** is SLP's
`Plan X (Fin N)`: `π t h = x̃[zᵗ]` is next period's state chosen at date `t` after the history
`zᵗ = (z(0), h)`, `h = (z(1), …, z(t))`, with `x̃[z⁻¹] = x(0)` (`stochBellman_prev`). All
expectations are the finite sums of `FiniteChain`.

* `stochBellman_Phi` (the feasible plans `Φ(x(0), z(0))`, MS p. 618), `stochBellman_uN`
  (expected discounted payoffs up to date `n`), `stochBellman_Ubar` (`Ū(x, z(0))`, MS p. 621),
  `stochBellman_Vstar` (Problem B1, MS p. 617), `stochBellman_rhs`, `stochBellman_ProblemB2`
  (Problem B2, the Bellman equation (16.4)), `stochBellman_policy` (`Π(x, z)`, (16.5)).
* `example_16_1_*`, `equation_16_3`: the stochastic growth model of Example 16.1 and its
  Bellman equation (16.3).
* `assumption_16_1`, `assumption_16_1_of_bounded`: bounded payoffs give Assumption 16.1.
* The bridge to SLP's measure-theoretic plans: `stochBellman_xState`, `stochBellman_ret_eq`,
  `stochBellman_isFeasible_iff`, `stochBellman_uN_eq`, `stochBellman_rhs_eq`,
  `stochBellman_solvesFE_iff`, `stochBellman_planValue_eq`, `stochBellman_vStar_eq`.
* `lemma_16_1` (from SLP `uN_succ`), `exercise_16_2`.
* `equation_16_8`, `equation_16_9`, `equation_16_10_16_11` (the ε-characterisations).
* `stochBellman_telescope`: along any plan,
  `uₙ + βⁿ⁺¹E[V(x̃[zⁿ], z(n+1))] = V(x(0), z(0)) + ∑_{t ≤ n} βᵗ E[gap_t]`, where
  `gap_t = U + βE[V(x̃[zᵗ], z′) | z(t)] − V(x̃[zᵗ⁻¹], z(t))`. The proofs of Theorems 16.1 and 16.2
  rest on it.
* `theorem_16_1_ii`: a solution of (16.4) satisfying `βᵗE[V(x̃[zᵗ⁻¹], z(t))] → 0` along all
  feasible plans is `V*` (Assumption 16.1 only; Assumption 16.2 is not needed).
* `theorem_16_2_ae` (the corrected principle of optimality: (16.6) holds at every history of
  positive probability) and `theorem_16_2_ii_ae` (a plan satisfying (16.6) at those histories is
  optimal), for a solution `V = V*` of (16.4) with the limit condition; `theorem_16_2_ae_measure`
  is the same statement in the almost-sure form of SLP's Theorem 9.4.
* `stochBellman_unique_bounded`: (16.4) has at most one bounded solution.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Set Filter Topology
open StokeyLucasPrescott.StochasticDP

section SequenceProblem

variable {X : Type*} {N : ℕ}

/-- `x̃[zᵗ⁻¹]`, the state at date `t` along a plan: `x(0)` at `t = 0`, then the choice made at
date `t − 1`. -/
def stochBellman_prev (x₀ : X) (π : Plan X (Fin N)) : (t : ℕ) → (Fin t → Fin N) → X
  | 0, _ => x₀
  | t + 1, h => π t (Fin.init h)

/-- Acemoglu, MS p. 618: the feasible plans `Φ(x(0), z(0))`, `x̃[zᵗ] ∈ G(x̃[zᵗ⁻¹], z(t))`. -/
def stochBellman_Phi (G : X × Fin N → Set X) (x₀ : X) (z₀ : Fin N) : Set (Plan X (Fin N)) :=
  {π | ∀ t h, π t h ∈ G (stochBellman_prev x₀ π t h, lastState z₀ h)}

/-- The payoff at date `t`, `U(x̃[zᵗ⁻¹], x̃[zᵗ], z(t))`. -/
def stochBellman_ret (U : X × X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N))
    (t : ℕ) (h : Fin t → Fin N) : ℝ :=
  U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h)

/-- `E[∑_{t ≤ n} βᵗ U(x̃[zᵗ⁻¹], x̃[zᵗ], z(t)) | z(0)]`. -/
def stochBellman_uN (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X)
    (z₀ : Fin N) (π : Plan X (Fin N)) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), β ^ t * finiteChain_EH q z₀ t (stochBellman_ret U x₀ z₀ π t)

/-- Acemoglu, MS p. 621: `Ū(x, z(0)) = lim_n E[∑_{t ≤ n} βᵗ U(…) | z(0)]` (Assumption 16.1 makes
the limit exist). -/
noncomputable def stochBellman_Ubar (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) : ℝ :=
  limUnder atTop (stochBellman_uN q U β x₀ z₀ π)

/-- Acemoglu, Problem B1, MS p. 617: `V*(x(0), z(0)) = sup_{x ∈ Φ(x(0), z(0))} Ū(x, z(0))`
(in `[−∞, +∞]`). -/
noncomputable def stochBellman_Vstar (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) : EReal :=
  ⨆ π ∈ stochBellman_Phi G x₀ z₀, (stochBellman_Ubar q U β x₀ z₀ π : EReal)

/-- The right side of (16.4): `U(x, y, z) + βE[V(y, z′) | z]`. -/
def stochBellman_rhs (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (s : X × Fin N) (y : X) : ℝ :=
  U (s.1, y, s.2) + β * finiteChain_E q (fun j => V (y, j)) s.2

/-- Acemoglu, Problem B2 (16.4), MS p. 618:
`V(x, z) = sup_{y ∈ G(x, z)} {U(x, y, z) + βE[V(y, z′) | z]}` for all `x`, `z`. -/
def stochBellman_ProblemB2 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) : Prop :=
  ∀ s, IsLUB (stochBellman_rhs q U β V s '' G s) (V s)

/-- Acemoglu, (16.5), MS p. 618: the maximizers `Π(x, z)` of (16.4). -/
def stochBellman_policy (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) (V : X × Fin N → ℝ) (s : X × Fin N) : Set X :=
  {y | y ∈ G s ∧ V s = stochBellman_rhs q U β V s y}

/-- Acemoglu, Assumption 16.1, MS p. 619: `G` is nonempty-valued, and along every feasible plan
the limit of the expected discounted payoffs exists and is finite. -/
structure assumption_16_1 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) : Prop where
  nonempty : ∀ s, (G s).Nonempty
  limit : ∀ x₀ z₀, ∀ π ∈ stochBellman_Phi G x₀ z₀,
    ∃ L : ℝ, Tendsto (stochBellman_uN q U β x₀ z₀ π) atTop (𝓝 L)

/-! ### Example 16.1: the stochastic growth model -/

/-- Example 16.1, MS p. 616: `U(k, k′, z) = u(f(k, z) + (1 − δ)k − k′)`. -/
def example_16_1_U (u : ℝ → ℝ) (f : ℝ → Fin N → ℝ) (δ : ℝ) (p : ℝ × ℝ × Fin N) : ℝ :=
  u (f p.1 p.2.2 + (1 - δ) * p.1 - p.2.1)

/-- Example 16.1, MS p. 616: next period's capital `k′ ∈ [0, f(k, z) + (1 − δ)k]`. -/
def example_16_1_G (f : ℝ → Fin N → ℝ) (δ : ℝ) (s : ℝ × Fin N) : Set ℝ :=
  Icc 0 (f s.1 s.2 + (1 - δ) * s.1)

/-- Example 16.1, MS p. 616: along a plan `k̃`, the payoff is the utility of consumption
`c̃[zᵗ] = f(k̃[zᵗ⁻¹], z(t)) + (1 − δ)k̃[zᵗ⁻¹] − k̃[zᵗ]` (resource constraint (16.1)), and the plan
is feasible iff consumption and capital are nonnegative. -/
theorem example_16_1 (u : ℝ → ℝ) (f : ℝ → Fin N → ℝ) (δ : ℝ) (k₀ : ℝ) (z₀ : Fin N)
    (k : Plan ℝ (Fin N)) :
    (∀ t h, stochBellman_ret (example_16_1_U u f δ) k₀ z₀ k t h =
      u (f (stochBellman_prev k₀ k t h) (lastState z₀ h) +
        (1 - δ) * stochBellman_prev k₀ k t h - k t h)) ∧
    (k ∈ stochBellman_Phi (example_16_1_G f δ) k₀ z₀ ↔ ∀ t h, 0 ≤ k t h ∧
      0 ≤ f (stochBellman_prev k₀ k t h) (lastState z₀ h) +
        (1 - δ) * stochBellman_prev k₀ k t h - k t h) := by
  refine ⟨fun t h => rfl, forall_congr' fun t => forall_congr' fun h => ?_⟩
  simp only [example_16_1_G, mem_Icc, sub_nonneg]

/-- Acemoglu, (16.3), MS p. 617: the Bellman equation of Example 16.1,
`V(k, z) = sup_{y ∈ [0, f(k, z) + (1 − δ)k]} {u(f(k, z) + (1 − δ)k − y) + βE[V(y, z′) | z]}`,
is Problem B2 for `example_16_1_U` and `example_16_1_G`. -/
theorem equation_16_3 (q : Fin N → Fin N → ℝ) (u : ℝ → ℝ) (f : ℝ → Fin N → ℝ) (δ β : ℝ)
    (V : ℝ × Fin N → ℝ) :
    stochBellman_ProblemB2 q (example_16_1_G f δ) (example_16_1_U u f δ) β V ↔
      ∀ k z, IsLUB ((fun y => u (f k z + (1 - δ) * k - y) + β * ∑ j, q j z * V (y, j)) ''
        Icc 0 (f k z + (1 - δ) * k)) (V (k, z)) :=
  ⟨fun h k z => h (k, z), fun h s => h s.1 s.2⟩

/-! ### Basic facts -/

theorem stochBellman_Ubar_eq {q : Fin N → Fin N → ℝ} {U : X × X × Fin N → ℝ} {β : ℝ} {x₀ : X}
    {z₀ : Fin N} {π : Plan X (Fin N)} {L : ℝ}
    (h : Tendsto (stochBellman_uN q U β x₀ z₀ π) atTop (𝓝 L)) :
    stochBellman_Ubar q U β x₀ z₀ π = L :=
  h.limUnder_eq

theorem stochBellman_prev_zero (x₀ : X) (π : Plan X (Fin N)) (h : Fin 0 → Fin N) :
    stochBellman_prev x₀ π 0 h = x₀ := rfl

theorem stochBellman_prev_snoc (x₀ : X) (π : Plan X (Fin N)) (t : ℕ) (h : Fin t → Fin N)
    (j : Fin N) : stochBellman_prev x₀ π (t + 1) (Fin.snoc h j) = π t h := by
  simp only [stochBellman_prev, Fin.init_snoc]

/-- The set `X_G = {(x, y, z) : y ∈ G(x, z)}` (Assumption 16.2). -/
def stochBellman_XG (G : X × Fin N → Set X) : Set (X × X × Fin N) := {p | p.2.1 ∈ G (p.1, p.2.2)}

theorem stochBellman_ret_mem {G : X × Fin N → Set X} {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) (t : ℕ) (h : Fin t → Fin N) :
    (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) ∈ stochBellman_XG G :=
  hπ t h

/-- Bounded payoffs give Assumption 16.1 (MS p. 621: "Assumption 16.1 ensures that all values are
bounded"; here the converse direction used in the text). -/
theorem assumption_16_1_of_bounded {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hne : ∀ s, (G s).Nonempty) {B : ℝ} (hB : ∀ p ∈ stochBellman_XG G, |U p| ≤ B) :
    assumption_16_1 q G U β := by
  refine ⟨hne, fun x₀ z₀ π hπ => ?_⟩
  have hs : Summable fun t => β ^ t *
      finiteChain_EH q z₀ t (stochBellman_ret U x₀ z₀ π t) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right B)
      fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    exact mul_le_mul_of_nonneg_left (finiteChain_abs_EH_le hq z₀ t fun h =>
      hB _ (stochBellman_ret_mem hπ t h)) (pow_nonneg hβ0 t)
  exact ⟨_, hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

/-! ### The bridge to SLP's plans -/

variable [MeasurableSpace X]

theorem stochBellman_xState (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) :
    xState (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h =
      stochBellman_prev x₀ π t h := by
  cases t <;> rfl

theorem stochBellman_state (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) :
    state (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h =
      (stochBellman_prev x₀ π t h, lastState z₀ h) := by
  rw [state, stochBellman_xState]

theorem stochBellman_ret_eq (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) :
    ret (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h =
      stochBellman_ret U x₀ z₀ π t h := by
  simp only [ret, stochBellman_state, stochBellman_ret]

/-- Feasibility in SLP's sense (measurable and `π_t ∈ Γ(s_t)`) is the book's `Φ(x(0), z(0))`:
on finite histories every plan is measurable. -/
theorem stochBellman_isFeasible_iff (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) :
    IsFeasible (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π ↔
      π ∈ stochBellman_Phi G x₀ z₀ := by
  constructor
  · intro h t hh
    have := h.2 t hh
    rwa [stochBellman_state] at this
  · intro h
    refine ⟨fun t => measurable_of_countable _, fun t hh => ?_⟩
    rw [stochBellman_state]
    exact h t hh

theorem stochBellman_uN_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N)
    (π : Plan X (Fin N)) (n : ℕ) :
    uN (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π n =
      stochBellman_uN q U β x₀ z₀ π n := by
  simp only [uN, stochBellman_uN]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [stochBellman_ret_eq]
  rw [finiteChain_integral_hist hq]

theorem stochBellman_rhs_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ)
    (s : X × Fin N) (y : X) :
    rhs (Model.first (finiteChain_kernel q) G U β) V s y = stochBellman_rhs q U β V s y := by
  simp only [rhs, expV, stochBellman_rhs]
  rw [finiteChain_integral_kernel hq (fun j => V (y, j))]

/-- SLP's functional equation for the chain's kernel is Problem B2. -/
theorem stochBellman_solvesFE_iff {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) :
    SolvesFE (Model.first (finiteChain_kernel q) G U β) V ↔ stochBellman_ProblemB2 q G U β V := by
  have e : ∀ s, rhs (Model.first (finiteChain_kernel q) G U β) V s =
      stochBellman_rhs q U β V s := fun s => funext fun y => stochBellman_rhs_eq hq G U β V s y
  exact forall_congr' fun s => by rw [e s]

theorem stochBellman_policy_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) :
    policy (Model.first (finiteChain_kernel q) G U β) V = stochBellman_policy q G U β V := by
  funext s
  ext y
  simp only [policy, stochBellman_policy, mem_ofPred_eq, stochBellman_rhs_eq hq]

/-- Under Assumption 16.1, SLP's value of a plan is the book's `Ū`. -/
theorem stochBellman_planValue_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    planValue (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π =
      (stochBellman_Ubar q U β x₀ z₀ π : EReal) := by
  obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
  rw [stochBellman_Ubar_eq hL]
  refine planValue_eq _ ((continuous_coe_real_ereal.tendsto _).comp ?_)
  exact hL.congr fun n => (stochBellman_uN_eq hq G U β x₀ z₀ π n).symm

/-- Under Assumption 16.1, SLP's supremum function `v*` is the book's `V*`. -/
theorem stochBellman_vStar_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    (x₀ : X) (z₀ : Fin N) :
    vStar (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) =
      stochBellman_Vstar q G U β x₀ z₀ := by
  simp only [vStar, stochBellman_Vstar, stochBellman_isFeasible_iff]
  refine iSup_congr fun π => iSup_congr fun hπ => ?_
  exact stochBellman_planValue_eq hq h161 hπ

/-! ### Lemma 16.1 -/

/-- Acemoglu, Lemma 16.1, MS p. 622: under Assumption 16.1, for a feasible plan `x`,
`Ū(x, z(0)) = U(x(0), x̃[z⁰], z(0)) + βE[Ū({x̃[zᵗ]}_{t ≥ 0}, z(1)) | z(0)]`; the continuation
plan from `(x̃[z⁰], z(1))` is SLP's `cont`. Proved from SLP's finite recursion `uN_succ` through
the bridge. -/
theorem lemma_16_1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    (∀ j, cont π j ∈ stochBellman_Phi G (π 0 Fin.elim0) j) ∧
    stochBellman_Ubar q U β x₀ z₀ π = U (x₀, π 0 Fin.elim0, z₀) +
      β * finiteChain_E q (fun j => stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j)) z₀ := by
  have := finiteChain_isMarkovKernel hq
  set M := Model.first (finiteChain_kernel q) G U β
  have hfeas : IsFeasible M (x₀, z₀) π := (stochBellman_isFeasible_iff q G U β x₀ z₀ π).2 hπ
  have hcont : ∀ j, cont π j ∈ stochBellman_Phi G (π 0 Fin.elim0) j := fun j =>
    (stochBellman_isFeasible_iff q G U β _ j _).1 (hfeas.cont M j)
  refine ⟨hcont, ?_⟩
  have hrec : ∀ n, stochBellman_uN q U β x₀ z₀ π (n + 1) = U (x₀, π 0 Fin.elim0, z₀) +
      β * finiteChain_E q (fun j => stochBellman_uN q U β (π 0 Fin.elim0) j (cont π j) n) z₀ := by
    intro n
    have := ex_8_8a (finiteChain_kernel q)
    have h := uN_succ M (x₀, z₀) π (fun t => Integrable.of_finite) n
    rw [stochBellman_uN_eq hq] at h
    rw [h, ← finiteChain_integral_kernel hq]
    have e1 : ret M (x₀, z₀) π 0 Fin.elim0 = U (x₀, π 0 Fin.elim0, z₀) :=
      stochBellman_ret_eq q G U β x₀ z₀ π 0 _
    have e2 : ∀ z₁, uN M (start₁ M (x₀, z₀) π z₁) (cont π z₁) n =
        stochBellman_uN q U β (π 0 Fin.elim0) z₁ (cont π z₁) n := fun z₁ =>
      stochBellman_uN_eq hq G U β _ z₁ _ n
    simp only [e1, e2]
    rfl
  obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
  have hLj : ∀ j, Tendsto (stochBellman_uN q U β (π 0 Fin.elim0) j (cont π j)) atTop
      (𝓝 (stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j))) := fun j => by
    obtain ⟨Lj, hj⟩ := h161.limit _ j _ (hcont j)
    rw [stochBellman_Ubar_eq hj]
    exact hj
  have h1 : Tendsto (fun n => stochBellman_uN q U β x₀ z₀ π (n + 1)) atTop
      (𝓝 (U (x₀, π 0 Fin.elim0, z₀) + β * finiteChain_E q
        (fun j => stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j)) z₀)) := by
    simp only [hrec, finiteChain_E]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hLj j)))
  rw [stochBellman_Ubar_eq hL]
  exact tendsto_nhds_unique (hL.comp (tendsto_add_atTop_nat 1)) h1

/-- Acemoglu, Exercise 16.2, MS p. 641: prove Lemma 16.1. -/
theorem exercise_16_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    stochBellman_Ubar q U β x₀ z₀ π = U (x₀, π 0 Fin.elim0, z₀) +
      β * finiteChain_E q (fun j => stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j)) z₀ :=
  (lemma_16_1 hq h161 hπ).2

end SequenceProblem

section Characterisations

variable {X : Type*} {N : ℕ}

/-! ### The ε-characterisations (16.8)–(16.11) -/

/-- Acemoglu, (16.8), MS p. 621: `V*(x(0), z(0)) ≥ Ū(x, z(0))` for every feasible plan. -/
theorem equation_16_8 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    (stochBellman_Ubar q U β x₀ z₀ π : EReal) ≤ stochBellman_Vstar q G U β x₀ z₀ :=
  le_iSup₂ (f := fun π (_ : π ∈ stochBellman_Phi G x₀ z₀) =>
    (stochBellman_Ubar q U β x₀ z₀ π : EReal)) π hπ

/-- Acemoglu, (16.9), MS p. 621: if `V*(x(0), z(0))` is finite, for every `ε > 0` some feasible
plan comes within `ε` of it. -/
theorem equation_16_9 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) {x₀ : X} {z₀ : Fin N} {v : ℝ} (hv : stochBellman_Vstar q G U β x₀ z₀ = v) {ε : ℝ}
    (hε : 0 < ε) : ∃ π ∈ stochBellman_Phi G x₀ z₀, v ≤ stochBellman_Ubar q U β x₀ z₀ π + ε := by
  have hlt : ((v - ε : ℝ) : EReal) < stochBellman_Vstar q G U β x₀ z₀ := by
    rw [hv]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  rw [stochBellman_Vstar, lt_biSup_iff] at hlt
  obtain ⟨π, hπ, hlt⟩ := hlt
  exact ⟨π, hπ, by have := EReal.coe_lt_coe_iff.1 hlt; linarith⟩

/-- Acemoglu, (16.10)–(16.11), MS pp. 621–622 (with `y′` in (16.11), see the corrections):
`V` solves (16.4) at `s` iff `V(s) ≥ U(x, y, z) + βE[V(y, z′) | z]` for all `y ∈ G(x, z)` and for
every `ε > 0` some `y′ ∈ G(x, z)` has `V(s) ≤ U(x, y′, z) + βE[V(y′, z′) | z] + ε`. -/
theorem equation_16_10_16_11 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) (s : X × Fin N) :
    IsLUB (stochBellman_rhs q U β V s '' G s) (V s) ↔
      (∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s) ∧
        ∀ ε > 0, ∃ y ∈ G s, V s ≤ stochBellman_rhs q U β V s y + ε := by
  constructor
  · intro h
    refine ⟨fun y hy => h.1 ⟨y, hy, rfl⟩, fun ε hε => ?_⟩
    by_contra hcon
    push Not at hcon
    have : V s ≤ V s - ε := h.2 fun _ ⟨y, hy, hyv⟩ => by rw [← hyv]; linarith [hcon y hy]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ ⟨y, hy, hyv⟩ => hyv ▸ h1 y hy, fun b hb => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hle⟩ := h2 ((V s - b) / 2) (by linarith)
    have := hb ⟨y, hy, rfl⟩
    linarith

/-! ### The telescoping identity -/

/-- The gap in (16.4) at date `t` along a plan:
`U(x̃[zᵗ⁻¹], x̃[zᵗ], z(t)) + βE[V(x̃[zᵗ], z′) | z(t)] − V(x̃[zᵗ⁻¹], z(t))`. -/
def stochBellman_gap (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) : ℝ :=
  stochBellman_rhs q U β V (stochBellman_prev x₀ π t h, lastState z₀ h) (π t h) -
    V (stochBellman_prev x₀ π t h, lastState z₀ h)

/-- `E[V(x̃[zᵗ⁻¹], z(t)) | z(0)]`. -/
def stochBellman_EV (q : Fin N → Fin N → ℝ) (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N)
    (π : Plan X (Fin N)) (t : ℕ) : ℝ :=
  finiteChain_EH q z₀ t fun h => V (stochBellman_prev x₀ π t h, lastState z₀ h)

/-- One date of the recursive substitution in the proof of Theorem 16.1 (MS p. 623):
`E[U_t] + βE[V(x̃[zᵗ], z(t+1))] = E[V(x̃[zᵗ⁻¹], z(t))] + E[gap_t]`. -/
theorem stochBellman_step (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ) :
    finiteChain_EH q z₀ t (stochBellman_ret U x₀ z₀ π t) +
        β * stochBellman_EV q V x₀ z₀ π (t + 1) =
      stochBellman_EV q V x₀ z₀ π t +
        finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) := by
  rw [stochBellman_EV, finiteChain_EH_succ, ← finiteChain_EH_const_mul, ← finiteChain_EH_add,
    stochBellman_EV, ← finiteChain_EH_add]
  congr 1
  funext h
  simp only [stochBellman_prev_snoc, lastState_snoc, stochBellman_gap, stochBellman_rhs,
    stochBellman_ret]
  ring

/-- **The telescoping identity** (the recursive substitution of MS pp. 623–625, with the `βᵗ`
the text drops):
`uₙ + βⁿ⁺¹E[V(x̃[zⁿ], z(n+1))] = V(x(0), z(0)) + ∑_{t ≤ n} βᵗ E[gap_t]`. -/
theorem stochBellman_telescope (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (n : ℕ) :
    stochBellman_uN q U β x₀ z₀ π n + β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) =
      V (x₀, z₀) + ∑ t ∈ Finset.range (n + 1),
        β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) := by
  induction n with
  | zero =>
    have h := stochBellman_step q U β V x₀ z₀ π 0
    have h0 : stochBellman_EV q V x₀ z₀ π 0 = V (x₀, z₀) := finiteChain_EH_zero q z₀ _
    simp only [stochBellman_uN, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
    linarith
  | succ n ih =>
    have h := stochBellman_step q U β V x₀ z₀ π (n + 1)
    rw [stochBellman_uN, Finset.sum_range_succ, ← stochBellman_uN, Finset.sum_range_succ]
    have e : β ^ (n + 1 + 1) * stochBellman_EV q V x₀ z₀ π (n + 1 + 1) =
        β ^ (n + 1) * (β * stochBellman_EV q V x₀ z₀ π (n + 1 + 1)) := by ring
    rw [e]
    have e2 : β * stochBellman_EV q V x₀ z₀ π (n + 1 + 1) =
        stochBellman_EV q V x₀ z₀ π (n + 1) +
          finiteChain_EH q z₀ (n + 1) (stochBellman_gap q U β V x₀ z₀ π (n + 1)) -
          finiteChain_EH q z₀ (n + 1) (stochBellman_ret U x₀ z₀ π (n + 1)) := by linarith
    rw [e2]
    linarith

/-- With `V ≥ U + βE[V]` on `X_G` (the first half of (16.10)), along a feasible plan
`uₙ + βⁿ⁺¹E[V(x̃[zⁿ], z(n+1))] ≤ V(x(0), z(0))`. -/
theorem stochBellman_uN_le {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s) {x₀ : X} {z₀ : Fin N}
    {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) (n : ℕ) :
    stochBellman_uN q U β x₀ z₀ π n + β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) ≤
      V (x₀, z₀) := by
  rw [stochBellman_telescope]
  have : ∑ t ∈ Finset.range (n + 1),
      β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ t) ?_
    have := finiteChain_EH_mono hq z₀ t (F := stochBellman_gap q U β V x₀ z₀ π t)
      (G := fun _ => 0) fun h => sub_nonpos.2 (hle _ _ (hπ t h))
    rwa [finiteChain_EH_const hq] at this
  linarith

/-- The limit condition of Theorem 16.1 along a plan: `βᵗE[V(x̃[zᵗ⁻¹], z(t)) | z(0)] → 0`. -/
def stochBellman_LimitCondition (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (β : ℝ)
    (V : X × Fin N → ℝ) : Prop :=
  ∀ x₀ z₀, ∀ π ∈ stochBellman_Phi G x₀ z₀,
    Tendsto (fun t => β ^ t * stochBellman_EV q V x₀ z₀ π t) atTop (𝓝 0)

/-- A bounded `V` satisfies the limit condition. -/
theorem stochBellman_limitCondition_of_bounded {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) (G : X × Fin N → Set X) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {V : X × Fin N → ℝ} {B : ℝ} (hB : ∀ s, |V s| ≤ B) :
    stochBellman_LimitCondition q G β V := by
  intro x₀ z₀ π _
  refine squeeze_zero_norm (a := fun t => β ^ t * B) (fun t => ?_) ?_
  · rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hβ0, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (finiteChain_abs_EH_le hq z₀ t fun h => hB _)
      (pow_nonneg hβ0 t)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const B

/-- Along a feasible plan, `Ū ≤ V(x(0), z(0))` when `V ≥ U + βE[V]` and the limit condition
holds. -/
theorem stochBellman_Ubar_le {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s)
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) : stochBellman_Ubar q U β x₀ z₀ π ≤ V (x₀, z₀) := by
  obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
  rw [stochBellman_Ubar_eq hL]
  have ht := hL.add ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at ht
  exact le_of_tendsto' ht fun n => stochBellman_uN_le hq hβ hle hπ n

/-- The plan generated by a selection `g` from `(x(0), z(0))`: the state `x̃[zᵗ⁻¹]`. -/
def stochBellman_genX (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) :
    (t : ℕ) → (Fin t → Fin N) → X
  | 0, _ => x₀
  | t + 1, h => g (stochBellman_genX x₀ z₀ g t (Fin.init h), lastState z₀ (Fin.init h))

/-- The plan generated by `g`: `x̃[zᵗ] = g(x̃[zᵗ⁻¹], z(t))`. -/
def stochBellman_genPlan (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) : Plan X (Fin N) :=
  fun t h => g (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)

theorem stochBellman_prev_genPlan (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) (t : ℕ)
    (h : Fin t → Fin N) :
    stochBellman_prev x₀ (stochBellman_genPlan x₀ z₀ g) t h = stochBellman_genX x₀ z₀ g t h := by
  cases t <;> rfl

theorem stochBellman_genPlan_mem {G : X × Fin N → Set X} {g : X × Fin N → X}
    (hg : ∀ s, g s ∈ G s) (x₀ : X) (z₀ : Fin N) :
    stochBellman_genPlan x₀ z₀ g ∈ stochBellman_Phi G x₀ z₀ := fun t h => by
  rw [stochBellman_prev_genPlan]
  exact hg _

theorem stochBellman_gap_genPlan (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) (t : ℕ) (h : Fin t → Fin N) :
    stochBellman_gap q U β V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) t h =
      stochBellman_rhs q U β V (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)
        (g (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)) -
        V (stochBellman_genX x₀ z₀ g t h, lastState z₀ h) := by
  rw [stochBellman_gap, stochBellman_prev_genPlan]
  rfl

/-- A plan generated by maximizers of (16.4) (the policy `Π`) attains `V(x(0), z(0))` when the
limit condition holds along it (the plan of the proof of Theorem 16.3, MS p. 626). -/
theorem stochBellman_Ubar_genPlan {q : Fin N → Fin N → ℝ} {G : X × Fin N → Set X}
    {U : X × X × Fin N → ℝ} {β : ℝ} {V : X × Fin N → ℝ} (hlim : stochBellman_LimitCondition q G β V)
    {g : X × Fin N → X} (hg : ∀ s, g s ∈ stochBellman_policy q G U β V s) (x₀ : X) (z₀ : Fin N) :
    stochBellman_genPlan x₀ z₀ g ∈ stochBellman_Phi G x₀ z₀ ∧
      stochBellman_Ubar q U β x₀ z₀ (stochBellman_genPlan x₀ z₀ g) = V (x₀, z₀) := by
  have hmem := stochBellman_genPlan_mem (fun s => (hg s).1) x₀ z₀
  refine ⟨hmem, stochBellman_Ubar_eq ?_⟩
  have hgap : ∀ t h, stochBellman_gap q U β V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) t h = 0 :=
    fun t h => by rw [stochBellman_gap_genPlan, ← (hg _).2, sub_self]
  have e : ∀ n, stochBellman_uN q U β x₀ z₀ (stochBellman_genPlan x₀ z₀ g) n =
      V (x₀, z₀) - β ^ (n + 1) * stochBellman_EV q V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) (n + 1) :=
    fun n => by
      have := stochBellman_telescope q U β V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) n
      simp only [hgap, finiteChain_EH, mul_zero, Finset.sum_const_zero, add_zero] at this
      linarith
  have ht := ((hlim x₀ z₀ _ hmem).comp (tendsto_add_atTop_nat 1)).const_sub (V (x₀, z₀))
  rw [sub_zero] at ht
  exact ht.congr fun n => (e n).symm

/-! ### Theorem 16.1, second part -/

/-- Acemoglu, Theorem 16.1 (equivalence of values), second part, MS p. 619: under
Assumption 16.1, a solution `V` of (16.4) with `lim βᵗE[V(x̃[zᵗ⁻¹], z(t)) | z(0)] = 0` along every
feasible plan is `V*`. (Assumption 16.2 is not needed; `0 ≤ β < 1`.) The proof is the book's,
with the `βᵗ` the text drops (MS p. 623): `V ≥ Ū` by recursive substitution of (16.10), and an
`ε(1 − β)`-maximizing plan from (16.11) comes within `ε`. -/
theorem theorem_16_1_ii {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q G U β V) (hlim : stochBellman_LimitCondition q G β V)
    (x₀ : X) (z₀ : Fin N) : stochBellman_Vstar q G U β x₀ z₀ = V (x₀, z₀) := by
  have hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s := fun s y hy =>
    (hV s).1 ⟨y, hy, rfl⟩
  refine le_antisymm (iSup₂_le fun π hπ =>
    EReal.coe_le_coe_iff.2 (stochBellman_Ubar_le hq hβ0 h161 hle hlim hπ)) ?_
  -- an `ε`-optimal plan for every `ε > 0`
  have hgood : ∀ ε > 0, ∃ π ∈ stochBellman_Phi G x₀ z₀,
      V (x₀, z₀) - ε ≤ stochBellman_Ubar q U β x₀ z₀ π := by
    intro ε hε
    set ε' := ε * (1 - β)
    have hε' : 0 < ε' := mul_pos hε (by linarith)
    have hsel : ∀ s, ∃ y ∈ G s, V s - ε' < stochBellman_rhs q U β V s y := fun s => by
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt, -⟩ := (hV s).exists_between (by linarith : V s - ε' < V s)
      exact ⟨y, hy, hlt⟩
    choose g hgG hgv using hsel
    set π := stochBellman_genPlan x₀ z₀ g
    have hπ : π ∈ stochBellman_Phi G x₀ z₀ := stochBellman_genPlan_mem hgG x₀ z₀
    refine ⟨π, hπ, ?_⟩
    have hgap : ∀ t h, -ε' ≤ stochBellman_gap q U β V x₀ z₀ π t h := fun t h => by
      rw [stochBellman_gap_genPlan]; linarith [hgv (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)]
    have hgeom : ∀ n, ∑ t ∈ Finset.range (n + 1), β ^ t * ε' ≤ ε := fun n => by
      rw [← Finset.sum_mul]
      have hs := (summable_geometric_of_lt_one hβ0 hβ1).sum_le_tsum (Finset.range (n + 1))
        fun t _ => pow_nonneg hβ0 t
      rw [tsum_geometric_of_lt_one hβ0 hβ1] at hs
      calc (∑ t ∈ Finset.range (n + 1), β ^ t) * ε' ≤ (1 - β)⁻¹ * ε' :=
            mul_le_mul_of_nonneg_right hs hε'.le
        _ = ε := by
            simp only [ε']; field_simp [show (1 - β) ≠ 0 by linarith]
    have hbound : ∀ n, V (x₀, z₀) - ε ≤ stochBellman_uN q U β x₀ z₀ π n +
        β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) := fun n => by
      rw [stochBellman_telescope]
      have : -(∑ t ∈ Finset.range (n + 1), β ^ t * ε') ≤ ∑ t ∈ Finset.range (n + 1),
          β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have := finiteChain_EH_mono hq z₀ t (F := fun _ => -ε')
          (G := stochBellman_gap q U β V x₀ z₀ π t) (hgap t)
        rw [finiteChain_EH_const hq] at this
        nlinarith [pow_nonneg hβ0 t]
      linarith [hgeom n]
    obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
    rw [stochBellman_Ubar_eq hL]
    have ht := hL.add ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at ht
    exact ge_of_tendsto' ht hbound
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  have hr2' : r < V (x₀, z₀) := EReal.coe_lt_coe_iff.1 hr2
  obtain ⟨π, hπ, hπv⟩ := hgood ((V (x₀, z₀) - r) / 2) (by linarith)
  have h1 := (equation_16_8 q G U β hπ).trans_lt hr1
  have h2 := EReal.coe_lt_coe_iff.1 h1
  linarith

/-! ### Theorem 16.2, corrected -/

/-- Acemoglu, Theorem 16.2 (principle of optimality), first part, **corrected** (MS p. 619): if
`V` solves (16.4), satisfies the limit condition and equals `V*`, then an optimal plan satisfies
(16.6), `V(x̃*[zᵗ⁻¹], z(t)) = U(x̃*[zᵗ⁻¹], x̃*[zᵗ], z(t)) + βE[V(x̃*[zᵗ], z(t+1)) | z(t)]`, at
every history `zᵗ` of positive probability (`0 < β`). As printed (for all histories) it is false:
`theorem_16_2_printed_false`. The proof: the gaps of (16.4) are `≤ 0`, their discounted expected
sum is `Ū − V = 0`, so each expected gap is zero, and so is each gap of positive probability. -/
theorem theorem_16_2_ae {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 < β)
    (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s)
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) (hopt : stochBellman_Ubar q U β x₀ z₀ π = V (x₀, z₀))
    (t : ℕ) (h : Fin t → Fin N) (hpos : 0 < finiteChain_histProb q z₀ t h) :
    V (stochBellman_prev x₀ π t h, lastState z₀ h) =
      stochBellman_rhs q U β V (stochBellman_prev x₀ π t h, lastState z₀ h) (π t h) := by
  set a : ℕ → ℝ := fun t => β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t)
  have hgap : ∀ t h, stochBellman_gap q U β V x₀ z₀ π t h ≤ 0 := fun t h =>
    sub_nonpos.2 (hle _ _ (hπ t h))
  have ha : ∀ t, a t ≤ 0 := fun t => by
    refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0.le t) ?_
    have := finiteChain_EH_mono hq z₀ t (G := fun _ => 0) (hgap t)
    rwa [finiteChain_EH_const hq] at this
  set S : ℕ → ℝ := fun n => ∑ t ∈ Finset.range (n + 1), a t
  have hS : Tendsto S atTop (𝓝 0) := by
    obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
    have ht := (hL.add ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1))).sub_const (V (x₀, z₀))
    rw [add_zero, ← stochBellman_Ubar_eq hL, hopt, sub_self] at ht
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply, S, a]
    rw [stochBellman_telescope]
    ring
  have hanti : Antitone S := antitone_nat_of_succ_le fun n => by
    simp only [S, Finset.sum_range_succ (n := n + 1)]
    linarith [ha (n + 1)]
  have hS0 : ∀ n, S n = 0 := fun n => le_antisymm
    (Finset.sum_nonpos fun t _ => ha t) (hanti.le_of_tendsto hS n)
  have hat : a t = 0 := by
    cases t with
    | zero => simpa [S] using hS0 0
    | succ t =>
      have := hS0 (t + 1)
      simp only [S, Finset.sum_range_succ (n := t + 1)] at this
      have h' := hS0 t
      simp only [S] at h'
      linarith
  have hE : finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) = 0 := by
    rcases mul_eq_zero.1 hat with h0 | h0
    · exact absurd h0 (pow_ne_zero t hβ0.ne')
    · exact h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun h' _ => mul_nonpos_of_nonneg_of_nonpos
    (finiteChain_histProb_nonneg hq z₀ t h') (hgap t h')).1 hE h (Finset.mem_univ h)
  rcases mul_eq_zero.1 hterm with h0 | h0
  · exact absurd h0 hpos.ne'
  · simp only [stochBellman_gap] at h0
    linarith

/-- Theorem 16.2 (corrected) in the measure-theoretic form of SLP's Theorem 9.4
(`StokeyLucasPrescott.StochasticDP.theorem_9_4`): the actions of an optimal plan lie in the policy
correspondence `μᵗ`-almost surely. On the finite chain this is `theorem_16_2_ae` by
`finiteChain_ae_iff`. -/
theorem theorem_16_2_ae_measure [MeasurableSpace X] {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s)
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) (hopt : stochBellman_Ubar q U β x₀ z₀ π = V (x₀, z₀))
    (t : ℕ) : ∀ᵐ h ∂hist (finiteChain_kernel q) t z₀,
      π t h ∈ policy (Model.first (finiteChain_kernel q) G U β) V
        (state (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h) := by
  rw [finiteChain_ae_iff hq]
  intro h hpos
  rw [stochBellman_state, stochBellman_policy_eq hq]
  exact ⟨hπ t h, theorem_16_2_ae hq hβ0 h161 hle hlim hπ hopt t h hpos⟩

/-- Acemoglu, Theorem 16.2, second part, MS p. 619, in the stronger almost-sure form: if `V`
solves (16.4) and satisfies the limit condition (so `V = V*`, `theorem_16_1_ii`), a feasible plan
satisfying (16.6) at every history of positive probability attains `V(x(0), z(0))`. -/
theorem theorem_16_2_ii_ae {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} {V : X × Fin N → ℝ}
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀)
    (h166 : ∀ t h, 0 < finiteChain_histProb q z₀ t h →
      V (stochBellman_prev x₀ π t h, lastState z₀ h) =
        stochBellman_rhs q U β V (stochBellman_prev x₀ π t h, lastState z₀ h) (π t h)) :
    stochBellman_Ubar q U β x₀ z₀ π = V (x₀, z₀) := by
  have hE : ∀ t, finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) = 0 := fun t =>
    Finset.sum_eq_zero fun h _ => by
      rcases (finiteChain_histProb_nonneg hq z₀ t h).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · rw [stochBellman_gap, ← h166 t h h0, sub_self, mul_zero]
  have e : ∀ n, stochBellman_uN q U β x₀ z₀ π n =
      V (x₀, z₀) - β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) := fun n => by
    have := stochBellman_telescope q U β V x₀ z₀ π n
    simp only [hE, mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  refine stochBellman_Ubar_eq ?_
  have ht := ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1)).const_sub (V (x₀, z₀))
  rw [sub_zero] at ht
  exact ht.congr fun n => (e n).symm

/-! ### Uniqueness among bounded functions -/

/-- (16.4) has at most one bounded solution (the uniqueness of Theorem 16.3, which holds only
among bounded functions: `theorem_16_3_printed_false`). If `|W − V| ≤ C` then
`|W − V| ≤ βC`, so `|W − V| ≤ βⁿC → 0`. -/
theorem stochBellman_unique_bounded {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {V W : X × Fin N → ℝ} (hV : stochBellman_ProblemB2 q G U β V)
    (hW : stochBellman_ProblemB2 q G U β W) (hVb : ∃ B, ∀ s, |V s| ≤ B)
    (hWb : ∃ B, ∀ s, |W s| ≤ B) : W = V := by
  obtain ⟨B₁, hB₁⟩ := hVb
  obtain ⟨B₂, hB₂⟩ := hWb
  have hone : ∀ (A B : X × Fin N → ℝ), stochBellman_ProblemB2 q G U β A →
      stochBellman_ProblemB2 q G U β B → ∀ C, (∀ s, |A s - B s| ≤ C) →
        ∀ s, A s ≤ B s + β * C := by
    intro A B hA hB C hC s
    refine (hA s).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (hB s).1 ⟨y, hy, rfl⟩
    have h2 : finiteChain_E q (fun j => A (y, j)) s.2 - finiteChain_E q (fun j => B (y, j)) s.2
        ≤ C := by
      rw [finiteChain_E_sub]
      exact (le_abs_self _).trans (finiteChain_abs_E_le hq (fun j => hC (y, j)) s.2)
    simp only [stochBellman_rhs] at h1 ⊢
    nlinarith
  have hiter : ∀ n : ℕ, ∀ s, |W s - V s| ≤ β ^ n * (B₁ + B₂) := by
    intro n
    induction n with
    | zero =>
      intro s
      simp only [pow_zero, one_mul]
      calc |W s - V s| ≤ |W s| + |V s| := abs_sub _ _
        _ ≤ B₁ + B₂ := by linarith [hB₁ s, hB₂ s]
    | succ n ih =>
      intro s
      have h1 := hone W V hW hV _ ih s
      have h2 := hone V W hV hW _ (fun s => by rw [abs_sub_comm]; exact ih s) s
      rw [abs_le, pow_succ]
      constructor <;> nlinarith
  funext s
  have ht : Tendsto (fun n : ℕ => β ^ n * (B₁ + B₂)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (B₁ + B₂)
  have : |W s - V s| ≤ 0 := ge_of_tendsto' ht fun n => hiter n s
  have := abs_nonpos_iff.1 this
  linarith

end Characterisations

end Acemoglu.StochasticDynamicProgramming
