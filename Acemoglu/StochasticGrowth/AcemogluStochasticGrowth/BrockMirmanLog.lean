/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.LucasTree
import AcemogluStochasticDynamicProgramming.BoundedReturns
import DeterministicDP.LogGrowth
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The Brock–Mirman model with logarithmic utility (Acemoglu, Example 17.1, Exercises 17.5–17.8)

Log utility, `f(k, z) = zk^α` (or `k^{α(z)}`), full depreciation, a finite Markov chain
`q_{jj′} = Pr[z′ = z_j | z = z_{j′}]` (Chapter 16's `finiteChain_E`).

* `brockMirman_logSaving`, `brockMirman_logSaving_lt`: `ln(x − y) + B ln y` is uniquely maximised
  on `(0, x)` at `y = Bx/(1 + B)`; the engine of every closed form below.
* `brockMirman_logBellman` (the Bellman equation (17.4) for log utility on `k > 0`, with a
  maximiser), `brockMirman_logBellman_of` (verification of `V = A(z) + B(z) ln k`).
* `brockMirman_linear_system`: `A = g + βE[A | ·]` has exactly one solution (finite chain).
* Example 17.1: `equation_17_8` (the Euler equation holds for `π = αβzk^α` for **any** chain),
  `equation_17_9` (the guess `B₀ + B₁zk^α` substituted), `exercise_17_5_1` (`B₀ = 0` is forced),
  `example_17_1_B1` (`B₁ = αβ`), `example_17_1` (the value function `A(z) + α/(1 − αβ) ln k`
  solves (17.4), `π = αβzk^α` its unique maximiser), `example_17_1_unbounded` (the log return
  is unbounded, so the bounded theory of Proposition 17.1 does not cover this example).
* `exercise_17_5_2`: `V = B₂ + B₃ ln k + B₄ ln z` when `E[ln z′ | z] = μ + ρ ln z`;
  `exercise_17_5_2_printed_false`: for a general (monotone) chain no such `B₂, B₃, B₄` exist.
* `proposition_17_2_crossing_example`: with a persistent (absorbing) monotone chain and
  `f(k, z_j) = k^{α_j}`, `f` increasing in `z` on the state space `(0, 1)` (but crossing at
  `k = 1`), the policy is *not* increasing in `z`; the value function is the one of the
  deterministic problem (SLP). Not a refutation of the printed Proposition 17.2.
* `exercise_17_6`: the Euler equation for `π = αβzk^α` with a general Markov kernel.
* `exercise_17_7_1_*`: log-linear dynamics, forgetting of initial conditions, the ergodic
  interval `[k_lo, k_hi]`, growth below and decline above it; `exercise_17_7_2`: probability
  `q^T` that a persistent two-state chain stays put, `→ 1` as `q → 1`.
* `exercise_17_8`: with `δ < 1` (`α = β = δ = 1/2`) no feasible policy `B₀ + B₁k^α` satisfies the
  Euler equation (17.5).
* `exercise_17_3_*`: constant saving rate (stochastic Solow model).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology
open Acemoglu.StochasticDynamicProgramming

section LogSaving

/-- **The log-saving lemma.** For `x > 0`, `B > 0`, every `y ∈ (0, x)` has
`ln(x − y) + B ln y ≤ ln(x/(1 + B)) + B ln(Bx/(1 + B))` (the value at `y = Bx/(1 + B)`). -/
theorem brockMirman_logSaving {x B y : ℝ} (hx : 0 < x) (hB : 0 < B) (hy0 : 0 < y)
    (hyx : y < x) :
    Real.log (x - y) + B * Real.log y ≤
      Real.log (x / (1 + B)) + B * Real.log (B * x / (1 + B)) := by
  have hc : 0 < x / (1 + B) := by positivity
  have hs : 0 < B * x / (1 + B) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hyx) hc)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy0 hs)
  rw [Real.log_div (sub_pos.2 hyx).ne' hc.ne'] at h1
  rw [Real.log_div hy0.ne' hs.ne'] at h2
  have key : (x - y) / (x / (1 + B)) - 1 + B * (y / (B * x / (1 + B)) - 1) = 0 := by
    field_simp; ring
  have h2' := mul_le_mul_of_nonneg_left h2 hB.le
  linarith

/-- The log-saving inequality is strict away from `y = Bx/(1 + B)`. -/
theorem brockMirman_logSaving_lt {x B y : ℝ} (hx : 0 < x) (hB : 0 < B) (hy0 : 0 < y)
    (hyx : y < x) (hne : y ≠ B * x / (1 + B)) :
    Real.log (x - y) + B * Real.log y <
      Real.log (x / (1 + B)) + B * Real.log (B * x / (1 + B)) := by
  have hc : 0 < x / (1 + B) := by positivity
  have hs : 0 < B * x / (1 + B) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hyx) hc)
  have hne' : y / (B * x / (1 + B)) ≠ 1 := fun h => hne ((div_eq_one_iff_eq hs.ne').1 h)
  have h2 := Real.log_lt_sub_one_of_pos (div_pos hy0 hs) hne'
  rw [Real.log_div (sub_pos.2 hyx).ne' hc.ne'] at h1
  rw [Real.log_div hy0.ne' hs.ne'] at h2
  have key : (x - y) / (x / (1 + B)) - 1 + B * (y / (B * x / (1 + B)) - 1) = 0 := by
    field_simp; ring
  have h2' := mul_lt_mul_of_pos_left h2 hB
  linarith

/-- The maximiser `Bx/(1 + B)` lies in `(0, x)`. -/
theorem brockMirman_logSaving_mem {x B : ℝ} (hx : 0 < x) (hB : 0 < B) :
    0 < B * x / (1 + B) ∧ B * x / (1 + B) < x := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- At the maximiser, `x − Bx/(1 + B) = x/(1 + B)`. -/
theorem brockMirman_logSaving_cons {x B : ℝ} (hB : 0 < B) :
    x - B * x / (1 + B) = x / (1 + B) := by
  field_simp; ring

end LogSaving

section LogBellman

variable {N : ℕ}

/-- The right-hand side of (17.4) with `u = ln`, `δ = 1` and resources `f(k, z_{j′})`:
`ln(f(k, z_{j′}) − y) + βE[V(y, z′) | z_{j′}]`. -/
noncomputable def brockMirman_logRHS (q : Fin N → Fin N → ℝ) (f : Fin N → ℝ → ℝ) (β : ℝ)
    (V : ℝ → Fin N → ℝ) (k : ℝ) (j' : Fin N) (y : ℝ) : ℝ :=
  Real.log (f j' k - y) + β * finiteChain_E q (fun j => V y j) j'

/-- **Acemoglu, (17.4), MS p. 648, with logarithmic utility** (Example 17.1): on the states
`k > 0`, `V(k, z) = max_{y ∈ (0, f(k, z))} {ln(f(k, z) − y) + βE[V(y, z′) | z]}` — every feasible
`y`
gives at most `V(k, z)`, and some feasible `y` attains it. (Consumption and next-period capital
must be positive: `ln 0` is not defined.) -/
def brockMirman_logBellman (q : Fin N → Fin N → ℝ) (f : Fin N → ℝ → ℝ) (β : ℝ)
    (V : ℝ → Fin N → ℝ) : Prop :=
  ∀ k, 0 < k → ∀ j',
    (∀ y, 0 < y → y < f j' k → brockMirman_logRHS q f β V k j' y ≤ V k j') ∧
      ∃ y, 0 < y ∧ y < f j' k ∧ V k j' = brockMirman_logRHS q f β V k j' y

/-- `E[A(z′) + B(z′)c | z] = E[A | z] + E[B | z] c`. -/
theorem brockMirman_E_affine (q : Fin N → Fin N → ℝ) (A Bc : Fin N → ℝ) (c : ℝ) (j' : Fin N) :
    finiteChain_E q (fun j => A j + Bc j * c) j' =
      finiteChain_E q A j' + finiteChain_E q Bc j' * c := by
  simp only [finiteChain_E, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- **Verification of a log-linear value function.** Let `V(k, z) = A(z) + B(z) ln k`,
`s(z) = βE[B(z′) | z] > 0`, and suppose that for all `k > 0`
`A(z) + B(z) ln k = ln(f/(1 + s)) + s ln(sf/(1 + s)) + βE[A(z′) | z]` with `f = f(k, z) > 0`.
Then `V` solves (17.4) (log utility, `δ = 1`), and `y = s f(k, z)/(1 + s)` is the **unique**
maximiser. -/
theorem brockMirman_logBellman_of {q : Fin N → Fin N → ℝ} {f : Fin N → ℝ → ℝ} {β : ℝ}
    {A Bc : Fin N → ℝ} (hf : ∀ j k, 0 < k → 0 < f j k)
    (hs : ∀ j', 0 < β * finiteChain_E q Bc j')
    (hV : ∀ k, 0 < k → ∀ j', A j' + Bc j' * Real.log k =
      Real.log (f j' k / (1 + β * finiteChain_E q Bc j')) + β * finiteChain_E q Bc j' *
        Real.log (β * finiteChain_E q Bc j' * f j' k / (1 + β * finiteChain_E q Bc j')) +
        β * finiteChain_E q A j') :
    brockMirman_logBellman q f β (fun k j => A j + Bc j * Real.log k) ∧
      ∀ k, 0 < k → ∀ j', ∀ y, 0 < y → y < f j' k →
        (brockMirman_logRHS q f β (fun k j => A j + Bc j * Real.log k) k j' y =
            A j' + Bc j' * Real.log k ↔
          y = β * finiteChain_E q Bc j' * f j' k / (1 + β * finiteChain_E q Bc j')) := by
  have hrhs : ∀ k j' y, brockMirman_logRHS q f β (fun k j => A j + Bc j * Real.log k) k j' y =
      (Real.log (f j' k - y) + β * finiteChain_E q Bc j' * Real.log y) +
        β * finiteChain_E q A j' := fun k j' y => by
    simp only [brockMirman_logRHS, brockMirman_E_affine]
    ring
  refine ⟨fun k hk j' => ⟨fun y hy0 hy1 => ?_, ?_⟩, fun k hk j' y hy0 hy1 => ⟨fun h => ?_, ?_⟩⟩
  · rw [hrhs]
    change _ ≤ A j' + Bc j' * Real.log k
    rw [hV k hk j']
    have := brockMirman_logSaving (hf j' k hk) (hs j') hy0 hy1
    linarith
  · obtain ⟨h0, h1⟩ := brockMirman_logSaving_mem (hf j' k hk) (hs j')
    refine ⟨_, h0, h1, ?_⟩
    rw [hrhs]
    change A j' + Bc j' * Real.log k = _
    rw [hV k hk j', brockMirman_logSaving_cons (hs j')]
  · by_contra hne
    have := brockMirman_logSaving_lt (hf j' k hk) (hs j') hy0 hy1 hne
    rw [hrhs, hV k hk j'] at h
    linarith
  · rintro rfl
    rw [hrhs, hV k hk j', brockMirman_logSaving_cons (hs j')]

/-- **The linear system `A = g + βE[A | ·]`** has exactly one solution for `0 ≤ β < 1` (a
contraction of modulus `β` in the sup distance; Chapter 16's `lucasTree_contracting`). -/
theorem brockMirman_linear_system {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g : Fin N → ℝ) :
    ∃! A : Fin N → ℝ, ∀ j', A j' = g j' + β * finiteChain_E q A j' := by
  set Q : Fin N → Fin N → ℝ := fun i j => q j i
  have hC := lucasTree_contracting (Q := Q) (fun i j => hq.1 j i) (fun i => hq.2 i) hβ0 hβ1
    (fun _ => 1) g
  have hiff : ∀ p : Fin N → ℝ, lucasTree_priceMap Q β (fun _ => 1) g p = p ↔
      ∀ j', (fun i => g i + p i) j' = g j' + β * finiteChain_E q (fun i => g i + p i) j' := by
    intro p
    rw [funext_iff]
    refine forall_congr' fun j' => ?_
    simp only [lucasTree_priceMap, finiteChain_E, Q, one_mul]
    constructor <;> intro h <;> linarith
  set p := ContractingWith.fixedPoint _ hC
  have hp : lucasTree_priceMap Q β (fun _ => 1) g p = p := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨fun i => g i + p i, (hiff p).1 hp, fun A hA => ?_⟩
  have hA' : lucasTree_priceMap Q β (fun _ => 1) g (fun i => A i - g i) = fun i => A i - g i := by
    refine (hiff _).2 fun j' => ?_
    simp only [add_sub_cancel]
    exact hA j'
  have := ContractingWith.fixedPoint_unique hC hA'
  funext i
  have hi := congrFun this i
  linarith

/-- At a solution of (17.4) of the form `A(z) + B(z) ln k`, saving is valuable:
`s(z) = βE[B(z′) | z] > 0` (otherwise halving the maximiser `y` raises `ln(f − y) + s ln y`). -/
theorem brockMirman_logBellman_pos {q : Fin N → Fin N → ℝ} {f : Fin N → ℝ → ℝ} {β : ℝ}
    {A Bc : Fin N → ℝ} (hB : brockMirman_logBellman q f β (fun k j => A j + Bc j * Real.log k))
    {k : ℝ} (hk : 0 < k) (j' : Fin N) : 0 < β * finiteChain_E q Bc j' := by
  obtain ⟨hle, y, hy0, hy1, hyV⟩ := hB k hk j'
  have h2 := hle (y / 2) (by positivity) (by linarith)
  rw [hyV] at h2
  simp only [brockMirman_logRHS, brockMirman_E_affine] at h2
  rw [Real.log_div hy0.ne' two_ne_zero] at h2
  have hlog : Real.log (f j' k - y) < Real.log (f j' k - y / 2) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_contra hneg
  have hneg' : β * finiteChain_E q Bc j' ≤ 0 := le_of_not_gt hneg
  nlinarith

/-- **The value of a log-linear solution.** If `A(z) + B(z) ln k` solves (17.4), then
`A(z) + B(z) ln k = ln(f/(1 + s)) + s ln(sf/(1 + s)) + βE[A(z′) | z]` with `s = βE[B(z′) | z]`
(the converse of `brockMirman_logBellman_of`). -/
theorem brockMirman_logBellman_value {q : Fin N → Fin N → ℝ} {f : Fin N → ℝ → ℝ} {β : ℝ}
    {A Bc : Fin N → ℝ} (hf : ∀ j k, 0 < k → 0 < f j k)
    (hB : brockMirman_logBellman q f β (fun k j => A j + Bc j * Real.log k))
    {k : ℝ} (hk : 0 < k) (j' : Fin N) :
    A j' + Bc j' * Real.log k =
      Real.log (f j' k / (1 + β * finiteChain_E q Bc j')) + β * finiteChain_E q Bc j' *
        Real.log (β * finiteChain_E q Bc j' * f j' k / (1 + β * finiteChain_E q Bc j')) +
        β * finiteChain_E q A j' := by
  have hs := brockMirman_logBellman_pos hB hk j'
  obtain ⟨hle, y, hy0, hy1, hyV⟩ := hB k hk j'
  have hrhs : ∀ y, brockMirman_logRHS q f β (fun k j => A j + Bc j * Real.log k) k j' y =
      (Real.log (f j' k - y) + β * finiteChain_E q Bc j' * Real.log y) +
        β * finiteChain_E q A j' := fun y => by
    simp only [brockMirman_logRHS, brockMirman_E_affine]
    ring
  obtain ⟨h0, h1⟩ := brockMirman_logSaving_mem (hf j' k hk) hs
  have hup := hle _ h0 h1
  rw [hrhs, brockMirman_logSaving_cons hs] at hup
  have hdown := brockMirman_logSaving (hf j' k hk) hs hy0 hy1
  change A j' + Bc j' * Real.log k = _ at hyV
  change _ ≤ A j' + Bc j' * Real.log k at hup
  rw [hyV, hrhs] at hup ⊢
  linarith

/-- A deterministic transition `z′ = n(z)`: `q_{jj′} = 1` if `j = n(j′)`, else `0`. -/
def brockMirman_detChain (n : Fin N → Fin N) : Fin N → Fin N → ℝ :=
  fun j j' => if j = n j' then 1 else 0

theorem brockMirman_detChain_isTransition (n : Fin N → Fin N) :
    finiteChain_IsTransition (brockMirman_detChain n) :=
  ⟨fun j j' => by unfold brockMirman_detChain; split_ifs <;> norm_num,
    fun j' => by simp [brockMirman_detChain]⟩

theorem brockMirman_detChain_E (n : Fin N → Fin N) (g : Fin N → ℝ) (j' : Fin N) :
    finiteChain_E (brockMirman_detChain n) g j' = g (n j') := by
  simp [finiteChain_E, brockMirman_detChain]

/-- A deterministic transition with `n` nondecreasing is a monotone chain (Assumption 16.6(iii)). -/
theorem brockMirman_detChain_monotone {n : Fin N → Fin N} (hn : Monotone n) :
    assumption_16_6_iii (brockMirman_detChain n) := fun g hg a b hab => by
  simp only [brockMirman_detChain_E]
  exact hg (hn hab)

end LogBellman

section Example171

variable {N : ℕ} {α β : ℝ}

/-- The policy of Example 17.1, `π(k, z) = αβzk^α`. -/
noncomputable def brockMirman_logPolicy (α β z k : ℝ) : ℝ := α * β * z * k ^ α

/-- The stochastic Euler equation (17.8) of Example 17.1 for a policy `π(z, k)`:
`1/(zk^α − π(k, z)) = βE[αz′π(k, z)^{α−1}/(z′π(k, z)^α − π(π(k, z), z′)) | z]`. -/
def brockMirman_euler178 (q : Fin N → Fin N → ℝ) (α β : ℝ) (zv : Fin N → ℝ)
    (pol : ℝ → ℝ → ℝ) (k : ℝ) (j' : Fin N) : Prop :=
  1 / (zv j' * k ^ α - pol (zv j') k) = β * finiteChain_E q (fun j =>
    α * zv j * pol (zv j') k ^ (α - 1) / (zv j * pol (zv j') k ^ α - pol (zv j) (pol (zv j') k)))
    j'

/-- One term of the Euler equation at the policy `αβzk^α`: `αz′p^{α−1}/(z′p^α − αβz′p^α) =
α/((1 − αβ)p)`, independent of `z′`. -/
theorem brockMirman_euler_term (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : β < 1)
    {z' p : ℝ} (hz' : 0 < z') (hp : 0 < p) :
    α * z' * p ^ (α - 1) / (z' * p ^ α - brockMirman_logPolicy α β z' p) =
      α / ((1 - α * β) * p) := by
  have hab : α * β < 1 := by nlinarith
  have hpa : 0 < p ^ α := Real.rpow_pos_of_pos hp α
  have e : z' * p ^ α - brockMirman_logPolicy α β z' p = (1 - α * β) * z' * p ^ α := by
    unfold brockMirman_logPolicy; ring
  rw [e, Real.rpow_sub_one hp.ne']
  have h1 : (1 - α * β) ≠ 0 := by linarith
  field_simp

/-- **Acemoglu, (17.8), Example 17.1, MS p. 650.** For **any** Markov chain on positive `z`, the
policy `π(k, z) = αβzk^α` satisfies the stochastic Euler equation (17.8) at every `k > 0`. -/
theorem equation_17_8 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {k : ℝ} (hk : 0 < k) (j' : Fin N) :
    brockMirman_euler178 q α β zv (brockMirman_logPolicy α β) k j' := by
  have hab : α * β < 1 := by nlinarith
  have hka : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hp : 0 < brockMirman_logPolicy α β (zv j') k := by
    unfold brockMirman_logPolicy; have := hz j'; positivity
  unfold brockMirman_euler178
  simp only [brockMirman_euler_term hα0 hα1 hβ1 (hz _) hp, finiteChain_E_const hq]
  unfold brockMirman_logPolicy
  have h1 : (1 - α * β) ≠ 0 := by linarith
  have h2 : zv j' * k ^ α - α * β * zv j' * k ^ α = (1 - α * β) * (zv j' * k ^ α) := by ring
  rw [h2]
  have := hz j'
  field_simp

/-- **Acemoglu, Proposition 17.1 and Example 17.1: the return is unbounded.** With log utility the
return `ln(zk^α − k′)` is unbounded on the graph of `G` (consumption near `0`), so the
bounded-return Theorems 16.1–16.7 cited in the proof of Proposition 17.1 do not cover Example 17.1;
the log case is handled by direct verification (`example_17_1`). -/
theorem example_17_1_unbounded {z : ℝ} (hz : 0 < z) :
    ¬ ∃ M : ℝ, ∀ k, 0 < k → ∀ y, 0 < y → y < z * k ^ α → |Real.log (z * k ^ α - y)| ≤ M := by
  rintro ⟨M, hM⟩
  set e := min (z / 2) (Real.exp (-(|M| + 1)))
  have he0 : 0 < e := lt_min (by linarith) (Real.exp_pos _)
  have hez : e ≤ z / 2 := min_le_left _ _
  have h := hM 1 one_pos (z - e) (by linarith) (by rw [Real.one_rpow, mul_one]; linarith)
  rw [Real.one_rpow, mul_one, sub_sub_cancel] at h
  have hlog : Real.log e ≤ -(|M| + 1) := by
    rw [← Real.log_exp (-(|M| + 1))]
    exact Real.log_le_log he0 (min_le_right _ _)
  have := neg_abs_le (Real.log e)
  have := le_abs_self M
  have := abs_nonneg M
  have := neg_le_abs (Real.log e)
  linarith [abs_le.1 h]

/-- The guess `π(k, z) = B₀ + B₁zk^α` of Example 17.1. -/
noncomputable def brockMirman_guess (α B₀ B₁ z k : ℝ) : ℝ := B₀ + B₁ * z * k ^ α

/-- **Acemoglu, (17.9), MS p. 650.** Substituting the guess `B₀ + B₁zk^α` into (17.8) gives the
printed (17.9). -/
theorem equation_17_9 (q : Fin N → Fin N → ℝ) (α β B₀ B₁ : ℝ) (zv : Fin N → ℝ) (k : ℝ)
    (j' : Fin N) :
    brockMirman_euler178 q α β zv (brockMirman_guess α B₀ B₁) k j' ↔
      1 / ((1 - B₁) * zv j' * k ^ α - B₀) = β * finiteChain_E q (fun j =>
        α * zv j * (B₀ + B₁ * zv j' * k ^ α) ^ (α - 1) /
          (zv j * (B₀ + B₁ * zv j' * k ^ α) ^ α - B₀ -
            B₁ * zv j * (B₀ + B₁ * zv j' * k ^ α) ^ α)) j' := by
  unfold brockMirman_euler178 brockMirman_guess
  have e : zv j' * k ^ α - (B₀ + B₁ * zv j' * k ^ α) = (1 - B₁) * zv j' * k ^ α - B₀ := by ring
  rw [e]
  have e2 : ∀ j, zv j * (B₀ + B₁ * zv j' * k ^ α) ^ α -
      (B₀ + B₁ * zv j * (B₀ + B₁ * zv j' * k ^ α) ^ α) =
      zv j * (B₀ + B₁ * zv j' * k ^ α) ^ α - B₀ - B₁ * zv j * (B₀ + B₁ * zv j' * k ^ α) ^ α :=
    fun j => by ring
  simp only [e2]

/-- **Acemoglu, Exercise 17.5(1), MS p. 692.** A guess `B₀ + B₁zk^α` with `B₀ ≠ 0` is not a
feasible policy (`0 < π < zk^α` fails for small `k`), so (17.9) — an Euler equation along a
feasible policy — cannot hold for `B₀ ≠ 0`: feasibility at every `k > 0` forces `B₀ = 0`. -/
theorem exercise_17_5_1 (hα0 : 0 < α) {B₀ B₁ z : ℝ}
    (hfeas : ∀ k, 0 < k → 0 < brockMirman_guess α B₀ B₁ z k ∧
      brockMirman_guess α B₀ B₁ z k < z * k ^ α) : B₀ = 0 := by
  have hc : Tendsto (fun k : ℝ => k ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto
    rw [Real.zero_rpow hα0.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun k => brockMirman_guess α B₀ B₁ z k) (𝓝[>] 0) (𝓝 B₀) := by
    have := (hc.const_mul (B₁ * z)).const_add B₀
    simp only [mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    unfold brockMirman_guess; ring
  have hu : Tendsto (fun k : ℝ => z * k ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.const_mul z
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
  have h1 : 0 ≤ B₀ := ge_of_tendsto hg (hev.mono fun k hk => (hfeas k hk).1.le)
  have h2 : B₀ ≤ 0 := le_of_tendsto_of_tendsto hg hu (hev.mono fun k hk => (hfeas k hk).2.le)
  linarith

/-- **Acemoglu, Example 17.1, MS pp. 650–651: `B₁ = αβ`.** With `B₀ = 0` and `0 < B₁ < 1`, the
Euler equation (17.9) at any single `k > 0` and `z_{j′}` forces `B₁ = αβ` ("irrespective of the
exact Markov chain"). -/
theorem example_17_1_B1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {B₁ : ℝ} (hB0 : 0 < B₁) (hB1 : B₁ < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {k : ℝ} (hk : 0 < k) {j' : Fin N}
    (h : brockMirman_euler178 q α β zv (brockMirman_guess α 0 B₁) k j') : B₁ = α * β := by
  have hka : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set p := brockMirman_guess α 0 B₁ (zv j') k with hpdef
  have hp : 0 < p := by
    simp only [hpdef, brockMirman_guess, zero_add]; have := hz j'; positivity
  have hpa : 0 < p ^ α := Real.rpow_pos_of_pos hp α
  have hterm : ∀ j, α * zv j * p ^ (α - 1) / (zv j * p ^ α - brockMirman_guess α 0 B₁ (zv j) p) =
      α / ((1 - B₁) * p) := fun j => by
    have e : zv j * p ^ α - brockMirman_guess α 0 B₁ (zv j) p = (1 - B₁) * zv j * p ^ α := by
      unfold brockMirman_guess; ring
    rw [e, Real.rpow_sub_one hp.ne']
    have h1 : (1 - B₁) ≠ 0 := by linarith
    have := hz j
    field_simp
  unfold brockMirman_euler178 at h
  rw [← hpdef] at h
  simp only [hterm, finiteChain_E_const hq] at h
  have e : zv j' * k ^ α - p = (1 - B₁) * (zv j' * k ^ α) := by
    simp only [hpdef, brockMirman_guess]; ring
  rw [e] at h
  have hp' : p = B₁ * (zv j' * k ^ α) := by simp only [hpdef, brockMirman_guess]; ring
  rw [hp'] at h
  have h1 : (1 - B₁) ≠ 0 := by linarith
  have := hz j'
  field_simp at h
  nlinarith [mul_pos (mul_pos (sub_pos.2 hB1) (hz j')) hka]

/-- `E[a + b g(z′) | z] = a + bE[g(z′) | z]`. -/
theorem brockMirman_E_const_add_mul {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (a b : ℝ) (g : Fin N → ℝ) (j' : Fin N) :
    finiteChain_E q (fun j => a + b * g j) j' = a + b * finiteChain_E q g j' := by
  have := brockMirman_E_affine q (fun _ => a) g b j'
  simp only [finiteChain_E_const hq] at this
  rw [show (fun j => a + b * g j) = fun j => a + g j * b from funext fun j => by ring, this]
  ring

/-- The linear system for the `z`-part of the value function in Example 17.1:
`A(z) = ln z/(1 − αβ) + C + βE[A(z′) | z]`, `C = ln(1 − αβ) + (αβ/(1 − αβ)) ln(αβ)`. -/
def brockMirman_logSystem (q : Fin N → Fin N → ℝ) (α β : ℝ) (zv : Fin N → ℝ)
    (A : Fin N → ℝ) : Prop :=
  ∀ j', A j' = Real.log (zv j') / (1 - α * β) + StokeyLucasPrescott.DeterministicDP.coefC α β +
    β * finiteChain_E q A j'

/-- **Acemoglu, Example 17.1 and Exercise 17.5(2) (corrected), MS pp. 650–651, 692.** For any
Markov chain on positive `z`: the system `A = ln z/(1 − αβ) + C + βE[A]` has a unique solution,
and then `V(k, z) = A(z) + α/(1 − αβ) ln k` solves the Bellman equation (17.4) (log utility,
`f = zk^α`, `δ = 1`) with the **unique** maximiser `π(k, z) = αβzk^α`. -/
theorem example_17_1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) :
    (∃! A, brockMirman_logSystem q α β zv A) ∧
      ∀ A, brockMirman_logSystem q α β zv A →
        brockMirman_logBellman q (fun j k => zv j * k ^ α) β
          (fun k j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log k) ∧
        ∀ k, 0 < k → ∀ j', ∀ y, 0 < y → y < zv j' * k ^ α →
          (brockMirman_logRHS q (fun j k => zv j * k ^ α) β
              (fun k j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log k) k j' y =
            A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log k ↔
          y = brockMirman_logPolicy α β (zv j') k) := by
  have hab : α * β < 1 := by nlinarith
  have h1 : (1 - α * β) ≠ 0 := by linarith
  have hab0 : 0 < α * β := mul_pos hα0 hβ0
  have h1' : 1 - β * α ≠ 0 := by rwa [mul_comm]
  refine ⟨brockMirman_linear_system hq hβ0.le hβ1 _, fun A hA => ?_⟩
  set B := StokeyLucasPrescott.DeterministicDP.coefB α β with hBdef
  have hEB : ∀ j', finiteChain_E q (fun _ => B) j' = B := finiteChain_E_const hq B
  have hs : 0 < β * B := by
    rw [hBdef, StokeyLucasPrescott.DeterministicDP.coefB]
    exact mul_pos hβ0 (div_pos hα0 (by linarith))
  have hsum : 1 + β * B = 1 / (1 - α * β) := by
    rw [hBdef, StokeyLucasPrescott.DeterministicDP.coefB]; field_simp; ring
  have e1 : ∀ x, x / (1 + β * B) = (1 - α * β) * x := fun x => by
    rw [hsum]; field_simp
  have e2 : ∀ x, β * B * x / (1 + β * B) = α * β * x := fun x => by
    rw [hsum, hBdef, StokeyLucasPrescott.DeterministicDP.coefB]; field_simp
  have hf : ∀ j k, 0 < k → 0 < zv j * k ^ α := fun j k hk => by
    have := hz j; have := Real.rpow_pos_of_pos hk α; positivity
  obtain ⟨hbell, hmax⟩ := brockMirman_logBellman_of (q := q) (f := fun j k => zv j * k ^ α)
    (β := β) (A := A) (Bc := fun _ => B) hf (fun j' => by rw [hEB]; exact hs)
    (fun k hk j' => by
      rw [hEB, e1, e2, hA j']
      have hka := Real.rpow_pos_of_pos hk α
      have hzj := hz j'
      have hx : 0 < zv j' * k ^ α := by positivity
      rw [Real.log_mul h1 hx.ne', Real.log_mul hab0.ne' hx.ne', Real.log_mul hzj.ne' hka.ne',
        Real.log_rpow hk]
      simp only [hBdef, StokeyLucasPrescott.DeterministicDP.coefB,
        StokeyLucasPrescott.DeterministicDP.coefC]
      field_simp
      ring)
  refine ⟨hbell, fun k hk j' y hy0 hy1 => ?_⟩
  rw [hmax k hk j' y hy0 hy1, hEB, e2]
  unfold brockMirman_logPolicy
  constructor <;> intro h <;> rw [h] <;> ring

/-- **Acemoglu, Exercise 17.5(2), MS p. 692 (under the needed hypothesis).** If the conditional
mean of `ln z′` is affine in `ln z`, `E[ln z′ | z] = μ + ρ ln z` (e.g. i.i.d. shocks, `ρ = 0`,
or a log-AR(1)), with `βρ ≠ 1`, then `V(k, z) = B₂ + B₃ ln k + B₄ ln z` solves (17.4), with
`B₃ = α/(1 − αβ)`, `B₄ = 1/((1 − αβ)(1 − βρ))`, `B₂ = (C + βB₄μ)/(1 − β)`, and the unique
maximiser is `αβzk^α`. -/
theorem exercise_17_5_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {μ ρ : ℝ} (hρ : β * ρ ≠ 1)
    (hm : ∀ j', finiteChain_E q (fun j => Real.log (zv j)) j' = μ + ρ * Real.log (zv j')) :
    let B₃ := α / (1 - α * β)
    let B₄ := 1 / ((1 - α * β) * (1 - β * ρ))
    let B₂ := (StokeyLucasPrescott.DeterministicDP.coefC α β + β * B₄ * μ) / (1 - β)
    brockMirman_logBellman q (fun j k => zv j * k ^ α) β
        (fun k j => B₂ + B₃ * Real.log k + B₄ * Real.log (zv j)) ∧
      ∀ k, 0 < k → ∀ j', ∀ y, 0 < y → y < zv j' * k ^ α →
        (brockMirman_logRHS q (fun j k => zv j * k ^ α) β
            (fun k j => B₂ + B₃ * Real.log k + B₄ * Real.log (zv j)) k j' y =
          B₂ + B₃ * Real.log k + B₄ * Real.log (zv j') ↔
        y = brockMirman_logPolicy α β (zv j') k) := by
  intro B₃ B₄ B₂
  have hab : α * β < 1 := by nlinarith
  have h1 : (1 - α * β) ≠ 0 := by linarith
  have h2 : (1 - β * ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have h3 : (1 - β) ≠ 0 := by linarith
  set A : Fin N → ℝ := fun j => B₂ + B₄ * Real.log (zv j) with hAdef
  have hA : brockMirman_logSystem q α β zv A := fun j' => by
    simp only [hAdef]
    rw [brockMirman_E_const_add_mul hq, hm j']
    simp only [B₂, B₄]
    field_simp
    ring
  have hV : (fun k j => B₂ + B₃ * Real.log k + B₄ * Real.log (zv j)) =
      fun k j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log k := by
    funext k j
    simp only [hAdef, B₃, StokeyLucasPrescott.DeterministicDP.coefB]
    ring
  obtain ⟨hb, hmax⟩ := (example_17_1 hq hα0 hα1 hβ0 hβ1 hz).2 A hA
  rw [hV]
  refine ⟨hb, fun k hk j' y hy0 hy1 => ?_⟩
  rw [← hmax k hk j' y hy0 hy1]
  have : B₂ + B₃ * Real.log k + B₄ * Real.log (zv j') =
      A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log k := congrFun₂ hV k j'
  rw [this]

/-- The three-state monotone chain of `exercise_17_5_2_printed_false`: `z₁ → z₁`, `z₂ → z₃`,
`z₃ → z₃`. -/
def brockMirman_next3 : Fin 3 → Fin 3 := ![0, 2, 2]

theorem brockMirman_next3_mono : Monotone brockMirman_next3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [brockMirman_next3]

/-- The shock values `z_j = e^j`, so `ln z_j = j`. -/
noncomputable def brockMirman_z3 (j : Fin 3) : ℝ := Real.exp (j : ℕ)

/-- **Acemoglu, Exercise 17.5(2), MS p. 692, as printed: false for a general Markov chain.** For
the monotone chain `z₁ → z₁`, `z₂ → z₃`, `z₃ → z₃` with `z_j = e^{j}` (so `E[ln z′ | z]` is not
affine in `ln z`), **no** `B₂, B₃, B₄` make `V(k, z) = B₂ + B₃ ln k + B₄ ln z` a solution of
(17.4), for any `α` and any `β > 0`. -/
theorem exercise_17_5_2_printed_false (hβ0 : 0 < β) :
    finiteChain_IsTransition (brockMirman_detChain brockMirman_next3) ∧
      assumption_16_6_iii (brockMirman_detChain brockMirman_next3) ∧
      StrictMono brockMirman_z3 ∧
      ¬ ∃ B₂ B₃ B₄ : ℝ, brockMirman_logBellman (brockMirman_detChain brockMirman_next3)
        (fun j k => brockMirman_z3 j * k ^ α) β
        (fun k j => B₂ + B₃ * Real.log k + B₄ * Real.log (brockMirman_z3 j)) := by
  refine ⟨brockMirman_detChain_isTransition _, brockMirman_detChain_monotone
    brockMirman_next3_mono, fun a b hab => Real.exp_lt_exp.2 (by exact_mod_cast hab), ?_⟩
  rintro ⟨B₂, B₃, B₄, hB⟩
  set q := brockMirman_detChain brockMirman_next3
  set A : Fin 3 → ℝ := fun j => B₂ + B₄ * Real.log (brockMirman_z3 j)
  have hV : (fun k j => B₂ + B₃ * Real.log k + B₄ * Real.log (brockMirman_z3 j)) =
      fun k j => A j + (fun _ => B₃) j * Real.log k := by
    funext k j; simp only [A]; ring
  rw [hV] at hB
  have hf : ∀ (j : Fin 3) (k : ℝ), 0 < k → 0 < brockMirman_z3 j * k ^ α := fun j k hk => by
    have := Real.rpow_pos_of_pos hk α; unfold brockMirman_z3; positivity
  have hval := fun j' => brockMirman_logBellman_value hf hB one_pos j'
  have hpos := brockMirman_logBellman_pos hB one_pos (0 : Fin 3)
  simp only [q, brockMirman_detChain_E, A, Real.log_one, mul_zero, add_zero, Real.one_rpow,
    mul_one] at hval hpos
  set s := β * B₃
  have hl : ∀ j : Fin 3, Real.log (brockMirman_z3 j) = ((j : ℕ) : ℝ) := fun j => by
    unfold brockMirman_z3; rw [Real.log_exp]
  have hs1 : 0 < 1 + s := by linarith
  have hsplit : ∀ j : Fin 3, Real.log (brockMirman_z3 j / (1 + s)) +
      s * Real.log (s * brockMirman_z3 j / (1 + s)) =
      (1 + s) * ((j : ℕ) : ℝ) - Real.log (1 + s) + s * (Real.log s - Real.log (1 + s)) := by
    intro j
    have hzj : 0 < brockMirman_z3 j := Real.exp_pos _
    rw [Real.log_div hzj.ne' hs1.ne', Real.log_div (by positivity) hs1.ne',
      Real.log_mul hpos.ne' hzj.ne', hl]
    ring
  have h0 := hval 0
  have h1 := hval 1
  have h2 := hval 2
  rw [hsplit] at h0 h1 h2
  simp only [hl, brockMirman_next3] at h0 h1 h2
  norm_num at h0 h1 h2
  have hB4 : B₄ = 1 + s := by linarith
  rw [hB4] at h1
  nlinarith [mul_pos hβ0 hs1]

end Example171

section Proposition172Counterexample

/-- The exponents `α(z₁) = 1/2`, `α(z₂) = 1/4` of the counterexample to Proposition 17.2. -/
noncomputable def brockMirman_alphaZ : Fin 2 → ℝ := ![1 / 2, 1 / 4]

theorem brockMirman_alphaZ_mem (j : Fin 2) :
    0 < brockMirman_alphaZ j ∧ brockMirman_alphaZ j < 1 := by
  fin_cases j <;> norm_num [brockMirman_alphaZ]

/-- The value function of the counterexample:
`V(k, z_j) = C(α_j, β)/(1 − β) + α_j/(1 − α_jβ) ln k` (SLP's `coefC`, `coefB`). -/
noncomputable def brockMirman_cexV (β : ℝ) (k : ℝ) (j : Fin 2) : ℝ :=
  StokeyLucasPrescott.DeterministicDP.coefC (brockMirman_alphaZ j) β / (1 - β) +
    StokeyLucasPrescott.DeterministicDP.coefB (brockMirman_alphaZ j) β * Real.log k

/-- The deterministic log identity behind the counterexample: with `0 < a, β < 1`,
`s = βB(a)`, `C(a)/(1 − β) + B(a) ln k = ln(k^a/(1 + s)) + s ln(sk^a/(1 + s)) + βC(a)/(1 − β)`. -/
theorem brockMirman_cex_identity {a β k : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hk : 0 < k) :
    StokeyLucasPrescott.DeterministicDP.coefC a β / (1 - β) +
        StokeyLucasPrescott.DeterministicDP.coefB a β * Real.log k =
      Real.log (k ^ a / (1 + β * StokeyLucasPrescott.DeterministicDP.coefB a β)) +
        β * StokeyLucasPrescott.DeterministicDP.coefB a β *
          Real.log (β * StokeyLucasPrescott.DeterministicDP.coefB a β * k ^ a /
            (1 + β * StokeyLucasPrescott.DeterministicDP.coefB a β)) +
        β * (StokeyLucasPrescott.DeterministicDP.coefC a β / (1 - β)) := by
  have hab : a * β < 1 := by nlinarith
  have hab0 : 0 < a * β := mul_pos ha0 hβ0
  have h1 : 1 - a * β ≠ 0 := by linarith
  have h1' : 1 - β * a ≠ 0 := by rwa [mul_comm]
  have h3 : 1 - β ≠ 0 := by linarith
  have hsum : 1 + β * StokeyLucasPrescott.DeterministicDP.coefB a β = 1 / (1 - a * β) := by
    rw [StokeyLucasPrescott.DeterministicDP.coefB]; field_simp; ring
  have e2 : β * StokeyLucasPrescott.DeterministicDP.coefB a β * k ^ a /
      (1 + β * StokeyLucasPrescott.DeterministicDP.coefB a β) = a * β * k ^ a := by
    rw [hsum, StokeyLucasPrescott.DeterministicDP.coefB]; field_simp
  rw [e2, hsum]
  have hka := Real.rpow_pos_of_pos hk a
  rw [show k ^ a / (1 / (1 - a * β)) = (1 - a * β) * k ^ a by field_simp,
    Real.log_mul h1 hka.ne', Real.log_mul hab0.ne' hka.ne', Real.log_rpow hk]
  simp only [StokeyLucasPrescott.DeterministicDP.coefB, StokeyLucasPrescott.DeterministicDP.coefC]
  field_simp
  ring

/-- **Acemoglu, Proposition 17.2, MS p. 648: the proof's "similar argument for `z`" is not
valid — an example where the policy decreases in `z`.** This is *not* a refutation of the printed
proposition: the printed hypothesis "`f(k, z_j) > f(k, z_{j′})` for all `k ∈ ℝ₊`" fails here.
Two absorbing shock states (the identity transition, a monotone chain), log utility, full
depreciation, `β = 1/2`, `f(k, z₁) = k^{1/2}`, `f(k, z₂) = k^{1/4}`: `f` is strictly concave and
increasing in `k`, and `f(k, z₂) > f(k, z₁)` on the invariant state space `(0, 1)`, but the two
technologies cross at `k = 1`. `V(k, z_j) = C_j/(1 − β) + α_j/(1 − α_jβ) ln k` solves (17.4)
with the **unique** maximiser `π(k, z_j) = α_jβk^{α_j}`, and `V(·, z_j)` is the value `v*` of the
deterministic problem with technology `k^{α_j}` (SLP's `log_vstar`). Yet
`π(1/4, z₂) < π(1/4, z₁)`. So pointwise ordering of `f` on the set where the state lives does not
give monotonicity in `z`; the argument that would have to use the global ordering is missing
from the book. -/
theorem proposition_17_2_crossing_example :
    finiteChain_IsTransition (brockMirman_detChain (id : Fin 2 → Fin 2)) ∧
      assumption_16_6_iii (brockMirman_detChain (id : Fin 2 → Fin 2)) ∧
      (∀ j, StrictConcaveOn ℝ (Ici 0) (fun k : ℝ => k ^ brockMirman_alphaZ j) ∧
        StrictMonoOn (fun k : ℝ => k ^ brockMirman_alphaZ j) (Ici 0)) ∧
      (∀ k : ℝ, 0 < k → k < 1 → k ^ brockMirman_alphaZ 0 < k ^ brockMirman_alphaZ 1) ∧
      (∀ (j : Fin 2) (k : ℝ), 0 < k → k < 1 →
        brockMirman_logPolicy (brockMirman_alphaZ j) (1 / 2) 1 k < 1) ∧
      brockMirman_logBellman (brockMirman_detChain id) (fun j k => k ^ brockMirman_alphaZ j)
        (1 / 2) (brockMirman_cexV (1 / 2)) ∧
      (∀ k, 0 < k → ∀ j', ∀ y, 0 < y → y < k ^ brockMirman_alphaZ j' →
        (brockMirman_logRHS (brockMirman_detChain id) (fun j k => k ^ brockMirman_alphaZ j)
            (1 / 2) (brockMirman_cexV (1 / 2)) k j' y = brockMirman_cexV (1 / 2) k j' ↔
          y = brockMirman_logPolicy (brockMirman_alphaZ j') (1 / 2) 1 k)) ∧
      (∀ j k (hk : 0 < k), (brockMirman_cexV (1 / 2) k j : EReal) =
        StokeyLucasPrescott.DeterministicDP.vstar
          (StokeyLucasPrescott.DeterministicDP.logΓ (brockMirman_alphaZ j))
          (StokeyLucasPrescott.DeterministicDP.logF (brockMirman_alphaZ j)) (1 / 2) ⟨k, hk⟩) ∧
      brockMirman_logPolicy (brockMirman_alphaZ 1) (1 / 2) 1 (1 / 4) <
        brockMirman_logPolicy (brockMirman_alphaZ 0) (1 / 2) 1 (1 / 4) := by
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  set q := brockMirman_detChain (id : Fin 2 → Fin 2)
  have hEB : ∀ (g : Fin 2 → ℝ) j', finiteChain_E q g j' = g j' := fun g j' =>
    brockMirman_detChain_E id g j'
  have hV : brockMirman_cexV (1 / 2) = fun k j =>
      (fun j => StokeyLucasPrescott.DeterministicDP.coefC (brockMirman_alphaZ j) (1 / 2) /
        (1 - 1 / 2)) j +
      (fun j => StokeyLucasPrescott.DeterministicDP.coefB (brockMirman_alphaZ j) (1 / 2)) j *
        Real.log k := rfl
  have hspos : ∀ j', 0 < 1 / 2 * finiteChain_E q
      (fun j => StokeyLucasPrescott.DeterministicDP.coefB (brockMirman_alphaZ j) (1 / 2)) j' :=
    fun j' => by
      rw [hEB]
      obtain ⟨h0, h1⟩ := brockMirman_alphaZ_mem j'
      exact mul_pos hβ0 (StokeyLucasPrescott.DeterministicDP.coefB_pos h0 h1 hβ1)
  have hf : ∀ (j : Fin 2) (k : ℝ), 0 < k → 0 < k ^ brockMirman_alphaZ j :=
    fun j k hk => Real.rpow_pos_of_pos hk _
  obtain ⟨hbell, hmax⟩ := brockMirman_logBellman_of (q := q)
    (f := fun j k => k ^ brockMirman_alphaZ j) (β := 1 / 2) hf hspos (fun k hk j' => by
      simp only [hEB]
      obtain ⟨h0, h1⟩ := brockMirman_alphaZ_mem j'
      exact brockMirman_cex_identity h0 h1 hβ0 hβ1 hk)
  refine ⟨brockMirman_detChain_isTransition _, brockMirman_detChain_monotone monotone_id,
    fun j => ⟨Real.strictConcaveOn_rpow (brockMirman_alphaZ_mem j).1 (brockMirman_alphaZ_mem j).2,
      Real.strictMonoOn_rpow_Ici_of_exponent_pos (brockMirman_alphaZ_mem j).1⟩,
    fun k hk0 hk1 => Real.rpow_lt_rpow_of_exponent_gt hk0 hk1 (by norm_num [brockMirman_alphaZ]),
    fun j k hk0 hk1 => ?_, hV ▸ hbell, fun k hk j' y hy0 hy1 => ?_, fun j k hk => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := brockMirman_alphaZ_mem j
    have : k ^ brockMirman_alphaZ j < 1 := Real.rpow_lt_one hk0.le hk1 h0
    have hka : 0 < k ^ brockMirman_alphaZ j := Real.rpow_pos_of_pos hk0 _
    unfold brockMirman_logPolicy
    nlinarith
  · rw [hV, hmax k hk j' y hy0 hy1, hEB]
    obtain ⟨h0, h1⟩ := brockMirman_alphaZ_mem j'
    have hab : brockMirman_alphaZ j' * (1 / 2) < 1 := by nlinarith
    have hne : 1 - brockMirman_alphaZ j' * (1 / 2) ≠ 0 := by linarith
    have hne2 : 2 - brockMirman_alphaZ j' ≠ 0 := by linarith
    have e : 1 / 2 * StokeyLucasPrescott.DeterministicDP.coefB (brockMirman_alphaZ j') (1 / 2) *
        k ^ brockMirman_alphaZ j' /
        (1 + 1 / 2 * StokeyLucasPrescott.DeterministicDP.coefB (brockMirman_alphaZ j') (1 / 2)) =
        brockMirman_logPolicy (brockMirman_alphaZ j') (1 / 2) 1 k := by
      unfold brockMirman_logPolicy StokeyLucasPrescott.DeterministicDP.coefB
      field_simp
      ring
    rw [e]
  · obtain ⟨h0, h1⟩ := brockMirman_alphaZ_mem j
    rw [StokeyLucasPrescott.DeterministicDP.log_vstar h0 h1 hβ0 hβ1]
    rfl
  · have h4 : (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) := by norm_num
    have hA : (1 / 4 : ℝ) ^ brockMirman_alphaZ 0 = 1 / 2 := by
      rw [h4, ← Real.rpow_mul (by norm_num)]
      norm_num [brockMirman_alphaZ]
    have hB : (1 / 4 : ℝ) ^ brockMirman_alphaZ 1 = (1 / 2) ^ (1 / 2 : ℝ) := by
      rw [h4, ← Real.rpow_mul (by norm_num)]
      norm_num [brockMirman_alphaZ]
    have hlt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
      (by norm_num)
    unfold brockMirman_logPolicy
    rw [hA, hB]
    norm_num [brockMirman_alphaZ]
    linarith

end Proposition172Counterexample

end Acemoglu.StochasticGrowth
