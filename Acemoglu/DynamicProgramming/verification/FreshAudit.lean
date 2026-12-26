import DeterministicDP
import MathematicalPreliminaries
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DeterministicDP.EulerEquations
import DeterministicDP.Assumption42
import EulerTransversality.Counterexample
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import DeterministicDP.LogGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import EulerTransversality.GrowthModel
import Mathlib.Analysis.SpecificLimits.Basic
import RCKDiscreteTime.Envelope
import RCKDiscreteTime.Dynamics
import DeterministicDynamics.OneSectorGrowth
import EulerTransversality.Sufficiency
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The sequence problem and the principle of optimality (Acemoglu §6.1–6.2, §6.4)

Problem A1 (the sequence problem) and Problem A2 (the Bellman equation) for a stationary
discounted problem with state space `X`, constraint correspondence `G` and return `U`. Values
of the sequence problem lie in the extended reals, as in Stokey–Lucas–Prescott (SLP), whose
Chapter 4 (`DeterministicDP`) supplies the proofs. The book's state space is a subset of `ℝᴷ`;
nothing in this module uses that, so `X` is an arbitrary type.

* `seqProblem_Phi` (`Φ(x(0))`), `seqProblem_Vstar` (`V*`), `seqProblem_IsOptimalPlan`,
  `seqProblem_ProblemA2` (a real `V` solves (6.1)), `assumption_6_1`, `seqProblem_Ubar` (`Ū`).
* `example_6_1`: the one-sector growth model as Problem A1 (feasibility and objective).
* `lemma_6_1`: `Ū(x) = U(x(0), x(1)) + βŪ(x')`.
* `equation_6_9_6_10`, `equation_6_11_6_12`: the book's ε-characterisations of the two
  suprema.
* `theorem_6_1`: `V*` solves (6.1); a real solution with `βᵗV(x(t)) → 0` along every feasible
  plan equals `V*`.
* `theorem_6_2_i`: an optimal plan satisfies (6.3); `equation_6_13`: its tails are optimal.
* `theorem_6_2_ii`: a feasible plan satisfying (6.3) with `limsup βᵗV*(x(t)) ≤ 0` is optimal
  (the corrected second half); `theorem_6_2_ii_of_bounded`: the same when `V*` is real and
  bounded (what the book's proof uses).
* `theorem_6_2_printed_false`: the second half of Theorem 6.2 under Assumption 6.1 alone is
  false (`X = ℝ₊`, `U(x, y) = x − βy`, `G(x) = [0, x/β]`, plan `x(t) = x(0)/βᵗ`).
-/

namespace Acemoglu.DynamicProgramming

open Filter Topology
open StokeyLucasPrescott.DeterministicDP

section SequenceProblem

variable {X : Type*}

/-- Acemoglu, §6.2, MS p. 220: `Φ(x(0))`, the feasible plans from `x(0)` (SLP's `Π(x₀)`). -/
abbrev seqProblem_Phi (G : X → Set X) (x₀ : X) : Set (ℕ → X) := Feasible G x₀

/-- Acemoglu, Problem A1, MS p. 216: `V*(x(0)) = sup_{x ∈ Φ(x(0))} ∑ βᵗ U(x(t), x(t+1))`, in the
extended reals. -/
noncomputable abbrev seqProblem_Vstar (G : X → Set X) (U : X → X → ℝ) (β : ℝ) : X → EReal :=
  vstar G U β

/-- Acemoglu, MS p. 216: a feasible plan attaining `V*(x(0))` is a solution (optimal plan). -/
def seqProblem_IsOptimalPlan (G : X → Set X) (U : X → X → ℝ) (β : ℝ) (x₀ : X) (x : ℕ → X) :
    Prop :=
  x ∈ seqProblem_Phi G x₀ ∧ total U β x = seqProblem_Vstar G U β x₀

/-- Acemoglu, Problem A2 (6.1), MS p. 218: the real-valued `V` satisfies
`V(x) = sup_{y ∈ G(x)} [U(x, y) + βV(y)]` (supremum taken in the extended reals). -/
def seqProblem_ProblemA2 (G : X → Set X) (U : X → X → ℝ) (β : ℝ) (V : X → ℝ) : Prop :=
  SatisfiesFE G U β fun x => (V x : EReal)

/-- Acemoglu, Assumption 6.1, MS p. 220: `G(x)` is nonempty, and along every feasible plan the
partial sums `∑_{t ≤ n} βᵗU(x(t), x(t+1))` converge to a finite limit. -/
structure assumption_6_1 (G : X → Set X) (U : X → X → ℝ) (β : ℝ) : Prop where
  nonempty : ∀ x, (G x).Nonempty
  finite_limit : ∀ x₀, ∀ x ∈ seqProblem_Phi G x₀, ∃ L : ℝ,
    Tendsto (fun n => partialSum U β x n) atTop (𝓝 L)

variable {G : X → Set X} {U : X → X → ℝ} {β : ℝ}

/-- Assumption 6.1 gives SLP's Assumption 4.1. -/
theorem seqProblem_assumption41 (h : assumption_6_1 G U β) : Assumption41 G := h.nonempty

/-- Assumption 6.1 gives SLP's Assumption 4.2 (limits in `R̄`). -/
theorem seqProblem_assumption42 (h : assumption_6_1 G U β) : Assumption42 G U β :=
  fun x₀ x hx => by
    obtain ⟨L, hL⟩ := h.finite_limit x₀ x hx
    exact ⟨L, EReal.tendsto_coe.2 hL⟩

/-- Acemoglu, MS p. 229: `Ū(x) = ∑_{t ≥ 0} βᵗU(x(t), x(t+1))`, the (real) value of a plan. -/
noncomputable def seqProblem_Ubar (U : X → X → ℝ) (β : ℝ) (x : ℕ → X) : ℝ :=
  limUnder atTop fun n => partialSum U β x n

theorem seqProblem_tendsto_Ubar (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : x ∈ seqProblem_Phi G x₀) :
    Tendsto (fun n => partialSum U β x n) atTop (𝓝 (seqProblem_Ubar U β x)) := by
  obtain ⟨L, hL⟩ := h.finite_limit x₀ x hx
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- Under Assumption 6.1 SLP's extended-real value of a plan is the real number `Ū(x)`. -/
theorem seqProblem_total_eq (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : x ∈ seqProblem_Phi G x₀) : total U β x = (seqProblem_Ubar U β x : EReal) :=
  tendsto_nhds_unique (tendsto_total (seqProblem_assumption42 h) hx)
    (EReal.tendsto_coe.2 (seqProblem_tendsto_Ubar h hx))

/-- Acemoglu, Lemma 6.1, MS p. 229: under Assumption 6.1, for every feasible plan,
`Ū(x) = U(x(0), x(1)) + βŪ(x')` with `x' = (x(1), x(2), …)`. -/
theorem lemma_6_1 (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : x ∈ seqProblem_Phi G x₀) :
    seqProblem_Ubar U β x = U (x 0) (x 1) + β * seqProblem_Ubar U β (tail 1 x) := by
  have h1 := (seqProblem_tendsto_Ubar h hx).comp (tendsto_add_atTop_nat 1)
  have h2 := ((seqProblem_tendsto_Ubar h (tail_mem hx 1)).const_mul β).const_add (U (x 0) (x 1))
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply, partialSum_succ]

/-- Lemma 6.1 in SLP's extended-real form (SLP Lemma 4.1). -/
theorem lemma_6_1_ereal (hβ : 0 ≤ β) (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : x ∈ seqProblem_Phi G x₀) :
    total U β x = (U (x 0) (x 1) : EReal) + (β : EReal) * total U β (tail 1 x) :=
  lemma_4_1 hβ (seqProblem_assumption42 h) hx

/-- Acemoglu, (6.9)–(6.10), MS p. 230: when `V*(x(0))` is a real number `r`, it is an upper
bound for `Ū(x)` over `Φ(x(0))` (6.9) and, for every `ε > 0`, some feasible plan has
`r ≤ Ū(x) + ε` (6.10). -/
theorem equation_6_9_6_10 (h : assumption_6_1 G U β) {x₀ : X} {r : ℝ}
    (hr : seqProblem_Vstar G U β x₀ = r) :
    (∀ x ∈ seqProblem_Phi G x₀, seqProblem_Ubar U β x ≤ r) ∧
      ∀ ε > 0, ∃ x ∈ seqProblem_Phi G x₀, r ≤ seqProblem_Ubar U β x + ε := by
  refine ⟨fun x hx => ?_, fun ε hε => ?_⟩
  · have := le_biSup (total U β) hx
    rw [seqProblem_total_eq h hx] at this
    exact EReal.coe_le_coe_iff.1 (this.trans_eq hr)
  · have hlt : ((r - ε : ℝ) : EReal) < seqProblem_Vstar G U β x₀ := by
      rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨x, hx, hxlt⟩ := lt_biSup_iff.1 hlt
    rw [seqProblem_total_eq h hx] at hxlt
    exact ⟨x, hx, by linarith [EReal.coe_lt_coe_iff.1 hxlt]⟩

/-- Acemoglu, (6.11)–(6.12), MS p. 230: a real `V` solves Problem A2 if and only if
`V(x) ≥ U(x, y) + βV(y)` for all `y ∈ G(x)` (6.11) and for every `ε > 0` some `y ∈ G(x)` has
`V(x) ≤ U(x, y) + βV(y) + ε` (6.12). -/
theorem equation_6_11_6_12 (V : X → ℝ) :
    seqProblem_ProblemA2 G U β V ↔
      (∀ x, ∀ y ∈ G x, U x y + β * V y ≤ V x) ∧
        ∀ x, ∀ ε > 0, ∃ y ∈ G x, V x ≤ U x y + β * V y + ε := by
  have hco : ∀ x y, ((U x y : ℝ) : EReal) + (β : EReal) * (V y : EReal) =
      ((U x y + β * V y : ℝ) : EReal) := fun x y => by
    rw [EReal.coe_add, EReal.coe_mul]
  constructor
  · intro hV
    refine ⟨fun x y hy => ?_, fun x ε hε => ?_⟩
    · have := le_biSup (fun y => ((U x y : ℝ) : EReal) + (β : EReal) * (V y : EReal)) hy
      rw [← hV x, hco] at this
      exact EReal.coe_le_coe_iff.1 this
    · have hlt : ((V x - ε : ℝ) : EReal) <
          ⨆ y ∈ G x, ((U x y : ℝ) : EReal) + (β : EReal) * (V y : EReal) := by
        rw [← hV x]; exact EReal.coe_lt_coe_iff.2 (by linarith)
      obtain ⟨y, hy, hylt⟩ := lt_biSup_iff.1 hlt
      rw [hco] at hylt
      exact ⟨y, hy, by linarith [EReal.coe_lt_coe_iff.1 hylt]⟩
  · rintro ⟨h11, h12⟩ x
    refine le_antisymm (le_of_forall_coe_lt_le fun a ha => ?_) (iSup₂_le fun y hy => ?_)
    · obtain ⟨y, hy, hle⟩ := h12 x (V x - a) (by linarith [EReal.coe_lt_coe_iff.1 ha])
      refine le_trans ?_ (le_biSup (fun y => ((U x y : ℝ) : EReal) + (β : EReal) * (V y : EReal))
        hy)
      rw [hco]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    · rw [hco]
      exact EReal.coe_le_coe_iff.2 (h11 x y hy)

/-- Acemoglu, Theorem 6.1 (equivalence of values), MS p. 222: under Assumption 6.1, `V*` solves
Problem A2, and a real solution `V` of Problem A2 with `βᵗV(x(t)) → 0` along every feasible plan
equals `V*`. The book also assumes Assumption 6.2, which is not needed. -/
theorem theorem_6_1 (hβ : 0 ≤ β) (h : assumption_6_1 G U β) :
    SatisfiesFE G U β (seqProblem_Vstar G U β) ∧
      ∀ V : X → ℝ, seqProblem_ProblemA2 G U β V →
        (∀ x₀, ∀ x ∈ seqProblem_Phi G x₀,
          Tendsto (fun t => β ^ t * V (x t)) atTop (𝓝 0)) →
        ∀ x, (V x : EReal) = seqProblem_Vstar G U β x := by
  refine ⟨theorem_4_2 hβ h.nonempty (seqProblem_assumption42 h), fun V hV hlim x => ?_⟩
  have := theorem_4_3 hβ h.nonempty (seqProblem_assumption42 h) hV fun x₀ x hx => by
    have := EReal.tendsto_coe.2 (hlim x₀ x hx)
    simpa only [EReal.coe_mul, EReal.coe_zero] using this
  exact congrFun this x

/-- Acemoglu, Theorem 6.2 (principle of optimality), first half, MS p. 222: under Assumption 6.1
an optimal plan satisfies (6.3) `V*(x*(t)) = U(x*(t), x*(t+1)) + βV*(x*(t+1))` for all `t`. -/
theorem theorem_6_2_i (hβ : 0 < β) (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : seqProblem_IsOptimalPlan G U β x₀ x) (t : ℕ) :
    seqProblem_Vstar G U β (x t) =
      (U (x t) (x (t + 1)) : EReal) + (β : EReal) * seqProblem_Vstar G U β (x (t + 1)) :=
  theorem_4_4 hβ (seqProblem_assumption42 h) hx.1 hx.2 t

/-- Acemoglu, (6.13), proof of Theorem 6.2, MS p. 232: under Assumption 6.1 every tail
`x*ₜ = (x*(t), x*(t+1), …)` of an optimal plan is optimal from `x*(t)`. -/
theorem equation_6_13 (hβ : 0 < β) (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : seqProblem_IsOptimalPlan G U β x₀ x) (t : ℕ) :
    seqProblem_IsOptimalPlan G U β (x t) (tail t x) := by
  induction t with
  | zero =>
    have e : tail 0 x = x := rfl
    rw [e, hx.1.1]
    exact hx
  | succ t ih =>
    set y := tail t x
    have hmem := tail_mem hx.1 (t + 1)
    refine ⟨hmem, le_antisymm (le_biSup _ hmem) (iSup₂_le fun x' hx' => ?_)⟩
    have hc := consPlan_mem (hx.1.2 t) hx'
    have hle : total U β (consPlan (x t) x') ≤ total U β y := ih.2 ▸ le_biSup _ hc
    rw [seqProblem_total_eq h hc, seqProblem_total_eq h ih.1, EReal.coe_le_coe_iff,
      lemma_6_1 h hc, lemma_6_1 h ih.1, tail_consPlan, tail_tail] at hle
    have e0 : y 0 = x t := by simp [y, tail]
    have e1 : y 1 = x (t + 1) := by simp [y, tail, add_comm]
    change U (x t) (x' 0) + _ ≤ U (y 0) (y 1) + _ at hle
    rw [hx'.1, e0, e1, add_le_add_iff_left] at hle
    rw [seqProblem_total_eq h hx', seqProblem_total_eq h hmem, EReal.coe_le_coe_iff]
    exact le_of_mul_le_mul_left hle hβ

/-- Acemoglu, Theorem 6.2, second half, corrected (SLP Theorem 4.5), MS p. 222: a feasible plan
satisfying (6.3) and `limsup βᵗV*(x*(t)) ≤ 0` is optimal. -/
theorem theorem_6_2_ii (hβ : 0 ≤ β) (h : assumption_6_1 G U β) {x₀ : X} {x : ℕ → X}
    (hx : x ∈ seqProblem_Phi G x₀)
    (h63 : ∀ t, seqProblem_Vstar G U β (x t) =
      (U (x t) (x (t + 1)) : EReal) + (β : EReal) * seqProblem_Vstar G U β (x (t + 1)))
    (hlim : limsup (fun t => ((β ^ t : ℝ) : EReal) * seqProblem_Vstar G U β (x t)) atTop ≤ 0) :
    seqProblem_IsOptimalPlan G U β x₀ x :=
  ⟨hx, theorem_4_5 hβ (seqProblem_assumption42 h) hx h63 hlim⟩

/-- Acemoglu, Theorem 6.2, second half, under the boundedness of `V*` used in the book's proof
(MS p. 232): if `V*` is a bounded real function and `0 ≤ β < 1`, a feasible plan satisfying (6.3)
is optimal. -/
theorem theorem_6_2_ii_of_bounded (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : assumption_6_1 G U β)
    {V : X → ℝ} (hV : ∀ x, seqProblem_Vstar G U β x = (V x : EReal)) {B : ℝ}
    (hB : ∀ x, |V x| ≤ B) {x₀ : X} {x : ℕ → X} (hx : x ∈ seqProblem_Phi G x₀)
    (h63 : ∀ t, seqProblem_Vstar G U β (x t) =
      (U (x t) (x (t + 1)) : EReal) + (β : EReal) * seqProblem_Vstar G U β (x (t + 1))) :
    seqProblem_IsOptimalPlan G U β x₀ x := by
  refine theorem_6_2_ii hβ0 h hx h63 (le_of_eq ?_)
  have hr : Tendsto (fun t => β ^ t * V (x t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => β ^ t * B) (fun t => ?_) ?_
    · rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hβ0, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hβ0 t)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const B
  have := EReal.tendsto_coe.2 hr
  simp only [EReal.coe_mul, EReal.coe_zero] at this
  simp only [hV]
  exact this.limsup_eq

/-- Assumption 6.1 holds in SLP's consumption example without borrowing (`X = ℝ₊`,
`G(x) = [0, x/β]`, `U(x, y) = x − βy`): the partial sums are `x(0) − βⁿ⁺¹x(n+1)`, nondecreasing
and bounded by `x(0)`. -/
theorem seqProblem_save_assumption_6_1 (hβ : 0 < β) : assumption_6_1 (saveΓ β) (saveF β) β := by
  refine ⟨save_assumption41 hβ, fun x₀ x hx => ?_⟩
  have hmono : Monotone fun n => partialSum (saveF β) β x n := fun m n hmn => by
    have := monotone_partialSum_consF (β := β) (x := fun t => (x t).1) hβ (fun t => hx.2 t) hmn
    simpa only [save_partialSum, partialSum_consF] using this
  have hbdd : BddAbove (Set.range fun n => partialSum (saveF β) β x n) := by
    refine ⟨(x 0).1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change partialSum (saveF β) β x n ≤ (x 0).1
    rw [save_partialSum]
    have := mul_nonneg (pow_nonneg hβ.le (n + 1)) (x (n + 1)).2
    linarith
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- Acemoglu, Theorem 6.2, second half, **as printed** (MS p. 222) is false: under Assumption 6.1
alone a feasible plan satisfying (6.3) need not be optimal. On `X = ℝ₊ ⊆ ℝ` with `β = 1/2`,
`U(x, y) = x − βy` and `G(x) = [0, x/β]`, Assumption 6.1 holds, `V*(x) = x` (so every plan
satisfies (6.3)), and the plan `x(t) = 1/βᵗ` from `x(0) = 1` has value `0 < 1`. -/
theorem theorem_6_2_printed_false :
    ¬ ∀ (S : Set ℝ) (G : S → Set S) (U : S → S → ℝ) (β : ℝ), 0 < β → β < 1 →
      assumption_6_1 G U β → ∀ (x₀ : S) (x : ℕ → S), x ∈ seqProblem_Phi G x₀ →
        (∀ t, seqProblem_Vstar G U β (x t) =
          (U (x t) (x (t + 1)) : EReal) + (β : EReal) * seqProblem_Vstar G U β (x (t + 1))) →
        seqProblem_IsOptimalPlan G U β x₀ x := by
  intro hall
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  set x₀ : NNR := ⟨1, zero_le_one⟩
  have hopt := hall (Set.Ici 0) (saveΓ (1 / 2)) (saveF (1 / 2)) (1 / 2) hβ (by norm_num)
    (seqProblem_save_assumption_6_1 hβ) x₀ (hoard (1 / 2) hβ x₀) (hoard_mem hβ x₀)
    (save_all_satisfy_9 hβ (hoard_mem hβ x₀))
  have h2 := hopt.2
  change total (saveF (1 / 2)) (1 / 2) (hoard (1 / 2) hβ x₀) =
    vstar (saveΓ (1 / 2)) (saveF (1 / 2)) (1 / 2) x₀ at h2
  rw [save_hoard_total hβ, save_vstar hβ] at h2
  exact absurd (EReal.coe_eq_zero.1 h2.symm) one_ne_zero

end SequenceProblem

section GrowthAsProblemA1

/-- Acemoglu, Example 6.1, MS p. 217: the one-sector growth model's constraint correspondence on
`X = ℝ₊`, `G(k) = [0, f(k) + (1 − δ)k]`. -/
def example_6_1_G (f : ℝ → ℝ) (δ : ℝ) (k : Set.Ici (0 : ℝ)) : Set (Set.Ici (0 : ℝ)) :=
  {k' | k'.1 ≤ f k.1 + (1 - δ) * k.1}

/-- Acemoglu, Example 6.1, MS p. 217: the return `U(k, k') = u(f(k) − k' + (1 − δ)k)`. -/
def example_6_1_U (u f : ℝ → ℝ) (δ : ℝ) (k k' : Set.Ici (0 : ℝ)) : ℝ :=
  u (f k.1 - k'.1 + (1 - δ) * k.1)

/-- Acemoglu, Example 6.1, MS p. 217: the growth model is Problem A1. A capital path with
`k(t+1) = f(k(t)) − c(t) + (1 − δ)k(t)` and `k(t) ≥ 0` is feasible for `G` exactly when
consumption is nonnegative, and the partial sums of `∑ βᵗU(k(t), k(t+1))` are those of
`∑ βᵗu(c(t))`. -/
theorem example_6_1 (u f : ℝ → ℝ) (δ β : ℝ) (k₀ : Set.Ici (0 : ℝ)) (k : ℕ → Set.Ici (0 : ℝ))
    (c : ℕ → ℝ) (hk : ∀ t, (k (t + 1)).1 = f (k t).1 - c t + (1 - δ) * (k t).1) :
    (k ∈ seqProblem_Phi (example_6_1_G f δ) k₀ ↔ k 0 = k₀ ∧ ∀ t, 0 ≤ c t) ∧
      ∀ n, partialSum (example_6_1_U u f δ) β k n =
        ∑ t ∈ Finset.range (n + 1), β ^ t * u (c t) := by
  refine ⟨⟨fun h => ⟨h.1, fun t => ?_⟩, fun h => ⟨h.1, fun t => ?_⟩⟩, fun n => ?_⟩
  · have := h.2 t
    simp only [example_6_1_G, Set.mem_ofPred_eq, hk] at this
    linarith
  · simp only [example_6_1_G, Set.mem_ofPred_eq, hk]
    linarith [h.2 t]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [example_6_1_U, hk]
    congr 2
    ring

end GrowthAsProblemA1

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The contraction mapping theorem and applications (Acemoglu §6.3, Exercises 6.2–6.5)

The proofs come from Stokey–Lucas–Prescott Chapter 3 (`MathematicalPreliminaries`: Theorem 3.2,
Corollaries 1–2, Theorem 3.3, Exercise 3.10) and Chapter 4 (`DeterministicDP.blackwell`).

* `definition_6_1` (contraction with modulus `β`), `definition_6_2` (fixed point),
  `example_6_2` (contractions of an interval).
* `theorem_6_7` (contraction mapping theorem), with `equation_6_5`, `equation_6_6` and the rate
  `theorem_6_7_rate`; `theorem_6_7_printed_false`: the space must be nonempty.
* `theorem_6_8` (fixed points in closed invariant sets); `theorem_6_8_printed_false`: the
  invariant set must be nonempty.
* `theorem_6_9` (Blackwell's sufficient conditions) on the bounded functions on `X ⊆ ℝᴷ` with
  the sup distance, and `theorem_6_9_continuous` on the bounded continuous functions.
* `example_6_3`: `Tg(z) = c + ∫₀ᶻ f(g(x)) dx` is a contraction on `C[0, s]` when `sM < 1`, and
  its fixed point is the unique solution of `ẋ = f(x)`, `x(0) = c`.
* `exercise_6_2` (`Tⁿ` a contraction), `exercise_6_3` (corrected: `z′` is the fixed point; plus
  the a priori and a posteriori error bounds), `exercise_6_3_printed_false`.
* `exercise_6_4_1`–`exercise_6_4_4`: `‖Tⁿg − Tⁿg̃‖ ≤ Mⁿsⁿ/n! ‖g − g̃‖` and the unique solution
  on `[0, s]` for every `s > 0`.
* `exercise_6_5`: the implicit function `φ(y(x), x) = 0` by the contraction
  `Ty = y − φ(y, ·)/M` on `C[a, b]`, modulus `1 − m/M`; `exercise_6_5_printed_false`: `C¹[a, b]`
  with the sup norm (the book's space) is not complete.
-/

namespace Acemoglu.DynamicProgramming

open Filter Topology Set MeasureTheory intervalIntegral
open StokeyLucasPrescott.MathematicalPreliminaries

section ContractionMapping

variable {S : Type*} [MetricSpace S]

/-- Acemoglu, Definition 6.1, MS p. 225: `T : S → S` is a contraction with modulus `β ∈ (0, 1)`
if `d(Tz₁, Tz₂) ≤ βd(z₁, z₂)` for all `z₁, z₂`. -/
def definition_6_1 (T : S → S) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∀ z₁ z₂, dist (T z₁) (T z₂) ≤ β * dist z₁ z₂

/-- Definition 6.1 is SLP's definition of a contraction (p. 50). -/
theorem definition_6_1_iff (T : S → S) (β : ℝ) : definition_6_1 T β ↔ IsContraction T β :=
  Iff.rfl

/-- Acemoglu, Definition 6.2, MS p. 225: `z` is a fixed point of `T` if `Tz = z`. -/
def definition_6_2 (T : S → S) (z : S) : Prop := T z = z

omit [MetricSpace S] in
theorem definition_6_2_iff (T : S → S) (z : S) : definition_6_2 T z ↔ Function.IsFixedPt T z :=
  Iff.rfl

/-- Acemoglu, Example 6.2, MS p. 225: on `S = [a, b]` with `d(z₁, z₂) = |z₁ − z₂|`, `T` is a
contraction with modulus `β` iff `|Tz₁ − Tz₂|/|z₁ − z₂| ≤ β` whenever `z₁ ≠ z₂`. -/
theorem example_6_2 {a b : ℝ} (T : Icc a b → Icc a b) (β : ℝ) :
    definition_6_1 T β ↔ 0 < β ∧ β < 1 ∧
      ∀ z₁ z₂ : Icc a b, z₁ ≠ z₂ → |((T z₁ : ℝ) - T z₂)| / |((z₁ : ℝ) - z₂)| ≤ β := by
  have hd : ∀ z₁ z₂ : Icc a b, dist z₁ z₂ = |(z₁ : ℝ) - z₂| := fun _ _ => rfl
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z₁ z₂ hne => ?_,
    fun h z₁ z₂ => ?_⟩
  · have hpos : 0 < |(z₁ : ℝ) - z₂| := abs_pos.2 (sub_ne_zero.2 fun e => hne (Subtype.ext e))
    rw [div_le_iff₀ hpos]
    have := h z₁ z₂
    rwa [hd, hd] at this
  · rw [hd, hd]
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · simp
    · have hpos : 0 < |(z₁ : ℝ) - z₂| := abs_pos.2 (sub_ne_zero.2 fun e => hne (Subtype.ext e))
      exact (div_le_iff₀ hpos).1 (h z₁ z₂ hne)

variable {T : S → S} {β : ℝ}

/-- Acemoglu, (6.5), MS p. 226: `d(zₙ₊₁, zₙ) ≤ βⁿd(z₁, z₀)` along `zₙ = Tⁿz₀`. -/
theorem equation_6_5 (hT : definition_6_1 T β) (z₀ : S) (n : ℕ) :
    dist (T^[n + 1] z₀) (T^[n] z₀) ≤ β ^ n * dist (T z₀) z₀ :=
  dist_iterate_succ_le hT z₀ n

/-- Acemoglu, (6.6), MS p. 226: `d(zₘ, zₙ) ≤ βⁿ/(1 − β) d(z₁, z₀)` for `m ≥ n`. -/
theorem equation_6_6 (hT : definition_6_1 T β) (z₀ : S) {m n : ℕ} (hmn : n ≤ m) :
    dist (T^[m] z₀) (T^[n] z₀) ≤ β ^ n / (1 - β) * dist (T z₀) z₀ :=
  dist_iterate_le hT z₀ hmn

/-- Acemoglu, Theorem 6.7 (contraction mapping theorem), MS p. 225: a contraction on a complete
(nonempty) metric space has a unique fixed point. -/
theorem theorem_6_7 [CompleteSpace S] [Nonempty S] (hT : definition_6_1 T β) :
    ∃! z, definition_6_2 T z := by
  obtain ⟨v, hv, huniq, -⟩ := theorem_3_2 hT
  exact ⟨v, hv, huniq⟩

/-- The proof of Theorem 6.7 (MS p. 226): the successive approximations converge to the fixed
point at rate `βⁿ`. -/
theorem theorem_6_7_rate [CompleteSpace S] [Nonempty S] (hT : definition_6_1 T β) :
    ∃ z, T z = z ∧ ∀ z₀ (n : ℕ), dist (T^[n] z₀) z ≤ β ^ n * dist z₀ z := by
  obtain ⟨v, hv, -, hrate⟩ := theorem_3_2 hT
  exact ⟨v, hv, hrate⟩

/-- Acemoglu, Theorem 6.7 **as printed** needs `S` nonempty: on the empty (complete) metric space
every map is a contraction and there is no fixed point. -/
theorem theorem_6_7_printed_false :
    ¬ ∀ (S : Type) [MetricSpace S] [CompleteSpace S] (T : S → S) (β : ℝ),
      definition_6_1 T β → ∃ z, definition_6_2 T z := by
  intro h
  obtain ⟨z, -⟩ := h Empty id (1 / 2) ⟨by norm_num, by norm_num, fun z => z.elim⟩
  exact z.elim

/-- Acemoglu, Theorem 6.8, MS p. 227: if `T` is a contraction with fixed point `zh`, `S′` is a
nonempty closed set with `T(S′) ⊆ S′`, then `zh ∈ S′`; if moreover `T(S′) ⊆ S″ ⊆ S′`, then
`zh ∈ S″`. -/
theorem theorem_6_8 (hT : definition_6_1 T β) {zh : S} (hz : T zh = zh) {S' S'' : Set S}
    (hne : S'.Nonempty) (hcl : IsClosed S') (hmaps : MapsTo T S' S') :
    zh ∈ S' ∧ (MapsTo T S' S'' → S'' ⊆ S' → zh ∈ S'') :=
  ⟨(corollary_1 hT hz hne hcl hmaps hmaps).1, fun h'' _ => (corollary_1 hT hz hne hcl hmaps h'').2⟩

/-- Acemoglu, Theorem 6.8 **as printed** needs `S′` nonempty: `S′ = ∅` is closed and invariant
but does not contain the fixed point. -/
theorem theorem_6_8_printed_false :
    ¬ ∀ (S : Type) [MetricSpace S] [CompleteSpace S] (T : S → S) (β : ℝ) (zh : S),
      definition_6_1 T β → T zh = zh → ∀ S' : Set S, IsClosed S' → MapsTo T S' S' → zh ∈ S' := by
  intro h
  exact h Unit id (1 / 2) () ⟨by norm_num, by norm_num, fun _ _ => by simp⟩ rfl ∅ isClosed_empty
    (mapsTo_empty _ _)

/-- Acemoglu, Theorem 6.9 (Blackwell's sufficient conditions), MS p. 228: on the bounded functions
`B(X)` on `X ⊆ ℝᴷ`, an operator that maps `B(X)` into itself, is monotone and discounts
(`T(f + c) ≤ Tf + βc` for `c ≥ 0`, `β ∈ (0, 1)`) satisfies `‖Tf − Tg‖ ≤ β‖f − g‖` in the sup
distance. -/
theorem theorem_6_9 {K : ℕ} {X : Set (Fin K → ℝ)} {T : (X → ℝ) → (X → ℝ)}
    (hmono : ∀ f g, IsBdd f → IsBdd g → (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    (hdisc : ∀ f, IsBdd f → ∀ c, 0 ≤ c → ∀ x, T (fun x => f x + c) x ≤ T f x + β * c)
    {f g : X → ℝ} (hf : IsBdd f) (hg : IsBdd g) :
    supDist (T f) (T g) ≤ β * supDist f g := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [supDist, Real.iSup_of_isEmpty, mul_zero, le_refl]
  · exact theorem_3_3 (fun f g hf hg hfg => hmono f g hf hg hfg)
      (fun f hf a ha => hdisc f hf a ha) hf hg

/-- Acemoglu, Theorem 6.9 on the bounded continuous functions `C(X)` (with the sup metric): a
monotone, discounting operator is a contraction with modulus `β` in the sense of
Definition 6.1. -/
theorem theorem_6_9_continuous {Y : Type*} [TopologicalSpace Y]
    {T : BoundedContinuousFunction Y ℝ → BoundedContinuousFunction Y ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hmono : ∀ f g, f ≤ g → T f ≤ T g)
    (hdisc : ∀ f c, 0 ≤ c → T (f + BoundedContinuousFunction.const Y c) ≤
      T f + BoundedContinuousFunction.const Y (β * c)) :
    definition_6_1 T β :=
  ⟨hβ0, hβ1, StokeyLucasPrescott.DeterministicDP.blackwell hβ0.le hmono hdisc⟩

/-- Acemoglu, Exercise 6.2, MS p. 254: if `Tⁿ` is a contraction on a complete (nonempty) metric
space for some `n`, then `T` has a unique fixed point. -/
theorem exercise_6_2 [CompleteSpace S] [Nonempty S] {n : ℕ} (hT : definition_6_1 T^[n] β) :
    ∃! z, definition_6_2 T z := by
  obtain ⟨v, hv, huniq, -⟩ := corollary_2 hT
  exact ⟨v, hv, huniq⟩

/-- Acemoglu, Exercise 6.3, corrected, MS p. 254: for a contraction with fixed point `zh`,
`d(Tⁿz, zh) ≤ βⁿd(z, zh)` and `d(Tⁿz, Tⁿz′) ≤ βⁿd(z, z′)`; for computation, the a priori bound
`d(Tⁿz, zh) ≤ βⁿ/(1 − β) d(Tz, z)` and the a posteriori bound
`d(Tⁿz, zh) ≤ d(Tⁿz, Tⁿ⁺¹z)/(1 − β)` say how many iterations reach a given accuracy. -/
theorem exercise_6_3 (hT : definition_6_1 T β) {zh : S} (hz : T zh = zh) (z z' : S) (n : ℕ) :
    dist (T^[n] z) zh ≤ β ^ n * dist z zh ∧ dist (T^[n] z) (T^[n] z') ≤ β ^ n * dist z z' ∧
      dist (T^[n] z) zh ≤ β ^ n / (1 - β) * dist (T z) z ∧
      dist (T^[n] z) zh ≤ dist (T^[n] z) (T^[n + 1] z) / (1 - β) := by
  have hpair : ∀ k (w w' : S), dist (T^[k] w) (T^[k] w') ≤ β ^ k * dist w w' := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w w'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc dist (T (T^[k] w)) (T (T^[k] w')) ≤ β * dist (T^[k] w) (T^[k] w') := hT.2.2 _ _
        _ ≤ β * (β ^ k * dist w w') := mul_le_mul_of_nonneg_left (ih w w') hT.1.le
        _ = β * β ^ k * dist w w' := by ring
  have hfix : ∀ k, T^[k] zh = zh := fun k => Function.iterate_fixed hz k
  have h1 : dist (T^[n] z) zh ≤ β ^ n * dist z zh := by
    have := hpair n z zh
    rwa [hfix] at this
  have h1β : 0 < 1 - β := sub_pos.2 hT.2.1
  have hzz : dist z zh ≤ dist (T z) z / (1 - β) := by
    rw [le_div_iff₀ h1β]
    have ht := dist_triangle z (T z) zh
    have hc : dist (T z) zh ≤ β * dist z zh := by
      have := hT.2.2 z zh
      rwa [hz] at this
    rw [dist_comm z (T z)] at ht
    nlinarith
  refine ⟨h1, hpair n z z', ?_, dist_fixedPoint_le hT hz z n⟩
  calc dist (T^[n] z) zh ≤ β ^ n * dist z zh := h1
    _ ≤ β ^ n * (dist (T z) z / (1 - β)) :=
        mul_le_mul_of_nonneg_left hzz (pow_nonneg hT.1.le n)
    _ = β ^ n / (1 - β) * dist (T z) z := by ring

/-- Acemoglu, Exercise 6.3 **as printed** (`d(Tⁿz, z′) ≤ βⁿd(z, z′)` for all `z, z′`) is false:
for `Tz = z/2` on `ℝ`, `z = z′ = 1`, `n = 1`, the left side is `1/2` and the right side `0`. -/
theorem exercise_6_3_printed_false :
    ¬ ∀ (S : Type) [MetricSpace S] (T : S → S) (β : ℝ), definition_6_1 T β →
      ∀ (z z' : S) (n : ℕ), dist (T^[n] z) z' ≤ β ^ n * dist z z' := by
  intro h
  have hT : definition_6_1 (fun z : ℝ => z / 2) (1 / 2) := ⟨by norm_num, by norm_num,
    fun z₁ z₂ => by
      rw [Real.dist_eq, Real.dist_eq, show z₁ / 2 - z₂ / 2 = (z₁ - z₂) / 2 by ring, abs_div]
      norm_num; linarith [abs_nonneg (z₁ - z₂)]⟩
  have := h ℝ _ _ hT 1 1 1
  norm_num [Real.dist_eq] at this

/-! ### Example 6.3 and Exercise 6.4: `ẋ = f(x)` by successive approximations -/

variable {s M c : ℝ} {f : ℝ → ℝ}

/-- Acemoglu, Example 6.3, MS p. 227: if `f` is continuous and `|f(x″) − f(x′)| ≤ M|x″ − x′|`
(`M > 0`), `Tg(z) = c + ∫₀ᶻ f(g(x)) dx` maps `C[0, s]` into itself (`picard`) and is a
contraction with modulus `sM` when `sM < 1`; its unique fixed point `x*` satisfies `x*(0) = c`
and `ẋ* = f(x*)` on `[0, s]`, and every solution of the differential equation equals `x*`. -/
theorem example_6_3 (hM : 0 < M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 < s) (hsM : s * M < 1) :
    definition_6_1 (picard hs.le hf c) (s * M) ∧ (∃! v, definition_6_2 (picard hs.le hf c) v) ∧
      ∃ v : C(Icc 0 s, ℝ), picard hs.le hf c v = v ∧ ext hs.le v 0 = c ∧
        (∀ t ∈ Icc 0 s, HasDerivWithinAt (ext hs.le v) (f (ext hs.le v t)) (Icc 0 s) t) ∧
        ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 s) → x 0 = c →
          (∀ t ∈ Ioo 0 s, HasDerivAt x (f (x t)) t) → ∀ t ∈ Icc 0 s, x t = ext hs.le v t :=
  ⟨ex_3_10b hM hf hlip hs hsM, theorem_6_7 (ex_3_10b hM hf hlip hs hsM),
    ex_3_10c hM hf hlip hs hsM⟩

/-- Acemoglu, Exercise 6.4(1), MS p. 254: the claims of Example 6.3, and the differential
equation has a unique continuous solution on `[0, s]` when `sM < 1`. -/
theorem exercise_6_4_1 (hM : 0 < M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 < s) (hsM : s * M < 1) :
    definition_6_1 (picard hs.le hf c) (s * M) ∧
      ∃ v : C(Icc 0 s, ℝ), picard hs.le hf c v = v ∧ ext hs.le v 0 = c ∧
        (∀ t ∈ Icc 0 s, HasDerivWithinAt (ext hs.le v) (f (ext hs.le v t)) (Icc 0 s) t) ∧
        ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 s) → x 0 = c →
          (∀ t ∈ Ioo 0 s, HasDerivAt x (f (x t)) t) → ∀ t ∈ Icc 0 s, x t = ext hs.le v t :=
  ⟨(example_6_3 hM hf hlip hs hsM).1, (example_6_3 hM hf hlip hs hsM).2.2⟩

/-- The pointwise bound behind Exercise 6.4(2)–(3): for `z ∈ [0, s]`,
`|Tⁿg(z) − Tⁿg̃(z)| ≤ Mⁿzⁿ/n! ‖g − g̃‖`. -/
theorem contraction_picard_iterate_pointwise (hM : 0 ≤ M) (hf : Continuous f)
    (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|) (hs : 0 ≤ s) (g g' : C(Icc 0 s, ℝ)) (n : ℕ) :
    ∀ z ∈ Icc 0 s, |ext hs ((picard hs hf c)^[n] g) z - ext hs ((picard hs hf c)^[n] g') z| ≤
      M ^ n * z ^ n / n.factorial * dist g g' := by
  induction n with
  | zero =>
    intro z hz
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, ext_of_mem hs _ hz]
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  | succ n ih =>
    intro z hz
    set u := (picard hs hf c)^[n] g
    set w := (picard hs hf c)^[n] g'
    set D := dist g g'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ext_of_mem hs _ hz,
      ext_of_mem hs _ hz, picard_apply, picard_apply, add_sub_add_left_eq_sub]
    have hint : ∀ v : C(Icc 0 s, ℝ), IntervalIntegrable (fun t => f (ext hs v t)) volume 0 z :=
      fun v => (hf.comp (continuous_ext hs v)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hint u) (hint w)]
    have hbound : ∀ᵐ t ∂volume, t ∈ Ioc 0 z →
        ‖f (ext hs u t) - f (ext hs w t)‖ ≤ M ^ (n + 1) * D / n.factorial * t ^ n := by
      refine Eventually.of_forall fun t ht => ?_
      have htS : t ∈ Icc 0 s := ⟨ht.1.le, ht.2.trans hz.2⟩
      rw [Real.norm_eq_abs]
      calc |f (ext hs u t) - f (ext hs w t)| ≤ M * |ext hs u t - ext hs w t| := hlip _ _
        _ ≤ M * (M ^ n * t ^ n / n.factorial * D) := mul_le_mul_of_nonneg_left (ih t htS) hM
        _ = M ^ (n + 1) * D / n.factorial * t ^ n := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le hz.1 hbound
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, integral_pow, Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Acemoglu, Exercise 6.4(3), MS p. 254: `‖Tⁿg − Tⁿg̃‖ ≤ Mⁿ sⁿ/n! ‖g − g̃‖` on `C[0, s]`, for
every `s ≥ 0` and `n`. -/
theorem exercise_6_4_3 (hM : 0 ≤ M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 ≤ s) (g g' : C(Icc 0 s, ℝ)) (n : ℕ) :
    dist ((picard hs hf c)^[n] g) ((picard hs hf c)^[n] g') ≤
      M ^ n * (s ^ n / n.factorial) * dist g g' := by
  refine (ContinuousMap.dist_le (by positivity)).2 fun z => ?_
  have h := contraction_picard_iterate_pointwise (c := c) hM hf hlip hs g g' n z z.2
  rw [ext_of_mem hs _ z.2, ext_of_mem hs _ z.2] at h
  rw [Real.dist_eq]
  refine h.trans ?_
  have hz : (z : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ z.2.1 z.2.2 n
  have hD : 0 ≤ dist g g' := dist_nonneg
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [mul_div_assoc]
  gcongr

/-- Acemoglu, Exercise 6.4(2), MS p. 254: `‖T²g − T²g̃‖ ≤ M² s²/2 ‖g − g̃‖`. -/
theorem exercise_6_4_2 (hM : 0 ≤ M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 ≤ s) (g g' : C(Icc 0 s, ℝ)) :
    dist ((picard hs hf c)^[2] g) ((picard hs hf c)^[2] g') ≤ M ^ 2 * (s ^ 2 / 2) * dist g g' := by
  have := exercise_6_4_3 (c := c) hM hf hlip hs g g' 2
  norm_num at this ⊢
  exact this

/-- Acemoglu, Exercise 6.4(4), MS p. 255: for every `s > 0` (no smallness condition), some
iterate `Tⁿ` is a contraction on `C[0, s]` (as `(sM)ⁿ/n! → 0`), so by Exercise 6.2 `T` has a
unique fixed point `x*`; it solves `ẋ = f(x)`, `x(0) = c` on `[0, s]`, and every solution
coincides with it. -/
theorem exercise_6_4_4 (hM : 0 < M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 < s) :
    (∃ n : ℕ, ∃ β, definition_6_1 (picard hs.le hf c)^[n] β) ∧
      ∃ v : C(Icc 0 s, ℝ), picard hs.le hf c v = v ∧
        (∀ w, picard hs.le hf c w = w → w = v) ∧ ext hs.le v 0 = c ∧
        (∀ t ∈ Icc 0 s, HasDerivWithinAt (ext hs.le v) (f (ext hs.le v t)) (Icc 0 s) t) ∧
        ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 s) → x 0 = c →
          (∀ t ∈ Ioo 0 s, HasDerivAt x (f (x t)) t) → ∀ t ∈ Icc 0 s, x t = ext hs.le v t := by
  -- some iterate is a contraction
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (M * s)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  set β := max ((M * s) ^ n / n.factorial) (1 / 2)
  have hcon : definition_6_1 (picard hs.le hf c)^[n] β := by
    refine ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num), fun g g' => ?_⟩
    refine (exercise_6_4_3 hM.le hf hlip hs.le g g' n).trans
      (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [← mul_div_assoc, ← mul_pow]
    exact le_max_left _ _
  refine ⟨⟨n, β, hcon⟩, ?_⟩
  obtain ⟨v, hv, huniq, -⟩ := corollary_2 hcon
  -- on `[0, s]` the fixed point is its own Picard integral
  have hfix : EqOn (ext hs.le v) (picardFn hs.le f c v) (Icc 0 s) := fun t ht => by
    rw [ext_of_mem hs.le v ht]
    conv_lhs => rw [← hv]
    rfl
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  refine ⟨v, hv, huniq, ?_, fun t ht => ?_, fun x hxc hx0 hxd t ht => ?_⟩
  · rw [hfix h0, picardFn, intervalIntegral.integral_same, add_zero]
  · have hd : HasDerivAt (picardFn hs.le f c v) (f (ext hs.le v t)) t :=
      ((hf.comp (continuous_ext hs.le v)).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c
    exact hd.hasDerivWithinAt.congr hfix (hfix ht)
  · -- `x` restricted to `[0, s]` is a fixed point of `T`
    set xv : C(Icc 0 s, ℝ) :=
      ⟨fun u => x u, hxc.comp_continuous continuous_subtype_val fun u => u.2⟩
    have hxv : picard hs.le hf c xv = xv := by
      ext u
      rw [picard_apply]
      have hsub : Icc 0 (u : ℝ) ⊆ Icc 0 s := Icc_subset_Icc le_rfl u.2.2
      have hcongr : ∫ z in (0 : ℝ)..u, f (ext hs.le xv z) = ∫ z in (0 : ℝ)..u, f (x z) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [uIcc_of_le u.2.1] at hz
        simp only [ext_of_mem hs.le xv (hsub hz)]
        rfl
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.2.1 (hxc.mono hsub)
        (fun z hz => hxd z ⟨hz.1, hz.2.trans_le u.2.2⟩)
        ((hf.comp_continuousOn (hxc.mono hsub)).intervalIntegrable_of_Icc u.2.1)
      rw [hcongr, hftc, hx0]
      change c + (x u - c) = x u
      ring
    have := huniq xv hxv
    rw [ext_of_mem hs.le v ht, ← this]
    rfl

/-! ### Exercise 6.5: the implicit function theorem by a contraction -/

/-- Acemoglu, Exercise 6.5(1), MS p. 255: the operator `(Ty)(x) = y(x) − φ(y(x), x)/M` on
`C[a, b]`. -/
noncomputable def exercise_6_5_T {a b : ℝ} (φ : ℝ → Icc a b → ℝ)
    (hφ : Continuous fun p : ℝ × Icc a b => φ p.1 p.2) (M : ℝ) (y : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) :=
  ⟨fun x => y x - φ (y x) x / M, by
    have : Continuous fun x : Icc a b => φ (y x) x :=
      hφ.comp (y.continuous.prodMk continuous_id)
    fun_prop⟩

/-- Acemoglu, Exercise 6.5, corrected to `C[a, b]`, MS p. 255: let `φ` be continuous on
`ℝ × [a, b]`, differentiable in `y` with `0 < m ≤ ∂φ/∂y ≤ M`, `m < M`. Then `T` is a contraction
on `C[a, b]` with modulus `1 − m/M`, and there is exactly one continuous `y` with
`φ(y(x), x) = 0` for all `x ∈ [a, b]`. -/
theorem exercise_6_5 {a b m : ℝ} [Nonempty (Icc a b)] {φ : ℝ → Icc a b → ℝ}
    (hφ : Continuous fun p : ℝ × Icc a b => φ p.1 p.2) {φy : ℝ → Icc a b → ℝ}
    (hderiv : ∀ x y, HasDerivAt (fun y => φ y x) (φy y x) y)
    (hm : 0 < m) (hmM : m < M) (hbd : ∀ x y, m ≤ φy y x ∧ φy y x ≤ M) :
    definition_6_1 (exercise_6_5_T φ hφ M) (1 - m / M) ∧
      ∃! y : C(Icc a b, ℝ), ∀ x, φ (y x) x = 0 := by
  have hM : 0 < M := hm.trans hmM
  -- the scalar map `g(y) = y − φ(y, x)/M` has derivative in `[0, 1 − m/M]`
  have hlip : ∀ x y y', |(y - φ y x / M) - (y' - φ y' x / M)| ≤ (1 - m / M) * |y - y'| := by
    intro x
    set g : ℝ → ℝ := fun y => y - φ y x / M
    have hg : ∀ y, HasDerivAt g (1 - φy y x / M) y := fun y =>
      (hasDerivAt_id y).sub ((hderiv x y).div_const M)
    have hdiff : Differentiable ℝ g := fun y => (hg y).differentiableAt
    have hmono : Monotone g := monotone_of_deriv_nonneg hdiff fun y => by
      rw [(hg y).deriv, sub_nonneg, div_le_one hM]; exact (hbd x y).2
    have hup : ∀ y y', y' ≤ y → g y - g y' ≤ (1 - m / M) * (y - y') := fun y y' hyy =>
      image_sub_le_mul_sub_of_deriv_le hdiff (fun z => by
        rw [(hg z).deriv]
        have := (hbd x z).1
        have : m / M ≤ φy z x / M := div_le_div_of_nonneg_right this hM.le
        linarith) hyy
    intro y y'
    rcases le_total y' y with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (hmono h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact hup y y' h
    · rw [abs_of_nonpos (sub_nonpos.2 (hmono h)), abs_of_nonpos (sub_nonpos.2 h)]
      have := hup y' y h
      linarith
  have hβ0 : 0 < 1 - m / M := by rw [sub_pos, div_lt_one hM]; exact hmM
  have hβ1 : 1 - m / M < 1 := by have := div_pos hm hM; linarith
  have hcon : definition_6_1 (exercise_6_5_T φ hφ M) (1 - m / M) := by
    refine ⟨hβ0, hβ1, fun y y' => (ContinuousMap.dist_le (by positivity)).2 fun x => ?_⟩
    rw [Real.dist_eq]
    refine (hlip x (y x) (y' x)).trans (mul_le_mul_of_nonneg_left ?_ hβ0.le)
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x
  refine ⟨hcon, ?_⟩
  have hfixiff : ∀ y, exercise_6_5_T φ hφ M y = y ↔ ∀ x, φ (y x) x = 0 := fun y => by
    constructor
    · intro h x
      have := congrArg (fun F : C(Icc a b, ℝ) => F x) h
      simp only [exercise_6_5_T, ContinuousMap.coe_mk] at this
      have h2 : φ (y x) x / M = 0 := by linarith
      rwa [div_eq_zero_iff, or_iff_left hM.ne'] at h2
    · intro h
      ext x
      simp [exercise_6_5_T, h x]
  obtain ⟨y, hy, huniq⟩ := theorem_6_7 hcon
  exact ⟨y, (hfixiff y).1 hy, fun w hw => huniq w ((hfixiff w).2 hw)⟩

/-- Acemoglu, Exercise 6.5 **as printed** applies Theorem 6.7 to `C¹([a, b])` with the sup norm;
that space is not complete (SLP Exercise 3.7b): the contraction argument only produces a
continuous implicit function. -/
theorem exercise_6_5_printed_false {a b : ℝ} (hab : a < b) :
    ¬ IsCompleteFor fun F G : ckSub hab.le 1 => ‖F.1 0 - G.1 0‖ :=
  (ex_3_7b hab).1

end ContractionMapping

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The dynamic programming theorems with bounded returns (Acemoglu §6.2, §6.4, Ex. 6.6, 6.9)

The state space is a set `X` in a real normed space `E` (the book's `X ⊆ ℝᴷ` is
`E = Fin K → ℝ`); `G : X ⇒ X` and `U : X × X → ℝ` as in Problem A1. The proofs are those of
Stokey–Lucas–Prescott §4.2 (`DeterministicDP`: `theorem_4_6`–`theorem_4_8`, `theorem_4_11`).

* `assumption_6_2` (compact `X`, continuous compact-valued `G`, continuous `U` on `X_G`),
  `assumption_6_3` (concavity, strict in `x`; convex graph), `assumption_6_4` (monotonicity),
  `assumption_6_5` (`U` is `C¹` on the interior of `X_G`).
* `assumption_6_1_of_assumption_6_2`: Assumption 6.2 makes `U` bounded and implies
  Assumption 6.1 (MS p. 221).
* `boundedDP_T` (the operator (6.15)), `equation_6_15`, `exercise_6_6` (`T` is a contraction,
  by Blackwell), `boundedDP_V` (its fixed point), `boundedDP_pi` (the policy).
* `theorem_6_3`: the unique bounded solution of (6.1); it equals `V*`; optimal plans exist.
  `theorem_6_2_ii_of_assumption_6_2`: under Assumption 6.2 the second half of Theorem 6.2 holds
  as stated.
* `section_6_4_policy_correspondence` (`Π` is u.h.c.), `section_6_4_concavity_step`.
* `theorem_6_4` (strict concavity), `corollary_6_1` (unique optimal plan, continuous policy
  function), `theorem_6_5` (strictly increasing `V`).
* `boundedDP_ball_eventually`: if `y₀` is interior to `G(x₀)`, a fixed ball around `y₀` lies in
  `G(x)` for all `x` near `x₀` (finite dimensions).
* `theorem_6_6`: `V` is continuously differentiable at an interior `x₀` with
  `π(x₀) ∈ int G(x₀)`, and `DV(x₀) = D_xU(x₀, π(x₀))`.
* `exercise_6_9`: with increasing differences and an ascending `G`, the policy is
  nondecreasing; `exercise_6_9_increasing_differences`: `∂²U/∂x∂y ≥ 0` gives increasing
  differences.
-/

namespace Acemoglu.DynamicProgramming

open Filter Topology Set BoundedContinuousFunction
open StokeyLucasPrescott.DeterministicDP

section BoundedDP

variable {E : Type*} [NormedAddCommGroup E] {X : Set E}

/-- The return as a function on `X × X`. -/
def boundedDP_Uc (U : X → X → ℝ) : X × X → ℝ := fun p => U p.1 p.2

/-- Acemoglu, Assumption 6.2, MS p. 220: `X` is compact, `G` is nonempty, compact-valued and
continuous (lower and upper hemi-continuous), and `U` is continuous on
`X_G = {(x, y) : y ∈ G(x)}`. -/
structure assumption_6_2 (G : X → Set X) (U : X → X → ℝ) : Prop where
  compact : IsCompact X
  nonempty : ∀ x, (G x).Nonempty
  compact_valued : ∀ x, IsCompact (G x)
  lhc : ∀ x, IsLHC G x
  uhc : ∀ x, IsUHC G x
  cont : ContinuousOn (boundedDP_Uc U) (graph G)

section Concave

variable [NormedSpace ℝ E]

/-- Acemoglu, Assumption 6.3, MS p. 221: for `α ∈ (0, 1)` and `(x, y), (x′, y′) ∈ X_G`,
`U(αx + (1 − α)x′, αy + (1 − α)y′) ≥ αU(x, y) + (1 − α)U(x′, y′)`, strictly if `x ≠ x′`
(SLP Assumption 4.7); and `y ∈ G(x)`, `y′ ∈ G(x′)` imply
`αy + (1 − α)y′ ∈ G(αx + (1 − α)x′)` for `α ∈ [0, 1]` (SLP Assumption 4.8). -/
structure assumption_6_3 (hX : Convex ℝ X) (G : X → Set X) (U : X → X → ℝ) : Prop where
  concave : Assumption47 hX G (boundedDP_Uc U)
  convex : Assumption48 hX G

end Concave

/-- Acemoglu, Assumption 6.4, MS p. 222: `U(·, y)` is strictly increasing in the state
(`x < x′` in the order of `E`, for `y ∈ G(x)`), and `x ≤ x′` implies `G(x) ⊆ G(x′)`. -/
structure assumption_6_4 [PartialOrder E] (G : X → Set X) (U : X → X → ℝ) : Prop where
  strictMono : ∀ x x' y, x < x' → y ∈ G x → U x y < U x' y
  mono : ∀ x x', x ≤ x' → G x ⊆ G x'

/-- `X_G` as a subset of `E × E`. -/
def boundedDP_XG (G : X → Set X) : Set (E × E) :=
  {p | ∃ h : p.1 ∈ X ∧ p.2 ∈ X, (⟨p.2, h.2⟩ : X) ∈ G ⟨p.1, h.1⟩}

/-- `U` extended by zero to `E × E`. -/
noncomputable def boundedDP_liftU (U : X → X → ℝ) (p : E × E) : ℝ := by
  classical exact if h : p.1 ∈ X ∧ p.2 ∈ X then U ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0

omit [NormedAddCommGroup E] in
theorem boundedDP_liftU_of_mem (U : X → X → ℝ) {p : E × E} (h : p.1 ∈ X ∧ p.2 ∈ X) :
    boundedDP_liftU U p = U ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ := by
  simp only [boundedDP_liftU, h, and_self, ↓reduceDIte]

/-- Acemoglu, Assumption 6.5, MS p. 222: `U` is continuously differentiable on the interior of
`X_G`. -/
def assumption_6_5 [NormedSpace ℝ E] (G : X → Set X) (U : X → X → ℝ) : Prop :=
  ContDiffOn ℝ 1 (boundedDP_liftU U) (interior (boundedDP_XG G))

/-- `D_xU(x, y)`: the derivative of `U` in its first `K` arguments. -/
noncomputable def boundedDP_DxU [NormedSpace ℝ E] (U : X → X → ℝ) (x y : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ (boundedDP_liftU U) (x, y)).comp (ContinuousLinearMap.inl ℝ E E)

variable {G : X → Set X} {U : X → X → ℝ} {β : ℝ}

theorem boundedDP_assumption43 (h : assumption_6_2 G U) : Assumption43 G :=
  ⟨h.nonempty, h.compact_valued, h.lhc, h.uhc⟩

/-- Acemoglu, MS p. 221: under Assumption 6.2, `X_G` is compact and `U` is bounded on it. -/
theorem boundedDP_bound (h : assumption_6_2 G U) :
    ∃ B, ∀ p ∈ graph G, |boundedDP_Uc U p| ≤ B := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp h.compact
  obtain ⟨B, hB⟩ := (isCompact_graph h.uhc).exists_bound_of_continuousOn h.cont
  exact ⟨B, fun p hp => by simpa only [Real.norm_eq_abs] using hB p hp⟩

theorem boundedDP_assumption44 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Assumption44 G (boundedDP_Uc U) β :=
  ⟨h.cont, boundedDP_bound h, hβ0, hβ1⟩

/-- Acemoglu, MS p. 221: with `0 ≤ β < 1`, Assumption 6.2 implies Assumption 6.1 (the returns
are bounded, so the discounted sums converge absolutely). -/
theorem assumption_6_1_of_assumption_6_2 (h : assumption_6_2 G U) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    assumption_6_1 G U β := by
  obtain ⟨B, hB⟩ := boundedDP_bound h
  refine ⟨h.nonempty, fun x₀ x hx => ?_⟩
  have hs : Summable fun t => β ^ t * U (x t) (x (t + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_left B)
      fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB (x t, x (t + 1)) (hx.2 t)) (pow_nonneg hβ0 t)
  exact ⟨_, hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

/-- Acemoglu, (6.15), MS p. 233: `TV(x) = max_{y ∈ G(x)} {U(x, y) + βV(y)}` on `C(X)`. -/
noncomputable def boundedDP_T (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (X →ᵇ ℝ) → (X →ᵇ ℝ) :=
  bellman (boundedDP_assumption43 h) (boundedDP_assumption44 h hβ0 hβ1)

/-- Acemoglu, (6.15), MS p. 233: the maximum in (6.15) is attained. -/
theorem equation_6_15 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) (V : X →ᵇ ℝ)
    (x : X) : ∃ y ∈ G x, boundedDP_T h hβ0 hβ1 V x = U x y + β * V y ∧
      ∀ z ∈ G x, U x z + β * V z ≤ boundedDP_T h hβ0 hβ1 V x :=
  exists_bellman_argmax _ _ V x

/-- Acemoglu, Exercise 6.6, MS p. 255: `T` in (6.15) is a contraction on `C(X)` with modulus `β`
(Blackwell's conditions, Theorem 6.9). -/
theorem exercise_6_6 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    definition_6_1 (boundedDP_T h hβ0 hβ1) β :=
  theorem_6_9_continuous hβ0 hβ1 (fun _ _ => bellman_mono _ _)
    (fun f a _ => (bellman_add_const _ _ f a).le)

/-- Acemoglu, proof of Theorem 6.4, MS p. 234: the concave functions form a closed subset
`C′(X)` of `C(X)`, and `T` maps it into the strictly concave functions `C″(X)`. -/
theorem section_6_4_concavity_step [NormedSpace ℝ E] {hX : Convex ℝ X}
    (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) (h63 : assumption_6_3 hX G U) :
    IsClosed {f : X →ᵇ ℝ | IsConcaveS hX f} ∧
      ∀ f : X →ᵇ ℝ, IsConcaveS hX f → IsStrictConcaveS hX (boundedDP_T h hβ0 hβ1 f) :=
  ⟨isClosed_concave hX, fun _ hf => bellman_maps_concave _ _ h63.concave h63.convex hf⟩

variable [Nonempty X]

/-- The fixed point of `T`: the value function of Problem A2. -/
noncomputable def boundedDP_V (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) : X →ᵇ ℝ :=
  (theorem_4_6 (boundedDP_assumption43 h) (boundedDP_assumption44 h hβ0 hβ1)).choose

theorem boundedDP_V_fixed (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    boundedDP_T h hβ0 hβ1 (boundedDP_V h hβ0 hβ1) = boundedDP_V h hβ0 hβ1 :=
  (theorem_4_6 (boundedDP_assumption43 h) (boundedDP_assumption44 h hβ0 hβ1)).choose_spec.1

theorem boundedDP_V_eq_vstar (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) (x : X) :
    (boundedDP_V h hβ0 hβ1 x : EReal) = seqProblem_Vstar G U β x :=
  congrFun (fixedPoint_eq_vstar _ _ (boundedDP_V_fixed h hβ0 hβ1)) x

/-- The optimal policy (single-valued under Assumption 6.3, Corollary 6.1). -/
noncomputable def boundedDP_pi (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) : X → X :=
  argmaxFn G (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1))

/-- Acemoglu, MS p. 234: the correspondence `Π` of maximizers in (6.1) is nonempty,
compact-valued and upper hemi-continuous (Theorem of the Maximum). -/
theorem section_6_4_policy_correspondence (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (x : X) :
    (argmax (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1)) G x).Nonempty ∧
      IsCompact (argmax (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1)) G x) ∧
      IsUHC (argmax (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1)) G) x :=
  (theorem_4_6 (boundedDP_assumption43 h) (boundedDP_assumption44 h hβ0 hβ1)).choose_spec.2.2.2 x

/-- Acemoglu, Theorem 6.3 (existence of solutions), MS p. 223: under Assumption 6.2 (which gives
Assumption 6.1) and `β ∈ (0, 1)`, there is a bounded continuous `V` solving (6.1); it is the only
bounded solution, it equals `V*`, and an optimal plan exists from every `x(0)`. -/
theorem theorem_6_3 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : X →ᵇ ℝ, seqProblem_ProblemA2 G U β V ∧
      (∀ W : X → ℝ, (∃ B, ∀ x, |W x| ≤ B) → seqProblem_ProblemA2 G U β W → W = V) ∧
      (∀ x, (V x : EReal) = seqProblem_Vstar G U β x) ∧
      ∀ x₀, ∃ x, seqProblem_IsOptimalPlan G U β x₀ x := by
  set V := boundedDP_V h hβ0 hβ1
  have h61 := assumption_6_1_of_assumption_6_2 h hβ0.le hβ1
  refine ⟨V, satisfiesFE_of_fixed _ _ (boundedDP_V_fixed h hβ0 hβ1), fun W ⟨B, hB⟩ hW => ?_,
    boundedDP_V_eq_vstar h hβ0 hβ1, fun x₀ => ?_⟩
  · funext x
    have hWx := (theorem_6_1 hβ0.le h61).2 W hW (fun x₀ x _ => by
      refine squeeze_zero_norm (a := fun t => β ^ t * B) (fun t => ?_) ?_
      · rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hβ0, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hβ0.le t)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const B) x
    rw [← boundedDP_V_eq_vstar h hβ0 hβ1 x] at hWx
    exact EReal.coe_eq_coe_iff.1 hWx
  · have hne := fun x => ((theorem_4_6 (boundedDP_assumption43 h)
      (boundedDP_assumption44 h hβ0 hβ1)).choose_spec.2.2.2 x).1
    choose next hnext using hne
    have hgen : ∀ t, next^[t + 1] x₀ ∈ argmax (obj (boundedDP_Uc U) β V) G (next^[t] x₀) :=
      fun t => by rw [Function.iterate_succ_apply']; exact hnext _
    exact ⟨fun n => next^[n] x₀, ⟨rfl, fun t => (hgen t).1⟩,
      policy_plan_optimal _ _ (boundedDP_V_fixed h hβ0 hβ1) rfl hgen⟩

/-- Acemoglu, Theorem 6.2, second half, holds as stated once Assumption 6.2 is added (as in the
book's discussion, MS p. 223): `V*` is then bounded, and a feasible plan satisfying (6.3) is
optimal. -/
theorem theorem_6_2_ii_of_assumption_6_2 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    {x₀ : X} {x : ℕ → X} (hx : x ∈ seqProblem_Phi G x₀)
    (h63 : ∀ t, seqProblem_Vstar G U β (x t) =
      (U (x t) (x (t + 1)) : EReal) + (β : EReal) * seqProblem_Vstar G U β (x (t + 1))) :
    seqProblem_IsOptimalPlan G U β x₀ x :=
  theorem_6_2_ii_of_bounded hβ0.le hβ1 (assumption_6_1_of_assumption_6_2 h hβ0.le hβ1)
    (fun x => (boundedDP_V_eq_vstar h hβ0 hβ1 x).symm)
    (fun x => by
      have := (boundedDP_V h hβ0 hβ1).norm_coe_le_norm x
      rwa [Real.norm_eq_abs] at this) hx h63

/-- Acemoglu, Theorem 6.4 (concavity of the value function), MS p. 223: under Assumptions
6.1–6.3 the solution of (6.1) is strictly concave. -/
theorem theorem_6_4 [NormedSpace ℝ E] {hX : Convex ℝ X} (h : assumption_6_2 G U) (hβ0 : 0 < β)
    (hβ1 : β < 1) (h63 : assumption_6_3 hX G U) : IsStrictConcaveS hX (boundedDP_V h hβ0 hβ1) :=
  (theorem_4_8 _ _ h63.concave h63.convex (boundedDP_V_fixed h hβ0 hβ1)).1

/-- An optimal plan follows the maximizers of (6.1) (Theorems 6.2 and 6.3). -/
theorem boundedDP_optimal_mem_argmax (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    {x₀ : X} {x : ℕ → X} (hx : seqProblem_IsOptimalPlan G U β x₀ x) (t : ℕ) :
    x (t + 1) ∈ argmax (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1)) G (x t) := by
  have h63 := theorem_6_2_i hβ0 (assumption_6_1_of_assumption_6_2 h hβ0.le hβ1) hx t
  rw [← boundedDP_V_eq_vstar h hβ0 hβ1, ← boundedDP_V_eq_vstar h hβ0 hβ1, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at h63
  refine ⟨hx.1.2 t, ?_⟩
  have hfix : bellman (boundedDP_assumption43 h) (boundedDP_assumption44 h hβ0 hβ1)
      (boundedDP_V h hβ0 hβ1) = boundedDP_V h hβ0 hβ1 := boundedDP_V_fixed h hβ0 hβ1
  rw [← bellman_apply (boundedDP_assumption43 h) (boundedDP_assumption44 h hβ0 hβ1), hfix, h63]
  rfl

/-- Acemoglu, Corollary 6.1, MS p. 223: under Assumptions 6.1–6.3 the maximizer in (6.1) is
unique, the optimal plan from every `x(0)` is unique and follows `x*(t+1) = π(x*(t))`, and the
policy function `π` is continuous. -/
theorem corollary_6_1 [NormedSpace ℝ E] {hX : Convex ℝ X} (h : assumption_6_2 G U) (hβ0 : 0 < β)
    (hβ1 : β < 1) (h63 : assumption_6_3 hX G U) :
    (∀ x, argmax (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1)) G x =
      {boundedDP_pi h hβ0 hβ1 x}) ∧
    (∀ x₀, ∃! x, seqProblem_IsOptimalPlan G U β x₀ x) ∧
    (∀ x₀ x, seqProblem_IsOptimalPlan G U β x₀ x → ∀ t, x (t + 1) = boundedDP_pi h hβ0 hβ1 (x t))
      ∧ Continuous (boundedDP_pi h hβ0 hβ1) := by
  obtain ⟨-, hU, heq, hcont⟩ := theorem_4_8 _ _ h63.concave h63.convex
    (boundedDP_V_fixed h hβ0 hβ1)
  have hfollow : ∀ x₀ x, seqProblem_IsOptimalPlan G U β x₀ x →
      ∀ t, x (t + 1) = boundedDP_pi h hβ0 hβ1 (x t) := fun x₀ x hx t => by
    have := boundedDP_optimal_mem_argmax h hβ0 hβ1 hx t
    rw [heq] at this
    exact this
  refine ⟨heq, fun x₀ => ?_, hfollow, hcont⟩
  set π := boundedDP_pi h hβ0 hβ1
  have hopt : seqProblem_IsOptimalPlan G U β x₀ fun n => π^[n] x₀ := by
    have hgen : ∀ t, π^[t + 1] x₀ ∈ argmax (obj (boundedDP_Uc U) β (boundedDP_V h hβ0 hβ1)) G
        (π^[t] x₀) := fun t => by
      rw [Function.iterate_succ_apply']; exact hU.argmaxFn_mem _
    exact ⟨⟨rfl, fun t => (hgen t).1⟩,
      policy_plan_optimal _ _ (boundedDP_V_fixed h hβ0 hβ1) rfl hgen⟩
  refine ⟨_, hopt, fun y hy => funext fun n => ?_⟩
  induction n with
  | zero => exact hy.1.1
  | succ n ih => rw [hfollow x₀ y hy n, ih, Function.iterate_succ_apply']

/-- Acemoglu, Theorem 6.5 (monotonicity of the value function), MS p. 224: under Assumptions
6.1, 6.2 and 6.4 the solution `V` of (6.1) is strictly increasing. -/
theorem theorem_6_5 [PartialOrder E] (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h64 : assumption_6_4 G U) : StrictMono (boundedDP_V h hβ0 hβ1) :=
  theorem_4_7 _ _ h64.strictMono h64.mono (boundedDP_V_fixed h hβ0 hβ1)

end BoundedDP

section Differentiability

variable {K : ℕ} {X : Set (Fin K → ℝ)} {G : X → Set X} {U : X → X → ℝ} {β : ℝ}
  {hX : Convex ℝ X}

/-- If `y₀` is interior to `G(x₀)`, then (Assumptions 6.2–6.3, `X ⊆ ℝᴷ`) for some `ρ > 0` the
ball `B(y₀, ρ)` lies in `G(x)` for all `x` in an open neighbourhood of `x₀`. This is what makes
`π(x) ∈ int G(x)` and `(x, π(x)) ∈ int X_G` near `x₀` in the proof of Theorem 6.6. -/
theorem boundedDP_ball_eventually (h : assumption_6_2 G U) (h48 : Assumption48 hX G) {x₀ : X}
    {y₀ : Fin K → ℝ} (hy : y₀ ∈ interior (Subtype.val '' G x₀)) :
    ∃ ρ > 0, ∀ᶠ x in 𝓝 x₀, Metric.ball y₀ ρ ⊆ Subtype.val '' G x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hy
  set δ := r / 4
  have hδ : 0 < δ := by positivity
  have hvint : ∀ j s, vertex y₀ δ j s ∈ interior (Subtype.val '' G x₀) := fun j s => hball (by
    rw [Metric.mem_ball, dist_eq_norm, vertex, add_sub_cancel_left]
    refine (norm_smul_le _ _).trans_lt ?_
    have h1 : ‖(Pi.single j 1 : Fin K → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun k => by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
    have h2 : ‖(if s then 2 * δ else -(2 * δ))‖ = 2 * δ := by
      cases s <;> simp [abs_of_pos hδ]
    rw [h2]
    have h3 : 2 * δ < r := by simp only [δ]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * δ)])
  have hpt : ∀ z ∈ interior (Subtype.val '' G x₀), ∃ w : X, w.1 = z ∧ ∀ᶠ x in 𝓝 x₀, w ∈ G x :=
    fun z hz => by
      obtain ⟨w, -, rfl⟩ := interior_subset hz
      exact ⟨w, rfl, eventually_mem_Γ (boundedDP_assumption43 h) h48 hz⟩
  obtain ⟨w₀, hw₀, hev₀⟩ := hpt y₀ hy
  choose w hw hev using fun j s => hpt _ (hvint j s)
  refine ⟨δ / (K + 1), by positivity, ?_⟩
  have hall : ∀ᶠ x in 𝓝 x₀, w₀ ∈ G x ∧ ∀ j s, w j s ∈ G x :=
    hev₀.and (eventually_all.2 fun j => eventually_all.2 fun s => hev j s)
  filter_upwards [hall] with x hx y hyb
  by_contra hyn
  set P : Set (Fin K → ℝ) := insert y₀ (range fun p : Fin K × Bool => vertex y₀ δ p.1 p.2)
  have hP : P ⊆ Subtype.val '' G x := by
    rintro z (rfl | ⟨p, rfl⟩)
    · exact ⟨w₀, hx.1, hw₀⟩
    · exact ⟨w p.1 p.2, hx.2 p.1 p.2, hw p.1 p.2⟩
  have hcl : IsClosed (convexHull ℝ P) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((Set.finite_range _).insert _)).isClosed
  obtain ⟨f, u, hfy, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ P) hcl
    fun hmem => hyn (convexHull_min hP (convex_image_Γ h48 x) hmem)
  refine no_separation hδ f hfy (hfu _ (subset_convexHull ℝ P (mem_insert _ _)))
    (fun j s => vertex y₀ δ j s)
    (fun j s => hfu _ (subset_convexHull ℝ P (mem_insert_of_mem _ ⟨(j, s), rfl⟩)))
    fun j s => ?_
  have e : vertex y₀ δ j s - vertex y δ j s = y₀ - y := by
    simp only [vertex]; abel
  rw [e, ← dist_eq_norm, dist_comm]
  exact (Metric.mem_ball.1 hyb).le

variable [Nonempty X]

/-- Acemoglu, Theorem 6.6 (differentiability of the value function), MS p. 224: under
Assumptions 6.1, 6.2, 6.3 and 6.5, if `x₀ ∈ Int X` and `π(x₀) ∈ Int G(x₀)`, then `V` is
continuously differentiable at `x₀` with `DV(x₀) = D_xU(x₀, π(x₀))` (6.4). (`V` is extended by
zero outside `X`, which does not matter at interior points.) -/
theorem theorem_6_6 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h63 : assumption_6_3 hX G U) (h65 : assumption_6_5 G U) {x₀ : X}
    (hint : x₀.1 ∈ interior X)
    (hg : (boundedDP_pi h hβ0 hβ1 x₀).1 ∈ interior (Subtype.val '' G x₀)) :
    HasFDerivAt (liftS (boundedDP_V h hβ0 hβ1))
        (boundedDP_DxU U x₀.1 (boundedDP_pi h hβ0 hβ1 x₀).1) x₀.1 ∧
      ContDiffAt ℝ 1 (liftS (boundedDP_V h hβ0 hβ1)) x₀.1 := by
  classical
  set V := boundedDP_V h hβ0 hβ1
  set π := boundedDP_pi h hβ0 hβ1
  set y₀ := (π x₀).1
  obtain ⟨-, hU, -, hπc⟩ := theorem_4_8 _ _ h63.concave h63.convex (boundedDP_V_fixed h hβ0 hβ1)
  -- a ball around `y₀` inside `G(x)` for `x` in an open set `O ⊆ int X`
  obtain ⟨ρ, hρ, hev⟩ := boundedDP_ball_eventually h h63.convex hg
  rw [nhds_subtype, eventually_comap] at hev
  obtain ⟨O, hOsub, hOopen, hxO⟩ := mem_nhds_iff.1 (inter_mem hev (isOpen_interior.mem_nhds hint))
  have hOX : ∀ x ∈ O, x ∈ X := fun x hx => interior_subset (hOsub hx).2
  have hOball : ∀ x (hx : x ∈ O), Metric.ball y₀ ρ ⊆ Subtype.val '' G ⟨x, hOX x hx⟩ :=
    fun x hx => (hOsub hx).1 ⟨x, hOX x hx⟩ rfl
  -- `O × B(y₀, ρ)` is an open subset of `X_G`
  have hXG : O ×ˢ Metric.ball y₀ ρ ⊆ interior (boundedDP_XG G) :=
    interior_maximal (fun p hp => by
      obtain ⟨w, hw, hwp⟩ := hOball p.1 hp.1 hp.2
      refine ⟨⟨hOX p.1 hp.1, hwp ▸ w.2⟩, ?_⟩
      convert hw using 1
      exact Subtype.ext hwp.symm) (hOopen.prod Metric.isOpen_ball)
  -- the policy as a function on `ℝᴷ`
  set P : (Fin K → ℝ) → (Fin K → ℝ) := fun x => if hx : x ∈ X then (π ⟨x, hx⟩).1 else y₀
  have hPO : ∀ x (hx : x ∈ O), P x = (π ⟨x, hOX x hx⟩).1 := fun x hx => by
    simp only [P, hOX x hx, ↓reduceDIte]
  have hPc : ContinuousOn P O := by
    refine ContinuousOn.congr (f := fun x => if hx : x ∈ X then (π ⟨x, hx⟩).1 else y₀) ?_
      fun _ _ => rfl
    intro x hx
    have hXn : X ∈ 𝓝 x := mem_of_superset (hOopen.mem_nhds hx) fun z hz => hOX z hz
    refine (ContinuousAt.continuousWithinAt ?_)
    have hc : ContinuousAt (fun z : X => (π z).1) ⟨x, hOX x hx⟩ :=
      (continuous_subtype_val.comp hπc).continuousAt
    rw [ContinuousAt, ← map_nhds_subtype_coe_eq_nhds (hOX x hx) hXn, tendsto_map'_iff]
    refine (hc.tendsto.congr fun z => ?_).trans_eq ?_
    · simp only [Function.comp_apply, z.2, ↓reduceDIte]
    · simp only [hOX x hx, ↓reduceDIte]
  set O' := O ∩ P ⁻¹' Metric.ball y₀ ρ
  have hO'open : IsOpen O' := hPc.isOpen_inter_preimage hOopen Metric.isOpen_ball
  have hx₀O' : x₀.1 ∈ O' := ⟨hxO, by
    simp only [mem_preimage, P, x₀.2, ↓reduceDIte, Subtype.coe_eta, Metric.mem_ball]
    change dist y₀ y₀ < ρ
    rw [dist_self]; exact hρ⟩
  have hgraph : ∀ x ∈ O', (x, P x) ∈ interior (boundedDP_XG G) := fun x hx => hXG ⟨hx.1, hx.2⟩
  have hdiff : ∀ x ∈ O', HasFDerivAt (boundedDP_liftU U) (fderiv ℝ (boundedDP_liftU U) (x, P x))
      (x, P x) := fun x hx =>
    ((h65.differentiableOn one_ne_zero _ (hgraph x hx)).differentiableAt
      (isOpen_interior.mem_nhds (hgraph x hx))).hasFDerivAt
  -- differentiability at every point of `O'`, by Theorem 4.11
  have hderiv : ∀ x ∈ O', HasFDerivAt (liftS V) (boundedDP_DxU U x (P x)) x := by
    intro x hx
    have hxX := hOX x hx.1
    set a : X := ⟨x, hxX⟩
    have hPa : P x = (π a).1 := hPO x hx.1
    have hint' : X ∈ 𝓝 x := mem_of_superset (hOopen.mem_nhds hx.1) fun z hz => hOX z hz
    have hga : (π a).1 ∈ interior (Subtype.val '' G a) := by
      have hb : (π a).1 ∈ Metric.ball y₀ ρ := hPa ▸ hx.2
      refine mem_interior.2 ⟨Metric.ball (π a).1 (ρ - dist (π a).1 y₀), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (by rw [Metric.mem_ball] at hb; linarith)⟩
      exact (Metric.ball_subset_ball' (by linarith)).trans (hOball x hx.1)
    have hF : HasFDerivAt (liftS fun z : X => boundedDP_Uc U (z, argmaxFn G
        (obj (boundedDP_Uc U) β V) a)) (boundedDP_DxU U x (P x)) x := by
      have hl : HasFDerivAt (fun e => (e, P x)) (ContinuousLinearMap.inl ℝ (Fin K → ℝ) (Fin K → ℝ))
          x := hasFDerivAt_prodMk_left x (P x)
      have hcomp := HasFDerivAt.comp (f := fun e => (e, P x)) x (hdiff x hx) hl
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hint'] with z hz
      simp only [Function.comp_apply, liftS_of_mem _ hz, boundedDP_Uc]
      have hPX : (z, P x).2 ∈ X := by rw [hPa]; exact (π a).2
      rw [boundedDP_liftU_of_mem U (p := (z, P x)) ⟨hz, hPX⟩]
      congr 1
      exact Subtype.ext hPa.symm
    exact theorem_4_11 _ _ h63.concave h63.convex (boundedDP_V_fixed h hβ0 hβ1) hint' hga hF
  have hP₀ : P x₀.1 = y₀ := by simp only [P, x₀.2, ↓reduceDIte, Subtype.coe_eta]; rfl
  refine ⟨hP₀ ▸ hderiv x₀.1 hx₀O', contDiffAt_one_iff.2 ⟨fun x => boundedDP_DxU U x (P x), O',
    hO'open.mem_nhds hx₀O', ?_, hderiv⟩⟩
  -- the derivative is continuous on `O'`
  have hfd : ContinuousOn (fun x => fderiv ℝ (boundedDP_liftU U) (x, P x)) O' :=
    (h65.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).comp
      (continuousOn_id.prodMk (hPc.mono inter_subset_left)) fun x hx => hgraph x hx
  exact hfd.clm_comp continuousOn_const

end Differentiability

section Monotone

variable {X : Set ℝ} [Nonempty X] {hX : Convex ℝ X} {G : X → Set X} {U : X → X → ℝ} {β : ℝ}

/-- Acemoglu, Exercise 6.9, MS p. 256, with the missing hypothesis that `G` is ascending: for
`X ⊆ ℝ`, under Assumptions 6.1–6.3, if `U` has increasing differences
(`U(x, y) + U(x′, y′) ≤ U(x′, y) + U(x, y′)` for `x ≤ x′`, `y′ ≤ y`, the integrated form of
`∂²U/∂x∂y ≥ 0`) and `G` is ascending (`x ≤ x′`, `y ∈ G(x)`, `y′ ∈ G(x′)`, `y′ ≤ y` imply
`y ∈ G(x′)` and `y′ ∈ G(x)`), then the policy function `π` is nondecreasing. -/
theorem exercise_6_9 (h : assumption_6_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h63 : assumption_6_3 hX G U)
    (hasc : ∀ x x' y y', x ≤ x' → y ∈ G x → y' ∈ G x' → y' ≤ y → y ∈ G x' ∧ y' ∈ G x)
    (hsup : ∀ x x' y y' : X, x ≤ x' → y' ≤ y → U x y + U x' y' ≤ U x' y + U x y') :
    Monotone (boundedDP_pi h hβ0 hβ1) := by
  obtain ⟨-, hU, heq, -⟩ := theorem_4_8 _ _ h63.concave h63.convex (boundedDP_V_fixed h hβ0 hβ1)
  set V := boundedDP_V h hβ0 hβ1
  set f := obj (boundedDP_Uc U) β V
  intro x x' hxx
  by_contra hlt
  set y := boundedDP_pi h hβ0 hβ1 x
  set y' := boundedDP_pi h hβ0 hβ1 x'
  have hyy : y' ≤ y := (lt_of_not_ge hlt).le
  have hy : y ∈ argmax f G x := hU.argmaxFn_mem x
  have hy' : y' ∈ argmax f G x' := hU.argmaxFn_mem x'
  obtain ⟨hyx', hy'x⟩ := hasc x x' y y' hxx hy.1 hy'.1 hyy
  have hc := (boundedDP_assumption44 h hβ0 hβ1).cont
  have h1 : f (x, y') ≤ f (x, y) := by
    rw [hy.2]; exact le_maxValue (continuousOn_obj (boundedDP_assumption44 h hβ0 hβ1)
      V.continuous) (h.compact_valued x) hy'x
  have h2 : f (x', y) ≤ f (x', y') := by
    rw [hy'.2]; exact le_maxValue (continuousOn_obj (boundedDP_assumption44 h hβ0 hβ1)
      V.continuous) (h.compact_valued x') hyx'
  have hs := hsup x x' y y' hxx hyy
  simp only [f, obj, boundedDP_Uc] at h1 h2
  -- so `y′` also maximizes at `x`, hence `y′ = y`
  have hmem : y' ∈ argmax f G x := ⟨hy'x, by
    rw [← hy.2]; simp only [f, obj, boundedDP_Uc]; linarith⟩
  rw [heq] at hmem
  exact hlt (le_of_eq hmem.symm)

/-- Acemoglu, Exercise 6.9: `∂²U/∂x∂y ≥ 0` gives increasing differences. If `∂U/∂y = U_y` exists
everywhere and `∂U_y/∂x = U_xy ≥ 0`, then `U(x, y) + U(x′, y′) ≤ U(x′, y) + U(x, y′)` for
`x ≤ x′`, `y′ ≤ y`. -/
theorem exercise_6_9_increasing_differences {U Uy Uxy : ℝ → ℝ → ℝ}
    (hUy : ∀ x y, HasDerivAt (fun y => U x y) (Uy x y) y)
    (hUxy : ∀ x y, HasDerivAt (fun x => Uy x y) (Uxy x y) x) (hpos : ∀ x y, 0 ≤ Uxy x y)
    {x x' y y' : ℝ} (hx : x ≤ x') (hy : y' ≤ y) : U x y + U x' y' ≤ U x' y + U x y' := by
  have hmonoUy : ∀ t, Monotone fun x => Uy x t := fun t =>
    monotone_of_deriv_nonneg (fun x => (hUxy x t).differentiableAt) fun x => by
      rw [(hUxy x t).deriv]; exact hpos x t
  have hg : ∀ t, HasDerivAt (fun t => U x' t - U x t) (Uy x' t - Uy x t) t := fun t =>
    (hUy x' t).sub (hUy x t)
  have hmono : Monotone fun t => U x' t - U x t :=
    monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt) fun t => by
      rw [(hg t).deriv, sub_nonneg]; exact hmonoUy t hx
  have := hmono hy
  simp only at this
  linarith

end Monotone

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The growth model satisfies Assumptions 6.1–6.5 (Acemoglu Exercise 6.1)

The one-sector growth model of Example 6.1, `U(k, k′) = u(f(k) − k′ + (1 − δ)k)` and
`G(k) = [0, f(k) + (1 − δ)k]`, on the compact box `X = [0, k̄]` with `f(k̄) ≤ δk̄` (which keeps
`G(k) ⊆ X`; such `k̄` exists under the Inada conditions).

* `growthDP_G`, `growthDP_U`; `growthDP_G_eq`: `G(k)` is the book's interval.
* `exercise_6_1`: with `f` continuous, strictly increasing, strictly concave and `C¹` on
  `(0, ∞)`, `f(0) ≥ 0`, `0 ≤ δ ≤ 1`, and `u` continuous on `[0, ∞)`, strictly increasing,
  concave and `C¹` on `(0, ∞)`, Assumptions 6.1–6.5 hold.
* `exercise_6_1_instance`: `f = u = √·`, `δ = 1`, `k̄ = 1` (non-vacuity of the assumption
  bundle).
* `exercise_6_1_printed_false`: on Example 6.1's state space `ℝ₊` Assumption 6.2 fails (`ℝ₊` is
  not compact), whatever `u`, `f` and `δ`.
-/

namespace Acemoglu.DynamicProgramming

open Filter Topology Set
open StokeyLucasPrescott.DeterministicDP

section GrowthAssumptions

variable {f u : ℝ → ℝ} {δ kbar β : ℝ}

/-- Acemoglu, Example 6.1 / Exercise 6.1, MS p. 217:
`G(k) = {k′ ∈ [0, k̄] : k′ ≤ f(k) + (1−δ)k}`. -/
def growthDP_G (f : ℝ → ℝ) (δ kbar : ℝ) (k : Icc 0 kbar) : Set (Icc 0 kbar) :=
  {k' | k'.1 ≤ f k.1 + (1 - δ) * k.1}

/-- Acemoglu, Example 6.1, MS p. 217: `U(k, k′) = u(f(k) − k′ + (1 − δ)k)`. -/
def growthDP_U (u f : ℝ → ℝ) (δ kbar : ℝ) (k k' : Icc 0 kbar) : ℝ :=
  u (f k.1 - k'.1 + (1 - δ) * k.1)

/-- With `f` nondecreasing, `0 ≤ δ ≤ 1` and `f(k̄) ≤ δk̄`, `G(k)` is the book's interval
`[0, f(k) + (1 − δ)k]`. -/
theorem growthDP_G_eq (hfmono : MonotoneOn f (Ici 0)) (hδ1 : δ ≤ 1) (hkbar : f kbar ≤ δ * kbar)
    (k : Icc 0 kbar) :
    Subtype.val '' growthDP_G f δ kbar k = Icc 0 (f k.1 + (1 - δ) * k.1) := by
  ext z
  refine ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨w.2.1, hw⟩, fun hz => ⟨⟨z, hz.1, ?_⟩, hz.2, rfl⟩⟩
  have h1 := hfmono k.2.1 (k.2.1.trans k.2.2) k.2.2
  have h2 : (1 - δ) * k.1 ≤ (1 - δ) * kbar := mul_le_mul_of_nonneg_left k.2.2 (by linarith)
  linarith [hz.2]

variable (hfc : ContinuousOn f (Ici 0)) (hfmono : StrictMonoOn f (Ici 0))
  (hfconc : StrictConcaveOn ℝ (Ici 0) f) (hf0 : 0 ≤ f 0) (hfd : ContDiffOn ℝ 1 f (Ioi 0))
  (huc : ContinuousOn u (Ici 0)) (humono : StrictMonoOn u (Ici 0))
  (huconc : ConcaveOn ℝ (Ici 0) u) (hud : ContDiffOn ℝ 1 u (Ioi 0))
  (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkbar0 : 0 ≤ kbar)

include hfmono hf0 hδ1 in
theorem growthDP_g_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ f k + (1 - δ) * k := by
  have := hfmono.monotoneOn (mem_Ici.2 le_rfl) hk hk
  nlinarith

include hfc hfmono hf0 hδ1 huc hkbar0 in
/-- Assumption 6.2 for the growth model on `[0, k̄]`. -/
theorem growthDP_assumption_6_2 :
    assumption_6_2 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) := by
  have hX : IsCompact (Icc 0 kbar) := isCompact_Icc
  have : CompactSpace (Icc 0 kbar) := isCompact_iff_compactSpace.mp hX
  set g : ℝ → ℝ := fun k => f k + (1 - δ) * k
  have hgc : Continuous fun k : Icc 0 kbar => g k.1 :=
    (hfc.comp_continuous continuous_subtype_val fun k => k.2.1).add
      (continuous_const.mul continuous_subtype_val)
  have hg0 : ∀ k : Icc 0 kbar, 0 ≤ g k.1 := fun k => growthDP_g_nonneg hfmono hf0 hδ1 k.2.1
  have hne : ∀ k, (growthDP_G f δ kbar k).Nonempty := fun k =>
    ⟨⟨0, le_rfl, hkbar0⟩, hg0 k⟩
  have hcl : ∀ k, IsClosed (growthDP_G f δ kbar k) := fun k =>
    isClosed_le continuous_subtype_val continuous_const
  refine ⟨hX, hne, fun k => (hcl k).isCompact, fun x => ⟨hne x, fun y hy xs hxs => ?_⟩,
    fun x => ⟨hne x, fun xs hxs ys hys => ?_⟩, ?_⟩
  · -- lower hemi-continuity: `yₙ = min(y, g(xₙ))`
    refine ⟨0, fun n => ⟨min y.1 (g (xs n).1), le_min y.2.1 (hg0 _), (min_le_left _ _).trans
      y.2.2⟩, fun n _ => by
      change min y.1 (g (xs n).1) ≤ g (xs n).1; exact min_le_right _ _, ?_⟩
    rw [tendsto_subtype_rng]
    have hcm : Continuous fun k : Icc 0 kbar => min y.1 (g k.1) := continuous_const.min hgc
    have := (hcm.tendsto x).comp hxs
    simpa only [Function.comp_def, min_eq_left (show y.1 ≤ g x.1 from hy)] using this
  · -- upper hemi-continuity: a convergent subsequence, and the limit stays below `g`
    obtain ⟨y, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := ys) fun _ => mem_univ _
    refine ⟨y, ?_, φ, hφ, hlim⟩
    have h1 : Tendsto (fun n => (ys (φ n)).1) atTop (𝓝 y.1) :=
      (continuous_subtype_val.tendsto y).comp hlim
    have h2 : Tendsto (fun n => g (xs (φ n)).1) atTop (𝓝 (g x.1)) :=
      (hgc.tendsto x).comp (hxs.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hys (φ n)
  · -- continuity of `U` on the graph
    have hc : Continuous fun p : Icc 0 kbar × Icc 0 kbar => f p.1.1 - p.2.1 + (1 - δ) * p.1.1 :=
      ((hfc.comp_continuous (continuous_subtype_val.comp continuous_fst) fun p => p.1.2.1).sub
        (continuous_subtype_val.comp continuous_snd)).add
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    refine huc.comp hc.continuousOn fun p hp => ?_
    change p.2.1 ≤ f p.1.1 + (1 - δ) * p.1.1 at hp
    change 0 ≤ f p.1.1 - p.2.1 + (1 - δ) * p.1.1
    linarith

include hfconc humono huconc in
/-- Assumption 6.3 for the growth model: `U` is concave and strictly concave in `k` (because `f`
is strictly concave and `u` concave and strictly increasing), and the graph of `G` is convex. -/
theorem growthDP_assumption_6_3 :
    assumption_6_3 (convex_Icc 0 kbar) (growthDP_G f δ kbar) (growthDP_U u f δ kbar) := by
  have hcomb : ∀ (a b : Icc 0 kbar) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      θ * f a.1 + (1 - θ) * f b.1 ≤ f (θ * a.1 + (1 - θ) * b.1) := fun a b θ h0 h1 => by
    have h01 : (0 : ℝ) ≤ 1 - θ := by linarith
    have := hfconc.concaveOn.2 (a.2.1 : a.1 ∈ Ici 0) (b.2.1 : b.1 ∈ Ici 0) h0 h01 (by ring)
    simpa only [smul_eq_mul] using this
  refine ⟨fun x y x' y' hy hy' θ h0 h1 => ?_, fun x y x' y' hy hy' θ h0 h1 => ?_⟩
  · change y.1 ≤ f x.1 + (1 - δ) * x.1 at hy
    change y'.1 ≤ f x'.1 + (1 - δ) * x'.1 at hy'
    simp only [boundedDP_Uc, growthDP_U, cmb, smul_eq_mul]
    set c := f x.1 - y.1 + (1 - δ) * x.1
    set c' := f x'.1 - y'.1 + (1 - δ) * x'.1
    have hc : 0 ≤ c := by linarith
    have hc' : 0 ≤ c' := by linarith
    have hmix : 0 ≤ θ * c + (1 - θ) * c' := by nlinarith
    set cθ := f (θ * x.1 + (1 - θ) * x'.1) - (θ * y.1 + (1 - θ) * y'.1) +
      (1 - δ) * (θ * x.1 + (1 - θ) * x'.1)
    have hdiff : cθ - (θ * c + (1 - θ) * c') =
        f (θ * x.1 + (1 - θ) * x'.1) - (θ * f x.1 + (1 - θ) * f x'.1) := by
      simp only [cθ, c, c']; ring
    have hge : θ * c + (1 - θ) * c' ≤ cθ := by
      have := hcomb x x' θ h0.le h1.le; linarith
    have hu : θ * u c + (1 - θ) * u c' ≤ u (θ * c + (1 - θ) * c') := by
      have := huconc.2 (hc : c ∈ Ici 0) (hc' : c' ∈ Ici 0) h0.le (by linarith : (0 : ℝ) ≤ 1 - θ)
        (by ring)
      simpa only [smul_eq_mul] using this
    refine ⟨hu.trans (humono.monotoneOn hmix (hmix.trans hge) hge), fun hne => ?_⟩
    have hstrict : θ * f x.1 + (1 - θ) * f x'.1 < f (θ * x.1 + (1 - θ) * x'.1) := by
      have := hfconc.2 (x.2.1 : x.1 ∈ Ici 0) (x'.2.1 : x'.1 ∈ Ici 0)
        (fun e => hne (Subtype.ext e)) h0 (by linarith : (0 : ℝ) < 1 - θ) (by ring)
      simpa only [smul_eq_mul] using this
    exact hu.trans_lt (humono hmix (hmix.trans hge) (by linarith))
  · change y.1 ≤ f x.1 + (1 - δ) * x.1 at hy
    change y'.1 ≤ f x'.1 + (1 - δ) * x'.1 at hy'
    change θ * y.1 + (1 - θ) * y'.1 ≤ f (θ * x.1 + (1 - θ) * x'.1) +
      (1 - δ) * (θ * x.1 + (1 - θ) * x'.1)
    have := hcomb x x' θ h0 h1
    nlinarith

include hfmono hδ1 humono in
/-- Assumption 6.4 for the growth model: more capital raises consumption for a given `k′` and
enlarges `G`. -/
theorem growthDP_assumption_6_4 :
    assumption_6_4 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) := by
  refine ⟨fun x x' y hxx hy => ?_, fun x x' hxx y hy => ?_⟩
  · change y.1 ≤ f x.1 + (1 - δ) * x.1 at hy
    have hlt : x.1 < x'.1 := hxx
    have hf := hfmono (x.2.1 : x.1 ∈ Ici 0) (x'.2.1 : x'.1 ∈ Ici 0) hlt
    have hk : (1 - δ) * x.1 ≤ (1 - δ) * x'.1 := mul_le_mul_of_nonneg_left hlt.le (by linarith)
    exact humono (show (0 : ℝ) ≤ _ by linarith) (show (0 : ℝ) ≤ _ by linarith) (by linarith)
  · change y.1 ≤ f x.1 + (1 - δ) * x.1 at hy
    change y.1 ≤ f x'.1 + (1 - δ) * x'.1
    have hle : x.1 ≤ x'.1 := hxx
    have hf := hfmono.monotoneOn (x.2.1 : x.1 ∈ Ici 0) (x'.2.1 : x'.1 ∈ Ici 0) hle
    have hk : (1 - δ) * x.1 ≤ (1 - δ) * x'.1 := mul_le_mul_of_nonneg_left hle (by linarith)
    linarith

include hfd hud in
/-- Assumption 6.5 for the growth model: on the interior of `X_G` capital and consumption are
positive, where `U` is `C¹` as a composition of `C¹` functions. -/
theorem growthDP_assumption_6_5 :
    assumption_6_5 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) := by
  set W : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < f p.1 - p.2 + (1 - δ) * p.1}
  -- the interior of `X_G` lies in `W`
  have hW : interior (boundedDP_XG (growthDP_G f δ kbar)) ⊆ W := by
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    have hmem : ∀ q, dist q p < ε → q ∈ boundedDP_XG (growthDP_G f δ kbar) := fun q hq =>
      interior_subset (hball (Metric.mem_ball.2 hq))
    obtain ⟨⟨h1, -⟩, -⟩ := hmem (p.1 - ε / 2, p.2) (by
      rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_self, abs_zero]
      rw [show p.1 - ε / 2 - p.1 = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      exact max_lt (by linarith) hε)
    obtain ⟨hq2, h2⟩ := hmem (p.1, p.2 + ε / 2) (by
      rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_self, abs_zero]
      rw [show p.2 + ε / 2 - p.2 = ε / 2 by ring, abs_of_pos (by positivity)]
      exact max_lt hε (by linarith))
    change p.2 + ε / 2 ≤ f p.1 + (1 - δ) * p.1 at h2
    exact ⟨by linarith [h1.1], by linarith⟩
  have hc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 - p.2 + (1 - δ) * p.1) W :=
    ((hfd.comp contDiff_fst.contDiffOn fun p hp => (hp.1 : p.1 ∈ Ioi 0)).sub
      contDiff_snd.contDiffOn).add (contDiff_const.mul contDiff_fst).contDiffOn
  refine ((hud.comp hc fun p hp => mem_Ioi.2 hp.2).mono hW).congr fun p hp => ?_
  obtain ⟨hpX, -⟩ := interior_subset hp
  rw [boundedDP_liftU_of_mem _ hpX]
  rfl

include hfc hfmono hfconc hf0 hfd huc humono huconc hud hδ1 hkbar0 in
/-- Acemoglu, Exercise 6.1, MS p. 254: the discrete-time growth model of Example 6.1 on the
compact box `[0, k̄]` satisfies Assumptions 6.1–6.5 (for `0 ≤ β < 1`). -/
theorem exercise_6_1 (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    assumption_6_1 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) β ∧
      assumption_6_2 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) ∧
      assumption_6_3 (convex_Icc 0 kbar) (growthDP_G f δ kbar) (growthDP_U u f δ kbar) ∧
      assumption_6_4 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) ∧
      assumption_6_5 (growthDP_G f δ kbar) (growthDP_U u f δ kbar) :=
  ⟨assumption_6_1_of_assumption_6_2
      (growthDP_assumption_6_2 hfc hfmono hf0 huc hδ1 hkbar0) hβ0 hβ1,
    growthDP_assumption_6_2 hfc hfmono hf0 huc hδ1 hkbar0,
    growthDP_assumption_6_3 hfconc humono huconc,
    growthDP_assumption_6_4 hfmono humono hδ1,
    growthDP_assumption_6_5 hfd hud⟩

/-- Non-vacuity of Exercise 6.1: `f(k) = u(k) = √k`, `δ = 1`, `k̄ = 1`, `β = 1/2` satisfy
Assumptions 6.1–6.5. -/
theorem exercise_6_1_instance :
    assumption_6_1 (growthDP_G Real.sqrt 1 1) (growthDP_U Real.sqrt Real.sqrt 1 1) (1 / 2) ∧
      assumption_6_2 (growthDP_G Real.sqrt 1 1) (growthDP_U Real.sqrt Real.sqrt 1 1) ∧
      assumption_6_3 (convex_Icc 0 1) (growthDP_G Real.sqrt 1 1)
        (growthDP_U Real.sqrt Real.sqrt 1 1) ∧
      assumption_6_4 (growthDP_G Real.sqrt 1 1) (growthDP_U Real.sqrt Real.sqrt 1 1) ∧
      assumption_6_5 (growthDP_G Real.sqrt 1 1) (growthDP_U Real.sqrt Real.sqrt 1 1) := by
  have hmono : StrictMonoOn Real.sqrt (Ici 0) := fun a ha _ _ hab => Real.sqrt_lt_sqrt ha hab
  have hd : ContDiffOn ℝ 1 Real.sqrt (Ioi 0) := fun x hx =>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  exact exercise_6_1 Real.continuous_sqrt.continuousOn hmono Real.strictConcaveOn_sqrt
    (by simp) hd Real.continuous_sqrt.continuousOn hmono Real.strictConcaveOn_sqrt.concaveOn hd
    le_rfl zero_le_one (by norm_num) (by norm_num)

/-- Acemoglu, Exercise 6.1 **as posed** on Example 6.1's state space `X = ℝ₊` cannot satisfy
Assumption 6.2: `ℝ₊` is not compact. The box `[0, k̄]` of `exercise_6_1` is needed. -/
theorem exercise_6_1_printed_false (u f : ℝ → ℝ) (δ : ℝ) :
    ¬ assumption_6_2 (example_6_1_G f δ) (example_6_1_U u f δ) :=
  fun h => not_bddAbove_Ici (0 : ℝ) h.compact.isBounded.bddAbove

end GrowthAssumptions

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Logarithmic utility, Cobb–Douglas technology, full depreciation (Acemoglu, Example 6.4 and
Exercise 6.7)

`max Σ βᵗ ln c(t)` subject to `k(t+1) = k(t)^α − c(t)`, `0 < α, β < 1`, recursive form
`V(x) = max_y {ln(x^α − y) + βV(y)}`.

* `example_6_4_euler`: the policy `π(x) = αβx^α` solves the functional Euler equation
  `1/(x^α − π(x)) = βαπ(x)^{α−1}/(π(x)^α − π(π(x)))`.
* `example_6_4`: `V(x) = C/(1 − β) + (α/(1 − αβ)) ln x` is the value function and the plan
  generated by `π` is optimal (SLP's unbounded-returns route, Theorems 4.14 and 4.5).
* `example_6_4_consumption`: `c = (1 − αβ)k^α`; `example_6_4_consumption_printed_false`: the
  printed `c(t) = (1 − βa)k(t)^α` with `a = αβ` is wrong.
* `example_6_4_assumption_6_2_printed_false`: the return `ln(x^α − y)` is unbounded on the graph,
  so Assumption 6.2 fails (the text's claim that Assumptions 6.1–6.5 hold is false).
* `exercise_6_7_1`: `k(t+1) = αβk(t)^α` converges monotonically to `k* = (αβ)^{1/(1−α)}`, the
  unique positive steady state, and consumption moves in the same direction.
* `exercise_6_7_2`: the guess `π(x) = ax^α + bx + c` forces `b = c = 0` and `a = αβ`.
* `exercise_6_7_3`: the guess `V(x) = A ln x + B` with the first-order and envelope conditions
  forces `A = α/(1 − αβ)` and `π(x) = αβx^α`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology Real
open StokeyLucasPrescott.DeterministicDP

section LogGrowth

variable {α β : ℝ}

/-- **Acemoglu, Example 6.4, MS p. 240: the functional Euler equation.** For every `x > 0`, the
policy `π(x) = αβx^α` satisfies `1/(x^α − π(x)) = βαπ(x)^{α−1}/(π(x)^α − π(π(x)))`. -/
theorem example_6_4_euler (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ}
    (hx : 0 < x) :
    let pol : ℝ → ℝ := fun z => α * β * z ^ α
    1 / (x ^ α - pol x) = β * (α * pol x ^ (α - 1)) / (pol x ^ α - pol (pol x)) := by
  intro pol
  have hab : 0 < α * β := mul_pos hα0 hβ0
  have hab1 : α * β < 1 := by nlinarith
  have hxa : 0 < x ^ α := rpow_pos_of_pos hx α
  have hy : 0 < pol x := by simp only [pol]; positivity
  have hya : 0 < pol x ^ α := rpow_pos_of_pos hy α
  have e1 : x ^ α - pol x = (1 - α * β) * x ^ α := by simp only [pol]; ring
  have e2 : pol x ^ α - pol (pol x) = (1 - α * β) * pol x ^ α := by simp only [pol]; ring
  have e3 : pol x ^ (α - 1) = pol x ^ α / pol x := rpow_sub_one hy.ne' α
  rw [e1, e2, e3]
  have hpx : pol x = α * β * x ^ α := rfl
  have h1 : (1 - α * β) ≠ 0 := by linarith
  field_simp
  exact hpx

/-- **Acemoglu, Example 6.4, MS pp. 239–240 (via SLP pp. 93–95).** The value function of the
log/Cobb–Douglas model is `V(x) = C/(1 − β) + (α/(1 − αβ)) ln x`, with
`C = ln(1 − αβ) + (αβ/(1 − αβ)) ln(αβ)`, and the plan `k(t+1) = αβk(t)^α` (6.28) is optimal. -/
theorem example_6_4 (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    vstar (logΓ α) (logF α) β = affineLog α β (coefC α β / (1 - β)) ∧
    coefB α β = α / (1 - α * β) ∧
    ∀ k₀ : PosR, total (logF α) β (fun t => (logPolicy α β hα0 hβ0)^[t] k₀) =
      vstar (logΓ α) (logF α) β k₀ :=
  ⟨log_vstar hα0 hα1 hβ0 hβ1, rfl, log_policy_optimal hα0 hα1 hβ0 hβ1⟩

/-- **Acemoglu, Example 6.4, MS p. 240: optimal consumption** `c = k^α − αβk^α = (1 − αβ)k^α`. -/
theorem example_6_4_consumption (k : ℝ) :
    k ^ α - α * β * k ^ α = (1 - α * β) * k ^ α := by ring

/-- **Acemoglu, Example 6.4, MS p. 240, as printed: `c(t) = (1 − βa)k(t)^α` with `a = αβ`.**
This differs from the true `(1 − αβ)k^α` for every `k > 0` and `0 < α, β < 1`. -/
theorem example_6_4_consumption_printed_false (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    {k : ℝ} (hk : 0 < k) :
    (1 - β * (α * β)) * k ^ α ≠ k ^ α - α * β * k ^ α := by
  intro h
  have hka : 0 < k ^ α := rpow_pos_of_pos hk α
  have : α * β * (1 - β) * k ^ α = 0 := by linarith
  have hpos : 0 < α * β * (1 - β) * k ^ α := by
    have : 0 < 1 - β := by linarith
    positivity
  linarith

/-- **Acemoglu, Example 6.4, MS p. 239, as printed: "this problem satisfies Assumptions 6.1–6.5".**
The return `U(x, y) = ln(x^α − y)` is unbounded on the graph `{(x, y) : x > 0, 0 < y < x^α}`,
so Assumption 6.2 fails; the example needs SLP's unbounded-returns theory (`example_6_4`). -/
theorem example_6_4_assumption_6_2_printed_false :
    ¬ ∃ M : ℝ, ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y → y < x ^ α → |Real.log (x ^ α - y)| ≤ M := by
  rintro ⟨M, hM⟩
  set e := Real.exp (-(|M| + 1))
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e < 1 := exp_lt_one_iff.mpr (by have := abs_nonneg M; linarith)
  have h := hM 1 one_pos (1 - e) (by linarith) (by rw [one_rpow]; linarith)
  rw [one_rpow, sub_sub_cancel, Real.log_exp, abs_neg, abs_of_pos (by positivity)] at h
  have := le_abs_self M
  linarith

/-- The steady state `k* = (αβ)^{1/(1−α)}` of `k ↦ αβk^α`. -/
noncomputable def logSteady (α β : ℝ) : ℝ := (α * β) ^ (1 / (1 - α))

theorem logSteady_pos (hα0 : 0 < α) (hβ0 : 0 < β) : 0 < logSteady α β :=
  rpow_pos_of_pos (mul_pos hα0 hβ0) _

theorem log_logSteady (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) :
    Real.log (logSteady α β) = Real.log (α * β) / (1 - α) := by
  rw [logSteady, Real.log_rpow (mul_pos hα0 hβ0)]
  field_simp [show (1 - α) ≠ 0 by linarith]

/-- Along `k(t+1) = αβk(t)^α`, `ln k(t) − ln k* = αᵗ(ln k(0) − ln k*)`. -/
theorem logGrowth_log_gap (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {k : ℕ → ℝ}
    (hpos : ∀ t, 0 < k t) (hk : ∀ t, k (t + 1) = α * β * k t ^ α) (t : ℕ) :
    Real.log (k t) - Real.log (logSteady α β) =
      α ^ t * (Real.log (k 0) - Real.log (logSteady α β)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hk t, Real.log_mul (mul_pos hα0 hβ0).ne' (rpow_pos_of_pos (hpos t) α).ne',
      Real.log_rpow (hpos t), log_logSteady hα0 hα1 hβ0, pow_succ]
    rw [log_logSteady hα0 hα1 hβ0] at ih
    have h1 : (1 - α) ≠ 0 := by linarith
    have : Real.log (k t) = α ^ t * (Real.log (k 0) - Real.log (α * β) / (1 - α)) +
        Real.log (α * β) / (1 - α) := by linarith
    rw [this]
    field_simp
    ring

/-- **Acemoglu, Exercise 6.7(1), MS p. 255.** The law of motion (6.28) `k(t+1) = αβk(t)^α` has the
unique positive steady state `k* = (αβ)^{1/(1−α)}`; from any `k(0) > 0` capital converges to it,
strictly increasing if `k(0) < k*` and strictly decreasing if `k(0) > k*`; consumption
`c(t) = (1 − αβ)k(t)^α` moves in the same direction and converges to `(1 − αβ)(k*)^α`. -/
theorem exercise_6_7_1 (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ → ℝ}
    (hk0 : 0 < k 0) (hk : ∀ t, k (t + 1) = α * β * k t ^ α) :
    (∀ z, 0 < z → (z = α * β * z ^ α ↔ z = logSteady α β)) ∧
    Tendsto k atTop (𝓝 (logSteady α β)) ∧
    (k 0 < logSteady α β → StrictMono k ∧ StrictMono fun t => (1 - α * β) * k t ^ α) ∧
    (logSteady α β < k 0 → StrictAnti k ∧ StrictAnti fun t => (1 - α * β) * k t ^ α) ∧
    Tendsto (fun t => (1 - α * β) * k t ^ α) atTop (𝓝 ((1 - α * β) * logSteady α β ^ α)) := by
  have hab : 0 < α * β := mul_pos hα0 hβ0
  have hab1 : 0 < 1 - α * β := by nlinarith
  have hpos : ∀ t, 0 < k t := fun t => by
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hk t]; exact mul_pos hab (rpow_pos_of_pos ih α)
  have hs := logSteady_pos hα0 hβ0
  set d := Real.log (k 0) - Real.log (logSteady α β)
  have hgap := logGrowth_log_gap hα0 hα1 hβ0 hpos hk
  have hkexp : ∀ t, k t = Real.exp (Real.log (logSteady α β) + α ^ t * d) := fun t => by
    rw [← hgap t, add_sub_cancel, Real.exp_log (hpos t)]
  -- the steady state
  have hss : ∀ z, 0 < z → (z = α * β * z ^ α ↔ z = logSteady α β) := by
    intro z hz
    constructor
    · intro h
      have hl : Real.log z = Real.log (α * β) + α * Real.log z := by
        conv_lhs => rw [h]
        rw [Real.log_mul hab.ne' (rpow_pos_of_pos hz α).ne', Real.log_rpow hz]
      have : Real.log z = Real.log (logSteady α β) := by
        rw [log_logSteady hα0 hα1 hβ0]
        field_simp [show (1 - α) ≠ 0 by linarith]
        linarith
      exact Real.log_injOn_pos hz hs this
    · intro h
      have hl : Real.log (α * β * z ^ α) = Real.log z := by
        rw [Real.log_mul hab.ne' (rpow_pos_of_pos hz α).ne', Real.log_rpow hz, h,
          log_logSteady hα0 hα1 hβ0]
        field_simp [show (1 - α) ≠ 0 by linarith]
        ring
      exact (Real.log_injOn_pos (mul_pos hab (rpow_pos_of_pos hz α)) hz hl).symm
  -- convergence
  have hlim : Tendsto k atTop (𝓝 (logSteady α β)) := by
    have h1 : Tendsto (fun t : ℕ => Real.log (logSteady α β) + α ^ t * d) atTop
        (𝓝 (Real.log (logSteady α β) + 0 * d)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const d).const_add _
    rw [zero_mul, add_zero] at h1
    have := (Real.continuous_exp.tendsto _).comp h1
    rw [Real.exp_log hs] at this
    exact this.congr fun t => (hkexp t).symm
  -- monotonicity
  have hαanti : StrictAnti fun t : ℕ => α ^ t := pow_right_strictAnti₀ hα0 hα1
  have hcmono : StrictMonoOn (fun z : ℝ => (1 - α * β) * z ^ α) (Ioi 0) := fun a ha b _ hab' =>
    mul_lt_mul_of_pos_left (rpow_lt_rpow (le_of_lt ha) hab' hα0) hab1
  refine ⟨hss, hlim, fun hlt => ?_, fun hgt => ?_, ?_⟩
  · have hd : d < 0 := by
      have := Real.log_lt_log hk0 hlt
      simp only [d]; linarith
    have hm : StrictMono k := fun a b hab' => by
      rw [hkexp a, hkexp b]
      exact Real.exp_lt_exp.2 (by nlinarith [hαanti hab'])
    exact ⟨hm, fun a b hab' => hcmono (hpos a) (hpos b) (hm hab')⟩
  · have hd : 0 < d := by
      have := Real.log_lt_log hs hgt
      simp only [d]; linarith
    have hm : StrictAnti k := fun a b hab' => by
      rw [hkexp a, hkexp b]
      exact Real.exp_lt_exp.2 (by nlinarith [hαanti hab'])
    exact ⟨hm, fun a b hab' => hcmono (hpos b) (hpos a) (hm hab')⟩
  · exact ((Real.continuousAt_rpow_const _ α (Or.inl hs.ne')).tendsto.comp hlim).const_mul _

/-- **Acemoglu, Exercise 6.7(2), MS p. 255.** If `π(x) = ax^α + bx + c` is a feasible policy
(`0 < π(x) < x^α` for all `x > 0`) that solves the functional Euler equation of Example 6.4, then
`b = c = 0` and `a = αβ` (the printed "`a = βa`" should read `a = αβ`). Feasibility alone forces
`c = 0` (let `x → 0`) and `b = 0` (let `x → ∞`); the Euler equation at `x = 1` gives `a = αβ`. -/
theorem exercise_6_7_2 (hα0 : 0 < α) (hα1 : α < 1) {a b c : ℝ}
    (hfeas : ∀ x : ℝ, 0 < x → 0 < a * x ^ α + b * x + c ∧ a * x ^ α + b * x + c < x ^ α)
    (heuler : ∀ x : ℝ, 0 < x →
      let pol : ℝ → ℝ := fun z => a * z ^ α + b * z + c
      1 / (x ^ α - pol x) = β * (α * pol x ^ (α - 1)) / (pol x ^ α - pol (pol x))) :
    c = 0 ∧ b = 0 ∧ a = α * β := by
  -- `c = 0`
  have hrpow0 : Tendsto (fun x : ℝ => x ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)
    rw [ContinuousAt, zero_rpow hα0.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 0)
  have hπ0 : Tendsto (fun x : ℝ => a * x ^ α + b * x + c) (𝓝[>] 0) (𝓝 c) := by
    have := ((hrpow0.const_mul a).add (hid0.const_mul b)).add_const c
    simpa using this
  have hc0 : 0 ≤ c := ge_of_tendsto hπ0 (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (hfeas x hx).1.le)
  have hc1 : c ≤ 0 := le_of_tendsto_of_tendsto hπ0 hrpow0 (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (hfeas x hx).2.le)
  have hc : c = 0 := le_antisymm hc1 hc0
  subst hc
  -- `b = 0`
  have hpow : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)
    simpa using this
  have hratio : ∀ x : ℝ, 0 < x → (a * x ^ α + b * x + 0) / x = a * x ^ (α - 1) + b := by
    intro x hx
    rw [rpow_sub_one hx.ne', add_zero]
    field_simp
  have hlimb : Tendsto (fun x : ℝ => (a * x ^ α + b * x + 0) / x) atTop (𝓝 b) := by
    have := (hpow.const_mul a).add_const b
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (hratio x hx).symm
  have hb0 : 0 ≤ b := ge_of_tendsto hlimb (by
    filter_upwards [eventually_gt_atTop 0] with x hx using div_nonneg (hfeas x hx).1.le hx.le)
  have hb1 : b ≤ 0 := le_of_tendsto_of_tendsto hlimb hpow (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [rpow_sub_one hx.ne', div_le_div_iff_of_pos_right hx]
    exact (hfeas x hx).2.le)
  have hb : b = 0 := le_antisymm hb1 hb0
  subst hb
  -- `a = αβ` from the Euler equation at `x = 1`
  refine ⟨rfl, rfl, ?_⟩
  have h1 := hfeas 1 one_pos
  simp only [one_rpow, mul_one, add_zero] at h1
  have he := heuler 1 one_pos
  simp only [one_rpow, mul_one, zero_mul, add_zero] at he
  have ha0 : 0 < a := h1.1
  have haa : 0 < a ^ α := rpow_pos_of_pos ha0 α
  rw [rpow_sub_one ha0.ne'] at he
  have h1a : (1 - a) ≠ 0 := by linarith [h1.2]
  have e : a ^ α - a * a ^ α = (1 - a) * a ^ α := by ring
  rw [e] at he
  field_simp at he
  nlinarith [he]

/-- **Acemoglu, Exercise 6.7(3), MS p. 255.** Guess `V(x) = A ln x + B` with `A > 0`. If for every
`x > 0` the choice `y(x) ∈ (0, x^α)` satisfies the first-order condition
`1/(x^α − y) = βV'(y) = βA/y` and the envelope condition `V'(x) = A/x = αx^{α−1}/(x^α − y)`,
then `A = α/(1 − αβ)` and `y(x) = αβx^α`. -/
theorem exercise_6_7_3 (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {A : ℝ}
    (hA : 0 < A) {y : ℝ → ℝ} (hy : ∀ x : ℝ, 0 < x → 0 < y x ∧ y x < x ^ α)
    (hfoc : ∀ x : ℝ, 0 < x → 1 / (x ^ α - y x) = β * (A / y x))
    (henv : ∀ x : ℝ, 0 < x → A / x = α * x ^ (α - 1) / (x ^ α - y x)) :
    A = α / (1 - α * β) ∧ ∀ x : ℝ, 0 < x → y x = α * β * x ^ α := by
  have hab1 : α * β < 1 := by nlinarith
  have hyx : ∀ x : ℝ, 0 < x → y x = β * A / (1 + β * A) * x ^ α := by
    intro x hx
    obtain ⟨h1, h2⟩ := hy x hx
    have h := hfoc x hx
    have hne : x ^ α - y x ≠ 0 := by linarith
    field_simp at h
    field_simp
    linarith
  have hA' : A = α / (1 - α * β) := by
    have h := henv 1 one_pos
    rw [hyx 1 one_pos] at h
    simp only [one_rpow, mul_one, div_one] at h
    have hpos : 0 < 1 + β * A := by positivity
    rw [show 1 - β * A / (1 + β * A) = 1 / (1 + β * A) by field_simp; ring] at h
    field_simp at h
    rw [eq_div_iff (by linarith)]
    linarith
  refine ⟨hA', fun x hx => ?_⟩
  have h1 : 0 < 1 - α * β := by linarith
  have h1' : 1 - β * α ≠ 0 := by rw [mul_comm]; exact h1.ne'
  have hr : β * A / (1 + β * A) = α * β := by
    rw [div_eq_iff (by positivity), hA']
    field_simp
    ring
  rw [hyx x hx, hr]

end LogGrowth

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Consumption and saving with a certain income stream (Acemoglu, Example 6.5, Exercises 6.12–6.13)

Assets evolve as `a(t+1) = (1 + r)(a(t) + w(t) − c(t))`, so `c(t) = a(t) + w(t) − a(t+1)/(1 + r)`,
with `a(t) ≥ 0`, `c(t) ≥ 0`; the consumer maximizes `Σ βᵗ u(c(t))`.

* `equation_6_29`, `equation_6_30`, `equation_6_31`: the consumption Euler equation from the
  first-order and envelope conditions, and the sign rule (6.31).
* `example_6_5_not_strictConcave`: `U(a, a′) = u(a + w − a′/(1 + r))` is not strictly concave
  (it is constant along `(1, 1 + r)`), so Assumption 6.3 fails and Theorem 6.4 / Corollary 6.1
  do not apply as the text claims.
* `consumption_household_bound`: the finite-horizon bound for budgets
  `c(t) = ρ(t)a(t) + w(t) − θ(t)a(t+1)` under the Euler equation (concavity and telescoping).
* `exercise_6_12_1`: with time-varying wages, a path with positive consumption satisfying
  (6.30) and the transversality condition `βᵗu'(c(t))a(t) → 0` is optimal (catching-up), so the
  rule (6.31) still describes the optimum.
* `exercise_6_12_2`: the budget identity and the intertemporal budget constraint; initial
  consumption is pinned down by it, and rises with `a(0)`.
* `exercise_6_12_3`: with `u = ln`, `c(0) = (1 − β)(a(0) + Σ (1 + r)^{−t} w(t))`.
* `exercise_6_12_4`: income streams with the same present value give the same consumption path.
* `exercise_6_13_1_printed_false`: for `r < β⁻¹ − 1` no path satisfying (6.30) at every date stays
  in `(0, ā)`; `exercise_6_13_1`: for `r = β⁻¹ − 1` the constant-consumption path keeps
  `a(t) = a(0) ∈ (0, ā)` and is optimal.
* `exercise_6_13_2`: for `r > β⁻¹ − 1` no path satisfying (6.30) at every date stays bounded.
* `cs_euler_necessary`: (6.30) holds at every date where an optimal plan is interior;
  `exercise_6_13_1_optimal_printed_false`: hence for `r < β⁻¹ − 1` no optimal plan with positive
  consumption stays in `(0, ā)`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology

section ConsumptionSaving

/-- **Acemoglu, (6.29), MS p. 242.** With `U(a, a′) = u(a + w − a′/(1 + r))`,
`∂U/∂a′ = −u'(c)/(1 + r)`, and the first-order condition (6.22) `∂U/∂a′ + βV'(a′) = 0` becomes
`u'(c) = β(1 + r)V'(a′)`. -/
theorem equation_6_29 {u : ℝ → ℝ} {β r a w a' du dV : ℝ} (hr : 0 < 1 + r)
    (hu : HasDerivAt u du (a + w - a' / (1 + r))) :
    HasDerivAt (fun y => u (a + w - y / (1 + r))) (-du / (1 + r)) a' ∧
      (-du / (1 + r) + β * dV = 0 → du = β * (1 + r) * dV) := by
  refine ⟨?_, fun h => ?_⟩
  · have hin : HasDerivAt (fun y => a + w - y / (1 + r)) (-(1 / (1 + r))) a' := by
      have := ((hasDerivAt_id a').div_const (1 + r)).const_sub (a + w)
      simpa using this
    have := hu.comp a' hin
    convert this using 1
    · rfl
    · ring
  · field_simp at h
    linarith

/-- **Acemoglu, (6.30), MS p. 242.** `∂U/∂a = u'(c)`, so the envelope condition (6.23) gives
`V'(a′) = u'(c′)`, and with (6.29) the consumption Euler equation `u'(c) = β(1 + r)u'(c′)`. -/
theorem equation_6_30 {u : ℝ → ℝ} {β r a w a' du du' dV : ℝ}
    (hu : HasDerivAt u du (a + w - a' / (1 + r))) (h629 : du = β * (1 + r) * dV)
    (henv : dV = du') :
    HasDerivAt (fun x => u (x + w - a' / (1 + r))) du a ∧ du = β * (1 + r) * du' := by
  refine ⟨?_, by rw [h629, henv]⟩
  have hin : HasDerivAt (fun x => x + w - a' / (1 + r)) 1 a := by
    simpa using ((hasDerivAt_id a).add_const w).sub_const (a' / (1 + r))
  convert hu.comp a hin using 1 <;> first | rfl | ring

/-- **Acemoglu, (6.31), MS p. 243.** If `u'` is positive and strictly decreasing and
`u'(c) = β(1 + r)u'(c′)`, then consumption is constant if `r = β⁻¹ − 1`, rises if
`r > β⁻¹ − 1` and falls if `r < β⁻¹ − 1`. -/
theorem equation_6_31 {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {β r c c' : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hc' : 0 < c') (hpos : 0 < du c')
    (heuler : du c = β * (1 + r) * du c') :
    (r = 1 / β - 1 → c = c') ∧ (1 / β - 1 < r → c < c') ∧ (r < 1 / β - 1 → c' < c) := by
  have key : ∀ r', r' = 1 / β - 1 ∨ 1 / β - 1 < r' ∨ r' < 1 / β - 1 := fun r' => by
    rcases lt_trichotomy r' (1 / β - 1) with h | h | h <;> tauto
  have hβr : ∀ s : ℝ, β * (1 + s) = 1 + β * (s - (1 / β - 1)) := fun s => by
    field_simp; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hβr, sub_self, mul_zero, add_zero, one_mul] at heuler
    exact hanti.injOn hc hc' heuler
  · have hgt : du c' < du c := by
      rw [heuler, hβr]
      have : 0 < β * (r - (1 / β - 1)) := mul_pos hβ (by linarith)
      nlinarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with he | hlt
    · rw [he] at hgt; exact lt_irrefl _ hgt
    · exact absurd (hanti hc' hc hlt) (not_lt.2 hgt.le)
  · have hlt : du c < du c' := by
      rw [heuler, hβr]
      have : β * (r - (1 / β - 1)) < 0 := mul_neg_of_pos_of_neg hβ (by linarith)
      nlinarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with he | hlt'
    · rw [he] at hlt; exact lt_irrefl _ hlt
    · exact absurd (hanti hc hc' hlt') (not_lt.2 hlt.le)

/-- **Acemoglu, Example 6.5, MS p. 242, as printed: "Theorems 6.1–6.6 apply".** The return
`U(a, a′) = u(a + w − a′/(1 + r))` is never strictly concave on the choice set
`{(a, a′) ∈ [0, ā]² : c ≥ 0}` (for any `u`, `w ≥ 0`, `r > 0`, `ā > 0`): it is constant along the
direction `(1, 1 + r)`. So Assumption 6.3 (strict concavity) fails, and Theorem 6.4 and
Corollary 6.1 cannot be cited for this problem. -/
theorem example_6_5_not_strictConcave (u : ℝ → ℝ) {w r abar : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (ha : 0 < abar) :
    ¬ StrictConcaveOn ℝ {p : ℝ × ℝ | p.1 ∈ Icc 0 abar ∧ p.2 ∈ Icc 0 abar ∧
      0 ≤ p.1 + w - p.2 / (1 + r)} (fun p => u (p.1 + w - p.2 / (1 + r))) := by
  intro h
  set s := abar / (2 + r)
  have hs : 0 < s := div_pos ha (by linarith)
  have hs1 : s < abar := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hs2 : (1 + r) * s < abar := by
    rw [show (1 + r) * s = abar * ((1 + r) / (2 + r)) by simp only [s]; ring]
    have : (1 + r) / (2 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have hc : ∀ x : ℝ, x + w - (1 + r) * x / (1 + r) = w := fun x => by
    field_simp; ring
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 abar ∧ p.2 ∈ Icc 0 abar ∧
      0 ≤ p.1 + w - p.2 / (1 + r)} := ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, ha.le⟩, by simpa using hw⟩
  have hq : (s, (1 + r) * s) ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 abar ∧ p.2 ∈ Icc 0 abar ∧
      0 ≤ p.1 + w - p.2 / (1 + r)} :=
    ⟨⟨hs.le, hs1.le⟩, ⟨by positivity, hs2.le⟩, by simp only; rw [hc]; exact hw⟩
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ (s, (1 + r) * s) := by
    intro he; exact hs.ne (congrArg Prod.fst he)
  have := h.2 hp hq hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add] at this
  have m : 1 / 2 * s + w - 1 / 2 * ((1 + r) * s) / (1 + r) = w := by field_simp; ring
  simp only [zero_div, sub_zero, hc s, m] at this
  linarith

/-- **The household's finite-horizon bound.** For budgets `c(t) = ρ(t)a(t) + w(t) − θ(t)a(t+1)`,
`u` concave on `[0, ∞)`, a path `a` with positive consumption, `u'(c(t)) = du(t)` and the Euler
equation `du(t)θ(t) = βρ(t+1)du(t+1)`, every plan `a'` from the same `a(0)` with nonnegative
consumption satisfies
`Σ_{t<T} βᵗu(c'(t)) ≤ Σ_{t<T} βᵗu(c(t)) − βᵀ du(T)ρ(T)(a'(T) − a(T))`. -/
theorem consumption_household_bound {u : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hu : ConcaveOn ℝ (Ici 0) u) {ρ θ w a a' du : ℕ → ℝ}
    (hc : ∀ t, 0 < ρ t * a t + w t - θ t * a (t + 1))
    (hdu : ∀ t, HasDerivAt u (du t) (ρ t * a t + w t - θ t * a (t + 1)))
    (heuler : ∀ t, du t * θ t = β * ρ (t + 1) * du (t + 1)) (h0 : a' 0 = a 0)
    (hc' : ∀ t, 0 ≤ ρ t * a' t + w t - θ t * a' (t + 1)) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * u (ρ t * a' t + w t - θ t * a' (t + 1)) ≤
      ∑ t ∈ Finset.range T, β ^ t * u (ρ t * a t + w t - θ t * a (t + 1)) -
        β ^ T * (du T * ρ T * (a' T - a T)) := by
  induction T with
  | zero => simp [h0]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have htan := DPExtensions.EulerTransversality.concave_tangent hu (mem_Ici.2 (hc T).le)
      (mem_Ici.2 (hc' T)) (hdu T)
    have hb := pow_pos hβ T
    have key := mul_le_mul_of_nonneg_left htan hb.le
    have e : β ^ T * (du T * θ T * (a' (T + 1) - a (T + 1))) =
        β ^ (T + 1) * (du (T + 1) * ρ (T + 1) * (a' (T + 1) - a (T + 1))) := by
      rw [heuler T, pow_succ]; ring
    have e2 : β ^ T * (u (ρ T * a T + w T - θ T * a (T + 1)) + du T *
        (ρ T * a' T + w T - θ T * a' (T + 1) - (ρ T * a T + w T - θ T * a (T + 1)))) =
        β ^ T * u (ρ T * a T + w T - θ T * a (T + 1)) + β ^ T * (du T * ρ T * (a' T - a T)) -
          β ^ T * (du T * θ T * (a' (T + 1) - a (T + 1))) := by ring
    linarith [key, ih, e, e2]

/-- Consumption in Example 6.5: `c(t) = a(t) + w(t) − a(t+1)/(1 + r)`. -/
noncomputable def csCons (r : ℝ) (w a : ℕ → ℝ) (t : ℕ) : ℝ := a t + w t - a (t + 1) / (1 + r)

theorem csCons_eq (r : ℝ) (w a : ℕ → ℝ) (t : ℕ) :
    csCons r w a t = 1 * a t + w t - (1 + r)⁻¹ * a (t + 1) := by
  simp only [csCons]; ring

/-- **Acemoglu, Exercise 6.12(1), MS p. 256: time-varying wages.** Let `u` be concave on
`[0, ∞)`, `r > −1`, and `a` a plan with `a(t) ≥ 0`, positive consumption, the consumption Euler
equation (6.30) `u'(c(t)) = β(1 + r)u'(c(t+1))` and the transversality condition
`βᵗu'(c(t))a(t) → 0`. Then no feasible plan (`a'(t) ≥ 0`, `c'(t) ≥ 0`) from the same `a(0)` is
eventually ahead by any `ε > 0`. The Euler equation, hence the rule (6.31), is the same as with
constant wages. -/
theorem exercise_6_12_1 {u : ℝ → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < 1 + r)
    (hu : ConcaveOn ℝ (Ici 0) u) {w a du : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t)
    (hc : ∀ t, 0 < csCons r w a t) (hdu : ∀ t, HasDerivAt u (du t) (csCons r w a t))
    (hdu0 : ∀ t, 0 ≤ du t) (heuler : ∀ t, du t = β * (1 + r) * du (t + 1))
    (htvc : Tendsto (fun t => β ^ t * (du t * a t)) atTop (𝓝 0)) :
    ∀ a' : ℕ → ℝ, a' 0 = a 0 → (∀ t, 0 ≤ a' (t + 1)) → (∀ t, 0 ≤ csCons r w a' t) →
      ∀ ε > 0, ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * u (csCons r w a' t) ≤
        ∑ t ∈ Finset.range T, β ^ t * u (csCons r w a t) + ε := by
  intro a' h0 ha' hc' ε hε
  have hb := consumption_household_bound (ρ := fun _ => 1) (θ := fun _ => (1 + r)⁻¹) (w := w)
    hβ hu (a := a) (a' := a') (du := du) (fun t => by rw [← csCons_eq]; exact hc t)
    (fun t => by rw [← csCons_eq]; exact hdu t)
    (fun t => by rw [heuler t]; field_simp) h0 (fun t => by rw [← csCons_eq]; exact hc' t)
  filter_upwards [htvc.eventually (gt_mem_nhds hε)] with T hT
  have hbT := hb T
  simp only [← csCons_eq] at hbT
  have ha'T : 0 ≤ a' T := by
    rcases T with _ | T
    · rw [h0]; exact ha 0
    · exact ha' T
  have : 0 ≤ β ^ T * (du T * a' T) := by
    have := hdu0 T; positivity
  nlinarith

/-- **Acemoglu, Exercise 6.12(2), MS p. 256: the budget identity.** Along any plan,
`(1 + r)^{−T}a(T) = a(0) + Σ_{t<T}(1 + r)^{−t}(w(t) − c(t))`; hence if `(1 + r)^{−T}a(T) → 0`
and the present value of wages is `W`, the present value of consumption is `a(0) + W` (the
intertemporal budget constraint that, with the Euler equation, pins down `c(0)`). -/
theorem exercise_6_12_2 {r : ℝ} (hr : 0 < 1 + r) (w a : ℕ → ℝ) :
    (∀ T, ((1 + r) ^ T)⁻¹ * a T =
      a 0 + ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * (w t - csCons r w a t)) ∧
    ∀ W : ℝ, (∀ t, 0 ≤ csCons r w a t) → HasSum (fun t => ((1 + r) ^ t)⁻¹ * w t) W →
      Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a T) atTop (𝓝 0) →
      HasSum (fun t => ((1 + r) ^ t)⁻¹ * csCons r w a t) (a 0 + W) := by
  have hid : ∀ T, ((1 + r) ^ T)⁻¹ * a T =
      a 0 + ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * (w t - csCons r w a t) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      simp only [csCons, pow_succ]
      have h1 : (1 + r) ^ T ≠ 0 := (pow_pos hr T).ne'
      field_simp
      ring
  refine ⟨hid, fun W hc hW hlim => ?_⟩
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun t => mul_nonneg (inv_nonneg.2 (pow_pos hr t).le) (hc t)) _).2 ?_
  have hps : ∀ T, ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * csCons r w a t =
      a 0 + ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * w t - ((1 + r) ^ T)⁻¹ * a T := by
    intro T
    rw [hid T]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [hps]
  have := (hW.tendsto_sum_nat.const_add (a 0)).sub hlim
  rw [sub_zero] at this
  exact this

/-- Two Euler paths `du(c(t)) = K du(c(t+1))` (with `du` strictly decreasing) keep their initial
order at every date. -/
theorem cs_euler_order {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {K : ℝ} (hK : 0 < K)
    {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = K * du (c (t + 1))) (he' : ∀ t, du (c' t) = K * du (c' (t + 1)))
    (h0 : c 0 < c' 0) (t : ℕ) : c t < c' t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h1 : du (c' t) < du (c t) := hanti (hc t) (hc' t) ih
    rw [he t, he' t] at h1
    have h2 : du (c' (t + 1)) < du (c (t + 1)) := lt_of_mul_lt_mul_left h1 hK.le
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at h2; exact lt_irrefl _ h2
    · exact absurd (hanti (hc' _) (hc _) h) (not_lt.2 h2.le)

/-- **The present value of consumption pins down the Euler path.** For two Euler paths with
`du` strictly decreasing and present values `S`, `S'` (discount factor `q > 0`): `S < S'` forces
`c(0) < c'(0)`, and `S = S'` forces `c = c'`. -/
theorem cs_pdv_determines {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {K q : ℝ} (hK : 0 < K)
    (hq : 0 < q) {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = K * du (c (t + 1))) (he' : ∀ t, du (c' t) = K * du (c' (t + 1)))
    {S S' : ℝ} (hS : HasSum (fun t => q ^ t * c t) S) (hS' : HasSum (fun t => q ^ t * c' t) S') :
    (S < S' → c 0 < c' 0) ∧ (S = S' → c = c') := by
  have hlt : ∀ {x y : ℕ → ℝ} {X Y : ℝ}, (∀ t, 0 < x t) → (∀ t, 0 < y t) →
      (∀ t, du (x t) = K * du (x (t + 1))) → (∀ t, du (y t) = K * du (y (t + 1))) →
      HasSum (fun t => q ^ t * x t) X → HasSum (fun t => q ^ t * y t) Y → x 0 < y 0 → X < Y :=
    fun hx hy hex hey hX hY h0 => by
      have hord := cs_euler_order hanti hK hx hy hex hey h0
      exact hasSum_lt (fun t => mul_le_mul_of_nonneg_left (hord t).le (pow_pos hq t).le)
        (mul_lt_mul_of_pos_left (hord 0) (pow_pos hq 0)) hX hY
  have heq : c 0 = c' 0 → c = c' := fun h0 => by
    funext t
    induction t with
    | zero => exact h0
    | succ t ih =>
      have := he t
      rw [ih, he' t] at this
      exact (hanti.injOn (hc' _) (hc _) (mul_left_cancel₀ hK.ne' this)).symm
  refine ⟨fun hSS => ?_, fun hSS => ?_⟩
  · rcases lt_trichotomy (c 0) (c' 0) with h | h | h
    · exact h
    · rw [heq h] at hS; exact absurd (hS.unique hS') hSS.ne
    · exact absurd (hlt hc' hc he' he hS' hS h) (not_lt.2 hSS.le)
  · rcases lt_trichotomy (c 0) (c' 0) with h | h | h
    · exact absurd (hlt hc hc' he he' hS hS' h) (by rw [hSS]; exact lt_irrefl _)
    · exact heq h
    · exact absurd (hlt hc' hc he' he hS' hS h) (by rw [hSS]; exact lt_irrefl _)

/-- **Acemoglu, Exercise 6.12(2), MS p. 256: comparative statics of `c(0)`.** For two consumers
facing the same wages, both on Euler paths (6.30) satisfying the intertemporal budget constraint
`Σ (1 + r)^{−t}c(t) = a(0) + W`, the one with more initial assets consumes strictly more at date
`0` (and at every date); with equal assets the paths coincide. -/
theorem exercise_6_12_2_initial {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < 1 + r) {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = β * (1 + r) * du (c (t + 1)))
    (he' : ∀ t, du (c' t) = β * (1 + r) * du (c' (t + 1))) {a₀ a₀' W : ℝ}
    (hS : HasSum (fun t => ((1 + r)⁻¹) ^ t * c t) (a₀ + W))
    (hS' : HasSum (fun t => ((1 + r)⁻¹) ^ t * c' t) (a₀' + W)) :
    (a₀ < a₀' → ∀ t, c t < c' t) ∧ (a₀ = a₀' → c = c') := by
  have hK : 0 < β * (1 + r) := mul_pos hβ hr
  have hq : 0 < (1 + r)⁻¹ := inv_pos.2 hr
  obtain ⟨h1, h2⟩ := cs_pdv_determines hanti hK hq hc hc' he he' hS hS'
  exact ⟨fun h => cs_euler_order hanti hK hc hc' he he' (h1 (by linarith)),
    fun h => h2 (by rw [h])⟩

/-- **Acemoglu, Exercise 6.12(3), MS p. 257: logarithmic utility.** With `u'(c) = 1/c` the
Euler equation gives `c(t) = (β(1 + r))ᵗc(0)`, and the intertemporal budget constraint
`Σ (1 + r)^{−t}c(t) = a(0) + W` gives `c(0) = (1 − β)(a(0) + W)`. -/
theorem exercise_6_12_3 {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < 1 + r) {c : ℕ → ℝ}
    (hc : ∀ t, 0 < c t) (he : ∀ t, 1 / c t = β * (1 + r) * (1 / c (t + 1))) {a₀ W : ℝ}
    (hS : HasSum (fun t => ((1 + r)⁻¹) ^ t * c t) (a₀ + W)) :
    (∀ t, c t = (β * (1 + r)) ^ t * c 0) ∧ c 0 = (1 - β) * (a₀ + W) := by
  have hpath : ∀ t, c t = (β * (1 + r)) ^ t * c 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := he t
      have h1 := (hc t).ne'
      have h2 := (hc (t + 1)).ne'
      field_simp at h
      rw [pow_succ, mul_comm _ (β * (1 + r)), mul_assoc, ← ih]
      linarith
  refine ⟨hpath, ?_⟩
  have hterm : (fun t => ((1 + r)⁻¹) ^ t * c t) = fun t => c 0 * β ^ t := by
    funext t
    rw [hpath t, ← mul_assoc, ← mul_pow,
      show (1 + r)⁻¹ * (β * (1 + r)) = β by field_simp, mul_comm]
  rw [hterm] at hS
  have hgeo := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left (c 0)
  have := hS.unique hgeo
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [this]
  field_simp

/-- **Acemoglu, Exercise 6.12(4), MS p. 257.** Two wage profiles with the same present value
`Σ (1 + r)^{−t}w(t) = Σ (1 + r)^{−t}w̃(t)` lead (from the same `a(0)`, on Euler paths satisfying
the intertemporal budget constraint) to the same initial consumption and the same consumption
path: only the present value of earnings matters. -/
theorem exercise_6_12_4 {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < 1 + r) {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = β * (1 + r) * du (c (t + 1)))
    (he' : ∀ t, du (c' t) = β * (1 + r) * du (c' (t + 1))) {a₀ W W' : ℝ} (hW : W = W')
    (hS : HasSum (fun t => ((1 + r)⁻¹) ^ t * c t) (a₀ + W))
    (hS' : HasSum (fun t => ((1 + r)⁻¹) ^ t * c' t) (a₀ + W')) : c = c' := by
  rw [← hW] at hS'
  exact (exercise_6_12_2_initial hanti hβ hr hc hc' he he' hS hS').2 rfl

/-- Along an Euler path, `du(c(t)) = K⁻ᵗ du(c(0))`. -/
theorem cs_euler_power {du : ℝ → ℝ} {K : ℝ} (hK : 0 < K) {c : ℕ → ℝ}
    (he : ∀ t, du (c t) = K * du (c (t + 1))) (t : ℕ) : du (c t) = (K⁻¹) ^ t * du (c 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := he t
    rw [ih] at h
    rw [pow_succ]
    field_simp at h ⊢
    linarith

/-- **Acemoglu, Exercise 6.13(1), MS p. 257, as printed ("when `r ≤ β − 1`, `a(t) ∈ (0, ā)` for all
`t`"; `β − 1` is a misprint for `β⁻¹ − 1`).** For `r < β⁻¹ − 1` (and `r > 0`, constant wage
`w > 0`, `u'` positive and strictly decreasing) no plan that satisfies the consumption Euler
equation (6.30) at every date, as an interior solution must, stays in `(0, ā)` for all `t`: marginal
utility grows like `(β(1 + r))^{−t}`, so consumption falls below `w/2` and assets then grow
without bound. The borrowing constraint must bind in finite time. -/
theorem exercise_6_13_1_printed_false {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0))
    (hdu : ∀ c, 0 < c → 0 < du c) {β r w abar : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hlow : β * (1 + r) < 1) (hw : 0 < w) {a : ℕ → ℝ} (hcpos : ∀ t, 0 < csCons r (fun _ => w) a t)
    (he : ∀ t, du (csCons r (fun _ => w) a t) =
      β * (1 + r) * du (csCons r (fun _ => w) a (t + 1))) :
    ¬ ∀ t, a t ∈ Ioo 0 abar := by
  intro hin
  set c := csCons r (fun _ => w) a
  have hK : 0 < β * (1 + r) := mul_pos hβ (by linarith)
  have hpow := cs_euler_power hK he
  -- marginal utility explodes
  have hgrow : Tendsto (fun t => du (c t)) atTop atTop := by
    have h1 : 1 < (β * (1 + r))⁻¹ := one_lt_inv₀ hK |>.2 hlow
    have := (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const (hdu _ (hcpos 0))
    exact this.congr fun t => (hpow t).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hgrow.eventually_gt_atTop (du (w / 2)))
  have hsmall : ∀ t ≥ N, c t < w / 2 := fun t ht => by
    by_contra hle
    push Not at hle
    have := hN t ht
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h] at this; exact lt_irrefl _ this
    · exact absurd (hanti (show (0 : ℝ) < w / 2 by linarith) (lt_of_lt_of_le
        (show (0 : ℝ) < w / 2 by linarith) h.le) h) (not_lt.2 this.le)
  -- assets grow by at least `w/2` per period after `N`
  have hstep : ∀ t ≥ N, a t + w / 2 ≤ a (t + 1) := fun t ht => by
    have hc := hsmall t ht
    have ha := (hin t).1
    simp only [c, csCons] at hc
    have h1r : 0 < 1 + r := by linarith
    have : a (t + 1) / (1 + r) > a t + w / 2 := by linarith
    rw [gt_iff_lt, lt_div_iff₀ h1r] at this
    nlinarith
  have hlin : ∀ n : ℕ, a N + n * (w / 2) ≤ a (N + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep (N + n) (by omega)
      push_cast
      rw [← add_assoc]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (abar / (w / 2))
  have h1 := hlin n
  have h2 := (hin (N + n)).2
  have h3 := (hin N).1
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

/-- **Acemoglu, Exercise 6.13(1), corrected: `r = β⁻¹ − 1`.** With a constant wage `w > 0` and
`a(0) > 0`, the plan with constant consumption `c = w + ra(0)/(1 + r)` keeps `a(t) = a(0)`, which
lies in `(0, ā)` for `ā = a(0) + w(1 + r)/r` (initial wealth plus the present value of wages),
and it is optimal (no feasible plan is eventually ahead of it). -/
theorem exercise_6_13_1 {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Ici 0) u) {β r w a₀ du : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : r = 1 / β - 1) (hw : 0 < w) (ha₀ : 0 < a₀)
    (hdu : HasDerivAt u du (w + r * a₀ / (1 + r))) (hdu0 : 0 ≤ du) :
    let a : ℕ → ℝ := fun _ => a₀
    (∀ t, a t ∈ Ioo 0 (a₀ + w * (1 + r) / r)) ∧
    (∀ t, csCons r (fun _ => w) a t = w + r * a₀ / (1 + r)) ∧
    ∀ a' : ℕ → ℝ, a' 0 = a₀ → (∀ t, 0 ≤ a' (t + 1)) → (∀ t, 0 ≤ csCons r (fun _ => w) a' t) →
      ∀ ε > 0, ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * u (csCons r (fun _ => w) a' t) ≤
        ∑ t ∈ Finset.range T, β ^ t * u (csCons r (fun _ => w) a t) + ε := by
  intro a
  have hr0 : 0 < r := by
    rw [hr, sub_pos, lt_div_iff₀ hβ0]; linarith
  have h1r : 0 < 1 + r := by linarith
  have hcons : ∀ t, csCons r (fun _ => w) a t = w + r * a₀ / (1 + r) := fun t => by
    simp only [csCons, a]; field_simp; ring
  refine ⟨fun t => ⟨ha₀, ?_⟩, hcons, fun a' h0 ha' hc' => ?_⟩
  · have : 0 < w * (1 + r) / r := by positivity
    simp only [a]; linarith
  refine exercise_6_12_1 hβ0 h1r hu (a := a) (du := fun _ => du) (fun _ => ha₀.le)
    (fun t => by rw [hcons]; positivity) (fun t => by rw [hcons]; exact hdu) (fun _ => hdu0)
    (fun t => by
      have : β * (1 + r) = 1 := by rw [hr]; field_simp; ring
      rw [this, one_mul]) ?_ a' h0 ha' hc'
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (du * a₀)
  rw [zero_mul] at this
  exact this

/-- **Acemoglu, Exercise 6.13(2), MS p. 257** (printed "`r > β − 1`", read `r > β⁻¹ − 1`). With
`u'` positive and strictly decreasing, no plan with `a(t) ∈ [0, ā)` satisfies the Euler
equation (6.30) at every date: marginal utility would fall like `(β(1 + r))^{−t}` to `0`, while
consumption `c(t) ≤ a(t) + w < ā + w` keeps it above `u'(ā + w) > 0`. -/
theorem exercise_6_13_2 {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0))
    (hdu : ∀ c, 0 < c → 0 < du c) {β r w abar : ℝ} (hβ : 0 < β) (hr : 0 < 1 + r)
    (hhigh : 1 < β * (1 + r)) (hw : 0 ≤ w) {a : ℕ → ℝ}
    (hcpos : ∀ t, 0 < csCons r (fun _ => w) a t)
    (he : ∀ t, du (csCons r (fun _ => w) a t) =
      β * (1 + r) * du (csCons r (fun _ => w) a (t + 1))) :
    ¬ ∀ t, a t ∈ Ico 0 abar := by
  intro hin
  set c := csCons r (fun _ => w) a
  have hK : 0 < β * (1 + r) := mul_pos hβ hr
  have hpow := cs_euler_power hK he
  have hdec : Tendsto (fun t => du (c t)) atTop (𝓝 0) := by
    have h1 : (β * (1 + r))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hhigh
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hK).le h1).mul_const (du (c 0))
    rw [zero_mul] at this
    exact this.congr fun t => (hpow t).symm
  have habar : 0 < abar + w := by linarith [(hin 0).1, (hin 0).2]
  have hlow : ∀ t, du (abar + w) ≤ du (c t) := fun t => by
    have hct : c t < abar + w := by
      have := (hin (t + 1)).1
      have := (hin t).2
      simp only [c, csCons]
      have : 0 ≤ a (t + 1) / (1 + r) := div_nonneg (hin (t + 1)).1 hr.le
      linarith
    exact (hanti (hcpos t) habar hct).le
  have := ge_of_tendsto hdec (Eventually.of_forall hlow)
  linarith [hdu _ habar]

/-- A feasible plan of Example 6.5 with the artificial bound `ā`: `a(0) = a₀`,
`a(t+1) ∈ [0, ā]` and `c(t) ≥ 0`. -/
def CsFeasible (r abar a₀ : ℝ) (w a : ℕ → ℝ) : Prop :=
  a 0 = a₀ ∧ ∀ t, a (t + 1) ∈ Icc 0 abar ∧ 0 ≤ csCons r w a t

/-- Lifetime utility `Σ βᵗu(c(t))`. -/
noncomputable def csWelfare (u : ℝ → ℝ) (β r : ℝ) (w a : ℕ → ℝ) : ℝ :=
  ∑' t, β ^ t * u (csCons r w a t)

/-- Feasible plans with bounded wages have summable utility. -/
theorem cs_summable {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {β r abar a₀ W : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : 0 < 1 + r) (ha₀ : a₀ ∈ Icc 0 abar) {w : ℕ → ℝ}
    (hw : ∀ t, w t ≤ W) {a : ℕ → ℝ} (ha : CsFeasible r abar a₀ w a) :
    Summable fun t => β ^ t * u (csCons r w a t) := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2
    (show (0 : ℝ) ≤ max (abar + W) 0 from le_max_right _ _))
    ((hu.mono (Icc_subset_Ici_self)).norm)
  have hat : ∀ t, a t ≤ abar := fun t => by
    rcases t with _ | t
    · rw [ha.1]; exact ha₀.2
    · exact (ha.2 t).1.2
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right ‖u x‖) (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 t)
  have hc := (ha.2 t).2
  have hle : csCons r w a t ≤ max (abar + W) 0 := by
    have := (ha.2 t).1.1
    have : 0 ≤ a (t + 1) / (1 + r) := div_nonneg this hr.le
    simp only [csCons] at hc ⊢
    linarith [hat t, hw t, le_max_left (abar + W) 0]
  exact hx ⟨hc, hle⟩

/-- **The consumption Euler equation is necessary at an interior optimum (Example 6.5).** If `a`
maximizes `Σ βᵗu(c(t))` over feasible plans and, at some date, `a(t+1) ∈ (0, ā)` with `c(t)`,
`c(t+1) > 0` and `u` differentiable there, then `u'(c(t)) = β(1 + r)u'(c(t+1))` ((6.30)). -/
theorem cs_euler_necessary {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {β r abar a₀ W : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < 1 + r) (ha₀ : a₀ ∈ Icc 0 abar) {w : ℕ → ℝ}
    (hw : ∀ t, w t ≤ W) {a : ℕ → ℝ} (ha : CsFeasible r abar a₀ w a)
    (hopt : ∀ a', CsFeasible r abar a₀ w a' → csWelfare u β r w a' ≤ csWelfare u β r w a)
    {t : ℕ} (hin : a (t + 1) ∈ Ioo 0 abar) (hc0 : 0 < csCons r w a t)
    (hc1 : 0 < csCons r w a (t + 1)) {d0 d1 : ℝ} (hd0 : HasDerivAt u d0 (csCons r w a t))
    (hd1 : HasDerivAt u d1 (csCons r w a (t + 1))) : d0 = β * (1 + r) * d1 := by
  set y0 := a (t + 1)
  set ct : ℝ → ℝ := fun y => a t + w t - y / (1 + r)
  set ct1 : ℝ → ℝ := fun y => y + w (t + 1) - a (t + 2) / (1 + r)
  set g : ℝ → ℝ := fun y => β ^ t * u (ct y) + β ^ (t + 1) * u (ct1 y)
  set f : ℕ → ℝ := fun s => β ^ s * u (csCons r w a s)
  have hf : HasSum f (csWelfare u β r w a) :=
    (cs_summable hu hβ0.le hβ1 hr ha₀ hw ha).hasSum
  have hupd : ∀ y, (fun s => β ^ s * u (csCons r w (Function.update a (t + 1) y) s)) =
      Function.update (Function.update f t (β ^ t * u (ct y))) (t + 1)
        (β ^ (t + 1) * u (ct1 y)) := fun y => by
    funext s
    by_cases h1 : s = t + 1
    · subst h1
      simp only [Function.update_self, csCons, ct1,
        Function.update_of_ne (show t + 1 + 1 ≠ t + 1 by omega)]
    by_cases h2 : s = t
    · subst h2
      simp only [Function.update_of_ne h1, Function.update_self, csCons, ct]
    simp only [Function.update_of_ne h1, Function.update_of_ne h2, f, csCons,
      Function.update_of_ne (show s + 1 ≠ t + 1 by omega)]
  have hval : ∀ y, csWelfare u β r w (Function.update a (t + 1) y) =
      csWelfare u β r w a + (g y - g y0) := fun y => by
    have h := (hf.update t (β ^ t * u (ct y))).update (t + 1) (β ^ (t + 1) * u (ct1 y))
    rw [← hupd y] at h
    rw [csWelfare, h.tsum_eq]
    simp only [Function.update_of_ne (show t + 1 ≠ t by omega), f, g, ct, ct1, y0, csCons]
    ring
  have hloc : IsLocalMax g y0 := by
    have e1 : ∀ᶠ y in 𝓝 y0, y ∈ Ioo 0 abar := Ioo_mem_nhds hin.1 hin.2
    have hct : ContinuousAt ct y0 := by fun_prop
    have hct1 : ContinuousAt ct1 y0 := by fun_prop
    have e2 : ∀ᶠ y in 𝓝 y0, 0 < ct y := hct.eventually (lt_mem_nhds (by
      simpa only [ct, csCons] using hc0))
    have e3 : ∀ᶠ y in 𝓝 y0, 0 < ct1 y := hct1.eventually (lt_mem_nhds (by
      simpa only [ct1, csCons] using hc1))
    filter_upwards [e1, e2, e3] with y hy hy2 hy3
    have hfe : CsFeasible r abar a₀ w (Function.update a (t + 1) y) := by
      refine ⟨by rw [Function.update_of_ne (by omega)]; exact ha.1, fun s => ⟨?_, ?_⟩⟩
      · by_cases h : s + 1 = t + 1
        · rw [h, Function.update_self]; exact ⟨hy.1.le, hy.2.le⟩
        · rw [Function.update_of_ne h]; exact (ha.2 s).1
      · by_cases h1 : s = t + 1
        · subst h1
          simp only [csCons, Function.update_self,
            Function.update_of_ne (show t + 1 + 1 ≠ t + 1 by omega)]
          exact hy3.le
        by_cases h2 : s = t
        · subst h2
          simp only [csCons, Function.update_self,
            Function.update_of_ne (show s ≠ s + 1 by omega)]
          exact hy2.le
        simp only [csCons, Function.update_of_ne h1,
          Function.update_of_ne (show s + 1 ≠ t + 1 by omega)]
        exact (ha.2 s).2
    have := hopt _ hfe
    rw [hval] at this
    linarith
  have hct' : HasDerivAt ct (-(1 + r)⁻¹) y0 := by
    have := ((hasDerivAt_id y0).div_const (1 + r)).const_sub (a t + w t)
    exact this.congr_deriv (by rw [one_div])
  have hct1' : HasDerivAt ct1 1 y0 := by
    exact ((hasDerivAt_id y0).add_const (w (t + 1))).sub_const (a (t + 2) / (1 + r))
  have hd0' : HasDerivAt u d0 (ct y0) := by simpa only [ct, csCons] using hd0
  have hd1' : HasDerivAt u d1 (ct1 y0) := by simpa only [ct1, csCons] using hd1
  have hg : HasDerivAt g (β ^ t * (d0 * -(1 + r)⁻¹) + β ^ (t + 1) * (d1 * 1)) y0 :=
    ((hd0'.comp y0 hct').const_mul _).add ((hd1'.comp y0 hct1').const_mul _)
  have h0 := hloc.hasDerivAt_eq_zero hg
  have hbt : 0 < β ^ t := pow_pos hβ0 t
  rw [pow_succ] at h0
  have : β ^ t * (d0 - β * (1 + r) * d1) = 0 := by
    have e : β ^ t * (d0 - β * (1 + r) * d1) =
        -(1 + r) * (β ^ t * (d0 * -(1 + r)⁻¹) + β ^ t * β * (d1 * 1)) := by
      field_simp
      ring
    rw [e, h0, mul_zero]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hbt.ne'
  · linarith

/-- **Acemoglu, Exercise 6.13(1), as printed, for optimal plans.** Under the hypotheses of
`exercise_6_13_1_printed_false`, with `u` continuous on `[0, ∞)` and differentiable on `(0, ∞)`:
no optimal plan with positive consumption has `a(t) ∈ (0, ā)` for every `t` (the interior
Euler equation would hold at every date, `cs_euler_necessary`). -/
theorem exercise_6_13_1_optimal_printed_false {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hdiff : ∀ c, 0 < c → DifferentiableAt ℝ u c) (hanti : StrictAntiOn (deriv u) (Ioi 0))
    (hdu : ∀ c, 0 < c → 0 < deriv u c) {β r w abar a₀ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hr : 0 < r) (hlow : β * (1 + r) < 1) (hw : 0 < w) (ha₀ : a₀ ∈ Icc 0 abar) {a : ℕ → ℝ}
    (ha : CsFeasible r abar a₀ (fun _ => w) a)
    (hopt : ∀ a', CsFeasible r abar a₀ (fun _ => w) a' →
      csWelfare u β r (fun _ => w) a' ≤ csWelfare u β r (fun _ => w) a)
    (hcpos : ∀ t, 0 < csCons r (fun _ => w) a t) : ¬ ∀ t, a t ∈ Ioo 0 abar := by
  intro hin
  have he : ∀ t, deriv u (csCons r (fun _ => w) a t) =
      β * (1 + r) * deriv u (csCons r (fun _ => w) a (t + 1)) := fun t =>
    cs_euler_necessary hu hβ hβ1 (by linarith) ha₀ (fun _ => le_refl w) ha hopt (hin (t + 1))
      (hcpos t) (hcpos (t + 1)) (hdiff _ (hcpos t)).hasDerivAt (hdiff _ (hcpos (t + 1))).hasDerivAt
  exact exercise_6_13_1_printed_false hanti hdu hβ hr hlow hw hcpos he hin

end ConsumptionSaving

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Optimal growth in discrete time (Acemoglu §6.6)

The one-sector model `max Σ βᵗ u(c(t))` subject to `k(t+1) = f(k(t)) + (1 − δ)k(t) − c(t)`,
`k(t) ≥ 0` ((6.33)–(6.34)), in the setting of the discrete Cass library
`RamseyCassKoopmans.DiscreteTime` (`Primitives f u β δ`: Assumptions 1–2 on `f`, and `u`
continuous, strictly concave and differentiable on `[0, ∞)` with `u'(0⁺) = ∞`).

* `assumption_3_prime_printed_false`: with the consumption floor `c̲ > 0` of Assumption 3′, the
  constraint set `G(k) = [0, f(k) + (1 − δ)k − c̲]` is empty near `k = 0`, so Assumption 6.1
  fails. The corrected results below take `c̲ = 0` and add `u'(0⁺) = ∞`.
* `optimalGrowth_sqrt_primitives`: `f = u = √·` satisfies the corrected assumptions for every
  `β ∈ (0, 1)` and `δ ∈ (0, 1]` (non-vacuity).
* `optimalGrowth_exists_kbar`, `optimalGrowth_box`: the compact box argument of p. 246: there is
  `k̄ > 0` with `δk̄ = f(k̄)`, and every feasible path satisfies `k(t) ≤ max{k(0), k̄}` and
  `c(t) ≤ f(max{k(0), k̄}) + (1 − δ) max{k(0), k̄}`.
* `proposition_6_1`, `proposition_6_2`, `equation_6_37`, `equation_6_38`,
  `equation_6_38_preference_free`, `proposition_6_3`, `proposition_6_4` (= `exercise_6_16`),
  `exercise_6_18`.
* `optimalGrowth_argmax_monotone`: the argument (6.36) behind Proposition 6.1 (monotone savings
  from strict concavity of `u` alone, no differentiability), used for Exercise 6.19.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology
open RamseyCassKoopmans.DiscreteTime

section OptimalGrowthInstance

theorem optimalGrowth_sqrt_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * √x)) x :=
  Real.hasDerivAt_sqrt hx.ne'

theorem optimalGrowth_deriv_sqrt {x : ℝ} (hx : 0 < x) : deriv Real.sqrt x = 1 / (2 * √x) :=
  (optimalGrowth_sqrt_hasDerivAt hx).deriv

theorem optimalGrowth_deriv_sqrt_pos {x : ℝ} (hx : 0 < x) : 0 < deriv Real.sqrt x := by
  rw [optimalGrowth_deriv_sqrt hx]
  have := Real.sqrt_pos.2 hx
  positivity

theorem optimalGrowth_deriv_sqrt_cont : ContinuousOn (deriv Real.sqrt) (Ioi 0) := by
  have h : ContinuousOn (fun x : ℝ => 1 / (2 * √x)) (Ioi 0) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun x hx => ?_
    have := Real.sqrt_pos.2 (show (0 : ℝ) < x from hx)
    positivity
  exact h.congr fun x hx => optimalGrowth_deriv_sqrt hx

theorem optimalGrowth_deriv_sqrt_inada0 : Tendsto (deriv Real.sqrt) (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun x : ℝ => 2 * √x) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 2 * √x) (𝓝 (0 : ℝ)) (𝓝 (2 * √0)) :=
        (continuous_const.mul Real.continuous_sqrt).tendsto 0
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have := Real.sqrt_pos.2 (show (0 : ℝ) < x from hx)
      change 0 < 2 * √x
      positivity
  have h2 := h1.inv_tendsto_nhdsGT_zero
  refine (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [optimalGrowth_deriv_sqrt hx, one_div]
  rfl

theorem optimalGrowth_deriv_sqrt_inadaTop : Tendsto (deriv Real.sqrt) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 2 * √x) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop two_pos
  refine (tendsto_inv_atTop_zero.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, optimalGrowth_deriv_sqrt hx, one_div]

/-- **Non-vacuity of the corrected Assumptions 1, 2 and 3′.** `f(k) = √k` and `u(c) = √c` satisfy
the primitive assumptions of the discrete optimal growth model for every `β ∈ (0, 1)` and
`δ ∈ (0, 1]`. -/
theorem optimalGrowth_sqrt_primitives {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : Primitives Real.sqrt Real.sqrt β δ where
  β_pos := hβ0
  β_lt_one := hβ1
  δ_pos := hδ0
  δ_le_one := hδ1
  f_cont := Real.continuous_sqrt.continuousOn
  f_zero := Real.sqrt_zero
  f_conc := Real.strictConcaveOn_sqrt
  f_diff := fun _ hk => (optimalGrowth_sqrt_hasDerivAt hk).differentiableAt
  f_prime_pos := fun _ hk => optimalGrowth_deriv_sqrt_pos hk
  f_prime_cont := optimalGrowth_deriv_sqrt_cont
  f_inada0 := optimalGrowth_deriv_sqrt_inada0
  f_inadaTop := optimalGrowth_deriv_sqrt_inadaTop
  u_cont := Real.continuous_sqrt.continuousOn
  u_conc := Real.strictConcaveOn_sqrt
  u_diff := fun _ hk => (optimalGrowth_sqrt_hasDerivAt hk).differentiableAt
  u_prime_pos := fun _ hk => optimalGrowth_deriv_sqrt_pos hk
  u_prime_cont := optimalGrowth_deriv_sqrt_cont
  u_inada0 := optimalGrowth_deriv_sqrt_inada0

end OptimalGrowthInstance

section OptimalGrowthAssumptions

/-- **Acemoglu, Assumption 3′, MS p. 246, as printed: the consumption floor empties `G`.** The
book restricts consumption to `c ≥ c̲` and sets `G(k) = [0, f(k) + (1 − δ)k − c̲]`. If `f` is
continuous at `0` within `[0, ∞)` with `f(0) = 0` and `c̲ > 0`, then `G(k)` is empty for all
`k ∈ [0, η)` for some `η > 0`; in particular Assumption 6.1 (`G` nonempty-valued on `X`) fails and
Theorems 6.1–6.6 cannot be invoked as the text does. -/
theorem assumption_3_prime_printed_false {f : ℝ → ℝ} {δ cbar : ℝ}
    (hf : ContinuousWithinAt f (Ici 0) 0) (hf0 : f 0 = 0) (hc : 0 < cbar) :
    ∃ η > 0, ∀ k ∈ Ico 0 η, Icc 0 (resources f δ k - cbar) = ∅ := by
  have hF : ContinuousWithinAt (resources f δ) (Ici 0) 0 :=
    hf.add ((continuous_const.mul continuous_id).continuousWithinAt)
  have hF0 : resources f δ 0 = 0 := by simp [resources, hf0]
  have hev : ∀ᶠ k in 𝓝[Ici 0] (0 : ℝ), resources f δ k < cbar := by
    have := hF.eventually (gt_mem_nhds (show resources f δ 0 < cbar by rw [hF0]; exact hc))
    exact this
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  refine ⟨η, hη, fun k hk => ?_⟩
  have hlt : resources f δ k < cbar := hsub hk
  exact Icc_eq_empty (by linarith)

variable {f u : ℝ → ℝ} {β δ : ℝ}

/-- The maximal sustainable capital stock `k̄`, `δk̄ = f(k̄)` (Acemoglu, MS p. 246), exists, and
above it resources do not exceed capital. -/
theorem optimalGrowth_exists_kbar (P : Primitives f u β δ) :
    ∃ kbar, 0 < kbar ∧ f kbar = δ * kbar ∧ ∀ k, kbar ≤ k → resources f δ k ≤ k := by
  -- a small `ε` with `f(ε) > δε`, from `f(ε) ≥ εf'(ε)` and the Inada condition at `0`
  obtain ⟨ε, hε, hεd⟩ : ∃ ε, 0 < ε ∧ δ < deriv f ε := by
    have h := (P.f_inada0.eventually (eventually_gt_atTop δ)).and self_mem_nhdsWithin
    obtain ⟨ε, hε1, hε2⟩ := h.exists
    exact ⟨ε, hε2, hε1⟩
  have htan := DPExtensions.EulerTransversality.concave_tangent P.f_conc.concaveOn
    (mem_Ici.2 hε.le) (mem_Ici.2 le_rfl) (P.f_diff ε hε).hasDerivAt
  rw [P.f_zero] at htan
  have hgε : δ * ε < f ε := by nlinarith
  obtain ⟨K, hK, hcap⟩ := P.exists_capacity
  have hgK : f K ≤ δ * K := by have := hcap K le_rfl; simp only [resources] at this; linarith
  have hεK : ε ≤ K := by
    by_contra h
    have := hcap ε (not_le.1 h).le
    simp only [resources] at this
    linarith
  set g : ℝ → ℝ := fun k => f k - δ * k
  have hg : ContinuousOn g (Icc ε K) :=
    (P.f_cont.mono fun x hx => le_trans hε.le hx.1).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨kbar, hkbar, hgk⟩ := intermediate_value_Icc' hεK hg
    (show (0 : ℝ) ∈ Icc (g K) (g ε) from ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩)
  have hkbar0 : 0 < kbar := lt_of_lt_of_le hε hkbar.1
  refine ⟨kbar, hkbar0, by simp only [g] at hgk; linarith, fun k hk => ?_⟩
  -- `g` is concave with `g(0) = 0 = g(k̄)`, so `g ≤ 0` beyond `k̄`
  have hk0 : 0 < k := hkbar0.trans_le hk
  have hc := P.f_conc.concaveOn.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hk0.le)
    (show 0 ≤ 1 - kbar / k by rw [sub_nonneg, div_le_one hk0]; exact hk)
    (div_nonneg hkbar0.le hk0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, P.f_zero] at hc
  rw [div_mul_cancel₀ _ hk0.ne'] at hc
  have hfk : f kbar = δ * kbar := by simp only [g] at hgk; linarith
  rw [hfk] at hc
  have : kbar / k * (f k - δ * k) ≤ 0 := by
    have e : kbar / k * (f k - δ * k) = kbar / k * f k - δ * kbar := by
      field_simp
    rw [e]
    linarith
  have hpos : 0 < kbar / k := div_pos hkbar0 hk0
  have : f k - δ * k ≤ 0 := by
    by_contra h
    exact absurd this (not_le.2 (mul_pos hpos (not_le.1 h)))
  simp only [resources]
  linarith

/-- **The compact box (Acemoglu, MS p. 246).** Every feasible path from `k(0) ≥ 0` stays in
`[0, max{k(0), k̄}]`, and consumption stays in `[0, f(m) + (1 − δ)m]`, `m = max{k(0), k̄}`. -/
theorem optimalGrowth_box (P : Primitives f u β δ) {kbar : ℝ}
    (hcap : ∀ k, kbar ≤ k → resources f δ k ≤ k) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {k : ℕ → ℝ}
    (hk : Feasible f δ k₀ k) (t : ℕ) :
    0 ≤ k t ∧ k t ≤ max k₀ kbar ∧ 0 ≤ consumption f δ k t ∧
      consumption f δ k t ≤ resources f δ (max k₀ kbar) := by
  have hm0 : 0 ≤ max k₀ kbar := le_max_of_le_left hk₀
  have hmono := P.resources_strictMono.monotoneOn
  have hle : ∀ t, k t ≤ max k₀ kbar := by
    intro t
    induction t with
    | zero => rw [hk.1]; exact le_max_left _ _
    | succ t ih =>
      exact (hk.2 t).2.trans ((hmono (hk.nonneg hk₀ t) hm0 ih).trans
        (hcap _ (le_max_right _ _)))
  refine ⟨hk.nonneg hk₀ t, hle t, sub_nonneg.2 (hk.2 t).2, ?_⟩
  have := hmono (hk.nonneg hk₀ t) hm0 (hle t)
  have := (hk.2 t).1
  simp only [consumption]
  linarith

end OptimalGrowthAssumptions

section OptimalGrowthPropositions

variable {f u : ℝ → ℝ} {β δ : ℝ}

theorem optimalGrowth_policy_zero (P : Primitives f u β δ) : policy P 0 = 0 := by
  obtain ⟨-, h0, h1⟩ := bellman_policy P (le_refl (0 : ℝ))
  rw [resources_zero P] at h1
  linarith

/-- The savings policy is strictly increasing on `[0, ∞)`. -/
theorem optimalGrowth_policy_strictMonoOn (P : Primitives f u β δ) :
    StrictMonoOn (policy P) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with h | h
  · subst h
    rw [optimalGrowth_policy_zero P]
    exact (policy_interior P (show (0 : ℝ) < y from hxy)).1
  · exact policy_strictMono P h (h.trans hxy) hxy

/-- **Acemoglu, Proposition 6.1, MS pp. 246–247 (corrected: no consumption floor,
`u'(0⁺) = ∞`).** From every `k(0) ≥ 0` the problem (6.33)–(6.34) has an optimal path; the value
function satisfies the Bellman equation (6.35) with savings `s(k) = f(k) + (1 − δ)k − c(k)`; `V`
is strictly increasing and strictly concave; and `s` is (strictly) increasing. -/
theorem proposition_6_1 (P : Primitives f u β δ) :
    (∀ k₀, 0 ≤ k₀ → ∃ k, IsOptimal f u β δ k₀ k) ∧
    (∀ k, 0 ≤ k → value P k = u (consumptionPolicy P k) + β * value P (policy P k) ∧
      0 ≤ policy P k ∧ policy P k ≤ resources f δ k ∧
      ∀ y, 0 ≤ y → y ≤ resources f δ k → u (resources f δ k - y) + β * value P y ≤ value P k) ∧
    (∀ k, policy P k = resources f δ k - consumptionPolicy P k) ∧
    StrictMonoOn (value P) (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) (value P) ∧
    StrictMonoOn (policy P) (Ici 0) := by
  refine ⟨fun k₀ hk₀ => ⟨_, isOptimal_optimalPath P hk₀⟩, fun k hk => ?_,
    fun k => by simp only [consumptionPolicy]; ring, value_strictMono P, value_strictConcave P,
    optimalGrowth_policy_strictMonoOn P⟩
  obtain ⟨h1, h2, h3⟩ := bellman_policy P hk
  refine ⟨h1, h2, h3, fun y hy hyF => ?_⟩
  have := (bellman P hk).2 y hy hyF
  exact this

/-- **Acemoglu, Proposition 6.2, MS p. 247.** The value function is differentiable at every
`k > 0`, with the envelope condition `V'(k) = [f'(k) + 1 − δ] u'(c(k))` (MS p. 248). -/
theorem proposition_6_2 (P : Primitives f u β δ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (value P) ((deriv f k + (1 - δ)) * deriv u (consumptionPolicy P k)) k := by
  have := value_hasDerivAt P hk
  rw [mul_comm] at this
  exact this

/-- **Acemoglu, (6.37), MS p. 248: the Euler equation** along every optimal path from
`k(0) > 0`: `u'(c(t)) = β[f'(k(t+1)) + 1 − δ] u'(c(t+1))`. -/
theorem equation_6_37 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β δ k₀ k) (t : ℕ) :
    deriv u (consumption f δ k t) =
      β * (deriv f (k (t + 1)) + (1 - δ)) * deriv u (consumption f δ k (t + 1)) := by
  rw [hk.euler P hk₀ t]
  ring

/-- **Acemoglu, (6.38), MS p. 248.** There is a unique `k* > 0` with `β[f'(k*) + 1 − δ] = 1`. -/
theorem equation_6_38 (P : Primitives f u β δ) :
    ∃! kstar : ℝ, 0 < kstar ∧ β * (deriv f kstar + (1 - δ)) = 1 := by
  refine ⟨steady P, ⟨(steady_spec P).1, steady_euler P⟩, fun k ⟨hk, he⟩ => ?_⟩
  refine P.existsUnique_steady.unique ⟨hk, ?_⟩ (steady_spec P)
  have hβ := P.β_pos.ne'
  field_simp
  linarith

/-- **Acemoglu, MS p. 248: `k*` does not depend on preferences.** Two economies with the same
technology, depreciation and discount factor have the same steady state, whatever their
utility functions. -/
theorem equation_6_38_preference_free {u' : ℝ → ℝ} (P : Primitives f u β δ)
    (P' : Primitives f u' β δ) : steady P = steady P' :=
  P.existsUnique_steady.unique (steady_spec P) (steady_spec P')

/-- **Acemoglu, Proposition 6.3, MS p. 248.** The steady state `k*` of (6.38) is unique, and from
any `k(0) > 0` the optimal capital path converges monotonically to it: `k(t) ↑ k*` if
`k(0) < k*` and `k(t) ↓ k*` if `k(0) > k*`. -/
theorem proposition_6_3 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β δ k₀ k) :
    (∃! kstar : ℝ, 0 < kstar ∧ β * (deriv f kstar + (1 - δ)) = 1) ∧
    β * (deriv f (steady P) + (1 - δ)) = 1 ∧ Tendsto k atTop (𝓝 (steady P)) ∧
    (k₀ < steady P → StrictMono k ∧ ∀ t, k t < steady P) ∧
    (steady P < k₀ → StrictAnti k ∧ ∀ t, steady P < k t) :=
  ⟨equation_6_38 P, steady_euler P, hk.tendsto P hk₀,
    fun h => ⟨(hk.dynamics_below P hk₀ h).1, (hk.dynamics_below P hk₀ h).2.1⟩,
    fun h => ⟨(hk.dynamics_above P hk₀ h).1, (hk.dynamics_above P hk₀ h).2.1⟩⟩

/-- `c* = f(k*) − δk*`. -/
theorem optimalGrowth_steady_consumption (P : Primitives f u β δ) :
    resources f δ (steady P) - steady P = f (steady P) - δ * steady P := by
  simp only [resources]
  ring

/-- **Acemoglu, Proposition 6.4, MS p. 249.** The consumption function `c(k)` is (strictly)
increasing, and along the optimal path from `k(0) > 0`, consumption converges to
`c* = f(k*) − δk*`, rising if `k(0) < k*` and falling if `k(0) > k*`. -/
theorem proposition_6_4 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β δ k₀ k) :
    StrictMonoOn (consumptionPolicy P) (Ioi 0) ∧
    Tendsto (consumption f δ k) atTop (𝓝 (f (steady P) - δ * steady P)) ∧
    (k₀ < steady P → StrictMono (consumption f δ k)) ∧
    (steady P < k₀ → StrictAnti (consumption f δ k)) := by
  refine ⟨consumptionPolicy_strictMono P, ?_, fun h => (hk.dynamics_below P hk₀ h).2.2,
    fun h => (hk.dynamics_above P hk₀ h).2.2⟩
  rw [← optimalGrowth_steady_consumption P]
  exact hk.consumption_tendsto P hk₀

/-- **Acemoglu, Exercise 6.16, MS p. 258** (the proof of Proposition 6.4). -/
theorem exercise_6_16 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) (hlt : k₀ < steady P)
    {k : ℕ → ℝ} (hk : IsOptimal f u β δ k₀ k) :
    StrictMonoOn (consumptionPolicy P) (Ioi 0) ∧ StrictMono (consumption f δ k) ∧
    Tendsto (consumption f δ k) atTop (𝓝 (f (steady P) - δ * steady P)) := by
  obtain ⟨h1, h2, h3, -⟩ := proposition_6_4 P hk₀ hk
  exact ⟨h1, h3 hlt, h2⟩

/-- **Acemoglu, Exercise 6.18, MS p. 258.** The Inada conditions imply `s(ε) > ε` for all
sufficiently small `ε > 0` (indeed for every `ε ∈ (0, k*)`), so an optimal path cannot converge
to `0`. -/
theorem exercise_6_18 (P : Primitives f u β δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ε < policy P ε := by
  refine ⟨steady P, (steady_spec P).1, fun ε hε hlt => ?_⟩
  have hk := isOptimal_optimalPath P hε.le
  have hmono := (hk.dynamics_below P hε hlt).1
  have h01 := hmono (show (0 : ℕ) < 1 from one_pos)
  rw [hk.1.1, ← policy_eq P hε.le] at h01
  exact h01

end OptimalGrowthPropositions

section OptimalGrowthMonotone

/-- **The argument (6.36) of Proposition 6.1 (Acemoglu, MS p. 247).** If `φ` is strictly concave,
`z < z'`, `x` maximizes `φ(z − y) + ψ(y)` over `y ∈ [0, z]` and `x'` maximizes
`φ(z' − y) + ψ(y)` over `y ∈ [0, z']`, then `x ≤ x'`. No differentiability, and nothing about
`ψ`, is needed. With `φ = u` and `ψ = βV` this is the monotonicity of savings; with `φ = βV` and
`ψ = u` (and `y` read as consumption) it is the monotonicity of consumption. -/
theorem optimalGrowth_argmax_monotone {φ ψ : ℝ → ℝ} {z z' x x' : ℝ}
    (hφ : StrictConcaveOn ℝ (Icc 0 z') φ) (hzz : z < z') (hx : x ∈ Icc 0 z)
    (hx' : x' ∈ Icc 0 z') (hmax : ∀ y ∈ Icc 0 z, φ (z - y) + ψ y ≤ φ (z - x) + ψ x)
    (hmax' : ∀ y ∈ Icc 0 z', φ (z' - y) + ψ y ≤ φ (z' - x') + ψ x') : x ≤ x' := by
  by_contra hlt
  push Not at hlt
  have h1 := hmax x' ⟨hx'.1, by linarith [hx.2]⟩
  have h2 := hmax' x ⟨hx.1, by linarith [hx.2]⟩
  set d := x - x' with hd
  set s := z' - z with hs
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  set l := s / (s + d) with hl
  have hl0 : 0 < l := div_pos hs0 (by linarith)
  have hl1 : 0 < 1 - l := by
    rw [hl, one_sub_div (by linarith)]
    exact div_pos (by linarith) (by linarith)
  have ha : z - x ∈ Icc 0 z' := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have he : z' - x' ∈ Icc 0 z' := ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  have hne : z - x ≠ z' - x' := by intro h; linarith
  have hsd : s + d ≠ 0 := by linarith
  have e1 : l • (z - x) + (1 - l) • (z' - x') = z - x' := by
    simp only [smul_eq_mul, hl]
    field_simp
    ring
  have e2 : (1 - l) • (z - x) + l • (z' - x') = z' - x := by
    simp only [smul_eq_mul, hl]
    field_simp
    ring
  have k1 := hφ.2 ha he hne hl0 hl1 (by ring)
  have k2 := hφ.2 ha he hne hl1 hl0 (by ring)
  rw [e1] at k1
  rw [e2] at k2
  simp only [smul_eq_mul] at k1 k2
  linarith

/-- The extension of a function on `[0, x̄]` to `ℝ` (by `0` outside). -/
noncomputable def optimalGrowthExt {xbar : ℝ} (v : Icc (0 : ℝ) xbar → ℝ) (y : ℝ) : ℝ :=
  if h : y ∈ Icc 0 xbar then v ⟨y, h⟩ else 0

theorem optimalGrowthExt_of_mem {xbar : ℝ} (v : Icc (0 : ℝ) xbar → ℝ) {y : ℝ}
    (h : y ∈ Icc 0 xbar) : optimalGrowthExt v y = v ⟨y, h⟩ := by
  simp only [optimalGrowthExt, h, ↓reduceDIte]

theorem optimalGrowthExt_strictConcaveOn {xbar : ℝ} {v : Icc (0 : ℝ) xbar → ℝ}
    (hv : StokeyLucasPrescott.DeterministicDynamics.IsStrictConcaveS (convex_Icc 0 xbar) v) :
    StrictConcaveOn ℝ (Icc 0 xbar) (optimalGrowthExt v) := by
  refine ⟨convex_Icc 0 xbar, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hmem := convex_Icc (0 : ℝ) xbar hx hy ha.le hb.le hab
  have key := hv ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Subtype.val h)) a ha (by linarith)
  rw [optimalGrowthExt_of_mem v hx, optimalGrowthExt_of_mem v hy,
    optimalGrowthExt_of_mem v hmem]
  simp only [smul_eq_mul]
  convert key using 2
  ext
  simp [StokeyLucasPrescott.DeterministicDynamics.cmb]

end OptimalGrowthMonotone

section OptimalGrowthTransversality

open DPExtensions.EulerTransversality

variable {f u : ℝ → ℝ} {β δ : ℝ}

/-- The growth model in the form of the Euler–transversality library: return
`u(f(k) + (1 − δ)k − k')` on `0 ≤ k' ≤ f(k) + (1 − δ)k`. -/
noncomputable def optimalGrowthModel (P : Primitives f u β δ) : GrowthModel where
  u := u
  f := resources f δ
  β := β
  β_pos := P.β_pos
  u_concave := P.u_conc.concaveOn
  u_mono := P.u_strictMono.monotoneOn
  f_concave := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h := P.f_conc.concaveOn.2 hx hy ha hb hab
    simp only [resources, smul_eq_mul] at h ⊢
    nlinarith

/-- Partial sums of welfare converge to welfare along feasible paths. -/
theorem optimalGrowth_partial_tendsto (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {k : ℕ → ℝ} (hk : Feasible f δ k₀ k) :
    Tendsto (partialValue (optimalGrowthModel P).F β k) atTop (𝓝 (welfare f u β δ k)) := by
  have := (hk.summable P hk₀).hasSum.tendsto_sum_nat
  exact this

/-- **Catching-up optimality gives optimality** in the growth model. -/
theorem optimalGrowth_isOptimal_of_catchingUp (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {k : ℕ → ℝ} (hk : Feasible f δ k₀ k)
    (hcu : CatchingUp (optimalGrowthModel P).G (optimalGrowthModel P).F β k) :
    IsOptimal f u β δ k₀ k := by
  refine ⟨hk, fun k' hk' => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hfeas : DPExtensions.EulerTransversality.Feasible (optimalGrowthModel P).G (k 0) k' := by
    refine ⟨by rw [hk.1, hk'.1], fun t => ⟨hk'.nonneg hk₀ t, (hk'.2 t).1, (hk'.2 t).2⟩⟩
  exact le_of_tendsto_of_tendsto (optimalGrowth_partial_tendsto P hk₀ hk')
      ((optimalGrowth_partial_tendsto P hk₀ hk).add_const ε) (hcu k' hfeas ε hε)

/-- **Euler equation and transversality are sufficient in the growth model** (Theorem 6.10 for
(6.33)–(6.34)): a feasible path with positive capital and consumption satisfying the Euler
equation (6.37) and the transversality condition (6.26),
`βᵗ u'(c(t)) [f'(k(t)) + 1 − δ] k(t) → 0`, is optimal. -/
theorem optimalGrowth_euler_tvc_optimal (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {k : ℕ → ℝ} (hk : Feasible f δ k₀ k) (hkpos : ∀ t, 0 < k t)
    (hcpos : ∀ t, 0 < consumption f δ k t)
    (heuler : ∀ t, deriv u (consumption f δ k t) =
      β * (deriv f (k (t + 1)) + (1 - δ)) * deriv u (consumption f δ k (t + 1)))
    (htvc : Tendsto (fun t => β ^ t * (deriv u (consumption f δ k t) *
      (deriv f (k t) + (1 - δ)) * k t)) atTop (𝓝 0)) :
    IsOptimal f u β δ k₀ k := by
  refine optimalGrowth_isOptimal_of_catchingUp P hk₀ hk ?_
  have hdf0 : ∀ t, 0 ≤ deriv f (k t) + (1 - δ) := fun t => by
    have := P.f_prime_pos _ (hkpos t); linarith [P.δ_le_one]
  exact (optimalGrowthModel P).growth_sufficient
    (fun t => ⟨hk.nonneg hk₀ t, (hk.2 t).1, (hk.2 t).2⟩)
    (du := fun t => deriv u (consumption f δ k t)) (df := fun t => deriv f (k t) + (1 - δ))
    (fun t => (P.u_diff _ (hcpos t)).hasDerivAt) (fun t => hasDerivAt_resources P (hkpos t))
    (fun t => (P.u_prime_pos _ (hcpos t)).le) hdf0
    (fun t => by rw [heuler t]; simp only [optimalGrowthModel]; ring) htvc

/-- **The transversality condition (6.26) holds along every optimal path**:
`βᵗ u'(c(t)) [f'(k(t)) + 1 − δ] k(t) → 0` (capital, consumption and marginal utility converge,
and `βᵗ → 0`). -/
theorem optimalGrowth_tvc (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β δ k₀ k) :
    Tendsto (fun t => β ^ t * (deriv u (consumption f δ k t) *
      (deriv f (k t) + (1 - δ)) * k t)) atTop (𝓝 0) := by
  have hkl := hk.tendsto P hk₀
  have hcl := hk.consumption_tendsto P hk₀
  have hs := (steady_spec P).1
  have hcs := steady_consumption_pos P
  have hu := (P.u_prime_cont.continuousAt (Ioi_mem_nhds hcs)).tendsto.comp hcl
  have hf := (P.f_prime_cont.continuousAt (Ioi_mem_nhds hs)).tendsto.comp hkl
  have hprod := (hu.mul (hf.add_const (1 - δ))).mul hkl
  have hβ := tendsto_pow_atTop_nhds_zero_of_lt_one P.β_pos.le P.β_lt_one
  have := hβ.mul hprod
  rw [zero_mul] at this
  exact this

end OptimalGrowthTransversality

section Exercise615

variable {f u : ℝ → ℝ} {β : ℝ}

theorem optimalGrowth_resources_one (k : ℝ) : resources f 1 k = f k := by
  simp [resources]

/-- **Acemoglu, Exercise 6.15(3), MS p. 258** (full depreciation, `δ = 1`). `V` is
differentiable at every `k > 0` when `u` and `f` are differentiable with the Inada conditions
(which make the optimal choice interior): `V'(k) = f'(k) u'(c(k))`. -/
theorem exercise_6_15_3 (P : Primitives f u β 1) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (value P) (deriv f k * deriv u (consumptionPolicy P k)) k := by
  have := proposition_6_2 P hk
  simp only [sub_self, add_zero] at this
  exact this

/-- **Acemoglu, Exercise 6.15(4), MS p. 258: the Euler equation with full depreciation**,
`u'(c(t)) = β f'(k(t+1)) u'(c(t+1))`, with `c(t) = f(k(t)) − k(t+1)`. -/
theorem exercise_6_15_4 (P : Primitives f u β 1) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β 1 k₀ k) (t : ℕ) :
    consumption f 1 k t = f (k t) - k (t + 1) ∧
    deriv u (consumption f 1 k t) =
      β * deriv f (k (t + 1)) * deriv u (consumption f 1 k (t + 1)) := by
  refine ⟨by simp [consumption, resources], ?_⟩
  have := equation_6_37 P hk₀ hk t
  simp only [sub_self, add_zero] at this
  exact this

/-- **Acemoglu, Exercise 6.15(5), MS p. 258.** The Euler equation must be supplemented by the
transversality condition `βᵗ u'(c(t)) f'(k(t)) k(t) → 0`: it holds along the optimal path, and
an Euler path with positive capital and consumption that satisfies it is optimal. (That the
Euler equation alone is not enough is `exercise_6_10`.) -/
theorem exercise_6_15_5 (P : Primitives f u β 1) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    (∀ k, IsOptimal f u β 1 k₀ k →
      Tendsto (fun t => β ^ t * (deriv u (consumption f 1 k t) * deriv f (k t) * k t)) atTop
        (𝓝 0)) ∧
    (∀ k, Feasible f 1 k₀ k → (∀ t, 0 < k t) → (∀ t, 0 < consumption f 1 k t) →
      (∀ t, deriv u (consumption f 1 k t) =
        β * deriv f (k (t + 1)) * deriv u (consumption f 1 k (t + 1))) →
      Tendsto (fun t => β ^ t * (deriv u (consumption f 1 k t) * deriv f (k t) * k t)) atTop
        (𝓝 0) → IsOptimal f u β 1 k₀ k) := by
  refine ⟨fun k hk => ?_, fun k hk hkp hcp he htvc => ?_⟩
  · have := optimalGrowth_tvc P hk₀ hk
    simp only [sub_self, add_zero] at this
    exact this
  · refine optimalGrowth_euler_tvc_optimal P hk₀.le hk hkp hcp (fun t => ?_) ?_
    · simp only [sub_self, add_zero]; exact he t
    · simp only [sub_self, add_zero]; exact htvc

end Exercise615

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Proposition 6.1 without differentiability (Acemoglu, Exercises 6.15(1)–(2) and 6.19)

The one-sector model `max Σ βᵗU(f(k(t)) − k(t+1))`, `0 ≤ k(t+1) ≤ f(k(t))`, on the set
`[0, x̄]` of maintainable stocks, in the setting of SLP §5.1 (`GrowthHyp U f β x̄`: `U` and `f`
continuous and strictly increasing, `f(0) = 0`, `x ≤ f(x) ≤ x̄` on `[0, x̄]`; no
differentiability). Full depreciation is the case where `f` is the gross resource function.

* `exercise_6_19`: with `U` and `f` strictly concave there is a unique bounded continuous
  solution `V` of the Bellman equation; it is the supremum function, strictly increasing and
  strictly concave; the policy `s` is a continuous function generating optimal plans; and both
  savings `s(k)` and consumption `c(k) = f(k) − s(k)` are nondecreasing (by the argument (6.36),
  `optimalGrowth_argmax_monotone`).
* `exercise_6_15_2`: the same statement for Exercise 6.15, with the consumption rule continuous.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology BoundedContinuousFunction
open StokeyLucasPrescott.DeterministicDynamics

section GrowthNoDifferentiability

variable {U f : ℝ → ℝ} {β xbar : ℝ}

/-- The maximization behind the policy, as a maximization over `[0, f(k)] ⊆ ℝ`. -/
theorem growthNoDiff_max [Nonempty (Icc (0 : ℝ) xbar)] (h : GrowthHyp U f β xbar)
    {v : Icc (0 : ℝ) xbar →ᵇ ℝ}
    (hU : UniqueArgmax (growthΓ f xbar) (obj (growthF U f xbar) β v)) (x : Icc (0 : ℝ) xbar) :
    (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1 ∈ Icc 0 (f x.1) ∧
    ∀ y ∈ Icc 0 (f x.1), U (f x.1 - y) + β * optimalGrowthExt v y ≤
      U (f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) +
        β * optimalGrowthExt v (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1 := by
  set g := argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v)
  obtain ⟨hgΓ, hgmax⟩ := hU.argmaxFn_mem x
  have hfx := h.f_maintain x.1 x.2
  have hgx : optimalGrowthExt v (g x).1 = v (g x) := by
    rw [optimalGrowthExt_of_mem v (g x).2]
  refine ⟨⟨(g x).2.1, hgΓ⟩, fun y hy => ?_⟩
  have hyX : y ∈ Icc 0 xbar := ⟨hy.1, hy.2.trans hfx.2⟩
  have hle := le_maxValue hU.cont (hU.compact x) (show (⟨y, hyX⟩ : Icc (0 : ℝ) xbar) ∈
    growthΓ f xbar x from hy.2)
  rw [← hgmax] at hle
  rw [hgx, optimalGrowthExt_of_mem v hyX]
  exact hle

/-- **Acemoglu, Exercise 6.19, MS p. 258: Proposition 6.1 without differentiability of `u`.**
Under (U1)–(U3), (T1)–(T3) of SLP §5.1 with `U` and `f` strictly concave (no derivatives): the
Bellman equation has a unique bounded continuous solution `V`, equal to the supremum function;
`V` is strictly increasing and strictly concave; the policy `s(k)` is a continuous function
whose plans are optimal; and `s(k)` and `c(k) = f(k) − s(k)` are nondecreasing. -/
theorem exercise_6_19 [Nonempty (Icc (0 : ℝ) xbar)] (h : GrowthHyp U f β xbar)
    (hU : StrictConcaveOn ℝ (Ici 0) U)
    (hf : StrictConcaveOn ℝ (Ici 0) f) :
    ∃ v : Icc (0 : ℝ) xbar →ᵇ ℝ,
      bellman (growth_assumption43 h) (growth_assumption44 h) v = v ∧
      (∀ w, bellman (growth_assumption43 h) (growth_assumption44 h) w = w → w = v) ∧
      (fun x => (v x : EReal)) = vstar (growthΓ f xbar) (curryF (growthF U f xbar)) β ∧
      StrictMono v ∧ IsStrictConcaveS (convex_Icc 0 xbar) v ∧
      Continuous (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v)) ∧
      (∀ x₀ : Icc (0 : ℝ) xbar,
        total (curryF (growthF U f xbar)) β
            (fun t => (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v))^[t] x₀) =
          vstar (growthΓ f xbar) (curryF (growthF U f xbar)) β x₀) ∧
      Monotone (fun x => (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) ∧
      Monotone (fun x : Icc (0 : ℝ) xbar =>
        f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) := by
  obtain ⟨v, hv, huniq, hvs, hmono, -⟩ := ex_5_1ab h
  obtain ⟨hconc, hUA, hcont⟩ := ex_5_1c h hU hf hv
  set g := argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v)
  have hplan : ∀ x₀ : Icc (0 : ℝ) xbar, total (curryF (growthF U f xbar)) β
      (fun t => g^[t] x₀) = vstar (growthΓ f xbar) (curryF (growthF U f xbar)) β x₀ := by
    intro x₀
    refine policy_plan_optimal (growth_assumption43 h) (growth_assumption44 h) hv rfl
      fun t => ?_
    rw [Function.iterate_succ_apply']
    exact hUA.argmaxFn_mem _
  -- strict concavity of `βV` on `[0, x̄]`
  have hext := optimalGrowthExt_strictConcaveOn hconc
  have hβ : 0 < β := h.β_pos
  have hβV : StrictConcaveOn ℝ (Icc 0 xbar) (fun y => β * optimalGrowthExt v y) := by
    refine ⟨convex_Icc 0 xbar, fun a ha b hb hab p q hp hq hpq => ?_⟩
    have := hext.2 ha hb hab hp hq hpq
    simp only [smul_eq_mul] at this ⊢
    nlinarith
  -- the comparison for `x < x'`
  have hcomp : ∀ x x' : Icc (0 : ℝ) xbar, x.1 < x'.1 →
      (g x).1 ≤ (g x').1 ∧ f x.1 - (g x).1 ≤ f x'.1 - (g x').1 := by
    intro x x' hxx
    have hz : f x.1 < f x'.1 := h.f_mono x.2.1 x'.2.1 hxx
    have hz' := (h.f_maintain x'.1 x'.2).2
    obtain ⟨hg, hmax⟩ := growthNoDiff_max h hUA x
    obtain ⟨hg', hmax'⟩ := growthNoDiff_max h hUA x'
    refine ⟨optimalGrowth_argmax_monotone (hU.subset Icc_subset_Ici_self (convex_Icc 0 _)) hz
      hg hg' hmax hmax', ?_⟩
    have hsub : Icc (0 : ℝ) (f x'.1) ⊆ Icc 0 xbar := Icc_subset_Icc le_rfl hz'
    refine optimalGrowth_argmax_monotone (ψ := U) (hβV.subset hsub (convex_Icc 0 _)) hz
      ⟨by linarith [hg.2], by linarith [hg.1]⟩ ⟨by linarith [hg'.2], by linarith [hg'.1]⟩
      (fun c hc => ?_) (fun c hc => ?_)
    · have := hmax (f x.1 - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
      simp only [sub_sub_cancel] at this ⊢
      linarith
    · have := hmax' (f x'.1 - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
      simp only [sub_sub_cancel] at this ⊢
      linarith
  refine ⟨v, hv, huniq, hvs, hmono, hconc, hcont, hplan, fun x x' hxx => ?_,
    fun x x' hxx => ?_⟩
  · rcases eq_or_lt_of_le (show x.1 ≤ x'.1 from hxx) with he | hlt
    · rw [Subtype.ext he]
    · exact (hcomp x x' hlt).1
  · rcases eq_or_lt_of_le (show x.1 ≤ x'.1 from hxx) with he | hlt
    · rw [Subtype.ext he]
    · exact (hcomp x x' hlt).2

/-- **Acemoglu, Exercise 6.15(1)–(2), MS p. 257** (full depreciation, `k(t+1) = f(k(t)) − c(t)`),
under the hypotheses of SLP §5.1 with `u` and `f` strictly concave. The dynamic programming
formulation is `V(k) = max_{0 ≤ s ≤ f(k)} {u(f(k) − s) + βV(s)}` on `[0, x̄]`; it has a unique
(bounded continuous) solution `V`, which is continuous, strictly increasing and strictly concave,
and the consumption rule `c = π(k) = f(k) − s(k)` is continuous and nondecreasing. -/
theorem exercise_6_15_2 [Nonempty (Icc (0 : ℝ) xbar)] (h : GrowthHyp U f β xbar)
    (hU : StrictConcaveOn ℝ (Ici 0) U)
    (hf : StrictConcaveOn ℝ (Ici 0) f) :
    ∃ v : Icc (0 : ℝ) xbar →ᵇ ℝ,
      bellman (growth_assumption43 h) (growth_assumption44 h) v = v ∧
      (∀ w, bellman (growth_assumption43 h) (growth_assumption44 h) w = w → w = v) ∧
      StrictMono v ∧ IsStrictConcaveS (convex_Icc 0 xbar) v ∧
      Continuous (fun x : Icc (0 : ℝ) xbar =>
        f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) ∧
      Monotone (fun x : Icc (0 : ℝ) xbar =>
        f x.1 - (argmaxFn (growthΓ f xbar) (obj (growthF U f xbar) β v) x).1) := by
  obtain ⟨v, hv, huniq, -, hmono, hconc, hcont, -, -, hc⟩ := exercise_6_19 h hU hf
  exact ⟨v, hv, huniq, hmono, hconc,
    (continuous_growth_f h).sub (continuous_subtype_val.comp hcont), hc⟩

/-- **Non-vacuity of Exercises 6.15 and 6.19.** `U = f = √·` on `[0, 1]` satisfies the hypotheses
of SLP §5.1 for every `β ∈ (0, 1)` (and both are strictly concave, `Real.strictConcaveOn_sqrt`). -/
theorem growthNoDiff_sqrt_hyp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    GrowthHyp Real.sqrt Real.sqrt β 1 where
  β_pos := hβ0
  β_lt := hβ1
  U_cont := Real.continuous_sqrt.continuousOn
  U_mono := fun _ hx _ _ hxy => Real.sqrt_lt_sqrt hx hxy
  f_cont := Real.continuous_sqrt.continuousOn
  f_zero := Real.sqrt_zero
  xbar_pos := one_pos
  f_maintain := fun x hx => by
    refine ⟨?_, ?_⟩
    · calc x = √(x ^ 2) := (Real.sqrt_sq hx.1).symm
        _ ≤ √x := Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
    · calc √x ≤ √1 := Real.sqrt_le_sqrt hx.2
        _ = 1 := Real.sqrt_one
  f_mono := fun _ hx _ _ hxy => Real.sqrt_lt_sqrt hx hxy

end GrowthNoDifferentiability

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The finite-horizon turnpike (Acemoglu §6.6, MS p. 249, and Exercise 6.17)

The economy ends after `T` periods: consumption at dates `0, …, T − 1`, objective
`Σ_{t<T} βᵗ u(c(t))`, capital `k(T)` left at the end. Finite-horizon plans are feasible capital
paths of the infinite-horizon model (only `k(0), …, k(T)` matter).

* `turnpike_exists`: a finite-horizon optimum exists (compactness).
* `turnpike_terminal_zero`: it leaves no capital, `k^T(T) = 0` (Exercise 6.17, second claim).
* `turnpike_tail_bound`: on paths from `k(0)`, the finite-horizon objective is uniformly within
  `βᵀ M/(1 − β)` of infinite-horizon welfare.
* `turnpike_welfare_tendsto`: the infinite-horizon welfare of the finite-horizon optima tends to
  the value `V(k(0))`.
* `turnpike_tendsto`: as `T → ∞`, `k^T(t) → k(t)` for every date `t`, where `k` is the
  infinite-horizon optimum (by compactness of the feasible set and uniqueness of the optimum).
* `exercise_6_17`: for every `ε > 0` there are `T` and `t₀ < T` with `|k^T(t₀) − k*| < ε` (indeed
  for a fixed `t₀` and all large `T`), and `k^T(T) = 0`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology
open RamseyCassKoopmans.DiscreteTime

section Turnpike

variable {f u : ℝ → ℝ} {β δ : ℝ}

/-- The finite-horizon objective `Σ_{t<T} βᵗ u(c(t))`. -/
noncomputable def turnpikeObjective (f u : ℝ → ℝ) (β δ : ℝ) (T : ℕ) (k : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * u (consumption f δ k t)

/-- An optimal plan of the economy with horizon `T`. -/
def IsTurnpikeOptimal (f u : ℝ → ℝ) (β δ k₀ : ℝ) (T : ℕ) (k : ℕ → ℝ) : Prop :=
  Feasible f δ k₀ k ∧ ∀ k', Feasible f δ k₀ k' →
    turnpikeObjective f u β δ T k' ≤ turnpikeObjective f u β δ T k

theorem turnpike_continuousOn (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (T : ℕ) :
    ContinuousOn (turnpikeObjective f u β δ T) (feasibleSet f δ k₀) := by
  refine continuousOn_finsetSum _ fun t _ => continuousOn_const.mul ?_
  apply P.u_cont.comp
  · apply ContinuousOn.sub _ (continuous_apply (t + 1)).continuousOn
    exact P.resources_cont.comp (continuous_apply t).continuousOn
      (fun k hk => Feasible.nonneg hk hk₀ t)
  · exact fun k hk => (Feasible.consumption_mem P hk hk₀ t).1

/-- A finite-horizon optimum exists from every `k(0) ≥ 0`. -/
theorem turnpike_exists (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (T : ℕ) :
    ∃ k, IsTurnpikeOptimal f u β δ k₀ T k := by
  obtain ⟨k, hk, hmax⟩ := (isCompact_feasibleSet P hk₀).exists_isMaxOn
    ⟨fun t => if t = 0 then k₀ else 0, (feasible_consume_all P hk₀ : _)⟩
    (turnpike_continuousOn P hk₀ T)
  exact ⟨k, hk, fun k' hk' => hmax hk'⟩

/-- **Acemoglu, Exercise 6.17 (second claim) and (6.32), Example 6.6:** a finite-horizon optimum
with `T ≥ 1` leaves no capital, `k^T(T) = 0`. -/
theorem turnpike_terminal_zero (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {T : ℕ}
    (hT : 1 ≤ T) {k : ℕ → ℝ} (hk : IsTurnpikeOptimal f u β δ k₀ T k) : k T = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  by_contra hne
  have hpos : 0 < k (n + 1) := lt_of_le_of_ne ((hk.1.2 n).1) (Ne.symm hne)
  set k' : ℕ → ℝ := fun t => if t ≤ n then k t else 0 with hk'def
  have hk' : Feasible f δ k₀ k' := by
    refine ⟨by simp [hk'def, hk.1.1], fun t => ?_⟩
    by_cases ht : t + 1 ≤ n
    · simp only [hk'def, ht, show t ≤ n by omega, ↓reduceIte]
      exact hk.1.2 t
    · simp only [hk'def, ht, ↓reduceIte]
      refine ⟨le_rfl, ?_⟩
      by_cases ht' : t ≤ n
      · simp only [ht', ↓reduceIte]
        exact P.resources_nonneg (hk.1.nonneg hk₀ t)
      · simp only [ht', ↓reduceIte, resources_zero P, le_refl]
  have h := hk.2 k' hk'
  simp only [turnpikeObjective, Finset.sum_range_succ] at h
  have hsame : ∑ t ∈ Finset.range n, β ^ t * u (consumption f δ k' t) =
      ∑ t ∈ Finset.range n, β ^ t * u (consumption f δ k t) :=
    Finset.sum_congr rfl fun t ht => by
      have := Finset.mem_range.1 ht
      simp only [consumption, hk'def, show t ≤ n by omega, show t + 1 ≤ n by omega, ↓reduceIte]
  have hlast : consumption f δ k' n = resources f δ (k n) := by
    simp only [consumption, hk'def, le_refl, ↓reduceIte, show ¬ n + 1 ≤ n by omega, sub_zero]
  rw [hsame, hlast] at h
  have hFn := (hk.1.2 n).2
  have hlt : u (consumption f δ k n) < u (resources f δ (k n)) :=
    P.u_strictMono (mem_Ici.2 (by simp only [consumption]; linarith))
      (mem_Ici.2 (by linarith)) (by simp only [consumption]; linarith)
  have := mul_lt_mul_of_pos_left hlt (pow_pos P.β_pos n)
  linarith

/-- **The finite-horizon objective approximates welfare uniformly**: if `|u| ≤ M` on the
consumption range of paths from `k(0)`, then `|W(k) − W_T(k)| ≤ βᵀ M/(1 − β)`. -/
theorem turnpike_tail_bound (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {M : ℝ}
    (hM : ∀ c ∈ Icc 0 (bound P k₀), |u c| ≤ M) {k : ℕ → ℝ} (hk : Feasible f δ k₀ k) (T : ℕ) :
    |welfare f u β δ k - turnpikeObjective f u β δ T k| ≤ β ^ T * (M * (1 - β)⁻¹) := by
  have hs := hk.summable P hk₀
  have hsplit := hs.sum_add_tsum_nat_add T
  set g : ℕ → ℝ := fun i => β ^ (i + T) * u (consumption f δ k (i + T))
  have hgs : Summable g := (summable_nat_add_iff T).2 hs
  have hdiff : welfare f u β δ k - turnpikeObjective f u β δ T k = ∑' i, g i := by
    simp only [welfare, turnpikeObjective, g]
    rw [← hsplit]
    ring
  have hβ0 := P.β_pos.le
  have hgeo := summable_geometric_of_lt_one hβ0 P.β_lt_one
  set h : ℕ → ℝ := fun i => β ^ T * (β ^ i * M)
  have hhs : Summable h := (hgeo.mul_right M).mul_left (β ^ T)
  have hb : ∀ i, |g i| ≤ h i := fun i => by
    simp only [g, h, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _), pow_add]
    have := hM _ (hk.consumption_mem P hk₀ (i + T))
    have hp : 0 ≤ β ^ i * β ^ T := by positivity
    nlinarith
  have hsum : ∑' i, h i = β ^ T * (M * (1 - β)⁻¹) := by
    simp only [h]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hβ0 P.β_lt_one, mul_comm M]
  rw [hdiff, abs_le]
  constructor
  · have := Summable.tsum_le_tsum (fun i => neg_le_of_abs_le (hb i)) hhs.neg hgs
    rw [tsum_neg, hsum] at this
    exact this
  · have := Summable.tsum_le_tsum (fun i => le_of_abs_le (hb i)) hgs hhs
    rw [hsum] at this
    exact this

/-- The infinite-horizon welfare of the horizon-`T` optima tends to `V(k(0))`. -/
theorem turnpike_welfare_tendsto (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {x : ℕ → ℕ → ℝ} (hx : ∀ T, IsTurnpikeOptimal f u β δ k₀ T (x T)) :
    Tendsto (fun T => welfare f u β δ (x T)) atTop (𝓝 (value P k₀)) := by
  obtain ⟨M, hM⟩ := exists_utility_bound P k₀
  set e : ℕ → ℝ := fun T => β ^ T * (M * (1 - β)⁻¹)
  have he : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_pos.le P.β_lt_one).mul_const
      (M * (1 - β)⁻¹)
    rw [zero_mul] at this
    exact this
  set kopt := optimalPath P hk₀
  have hopt := optimalPath_spec P hk₀
  have hlow : ∀ T, value P k₀ - 2 * e T ≤ welfare f u β δ (x T) := fun T => by
    have h1 := abs_le.1 (turnpike_tail_bound P hk₀ hM hopt.1 T)
    have h2 := abs_le.1 (turnpike_tail_bound P hk₀ hM (hx T).1 T)
    have h3 := (hx T).2 kopt hopt.1
    rw [value_eq P hk₀]
    simp only [e] at h1 h2 ⊢
    linarith [h1.2, h2.1]
  have hup : ∀ T, welfare f u β δ (x T) ≤ value P k₀ := fun T =>
    welfare_le_value P hk₀ (hx T).1
  have hlim : Tendsto (fun T => value P k₀ - 2 * e T) atTop (𝓝 (value P k₀)) := by
    have := (he.const_mul 2).const_sub (value P k₀)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

/-- **The turnpike property (Acemoglu, MS p. 249).** As the horizon `T → ∞`, the optimal plan of
the horizon-`T` economy converges, date by date, to the infinite-horizon optimum. -/
theorem turnpike_tendsto (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {x : ℕ → ℕ → ℝ} (hx : ∀ T, IsTurnpikeOptimal f u β δ k₀ T (x T)) (t : ℕ) :
    Tendsto (fun T => x T t) atTop (𝓝 (optimalPath P hk₀ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hfreq : ∃ᶠ T in atTop, ε ≤ dist (x T t) (optimalPath P hk₀ t) :=
    frequently_atTop.2 hcon
  obtain ⟨ψ, hψ, hψε⟩ := extraction_of_frequently_atTop hfreq
  have hS := isCompact_feasibleSet P hk₀
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := fun n => x (ψ n)) fun n => (hx (ψ n)).1
  -- the limit is optimal
  have hw1 : Tendsto (fun n => welfare f u β δ (x (ψ (φ n)))) atTop (𝓝 (welfare f u β δ a)) :=
    ((continuousOn_welfare P hk₀) a ha).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hx (ψ (φ n))).1⟩)
  have hw2 : Tendsto (fun n => welfare f u β δ (x (ψ (φ n)))) atTop (𝓝 (value P k₀)) :=
    (turnpike_welfare_tendsto P hk₀ hx).comp ((hψ.comp hφ).tendsto_atTop)
  have hwa : welfare f u β δ a = value P k₀ := tendsto_nhds_unique hw1 hw2
  have haopt : a = optimalPath P hk₀ := optimal_unique P hk₀ ha fun k' hk' => by
    rw [hwa]; exact welfare_le_value P hk₀ hk'
  -- but the subsequence stays `ε` away at date `t`
  have hcoord : Tendsto (fun n => x (ψ (φ n)) t) atTop (𝓝 (a t)) :=
    ((continuous_apply t).tendsto a).comp hlim
  rw [haopt] at hcoord
  have hev := (Metric.tendsto_atTop.1 hcoord) ε hε
  obtain ⟨N, hN⟩ := hev
  exact absurd (hψε (φ N)) (not_le.2 (hN N le_rfl))

/-- **Acemoglu, Exercise 6.17, MS p. 258.** Let `k^T` be optimal for the horizon-`T` economy,
`k(0) > 0`. For every `ε > 0` there are a date `t₀` and a horizon `T₀` such that
`|k^T(t₀) − k*| < ε` for all `T ≥ T₀` (in particular there are `T` and `t₀ < T` with
`|k^T(t₀) − k*| < ε`), and `k^T(T) = 0` for every `T ≥ 1`. (The shape of Figure 6.1 for small
`k(0)` is pictorial and not formalised.) -/
theorem exercise_6_17 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {x : ℕ → ℕ → ℝ} (hx : ∀ T, IsTurnpikeOptimal f u β δ k₀ T (x T)) :
    (∀ ε > 0, ∃ t₀ T₀, ∀ T ≥ T₀, t₀ < T ∧ |x T t₀ - steady P| < ε) ∧
    (∀ T, 1 ≤ T → x T T = 0) := by
  refine ⟨fun ε hε => ?_, fun T hT => turnpike_terminal_zero P hk₀.le hT (hx T)⟩
  have hopt := isOptimal_optimalPath P hk₀.le
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.1 (hopt.tendsto P hk₀)) (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 (turnpike_tendsto P hk₀.le hx t₀)) (ε / 2)
    (half_pos hε)
  refine ⟨t₀, max T₀ (t₀ + 1), fun T hT => ⟨by omega, ?_⟩⟩
  have h1 := ht₀ t₀ le_rfl
  have h2 := hT₀ T (le_of_max_le_left hT)
  rw [Real.dist_eq] at h1 h2
  calc |x T t₀ - steady P| ≤ |x T t₀ - optimalPath P hk₀.le t₀| +
      |optimalPath P hk₀.le t₀ - steady P| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

end Turnpike

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Competitive equilibrium growth in discrete time (Acemoglu §6.7)

Households own the capital stock and rent it to competitive firms. With capital `k(t) > 0` the
rental rate is `R(t) = f'(k(t))`, the wage is `w(t) = f(k(t)) − k(t)f'(k(t))`, and a unit of
assets held at `t` returns `ρ(t) = f'(k(t)) + 1 − δ` (the book's `1 + r(t+1)`, (6.39)). The
household budget (6.40) is `a(t+1) = ρ(t)a(t) + w(t) − c(t)`, with `a(t) ≥ 0` and `c(t) ≥ 0` (a
no-borrowing constraint in place of the no-Ponzi condition the text postpones). Household
optimality is taken in the catching-up sense (no feasible plan is eventually ahead by any
`ε > 0`); market clearing is `a = k`.

* `definition_6_3`: competitive equilibrium.
* `equation_6_40_clearing`: with these prices the household budget is the resource constraint.
* `competitiveEquilibrium_isOptimal` (first welfare theorem): a competitive equilibrium path is
  the optimal growth path.
* `optimal_isCompetitiveEquilibrium` (second welfare theorem): the optimal path, with these
  prices, is a competitive equilibrium (household optimality via concavity, the Euler equation
  and the transversality condition).
* `exercise_6_20`: the competitive equilibrium from `k(0)` exists, is unique and equals the
  optimal growth path.
* `equation_6_42`: the equilibrium Euler equation `u'(c(t)) = β[f'(k(t+1)) + 1 − δ]u'(c(t+1))`,
  identical to (6.37); `equation_6_41_steady`: in a steady state `β[f'(k*) + 1 − δ] = 1`.
* `equation_6_39_printed_false`: substituting (6.39) as printed into (6.41) gives
  `u'(c(t)) = β[f'(k(t)) + 1 − δ]u'(c(t+1))`, which fails along every non-stationary equilibrium
  path: the return relevant at `t + 1` is `f'(k(t+1)) + 1 − δ`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology
open RamseyCassKoopmans.DiscreteTime

section CompetitiveEquilibrium

variable {f u : ℝ → ℝ} {β δ : ℝ}

/-- The gross return `ρ(t) = f'(k(t)) + 1 − δ` on assets held at `t` ((6.39)). -/
noncomputable def ceReturn (f : ℝ → ℝ) (δ : ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  deriv f (k t) + (1 - δ)

/-- The competitive wage `w(t) = f(k(t)) − k(t)f'(k(t))`. -/
noncomputable def ceWage (f : ℝ → ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  f (k t) - k t * deriv f (k t)

/-- Household consumption implied by the budget (6.40): `c(t) = ρ(t)a(t) + w(t) − a(t+1)`. -/
def ceConsumption (ρ w a : ℕ → ℝ) (t : ℕ) : ℝ := ρ t * a t + w t - a (t + 1)

/-- A feasible household plan: `a(0) = a₀`, `a(t+1) ≥ 0`, `c(t) ≥ 0`. -/
def ceFeasible (ρ w : ℕ → ℝ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  a 0 = a₀ ∧ ∀ t, 0 ≤ a (t + 1) ∧ 0 ≤ ceConsumption ρ w a t

/-- Household optimality given prices (catching-up sense). -/
def IsHouseholdOptimal (u : ℝ → ℝ) (β : ℝ) (ρ w : ℕ → ℝ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  ceFeasible ρ w a₀ a ∧ ∀ a', ceFeasible ρ w a₀ a' → ∀ ε > 0, ∀ᶠ T in atTop,
    ∑ t ∈ Finset.range T, β ^ t * u (ceConsumption ρ w a' t) ≤
      ∑ t ∈ Finset.range T, β ^ t * u (ceConsumption ρ w a t) + ε

/-- **Acemoglu, Definition 6.3, MS p. 251: competitive equilibrium.** A positive capital path `k`
from `k(0)` such that, at the prices `R(t) = f'(k(t))`, `w(t) = f(k(t)) − k(t)f'(k(t))`, the
representative household's optimal asset plan is `a = k` (market clearing). Consumption is then
`C(t) = ρ(t)k(t) + w(t) − k(t+1)`. -/
def definition_6_3 (f u : ℝ → ℝ) (β δ k₀ : ℝ) (k : ℕ → ℝ) : Prop :=
  (∀ t, 0 < k t) ∧ IsHouseholdOptimal u β (ceReturn f δ k) (ceWage f k) k₀ k

/-- **Acemoglu, (6.39)–(6.40), MS p. 251: market clearing.** With competitive prices and `a = k`
the household budget is the resource constraint (6.34): `ρ(t)k(t) + w(t) = f(k(t)) + (1 − δ)k(t)`.
-/
theorem equation_6_40_clearing (k : ℕ → ℝ) (t : ℕ) :
    ceConsumption (ceReturn f δ k) (ceWage f k) k t = consumption f δ k t := by
  simp only [ceConsumption, ceReturn, ceWage, consumption, resources]
  ring

/-- With competitive prices at `k`, every alternative household plan buys at least the planner's
consumption along it: `ρ(t)a(t) + w(t) ≥ f(a(t)) + (1 − δ)a(t)` (concavity of `f`). -/
theorem ce_resources_le (P : Primitives f u β δ) {k : ℕ → ℝ} (hk : ∀ t, 0 < k t) {a : ℕ → ℝ}
    (t : ℕ) (ha : 0 ≤ a t) :
    resources f δ (a t) ≤ ceReturn f δ k t * a t + ceWage f k t := by
  have h := DPExtensions.EulerTransversality.concave_tangent
    (optimalGrowthModel P).f_concave (mem_Ici.2 (hk t).le) (mem_Ici.2 ha)
    (hasDerivAt_resources P (hk t))
  simp only [optimalGrowthModel] at h
  simp only [ceReturn, ceWage]
  simp only [resources] at h ⊢
  nlinarith

/-- **The first welfare theorem (Acemoglu, MS pp. 250–252).** A competitive equilibrium path is
optimal for the planner, hence it is the optimal growth path. -/
theorem competitiveEquilibrium_isOptimal (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {k : ℕ → ℝ} (hce : definition_6_3 f u β δ k₀ k) :
    IsOptimal f u β δ k₀ k ∧ k = optimalPath P hk₀.le := by
  obtain ⟨hpos, ⟨h0, hfe⟩, hopt⟩ := hce
  have hfeas : Feasible f δ k₀ k := by
    refine ⟨h0, fun t => ⟨(hfe t).1, ?_⟩⟩
    have := (hfe t).2
    rw [equation_6_40_clearing] at this
    simp only [consumption] at this
    linarith
  have hIO : IsOptimal f u β δ k₀ k := by
    refine optimalGrowth_isOptimal_of_catchingUp P hk₀.le hfeas fun x hx ε hε => ?_
    have hx' : Feasible f δ k₀ x := ⟨by rw [hx.1, hfeas.1], fun t => ⟨(hx.2 t).2.1, (hx.2 t).2.2⟩⟩
    have hxh : ceFeasible (ceReturn f δ k) (ceWage f k) k₀ x := by
      refine ⟨hx'.1, fun t => ⟨(hx'.2 t).1, ?_⟩⟩
      have := ce_resources_le P hpos t (hx'.nonneg hk₀.le t)
      have := (hx'.2 t).2
      simp only [ceConsumption]
      linarith
    filter_upwards [hopt x hxh ε hε] with T hT
    simp only [DPExtensions.EulerTransversality.partialValue,
      DPExtensions.EulerTransversality.GrowthModel.F, optimalGrowthModel]
    have hk_eq : ∀ t, ceConsumption (ceReturn f δ k) (ceWage f k) k t =
        resources f δ (k t) - k (t + 1) := fun t => equation_6_40_clearing k t
    simp only [hk_eq] at hT
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) hT
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos P.β_pos t).le
    have h1 := ce_resources_le P hpos t (hx'.nonneg hk₀.le t)
    have h2 := (hx'.2 t).2
    refine P.u_strictMono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 ?_) ?_
    · simp only [ceConsumption]; linarith
    · simp only [ceConsumption]; linarith
  exact ⟨hIO, optimal_unique P hk₀.le hIO.1 hIO.2⟩

/-- The household's finite-horizon bound along the optimal path: for every feasible household
plan `a`, `Σ_{t<T} βᵗ[u(c_a(t)) − u(c(t))] ≤ −βᵀu'(c(T))ρ(T)(a(T) − k(T))`. -/
theorem ce_household_bound (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β δ k₀ k) {a : ℕ → ℝ}
    (ha : ceFeasible (ceReturn f δ k) (ceWage f k) k₀ a) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * u (ceConsumption (ceReturn f δ k) (ceWage f k) a t) ≤
      ∑ t ∈ Finset.range T, β ^ t * u (consumption f δ k t) -
        β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * (a T - k T)) := by
  induction T with
  | zero => simp [ha.1, hk.1.1]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hint := hk.interior P hk₀ T
    have htan := DPExtensions.EulerTransversality.concave_tangent P.u_conc.concaveOn
      (mem_Ici.2 hint.2.2.le) (mem_Ici.2 (ha.2 T).2) (P.u_diff _ hint.2.2).hasDerivAt
    have heul := hk.euler P hk₀ T
    have hcT : ceConsumption (ceReturn f δ k) (ceWage f k) a T - consumption f δ k T =
        ceReturn f δ k T * (a T - k T) - (a (T + 1) - k (T + 1)) := by
      rw [← equation_6_40_clearing k T]
      simp only [ceConsumption]
      ring
    rw [hcT] at htan
    have hb := pow_pos P.β_pos T
    have key := mul_le_mul_of_nonneg_left htan hb.le
    have hρ : ceReturn f δ k (T + 1) = deriv f (k (T + 1)) + (1 - δ) := rfl
    rw [hρ, pow_succ]
    have e : β ^ T * (deriv u (consumption f δ k T) * (a (T + 1) - k (T + 1))) =
        β ^ T * β * (deriv u (consumption f δ k (T + 1)) * (deriv f (k (T + 1)) + (1 - δ)) *
          (a (T + 1) - k (T + 1))) := by
      rw [heul]; ring
    have e2 : β ^ T * (u (consumption f δ k T) + deriv u (consumption f δ k T) *
        (ceReturn f δ k T * (a T - k T) - (a (T + 1) - k (T + 1)))) =
        β ^ T * u (consumption f δ k T) +
          β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * (a T - k T)) -
          β ^ T * (deriv u (consumption f δ k T) * (a (T + 1) - k (T + 1))) := by ring
    linarith [key, ih, e, e2]

/-- **The second welfare theorem (Acemoglu, MS pp. 250–252).** The optimal growth path from
`k(0) > 0`, with competitive prices, is a competitive equilibrium. -/
theorem optimal_isCompetitiveEquilibrium (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {k : ℕ → ℝ} (hk : IsOptimal f u β δ k₀ k) : definition_6_3 f u β δ k₀ k := by
  have hpos : ∀ t, 0 < k t := fun t => (hk.interior P hk₀ t).1
  refine ⟨hpos, ⟨hk.1.1, fun t => ⟨(hk.1.2 t).1, ?_⟩⟩, fun a ha ε hε => ?_⟩
  · rw [equation_6_40_clearing]; exact (hk.interior P hk₀ t).2.2.le
  have htvc := optimalGrowth_tvc P hk₀ hk
  filter_upwards [htvc.eventually (gt_mem_nhds hε)] with T hT
  have hb := ce_household_bound P hk₀ hk ha T
  have hsame : ∀ t, ceConsumption (ceReturn f δ k) (ceWage f k) k t = consumption f δ k t :=
    fun t => equation_6_40_clearing k t
  simp only [hsame]
  have haT : 0 ≤ a T := by
    rcases T with _ | T
    · rw [ha.1]; exact hk₀.le
    · exact (ha.2 T).1
  have hint := hk.interior P hk₀ T
  have hup := P.u_prime_pos _ hint.2.2
  have hρ : 0 < ceReturn f δ k T := by
    have := P.f_prime_pos _ (hpos T); simp only [ceReturn]; linarith [P.δ_le_one]
  have hβT := pow_pos P.β_pos T
  have h1 : 0 ≤ β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * a T) := by
    positivity
  have e : β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * (a T - k T)) =
      β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * a T) -
        β ^ T * (deriv u (consumption f δ k T) * (deriv f (k T) + (1 - δ)) * k T) := by
    simp only [ceReturn]; ring
  rw [e] at hb
  linarith

/-- **Acemoglu, Exercise 6.20, MS p. 258.** From `k(0) > 0` the competitive equilibrium exists and
is unique, and its capital path is the optimal growth path (the solution of (6.37), equivalently
(6.42)). -/
theorem exercise_6_20 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    definition_6_3 f u β δ k₀ (optimalPath P hk₀.le) ∧
    ∀ k, definition_6_3 f u β δ k₀ k ↔ k = optimalPath P hk₀.le := by
  have hopt := isOptimal_optimalPath P hk₀.le
  refine ⟨optimal_isCompetitiveEquilibrium P hk₀ hopt, fun k => ⟨fun h =>
    (competitiveEquilibrium_isOptimal P hk₀ h).2, fun h => ?_⟩⟩
  rw [h]
  exact optimal_isCompetitiveEquilibrium P hk₀ hopt

/-- **Acemoglu, (6.41)–(6.42), MS p. 252.** Along a competitive equilibrium the consumption
Euler equation holds with the return on capital held at `t + 1`:
`u'(c(t)) = β[f'(k(t+1)) + 1 − δ]u'(c(t+1))`, identical to (6.37). -/
theorem equation_6_42 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hce : definition_6_3 f u β δ k₀ k) (t : ℕ) :
    deriv u (consumption f δ k t) =
      β * ceReturn f δ k (t + 1) * deriv u (consumption f δ k (t + 1)) :=
  equation_6_37 P hk₀ (competitiveEquilibrium_isOptimal P hk₀ hce).1 t

/-- **Acemoglu, MS p. 251.** If consumption is constant between `t` and `t + 1` (a steady state),
the Euler equation gives `β[f'(k(t+1)) + 1 − δ] = 1`. -/
theorem equation_6_41_steady (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hce : definition_6_3 f u β δ k₀ k) {t : ℕ}
    (hc : consumption f δ k t = consumption f δ k (t + 1)) :
    β * ceReturn f δ k (t + 1) = 1 := by
  have h := equation_6_42 P hk₀ hce t
  have hint := (competitiveEquilibrium_isOptimal P hk₀ hce).1.interior P hk₀ (t + 1)
  have hup := P.u_prime_pos _ hint.2.2
  rw [hc] at h
  have : (β * ceReturn f δ k (t + 1) - 1) * deriv u (consumption f δ k (t + 1)) = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- **Acemoglu, (6.39) with (6.41), MS pp. 251–252, as printed.** Substituting
`1 + r(t+1) = f'(k(t)) + 1 − δ` into `u'(c(t)) = (1 + r(t+1))βu'(c(t+1))` gives
`u'(c(t)) = β[f'(k(t)) + 1 − δ]u'(c(t+1))`, not (6.42). This fails along every competitive
equilibrium starting below (or above) `k*`, already at `t = 0`; the text's claim that the
substitution yields (6.42) is a timing slip (the return on assets carried into `t + 1` is
`f'(k(t+1)) + 1 − δ`). Non-vacuous by `optimalGrowth_sqrt_primitives` and `exercise_6_20`. -/
theorem equation_6_39_printed_false (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hne : k₀ ≠ steady P) {k : ℕ → ℝ} (hce : definition_6_3 f u β δ k₀ k) :
    ¬ ∀ t, deriv u (consumption f δ k t) =
      β * (deriv f (k t) + (1 - δ)) * deriv u (consumption f δ k (t + 1)) := by
  intro hprint
  have hIO := (competitiveEquilibrium_isOptimal P hk₀ hce).1
  have h1 := equation_6_42 P hk₀ hce 0
  have h2 := hprint 0
  have hint := hIO.interior P hk₀ 1
  have hup := P.u_prime_pos _ hint.2.2
  have hβ := P.β_pos
  have hf : deriv f (k 0) = deriv f (k 1) := by
    simp only [ceReturn] at h1
    have : β * (deriv f (k 0) - deriv f (k 1)) * deriv u (consumption f δ k 1) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · linarith
    · linarith
  have hanti := RamseyCassKoopmans.production_deriv_strictAnti f P.f_conc P.f_diff
  have hk01 : k 0 ≠ k 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hIO.dynamics_below P hk₀ h).1 (show 0 < 1 from one_pos)).ne
    · exact ((hIO.dynamics_above P hk₀ h).1 (show 0 < 1 from one_pos)).ne'
  have hp0 : k 0 ∈ Ioi (0 : ℝ) := (hIO.interior P hk₀ 0).1
  have hp1 : k 1 ∈ Ioi (0 : ℝ) := (hIO.interior P hk₀ 1).1
  rcases lt_or_gt_of_ne hk01 with h | h
  · exact (hanti hp0 hp1 h).ne' hf
  · exact (hanti hp1 hp0 h).ne hf

end CompetitiveEquilibrium

end Acemoglu.DynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercises 6.8 and 6.14 (Acemoglu)

* Exercise 6.8 (quadratic utility `u(c) = c − ac²/2`, linear technology `k(t+1) = Ak(t) − c(t)`,
  `k(t) ∈ [0, k̄]`):
  `exercise_6_8_printed_false` (the condition `a < k̄⁻¹` does not make utility increasing on the
  feasible consumption range `[0, Ak̄]`), `exercise_6_8_increasing` (`a < (Ak̄)⁻¹` does),
  `exercise_6_8_3_euler` (the linear policy `c = (A − λ)k + (λ − 1)/(a(A − 1))`,
  `λ = (βA)⁻¹`, solves the Euler equation identically) and `exercise_6_8_3` (for `βA = 1` the
  policy `c = (A − 1)k` with `V(k) = u((A − 1)k)/(1 − β)` is optimal, by Euler + transversality).
* Exercise 6.14 (undiscounted cake eating, `k(t+1) = k(t) − c(t)`):
  `exercise_6_14` (with `u(0) = 0`, every plan of finite value is strictly improved upon by
  splitting one positive consumption into two halves, so no optimum exists) and
  `exercise_6_14_printed_false` (without `u(0) = 0`: for the strictly increasing, strictly concave,
  bounded `u(c) = 2 − e^{−c}` every plan has value `+∞`).
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology

section Exercise68

/-- **Acemoglu, Exercise 6.8, MS p. 255, as printed: "`a < k̄⁻¹`, so that the utility function is
always increasing in consumption".** With `A = 2`, `k̄ = 1` and `a = 3/4 < k̄⁻¹`, consumption
`c = Ak̄ = 2` is feasible but `u'(c) = 1 − ac = −1/2 < 0`. -/
theorem exercise_6_8_printed_false :
    ¬ ∀ A kbar a : ℝ, 1 < A → 0 < kbar → 0 < a → a < kbar⁻¹ →
      ∀ c ∈ Icc 0 (A * kbar), 0 ≤ 1 - a * c := by
  intro h
  have := h 2 1 (3 / 4) (by norm_num) one_pos (by norm_num) (by norm_num) 2 ⟨by norm_num, by
    norm_num⟩
  norm_num at this

/-- **Exercise 6.8, corrected:** if `a < (Ak̄)⁻¹` then `u'(c) = 1 − ac > 0` on `[0, Ak̄]`. -/
theorem exercise_6_8_increasing {A kbar a : ℝ} (hA : 0 < A) (hk : 0 < kbar) (ha : 0 ≤ a)
    (hlt : a < (A * kbar)⁻¹) : ∀ c ∈ Icc 0 (A * kbar), 0 < 1 - a * c := by
  intro c hc
  have hAk : 0 < A * kbar := mul_pos hA hk
  have h1 : a * (A * kbar) < 1 := by
    have := mul_lt_mul_of_pos_right hlt hAk
    rwa [inv_mul_cancel₀ hAk.ne'] at this
  nlinarith [hc.1, hc.2]

/-- **Acemoglu, Exercise 6.8(3), MS p. 255: the linear policy solves the Euler equation.** With
`u'(c) = 1 − ac`, `A ≠ 1`, `λ = (βA)⁻¹` and `π(k) = (A − λ)k + (λ − 1)/(a(A − 1))`, next capital is
`k′ = Ak − π(k)` and `u'(π(k)) = βA u'(π(k′))` for every `k`. -/
theorem exercise_6_8_3_euler {a A β : ℝ} (ha : a ≠ 0) (hA : A ≠ 1) (hβ : β ≠ 0) (hA0 : A ≠ 0)
    (k : ℝ) :
    let lam := (β * A)⁻¹
    let pol : ℝ → ℝ := fun k => (A - lam) * k + (lam - 1) / (a * (A - 1))
    1 - a * pol k = β * A * (1 - a * pol (A * k - pol k)) := by
  intro lam pol
  have hA1 : A - 1 ≠ 0 := sub_ne_zero.2 hA
  simp only [pol, lam]
  field_simp
  ring

/-- **Acemoglu, Exercise 6.8(3), MS p. 255, the case `βA = 1`.** Let `A > 1`, `βA = 1`,
`0 ≤ a < (Ak̄)⁻¹` and `k(0) ∈ [0, k̄]`. The plan `k(t) = k(0)`, `c(t) = (A − 1)k(0)` is feasible,
its value is `V(k(0)) = u((A − 1)k(0))/(1 − β)`, and no feasible plan (`0 ≤ k(t+1) ≤ k̄`,
`0 ≤ c(t) = Ak(t) − k(t+1)`) is eventually ahead of it: the Euler equation
`u'(c(t)) = βAu'(c(t+1))` and the transversality condition hold. -/
theorem exercise_6_8_3 {a A β kbar k₀ : ℝ} (hA : 1 < A) (hβA : β * A = 1) (ha : 0 ≤ a)
    (hlt : a * (A * kbar) < 1) (hk₀ : k₀ ∈ Icc 0 kbar) :
    let u : ℝ → ℝ := fun c => c - a * c ^ 2 / 2
    let G : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ kbar ∧ 0 ≤ p.2 ∧ p.2 ≤ kbar ∧ p.2 ≤ A * p.1}
    let F : ℝ → ℝ → ℝ := fun k k' => u (A * k - k')
    (∀ t : ℕ, ((fun _ : ℕ => k₀) t, (fun _ : ℕ => k₀) (t + 1)) ∈ G) ∧
    HasSum (fun t : ℕ => β ^ t * F k₀ k₀) (u ((A - 1) * k₀) / (1 - β)) ∧
    DPExtensions.EulerTransversality.CatchingUp G F β (fun _ => k₀) := by
  intro u G F
  have hβ : 0 < β := by
    by_contra h; push Not at h; nlinarith
  have hβ1 : β < 1 := by nlinarith
  have hk0 := hk₀.1
  have hkb := hk₀.2
  have hfeas : ∀ t : ℕ, ((fun _ : ℕ => k₀) t, (fun _ : ℕ => k₀) (t + 1)) ∈ G := fun _ =>
    ⟨hk0, hkb, hk0, hkb, by nlinarith⟩
  set cs := (A - 1) * k₀
  set du := 1 - a * cs
  have hdu : 0 ≤ du := by
    have : cs ≤ A * kbar := by simp only [cs]; nlinarith
    simp only [du]; nlinarith
  have hFs : F k₀ k₀ = u cs := by simp only [F, cs]; ring_nf
  refine ⟨hfeas, ?_, ?_⟩
  · rw [hFs]
    have := (hasSum_geometric_of_lt_one hβ.le hβ1).mul_right (u cs)
    convert this using 1
    field_simp
  -- Euler + transversality
  refine (DPExtensions.EulerTransversality.euler_tvc_sufficient (G := G) (F := F) hβ.le
    (xs := fun _ => k₀) (p := fun _ => (du * A) • LinearMap.id)
    (q := fun _ => (-du) • LinearMap.id) (fun t x y _ => ?_) (fun t v => ?_)
    (fun x hx t => ?_) ?_).1
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, F, u, du, cs]
    nlinarith [sq_nonneg (A * x - y - (A - 1) * k₀)]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have : β * (du * A * v) = du * v := by rw [show β * (du * A * v) = (β * A) * du * v by ring,
      hβA, one_mul]
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have : 0 ≤ x t := by
      rcases t with _ | t
      · rw [hx.1]; exact hk0
      · exact (hx.2 t).2.2.1
    have hA0 : 0 ≤ A := by linarith
    positivity
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (du * A * k₀)
    rw [zero_mul] at this
    exact this

end Exercise68

section Exercise614

/-- A feasible plan of the cake-eating problem: consumption `c(t) ≥ 0` with
`k(t) = k(0) − Σ_{s<t} c(s) ≥ 0` for every `t`. -/
def CakeFeasible (k₀ : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ c t) ∧ ∀ T, ∑ t ∈ Finset.range T, c t ≤ k₀

/-- **Acemoglu, Exercise 6.14, MS p. 257 (with the missing hypothesis `u(0) = 0`).** In the
undiscounted cake-eating problem with `u` strictly increasing and strictly concave on
`[0, ∞)`, `u(0) = 0` and `k(0) > 0`, every feasible plan with finite value `Σ u(c(t))` is
strictly beaten by another feasible plan of finite value, so no optimal plan exists. (Splitting
a positive consumption into two halves on consecutive dates gains `2u(c/2) − u(c) > 0` and,
without discounting, delaying the rest costs nothing.) -/
theorem exercise_6_14 {u : ℝ → ℝ} (hmono : StrictMonoOn u (Ici 0))
    (hconc : StrictConcaveOn ℝ (Ici 0) u) (hu0 : u 0 = 0) {k₀ : ℝ} (hk₀ : 0 < k₀) {c : ℕ → ℝ}
    (hc : CakeFeasible k₀ c) {S : ℝ} (hS : HasSum (fun t => u (c t)) S) :
    ∃ c' S', CakeFeasible k₀ c' ∧ HasSum (fun t => u (c' t)) S' ∧ S < S' := by
  by_cases hall : ∀ t, c t = 0
  · -- eat the whole cake at once
    refine ⟨fun t => if t = 0 then k₀ else 0, u k₀, ⟨fun t => ?_, fun T => ?_⟩, ?_, ?_⟩
    · change 0 ≤ (if t = 0 then k₀ else 0)
      split_ifs <;> linarith
    · rcases T with _ | T
      · simp only [Finset.range_zero, Finset.sum_empty]; linarith
      · rw [Finset.sum_range_succ']
        simp
    · have : HasSum (fun t => u (if t = 0 then k₀ else 0)) (u (if 0 = 0 then k₀ else 0)) :=
        hasSum_single 0 fun t ht => by simp [ht, hu0]
      simpa using this
    · have hz : (fun t => u (c t)) = fun _ => 0 := by funext t; rw [hall t, hu0]
      rw [hz] at hS
      rw [hS.unique hasSum_zero]
      have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hk₀.le) hk₀
      rwa [hu0] at this
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    have hct : 0 < c t := lt_of_le_of_ne (hc.1 t) (Ne.symm ht)
    -- a later date with smaller consumption
    have hsum : Summable c := summable_of_sum_range_le hc.1 hc.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hct))
    set s := max N (t + 1)
    have hts : t < s := lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)
    have hcs : c s < c t := hN s (le_max_left _ _)
    set m := (c t + c s) / 2
    set c' := Function.update (Function.update c t m) s m
    have hc't : c' t = m := by
      simp only [c', Function.update_of_ne hts.ne, Function.update_self]
    have hc's : c' s = m := by simp only [c', Function.update_self]
    have hc'o : ∀ i, i ≠ t → i ≠ s → c' i = c i := fun i h1 h2 => by
      simp only [c', Function.update_of_ne h2, Function.update_of_ne h1]
    have hm0 : 0 ≤ m := by have := hc.1 s; simp only [m]; linarith
    have hpart : ∀ T, ∑ i ∈ Finset.range T, c' i = ∑ i ∈ Finset.range T, c i +
        ((if t < T then m - c t else 0) + (if s < T then m - c s else 0)) := by
      intro T
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        by_cases h1 : T = t
        · rw [h1, hc't]
          simp only [lt_irrefl, ↓reduceIte, show ¬ s < t by omega, show t < t + 1 by omega,
            show ¬ s < t + 1 by omega]
          ring
        by_cases h2 : T = s
        · rw [h2, hc's]
          simp only [lt_irrefl, ↓reduceIte, hts, show t < s + 1 by omega,
            show s < s + 1 by omega]
          ring
        rw [hc'o T h1 h2]
        have e1 : (t < T + 1) ↔ (t < T) := by omega
        have e2 : (s < T + 1) ↔ (s < T) := by omega
        simp only [e1, e2]
        ring
    have hfeas : CakeFeasible k₀ c' := by
      refine ⟨fun i => ?_, fun T => ?_⟩
      · by_cases h1 : i = t
        · rw [h1, hc't]; exact hm0
        by_cases h2 : i = s
        · rw [h2, hc's]; exact hm0
        rw [hc'o i h1 h2]; exact hc.1 i
      · rw [hpart T]
        have := hc.2 T
        have hneg : (if t < T then m - c t else 0) + (if s < T then m - c s else 0) ≤ 0 := by
          have hm : m = (c t + c s) / 2 := rfl
          split_ifs <;> linarith
        linarith
    have hval : HasSum (fun i => u (c' i)) (u m - u (c s) + (u m - u (c t) + S)) := by
      have h1 := hS.update t (u m)
      have h2 := h1.update s (u m)
      have e : (fun i => u (c' i)) = Function.update (Function.update (fun i => u (c i)) t (u m))
          s (u m) := by
        funext i
        by_cases h1 : i = t
        · subst h1; rw [hc't, Function.update_of_ne hts.ne, Function.update_self]
        by_cases h2 : i = s
        · subst h2; rw [hc's, Function.update_self]
        rw [hc'o i h1 h2, Function.update_of_ne h2, Function.update_of_ne h1]
      rw [e]
      convert h2 using 2
      rw [Function.update_of_ne hts.ne']
    refine ⟨c', _, hfeas, hval, ?_⟩
    have hcs0 := hc.1 s
    have := hconc.2 (mem_Ici.2 hcs0) (mem_Ici.2 hct.le) hcs.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * c s + 1 / 2 * c t = m by simp only [m]; ring] at this
    linarith

/-- **Acemoglu, Exercise 6.14, MS p. 257, as printed (without `u(0) = 0`).** For
`u(c) = 2 − e^{−c}`, which is strictly increasing, strictly concave and bounded on `[0, ∞)`, every
feasible plan has partial values `Σ_{t<T} u(c(t)) ≥ T → ∞`: every plan attains the supremum
`+∞`, so "no optimal solution" fails. -/
theorem exercise_6_14_printed_false :
    let u : ℝ → ℝ := fun c => 2 - Real.exp (-c)
    StrictMonoOn u (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) u ∧ (∀ c, 0 ≤ c → 1 ≤ u c ∧ u c ≤ 2) ∧
    ∀ k₀ : ℝ, ∀ c, CakeFeasible k₀ c →
      Tendsto (fun T => ∑ t ∈ Finset.range T, u (c t)) atTop atTop := by
  intro u
  have hb : ∀ c, 0 ≤ c → 1 ≤ u c ∧ u c ≤ 2 := fun c hc => by
    have h1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-c)
    exact ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  refine ⟨fun x _ y _ hxy => ?_, ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb' hab => ?_⟩, hb,
    fun k₀ c hc => ?_⟩
  · simp only [u]
    have := Real.exp_lt_exp.2 (show -y < -x by linarith)
    linarith
  · have h := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y))
      (fun h => hxy (neg_injective h)) ha hb' hab
    simp only [smul_eq_mul, u] at h ⊢
    rw [show a * -x + b * -y = -(a * x + b * y) by ring] at h
    nlinarith
  · refine tendsto_atTop_mono (fun T => ?_) tendsto_natCast_atTop_atTop
    calc (T : ℝ) = ∑ t ∈ Finset.range T, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range T, u (c t) := Finset.sum_le_sum fun t _ => (hb _ (hc.1 t)).1

end Exercise614

end Acemoglu.DynamicProgramming

set_option linter.style.longLine false
#print axioms Acemoglu.DynamicProgramming.seqProblem_Phi
#print axioms Acemoglu.DynamicProgramming.seqProblem_Vstar
#print axioms Acemoglu.DynamicProgramming.seqProblem_IsOptimalPlan
#print axioms Acemoglu.DynamicProgramming.seqProblem_ProblemA2
#print axioms Acemoglu.DynamicProgramming.assumption_6_1
#print axioms Acemoglu.DynamicProgramming.assumption_6_1.mk
#print axioms Acemoglu.DynamicProgramming.assumption_6_1.nonempty
#print axioms Acemoglu.DynamicProgramming.assumption_6_1.finite_limit
#print axioms Acemoglu.DynamicProgramming.seqProblem_assumption41
#print axioms Acemoglu.DynamicProgramming.seqProblem_assumption42
#print axioms Acemoglu.DynamicProgramming.seqProblem_Ubar
#print axioms Acemoglu.DynamicProgramming.seqProblem_tendsto_Ubar
#print axioms Acemoglu.DynamicProgramming.seqProblem_total_eq
#print axioms Acemoglu.DynamicProgramming.lemma_6_1
#print axioms Acemoglu.DynamicProgramming.lemma_6_1_ereal
#print axioms Acemoglu.DynamicProgramming.equation_6_9_6_10
#print axioms Acemoglu.DynamicProgramming.equation_6_11_6_12
#print axioms Acemoglu.DynamicProgramming.theorem_6_1
#print axioms Acemoglu.DynamicProgramming.theorem_6_2_i
#print axioms Acemoglu.DynamicProgramming.equation_6_13
#print axioms Acemoglu.DynamicProgramming.theorem_6_2_ii
#print axioms Acemoglu.DynamicProgramming.theorem_6_2_ii_of_bounded
#print axioms Acemoglu.DynamicProgramming.seqProblem_save_assumption_6_1
#print axioms Acemoglu.DynamicProgramming.theorem_6_2_printed_false
#print axioms Acemoglu.DynamicProgramming.example_6_1_G
#print axioms Acemoglu.DynamicProgramming.example_6_1_U
#print axioms Acemoglu.DynamicProgramming.example_6_1
#print axioms Acemoglu.DynamicProgramming.definition_6_1
#print axioms Acemoglu.DynamicProgramming.definition_6_1_iff
#print axioms Acemoglu.DynamicProgramming.definition_6_2
#print axioms Acemoglu.DynamicProgramming.definition_6_2_iff
#print axioms Acemoglu.DynamicProgramming.example_6_2
#print axioms Acemoglu.DynamicProgramming.equation_6_5
#print axioms Acemoglu.DynamicProgramming.equation_6_6
#print axioms Acemoglu.DynamicProgramming.theorem_6_7
#print axioms Acemoglu.DynamicProgramming.theorem_6_7_rate
#print axioms Acemoglu.DynamicProgramming.theorem_6_7_printed_false
#print axioms Acemoglu.DynamicProgramming.theorem_6_8
#print axioms Acemoglu.DynamicProgramming.theorem_6_8_printed_false
#print axioms Acemoglu.DynamicProgramming.theorem_6_9
#print axioms Acemoglu.DynamicProgramming.theorem_6_9_continuous
#print axioms Acemoglu.DynamicProgramming.exercise_6_2
#print axioms Acemoglu.DynamicProgramming.exercise_6_3
#print axioms Acemoglu.DynamicProgramming.exercise_6_3_printed_false
#print axioms Acemoglu.DynamicProgramming.example_6_3
#print axioms Acemoglu.DynamicProgramming.exercise_6_4_1
#print axioms Acemoglu.DynamicProgramming.contraction_picard_iterate_pointwise
#print axioms Acemoglu.DynamicProgramming.exercise_6_4_3
#print axioms Acemoglu.DynamicProgramming.exercise_6_4_2
#print axioms Acemoglu.DynamicProgramming.exercise_6_4_4
#print axioms Acemoglu.DynamicProgramming.exercise_6_5_T
#print axioms Acemoglu.DynamicProgramming.exercise_6_5
#print axioms Acemoglu.DynamicProgramming.exercise_6_5_printed_false
#print axioms Acemoglu.DynamicProgramming.boundedDP_Uc
#print axioms Acemoglu.DynamicProgramming.assumption_6_2
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.mk
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.compact
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.nonempty
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.compact_valued
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.lhc
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.uhc
#print axioms Acemoglu.DynamicProgramming.assumption_6_2.cont
#print axioms Acemoglu.DynamicProgramming.assumption_6_3
#print axioms Acemoglu.DynamicProgramming.assumption_6_3.mk
#print axioms Acemoglu.DynamicProgramming.assumption_6_3.concave
#print axioms Acemoglu.DynamicProgramming.assumption_6_3.convex
#print axioms Acemoglu.DynamicProgramming.assumption_6_4
#print axioms Acemoglu.DynamicProgramming.assumption_6_4.mk
#print axioms Acemoglu.DynamicProgramming.assumption_6_4.strictMono
#print axioms Acemoglu.DynamicProgramming.assumption_6_4.mono
#print axioms Acemoglu.DynamicProgramming.boundedDP_XG
#print axioms Acemoglu.DynamicProgramming.boundedDP_liftU
#print axioms Acemoglu.DynamicProgramming.boundedDP_liftU_of_mem
#print axioms Acemoglu.DynamicProgramming.assumption_6_5
#print axioms Acemoglu.DynamicProgramming.boundedDP_DxU
#print axioms Acemoglu.DynamicProgramming.boundedDP_assumption43
#print axioms Acemoglu.DynamicProgramming.boundedDP_bound
#print axioms Acemoglu.DynamicProgramming.boundedDP_assumption44
#print axioms Acemoglu.DynamicProgramming.assumption_6_1_of_assumption_6_2
#print axioms Acemoglu.DynamicProgramming.boundedDP_T
#print axioms Acemoglu.DynamicProgramming.equation_6_15
#print axioms Acemoglu.DynamicProgramming.exercise_6_6
#print axioms Acemoglu.DynamicProgramming.section_6_4_concavity_step
#print axioms Acemoglu.DynamicProgramming.boundedDP_V
#print axioms Acemoglu.DynamicProgramming.boundedDP_V_fixed
#print axioms Acemoglu.DynamicProgramming.boundedDP_V_eq_vstar
#print axioms Acemoglu.DynamicProgramming.boundedDP_pi
#print axioms Acemoglu.DynamicProgramming.section_6_4_policy_correspondence
#print axioms Acemoglu.DynamicProgramming.theorem_6_3
#print axioms Acemoglu.DynamicProgramming.theorem_6_2_ii_of_assumption_6_2
#print axioms Acemoglu.DynamicProgramming.theorem_6_4
#print axioms Acemoglu.DynamicProgramming.boundedDP_optimal_mem_argmax
#print axioms Acemoglu.DynamicProgramming.corollary_6_1
#print axioms Acemoglu.DynamicProgramming.theorem_6_5
#print axioms Acemoglu.DynamicProgramming.boundedDP_ball_eventually
#print axioms Acemoglu.DynamicProgramming.theorem_6_6
#print axioms Acemoglu.DynamicProgramming.exercise_6_9
#print axioms Acemoglu.DynamicProgramming.exercise_6_9_increasing_differences
#print axioms Acemoglu.DynamicProgramming.growthDP_G
#print axioms Acemoglu.DynamicProgramming.growthDP_U
#print axioms Acemoglu.DynamicProgramming.growthDP_G_eq
#print axioms Acemoglu.DynamicProgramming.growthDP_g_nonneg
#print axioms Acemoglu.DynamicProgramming.growthDP_assumption_6_2
#print axioms Acemoglu.DynamicProgramming.growthDP_assumption_6_3
#print axioms Acemoglu.DynamicProgramming.growthDP_assumption_6_4
#print axioms Acemoglu.DynamicProgramming.growthDP_assumption_6_5
#print axioms Acemoglu.DynamicProgramming.exercise_6_1
#print axioms Acemoglu.DynamicProgramming.exercise_6_1_instance
#print axioms Acemoglu.DynamicProgramming.exercise_6_1_printed_false
#print axioms Acemoglu.DynamicProgramming.equation_6_21
#print axioms Acemoglu.DynamicProgramming.equation_6_22
#print axioms Acemoglu.DynamicProgramming.equation_6_24
#print axioms Acemoglu.DynamicProgramming.euler_assumption42_of_bdd
#print axioms Acemoglu.DynamicProgramming.theorem_6_10
#print axioms Acemoglu.DynamicProgramming.exercise_6_10
#print axioms Acemoglu.DynamicProgramming.exercise_6_11
#print axioms Acemoglu.DynamicProgramming.eulerFinObj
#print axioms Acemoglu.DynamicProgramming.IsEulerFinMax
#print axioms Acemoglu.DynamicProgramming.eulerFinObj_update
#print axioms Acemoglu.DynamicProgramming.equation_6_32_euler
#print axioms Acemoglu.DynamicProgramming.equation_6_32
#print axioms Acemoglu.DynamicProgramming.example_6_6
#print axioms Acemoglu.DynamicProgramming.equation_6_26_alt
#print axioms Acemoglu.DynamicProgramming.example_6_4_euler
#print axioms Acemoglu.DynamicProgramming.example_6_4
#print axioms Acemoglu.DynamicProgramming.example_6_4_consumption
#print axioms Acemoglu.DynamicProgramming.example_6_4_consumption_printed_false
#print axioms Acemoglu.DynamicProgramming.example_6_4_assumption_6_2_printed_false
#print axioms Acemoglu.DynamicProgramming.logSteady
#print axioms Acemoglu.DynamicProgramming.logSteady_pos
#print axioms Acemoglu.DynamicProgramming.log_logSteady
#print axioms Acemoglu.DynamicProgramming.logGrowth_log_gap
#print axioms Acemoglu.DynamicProgramming.exercise_6_7_1
#print axioms Acemoglu.DynamicProgramming.exercise_6_7_2
#print axioms Acemoglu.DynamicProgramming.exercise_6_7_3
#print axioms Acemoglu.DynamicProgramming.equation_6_29
#print axioms Acemoglu.DynamicProgramming.equation_6_30
#print axioms Acemoglu.DynamicProgramming.equation_6_31
#print axioms Acemoglu.DynamicProgramming.example_6_5_not_strictConcave
#print axioms Acemoglu.DynamicProgramming.consumption_household_bound
#print axioms Acemoglu.DynamicProgramming.csCons
#print axioms Acemoglu.DynamicProgramming.csCons_eq
#print axioms Acemoglu.DynamicProgramming.exercise_6_12_1
#print axioms Acemoglu.DynamicProgramming.exercise_6_12_2
#print axioms Acemoglu.DynamicProgramming.cs_euler_order
#print axioms Acemoglu.DynamicProgramming.cs_pdv_determines
#print axioms Acemoglu.DynamicProgramming.exercise_6_12_2_initial
#print axioms Acemoglu.DynamicProgramming.exercise_6_12_3
#print axioms Acemoglu.DynamicProgramming.exercise_6_12_4
#print axioms Acemoglu.DynamicProgramming.cs_euler_power
#print axioms Acemoglu.DynamicProgramming.exercise_6_13_1_printed_false
#print axioms Acemoglu.DynamicProgramming.exercise_6_13_1
#print axioms Acemoglu.DynamicProgramming.exercise_6_13_2
#print axioms Acemoglu.DynamicProgramming.CsFeasible
#print axioms Acemoglu.DynamicProgramming.csWelfare
#print axioms Acemoglu.DynamicProgramming.cs_summable
#print axioms Acemoglu.DynamicProgramming.cs_euler_necessary
#print axioms Acemoglu.DynamicProgramming.exercise_6_13_1_optimal_printed_false
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_sqrt_hasDerivAt
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_deriv_sqrt
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_deriv_sqrt_pos
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_deriv_sqrt_cont
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_deriv_sqrt_inada0
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_deriv_sqrt_inadaTop
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_sqrt_primitives
#print axioms Acemoglu.DynamicProgramming.assumption_3_prime_printed_false
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_exists_kbar
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_box
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_policy_zero
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_policy_strictMonoOn
#print axioms Acemoglu.DynamicProgramming.proposition_6_1
#print axioms Acemoglu.DynamicProgramming.proposition_6_2
#print axioms Acemoglu.DynamicProgramming.equation_6_37
#print axioms Acemoglu.DynamicProgramming.equation_6_38
#print axioms Acemoglu.DynamicProgramming.equation_6_38_preference_free
#print axioms Acemoglu.DynamicProgramming.proposition_6_3
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_steady_consumption
#print axioms Acemoglu.DynamicProgramming.proposition_6_4
#print axioms Acemoglu.DynamicProgramming.exercise_6_16
#print axioms Acemoglu.DynamicProgramming.exercise_6_18
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_argmax_monotone
#print axioms Acemoglu.DynamicProgramming.optimalGrowthExt
#print axioms Acemoglu.DynamicProgramming.optimalGrowthExt_of_mem
#print axioms Acemoglu.DynamicProgramming.optimalGrowthExt_strictConcaveOn
#print axioms Acemoglu.DynamicProgramming.optimalGrowthModel
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_partial_tendsto
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_isOptimal_of_catchingUp
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_euler_tvc_optimal
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_tvc
#print axioms Acemoglu.DynamicProgramming.optimalGrowth_resources_one
#print axioms Acemoglu.DynamicProgramming.exercise_6_15_3
#print axioms Acemoglu.DynamicProgramming.exercise_6_15_4
#print axioms Acemoglu.DynamicProgramming.exercise_6_15_5
#print axioms Acemoglu.DynamicProgramming.growthNoDiff_max
#print axioms Acemoglu.DynamicProgramming.exercise_6_19
#print axioms Acemoglu.DynamicProgramming.exercise_6_15_2
#print axioms Acemoglu.DynamicProgramming.growthNoDiff_sqrt_hyp
#print axioms Acemoglu.DynamicProgramming.turnpikeObjective
#print axioms Acemoglu.DynamicProgramming.IsTurnpikeOptimal
#print axioms Acemoglu.DynamicProgramming.turnpike_continuousOn
#print axioms Acemoglu.DynamicProgramming.turnpike_exists
#print axioms Acemoglu.DynamicProgramming.turnpike_terminal_zero
#print axioms Acemoglu.DynamicProgramming.turnpike_tail_bound
#print axioms Acemoglu.DynamicProgramming.turnpike_welfare_tendsto
#print axioms Acemoglu.DynamicProgramming.turnpike_tendsto
#print axioms Acemoglu.DynamicProgramming.exercise_6_17
#print axioms Acemoglu.DynamicProgramming.ceReturn
#print axioms Acemoglu.DynamicProgramming.ceWage
#print axioms Acemoglu.DynamicProgramming.ceConsumption
#print axioms Acemoglu.DynamicProgramming.ceFeasible
#print axioms Acemoglu.DynamicProgramming.IsHouseholdOptimal
#print axioms Acemoglu.DynamicProgramming.definition_6_3
#print axioms Acemoglu.DynamicProgramming.equation_6_40_clearing
#print axioms Acemoglu.DynamicProgramming.ce_resources_le
#print axioms Acemoglu.DynamicProgramming.competitiveEquilibrium_isOptimal
#print axioms Acemoglu.DynamicProgramming.ce_household_bound
#print axioms Acemoglu.DynamicProgramming.optimal_isCompetitiveEquilibrium
#print axioms Acemoglu.DynamicProgramming.exercise_6_20
#print axioms Acemoglu.DynamicProgramming.equation_6_42
#print axioms Acemoglu.DynamicProgramming.equation_6_41_steady
#print axioms Acemoglu.DynamicProgramming.equation_6_39_printed_false
#print axioms Acemoglu.DynamicProgramming.exercise_6_8_printed_false
#print axioms Acemoglu.DynamicProgramming.exercise_6_8_increasing
#print axioms Acemoglu.DynamicProgramming.exercise_6_8_3_euler
#print axioms Acemoglu.DynamicProgramming.exercise_6_8_3
#print axioms Acemoglu.DynamicProgramming.CakeFeasible
#print axioms Acemoglu.DynamicProgramming.exercise_6_14
#print axioms Acemoglu.DynamicProgramming.exercise_6_14_printed_false
