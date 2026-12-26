/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicProgramming.SequenceProblem
import AcemogluDynamicProgramming.ContractionMapping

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
