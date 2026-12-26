/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import DeterministicDP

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
