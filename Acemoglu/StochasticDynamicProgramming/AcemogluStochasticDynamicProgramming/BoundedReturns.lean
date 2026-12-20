/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.SequenceProblem

/-!
# Theorems 16.1–16.3 under Assumption 16.2 (Acemoglu §16.1–16.2)

`X` is a compact metric space (the book's compact `X ⊂ ℝᴷ`), `Z = Fin N` with the discrete
topology. The Bellman operator (16.15) and its fixed point come from the Stokey–Lucas–Prescott
formalisation (`StokeyLucasPrescott.StochasticDP.theorem_9_6`: Blackwell's conditions `blackwell`,
`bellman_contraction`, the Theorem of the Maximum), applied to the chain's kernel
`finiteChain_kernel q`; continuity of `E[V(y, z′) | z]` is SLP's Lemma 9.5 for a discrete `Z`
(`lemma_9_5_discrete`). The fixed point is turned into the book's finite-sum statements through
the bridge of `SequenceProblem` (`stochBellman_solvesFE_iff`, `stochBellman_policy_eq`).

* `assumption_16_2`; `stochBellman_bound` (`U` is bounded on `X_G`, MS p. 625);
  `assumption_16_1_of_assumption_16_2`.
* `stochBellman_fixedPoint`: the bounded continuous solution of (16.4), unique among bounded
  functions, with nonempty `Π(x, z)`.
* `theorem_16_3` (existence; uniqueness among bounded functions; `V = V*`; optimal plans exist),
  `theorem_16_3_printed_false` (the printed "unique function" is false: an unbounded second
  solution).
* `theorem_16_1` (equivalence of values).
* `theorem_16_2` (principle of optimality, corrected to histories of positive probability; and the
  converse), `theorem_16_2_printed_false` (the printed statement fails at a history of
  probability zero).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction
open StokeyLucasPrescott.StochasticDP

section BoundedReturns

variable {X : Type*} [MetricSpace X] {N : ℕ}

/-- Acemoglu, Assumption 16.2, MS p. 619: `X` is compact, `G` is nonempty, compact-valued and
continuous (lower and upper hemi-continuous), and `U` is continuous on
`X_G = {(x, y, z) : y ∈ G(x, z)}`. `Z` is finite, hence compact, with the discrete topology, so
continuity of `G` on `X × Z` is continuity of `G(·, z)` for each `z` (`stochBellman_isLHC_prod`,
`stochBellman_isUHC_prod`). -/
structure assumption_16_2 (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) : Prop where
  compact : CompactSpace X
  nonempty : ∀ s, (G s).Nonempty
  compact_valued : ∀ s, IsCompact (G s)
  lhc : ∀ z x, IsLHC (fun x => G (x, z)) x
  uhc : ∀ z x, IsUHC (fun x => G (x, z)) x
  cont : ContinuousOn U (stochBellman_XG G)

/-- On `X × Z` with `Z` discrete, `G` is l.h.c. if each `G(·, z)` is. -/
theorem stochBellman_isLHC_prod {Z : Type*} [MetricSpace Z] [DiscreteTopology Z]
    {G : X × Z → Set X} (h : ∀ z x, IsLHC (fun x => G (x, z)) x) (s : X × Z) : IsLHC G s := by
  obtain ⟨x, z⟩ := s
  refine ⟨(h z x).1, fun y hy xs hxs => ?_⟩
  have hz : ∀ᶠ n in atTop, (xs n).2 = z :=
    ((continuous_snd.tendsto (x, z)).comp hxs) (isOpen_discrete {z} |>.mem_nhds rfl)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hz
  obtain ⟨N₂, ys, hys, hlim⟩ := (h z x).2 y hy (fun n => (xs n).1)
    ((continuous_fst.tendsto (x, z)).comp hxs)
  refine ⟨max N₁ N₂, ys, fun n hn => ?_, hlim⟩
  have := hys n (le_of_max_le_right hn)
  rwa [show xs n = ((xs n).1, z) from Prod.ext rfl (hN₁ n (le_of_max_le_left hn))]

/-- On `X × Z` with `Z` discrete, `G` is u.h.c. if each `G(·, z)` is. -/
theorem stochBellman_isUHC_prod {Z : Type*} [MetricSpace Z] [DiscreteTopology Z]
    {G : X × Z → Set X} (h : ∀ z x, IsUHC (fun x => G (x, z)) x) (s : X × Z) : IsUHC G s := by
  obtain ⟨x, z⟩ := s
  refine ⟨(h z x).1, fun xs hxs ys hys => ?_⟩
  have hz : ∀ᶠ n in atTop, (xs n).2 = z :=
    ((continuous_snd.tendsto (x, z)).comp hxs) (isOpen_discrete {z} |>.mem_nhds rfl)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hz
  have hx' : Tendsto (fun n => (xs (n + N₁)).1) atTop (𝓝 x) :=
    ((continuous_fst.tendsto (x, z)).comp hxs).comp (tendsto_add_atTop_nat N₁)
  have hy' : ∀ n, ys (n + N₁) ∈ G ((xs (n + N₁)).1, z) := fun n => by
    have := hys (n + N₁)
    rwa [show xs (n + N₁) = ((xs (n + N₁)).1, z) from
      Prod.ext rfl (hN₁ _ (Nat.le_add_left _ _))] at this
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (h z x).2 _ hx' (fun n => ys (n + N₁)) hy'
  exact ⟨y, hy, fun n => φ n + N₁, fun a b hab => Nat.add_lt_add_right (hφ hab) N₁, hlim⟩

/-- Acemoglu, MS p. 625: under Assumption 16.2, `U` is bounded on `X_G` (`X_G` is compact). -/
theorem stochBellman_bound {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ}
    (h : assumption_16_2 G U) : ∃ B, ∀ p ∈ stochBellman_XG G, |U p| ≤ B := by
  have := h.compact
  let _ := finiteChain_metric N
  have hg : IsCompact (graph G) := isCompact_graph (stochBellman_isUHC_prod h.uhc)
  have hXG : stochBellman_XG G =
      (fun p : (X × Fin N) × X => (p.1.1, p.2, p.1.2)) '' graph G := by
    ext p
    constructor
    · intro hp
      exact ⟨((p.1, p.2.2), p.2.1), hp, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have hc : IsCompact (stochBellman_XG G) := by
    rw [hXG]
    exact hg.image (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn h.cont
  exact ⟨B, fun p hp => by simpa only [Real.norm_eq_abs] using hB p hp⟩

/-- Assumption 16.2 (with `0 ≤ β < 1`) implies Assumption 16.1. -/
theorem assumption_16_1_of_assumption_16_2 {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : assumption_16_2 G U) : assumption_16_1 q G U β :=
  assumption_16_1_of_bounded hq hβ0 hβ1 h.nonempty (stochBellman_bound h).choose_spec

/-- **The fixed point of (16.15)** (proof of Theorem 16.3, MS pp. 625–626), from SLP's
Theorem 9.6 for the chain's kernel: `T` is a contraction on `C(X × Z)` (Blackwell), its fixed point
`v` solves (16.4), is the only bounded solution, and `Π(x, z) ≠ ∅`. -/
theorem stochBellman_fixedPoint [MeasurableSpace X] {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) [IsMarkovKernel (finiteChain_kernel q)]
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let _ := finiteChain_metric N
    ∃ hB : BoundedDP (Model.first (finiteChain_kernel q) G U β), ∃ v : X × Fin N →ᵇ ℝ,
      bellman _ hB v = v ∧ stochBellman_ProblemB2 q G U β v ∧
      (∀ W : X × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) → stochBellman_ProblemB2 q G U β W → W = v) ∧
      ∀ s, (stochBellman_policy q G U β v s).Nonempty := by
  intro _
  obtain ⟨hB, v, hv, -, -, hpol⟩ := theorem_9_6 (finiteChain_kernel q) G U β h.nonempty
    h.compact_valued (stochBellman_isLHC_prod h.lhc) (stochBellman_isUHC_prod h.uhc) h.cont
    (stochBellman_bound h) hβ0 hβ1
    (lemma_9_5_discrete (finiteChain_kernel q))
  have hB2 : stochBellman_ProblemB2 q G U β v :=
    (stochBellman_solvesFE_iff hq G U β v).1 (solvesFE_of_fixed _ hB hv)
  refine ⟨hB, v, hv, hB2, fun W hW hW2 => ?_, fun s => ?_⟩
  · exact stochBellman_unique_bounded hq hβ0.le hβ1 hB2 hW2
      ⟨‖v‖, fun s => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm s⟩ hW
  · rw [← stochBellman_policy_eq hq]
    exact (hpol s).1

/-- Acemoglu, Theorem 16.3 (existence of solutions), MS p. 620: under Assumption 16.2 (which
implies Assumption 16.1) and `0 < β < 1`, (16.4) has a solution `V` that is continuous and
bounded, it is the **only bounded** solution (the printed "unique function" is false without
boundedness: `theorem_16_3_printed_false`), `V = V*`, and an optimal plan exists from every
`(x(0), z(0))` (the plan generated by a selection from `Π`). -/
theorem theorem_16_3 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : X × Fin N →ᵇ ℝ, stochBellman_ProblemB2 q G U β V ∧
      (∀ W : X × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) → stochBellman_ProblemB2 q G U β W → W = V) ∧
      (∀ x z, stochBellman_Vstar q G U β x z = V (x, z)) ∧
      ∀ x₀ z₀, ∃ π ∈ stochBellman_Phi G x₀ z₀,
        (stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀ := by
  let _ : MeasurableSpace X := ⊤
  have := finiteChain_isMarkovKernel hq
  obtain ⟨-, v, -, hB2, huniq, hpol⟩ := stochBellman_fixedPoint hq h hβ0 hβ1
  have h161 := assumption_16_1_of_assumption_16_2 hq hβ0.le hβ1 h
  have hlim : stochBellman_LimitCondition q G β v :=
    stochBellman_limitCondition_of_bounded hq G hβ0.le hβ1 (B := ‖v‖) fun s => by
      rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm s
  have hstar : ∀ x z, stochBellman_Vstar q G U β x z = v (x, z) :=
    theorem_16_1_ii hq hβ0.le hβ1 h161 hB2 hlim
  refine ⟨v, hB2, huniq, hstar, fun x₀ z₀ => ?_⟩
  choose g hg using hpol
  obtain ⟨hmem, hval⟩ := stochBellman_Ubar_genPlan hlim hg x₀ z₀
  exact ⟨_, hmem, by rw [hval, hstar]⟩

/-- Acemoglu, Theorem 16.1 (equivalence of values), MS p. 619: under Assumptions 16.1 and 16.2
(`0 < β < 1`), `V*` is real-valued and solves Problem B2; and any solution `V` of Problem B2 with
`lim βᵗE[V(x̃[zᵗ⁻¹], z(t))] = 0` along every feasible plan equals `V*` (this part needs only
Assumption 16.1: `theorem_16_1_ii`). -/
theorem theorem_16_1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ V : X × Fin N → ℝ, (∀ x z, stochBellman_Vstar q G U β x z = V (x, z)) ∧
      stochBellman_ProblemB2 q G U β V) ∧
    ∀ V : X × Fin N → ℝ, stochBellman_ProblemB2 q G U β V →
      stochBellman_LimitCondition q G β V → ∀ x z, stochBellman_Vstar q G U β x z = V (x, z) := by
  obtain ⟨V, hB2, -, hstar, -⟩ := theorem_16_3 hq h162 hβ0 hβ1
  exact ⟨⟨V, hstar, hB2⟩, fun W hW hlim => theorem_16_1_ii hq hβ0.le hβ1 h161 hW hlim⟩

/-- `V*` as a real function (it is real-valued under Assumption 16.2). -/
noncomputable def stochBellman_VstarR (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (s : X × Fin N) : ℝ :=
  (stochBellman_Vstar q G U β s.1 s.2).toReal

theorem stochBellman_VstarR_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : X × Fin N →ᵇ ℝ, stochBellman_VstarR q G U β = V ∧ stochBellman_ProblemB2 q G U β V ∧
      ∀ x z, stochBellman_Vstar q G U β x z = stochBellman_VstarR q G U β (x, z) := by
  obtain ⟨V, hB2, -, hstar, -⟩ := theorem_16_3 hq h hβ0 hβ1
  have e : stochBellman_VstarR q G U β = V := funext fun s => by
    rw [stochBellman_VstarR, hstar, EReal.toReal_coe]
  exact ⟨V, e, hB2, fun x z => by rw [e, hstar]⟩

/-- Acemoglu, Theorem 16.2 (principle of optimality), MS p. 619, **corrected**: under
Assumptions 16.1–16.2 and `0 < β < 1`, a plan attaining `V*(x(0), z(0))` satisfies (16.6),
`V*(x̃*[zᵗ⁻¹], z(t)) = U(x̃*[zᵗ⁻¹], x̃*[zᵗ], z(t)) + βE[V*(x̃*[zᵗ], z(t+1)) | z(t)]`, at every
history `zᵗ` of positive probability (as printed, for every history, it is false:
`theorem_16_2_printed_false`); conversely a feasible plan satisfying (16.6) at the histories of
positive probability (in particular at all histories, as printed) attains `V*`. -/
theorem theorem_16_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h162 : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    ((stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀ →
      ∀ t h, 0 < finiteChain_histProb q z₀ t h →
        stochBellman_VstarR q G U β (stochBellman_prev x₀ π t h, lastState z₀ h) =
          U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) +
            β * finiteChain_E q (fun j => stochBellman_VstarR q G U β (π t h, j))
              (lastState z₀ h)) ∧
    ((∀ t h, 0 < finiteChain_histProb q z₀ t h →
        stochBellman_VstarR q G U β (stochBellman_prev x₀ π t h, lastState z₀ h) =
          U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) +
            β * finiteChain_E q (fun j => stochBellman_VstarR q G U β (π t h, j))
              (lastState z₀ h)) →
      (stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀) := by
  obtain ⟨V, e, hB2, hstar⟩ := stochBellman_VstarR_eq hq h162 hβ0 hβ1
  have h161 := assumption_16_1_of_assumption_16_2 hq hβ0.le hβ1 h162
  have hlim : stochBellman_LimitCondition q G β (stochBellman_VstarR q G U β) := by
    rw [e]
    exact stochBellman_limitCondition_of_bounded hq G hβ0.le hβ1 (B := ‖V‖) fun s => by
      rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm s
  have hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β (stochBellman_VstarR q G U β) s y ≤
      stochBellman_VstarR q G U β s := fun s y hy => by
    rw [e]; exact (hB2 s).1 ⟨y, hy, rfl⟩
  constructor
  · intro hopt t h hpos
    rw [hstar, EReal.coe_eq_coe_iff] at hopt
    exact theorem_16_2_ae hq hβ0 h161 hle hlim hπ hopt t h hpos
  · intro h166
    rw [hstar, EReal.coe_eq_coe_iff]
    exact theorem_16_2_ii_ae hq hlim hπ h166

/-! ### The counterexamples -/

/-- A single-valued continuous correspondence is lower hemi-continuous. -/
theorem stochBellman_isLHC_singleton {S T : Type*} [MetricSpace S] [MetricSpace T] {f : S → T}
    (hf : Continuous f) (s : S) : IsLHC (fun s => {f s}) s := by
  refine ⟨singleton_nonempty _, fun y hy xs hxs => ⟨0, fun n => f (xs n), fun n _ => rfl, ?_⟩⟩
  rw [mem_singleton_iff] at hy
  rw [hy]
  exact (hf.tendsto s).comp hxs

/-- A single-valued continuous correspondence is upper hemi-continuous. -/
theorem stochBellman_isUHC_singleton {S T : Type*} [MetricSpace S] [MetricSpace T] {f : S → T}
    (hf : Continuous f) (s : S) : IsUHC (fun s => {f s}) s := by
  refine ⟨singleton_nonempty _, fun xs hxs ys hys => ⟨f s, rfl, id, strictMono_id, ?_⟩⟩
  have : ys = fun n => f (xs n) := funext fun n => hys n
  rw [this]
  exact (hf.tendsto s).comp hxs

/-- A constant compact correspondence is lower and upper hemi-continuous. -/
theorem stochBellman_isLHC_isUHC_const {S T : Type*} [MetricSpace S] [MetricSpace T] {K : Set T}
    (hK : K.Nonempty) (hc : IsCompact K) (s : S) :
    IsLHC (fun _ : S => K) s ∧ IsUHC (fun _ : S => K) s := by
  refine ⟨⟨hK, fun y hy xs _ => ⟨0, fun _ => y, fun _ _ => hy, tendsto_const_nhds⟩⟩,
    ⟨hK, fun xs _ ys hys => ?_⟩⟩
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hc.tendsto_subseq hys
  exact ⟨y, hy, φ, hφ, hlim⟩

/-- The halving map on `[0, 1]`. -/
noncomputable def stochBellman_half (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- The unbounded solution `W(x) = 1/x` (`W(0) = 0`) of `W(x) = ½ W(x/2)`. -/
noncomputable def stochBellman_unboundedW (s : Icc (0 : ℝ) 1 × Fin 1) : ℝ :=
  if s.1.1 = 0 then 0 else 1 / s.1.1

/-- Acemoglu, Theorem 16.3, MS p. 620: "the unique function `V` that satisfies (16.4)" is false
as printed — uniqueness holds only among bounded functions (`theorem_16_3`). With `X = [0, 1]`,
one shock state, `G(x) = {x/2}`, `U ≡ 0` and `β = 1/2`, Assumptions 16.1 and 16.2 hold and both
`V ≡ 0` and the unbounded `W(x) = 1/x` (`W(0) = 0`) solve (16.4). -/
theorem theorem_16_3_printed_false :
    ∃ (q : Fin 1 → Fin 1 → ℝ) (G : Icc (0 : ℝ) 1 × Fin 1 → Set (Icc (0 : ℝ) 1))
      (U : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Fin 1 → ℝ) (β : ℝ),
      finiteChain_IsTransition q ∧ assumption_16_1 q G U β ∧ assumption_16_2 G U ∧ 0 < β ∧
        β < 1 ∧ ¬ ∀ V W : Icc (0 : ℝ) 1 × Fin 1 → ℝ, stochBellman_ProblemB2 q G U β V →
          stochBellman_ProblemB2 q G U β W → V = W := by
  have hhalf : Continuous stochBellman_half :=
    (continuous_subtype_val.div_const 2).subtype_mk _
  have hq : finiteChain_IsTransition (fun _ _ : Fin 1 => (1 : ℝ)) :=
    ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
  have h162 : assumption_16_2 (fun s : Icc (0 : ℝ) 1 × Fin 1 => {stochBellman_half s.1})
      (fun _ => (0 : ℝ)) :=
    ⟨inferInstance, fun _ => singleton_nonempty _, fun _ => isCompact_singleton,
      fun _ => stochBellman_isLHC_singleton hhalf, fun _ => stochBellman_isUHC_singleton hhalf,
      continuousOn_const⟩
  refine ⟨fun _ _ => 1, fun s => {stochBellman_half s.1}, fun _ => 0, 1 / 2, hq,
    assumption_16_1_of_assumption_16_2 hq (by norm_num) (by norm_num) h162, h162,
    by norm_num, by norm_num, fun hall => ?_⟩
  have hsol : ∀ V : Icc (0 : ℝ) 1 × Fin 1 → ℝ, (∀ s, V s = 1 / 2 * V (stochBellman_half s.1, 0)) →
      stochBellman_ProblemB2 (fun _ _ => 1) (fun s => {stochBellman_half s.1}) (fun _ => 0)
        (1 / 2) V := by
    intro V hV s
    rw [image_singleton]
    convert isLUB_singleton using 2
    simp only [stochBellman_rhs, finiteChain_E, Fin.sum_univ_one, one_mul, zero_add]
    rw [hV s]
  have h0 := hsol (fun _ => 0) fun _ => by ring
  have hW := hsol stochBellman_unboundedW fun s => by
    simp only [stochBellman_unboundedW, stochBellman_half]
    by_cases hx : s.1.1 = 0
    · simp [hx]
    · have hx2 : s.1.1 / 2 ≠ 0 := div_ne_zero hx two_ne_zero
      simp only [hx, hx2, ↓reduceIte]
      field_simp
  have := congrFun (hall _ _ h0 hW) (⟨1, by norm_num, le_rfl⟩, 0)
  simp [stochBellman_unboundedW] at this

/-- `W(x) = 1/x` is unbounded on `(0, 1]`. -/
theorem theorem_16_3_printed_false_unbounded :
    ¬ ∃ B, ∀ s, |stochBellman_unboundedW s| ≤ B := by
  rintro ⟨B, hB⟩
  set b := max B 0 + 2
  have hb : 2 ≤ b := by simp only [b]; linarith [le_max_right B 0]
  have hx : 1 / b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; linarith⟩
  have := hB (⟨1 / b, hx⟩, 0)
  have hne : (1 / b : ℝ) ≠ 0 := by positivity
  simp only [stochBellman_unboundedW, hne, ↓reduceIte, one_div_one_div] at this
  rw [abs_of_pos (by linarith)] at this
  linarith [le_max_left B 0]

/-- The identity chain: `q_{jj′} = 1` if `j = j′`. -/
theorem stochBellman_E_id {N : ℕ} (f : Fin N → ℝ) (j' : Fin N) :
    finiteChain_E (fun j j' => if j = j' then 1 else 0) f j' = f j' := by
  simp only [finiteChain_E, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Acemoglu, Theorem 16.2, MS p. 619: as printed — (16.6) at every history — the principle of
optimality is false when some transition probabilities are zero. `X = [0, 1]`, `Z = {z₁, z₂}`
and the shock never changes (`q` the identity), `G ≡ X`, `U(x, y, z₂) = y`, `U(x, y, z₁) = 0`,
`β = 1/2`: then `V*(x, z₂) = 2`, `V*(x, z₁) = 0`, and the plan "always choose `0`" is optimal from
`(0, z₁)`, but at the probability-zero history `z(1) = z₂` it violates (16.6)
(`2 ≠ 0 + ½ · 2`). The proof's step "`q_{1j′} Ū(x̂) > q_{1j′} Ū(x*)`" (MS p. 625) needs
`q_{1j′} > 0`. Corrected: `theorem_16_2`. -/
theorem theorem_16_2_printed_false :
    ¬ ∀ (q : Fin 2 → Fin 2 → ℝ) (G : Icc (0 : ℝ) 1 × Fin 2 → Set (Icc (0 : ℝ) 1))
      (U : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Fin 2 → ℝ) (β : ℝ), finiteChain_IsTransition q →
      assumption_16_1 q G U β → assumption_16_2 G U → 0 < β → β < 1 →
      ∀ x₀ z₀, ∀ π ∈ stochBellman_Phi G x₀ z₀,
        (stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀ →
        ∀ t h, stochBellman_VstarR q G U β (stochBellman_prev x₀ π t h, lastState z₀ h) =
          U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) +
            β * finiteChain_E q (fun j => stochBellman_VstarR q G U β (π t h, j))
              (lastState z₀ h) := by
  intro hall
  set q : Fin 2 → Fin 2 → ℝ := fun j j' => if j = j' then 1 else 0
  set G : Icc (0 : ℝ) 1 × Fin 2 → Set (Icc (0 : ℝ) 1) := fun _ => univ
  set U : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Fin 2 → ℝ := fun p =>
    (if p.2.2 = 1 then 1 else 0) * p.2.1.1
  set V : Icc (0 : ℝ) 1 × Fin 2 → ℝ := fun s => if s.2 = 1 then 2 else 0
  set x0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hq : finiteChain_IsTransition q := ⟨fun j j' => by
    simp only [q]; split_ifs <;> norm_num, fun j' => by simp [q]⟩
  have hc := stochBellman_isLHC_isUHC_const (S := Icc (0 : ℝ) 1)
    (univ_nonempty (α := Icc (0 : ℝ) 1)) isCompact_univ
  have hUc : Continuous U :=
    ((continuous_of_discreteTopology (f := fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0)).comp
      continuous_snd.snd).mul (continuous_subtype_val.comp continuous_snd.fst)
  have h162 : assumption_16_2 G U := ⟨inferInstance, fun _ => univ_nonempty, fun _ =>
    isCompact_univ, fun _ x => (hc x).1, fun _ x => (hc x).2, hUc.continuousOn⟩
  have h161 := assumption_16_1_of_assumption_16_2 hq (β := 1 / 2) (by norm_num) (by norm_num) h162
  have hB2 : stochBellman_ProblemB2 q G U (1 / 2) V := by
    intro s
    obtain ⟨x, z⟩ := s
    refine IsGreatest.isLUB ⟨⟨⟨1, zero_le_one, le_rfl⟩, mem_univ _, ?_⟩, ?_⟩
    · simp only [stochBellman_rhs, q, stochBellman_E_id, U, V]
      fin_cases z <;> norm_num
    · rintro _ ⟨y, -, rfl⟩
      simp only [stochBellman_rhs, q, stochBellman_E_id, U, V]
      fin_cases z
      · norm_num
      · norm_num; linarith [y.2.2]
  have hlim := stochBellman_limitCondition_of_bounded hq G (β := 1 / 2) (by norm_num)
    (by norm_num) (V := V) (B := 2) fun s => by
      simp only [V]; split_ifs <;> norm_num
  have hstar := theorem_16_1_ii hq (by norm_num) (by norm_num) h161 hB2 hlim
  have hVR : stochBellman_VstarR q G U (1 / 2) = V := funext fun s => by
    rw [stochBellman_VstarR, hstar, EReal.toReal_coe]
  -- the plan "always choose `0`"
  set π : Plan (Icc (0 : ℝ) 1) (Fin 2) := fun _ _ => x0
  have hπ : π ∈ stochBellman_Phi G x0 0 := fun _ _ => mem_univ _
  have hzero : stochBellman_Ubar q U (1 / 2) x0 0 π = 0 := by
    refine stochBellman_Ubar_eq ?_
    have : ∀ n, stochBellman_uN q U (1 / 2) x0 0 π n = 0 := fun n => by
      simp [stochBellman_uN, stochBellman_ret, U, π, x0, finiteChain_EH]
    exact tendsto_const_nhds.congr fun n => (this n).symm
  have hopt : (stochBellman_Ubar q U (1 / 2) x0 0 π : EReal) =
      stochBellman_Vstar q G U (1 / 2) x0 0 := by
    rw [hzero, hstar]
    simp [V]
  have := hall q G U (1 / 2) hq h161 h162 (by norm_num) (by norm_num) x0 0 π hπ hopt 1
    (fun _ => 1)
  rw [hVR] at this
  simp only [stochBellman_prev, lastState, π, U, V, q, stochBellman_E_id, x0] at this
  norm_num at this

/-- In `theorem_16_2_printed_false` the failing history `z(1) = z₂` has probability zero. -/
theorem theorem_16_2_printed_false_history :
    finiteChain_histProb (fun j j' : Fin 2 => if j = j' then (1 : ℝ) else 0) 0 1 (fun _ => 1) =
      0 := by
  simp [finiteChain_histProb, lastState]

end BoundedReturns

end Acemoglu.StochasticDynamicProgramming
