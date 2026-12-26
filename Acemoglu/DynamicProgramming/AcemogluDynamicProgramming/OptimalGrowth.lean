/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import RCKDiscreteTime.Envelope
import RCKDiscreteTime.Dynamics
import EulerTransversality.GrowthModel
import DeterministicDynamics.OneSectorGrowth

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
