import AcemogluStochasticDynamicProgramming.ValueFunction
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import AcemogluStochasticDynamicProgramming.LucasTree
import AcemogluStochasticDynamicProgramming.BoundedReturns
import DeterministicDP.LogGrowth
import AKMMUncertainty.GrowthEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Prod
import IncompleteMarkets.BWRate
import IncompleteMarkets.SIPolicies
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Brock–Mirman model (Acemoglu, §17.1, Propositions 17.1–17.2, (17.4)–(17.7))

The planner's problem (17.4) with a finite Markov chain for `z`, state space
`X = [0, k̄] ⊂ ℝ¹` (as `brockMirman_SX k̄ ⊆ Fin 1 → ℝ`, the form of Chapter 16's Theorems
16.3–16.7), `G(k, z) = [0, f(k, z) + (1 − δ)k]` and `U(k, k′, z) = u(f(k, z) + (1 − δ)k − k′)`.

* `brockMirman_Hyp`: the book's hypotheses, with `u` **continuous on `[0, ∞)`** (finite at
  `c = 0`, so bounded on the compact state space; log utility is excluded, see Example 17.1 in
  `BrockMirmanLog`) and `k̄` with `f(k, z) + (1 − δ)k ≤ k̄` on `[0, k̄]`; instance
  `brockMirman_Hyp_instance` (`u = √`, `f(k, z_j) = √k + j`, `δ = 1`, `k̄ = 9`, i.i.d. chain).
* `brockMirman_assumption_16_2`, `_16_3`, `_16_4`, `_16_6`: Chapter 16's assumptions hold.
* `proposition_17_1`: unique bounded solution `V` of (17.4), `V = V*`, strictly increasing in `k`
  and in `z`, strictly concave in `k`, a unique continuous policy `π`, whose plan is optimal.
* `brockMirman_argmax_le` (four-point strict-concavity argument) and `brockMirman_foc_strict`
  (first-order condition) on the line.
* `proposition_17_2_mono_k`: `π` is nondecreasing in `k` for any chain (`u` strictly concave);
  `proposition_17_2_strict_k`: strictly, where the policy is interior and `E[V(·, z′) | z]` is
  differentiable (the hypotheses the book's proof uses); `proposition_17_2_iid`: with i.i.d.
  shocks, `π` depends on `(k, z)` only through resources and is nondecreasing in `z`;
  `proposition_17_2_iid_strict`: strictly in `z` under interiority and differentiability. (For a
  persistent chain the proof's argument for `z` fails: `proposition_17_2_crossing_example`.)
* `exercise_17_1`: consumption is nondecreasing in `k`, and in `z` with i.i.d. shocks.
* `exercise_17_4_2`: if `π` is continuous in `k` and separates two shock values that recur
  infinitely often, `k(t)` cannot converge.
* `proposition_17_1_deriv`: `V(·, z)` is differentiable at `k₀ ∈ (0, k̄)` where consumption is
  positive, `V′ = u′(c)(f′ + 1 − δ)` (`brockMirman_envelope`: Benveniste–Scheinkman, SLP's
  `theorem_4_10`).
* `equation_17_5`, `equation_17_6`: the stochastic Euler equation from the first-order condition
  (`brockMirman_bellman_foc`) and the envelope condition.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology BoundedContinuousFunction
open Acemoglu.StochasticDynamicProgramming StokeyLucasPrescott.StochasticDP

section Setup

variable {N : ℕ}

/-- The state space `X = [0, k̄]`, as a subset of `ℝ¹ = Fin 1 → ℝ`. -/
def brockMirman_SX (kbar : ℝ) : Set (Fin 1 → ℝ) := Set.pi univ fun _ => Icc 0 kbar

theorem brockMirman_SX_convex (kbar : ℝ) : Convex ℝ (brockMirman_SX kbar) :=
  convex_pi fun _ _ => convex_Icc 0 kbar

theorem brockMirman_mem {kbar : ℝ} (x : brockMirman_SX kbar) : x.1 0 ∈ Icc 0 kbar :=
  x.2 0 (mem_univ 0)

theorem brockMirman_ext {kbar : ℝ} {x x' : brockMirman_SX kbar} (h : x.1 0 = x'.1 0) : x = x' :=
  Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h)

/-- The point `k ∈ [0, k̄]` of the state space (clamped outside `[0, k̄]`). -/
def brockMirman_pt {kbar : ℝ} (hk : 0 ≤ kbar) (r : ℝ) : brockMirman_SX kbar :=
  ⟨fun _ => max 0 (min r kbar), fun _ _ => ⟨le_max_left _ _, max_le hk (min_le_right _ _)⟩⟩

theorem brockMirman_pt_apply {kbar : ℝ} (hk : 0 ≤ kbar) {r : ℝ} (hr : r ∈ Icc 0 kbar) :
    (brockMirman_pt hk r).1 0 = r := by
  simp [brockMirman_pt, min_eq_left hr.2, max_eq_right hr.1]

theorem brockMirman_pt_self {kbar : ℝ} (hk : 0 ≤ kbar) (x : brockMirman_SX kbar) :
    brockMirman_pt hk (x.1 0) = x :=
  brockMirman_ext (brockMirman_pt_apply hk (brockMirman_mem x))

theorem brockMirman_pt_continuous {kbar : ℝ} (hk : 0 ≤ kbar) :
    Continuous (brockMirman_pt hk) :=
  Continuous.subtype_mk (continuous_pi fun _ =>
    continuous_const.max (continuous_id.min continuous_const)) _

theorem brockMirman_coord_continuous (kbar : ℝ) :
    Continuous fun x : brockMirman_SX kbar => x.1 0 :=
  (continuous_apply 0).comp continuous_subtype_val

theorem brockMirman_lt_iff {kbar : ℝ} {x x' : brockMirman_SX kbar} : x < x' ↔ x.1 0 < x'.1 0 := by
  rw [← Subtype.coe_lt_coe, Pi.lt_def]
  constructor
  · rintro ⟨-, i, hi⟩; rwa [Subsingleton.elim i 0] at hi
  · intro h
    exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact h.le, 0, h⟩

theorem brockMirman_le_iff {kbar : ℝ} {x x' : brockMirman_SX kbar} :
    x ≤ x' ↔ x.1 0 ≤ x'.1 0 := by
  rw [← Subtype.coe_le_coe]
  exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- Resources `f(k, z) + (1 − δ)k`. -/
def brockMirman_res (f : Fin N → ℝ → ℝ) (δ : ℝ) (z : Fin N) (k : ℝ) : ℝ := f z k + (1 - δ) * k

/-- **Acemoglu, (17.4), MS p. 648: the constraint correspondence** `G(k, z) = [0, f(k, z) +
(1 − δ)k]` (within `X = [0, k̄]`). -/
def brockMirman_G (f : Fin N → ℝ → ℝ) (δ kbar : ℝ) (s : brockMirman_SX kbar × Fin N) :
    Set (brockMirman_SX kbar) :=
  {y | y.1 0 ≤ brockMirman_res f δ s.2 (s.1.1 0)}

/-- **Acemoglu, (17.4), MS p. 648: the return** `U(k, k′, z) = u(f(k, z) + (1 − δ)k − k′)`. -/
def brockMirman_U (u : ℝ → ℝ) (f : Fin N → ℝ → ℝ) (δ kbar : ℝ)
    (p : brockMirman_SX kbar × brockMirman_SX kbar × Fin N) : ℝ :=
  u (brockMirman_res f δ p.2.2 (p.1.1 0) - p.2.1.1 0)

/-- **The hypotheses of §17.1 (MS pp. 646–648)**, in the form Chapter 16 needs: `0 ≤ δ ≤ 1`;
`u` continuous, strictly increasing and concave on `[0, ∞)` (Assumption 3 without the
differentiability, and **finite at `c = 0`**); each `f(·, z)` continuous, strictly increasing,
strictly concave on `[0, ∞)` with `f(0, z) ≥ 0` (Assumption 1); `f(k, z_j)` strictly increasing
in `j` for every `k ≥ 0` (as printed, "for all `k ∈ ℝ₊`"); and `k̄ ≥ 0` with
`f(k, z) + (1 − δ)k ≤ k̄` for `k ∈ [0, k̄]` (the proof of Proposition 17.1). -/
structure brockMirman_Hyp (u : ℝ → ℝ) (f : Fin N → ℝ → ℝ) (δ kbar : ℝ) : Prop where
  delta_nonneg : 0 ≤ δ
  delta_le_one : δ ≤ 1
  kbar_nonneg : 0 ≤ kbar
  u_cont : ContinuousOn u (Ici 0)
  u_strictMono : StrictMonoOn u (Ici 0)
  u_concave : ConcaveOn ℝ (Ici 0) u
  f_cont : ∀ z, ContinuousOn (f z) (Ici 0)
  f_strictMono : ∀ z, StrictMonoOn (f z) (Ici 0)
  f_strictConcave : ∀ z, StrictConcaveOn ℝ (Ici 0) (f z)
  f_nonneg : ∀ z, 0 ≤ f z 0
  f_strictMono_z : ∀ k, 0 ≤ k → StrictMono fun z => f z k
  kbar_max : ∀ z k, 0 ≤ k → k ≤ kbar → brockMirman_res f δ z k ≤ kbar

variable {u : ℝ → ℝ} {f : Fin N → ℝ → ℝ} {δ kbar : ℝ}

theorem brockMirman_res_nonneg (h : brockMirman_Hyp u f δ kbar) (z : Fin N) {k : ℝ}
    (hk : 0 ≤ k) : 0 ≤ brockMirman_res f δ z k := by
  have h1 : f z 0 ≤ f z k := (h.f_strictMono z).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hk) hk
  have := h.f_nonneg z
  have : 0 ≤ (1 - δ) * k := mul_nonneg (by linarith [h.delta_le_one]) hk
  unfold brockMirman_res
  linarith

theorem brockMirman_res_strictMono (h : brockMirman_Hyp u f δ kbar) (z : Fin N) :
    StrictMonoOn (brockMirman_res f δ z) (Ici 0) := fun a ha b hb hab => by
  have := h.f_strictMono z ha hb hab
  have := mul_le_mul_of_nonneg_left hab.le (by linarith [h.delta_le_one] : 0 ≤ 1 - δ)
  unfold brockMirman_res
  linarith

theorem brockMirman_res_strictConcave (h : brockMirman_Hyp u f δ kbar) (z : Fin N) :
    StrictConcaveOn ℝ (Ici 0) (brockMirman_res f δ z) := by
  have hlin : ConcaveOn ℝ (Ici 0) fun k : ℝ => (1 - δ) * k :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  exact (h.f_strictConcave z).add_concaveOn hlin

theorem brockMirman_res_mono_z (h : brockMirman_Hyp u f δ kbar) {k : ℝ} (hk : 0 ≤ k) :
    StrictMono fun z => brockMirman_res f δ z k := fun a b hab => by
  have := h.f_strictMono_z k hk hab
  unfold brockMirman_res
  linarith

theorem brockMirman_res_le (h : brockMirman_Hyp u f δ kbar) (z : Fin N)
    (x : brockMirman_SX kbar) : brockMirman_res f δ z (x.1 0) ≤ kbar :=
  h.kbar_max z _ (brockMirman_mem x).1 (brockMirman_mem x).2

theorem brockMirman_res_continuous (h : brockMirman_Hyp u f δ kbar) (z : Fin N) :
    Continuous fun x : brockMirman_SX kbar => brockMirman_res f δ z (x.1 0) := by
  have hc : ContinuousOn (brockMirman_res f δ z) (Ici 0) :=
    (h.f_cont z).add (continuousOn_const.mul continuousOn_id)
  exact hc.comp_continuous (brockMirman_coord_continuous kbar) fun x => (brockMirman_mem x).1

end Setup

section Assumptions

variable {N : ℕ} {u : ℝ → ℝ} {f : Fin N → ℝ → ℝ} {δ kbar : ℝ}

/-- **Assumption 16.2 holds** (proof of Proposition 17.1, MS p. 648): `[0, k̄]` is compact, `G` is
nonempty, compact-valued and continuous, and `U` is continuous on the graph. -/
theorem brockMirman_assumption_16_2 (h : brockMirman_Hyp u f δ kbar) :
    assumption_16_2 (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) := by
  have hk := h.kbar_nonneg
  have hcpt : CompactSpace (brockMirman_SX kbar) :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  have hne : ∀ s : brockMirman_SX kbar × Fin N, (brockMirman_G f δ kbar s).Nonempty := fun s =>
    ⟨brockMirman_pt hk 0, by
      change (brockMirman_pt hk 0).1 0 ≤ _
      rw [brockMirman_pt_apply hk ⟨le_rfl, hk⟩]
      exact brockMirman_res_nonneg h _ (brockMirman_mem s.1).1⟩
  have hclosed : ∀ s, IsClosed (brockMirman_G f δ kbar s) := fun s =>
    isClosed_le (brockMirman_coord_continuous kbar) continuous_const
  refine ⟨hcpt, hne, fun s => (hclosed s).isCompact, fun z x => ⟨hne (x, z), ?_⟩,
    fun z x => ⟨hne (x, z), ?_⟩, ?_⟩
  · -- lower hemi-continuity
    intro y hy xs hxs
    refine ⟨0, fun n => brockMirman_pt hk (min (y.1 0) (brockMirman_res f δ z ((xs n).1 0))),
      fun n _ => ?_, ?_⟩
    · have hm : min (y.1 0) (brockMirman_res f δ z ((xs n).1 0)) ∈ Icc 0 kbar :=
        ⟨le_min (brockMirman_mem y).1 (brockMirman_res_nonneg h z (brockMirman_mem (xs n)).1),
          (min_le_left _ _).trans (brockMirman_mem y).2⟩
      change (brockMirman_pt hk _).1 0 ≤ _
      rw [brockMirman_pt_apply hk hm]
      exact min_le_right _ _
    · have hlim : Tendsto (fun n => min (y.1 0) (brockMirman_res f δ z ((xs n).1 0))) atTop
          (𝓝 (min (y.1 0) (brockMirman_res f δ z (x.1 0)))) :=
        tendsto_const_nhds.min ((brockMirman_res_continuous h z).tendsto x |>.comp hxs)
      have hy' : min (y.1 0) (brockMirman_res f δ z (x.1 0)) = y.1 0 := min_eq_left hy
      rw [hy'] at hlim
      have := ((brockMirman_pt_continuous hk).tendsto _).comp hlim
      rwa [brockMirman_pt_self] at this
  · -- upper hemi-continuity
    intro xs hxs ys hys
    obtain ⟨y, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := ys) fun _ => mem_univ _
    refine ⟨y, ?_, φ, hφ, hlim⟩
    have h1 : Tendsto (fun n => (ys (φ n)).1 0) atTop (𝓝 (y.1 0)) :=
      ((brockMirman_coord_continuous kbar).tendsto y).comp hlim
    have h2 : Tendsto (fun n => brockMirman_res f δ z ((xs (φ n)).1 0)) atTop
        (𝓝 (brockMirman_res f δ z (x.1 0))) :=
      ((brockMirman_res_continuous h z).tendsto x).comp (hxs.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hys (φ n)
  · -- continuity of `U` on the graph
    have hg : Continuous fun p : Fin N × brockMirman_SX kbar => brockMirman_res f δ p.1 (p.2.1 0) :=
      continuous_prod_of_discrete_left.2 fun z => brockMirman_res_continuous h z
    have hc : Continuous fun p : brockMirman_SX kbar × brockMirman_SX kbar × Fin N =>
        brockMirman_res f δ p.2.2 (p.1.1 0) - p.2.1.1 0 :=
      (hg.comp (continuous_snd.snd.prodMk continuous_fst)).sub
        ((brockMirman_coord_continuous kbar).comp continuous_snd.fst)
    exact h.u_cont.comp hc.continuousOn fun p hp => mem_Ici.2 (sub_nonneg.2 hp)

/-- `cmb` in coordinates. -/
theorem brockMirman_cmb_apply {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x x' : brockMirman_SX kbar) :
    (cmb (brockMirman_SX_convex kbar) h0 h1 x x').1 0 = θ * x.1 0 + (1 - θ) * x'.1 0 := by
  simp [cmb]

/-- **Assumption 16.3 holds**: `U` is concave on the graph, strictly when the states differ (from
the strict concavity of `f`), and `G` has a convex graph. -/
theorem brockMirman_assumption_16_3 (h : brockMirman_Hyp u f δ kbar) :
    assumption_16_3 (brockMirman_SX_convex kbar) (brockMirman_G f δ kbar)
      (brockMirman_U u f δ kbar) := by
  have hres_conc : ∀ z (a a' θ : ℝ), 0 ≤ a → 0 ≤ a' → 0 ≤ θ → θ ≤ 1 →
      θ * brockMirman_res f δ z a + (1 - θ) * brockMirman_res f δ z a' ≤
        brockMirman_res f δ z (θ * a + (1 - θ) * a') := fun z a a' θ ha ha' h0 h1 => by
    have := (brockMirman_res_strictConcave h z).concaveOn.2 (mem_Ici.2 ha) (mem_Ici.2 ha') h0
      (by linarith : 0 ≤ 1 - θ) (by ring)
    simpa only [smul_eq_mul] using this
  refine ⟨fun z x y x' y' hy hy' θ h0 h1 => ?_, fun z x y x' y' hy hy' θ h0 h1 => ?_⟩
  · simp only [brockMirman_U, brockMirman_cmb_apply]
    set a := x.1 0
    set a' := x'.1 0
    have ha := (brockMirman_mem x).1
    have ha' := (brockMirman_mem x').1
    change y.1 0 ≤ brockMirman_res f δ z a at hy
    change y'.1 0 ≤ brockMirman_res f δ z a' at hy'
    have hc : 0 ≤ brockMirman_res f δ z a - y.1 0 := sub_nonneg.2 hy
    have hc' : 0 ≤ brockMirman_res f δ z a' - y'.1 0 := sub_nonneg.2 hy'
    have hu := h.u_concave.2 (mem_Ici.2 hc) (mem_Ici.2 hc') h0.le (by linarith : 0 ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hu
    have hmix := hres_conc z a a' θ ha ha' h0.le h1.le
    have hmid : 0 ≤ θ * (brockMirman_res f δ z a - y.1 0) +
        (1 - θ) * (brockMirman_res f δ z a' - y'.1 0) := by
      have := mul_nonneg h0.le hc; have := mul_nonneg (by linarith : 0 ≤ 1 - θ) hc'; linarith
    have hle : θ * (brockMirman_res f δ z a - y.1 0) +
        (1 - θ) * (brockMirman_res f δ z a' - y'.1 0) ≤
        brockMirman_res f δ z (θ * a + (1 - θ) * a') - (θ * y.1 0 + (1 - θ) * y'.1 0) := by
      linarith
    refine ⟨hu.trans (h.u_strictMono.monotoneOn (mem_Ici.2 hmid)
      (mem_Ici.2 (hmid.trans hle)) hle), fun hne => ?_⟩
    have hne' : a ≠ a' := fun e => hne (brockMirman_ext e)
    have hstrict := (brockMirman_res_strictConcave h z).2 (mem_Ici.2 ha) (mem_Ici.2 ha') hne' h0
      (by linarith : 0 < 1 - θ) (by ring)
    simp only [smul_eq_mul] at hstrict
    have hlt : θ * (brockMirman_res f δ z a - y.1 0) +
        (1 - θ) * (brockMirman_res f δ z a' - y'.1 0) <
        brockMirman_res f δ z (θ * a + (1 - θ) * a') - (θ * y.1 0 + (1 - θ) * y'.1 0) := by
      linarith
    exact hu.trans_lt (h.u_strictMono (mem_Ici.2 hmid) (mem_Ici.2 (hmid.trans hlt.le)) hlt)
  · change (cmb (brockMirman_SX_convex kbar) h0 h1 y y').1 0 ≤
      brockMirman_res f δ z ((cmb (brockMirman_SX_convex kbar) h0 h1 x x').1 0)
    rw [brockMirman_cmb_apply, brockMirman_cmb_apply]
    change y.1 0 ≤ brockMirman_res f δ z (x.1 0) at hy
    change y'.1 0 ≤ brockMirman_res f δ z (x'.1 0) at hy'
    have := hres_conc z (x.1 0) (x'.1 0) θ (brockMirman_mem x).1 (brockMirman_mem x').1 h0 h1
    have := mul_le_mul_of_nonneg_left hy h0
    have := mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ 1 - θ)
    linarith

/-- **Assumption 16.4 holds**: `U` is strictly increasing in `k` and `G` is monotone in `k`. -/
theorem brockMirman_assumption_16_4 (h : brockMirman_Hyp u f δ kbar) :
    assumption_16_4 (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) := by
  refine ⟨fun x x' y z hlt hy => ?_, fun x x' z hle y hy => ?_⟩
  · rw [brockMirman_lt_iff] at hlt
    change y.1 0 ≤ brockMirman_res f δ z (x.1 0) at hy
    have hr := brockMirman_res_strictMono h z (mem_Ici.2 (brockMirman_mem x).1)
      (mem_Ici.2 (brockMirman_mem x').1) hlt
    simp only [brockMirman_U]
    exact h.u_strictMono (mem_Ici.2 (sub_nonneg.2 hy)) (mem_Ici.2 (by linarith)) (by linarith)
  · rw [brockMirman_le_iff] at hle
    change y.1 0 ≤ brockMirman_res f δ z (x.1 0) at hy
    change y.1 0 ≤ brockMirman_res f δ z (x'.1 0)
    exact hy.trans ((brockMirman_res_strictMono h z).monotoneOn
      (mem_Ici.2 (brockMirman_mem x).1) (mem_Ici.2 (brockMirman_mem x').1) hle)

/-- **Assumption 16.6 holds** for a monotone chain: `G` and `U` increase in `z` (higher `z` means
higher output at every `k`). -/
theorem brockMirman_assumption_16_6 (h : brockMirman_Hyp u f δ kbar) {q : Fin N → Fin N → ℝ}
    (hchain : assumption_16_6_iii q) :
    assumption_16_6 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) := by
  refine ⟨fun x z z' hzz y hy => ?_, fun x y z z' hzz hy => ?_, hchain⟩
  · change y.1 0 ≤ brockMirman_res f δ z (x.1 0) at hy
    change y.1 0 ≤ brockMirman_res f δ z' (x.1 0)
    exact hy.trans ((brockMirman_res_mono_z h (brockMirman_mem x).1).monotone hzz)
  · change y.1 0 ≤ brockMirman_res f δ z (x.1 0) at hy
    have hr := brockMirman_res_mono_z h (brockMirman_mem x).1 hzz
    simp only [brockMirman_U]
    exact h.u_strictMono (mem_Ici.2 (sub_nonneg.2 hy)) (mem_Ici.2 (by linarith)) (by linarith)

end Assumptions

section Proposition171

variable {N : ℕ} {u : ℝ → ℝ} {f : Fin N → ℝ → ℝ} {δ kbar β : ℝ} {q : Fin N → Fin N → ℝ}

/-- **Acemoglu, Proposition 17.1, MS p. 648** (with `u` finite and continuous at `c = 0`, which
the cited Theorems 16.1–16.7 need: they assume a bounded return). On `X = [0, k̄]` (the proof's
compact set is `[0, k̄]`, not the printed `(0, k̄)`) the Bellman equation (17.4) has a bounded
solution `V`, the only bounded one; `V = V*` (the sequence problem's value); `V` is strictly
increasing in `k` and in `z` and strictly concave in `k`; the maximiser is a single point
`π(k, z)`, `π` is continuous, and the plan `k(t + 1) = π(k(t), z(t))` is optimal. From Theorems
16.3, 16.4, 16.5 and 16.7 of Chapter 16. -/
theorem proposition_17_1 (hq : finiteChain_IsTransition q) (hchain : assumption_16_6_iii q)
    (h : brockMirman_Hyp u f δ kbar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : brockMirman_SX kbar × Fin N →ᵇ ℝ,
      stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V ∧
      (∀ W : brockMirman_SX kbar × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) →
        stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β W →
          W = V) ∧
      (∀ x z, stochBellman_Vstar q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β x z =
        V (x, z)) ∧
      (∀ z, StrictMono fun x => V (x, z)) ∧ (∀ x, StrictMono fun z => V (x, z)) ∧
      (∀ z, IsStrictConcaveS (brockMirman_SX_convex kbar) fun x => V (x, z)) ∧
      ∃ pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar, Continuous pol ∧
        (∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
          {pol s}) ∧
        ∀ x₀ z₀, (stochBellman_Ubar q (brockMirman_U u f δ kbar) β x₀ z₀
          (stochBellman_genPlan x₀ z₀ pol) : EReal) =
            stochBellman_Vstar q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β x₀ z₀ := by
  have h162 := brockMirman_assumption_16_2 h
  have : Nonempty (brockMirman_SX kbar) := ⟨brockMirman_pt h.kbar_nonneg 0⟩
  obtain ⟨V, hB2, huniq, hstar, -⟩ := theorem_16_3 hq h162 hβ0 hβ1
  have hVb : ∃ B, ∀ s, |V s| ≤ B :=
    ⟨‖V‖, fun s => by rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm s⟩
  obtain ⟨pol, hπc, hV', hopt, -⟩ :=
    theorem_16_4 hq h162 hβ0 hβ1 (brockMirman_assumption_16_3 h)
  exact ⟨V, hB2, huniq, hstar,
    fun z => theorem_16_5 hq h162 hβ0 hβ1 (brockMirman_assumption_16_4 h) hVb hB2 z,
    fun x => theorem_16_7 hq h162 hβ0 hβ1 (brockMirman_assumption_16_6 h hchain) hVb hB2 x,
    (hV' V hVb hB2).1, pol, hπc, (hV' V hVb hB2).2, hopt⟩

end Proposition171

section LineLemmas

/-- **The four-point argument** behind Proposition 17.2. Let `u` be strictly concave on
`[0, M]`, `X₁ < X₂ ≤ M`, `r₁ ≤ X₁`, `0 ≤ r₂`, and let `r_i` be a best choice of
`r ↦ u(X_i − r) + w(r)`
against the other (`w_i = w(r_i)`): `r₁` beats `r₂` at `X₁` when `r₂` is feasible there, and
`r₂` beats `r₁` at `X₂`. Then `r₁ ≤ r₂`. -/
theorem brockMirman_argmax_le {u : ℝ → ℝ} {M : ℝ} (hu : StrictConcaveOn ℝ (Icc 0 M) u)
    {X₁ X₂ r₁ r₂ w₁ w₂ : ℝ} (hX : X₁ < X₂) (hXM : X₂ ≤ M) (hr₁X : r₁ ≤ X₁)
    (hr₂ : 0 ≤ r₂) (h₁ : r₂ < r₁ → u (X₁ - r₂) + w₂ ≤ u (X₁ - r₁) + w₁)
    (h₂ : u (X₂ - r₁) + w₁ ≤ u (X₂ - r₂) + w₂) : r₁ ≤ r₂ := by
  by_contra hlt
  have hlt : r₂ < r₁ := lt_of_not_ge hlt
  have h1 := h₁ hlt
  have hD : 0 < X₂ - r₂ - (X₁ - r₁) := by linarith
  have hl : 0 < (X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) := div_pos (by linarith) hD
  have hm : 0 < (r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁)) := div_pos (by linarith) hD
  have hlm : (X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) + (r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁)) = 1 := by
    field_simp; ring
  have ha : X₁ - r₁ ∈ Icc 0 M := ⟨by linarith, by linarith⟩
  have hd : X₂ - r₂ ∈ Icc 0 M := ⟨by linarith, by linarith⟩
  have hne : X₁ - r₁ ≠ X₂ - r₂ := by intro e; linarith
  have s1 := hu.2 ha hd hne hl hm hlm
  have s2 := hu.2 ha hd hne hm hl (by linarith)
  simp only [smul_eq_mul] at s1 s2
  have e1 : (X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) * (X₁ - r₁) +
      (r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁)) * (X₂ - r₂) = X₁ - r₂ := by field_simp; ring
  have e2 : (r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁)) * (X₁ - r₁) +
      (X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) * (X₂ - r₂) = X₂ - r₁ := by field_simp; ring
  rw [e1] at s1
  rw [e2] at s2
  have e3 : (X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) * u (X₁ - r₁) +
      (r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁)) * u (X₂ - r₂) +
      ((r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁)) * u (X₁ - r₁) +
      (X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) * u (X₂ - r₂)) = u (X₁ - r₁) + u (X₂ - r₂) := by
    have : ((X₂ - X₁) / (X₂ - r₂ - (X₁ - r₁)) + (r₁ - r₂) / (X₂ - r₂ - (X₁ - r₁))) *
        (u (X₁ - r₁) + u (X₂ - r₂)) = u (X₁ - r₁) + u (X₂ - r₂) := by rw [hlm, one_mul]
    linarith
  linarith

/-- **First-order condition on the line.** If `r₀ ∈ (0, X)` maximises `r ↦ u(X − r) + W(r)` over
`(0, X)`, `u` has derivative `u′` at `X − r₀` and `W` has derivative `d` at `r₀`, then
`u′ = d`. -/
theorem brockMirman_foc {u W : ℝ → ℝ} {X r₀ u' d : ℝ} (h0 : 0 < r₀) (hr : r₀ < X)
    (hu : HasDerivAt u u' (X - r₀)) (hW : HasDerivAt W d r₀)
    (hmax : ∀ r, 0 < r → r < X → u (X - r) + W r ≤ u (X - r₀) + W r₀) : u' = d := by
  have hd : HasDerivAt (fun r => u (X - r) + W r) (u' * (-1) + d) r₀ :=
    (hu.comp r₀ ((hasDerivAt_id r₀).const_sub X)).add hW
  have hloc : IsLocalMax (fun r => u (X - r) + W r) r₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds h0 hr) fun r hr => hmax r hr.1 hr.2
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **Strictness from the first-order condition.** If the same interior `r₀` maximised
`u(X_i − r) + W(r)` for `X₁ < X₂`, with `u′` strictly decreasing and `W` differentiable at `r₀`,
then `u′(X₁ − r₀) = W′(r₀) = u′(X₂ − r₀)`, a contradiction. -/
theorem brockMirman_foc_strict {u u' W : ℝ → ℝ} {X₁ X₂ r₀ d : ℝ}
    (hu' : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hanti : StrictAntiOn u' (Ioi 0)) (hX : X₁ < X₂)
    (h0 : 0 < r₀) (hr : r₀ < X₁) (hW : HasDerivAt W d r₀)
    (hmax₁ : ∀ r, 0 < r → r < X₁ → u (X₁ - r) + W r ≤ u (X₁ - r₀) + W r₀)
    (hmax₂ : ∀ r, 0 < r → r < X₂ → u (X₂ - r) + W r ≤ u (X₂ - r₀) + W r₀) : False := by
  have e1 := brockMirman_foc h0 hr (hu' _ (by linarith)) hW hmax₁
  have e2 := brockMirman_foc h0 (by linarith) (hu' _ (by linarith)) hW hmax₂
  have := hanti (mem_Ioi.2 (by linarith : (0 : ℝ) < X₁ - r₀))
    (mem_Ioi.2 (by linarith : (0 : ℝ) < X₂ - r₀)) (by linarith)
  linarith

end LineLemmas

section Proposition172

variable {N : ℕ} {u : ℝ → ℝ} {f : Fin N → ℝ → ℝ} {δ kbar β : ℝ} {q : Fin N → Fin N → ℝ}

theorem brockMirman_rhs_eq (V : brockMirman_SX kbar × Fin N → ℝ) (s : brockMirman_SX kbar × Fin N)
    (y : brockMirman_SX kbar) :
    stochBellman_rhs q (brockMirman_U u f δ kbar) β V s y =
      u (brockMirman_res f δ s.2 (s.1.1 0) - y.1 0) + β * finiteChain_E q (fun j => V (y, j)) s.2 :=
  rfl

theorem brockMirman_policy_spec {V : brockMirman_SX kbar × Fin N → ℝ}
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) (s : brockMirman_SX kbar × Fin N) :
    (pol s).1 0 ≤ brockMirman_res f δ s.2 (s.1.1 0) ∧
      V s = stochBellman_rhs q (brockMirman_U u f δ kbar) β V s (pol s) := by
  have : pol s ∈ stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s :=
    by rw [hpol s]; exact mem_singleton _
  exact this

theorem brockMirman_rhs_le {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    (s : brockMirman_SX kbar × Fin N) {y : brockMirman_SX kbar}
    (hy : y.1 0 ≤ brockMirman_res f δ s.2 (s.1.1 0)) :
    stochBellman_rhs q (brockMirman_U u f δ kbar) β V s y ≤ V s :=
  (hV s).1 ⟨y, hy, rfl⟩

/-- **Monotone comparison of policies.** If state `s₂` has at least the resources of `s₁` and the
same conditional distribution of `z′` (`E[· | s₁] = E[· | s₂]`), then `π(s₁) ≤ π(s₂)` (`u` strictly
concave). -/
theorem brockMirman_policy_le (h : brockMirman_Hyp u f δ kbar) (hu : StrictConcaveOn ℝ (Ici 0) u)
    {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) {s₁ s₂ : brockMirman_SX kbar × Fin N}
    (hX : brockMirman_res f δ s₁.2 (s₁.1.1 0) ≤ brockMirman_res f δ s₂.2 (s₂.1.1 0))
    (hE : ∀ g, finiteChain_E q g s₁.2 = finiteChain_E q g s₂.2) : pol s₁ ≤ pol s₂ := by
  rcases hX.eq_or_lt with heq | hlt
  · -- equal resources: identical problems
    have hG : brockMirman_G f δ kbar s₁ = brockMirman_G f δ kbar s₂ := by
      ext y; change y.1 0 ≤ _ ↔ y.1 0 ≤ _; rw [heq]
    have hR : ∀ y, stochBellman_rhs q (brockMirman_U u f δ kbar) β V s₁ y =
        stochBellman_rhs q (brockMirman_U u f δ kbar) β V s₂ y := fun y => by
      rw [brockMirman_rhs_eq, brockMirman_rhs_eq, heq, hE]
    have himg : stochBellman_rhs q (brockMirman_U u f δ kbar) β V s₁ '' brockMirman_G f δ kbar s₁ =
        stochBellman_rhs q (brockMirman_U u f δ kbar) β V s₂ '' brockMirman_G f δ kbar s₂ := by
      rw [hG]; exact image_congr fun y _ => hR y
    have hVV : V s₁ = V s₂ := (hV s₁).unique (himg ▸ hV s₂)
    have hP : stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s₁ =
        stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s₂ := by
      ext y
      change y ∈ brockMirman_G f δ kbar s₁ ∧ V s₁ = _ ↔ y ∈ brockMirman_G f δ kbar s₂ ∧ V s₂ = _
      rw [hG, hVV, hR]
    rw [hpol, hpol, singleton_eq_singleton_iff] at hP
    exact hP.le
  · rw [brockMirman_le_iff]
    obtain ⟨hp1, hv1⟩ := brockMirman_policy_spec hpol s₁
    obtain ⟨hp2, hv2⟩ := brockMirman_policy_spec hpol s₂
    refine brockMirman_argmax_le (hu.subset Icc_subset_Ici_self (convex_Icc 0 kbar)) hlt
      (brockMirman_res_le h s₂.2 s₂.1) hp1
      (brockMirman_mem (pol s₂)).1 (w₁ := β * finiteChain_E q (fun j => V (pol s₁, j)) s₁.2)
      (w₂ := β * finiteChain_E q (fun j => V (pol s₂, j)) s₁.2) (fun h21 => ?_) ?_
    · have := brockMirman_rhs_le hV s₁ (y := pol s₂) (by linarith)
      rw [hv1] at this
      exact this
    · have := brockMirman_rhs_le hV s₂ (y := pol s₁) (by linarith)
      rw [hv2, brockMirman_rhs_eq, brockMirman_rhs_eq, ← hE, ← hE] at this
      exact this

/-- **Acemoglu, Proposition 17.2, MS p. 648, in `k` (weak form, any chain).** With `u` strictly
concave, the policy `π(k, z)` of the bounded solution of (17.4) is nondecreasing in `k`. -/
theorem proposition_17_2_mono_k (h : brockMirman_Hyp u f δ kbar)
    (hu : StrictConcaveOn ℝ (Ici 0) u) {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) (z : Fin N) : Monotone fun x => pol (x, z) := fun x x' hxx =>
  brockMirman_policy_le h hu hV hpol ((brockMirman_res_strictMono h z).monotoneOn
    (mem_Ici.2 (brockMirman_mem x).1) (mem_Ici.2 (brockMirman_mem x').1)
    (brockMirman_le_iff.1 hxx)) fun _ => rfl

/-- **Strict comparison of policies.** As `brockMirman_policy_le`, with strictly more resources at
`s₂`, an interior policy at `s₁` (`0 < π(s₁) < f + (1 − δ)k`), `u′` strictly decreasing and
`r ↦ E[V(r, z′) | z]` differentiable at `π(s₁)`: then `π(s₁) < π(s₂)`. -/
theorem brockMirman_policy_lt (h : brockMirman_Hyp u f δ kbar) (hu : StrictConcaveOn ℝ (Ici 0) u)
    {u' : ℝ → ℝ} (hu' : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hanti : StrictAntiOn u' (Ioi 0))
    {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) {s₁ s₂ : brockMirman_SX kbar × Fin N}
    (hX : brockMirman_res f δ s₁.2 (s₁.1.1 0) < brockMirman_res f δ s₂.2 (s₂.1.1 0))
    (hE : ∀ g, finiteChain_E q g s₁.2 = finiteChain_E q g s₂.2) (hint0 : 0 < (pol s₁).1 0)
    (hint1 : (pol s₁).1 0 < brockMirman_res f δ s₁.2 (s₁.1.1 0)) {d : ℝ}
    (hW : HasDerivAt (fun r => finiteChain_E q (fun j => V (brockMirman_pt h.kbar_nonneg r, j))
      s₁.2) d ((pol s₁).1 0)) : pol s₁ < pol s₂ := by
  refine lt_of_le_of_ne (brockMirman_policy_le h hu hV hpol hX.le hE) fun heq => ?_
  have hk := h.kbar_nonneg
  set r₀ := (pol s₁).1 0
  have hy : brockMirman_pt hk r₀ = pol s₁ := brockMirman_pt_self hk _
  set W : ℝ → ℝ := fun r => β * finiteChain_E q (fun j => V (brockMirman_pt hk r, j)) s₁.2
  have hmax : ∀ s : brockMirman_SX kbar × Fin N, pol s = pol s₁ →
      (∀ g, finiteChain_E q g s.2 = finiteChain_E q g s₁.2) →
      ∀ r, 0 < r → r < brockMirman_res f δ s.2 (s.1.1 0) →
        u (brockMirman_res f δ s.2 (s.1.1 0) - r) + W r ≤
          u (brockMirman_res f δ s.2 (s.1.1 0) - r₀) + W r₀ := by
    intro s hs hEs r hr0 hr1
    have hrI : r ∈ Icc 0 kbar := ⟨hr0.le, hr1.le.trans (brockMirman_res_le h s.2 s.1)⟩
    have hle := brockMirman_rhs_le hV s (y := brockMirman_pt hk r)
      (by rw [brockMirman_pt_apply hk hrI]; exact hr1.le)
    obtain ⟨-, hv⟩ := brockMirman_policy_spec hpol s
    rw [hv, brockMirman_rhs_eq, brockMirman_rhs_eq, brockMirman_pt_apply hk hrI, hs, hEs,
      hEs] at hle
    simp only [W, hy]
    exact hle
  exact brockMirman_foc_strict hu' hanti hX hint0 hint1 (hW.const_mul β)
    (hmax s₁ rfl fun _ => rfl) (hmax s₂ heq.symm fun g => (hE g).symm)

/-- **Acemoglu, Proposition 17.2, MS p. 648, in `k` (strict form).** Under the hypotheses the
book's proof uses — `u′` strictly decreasing, the policy interior at `(k, z)`, and
`E[V(·, z′) | z]` differentiable at `π(k, z)` — the policy is strictly increasing in `k`:
`k < k′` implies `π(k, z) < π(k′, z)`. -/
theorem proposition_17_2_strict_k (h : brockMirman_Hyp u f δ kbar)
    (hu : StrictConcaveOn ℝ (Ici 0) u) {u' : ℝ → ℝ} (hu' : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hanti : StrictAntiOn u' (Ioi 0)) {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) {x x' : brockMirman_SX kbar} {z : Fin N} (hxx : x < x')
    (hint0 : 0 < (pol (x, z)).1 0) (hint1 : (pol (x, z)).1 0 < brockMirman_res f δ z (x.1 0))
    {d : ℝ} (hW : HasDerivAt (fun r => finiteChain_E q
      (fun j => V (brockMirman_pt h.kbar_nonneg r, j)) z) d ((pol (x, z)).1 0)) :
    pol (x, z) < pol (x', z) :=
  brockMirman_policy_lt h hu hu' hanti hV hpol (s₁ := (x, z)) (s₂ := (x', z))
    (brockMirman_res_strictMono h z (mem_Ici.2 (brockMirman_mem x).1)
      (mem_Ici.2 (brockMirman_mem x').1) (brockMirman_lt_iff.1 hxx)) (fun _ => rfl) hint0 hint1 hW

/-- I.i.d. shocks: the distribution of `z′` does not depend on `z` (`q_{jj₁} = q_{jj₂}`). -/
def brockMirman_IsIID (q : Fin N → Fin N → ℝ) : Prop := ∀ j j₁ j₂, q j j₁ = q j j₂

theorem brockMirman_IsIID_E {q : Fin N → Fin N → ℝ} (hiid : brockMirman_IsIID q)
    (g : Fin N → ℝ) (j₁ j₂ : Fin N) : finiteChain_E q g j₁ = finiteChain_E q g j₂ := by
  simp only [finiteChain_E, hiid _ j₁ j₂]

/-- **Acemoglu, Proposition 17.2, MS p. 648, in `z` (corrected: i.i.d. shocks).** With i.i.d.
shocks the policy depends on `(k, z)` only through resources `f(k, z) + (1 − δ)k`, and is
nondecreasing in them; in particular it is nondecreasing in `z`. (For a persistent chain the
proof's argument for `z` fails: `proposition_17_2_crossing_example`.) -/
theorem proposition_17_2_iid (h : brockMirman_Hyp u f δ kbar) (hu : StrictConcaveOn ℝ (Ici 0) u)
    (hiid : brockMirman_IsIID q) {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) :
    (∀ s₁ s₂ : brockMirman_SX kbar × Fin N,
      brockMirman_res f δ s₁.2 (s₁.1.1 0) ≤ brockMirman_res f δ s₂.2 (s₂.1.1 0) →
        pol s₁ ≤ pol s₂) ∧
      ∀ x, Monotone fun z => pol (x, z) := by
  have hres : ∀ s₁ s₂ : brockMirman_SX kbar × Fin N,
      brockMirman_res f δ s₁.2 (s₁.1.1 0) ≤ brockMirman_res f δ s₂.2 (s₂.1.1 0) →
        pol s₁ ≤ pol s₂ := fun s₁ s₂ hX =>
    brockMirman_policy_le h hu hV hpol hX fun g => brockMirman_IsIID_E hiid g _ _
  exact ⟨hres, fun x z z' hzz => hres (x, z) (x, z')
    ((brockMirman_res_mono_z h (brockMirman_mem x).1).monotone hzz)⟩

/-- **Acemoglu, Proposition 17.2, MS p. 648, in `z` (strict, i.i.d. shocks).** With i.i.d. shocks,
`u′` strictly decreasing, an interior policy at `(k, z)` and `E[V(·, z′)]` differentiable at
`π(k, z)`: `z < z′` implies `π(k, z) < π(k, z′)`. -/
theorem proposition_17_2_iid_strict (h : brockMirman_Hyp u f δ kbar)
    (hu : StrictConcaveOn ℝ (Ici 0) u) {u' : ℝ → ℝ} (hu' : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hanti : StrictAntiOn u' (Ioi 0)) (hiid : brockMirman_IsIID q)
    {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) {x : brockMirman_SX kbar} {z z' : Fin N} (hzz : z < z')
    (hint0 : 0 < (pol (x, z)).1 0) (hint1 : (pol (x, z)).1 0 < brockMirman_res f δ z (x.1 0))
    {d : ℝ} (hW : HasDerivAt (fun r => finiteChain_E q
      (fun j => V (brockMirman_pt h.kbar_nonneg r, j)) z) d ((pol (x, z)).1 0)) :
    pol (x, z) < pol (x, z') :=
  brockMirman_policy_lt h hu hu' hanti hV hpol (s₁ := (x, z)) (s₂ := (x, z'))
    (brockMirman_res_mono_z h (brockMirman_mem x).1 hzz)
    (fun g => brockMirman_IsIID_E hiid g _ _) hint0 hint1 hW

end Proposition172

section Consumption

variable {N : ℕ} {u : ℝ → ℝ} {f : Fin N → ℝ → ℝ} {δ kbar β : ℝ} {q : Fin N → Fin N → ℝ}

theorem brockMirman_cmb_pt (hk : 0 ≤ kbar) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {r r' : ℝ}
    (hr : r ∈ Icc 0 kbar) (hr' : r' ∈ Icc 0 kbar) :
    cmb (brockMirman_SX_convex kbar) h0 h1 (brockMirman_pt hk r) (brockMirman_pt hk r') =
      brockMirman_pt hk (θ * r + (1 - θ) * r') := by
  have hm : θ * r + (1 - θ) * r' ∈ Icc 0 kbar :=
    ⟨by nlinarith [hr.1, hr'.1], by nlinarith [hr.2, hr'.2]⟩
  refine brockMirman_ext ?_
  rw [brockMirman_cmb_apply, brockMirman_pt_apply hk hr, brockMirman_pt_apply hk hr',
    brockMirman_pt_apply hk hm]

/-- A strictly concave `V(·, z)` on `X` gives a strictly concave slice `r ↦ V(r, z)` on
`[0, k̄]`. -/
theorem brockMirman_slice_strictConcave (hk : 0 ≤ kbar) {V : brockMirman_SX kbar × Fin N → ℝ}
    {z : Fin N} (hconc : IsStrictConcaveS (brockMirman_SX_convex kbar) fun x => V (x, z)) :
    StrictConcaveOn ℝ (Icc 0 kbar) fun r => V (brockMirman_pt hk r, z) := by
  refine ⟨convex_Icc 0 kbar, fun r hr r' hr' hne a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hne' : brockMirman_pt hk r ≠ brockMirman_pt hk r' := fun e => hne (by
    have := congrArg (fun x : brockMirman_SX kbar => x.1 0) e
    simpa only [brockMirman_pt_apply hk hr, brockMirman_pt_apply hk hr'] using this)
  have := hconc _ _ hne' a ha (by linarith)
  rw [brockMirman_cmb_pt hk ha.le (by linarith) hr hr'] at this
  simpa only [smul_eq_mul] using this

/-- The continuation value `W(r) = βE[V(r, z′) | z]` is strictly concave on `[0, k̄]` when every
`V(·, z′)` is (`β > 0`; some transition probability from `z` is positive). -/
theorem brockMirman_W_strictConcave (hq : finiteChain_IsTransition q) (hk : 0 ≤ kbar)
    (hβ0 : 0 < β) {V : brockMirman_SX kbar × Fin N → ℝ}
    (hconc : ∀ j, IsStrictConcaveS (brockMirman_SX_convex kbar) fun x => V (x, j)) (z : Fin N) :
    StrictConcaveOn ℝ (Icc 0 kbar)
      fun r => β * finiteChain_E q (fun j => V (brockMirman_pt hk r, j)) z := by
  refine ⟨convex_Icc 0 kbar, fun r hr r' hr' hne a b ha hb hab => ?_⟩
  have hj : ∀ j, a * V (brockMirman_pt hk r, j) + b * V (brockMirman_pt hk r', j) <
      V (brockMirman_pt hk (a * r + b * r'), j) := fun j => by
    have := (brockMirman_slice_strictConcave hk (hconc j)).2 hr hr' hne ha hb hab
    simpa only [smul_eq_mul] using this
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun j => q j z) (by rw [hq.2 z]; exact one_ne_zero)
  have hpos : 0 < q j₀ z := lt_of_le_of_ne (hq.1 j₀ z) (Ne.symm hj₀)
  have hsum : ∑ j, q j z * (a * V (brockMirman_pt hk r, j) + b * V (brockMirman_pt hk r', j)) <
      ∑ j, q j z * V (brockMirman_pt hk (a * r + b * r'), j) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hj j).le (hq.1 j z))
      ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hj j₀) hpos⟩
  have e : a * (β * finiteChain_E q (fun j => V (brockMirman_pt hk r, j)) z) +
      b * (β * finiteChain_E q (fun j => V (brockMirman_pt hk r', j)) z) =
      β * ∑ j, q j z * (a * V (brockMirman_pt hk r, j) + b * V (brockMirman_pt hk r', j)) := by
    simp only [finiteChain_E, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [smul_eq_mul]
  rw [e]
  exact mul_lt_mul_of_pos_left hsum hβ0

/-- **Monotone comparison of consumption.** As `brockMirman_policy_le`, with `W = βE[V(·, z′) | z]`
strictly concave: consumption `f + (1 − δ)k − π` is no lower at `s₂` than at `s₁`. -/
theorem brockMirman_cons_le (h : brockMirman_Hyp u f δ kbar) (hu : StrictConcaveOn ℝ (Ici 0) u)
    {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) {s₁ s₂ : brockMirman_SX kbar × Fin N}
    (hW : StrictConcaveOn ℝ (Icc 0 kbar)
      fun r => β * finiteChain_E q (fun j => V (brockMirman_pt h.kbar_nonneg r, j)) s₁.2)
    (hX : brockMirman_res f δ s₁.2 (s₁.1.1 0) ≤ brockMirman_res f δ s₂.2 (s₂.1.1 0))
    (hE : ∀ g, finiteChain_E q g s₁.2 = finiteChain_E q g s₂.2) :
    brockMirman_res f δ s₁.2 (s₁.1.1 0) - (pol s₁).1 0 ≤
      brockMirman_res f δ s₂.2 (s₂.1.1 0) - (pol s₂).1 0 := by
  have hk := h.kbar_nonneg
  rcases hX.eq_or_lt with heq | hlt
  · have h12 := brockMirman_policy_le h hu hV hpol hX hE
    have h21 := brockMirman_policy_le h hu hV hpol heq.symm.le fun g => (hE g).symm
    rw [heq, le_antisymm h12 h21]
  obtain ⟨hp1, hv1⟩ := brockMirman_policy_spec hpol s₁
  obtain ⟨hp2, hv2⟩ := brockMirman_policy_spec hpol s₂
  set X₁ := brockMirman_res f δ s₁.2 (s₁.1.1 0)
  set X₂ := brockMirman_res f δ s₂.2 (s₂.1.1 0)
  have hX₂ : X₂ ≤ kbar := brockMirman_res_le h s₂.2 s₂.1
  obtain ⟨hy1a, hy1b⟩ := brockMirman_mem (pol s₁)
  obtain ⟨hy2a, hy2b⟩ := brockMirman_mem (pol s₂)
  set W : ℝ → ℝ := fun r => β * finiteChain_E q (fun j => V (brockMirman_pt hk r, j)) s₁.2
  have hW1 : W (X₁ - (X₁ - (pol s₁).1 0)) = β * finiteChain_E q (fun j => V (pol s₁, j)) s₁.2 := by
    simp only [W, sub_sub_cancel, brockMirman_pt_self]
  have hW2 : W (X₂ - (X₂ - (pol s₂).1 0)) = β * finiteChain_E q (fun j => V (pol s₂, j)) s₂.2 := by
    simp only [W, sub_sub_cancel, brockMirman_pt_self, hE]
  refine brockMirman_argmax_le hW hlt hX₂ (by linarith) (by linarith)
    (w₁ := u (X₁ - (pol s₁).1 0)) (w₂ := u (X₂ - (pol s₂).1 0)) (fun hc => ?_) ?_
  · have hrI : X₁ - (X₂ - (pol s₂).1 0) ∈ Icc 0 kbar := ⟨by linarith, by linarith⟩
    have hle := brockMirman_rhs_le hV s₁ (y := brockMirman_pt hk (X₁ - (X₂ - (pol s₂).1 0)))
      (by rw [brockMirman_pt_apply hk hrI]; linarith)
    rw [hv1, brockMirman_rhs_eq, brockMirman_rhs_eq, brockMirman_pt_apply hk hrI,
      sub_sub_cancel] at hle
    rw [hW1]
    simp only [W]
    linarith
  · have hrI : X₂ - (X₁ - (pol s₁).1 0) ∈ Icc 0 kbar := ⟨by linarith, by linarith⟩
    have hle := brockMirman_rhs_le hV s₂ (y := brockMirman_pt hk (X₂ - (X₁ - (pol s₁).1 0)))
      (by rw [brockMirman_pt_apply hk hrI]; linarith)
    rw [hv2, brockMirman_rhs_eq, brockMirman_rhs_eq, brockMirman_pt_apply hk hrI,
      sub_sub_cancel] at hle
    rw [hW2]
    simp only [W, hE]
    linarith

/-- **Acemoglu, Exercise 17.1, MS p. 691: sufficient conditions for consumption to increase.**
For the bounded solution of (17.4) (strictly concave in `k` by Proposition 17.1) and `u` strictly
concave, consumption `c(k, z) = f(k, z) + (1 − δ)k − π(k, z)` is nondecreasing in `k` (for any
chain), and nondecreasing in `z` when the shocks are i.i.d. (consumption and saving are both
normal goods out of resources). -/
theorem exercise_17_1 (hq : finiteChain_IsTransition q) (h : brockMirman_Hyp u f δ kbar)
    (hu : StrictConcaveOn ℝ (Ici 0) u) (hβ0 : 0 < β) {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    (hconc : ∀ j, IsStrictConcaveS (brockMirman_SX_convex kbar) fun x => V (x, j))
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) :
    (∀ z, Monotone fun x => brockMirman_res f δ z (x.1 0) - (pol (x, z)).1 0) ∧
      (brockMirman_IsIID q →
        ∀ x, Monotone fun z => brockMirman_res f δ z (x.1 0) - (pol (x, z)).1 0) := by
  have hW := brockMirman_W_strictConcave hq h.kbar_nonneg hβ0 hconc
  refine ⟨fun z x x' hxx => ?_, fun hiid x z z' hzz => ?_⟩
  · exact brockMirman_cons_le h hu hV hpol (s₁ := (x, z)) (s₂ := (x', z)) (hW z)
      ((brockMirman_res_strictMono h z).monotoneOn (mem_Ici.2 (brockMirman_mem x).1)
        (mem_Ici.2 (brockMirman_mem x').1) (brockMirman_le_iff.1 hxx)) fun _ => rfl
  · exact brockMirman_cons_le h hu hV hpol (s₁ := (x, z)) (s₂ := (x, z')) (hW z)
      ((brockMirman_res_mono_z h (brockMirman_mem x).1).monotone hzz)
      fun g => brockMirman_IsIID_E hiid g _ _

end Consumption

section NoConvergence

variable {N : ℕ}

/-- **Acemoglu, Exercise 17.4(2), MS p. 692 (and p. 649: "`k(t)` does not typically converge to a
single value").** Let `k(t + 1) = π(k(t), z(t))` with `π(·, z)` continuous. If two shock values
`a`, `b` each occur infinitely often and `π(k*, a) ≠ π(k*, b)` (e.g. `π` strictly increasing in
`z`, Exercise 17.4(1) = Proposition 17.2 under its corrected hypotheses), then `k(t)` does not
converge to `k*`. -/
theorem exercise_17_4_2 {pol : ℝ → Fin N → ℝ} {k : ℕ → ℝ} {zs : ℕ → Fin N}
    (hk : ∀ t, k (t + 1) = pol (k t) (zs t)) {a b : Fin N} {kstar : ℝ}
    (hca : ContinuousAt (fun x => pol x a) kstar) (hcb : ContinuousAt (fun x => pol x b) kstar)
    (hfa : ∃ᶠ t in atTop, zs t = a) (hfb : ∃ᶠ t in atTop, zs t = b)
    (hsep : pol kstar a ≠ pol kstar b) : ¬ Tendsto k atTop (𝓝 kstar) := by
  intro hlim
  have hshift : Tendsto (fun t => k (t + 1)) atTop (𝓝 kstar) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : ∀ c : Fin N, ContinuousAt (fun x => pol x c) kstar → (∃ᶠ t in atTop, zs t = c) →
      pol kstar c = kstar := by
    intro c hc hf
    have hne := frequently_iff_neBot.1 hf
    set l := atTop ⊓ 𝓟 {t | zs t = c}
    have h1 : Tendsto (fun t => pol (k t) c) l (𝓝 (pol kstar c)) :=
      (hc.tendsto.comp hlim).mono_left inf_le_left
    have h2 : Tendsto (fun t => k (t + 1)) l (𝓝 kstar) := hshift.mono_left inf_le_left
    have heq : (fun t => k (t + 1)) =ᶠ[l] fun t => pol (k t) c :=
      mem_inf_of_right (fun t (ht : zs t = c) => by simp only [mem_ofPred_eq, hk, ht])
    exact tendsto_nhds_unique (h2.congr' heq) h1 |>.symm
  exact hsep ((hfix a hca hfa).trans (hfix b hcb hfb).symm)

end NoConvergence

section Euler

variable {N : ℕ} {u : ℝ → ℝ} {f : Fin N → ℝ → ℝ} {δ kbar β : ℝ} {q : Fin N → Fin N → ℝ}

/-- **The envelope condition (Benveniste–Scheinkman, SLP's `theorem_4_10`).** If `V` is concave on
a neighbourhood of `k₀`, lies above `k ↦ u(f(k, z) + (1 − δ)k − y₀) + w` near `k₀` with equality
at `k₀`, `u` has derivative `u′` at `c₀ = f(k₀, z) + (1 − δ)k₀ − y₀` and `f(·, z)` has derivative
`f′` at `k₀`, then `V′(k₀) = u′(c₀)(f′ + 1 − δ)`. -/
theorem brockMirman_envelope {V : ℝ → ℝ} {S : Set ℝ} {z : Fin N} {k₀ y₀ w c' f' : ℝ}
    (hconc : ConcaveOn ℝ S V) (hS : S ∈ 𝓝 k₀)
    (hle : ∀ᶠ k in 𝓝 k₀, u (brockMirman_res f δ z k - y₀) + w ≤ V k)
    (heq : u (brockMirman_res f δ z k₀ - y₀) + w = V k₀)
    (hu : HasDerivAt u c' (brockMirman_res f δ z k₀ - y₀)) (hf : HasDerivAt (f z) f' k₀) :
    HasDerivAt V (c' * (f' + (1 - δ))) k₀ := by
  have h1 : HasDerivAt (fun k => f z k + (1 - δ) * k) (f' + (1 - δ) * 1) k₀ :=
    hf.add ((hasDerivAt_id' k₀).const_mul (1 - δ))
  have hres : HasDerivAt (fun k => brockMirman_res f δ z k - y₀) (f' + (1 - δ)) k₀ := by
    have := h1.sub_const y₀
    rw [mul_one] at this
    exact this
  have hL : HasDerivAt (fun k => u (brockMirman_res f δ z k - y₀) + w) (c' * (f' + (1 - δ))) k₀ :=
    (hu.comp k₀ hres).add_const w
  have := (theorem_4_10 hconc hS hL.hasFDerivAt heq hle).hasDerivAt
  simpa using this

/-- **Acemoglu, Proposition 17.1, MS p. 648: differentiability in `k`.** Let `V` be the bounded
solution of (17.4) (strictly concave, Proposition 17.1) with policy `π`. At `k₀ ∈ (0, k̄)` with
positive consumption `c₀ = f(k₀, z) + (1 − δ)k₀ − π(k₀, z) > 0`, if `u` is differentiable at `c₀`
and `f(·, z)` at `k₀`, then `V(·, z)` is differentiable at `k₀` with
`V′(k₀, z) = u′(c₀)(f′(k₀, z) + 1 − δ)`. (Positive consumption — an interior solution, which
the book obtains from the Inada conditions — is what is needed; `k′ > 0` is not.) -/
theorem proposition_17_1_deriv (h : brockMirman_Hyp u f δ kbar)
    {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {z : Fin N} (hconc : IsStrictConcaveS (brockMirman_SX_convex kbar) fun x => V (x, z))
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) {k₀ : ℝ} (hk0 : 0 < k₀) (hk1 : k₀ < kbar)
    (hc : (pol (brockMirman_pt h.kbar_nonneg k₀, z)).1 0 < brockMirman_res f δ z k₀)
    {c' f' : ℝ}
    (hu : HasDerivAt u c' (brockMirman_res f δ z k₀ -
      (pol (brockMirman_pt h.kbar_nonneg k₀, z)).1 0))
    (hf : HasDerivAt (f z) f' k₀) :
    HasDerivAt (fun k => V (brockMirman_pt h.kbar_nonneg k, z)) (c' * (f' + (1 - δ))) k₀ := by
  have hk := h.kbar_nonneg
  set y₀ := pol (brockMirman_pt hk k₀, z)
  have hI : Icc 0 kbar ∈ 𝓝 k₀ := Icc_mem_nhds hk0 hk1
  have hk₀I : k₀ ∈ Icc 0 kbar := ⟨hk0.le, hk1.le⟩
  have hrc : ContinuousAt (brockMirman_res f δ z) k₀ :=
    ((h.f_cont z).add (continuousOn_const.mul continuousOn_id)).continuousAt (Ici_mem_nhds hk0)
  have hev : ∀ᶠ k in 𝓝 k₀, y₀.1 0 < brockMirman_res f δ z k :=
    hrc.eventually (lt_mem_nhds hc)
  obtain ⟨-, hv⟩ := brockMirman_policy_spec hpol (brockMirman_pt hk k₀, z)
  refine brockMirman_envelope (brockMirman_slice_strictConcave hk hconc).concaveOn hI ?_ ?_ hu hf
    (w := β * finiteChain_E q (fun j => V (y₀, j)) z)
  · filter_upwards [hev, hI] with k hk' hkI
    have hle := brockMirman_rhs_le hV (brockMirman_pt hk k, z) (y := y₀)
      (by rw [brockMirman_pt_apply hk hkI]; exact hk'.le)
    rw [brockMirman_rhs_eq, brockMirman_pt_apply hk hkI] at hle
    exact hle
  · rw [hv, brockMirman_rhs_eq, brockMirman_pt_apply hk hk₀I]

/-- **The first-order condition of (17.4)** (proof of Proposition 17.2, MS p. 648): at an interior
policy `0 < π(k, z) < f + (1 − δ)k`, if each `V(·, z′)` has derivative `V_k(π, z′)` at `π(k, z)`
and `u` has derivative `u′(c)` at consumption `c`, then `u′(c) = βE[V_k(π(k, z), z′) | z]`. -/
theorem brockMirman_bellman_foc (h : brockMirman_Hyp u f δ kbar)
    {V : brockMirman_SX kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V)
    {pol : brockMirman_SX kbar × Fin N → brockMirman_SX kbar}
    (hpol : ∀ s, stochBellman_policy q (brockMirman_G f δ kbar) (brockMirman_U u f δ kbar) β V s =
      {pol s}) (s : brockMirman_SX kbar × Fin N) (hint0 : 0 < (pol s).1 0)
    (hint1 : (pol s).1 0 < brockMirman_res f δ s.2 (s.1.1 0)) {c' : ℝ} {Vk : Fin N → ℝ}
    (hu : HasDerivAt u c' (brockMirman_res f δ s.2 (s.1.1 0) - (pol s).1 0))
    (hVk : ∀ j, HasDerivAt (fun r => V (brockMirman_pt h.kbar_nonneg r, j)) (Vk j) ((pol s).1 0)) :
    c' = β * finiteChain_E q Vk s.2 := by
  have hk := h.kbar_nonneg
  have hy : brockMirman_pt hk ((pol s).1 0) = pol s := brockMirman_pt_self hk _
  have hW : HasDerivAt (fun r => β * finiteChain_E q (fun j => V (brockMirman_pt hk r, j)) s.2)
      (β * finiteChain_E q Vk s.2) ((pol s).1 0) := by
    unfold finiteChain_E
    exact (HasDerivAt.fun_sum fun j _ => (hVk j).const_mul (q j s.2)).const_mul β
  obtain ⟨-, hv⟩ := brockMirman_policy_spec hpol s
  refine brockMirman_foc hint0 hint1 hu hW fun r hr0 hr1 => ?_
  have hrI : r ∈ Icc 0 kbar := ⟨hr0.le, hr1.le.trans (brockMirman_res_le h s.2 s.1)⟩
  have hle := brockMirman_rhs_le hV s (y := brockMirman_pt hk r)
    (by rw [brockMirman_pt_apply hk hrI]; exact hr1.le)
  rw [hv, brockMirman_rhs_eq, brockMirman_rhs_eq, brockMirman_pt_apply hk hrI] at hle
  simp only [hy]
  exact hle

/-- **Acemoglu, (17.5), MS p. 649: the stochastic Euler equation.** With consumption policy
`π^c(k, z) = f(k, z) + (1 − δ)k − π(k, z)`, the first-order condition
`u′(π^c(k, z)) = βE[V_k(π(k, z), z′) | z]` (`brockMirman_bellman_foc`) and the envelope condition
`V_k(k, z) = u′(π^c(k, z))(f′(k, z) + 1 − δ)` (`proposition_17_1_deriv`) give
`u′(π^c(k, z)) = βE[(f′(π(k, z), z′) + 1 − δ)u′(π^c(π(k, z), z′)) | z]`. -/
theorem equation_17_5 {u' : ℝ → ℝ} {pol pc Vk : ℝ → Fin N → ℝ} {fk : Fin N → ℝ → ℝ}
    (hfoc : ∀ k z, u' (pc k z) = β * finiteChain_E q (fun j => Vk (pol k z) j) z)
    (henv : ∀ k z, Vk k z = u' (pc k z) * (fk z k + (1 - δ))) (k : ℝ) (z : Fin N) :
    u' (pc k z) =
      β * finiteChain_E q (fun j => (fk j (pol k z) + (1 - δ)) * u' (pc (pol k z) j)) z := by
  rw [hfoc]
  congr 2
  funext j
  rw [henv, mul_comm]

/-- **Acemoglu, (17.6), MS p. 649.** Along a path `k(t + 1) = π(k(t), z(t))`, (17.5) reads
`u′(c(t)) = βE_t[p(t + 1)u′(c(t + 1))]` with `p(t + 1) = f′(k(t + 1), z(t + 1)) + 1 − δ` the
stochastic gross return on capital and `c(t) = π^c(k(t), z(t))`. -/
theorem equation_17_6 {u' : ℝ → ℝ} {pol pc Vk : ℝ → Fin N → ℝ} {fk : Fin N → ℝ → ℝ}
    (hfoc : ∀ k z, u' (pc k z) = β * finiteChain_E q (fun j => Vk (pol k z) j) z)
    (henv : ∀ k z, Vk k z = u' (pc k z) * (fk z k + (1 - δ))) {k : ℕ → ℝ} {zs : ℕ → Fin N}
    (hk : ∀ t, k (t + 1) = pol (k t) (zs t)) (t : ℕ) :
    u' (pc (k t) (zs t)) =
      β * finiteChain_E q (fun j => (fk j (k (t + 1)) + (1 - δ)) * u' (pc (k (t + 1)) j))
        (zs t) := by
  rw [hk]
  exact equation_17_5 hfoc henv (k t) (zs t)

end Euler

section Instance

/-- **Non-vacuity of the hypotheses of §17.1.** `u = √`, `f(k, z_j) = √k + j` (`j = 0, 1`),
`δ = 1`, `k̄ = 9`, and the i.i.d. (hence monotone) chain `q_{jj′} = 1/2` satisfy `brockMirman_Hyp`;
`u` is strictly concave with strictly decreasing derivative `1/(2√c)`. -/
theorem brockMirman_Hyp_instance :
    brockMirman_Hyp Real.sqrt (fun (j : Fin 2) k => Real.sqrt k + (j : ℕ)) 1 9 ∧
      finiteChain_IsTransition (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∧
      assumption_16_6_iii (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∧
      brockMirman_IsIID (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∧
      StrictConcaveOn ℝ (Ici 0) Real.sqrt ∧
      (∀ c : ℝ, 0 < c → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c) ∧
      StrictAntiOn (fun c => 1 / (2 * Real.sqrt c)) (Ioi 0) := by
  have hsm : StrictMonoOn Real.sqrt (Ici 0) := fun a ha b _ hab =>
    Real.sqrt_lt_sqrt (mem_Ici.1 ha) hab
  have hH : brockMirman_Hyp Real.sqrt (fun (j : Fin 2) k => Real.sqrt k + (j : ℕ)) 1 9 :=
    { delta_nonneg := zero_le_one
      delta_le_one := le_rfl
      kbar_nonneg := by norm_num
      u_cont := Real.continuous_sqrt.continuousOn
      u_strictMono := hsm
      u_concave := Real.strictConcaveOn_sqrt.concaveOn
      f_cont := fun _ => (Real.continuous_sqrt.add continuous_const).continuousOn
      f_strictMono := fun j a ha b hb hab => by
        change Real.sqrt a + _ < Real.sqrt b + _
        linarith [hsm ha hb hab]
      f_strictConcave := fun j =>
        Real.strictConcaveOn_sqrt.add_concaveOn (concaveOn_const _ (convex_Ici 0))
      f_nonneg := fun j => by
        rw [Real.sqrt_zero, zero_add]; exact Nat.cast_nonneg _
      f_strictMono_z := fun k _ a b hab => by
        change Real.sqrt k + _ < Real.sqrt k + _
        have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.2 hab
        linarith
      kbar_max := fun j k _ hk9 => by
        simp only [brockMirman_res, sub_self, zero_mul, add_zero]
        have h3 : Real.sqrt k ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hk9
        have hj : ((j : ℕ) : ℝ) ≤ 1 := by
          have := j.2; exact_mod_cast Nat.lt_succ_iff.1 this
        linarith }
  refine ⟨hH, ⟨fun _ _ => by norm_num, fun j' => by simp⟩,
    fun g _ a b _ => by simp [finiteChain_E], fun _ _ _ => rfl, Real.strictConcaveOn_sqrt,
    fun c hc => Real.hasDerivAt_sqrt hc.ne', fun a ha b _ hab => ?_⟩
  have h1 : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (le_of_lt ha) hab
  have h2 : 0 < Real.sqrt a := Real.sqrt_pos.2 (mem_Ioi.1 ha)
  change 1 / (2 * Real.sqrt b) < 1 / (2 * Real.sqrt a)
  rw [one_div_lt_one_div (by linarith) (by linarith)]
  linarith

end Instance

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Dynamics of the log Brock–Mirman model (Acemoglu, Exercises 17.3, 17.6–17.8; pp. 649–650)

* `exercise_17_6`: the policy `π(k, z) = αβzk^α` satisfies the Euler equation when `z` follows a
  general Markov kernel on `(0, ∞)` (the terms cancel under the integral).
* Ergodicity claims of MS pp. 649–650 in the log example (Exercise 17.7(1)):
  `exercise_17_7_1_log` (`ln k′ = ln(αβ) + ln z + α ln k`), `exercise_17_7_1_forget` (two paths
  driven by the same shocks satisfy `|ln k_t − ln k̃_t| = αᵗ|ln k₀ − ln k̃₀| → 0`: the long-run
  behaviour does not depend on `k(0)`), the ergodic interval `[k_lo, k_hi]` of the steady states
  `(αβz)^{1/(1−α)}` at the extreme shocks: `exercise_17_7_1_grow`, `exercise_17_7_1_decline`,
  `exercise_17_7_1_invariant`, `exercise_17_7_1_contract` (Figure 17.1).
* `exercise_17_7_2`: for the two-state chain that stays put with probability `p`, the history that
  never switches has probability `pᵀ → 1` as `p → 1`; along it the capital stock follows the
  certainty path.
* `exercise_17_8`: no feasible policy `B₀ + B₁k^α` solves (17.5) when `δ < 1`
  (`α = β = δ = 1/2`, one shock state).
* `exercise_17_3_*`: the stochastic Solow model `k′ = sf(k, z) + (1 − δ)k`.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory ProbabilityTheory
open Acemoglu.StochasticDynamicProgramming

section GeneralMarkov

variable {α β : ℝ}

/-- **Acemoglu, Exercise 17.6, MS p. 692.** If `z` follows a general Markov process with kernel
`Q` concentrated on `z′ > 0`, the policy `π(k, z) = αβzk^α` still satisfies the stochastic Euler
equation `1/(zk^α − π) = β∫ αz′π^{α−1}/(z′π^α − π(π, z′)) Q(z, dz′)`: each integrand equals
`α/((1 − αβ)π)`, independent of `z′`. -/
theorem exercise_17_6 (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {z k : ℝ} (hz : 0 < z) (hk : 0 < k)
    (hQ : ∀ᵐ z' ∂(Q z), 0 < z') :
    1 / (z * k ^ α - brockMirman_logPolicy α β z k) =
      β * ∫ z', α * z' * brockMirman_logPolicy α β z k ^ (α - 1) /
        (z' * brockMirman_logPolicy α β z k ^ α -
          brockMirman_logPolicy α β z' (brockMirman_logPolicy α β z k)) ∂(Q z) := by
  have hab : α * β < 1 := by nlinarith
  have hka : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set p := brockMirman_logPolicy α β z k with hpdef
  have hp : 0 < p := by simp only [hpdef, brockMirman_logPolicy]; positivity
  have hae : (fun z' => α * z' * p ^ (α - 1) / (z' * p ^ α - brockMirman_logPolicy α β z' p))
      =ᵐ[Q z] fun _ => α / ((1 - α * β) * p) := by
    filter_upwards [hQ] with z' hz' using brockMirman_euler_term hα0 hα1 hβ1 hz' hp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  simp only [hpdef, brockMirman_logPolicy]
  have h1 : (1 - α * β) ≠ 0 := by linarith
  have h2 : z * k ^ α - α * β * z * k ^ α = (1 - α * β) * (z * k ^ α) := by ring
  rw [h2]
  field_simp

end GeneralMarkov

section Ergodic

variable {α β : ℝ}

/-- **Acemoglu, Exercise 17.7(1), MS p. 692 (log-linear law of motion).** Along the optimal policy
of Example 17.1, `ln k′ = ln(αβ) + ln z + α ln k`. -/
theorem exercise_17_7_1_log (hα0 : 0 < α) (hβ0 : 0 < β) {z k : ℝ} (hz : 0 < z) (hk : 0 < k) :
    Real.log (brockMirman_logPolicy α β z k) =
      Real.log (α * β) + Real.log z + α * Real.log k := by
  unfold brockMirman_logPolicy
  have := Real.rpow_pos_of_pos hk α
  rw [Real.log_mul (by positivity) this.ne', Real.log_mul (by positivity) hz.ne',
    Real.log_rpow hk]

/-- The capital path `k(t + 1) = αβz(t)k(t)^α` driven by a shock sequence `z(t)`, (17.7). -/
noncomputable def brockMirman_path (α β : ℝ) (zs : ℕ → ℝ) (k₀ : ℝ) : ℕ → ℝ
  | 0 => k₀
  | t + 1 => brockMirman_logPolicy α β (zs t) (brockMirman_path α β zs k₀ t)

theorem brockMirman_path_pos (hα0 : 0 < α) (hβ0 : 0 < β) {zs : ℕ → ℝ} (hzs : ∀ t, 0 < zs t)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (t : ℕ) : 0 < brockMirman_path α β zs k₀ t := by
  induction t with
  | zero => exact hk₀
  | succ t ih =>
    simp only [brockMirman_path, brockMirman_logPolicy]
    have := Real.rpow_pos_of_pos ih α
    have := hzs t
    positivity

/-- **Acemoglu, MS pp. 649–650 and Exercise 17.7(1): the long run does not depend on `k(0)`.** Two
capital paths driven by the same shocks from `k₀`, `k̃₀ > 0` satisfy
`|ln k_t − ln k̃_t| = αᵗ |ln k₀ − ln k̃₀|`, which tends to `0` (`0 < α < 1`). This coupling is the
mechanism behind the uniqueness of, and convergence to, the invariant distribution. -/
theorem exercise_17_7_1_forget (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zs : ℕ → ℝ}
    (hzs : ∀ t, 0 < zs t) {k₀ k₀' : ℝ} (hk₀ : 0 < k₀) (hk₀' : 0 < k₀') :
    (∀ t, |Real.log (brockMirman_path α β zs k₀ t) - Real.log (brockMirman_path α β zs k₀' t)| =
      α ^ t * |Real.log k₀ - Real.log k₀'|) ∧
    Tendsto (fun t => |Real.log (brockMirman_path α β zs k₀ t) -
      Real.log (brockMirman_path α β zs k₀' t)|) atTop (𝓝 0) := by
  have h : ∀ t, |Real.log (brockMirman_path α β zs k₀ t) -
      Real.log (brockMirman_path α β zs k₀' t)| = α ^ t * |Real.log k₀ - Real.log k₀'| := by
    intro t
    induction t with
    | zero => simp [brockMirman_path]
    | succ t ih =>
      simp only [brockMirman_path]
      rw [exercise_17_7_1_log hα0 hβ0 (hzs t) (brockMirman_path_pos hα0 hβ0 hzs hk₀ t),
        exercise_17_7_1_log hα0 hβ0 (hzs t) (brockMirman_path_pos hα0 hβ0 hzs hk₀' t)]
      have e : Real.log (α * β) + Real.log (zs t) + α * Real.log (brockMirman_path α β zs k₀ t) -
          (Real.log (α * β) + Real.log (zs t) + α * Real.log (brockMirman_path α β zs k₀' t)) =
          α * (Real.log (brockMirman_path α β zs k₀ t) -
            Real.log (brockMirman_path α β zs k₀' t)) := by ring
      rw [e, abs_mul, abs_of_pos hα0, ih, pow_succ]
      ring
  refine ⟨h, ?_⟩
  simp only [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const
    |Real.log k₀ - Real.log k₀'|

/-- The steady state `(αβz)^{1/(1−α)}` of `k ↦ αβzk^α` at a fixed shock `z`. -/
noncomputable def brockMirman_kSS (α β z : ℝ) : ℝ := (α * β * z) ^ (1 / (1 - α))

theorem brockMirman_log_kSS (hα0 : 0 < α) (hβ0 : 0 < β) {z : ℝ} (hz : 0 < z) :
    Real.log (brockMirman_kSS α β z) = (Real.log (α * β) + Real.log z) / (1 - α) := by
  unfold brockMirman_kSS
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hz.ne']
  ring

theorem brockMirman_kSS_pos (hα0 : 0 < α) (hβ0 : 0 < β) {z : ℝ} (hz : 0 < z) :
    0 < brockMirman_kSS α β z := Real.rpow_pos_of_pos (by positivity) _

/-- **Acemoglu, Exercise 17.7(1) and Figure 17.1: capital grows when it is small.** If
`k < k_lo = (αβz₁)^{1/(1−α)}` (the steady state at the lowest shock), then `k′ > k` whatever the
shock `z ≥ z₁`. -/
theorem exercise_17_7_1_grow (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zlo z k : ℝ}
    (hzlo : 0 < zlo) (hz : zlo ≤ z) (hk : 0 < k) (hlt : k < brockMirman_kSS α β zlo) :
    k < brockMirman_logPolicy α β z k := by
  have hz0 : 0 < z := hzlo.trans_le hz
  have hp : 0 < brockMirman_logPolicy α β z k := by
    unfold brockMirman_logPolicy; have := Real.rpow_pos_of_pos hk α; positivity
  rw [← Real.log_lt_log_iff hk hp, exercise_17_7_1_log hα0 hβ0 hz0 hk]
  rw [← Real.log_lt_log_iff hk (brockMirman_kSS_pos hα0 hβ0 hzlo),
    brockMirman_log_kSS hα0 hβ0 hzlo, lt_div_iff₀ (by linarith)] at hlt
  have := Real.log_le_log hzlo hz
  nlinarith

/-- **Acemoglu, Exercise 17.7(1) and Figure 17.1: capital declines when it is large.** If
`k > k_hi = (αβz_N)^{1/(1−α)}`, then `k′ < k` whatever the shock `z ≤ z_N`. -/
theorem exercise_17_7_1_decline (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zhi z k : ℝ}
    (hz0 : 0 < z) (hz : z ≤ zhi) (hgt : brockMirman_kSS α β zhi < k) :
    brockMirman_logPolicy α β z k < k := by
  have hzhi : 0 < zhi := hz0.trans_le hz
  have hk : 0 < k := (brockMirman_kSS_pos hα0 hβ0 hzhi).trans hgt
  have hp : 0 < brockMirman_logPolicy α β z k := by
    unfold brockMirman_logPolicy; have := Real.rpow_pos_of_pos hk α; positivity
  rw [← Real.log_lt_log_iff hp hk, exercise_17_7_1_log hα0 hβ0 hz0 hk]
  rw [← Real.log_lt_log_iff (brockMirman_kSS_pos hα0 hβ0 hzhi) hk,
    brockMirman_log_kSS hα0 hβ0 hzhi, div_lt_iff₀ (by linarith)] at hgt
  have := Real.log_le_log hz0 hz
  nlinarith

/-- **Acemoglu, Exercise 17.7(1): the ergodic set.** With shocks in `[z₁, z_N]`, the interval
`[k_lo, k_hi]` between the steady states at the extreme shocks is invariant under the policy. -/
theorem exercise_17_7_1_invariant (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zlo zhi z k : ℝ}
    (hzlo : 0 < zlo) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi)
    (hk : k ∈ Icc (brockMirman_kSS α β zlo) (brockMirman_kSS α β zhi)) :
    brockMirman_logPolicy α β z k ∈ Icc (brockMirman_kSS α β zlo) (brockMirman_kSS α β zhi) := by
  have hz0 : 0 < z := hzlo.trans_le hz1
  have hzhi : 0 < zhi := hz0.trans_le hz2
  have hk0 : 0 < k := (brockMirman_kSS_pos hα0 hβ0 hzlo).trans_le hk.1
  have hp : 0 < brockMirman_logPolicy α β z k := by
    unfold brockMirman_logPolicy; have := Real.rpow_pos_of_pos hk0 α; positivity
  have hlo := brockMirman_kSS_pos hα0 hβ0 hzlo
  have hhi := brockMirman_kSS_pos hα0 hβ0 hzhi
  obtain ⟨h1, h2⟩ := hk
  rw [← Real.log_le_log_iff hlo hk0, brockMirman_log_kSS hα0 hβ0 hzlo,
    div_le_iff₀ (by linarith)] at h1
  rw [← Real.log_le_log_iff hk0 hhi, brockMirman_log_kSS hα0 hβ0 hzhi,
    le_div_iff₀ (by linarith)] at h2
  have hl1 := Real.log_le_log hzlo hz1
  have hl2 := Real.log_le_log hz0 hz2
  constructor
  · rw [← Real.log_le_log_iff hlo hp, brockMirman_log_kSS hα0 hβ0 hzlo,
      exercise_17_7_1_log hα0 hβ0 hz0 hk0, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [← Real.log_le_log_iff hp hhi, brockMirman_log_kSS hα0 hβ0 hzhi,
      exercise_17_7_1_log hα0 hβ0 hz0 hk0, le_div_iff₀ (by linarith)]
    nlinarith

/-- **Acemoglu, Exercise 17.7(1): attraction to the ergodic set.** With shocks in `[z₁, z_N]`, the
log-distance above `k_hi` and below `k_lo` shrinks by the factor `α` each period:
`ln k′ − ln k_hi ≤ α(ln k − ln k_hi)` and `ln k_lo − ln k′ ≤ α(ln k_lo − ln k)`. -/
theorem exercise_17_7_1_contract (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {zlo zhi z k : ℝ}
    (hzlo : 0 < zlo) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi) (hk : 0 < k) :
    Real.log (brockMirman_logPolicy α β z k) - Real.log (brockMirman_kSS α β zhi) ≤
        α * (Real.log k - Real.log (brockMirman_kSS α β zhi)) ∧
      Real.log (brockMirman_kSS α β zlo) - Real.log (brockMirman_logPolicy α β z k) ≤
        α * (Real.log (brockMirman_kSS α β zlo) - Real.log k) := by
  have hz0 : 0 < z := hzlo.trans_le hz1
  have hzhi : 0 < zhi := hz0.trans_le hz2
  rw [exercise_17_7_1_log hα0 hβ0 hz0 hk, brockMirman_log_kSS hα0 hβ0 hzhi,
    brockMirman_log_kSS hα0 hβ0 hzlo]
  have hl1 := Real.log_le_log hzlo hz1
  have hl2 := Real.log_le_log hz0 hz2
  have h1α : 0 < 1 - α := by linarith
  have e1 : ∀ M : ℝ, M - M / (1 - α) = -(α * (M / (1 - α))) := fun M => by field_simp; ring
  constructor
  · have := e1 (Real.log (α * β) + Real.log zhi)
    nlinarith
  · have := e1 (Real.log (α * β) + Real.log zlo)
    nlinarith

end Ergodic

section Persistence

variable {N : ℕ}

/-- The two-state chain that stays in its current state with probability `p`. -/
def brockMirman_stayChain (p : ℝ) : Fin 2 → Fin 2 → ℝ := fun j j' => if j = j' then p else 1 - p

theorem brockMirman_stayChain_isTransition {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    finiteChain_IsTransition (brockMirman_stayChain p) := by
  refine ⟨fun j j' => ?_, fun j' => ?_⟩
  · unfold brockMirman_stayChain; split_ifs <;> linarith
  · fin_cases j' <;> simp [brockMirman_stayChain, Fin.sum_univ_two]

theorem brockMirman_lastState_const {Z : Type*} (z₀ : Z) (t : ℕ) :
    StokeyLucasPrescott.StochasticDP.lastState z₀ (fun _ : Fin t => z₀) = z₀ := by
  cases t <;> rfl

/-- **Acemoglu, Exercise 17.7(2), MS p. 692.** For the two-state chain that persists with
probability `p`, the history in which the shock never switches up to date `T` has probability
`pᵀ` (`finiteChain_histProb`), and `pᵀ → 1` as `p → 1`. Along that history the capital stock of
Example 17.1 is the certainty path `k(t + 1) = αβz₀k(t)^α` (`brockMirman_path` with a constant
shock), so for every horizon the stochastic capital path coincides with the certainty one with
probability tending to one. (The text's "converges" is read in this sense.) -/
theorem exercise_17_7_2 {p : ℝ} (z₀ : Fin 2) (T : ℕ) :
    finiteChain_histProb (brockMirman_stayChain p) z₀ T (fun _ => z₀) = p ^ T ∧
      Tendsto (fun p : ℝ => p ^ T) (𝓝 1) (𝓝 1) := by
  refine ⟨?_, by simpa using (continuous_pow T).tendsto (1 : ℝ)⟩
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [finiteChain_histProb]
    have hinit : (Fin.init fun _ : Fin (T + 1) => z₀) = fun _ : Fin T => z₀ := rfl
    rw [hinit, ih, brockMirman_lastState_const]
    simp [brockMirman_stayChain, pow_succ]

end Persistence

section NoClosedForm

/-- The Euler equation (17.5) with `u = ln`, one shock state `z = 1` and depreciation `δ`:
`1/(k^α + (1 − δ)k − π(k)) = β(απ(k)^{α−1} + 1 − δ)/(π(k)^α + (1 − δ)π(k) − π(π(k)))`. -/
def brockMirman_eulerDelta (α β δ : ℝ) (pol : ℝ → ℝ) (k : ℝ) : Prop :=
  1 / (k ^ α + (1 - δ) * k - pol k) =
    β * (α * pol k ^ (α - 1) + (1 - δ)) / (pol k ^ α + (1 - δ) * pol k - pol (pol k))

/-- **Acemoglu, Exercise 17.8, MS p. 692 (restricted to the class of Example 17.1).** "No closed
form exists when `δ < 1`" is not a precise statement; here: with `α = β = δ = 1/2` (and one shock
state), **no** policy of the form `π(k) = B₀ + B₁k^α` that is feasible
(`0 < π(k) < k^α + (1 − δ)k` for all `k > 0`) satisfies the Euler equation (17.5) at every
`k > 0`. (Feasibility forces `B₀ = 0`; the Euler equation at the fixed point `k̂ = B₁²` of the
policy forces `B₁ = 1/3`; then it fails at `k = 9`.) -/
theorem exercise_17_8 :
    ¬ ∃ B₀ B₁ : ℝ, (∀ k : ℝ, 0 < k → 0 < B₀ + B₁ * k ^ (1 / 2 : ℝ) ∧
        B₀ + B₁ * k ^ (1 / 2 : ℝ) < k ^ (1 / 2 : ℝ) + (1 - 1 / 2) * k) ∧
      ∀ k : ℝ, 0 < k → brockMirman_eulerDelta (1 / 2) (1 / 2) (1 / 2)
        (fun k => B₀ + B₁ * k ^ (1 / 2 : ℝ)) k := by
  rintro ⟨B₀, B₁, hfeas, heul⟩
  -- `B₀ = 0`
  have hc : Tendsto (fun k : ℝ => k ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg : Tendsto (fun k : ℝ => B₀ + B₁ * k ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 B₀) := by
    simpa using (hc.const_mul B₁).const_add B₀
  have hu := hc.add (hid.const_mul (1 - 1 / 2 : ℝ))
  rw [mul_zero, add_zero] at hu
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
  have hB0a : 0 ≤ B₀ := ge_of_tendsto hg (hev.mono fun k hk => (hfeas k hk).1.le)
  have hB0b : B₀ ≤ 0 := le_of_tendsto_of_tendsto hg hu (hev.mono fun k hk => (hfeas k hk).2.le)
  have hB0 : B₀ = 0 := le_antisymm hB0b hB0a
  subst hB0
  simp only [zero_add] at hfeas heul
  have hsq : ∀ x : ℝ, x ^ (1 / 2 : ℝ) = √x := fun x => (Real.sqrt_eq_rpow x).symm
  have hB1 : 0 < B₁ := by simpa [hsq] using (hfeas 1 one_pos).1
  -- the fixed point `k̂ = B₁²`
  have hkh : 0 < B₁ ^ 2 := by positivity
  have hs : √(B₁ ^ 2) = B₁ := Real.sqrt_sq hB1.le
  have hfix : B₁ * (B₁ ^ 2) ^ (1 / 2 : ℝ) = B₁ ^ 2 := by rw [hsq, hs]; ring
  have h1 := heul (B₁ ^ 2) hkh
  unfold brockMirman_eulerDelta at h1
  simp only [hfix] at h1
  have hc0 := (hfeas (B₁ ^ 2) hkh).2
  rw [hfix, hsq, hs] at hc0
  rw [Real.rpow_sub_one hkh.ne', hsq, hs] at h1
  have hD : 0 < B₁ + (1 - 1 / 2) * B₁ ^ 2 - B₁ ^ 2 := by linarith
  have hB13 : B₁ = 1 / 3 := by
    field_simp at h1
    have hd2 : 2 + B₁ * (2 - 1) - B₁ * 2 ≠ 0 := by nlinarith
    rw [div_left_inj' hd2] at h1
    linarith
  subst hB13
  -- the Euler equation fails at `k = 9`
  have h9 := heul 9 (by norm_num)
  unfold brockMirman_eulerDelta at h9
  have s9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [hsq, s9] at h9
  norm_num at h9

end NoClosedForm

section Solow

/-- The stochastic Solow law of motion with a constant saving rate (Exercise 17.3):
`k′ = sf(k, z) + (1 − δ)k`. -/
def brockMirman_solow (s δ : ℝ) (f : ℝ → ℝ → ℝ) (z k : ℝ) : ℝ := s * f z k + (1 - δ) * k

/-- **Acemoglu, Exercise 17.3, MS p. 692 (Cobb–Douglas, `δ = 1`).** With a constant saving rate,
`ln k′ = ln s + ln z + α ln k`: the same log-linear stochastic difference equation as the optimal
policy of Example 17.1, with `s` in place of `αβ`. -/
theorem exercise_17_3_loglinear {s α z k : ℝ} (hs : 0 < s) (hz : 0 < z) (hk : 0 < k) :
    Real.log (brockMirman_solow s 1 (fun z k => z * k ^ α) z k) =
      Real.log s + Real.log z + α * Real.log k := by
  unfold brockMirman_solow
  have := Real.rpow_pos_of_pos hk α
  rw [sub_self, zero_mul, add_zero, Real.log_mul hs.ne' (by positivity),
    Real.log_mul hz.ne' this.ne', Real.log_rpow hk]
  ring

/-- **Acemoglu, Exercise 17.3: comparison with the optimal policy.** With Cobb–Douglas technology
and `δ = 1`, the Solow law of motion coincides with the optimal policy `αβzk^α` of Example 17.1
(at any `z, k > 0`) exactly when `s = αβ`. -/
theorem exercise_17_3_optimal {s α β z k : ℝ} (hz : 0 < z) (hk : 0 < k) :
    brockMirman_solow s 1 (fun z k => z * k ^ α) z k = brockMirman_logPolicy α β z k ↔
      s = α * β := by
  unfold brockMirman_solow brockMirman_logPolicy
  have := Real.rpow_pos_of_pos hk α
  constructor
  · intro h
    have h' : (s - α * β) * (z * k ^ α) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd h0 (by positivity)
  · intro h; rw [h]; ring

/-- **Acemoglu, Exercise 17.3: monotonicity.** With `s ≥ 0`, `δ ≤ 1` and `f` nondecreasing in `k`
and in `z`, the Solow law of motion is nondecreasing in `k` and in `z`, for any shock process (in
contrast with the optimal policy in `proposition_17_2_crossing_example`). -/
theorem exercise_17_3_mono {s δ : ℝ} {f : ℝ → ℝ → ℝ} (hs : 0 ≤ s) (hδ : δ ≤ 1)
    (hfk : ∀ z, Monotone (f z)) (hfz : ∀ k, Monotone fun z => f z k) :
    (∀ z, Monotone (brockMirman_solow s δ f z)) ∧
      ∀ k, Monotone fun z => brockMirman_solow s δ f z k := by
  refine ⟨fun z a b hab => ?_, fun k a b hab => ?_⟩
  · unfold brockMirman_solow
    have := mul_le_mul_of_nonneg_left (hfk z hab) hs
    have := mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ 1 - δ)
    linarith
  · unfold brockMirman_solow
    have := mul_le_mul_of_nonneg_left (hfz k hab) hs
    linarith

end Solow

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Equilibrium growth under uncertainty (Acemoglu §17.2)

Acemoglu, *Introduction to Modern Economic Growth*, §17.2, MS pp. 651–659. The event tree is
Miao's `BPTree` (as in AKMM's `PlannerTree`): a history `h = zᵗ` is a list of length `t` (most
recent event first, the root `[]` the date-0 history with `z(0)` given), `q[zᵗ | z⁰] = T.pr h`.
Production after `h` is `F h k = f(k, z(t))` (any dependence on the history is allowed, so the
Markov chain of the text is the special case `F h = f(·, h.headD z₀)`), with derivative
`dF h k = f′(k, z(t))`. A plan assigns consumption `c h = c[zᵗ]` and saving `s h = s[zᵗ]`
(next period's capital); capital employed after `h` is `pt_prevK k₀ s h` (AKMM), which is the
market-clearing condition (17.15). Marginal utility may depend on the history
(`du h c`), which covers the preference shocks `u(c, b)` of Exercise 17.9; the text's case is
`du h = u′`.

* (17.10) corrected, (17.11)–(17.17): `equation_17_10`, `stochEqm_util`, `equation_17_12`,
  `equation_17_13`, `equation_17_15`, `equation_17_16`, `equation_17_17`; the equilibrium
  (MS p. 656): `stochEqm_IsCE`.
* (17.18) and "identical to (17.6)" (`equation_17_18`): the equilibrium conditions give the
  planner's stochastic Euler equation.
* Telescoping of the date-0 budget (`stochEqm_telescope`, `stochEqm_exhaust_iff_tvc`): the
  household spends its wealth exactly iff the transversality condition holds.
* **Proposition 17.3** (`proposition_17_3`): for an interior plan with a convergent utility
  series, the plan is optimal and satisfies the transversality condition iff it is the
  allocation of a competitive equilibrium. Pieces: decentralisation with supporting prices
  `p₀[zᵗ] = βᵗq[zᵗ|z⁰]u′(c[zᵗ])/u′(c[z⁰])` (`proposition_17_3_decentralise`), household
  optimality by concavity (`proposition_17_3_household`, `proposition_17_3_household_tsum`), firm
  optimality (`proposition_17_3_firm`, with labour `proposition_17_3_firm_crs`), optimality of
  every equilibrium allocation (`proposition_17_3_optimal`, from AKMM `pt_euler_tvc_optimal`),
  and the converse from AKMM's necessary Euler equation `eq_7_13`
  (`proposition_17_3_of_optimal`). Instance: the log/Cobb–Douglas closed form on any tree
  (`proposition_17_3_instance`). Exercise 17.13 is `exercise_17_13`.
* Corrections: the initial capital in (17.10) is worth `R₀[z⁰]k(0)`, not `k(0)`
  (`equation_17_10_printed_false`, `stochEqm_printed_budget_fails`); the `βᵗ` in the firm's value
  (MS p. 654) is spurious but does not change the first-order conditions
  (`stochEqm_firm_value_printed`).
* Sequential trading (17.19)–(17.21): Arrow prices `p̄[z′|z]` and capital prices `R[z′|z]`
  (`stochEqm_pbar`, `stochEqm_Rseq`), the no-arbitrage condition `Σ p̄R = 1` (`equation_17_21`,
  its derivation `exercise_17_16`), the first-order condition (17.20) (`equation_17_20`) and
  the Euler equation it gives (`stochEqm_seq_euler`), the corrected sequential budget
  (`stochEqm_seqBudget`) satisfied by the equilibrium (`exercise_17_14`).
* Exercise 17.12 (`exercise_17_12`, `exercise_17_12_firm`): a rental market for capital gives
  the same equilibrium conditions. Exercise 17.9 (`exercise_17_9_1`, `exercise_17_9_2`):
  preference shocks.
-/

namespace Acemoglu.StochasticGrowth

open Miao.CompleteMarkets AKMM.Uncertainty Filter Topology

section StochEqm

variable {S : Type*} [Fintype S]

/-- Summing `βᵗ g` over the date-`t` nodes pulls out `βᵗ`. -/
theorem stochEqm_nodeSum_pow (t : ℕ) (β : ℝ) (g : List S → ℝ) :
    bp_nodeSum t (fun h => β ^ h.length * g h) = β ^ t * bp_nodeSum t g := by
  rw [← bp_nodeSum_smul]
  exact bp_nodeSum_congr t _ _ fun h hh => by rw [hh]

/-- The supporting date-0 prices of a plan, Acemoglu (17.12), MS p. 654, normalised by
`p₀[z⁰] = 1`: `p₀[zᵗ] = βᵗq[zᵗ | z⁰]u′(c[zᵗ])/u′(c[z⁰])`. -/
noncomputable def stochEqm_p0 (T : BPTree S) (β : ℝ) (du : List S → ℝ → ℝ) (c : List S → ℝ)
    (h : List S) : ℝ :=
  β ^ h.length * T.pr h * du h (c h) / du [] (c [])

/-- The price of capital after `zᵗ` given by the first equation of (17.13), MS p. 655:
`R₀[zᵗ] = p₀[zᵗ](f′(kᵉ[zᵗ], z(t)) + 1 − δ)`. -/
def stochEqm_R0 (dF : List S → ℝ → ℝ) (δ : ℝ) (p0 ke : List S → ℝ) (h : List S) : ℝ :=
  p0 h * (dF h (ke h) + (1 - δ))

/-- The wage after `zᵗ` given by the second equation of (17.13), MS p. 655:
`w₀[zᵗ] = p₀[zᵗ](f(kᵉ) − kᵉf′(kᵉ))`. -/
def stochEqm_w0 (F dF : List S → ℝ → ℝ) (p0 ke : List S → ℝ) (h : List S) : ℝ :=
  p0 h * (F h (ke h) - ke h * dF h (ke h))

/-- **Acemoglu, (17.12), MS p. 654**: `βᵗq[zᵗ | z⁰]u′(c[zᵗ]) = λp₀[zᵗ]` at every history. -/
def equation_17_12 (T : BPTree S) (β : ℝ) (du : List S → ℝ → ℝ) (lam : ℝ) (c p0 : List S → ℝ) :
    Prop :=
  ∀ h, β ^ h.length * T.pr h * du h (c h) = lam * p0 h

/-- **Acemoglu, (17.13), MS p. 655**: the firm's first-order conditions in per-capita form. -/
def equation_17_13 (F dF : List S → ℝ → ℝ) (δ : ℝ) (p0 R0 w0 ke : List S → ℝ) : Prop :=
  ∀ h, R0 h = p0 h * (dF h (ke h) + (1 - δ)) ∧ w0 h = p0 h * (F h (ke h) - ke h * dF h (ke h))

/-- **Acemoglu, (17.15), MS p. 655**: capital employed after `zᵗ⁺¹ = (zᵗ, z(t+1))` is the saving
`s[zᵗ]` (and `k(0)` at the root). -/
def equation_17_15 (k0 : ℝ) (s ke : List S → ℝ) : Prop :=
  ∀ h, ke h = pt_prevK k0 s h

/-- **Acemoglu, (17.16), MS p. 655**: goods-market clearing
`c[zᵗ] + s[zᵗ] = f(kᵉ[zᵗ], z(t)) + (1 − δ)kᵉ[zᵗ]` (the book writes `≤`; with positive prices
and increasing utility it holds with equality, and we impose equality). -/
def equation_17_16 (F : List S → ℝ → ℝ) (δ : ℝ) (c s ke : List S → ℝ) : Prop :=
  ∀ h, c h + s h = F h (ke h) + (1 - δ) * ke h

/-- **Acemoglu, (17.17), MS p. 656**: no arbitrage, `p₀[zᵗ] = Σ_{z(t+1)} R₀[(zᵗ, z(t+1))]`. -/
def equation_17_17 (p0 R0 : List S → ℝ) : Prop :=
  ∀ h, p0 h = ∑ j, R0 (j :: h)

/-- The date-`t` net expenditure `Σ_{zᵗ}(p₀[zᵗ]c[zᵗ] − w₀[zᵗ])` of the household. -/
def stochEqm_netSpend (p0 w0 c : List S → ℝ) (t : ℕ) : ℝ :=
  bp_nodeSum t (fun h => p0 h * c h - w0 h)

/-- **Acemoglu, (17.10), MS p. 652** (the lifetime budget), read as the limit of the partial
sums of net expenditure: `Σₜ Σ_{zᵗ}(p₀c − w₀) ≤ W`, with `W` the value of initial wealth
(`R₀[z⁰]k(0)`, see `equation_17_10_printed_false`). -/
def equation_17_10 (p0 w0 : List S → ℝ) (W : ℝ) (c : List S → ℝ) : Prop :=
  ∃ L, Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 L) ∧ L ≤ W

/-- **Acemoglu, (17.11), MS p. 653**: the date-`t` term `βᵗ Σ_{zᵗ} q[zᵗ | z⁰]u(c[zᵗ])` of
expected utility (AKMM's `pt_util` when `u` does not depend on the history). -/
def stochEqm_util (T : BPTree S) (β : ℝ) (u : List S → ℝ → ℝ) (c : List S → ℝ) (t : ℕ) : ℝ :=
  β ^ t * bp_nodeSum t (fun h => T.pr h * u h (c h))

/-- **Acemoglu, competitive equilibrium, MS p. 656**: the household's first-order condition
(17.12) with a multiplier `λ > 0`, the firm's conditions (17.13), (17.15)–(17.17), and the
household exhausts its budget (17.10) (implied by utility maximisation, which the book's
parenthetical "(i.e., satisfy (17.12))" leaves out). Labour clearing (17.14) is built into the
per-capita form. -/
def stochEqm_IsCE (T : BPTree S) (β : ℝ) (du : List S → ℝ → ℝ) (F dF : List S → ℝ → ℝ)
    (δ k0 : ℝ) (c s ke p0 R0 w0 : List S → ℝ) : Prop :=
  (∃ lam, 0 < lam ∧ equation_17_12 T β du lam c p0) ∧ equation_17_13 F dF δ p0 R0 w0 ke ∧
    equation_17_15 k0 s ke ∧ equation_17_16 F δ c s ke ∧ equation_17_17 p0 R0 ∧
    Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 (R0 [] * k0))

/-- **Acemoglu, (17.18) and the display after it, MS p. 656**: substituting (17.13) and (17.17)
into (17.12) gives the planner's stochastic Euler equation (17.6),
`u′(c[zᵗ]) = βE[u′(c[zᵗ⁺¹])(f′(s[zᵗ], z(t+1)) + 1 − δ) | zᵗ]`. -/
theorem equation_17_18 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {du : List S → ℝ → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 lam : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (h12 : equation_17_12 T β du lam c p0) (h13 : equation_17_13 F dF δ p0 R0 w0 ke)
    (h15 : equation_17_15 k0 s ke) (h17 : equation_17_17 p0 R0) (h : List S) :
    du h (c h) = β * ∑ j, T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)) := by
  have e1 : β ^ h.length * T.pr h * du h (c h) = ∑ j, β ^ (h.length + 1) * T.pr (j :: h) *
      du (j :: h) (c (j :: h)) * (dF (j :: h) (s h) + (1 - δ)) := by
    rw [h12 h, h17 h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 := h12 (j :: h)
    rw [List.length_cons] at e2
    rw [(h13 (j :: h)).1, h15 (j :: h), pt_prevK, ← mul_assoc, ← e2]
  have hb : β ^ h.length * T.pr h ≠ 0 := (mul_pos (pow_pos hβ _) (T.pr_pos h)).ne'
  refine mul_left_cancel₀ hb ?_
  rw [e1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (T.pr_pos h).ne'
  field_simp
  ring

/-- **The date-0 budget telescopes** (MS pp. 652–656): with (17.13), (17.15)–(17.17), net
expenditure up to date `n` equals initial wealth `R₀[z⁰]k(0)` minus the date-0 value
`Σ_{zⁿ}p₀[zⁿ]s[zⁿ]` of the capital carried out of date `n`. -/
theorem stochEqm_telescope {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h15 : equation_17_15 k0 s ke)
    (h16 : equation_17_16 F δ c s ke) (h17 : equation_17_17 p0 R0) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), stochEqm_netSpend p0 w0 c t =
      R0 [] * k0 - bp_nodeSum n (fun h => p0 h * s h) := by
  have hnode : ∀ t, stochEqm_netSpend p0 w0 c t =
      bp_nodeSum t (fun h => R0 h * ke h) - bp_nodeSum t (fun h => p0 h * s h) := fun t => by
    rw [stochEqm_netSpend, ← bp_nodeSum_sub]
    refine bp_nodeSum_congr t _ _ fun h _ => ?_
    have hc : c h = F h (ke h) + (1 - δ) * ke h - s h := by linarith [h16 h]
    rw [hc, (h13 h).1, (h13 h).2]
    ring
  have hA : ∀ t, bp_nodeSum (t + 1) (fun h => R0 h * ke h) =
      bp_nodeSum t (fun h => p0 h * s h) := fun t => by
    rw [bp_nodeSum_succ]
    refine bp_nodeSum_congr t _ _ fun h _ => ?_
    show ∑ j, R0 (j :: h) * ke (j :: h) = p0 h * s h
    simp only [h15 (_ :: h), pt_prevK]
    rw [← Finset.sum_mul, ← h17 h]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, hnode, bp_nodeSum_zero, h15, pt_prevK]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hnode, hA]
    ring

/-- The household's budget is exhausted iff the date-0 value of the capital carried forward
vanishes in the limit. -/
theorem stochEqm_exhaust_iff {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h15 : equation_17_15 k0 s ke)
    (h16 : equation_17_16 F δ c s ke) (h17 : equation_17_17 p0 R0) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 (R0 [] * k0))
      ↔ Tendsto (fun n => bp_nodeSum n (fun h => p0 h * s h)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [stochEqm_telescope h13 h15 h16 h17]
  constructor
  · intro h
    have := (tendsto_const_nhds (x := R0 [] * k0)).sub h
    simpa using this
  · intro h
    have := (tendsto_const_nhds (x := R0 [] * k0)).sub h
    simpa using this

/-- With (17.12), the date-0 value of capital carried forward is `βᵗ E[u′(c)s]/λ`, so budget
exhaustion is the **transversality condition** `βᵗ Σ_{zᵗ} q[zᵗ|z⁰]u′(c[zᵗ])s[zᵗ] → 0`. -/
theorem stochEqm_exhaust_iff_tvc (T : BPTree S) {β : ℝ} {du : List S → ℝ → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 lam : ℝ} {c s ke p0 R0 w0 : List S → ℝ} (hlam : 0 < lam)
    (h12 : equation_17_12 T β du lam c p0) (h13 : equation_17_13 F dF δ p0 R0 w0 ke)
    (h15 : equation_17_15 k0 s ke) (h16 : equation_17_16 F δ c s ke)
    (h17 : equation_17_17 p0 R0) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 (R0 [] * k0))
      ↔ Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) atTop
        (𝓝 0) := by
  rw [stochEqm_exhaust_iff h13 h15 h16 h17]
  have e : ∀ t, bp_nodeSum t (fun h => p0 h * s h) =
      lam⁻¹ * (β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) := fun t => by
    rw [← stochEqm_nodeSum_pow, ← bp_nodeSum_smul]
    refine bp_nodeSum_congr t _ _ fun h _ => ?_
    have hp : p0 h = lam⁻¹ * (β ^ h.length * T.pr h * du h (c h)) := by
      rw [h12 h]; field_simp
    rw [hp]; ring
  simp only [e]
  constructor
  · intro h
    have := h.const_mul lam
    simp only [mul_zero, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    exact this
  · intro h
    simpa using h.const_mul lam⁻¹

/-- **Proposition 17.3, decentralisation** (MS p. 656; Exercise 17.13). Let `(c, s)` satisfy
goods-market clearing, the stochastic Euler equation (17.6) and the transversality condition,
with `u′(c) > 0`. With the supporting prices `p₀ = stochEqm_p0`, `R₀`, `w₀` from (17.13) and
`λ = u′(c[z⁰])`, all equilibrium conditions hold. (Marginal utility may depend on the history:
Exercise 17.9.) -/
theorem proposition_17_3_decentralise (T : BPTree S) {β : ℝ} (hβ : 0 < β)
    {du : List S → ℝ → ℝ} {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s : List S → ℝ}
    (hdu : ∀ h, 0 < du h (c h))
    (hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h)
    (heuler : ∀ h, du h (c h) = β * ∑ j, T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) atTop
      (𝓝 0)) :
    stochEqm_IsCE T β du F dF δ k0 c s (pt_prevK k0 s) (stochEqm_p0 T β du c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β du c) (pt_prevK k0 s)) := by
  set lam := du [] (c []) with hlam
  have hl : 0 < lam := hdu []
  have h12 : equation_17_12 T β du lam c (stochEqm_p0 T β du c) := fun h => by
    simp only [stochEqm_p0, ← hlam]
    field_simp
  have h13 : equation_17_13 F dF δ (stochEqm_p0 T β du c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β du c) (pt_prevK k0 s)) (pt_prevK k0 s) :=
    fun _ => ⟨rfl, rfl⟩
  have h15 : equation_17_15 k0 s (pt_prevK k0 s) := fun _ => rfl
  have h16 : equation_17_16 F δ c s (pt_prevK k0 s) := hres
  have h17 : equation_17_17 (stochEqm_p0 T β du c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s)) := fun h => by
    simp only [stochEqm_R0, stochEqm_p0, pt_prevK, List.length_cons, ← hlam]
    have he := heuler h
    have hpr := (T.pr_pos h).ne'
    have e : ∀ j, β ^ (h.length + 1) * T.pr (j :: h) * du (j :: h) (c (j :: h)) / lam *
        (dF (j :: h) (s h) + (1 - δ)) = β ^ h.length * T.pr h / lam *
        (β * (T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
          (dF (j :: h) (s h) + (1 - δ)))) := fun j => by
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Finset.mul_sum, ← he]
    field_simp
  refine ⟨⟨lam, hl, h12⟩, h13, h15, h16, h17, ?_⟩
  exact (stochEqm_exhaust_iff_tvc T hl h12 h13 h15 h16 h17).2 htvc

/-- **Proposition 17.3, the household maximises** (MS pp. 653–656). Let the plan `c` satisfy
(17.12) with `λ > 0` and exhaust the budget, and let `u(h, ·)` lie below its tangent lines on
`(0, ∞)`. Every positive plan `c′` satisfying the budget (17.10) with the same wealth `W` is
caught up: for every `ε > 0`, eventually `Σ_{t<n}βᵗE u(c′) ≤ Σ_{t<n}βᵗE u(c) + ε`. -/
theorem proposition_17_3_household (T : BPTree S) {β : ℝ} (hβ : 0 ≤ β) {u du : List S → ℝ → ℝ}
    (hu : ∀ h x y, 0 < x → 0 < y → u h y ≤ u h x + du h x * (y - x)) {lam W : ℝ}
    (hlam : 0 < lam) {c c' p0 w0 : List S → ℝ} (hc : ∀ h, 0 < c h) (hc' : ∀ h, 0 < c' h)
    (h12 : equation_17_12 T β du lam c p0)
    (hex : Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 W))
    (hbud : equation_17_10 p0 w0 W c') (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∑ t ∈ Finset.range n, stochEqm_util T β u c' t ≤
      ∑ t ∈ Finset.range n, stochEqm_util T β u c t + ε := by
  obtain ⟨L, hL, hLW⟩ := hbud
  have hstep : ∀ t, stochEqm_util T β u c' t - stochEqm_util T β u c t ≤
      lam * (stochEqm_netSpend p0 w0 c' t - stochEqm_netSpend p0 w0 c t) := fun t => by
    rw [stochEqm_util, stochEqm_util, ← mul_sub, ← bp_nodeSum_sub, ← stochEqm_nodeSum_pow,
      stochEqm_netSpend, stochEqm_netSpend, ← bp_nodeSum_sub, ← bp_nodeSum_smul]
    refine bp_nodeSum_mono t _ _ fun h => ?_
    have h1 := hu h (c h) (c' h) (hc h) (hc' h)
    have h2 : lam * (p0 h * c' h - w0 h - (p0 h * c h - w0 h)) =
        β ^ h.length * T.pr h * du h (c h) * (c' h - c h) := by rw [h12 h]; ring
    rw [h2]
    have hpos : 0 ≤ β ^ h.length * T.pr h := mul_nonneg (pow_nonneg hβ _) (T.pr_pos h).le
    nlinarith [mul_nonneg hpos (by linarith [h1] : (0 : ℝ) ≤ u h (c h) + du h (c h) *
      (c' h - c h) - u h (c' h))]
  have hlim : Tendsto (fun n => lam * (∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c' t -
      ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t)) atTop (𝓝 (lam * (L - W))) :=
    (hL.sub hex).const_mul lam
  have hneg : lam * (L - W) < ε := by nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds hneg)] with n hn
  have hsum : ∑ t ∈ Finset.range n, stochEqm_util T β u c' t -
      ∑ t ∈ Finset.range n, stochEqm_util T β u c t ≤
      lam * (∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c' t -
        ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hstep t
  linarith

/-- **Proposition 17.3, the household maximises**, series form: if both utility series converge,
`Σₜ βᵗE u(c′) ≤ Σₜ βᵗE u(c)`. -/
theorem proposition_17_3_household_tsum (T : BPTree S) {β : ℝ} (hβ : 0 ≤ β)
    {u du : List S → ℝ → ℝ} (hu : ∀ h x y, 0 < x → 0 < y → u h y ≤ u h x + du h x * (y - x))
    {lam W : ℝ} (hlam : 0 < lam) {c c' p0 w0 : List S → ℝ} (hc : ∀ h, 0 < c h)
    (hc' : ∀ h, 0 < c' h) (h12 : equation_17_12 T β du lam c p0)
    (hex : Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 W))
    (hbud : equation_17_10 p0 w0 W c') (hs : Summable (stochEqm_util T β u c))
    (hs' : Summable (stochEqm_util T β u c')) :
    ∑' t, stochEqm_util T β u c' t ≤ ∑' t, stochEqm_util T β u c t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto_of_tendsto hs'.hasSum.tendsto_sum_nat
    (hs.hasSum.tendsto_sum_nat.add_const ε)
    (proposition_17_3_household T hβ hu hlam hc hc' h12 hex hbud ε hε)

omit [Fintype S] in
/-- **Proposition 17.3, the firm maximises** (MS p. 654–655). If `f(·, z(t))` lies below its
tangent at `kᵉ[zᵗ]` and `p₀[zᵗ] ≥ 0`, the prices (17.13) make the per-worker profit
`p₀(f(x) + (1 − δ)x) − R₀x − w₀` nonpositive for every `x ≥ 0`, and zero at `x = kᵉ[zᵗ]`. -/
theorem proposition_17_3_firm {F dF : List S → ℝ → ℝ} {δ : ℝ} {p0 R0 w0 ke : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h : List S) (hp : 0 ≤ p0 h)
    (hconc : ∀ x, 0 ≤ x → F h x ≤ F h (ke h) + dF h (ke h) * (x - ke h)) :
    (∀ x, 0 ≤ x → p0 h * (F h x + (1 - δ) * x) - R0 h * x - w0 h ≤ 0) ∧
      p0 h * (F h (ke h) + (1 - δ) * ke h) - R0 h * ke h - w0 h = 0 := by
  rw [(h13 h).1, (h13 h).2]
  refine ⟨fun x hx => ?_, by ring⟩
  have := mul_le_mul_of_nonneg_left (hconc x hx) hp
  nlinarith

omit [Fintype S] in
/-- **Proposition 17.3, the firm maximises**, with labour (MS p. 654): with constant returns,
`F(K, L) = Lf(K/L)`, the profit `p₀(F(K, L) + (1 − δ)K) − R₀K − w₀L` is nonpositive for all
`K ≥ 0`, `L > 0`. -/
theorem proposition_17_3_firm_crs {F dF : List S → ℝ → ℝ} {δ : ℝ} {p0 R0 w0 ke : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h : List S) (hp : 0 ≤ p0 h)
    (hconc : ∀ x, 0 ≤ x → F h x ≤ F h (ke h) + dF h (ke h) * (x - ke h)) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) :
    p0 h * (L * F h (K / L) + (1 - δ) * K) - R0 h * K - w0 h * L ≤ 0 := by
  have h1 := (proposition_17_3_firm h13 h hp hconc).1 (K / L) (div_nonneg hK hL.le)
  set x := K / L with hx
  have hKx : K = L * x := by rw [hx]; field_simp
  rw [hKx]
  nlinarith [mul_le_mul_of_nonneg_left h1 hL.le]

/-- **Acemoglu, MS p. 654, the firm's value**: the printed value carries a spurious factor `βᵗ`
(the prices `p₀[zᵗ]` are already in date-0 units). It multiplies the whole profit at each
history, so the firm's choices are unchanged: maximising `βᵗπ` and `π` are equivalent. -/
theorem stochEqm_firm_value_printed {β : ℝ} (hβ : 0 < β) (t : ℕ) (π : ℝ → ℝ) (x : ℝ) :
    (∀ y, β ^ t * π y ≤ β ^ t * π x) ↔ ∀ y, π y ≤ π x :=
  ⟨fun H y => le_of_mul_le_mul_left (H y) (pow_pos hβ t),
    fun H y => mul_le_mul_of_nonneg_left (H y) (pow_pos hβ t).le⟩

/-- **Proposition 17.3, every equilibrium allocation is optimal** (MS p. 656). Let `u` lie below
its tangents, `f(·, z) + (1 − δ)·` below its tangent at the plan's capital, `k(0) ≥ 0`, and the
utility series converge. The allocation of a competitive equilibrium solves the planner's
problem (17.2)–(17.3): the equilibrium conditions give the Euler equation (`equation_17_18`) and,
through budget exhaustion, the transversality condition (`stochEqm_exhaust_iff_tvc`), which are
sufficient (AKMM `pt_euler_tvc_optimal`). -/
theorem proposition_17_3_optimal (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hu : ∀ c c', 0 < c → 0 < c' → u c' ≤ u c + du c * (c' - c))
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} (hk0 : 0 ≤ k0) {c s ke p0 R0 w0 : List S → ℝ}
    (hc : ∀ h, 0 < c h) (hs : ∀ h, 0 ≤ s h) (hdu : ∀ h, 0 < du (c h))
    (hsum : Summable (pt_util T β u c))
    (hf : ∀ h k', 0 ≤ k' → F h k' + (1 - δ) * k' ≤
      F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h +
        (dF h (pt_prevK k0 s h) + (1 - δ)) * (k' - pt_prevK k0 s h))
    (hce : stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s ke p0 R0 w0) :
    pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s := by
  obtain ⟨⟨lam, hlam, h12⟩, h13, h15, h16, h17, hex⟩ := hce
  have htvc := (stochEqm_exhaust_iff_tvc T hlam h12 h13 h15 h16 h17).1 hex
  have hres : pt_Resource (fun h k => F h k + (1 - δ) * k) id k0 c s := fun h => by
    have := h16 h
    rw [h15 h] at this
    simp only [id]
    linarith
  exact pt_euler_tvc_optimal T hβ hu (f2 := fun h k => dF h k + (1 - δ)) hk0 hf hdu
    ⟨hc, hs, hres, hsum⟩ (fun h => equation_17_18 T hβ h12 h13 h15 h17 h) htvc

/-- **Proposition 17.3, an optimal plan is an equilibrium allocation** (MS p. 656), given the
transversality condition. At an optimum with positive saving the Euler equation holds (AKMM
`eq_7_13`), and `proposition_17_3_decentralise` supplies the prices. (Necessity of the
transversality condition at the optimum is not formalised.) -/
theorem proposition_17_3_of_optimal (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hud : ∀ x, 0 < x → HasDerivAt u (du x) x) {F dF : List S → ℝ → ℝ} {δ k0 : ℝ}
    (hFd : ∀ h k, 0 < k → HasDerivAt (F h) (dF h k) k) {c s : List S → ℝ}
    (hopt : pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s)
    (hs : ∀ h, 0 < s h) (hdu : ∀ h, 0 < du (c h))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du (c h) * s h)) atTop
      (𝓝 0)) :
    stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s (pt_prevK k0 s)
      (stochEqm_p0 T β (fun _ => du) c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β (fun _ => du) c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β (fun _ => du) c) (pt_prevK k0 s)) := by
  have hf : ∀ (h : List S) (k : ℝ), 0 < k →
      HasDerivAt ((fun h k => F h k + (1 - δ) * k) h) (dF h k + (1 - δ)) k := fun h k hk =>
    ((hFd h k hk).add ((hasDerivAt_id' k).const_mul (1 - δ))).congr_deriv (by ring)
  have heuler := fun h => eq_7_13 T hβ hud (f2 := fun h k => dF h k + (1 - δ)) hf hopt h (hs h)
  have hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h := fun h => by
    have := hopt.1.2.2.1 h
    simp only [id] at this
    linarith
  exact proposition_17_3_decentralise T hβ (du := fun _ => du) hdu hres heuler htvc

/-- **Acemoglu, Proposition 17.3 (MS p. 656): optimal and competitive growth paths coincide.**
For an interior plan (`c > 0`, `s > 0`) with a convergent utility series, with `u`
differentiable and below its tangents, `f(·, z)` differentiable with `f + (1 − δ)·` below its
tangent along the plan, and `k(0) ≥ 0`: the plan is optimal and satisfies the transversality
condition iff it is the allocation of a competitive equilibrium (Arrow–Debreu prices at
date 0). -/
theorem proposition_17_3 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hud : ∀ x, 0 < x → HasDerivAt u (du x) x)
    (hu : ∀ c c', 0 < c → 0 < c' → u c' ≤ u c + du c * (c' - c))
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} (hk0 : 0 ≤ k0)
    (hFd : ∀ h k, 0 < k → HasDerivAt (F h) (dF h k) k) {c s : List S → ℝ}
    (hf : ∀ h k', 0 ≤ k' → F h k' + (1 - δ) * k' ≤
      F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h +
        (dF h (pt_prevK k0 s h) + (1 - δ)) * (k' - pt_prevK k0 s h))
    (hc : ∀ h, 0 < c h) (hs : ∀ h, 0 < s h) (hdu : ∀ h, 0 < du (c h))
    (hsum : Summable (pt_util T β u c)) :
    (pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s ∧
      Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du (c h) * s h)) atTop (𝓝 0))
      ↔ ∃ p0 R0 w0, stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s (pt_prevK k0 s) p0 R0 w0 := by
  constructor
  · rintro ⟨hopt, htvc⟩
    exact ⟨_, _, _, proposition_17_3_of_optimal T hβ hud hFd hopt hs hdu htvc⟩
  · rintro ⟨p0, R0, w0, hce⟩
    refine ⟨proposition_17_3_optimal T hβ hu hk0 hc (fun h => (hs h).le) hdu hsum hf hce, ?_⟩
    obtain ⟨⟨lam, hlam, h12⟩, h13, h15, h16, h17, hex⟩ := hce
    exact (stochEqm_exhaust_iff_tvc T hlam h12 h13 h15 h16 h17).1 hex

/-- **Acemoglu, Exercise 17.13** (MS p. 693): prove Proposition 17.3 (`proposition_17_3`). -/
theorem exercise_17_13 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hud : ∀ x, 0 < x → HasDerivAt u (du x) x)
    (hu : ∀ c c', 0 < c → 0 < c' → u c' ≤ u c + du c * (c' - c))
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} (hk0 : 0 ≤ k0)
    (hFd : ∀ h k, 0 < k → HasDerivAt (F h) (dF h k) k) {c s : List S → ℝ}
    (hf : ∀ h k', 0 ≤ k' → F h k' + (1 - δ) * k' ≤
      F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h +
        (dF h (pt_prevK k0 s h) + (1 - δ)) * (k' - pt_prevK k0 s h))
    (hc : ∀ h, 0 < c h) (hs : ∀ h, 0 < s h) (hdu : ∀ h, 0 < du (c h))
    (hsum : Summable (pt_util T β u c)) :
    (pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s ∧
      Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du (c h) * s h)) atTop (𝓝 0))
      ↔ ∃ p0 R0 w0, stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s (pt_prevK k0 s) p0 R0 w0 :=
  proposition_17_3 T hβ hud hu hk0 hFd hf hc hs hdu hsum

/-- **Non-vacuity of Proposition 17.3**: the closed form of Example 17.1 (`u = log`,
`f(k, z) = zk^α`, `δ = 1`, `s = αβzk^α`; AKMM `pt_logC`, `pt_logK`) on any event tree with
productivity in `[a, ā] ⊂ (0, ∞)` is optimal (AKMM `pt_log_optimal`) and, with its supporting
prices, a competitive equilibrium. -/
theorem proposition_17_3_instance (T : BPTree S) {α β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) {A : List S → ℝ} {a abar : ℝ} (ha : 0 < a)
    (hA : ∀ h, a ≤ A h ∧ A h ≤ abar) {k0 : ℝ} (hk0 : 0 < k0) :
    pt_Optimal T β Real.log (fun a k => a * k ^ α) A k0 (pt_logC α β A k0) (pt_logK α β A k0) ∧
    stochEqm_IsCE T β (fun _ x => x⁻¹) (fun h k => A h * k ^ α)
      (fun h k => α * A h * k ^ (α - 1)) 1 k0 (pt_logC α β A k0) (pt_logK α β A k0)
      (pt_prevK k0 (pt_logK α β A k0)) (stochEqm_p0 T β (fun _ x => x⁻¹) (pt_logC α β A k0))
      (stochEqm_R0 (fun h k => α * A h * k ^ (α - 1)) 1
        (stochEqm_p0 T β (fun _ x => x⁻¹) (pt_logC α β A k0)) (pt_prevK k0 (pt_logK α β A k0)))
      (stochEqm_w0 (fun h k => A h * k ^ α) (fun h k => α * A h * k ^ (α - 1))
        (stochEqm_p0 T β (fun _ x => x⁻¹) (pt_logC α β A k0))
        (pt_prevK k0 (pt_logK α β A k0))) := by
  have hApos : ∀ h, 0 < A h := fun h => lt_of_lt_of_le ha (hA h).1
  have hαβ : α * β < 1 := by nlinarith
  obtain ⟨hR, hC, -⟩ := pt_log_resource hα hβ hαβ hApos hk0
  refine ⟨pt_log_optimal T hα hα1 hβ hβ1 ha hA hk0, ?_⟩
  refine proposition_17_3_decentralise T hβ (fun h => inv_pos.2 (hC h)) (fun h => ?_)
    (fun h => ?_) (pt_log_tvc T hα hβ hβ1 hαβ hApos hk0)
  · have := hR h
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · simp only [sub_self, add_zero]
    exact pt_log_euler T hα hβ hαβ hApos hk0 h

/-- **The printed budget (17.10) fails** at the supporting prices of any plan with
`f′(k(0), z(0)) + 1 − δ > 1`: the household's net expenditure converges to `R₀[z⁰]k(0)`, which
exceeds the printed initial wealth `k(0)`. -/
theorem stochEqm_printed_budget_fails (T : BPTree S) {β : ℝ} (hβ : 0 < β)
    {du : List S → ℝ → ℝ} {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s : List S → ℝ}
    (hdu : ∀ h, 0 < du h (c h))
    (hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h)
    (heuler : ∀ h, du h (c h) = β * ∑ j, T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) atTop
      (𝓝 0)) (hk0 : 0 < k0) (hR : 1 < dF [] k0 + (1 - δ)) :
    ¬ equation_17_10 (stochEqm_p0 T β du c)
      (stochEqm_w0 F dF (stochEqm_p0 T β du c) (pt_prevK k0 s)) k0 c := by
  rintro ⟨L, hL, hLk⟩
  have hex := (proposition_17_3_decentralise T hβ hdu hres heuler htvc).2.2.2.2.2
  have hLeq := tendsto_nhds_unique hL hex
  have hp : stochEqm_p0 T β du c [] = 1 := by
    simp only [stochEqm_p0, List.length_nil, pow_zero, one_mul, T.pr_nil]
    exact div_self (hdu []).ne'
  have hR0 : stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s) [] =
      dF [] k0 + (1 - δ) := by
    simp only [stochEqm_R0, hp, one_mul, pt_prevK]
  rw [hR0] at hLeq
  nlinarith

/-- **Acemoglu, (17.10), MS p. 652, printed form false.** The printed budget values the
household's initial capital at `1`; but the firm pays `R₀[z⁰] = f′(k(0), z(0)) + 1 − δ` for
capital after `z(0)` is revealed (17.13), so the household's wealth is `R₀[z⁰]k(0)`. With the
printed wealth `k(0)` the optimal plan is not affordable at its (unique) supporting prices:
deterministic tree, `u = log`, `f(k) = k^{1/2}`, `δ = 1`, `β = 1/2`, `k(0) = 1/16`, so
`R₀[z⁰] = f′(1/16) = 2`. The plan is an equilibrium with the corrected wealth
(`proposition_17_3_instance`). -/
theorem equation_17_10_printed_false :
    ¬ equation_17_10
      (stochEqm_p0 bp_detTree (1 / 2) (fun _ x => x⁻¹) (pt_logC (1 / 2) (1 / 2) (fun _ => 1)
        (1 / 16)))
      (stochEqm_w0 (fun _ k => 1 * k ^ ((1 : ℝ) / 2)) (fun _ k => 1 / 2 * 1 * k ^ ((1 : ℝ) / 2 - 1))
        (stochEqm_p0 bp_detTree (1 / 2) (fun _ x => x⁻¹) (pt_logC (1 / 2) (1 / 2) (fun _ => 1)
          (1 / 16))) (pt_prevK (1 / 16) (pt_logK (1 / 2) (1 / 2) (fun _ => 1) (1 / 16))))
      (1 / 16) (pt_logC (1 / 2) (1 / 2) (fun _ => 1) (1 / 16)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 : ℝ) / 2 * (1 / 2) < 1 := by norm_num
  have hA : ∀ h : List Unit, (0 : ℝ) < (fun _ => (1 : ℝ)) h := fun _ => one_pos
  have hk0 : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨hR, hC, -⟩ := pt_log_resource hα hα hαβ hA hk0
  have h4 : ((1 : ℝ) / 16) ^ ((1 : ℝ) / 2 - 1) = 4 := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine stochEqm_printed_budget_fails (δ := 1) bp_detTree hα (fun h => inv_pos.2 (hC h))
    (fun h => ?_) (fun h => ?_) (pt_log_tvc bp_detTree hα hα (by norm_num) hαβ hA hk0) hk0 ?_
  · have := hR h
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · simp only [sub_self, add_zero]
    exact pt_log_euler bp_detTree hα hα hαβ hA hk0 h
  · simp only [h4]
    norm_num

/-! ### Sequential trading (17.19)–(17.21) -/

/-- **Acemoglu, MS p. 657**: the price at `zᵗ` of the Arrow security paying one unit of the good
in state `z(t+1)`, `p̄[z(t+1) | zᵗ] = p₀[zᵗ⁺¹]/p₀[zᵗ]`. -/
noncomputable def stochEqm_pbar (p0 : List S → ℝ) (h : List S) (j : S) : ℝ := p0 (j :: h) / p0 h

/-- **Acemoglu, MS p. 658**: the price of capital after `zᵗ` in units of the date-`t` good,
`R[z′ | z] = R₀[zᵗ]/p₀[zᵗ]`. -/
noncomputable def stochEqm_Rseq (p0 R0 : List S → ℝ) (h : List S) : ℝ := R0 h / p0 h

/-- **Acemoglu, (17.21), MS p. 658**: with positive prices, the no-arbitrage condition (17.17)
is `Σ_{z′} p̄[z′ | z]R[z′ | z] = 1`. -/
theorem equation_17_21 {p0 R0 : List S → ℝ} (hp : ∀ h, 0 < p0 h) (h : List S) :
    p0 h = ∑ j, R0 (j :: h) ↔ ∑ j, stochEqm_pbar p0 h j * stochEqm_Rseq p0 R0 (j :: h) = 1 := by
  have e : ∑ j, stochEqm_pbar p0 h j * stochEqm_Rseq p0 R0 (j :: h) =
      (∑ j, R0 (j :: h)) / p0 h := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hp (j :: h)).ne'
    simp only [stochEqm_pbar, stochEqm_Rseq]
    field_simp
  rw [e, div_eq_one_iff_eq (hp h).ne', eq_comm]

/-- **Acemoglu, Exercise 17.16 (MS p. 693): derive (17.21).** Buying `x` units of the good to
carry as capital and selling `xR[z′ | z]` Arrow securities in each state `z′` has no payoff
next period and costs `x − Σ p̄xR` today; there is no arbitrage (no such strategy with negative
cost) iff `Σ p̄R = 1`. -/
theorem exercise_17_16 (pb R : S → ℝ) :
    (∀ x : ℝ, 0 ≤ x - ∑ j, pb j * (x * R j)) ↔ ∑ j, pb j * R j = 1 := by
  have e : ∀ x : ℝ, x - ∑ j, pb j * (x * R j) = x * (1 - ∑ j, pb j * R j) := fun x => by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  constructor
  · intro H
    have h1 := H 1
    have h2 := H (-1)
    linarith
  · intro H x
    rw [H, sub_self, mul_zero]

/-- **Acemoglu, (17.20), MS p. 658**: from (17.12), the first-order condition for Arrow securities
`p̄[z′ | z]u′(c[zᵗ]) = βq[z′ | z]u′(c[zᵗ⁺¹])` (with the envelope condition `V_a = u′(c)`). -/
theorem equation_17_20 (T : BPTree S) {β : ℝ} {du : List S → ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {c p0 : List S → ℝ} (hp : ∀ h, 0 < p0 h) (h12 : equation_17_12 T β du lam c p0)
    (h : List S) (j : S) :
    stochEqm_pbar p0 h j * du h (c h) =
      β * (T.pr (j :: h) / T.pr h) * du (j :: h) (c (j :: h)) := by
  have a := h12 h
  have b := h12 (j :: h)
  rw [List.length_cons, pow_succ] at b
  have hp0 := (hp h).ne'
  have hpr := (T.pr_pos h).ne'
  have ep : p0 h = β ^ h.length * T.pr h * du h (c h) / lam := by
    rw [a]; field_simp
  have ep' : p0 (j :: h) = β ^ h.length * β * T.pr (j :: h) * du (j :: h) (c (j :: h)) / lam := by
    rw [b]; field_simp
  have hdu : du h (c h) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at ep
    exact hp0 ep
  have hb : β ^ h.length ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul, zero_div] at ep
    exact hp0 ep
  rw [stochEqm_pbar, ep', ep]
  field_simp

/-- **Acemoglu, MS p. 658**: multiplying (17.20) by `R[z′ | z]`, summing over `z′` and using
(17.21) gives the Euler equation `u′(c) = βE[R[z′ | z]u′(c′) | z]`, identical to (17.6). -/
theorem stochEqm_seq_euler {β x : ℝ} {pb R q y : S → ℝ} (h20 : ∀ j, pb j * x = β * q j * y j)
    (h21 : ∑ j, pb j * R j = 1) : x = β * ∑ j, q j * R j * y j := by
  calc x = x * ∑ j, pb j * R j := by rw [h21, mul_one]
    _ = ∑ j, (pb j * x) * R j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = β * ∑ j, q j * R j * y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [h20 j]; ring

/-- **Acemoglu, sequential budget, MS p. 657, corrected**: `c[zᵗ] + Σ_{z(t+1)} p̄[z(t+1) | zᵗ]
a[(zᵗ, z(t+1))] ≤ w[zᵗ] + a[zᵗ]` (the book's left side has `a[(zᵗ⁻¹, z(t))]`). -/
def stochEqm_seqBudget (pb : List S → S → ℝ) (w a c : List S → ℝ) : Prop :=
  ∀ h, c h + ∑ j, pb h j * a (j :: h) ≤ w h + a h

/-- **Acemoglu, Exercise 17.14 (MS p. 693): sequential trading.** In a competitive equilibrium
with positive prices, the allocation satisfies every sequential budget with equality, when the
household holds the Arrow securities `a[zᵗ] = R[zᵗ]kᵉ[zᵗ]` (its capital, valued in date-`t` goods)
and earns `w[zᵗ] = w₀[zᵗ]/p₀[zᵗ]`; in particular `a[(zᵗ, z′)] = R[(zᵗ, z′)]s[zᵗ]`: the same
capital in every successor state (MS p. 658). -/
theorem exercise_17_14 (T : BPTree S) {β : ℝ} {du : List S → ℝ → ℝ} {F dF : List S → ℝ → ℝ}
    {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ} (hp : ∀ h, 0 < p0 h)
    (hce : stochEqm_IsCE T β du F dF δ k0 c s ke p0 R0 w0) :
    (∀ h, c h + ∑ j, stochEqm_pbar p0 h j * (stochEqm_Rseq p0 R0 (j :: h) * ke (j :: h)) =
      w0 h / p0 h + stochEqm_Rseq p0 R0 h * ke h) ∧
    stochEqm_seqBudget (stochEqm_pbar p0) (fun h => w0 h / p0 h)
      (fun h => stochEqm_Rseq p0 R0 h * ke h) c ∧
    (∀ h j, stochEqm_Rseq p0 R0 (j :: h) * ke (j :: h) = stochEqm_Rseq p0 R0 (j :: h) * s h) := by
  obtain ⟨-, h13, h15, h16, h17, -⟩ := hce
  have hnext : ∀ h j, ke (j :: h) = s h := fun h j => by rw [h15, pt_prevK]
  have hbud : ∀ h, c h + ∑ j, stochEqm_pbar p0 h j * (stochEqm_Rseq p0 R0 (j :: h) *
      ke (j :: h)) = w0 h / p0 h + stochEqm_Rseq p0 R0 h * ke h := fun h => by
    have e1 : ∑ j, stochEqm_pbar p0 h j * (stochEqm_Rseq p0 R0 (j :: h) * ke (j :: h)) = s h := by
      have h21 := (equation_17_21 hp h).1 (h17 h)
      calc _ = (∑ j, stochEqm_pbar p0 h j * stochEqm_Rseq p0 R0 (j :: h)) * s h := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by rw [hnext]; ring
        _ = s h := by rw [h21, one_mul]
    have hp0 := (hp h).ne'
    rw [e1, stochEqm_Rseq, (h13 h).1, (h13 h).2]
    field_simp
    linarith [h16 h]
  exact ⟨hbud, fun h => (hbud h).le, fun h j => by rw [hnext]⟩

/-! ### Exercises 17.9 and 17.12 -/

/-- **Acemoglu, Exercise 17.12 (MS p. 693): a rental market for capital.** If capital is rented
at `r₀[zᵗ] = p₀[zᵗ]f′(kᵉ[zᵗ], z(t))` (the rental firm's first-order condition), the price of a
unit of capital is `R₀ = r₀ + (1 − δ)p₀` (rent plus the undepreciated unit), which is (17.13);
so the no-arbitrage condition `p₀[zᵗ] = Σ(r₀ + (1 − δ)p₀)[zᵗ⁺¹]` is (17.17) and the two
formulations have the same equilibria. -/
theorem exercise_17_12 {dF : List S → ℝ → ℝ} {δ : ℝ} {p0 r0 ke : List S → ℝ}
    (hr : ∀ h, r0 h = p0 h * dF h (ke h)) :
    (∀ h, r0 h + (1 - δ) * p0 h = stochEqm_R0 dF δ p0 ke h) ∧
      (equation_17_17 p0 (fun h => r0 h + (1 - δ) * p0 h) ↔
        equation_17_17 p0 (stochEqm_R0 dF δ p0 ke)) := by
  have e : ∀ h, r0 h + (1 - δ) * p0 h = stochEqm_R0 dF δ p0 ke h := fun h => by
    rw [hr, stochEqm_R0]; ring
  refine ⟨e, ?_⟩
  have : (fun h => r0 h + (1 - δ) * p0 h) = stochEqm_R0 dF δ p0 ke := funext e
  rw [this]

omit [Fintype S] in
/-- **Acemoglu, Exercise 17.12**, the rental firm maximises: profit `p₀f(x) − r₀x − w₀` is
nonpositive for `x ≥ 0` and zero at `kᵉ`, at the prices `r₀ = p₀f′`, `w₀ = p₀(f − kᵉf′)`. -/
theorem exercise_17_12_firm {F dF : List S → ℝ → ℝ} {p0 r0 w0 ke : List S → ℝ} (h : List S)
    (hr : r0 h = p0 h * dF h (ke h)) (hw : w0 h = p0 h * (F h (ke h) - ke h * dF h (ke h)))
    (hp : 0 ≤ p0 h) (hconc : ∀ x, 0 ≤ x → F h x ≤ F h (ke h) + dF h (ke h) * (x - ke h)) :
    (∀ x, 0 ≤ x → p0 h * F h x - r0 h * x - w0 h ≤ 0) ∧
      p0 h * F h (ke h) - r0 h * ke h - w0 h = 0 := by
  rw [hr, hw]
  refine ⟨fun x hx => ?_, by ring⟩
  have := mul_le_mul_of_nonneg_left (hconc x hx) hp
  nlinarith

/-- **Acemoglu, Exercise 17.9 (1) (MS p. 692): preference shocks.** With utility `U(c, b)` and a
preference shock `b[zᵗ]` (any process on the tree, e.g. a Markov chain jointly with `z`), the
equilibrium consumption satisfies the modified stochastic Euler equation
`U_c(c, b) = βE[U_c(c′, b′)(f′(s, z′) + 1 − δ) | zᵗ]`. -/
theorem exercise_17_9_1 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {Uc : ℝ → ℝ → ℝ} {b : List S → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (hce : stochEqm_IsCE T β (fun h x => Uc x (b h)) F dF δ k0 c s ke p0 R0 w0) (h : List S) :
    Uc (c h) (b h) = β * ∑ j, T.pr (j :: h) / T.pr h * Uc (c (j :: h)) (b (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)) := by
  obtain ⟨⟨lam, -, h12⟩, h13, h15, -, h17, -⟩ := hce
  exact equation_17_18 T hβ h12 h13 h15 h17 h

/-- **Acemoglu, Exercise 17.9 (2) (MS p. 693): the optimum with preference shocks can be
decentralised.** A plan satisfying goods-market clearing, the modified Euler equation and the
transversality condition is, at the supporting prices, a competitive equilibrium in which the
household maximises (for `U(·, b)` below its tangents). (The text's route through Theorem 5.7
is replaced by this direct verification.) -/
theorem exercise_17_9_2 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {U Uc : ℝ → ℝ → ℝ}
    (hU : ∀ b x y, 0 < x → 0 < y → U y b ≤ U x b + Uc x b * (y - x)) {b : List S → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s : List S → ℝ} (hc : ∀ h, 0 < c h)
    (hdu : ∀ h, 0 < Uc (c h) (b h))
    (hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h)
    (heuler : ∀ h, Uc (c h) (b h) = β * ∑ j, T.pr (j :: h) / T.pr h *
      Uc (c (j :: h)) (b (j :: h)) * (dF (j :: h) (s h) + (1 - δ)))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * Uc (c h) (b h) * s h))
      atTop (𝓝 0)) :
    stochEqm_IsCE T β (fun h x => Uc x (b h)) F dF δ k0 c s (pt_prevK k0 s)
      (stochEqm_p0 T β (fun h x => Uc x (b h)) c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s)) ∧
    ∀ c' : List S → ℝ, (∀ h, 0 < c' h) →
      equation_17_10 (stochEqm_p0 T β (fun h x => Uc x (b h)) c)
        (stochEqm_w0 F dF (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s))
        (stochEqm_R0 dF δ (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s) [] * k0)
        c' →
      ∀ ε > 0, ∀ᶠ n in atTop, ∑ t ∈ Finset.range n, stochEqm_util T β (fun h x => U x (b h)) c' t ≤
        ∑ t ∈ Finset.range n, stochEqm_util T β (fun h x => U x (b h)) c t + ε := by
  have hce := proposition_17_3_decentralise T hβ (du := fun h x => Uc x (b h)) hdu hres heuler
    htvc
  refine ⟨hce, fun c' hc' hbud ε hε => ?_⟩
  obtain ⟨⟨lam, hlam, h12⟩, -, -, -, -, hex⟩ := hce
  exact proposition_17_3_household T hβ.le (u := fun h x => U x (b h)) (fun h x y hx hy =>
    hU (b h) x y hx hy) hlam hc hc' h12 hex hbud ε hε

end StochEqm

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The real-business-cycle model (Acemoglu, §17.3: (17.22), (17.23), Example 17.2,
Exercises 17.18–17.19)

* `rbc_logBellman`: the Bellman equation (17.22) with `u(C, L) = ln C + h(L)`,
  `F = zK^αL^{1−α}`, `δ = 1`, a finite chain and `L ∈ (0, L̄]`.
* `rbc_logBellman_of`: `V(K, z) = A(z) + α/(1 − αβ) ln K` solves (17.22) when `L*` maximises
  `(1 − α)/(1 − αβ) ln L + h(L)` and `A` solves a linear system; the maximisers are exactly
  `(L, K′)` with `L` a maximiser and `K′ = αβzK^αL^{1−α}`.
* `example_17_2`: `h(L) = −γL`: the policies `π^k = αβzK^αL^{1−α}` and
  `π^l = (1 − α)/(γ(1 − αβ))` (constant hours) are the unique maximisers;
  `example_17_2_euler` (the Euler equation in (17.23) holds for any chain),
  `example_17_2_B` (the guess `BzK^αL^{1−α}` forces `B = αβ`), `example_17_2_labour` (the
  intratemporal condition in (17.23) holds exactly at `π^l`).
* `exercise_17_19`: for `h` continuous, decreasing and concave on `[0, L̄]`, a maximiser `L*`
  exists, it is unique, and optimal labour equals `L*` at every `(K, z)`.
* `equation_17_23_labour`, `equation_17_23_euler`: the two conditions (17.23) in general.
* `exercise_17_18_*`: labour-augmenting growth `A(t + 1) = (1 + g)A(t)`: the detrended resource
  constraint, and the discount factor `β(1 + g)^{1−σ}` for utilities homogeneous of degree `1 − σ`
  in `C` (and an additive constant for `ln C + h(L)`).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology
open Acemoglu.StochasticDynamicProgramming

section RBCLog

variable {N : ℕ} {α β : ℝ}

/-- The right-hand side of (17.22) with `u(C, L) = ln C + h(L)`, `F(K, L, z) = zK^αL^{1−α}`,
`δ = 1`: `ln(zK^αL^{1−α} − K′) + h(L) + βE[V(K′, z′) | z]`. -/
noncomputable def rbc_logRHS (q : Fin N → Fin N → ℝ) (zv : Fin N → ℝ) (α β : ℝ) (h : ℝ → ℝ)
    (V : ℝ → Fin N → ℝ) (K : ℝ) (j' : Fin N) (L K' : ℝ) : ℝ :=
  Real.log (zv j' * K ^ α * L ^ (1 - α) - K') + h L + β * finiteChain_E q (fun j => V K' j) j'

/-- **Acemoglu, (17.22), MS p. 660, with `u = ln C + h(L)`, Cobb–Douglas, `δ = 1`:** for `K > 0`,
`V(K, z)` is the maximum of `rbc_logRHS` over `L ∈ (0, L̄]` and `K′ ∈ (0, zK^αL^{1−α})`. -/
def rbc_logBellman (q : Fin N → Fin N → ℝ) (zv : Fin N → ℝ) (α β : ℝ) (h : ℝ → ℝ) (Lbar : ℝ)
    (V : ℝ → Fin N → ℝ) : Prop :=
  ∀ K, 0 < K → ∀ j',
    (∀ L, 0 < L → L ≤ Lbar → ∀ K', 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
      rbc_logRHS q zv α β h V K j' L K' ≤ V K j') ∧
    ∃ L K', 0 < L ∧ L ≤ Lbar ∧ 0 < K' ∧ K' < zv j' * K ^ α * L ^ (1 - α) ∧
      V K j' = rbc_logRHS q zv α β h V K j' L K'

/-- The saving step of Example 17.1 in closed form: with `s = βα/(1 − αβ)`,
`ln(x/(1 + s)) + s ln(sx/(1 + s)) = C(α, β) + ln x/(1 − αβ)` and `sx/(1 + s) = αβx`. -/
theorem rbc_log_identity (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ}
    (hx : 0 < x) :
    Real.log (x / (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β)) +
        β * StokeyLucasPrescott.DeterministicDP.coefB α β *
          Real.log (β * StokeyLucasPrescott.DeterministicDP.coefB α β * x /
            (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β)) =
      StokeyLucasPrescott.DeterministicDP.coefC α β + Real.log x / (1 - α * β) ∧
    β * StokeyLucasPrescott.DeterministicDP.coefB α β * x /
        (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β) = α * β * x := by
  have hab : α * β < 1 := by nlinarith
  have hab0 : 0 < α * β := mul_pos hα0 hβ0
  have h1 : 1 - α * β ≠ 0 := by linarith
  have h1' : 1 - β * α ≠ 0 := by rwa [mul_comm]
  have hsum : 1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β = 1 / (1 - α * β) := by
    rw [StokeyLucasPrescott.DeterministicDP.coefB]; field_simp; ring
  have e2 : β * StokeyLucasPrescott.DeterministicDP.coefB α β * x /
      (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β) = α * β * x := by
    rw [hsum, StokeyLucasPrescott.DeterministicDP.coefB]; field_simp
  refine ⟨?_, e2⟩
  rw [e2, hsum, show x / (1 / (1 - α * β)) = (1 - α * β) * x by field_simp,
    Real.log_mul h1 hx.ne', Real.log_mul hab0.ne' hx.ne']
  simp only [StokeyLucasPrescott.DeterministicDP.coefB, StokeyLucasPrescott.DeterministicDP.coefC]
  field_simp
  ring

/-- **Verification of the log RBC value function.** Let `a = (1 − α)/(1 − αβ)`, let `L* ∈ (0, L̄]`
maximise `a ln L + h(L)` on `(0, L̄]`, and let `A` solve
`A(z) = ln z/(1 − αβ) + C + a ln L* + h(L*) + βE[A(z′) | z]`. Then
`V(K, z) = A(z) + α/(1 − αβ) ln K` solves (17.22), and `(L, K′)` attains the maximum iff
`a ln L + h(L) = a ln L* + h(L*)` and `K′ = αβzK^αL^{1−α}`. -/
theorem rbc_logBellman_of {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {h : ℝ → ℝ} {Lbar Lstar : ℝ} (hL0 : 0 < Lstar) (hL1 : Lstar ≤ Lbar)
    (hL : ∀ L, 0 < L → L ≤ Lbar → (1 - α) / (1 - α * β) * Real.log L + h L ≤
      (1 - α) / (1 - α * β) * Real.log Lstar + h Lstar)
    {A : Fin N → ℝ} (hA : ∀ j', A j' = Real.log (zv j') / (1 - α * β) +
      StokeyLucasPrescott.DeterministicDP.coefC α β +
      ((1 - α) / (1 - α * β) * Real.log Lstar + h Lstar) + β * finiteChain_E q A j') :
    rbc_logBellman q zv α β h Lbar
        (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K) ∧
      ∀ K, 0 < K → ∀ j' L K', 0 < L → L ≤ Lbar → 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
        (rbc_logRHS q zv α β h
            (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K)
            K j' L K' = A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K ↔
        ((1 - α) / (1 - α * β) * Real.log L + h L =
            (1 - α) / (1 - α * β) * Real.log Lstar + h Lstar ∧
          K' = α * β * (zv j' * K ^ α * L ^ (1 - α)))) := by
  have hab : α * β < 1 := by nlinarith
  have h1 : 1 - α * β ≠ 0 := by linarith
  set B := StokeyLucasPrescott.DeterministicDP.coefB α β with hBdef
  set a := (1 - α) / (1 - α * β)
  have hs : 0 < β * B := mul_pos hβ0 (StokeyLucasPrescott.DeterministicDP.coefB_pos hα0 hα1 hβ1)
  set V : ℝ → Fin N → ℝ := fun K j => A j + B * Real.log K
  have hx : ∀ K L j', 0 < K → 0 < L → 0 < zv j' * K ^ α * L ^ (1 - α) := fun K L j' hK hL => by
    have := hz j'; have := Real.rpow_pos_of_pos hK α; have := Real.rpow_pos_of_pos hL (1 - α)
    positivity
  have hlogx : ∀ K L j', 0 < K → 0 < L → Real.log (zv j' * K ^ α * L ^ (1 - α)) =
      Real.log (zv j') + α * Real.log K + (1 - α) * Real.log L := fun K L j' hK hL => by
    have := hz j'; have := Real.rpow_pos_of_pos hK α; have := Real.rpow_pos_of_pos hL (1 - α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hK, Real.log_rpow hL]
  have hrhs : ∀ K j' L K', rbc_logRHS q zv α β h V K j' L K' =
      (Real.log (zv j' * K ^ α * L ^ (1 - α) - K') + β * B * Real.log K') + h L +
        β * finiteChain_E q A j' := fun K j' L K' => by
    simp only [rbc_logRHS, V, brockMirman_E_affine, finiteChain_E_const hq]
    ring
  -- the value after the optimal saving choice
  have hbound : ∀ K j' L, 0 < K → 0 < L →
      Real.log (zv j' * K ^ α * L ^ (1 - α) / (1 + β * B)) +
        β * B * Real.log (β * B * (zv j' * K ^ α * L ^ (1 - α)) / (1 + β * B)) + h L +
        β * finiteChain_E q A j' =
      V K j' - (a * Real.log Lstar + h Lstar) + (a * Real.log L + h L) := fun K j' L hK hL => by
    rw [(rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K L j' hK hL)).1, hlogx K L j' hK hL]
    simp only [V, hA j', hBdef, StokeyLucasPrescott.DeterministicDP.coefB, a]
    field_simp
    ring
  have hopt : ∀ K j', 0 < K → β * B * (zv j' * K ^ α * Lstar ^ (1 - α)) / (1 + β * B) =
      α * β * (zv j' * K ^ α * Lstar ^ (1 - α)) := fun K j' hK =>
    (rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K Lstar j' hK hL0)).2
  refine ⟨fun K hK j' => ⟨fun L hL0' hL1' K' hK0 hK1 => ?_, ?_⟩,
    fun K hK j' L K' hL0' hL1' hK0 hK1 => ⟨fun heq => ?_, ?_⟩⟩
  · have hsav := brockMirman_logSaving (hx K L j' hK hL0') hs hK0 hK1
    rw [hrhs]
    have := hbound K j' L hK hL0'
    have := hL L hL0' hL1'
    linarith
  · obtain ⟨hy0, hy1⟩ := brockMirman_logSaving_mem (hx K Lstar j' hK hL0) hs
    refine ⟨Lstar, _, hL0, hL1, hy0, hy1, ?_⟩
    rw [hrhs, brockMirman_logSaving_cons hs]
    have := hbound K j' Lstar hK hL0
    linarith
  · have hlab := hL L hL0' hL1'
    have hb := hbound K j' L hK hL0'
    rw [hrhs] at heq
    have hsav := brockMirman_logSaving (hx K L j' hK hL0') hs hK0 hK1
    have hK' : K' = β * B * (zv j' * K ^ α * L ^ (1 - α)) / (1 + β * B) := by
      by_contra hne
      have := brockMirman_logSaving_lt (hx K L j' hK hL0') hs hK0 hK1 hne
      change _ = V K j' at heq
      linarith
    refine ⟨?_, hK'.trans (rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K L j' hK hL0')).2⟩
    change _ = V K j' at heq
    linarith
  · rintro ⟨hlab, hK'⟩
    rw [hrhs, ← (rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K L j' hK hL0')).2] at *
    rw [hK', brockMirman_logSaving_cons hs]
    have := hbound K j' L hK hL0'
    change _ = V K j'
    linarith

/-- **The labour step.** For `a, γ > 0`, `a ln L − γL ≤ a ln(a/γ) − a` for every `L > 0`, with
equality only at `L = a/γ`. -/
theorem rbc_labour {a γ L : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hL : 0 < L) :
    a * Real.log L - γ * L ≤ a * Real.log (a / γ) - γ * (a / γ) ∧
      (a * Real.log L - γ * L = a * Real.log (a / γ) - γ * (a / γ) → L = a / γ) := by
  have hs : 0 < a / γ := div_pos ha hγ
  have key : a * (L / (a / γ) - 1) = γ * L - γ * (a / γ) := by field_simp
  refine ⟨?_, fun heq => ?_⟩
  · have h := Real.log_le_sub_one_of_pos (div_pos hL hs)
    rw [Real.log_div hL.ne' hs.ne'] at h
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  · by_contra hne
    have hne' : L / (a / γ) ≠ 1 := fun e => hne ((div_eq_one_iff_eq hs.ne').1 e)
    have h := Real.log_lt_sub_one_of_pos (div_pos hL hs) hne'
    rw [Real.log_div hL.ne' hs.ne'] at h
    nlinarith [mul_lt_mul_of_pos_left h ha]

/-- The linear system for `A(z)` in Example 17.2 (`h(L) = −γL`, `L* = (1 − α)/(γ(1 − αβ))`). -/
def rbc_logSystem (q : Fin N → Fin N → ℝ) (zv : Fin N → ℝ) (α β : ℝ) (h : ℝ → ℝ) (Lstar : ℝ)
    (A : Fin N → ℝ) : Prop :=
  ∀ j', A j' = Real.log (zv j') / (1 - α * β) + StokeyLucasPrescott.DeterministicDP.coefC α β +
    ((1 - α) / (1 - α * β) * Real.log Lstar + h Lstar) + β * finiteChain_E q A j'

/-- **Acemoglu, Example 17.2, MS pp. 662–663.** With `u(C, L) = ln C − γL`, `F = zK^αL^{1−α}`,
`δ = 1`, any Markov chain on positive `z` and `L* = (1 − α)/(γ(1 − αβ)) ≤ L̄`: the system for `A`
has a unique solution, `V(K, z) = A(z) + α/(1 − αβ) ln K` solves (17.22), and the **unique**
maximisers are `π^l(K, z) = (1 − α)/(γ(1 − αβ))` (labour supply constant) and
`π^k(K, z) = αβzK^α(π^l)^{1−α}`, as in Example 17.1. -/
theorem example_17_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {γ Lbar : ℝ} (hγ : 0 < γ)
    (hLbar : (1 - α) / (γ * (1 - α * β)) ≤ Lbar) :
    (∃! A, rbc_logSystem q zv α β (fun L => -(γ * L)) ((1 - α) / (γ * (1 - α * β))) A) ∧
      ∀ A, rbc_logSystem q zv α β (fun L => -(γ * L)) ((1 - α) / (γ * (1 - α * β))) A →
        rbc_logBellman q zv α β (fun L => -(γ * L)) Lbar
          (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K) ∧
        ∀ K, 0 < K → ∀ j' L K', 0 < L → L ≤ Lbar → 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
          (rbc_logRHS q zv α β (fun L => -(γ * L))
              (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K)
              K j' L K' = A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K ↔
            L = (1 - α) / (γ * (1 - α * β)) ∧ K' = α * β * zv j' * K ^ α * L ^ (1 - α)) := by
  have hab : α * β < 1 := by nlinarith
  have ha : 0 < (1 - α) / (1 - α * β) := div_pos (by linarith) (by linarith)
  have hLs : (1 - α) / (γ * (1 - α * β)) = (1 - α) / (1 - α * β) / γ := by
    field_simp
  have hL0 : 0 < (1 - α) / (γ * (1 - α * β)) := by rw [hLs]; exact div_pos ha hγ
  refine ⟨brockMirman_linear_system hq hβ0.le hβ1 _, fun A hA => ?_⟩
  have hlab : ∀ L, 0 < L → L ≤ Lbar →
      (1 - α) / (1 - α * β) * Real.log L + -(γ * L) ≤
        (1 - α) / (1 - α * β) * Real.log ((1 - α) / (γ * (1 - α * β))) +
          -(γ * ((1 - α) / (γ * (1 - α * β)))) := fun L hL _ => by
    have := (rbc_labour ha hγ hL).1
    rw [hLs]; linarith
  obtain ⟨hb, hmax⟩ := rbc_logBellman_of hq hα0 hα1 hβ0 hβ1 hz hL0 hLbar hlab hA
  refine ⟨hb, fun K hK j' L K' hL0' hL1' hK0 hK1 => ?_⟩
  rw [hmax K hK j' L K' hL0' hL1' hK0 hK1]
  constructor
  · rintro ⟨hl, hk⟩
    have hL : L = (1 - α) / (γ * (1 - α * β)) := by
      rw [hLs]; exact (rbc_labour ha hγ hL0').2 (by rw [← hLs]; linarith)
    exact ⟨hL, by rw [hk]; ring⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨rfl, by rw [hk]; ring⟩

/-- **Acemoglu, (17.23) for Example 17.2, MS p. 662: the Euler equation.** With constant hours `L`
and `π^k(K, z) = αβzK^αL^{1−α}`, consumption `C = (1 − αβ)zK^αL^{1−α}` satisfies
`1/C = βE[R(π^k, z′)/C′ | z]` with `R = αz′(π^k)^{α−1}L^{1−α}`, for any chain. -/
theorem example_17_2_euler {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (j' : Fin N) :
    1 / (zv j' * K ^ α * L ^ (1 - α) - α * β * zv j' * K ^ α * L ^ (1 - α)) =
      β * finiteChain_E q (fun j =>
        α * zv j * (α * β * zv j' * K ^ α * L ^ (1 - α)) ^ (α - 1) * L ^ (1 - α) /
          (zv j * (α * β * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α) -
            α * β * zv j * (α * β * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α))) j' := by
  have hab : α * β < 1 := by nlinarith
  have h1 : 1 - α * β ≠ 0 := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  have hLa := Real.rpow_pos_of_pos hL (1 - α)
  set p := α * β * zv j' * K ^ α * L ^ (1 - α) with hp
  have hp0 : 0 < p := by have := hz j'; have := mul_pos hα0 hβ0; positivity
  have hpa := Real.rpow_pos_of_pos hp0 α
  have hterm : ∀ j, α * zv j * p ^ (α - 1) * L ^ (1 - α) /
      (zv j * p ^ α * L ^ (1 - α) - α * β * zv j * p ^ α * L ^ (1 - α)) =
      α / ((1 - α * β) * p) := fun j => by
    have := hz j
    have e : zv j * p ^ α * L ^ (1 - α) - α * β * zv j * p ^ α * L ^ (1 - α) =
        (1 - α * β) * (zv j * p ^ α * L ^ (1 - α)) := by ring
    rw [e, Real.rpow_sub_one hp0.ne']
    field_simp
  simp only [hterm, finiteChain_E_const hq]
  have e : zv j' * K ^ α * L ^ (1 - α) - p = (1 - α * β) * (zv j' * K ^ α * L ^ (1 - α)) := by
    rw [hp]; ring
  rw [e, hp]
  have := hz j'
  field_simp

/-- **Acemoglu, Example 17.2, MS p. 662: `B = αβ`.** With constant hours `L > 0` and the guess
`π^k = BzK^αL^{1−α}` (`0 < B < 1`), the Euler equation at one `(K, z)` forces `B = αβ`. -/
theorem example_17_2_B {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {zv : Fin N → ℝ} (hz : ∀ j, 0 < zv j) {B K L : ℝ} (hB0 : 0 < B) (hB1 : B < 1) (hK : 0 < K)
    (hL : 0 < L) {j' : Fin N}
    (h : 1 / (zv j' * K ^ α * L ^ (1 - α) - B * zv j' * K ^ α * L ^ (1 - α)) =
      β * finiteChain_E q (fun j =>
        α * zv j * (B * zv j' * K ^ α * L ^ (1 - α)) ^ (α - 1) * L ^ (1 - α) /
          (zv j * (B * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α) -
            B * zv j * (B * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α))) j') :
    B = α * β := by
  have h1 : 1 - B ≠ 0 := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  have hLa := Real.rpow_pos_of_pos hL (1 - α)
  set x := zv j' * K ^ α * L ^ (1 - α) with hx
  have hx0 : 0 < x := by have := hz j'; positivity
  have hp : B * zv j' * K ^ α * L ^ (1 - α) = B * x := by rw [hx]; ring
  rw [hp] at h
  have hp0 : 0 < B * x := mul_pos hB0 hx0
  have hpa := Real.rpow_pos_of_pos hp0 α
  have hterm : ∀ j, α * zv j * (B * x) ^ (α - 1) * L ^ (1 - α) /
      (zv j * (B * x) ^ α * L ^ (1 - α) - B * zv j * (B * x) ^ α * L ^ (1 - α)) =
      α / ((1 - B) * (B * x)) := fun j => by
    have := hz j
    have e : zv j * (B * x) ^ α * L ^ (1 - α) - B * zv j * (B * x) ^ α * L ^ (1 - α) =
        (1 - B) * (zv j * (B * x) ^ α * L ^ (1 - α)) := by ring
    rw [e, Real.rpow_sub_one hp0.ne']
    field_simp
  simp only [hterm, finiteChain_E_const hq] at h
  have e : x - B * x = (1 - B) * x := by ring
  rw [e] at h
  field_simp at h
  nlinarith [mul_pos (sub_pos.2 hB1) hx0]

/-- **Acemoglu, (17.23) for Example 17.2, MS p. 663: the intratemporal condition.** With
`C = (1 − B)zK^αL^{1−α}` and wage `w = (1 − α)zK^αL^{−α}`, `w·u_c = −u_l` reads
`(1 − α)zK^αL^{−α}/((1 − B)zK^αL^{1−α}) = γ`, which holds iff `L = (1 − α)/(γ(1 − B))`; with
`B = αβ`, `π^l = (1 − α)/(γ(1 − αβ))`. -/
theorem example_17_2_labour (hα1 : α < 1) {B γ z K L : ℝ} (hB1 : B < 1) (hγ : 0 < γ) (hz : 0 < z)
    (hK : 0 < K) (hL : 0 < L) :
    (1 - α) * z * K ^ α * L ^ (-α) / ((1 - B) * z * K ^ α * L ^ (1 - α)) = γ ↔
      L = (1 - α) / (γ * (1 - B)) := by
  have h1 : 1 - B ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  have e1 : L ^ (1 - α) = L * L ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_one]
  have hLa := Real.rpow_pos_of_pos hL (-α)
  rw [e1]
  have e2 : (1 - α) * z * K ^ α * L ^ (-α) / ((1 - B) * z * K ^ α * (L * L ^ (-α))) =
      (1 - α) / ((1 - B) * L) := by field_simp
  rw [e2]
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

/-- A maximiser of `a ln L + h(L)` on `(0, L̄]` exists when `a > 0`, `L̄ > 0` and `h` is continuous
and nonincreasing on `[0, L̄]` (`a ln L → −∞` as `L → 0`). -/
theorem rbc_labour_exists {a Lbar : ℝ} {h : ℝ → ℝ} (ha : 0 < a) (hLbar : 0 < Lbar)
    (hc : ContinuousOn h (Icc 0 Lbar)) (hanti : AntitoneOn h (Icc 0 Lbar)) :
    ∃ Lstar, 0 < Lstar ∧ Lstar ≤ Lbar ∧
      ∀ L, 0 < L → L ≤ Lbar → a * Real.log L + h L ≤ a * Real.log Lstar + h Lstar := by
  set M := a * Real.log Lbar + h Lbar
  set ε := min Lbar (Real.exp ((M - h 0) / a)) / 2
  have hε0 : 0 < ε := by positivity
  have hεL : ε < Lbar := by
    have := min_le_left Lbar (Real.exp ((M - h 0) / a)); simp only [ε]; linarith
  have hεe : ε < Real.exp ((M - h 0) / a) := by
    have := min_le_right Lbar (Real.exp ((M - h 0) / a))
    have := Real.exp_pos ((M - h 0) / a)
    simp only [ε]; linarith
  have hcont : ContinuousOn (fun L => a * Real.log L + h L) (Icc ε Lbar) :=
    (continuousOn_const.mul (Real.continuousOn_log.mono fun L hL => by
      exact ne_of_gt (hε0.trans_le hL.1))).add
      (hc.mono fun L hL => ⟨hε0.le.trans hL.1, hL.2⟩)
  obtain ⟨Lstar, hLs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨Lbar, hεL.le, le_rfl⟩ hcont
  refine ⟨Lstar, hε0.trans_le hLs.1, hLs.2, fun L hL0 hL1 => ?_⟩
  have hbar : M ≤ a * Real.log Lstar + h Lstar := hmax ⟨hεL.le, le_rfl⟩
  rcases le_or_gt ε L with hεL' | hLε
  · exact hmax ⟨hεL', hL1⟩
  · have hlog : Real.log L < (M - h 0) / a := by
      rw [← Real.log_exp ((M - h 0) / a)]
      exact Real.log_lt_log hL0 (hLε.trans hεe)
    have hh : h L ≤ h 0 := hanti ⟨le_rfl, hLbar.le⟩ ⟨hL0.le, hL1⟩ hL0.le
    have : a * Real.log L < M - h 0 := by
      have := mul_lt_mul_of_pos_left hlog ha
      rwa [mul_div_cancel₀ _ ha.ne'] at this
    linarith

/-- The maximiser of `a ln L + h(L)` on `(0, L̄]` is unique when `h` is concave there. -/
theorem rbc_labour_unique {a Lbar : ℝ} {h : ℝ → ℝ} (ha : 0 < a)
    (hconc : ConcaveOn ℝ (Icc 0 Lbar) h) {Lstar L : ℝ} (hLs0 : 0 < Lstar) (hLs1 : Lstar ≤ Lbar)
    (hmax : ∀ L, 0 < L → L ≤ Lbar → a * Real.log L + h L ≤ a * Real.log Lstar + h Lstar)
    (hL0 : 0 < L) (hL1 : L ≤ Lbar) (heq : a * Real.log L + h L = a * Real.log Lstar + h Lstar) :
    L = Lstar := by
  by_contra hne
  have hM0 : 0 < (L + Lstar) / 2 := by positivity
  have hM1 : (L + Lstar) / 2 ≤ Lbar := by linarith
  have hlog := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 hL0) (mem_Ioi.2 hLs0) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hh := hconc.2 ⟨hL0.le, hL1⟩ ⟨hLs0.le, hLs1⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlog hh
  have hm : (1 / 2 : ℝ) * L + 1 / 2 * Lstar = (L + Lstar) / 2 := by ring
  rw [hm] at hlog hh
  have := hmax _ hM0 hM1
  nlinarith [mul_lt_mul_of_pos_left hlog ha]

/-- **Acemoglu, Exercise 17.19, MS p. 694.** With `u(C, L) = ln C + h(L)`, `h` continuous,
nonincreasing and concave on `[0, L̄]` (`L̄ > 0`), Cobb–Douglas and `δ = 1`: there is a unique
`L* ∈ (0, L̄]` maximising `(1 − α)/(1 − αβ) ln L + h(L)`; with `A` solving the linear system,
`V = A(z) + α/(1 − αβ) ln K` solves (17.22), and `(L, K′)` is optimal at `(K, z)` iff `L = L*`
and `K′ = αβzK^α(L*)^{1−α}`: labour supply is the same at every capital stock and shock. -/
theorem exercise_17_19 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {h : ℝ → ℝ} {Lbar : ℝ} (hLbar : 0 < Lbar)
    (hc : ContinuousOn h (Icc 0 Lbar)) (hanti : AntitoneOn h (Icc 0 Lbar))
    (hconc : ConcaveOn ℝ (Icc 0 Lbar) h) :
    ∃ Lstar, 0 < Lstar ∧ Lstar ≤ Lbar ∧ (∃! A, rbc_logSystem q zv α β h Lstar A) ∧
      ∀ A, rbc_logSystem q zv α β h Lstar A →
        rbc_logBellman q zv α β h Lbar
          (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K) ∧
        ∀ K, 0 < K → ∀ j' L K', 0 < L → L ≤ Lbar → 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
          (rbc_logRHS q zv α β h
              (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K)
              K j' L K' = A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K ↔
            L = Lstar ∧ K' = α * β * zv j' * K ^ α * Lstar ^ (1 - α)) := by
  have hab : α * β < 1 := by nlinarith
  have ha : 0 < (1 - α) / (1 - α * β) := div_pos (by linarith) (by linarith)
  obtain ⟨Lstar, hL0, hL1, hmax⟩ := rbc_labour_exists ha hLbar hc hanti
  refine ⟨Lstar, hL0, hL1, brockMirman_linear_system hq hβ0.le hβ1 _, fun A hA => ?_⟩
  obtain ⟨hb, hm⟩ := rbc_logBellman_of hq hα0 hα1 hβ0 hβ1 hz hL0 hL1 hmax hA
  refine ⟨hb, fun K hK j' L K' hL0' hL1' hK0 hK1 => ?_⟩
  rw [hm K hK j' L K' hL0' hL1' hK0 hK1]
  constructor
  · rintro ⟨hl, hk⟩
    have hL := rbc_labour_unique ha hconc hL0 hL1 hmax hL0' hL1' hl
    subst hL
    exact ⟨rfl, by rw [hk]; ring⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨rfl, by rw [hk]; ring⟩

end RBCLog

section GeneralFOC

variable {N : ℕ}

/-- **Acemoglu, (17.23), MS p. 661: the intratemporal condition.** If hours `L₀ ∈ (L₀ − ε,
L₀ + ε)` maximise `L ↦ u(C(L), L)` locally, where `C(L) = F(K, L, z) + (1 − δ)K − K′` has
derivative `w = F_L` at `L₀` and `u` has partial derivatives `u_c`, `u_l` at `(C(L₀), L₀)`, then
`w·u_c = −u_l`. -/
theorem equation_17_23_labour {u : ℝ × ℝ → ℝ} {C : ℝ → ℝ} {L₀ w uc ul : ℝ}
    (hu : HasFDerivAt u (uc • ContinuousLinearMap.fst ℝ ℝ ℝ + ul • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (C L₀, L₀))
    (hC : HasDerivAt C w L₀) (hmax : IsLocalMax (fun L => u (C L, L)) L₀) :
    w * uc = -ul := by
  have hd := HasFDerivAt.comp_hasDerivAt (f := fun L => (C L, L)) L₀ hu
    (HasDerivAt.prodMk hC (hasDerivAt_id' L₀))
  have h0 := hmax.hasDerivAt_eq_zero hd
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at h0
  linarith

/-- **Acemoglu, (17.23), MS p. 661: the Euler equation.** With consumption and labour policies
`π^c, π^l`, the first-order condition `u_c(π^c, π^l)(K, z) = βE[V_K(π^k(K, z), z′) | z]` and the
envelope condition `V_K(K, z) = u_c(π^c, π^l)(K, z)·R(K, z)`, `R = F_K + 1 − δ`, give
`u_c(K, z) = βE[R(π^k(K, z), z′)u_c(π^k(K, z), z′) | z]`. Here `uc K z` stands for
`u_c(π^c(K, z), π^l(K, z))`. -/
theorem equation_17_23_euler {β : ℝ} {q : Fin N → Fin N → ℝ} {polk uc VK R : ℝ → Fin N → ℝ}
    (hfoc : ∀ K z, uc K z = β * finiteChain_E q (fun j => VK (polk K z) j) z)
    (henv : ∀ K z, VK K z = uc K z * R K z) (K : ℝ) (z : Fin N) :
    uc K z = β * finiteChain_E q (fun j => R (polk K z) j * uc (polk K z) j) z := by
  rw [hfoc]
  congr 2
  funext j
  rw [henv, mul_comm]

end GeneralFOC

section Detrending

/-- **Acemoglu, Exercise 17.18, MS p. 693: the detrended resource constraint.** With `F`
homogeneous of degree one, labour-augmenting productivity `zA`, `A′ = (1 + g)A > 0`, and
detrended `k̂ = K/A`, `ĉ = C/A`: `K′ ≤ F(K, zAL) + (1 − δ)K − C` iff
`(1 + g)k̂′ ≤ F(k̂, zL) + (1 − δ)k̂ − ĉ`. -/
theorem exercise_17_18_resources {F : ℝ → ℝ → ℝ}
    (hF : ∀ c K X, 0 < c → F (c * K) (c * X) = c * F K X) {A g δ z L kh kh' ch : ℝ}
    (hA : 0 < A) :
    (1 + g) * A * kh' ≤ F (A * kh) (z * A * L) + (1 - δ) * (A * kh) - A * ch ↔
      (1 + g) * kh' ≤ F kh (z * L) + (1 - δ) * kh - ch := by
  rw [show z * A * L = A * (z * L) by ring, hF A kh (z * L) hA]
  constructor
  · intro h
    have : A * ((1 + g) * kh') ≤ A * (F kh (z * L) + (1 - δ) * kh - ch) := by linarith
    exact le_of_mul_le_mul_left this hA
  · intro h
    have := mul_le_mul_of_nonneg_left h hA.le
    linarith

/-- **Acemoglu, Exercise 17.18, MS pp. 693–694: the detrended objective.** If `U(cC, L) =
c^{1−σ}U(C, L)` for `c > 0`, `C ≥ 0` (the balanced-growth class), then along `A(t) = (1 + g)ᵗA₀`
with detrended consumption `ĉ(t) ≥ 0`, `∑_{t<T} βᵗU(A(t)ĉ(t), L(t)) =
A₀^{1−σ} ∑_{t<T} (β(1 + g)^{1−σ})ᵗ U(ĉ(t), L(t))`: the detrended problem is stationary with
discount factor `β(1 + g)^{1−σ}` (which must be `< 1`). -/
theorem exercise_17_18_utility {U : ℝ → ℝ → ℝ} {σ : ℝ}
    (hU : ∀ c C L, 0 < c → 0 ≤ C → U (c * C) L = c ^ (1 - σ) * U C L) {A₀ g β : ℝ}
    (hA₀ : 0 < A₀) (hg : 0 < 1 + g) (ch Ls : ℕ → ℝ) (hch : ∀ t, 0 ≤ ch t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * U ((1 + g) ^ t * A₀ * ch t) (Ls t) =
      A₀ ^ (1 - σ) * ∑ t ∈ Finset.range T, (β * (1 + g) ^ (1 - σ)) ^ t * U (ch t) (Ls t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : 0 < (1 + g) ^ t * A₀ := by positivity
  have e : ((1 + g) ^ t) ^ (1 - σ) = ((1 + g) ^ (1 - σ)) ^ t :=
    calc ((1 + g) ^ t) ^ (1 - σ) = ((1 + g) ^ (t : ℝ)) ^ (1 - σ) := by rw [Real.rpow_natCast]
      _ = (1 + g) ^ ((t : ℝ) * (1 - σ)) := by rw [Real.rpow_mul hg.le]
      _ = (1 + g) ^ ((1 - σ) * (t : ℝ)) := by rw [mul_comm]
      _ = ((1 + g) ^ (1 - σ)) ^ (t : ℝ) := by rw [Real.rpow_mul hg.le]
      _ = ((1 + g) ^ (1 - σ)) ^ t := by rw [Real.rpow_natCast]
  rw [hU _ _ _ hc (hch t), Real.mul_rpow (by positivity) hA₀.le, e, mul_pow]
  ring

/-- The King–Plosser–Rebelo utilities `U(C, L) = C^{1−σ}v(L)/(1 − σ)` satisfy the homogeneity
hypothesis of `exercise_17_18_utility`. -/
theorem exercise_17_18_kpr {σ : ℝ} (v : ℝ → ℝ) :
    ∀ c C L : ℝ, 0 < c → 0 ≤ C → (c * C) ^ (1 - σ) * v L / (1 - σ) =
      c ^ (1 - σ) * (C ^ (1 - σ) * v L / (1 - σ)) := fun c C L hc hC => by
  rw [Real.mul_rpow hc.le hC]
  ring

/-- **Acemoglu, Exercise 17.18: the logarithmic case.** With `U(C, L) = ln C + h(L)` and `ĉ > 0`,
`∑_{t<T} βᵗU(A(t)ĉ(t), L(t)) = ∑_{t<T} βᵗ ln A(t) + ∑_{t<T} βᵗU(ĉ(t), L(t))`: detrending adds a
constant, so the detrended problem has discount factor `β`. -/
theorem exercise_17_18_log {h : ℝ → ℝ} {β : ℝ} (A ch Ls : ℕ → ℝ) (hA : ∀ t, 0 < A t)
    (hch : ∀ t, 0 < ch t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * (Real.log (A t * ch t) + h (Ls t)) =
      ∑ t ∈ Finset.range T, β ^ t * Real.log (A t) +
        ∑ t ∈ Finset.range T, β ^ t * (Real.log (ch t) + h (Ls t)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Real.log_mul (hA t).ne' (hch t).ne']
  ring

end Detrending

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The value function of the RBC model (Acemoglu, Proposition 17.4, Exercise 17.17)

(17.22) has two controls, `L ∈ [0, L̄]` and `K′ ∈ [0, F(K, L, z) + (1 − δ)K]`. We reduce it to
the one-control form of Chapter 16 with the **reduced return**
`Ũ(K, K′, z) = max {u(F(K, L, z) + (1 − δ)K − K′, L) : L ∈ [0, L̄], consumption ≥ 0}` and
`G(K, z) = [0, F(K, L̄, z) + (1 − δ)K]` (`brockMirman_G` with `f(K, z) = F(K, L̄, z)`).

* `rbc_Hyp`: the hypotheses of §17.3, with `u` **strictly** jointly concave (the book assumes only
  joint concavity, which does not give strict concavity of `V` or unique policies) and `F`
  strictly increasing in `L`; instance `rbc_Hyp_instance` (`u = √C − L²`,
  `F = √K + L + z_j`).
* `rbc_Ured_spec` (the labour problem has a maximiser), `rbc_Ured_tendsto` (continuity of `Ũ`:
  the upper half from compactness, the lower half by moving labour towards `L̄`),
  `rbc_Ured_concave` (concave, strictly in `K`), `rbc_Ured_strictMono_K`, `rbc_Ured_strictMono_z`.
* `rbc_assumption_16_2`, `_16_3`, `_16_4`, `_16_6`: Chapter 16's assumptions for `(G, Ũ)`.
* `proposition_17_4`: the bounded continuous solution `V` of (17.22) is unique, equals `V*`, is
  strictly concave and strictly increasing in `K`, strictly increasing in `z`; the policies
  `π^k` (continuous) and `π^l` are unique: `(L, K′)` attains the maximum in (17.22) iff
  `(L, K′) = (π^l, π^k)`; `proposition_17_4_deriv`: `V(·, z)` is differentiable at `K > 0` with
  positive consumption, `V_K = u_c(F_K + 1 − δ)`. `exercise_17_17` restates it.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology BoundedContinuousFunction
open Acemoglu.StochasticDynamicProgramming StokeyLucasPrescott.StochasticDP

section ReducedReturn

variable {N : ℕ}

/-- Consumption `F(K, L, z) + (1 − δ)K − K′`. -/
def rbc_C (F : Fin N → ℝ → ℝ → ℝ) (δ : ℝ) (z : Fin N) (K K' L : ℝ) : ℝ :=
  F z K L + (1 - δ) * K - K'

/-- Feasible labour: `L ∈ [0, L̄]` with nonnegative consumption. -/
def rbc_Lset (F : Fin N → ℝ → ℝ → ℝ) (δ Lbar : ℝ) (z : Fin N) (K K' : ℝ) : Set ℝ :=
  {L | L ∈ Icc 0 Lbar ∧ 0 ≤ rbc_C F δ z K K' L}

/-- The payoff of hours `L`: `u(F(K, L, z) + (1 − δ)K − K′, L)`. -/
def rbc_phi (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ : ℝ) (z : Fin N) (K K' L : ℝ) : ℝ :=
  u (rbc_C F δ z K K' L) L

/-- The reduced return `Ũ(K, K′, z) = sup_L u(F(K, L, z) + (1 − δ)K − K′, L)`. -/
noncomputable def rbc_Ured (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ Lbar : ℝ) (z : Fin N)
    (K K' : ℝ) : ℝ :=
  sSup (rbc_phi u F δ z K K' '' rbc_Lset F δ Lbar z K K')

/-- **The hypotheses of §17.3 (MS p. 660)**, as needed: `0 ≤ δ ≤ 1`, `K̄, L̄ ≥ 0`; `u` continuous,
strictly increasing in `C` and **strictly** jointly concave on `[0, ∞) × [0, L̄]`; `F(·, ·, z)`
continuous and jointly concave, strictly concave and strictly increasing in `K`, strictly
increasing in `L`, `F(0, L, z) ≥ 0`, strictly increasing in `z`; and `F(K, L̄, z) + (1 − δ)K ≤ K̄`
on `[0, K̄]`. -/
structure rbc_Hyp (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ Kbar Lbar : ℝ) : Prop where
  delta_nonneg : 0 ≤ δ
  delta_le_one : δ ≤ 1
  Kbar_nonneg : 0 ≤ Kbar
  Lbar_nonneg : 0 ≤ Lbar
  u_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Ici 0 ×ˢ Icc 0 Lbar)
  u_strictMono : ∀ L ∈ Icc 0 Lbar, StrictMonoOn (fun C => u C L) (Ici 0)
  u_strictConcave : StrictConcaveOn ℝ (Ici 0 ×ˢ Icc 0 Lbar) (fun p : ℝ × ℝ => u p.1 p.2)
  F_cont : ∀ z, ContinuousOn (fun p : ℝ × ℝ => F z p.1 p.2) (Ici 0 ×ˢ Icc 0 Lbar)
  F_concave : ∀ z, ConcaveOn ℝ (Ici 0 ×ˢ Icc 0 Lbar) (fun p : ℝ × ℝ => F z p.1 p.2)
  F_strictConcave_K : ∀ z, ∀ L ∈ Icc 0 Lbar, StrictConcaveOn ℝ (Ici 0) (fun K => F z K L)
  F_strictMono_K : ∀ z, ∀ L ∈ Icc 0 Lbar, StrictMonoOn (fun K => F z K L) (Ici 0)
  F_strictMono_L : ∀ z K, 0 ≤ K → StrictMonoOn (F z K) (Icc 0 Lbar)
  F_nonneg : ∀ z, ∀ L ∈ Icc 0 Lbar, 0 ≤ F z 0 L
  F_strictMono_z : ∀ K L, 0 ≤ K → L ∈ Icc 0 Lbar → StrictMono fun z => F z K L
  Kbar_max : ∀ z K, 0 ≤ K → K ≤ Kbar → F z K Lbar + (1 - δ) * K ≤ Kbar

variable {u : ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {δ Kbar Lbar : ℝ}

theorem rbc_F_tendsto (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {a ℓ : ℕ → ℝ} {K L : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hℓ : ∀ n, ℓ n ∈ Icc 0 Lbar) (hK : 0 ≤ K) (hL : L ∈ Icc 0 Lbar)
    (hta : Tendsto a atTop (𝓝 K)) (htℓ : Tendsto ℓ atTop (𝓝 L)) :
    Tendsto (fun n => F z (a n) (ℓ n)) atTop (𝓝 (F z K L)) := by
  have hc := ((h.F_cont z) (K, L) ⟨hK, hL⟩).tendsto
  exact hc.comp (tendsto_nhdsWithin_iff.2 ⟨hta.prodMk_nhds htℓ,
    Eventually.of_forall fun n => ⟨ha n, hℓ n⟩⟩)

theorem rbc_u_tendsto (h : rbc_Hyp u F δ Kbar Lbar) {c ℓ : ℕ → ℝ} {C L : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hℓ : ∀ n, ℓ n ∈ Icc 0 Lbar) (hC : 0 ≤ C) (hL : L ∈ Icc 0 Lbar)
    (htc : Tendsto c atTop (𝓝 C)) (htℓ : Tendsto ℓ atTop (𝓝 L)) :
    Tendsto (fun n => u (c n) (ℓ n)) atTop (𝓝 (u C L)) := by
  have hu := (h.u_cont (C, L) ⟨hC, hL⟩).tendsto
  exact hu.comp (tendsto_nhdsWithin_iff.2 ⟨htc.prodMk_nhds htℓ,
    Eventually.of_forall fun n => ⟨hc n, hℓ n⟩⟩)

theorem rbc_C_concave_L (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K K' L₁ L₂ t : ℝ}
    (hK : 0 ≤ K) (hL₁ : L₁ ∈ Icc 0 Lbar) (hL₂ : L₂ ∈ Icc 0 Lbar) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * rbc_C F δ z K K' L₁ + t * rbc_C F δ z K K' L₂ ≤
      rbc_C F δ z K K' ((1 - t) * L₁ + t * L₂) := by
  have := (h.F_concave z).2 (x := (K, L₁)) (y := (K, L₂)) ⟨hK, hL₁⟩ ⟨hK, hL₂⟩
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  rw [show (1 - t) * K + t * K = K by ring] at this
  unfold rbc_C
  nlinarith

/-- **The labour problem has a maximiser.** If `K ≥ 0` and `K′ ≤ F(K, L̄, z) + (1 − δ)K`, some
feasible `L` attains `Ũ(K, K′, z)`, which bounds every feasible payoff. -/
theorem rbc_Ured_spec (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K K' : ℝ} (hK : 0 ≤ K)
    (hfeas : 0 ≤ rbc_C F δ z K K' Lbar) :
    ∃ L ∈ rbc_Lset F δ Lbar z K K', rbc_Ured u F δ Lbar z K K' = rbc_phi u F δ z K K' L ∧
      ∀ L' ∈ rbc_Lset F δ Lbar z K K', rbc_phi u F δ z K K' L' ≤ rbc_Ured u F δ Lbar z K K' := by
  have hFc : ContinuousOn (F z K) (Icc 0 Lbar) :=
    (h.F_cont z).comp (continuousOn_const.prodMk continuousOn_id) fun L hL => ⟨hK, hL⟩
  have hCc : ContinuousOn (rbc_C F δ z K K') (Icc 0 Lbar) :=
    (hFc.add continuousOn_const).sub continuousOn_const
  have hclosed : IsClosed (rbc_Lset F δ Lbar z K K') := by
    have := hCc.preimage_isClosed_of_isClosed (t := Ici (0 : ℝ)) isClosed_Icc isClosed_Ici
    convert this using 1
    ext L; simp [rbc_Lset, and_comm]
  have hcpt : IsCompact (rbc_Lset F δ Lbar z K K') :=
    isCompact_Icc.of_isClosed_subset hclosed fun L hL => hL.1
  have hne : (rbc_Lset F δ Lbar z K K').Nonempty :=
    ⟨Lbar, ⟨h.Lbar_nonneg, le_rfl⟩, hfeas⟩
  have hφc : ContinuousOn (rbc_phi u F δ z K K') (rbc_Lset F δ Lbar z K K') :=
    h.u_cont.comp ((hCc.mono fun L hL => hL.1).prodMk continuousOn_id) fun L hL => ⟨hL.2, hL.1⟩
  obtain ⟨L, hL, hmax⟩ := hcpt.exists_isMaxOn hne hφc
  have hG : IsGreatest (rbc_phi u F δ z K K' '' rbc_Lset F δ Lbar z K K')
      (rbc_phi u F δ z K K' L) :=
    ⟨⟨L, hL, rfl⟩, by rintro _ ⟨L', hL', rfl⟩; exact hmax hL'⟩
  have heq : rbc_Ured u F δ Lbar z K K' = rbc_phi u F δ z K K' L := hG.csSup_eq
  exact ⟨L, hL, heq, fun L' hL' => heq ▸ hmax hL'⟩

/-- **Lower semicontinuity of the feasible labour set.** Along `(a_n, b_n) → (K, K′)` with
`K′ ≤ F(K, L̄) + (1 − δ)K` (and likewise for each `n`), every feasible `L*` at the limit is the
limit of feasible `L̃_n`: move from `L*` towards `L̄` just enough to restore nonnegative
consumption. -/
theorem rbc_Lset_lsc (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {a b : ℕ → ℝ} {K K' Ls : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, 0 ≤ rbc_C F δ z (a n) (b n) Lbar) (hK : 0 ≤ K)
    (hLs : Ls ∈ rbc_Lset F δ Lbar z K K') (hta : Tendsto a atTop (𝓝 K))
    (htb : Tendsto b atTop (𝓝 K')) :
    ∃ Lt : ℕ → ℝ, (∀ n, Lt n ∈ rbc_Lset F δ Lbar z (a n) (b n)) ∧
      Tendsto Lt atTop (𝓝 Ls) := by
  have hLbar : Lbar ∈ Icc 0 Lbar := ⟨h.Lbar_nonneg, le_rfl⟩
  have hCt : ∀ L ∈ Icc 0 Lbar, Tendsto (fun n => rbc_C F δ z (a n) (b n) L) atTop
      (𝓝 (rbc_C F δ z K K' L)) := fun L hL =>
    ((rbc_F_tendsto h z ha (fun _ => hL) hK hL hta tendsto_const_nhds).add
      (hta.const_mul (1 - δ))).sub htb
  have hfeas : 0 ≤ rbc_C F δ z K K' Lbar := hLs.2.trans (by
    unfold rbc_C
    have := (h.F_strictMono_L z K hK).monotoneOn hLs.1 hLbar hLs.1.2
    linarith)
  rcases hfeas.lt_or_eq with hpos | hzero
  · -- slack at `L̄`: `L̃_n = L* + t_n(L̄ − L*)`, `t_n → 0`
    set m : ℕ → ℝ := fun n => max 0 (-rbc_C F δ z (a n) (b n) Ls)
    set d : ℕ → ℝ := fun n => rbc_C F δ z (a n) (b n) Lbar
    set t : ℕ → ℝ := fun n => m n / (m n + d n)
    have hm0 : ∀ n, 0 ≤ m n := fun n => le_max_left _ _
    have ht0 : ∀ n, 0 ≤ t n := fun n => div_nonneg (hm0 n) (add_nonneg (hm0 n) (hab n))
    have ht1 : ∀ n, t n ≤ 1 := fun n => div_le_one_of_le₀ (by linarith [hab n])
      (add_nonneg (hm0 n) (hab n))
    refine ⟨fun n => (1 - t n) * Ls + t n * Lbar, fun n => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · nlinarith [ht0 n, ht1 n, hLs.1.1, hLs.1.2]
    · nlinarith [ht0 n, ht1 n, hLs.1.1, hLs.1.2]
    · refine le_trans ?_ (rbc_C_concave_L h z (ha n) hLs.1 hLbar (ht0 n) (ht1 n))
      by_cases hmd : m n + d n = 0
      · have hm : m n = 0 := by linarith [hm0 n, hab n]
        have : t n = 0 := by simp only [t, hmd, div_zero]
        rw [this]
        have : 0 ≤ rbc_C F δ z (a n) (b n) Ls := by
          have := le_max_right 0 (-rbc_C F δ z (a n) (b n) Ls)
          change _ ≤ m n at this
          linarith
        linarith
      · have hpos' : 0 < m n + d n := lt_of_le_of_ne (add_nonneg (hm0 n) (hab n)) (Ne.symm hmd)
        have e : (1 - t n) * rbc_C F δ z (a n) (b n) Ls + t n * d n =
            d n * (rbc_C F δ z (a n) (b n) Ls + m n) / (m n + d n) := by
          simp only [t]; field_simp; ring
        change 0 ≤ (1 - t n) * rbc_C F δ z (a n) (b n) Ls + t n * d n
        rw [e]
        have : 0 ≤ rbc_C F δ z (a n) (b n) Ls + m n := by
          have := le_max_right 0 (-rbc_C F δ z (a n) (b n) Ls)
          change _ ≤ m n at this
          linarith
        exact div_nonneg (mul_nonneg (hab n) this) hpos'.le
    · have hmt : Tendsto m atTop (𝓝 (max 0 (-rbc_C F δ z K K' Ls))) :=
        tendsto_const_nhds.max (hCt Ls hLs.1).neg
      rw [max_eq_left (by linarith [hLs.2])] at hmt
      have hdt : Tendsto d atTop (𝓝 (rbc_C F δ z K K' Lbar)) := hCt Lbar hLbar
      have htt : Tendsto t atTop (𝓝 0) := by
        have := hmt.div (hmt.add hdt) (by linarith)
        rw [zero_add, zero_div] at this
        exact this
      have := (((tendsto_const_nhds (x := (1 : ℝ))).sub htt).mul
        (tendsto_const_nhds (x := Ls))).add (htt.mul (tendsto_const_nhds (x := Lbar)))
      simpa using this
  · -- no slack at `L̄`: then `L* = L̄`
    have hLsbar : Ls = Lbar := by
      by_contra hne
      have hlt := (h.F_strictMono_L z K hK) hLs.1 hLbar (lt_of_le_of_ne hLs.1.2 hne)
      have := hLs.2
      unfold rbc_C at this hzero
      linarith
    exact ⟨fun _ => Lbar, fun n => ⟨hLbar, hab n⟩, hLsbar ▸ tendsto_const_nhds⟩

/-- **Continuity of the reduced return** along sequences in the graph of `G`. -/
theorem rbc_Ured_tendsto (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {a b : ℕ → ℝ} {K K' : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, 0 ≤ rbc_C F δ z (a n) (b n) Lbar) (hK : 0 ≤ K)
    (hKK : 0 ≤ rbc_C F δ z K K' Lbar) (hta : Tendsto a atTop (𝓝 K))
    (htb : Tendsto b atTop (𝓝 K')) :
    Tendsto (fun n => rbc_Ured u F δ Lbar z (a n) (b n)) atTop
      (𝓝 (rbc_Ured u F δ Lbar z K K')) := by
  choose L hL hLeq hLmax using fun n => rbc_Ured_spec h z (ha n) (hab n)
  obtain ⟨Ls, hLs, hLseq, -⟩ := rbc_Ured_spec h z hK hKK
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨Lℓ, hLℓ, ms, hms, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n => L (ns n))
    fun n => (hL (ns n)).1
  refine ⟨ms, ?_⟩
  have hns' : Tendsto (fun n => ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
  have hta' := hta.comp hns'
  have htb' := htb.comp hns'
  have hCt : Tendsto (fun n => rbc_C F δ z (a (ns (ms n))) (b (ns (ms n))) (L (ns (ms n))))
      atTop (𝓝 (rbc_C F δ z K K' Lℓ)) :=
    ((rbc_F_tendsto h z (fun n => ha _) (fun n => (hL _).1) hK hLℓ hta' hlim).add
      (hta'.const_mul (1 - δ))).sub htb'
  have hC0 : 0 ≤ rbc_C F δ z K K' Lℓ := ge_of_tendsto' hCt fun n => (hL _).2
  have hφt : Tendsto (fun n => rbc_Ured u F δ Lbar z (a (ns (ms n))) (b (ns (ms n)))) atTop
      (𝓝 (rbc_phi u F δ z K K' Lℓ)) := by
    simp only [hLeq]
    exact rbc_u_tendsto h (fun n => (hL _).2) (fun n => (hL _).1) hC0 hLℓ hCt hlim
  have hup : rbc_phi u F δ z K K' Lℓ ≤ rbc_Ured u F δ Lbar z K K' :=
    (rbc_Ured_spec h z hK hKK).choose_spec.2.2 Lℓ ⟨hLℓ, hC0⟩
  obtain ⟨Lt, hLt, htLt⟩ := rbc_Lset_lsc h z (a := fun n => a (ns (ms n)))
    (b := fun n => b (ns (ms n))) (fun n => ha _) (fun n => hab _) hK hLs hta' htb'
  have hCt' : Tendsto (fun n => rbc_C F δ z (a (ns (ms n))) (b (ns (ms n))) (Lt n))
      atTop (𝓝 (rbc_C F δ z K K' Ls)) :=
    ((rbc_F_tendsto h z (fun n => ha _) (fun n => (hLt n).1) hK hLs.1 hta' htLt).add
      (hta'.const_mul (1 - δ))).sub htb'
  have hlow := rbc_u_tendsto h (fun n => (hLt n).2) (fun n => (hLt n).1) hLs.2 hLs.1 hCt' htLt
  have hdown : rbc_Ured u F δ Lbar z K K' ≤ rbc_phi u F δ z K K' Lℓ := by
    rw [hLseq]
    exact le_of_tendsto_of_tendsto' hlow hφt fun n => hLmax _ _ (hLt n)
  rw [le_antisymm hup hdown] at hφt
  exact hφt

/-- **Concavity of the reduced return**, strict when the capital stocks differ. -/
theorem rbc_Ured_concave (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K₁ K₁' K₂ K₂' θ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hf₁ : 0 ≤ rbc_C F δ z K₁ K₁' Lbar)
    (hf₂ : 0 ≤ rbc_C F δ z K₂ K₂' Lbar) (h0 : 0 < θ) (h1 : θ < 1) :
    θ * rbc_Ured u F δ Lbar z K₁ K₁' + (1 - θ) * rbc_Ured u F δ Lbar z K₂ K₂' ≤
        rbc_Ured u F δ Lbar z (θ * K₁ + (1 - θ) * K₂) (θ * K₁' + (1 - θ) * K₂') ∧
      (K₁ ≠ K₂ → θ * rbc_Ured u F δ Lbar z K₁ K₁' + (1 - θ) * rbc_Ured u F δ Lbar z K₂ K₂' <
        rbc_Ured u F δ Lbar z (θ * K₁ + (1 - θ) * K₂) (θ * K₁' + (1 - θ) * K₂')) := by
  obtain ⟨L₁, hL₁, he₁, -⟩ := rbc_Ured_spec h z hK₁ hf₁
  obtain ⟨L₂, hL₂, he₂, -⟩ := rbc_Ured_spec h z hK₂ hf₂
  set Kθ := θ * K₁ + (1 - θ) * K₂
  set Kθ' := θ * K₁' + (1 - θ) * K₂'
  set Lθ := θ * L₁ + (1 - θ) * L₂
  have hKθ : 0 ≤ Kθ := by positivity
  have hLθ : Lθ ∈ Icc 0 Lbar := ⟨by nlinarith [hL₁.1.1, hL₂.1.1], by nlinarith [hL₁.1.2, hL₂.1.2]⟩
  have hF := (h.F_concave z).2 (x := (K₁, L₁)) (y := (K₂, L₂)) ⟨hK₁, hL₁.1⟩ ⟨hK₂, hL₂.1⟩ h0.le
    (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hF
  set C₁ := rbc_C F δ z K₁ K₁' L₁
  set C₂ := rbc_C F δ z K₂ K₂' L₂
  have hCθ : θ * C₁ + (1 - θ) * C₂ ≤ rbc_C F δ z Kθ Kθ' Lθ := by
    simp only [C₁, C₂, rbc_C, Kθ, Kθ', Lθ]; nlinarith
  have hmix0 : 0 ≤ θ * C₁ + (1 - θ) * C₂ := by
    have := mul_nonneg h0.le hL₁.2; have := mul_nonneg (by linarith : 0 ≤ 1 - θ) hL₂.2; linarith
  have hfθ : 0 ≤ rbc_C F δ z Kθ Kθ' Lbar := by
    have := (h.F_strictMono_L z Kθ hKθ).monotoneOn hLθ ⟨h.Lbar_nonneg, le_rfl⟩ hLθ.2
    have := hmix0.trans hCθ
    unfold rbc_C at this ⊢; linarith
  obtain ⟨-, -, -, hθmax⟩ := rbc_Ured_spec h z hKθ hfθ
  have hLθmem : Lθ ∈ rbc_Lset F δ Lbar z Kθ Kθ' := ⟨hLθ, hmix0.trans hCθ⟩
  have hbound := hθmax Lθ hLθmem
  have hu := h.u_strictConcave.concaveOn.2 (x := (C₁, L₁)) (y := (C₂, L₂)) ⟨hL₁.2, hL₁.1⟩
    ⟨hL₂.2, hL₂.1⟩ h0.le (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hu
  have hmono : u (θ * C₁ + (1 - θ) * C₂) Lθ ≤ rbc_phi u F δ z Kθ Kθ' Lθ :=
    (h.u_strictMono Lθ hLθ).monotoneOn hmix0 (hmix0.trans hCθ) hCθ
  rw [he₁, he₂]
  refine ⟨by
    change θ * u C₁ L₁ + (1 - θ) * u C₂ L₂ ≤ _
    linarith, fun hne => ?_⟩
  change θ * u C₁ L₁ + (1 - θ) * u C₂ L₂ < _
  by_cases hp : (C₁, L₁) = (C₂, L₂)
  · obtain ⟨hC, hL⟩ := Prod.mk.inj hp
    have hFs := (h.F_strictConcave_K z L₁ hL₁.1).2 (mem_Ici.2 hK₁) (mem_Ici.2 hK₂) hne h0
      (by linarith : 0 < 1 - θ) (by ring)
    simp only [smul_eq_mul] at hFs
    have hLθ' : Lθ = L₁ := by simp only [Lθ, ← hL]; ring
    have hCθs : θ * C₁ + (1 - θ) * C₂ < rbc_C F δ z Kθ Kθ' Lθ := by
      rw [hLθ']
      simp only [C₁, C₂, rbc_C, Kθ, Kθ', ← hL] at hC ⊢
      nlinarith
    have hlt : u (θ * C₁ + (1 - θ) * C₂) Lθ < rbc_phi u F δ z Kθ Kθ' Lθ :=
      h.u_strictMono Lθ hLθ hmix0 (hmix0.trans hCθs.le) hCθs
    linarith
  · have hus := h.u_strictConcave.2 (x := (C₁, L₁)) (y := (C₂, L₂)) ⟨hL₁.2, hL₁.1⟩
      ⟨hL₂.2, hL₂.1⟩ hp h0 (by linarith : 0 < 1 - θ) (by ring)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hus
    linarith

/-- The reduced return is strictly increasing in `K`. -/
theorem rbc_Ured_strictMono_K (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K₁ K₂ K' : ℝ}
    (hK₁ : 0 ≤ K₁) (hlt : K₁ < K₂) (hf₁ : 0 ≤ rbc_C F δ z K₁ K' Lbar)
    (hf₂ : 0 ≤ rbc_C F δ z K₂ K' Lbar) :
    rbc_Ured u F δ Lbar z K₁ K' < rbc_Ured u F δ Lbar z K₂ K' := by
  obtain ⟨L₁, hL₁, he₁, -⟩ := rbc_Ured_spec h z hK₁ hf₁
  obtain ⟨-, -, -, hmax⟩ := rbc_Ured_spec h z (hK₁.trans hlt.le) hf₂
  have hF := h.F_strictMono_K z L₁ hL₁.1 (mem_Ici.2 hK₁) (mem_Ici.2 (hK₁.trans hlt.le)) hlt
  have hδ : (1 - δ) * K₁ ≤ (1 - δ) * K₂ :=
    mul_le_mul_of_nonneg_left hlt.le (by linarith [h.delta_le_one])
  have hC : rbc_C F δ z K₁ K' L₁ < rbc_C F δ z K₂ K' L₁ := by
    unfold rbc_C; simp only at hF; linarith
  have hmem : L₁ ∈ rbc_Lset F δ Lbar z K₂ K' := ⟨hL₁.1, hL₁.2.trans hC.le⟩
  rw [he₁]
  exact (h.u_strictMono L₁ hL₁.1 hL₁.2 (hL₁.2.trans hC.le) hC).trans_le (hmax L₁ hmem)

/-- The reduced return is strictly increasing in `z`. -/
theorem rbc_Ured_strictMono_z (h : rbc_Hyp u F δ Kbar Lbar) {z z' : Fin N} (hzz : z < z')
    {K K' : ℝ} (hK : 0 ≤ K) (hf : 0 ≤ rbc_C F δ z K K' Lbar)
    (hf' : 0 ≤ rbc_C F δ z' K K' Lbar) :
    rbc_Ured u F δ Lbar z K K' < rbc_Ured u F δ Lbar z' K K' := by
  obtain ⟨L₁, hL₁, he₁, -⟩ := rbc_Ured_spec h z hK hf
  obtain ⟨-, -, -, hmax⟩ := rbc_Ured_spec h z' hK hf'
  have hF := h.F_strictMono_z K L₁ hK hL₁.1 hzz
  have hC : rbc_C F δ z K K' L₁ < rbc_C F δ z' K K' L₁ := by
    unfold rbc_C; simp only at hF; linarith
  have hmem : L₁ ∈ rbc_Lset F δ Lbar z' K K' := ⟨hL₁.1, hL₁.2.trans hC.le⟩
  rw [he₁]
  exact (h.u_strictMono L₁ hL₁.1 hL₁.2 (hL₁.2.trans hC.le) hC).trans_le (hmax L₁ hmem)

/-- At most one optimal labour supply: `L ↦ u(C(L), L)` is strictly concave on the feasible set. -/
theorem rbc_labour_unique' (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K K' L₁ L₂ : ℝ}
    (hK : 0 ≤ K) (hL₁ : L₁ ∈ rbc_Lset F δ Lbar z K K') (hL₂ : L₂ ∈ rbc_Lset F δ Lbar z K K')
    (hmax : ∀ L ∈ rbc_Lset F δ Lbar z K K', rbc_phi u F δ z K K' L ≤ rbc_phi u F δ z K K' L₁)
    (heq : rbc_phi u F δ z K K' L₂ = rbc_phi u F δ z K K' L₁) : L₂ = L₁ := by
  by_contra hne
  have hmid : (1 - 1 / 2) * L₁ + 1 / 2 * L₂ ∈ Icc 0 Lbar :=
    ⟨by nlinarith [hL₁.1.1, hL₂.1.1], by nlinarith [hL₁.1.2, hL₂.1.2]⟩
  have hC := rbc_C_concave_L h z (K' := K') hK hL₁.1 hL₂.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmix0 : 0 ≤ (1 - 1 / 2) * rbc_C F δ z K K' L₁ + 1 / 2 * rbc_C F δ z K K' L₂ := by
    have := hL₁.2; have := hL₂.2; linarith
  have hp : (rbc_C F δ z K K' L₁, L₁) ≠ (rbc_C F δ z K K' L₂, L₂) := fun e =>
    hne (Prod.mk.inj e).2.symm
  have hus := h.u_strictConcave.2 (x := (rbc_C F δ z K K' L₁, L₁))
    (y := (rbc_C F δ z K K' L₂, L₂)) ⟨hL₁.2, hL₁.1⟩ ⟨hL₂.2, hL₂.1⟩ hp
    (by norm_num : (0 : ℝ) < 1 - 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hus
  have hmono := (h.u_strictMono _ hmid).monotoneOn hmix0 (hmix0.trans hC) hC
  have := hmax _ ⟨hmid, hmix0.trans hC⟩
  unfold rbc_phi at this heq
  linarith

end ReducedReturn

section Assumptions

variable {N : ℕ} {u : ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {δ Kbar Lbar : ℝ}

/-- The return of the reduced problem on `X = [0, K̄]`: `Ũ(K, K′, z)`. -/
noncomputable def rbc_U (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ Kbar Lbar : ℝ)
    (p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N) : ℝ :=
  rbc_Ured u F δ Lbar p.2.2 (p.1.1 0) (p.2.1.1 0)

/-- The capital correspondence `G(K, z) = [0, F(K, L̄, z) + (1 − δ)K]`. -/
abbrev rbc_G (F : Fin N → ℝ → ℝ → ℝ) (δ Kbar Lbar : ℝ) :=
  brockMirman_G (fun z K => F z K Lbar) δ Kbar

/-- The resource side of `rbc_Hyp` is a Brock–Mirman technology `f(K, z) = F(K, L̄, z)` (with
`u = id`), so `G` inherits `brockMirman_assumption_16_2`–`16_6`. -/
theorem rbc_bm_Hyp (h : rbc_Hyp u F δ Kbar Lbar) :
    brockMirman_Hyp id (fun z K => F z K Lbar) δ Kbar where
  delta_nonneg := h.delta_nonneg
  delta_le_one := h.delta_le_one
  kbar_nonneg := h.Kbar_nonneg
  u_cont := continuousOn_id
  u_strictMono := strictMono_id.strictMonoOn _
  u_concave := concaveOn_id (convex_Ici 0)
  f_cont := fun z =>
    (h.F_cont z).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hK => ⟨hK, h.Lbar_nonneg, le_rfl⟩
  f_strictMono := fun z => h.F_strictMono_K z Lbar ⟨h.Lbar_nonneg, le_rfl⟩
  f_strictConcave := fun z => h.F_strictConcave_K z Lbar ⟨h.Lbar_nonneg, le_rfl⟩
  f_nonneg := fun z => h.F_nonneg z Lbar ⟨h.Lbar_nonneg, le_rfl⟩
  f_strictMono_z := fun K hK => h.F_strictMono_z K Lbar hK ⟨h.Lbar_nonneg, le_rfl⟩
  kbar_max := h.Kbar_max

theorem rbc_G_iff (y x : brockMirman_SX Kbar) (z : Fin N) :
    y ∈ rbc_G F δ Kbar Lbar (x, z) ↔ 0 ≤ rbc_C F δ z (x.1 0) (y.1 0) Lbar := by
  change y.1 0 ≤ F z (x.1 0) Lbar + (1 - δ) * (x.1 0) ↔ _
  unfold rbc_C
  constructor <;> intro <;> linarith

/-- **Assumption 16.2 holds for the reduced problem** (continuity of `Ũ` is
`rbc_Ured_tendsto`). -/
theorem rbc_assumption_16_2 (h : rbc_Hyp u F δ Kbar Lbar) :
    assumption_16_2 (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) := by
  have hB := brockMirman_assumption_16_2 (rbc_bm_Hyp h)
  refine ⟨hB.compact, hB.nonempty, hB.compact_valued, hB.lhc, hB.uhc, ?_⟩
  have hg : ContinuousOn
      (fun q : Fin N × (brockMirman_SX Kbar × brockMirman_SX Kbar) =>
        rbc_Ured u F δ Lbar q.1 (q.2.1.1 0) (q.2.2.1 0))
      {q | 0 ≤ rbc_C F δ q.1 (q.2.1.1 0) (q.2.2.1 0) Lbar} := by
    refine continuousOn_prod_of_discrete_left.2 fun z => ?_
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro xs x hxs
    have hc0 := brockMirman_coord_continuous Kbar
    have h1 : Tendsto (fun n => (xs n).1.1.1 0) atTop (𝓝 (x.1.1.1 0)) :=
      ((hc0.comp (continuous_fst.comp continuous_subtype_val)).tendsto x).comp hxs
    have h2 : Tendsto (fun n => (xs n).1.2.1 0) atTop (𝓝 (x.1.2.1 0)) :=
      ((hc0.comp (continuous_snd.comp continuous_subtype_val)).tendsto x).comp hxs
    exact rbc_Ured_tendsto h z (fun n => (brockMirman_mem (xs n).1.1).1) (fun n => (xs n).2)
      (brockMirman_mem x.1.1).1 x.2 h1 h2
  have he : Continuous fun p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N =>
      (p.2.2, (p.1, p.2.1)) :=
    continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
  have hmaps : MapsTo (fun p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N =>
      (p.2.2, (p.1, p.2.1))) (stochBellman_XG (rbc_G F δ Kbar Lbar))
      {q | 0 ≤ rbc_C F δ q.1 (q.2.1.1 0) (q.2.2.1 0) Lbar} := fun p hp =>
    (rbc_G_iff p.2.1 p.1 p.2.2).1 hp
  change ContinuousOn ((fun q : Fin N × (brockMirman_SX Kbar × brockMirman_SX Kbar) =>
      rbc_Ured u F δ Lbar q.1 (q.2.1.1 0) (q.2.2.1 0)) ∘
    (fun p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N => (p.2.2, (p.1, p.2.1)))) _
  exact ContinuousOn.comp hg he.continuousOn hmaps

/-- **Assumption 16.3 holds for the reduced problem.** -/
theorem rbc_assumption_16_3 (h : rbc_Hyp u F δ Kbar Lbar) :
    assumption_16_3 (brockMirman_SX_convex Kbar) (rbc_G F δ Kbar Lbar)
      (rbc_U u F δ Kbar Lbar) := by
  refine ⟨fun z x y x' y' hy hy' θ h0 h1 => ?_,
    (brockMirman_assumption_16_3 (rbc_bm_Hyp h)).convex⟩
  simp only [rbc_U, brockMirman_cmb_apply]
  have hc := rbc_Ured_concave h z (u := u) (brockMirman_mem x).1 (brockMirman_mem x').1
    ((rbc_G_iff y x z).1 hy) ((rbc_G_iff y' x' z).1 hy') h0 h1
  exact ⟨hc.1, fun hne => hc.2 fun e => hne (brockMirman_ext e)⟩

/-- **Assumption 16.4 holds for the reduced problem.** -/
theorem rbc_assumption_16_4 (h : rbc_Hyp u F δ Kbar Lbar) :
    assumption_16_4 (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) := by
  refine ⟨fun x x' y z hlt hy => ?_, (brockMirman_assumption_16_4 (rbc_bm_Hyp h)).mono⟩
  have hy' : y ∈ rbc_G F δ Kbar Lbar (x', z) :=
    (brockMirman_assumption_16_4 (rbc_bm_Hyp h)).mono x x' z hlt.le hy
  exact rbc_Ured_strictMono_K h z (brockMirman_mem x).1 (brockMirman_lt_iff.1 hlt)
    ((rbc_G_iff y x z).1 hy) ((rbc_G_iff y x' z).1 hy')

/-- **Assumption 16.6 holds for the reduced problem** (monotone chain). -/
theorem rbc_assumption_16_6 (h : rbc_Hyp u F δ Kbar Lbar) {q : Fin N → Fin N → ℝ}
    (hchain : assumption_16_6_iii q) :
    assumption_16_6 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) := by
  refine ⟨(brockMirman_assumption_16_6 (rbc_bm_Hyp h) hchain).mono, fun x y z z' hzz hy => ?_,
    hchain⟩
  have hy' : y ∈ rbc_G F δ Kbar Lbar (x, z') :=
    (brockMirman_assumption_16_6 (rbc_bm_Hyp h) hchain).mono x z z' hzz.le hy
  exact rbc_Ured_strictMono_z h hzz (brockMirman_mem x).1 ((rbc_G_iff y x z).1 hy)
    ((rbc_G_iff y x z').1 hy')

end Assumptions

section Proposition174

variable {N : ℕ} {u : ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {δ Kbar Lbar β : ℝ}
  {q : Fin N → Fin N → ℝ}

/-- **Acemoglu, Proposition 17.4, MS p. 660 (with `u` strictly jointly concave).** On
`X = [0, K̄]`, the RBC Bellman equation (17.22) has a bounded continuous solution `V`, the only
bounded solution of its reduced form, with `V = V*`; `V` is strictly concave and strictly
increasing in `K` and strictly increasing in `z`. There are policies `π^k` (continuous) and `π^l`
such that, at every `(K, z)`: every feasible `(L, K′)` gives
`u(F(K, L, z) + (1 − δ)K − K′, L) + βE[V(K′, z′) | z] ≤ V(K, z)`, `(π^l, π^k)` attains it, and
it is the **only** pair that does. (The book assumes `u` only jointly concave; strict joint
concavity is what makes `V` strictly concave and `π^l` unique.) From Theorems 16.3–16.7 for the
reduced return `Ũ` (`rbc_assumption_16_2`–`16_6`). -/
theorem proposition_17_4 (hq : finiteChain_IsTransition q) (hchain : assumption_16_6_iii q)
    (h : rbc_Hyp u F δ Kbar Lbar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : brockMirman_SX Kbar × Fin N →ᵇ ℝ,
      stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V ∧
      (∀ W : brockMirman_SX Kbar × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) →
        stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β W → W = V) ∧
      (∀ x z, stochBellman_Vstar q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β x z =
        V (x, z)) ∧
      (∀ z, StrictMono fun x => V (x, z)) ∧ (∀ x, StrictMono fun z => V (x, z)) ∧
      (∀ z, IsStrictConcaveS (brockMirman_SX_convex Kbar) fun x => V (x, z)) ∧
      ∃ polk : brockMirman_SX Kbar × Fin N → brockMirman_SX Kbar, Continuous polk ∧
        ∃ poll : brockMirman_SX Kbar × Fin N → ℝ, ∀ s : brockMirman_SX Kbar × Fin N,
          (∀ L ∈ Icc 0 Lbar, ∀ K' : brockMirman_SX Kbar,
            0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L →
            u (rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L) L +
              β * finiteChain_E q (fun j => V (K', j)) s.2 ≤ V s) ∧
          (poll s ∈ Icc 0 Lbar ∧ 0 ≤ rbc_C F δ s.2 (s.1.1 0) ((polk s).1 0) (poll s) ∧
            V s = u (rbc_C F δ s.2 (s.1.1 0) ((polk s).1 0) (poll s)) (poll s) +
              β * finiteChain_E q (fun j => V (polk s, j)) s.2) ∧
          ∀ L ∈ Icc 0 Lbar, ∀ K' : brockMirman_SX Kbar,
            0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L →
            V s = u (rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L) L +
              β * finiteChain_E q (fun j => V (K', j)) s.2 →
            K' = polk s ∧ L = poll s := by
  have h162 := rbc_assumption_16_2 h
  have : Nonempty (brockMirman_SX Kbar) := ⟨brockMirman_pt h.Kbar_nonneg 0⟩
  obtain ⟨V, hB2, huniq, hstar, -⟩ := theorem_16_3 hq h162 hβ0 hβ1
  have hVb : ∃ B, ∀ s, |V s| ≤ B :=
    ⟨‖V‖, fun s => by rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm s⟩
  obtain ⟨polk, hπc, hV', -, -⟩ := theorem_16_4 hq h162 hβ0 hβ1 (rbc_assumption_16_3 h)
  have hpol := (hV' V hVb hB2).2
  refine ⟨V, hB2, huniq, hstar,
    fun z => theorem_16_5 hq h162 hβ0 hβ1 (rbc_assumption_16_4 h) hVb hB2 z,
    fun x => theorem_16_7 hq h162 hβ0 hβ1 (rbc_assumption_16_6 h hchain) hVb hB2 x,
    (hV' V hVb hB2).1, polk, hπc, ?_⟩
  have hspec : ∀ s, polk s ∈ rbc_G F δ Kbar Lbar s ∧
      V s = stochBellman_rhs q (rbc_U u F δ Kbar Lbar) β V s (polk s) := fun s => by
    have : polk s ∈ stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V s :=
      by rw [hpol s]; exact mem_singleton _
    exact this
  have hfeas : ∀ s, 0 ≤ rbc_C F δ s.2 (s.1.1 0) ((polk s).1 0) Lbar := fun s =>
    (rbc_G_iff (polk s) s.1 s.2).1 (hspec s).1
  choose poll hpollmem hpolleq hpollmax using fun s =>
    rbc_Ured_spec h s.2 (brockMirman_mem s.1).1 (hfeas s)
  have hle : ∀ s, ∀ L ∈ Icc 0 Lbar, ∀ K' : brockMirman_SX Kbar,
      0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L →
      u (rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L) L ≤ rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) ∧
      K' ∈ rbc_G F δ Kbar Lbar s := by
    intro s L hL K' hC
    have hG : 0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) Lbar := by
      have := (h.F_strictMono_L s.2 _ (brockMirman_mem s.1).1).monotoneOn hL
        ⟨h.Lbar_nonneg, le_rfl⟩ hL.2
      unfold rbc_C at hC ⊢; linarith
    exact ⟨(rbc_Ured_spec h s.2 (brockMirman_mem s.1).1 hG).choose_spec.2.2 L ⟨hL, hC⟩,
      (rbc_G_iff K' s.1 s.2).2 hG⟩
  refine ⟨poll, fun s => ⟨fun L hL K' hC => ?_, ⟨(hpollmem s).1, (hpollmem s).2, ?_⟩,
    fun L hL K' hC hVs => ?_⟩⟩
  · obtain ⟨h1, hG⟩ := hle s L hL K' hC
    have := (hB2 s).1 ⟨K', hG, rfl⟩
    change rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) +
      β * finiteChain_E q (fun j => V (K', j)) s.2 ≤ V s at this
    linarith
  · have := (hspec s).2
    change V s = rbc_Ured u F δ Lbar s.2 (s.1.1 0) ((polk s).1 0) +
      β * finiteChain_E q (fun j => V (polk s, j)) s.2 at this
    rw [this, hpolleq s]
    rfl
  · obtain ⟨h1, hG⟩ := hle s L hL K' hC
    have hup := (hB2 s).1 ⟨K', hG, rfl⟩
    change rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) +
      β * finiteChain_E q (fun j => V (K', j)) s.2 ≤ V s at hup
    have hmem : K' ∈ stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V s :=
      ⟨hG, by
        change V s = rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) +
          β * finiteChain_E q (fun j => V (K', j)) s.2
        linarith⟩
    rw [hpol s, mem_singleton_iff] at hmem
    subst hmem
    refine ⟨rfl, ?_⟩
    have hφ : rbc_phi u F δ s.2 (s.1.1 0) ((polk s).1 0) L =
        rbc_phi u F δ s.2 (s.1.1 0) ((polk s).1 0) (poll s) := by
      rw [← hpolleq s]
      change u _ L = _
      linarith
    exact rbc_labour_unique' h s.2 (brockMirman_mem s.1).1 (hpollmem s) ⟨hL, hC⟩
      (fun L' hL' => hpolleq s ▸ hpollmax s L' hL') hφ

/-- **Acemoglu, Proposition 17.4, MS p. 660: differentiability in `K`.** Let `V` solve (17.22)
(reduced form), strictly concave in `K`, with capital policy `π^k`, and let `L₀` be optimal hours at
`(k₀, π^k(k₀, z))`, `k₀ ∈ (0, K̄)`, with positive consumption `c₀`. If `u(·, L₀)` has derivative
`u_c` at `c₀` and `F(·, L₀, z)` has derivative `F_K` at `k₀`, then `V(·, z)` is differentiable at
`k₀` with `V_K = u_c(F_K + 1 − δ)` (Benveniste–Scheinkman, `brockMirman_envelope`'s argument). -/
theorem proposition_17_4_deriv (h : rbc_Hyp u F δ Kbar Lbar)
    {V : brockMirman_SX Kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V)
    {z : Fin N} (hconc : IsStrictConcaveS (brockMirman_SX_convex Kbar) fun x => V (x, z))
    {polk : brockMirman_SX Kbar × Fin N → brockMirman_SX Kbar}
    (hpol : ∀ s, stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V s =
      {polk s}) {k₀ L₀ : ℝ} (hk0 : 0 < k₀) (hk1 : k₀ < Kbar) (hL₀ : L₀ ∈ Icc 0 Lbar)
    (hopt : rbc_Ured u F δ Lbar z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) =
      rbc_phi u F δ z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) L₀)
    (hc : 0 < rbc_C F δ z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) L₀)
    {uc fK : ℝ} (hu : HasDerivAt (fun c => u c L₀) uc
      (rbc_C F δ z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) L₀))
    (hF : HasDerivAt (fun k => F z k L₀) fK k₀) :
    HasDerivAt (fun k => V (brockMirman_pt h.Kbar_nonneg k, z)) (uc * (fK + (1 - δ))) k₀ := by
  have hk := h.Kbar_nonneg
  set y₀ := polk (brockMirman_pt hk k₀, z)
  set w := β * finiteChain_E q (fun j => V (y₀, j)) z
  have hI : Icc 0 Kbar ∈ 𝓝 k₀ := Icc_mem_nhds hk0 hk1
  have hk₀I : k₀ ∈ Icc 0 Kbar := ⟨hk0.le, hk1.le⟩
  have hspec : V (brockMirman_pt hk k₀, z) = rbc_Ured u F δ Lbar z k₀ (y₀.1 0) + w := by
    have : y₀ ∈ stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V
        (brockMirman_pt hk k₀, z) := by rw [hpol]; exact mem_singleton _
    have h2 := this.2
    change _ = rbc_Ured u F δ Lbar z ((brockMirman_pt hk k₀).1 0) (y₀.1 0) + w at h2
    rwa [brockMirman_pt_apply hk hk₀I] at h2
  have hFc : ContinuousAt (fun k => F z k L₀) k₀ :=
    ((h.F_cont z).comp (continuousOn_id.prodMk continuousOn_const)
      fun k hk' => ⟨hk', hL₀⟩).continuousAt (Ici_mem_nhds hk0)
  have hCc : ContinuousAt (fun k => rbc_C F δ z k (y₀.1 0) L₀) k₀ :=
    (hFc.add (continuousAt_const.mul continuousAt_id)).sub continuousAt_const
  have hev : ∀ᶠ k in 𝓝 k₀, 0 < rbc_C F δ z k (y₀.1 0) L₀ := hCc.eventually (lt_mem_nhds hc)
  have hC1 : HasDerivAt (fun k => F z k L₀ + (1 - δ) * k) (fK + (1 - δ) * 1) k₀ :=
    hF.add ((hasDerivAt_id' k₀).const_mul (1 - δ))
  have hC : HasDerivAt (fun k => rbc_C F δ z k (y₀.1 0) L₀) (fK + (1 - δ)) k₀ := by
    have := hC1.sub_const (y₀.1 0)
    rw [mul_one] at this
    exact this
  have hL : HasDerivAt (fun k => u (rbc_C F δ z k (y₀.1 0) L₀) L₀ + w) (uc * (fK + (1 - δ))) k₀ :=
    (HasDerivAt.comp (h₂ := fun c => u c L₀) k₀ hu hC).add_const w
  refine (theorem_4_10 (brockMirman_slice_strictConcave hk hconc).concaveOn hI hL.hasFDerivAt
    ?_ ?_).hasDerivAt.congr_deriv (by simp)
  · rw [hspec, hopt]
    rfl
  · filter_upwards [hev, hI] with k hk' hkI
    have hG : 0 ≤ rbc_C F δ z k (y₀.1 0) Lbar := by
      have := (h.F_strictMono_L z k hkI.1).monotoneOn hL₀ ⟨h.Lbar_nonneg, le_rfl⟩ hL₀.2
      unfold rbc_C at hk' ⊢; linarith
    have hmem : y₀ ∈ rbc_G F δ Kbar Lbar (brockMirman_pt hk k, z) := by
      rw [rbc_G_iff, brockMirman_pt_apply hk hkI]; exact hG
    have hle := (hV (brockMirman_pt hk k, z)).1 ⟨y₀, hmem, rfl⟩
    change rbc_Ured u F δ Lbar z ((brockMirman_pt hk k).1 0) (y₀.1 0) + w ≤ _ at hle
    rw [brockMirman_pt_apply hk hkI] at hle
    have := (rbc_Ured_spec h z hkI.1 hG).choose_spec.2.2 L₀ ⟨hL₀, hk'.le⟩
    change u (rbc_C F δ z k (y₀.1 0) L₀) L₀ + w ≤ _
    unfold rbc_phi at this
    linarith

/-- **Acemoglu, Exercise 17.17, MS p. 693:** prove Proposition 17.4 (`proposition_17_4`, with the
corrected hypothesis that `u` is strictly jointly concave). -/
theorem exercise_17_17 (hq : finiteChain_IsTransition q) (hchain : assumption_16_6_iii q)
    (h : rbc_Hyp u F δ Kbar Lbar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : brockMirman_SX Kbar × Fin N →ᵇ ℝ,
      stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V ∧
      (∀ z, StrictMono fun x => V (x, z)) ∧ (∀ x, StrictMono fun z => V (x, z)) ∧
      (∀ z, IsStrictConcaveS (brockMirman_SX_convex Kbar) fun x => V (x, z)) := by
  obtain ⟨V, hB2, -, -, h1, h2, h3, -⟩ := proposition_17_4 hq hchain h hβ0 hβ1
  exact ⟨V, hB2, h1, h2, h3⟩

end Proposition174

section Instance

/-- **Non-vacuity of `rbc_Hyp`.** `u(C, L) = √C − L²`, `F(K, L, z_j) = √K + L + j` (`j = 0, 1`),
`δ = 1`, `K̄ = 9`, `L̄ = 1`. -/
theorem rbc_Hyp_instance :
    rbc_Hyp (fun C L => Real.sqrt C - L ^ 2) (fun (j : Fin 2) K L => Real.sqrt K + L + (j : ℕ))
      1 9 1 := by
  have hsm : StrictMonoOn Real.sqrt (Ici 0) := fun a ha b _ hab =>
    Real.sqrt_lt_sqrt (mem_Ici.1 ha) hab
  have hsc := Real.strictConcaveOn_sqrt
  exact
    { delta_nonneg := zero_le_one
      delta_le_one := le_rfl
      Kbar_nonneg := by norm_num
      Lbar_nonneg := zero_le_one
      u_cont := ((Real.continuous_sqrt.comp continuous_fst).sub
        (continuous_snd.pow 2)).continuousOn
      u_strictMono := fun L _ a ha b hb hab => by
        change Real.sqrt a - L ^ 2 < Real.sqrt b - L ^ 2
        linarith [hsm ha hb hab]
      u_strictConcave := ⟨(convex_Ici 0).prod (convex_Icc 0 1),
        fun p hp p' hp' hne a b ha hb hab => by
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          have hs := hsc.concaveOn.2 hp.1 hp'.1 ha.le hb.le hab
          simp only [smul_eq_mul] at hs
          have hq : a * p.2 ^ 2 + b * p'.2 ^ 2 - (a * p.2 + b * p'.2) ^ 2 =
              a * b * (p.2 - p'.2) ^ 2 := by
            have : b = 1 - a := by linarith
            subst this; ring
          by_cases h1 : p.1 = p'.1
          · have h2 : p.2 ≠ p'.2 := fun e => hne (Prod.ext h1 e)
            have := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 h2))
            nlinarith
          · have hs' := hsc.2 hp.1 hp'.1 h1 ha hb hab
            simp only [smul_eq_mul] at hs'
            have := mul_nonneg (mul_pos ha hb).le (sq_nonneg (p.2 - p'.2))
            nlinarith⟩
      F_cont := fun _ => (((Real.continuous_sqrt.comp continuous_fst).add continuous_snd).add
        continuous_const).continuousOn
      F_concave := fun _ => ⟨(convex_Ici 0).prod (convex_Icc 0 1),
        fun p hp p' hp' a b ha hb hab => by
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          have hs := hsc.concaveOn.2 hp.1 hp'.1 ha hb hab
          simp only [smul_eq_mul] at hs
          have : b = 1 - a := by linarith
          subst this
          nlinarith⟩
      F_strictConcave_K := fun j L _ =>
        (hsc.add_concaveOn (concaveOn_const _ (convex_Ici 0)) :
          StrictConcaveOn ℝ (Ici 0) fun K => Real.sqrt K + (L + (j : ℕ))).congr
            (fun K _ => by simp only [Pi.add_apply]; ring)
      F_strictMono_K := fun j L _ a ha b hb hab => by
        change Real.sqrt a + L + _ < Real.sqrt b + L + _
        linarith [hsm ha hb hab]
      F_strictMono_L := fun j K _ a _ b _ hab => by
        change Real.sqrt K + a + _ < Real.sqrt K + b + _
        linarith
      F_nonneg := fun j L hL => by
        rw [Real.sqrt_zero]
        have := hL.1
        positivity
      F_strictMono_z := fun K L _ _ a b hab => by
        change Real.sqrt K + L + _ < Real.sqrt K + L + _
        have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.2 hab
        linarith
      Kbar_max := fun j K _ hK9 => by
        have h3 : Real.sqrt K ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hK9
        have hj : ((j : ℕ) : ℝ) ≤ 1 := by
          have := j.2; exact_mod_cast Nat.lt_succ_iff.1 this
        linarith }

end Instance

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Bewley economy (Acemoglu §17.4)

Acemoglu, *Introduction to Modern Economic Growth*, §17.4, MS pp. 663–667. A continuum of
households with iid labour endowments `z ∈ [z_min, z_max]` (distribution `G`), wage `w`, gross
interest rate `R`, flow budget `a(t+1) = Ra(t) + wz(t) − c(t)` and a borrowing limit `a ≥ −b`.
The household's problem is Miao's income-fluctuation problem with income `y = wz` in cash on
hand `x = Ra + wz + b` (`Miao.IncompleteMarkets.SIModel`, `SIModel.Solution`), so the value and
policy of (17.24) are `Vʰ(a, z) = V(Ra + wz + b)` (`bewley_V`) and
`π(a, z) = â(Ra + wz + b) − b` (`bewley_pi`).

* **The borrowing limit** (MS p. 664). For `R > 1` the natural limit is
  `b = wz_min/(R − 1)` (`bewley_b`): every `a ≥ −b` can be sustained with nonnegative
  consumption (`bewley_natural_limit_sustainable`), while below it the present value of debt
  never vanishes along the worst income path (`bewley_natural_limit_necessary`). The printed
  limit `−z_min/(R − 1)` omits the wage (`bewley_borrowing_limit_printed_false`), and for
  `R ≤ 1`, allowed by Proposition 17.7, there is no endogenous limit
  (`bewley_no_natural_limit`, `bewley_borrowing_limit_R_lt_one`).
* **Proposition 17.5** (Exercise 17.20; `proposition_17_5`, `exercise_17_20`): given a solution
  of the Bellman equation in cash on hand (existence and uniqueness on the unbounded state space
  are not formalised: Miao takes the solution as given), `Vʰ` satisfies (17.24), is strictly
  concave and strictly increasing in `a`, strictly increasing in `z`, differentiable in `a` with
  `∂Vʰ/∂a = Ru′(c)`, and the policy is continuous in `a`.
* **Proposition 17.6** (Exercise 17.21), corrected (`proposition_17_6`, `exercise_17_21`): `π` is
  nondecreasing in `a` and `z`, strictly increasing where the borrowing constraint is slack.
  The printed strict claim fails whenever `βR < 1` (Miao's Lemma 8.3.2: the constraint binds
  on a nondegenerate interval of cash on hand), so in every stationary equilibrium
  (`proposition_17_6_strict_fails`, `proposition_17_6_strict_fails_z`,
  `proposition_17_6_printed_fails_in_eqm`).
* **Proposition 17.7** (`proposition_17_7`, `equation_17_26`, `equation_17_27`): in any
  stationary equilibrium with nondegenerate labour endowments, `f′(k*) < β⁻¹ − (1 − δ)` and
  `k* > k**`. The proof is Miao's stationary-martingale argument
  (`proposition_17_2_3_lt`), replacing the book's sketch through Exercise 16.10 (whose
  corrected direction, `β(1 + r) ≥ 1`, is the one the sketch uses). The stationary equilibrium
  is `bewley_IsStationaryEqm` (with the capital-market condition on next period's assets, the
  book's `aʰ(t)` read as `aʰ(t+1)`).
* **Proposition 17.7 as printed is false without income risk** (`proposition_17_7_printed_false`):
  an explicit stationary equilibrium with `G = δ₁`, the natural limit and `βR = 1`, `k* = k**`
  (household solution `bewley_exSolution` of `bewley_exModel`); it is also an instance of the
  hypotheses of Propositions 17.5–17.6.
-/

namespace Acemoglu.StochasticGrowth

open MeasureTheory Filter Topology Set
open Miao.IncompleteMarkets

section BewleyLimit

/-- The natural borrowing limit of the Bewley household, `b = wz_min/(R − 1)` (Acemoglu,
MS p. 664, corrected: the book omits `w`). -/
noncomputable def bewley_b (w zmin R : ℝ) : ℝ := w * zmin / (R - 1)

/-- **The natural limit is sustainable** (MS p. 664): with `R > 1`, from any `a ≥ −b`,
`b = wz_min/(R − 1)`, and any endowment `z ≥ z_min`, consuming `c = Ra + wz + b ≥ 0` leaves
`a′ = −b`; so the limit can be respected forever with nonnegative consumption. -/
theorem bewley_natural_limit_sustainable {w zmin R a z : ℝ} (hR : 1 < R) (hw : 0 ≤ w)
    (ha : -bewley_b w zmin R ≤ a) (hz : zmin ≤ z) :
    0 ≤ R * a + w * z + bewley_b w zmin R ∧
      R * a + w * z - (R * a + w * z + bewley_b w zmin R) = -bewley_b w zmin R := by
  refine ⟨?_, by ring⟩
  have hR1 : 0 < R - 1 := by linarith
  have hb : bewley_b w zmin R * (R - 1) = w * zmin := by
    rw [bewley_b]; field_simp
  have h1 : -(R * bewley_b w zmin R) ≤ R * a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hz hw]

/-- **Below the natural limit debt cannot be repaid** (MS p. 664). With `R > 1`, along the
worst endowment path `z(t) = z_min`, every plan with `c ≥ 0` and `a(0) < −b` has
`R⁻ᵗa(t) ≤ a(0) + b < 0` at every date: the no-Ponzi condition `lim R⁻ᵗa(t) ≥ 0`
(the lifetime budget) fails. -/
theorem bewley_natural_limit_necessary {w zmin R : ℝ} (hR : 1 < R) (hb : 0 ≤ bewley_b w zmin R)
    {a c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (hflow : ∀ t, a (t + 1) = R * a t + w * zmin - c t)
    (t : ℕ) : (R ^ t)⁻¹ * a t ≤ a 0 + bewley_b w zmin R := by
  have hR0 : 0 < R := by linarith
  have hb' : bewley_b w zmin R * (R - 1) = w * zmin := by
    rw [bewley_b]; field_simp [show R - 1 ≠ 0 by linarith]
  have key : ∀ t, a t + bewley_b w zmin R ≤ R ^ t * (a 0 + bewley_b w zmin R) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hflow t, pow_succ]
      nlinarith [hc t]
  have hpos : 0 < R ^ t := pow_pos hR0 t
  have := key t
  have h2 : (R ^ t)⁻¹ * a t ≤ (R ^ t)⁻¹ * (R ^ t * (a 0 + bewley_b w zmin R)) -
      (R ^ t)⁻¹ * bewley_b w zmin R := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hpos).le
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
  nlinarith [mul_nonneg (inv_pos.2 hpos).le hb]

/-- **Acemoglu, MS p. 664, printed borrowing limit false.** The printed limit is
`a ≥ −z_min/(R − 1)`; with `R = 2`, `w = 1/2`, `z_min = 1` it allows `a(0) = −3/4 ≥ −1`, but
along the worst endowment path every plan with nonnegative consumption has
`R⁻ᵗa(t) ≤ −1/4` for all `t`: the debt is never repaid. The natural limit is
`wz_min/(R − 1) = 1/2`. -/
theorem bewley_borrowing_limit_printed_false :
    -(1 : ℝ) / (2 - 1) ≤ -3 / 4 ∧ ∀ a c : ℕ → ℝ, a 0 = -3 / 4 → (∀ t, 0 ≤ c t) →
      (∀ t, a (t + 1) = 2 * a t + 1 / 2 * 1 - c t) → ∀ t, ((2 : ℝ) ^ t)⁻¹ * a t ≤ -1 / 4 := by
  refine ⟨by norm_num, fun a c ha0 hc hflow t => ?_⟩
  have hb : bewley_b (1 / 2) 1 2 = 1 / 2 := by norm_num [bewley_b]
  have := bewley_natural_limit_necessary (w := 1 / 2) (zmin := 1) (R := 2) (by norm_num)
    (by rw [hb]; norm_num) hc hflow t
  rw [hb, ha0] at this
  linarith

/-- **No endogenous limit for `R ≤ 1`** (Proposition 17.7 allows `R ≤ 1`, MS p. 666): for
`0 ≤ R ≤ 1`, any initial debt `a(0) ≤ 0` is sustainable with consumption equal to labour income
`wz(t) ≥ wz_min`: assets `a(t) = Rᵗa(0) ≥ a(0)` stay bounded below. So a borrowing limit must be
imposed ad hoc when `R ≤ 1`. -/
theorem bewley_no_natural_limit {w R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) {a z : ℕ → ℝ}
    (ha0 : a 0 ≤ 0) (hflow : ∀ t, a (t + 1) = R * a t + w * z t - w * z t) (t : ℕ) :
    a t = R ^ t * a 0 ∧ a 0 ≤ a t := by
  have he : ∀ t, a t = R ^ t * a 0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hflow t, ih, pow_succ]; ring
  refine ⟨he t, ?_⟩
  rw [he t]
  have h1 : R ^ t ≤ 1 := pow_le_one₀ hR0 hR1
  nlinarith [pow_nonneg hR0 t]

/-- **Acemoglu, MS p. 664: the printed limit is meaningless for `R < 1`.** For `0 < R < 1`
the printed bound `−wz_min/(R − 1)` (with or without `w`) is positive, so it would rule out
holding zero assets, although `a = 0` with `c = wz` is sustainable (`bewley_no_natural_limit`). -/
theorem bewley_borrowing_limit_R_lt_one {w zmin R : ℝ} (hw : 0 < w) (hz : 0 < zmin)
    (hR1 : R < 1) : 0 < -(w * zmin / (R - 1)) := by
  have : w * zmin / (R - 1) < 0 := div_neg_of_pos_of_neg (mul_pos hw hz) (by linarith)
  linarith

end BewleyLimit

section BewleyHousehold

variable {M : SIModel} (S : M.Solution)

/-- The Bewley household's value (17.24) in terms of assets and endowment, from the
cash-on-hand solution: `Vʰ(a, z) = V(Ra + wz + b)`. -/
noncomputable def bewley_V (w a z : ℝ) : ℝ := S.V (M.R * a + w * z + M.b)

/-- The Bewley household's asset policy: `π(a, z) = â(Ra + wz + b) − b`. -/
noncomputable def bewley_pi (w a z : ℝ) : ℝ := S.sav (M.R * a + w * z + M.b) - M.b

theorem bewley_coh_ge {w a z : ℝ} (ha : -M.b ≤ a) (hz : M.ymin ≤ w * z) :
    M.xmin ≤ M.R * a + w * z + M.b := by
  have h1 : -(M.R * M.b) ≤ M.R * a := by nlinarith [M.R_pos]
  simp only [SIModel.xmin, SIModel.r]
  nlinarith

/-- **Acemoglu, Proposition 17.5 (MS p. 665), from a solution in cash on hand.** With labour
income `y = wz′` distributed as `M.law`, for `a ≥ −b` and `wz ≥ y_min`:
(1) the Bellman equation (17.24) `Vʰ(a, z) = u(Ra + wz − π) + βE Vʰ(π, z′)` holds and `π`
attains it over `a′ ∈ [−b, Ra + wz]`; (2) `Vʰ(·, z)` is strictly concave and strictly increasing
on `[−b, ∞)` (when `wz ≥ y_min`); (3) `Vʰ(a, ·)` is strictly increasing when `w > 0`; (4)
`Vʰ(·, z)` is differentiable with `∂Vʰ/∂a = Ru′(c)`; (5) `π(·, z)` is continuous on `[−b, ∞)`.
Uniqueness of `Vʰ` is not formalised. -/
theorem proposition_17_5 {w z : ℝ} (hz : M.ymin ≤ w * z) :
    (∀ a, -M.b ≤ a →
      bewley_V S w a z = M.u (M.R * a + w * z - bewley_pi S w a z) +
        M.β * ∫ y, S.V (M.R * bewley_pi S w a z + y + M.b) ∂M.law ∧
      ∀ a' ∈ Icc (-M.b) (M.R * a + w * z),
        M.u (M.R * a + w * z - a') + M.β * ∫ y, S.V (M.R * a' + y + M.b) ∂M.law ≤
          bewley_V S w a z) ∧
    StrictConcaveOn ℝ (Ici (-M.b)) (fun a => bewley_V S w a z) ∧
    StrictMonoOn (fun a => bewley_V S w a z) (Ici (-M.b)) ∧
    (0 < w → ∀ a, -M.b ≤ a → ∀ z', z ≤ z' → z < z' → bewley_V S w a z < bewley_V S w a z') ∧
    (∀ a, -M.b ≤ a → HasDerivAt (fun a => bewley_V S w a z)
      (M.R * M.du (M.R * a + w * z - bewley_pi S w a z)) a) ∧
    ContinuousOn (fun a => bewley_pi S w a z) (Ici (-M.b)) := by
  have hR := M.R_pos
  have hnext : ∀ a' y, M.next (a' + M.b) y = M.R * a' + y + M.b := fun a' y => by
    simp only [SIModel.next, SIModel.r]; ring
  refine ⟨fun a ha => ⟨?_, fun a' ha' => ?_⟩, ?_, ?_, ?_, fun a ha => ?_, ?_⟩
  · have hx := bewley_coh_ge ha hz
    have e := S.bellman _ hx
    simp only [bewley_V, bewley_pi]
    rw [e]
    congr 2
    · ring
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [SIModel.next, SIModel.r]; ring_nf
  · have hx := bewley_coh_ge ha hz
    have hs : a' + M.b ∈ Icc 0 (M.R * a + w * z + M.b) :=
      ⟨by linarith [ha'.1], by linarith [ha'.2]⟩
    have e := S.bellman_le _ hx _ hs
    simp only [bewley_V]
    simp only [hnext] at e
    convert e using 2
    ring_nf
  · refine ⟨convex_Ici _, fun a1 ha1 a2 ha2 hne θ η hθ hη hθη => ?_⟩
    have hx1 := bewley_coh_ge ha1 hz
    have hx2 := bewley_coh_ge ha2 hz
    have hne' : M.R * a1 + w * z + M.b ≠ M.R * a2 + w * z + M.b := fun h =>
      hne (by have := mul_left_cancel₀ hR.ne' (by linarith : M.R * a1 = M.R * a2); exact this)
    have := S.V_concave.2 hx1 hx2 hne' hθ hη hθη
    simp only [smul_eq_mul, bewley_V] at this ⊢
    convert this using 2
    have : θ = 1 - η := by linarith
    subst this
    ring
  · intro a1 ha1 a2 ha2 h12
    exact S.V_mono (bewley_coh_ge ha1 hz) (bewley_coh_ge ha2 hz)
      (by nlinarith : M.R * a1 + w * z + M.b < M.R * a2 + w * z + M.b)
  · intro hw a ha z' _ hzz
    have hz' : M.ymin ≤ w * z' := le_trans hz (by nlinarith)
    exact S.V_mono (bewley_coh_ge ha hz) (bewley_coh_ge ha hz')
      (by nlinarith : M.R * a + w * z + M.b < M.R * a + w * z' + M.b)
  · have hx := bewley_coh_ge ha hz
    have hd := S.hasDerivAt_V _ hx
    have hlin : HasDerivAt (fun a => M.R * a + w * z + M.b) M.R a := by
      simpa using (((hasDerivAt_id a).const_mul M.R).add_const (w * z)).add_const M.b
    have := hd.comp a hlin
    rw [S.envelope _ hx] at this
    have e : M.R * a + w * z - (S.sav (M.R * a + w * z + M.b) - M.b) =
        M.R * a + w * z + M.b - S.sav (M.R * a + w * z + M.b) := by ring
    simp only [bewley_V, bewley_pi]
    rw [e, mul_comm M.R (M.du _)]
    exact this
  · have hc := S.continuousOn_sav
    have hmaps : MapsTo (fun a => M.R * a + w * z + M.b) (Ici (-M.b)) (Ici M.xmin) :=
      fun a ha => bewley_coh_ge ha hz
    exact (hc.comp (by fun_prop) hmaps).sub continuousOn_const

/-- **Acemoglu, Exercise 17.20** (MS p. 694): prove Proposition 17.5 (`proposition_17_5`). -/
theorem exercise_17_20 {w z : ℝ} (hz : M.ymin ≤ w * z) :
    StrictConcaveOn ℝ (Ici (-M.b)) (fun a => bewley_V S w a z) ∧
    StrictMonoOn (fun a => bewley_V S w a z) (Ici (-M.b)) ∧
    ContinuousOn (fun a => bewley_pi S w a z) (Ici (-M.b)) :=
  ⟨(proposition_17_5 S hz).2.1, (proposition_17_5 S hz).2.2.1,
    (proposition_17_5 S hz).2.2.2.2.2⟩

/-- **Acemoglu, Proposition 17.6 (MS p. 665), corrected.** For `a ≥ −b` and `wz ≥ y_min`:
`π` is nondecreasing in `a` and (for `w ≥ 0`) in `z`; where the borrowing constraint is slack
(`π(a, z) > −b`) it is strictly increasing in `a`, and in `z` when `w > 0`. -/
theorem proposition_17_6 {w : ℝ} :
    (∀ z, M.ymin ≤ w * z → MonotoneOn (fun a => bewley_pi S w a z) (Ici (-M.b))) ∧
    (0 ≤ w → ∀ a, -M.b ≤ a → ∀ z z', M.ymin ≤ w * z → z ≤ z' →
      bewley_pi S w a z ≤ bewley_pi S w a z') ∧
    (∀ z a a', M.ymin ≤ w * z → -M.b ≤ a → a < a' → -M.b < bewley_pi S w a z →
      bewley_pi S w a z < bewley_pi S w a' z) ∧
    (0 < w → ∀ a z z', -M.b ≤ a → M.ymin ≤ w * z → z < z' → -M.b < bewley_pi S w a z →
      bewley_pi S w a z < bewley_pi S w a z') := by
  have hR := M.R_pos
  refine ⟨fun z hz a1 ha1 a2 ha2 h12 => ?_, fun hw a ha z z' hz hzz => ?_,
    fun z a a' hz ha haa hpos => ?_, fun hw a z z' ha hz hzz hpos => ?_⟩
  · have := S.sav_mono (bewley_coh_ge ha1 hz) (bewley_coh_ge ha2 hz)
      (by nlinarith : M.R * a1 + w * z + M.b ≤ M.R * a2 + w * z + M.b)
    simp only [bewley_pi]
    linarith
  · have hz' : M.ymin ≤ w * z' := le_trans hz (by nlinarith)
    have := S.sav_mono (bewley_coh_ge ha hz) (bewley_coh_ge ha hz')
      (by nlinarith : M.R * a + w * z + M.b ≤ M.R * a + w * z' + M.b)
    simp only [bewley_pi]
    linarith
  · simp only [bewley_pi] at hpos ⊢
    have := (S.sav_strictMono_of_pos (bewley_coh_ge ha hz)
      (by nlinarith : M.R * a + w * z + M.b < M.R * a' + w * z + M.b) (by linarith)).1
    linarith
  · simp only [bewley_pi] at hpos ⊢
    have := (S.sav_strictMono_of_pos (bewley_coh_ge ha hz)
      (by nlinarith : M.R * a + w * z + M.b < M.R * a + w * z' + M.b) (by linarith)).1
    linarith

/-- **Acemoglu, Exercise 17.21** (MS p. 694): prove Proposition 17.6, corrected
(`proposition_17_6`). -/
theorem exercise_17_21 {w : ℝ} (z : ℝ) (hz : M.ymin ≤ w * z) :
    MonotoneOn (fun a => bewley_pi S w a z) (Ici (-M.b)) :=
  (proposition_17_6 S).1 z hz

/-- **Proposition 17.6 as printed fails when `βR < 1`** (in `a`). By Miao's Lemma 8.3.2 the
constraint binds for cash on hand in `[x_min, x̂]` with `x̂ > x_min`; at the lowest income
`wz = y_min`, `π(−b, z) = π(−b + (x̂ − x_min)/R, z) = −b`. -/
theorem proposition_17_6_strict_fails (hβR : M.β * M.R < 1) {w z : ℝ} (hz : w * z = M.ymin) :
    ∃ a₁ a₂, -M.b = a₁ ∧ a₁ < a₂ ∧ bewley_pi S w a₁ z = -M.b ∧ bewley_pi S w a₂ z = -M.b := by
  obtain ⟨xhat, hxm, -, -, hzero⟩ := S.lemma_8_3_2 hβR
  have hR := M.R_pos
  have hx : ∀ a, M.R * a + w * z + M.b = M.xmin + M.R * (a + M.b) := fun a => by
    simp only [SIModel.xmin, SIModel.r, hz]; ring
  refine ⟨-M.b, -M.b + (xhat - M.xmin) / M.R, rfl, ?_, ?_, ?_⟩
  · have : 0 < (xhat - M.xmin) / M.R := div_pos (by linarith) hR
    linarith
  · have e0 : M.xmin + M.R * (-M.b + M.b) = M.xmin := by ring
    simp only [bewley_pi, hx, e0]
    rw [(hzero _ le_rfl).1 hxm.le]; ring
  · simp only [bewley_pi, hx]
    have e : M.xmin + M.R * (-M.b + (xhat - M.xmin) / M.R + M.b) = xhat := by
      field_simp; ring
    rw [e, (hzero _ hxm.le).1 le_rfl]; ring

/-- **Proposition 17.6 as printed fails when `βR < 1`** (in `z`): at `a = −b`, two endowments
with `y_min ≤ wz₁ < wz₂ ≤ y_min + (x̂ − x_min)` give the same policy `−b`. -/
theorem proposition_17_6_strict_fails_z (hβR : M.β * M.R < 1) {w : ℝ} (hw : 0 < w) :
    ∃ z₁ z₂, w * z₁ = M.ymin ∧ z₁ < z₂ ∧ bewley_pi S w (-M.b) z₁ = -M.b ∧
      bewley_pi S w (-M.b) z₂ = -M.b := by
  obtain ⟨xhat, hxm, -, -, hzero⟩ := S.lemma_8_3_2 hβR
  refine ⟨M.ymin / w, M.ymin / w + (xhat - M.xmin) / w, by field_simp, ?_, ?_, ?_⟩
  · have : 0 < (xhat - M.xmin) / w := div_pos (by linarith) hw
    linarith
  · have e : M.R * -M.b + w * (M.ymin / w) + M.b = M.xmin := by
      simp only [SIModel.xmin, SIModel.r]; field_simp; ring
    simp only [bewley_pi, e]
    rw [(hzero _ le_rfl).1 hxm.le]; ring
  · have e : M.R * -M.b + w * (M.ymin / w + (xhat - M.xmin) / w) + M.b = xhat := by
      simp only [SIModel.xmin, SIModel.r]; field_simp; ring
    simp only [bewley_pi, e]
    rw [(hzero _ hxm.le).1 le_rfl]; ring

end BewleyHousehold

section BewleyEquilibrium

variable {M : SIModel}

/-- **Acemoglu, stationary equilibrium of the Bewley economy (MS pp. 665–666).** The household
problem `M` (income `y = wz` with `z ∼ G`, so `M.law` is the image of `G` under `z ↦ wz`) has
the solution `S`; cash on hand has a stationary distribution `λ` (on `[x_min, ∞)`); factor
prices are `R = f′(k*) + 1 − δ` and `w = f(k*) − k*f′(k*)`; and mean next-period assets equal
`k*` (the book's `k(t+1) = ∫aʰ(t)dh` read with `aʰ(t+1)`). -/
def bewley_IsStationaryEqm (S : M.Solution) (lam : Measure ℝ) (G : Measure ℝ) (f df : ℝ → ℝ)
    (δ kstar w : ℝ) : Prop :=
  IsProbabilityMeasure lam ∧ lam (Iio M.xmin) = 0 ∧ bw_cohStationary S lam ∧
    M.law = G.map (fun z => w * z) ∧ M.R = df kstar + (1 - δ) ∧
    w = f kstar - kstar * df kstar ∧ ∫ x, (S.sav x - M.b) ∂lam = kstar

/-- Nondegenerate endowments give nondegenerate labour income when `w ≠ 0`. -/
theorem bewley_law_nondegenerate {G : Measure ℝ} {w : ℝ} (hw : w ≠ 0)
    (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) : ∀ c, ¬ ∀ᵐ y ∂(G.map fun z => w * z), y = c := by
  intro c hc
  have hmeas : Measurable fun z : ℝ => w * z := measurable_const.mul measurable_id
  have hc := (ae_map_iff (p := fun y => y = c) hmeas.aemeasurable
    (measurableSet_singleton c)).1 hc
  refine hG (c / w) ?_
  filter_upwards [hc] with z hz
  field_simp
  linarith

/-- **Acemoglu, Proposition 17.7, (17.26) (MS p. 666).** In any stationary equilibrium of the
Bewley economy with nondegenerate endowments and `w ≠ 0`, `f′(k*) < β⁻¹ − (1 − δ)`. -/
theorem equation_17_26 {S : M.Solution} {lam G : Measure ℝ} {f df : ℝ → ℝ} {δ kstar w : ℝ}
    (heq : bewley_IsStationaryEqm S lam G f df δ kstar w) (hw : w ≠ 0)
    (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) : df kstar < 1 / M.β - (1 - δ) := by
  obtain ⟨hprob, hsupp, hst, hlaw, hR, -, -⟩ := heq
  have hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c := by
    rw [hlaw]; exact bewley_law_nondegenerate hw hG
  have h := proposition_17_2_3_lt S hsupp hst hnd
  have hβ := M.β_pos
  rw [hR] at h
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hβ]
  linarith

/-- **Acemoglu, (17.27) (MS p. 666)**: with `f′` strictly decreasing (Assumption 1) and `k**` the
complete-markets steady state, `f′(k**) = β⁻¹ − (1 − δ)` (17.25), (17.26) gives `k* > k**`. -/
theorem equation_17_27 {df : ℝ → ℝ} {β δ kstar kss : ℝ} (hdf : StrictAntiOn df (Ioi 0))
    (hk : 0 < kstar) (hkss : 0 < kss) (h25 : df kss = 1 / β - (1 - δ))
    (h26 : df kstar < 1 / β - (1 - δ)) : kss < kstar := by
  by_contra hle
  have hle := not_lt.1 hle
  rcases hle.lt_or_eq with hlt | heq
  · have := hdf hk hkss hlt
    linarith
  · rw [heq] at h26; linarith

/-- **Acemoglu, Proposition 17.7 (MS p. 666), corrected**: in any stationary equilibrium of the
Bewley economy with nondegenerate endowments (`w ≠ 0`), the interest rate is below the rate of
time preference, `f′(k*) < β⁻¹ − (1 − δ)` (17.26), and capital exceeds the complete-markets
steady state, `k* > k**` (17.27). The proof replaces the book's sketch (via Exercise 16.10 and
the divergence of expected consumption) by Miao's stationary-martingale argument
(`proposition_17_2_3_lt`): the Euler inequality integrated against the stationary distribution
gives `βR ≤ 1`, and `βR = 1` would make `u′(c)` a stationary bounded martingale, forcing
constant income. -/
theorem proposition_17_7 {S : M.Solution} {lam G : Measure ℝ} {f df : ℝ → ℝ} {δ kstar w : ℝ}
    (heq : bewley_IsStationaryEqm S lam G f df δ kstar w) (hw : w ≠ 0)
    (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) :
    M.β * M.R < 1 ∧ df kstar < 1 / M.β - (1 - δ) ∧
      ∀ kss, StrictAntiOn df (Ioi 0) → 0 < kstar → 0 < kss → df kss = 1 / M.β - (1 - δ) →
        kss < kstar := by
  have h26 := equation_17_26 heq hw hG
  refine ⟨?_, h26, fun kss hdf hk hkss h25 => equation_17_27 hdf hk hkss h25 h26⟩
  obtain ⟨hprob, hsupp, hst, hlaw, -, -, -⟩ := heq
  have hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c := by
    rw [hlaw]; exact bewley_law_nondegenerate hw hG
  exact proposition_17_2_3_lt S hsupp hst hnd

/-- **Proposition 17.6 as printed fails in every stationary equilibrium** (with nondegenerate
endowments, `w > 0`, and endowment `z` at the bottom of the income support): Proposition 17.7
gives `βR < 1`, and then the policy is flat in `a` at the borrowing limit. -/
theorem proposition_17_6_printed_fails_in_eqm {S : M.Solution} {lam G : Measure ℝ}
    {f df : ℝ → ℝ} {δ kstar w : ℝ} (heq : bewley_IsStationaryEqm S lam G f df δ kstar w)
    (hw : w ≠ 0) (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) {z : ℝ} (hz : w * z = M.ymin) :
    ∃ a₁ a₂, a₁ < a₂ ∧ bewley_pi S w a₁ z = bewley_pi S w a₂ z := by
  obtain ⟨a₁, a₂, -, h12, h1, h2⟩ :=
    proposition_17_6_strict_fails S (proposition_17_7 heq hw hG).1 hz
  exact ⟨a₁, a₂, h12, h1.trans h2.symm⟩

end BewleyEquilibrium

section BewleyExample

/-- The household problem of the degenerate-income Bewley example: `β = 1/2`, `R = 2`, the natural
borrowing limit `b = wz_min/(R − 1) = 1/4` (`w = 1/2`, `z_min = 1/2`), labour income `wz = 1/2`
for sure (`G = δ₁`), `u(c) = 2√c`. -/
noncomputable def bewley_exModel : SIModel where
  β := 1 / 2
  R := 2
  b := 1 / 4
  ymin := 1 / 2
  ymax := 1 / 2
  μ := ⟨Measure.dirac (1 / 2), inferInstance⟩
  u := fun c => 2 * Real.sqrt c
  du := fun c => (Real.sqrt c)⁻¹
  β_pos := by norm_num
  β_lt_one := by norm_num
  R_pos := by norm_num
  b_nonneg := by norm_num
  ymin_le_ymax := le_rfl
  supp := by
    rw [ProbabilityMeasure.coe_mk, ae_dirac_eq]
    exact ⟨le_rfl, le_rfl⟩
  xmin_pos := by norm_num
  u_cont := (continuous_const.mul Real.continuous_sqrt).continuousOn
  hasDerivAt_u := fun c hc => by
    have := (Real.hasDerivAt_sqrt hc.ne').const_mul 2
    convert this using 1
    have : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    field_simp
  du_pos := fun c hc => inv_pos.2 (Real.sqrt_pos.2 hc)
  du_anti := fun a ha b _ hab =>
    inv_strictAnti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_lt_sqrt (le_of_lt ha) hab)
  du_cont := Real.continuous_sqrt.continuousOn.inv₀ fun c hc => (Real.sqrt_pos.2 hc).ne'
  inada_zero := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.2 hc
  inada_top := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

theorem bewley_ex_xmin : bewley_exModel.xmin = 1 / 4 := by
  simp only [SIModel.xmin, SIModel.r, bewley_exModel]; norm_num

theorem bewley_ex_next (s y : ℝ) : bewley_exModel.next s y = 2 * s + y - 1 / 4 := by
  simp only [SIModel.next, SIModel.r, bewley_exModel]; ring

theorem bewley_ex_integral (f : ℝ → ℝ) : ∫ y, f y ∂bewley_exModel.law = f (1 / 2) := by
  simp [SIModel.law, bewley_exModel]

/-- `√a + √b ≤ 2√((a + b)/2)` for `a, b ≥ 0` (concavity of `√`). -/
theorem bewley_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt ((a + b) / 2) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ a = p ^ 2 := ⟨Real.sqrt a, Real.sqrt_nonneg _,
    (Real.sq_sqrt ha).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 ≤ q ∧ b = q ^ 2 := ⟨Real.sqrt b, Real.sqrt_nonneg _,
    (Real.sq_sqrt hb).symm⟩
  rw [Real.sqrt_sq hp, Real.sqrt_sq hq]
  have h1 : ((p + q) / 2) ^ 2 ≤ (p ^ 2 + q ^ 2) / 2 := by nlinarith [sq_nonneg (p - q)]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by positivity)] at h2
  linarith

/-- The solution of the example in cash on hand: consumption is permanent income,
`c(x) = x/2 + 1/8`, saving `â(x) = (x − 1/4)/2` (assets constant), `V(x) = 4√(x/2 + 1/8)`. -/
noncomputable def bewley_exSolution : bewley_exModel.Solution where
  V := fun x => 4 * Real.sqrt (x / 2 + 1 / 8)
  dV := fun x => (Real.sqrt (x / 2 + 1 / 8))⁻¹
  sav := fun x => (x - 1 / 4) / 2
  hasDerivAt_V := fun x hx => by
    rw [bewley_ex_xmin] at hx
    have hz : 0 < x / 2 + 1 / 8 := by linarith
    have h1 : HasDerivAt (fun x => x / 2 + 1 / 8) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).div_const 2).add_const (1 / 8)
    have h2 := (h1.sqrt hz.ne').const_mul 4
    convert h2 using 1
    have : Real.sqrt (x / 2 + 1 / 8) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
    field_simp
    ring
  dV_cont := by
    rw [bewley_ex_xmin]
    refine (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ => x / 2 + 1 / 8)
      ).continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 ?_).ne'
    have : (1 : ℝ) / 4 ≤ x := hx
    linarith
  V_mono := by
    rw [bewley_ex_xmin]
    intro a ha b _ hab
    have ha' : (1 : ℝ) / 4 ≤ a := ha
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : a / 2 + 1 / 8 < b / 2 + 1 / 8)
    simp only
    linarith
  V_concave := by
    rw [bewley_ex_xmin]
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) ?_ ?_
    · exact (continuous_const.mul (Real.continuous_sqrt.comp
        (by fun_prop : Continuous fun x : ℝ => x / 2 + 1 / 8))).continuousOn
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : (1 : ℝ) / 4 < a := ha
      have hza : 0 < a / 2 + 1 / 8 := by linarith
      have hzb : 0 < b / 2 + 1 / 8 := by linarith [show (1 : ℝ) / 4 < b from hb]
      have hd : ∀ x : ℝ, 0 < x / 2 + 1 / 8 →
          deriv (fun x => 4 * Real.sqrt (x / 2 + 1 / 8)) x = (Real.sqrt (x / 2 + 1 / 8))⁻¹ :=
        fun x hz => by
          have h1 : HasDerivAt (fun x => x / 2 + 1 / 8) (1 / 2) x := by
            simpa using ((hasDerivAt_id x).div_const 2).add_const (1 / 8)
          rw [((h1.sqrt hz.ne').const_mul 4).deriv]
          have : Real.sqrt (x / 2 + 1 / 8) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
          field_simp
          ring
      rw [hd a hza, hd b hzb]
      exact inv_strictAnti₀ (Real.sqrt_pos.2 hza) (Real.sqrt_lt_sqrt hza.le (by linarith))
  sav_mem := fun x hx => by
    rw [bewley_ex_xmin] at hx
    exact ⟨by linarith, by linarith⟩
  bellman := fun x hx => by
    rw [bewley_ex_xmin] at hx
    rw [bewley_ex_integral, bewley_ex_next]
    simp only [bewley_exModel]
    have e1 : x - (x - 1 / 4) / 2 = x / 2 + 1 / 8 := by ring
    have e2 : (2 * ((x - 1 / 4) / 2) + 1 / 2 - 1 / 4) / 2 + 1 / 8 = x / 2 + 1 / 8 := by ring
    rw [e1, e2]
    ring
  bellman_le := fun x hx s hs => by
    rw [bewley_ex_xmin] at hx
    rw [bewley_ex_integral, bewley_ex_next]
    simp only [bewley_exModel]
    have e : (2 * s + 1 / 2 - 1 / 4) / 2 + 1 / 8 = s + 1 / 4 := by ring
    rw [e]
    have := bewley_sqrt_add_le (a := x - s) (b := s + 1 / 4) (by linarith [hs.2])
      (by linarith [hs.1])
    have e2 : (x - s + (s + 1 / 4)) / 2 = x / 2 + 1 / 8 := by ring
    rw [e2] at this
    linarith
  envelope := fun x _ => by
    simp only [bewley_exModel]
    congr 2
    ring

/-- **Acemoglu, Proposition 17.7 (MS p. 666), printed form false: income risk is needed.** The
text lets `G` be any distribution on `[z_min, z_max]`. With `G = δ₁` on `[1/2, 2]`, `w = 1/2`,
`f(k) = 2√k`, `δ = 1`, `β = 1/2`, the natural limit `b = 1/4` and `k* = 1/4`, the economy has a
stationary equilibrium (`bewley_exSolution`, cash on hand `5/4` for every household) in which
`βR = 1`: `f′(k*) = 2 = β⁻¹ − (1 − δ)`, so (17.26) fails, and `k* = k** = 1/4`, so (17.27) fails.
(The corrected `proposition_17_7` assumes `G` nondegenerate.) This is also an instance of
`bewley_IsStationaryEqm` and of the hypotheses of `proposition_17_5` and `proposition_17_6`. -/
theorem proposition_17_7_printed_false :
    bewley_IsStationaryEqm bewley_exSolution (Measure.dirac (5 / 4)) (Measure.dirac 1)
      (fun k => 2 * Real.sqrt k) (fun k => (Real.sqrt k)⁻¹) 1 (1 / 4) (1 / 2) ∧
    bewley_exModel.b = bewley_b (1 / 2) (1 / 2) bewley_exModel.R ∧
    bewley_exModel.β * bewley_exModel.R = 1 ∧
    ¬ ((Real.sqrt (1 / 4))⁻¹ < 1 / bewley_exModel.β - (1 - 1)) ∧
    (Real.sqrt (1 / 4))⁻¹ = 1 / bewley_exModel.β - (1 - 1) := by
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ : bewley_exModel.β = 1 / 2 := rfl
  have hR : bewley_exModel.R = 2 := rfl
  refine ⟨⟨inferInstance, ?_, fun A _ => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [bewley_ex_xmin, Measure.dirac_apply]
    norm_num [Set.indicator_apply]
  · rw [lintegral_dirac]
    have hn : bewley_exModel.next (bewley_exSolution.sav (5 / 4)) = fun y => y + 3 / 4 := by
      funext y
      rw [bewley_ex_next]
      simp only [bewley_exSolution]
      ring
    rw [hn]
    simp only [SIModel.law, bewley_exModel, ProbabilityMeasure.coe_mk, Measure.dirac_apply]
    have e : (1 / 2 : ℝ) + 3 / 4 = 5 / 4 := by norm_num
    by_cases h : (5 / 4 : ℝ) ∈ A
    · have h' : (1 / 2 : ℝ) + 3 / 4 ∈ A := by rw [e]; exact h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := {y : ℝ | y + 3 / 4 ∈ A}) h']
      rfl
    · have h' : (1 / 2 : ℝ) + 3 / 4 ∉ A := by rw [e]; exact h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (s := {y : ℝ | y + 3 / 4 ∈ A}) h']
  · simp only [SIModel.law, bewley_exModel, ProbabilityMeasure.coe_mk]
    rw [Measure.map_dirac' (f := fun z : ℝ => 1 / 2 * z) (by fun_prop)]
    norm_num
  · simp only [hR, hs]; norm_num
  · simp only [hs]; norm_num
  · rw [integral_dirac]
    simp only [bewley_exSolution, bewley_exModel]
    norm_num
  · simp only [bewley_b, bewley_exModel]; norm_num
  · rw [hβ, hR]; norm_num
  · rw [hs, hβ]; norm_num
  · rw [hs, hβ]; norm_num

end BewleyExample

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The overlapping generations model with uncertainty (Acemoglu §17.5)

Acemoglu, *Introduction to Modern Economic Growth*, §17.5, MS pp. 667–669. Two-period lives,
`U = log c₁(t) + β log c₂(t+1)` (17.28), population growth `n` (17.29), per-capita output
`y = zk^α` with a stochastic `z`, full depreciation.

* (17.30) (`equation_17_30`): `R(k, z) = αzk^{α−1}` is the marginal product of capital and
  `w(k, z) = (1 − α)zk^α = zk^α − kR(k, z)`.
* (17.31) (`equation_17_31`, `stochOLG_saving_unique`): with log utility the young save
  `s = βw/(1 + β)` whatever the distribution of next period's return `R(t+1)` (any finite
  distribution of positive returns): saving is "myopic".
* The Euler equation holds ex post, `c₂(t+1)/c₁(t) = βR(t+1)` (`stochOLG_euler`); the printed
  `βR(k, z)` with the current state is false (`stochOLG_euler_printed_false`).
* (17.32) (`equation_17_32`, `stochOLG_capital_per_worker`): `k(t+1) = s/(1 + n) =
  β(1 − α)zk^α/((1 + n)(1 + β))`.
* (17.33) (`equation_17_33`): for constant `z = z̄` the unique positive steady state is
  `k* = [β(1 − α)z̄/((1 + n)(1 + β))]^{1/(1−α)}`.
* The stochastic correspondence (Figure 17.1): `π(k, z)` is increasing in `k` and `z`, lies
  between the `z_min` and `z_max` curves (`stochOLG_corr_between`), above the 45° line below the
  steady state of each curve and below it above (`stochOLG_above_diagonal`,
  `stochOLG_below_diagonal`), and maps `[k*(z_min), k*(z_max)]` into itself
  (`stochOLG_invariant_interval`).
-/

namespace Acemoglu.StochasticGrowth

open Real

section StochOLG

/-- **Acemoglu, (17.30), MS p. 668**: the gross return `R(k, z) = αzk^{α−1}`. -/
noncomputable def stochOLG_R (α z k : ℝ) : ℝ := α * z * k ^ (α - 1)

/-- **Acemoglu, (17.30), MS p. 668**: the wage `w(k, z) = (1 − α)zk^α`. -/
noncomputable def stochOLG_w (α z k : ℝ) : ℝ := (1 - α) * z * k ^ α

/-- **Acemoglu, (17.30), MS p. 668**: `R(k, z)` is the marginal product `∂(zk^α)/∂k` and
`w(k, z) = zk^α − kR(k, z)` (competitive factor prices with `δ = 1`). -/
theorem equation_17_30 {α z k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x => z * x ^ α) (stochOLG_R α z k) k ∧
      stochOLG_w α z k = z * k ^ α - k * stochOLG_R α z k := by
  refine ⟨?_, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).const_mul z
    convert this using 1
    simp only [stochOLG_R]; ring
  · simp only [stochOLG_w, stochOLG_R]
    rw [Real.rpow_sub_one hk.ne']
    field_simp

/-- The young household's expected utility from saving `s` out of the wage `w`, when next
period's return is `Rn j` with probability `q j`:
`log(w − s) + β Σⱼ qⱼ log(Rⱼs)` (17.28) with `c₂ = R(t+1)s`. -/
noncomputable def stochOLG_U {ι : Type*} [Fintype ι] (β w : ℝ) (q Rn : ι → ℝ) (s : ℝ) : ℝ :=
  Real.log (w - s) + β * ∑ j, q j * Real.log (Rn j * s)

/-- Splitting off the return: `E log(Rs) = E log R + log s` for a probability `q` and `R > 0`. -/
theorem stochOLG_U_eq {ι : Type*} [Fintype ι] {β w s : ℝ} {q Rn : ι → ℝ} (hq : ∑ j, q j = 1)
    (hR : ∀ j, 0 < Rn j) (hs : 0 < s) :
    stochOLG_U β w q Rn s =
      Real.log (w - s) + β * Real.log s + β * ∑ j, q j * Real.log (Rn j) := by
  have e : ∑ j, q j * Real.log (Rn j * s) = ∑ j, q j * Real.log (Rn j) + Real.log s := by
    have : ∀ j, q j * Real.log (Rn j * s) = q j * Real.log (Rn j) + q j * Real.log s := fun j => by
      rw [Real.log_mul (hR j).ne' hs.ne']; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.sum_mul, hq,
      one_mul]
  rw [stochOLG_U, e]
  ring

/-- **Acemoglu, (17.31), MS p. 668**: with log utility the optimal saving is `s = βw/(1 + β)`,
independent of the distribution of the return `R(t+1)`: for every `s ∈ (0, w)`,
`U(s) ≤ U(βw/(1 + β))`. -/
theorem equation_17_31 {ι : Type*} [Fintype ι] {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    {q Rn : ι → ℝ} (hq : ∑ j, q j = 1) (hR : ∀ j, 0 < Rn j) {s : ℝ} (hs : 0 < s) (hsw : s < w) :
    stochOLG_U β w q Rn s ≤ stochOLG_U β w q Rn (β * w / (1 + β)) := by
  have hss : 0 < β * w / (1 + β) := by positivity
  have hw' : w - β * w / (1 + β) = w / (1 + β) := by field_simp; ring
  have hws : 0 < w / (1 + β) := by positivity
  rw [stochOLG_U_eq hq hR hs, stochOLG_U_eq hq hR hss, hw']
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < w - s) hws)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hs hss)
  rw [Real.log_div (by linarith) hws.ne'] at h1
  rw [Real.log_div hs.ne' hss.ne'] at h2
  have key : (w - s) / (w / (1 + β)) - 1 + β * (s / (β * w / (1 + β)) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]

/-- The optimum (17.31) is unique: any other `s ∈ (0, w)` gives strictly lower utility. -/
theorem stochOLG_saving_unique {ι : Type*} [Fintype ι] {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    {q Rn : ι → ℝ} (hq : ∑ j, q j = 1) (hR : ∀ j, 0 < Rn j) {s : ℝ} (hs : 0 < s) (hsw : s < w)
    (hne : s ≠ β * w / (1 + β)) :
    stochOLG_U β w q Rn s < stochOLG_U β w q Rn (β * w / (1 + β)) := by
  have hss : 0 < β * w / (1 + β) := by positivity
  have hw' : w - β * w / (1 + β) = w / (1 + β) := by field_simp; ring
  have hws : 0 < w / (1 + β) := by positivity
  rw [stochOLG_U_eq hq hR hs, stochOLG_U_eq hq hR hss, hw']
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < w - s) hws)
  have hne2 : s / (β * w / (1 + β)) ≠ 1 := fun h => hne (by
    rw [div_eq_one_iff_eq hss.ne'] at h; exact h)
  have h2 := Real.log_lt_sub_one_of_pos (div_pos hs hss) hne2
  rw [Real.log_div (by linarith) hws.ne'] at h1
  rw [Real.log_div hs.ne' hss.ne'] at h2
  have key : (w - s) / (w / (1 + β)) - 1 + β * (s / (β * w / (1 + β)) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_lt_mul_of_pos_left h2 hβ]

/-- **Acemoglu, MS p. 668, the Euler equation, corrected**: at the optimum (17.31),
`c₁ = w − s`, `c₂ = R(t+1)s`, and `c₂(t+1)/c₁(t) = βR(t+1)` for every realisation of the
return next period (ex post), not `βR(k(t), z(t))`. -/
theorem stochOLG_euler {β w Rn : ℝ} (hβ : 0 < β) (hw : 0 < w) :
    Rn * (β * w / (1 + β)) / (w - β * w / (1 + β)) = β * Rn := by
  have : w - β * w / (1 + β) = w / (1 + β) := by field_simp; ring
  rw [this]
  field_simp

/-- **Acemoglu, MS p. 668, printed Euler equation false.** The text writes
`c₂(t+1)/c₁(t) = βR(k, z)` with the current state. With `α = 1/2`, `β = 1`, `n = 0`, `k = 1` and
`z(t) = z(t+1) = 1`: `R(k, z) = 1/2`, next period's capital is `k′ = s = 1/4` and
`R(k′, 1) = 1`, so `c₂/c₁ = βR(k′, z′) = 1 ≠ 1/2 = βR(k, z)`. -/
theorem stochOLG_euler_printed_false :
    let w := stochOLG_w (1 / 2) 1 1
    let s := 1 * w / (1 + 1)
    let kn := s / (1 + 0)
    stochOLG_R (1 / 2) 1 kn * s / (w - s) = 1 * stochOLG_R (1 / 2) 1 kn ∧
      stochOLG_R (1 / 2) 1 kn * s / (w - s) ≠ 1 * stochOLG_R (1 / 2) 1 1 := by
  intro w s kn
  have hw : w = 1 / 2 := by simp [w, stochOLG_w]; norm_num
  have hs : s = 1 / 4 := by simp only [s, hw]; norm_num
  have hkn : kn = 1 / 4 := by simp only [kn, hs]; norm_num
  have hR : stochOLG_R (1 / 2) 1 kn = 1 := by
    rw [hkn, stochOLG_R, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hR1 : stochOLG_R (1 / 2) 1 1 = 1 / 2 := by simp [stochOLG_R]
  rw [hR, hR1, hs, hw]
  norm_num

/-- **Acemoglu, (17.32), MS p. 668**: the law of motion
`π(k, z) = β(1 − α)zk^α/((1 + n)(1 + β))`. -/
noncomputable def stochOLG_pi (α β n z k : ℝ) : ℝ :=
  β * (1 - α) * z * k ^ α / ((1 + n) * (1 + β))

/-- **Acemoglu, MS p. 668**: capital per worker next period. The old of `t + 1` own the savings
of the young of `t`, `K(t+1) = L(t)s(t)` (`δ = 1`), and `L(t+1) = (1 + n)L(t)`, so
`k(t+1) = s(t)/(1 + n)`. -/
theorem stochOLG_capital_per_worker {L s n : ℝ} (hL : 0 < L) (hn : 0 < 1 + n) :
    L * s / ((1 + n) * L) = s / (1 + n) := by
  field_simp

/-- **Acemoglu, (17.32), MS p. 668**: `k(t+1) = s(k, z)/(1 + n)` with (17.31) is `π(k, z)`. -/
theorem equation_17_32 (α β n z k : ℝ) :
    β * stochOLG_w α z k / (1 + β) / (1 + n) = stochOLG_pi α β n z k := by
  simp only [stochOLG_w, stochOLG_pi]
  rw [div_div]
  ring

/-- The coefficient `A(z) = β(1 − α)z/((1 + n)(1 + β))` of `π(k, z) = A(z)k^α`. -/
noncomputable def stochOLG_A (α β n z : ℝ) : ℝ := β * (1 - α) * z / ((1 + n) * (1 + β))

theorem stochOLG_pi_eq (α β n z k : ℝ) :
    stochOLG_pi α β n z k = stochOLG_A α β n z * k ^ α := by
  simp only [stochOLG_pi, stochOLG_A]; ring

theorem stochOLG_rpow_split {k α : ℝ} (hk : 0 < k) : k ^ α * k ^ (1 - α) = k := by
  rw [← Real.rpow_add hk]; simp

/-- `Ak^α > k` iff `k < A^{1/(1−α)}` (for `A, k > 0`, `α < 1`). -/
theorem stochOLG_gt_iff {A α k : ℝ} (hA : 0 < A) (hα1 : α < 1) (hk : 0 < k) :
    k < A * k ^ α ↔ k < A ^ (1 / (1 - α)) := by
  have hka := Real.rpow_pos_of_pos hk α
  have hsplit := stochOLG_rpow_split (α := α) hk
  have h1 : k < A * k ^ α ↔ k ^ (1 - α) < A := by
    constructor
    · intro h
      have h' : k ^ α * k ^ (1 - α) < k ^ α * A := by rw [hsplit, mul_comm]; exact h
      exact lt_of_mul_lt_mul_left h' hka.le
    · intro h
      have := mul_lt_mul_of_pos_left h hka
      rw [hsplit] at this
      linarith [mul_comm A (k ^ α)]
  rw [h1, one_div, Real.lt_rpow_inv_iff_of_pos hk.le hA.le (by linarith)]

/-- `Ak^α < k` iff `k > A^{1/(1−α)}`. -/
theorem stochOLG_lt_iff {A α k : ℝ} (hA : 0 < A) (hα1 : α < 1) (hk : 0 < k) :
    A * k ^ α < k ↔ A ^ (1 / (1 - α)) < k := by
  have hka := Real.rpow_pos_of_pos hk α
  have hsplit := stochOLG_rpow_split (α := α) hk
  have h1 : A * k ^ α < k ↔ A < k ^ (1 - α) := by
    constructor
    · intro h
      have h' : k ^ α * A < k ^ α * k ^ (1 - α) := by rw [hsplit, mul_comm]; exact h
      exact lt_of_mul_lt_mul_left h' hka.le
    · intro h
      have := mul_lt_mul_of_pos_left h hka
      rw [hsplit] at this
      linarith [mul_comm A (k ^ α)]
  rw [h1, one_div, Real.rpow_inv_lt_iff_of_pos hA.le hk.le (by linarith)]

/-- **Acemoglu, (17.33), MS p. 668**: with `z = z̄` constant, `k > 0` is a steady state of
(17.32) iff `k = k* = [β(1 − α)z̄/((1 + n)(1 + β))]^{1/(1−α)}`; so `k*` is the unique positive
steady state. -/
theorem equation_17_33 {α β n zbar k : ℝ} (hα1 : α < 1) (hA : 0 < stochOLG_A α β n zbar)
    (hk : 0 < k) :
    stochOLG_pi α β n zbar k = k ↔ k = stochOLG_A α β n zbar ^ (1 / (1 - α)) := by
  rw [stochOLG_pi_eq]
  constructor
  · intro h
    rcases lt_trichotomy k (stochOLG_A α β n zbar ^ (1 / (1 - α))) with hlt | heq | hgt
    · have := (stochOLG_gt_iff hA hα1 hk).2 hlt; linarith
    · exact heq
    · have := (stochOLG_lt_iff hA hα1 hk).2 hgt; linarith
  · intro h
    have hle : ¬ k < stochOLG_A α β n zbar * k ^ α := fun h' => by
      have := (stochOLG_gt_iff hA hα1 hk).1 h'; linarith
    have hge : ¬ stochOLG_A α β n zbar * k ^ α < k := fun h' => by
      have := (stochOLG_lt_iff hA hα1 hk).1 h'; linarith
    linarith [not_lt.1 hle, not_lt.1 hge]

/-- **Figure 17.1 (MS p. 669)**: `π(k, ·)` is strictly increasing in `z` and `π(·, z)` strictly
increasing in `k` (for `β > 0`, `α ∈ (0, 1)`, `n > −1`). -/
theorem stochOLG_pi_strictMono {α β n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) :
    (∀ k, 0 < k → StrictMono fun z => stochOLG_pi α β n z k) ∧
      ∀ z, 0 < z → StrictMonoOn (fun k => stochOLG_pi α β n z k) (Set.Ioi 0) := by
  have hc : 0 < β * (1 - α) / ((1 + n) * (1 + β)) := by
    have : 0 < 1 - α := by linarith
    positivity
  refine ⟨fun k hk z₁ z₂ h12 => ?_, fun z hz k₁ hk₁ k₂ _ h12 => ?_⟩
  · have hka := Real.rpow_pos_of_pos hk α
    simp only [stochOLG_pi]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    have : 0 < β * (1 - α) := mul_pos hβ (by linarith)
    nlinarith [mul_pos this hka]
  · have h := Real.rpow_lt_rpow (le_of_lt hk₁) h12 hα
    simp only [stochOLG_pi]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    have : 0 < β * (1 - α) * z := mul_pos (mul_pos hβ (by linarith)) hz
    nlinarith

/-- **Figure 17.1**: for `z ∈ [z_min, z_max]`, next period's capital lies between the `z_min`
and `z_max` curves of the stochastic correspondence. -/
theorem stochOLG_corr_between {α β n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) {zmin zmax z k : ℝ} (hk : 0 < k) (hz : z ∈ Set.Icc zmin zmax) :
    stochOLG_pi α β n zmin k ≤ stochOLG_pi α β n z k ∧
      stochOLG_pi α β n z k ≤ stochOLG_pi α β n zmax k :=
  ⟨((stochOLG_pi_strictMono hα hα1 hβ hn).1 k hk).monotone hz.1,
    ((stochOLG_pi_strictMono hα hα1 hβ hn).1 k hk).monotone hz.2⟩

/-- **Figure 17.1**: each curve starts above the 45° line (the Inada property of Cobb–Douglas):
below its steady state `k*(z)`, `π(k, z) > k`. -/
theorem stochOLG_above_diagonal {α β n z k : ℝ} (hα1 : α < 1) (hA : 0 < stochOLG_A α β n z)
    (hk : 0 < k) (hlt : k < stochOLG_A α β n z ^ (1 / (1 - α))) :
    k < stochOLG_pi α β n z k := by
  rw [stochOLG_pi_eq]; exact (stochOLG_gt_iff hA hα1 hk).2 hlt

/-- **Figure 17.1**: above its steady state, each curve lies below the 45° line. -/
theorem stochOLG_below_diagonal {α β n z k : ℝ} (hα1 : α < 1) (hA : 0 < stochOLG_A α β n z)
    (hk : 0 < k) (hgt : stochOLG_A α β n z ^ (1 / (1 - α)) < k) :
    stochOLG_pi α β n z k < k := by
  rw [stochOLG_pi_eq]; exact (stochOLG_lt_iff hA hα1 hk).2 hgt

/-- **Figure 17.1**: the interval `[k*(z_min), k*(z_max)]` between the steady states of the
extreme curves is mapped into itself for every `z ∈ [z_min, z_max]`: once there, the stochastic
capital stock stays there. -/
theorem stochOLG_invariant_interval {α β n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) {zmin zmax : ℝ} (hzmin : 0 < zmin) {z k : ℝ} (hz : z ∈ Set.Icc zmin zmax)
    (hk : k ∈ Set.Icc (stochOLG_A α β n zmin ^ (1 / (1 - α)))
      (stochOLG_A α β n zmax ^ (1 / (1 - α)))) :
    stochOLG_pi α β n z k ∈ Set.Icc (stochOLG_A α β n zmin ^ (1 / (1 - α)))
      (stochOLG_A α β n zmax ^ (1 / (1 - α))) := by
  have hpos : ∀ z, 0 < z → 0 < stochOLG_A α β n z := fun z hz => by
    simp only [stochOLG_A]
    have : 0 < 1 - α := by linarith
    positivity
  have hzmax : 0 < zmax := hzmin.trans_le (hz.1.trans hz.2)
  have hk1 : 0 < stochOLG_A α β n zmin ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (hpos _ hzmin) _
  have hk0 : 0 < k := hk1.trans_le hk.1
  have hk2 : 0 < stochOLG_A α β n zmax ^ (1 / (1 - α)) := hk1.trans_le (hk.1.trans hk.2)
  have hfix1 := (equation_17_33 hα1 (hpos _ hzmin) hk1).2 rfl
  have hfix2 := (equation_17_33 hα1 (hpos _ hzmax) hk2).2 rfl
  have hmono := stochOLG_pi_strictMono hα hα1 hβ hn
  have hbet := stochOLG_corr_between hα hα1 hβ hn hk0 hz
  refine ⟨?_, ?_⟩
  · calc _ = stochOLG_pi α β n zmin (stochOLG_A α β n zmin ^ (1 / (1 - α))) := hfix1.symm
      _ ≤ stochOLG_pi α β n zmin k := ((hmono.2 zmin hzmin).monotoneOn) hk1 hk0 hk.1
      _ ≤ _ := hbet.1
  · calc _ ≤ stochOLG_pi α β n zmax k := hbet.2
      _ ≤ stochOLG_pi α β n zmax (stochOLG_A α β n zmax ^ (1 / (1 - α))) :=
        ((hmono.2 zmax hzmax).monotoneOn) hk0 hk2 hk.2
      _ = _ := hfix2

end StochOLG

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu Ch. 17.6.1–17.6.2: the Acemoglu–Zilibotti static equilibrium

The environment and the static equilibrium of the Acemoglu–Zilibotti (1997) model of risk,
diversification and growth (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 670–679).

* `azModel_M` is the minimum-size requirement (17.36); `azModel_Istar`, `azModel_Xstar` are the
  balanced risky investment (17.49) and the safe investment (17.48).
* `equation_17_48`, `equation_17_49`, `equation_17_48_unique`: the reduced portfolio problem
  (17.46)–(17.47) is solved uniquely by (17.48)–(17.49); `azModel_portfolio_goodCapital`: the
  good-state capital is `Q s`.
* `exercise_17_23`, `exercise_17_23_balanced`: the portfolio problem over functions `I(j)` on an
  open set `J` (17.40)–(17.43): (17.48)–(17.49) is optimal, and every optimum is balanced
  almost everywhere on `J`.
* `equation_17_45`, `azModel_household_optimum`: log utility gives the saving rule (17.45), and
  the whole household problem (17.40)–(17.44) is solved by (17.45), (17.48), (17.49).
* `exercise_17_24`, `azModel_freeEntry_openSet_eq`: a free-entry open set is an initial interval.
* `azModel_isStaticEqm_iff`: the static equilibria are `n = 1` (when `s ≥ D`) and the roots of
  `I*(n) = M(n)` in `[γ, 1)`.
* `equation_17_50`, `proposition_17_8`, `exercise_17_25`, `exercise_17_26`: under
  `Q ≥ (2 − γ) q` the static equilibrium is unique and given by (17.50).
* `azModel_unique_iff`: uniqueness for every level of savings holds iff `Q ≥ (2 − γ) q`;
  `azModel_multiple_eqm_at_D` gives two equilibria otherwise.
* `azModel_nStar_mono`, `azModel_nStar_strictMono`: `n*` is increasing in savings (MS p. 679);
  `azModel_nStar_eq_one_iff`: all sectors open exactly when `s ≥ D`.
* `azModel_portfolioMax_one_strictMono`, `azModel_eqm_oldUtility_strictMono`: more open
  sectors give higher ex ante utility (MS p. 679).
* `proposition_17_8_saving`, `proposition_17_8_saving_printed_false`: the saving rule of
  Prop 17.8 is `β (1 − α) K^α / (1 + β)`, not the printed `β (1 − α) K / (1 + β)`.
-/

namespace Acemoglu.StochasticGrowth

open Real MeasureTheory Set

section AZStatic

/-! ## Two elementary inequalities for logarithms -/

/-- The tangent-line bound for `log` used throughout the Acemoglu–Zilibotti model:
`log a ≤ log b + a / b − 1` for `a, b > 0`. -/
theorem azModel_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log a ≤ log b + a / b - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

/-- The strict tangent-line bound: `log a < log b + a / b − 1` for `a ≠ b`. -/
theorem azModel_log_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    log a < log b + a / b - 1 := by
  have hne : a / b ≠ 1 := by
    intro h
    exact hab ((div_eq_one_iff_eq hb.ne').1 h)
  have h := Real.log_lt_sub_one_of_pos (div_pos ha hb) hne
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

/-! ## Environment (17.36) and the household portfolio (17.46)–(17.49) -/

/-- Acemoglu, equation (17.36), MS p. 672: the minimum size requirement of sector `j`,
`M(j) = max {0, D (j − γ) / (1 − γ)}`. -/
noncomputable def azModel_M (D γ j : ℝ) : ℝ := max 0 (D / (1 - γ) * (j - γ))

/-- Acemoglu, equation (17.49), MS p. 678: the balanced investment in each open sector,
`I*(n) = (Q − q) s / (Q − q n)`. -/
noncomputable def azModel_Istar (q Q n s : ℝ) : ℝ := (Q - q) / (Q - q * n) * s

/-- Acemoglu, equation (17.48), MS p. 678: the safe investment `X* = (1 − n) Q s / (Q − q n)`. -/
noncomputable def azModel_Xstar (q Q n s : ℝ) : ℝ := (1 - n) * Q / (Q - q * n) * s

/-- Acemoglu, objective (17.46), MS p. 677: expected utility of second-period consumption when
the sectors `[0, n]` are open, `n log (R_G (q X + Q I)) + (1 − n) log (R_B q X)`. -/
noncomputable def azModel_portfolioValue (q Q RG RB n X I : ℝ) : ℝ :=
  n * log (RG * (q * X + Q * I)) + (1 - n) * log (RB * (q * X))

/-- The optimal value of (17.46)–(17.47) at savings `s`:
`n log (R_G Q s) + (1 − n) log (R_B q X*)`. -/
noncomputable def azModel_portfolioMax (q Q RG RB n s : ℝ) : ℝ :=
  n * log (RG * (Q * s)) + (1 - n) * log (RB * (q * azModel_Xstar q Q n s))

theorem azModel_denom_pos {q Q n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    0 < Q - q * n := by nlinarith

/-- Acemoglu, MS p. 678: under (17.48)–(17.49) the capital stock in a good state is `Q s`,
`q X* + Q I* = Q s`. -/
theorem azModel_portfolio_goodCapital {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    q * azModel_Xstar q Q n s + Q * azModel_Istar q Q n s = Q * s := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  unfold azModel_Xstar azModel_Istar
  field_simp
  ring

/-- The portfolio (17.48)–(17.49) exhausts savings: `X* + n I* = s`. -/
theorem azModel_portfolio_budget {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    azModel_Xstar q Q n s + n * azModel_Istar q Q n s = s := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  unfold azModel_Xstar azModel_Istar
  have h : (1 - n) * Q / (Q - q * n) * s + n * ((Q - q) / (Q - q * n) * s) =
      s * ((Q - q * n) / (Q - q * n)) := by ring
  rw [h, div_self hd, mul_one]

theorem azModel_Xstar_pos {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n < 1) (hs : 0 < s) :
    0 < azModel_Xstar q Q n s := by
  have hd := azModel_denom_pos hq hqQ hn1.le
  unfold azModel_Xstar
  have h1 : 0 < 1 - n := by linarith
  exact mul_pos (div_pos (mul_pos h1 (by linarith)) hd) hs

theorem azModel_Istar_pos {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) (hs : 0 < s) :
    0 < azModel_Istar q Q n s := by
  have hd := azModel_denom_pos hq hqQ hn1
  unfold azModel_Istar
  have : 0 < Q - q := by linarith
  positivity

theorem azModel_portfolioMax_eq {q Q RG RB n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    azModel_portfolioMax q Q RG RB n s =
      azModel_portfolioValue q Q RG RB n (azModel_Xstar q Q n s) (azModel_Istar q Q n s) := by
  unfold azModel_portfolioMax azModel_portfolioValue
  rw [azModel_portfolio_goodCapital hq hqQ hn1]

/-- The key identity behind (17.48)–(17.49): the tangent-line weights add up to the share of
savings used, `n (q X + Q T) / (Q s) + (1 − n) X / X* = (X + T) / s`. -/
theorem azModel_weights_identity {q Q n s X T : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n < 1)
    (hs : 0 < s) :
    (n * (q * X) + Q * T) / (Q * s) + (1 - n) * (q * X / (q * azModel_Xstar q Q n s)) =
      (X + T) / s := by
  have hd := azModel_denom_pos hq hqQ hn1.le
  have h1 : 0 < 1 - n := by linarith
  have hQ : 0 < Q := by linarith
  unfold azModel_Xstar
  field_simp
  ring

/-- Acemoglu, equation (17.48), MS p. 678: the safe investment `X*` together with `I*` maximises
(17.46) subject to (17.47) (prices `R_G, R_B > 0` taken as given, `0 < n < 1`). Any portfolio with
`X > 0`, positive good-state capital and `X + n I ≤ s` does no better. -/
theorem equation_17_48 {q Q RG RB n s X I : ℝ} (hq : 0 < q) (hqQ : q < Q) (hRG : 0 < RG)
    (hRB : 0 < RB) (hn0 : 0 ≤ n) (hn1 : n < 1) (hs : 0 < s) (hX : 0 < X)
    (hG : 0 < q * X + Q * I) (hbud : X + n * I ≤ s) :
    azModel_portfolioValue q Q RG RB n X I ≤ azModel_portfolioMax q Q RG RB n s := by
  have hQ : 0 < Q := by linarith
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have h1 := azModel_log_le (mul_pos hRG hG) (mul_pos hRG (mul_pos hQ hs))
  have h2 := azModel_log_le (mul_pos hRB (mul_pos hq hX)) (mul_pos hRB (mul_pos hq hXs))
  have hw := azModel_weights_identity (X := X) (T := n * I) hq hqQ hn1 hs
  have key : n * (RG * (q * X + Q * I) / (RG * (Q * s))) +
      (1 - n) * (RB * (q * X) / (RB * (q * azModel_Xstar q Q n s))) = (X + n * I) / s := by
    rw [← hw, mul_div_mul_left _ _ hRG.ne', mul_div_mul_left _ _ hRB.ne']
    ring
  have hle : (X + n * I) / s ≤ 1 := (div_le_one hs).2 hbud
  have h1' := mul_le_mul_of_nonneg_left h1 hn0
  have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - n)
  unfold azModel_portfolioValue azModel_portfolioMax
  nlinarith

/-- Acemoglu, equation (17.48), MS p. 678, uniqueness: a portfolio doing at least as well as
(17.48)–(17.49) coincides with it (`0 < n < 1`). -/
theorem equation_17_48_unique {q Q RG RB n s X I : ℝ} (hq : 0 < q) (hqQ : q < Q) (hRG : 0 < RG)
    (hRB : 0 < RB) (hn0 : 0 < n) (hn1 : n < 1) (hs : 0 < s) (hX : 0 < X)
    (hG : 0 < q * X + Q * I) (hbud : X + n * I ≤ s)
    (hopt : azModel_portfolioMax q Q RG RB n s ≤ azModel_portfolioValue q Q RG RB n X I) :
    X = azModel_Xstar q Q n s ∧ I = azModel_Istar q Q n s := by
  have hQ : 0 < Q := by linarith
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have ha := mul_pos hRG hG
  have hb := mul_pos hRG (mul_pos hQ hs)
  have ha' := mul_pos hRB (mul_pos hq hX)
  have hb' := mul_pos hRB (mul_pos hq hXs)
  have hw := azModel_weights_identity (X := X) (T := n * I) hq hqQ hn1 hs
  have key : n * (RG * (q * X + Q * I) / (RG * (Q * s))) +
      (1 - n) * (RB * (q * X) / (RB * (q * azModel_Xstar q Q n s))) = (X + n * I) / s := by
    rw [← hw, mul_div_mul_left _ _ hRG.ne', mul_div_mul_left _ _ hRB.ne']
    ring
  have hle : (X + n * I) / s ≤ 1 := (div_le_one hs).2 hbud
  have h1 := mul_le_mul_of_nonneg_left (azModel_log_le ha hb) hn0.le
  have h2 := mul_le_mul_of_nonneg_left (azModel_log_le ha' hb') (by linarith : (0 : ℝ) ≤ 1 - n)
  unfold azModel_portfolioValue azModel_portfolioMax at hopt
  have hB : RB * (q * X) = RB * (q * azModel_Xstar q Q n s) := by
    by_contra hne
    have h2s := mul_lt_mul_of_pos_left (azModel_log_lt ha' hb' hne) (by linarith : (0 : ℝ) < 1 - n)
    nlinarith
  have hXeq : X = azModel_Xstar q Q n s := by
    have := mul_left_cancel₀ hRB.ne' hB
    exact mul_left_cancel₀ hq.ne' this
  have hGeq : RG * (q * X + Q * I) = RG * (Q * s) := by
    by_contra hne
    have h1s := mul_lt_mul_of_pos_left (azModel_log_lt ha hb hne) hn0
    nlinarith
  refine ⟨hXeq, ?_⟩
  have h3 := mul_left_cancel₀ hRG.ne' hGeq
  have h4 := azModel_portfolio_goodCapital (s := s) hq hqQ hn1.le
  rw [hXeq] at h3
  have : Q * I = Q * azModel_Istar q Q n s := by linarith
  exact mul_left_cancel₀ hQ.ne' this

/-- Acemoglu, equation (17.49), MS p. 678: the demand for each open asset `I*(n)` is strictly
increasing in the measure `n` of open sectors (for `s > 0`). -/
theorem equation_17_49 {q Q s n n' : ℝ} (hq : 0 < q) (hqQ : q < Q) (hs : 0 < s)
    (hnn' : n < n') (hn' : n' ≤ 1) :
    azModel_Istar q Q n s < azModel_Istar q Q n' s := by
  have hd := azModel_denom_pos hq hqQ (hnn'.le.trans hn')
  have hd' := azModel_denom_pos hq hqQ hn'
  unfold azModel_Istar
  have hQq : 0 < Q - q := by linarith
  have : Q - q * n' < Q - q * n := by nlinarith
  have h := div_lt_div_of_pos_left hQq hd' this
  exact mul_lt_mul_of_pos_right h hs

/-- The `n = 1` case of (17.46)–(17.48): with all sectors open, investing all savings in the
risky sectors (`X = 0`, `I = s`) is optimal. -/
theorem equation_17_48_full {q Q RG RB s X I : ℝ} (hq : 0 < q) (hqQ : q < Q) (hRG : 0 < RG)
    (hX : 0 ≤ X) (hG : 0 < q * X + Q * I) (hbud : X + I ≤ s) :
    azModel_portfolioValue q Q RG RB 1 X I ≤ azModel_portfolioMax q Q RG RB 1 s := by
  unfold azModel_portfolioValue azModel_portfolioMax
  simp only [sub_self, zero_mul, add_zero, one_mul]
  have h : q * X + Q * I ≤ Q * s := by nlinarith
  exact Real.log_le_log (mul_pos hRG hG) (mul_le_mul_of_nonneg_left h hRG.le)

/-! ## The portfolio problem over functions `I(j)`: Exercise 17.23 -/

/-- Acemoglu, Exercise 17.23 and problem (17.40)–(17.43), MS pp. 675–678: when the open set `J`
has measure `n ∈ (0, 1)`, any measurable portfolio `I(j)` (zero outside `J`) with safe holding
`X > 0` and `X + ∫_J I ≤ s` gives expected second-period utility
`∫_J log (R_G (q X + Q I(j))) dj + (1 − n) log (R_B q X)` at most the value of the balanced
portfolio (17.48)–(17.49). -/
theorem exercise_17_23 {q Q RG RB s X : ℝ} {J : Set ℝ} {I : ℝ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hRG : 0 < RG) (hRB : 0 < RB) (hJ : MeasurableSet J) (hn0 : 0 < volume.real J)
    (hn1 : volume.real J < 1) (hs : 0 < s) (hX : 0 < X) (hpos : ∀ j ∈ J, 0 < q * X + Q * I j)
    (hI : IntegrableOn I J) (hlog : IntegrableOn (fun j => log (RG * (q * X + Q * I j))) J)
    (hbud : X + ∫ j in J, I j ≤ s) :
    (∫ j in J, log (RG * (q * X + Q * I j))) + (1 - volume.real J) * log (RB * (q * X)) ≤
      azModel_portfolioMax q Q RG RB (volume.real J) s := by
  set n := volume.real J with hn
  have hQ : 0 < Q := by linarith
  have hJfin : volume J ≠ ⊤ := by
    intro h
    rw [hn, Measure.real, h] at hn0
    simp at hn0
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have hb := mul_pos hRG (mul_pos hQ hs)
  set c0 := log (RG * (Q * s)) + q * X / (Q * s) - 1 with hc0
  have hpt : ∀ j ∈ J, log (RG * (q * X + Q * I j)) ≤ c0 + I j / s := by
    intro j hj
    have h := azModel_log_le (mul_pos hRG (hpos j hj)) hb
    have e : RG * (q * X + Q * I j) / (RG * (Q * s)) = q * X / (Q * s) + I j / s := by
      rw [mul_div_mul_left _ _ hRG.ne']
      field_simp
    rw [e] at h
    linarith
  have hc : IntegrableOn (fun _ : ℝ => c0) J := integrableOn_const hJfin
  have hint2 : IntegrableOn (fun j => c0 + I j / s) J := hc.add (hI.div_const s)
  have hmono := setIntegral_mono_on hlog hint2 hJ hpt
  have hcalc : ∫ j in J, (c0 + I j / s) = n * c0 + (∫ j in J, I j) / s := by
    rw [integral_add hc (hI.div_const s), setIntegral_const,
      integral_div, smul_eq_mul]
  rw [hcalc] at hmono
  have ha' := mul_pos hRB (mul_pos hq hX)
  have hb' := mul_pos hRB (mul_pos hq hXs)
  have h2 := mul_le_mul_of_nonneg_left (azModel_log_le ha' hb') (by linarith : (0 : ℝ) ≤ 1 - n)
  have hw := azModel_weights_identity (X := X) (T := ∫ j in J, I j) hq hqQ hn1 hs
  have hle : (X + ∫ j in J, I j) / s ≤ 1 := (div_le_one hs).2 hbud
  have e2 : RB * (q * X) / (RB * (q * azModel_Xstar q Q n s)) =
      q * X / (q * azModel_Xstar q Q n s) := mul_div_mul_left _ _ hRB.ne'
  have e3 : n * (q * X / (Q * s)) + (∫ j in J, I j) / s =
      (n * (q * X) + Q * ∫ j in J, I j) / (Q * s) := by
    field_simp
  unfold azModel_portfolioMax
  rw [e2] at h2
  nlinarith

/-- Acemoglu, Exercise 17.23, MS p. 694 (with the "almost everywhere" qualifier of footnote 4,
MS p. 675): any optimal portfolio over functions is balanced, `I(j) = I*(n)` for almost every
`j ∈ J`, with safe investment `X = X*`. -/
theorem exercise_17_23_balanced {q Q RG RB s X : ℝ} {J : Set ℝ} {I : ℝ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hRG : 0 < RG) (hRB : 0 < RB) (hJ : MeasurableSet J)
    (hn0 : 0 < volume.real J) (hn1 : volume.real J < 1) (hs : 0 < s) (hX : 0 < X)
    (hpos : ∀ j ∈ J, 0 < q * X + Q * I j) (hI : IntegrableOn I J)
    (hlog : IntegrableOn (fun j => log (RG * (q * X + Q * I j))) J)
    (hbud : X + ∫ j in J, I j ≤ s)
    (hopt : azModel_portfolioMax q Q RG RB (volume.real J) s ≤
      (∫ j in J, log (RG * (q * X + Q * I j))) + (1 - volume.real J) * log (RB * (q * X))) :
    X = azModel_Xstar q Q (volume.real J) s ∧
      ∀ᵐ j ∂(volume.restrict J), I j = azModel_Istar q Q (volume.real J) s := by
  set n := volume.real J with hn
  have hQ : 0 < Q := by linarith
  have hJfin : volume J ≠ ⊤ := by
    intro h
    rw [hn, Measure.real, h] at hn0
    simp at hn0
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have hb := mul_pos hRG (mul_pos hQ hs)
  set c0 := log (RG * (Q * s)) + q * X / (Q * s) - 1 with hc0
  set g : ℝ → ℝ := fun j => c0 + I j / s - log (RG * (q * X + Q * I j)) with hg
  have hpt : ∀ j ∈ J, 0 ≤ g j := by
    intro j hj
    have h := azModel_log_le (mul_pos hRG (hpos j hj)) hb
    have e : RG * (q * X + Q * I j) / (RG * (Q * s)) = q * X / (Q * s) + I j / s := by
      rw [mul_div_mul_left _ _ hRG.ne']
      field_simp
    rw [e] at h
    simp only [hg]
    linarith
  have hc : IntegrableOn (fun _ : ℝ => c0) J := integrableOn_const hJfin
  have hint2 : IntegrableOn (fun j => c0 + I j / s) J := hc.add (hI.div_const s)
  have hgint : IntegrableOn g J := hint2.sub hlog
  have hcalc : ∫ j in J, g j = n * c0 + (∫ j in J, I j) / s -
      ∫ j in J, log (RG * (q * X + Q * I j)) := by
    simp only [hg]
    rw [integral_sub hint2 hlog, integral_add hc (hI.div_const s),
      setIntegral_const, integral_div, smul_eq_mul]
  have hg0 : 0 ≤ ∫ j in J, g j := setIntegral_nonneg hJ hpt
  have ha' := mul_pos hRB (mul_pos hq hX)
  have hb' := mul_pos hRB (mul_pos hq hXs)
  have h2 := mul_le_mul_of_nonneg_left (azModel_log_le ha' hb') (by linarith : (0 : ℝ) ≤ 1 - n)
  have hw := azModel_weights_identity (X := X) (T := ∫ j in J, I j) hq hqQ hn1 hs
  have hle : (X + ∫ j in J, I j) / s ≤ 1 := (div_le_one hs).2 hbud
  have e2 : RB * (q * X) / (RB * (q * azModel_Xstar q Q n s)) =
      q * X / (q * azModel_Xstar q Q n s) := mul_div_mul_left _ _ hRB.ne'
  have e3 : n * (q * X / (Q * s)) + (∫ j in J, I j) / s =
      (n * (q * X) + Q * ∫ j in J, I j) / (Q * s) := by
    field_simp
  unfold azModel_portfolioMax at hopt
  rw [e2] at h2
  have hB : RB * (q * X) = RB * (q * azModel_Xstar q Q n s) := by
    by_contra hne
    have h2s := mul_lt_mul_of_pos_left (azModel_log_lt ha' hb' hne) (by linarith : (0 : ℝ) < 1 - n)
    rw [e2] at h2s
    nlinarith
  have hXeq : X = azModel_Xstar q Q n s := by
    have := mul_left_cancel₀ hRB.ne' hB
    exact mul_left_cancel₀ hq.ne' this
  refine ⟨hXeq, ?_⟩
  have hgz : ∫ j in J, g j = 0 := by nlinarith
  have hae : g =ᵐ[volume.restrict J] 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict J] g := by
      filter_upwards [ae_restrict_mem hJ] with j hj using hpt j hj
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hgint).1 hgz
  filter_upwards [hae, ae_restrict_mem hJ] with j hj hjJ
  have hgj : g j = 0 := hj
  simp only [hg] at hgj
  have hGeq : RG * (q * X + Q * I j) = RG * (Q * s) := by
    by_contra hne
    have h := azModel_log_lt (mul_pos hRG (hpos j hjJ)) hb hne
    have e : RG * (q * X + Q * I j) / (RG * (Q * s)) = q * X / (Q * s) + I j / s := by
      rw [mul_div_mul_left _ _ hRG.ne']
      field_simp
    rw [e] at h
    linarith
  have h3 := mul_left_cancel₀ hRG.ne' hGeq
  have h4 := azModel_portfolio_goodCapital (s := s) hq hqQ hn1.le
  rw [hXeq] at h3
  have : Q * I j = Q * azModel_Istar q Q n s := by linarith
  exact mul_left_cancel₀ hQ.ne' this

/-! ## Savings (17.45) and the whole household problem -/

/-- Acemoglu, equation (17.45), MS p. 677: with log utility the young save `s* = β w / (1 + β)`
whatever the (log-linear in `s`) value `log s + C` of second-period portfolio returns. -/
theorem equation_17_45 {β w s C : ℝ} (hβ : 0 < β) (hs0 : 0 < s) (hsw : s < w) :
    log (w - s) + β * (log s + C) ≤
      log (w - β / (1 + β) * w) + β * (log (β / (1 + β) * w) + C) := by
  have hw : 0 < w := by linarith
  have h1 : 0 < w - s := by linarith
  have e : w - β / (1 + β) * w = w / (1 + β) := by field_simp; ring
  rw [e]
  have hb1 : 0 < w / (1 + β) := by positivity
  have hb2 : 0 < β / (1 + β) * w := by positivity
  have k1 := azModel_log_le h1 hb1
  have k2 := mul_le_mul_of_nonneg_left (azModel_log_le hs0 hb2) hβ.le
  have e1 : (w - s) / (w / (1 + β)) + β * (s / (β / (1 + β) * w)) = 1 + β := by
    field_simp
    ring
  nlinarith

/-- Acemoglu, equation (17.45), uniqueness: any saving level doing as well as `s*` equals it. -/
theorem equation_17_45_unique {β w s C : ℝ} (hβ : 0 < β) (hs0 : 0 < s) (hsw : s < w)
    (hopt : log (w - β / (1 + β) * w) + β * (log (β / (1 + β) * w) + C) ≤
      log (w - s) + β * (log s + C)) :
    s = β / (1 + β) * w := by
  have hw : 0 < w := by linarith
  have h1 : 0 < w - s := by linarith
  have e : w - β / (1 + β) * w = w / (1 + β) := by field_simp; ring
  rw [e] at hopt
  have hb1 : 0 < w / (1 + β) := by positivity
  have hb2 : 0 < β / (1 + β) * w := by positivity
  have k1 := azModel_log_le h1 hb1
  have e1 : (w - s) / (w / (1 + β)) + β * (s / (β / (1 + β) * w)) = 1 + β := by
    field_simp
    ring
  by_contra hne
  have k2 := mul_lt_mul_of_pos_left (azModel_log_lt hs0 hb2 hne) hβ
  nlinarith

/-- The optimal portfolio value is `log s` plus a constant: `V(s) = log s + V(1)` (`n < 1`). -/
theorem azModel_portfolioMax_scale {q Q RG RB n s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hRG : 0 < RG) (hRB : 0 < RB) (hn1 : n < 1) (hs : 0 < s) :
    azModel_portfolioMax q Q RG RB n s = log s + azModel_portfolioMax q Q RG RB n 1 := by
  have hQ : 0 < Q := by linarith
  have hX1 := azModel_Xstar_pos hq hqQ hn1 one_pos
  have eX : azModel_Xstar q Q n s = azModel_Xstar q Q n 1 * s := by
    unfold azModel_Xstar; ring
  unfold azModel_portfolioMax
  rw [eX, mul_one, show RG * (Q * s) = RG * Q * s by ring,
    show RB * (q * (azModel_Xstar q Q n 1 * s)) = RB * (q * azModel_Xstar q Q n 1) * s by ring,
    Real.log_mul (by positivity) hs.ne', Real.log_mul (by positivity) hs.ne']
  ring

/-- Acemoglu, problem (17.40)–(17.44) in the reduced form (17.46)–(17.47), MS pp. 675–678: the
plan `s* = β w / (1 + β)` (17.45) with the portfolio (17.48)–(17.49) maximises
`log c + β · [expected log second-period consumption]` over all feasible plans
(`c + s ≤ w`, `X + n I ≤ s`), for `0 ≤ n < 1`. -/
theorem azModel_household_optimum {β w q Q RG RB n c s X I : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hqQ : q < Q) (hRG : 0 < RG) (hRB : 0 < RB) (hn0 : 0 ≤ n) (hn1 : n < 1) (hc : 0 < c)
    (hs : 0 < s) (hcs : c + s ≤ w) (hX : 0 < X) (hG : 0 < q * X + Q * I)
    (hbud : X + n * I ≤ s) :
    log c + β * azModel_portfolioValue q Q RG RB n X I ≤
      log (w - β / (1 + β) * w) + β * azModel_portfolioMax q Q RG RB n (β / (1 + β) * w) := by
  have hw : 0 < w := by linarith
  have hsw : s < w := by linarith
  have h1 := equation_17_48 hq hqQ hRG hRB hn0 hn1 hs hX hG hbud
  rw [azModel_portfolioMax_scale hq hqQ hRG hRB hn1 hs] at h1
  have h2 := equation_17_45 (C := azModel_portfolioMax q Q RG RB n 1) hβ hs hsw
  have h3 : log c ≤ log (w - s) := Real.log_le_log hc (by linarith)
  rw [azModel_portfolioMax_scale hq hqQ hRG hRB hn1 (by positivity)]
  nlinarith

/-! ## The open set: Exercise 17.24 -/

/-- The free-entry conditions on an open set `J` when households invest `Ibar` in each open
sector (MS p. 676): every open sector meets its minimum size, and any shut sector `j ∈ [0, 1]`
would raise less than `M(j)` if it were offered. -/
def azModel_IsFreeEntryOpenSet (M : ℝ → ℝ) (J : Set ℝ) (Ibar : ℝ) : Prop :=
  J ⊆ Icc 0 1 ∧ (∀ j ∈ J, M j ≤ Ibar) ∧ ∀ j ∈ Icc (0 : ℝ) 1, j ∉ J → Ibar < M j

/-- Acemoglu, Exercise 17.24, MS p. 694: with nondecreasing minimum sizes, if sector `j*` is
open then so is every sector `j ≤ j*`. -/
theorem exercise_17_24 {M : ℝ → ℝ} {J : Set ℝ} {Ibar jstar j : ℝ} (hM : Monotone M)
    (h : azModel_IsFreeEntryOpenSet M J Ibar) (hjs : jstar ∈ J) (hj0 : 0 ≤ j)
    (hj : j ≤ jstar) : j ∈ J := by
  by_contra hjJ
  have h1 := h.2.2 j ⟨hj0, le_trans hj (h.1 hjs).2⟩ hjJ
  have h2 := h.2.1 jstar hjs
  have h3 := hM hj
  linarith

/-- The free-entry open set is the set of sectors whose minimum size the balanced investment
covers. -/
theorem azModel_freeEntry_openSet_eq {M : ℝ → ℝ} {J : Set ℝ} {Ibar : ℝ}
    (h : azModel_IsFreeEntryOpenSet M J Ibar) : J = {j ∈ Icc (0 : ℝ) 1 | M j ≤ Ibar} := by
  ext j
  constructor
  · intro hj
    exact ⟨h.1 hj, h.2.1 j hj⟩
  · rintro ⟨hj, hjM⟩
    by_contra hjJ
    have := h.2.2 j hj hjJ
    linarith

theorem azModel_M_mono {D γ : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) : Monotone (azModel_M D γ) := by
  intro a b hab
  unfold azModel_M
  have : 0 ≤ D / (1 - γ) := div_nonneg hD (by linarith)
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith) this)

theorem azModel_M_of_ge {D γ n : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) (hn : γ ≤ n) :
    azModel_M D γ n = D / (1 - γ) * (n - γ) := by
  unfold azModel_M
  have : 0 ≤ D / (1 - γ) := div_nonneg hD (by linarith)
  exact max_eq_right (mul_nonneg this (by linarith))

theorem azModel_M_of_le {D γ n : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) (hn : n ≤ γ) :
    azModel_M D γ n = 0 := by
  unfold azModel_M
  have : 0 ≤ D / (1 - γ) := div_nonneg hD (by linarith)
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos this (by linarith))

theorem azModel_M_one {D γ : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) : azModel_M D γ 1 = D := by
  rw [azModel_M_of_ge hD hγ1 hγ1.le]
  field_simp [show (1 - γ) ≠ 0 by linarith]

theorem azModel_M_strict {D γ a b : ℝ} (hD : 0 < D) (hγ1 : γ < 1) (ha : γ ≤ a) (hab : a < b) :
    azModel_M D γ a < azModel_M D γ b := by
  rw [azModel_M_of_ge hD.le hγ1 ha, azModel_M_of_ge hD.le hγ1 (ha.trans hab.le)]
  have : 0 < D / (1 - γ) := div_pos hD (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) this

theorem azModel_M_nonneg (D γ j : ℝ) : 0 ≤ azModel_M D γ j := le_max_left _ _

/-- Just above a sector whose minimum size is strictly covered, there is a further sector whose
minimum size is still covered (continuity of (17.36)). -/
theorem azModel_exists_above {D γ n I : ℝ} (hD : 0 < D) (hγ1 : γ < 1) (hn : γ ≤ n)
    (hn1 : n < 1) (hlt : azModel_M D γ n < I) :
    ∃ j, n < j ∧ j ≤ 1 ∧ azModel_M D γ j ≤ I := by
  set δ := min (1 - n) ((1 - γ) * (I - azModel_M D γ n) / D) with hδ
  have h1γ : 0 < 1 - γ := by linarith
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos h1γ (by linarith)) hD)
  refine ⟨n + δ, by linarith, by linarith [min_le_left (1 - n) ((1 - γ) *
    (I - azModel_M D γ n) / D)], ?_⟩
  have hI0 : 0 ≤ I := (azModel_M_nonneg D γ n).trans hlt.le
  rw [azModel_M_of_ge hD.le hγ1 (by linarith)]
  have hMn := azModel_M_of_ge hD.le hγ1 hn
  have hδle : δ ≤ (1 - γ) * (I - azModel_M D γ n) / D := min_le_right _ _
  have : D / (1 - γ) * δ ≤ I - azModel_M D γ n := by
    calc D / (1 - γ) * δ ≤ D / (1 - γ) * ((1 - γ) * (I - azModel_M D γ n) / D) :=
          mul_le_mul_of_nonneg_left hδle (div_nonneg hD.le h1γ.le)
      _ = I - azModel_M D γ n := by field_simp
  rw [hMn] at this
  nlinarith

/-! ## Static equilibrium and Proposition 17.8 -/

/-- Acemoglu, static equilibrium (MS p. 676) in reduced form: the open set is `[0, n]` (Exercise
17.24), households hold the balanced portfolio `I*(n)` of (17.49), and the free-entry conditions
hold for the minimum sizes (17.36). -/
def azModel_IsStaticEqm (q Q D γ s n : ℝ) : Prop :=
  n ∈ Icc (0 : ℝ) 1 ∧ azModel_IsFreeEntryOpenSet (azModel_M D γ) (Icc 0 n) (azModel_Istar q Q n s)

/-- The excess-supply function of Figure 17.2 cleared of denominators:
`h(n) = D (n − γ)(Q − q n) − (1 − γ)(Q − q) s`. -/
noncomputable def azModel_h (q Q D γ s n : ℝ) : ℝ :=
  D * (n - γ) * (Q - q * n) - (1 - γ) * (Q - q) * s

/-- `M(n) − I*(n) = h(n) / ((1 − γ)(Q − q n))` on `[γ, 1]`. -/
theorem azModel_M_sub_Istar {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hD : 0 < D)
    (hγ1 : γ < 1) (hn : γ ≤ n) (hn1 : n ≤ 1) :
    azModel_M D γ n - azModel_Istar q Q n s =
      azModel_h q Q D γ s n / ((1 - γ) * (Q - q * n)) := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  have h1γ : (1 - γ) ≠ 0 := by linarith
  rw [azModel_M_of_ge hD.le hγ1 hn]
  unfold azModel_Istar azModel_h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div _ _ h1γ hd]
  ring

/-- Characterisation of the static equilibria (no condition on `Q` versus `(2 − γ) q`): either
all sectors are open, which requires `s ≥ D`, or `n ∈ [γ, 1)` solves `M(n) = I*(n)`. -/
theorem azModel_isStaticEqm_iff {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s) :
    azModel_IsStaticEqm q Q D γ s n ↔
      (n = 1 ∧ D ≤ s) ∨ (γ ≤ n ∧ n < 1 ∧ azModel_M D γ n = azModel_Istar q Q n s) := by
  constructor
  · rintro ⟨⟨hn0, hn1⟩, _, hle, hgt⟩
    rcases hn1.lt_or_eq with hn1 | hn1
    · right
      have hIpos := azModel_Istar_pos (n := n) hq hqQ hn1.le hs
      have hγn : γ ≤ n := by
        by_contra hlt
        push Not at hlt
        have := hgt γ ⟨hγ0, hγ1.le⟩ (fun h => by linarith [h.2])
        rw [azModel_M_of_le hD.le hγ1 le_rfl] at this
        linarith
      refine ⟨hγn, hn1, le_antisymm (hle n ⟨hn0, le_rfl⟩) ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hnj, hj1, hjM⟩ := azModel_exists_above hD hγ1 hγn hn1 hlt
      have := hgt j ⟨by linarith, hj1⟩ (fun h => by linarith [h.2])
      linarith
    · left
      refine ⟨hn1, ?_⟩
      have := hle 1 ⟨zero_le_one, hn1.ge⟩
      subst hn1
      rw [azModel_M_one hD.le hγ1] at this
      unfold azModel_Istar at this
      rwa [mul_one, div_self (by linarith : Q - q ≠ 0), one_mul] at this
  · rintro (⟨rfl, hDs⟩ | ⟨hγn, hn1, hMI⟩)
    · refine ⟨⟨zero_le_one, le_rfl⟩, fun _ h => h, fun j hj => ?_, fun j hj hjn => absurd hj hjn⟩
      have h1 := azModel_M_mono hD.le hγ1 hj.2
      rw [azModel_M_one hD.le hγ1] at h1
      unfold azModel_Istar
      rw [mul_one, div_self (by linarith : Q - q ≠ 0), one_mul]
      linarith
    · refine ⟨⟨hγ0.trans hγn, hn1.le⟩, fun j hj => ⟨hj.1, hj.2.trans hn1.le⟩,
        fun j hj => ?_, fun j hj hjn => ?_⟩
      · rw [← hMI]
        exact azModel_M_mono hD.le hγ1 hj.2
      · have hnj : n < j := by
          by_contra h
          push Not at h
          exact hjn ⟨hj.1, h⟩
        rw [← hMI]
        exact azModel_M_strict hD hγ1 hγn hnj

/-- Under `Q ≥ (2 − γ) q`, `h` is strictly increasing on `[γ, 1]` (the demand curve `I*(n)` of
Figure 17.2 crosses `M(n)` at most once). -/
theorem azModel_h_strict {q Q D γ s a b : ℝ} (hq : 0 < q) (hD : 0 < D)
    (hQ : (2 - γ) * q ≤ Q) (hab : a < b) (hb1 : b ≤ 1) :
    azModel_h q Q D γ s a < azModel_h q Q D γ s b := by
  have e : azModel_h q Q D γ s b - azModel_h q Q D γ s a =
      D * (b - a) * (Q + q * γ - q * (a + b)) := by unfold azModel_h; ring
  have h1 : 0 < Q + q * γ - q * (a + b) := by nlinarith
  have h2 : 0 < D * (b - a) * (Q + q * γ - q * (a + b)) :=
    mul_pos (mul_pos hD (by linarith)) h1
  linarith

theorem azModel_h_one {q Q D γ s : ℝ} :
    azModel_h q Q D γ s 1 = (1 - γ) * (Q - q) * (D - s) := by
  unfold azModel_h; ring

/-- The smaller root of the quadratic `q n² − (Q + q γ) n + (D⁻¹ (Q − q)(1 − γ) s + γ Q) = 0`,
the right-hand side of (17.50) with `s = Γ K^α`. -/
noncomputable def azModel_nStarFormula (q Q D γ s : ℝ) : ℝ :=
  ((Q + q * γ) - √((Q + q * γ) ^ 2 - 4 * q * (D⁻¹ * (Q - q) * (1 - γ) * s + γ * Q))) / (2 * q)

/-- Acemoglu, (17.50), MS p. 679: the equilibrium measure of open sectors as a function of
savings `s = Γ K^α`: the formula when `s < D`, and `1` otherwise. -/
noncomputable def azModel_nStar (q Q D γ s : ℝ) : ℝ :=
  if s < D then azModel_nStarFormula q Q D γ s else 1

/-- For `0 < s < D` the formula (17.50) is a root of `h` lying in `(γ, 1)`. -/
theorem azModel_nStarFormula_root {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s) (hsD : s < D) :
    γ < azModel_nStarFormula q Q D γ s ∧ azModel_nStarFormula q Q D γ s < 1 ∧
      azModel_h q Q D γ s (azModel_nStarFormula q Q D γ s) = 0 := by
  set b := Q + q * γ with hb
  set c := D⁻¹ * (Q - q) * (1 - γ) * s + γ * Q with hc
  set disc := b ^ 2 - 4 * q * c with hdisc
  have hsD' : D⁻¹ * s < 1 := by rw [inv_mul_lt_iff₀ hD]; linarith
  have hQq : 0 < Q - q := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hDs : 0 < D⁻¹ * s := by positivity
  have hcb : c < b - q := by
    have : D⁻¹ * (Q - q) * (1 - γ) * s = (D⁻¹ * s) * ((Q - q) * (1 - γ)) := by ring
    nlinarith [mul_pos hQq h1γ]
  have hcγ : γ * Q < c := by
    have : 0 < D⁻¹ * (Q - q) * (1 - γ) * s := by positivity
    linarith
  have hdisc_gt : (b - 2 * q) ^ 2 < disc := by nlinarith
  have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg _) hdisc_gt
  set S := √disc with hS
  have hS2 : S ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hf : azModel_nStarFormula q Q D γ s = (b - S) / (2 * q) := rfl
  rw [hf]
  have h2q : 0 < 2 * q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h2q]
    have hpos : 0 < Q - q * γ := by nlinarith
    have : S < Q - q * γ := by
      rw [hS, Real.sqrt_lt' hpos]
      nlinarith
    nlinarith
  · rw [div_lt_one h2q]
    have : b - 2 * q < S := by
      rcases lt_or_ge (b - 2 * q) 0 with h | h
      · linarith
      · rw [hS, Real.lt_sqrt h]
        exact hdisc_gt
    linarith
  · have hr : 4 * q * (q * ((b - S) / (2 * q)) ^ 2 - b * ((b - S) / (2 * q)) + c) =
        S ^ 2 - (b ^ 2 - 4 * q * c) := by
      field_simp
      ring
    rw [hS2, hdisc, sub_self] at hr
    have hr' : q * ((b - S) / (2 * q)) ^ 2 - b * ((b - S) / (2 * q)) + c = 0 := by
      have h4q : (4 * q) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hr).resolve_left h4q
    have hDD : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    unfold azModel_h
    linear_combination (-D) * hr' + ((Q - q) * (1 - γ) * s) * hDD

/-- At `s = D` the formula (17.50) equals `1` (under `Q ≥ (2 − γ) q`), so (17.50) may be used on
the closed range `K ≤ D^{1/α} Γ^{−1/α}` as printed. -/
theorem azModel_nStarFormula_at_D {q Q D γ : ℝ} (hq : 0 < q) (hD : 0 < D)
    (hQ : (2 - γ) * q ≤ Q) : azModel_nStarFormula q Q D γ D = 1 := by
  unfold azModel_nStarFormula
  have hDD : D⁻¹ * (Q - q) * (1 - γ) * D = (Q - q) * (1 - γ) := by
    field_simp
  rw [hDD]
  have e : (Q + q * γ) ^ 2 - 4 * q * ((Q - q) * (1 - γ) + γ * Q) = (Q + q * γ - 2 * q) ^ 2 := by
    ring
  rw [e, Real.sqrt_sq (by nlinarith)]
  field_simp
  ring

theorem azModel_nStar_ge {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s) :
    γ < azModel_nStar q Q D γ s ∧ azModel_nStar q Q D γ s ≤ 1 := by
  unfold azModel_nStar
  split_ifs with hsD
  · obtain ⟨h1, h2, _⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    exact ⟨h1, h2.le⟩
  · exact ⟨hγ1, le_rfl⟩

/-- `n* = 1` exactly when savings cover the largest minimum size, `s ≥ D`. -/
theorem azModel_nStar_eq_one_iff {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hs : 0 < s) : azModel_nStar q Q D γ s = 1 ↔ D ≤ s := by
  unfold azModel_nStar
  split_ifs with hsD
  · obtain ⟨_, h2, _⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    constructor
    · intro h; linarith
    · intro h; linarith
  · exact ⟨fun _ => not_lt.1 hsD, fun _ => rfl⟩

/-- Acemoglu, Proposition 17.8, MS p. 679: if `Q ≥ (2 − γ) q`, then for given savings
`s = Γ K^α > 0` there is a unique static equilibrium, with open set `[0, n*]` and `n*` given by
(17.50) (`azModel_nStar`). -/
theorem proposition_17_8 {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) :
    azModel_IsStaticEqm q Q D γ s n ↔ n = azModel_nStar q Q D γ s := by
  rw [azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hs]
  unfold azModel_nStar
  split_ifs with hsD
  · obtain ⟨hr1, hr2, hr3⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    set r := azModel_nStarFormula q Q D γ s
    constructor
    · rintro (⟨_, hDs⟩ | ⟨hγn, hn1, hMI⟩)
      · linarith
      · have hh : azModel_h q Q D γ s n = 0 := by
          have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1.le
          rw [hMI, sub_self] at this
          have hden : 0 < (1 - γ) * (Q - q * n) :=
            mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1.le)
          exact (div_eq_zero_iff.1 this.symm).resolve_right hden.ne'
        rcases lt_trichotomy n r with h | h | h
        · have := azModel_h_strict (s := s) hq hD hQ h hr2.le
          linarith
        · exact h
        · have := azModel_h_strict (s := s) hq hD hQ h hn1.le
          linarith
    · rintro rfl
      right
      refine ⟨hr1.le, hr2, ?_⟩
      have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hr1.le hr2.le
      rw [hr3, zero_div] at this
      linarith
  · push Not at hsD
    constructor
    · rintro (⟨h1, _⟩ | ⟨hγn, hn1, hMI⟩)
      · exact h1
      · exfalso
        have hh : azModel_h q Q D γ s n = 0 := by
          have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1.le
          rw [hMI, sub_self] at this
          have hden : 0 < (1 - γ) * (Q - q * n) :=
            mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1.le)
          exact (div_eq_zero_iff.1 this.symm).resolve_right hden.ne'
        have h1 := azModel_h_strict (s := s) hq hD hQ hn1 le_rfl
        rw [azModel_h_one] at h1
        have : (1 - γ) * (Q - q) * (D - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
    · rintro rfl
      exact Or.inl ⟨rfl, hsD⟩

/-- Acemoglu, Exercise 17.25, MS p. 694: `Q ≥ (2 − γ) q` is sufficient for the curves (17.36)
and (17.49) of Figure 17.2 to determine a unique equilibrium. -/
theorem exercise_17_25 {q Q D γ s n n' : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (h : azModel_IsStaticEqm q Q D γ s n) (h' : azModel_IsStaticEqm q Q D γ s n') : n = n' := by
  rw [proposition_17_8 hq hqQ hγ0 hγ1 hD hQ hs] at h h'
  rw [h, h']

/-- Without `Q ≥ (2 − γ) q` the static equilibrium need not be unique: at `s = D` both `n = 1`
and `n = Q / q − 1 + γ < 1` are equilibria (MS pp. 678–679, multiple equilibria). -/
theorem azModel_multiple_eqm_at_D {q Q D γ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : Q < (2 - γ) * q) :
    azModel_IsStaticEqm q Q D γ D 1 ∧ azModel_IsStaticEqm q Q D γ D (Q / q - 1 + γ) ∧
      Q / q - 1 + γ < 1 := by
  have hn1 : Q / q - 1 + γ < 1 := by
    have : Q / q < 2 - γ := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hγn : γ ≤ Q / q - 1 + γ := by
    have : 1 ≤ Q / q := by rw [le_div_iff₀ hq]; linarith
    linarith
  refine ⟨(azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hD).2 (Or.inl ⟨rfl, le_rfl⟩),
    (azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hD).2 (Or.inr ⟨hγn, hn1, ?_⟩), hn1⟩
  have := azModel_M_sub_Istar (s := D) hq hqQ hD hγ1 hγn hn1.le
  have hh : azModel_h q Q D γ D (Q / q - 1 + γ) = 0 := by
    unfold azModel_h
    field_simp
    ring
  rw [hh, zero_div] at this
  linarith

/-- Uniqueness of the static equilibrium for every level of savings holds exactly when
`Q ≥ (2 − γ) q` (the book's sufficient condition, MS p. 678, is also necessary). -/
theorem azModel_unique_iff {q Q D γ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) :
    (∀ s, 0 < s → ∀ n n', azModel_IsStaticEqm q Q D γ s n → azModel_IsStaticEqm q Q D γ s n' →
      n = n') ↔ (2 - γ) * q ≤ Q := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2, h3⟩ := azModel_multiple_eqm_at_D hq hqQ hγ0 hγ1 hD hlt
    have := h D hD _ _ h1 h2
    linarith
  · intro hQ s hs n n' h h'
    exact exercise_17_25 hq hqQ hγ0 hγ1 hD hQ hs h h'

/-- Acemoglu, Exercise 17.26, MS p. 694, part (i): if fewer sectors than `n*` are open, some
shut sector would meet its minimum size if offered (a profitable deviation for an
intermediary). -/
theorem exercise_17_26_i {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (hn : n < azModel_nStar q Q D γ s) :
    ∃ j, n < j ∧ j ≤ 1 ∧ azModel_M D γ j ≤ azModel_Istar q Q n s := by
  obtain ⟨_, hle1⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
  have hn1 : n < 1 := lt_of_lt_of_le hn hle1
  have hIpos := azModel_Istar_pos (n := n) hq hqQ hn1.le hs
  rcases lt_or_ge n γ with hγn | hγn
  · refine ⟨γ, hγn, hγ1.le, ?_⟩
    rw [azModel_M_of_le hD.le hγ1 le_rfl]
    exact hIpos.le
  · apply azModel_exists_above hD hγ1 hγn hn1
    have hneg : azModel_h q Q D γ s n < 0 := by
      unfold azModel_nStar at hn
      split_ifs at hn with hsD
      · obtain ⟨_, hr2, hr3⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
        have := azModel_h_strict (s := s) hq hD hQ hn hr2.le
        linarith
      · push Not at hsD
        have h1 := azModel_h_strict (s := s) hq hD hQ hn le_rfl
        rw [azModel_h_one] at h1
        have : (1 - γ) * (Q - q) * (D - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
    have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1.le
    have hden : 0 < (1 - γ) * (Q - q * n) :=
      mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1.le)
    have : azModel_h q Q D γ s n / ((1 - γ) * (Q - q * n)) < 0 := div_neg_of_neg_of_pos hneg hden
    linarith

/-- Acemoglu, Exercise 17.26, MS p. 694, part (ii): if more sectors than `n*` were open, the
marginal open sector could not meet its minimum size (feasibility fails). -/
theorem exercise_17_26_ii {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hn1 : n ≤ 1)
    (hn : azModel_nStar q Q D γ s < n) :
    azModel_Istar q Q n s < azModel_M D γ n := by
  obtain ⟨hge, _⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
  have hγn : γ ≤ n := by linarith
  unfold azModel_nStar at hn
  split_ifs at hn with hsD
  · obtain ⟨_, _, hr3⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    have hpos := azModel_h_strict (s := s) hq hD hQ hn hn1
    rw [hr3] at hpos
    have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1
    have hden : 0 < (1 - γ) * (Q - q * n) :=
      mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1)
    have : 0 < azModel_h q Q D γ s n / ((1 - γ) * (Q - q * n)) := div_pos hpos hden
    linarith
  · linarith

/-- The threshold of (17.50): `Γ K^α ≤ D ↔ K ≤ D^{1/α} Γ^{−1/α}`. -/
theorem azModel_threshold_iff {Γ D α K : ℝ} (hΓ : 0 < Γ) (hD : 0 < D) (hα : 0 < α)
    (hK : 0 ≤ K) : Γ * K ^ α ≤ D ↔ K ≤ D ^ (1 / α) * Γ ^ (-1 / α) := by
  have e : D ^ (1 / α) * Γ ^ (-1 / α) = (D / Γ) ^ α⁻¹ := by
    rw [Real.div_rpow hD.le hΓ.le, neg_div, Real.rpow_neg hΓ.le, one_div, div_eq_mul_inv]
  rw [e, Real.le_rpow_inv_iff_of_pos hK (div_nonneg hD.le hΓ.le) hα, le_div_iff₀ hΓ, mul_comm]

/-- Acemoglu, equation (17.50), MS p. 679: with `s*(t) = Γ K(t)^α`, `n*[K]` is given by the
quadratic-root formula when `K ≤ D^{1/α} Γ^{−1/α}` and equals `1` when
`K > D^{1/α} Γ^{−1/α}` (under `Q ≥ (2 − γ) q`). -/
theorem equation_17_50 {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q)
    (hΓ : 0 < Γ) (hα : 0 < α) (hK : 0 ≤ K) :
    (K ≤ D ^ (1 / α) * Γ ^ (-1 / α) →
      azModel_nStar q Q D γ (Γ * K ^ α) = azModel_nStarFormula q Q D γ (Γ * K ^ α)) ∧
    (D ^ (1 / α) * Γ ^ (-1 / α) < K → azModel_nStar q Q D γ (Γ * K ^ α) = 1) := by
  constructor
  · intro hle
    rw [← azModel_threshold_iff hΓ hD hα hK] at hle
    unfold azModel_nStar
    split_ifs with hlt
    · rfl
    · have heq : Γ * K ^ α = D := le_antisymm hle (not_lt.1 hlt)
      rw [heq, azModel_nStarFormula_at_D hq hD hQ]
  · intro hlt
    have : ¬ Γ * K ^ α ≤ D := by
      rw [azModel_threshold_iff hΓ hD hα hK]
      exact not_le.2 hlt
    unfold azModel_nStar
    rw [ite_eq_right (fun h => this h.le)]

/-- `n*` is nondecreasing in savings (MS p. 679: "n*[K] is increasing in K"). -/
theorem azModel_nStar_mono {q Q D γ s₁ s₂ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    azModel_nStar q Q D γ s₁ ≤ azModel_nStar q Q D γ s₂ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h12
  obtain ⟨_, hle⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs₁
  by_cases h2 : s₂ < D
  · have h1 : s₁ < D := lt_of_le_of_lt h12 h2
    obtain ⟨_, hr12, hr13⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₁ h1
    obtain ⟨_, hr22, hr23⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₂ h2
    unfold azModel_nStar
    rw [ite_eq_left h1, ite_eq_left h2]
    by_contra hlt
    push Not at hlt
    have := azModel_h_strict (s := s₁) hq hD hQ hlt hr12.le
    have e : azModel_h q Q D γ s₁ (azModel_nStarFormula q Q D γ s₂) =
        azModel_h q Q D γ s₂ (azModel_nStarFormula q Q D γ s₂) + (1 - γ) * (Q - q) * (s₂ - s₁) := by
      unfold azModel_h; ring
    have : 0 ≤ (1 - γ) * (Q - q) * (s₂ - s₁) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · unfold azModel_nStar at hle ⊢
    rw [ite_eq_right h2]
    exact hle

/-- `n*` is strictly increasing in savings below the full-diversification threshold `D`. -/
theorem azModel_nStar_strictMono {q Q D γ s₁ s₂ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs₁ : 0 < s₁) (h12 : s₁ < s₂)
    (h1 : s₁ < D) : azModel_nStar q Q D γ s₁ < azModel_nStar q Q D γ s₂ := by
  have hs₂ : 0 < s₂ := hs₁.trans h12
  obtain ⟨_, hr12, hr13⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₁ h1
  unfold azModel_nStar
  rw [ite_eq_left h1]
  split_ifs with h2
  · obtain ⟨_, hr22, hr23⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₂ h2
    by_contra hle
    push Not at hle
    have e : azModel_h q Q D γ s₁ (azModel_nStarFormula q Q D γ s₂) =
        azModel_h q Q D γ s₂ (azModel_nStarFormula q Q D γ s₂) + (1 - γ) * (Q - q) * (s₂ - s₁) := by
      unfold azModel_h; ring
    have hp : 0 < (1 - γ) * (Q - q) * (s₂ - s₁) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rcases hle.lt_or_eq with hlt | heq
    · have := azModel_h_strict (s := s₁) hq hD hQ hlt hr12.le
      linarith
    · rw [heq] at e hr23
      linarith
  · exact hr12

/-! ## Ranking of multiple equilibria -/

/-- More open sectors raise the household's optimal expected log return (prices normalised,
`R_G = R_B = 1`): the value of (17.46)–(17.47) is strictly increasing in `n ∈ [0, 1]`
(MS p. 679, "safety in numbers"). -/
theorem azModel_portfolioMax_one_strictMono {q Q n n' s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hs : 0 < s) (hn0 : 0 ≤ n) (hnn' : n < n') (hn' : n' ≤ 1) :
    azModel_portfolioMax q Q 1 1 n s < azModel_portfolioMax q Q 1 1 n' s := by
  have hQ : 0 < Q := by linarith
  have hn1 : n < 1 := lt_of_lt_of_le hnn' hn'
  have hn'0 : 0 < n' := lt_of_le_of_lt hn0 hnn'
  set X := azModel_Xstar q Q n s with hXdef
  set I := azModel_Istar q Q n s with hIdef
  have hX := azModel_Xstar_pos hq hqQ hn1 hs
  have hI := azModel_Istar_pos (n := n) hq hqQ hn1.le hs
  have hbud := azModel_portfolio_budget (s := s) hq hqQ hn1.le
  have hqX : 0 < q * X := mul_pos hq hX
  -- the upper bound at `n'` for the feasible portfolio `(X, n I / n')`
  have hG' : 0 < q * X + Q * (n * I / n') := by positivity
  have hbud' : X + n' * (n * I / n') ≤ s := by
    rw [show n' * (n * I / n') = n * I by field_simp]
    linarith
  have hupper : azModel_portfolioValue q Q 1 1 n' X (n * I / n') ≤
      azModel_portfolioMax q Q 1 1 n' s := by
    rcases hn'.lt_or_eq with hlt | heq
    · exact equation_17_48 hq hqQ one_pos one_pos hn'0.le hlt hs hX hG' hbud'
    · subst heq
      exact equation_17_48_full hq hqQ one_pos hX.le hG' (by linarith)
  rw [azModel_portfolioMax_eq hq hqQ hn1.le]
  rcases hn0.lt_or_eq with hnpos | hnz
  · -- strict concavity of `log`
    have hw1 : 0 < n / n' := div_pos hnpos hn'0
    have hw2 : 0 < 1 - n / n' := by rw [sub_pos, div_lt_one hn'0]; exact hnn'
    have hne : q * X + Q * I ≠ q * X := by
      intro h; have : Q * I = 0 := by linarith
      exact (mul_pos hQ hI).ne' this
    have hcc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (by positivity : 0 < q * X + Q * I))
      (Set.mem_Ioi.2 hqX) hne hw1 hw2 (by ring)
    simp only [smul_eq_mul] at hcc
    have hmix : n / n' * (q * X + Q * I) + (1 - n / n') * (q * X) = q * X + Q * (n * I / n') := by
      field_simp
      ring
    rw [hmix] at hcc
    have hval : n * log (q * X + Q * I) + (n' - n) * log (q * X) <
        n' * log (q * X + Q * (n * I / n')) := by
      have := mul_lt_mul_of_pos_left hcc hn'0
      have e : n' * (n / n' * log (q * X + Q * I) + (1 - n / n') * log (q * X)) =
          n * log (q * X + Q * I) + (n' - n) * log (q * X) := by
        field_simp
      linarith
    unfold azModel_portfolioValue at hupper ⊢
    simp only [one_mul] at hupper ⊢
    nlinarith
  · -- `n = 0`: the all-safe portfolio is strictly improvable once some sector opens
    subst hnz
    have hX0 : azModel_Xstar q Q 0 s = s := by
      unfold azModel_Xstar
      simp [hQ.ne']
    unfold azModel_portfolioValue
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    rw [hX0]
    rcases hn'.lt_or_eq with hlt | heq
    · have hbound : azModel_portfolioValue q Q 1 1 n' s 0 ≤ azModel_portfolioMax q Q 1 1 n' s :=
        equation_17_48 hq hqQ one_pos one_pos hn'0.le hlt hs hs (by simpa using mul_pos hq hs)
          (by simp)
      have hv : azModel_portfolioValue q Q 1 1 n' s 0 = log (q * s) := by
        unfold azModel_portfolioValue; simp only [mul_zero, add_zero, one_mul]; ring
      rcases hbound.lt_or_eq with hlt' | heq'
      · linarith
      · exfalso
        have := (equation_17_48_unique hq hqQ one_pos one_pos hn'0 hlt hs hs
          (by simpa using mul_pos hq hs) (by simp) heq'.ge).2
        have hI' := azModel_Istar_pos (n := n') hq hqQ hlt.le hs
        linarith
    · subst heq
      unfold azModel_portfolioMax
      simp only [sub_self, zero_mul, add_zero, one_mul]
      exact Real.log_lt_log (mul_pos hq hs) (mul_lt_mul_of_pos_right hqQ hs)

/-- In equilibrium the old consume their capital income, `c₂ = R K' = α K'^α` (17.39), so
ex ante utility of second-period consumption is `log α + α V(n)`, with `V` the normalised
portfolio value. -/
theorem azModel_eqm_oldUtility_eq {α q Q n s : ℝ} (hα : 0 < α) (hq : 0 < q) (hqQ : q < Q)
    (hs : 0 < s) (hn1 : n ≤ 1) :
    n * log (α * (Q * s) ^ α) + (1 - n) * log (α * (q * azModel_Xstar q Q n s) ^ α) =
      log α + α * azModel_portfolioMax q Q 1 1 n s := by
  have hQ : 0 < Q := by linarith
  unfold azModel_portfolioMax
  simp only [one_mul]
  rw [Real.log_mul hα.ne' (by positivity), Real.log_rpow (by positivity)]
  rcases hn1.lt_or_eq with hlt | heq
  · have hX := azModel_Xstar_pos hq hqQ hlt hs
    rw [Real.log_mul hα.ne' (by positivity), Real.log_rpow (by positivity)]
    ring
  · subst heq
    simp only [sub_self, zero_mul, add_zero, one_mul]

/-- Acemoglu, MS p. 679: when there are multiple equilibria, the one with more active sectors
gives higher ex ante utility (for given savings `s`, equilibrium returns (17.39)). -/
theorem azModel_eqm_oldUtility_strictMono {α q Q n n' s : ℝ} (hα : 0 < α) (hq : 0 < q)
    (hqQ : q < Q) (hs : 0 < s) (hn0 : 0 ≤ n) (hnn' : n < n') (hn' : n' ≤ 1) :
    n * log (α * (Q * s) ^ α) + (1 - n) * log (α * (q * azModel_Xstar q Q n s) ^ α) <
      n' * log (α * (Q * s) ^ α) + (1 - n') * log (α * (q * azModel_Xstar q Q n' s) ^ α) := by
  rw [azModel_eqm_oldUtility_eq hα hq hqQ hs (hnn'.le.trans hn'),
    azModel_eqm_oldUtility_eq hα hq hqQ hs hn']
  have := azModel_portfolioMax_one_strictMono hq hqQ hs hn0 hnn' hn'
  nlinarith

/-! ## Saving rule of Proposition 17.8 (misprint) -/

/-- Acemoglu, Proposition 17.8, MS p. 679, corrected: equilibrium savings are
`s*(t) = β (1 − α) K(t)^α / (1 + β) = Γ K(t)^α`, from (17.45) with the wage
`w = (1 − α) K^α` of (17.38). -/
theorem proposition_17_8_saving (α β K : ℝ) :
    β / (1 + β) * ((1 - α) * K ^ α) = (1 - α) * β / (1 + β) * K ^ α := by ring

/-- Acemoglu, Proposition 17.8, MS p. 679: the printed saving rule `β (1 − α) K(t) / (1 + β)`
(with `K` in place of `K^α`) is not the equilibrium saving rule: at `α = 1/2`, `β = 1`, `K = 4`
the two differ. -/
theorem proposition_17_8_saving_printed_false :
    ¬ ∀ α β K : ℝ, 0 < α → α < 1 → 0 < β → 0 < K →
      β / (1 + β) * ((1 - α) * K ^ α) = β * (1 - α) * K / (1 + β) := by
  intro h
  have h4 := h (1 / 2) 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e] at h4
  norm_num at h4

end AZStatic

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu Ch. 17.6.3: equilibrium dynamics of the Acemoglu–Zilibotti model

Deterministic parts of the equilibrium dynamics (Acemoglu, *Introduction to Modern Economic
Growth*, MS pp. 679–684). Savings are `s = Γ K^α`, `Γ = (1 − α) β / (1 + β)`.

* `azDynamics_good`, `azDynamics_bad`, `azDynamics_next`: the two branches of the Markov process
  (17.51); `equation_17_51` identifies them with `q X* + Q I*` and `q X*`, and
  `azDynamics_bad_lt_good` shows the bad branch lies below the good one.
* `azDynamics_sigmaE`, `equation_17_52_closed`, `equation_17_52_hasDerivAt`, `proposition_17_9`,
  `proposition_17_9_K`: expected TFP (17.52) is strictly increasing in `n`, hence nondecreasing
  in `K` (strictly below full diversification).
* `azDynamics_KQSSG`, `equation_17_53_good`: the good quasi steady state (17.53);
  `equation_17_54`, `equation_17_54_sufficient`: `n*[K^QSSG] = 1` iff
  `D ≤ Γ^{1/(1−α)} Q^{α/(1−α)}`, so (17.54) is sufficient; `azDynamics_Kbar`,
  `azDynamics_Kbar_lt_KQSSG`: the full-diversification threshold `K̄ < K^SS`.
* `azDynamics_good_gt`, `azDynamics_good_lt`, `azDynamics_good_iterate`,
  `azDynamics_good_iterate_tendsto`: without risk the economy converges to `K^SS`.
* `equation_17_55`: the log growth decomposition (17.55).
* `azDynamics_V`, `proposition_17_11_variance`, `proposition_17_11_hasDerivAt`,
  `proposition_17_11_mono`, `proposition_17_11_i`, `proposition_17_11_ii`: the conditional
  variance of TFP and its hump at `n = Q / (2Q − q)` (Proposition 17.11).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology

section AZDynamics

/-- `Γ ≡ (1 − α) β (1 + β)⁻¹` (MS p. 679): the equilibrium saving rate out of `K^α`. -/
noncomputable def azDynamics_Gamma (α β : ℝ) : ℝ := (1 - α) * β / (1 + β)

theorem azDynamics_Gamma_pos {α β : ℝ} (hα1 : α < 1) (hβ : 0 < β) : 0 < azDynamics_Gamma α β := by
  unfold azDynamics_Gamma
  have : 0 < 1 - α := by linarith
  positivity

/-- `n*[K] = n*(Γ K^α)`, the equilibrium measure of open sectors at capital `K` (17.50). -/
noncomputable def azDynamics_nK (q Q D γ Γ α K : ℝ) : ℝ := azModel_nStar q Q D γ (Γ * K ^ α)

/-- The good branch of (17.51): `K(t+1) = Q Γ K(t)^α`. -/
noncomputable def azDynamics_good (Q Γ α K : ℝ) : ℝ := Q * (Γ * K ^ α)

/-- The bad branch of (17.51): `K(t+1) = q (1 − n*) Q Γ K(t)^α / (Q − q n*)`. -/
noncomputable def azDynamics_bad (q Q D γ Γ α K : ℝ) : ℝ :=
  q * (1 - azDynamics_nK q Q D γ Γ α K) / (Q - q * azDynamics_nK q Q D γ Γ α K) *
    (Q * (Γ * K ^ α))

/-- Acemoglu, (17.51), MS p. 680: next period's capital when state `j ∈ [0, 1]` is realised:
good if `j ≤ n*[K]` (an open sector pays off), bad otherwise. -/
noncomputable def azDynamics_next (q Q D γ Γ α K j : ℝ) : ℝ :=
  if j ≤ azDynamics_nK q Q D γ Γ α K then azDynamics_good Q Γ α K
  else azDynamics_bad q Q D γ Γ α K

theorem azDynamics_nK_mem {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) :
    γ < azDynamics_nK q Q D γ Γ α K ∧ azDynamics_nK q Q D γ Γ α K ≤ 1 :=
  azModel_nStar_ge hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos hK α))

/-- Acemoglu, (17.51), MS p. 680: the good branch is `q X* + Q I*` and the bad branch is `q X*`,
for the equilibrium portfolio (17.48)–(17.49) at savings `Γ K^α` and `n = n*[K]`. -/
theorem equation_17_51 {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) :
    azDynamics_good Q Γ α K =
        q * azModel_Xstar q Q (azDynamics_nK q Q D γ Γ α K) (Γ * K ^ α) +
          Q * azModel_Istar q Q (azDynamics_nK q Q D γ Γ α K) (Γ * K ^ α) ∧
      azDynamics_bad q Q D γ Γ α K =
        q * azModel_Xstar q Q (azDynamics_nK q Q D γ Γ α K) (Γ * K ^ α) := by
  obtain ⟨_, hn1⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK
  refine ⟨?_, ?_⟩
  · rw [azModel_portfolio_goodCapital hq hqQ hn1]
    rfl
  · unfold azDynamics_bad azModel_Xstar
    ring

/-- Acemoglu, MS p. 680: the first line of (17.51) is always below the second. -/
theorem azDynamics_bad_lt_good {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) :
    azDynamics_bad q Q D γ Γ α K < azDynamics_good Q Γ α K := by
  obtain ⟨_, hn1⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK
  have hd := azModel_denom_pos hq hqQ hn1
  have hQ : 0 < Q := by linarith
  have hgpos : 0 < Q * (Γ * K ^ α) := by positivity
  unfold azDynamics_bad azDynamics_good
  have : q * (1 - azDynamics_nK q Q D γ Γ α K) / (Q - q * azDynamics_nK q Q D γ Γ α K) < 1 := by
    rw [div_lt_one hd]
    linarith
  nlinarith

theorem azDynamics_good_pos {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hK : 0 < K) :
    0 < azDynamics_good Q Γ α K := by
  unfold azDynamics_good
  have := Real.rpow_pos_of_pos hK α
  positivity

theorem azDynamics_bad_pos {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hΓ : 0 < Γ)
    (hK : 0 < K) (hn : azDynamics_nK q Q D γ Γ α K < 1) : 0 < azDynamics_bad q Q D γ Γ α K := by
  have hd := azModel_denom_pos hq hqQ hn.le
  have hQ : 0 < Q := by linarith
  have h1 : 0 < 1 - azDynamics_nK q Q D γ Γ α K := by linarith
  unfold azDynamics_bad
  have := Real.rpow_pos_of_pos hK α
  have : 0 < q * (1 - azDynamics_nK q Q D γ Γ α K) := mul_pos hq h1
  positivity

/-- `n*[K]` is nondecreasing in `K` (MS p. 679). -/
theorem azDynamics_nK_mono {q Q D γ Γ α K₁ K₂ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α) (hK₁ : 0 < K₁)
    (h12 : K₁ ≤ K₂) : azDynamics_nK q Q D γ Γ α K₁ ≤ azDynamics_nK q Q D γ Γ α K₂ := by
  unfold azDynamics_nK
  apply azModel_nStar_mono hq hqQ hγ1 hD hQ (mul_pos hΓ (Real.rpow_pos_of_pos hK₁ α))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK₁.le h12 hα.le) hΓ.le

/-- `n*[K]` is strictly increasing in `K` while savings are below `D`. -/
theorem azDynamics_nK_strictMono {q Q D γ Γ α K₁ K₂ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α) (hK₁ : 0 < K₁)
    (h12 : K₁ < K₂) (hs : Γ * K₁ ^ α < D) :
    azDynamics_nK q Q D γ Γ α K₁ < azDynamics_nK q Q D γ Γ α K₂ := by
  unfold azDynamics_nK
  apply azModel_nStar_strictMono hq hqQ hγ1 hD hQ (mul_pos hΓ (Real.rpow_pos_of_pos hK₁ α)) _ hs
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK₁.le h12 hα) hΓ

/-! ## Expected TFP (17.52) and Proposition 17.9 -/

/-- Acemoglu, (17.52), MS p. 681: expected TFP when the measure of open sectors is `n`,
`σ^e(n) = (1 − n) q (1 − n) Q / (Q − q n) + n Q`. -/
noncomputable def azDynamics_sigmaE (q Q n : ℝ) : ℝ :=
  (1 - n) * (q * (1 - n) / (Q - q * n) * Q) + n * Q

/-- A closed form of (17.52): `σ^e(n) = Q (Q − q)² / (q (Q − q n)) + Q (2 q − Q) / q`. -/
theorem equation_17_52_closed {q Q n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    azDynamics_sigmaE q Q n = Q * (Q - q) ^ 2 / (q * (Q - q * n)) + Q * (2 * q - Q) / q := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  have hq' := hq.ne'
  have hd2 : Q - n * q ≠ 0 := by rwa [mul_comm]
  unfold azDynamics_sigmaE
  field_simp
  ring

/-- Acemoglu, MS p. 681 ("straightforward differentiation"): `σ^e'(n) = Q (Q − q)² / (Q − q n)²`,
which is positive. -/
theorem equation_17_52_hasDerivAt {q Q n : ℝ} (hd : Q - q * n ≠ 0) :
    HasDerivAt (azDynamics_sigmaE q Q) (Q * (Q - q) ^ 2 / (Q - q * n) ^ 2) n := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) * (q * (1 - x) * Q)) ((-1) * (q * (1 - n) * Q) +
      (1 - n) * (q * (-1) * Q)) n := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    have hb : HasDerivAt (fun x : ℝ => q * (1 - x) * Q) (q * (-1) * Q) n :=
      (ha.const_mul q).mul_const Q
    exact ha.mul hb
  have h2 : HasDerivAt (fun x : ℝ => Q - q * x) (-q) n := by
    simpa using ((hasDerivAt_id n).const_mul q).const_sub Q
  have h3 := h1.div h2 hd
  have h4 : HasDerivAt (fun x : ℝ => x * Q) Q n := by simpa using (hasDerivAt_id n).mul_const Q
  have h5 := h3.add h4
  have e : (fun x => (1 - x) * (q * (1 - x) * Q) / (Q - q * x) + x * Q) =
      azDynamics_sigmaE q Q := by
    funext x
    unfold azDynamics_sigmaE
    ring
  have e2 : (((-1) * (q * (1 - n) * Q) + (1 - n) * (q * (-1) * Q)) * (Q - q * n) -
      (1 - n) * (q * (1 - n) * Q) * (-q)) / (Q - q * n) ^ 2 + Q =
      Q * (Q - q) ^ 2 / (Q - q * n) ^ 2 := by
    field_simp
    ring
  rw [← e2, ← e]
  exact h5

/-- Acemoglu, Proposition 17.9, MS p. 681: expected TFP `σ^e(n)` is strictly increasing in the
measure of open sectors `n ∈ [0, 1]`. -/
theorem proposition_17_9 {q Q : ℝ} (hq : 0 < q) (hqQ : q < Q) :
    StrictMonoOn (azDynamics_sigmaE q Q) (Icc 0 1) := by
  intro a ha b hb hab
  rw [equation_17_52_closed hq hqQ ha.2, equation_17_52_closed hq hqQ hb.2]
  have hda := azModel_denom_pos hq hqQ ha.2
  have hdb := azModel_denom_pos hq hqQ hb.2
  have hQq : 0 < Q * (Q - q) ^ 2 := by
    have : 0 < Q - q := by linarith
    have : 0 < Q := by linarith
    positivity
  have : q * (Q - q * b) < q * (Q - q * a) :=
    mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hab hq]) hq
  have := div_lt_div_of_pos_left hQq (mul_pos hq hdb) this
  linarith

/-- Acemoglu, Proposition 17.9, MS p. 681: expected TFP `σ^e(n*[K])` is nondecreasing in `K`,
and strictly increasing while `Γ K^α < D`. -/
theorem proposition_17_9_K {q Q D γ Γ α K₁ K₂ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hK₁ : 0 < K₁) (h12 : K₁ ≤ K₂) :
    azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₁) ≤
        azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₂) ∧
      (K₁ < K₂ → Γ * K₁ ^ α < D → azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₁) <
        azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₂)) := by
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ h12
  obtain ⟨h1a, h1b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₁
  obtain ⟨h2a, h2b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₂
  have hmem1 : azDynamics_nK q Q D γ Γ α K₁ ∈ Icc (0 : ℝ) 1 := ⟨hγ0.trans h1a.le, h1b⟩
  have hmem2 : azDynamics_nK q Q D γ Γ α K₂ ∈ Icc (0 : ℝ) 1 := ⟨hγ0.trans h2a.le, h2b⟩
  refine ⟨(proposition_17_9 hq hqQ).monotoneOn hmem1 hmem2
    (azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hK₁ h12), fun hlt hs => ?_⟩
  exact proposition_17_9 hq hqQ hmem1 hmem2
    (azDynamics_nK_strictMono hq hqQ hγ1 hD hQ hΓ hα hK₁ hlt hs)

/-! ## Full diversification and the quasi steady states (17.53)–(17.54) -/

/-- Acemoglu, (17.53), MS p. 681: the good quasi steady state `K^QSSG = (Q Γ)^{1/(1−α)}`. -/
noncomputable def azDynamics_KQSSG (Q Γ α : ℝ) : ℝ := (Q * Γ) ^ (1 / (1 - α))

theorem azDynamics_KQSSG_pos {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) :
    0 < azDynamics_KQSSG Q Γ α := Real.rpow_pos_of_pos (mul_pos hQ hΓ) _

theorem azDynamics_KQSSG_rpow {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) :
    azDynamics_KQSSG Q Γ α ^ (1 - α) = Q * Γ := by
  unfold azDynamics_KQSSG
  rw [one_div]
  exact Real.rpow_inv_rpow (mul_pos hQ hΓ).le (by linarith)

/-- `K = K^{1−α} K^α` for `K > 0`. -/
theorem azDynamics_split {K α : ℝ} (hK : 0 < K) : K = K ^ (1 - α) * K ^ α := by
  rw [← Real.rpow_add hK, sub_add_cancel, Real.rpow_one]

/-- Acemoglu, (17.53), MS p. 681: `K^QSSG` is a fixed point of the good branch of (17.51). -/
theorem equation_17_53_good {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) :
    azDynamics_good Q Γ α (azDynamics_KQSSG Q Γ α) = azDynamics_KQSSG Q Γ α := by
  have hK := azDynamics_KQSSG_pos (α := α) hQ hΓ
  unfold azDynamics_good
  conv_rhs => rw [azDynamics_split (α := α) hK, azDynamics_KQSSG_rpow hQ hΓ hα1]
  ring

/-- Savings at the good quasi steady state: `Γ (K^QSSG)^α = Γ^{1/(1−α)} Q^{α/(1−α)}`. -/
theorem azDynamics_savings_KQSSG {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) :
    Γ * azDynamics_KQSSG Q Γ α ^ α = Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  unfold azDynamics_KQSSG
  rw [← Real.rpow_mul (mul_pos hQ hΓ).le, Real.mul_rpow hQ.le hΓ.le,
    show 1 / (1 - α) * α = α / (1 - α) by ring,
    show (1 : ℝ) / (1 - α) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hΓ, Real.rpow_one]
  ring

/-- Acemoglu, (17.54), MS p. 682: the good quasi steady state opens all sectors,
`n*[K^QSSG] = 1`, exactly when `D ≤ Γ^{1/(1−α)} Q^{α/(1−α)}`. -/
theorem equation_17_54 {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1) (hD : 0 < D)
    (hΓ : 0 < Γ) (hα1 : α < 1) :
    azDynamics_nK q Q D γ Γ α (azDynamics_KQSSG Q Γ α) = 1 ↔
      D ≤ Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) := by
  have hQ : 0 < Q := by linarith
  unfold azDynamics_nK
  rw [azModel_nStar_eq_one_iff hq hqQ hγ1 hD
    (mul_pos hΓ (Real.rpow_pos_of_pos (azDynamics_KQSSG_pos hQ hΓ) α)),
    azDynamics_savings_KQSSG hQ hΓ hα1]

/-- Acemoglu, MS p. 682: condition (17.54), `D < Γ^{1/(1−α)} Q^{α/(1−α)}`, is sufficient for
`n*[K^QSSG] = 1`, so that `K^SS = K^QSSG` is a proper steady state. -/
theorem equation_17_54_sufficient {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hα1 : α < 1)
    (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) :
    azDynamics_nK q Q D γ Γ α (azDynamics_KQSSG Q Γ α) = 1 :=
  (equation_17_54 hq hqQ hγ1 hD hΓ hα1).2 h1754.le

/-- The level `K̄` with `n*[K̄] = 1` (MS p. 682): `Γ K̄^α = D`, `K̄ = (D / Γ)^{1/α}`. -/
noncomputable def azDynamics_Kbar (D Γ α : ℝ) : ℝ := (D / Γ) ^ (1 / α)

theorem azDynamics_Kbar_pos {D Γ α : ℝ} (hD : 0 < D) (hΓ : 0 < Γ) : 0 < azDynamics_Kbar D Γ α :=
  Real.rpow_pos_of_pos (div_pos hD hΓ) _

theorem azDynamics_savings_Kbar {D Γ α : ℝ} (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) :
    Γ * azDynamics_Kbar D Γ α ^ α = D := by
  unfold azDynamics_Kbar
  rw [one_div, Real.rpow_inv_rpow (div_pos hD hΓ).le hα.ne']
  field_simp

/-- At `K̄` all sectors open: `n*[K̄] = 1`. -/
theorem azDynamics_nK_Kbar {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) :
    azDynamics_nK q Q D γ Γ α (azDynamics_Kbar D Γ α) = 1 := by
  unfold azDynamics_nK
  rw [azDynamics_savings_Kbar hD hΓ hα, azModel_nStar_eq_one_iff hq hqQ hγ1 hD hD]

/-- Under (17.54), `K̄ < K^SS` (regions III and IV of Figure 17.4 are distinct). -/
theorem azDynamics_Kbar_lt_KQSSG {Q D Γ α : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hΓ : 0 < Γ)
    (hα : 0 < α) (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) :
    azDynamics_Kbar D Γ α < azDynamics_KQSSG Q Γ α := by
  by_contra hle
  push Not at hle
  have h1 := Real.rpow_le_rpow (azDynamics_KQSSG_pos (α := α) hQ hΓ).le hle hα.le
  have h2 := mul_le_mul_of_nonneg_left h1 hΓ.le
  rw [azDynamics_savings_KQSSG hQ hΓ hα1, azDynamics_savings_Kbar hD hΓ hα] at h2
  linarith

/-- Below `K^SS` the good branch raises capital. -/
theorem azDynamics_good_gt {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) (hK : 0 < K)
    (hKS : K < azDynamics_KQSSG Q Γ α) : K < azDynamics_good Q Γ α K := by
  have h := Real.rpow_lt_rpow hK.le hKS (by linarith : 0 < 1 - α)
  rw [azDynamics_KQSSG_rpow hQ hΓ hα1] at h
  unfold azDynamics_good
  conv_lhs => rw [azDynamics_split (α := α) hK]
  have := Real.rpow_pos_of_pos hK α
  nlinarith

/-- Above `K^SS` the good branch lowers capital (region IV). -/
theorem azDynamics_good_lt {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) (hK : 0 < K)
    (hKS : azDynamics_KQSSG Q Γ α < K) : azDynamics_good Q Γ α K < K := by
  have h := Real.rpow_lt_rpow (azDynamics_KQSSG_pos hQ hΓ).le hKS (by linarith : 0 < 1 - α)
  rw [azDynamics_KQSSG_rpow hQ hΓ hα1] at h
  unfold azDynamics_good
  conv_rhs => rw [azDynamics_split (α := α) hK]
  have := Real.rpow_pos_of_pos hK α
  nlinarith

theorem azDynamics_good_mono {Q Γ α K₁ K₂ : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hK₁ : 0 ≤ K₁) (h12 : K₁ ≤ K₂) : azDynamics_good Q Γ α K₁ ≤ azDynamics_good Q Γ α K₂ := by
  unfold azDynamics_good
  have := Real.rpow_le_rpow hK₁ h12 hα.le
  have := mul_le_mul_of_nonneg_left this hΓ.le
  exact mul_le_mul_of_nonneg_left this hQ.le

/-- Iterating the good branch: `g^m(K) = (K^SS)^{1 − α^m} K^{α^m}`. -/
theorem azDynamics_good_iterate {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1)
    (hK : 0 < K) (m : ℕ) :
    (azDynamics_good Q Γ α)^[m] K =
      azDynamics_KQSSG Q Γ α ^ (1 - α ^ m) * K ^ (α ^ m) := by
  have hS := azDynamics_KQSSG_pos (α := α) hQ hΓ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold azDynamics_good
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hS _).le (Real.rpow_pos_of_pos hK _).le,
      ← Real.rpow_mul hS.le, ← Real.rpow_mul hK.le]
    have e : Q * Γ = azDynamics_KQSSG Q Γ α ^ (1 - α) := (azDynamics_KQSSG_rpow hQ hΓ hα1).symm
    calc Q * (Γ * (azDynamics_KQSSG Q Γ α ^ ((1 - α ^ m) * α) * K ^ (α ^ m * α)))
        = (Q * Γ) * (azDynamics_KQSSG Q Γ α ^ ((1 - α ^ m) * α) * K ^ (α ^ m * α)) := by ring
      _ = azDynamics_KQSSG Q Γ α ^ (1 - α) *
          (azDynamics_KQSSG Q Γ α ^ ((1 - α ^ m) * α) * K ^ (α ^ m * α)) := by rw [e]
      _ = azDynamics_KQSSG Q Γ α ^ ((1 - α) + (1 - α ^ m) * α) * K ^ (α ^ m * α) := by
          rw [Real.rpow_add hS]; ring
      _ = azDynamics_KQSSG Q Γ α ^ (1 - α ^ (m + 1)) * K ^ (α ^ (m + 1)) := by
          congr 2; ring

/-- Without risk the economy converges to `K^SS`: `g^m(K) → K^QSSG` for every `K > 0`
(the dynamics of region III, MS p. 682). -/
theorem azDynamics_good_iterate_tendsto {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) :
    Tendsto (fun m : ℕ => (azDynamics_good Q Γ α)^[m] K) atTop (𝓝 (azDynamics_KQSSG Q Γ α)) := by
  have hS := azDynamics_KQSSG_pos (α := α) hQ hΓ
  simp_rw [azDynamics_good_iterate hQ hΓ hα1 hK]
  have hp : Tendsto (fun m : ℕ => α ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα1
  have h1 : Tendsto (fun m : ℕ => azDynamics_KQSSG Q Γ α ^ (1 - α ^ m)) atTop
      (𝓝 (azDynamics_KQSSG Q Γ α ^ ((1 : ℝ) - 0))) :=
    ((Real.continuousAt_const_rpow hS.ne').tendsto).comp (tendsto_const_nhds.sub hp)
  have h2 : Tendsto (fun m : ℕ => K ^ (α ^ m)) atTop (𝓝 (K ^ (0 : ℝ))) :=
    ((Real.continuousAt_const_rpow hK.ne').tendsto).comp hp
  have := h1.mul h2
  simpa using this

/-! ## The growth decomposition (17.55) -/

/-- The low TFP realisation `q (1 − n) Q / (Q − q n)` of `σ(n)` (MS p. 683). -/
noncomputable def azDynamics_sigmaBad (q Q n : ℝ) : ℝ := q * (1 - n) / (Q - q * n) * Q

/-- Acemoglu, (17.55), MS p. 683: `log K(t+1) − log K(t) = log Γ − (1 − α) log K(t) + log σ`,
with `σ = Q` after a good draw and `σ = q (1 − n*) Q / (Q − q n*)` after a bad draw. -/
theorem equation_17_55 {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hΓ : 0 < Γ)
    (hK : 0 < K) :
    log (azDynamics_good Q Γ α K) - log K = log Γ - (1 - α) * log K + log Q ∧
      (azDynamics_nK q Q D γ Γ α K < 1 →
        log (azDynamics_bad q Q D γ Γ α K) - log K =
          log Γ - (1 - α) * log K +
            log (azDynamics_sigmaBad q Q (azDynamics_nK q Q D γ Γ α K))) := by
  have hQ : 0 < Q := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  refine ⟨?_, fun hn => ?_⟩
  · unfold azDynamics_good
    rw [Real.log_mul hQ.ne' (by positivity), Real.log_mul hΓ.ne' hKa.ne', Real.log_rpow hK]
    ring
  · have hd := azModel_denom_pos hq hqQ hn.le
    have h1 : 0 < 1 - azDynamics_nK q Q D γ Γ α K := by linarith
    have hσ : 0 < azDynamics_sigmaBad q Q (azDynamics_nK q Q D γ Γ α K) := by
      unfold azDynamics_sigmaBad
      have := mul_pos hq h1
      positivity
    have e : azDynamics_bad q Q D γ Γ α K =
        azDynamics_sigmaBad q Q (azDynamics_nK q Q D γ Γ α K) * (Γ * K ^ α) := by
      unfold azDynamics_bad azDynamics_sigmaBad
      ring
    rw [e, Real.log_mul hσ.ne' (by positivity), Real.log_mul hΓ.ne' hKa.ne', Real.log_rpow hK]
    ring

/-! ## Proposition 17.11: the variance of TFP -/

/-- Acemoglu, Proposition 17.11, MS p. 684: `V_n = n (1 − n) [Q (Q − q) / (Q − q n)]²`. -/
noncomputable def azDynamics_V (q Q n : ℝ) : ℝ := n * (1 - n) * (Q * (Q - q) / (Q - q * n)) ^ 2

/-- Acemoglu, Proposition 17.11, MS p. 684: `V_n` is the variance of `σ(n)`, which takes the
value `Q` with probability `n` and `q (1 − n) Q / (Q − q n)` with probability `1 − n`, and whose
mean is `σ^e(n)` (17.52). -/
theorem proposition_17_11_variance {q Q n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    n * Q ^ 2 + (1 - n) * azDynamics_sigmaBad q Q n ^ 2 - azDynamics_sigmaE q Q n ^ 2 =
      azDynamics_V q Q n ∧
    azDynamics_sigmaE q Q n = n * Q + (1 - n) * azDynamics_sigmaBad q Q n := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  have hd2 : Q - n * q ≠ 0 := by rwa [mul_comm]
  refine ⟨?_, ?_⟩
  · unfold azDynamics_sigmaBad azDynamics_sigmaE azDynamics_V
    field_simp
    ring
  · unfold azDynamics_sigmaBad azDynamics_sigmaE
    ring

/-- The derivative of `V_n` in `n`:
`V'(n) = Q² (Q − q)² (Q − n (2Q − q)) / (Q − q n)³`. -/
theorem proposition_17_11_hasDerivAt {q Q n : ℝ} (hd : Q - q * n ≠ 0) :
    HasDerivAt (azDynamics_V q Q)
      (Q ^ 2 * (Q - q) ^ 2 * (Q - n * (2 * Q - q)) / (Q - q * n) ^ 3) n := by
  have ha : HasDerivAt (fun x : ℝ => x * (1 - x) * (Q * (Q - q)) ^ 2)
      ((1 * (1 - n) + n * (-1)) * (Q * (Q - q)) ^ 2) n := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    exact ((hasDerivAt_id n).mul h1).mul_const _
  have hb : HasDerivAt (fun x : ℝ => (Q - q * x) ^ 2) (2 * (Q - q * n) * (-q)) n := by
    have h2 : HasDerivAt (fun x : ℝ => Q - q * x) (-q) n := by
      simpa using ((hasDerivAt_id n).const_mul q).const_sub Q
    simpa using h2.fun_pow 2
  have hc := ha.div hb (pow_ne_zero 2 hd)
  have e : (fun x : ℝ => x * (1 - x) * (Q * (Q - q)) ^ 2) / (fun x : ℝ => (Q - q * x) ^ 2) =
      azDynamics_V q Q := by
    funext x
    simp only [Pi.div_apply, azDynamics_V, div_pow]
    ring
  rw [e] at hc
  convert hc using 1
  field_simp
  ring

/-- Acemoglu, Proposition 17.11, MS p. 684: `V_n` is strictly increasing on `[0, Q/(2Q − q)]` and
strictly decreasing on `[Q/(2Q − q), 1]`. -/
theorem proposition_17_11_mono {q Q : ℝ} (hq : 0 < q) (hqQ : q < Q) :
    StrictMonoOn (azDynamics_V q Q) (Icc 0 (Q / (2 * Q - q))) ∧
      StrictAntiOn (azDynamics_V q Q) (Icc (Q / (2 * Q - q)) 1) := by
  have h2Q : 0 < 2 * Q - q := by linarith
  have hν1 : Q / (2 * Q - q) ≤ 1 := by rw [div_le_one h2Q]; linarith
  have hderiv : ∀ x, x ≤ 1 → HasDerivAt (azDynamics_V q Q)
      (Q ^ 2 * (Q - q) ^ 2 * (Q - x * (2 * Q - q)) / (Q - q * x) ^ 3) x :=
    fun x hx => proposition_17_11_hasDerivAt (azModel_denom_pos hq hqQ hx).ne'
  have hcont : ∀ a b : ℝ, b ≤ 1 → ContinuousOn (azDynamics_V q Q) (Icc a b) :=
    fun a b hb x hx => (hderiv x (hx.2.trans hb)).continuousAt.continuousWithinAt
  have hQq : 0 < Q ^ 2 * (Q - q) ^ 2 := by
    have : 0 < Q - q := by linarith
    have : 0 < Q := by linarith
    positivity
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont _ _ hν1)
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : x ≤ 1 := hx.2.le.trans hν1
    rw [(hderiv x hx1).deriv]
    have hd := azModel_denom_pos hq hqQ hx1
    have : 0 < Q - x * (2 * Q - q) := by
      have := (lt_div_iff₀ h2Q).1 hx.2
      linarith
    positivity
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont _ _ le_rfl)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx.2.le).deriv]
    have hd := azModel_denom_pos hq hqQ hx.2.le
    have : Q - x * (2 * Q - q) < 0 := by
      have := (div_lt_iff₀ h2Q).1 hx.1
      linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hQq this) (by positivity)

/-- Acemoglu, Proposition 17.11, first bullet, MS p. 684: if `γ ≥ Q/(2Q − q)`, the variance
`V_{n*[K]}` is nonincreasing in `K` (stated as monotonicity in place of `∂V_n/∂K ≤ 0`, since
`n*[K]` has a kink at `K̄`). -/
theorem proposition_17_11_i {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hγν : Q / (2 * Q - q) ≤ γ) :
    AntitoneOn (fun K => azDynamics_V q Q (azDynamics_nK q Q D γ Γ α K)) (Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ h12
  obtain ⟨h1a, h1b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ (mem_Ioi.1 hK₁)
  obtain ⟨h2a, h2b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ (mem_Ioi.1 hK₂)
  exact (proposition_17_11_mono hq hqQ).2.antitoneOn ⟨by linarith, h1b⟩ ⟨by linarith, h2b⟩
    (azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα (mem_Ioi.1 hK₁) h12)

/-- The capital level `K̃` of Proposition 17.11 with `n*[K̃] = Q / (2Q − q)`. -/
noncomputable def azDynamics_Ktilde (q Q D γ Γ α : ℝ) : ℝ :=
  (D * (Q / (2 * Q - q) - γ) * (Q - q * (Q / (2 * Q - q))) / ((1 - γ) * (Q - q)) / Γ) ^ (1 / α)

/-- Acemoglu, Proposition 17.11, second bullet, MS p. 684: if `γ < Q/(2Q − q)`, then
`K̃ = azDynamics_Ktilde` satisfies `n*(K̃) = Q/(2Q − q) < 1`, the variance `V_{n*[K]}` is strictly
increasing on `(0, K̃]` and nonincreasing on `[K̃, ∞)`. -/
theorem proposition_17_11_ii {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hγν : γ < Q / (2 * Q - q)) :
    azDynamics_nK q Q D γ Γ α (azDynamics_Ktilde q Q D γ Γ α) = Q / (2 * Q - q) ∧
      Q / (2 * Q - q) < 1 ∧
      StrictMonoOn (fun K => azDynamics_V q Q (azDynamics_nK q Q D γ Γ α K))
        (Ioc 0 (azDynamics_Ktilde q Q D γ Γ α)) ∧
      AntitoneOn (fun K => azDynamics_V q Q (azDynamics_nK q Q D γ Γ α K))
        (Ici (azDynamics_Ktilde q Q D γ Γ α)) := by
  set ν := Q / (2 * Q - q) with hν
  have h2Q : 0 < 2 * Q - q := by linarith
  have hν1 : ν < 1 := by rw [hν, div_lt_one h2Q]; linarith
  have hQq : 0 < Q - q := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hdν := azModel_denom_pos hq hqQ hν1.le
  set st := D * (ν - γ) * (Q - q * ν) / ((1 - γ) * (Q - q)) with hst
  have hst0 : 0 < st := by
    have : 0 < ν - γ := by linarith
    positivity
  have hKt : Γ * azDynamics_Ktilde q Q D γ Γ α ^ α = st := by
    unfold azDynamics_Ktilde
    rw [← hν, ← hst, one_div, Real.rpow_inv_rpow (div_pos hst0 hΓ).le hα.ne']
    field_simp
  -- `ν` is the equilibrium at savings `st`
  have hh : azModel_h q Q D γ st ν = 0 := by
    unfold azModel_h
    rw [hst]
    field_simp
    ring
  have heqm : azModel_IsStaticEqm q Q D γ st ν := by
    rw [azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hst0]
    refine Or.inr ⟨hγν.le, hν1, ?_⟩
    have := azModel_M_sub_Istar (s := st) hq hqQ hD hγ1 hγν.le hν1.le
    rw [hh, zero_div] at this
    linarith
  have hnt : azDynamics_nK q Q D γ Γ α (azDynamics_Ktilde q Q D γ Γ α) = ν := by
    unfold azDynamics_nK
    rw [hKt]
    exact ((proposition_17_8 hq hqQ hγ0 hγ1 hD hQ hst0).1 heqm).symm
  have hstD : st < D := by
    by_contra hle
    push Not at hle
    have := (azModel_nStar_eq_one_iff hq hqQ hγ1 hD hst0).2 hle
    unfold azDynamics_nK at hnt
    rw [hKt] at hnt
    linarith
  have hKt0 : 0 < azDynamics_Ktilde q Q D γ Γ α := Real.rpow_pos_of_pos (div_pos hst0 hΓ) _
  refine ⟨hnt, hν1, ?_, ?_⟩
  · intro K₁ hK₁ K₂ hK₂ h12
    have hs1 : Γ * K₁ ^ α < D := by
      have := Real.rpow_le_rpow hK₁.1.le (h12.le.trans hK₂.2) hα.le
      have := mul_le_mul_of_nonneg_left this hΓ.le
      have : Γ * K₁ ^ α < Γ * K₂ ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK₁.1.le h12 hα) hΓ
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK₁.1.le
        (h12.le.trans hK₂.2) hα.le) hΓ.le
      linarith
    have hlt := azDynamics_nK_strictMono hq hqQ hγ1 hD hQ hΓ hα hK₁.1 h12 hs1
    have hle2 := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα (hK₁.1.trans h12) hK₂.2
    rw [hnt] at hle2
    obtain ⟨h1a, _⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₁.1
    exact (proposition_17_11_mono hq hqQ).1 ⟨by linarith, by linarith⟩ ⟨by linarith, hle2⟩ hlt
  · intro K₁ hK₁ K₂ hK₂ h12
    have hK₁0 : 0 < K₁ := lt_of_lt_of_le hKt0 hK₁
    have hle1 := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hKt0 hK₁
    rw [hnt] at hle1
    obtain ⟨_, h1b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₁0
    obtain ⟨_, h2b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ (lt_of_lt_of_le hK₁0 h12)
    have h12' := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hK₁0 h12
    exact (proposition_17_11_mono hq hqQ).2.antitoneOn ⟨hle1, h1b⟩ ⟨hle1.trans h12', h2b⟩ h12'

end AZDynamics

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu Ch. 17.6.3: almost sure convergence to `K^SS` (Proposition 17.10)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 17.10 and Exercise 17.27(1),
MS pp. 683, 694. The state of nature `j(t)` is drawn independently each period from the uniform
distribution on `[0, 1]`; investment pays off when `j(t) ≤ n*[K(t)]`, so (17.51) holds.

Deterministic part (any sequence of states in `[0, 1]`):
* `azDynamics_path`: the capital path of (17.51); `azDynamics_path_pos`.
* `azDynamics_path_absorbed`, `azDynamics_path_tendsto_of_absorbed`: once `Γ K^α ≥ D` (region
  III) all risk is diversified and `K(t) → K^SS`.
* `azDynamics_doubling`: for low capital both branches at least double `K` (region I);
  `equation_17_53_bad`: the bad quasi steady state `K^QSSB ∈ (0, K̄)` of (17.53) exists, with
  growth below it whatever the state (region I) and contraction after bad draws above it
  (region II); `azDynamics_regionIV_unreachable`: region IV is never entered from below;
  `azDynamics_path_frequently_ge`: the path returns above a fixed level `κ > 0` infinitely often.
* `azDynamics_block_absorbs`: from `K ≥ κ`, a run of `L` states `j ≤ γ` (which are good whatever
  `K`, since `n* > γ`) reaches region III.

Probabilistic part:
* `proposition_17_10`: under (17.54) and `γ > 0`, `K(t) → K^SS` almost surely. The proof uses
  Lévy's extension of the Borel–Cantelli lemma (`MeasureTheory.ae_mem_limsup_atTop_iff`) along
  each residue class of time modulo `L`, with independence of the block of states
  `j(t), …, j(t + L − 1)` from the past (`ProbabilityTheory.indep_iSup_of_disjoint`).
* `exercise_17_27_1`: the same statement as Exercise 17.27(1).
* `azDynamics_uniform_instance`: the hypotheses on the states are satisfied by i.i.d. uniform
  coordinates on `ℕ → ℝ` under `Measure.infinitePi` (non-vacuity).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory ProbabilityTheory

section AZConvergence

/-- The capital path of (17.51) from `K(0) = K0` when the states of nature are `ω 0, ω 1, …`. -/
noncomputable def azDynamics_path (q Q D γ Γ α K0 : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => azDynamics_next q Q D γ Γ α (azDynamics_path q Q D γ Γ α K0 ω t) (ω t)

theorem azDynamics_next_pos {q Q D γ Γ α K j : ℝ} (hq : 0 < q) (hqQ : q < Q) (hΓ : 0 < Γ)
    (hK : 0 < K) (hj : j ≤ 1) : 0 < azDynamics_next q Q D γ Γ α K j := by
  have hQ : 0 < Q := by linarith
  unfold azDynamics_next
  split_ifs with h
  · exact azDynamics_good_pos hQ hΓ hK
  · push Not at h
    exact azDynamics_bad_pos hq hqQ hΓ hK (lt_of_lt_of_le h hj)

theorem azDynamics_path_pos {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hΓ : 0 < Γ) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1) (t : ℕ) :
    0 < azDynamics_path q Q D γ Γ α K0 ω t := by
  induction t with
  | zero => exact hK0
  | succ t ih => exact azDynamics_next_pos hq hqQ hΓ ih (hω t)

/-- `Γ K^α ≥ D` iff `K ≥ K̄` (for `K ≥ 0`). -/
theorem azDynamics_absorbed_iff {D Γ α K : ℝ} (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α)
    (hK : 0 ≤ K) : D ≤ Γ * K ^ α ↔ azDynamics_Kbar D Γ α ≤ K := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK hlt hα) hΓ
    rw [azDynamics_savings_Kbar hD hΓ hα] at this
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (azDynamics_Kbar_pos (α := α) hD hΓ).le h hα.le) hΓ.le
    rwa [azDynamics_savings_Kbar hD hΓ hα] at this

/-- In region III (`Γ K^α ≥ D`) every state is good. -/
theorem azDynamics_next_absorbed {q Q D γ Γ α K j : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) (habs : D ≤ Γ * K ^ α) (hj : j ≤ 1) :
    azDynamics_next q Q D γ Γ α K j = azDynamics_good Q Γ α K := by
  have h1 : azDynamics_nK q Q D γ Γ α K = 1 :=
    (azModel_nStar_eq_one_iff hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos hK α))).2 habs
  unfold azDynamics_next
  rw [h1, ite_eq_left hj]

/-- Region III is invariant under the good branch when (17.54) holds. -/
theorem azDynamics_good_absorbed {Q D Γ α K : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hΓ : 0 < Γ)
    (hα : 0 < α) (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)))
    (hK : 0 < K) (habs : D ≤ Γ * K ^ α) : D ≤ Γ * azDynamics_good Q Γ α K ^ α := by
  have hKb := (azDynamics_absorbed_iff hD hΓ hα hK.le).1 habs
  have hbar := azDynamics_Kbar_pos (α := α) hD hΓ
  have hlt := azDynamics_Kbar_lt_KQSSG hQ hD hΓ hα hα1 h1754
  have h1 := azDynamics_good_gt hQ hΓ hα1 hbar hlt
  have h2 := azDynamics_good_mono hQ hΓ hα hbar.le hKb
  exact (azDynamics_absorbed_iff hD hΓ hα (azDynamics_good_pos hQ hΓ hK).le).2 (by linarith)

/-- Once in region III, the path follows the good branch for ever. -/
theorem azDynamics_path_absorbed {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1)
    (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1)
    {t : ℕ} (habs : D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω t ^ α) (m : ℕ) :
    azDynamics_path q Q D γ Γ α K0 ω (t + m) =
        (azDynamics_good Q Γ α)^[m] (azDynamics_path q Q D γ Γ α K0 ω t) ∧
      D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω (t + m) ^ α := by
  have hQ : 0 < Q := by linarith
  induction m with
  | zero => exact ⟨rfl, habs⟩
  | succ m ih =>
    have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω (t + m)
    have hstep : azDynamics_path q Q D γ Γ α K0 ω (t + (m + 1)) =
        azDynamics_good Q Γ α (azDynamics_path q Q D γ Γ α K0 ω (t + m)) := by
      rw [← add_assoc]
      exact azDynamics_next_absorbed hq hqQ hγ1 hD hΓ hpos ih.2 (hω _)
    refine ⟨?_, ?_⟩
    · rw [hstep, ih.1, Function.iterate_succ_apply']
    · rw [hstep]
      exact azDynamics_good_absorbed hQ hD hΓ hα hα1 h1754 hpos ih.2

/-- Once in region III, the path converges to `K^SS` (MS p. 682). -/
theorem azDynamics_path_tendsto_of_absorbed {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1)
    (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1)
    {t : ℕ} (habs : D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω t ^ α) :
    Tendsto (azDynamics_path q Q D γ Γ α K0 ω) atTop (𝓝 (azDynamics_KQSSG Q Γ α)) := by
  have hQ : 0 < Q := by linarith
  rw [← Filter.tendsto_add_atTop_iff_nat t]
  have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω t
  have h := azDynamics_good_iterate_tendsto (α := α) hQ hΓ hα hα1 hpos
  refine h.congr (fun m => ?_)
  rw [add_comm m t]
  exact (azDynamics_path_absorbed hq hqQ hγ1 hD hΓ hα hα1 h1754 hK0 hω habs m).1.symm

/-- Region I (MS p. 682): there is `κ > 0` such that below `κ` both branches of (17.51) at least
double the capital stock. -/
theorem azDynamics_doubling {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ κ > 0, ∀ K j, 0 < K → K < κ → j ≤ 1 → 2 * K ≤ azDynamics_next q Q D γ Γ α K j := by
  have hQ0 : 0 < Q := by linarith
  set s₀ := D / 2 with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀D : s₀ < D := by linarith
  set n₀ := azModel_nStar q Q D γ s₀ with hn₀
  have hn₀1 : n₀ < 1 := by
    rw [hn₀]; unfold azModel_nStar; rw [ite_eq_left hs₀D]
    exact (azModel_nStarFormula_root hq hqQ hγ1 hD hs₀0 hs₀D).2.1
  set c₁ := q * (1 - n₀) * Γ with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (mul_pos hq (by linarith)) hΓ
  set κ₀ := (s₀ / Γ) ^ (1 / α) with hκ₀
  have hκ₀0 : 0 < κ₀ := Real.rpow_pos_of_pos (div_pos hs₀0 hΓ) _
  have hκ₀s : Γ * κ₀ ^ α = s₀ := by
    rw [hκ₀, one_div, Real.rpow_inv_rpow (div_pos hs₀0 hΓ).le hα.ne']
    field_simp
  set κ₁ := (c₁ / 2) ^ (1 / (1 - α)) with hκ₁
  have hκ₁0 : 0 < κ₁ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min κ₀ κ₁, lt_min hκ₀0 hκ₁0, fun K j hK hKκ hj => ?_⟩
  have hK0 : K < κ₀ := lt_of_lt_of_le hKκ (min_le_left _ _)
  have hK1 : K < κ₁ := lt_of_lt_of_le hKκ (min_le_right _ _)
  have hKa := Real.rpow_pos_of_pos hK α
  -- savings below `s₀`, so `n*[K] ≤ n₀ < 1`
  have hsK : Γ * K ^ α ≤ s₀ := by
    rw [← hκ₀s]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le hK0.le hα.le) hΓ.le
  have hnK : azDynamics_nK q Q D γ Γ α K ≤ n₀ :=
    azModel_nStar_mono hq hqQ hγ1 hD hQ (mul_pos hΓ hKa) hsK
  obtain ⟨hnKγ, _⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK
  have hnK1 : azDynamics_nK q Q D γ Γ α K < 1 := lt_of_le_of_lt hnK hn₀1
  -- the bad branch is at least `c₁ K^α`
  have hd := azModel_denom_pos hq hqQ hnK1.le
  have hfac : q * (1 - n₀) ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) /
      (Q - q * azDynamics_nK q Q D γ Γ α K) * Q := by
    have h1 : 1 ≤ Q / (Q - q * azDynamics_nK q Q D γ Γ α K) := by
      rw [le_div_iff₀ hd]
      nlinarith
    have h2 : q * (1 - n₀) ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    have h3 : 0 ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) := mul_nonneg hq.le (by linarith)
    calc q * (1 - n₀) ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) * 1 := by linarith
      _ ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) * (Q / (Q - q * azDynamics_nK q Q D γ Γ α K)) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by ring
  have hbad : c₁ * K ^ α ≤ azDynamics_bad q Q D γ Γ α K := by
    unfold azDynamics_bad
    rw [hc₁]
    have : q * (1 - azDynamics_nK q Q D γ Γ α K) / (Q - q * azDynamics_nK q Q D γ Γ α K) *
        (Q * (Γ * K ^ α)) = (q * (1 - azDynamics_nK q Q D γ Γ α K) /
          (Q - q * azDynamics_nK q Q D γ Γ α K) * Q) * (Γ * K ^ α) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hfac (mul_pos hΓ hKa).le
    linarith
  -- `c₁ K^α ≥ 2 K` below `κ₁`
  have hpow : K ^ (1 - α) < c₁ / 2 := by
    have := Real.rpow_lt_rpow hK.le hK1 (by linarith : 0 < 1 - α)
    rwa [hκ₁, one_div, Real.rpow_inv_rpow (by positivity) (by linarith)] at this
  have h2K : 2 * K ≤ c₁ * K ^ α := by
    conv_lhs => rw [azDynamics_split (α := α) hK]
    nlinarith
  have hgood := azDynamics_bad_lt_good (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hK
  unfold azDynamics_next
  split_ifs <;> linarith

/-- The bad-state factor `r(n) = q (1 − n) / (Q − q n)` is nonincreasing in `n ∈ [0, 1]`. -/
theorem azDynamics_badFactor_anti {q Q n₁ n₂ : ℝ} (hq : 0 < q) (hqQ : q < Q) (h12 : n₁ ≤ n₂)
    (hn2 : n₂ ≤ 1) : q * (1 - n₂) / (Q - q * n₂) ≤ q * (1 - n₁) / (Q - q * n₁) := by
  have hd1 := azModel_denom_pos hq hqQ (h12.trans hn2)
  have hd2 := azModel_denom_pos hq hqQ hn2
  rw [div_le_div_iff₀ hd2 hd1]
  nlinarith [mul_le_mul_of_nonneg_left h12 (by linarith : (0 : ℝ) ≤ Q - q)]

/-- `K = K^{1−α}` times `K^α` rearranged: the bad branch exceeds `K` iff
`r(n*[K]) Q Γ > K^{1−α}`. -/
theorem azDynamics_bad_gt_iff {q Q D γ Γ α K : ℝ} (hK : 0 < K) :
    K < azDynamics_bad q Q D γ Γ α K ↔
      K ^ (1 - α) < q * (1 - azDynamics_nK q Q D γ Γ α K) /
        (Q - q * azDynamics_nK q Q D γ Γ α K) * (Q * Γ) := by
  have hKa := Real.rpow_pos_of_pos hK α
  have e : azDynamics_bad q Q D γ Γ α K = (q * (1 - azDynamics_nK q Q D γ Γ α K) /
      (Q - q * azDynamics_nK q Q D γ Γ α K) * (Q * Γ)) * K ^ α := by
    unfold azDynamics_bad; ring
  rw [e]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle hKa.le
    rw [← azDynamics_split hK] at this
    linarith
  · intro h
    have := mul_lt_mul_of_pos_right h hKa
    rwa [← azDynamics_split hK] at this

/-- Acemoglu, (17.53) and Figure 17.4, MS pp. 681–682: there is a bad quasi steady state
`K^QSSB ∈ (0, K̄)`, a fixed point of the bad branch of (17.51), satisfying
`K^QSSB = [q (1 − n*[K^QSSB]) Q Γ / (Q − q n*[K^QSSB])]^{1/(1−α)}`; below it both branches raise
capital (region I) and above it the bad branch lowers capital (region II). -/
theorem equation_17_53_bad {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ KB, 0 < KB ∧ KB < azDynamics_Kbar D Γ α ∧ azDynamics_bad q Q D γ Γ α KB = KB ∧
      KB = (q * (1 - azDynamics_nK q Q D γ Γ α KB) / (Q - q * azDynamics_nK q Q D γ Γ α KB) *
        (Q * Γ)) ^ (1 / (1 - α)) ∧
      (∀ K, 0 < K → K < KB → K < azDynamics_bad q Q D γ Γ α K ∧
        K < azDynamics_good Q Γ α K) ∧
      (∀ K, KB < K → azDynamics_bad q Q D γ Γ α K < K) := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨κ, hκ0, hκ⟩ := azDynamics_doubling hq hqQ hγ0 hγ1 hD hQ hΓ hα hα1
  set Kb := azDynamics_Kbar D Γ α with hKb
  have hKb0 : 0 < Kb := azDynamics_Kbar_pos hD hΓ
  have hsKb : Γ * Kb ^ α = D := azDynamics_savings_Kbar hD hΓ hα
  set a := min (κ / 2) (Kb / 2) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by linarith)
  have haKb : a < Kb := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have haκ : a < κ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- on `(0, K̄]` the equilibrium `n*` is the quadratic-root formula
  set f : ℝ → ℝ := fun K => azModel_nStarFormula q Q D γ (Γ * K ^ α) with hf
  have hfn : ∀ K, 0 < K → K ≤ Kb → azDynamics_nK q Q D γ Γ α K = f K := by
    intro K hK hKle
    have hs : Γ * K ^ α ≤ D := by
      rw [← hsKb]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le hKle hα.le) hΓ.le
    unfold azDynamics_nK
    unfold azModel_nStar
    split_ifs with hlt
    · rfl
    · have heq : Γ * K ^ α = D := le_antisymm hs (not_lt.1 hlt)
      simp only [hf]
      rw [heq, azModel_nStarFormula_at_D hq hD hQ]
  set φ : ℝ → ℝ := fun K => q * (1 - f K) / (Q - q * f K) * (Q * (Γ * K ^ α)) - K with hφ
  have hfcont : ContinuousOn f (Icc a Kb) := by
    intro K hK
    have hK0 : 0 < K := ha0.trans_le hK.1
    apply ContinuousAt.continuousWithinAt
    unfold azModel_nStarFormula at hf
    rw [hf]
    have : ContinuousAt (fun K : ℝ => K ^ α) K := Real.continuousAt_rpow_const _ _ (Or.inl hK0.ne')
    fun_prop
  have hf1 : ∀ K ∈ Icc a Kb, f K ≤ 1 := by
    intro K hK
    have hK0 : 0 < K := ha0.trans_le hK.1
    rw [← hfn K hK0 hK.2]
    exact (azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK0).2
  have hφcont : ContinuousOn φ (Icc a Kb) := by
    have hpow : ContinuousOn (fun K : ℝ => K ^ α) (Icc a Kb) := fun K hK =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (ha0.trans_le hK.1).ne')).continuousWithinAt
    have hnum : ContinuousOn (fun K => q * (1 - f K)) (Icc a Kb) :=
      continuousOn_const.mul (continuousOn_const.sub hfcont)
    have hden : ContinuousOn (fun K => Q - q * f K) (Icc a Kb) :=
      continuousOn_const.sub (continuousOn_const.mul hfcont)
    have hdiv := hnum.div hden (fun K hK => (azModel_denom_pos hq hqQ (hf1 K hK)).ne')
    exact (hdiv.mul (continuousOn_const.mul (continuousOn_const.mul hpow))).sub continuousOn_id
  -- signs at the endpoints
  have hna : azDynamics_nK q Q D γ Γ α a < 1 := by
    have : Γ * a ^ α < D := by
      rw [← hsKb]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha0.le haKb hα) hΓ
    unfold azDynamics_nK azModel_nStar
    rw [ite_eq_left this]
    exact (azModel_nStarFormula_root hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos ha0 α))
      this).2.1
  have hφa : 0 < φ a := by
    have h2 := hκ a 1 ha0 haκ le_rfl
    have hbr : azDynamics_next q Q D γ Γ α a 1 = azDynamics_bad q Q D γ Γ α a := by
      unfold azDynamics_next
      rw [ite_eq_right (not_le.2 hna)]
    rw [hbr] at h2
    have : φ a = azDynamics_bad q Q D γ Γ α a - a := by
      simp only [hφ]
      unfold azDynamics_bad
      rw [hfn a ha0 haKb.le]
    linarith
  have hφKb : φ Kb < 0 := by
    have : f Kb = 1 := by
      rw [← hfn Kb hKb0 le_rfl]
      exact azDynamics_nK_Kbar hq hqQ hγ1 hD hΓ hα
    simp only [hφ, this, sub_self, mul_zero, zero_div, zero_mul, zero_sub]
    linarith
  obtain ⟨KB, hKBmem, hKBφ⟩ := intermediate_value_Icc' haKb.le hφcont ⟨hφKb.le, hφa.le⟩
  have hKB0 : 0 < KB := ha0.trans_le hKBmem.1
  have hKBlt : KB < Kb := by
    rcases hKBmem.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hKBφ; linarith
  have hbadKB : azDynamics_bad q Q D γ Γ α KB = KB := by
    have : φ KB = azDynamics_bad q Q D γ Γ α KB - KB := by
      simp only [hφ]
      unfold azDynamics_bad
      rw [hfn KB hKB0 hKBlt.le]
    linarith
  -- the function `r(n*[K]) Q Γ − K^{1−α}` is strictly decreasing
  set C : ℝ → ℝ := fun K => q * (1 - azDynamics_nK q Q D γ Γ α K) /
    (Q - q * azDynamics_nK q Q D γ Γ α K) * (Q * Γ) with hC
  have hCanti : ∀ K₁ K₂, 0 < K₁ → K₁ ≤ K₂ → C K₂ ≤ C K₁ := by
    intro K₁ K₂ hK₁ h12
    have hn := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hK₁ h12
    have hn2 := (azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ
      (hK₁.trans_le h12)).2
    exact mul_le_mul_of_nonneg_right (azDynamics_badFactor_anti hq hqQ hn hn2)
      (mul_pos hQ0 hΓ).le
  have hKBeq : KB ^ (1 - α) = C KB := by
    have e : azDynamics_bad q Q D γ Γ α KB = C KB * KB ^ α := by
      simp only [hC]; unfold azDynamics_bad; ring
    rw [hbadKB] at e
    have hKa := Real.rpow_pos_of_pos hKB0 α
    have e2 : KB = KB ^ (1 - α) * KB ^ α := azDynamics_split hKB0
    have : KB ^ (1 - α) * KB ^ α = C KB * KB ^ α := by rw [← e2]; exact e
    exact mul_right_cancel₀ hKa.ne' this
  have hC0 : 0 < C KB := by rw [← hKBeq]; exact Real.rpow_pos_of_pos hKB0 _
  refine ⟨KB, hKB0, hKBlt, hbadKB, ?_, fun K hK hlt => ?_, fun K hlt => ?_⟩
  · rw [one_div]
    have := Real.rpow_rpow_inv hKB0.le (by linarith : (1 - α) ≠ 0)
    rw [hKBeq] at this
    exact this.symm
  · have h1 : K ^ (1 - α) < KB ^ (1 - α) := Real.rpow_lt_rpow hK.le hlt (by linarith)
    have h2 := hCanti K KB hK hlt.le
    have hbad : K < azDynamics_bad q Q D γ Γ α K := (azDynamics_bad_gt_iff hK).2 (by
      simp only [hC] at h2 hKBeq; linarith)
    exact ⟨hbad, hbad.trans (azDynamics_bad_lt_good hq hqQ hγ1 hD hΓ hK)⟩
  · have hK : 0 < K := hKB0.trans hlt
    have h1 : KB ^ (1 - α) < K ^ (1 - α) := Real.rpow_lt_rpow hKB0.le hlt (by linarith)
    have h2 := hCanti KB K hKB0 hlt.le
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hgt | heq
    · have := (azDynamics_bad_gt_iff hK).1 hgt
      simp only [hC] at h2 hKBeq
      linarith
    · have e : azDynamics_bad q Q D γ Γ α K = C K * K ^ α := by
        simp only [hC]; unfold azDynamics_bad; ring
      have hKa := Real.rpow_pos_of_pos hK α
      have e2 : K = K ^ (1 - α) * K ^ α := azDynamics_split hK
      rw [← heq] at e
      have : K ^ (1 - α) * K ^ α = C K * K ^ α := by rw [← e2]; exact e
      have := mul_right_cancel₀ hKa.ne' this
      linarith

/-- Region IV of Figure 17.4 (MS p. 682) is never entered from below: if `K ≤ K^SS` then
`K(t+1) ≤ K^SS` whatever the state. -/
theorem azDynamics_regionIV_unreachable {q Q D γ Γ α K j : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K)
    (hKS : K ≤ azDynamics_KQSSG Q Γ α) :
    azDynamics_next q Q D γ Γ α K j ≤ azDynamics_KQSSG Q Γ α := by
  have hQ : 0 < Q := by linarith
  have h1 : azDynamics_good Q Γ α K ≤ azDynamics_KQSSG Q Γ α := by
    have := azDynamics_good_mono hQ hΓ hα hK.le hKS
    rwa [equation_17_53_good hQ hΓ hα1] at this
  have h2 := azDynamics_bad_lt_good (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hK
  unfold azDynamics_next
  split_ifs <;> linarith

/-- The path returns above `κ` infinitely often: below `κ` it at least doubles each period. -/
theorem azDynamics_path_frequently_ge {q Q D γ Γ α K0 κ : ℝ} {ω : ℕ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hΓ : 0 < Γ) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1)
    (hκ : ∀ K j, 0 < K → K < κ → j ≤ 1 → 2 * K ≤ azDynamics_next q Q D γ Γ α K j) :
    ∃ᶠ t in atTop, κ ≤ azDynamics_path q Q D γ Γ α K0 ω t := by
  rw [Filter.frequently_atTop]
  intro T
  by_contra h
  push Not at h
  have hgrow : ∀ m, 2 ^ m * azDynamics_path q Q D γ Γ α K0 ω T ≤
      azDynamics_path q Q D γ Γ α K0 ω (T + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω (T + m)
      have hlt := h (T + m) (by omega)
      have := hκ _ (ω (T + m)) hpos hlt (hω _)
      rw [← add_assoc]
      change 2 ^ (m + 1) * _ ≤ azDynamics_next q Q D γ Γ α
        (azDynamics_path q Q D γ Γ α K0 ω (T + m)) (ω (T + m))
      rw [pow_succ]
      nlinarith
  have hpT := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω T
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (κ / azDynamics_path q Q D γ Γ α K0 ω T)
    (by norm_num : (1 : ℝ) < 2)
  have h1 := hgrow m
  have h2 := h (T + m) (by omega)
  rw [div_lt_iff₀ hpT] at hm
  linarith

/-- A run of `L` good states long enough to carry `κ` into region III exists. -/
theorem azDynamics_exists_L {Q D Γ α κ : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hΓ : 0 < Γ)
    (hα : 0 < α) (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)))
    (hκ : 0 < κ) : ∃ L : ℕ, 0 < L ∧ D ≤ Γ * (azDynamics_good Q Γ α)^[L] κ ^ α := by
  have h := azDynamics_good_iterate_tendsto (α := α) hQ hΓ hα hα1 hκ
  have hlt := azDynamics_Kbar_lt_KQSSG hQ hD hΓ hα hα1 h1754
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually (Ioi_mem_nhds hlt))
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have hgt : azDynamics_Kbar D Γ α < (azDynamics_good Q Γ α)^[N + 1] κ := hN (N + 1) (by omega)
  exact (azDynamics_absorbed_iff hD hΓ hα
    ((azDynamics_Kbar_pos (α := α) hD hΓ).le.trans hgt.le)).2 hgt.le

theorem azDynamics_good_iterate_pos {Q Γ α κ : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hκ : 0 < κ)
    (m : ℕ) : 0 < (azDynamics_good Q Γ α)^[m] κ := by
  induction m with
  | zero => exact hκ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact azDynamics_good_pos hQ hΓ ih

/-- From `K(t) ≥ κ`, `L` states `j ≤ γ` in a row give `K(t + i) ≥ g^i(κ)`; with `L` from
`azDynamics_exists_L` this reaches region III. -/
theorem azDynamics_block_absorbs {q Q D γ Γ α K0 κ : ℝ} {ω : ℕ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hK0 : 0 < K0) (hκ : 0 < κ)
    (hω : ∀ t, ω t ≤ 1) {t L : ℕ} (ht : κ ≤ azDynamics_path q Q D γ Γ α K0 ω t)
    (hrun : ∀ i < L, ω (t + i) ≤ γ) (hL : D ≤ Γ * (azDynamics_good Q Γ α)^[L] κ ^ α) :
    D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω (t + L) ^ α := by
  have hQ : 0 < Q := by linarith
  have hiter : ∀ i ≤ L,
      (azDynamics_good Q Γ α)^[i] κ ≤ azDynamics_path q Q D γ Γ α K0 ω (t + i) := by
    intro i
    induction i with
    | zero => intro _; simpa using ht
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω (t + i)
      obtain ⟨hnγ, _⟩ := azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hpos
      have hgood : azDynamics_path q Q D γ Γ α K0 ω (t + (i + 1)) =
          azDynamics_good Q Γ α (azDynamics_path q Q D γ Γ α K0 ω (t + i)) := by
        rw [← add_assoc]
        change azDynamics_next q Q D γ Γ α _ _ = _
        unfold azDynamics_next
        rw [ite_eq_left (le_trans (hrun i (by omega)) hnγ.le)]
      rw [hgood, Function.iterate_succ_apply']
      exact azDynamics_good_mono hQ hΓ hα (azDynamics_good_iterate_pos hQ hΓ hκ i).le hprev
  have h1 := hiter L le_rfl
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (azDynamics_good_iterate_pos hQ hΓ hκ L).le h1 hα.le) hΓ.le
  linarith

/-- Pigeonhole along residues: an event occurring infinitely often occurs infinitely often
along some residue class modulo `L > 0`. -/
theorem azDynamics_frequently_residue {p : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (h : ∃ᶠ t in atTop, p t) : ∃ r < L, ∃ᶠ k in atTop, p (k * L + r) := by
  by_contra hne
  push Not at hne
  have hfin : ∀ᶠ k in atTop, ∀ r ∈ {r : ℕ | r < L}, ¬ p (k * L + r) :=
    (Filter.eventually_all_finite (Set.finite_lt_nat L)).2 fun r hr =>
      hne r hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  apply h
  rw [Filter.eventually_atTop]
  refine ⟨N * L, fun t ht => ?_⟩
  have hk : N ≤ t / L := (Nat.le_div_iff_mul_le hL).2 ht
  have := hN (t / L) hk (t % L) (Nat.mod_lt t hL)
  rwa [Nat.div_add_mod' t L] at this

/-! ## The probabilistic argument -/

/-- The σ-algebra generated by the states of nature before date `t`. -/
noncomputable abbrev azDynamics_past {Ω : Type*} (W : ℕ → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Iio t, MeasurableSpace.comap (W i) inferInstance

theorem azDynamics_past_mono {Ω : Type*} (W : ℕ → Ω → ℝ) : Monotone (azDynamics_past W) :=
  fun _ _ hab => biSup_mono fun _ hi => lt_of_lt_of_le hi hab

theorem azDynamics_past_le {Ω : Type*} [m0 : MeasurableSpace Ω] {W : ℕ → Ω → ℝ}
    (hWm : ∀ t, Measurable (W t)) (t : ℕ) : azDynamics_past W t ≤ m0 :=
  iSup₂_le fun i _ => (hWm i).comap_le

theorem azDynamics_W_measurable_past {Ω : Type*} (W : ℕ → Ω → ℝ) {i t : ℕ} (hit : i < t) :
    Measurable[azDynamics_past W t] (W i) :=
  measurable_iff_comap_le.2
    (le_iSup₂ (f := fun j (_ : j ∈ Iio t) => MeasurableSpace.comap (W j) inferInstance) i hit)

theorem azDynamics_measurable_nK (q Q D γ Γ α : ℝ) :
    Measurable (fun K => azDynamics_nK q Q D γ Γ α K) := by
  unfold azDynamics_nK azModel_nStar azModel_nStarFormula
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

theorem azDynamics_measurable_next (q Q D γ Γ α : ℝ) :
    Measurable (fun p : ℝ × ℝ => azDynamics_next q Q D γ Γ α p.1 p.2) := by
  have hn := azDynamics_measurable_nK q Q D γ Γ α
  unfold azDynamics_next azDynamics_good azDynamics_bad
  exact Measurable.ite (measurableSet_le measurable_snd (hn.comp measurable_fst)) (by fun_prop)
    (by fun_prop)

/-- `K(t)` depends only on the states before `t`. -/
theorem azDynamics_path_measurable {Ω : Type*} (q Q D γ Γ α K0 : ℝ) (W : ℕ → Ω → ℝ) (t : ℕ) :
    Measurable[azDynamics_past W t]
      (fun x => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable[azDynamics_past W (t + 1)]
        (fun x => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) :=
      ih.mono (azDynamics_past_mono W (Nat.le_succ t)) le_rfl
    have h2 := azDynamics_W_measurable_past W (Nat.lt_succ_self t)
    exact (azDynamics_measurable_next q Q D γ Γ α).comp (h1.prodMk h2)

/-- Acemoglu, Proposition 17.10, MS p. 683: suppose (17.54) holds (and `Q ≥ (2 − γ) q`,
`γ > 0`). Let the states of nature `W t` be independent, valued in `[0, 1]`, with
`P (W t ≤ γ) = γ` (e.g. i.i.d. uniform). Then from any `K(0) > 0` the capital stock of (17.51)
converges to `K^SS = (Q Γ)^{1/(1−α)}` with probability one. -/
theorem proposition_17_10 {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Q D γ Γ α K0 : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0)
    (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W P)
    (hW01 : ∀ t x, W t x ∈ Icc (0 : ℝ) 1) (hWγ : ∀ t, P (W t ⁻¹' Iic γ) = ENNReal.ofReal γ) :
    ∀ᵐ x ∂P, Tendsto (fun t => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) atTop
      (𝓝 (azDynamics_KQSSG Q Γ α)) := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨κ, hκ0, hκ⟩ := azDynamics_doubling hq hqQ hγ0.le hγ1 hD hQ hΓ hα hα1
  obtain ⟨L, hL0, hL⟩ := azDynamics_exists_L hQ0 hD hΓ hα hα1 h1754 hκ0
  set ℱ := azDynamics_past W with hℱ
  set path := fun t x => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t with hpath
  set B : ℕ → Set Ω := fun t => ⋂ i ∈ Finset.Ico t (t + L), W i ⁻¹' Iic γ with hB
  set C : ℕ → Set Ω := fun t => {x | κ ≤ path t x} with hC
  have hCmeas : ∀ t, MeasurableSet[ℱ t] (C t) := fun t =>
    measurableSet_le measurable_const (azDynamics_path_measurable q Q D γ Γ α K0 W t)
  have hBmeas : ∀ t, MeasurableSet[ℱ (t + L)] (B t) := fun t =>
    Finset.measurableSet_biInter _ fun i hi =>
      azDynamics_W_measurable_past W (Finset.mem_Ico.1 hi).2 measurableSet_Iic
  have hBm0 : ∀ t, MeasurableSet (B t) := fun t => azDynamics_past_le hWm _ _ (hBmeas t)
  have hPB : ∀ t, P.real (B t) = γ ^ L := by
    intro t
    have h := hind.measure_inter_preimage_eq_mul (Finset.Ico t (t + L)) (sets := fun _ => Iic γ)
      (fun _ _ => measurableSet_Iic)
    simp only [hWγ, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left] at h
    rw [Measure.real, hB]
    simp only
    rw [h, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ0.le]
  set mB : ℕ → MeasurableSpace Ω := fun t =>
    ⨆ i ∈ (↑(Finset.Ico t (t + L)) : Set ℕ), MeasurableSpace.comap (W i) inferInstance with hmB
  have hBmB : ∀ t, MeasurableSet[mB t] (B t) := fun t =>
    Finset.measurableSet_biInter _ fun i hi =>
      (measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ (↑(Finset.Ico t (t + L)) :
        Set ℕ)) => MeasurableSpace.comap (W j) inferInstance) i hi)) measurableSet_Iic
  have hmB0 : ∀ t, mB t ≤ m0 := fun t => iSup₂_le fun i _ => (hWm i).comap_le
  have hindep : ∀ t, Indep (mB t) (ℱ t) P := by
    intro t
    refine indep_iSup_of_disjoint (fun i => (hWm i).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 hind) ?_
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [Finset.coe_Ico, mem_Ico, mem_Iio] at hi hi'
    omega
  have hcond : ∀ t, P[(C t ∩ B t).indicator (1 : Ω → ℝ) | ℱ t] =ᵐ[P]
      (C t).indicator (fun _ => γ ^ L) := by
    intro t
    rw [← Set.indicator_indicator (C t) (B t) (1 : Ω → ℝ)]
    have hBint : Integrable ((B t).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hBm0 t)
    have h1 := condExp_indicator (m := ℱ t) hBint (hCmeas t)
    have hsm : StronglyMeasurable[mB t] ((B t).indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_one.indicator (hBmB t)
    have h2 := condExp_indep_eq (hmB0 t) (azDynamics_past_le hWm t) hsm (hindep t)
    rw [integral_indicator_one (hBm0 t), hPB] at h2
    exact h1.trans h2.indicator
  -- Lévy's Borel–Cantelli lemma along each residue class modulo `L`
  set G : ℕ → Filtration ℕ m0 := fun r =>
    ⟨fun k => ℱ (k * L + r), fun a b hab => azDynamics_past_mono W
      (Nat.add_le_add_right (Nat.mul_le_mul_right L hab) r), fun k => azDynamics_past_le hWm _⟩
    with hG
  set S : ℕ → ℕ → Set Ω := fun r k =>
    if k = 0 then ∅ else C ((k - 1) * L + r) ∩ B ((k - 1) * L + r) with hS
  have hSmeas : ∀ r k, MeasurableSet[G r k] (S r k) := by
    intro r k
    rcases k with _ | k
    · simp [hS]
    · simp only [hS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have e : (k + 1) * L + r = k * L + r + L := by ring
      change MeasurableSet[ℱ ((k + 1) * L + r)] _
      rw [e]
      exact (azDynamics_past_mono W (show k * L + r ≤ k * L + r + L by omega) _
        (hCmeas _)).inter (hBmeas _)
  have hScond : ∀ r k, P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k] =ᵐ[P]
      (C (k * L + r)).indicator (fun _ => γ ^ L) := by
    intro r k
    simp only [hS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact hcond (k * L + r)
  have hae : ∀ᵐ x ∂P, ∀ r : ℕ, (x ∈ limsup (S r) atTop ↔ Tendsto (fun n => ∑ k ∈ Finset.range n,
      (P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k]) x) atTop atTop) ∧
      ∀ k, (P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k]) x =
        (C (k * L + r)).indicator (fun _ => γ ^ L) x := by
    rw [ae_all_iff]
    intro r
    filter_upwards [ae_mem_limsup_atTop_iff P (ℱ := G r) (hSmeas r),
      ae_all_iff.2 (hScond r)] with x h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hae] with x hx
  have hω1 : ∀ t, (fun s => W s x) t ≤ 1 := fun t => (hW01 t x).2
  by_cases habs : ∃ t, D ≤ Γ * azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t ^ α
  · obtain ⟨t, ht⟩ := habs
    exact azDynamics_path_tendsto_of_absorbed hq hqQ hγ1 hD hΓ hα hα1 h1754 hK0 hω1 ht
  · exfalso
    have hfreq := azDynamics_path_frequently_ge (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω1 hκ
    obtain ⟨r, _, hfr⟩ := azDynamics_frequently_residue hL0 hfreq
    obtain ⟨hlev, hce⟩ := hx r
    have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n,
        (P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k]) x) atTop atTop := by
      simp_rw [hce]
      have hmem : x ∈ limsup (fun k => C (k * L + r)) atTop := mem_limsup_iff_frequently_mem.2 hfr
      rw [Set.limsup_eq_tendsto_sum_indicator_atTop (pow_pos hγ0 L) _] at hmem
      exact hmem
    obtain ⟨k, hk⟩ := (mem_limsup_iff_frequently_mem.1 (hlev.2 hsum)).exists
    rcases k with _ | k
    · simp [hS] at hk
    · simp only [hS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
      obtain ⟨hkC, hkB⟩ := hk
      have hrun : ∀ i < L, (fun s => W s x) (k * L + r + i) ≤ γ := by
        intro i hi
        have := Set.mem_iInter₂.1 hkB (k * L + r + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        exact this
      exact habs ⟨_, azDynamics_block_absorbs hq hqQ hγ1 hD hΓ hα hK0 hκ0 hω1 hkC hrun hL⟩


/-- Acemoglu, Exercise 17.27(1), MS p. 694: proof of Proposition 17.10 (as
`proposition_17_10`). -/
theorem exercise_17_27_1 {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Q D γ Γ α K0 : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0)
    (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W P)
    (hW01 : ∀ t x, W t x ∈ Icc (0 : ℝ) 1) (hWγ : ∀ t, P (W t ⁻¹' Iic γ) = ENNReal.ofReal γ) :
    ∀ᵐ x ∂P, Tendsto (fun t => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) atTop
      (𝓝 (azDynamics_KQSSG Q Γ α)) :=
  proposition_17_10 hq hqQ hγ0 hγ1 hD hQ hΓ hα hα1 h1754 hK0 W hWm hind hW01 hWγ

/-- Clamping to `[0, 1]` (the identity on `[0, 1]`). -/
noncomputable def azDynamics_clamp (y : ℝ) : ℝ := max 0 (min 1 y)

/-- Non-vacuity of the hypotheses of Proposition 17.10 on the states: under the product of
uniform distributions on `[0, 1]` (`Measure.infinitePi`), the (clamped) coordinates are
independent, valued in `[0, 1]`, and `P (j(t) ≤ a) = a` for every `a ≤ 1`. -/
theorem azDynamics_uniform_instance :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      iIndepFun (fun t (x : ℕ → ℝ) => azDynamics_clamp (x t)) P ∧
      (∀ t, Measurable (fun x : ℕ → ℝ => azDynamics_clamp (x t))) ∧
      (∀ t (x : ℕ → ℝ), azDynamics_clamp (x t) ∈ Icc (0 : ℝ) 1) ∧
      ∀ t (γ : ℝ), γ ≤ 1 →
        P ((fun x : ℕ → ℝ => azDynamics_clamp (x t)) ⁻¹' Iic γ) = ENNReal.ofReal γ := by
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have hUi : ∀ _ : ℕ, IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := fun _ => hU
  have hcm : Measurable azDynamics_clamp := by unfold azDynamics_clamp; fun_prop
  refine ⟨Measure.infinitePi (fun _ : ℕ => volume.restrict (Icc (0 : ℝ) 1)), inferInstance,
    iIndepFun_infinitePi (X := fun _ y => azDynamics_clamp y) (fun _ => hcm),
    fun t => hcm.comp (measurable_pi_apply t),
    fun t x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun t γ hγ1 => ?_⟩
  have hset : MeasurableSet (azDynamics_clamp ⁻¹' Iic γ) := hcm measurableSet_Iic
  rw [show (fun x : ℕ → ℝ => azDynamics_clamp (x t)) ⁻¹' Iic γ =
      (fun x : ℕ → ℝ => x t) ⁻¹' (azDynamics_clamp ⁻¹' Iic γ) from rfl,
    ← Measure.map_apply (measurable_pi_apply t) hset, Measure.infinitePi_map_eval,
    Measure.restrict_apply hset]
  have e : azDynamics_clamp ⁻¹' Iic γ ∩ Icc 0 1 = Icc 0 γ := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, azDynamics_clamp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [min_eq_right h3, max_eq_right h2] at h1
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      have h3 : y ≤ 1 := h1.trans hγ1
      rw [min_eq_right h3, max_eq_right h2]
      exact ⟨h1, h2, h3⟩
  rw [e, Real.volume_Icc, sub_zero]

/-- A parameter instance for Proposition 17.10: `q = 1`, `Q = 3`, `γ = 1/2`, `D = 1/10`,
`α = 1/2`, `Γ = 1/4` (`β = 1`) satisfy `Q ≥ (2 − γ) q` and (17.54). -/
theorem azDynamics_params_instance :
    (2 - (1 / 2 : ℝ)) * 1 ≤ 3 ∧
      (1 / 10 : ℝ) < (1 / 4 : ℝ) ^ (1 / (1 - (1 / 2 : ℝ))) * (3 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) ∧
      azDynamics_Gamma (1 / 2) 1 = 1 / 4 := by
  refine ⟨by norm_num, ?_, by unfold azDynamics_Gamma; norm_num⟩
  rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
    Real.rpow_two, Real.rpow_one]
  norm_num

/-- Proposition 17.10 on the concrete probability space of i.i.d. uniform states: for the
parameters of `azDynamics_params_instance` and any `K(0) > 0`, `K(t) → K^SS` almost surely. -/
theorem proposition_17_10_uniform_instance {K0 : ℝ} (hK0 : 0 < K0) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ᵐ x ∂P, Tendsto (fun t => azDynamics_path 1 3 (1 / 10) (1 / 2) (1 / 4) (1 / 2) K0
        (fun s => azDynamics_clamp (x s)) t) atTop (𝓝 (azDynamics_KQSSG 3 (1 / 4) (1 / 2))) := by
  obtain ⟨P, hP, hind, hm, h01, hγ⟩ := azDynamics_uniform_instance
  obtain ⟨hQ, h1754, _⟩ := azDynamics_params_instance
  exact ⟨P, hP, proposition_17_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hQ (by norm_num) (by norm_num) (by norm_num) h1754 hK0 _ hm hind h01
    (fun t => hγ t (1 / 2) (by norm_num))⟩

end AZConvergence

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu Ch. 17.6.3: without (17.54) capital does not converge to a point

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 17.27(2), MS p. 694, partial answer.

* `azDynamics_frequently_mem`: independent states hitting a fixed set with a fixed positive
  probability do so infinitely often almost surely (Lévy's Borel–Cantelli lemma with the natural
  filtration of the states).
* `azDynamics_nK_continuousAt`, `azDynamics_bad_continuousAt`, `azDynamics_good_continuousAt`:
  continuity of (17.50) and of both branches of (17.51) below full diversification.
* `azDynamics_path_not_tendsto`: if (17.54) fails strictly, a path along which good states
  (`j ≤ γ`) and states arbitrarily close to `1` recur infinitely often does not converge to any
  point.
* `exercise_17_27_2`: hence, with uniformly distributed independent states, `K(t)` almost surely
  converges to no point. (Whether it converges in distribution is not formalised.)
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory ProbabilityTheory

section AZNoConvergence

/-- Independent states `W t` with `P (W t ∈ A) = p > 0` visit `A` infinitely often, almost
surely. -/
theorem azDynamics_frequently_mem {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun W P) {A : Set ℝ} (hA : MeasurableSet A) {p : ℝ} (hp : 0 < p)
    (hPA : ∀ t, P.real (W t ⁻¹' A) = p) : ∀ᵐ x ∂P, ∃ᶠ t in atTop, W t x ∈ A := by
  set ℱ := azDynamics_past W with hℱ
  set F : Filtration ℕ m0 := ⟨ℱ, azDynamics_past_mono W, azDynamics_past_le hWm⟩ with hF
  set s : ℕ → Set Ω := fun k => if k = 0 then ∅ else W (k - 1) ⁻¹' A with hs
  have hsm : ∀ k, MeasurableSet[F k] (s k) := by
    intro k
    rcases k with _ | k
    · simp [hs]
    · simp only [hs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact azDynamics_W_measurable_past W (Nat.lt_succ_self k) hA
  have hcond : ∀ k, P[(s (k + 1)).indicator (1 : Ω → ℝ) | F k] =ᵐ[P] fun _ => p := by
    intro k
    simp only [hs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set mB : ℕ → MeasurableSpace Ω := fun k =>
      ⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (W i) inferInstance with hmB
    have hBmB : MeasurableSet[mB k] (W k ⁻¹' A) :=
      (measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ ({k} : Set ℕ)) =>
        MeasurableSpace.comap (W j) inferInstance) k rfl)) hA
    have hmB0 : mB k ≤ m0 := iSup₂_le fun i _ => (hWm i).comap_le
    have hindep : Indep (mB k) (ℱ k) P := by
      refine indep_iSup_of_disjoint (fun i => (hWm i).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).1 hind) ?_
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      simp only [mem_singleton_iff, mem_Iio] at hi hi'
      omega
    have hsmB : StronglyMeasurable[mB k] ((W k ⁻¹' A).indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_one.indicator hBmB
    have h := condExp_indep_eq hmB0 (azDynamics_past_le hWm k) hsmB hindep
    rw [integral_indicator_one (hmB0 _ hBmB), hPA] at h
    exact h
  filter_upwards [ae_mem_limsup_atTop_iff P (ℱ := F) hsm, ae_all_iff.2 hcond] with x h1 h2
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n,
      (P[(s (k + 1)).indicator (1 : Ω → ℝ) | F k]) x) atTop atTop := by
    simp_rw [h2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have hmem := mem_limsup_iff_frequently_mem.1 (h1.2 hsum)
  rw [Filter.frequently_atTop] at hmem ⊢
  intro N
  obtain ⟨k, hk, hks⟩ := hmem (N + 1)
  rcases k with _ | k
  · omega
  · refine ⟨k, by omega, ?_⟩
    simpa [hs] using hks

/-- `n*[K]` is continuous at any `K > 0` below full diversification (`Γ K^α < D`). -/
theorem azDynamics_nK_continuousAt {q Q D γ Γ α K : ℝ} (hK : 0 < K) (hs : Γ * K ^ α < D) :
    ContinuousAt (fun K' => azDynamics_nK q Q D γ Γ α K') K := by
  have hpow : ContinuousAt (fun K' : ℝ => K' ^ α) K :=
    Real.continuousAt_rpow_const _ _ (Or.inl hK.ne')
  have hc : ContinuousAt (fun K' => Γ * K' ^ α) K := continuousAt_const.mul hpow
  have hev : (fun K' => azModel_nStarFormula q Q D γ (Γ * K' ^ α)) =ᶠ[𝓝 K]
      fun K' => azDynamics_nK q Q D γ Γ α K' := by
    filter_upwards [hc.eventually (gt_mem_nhds hs)] with K' hK'
    unfold azDynamics_nK azModel_nStar
    rw [ite_eq_left hK']
  refine ContinuousAt.congr ?_ hev
  unfold azModel_nStarFormula
  fun_prop

theorem azDynamics_good_continuousAt {Q Γ α K : ℝ} (hK : 0 < K) :
    ContinuousAt (azDynamics_good Q Γ α) K := by
  have hpow : ContinuousAt (fun K' : ℝ => K' ^ α) K :=
    Real.continuousAt_rpow_const _ _ (Or.inl hK.ne')
  unfold azDynamics_good
  fun_prop

theorem azDynamics_bad_continuousAt {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) (hs : Γ * K ^ α < D) :
    ContinuousAt (fun K' => azDynamics_bad q Q D γ Γ α K') K := by
  have hpow : ContinuousAt (fun K' : ℝ => K' ^ α) K :=
    Real.continuousAt_rpow_const _ _ (Or.inl hK.ne')
  have hn := azDynamics_nK_continuousAt (q := q) (Q := Q) (γ := γ) hK hs
  have hne : Q - q * azDynamics_nK q Q D γ Γ α K ≠ 0 :=
    (azModel_denom_pos hq hqQ (azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK).2).ne'
  unfold azDynamics_bad
  exact ((continuousAt_const.mul (continuousAt_const.sub hn)).div
    (continuousAt_const.sub (continuousAt_const.mul hn)) hne).mul
    (continuousAt_const.mul (continuousAt_const.mul hpow))

/-- If (17.54) fails strictly, a path along which good states `j ≤ γ` recur and states above
`1 − 1/(m+1)` recur for every `m` converges to no point: a limit would be a fixed point of both
branches of (17.51). -/
theorem azDynamics_path_not_tendsto {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q)
    (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1)
    (hfail : Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) < D) (hK0 : 0 < K0)
    (hω : ∀ t, ω t ≤ 1) (hgood : ∃ᶠ t in atTop, ω t ≤ γ)
    (hbad : ∀ m : ℕ, ∃ᶠ t in atTop, 1 - 1 / ((m : ℝ) + 1) < ω t) :
    ¬ ∃ L, Tendsto (azDynamics_path q Q D γ Γ α K0 ω) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hQ0 : 0 < Q := by linarith
  set path := azDynamics_path q Q D γ Γ α K0 ω with hpath
  have hpos : ∀ t, 0 < path t := azDynamics_path_pos hq hqQ hΓ hK0 hω
  have hshift : Tendsto (fun t => path (t + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  -- the limit is positive (region I pushes capital up)
  have hL0 : 0 < L := by
    by_contra hle
    push Not at hle
    obtain ⟨κ, hκ0, hκ⟩ := azDynamics_doubling hq hqQ hγ0 hγ1 hD hQ hΓ hα hα1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hL.eventually (gt_mem_nhds
      (lt_of_le_of_lt hle hκ0)))
    have hmono : ∀ m, path N ≤ path (N + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hκ (path (N + m)) (ω (N + m)) (hpos _) (hN _ (by omega)) (hω _)
        have h2 : path (N + (m + 1)) = azDynamics_next q Q D γ Γ α (path (N + m)) (ω (N + m)) :=
          rfl
        have := hpos (N + m)
        linarith
    have := ge_of_tendsto hL (Filter.eventually_atTop.2 ⟨N, fun t ht => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hmono m⟩)
    linarith [hpos N]
  -- along good states the limit is a fixed point of the good branch, so it is `K^SS`
  have hgL : Tendsto (fun t => azDynamics_good Q Γ α (path t)) atTop
      (𝓝 (azDynamics_good Q Γ α L)) := (azDynamics_good_continuousAt hL0).tendsto.comp hL
  have hf1 : ∃ᶠ t in atTop, path (t + 1) = azDynamics_good Q Γ α (path t) := by
    refine hgood.mono fun t ht => ?_
    obtain ⟨hnγ, _⟩ := azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ (hpos t)
    change azDynamics_next q Q D γ Γ α (path t) (ω t) = _
    unfold azDynamics_next
    rw [ite_eq_left (ht.trans hnγ.le)]
  have hLg : L = azDynamics_good Q Γ α L := tendsto_nhds_unique_of_frequently_eq hshift hgL hf1
  have hLS : L = azDynamics_KQSSG Q Γ α := by
    rcases lt_trichotomy L (azDynamics_KQSSG Q Γ α) with h | h | h
    · have := azDynamics_good_gt hQ0 hΓ hα1 hL0 h; linarith
    · exact h
    · have := azDynamics_good_lt hQ0 hΓ hα1 hL0 h; linarith
  have hsL : Γ * L ^ α < D := by rw [hLS, azDynamics_savings_KQSSG hQ0 hΓ hα1]; exact hfail
  -- near the limit `n* < 1` stays bounded away from `1`
  obtain ⟨_, hnL1⟩ := azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hL0
  have hnL : azDynamics_nK q Q D γ Γ α L < 1 := by
    unfold azDynamics_nK azModel_nStar
    rw [ite_eq_left hsL]
    exact (azModel_nStarFormula_root hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos hL0 α))
      hsL).2.1
  set c := (azDynamics_nK q Q D γ Γ α L + 1) / 2 with hc
  have hc1 : c < 1 := by rw [hc]; linarith
  have hevn : ∀ᶠ t in atTop, azDynamics_nK q Q D γ Γ α (path t) < c :=
    ((azDynamics_nK_continuousAt (q := q) (Q := Q) (γ := γ) hL0 hsL).tendsto.comp hL).eventually
      (gt_mem_nhds (by rw [hc]; linarith))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < 1 - c)
  have hf2 : ∃ᶠ t in atTop, path (t + 1) = azDynamics_bad q Q D γ Γ α (path t) := by
    refine ((hbad m).and_eventually hevn).mono fun t ⟨ht, hnt⟩ => ?_
    change azDynamics_next q Q D γ Γ α (path t) (ω t) = _
    unfold azDynamics_next
    rw [ite_eq_right (not_le.2 (by linarith))]
  have hbL : Tendsto (fun t => azDynamics_bad q Q D γ Γ α (path t)) atTop
      (𝓝 (azDynamics_bad q Q D γ Γ α L)) :=
    (azDynamics_bad_continuousAt hq hqQ hγ1 hD hΓ hL0 hsL).tendsto.comp hL
  have hLb : L = azDynamics_bad q Q D γ Γ α L := tendsto_nhds_unique_of_frequently_eq hshift hbL hf2
  have := azDynamics_bad_lt_good (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hL0
  linarith

/-- Acemoglu, Exercise 17.27(2), MS p. 694 (partial): if (17.54) fails strictly,
`D > Γ^{1/(1−α)} Q^{α/(1−α)}`, and the states are independent and uniform on `[0, 1]`, then the
capital stock almost surely does not converge to any point. -/
theorem exercise_17_27_2 {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Q D γ Γ α K0 : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (hfail : Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) < D) (hK0 : 0 < K0)
    (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W P)
    (hW01 : ∀ t x, W t x ∈ Icc (0 : ℝ) 1)
    (hunif : ∀ t, ∀ a ∈ Icc (0 : ℝ) 1, P (W t ⁻¹' Iic a) = ENNReal.ofReal a) :
    ∀ᵐ x ∂P, ¬ ∃ L, Tendsto (fun t => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) atTop
      (𝓝 L) := by
  have hreal : ∀ t, ∀ a ∈ Icc (0 : ℝ) 1, P.real (W t ⁻¹' Iic a) = a := fun t a ha => by
    rw [Measure.real, hunif t a ha, ENNReal.toReal_ofReal ha.1]
  have h1 := azDynamics_frequently_mem W hWm hind measurableSet_Iic hγ0
    (fun t => hreal t γ ⟨hγ0.le, hγ1.le⟩)
  have h2 : ∀ m : ℕ, ∀ᵐ x ∂P, ∃ᶠ t in atTop, W t x ∈ Ioi (1 - 1 / ((m : ℝ) + 1)) := by
    intro m
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    refine azDynamics_frequently_mem W hWm hind measurableSet_Ioi hm0 (fun t => ?_)
    have hc : W t ⁻¹' Ioi (1 - 1 / ((m : ℝ) + 1)) = (W t ⁻¹' Iic (1 - 1 / ((m : ℝ) + 1)))ᶜ := by
      ext x; simp
    rw [hc, probReal_compl_eq_one_sub ((hWm t) measurableSet_Iic),
      hreal t _ ⟨by linarith, by linarith⟩]
    ring
  filter_upwards [h1, ae_all_iff.2 h2] with x hx1 hx2
  exact azDynamics_path_not_tendsto hq hqQ hγ0.le hγ1 hD hQ hΓ hα hα1 hfail hK0
    (fun t => (hW01 t x).2) (hx1.mono fun _ h => h) (fun m => (hx2 m).mono fun _ h => h)

end AZNoConvergence

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu Ch. 17.6.4: constrained inefficiency in the Acemoglu–Zilibotti model

The planner's problem (17.56) and Proposition 17.12 (Acemoglu, *Introduction to Modern Economic
Growth*, MS pp. 684–687; Exercise 17.29). Allocations are functions `I(j)` on `[0, n]`.

* `azPlanner_objective`, `azPlanner_Feasible`: the objective of (17.56) and its feasible set
  (budget, minimum sizes `I(j) ≥ M(j)` on the open sectors, positive consumption).
* `azPlanner_le_portfolioMax`: relaxation — no feasible allocation with `n` open sectors beats
  the household optimum `V(n)` with the same `n` (Exercise 17.23).
* `azPlanner_eqm_feasible`: the equilibrium allocation of Proposition 17.8 is feasible for the
  planner and attains `V(n*)`.
* `azPlanner_le_eqm_of_le`: allocations with at most `n*` sectors are no better than equilibrium.
* `proposition_17_12_inefficient`: for `s < D` (and `γ > 0`) opening slightly more sectors and
  cross-subsidising them out of the no-minimum-size sectors strictly raises welfare.
* `proposition_17_12_more_sectors`: hence any solution of (17.56) opens strictly more sectors,
  `n^S > n*`.
* `proposition_17_12_waterfilling`, `azPlanner_waterfill_shape`: for given `n` and `X` the
  optimal portfolio has the "water-filling" form (17.57), `I^S(j) = max {M(j), M(j*)}`.
* `proposition_17_12_full`: for `s ≥ D`, `n^S = n* = 1`, `I^S(j) = s` is optimal.
* `exercise_17_29`: the combined statement.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory

section AZEfficiency

/-- The integral over `[0, c]` of a function that is constant on `[0, a]`, `(a, b]` and
`(b, c]`. -/
theorem azPlanner_integral_three {f : ℝ → ℝ} {a b c u v w : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (h1 : EqOn f (fun _ => u) (Icc 0 a)) (h2 : EqOn f (fun _ => v) (Ioc a b))
    (h3 : EqOn f (fun _ => w) (Ioc b c)) :
    IntegrableOn f (Icc 0 c) ∧ ∫ j in Icc 0 c, f j = a * u + (b - a) * v + (c - b) * w := by
  have i1 : IntegrableOn f (Icc 0 a) :=
    (integrableOn_const measure_Icc_lt_top.ne).congr_fun h1.symm measurableSet_Icc
  have i2 : IntegrableOn f (Ioc a b) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun h2.symm measurableSet_Ioc
  have i3 : IntegrableOn f (Ioc b c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun h3.symm measurableSet_Ioc
  have e1 : Icc 0 c = Icc 0 a ∪ Ioc a c := (Icc_union_Ioc_eq_Icc ha (hab.trans hbc)).symm
  have e2 : Ioc a c = Ioc a b ∪ Ioc b c := (Ioc_union_Ioc_eq_Ioc hab hbc).symm
  have d1 : Disjoint (Icc 0 a) (Ioc a c) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  have d2 : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  refine ⟨by rw [e1, e2]; exact i1.union (i2.union i3), ?_⟩
  rw [e1, setIntegral_union d1 measurableSet_Ioc i1 (by rw [e2]; exact i2.union i3), e2,
    setIntegral_union d2 measurableSet_Ioc i2 i3, setIntegral_congr_fun measurableSet_Icc h1,
    setIntegral_congr_fun measurableSet_Ioc h2, setIntegral_congr_fun measurableSet_Ioc h3,
    setIntegral_const, setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le ha,
    Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioc_of_le hbc]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- Acemoglu, objective (17.56), MS p. 685:
`∫₀ⁿ log (q X + Q I(j)) dj + (1 − n) log (q X)`. -/
noncomputable def azPlanner_objective (q Q n X : ℝ) (I : ℝ → ℝ) : ℝ :=
  (∫ j in Icc 0 n, log (q * X + Q * I j)) + (1 - n) * log (q * X)

/-- Feasible allocations for (17.56): `n ∈ [0, 1]`, safe investment `X ≥ 0` (positive unless all
sectors are open), the minimum size `I(j) ≥ M(j)` met in each open sector `j ≤ n`, positive
consumption, integrability, and the budget `X + ∫₀ⁿ I ≤ s`. -/
def azPlanner_Feasible (q Q D γ s n X : ℝ) (I : ℝ → ℝ) : Prop :=
  0 ≤ n ∧ n ≤ 1 ∧ 0 ≤ X ∧ (n < 1 → 0 < X) ∧ (∀ j ∈ Icc 0 n, azModel_M D γ j ≤ I j) ∧
    (∀ j ∈ Icc 0 n, 0 < q * X + Q * I j) ∧ IntegrableOn I (Icc 0 n) ∧
    IntegrableOn (fun j => log (q * X + Q * I j)) (Icc 0 n) ∧ X + ∫ j in Icc 0 n, I j ≤ s

/-- Relaxation: a feasible planner allocation with `n` open sectors yields no more than the
household optimum `V(n)` with the same open set (Exercise 17.23 with `J = [0, n]`). -/
theorem azPlanner_le_portfolioMax {q Q D γ s n X : ℝ} {I : ℝ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hs : 0 < s) (h : azPlanner_Feasible q Q D γ s n X I) :
    azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 n s := by
  obtain ⟨hn0, hn1, hX0, hXpos, hM, hpos, hI, hlog, hbud⟩ := h
  have hQ : 0 < Q := by linarith
  unfold azPlanner_objective
  rcases hn0.lt_or_eq with hn0' | hn0'
  · rcases hn1.lt_or_eq with hn1' | hn1'
    · have hvol : volume.real (Icc (0 : ℝ) n) = n := by
        rw [Real.volume_real_Icc_of_le hn0, sub_zero]
      have hX := hXpos hn1'
      have := exercise_17_23 (RG := 1) (RB := 1) (J := Icc 0 n) hq hqQ one_pos one_pos
        measurableSet_Icc (by rw [hvol]; exact hn0') (by rw [hvol]; exact hn1') hs hX hpos hI
        (by simpa using hlog) hbud
      simpa [hvol] using this
    · -- all sectors open
      subst hn1'
      unfold azModel_portfolioMax
      simp only [sub_self, zero_mul, add_zero, one_mul]
      have hb := mul_pos hQ hs
      have hpt : ∀ j ∈ Icc (0 : ℝ) 1, log (q * X + Q * I j) ≤
          (log (Q * s) + q * X / (Q * s) - 1) + I j / s := by
        intro j hj
        have h := azModel_log_le (hpos j hj) hb
        have e : (q * X + Q * I j) / (Q * s) = q * X / (Q * s) + I j / s := by field_simp
        linarith
      have hc : IntegrableOn (fun _ : ℝ => log (Q * s) + q * X / (Q * s) - 1) (Icc 0 1) :=
        integrableOn_const measure_Icc_lt_top.ne
      have h2 : IntegrableOn (fun j => (log (Q * s) + q * X / (Q * s) - 1) + I j / s) (Icc 0 1) :=
        hc.add (hI.div_const s)
      have hmono := setIntegral_mono_on hlog h2 measurableSet_Icc hpt
      rw [integral_add hc (hI.div_const s), setIntegral_const, integral_div,
        Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul] at hmono
      have hle : q * X ≤ Q * X := mul_le_mul_of_nonneg_right hqQ.le hX0
      have : q * X / (Q * s) + (∫ j in Icc (0 : ℝ) 1, I j) / s ≤ 1 := by
        rw [div_add_div _ _ (by positivity) hs.ne', div_le_one (by positivity)]
        nlinarith
      linarith
  · -- no sector open
    subst hn0'
    have hX := hXpos (by norm_num)
    have hnull : volume (Icc (0 : ℝ) 0) = 0 := by simp
    rw [setIntegral_measure_zero _ hnull] at *
    unfold azModel_portfolioMax
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    have hXs : azModel_Xstar q Q 0 s = s := by unfold azModel_Xstar; simp [hQ.ne']
    rw [hXs]
    exact Real.log_le_log (mul_pos hq hX) (mul_le_mul_of_nonneg_left (by linarith) hq.le)

/-- The interior static equilibrium for `0 < s < D`: `n* ∈ (γ, 1)` and `M(n*) = I*(n*)`. -/
theorem azModel_nStar_interior {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    γ < azModel_nStar q Q D γ s ∧ azModel_nStar q Q D γ s < 1 ∧
      azModel_M D γ (azModel_nStar q Q D γ s) =
        azModel_Istar q Q (azModel_nStar q Q D γ s) s := by
  have heqm := (proposition_17_8 (n := azModel_nStar q Q D γ s) hq hqQ hγ0 hγ1 hD hQ hs).2 rfl
  rw [azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hs] at heqm
  rcases heqm with ⟨_, hDs⟩ | ⟨h1, h2, h3⟩
  · linarith
  · obtain ⟨hγ, _⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
    exact ⟨hγ, h2, h3⟩

/-- Acemoglu, MS p. 685: the equilibrium allocation of Proposition 17.8 (open set `[0, n*]`,
balanced investment `I*(n*)`, safe investment `X*`) is feasible for the planner and attains the
household value `V(n*)`. -/
theorem azPlanner_eqm_feasible {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    azPlanner_Feasible q Q D γ s (azModel_nStar q Q D γ s)
        (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
        (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) ∧
      azPlanner_objective q Q (azModel_nStar q Q D γ s)
          (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
          (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) =
        azModel_portfolioMax q Q 1 1 (azModel_nStar q Q D γ s) s := by
  obtain ⟨hmγ, hm1, hMm⟩ := azModel_nStar_interior hq hqQ hγ0 hγ1 hD hQ hs hsD
  set m := azModel_nStar q Q D γ s with hm
  have hm0 : 0 ≤ m := hγ0.trans hmγ.le
  have hX := azModel_Xstar_pos hq hqQ hm1 hs
  have hQ0 : 0 < Q := by linarith
  have hgood := azModel_portfolio_goodCapital (s := s) hq hqQ hm1.le
  have hbud := azModel_portfolio_budget (s := s) hq hqQ hm1.le
  have hvol : volume.real (Icc (0 : ℝ) m) = m := by rw [Real.volume_real_Icc_of_le hm0, sub_zero]
  refine ⟨⟨hm0, hm1.le, hX.le, fun _ => hX, fun j hj => ?_, fun j _ => ?_,
    integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne, ?_⟩, ?_⟩
  · rw [← hMm]
    exact azModel_M_mono hD.le hγ1 hj.2
  · rw [hgood]; positivity
  · rw [setIntegral_const, hvol, smul_eq_mul]
    linarith
  · unfold azPlanner_objective azModel_portfolioMax
    rw [setIntegral_const, hvol, smul_eq_mul, hgood]
    simp only [one_mul]

/-- Allocations opening at most `n*` sectors are no better than the equilibrium. -/
theorem azPlanner_le_eqm_of_le {q Q D γ s n X : ℝ} {I : ℝ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s)
    (h : azPlanner_Feasible q Q D γ s n X I) (hn : n ≤ azModel_nStar q Q D γ s) :
    azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 (azModel_nStar q Q D γ s) s := by
  have h1 := azPlanner_le_portfolioMax hq hqQ hs h
  obtain ⟨_, hle1⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
  rcases hn.lt_or_eq with hlt | heq
  · have := azModel_portfolioMax_one_strictMono hq hqQ hs h.1 hlt hle1
    linarith
  · calc azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 n s := h1
      _ = _ := by rw [heq]

/-- Acemoglu, Proposition 17.12, MS p. 685 (core of the inefficiency): if `s < D` (not all sectors
can open) and `γ > 0`, the planner can strictly improve on the equilibrium by opening more sectors
`[n*, n* + ε]` at their minimum sizes, financed by investing less in the sectors `[0, γ]` that
have no minimum size requirement (a non-balanced portfolio, cross-subsidisation). -/
theorem proposition_17_12_inefficient {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    ∃ n' X' : ℝ, ∃ I' : ℝ → ℝ, azModel_nStar q Q D γ s < n' ∧
      azPlanner_Feasible q Q D γ s n' X' I' ∧
      azModel_portfolioMax q Q 1 1 (azModel_nStar q Q D γ s) s <
        azPlanner_objective q Q n' X' I' := by
  obtain ⟨hmγ, hm1, hMm⟩ := azModel_nStar_interior hq hqQ hγ0.le hγ1 hD hQ hs hsD
  set m := azModel_nStar q Q D γ s with hm
  have hQ0 : 0 < Q := by linarith
  have hX := azModel_Xstar_pos hq hqQ hm1 hs
  set X := azModel_Xstar q Q m s with hXdef
  set c := azModel_Istar q Q m s with hcdef
  have hc := azModel_Istar_pos (n := m) hq hqQ hm1.le hs
  set d := D / (1 - γ) with hd
  have hd0 : 0 < d := div_pos hD (by linarith)
  set A := q * X + Q * c with hA
  have hAs : A = Q * s := azModel_portfolio_goodCapital hq hqQ hm1.le
  have hbud := azModel_portfolio_budget (s := s) hq hqQ hm1.le
  have hqX : 0 < q * X := mul_pos hq hX
  have hA0 : 0 < A := by rw [hA]; positivity
  -- the first-order gain from opening a marginal sector
  set φ : ℝ → ℝ := fun ε => log (A / (q * X)) - Q * (c + d * ε) / (A - Q * (ε * (c + d * ε) / γ))
    with hφ
  have hφ0 : 0 < φ 0 := by
    simp only [hφ, mul_zero, add_zero, zero_mul, zero_div, sub_zero]
    have h := azModel_log_lt hqX hA0 (by rw [hA]; intro h; linarith [mul_pos hQ0 hc])
    rw [Real.log_div hA0.ne' hqX.ne']
    have e : q * X / A - 1 = -(Q * c / A) := by
      rw [div_sub_one hA0.ne', ← neg_div]
      congr 1
      rw [hA]
      ring
    linarith
  have hφc : ContinuousAt φ 0 := by
    apply ContinuousAt.sub continuousAt_const
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [mul_zero, add_zero, zero_mul, zero_div, sub_zero]
    exact hA0.ne'
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < φ ε := continuousAt_const.eventually_lt hφc hφ0
  have ev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * (c + d * ε) / γ < c := by
    have hψ : ContinuousAt (fun ε : ℝ => ε * (c + d * ε) / γ) 0 := by fun_prop
    have := hψ.eventually_lt continuousAt_const (by simpa using hc)
    exact this
  have ev3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 - m :=
    continuousAt_id.eventually_lt continuousAt_const (by simpa using hm1)
  obtain ⟨ε, hε0, hεφ, hεδ, hε1⟩ := (ev1.and (ev2.and ev3)).exists_gt
  set δ := ε * (c + d * ε) / γ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hγδ : γ * δ = ε * (c + d * ε) := by rw [hδ]; field_simp
  set I' : ℝ → ℝ := fun j => if j ≤ γ then c - δ else if j ≤ m then c else c + d * ε with hI'
  have e1 : EqOn I' (fun _ => c - δ) (Icc 0 γ) := fun j hj => by simp [hI', hj.2]
  have e2 : EqOn I' (fun _ => c) (Ioc γ m) := fun j hj => by
    simp [hI', not_le.2 hj.1, hj.2]
  have e3 : EqOn I' (fun _ => c + d * ε) (Ioc m (m + ε)) := fun j hj => by
    simp [hI', not_le.2 (hmγ.trans hj.1), not_le.2 hj.1]
  obtain ⟨hIint, hIval⟩ := azPlanner_integral_three hγ0.le hmγ.le (by linarith) e1 e2 e3
  obtain ⟨hLint, hLval⟩ := azPlanner_integral_three (f := fun j => log (q * X + Q * I' j))
    (c := m + ε) (u := log (q * X + Q * (c - δ))) (v := log (q * X + Q * c))
    (w := log (q * X + Q * (c + d * ε))) hγ0.le hmγ.le (by linarith)
    (fun j hj => by simp only; rw [e1 hj]) (fun j hj => by simp only; rw [e2 hj])
    (fun j hj => by simp only; rw [e3 hj])
  have hcδ : 0 < c - δ := by linarith
  have hdε := mul_pos hd0 hε0
  clear ev1 ev2 ev3 hφc hφ0
  refine ⟨m + ε, X, I', by linarith, ⟨by linarith, by linarith, hX.le, fun _ => hX,
    fun j hj => ?_, fun j hj => ?_, hIint, hLint, ?_⟩, ?_⟩
  · -- minimum sizes
    by_cases h1 : j ≤ γ
    · rw [azModel_M_of_le hD.le hγ1 h1]
      simp only [hI', h1, ↓reduceIte]
      linarith
    · by_cases h2 : j ≤ m
      · simp only [hI', h1, h2, ↓reduceIte]
        rw [← hMm]
        exact azModel_M_mono hD.le hγ1 h2
      · simp only [hI', h1, h2, ↓reduceIte]
        push Not at h1 h2
        rw [azModel_M_of_ge hD.le hγ1 h1.le, ← hMm, azModel_M_of_ge hD.le hγ1 hmγ.le, ← hd]
        calc d * (j - γ) ≤ d * ((m - γ) + ε) :=
              mul_le_mul_of_nonneg_left (by linarith [hj.2]) hd0.le
          _ = d * (m - γ) + d * ε := by ring
  · -- positive consumption
    have hle : c - δ ≤ I' j := by
      simp only [hI']
      split_ifs <;> linarith
    linarith [mul_le_mul_of_nonneg_left hle hQ0.le, mul_pos hQ0 hcδ]
  · -- budget
    rw [hIval]
    have e : γ * (c - δ) + (m - γ) * c + (m + ε - m) * (c + d * ε) = m * c := by
      linear_combination (-1 : ℝ) * hγδ
    rw [e]
    linarith
  · -- welfare comparison
    unfold azPlanner_objective azModel_portfolioMax
    rw [hLval]
    simp only [one_mul]
    rw [← hAs]
    have hAδ : 0 < A - Q * δ := by rw [hA]; linarith [mul_pos hQ0 hcδ]
    have r1 : q * X + Q * (c - δ) = A - Q * δ := by rw [hA]; ring
    have r2 : q * X + Q * c = A := hA.symm
    have r3 : q * X + Q * (c + d * ε) = A + Q * (d * ε) := by rw [hA]; ring
    rw [r1, r2, r3]
    have b1 := azModel_log_le hA0 hAδ
    have b2 : log A ≤ log (A + Q * (d * ε)) :=
      Real.log_le_log hA0 (by linarith [mul_pos hQ0 hdε])
    have hfrac : A / (A - Q * δ) - 1 = Q * δ / (A - Q * δ) := by
      field_simp
      ring
    have key : γ * (Q * δ / (A - Q * δ)) = ε * (Q * (c + d * ε) / (A - Q * δ)) := by
      rw [show ε * (Q * (c + d * ε) / (A - Q * δ)) = Q * (ε * (c + d * ε)) / (A - Q * δ) by ring,
        ← hγδ]
      ring
    have hφε : 0 < log (A / (q * X)) - Q * (c + d * ε) / (A - Q * δ) := hεφ
    rw [Real.log_div hA0.ne' hqX.ne'] at hφε
    have hprod := mul_pos hε0 hφε
    have b1' := mul_le_mul_of_nonneg_left (show log A ≤ log (A - Q * δ) +
      Q * δ / (A - Q * δ) by linarith) hγ0.le
    have b2' := mul_le_mul_of_nonneg_left b2 hε0.le
    have hgoal : γ * log (A - Q * δ) + (m - γ) * log A + (m + ε - m) * log (A + Q * (d * ε)) +
        (1 - (m + ε)) * log (q * X) - (m * log A + (1 - m) * log (q * X)) =
        γ * log (A - Q * δ) - γ * log A + ε * log (A + Q * (d * ε)) - ε * log (q * X) := by ring
    have e1' : γ * (log (A - Q * δ) + Q * δ / (A - Q * δ)) =
        γ * log (A - Q * δ) + γ * (Q * δ / (A - Q * δ)) := by ring
    have e2' : ε * (log A - log (q * X) - Q * (c + d * ε) / (A - Q * δ)) =
        ε * log A - ε * log (q * X) - ε * (Q * (c + d * ε) / (A - Q * δ)) := by ring
    linarith

/-- Acemoglu, Proposition 17.12, first bullet, MS p. 685: if `s < D` (and `γ > 0`), any solution
of the planner's problem (17.56) opens strictly more sectors than the equilibrium,
`n^S[K] > n*[K]`. (Existence and uniqueness of the planner's optimum are not formalised.) -/
theorem proposition_17_12_more_sectors {q Q D γ s n X : ℝ} {I : ℝ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (hsD : s < D) (hfeas : azPlanner_Feasible q Q D γ s n X I)
    (hopt : ∀ n' X' I', azPlanner_Feasible q Q D γ s n' X' I' →
      azPlanner_objective q Q n' X' I' ≤ azPlanner_objective q Q n X I) :
    azModel_nStar q Q D γ s < n := by
  by_contra hle
  push Not at hle
  obtain ⟨n', X', I', _, hf', hlt⟩ := proposition_17_12_inefficient hq hqQ hγ0 hγ1 hD hQ hs hsD
  have h1 := azPlanner_le_eqm_of_le hq hqQ hγ1 hD hs hfeas hle
  have h2 := hopt n' X' I' hf'
  linarith

/-- Acemoglu, (17.57) and Figure 17.5, MS pp. 685–686: for given `n` and `X`, the "water-filling"
portfolio `I°(j) = max {M(j), λ}` is optimal among all portfolios meeting the minimum sizes with
no larger total investment: sectors with small minimum sizes receive the common amount `λ` and
the others exactly their minimum size. -/
theorem proposition_17_12_waterfilling {q Q D γ n X lam : ℝ} {I : ℝ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hc : 0 < q * X + Q * lam)
    (hM : ∀ j ∈ Icc 0 n, azModel_M D γ j ≤ I j) (hpos : ∀ j ∈ Icc 0 n, 0 < q * X + Q * I j)
    (hI : IntegrableOn I (Icc 0 n)) (hlog : IntegrableOn (fun j => log (q * X + Q * I j)) (Icc 0 n))
    (hbud : ∫ j in Icc 0 n, I j ≤ ∫ j in Icc 0 n, max (azModel_M D γ j) lam) :
    ∫ j in Icc 0 n, log (q * X + Q * I j) ≤
      ∫ j in Icc 0 n, log (q * X + Q * max (azModel_M D γ j) lam) := by
  have hQ : 0 < Q := by linarith
  have hMc : Continuous (azModel_M D γ) := by unfold azModel_M; fun_prop
  have hIo : Continuous (fun j => max (azModel_M D γ j) lam) := hMc.max continuous_const
  have hapos : ∀ j, 0 < q * X + Q * max (azModel_M D γ j) lam := fun j => by
    nlinarith [le_max_right (azModel_M D γ j) lam]
  have hIoint : IntegrableOn (fun j => max (azModel_M D γ j) lam) (Icc 0 n) :=
    hIo.integrableOn_Icc
  have hLoint : IntegrableOn (fun j => log (q * X + Q * max (azModel_M D γ j) lam)) (Icc 0 n) :=
    ((continuous_const.add (continuous_const.mul hIo)).log fun j => (hapos j).ne').integrableOn_Icc
  set k := Q / (q * X + Q * lam) with hk
  have hk0 : 0 < k := div_pos hQ hc
  have hpt : ∀ j ∈ Icc 0 n, log (q * X + Q * I j) ≤
      log (q * X + Q * max (azModel_M D γ j) lam) + k * (I j - max (azModel_M D γ j) lam) := by
    intro j hj
    have h := azModel_log_le (hpos j hj) (hapos j)
    have e : (q * X + Q * I j) / (q * X + Q * max (azModel_M D γ j) lam) - 1 =
        Q * (I j - max (azModel_M D γ j) lam) / (q * X + Q * max (azModel_M D γ j) lam) := by
      field_simp [(hapos j).ne']
      ring
    have hb : Q * (I j - max (azModel_M D γ j) lam) / (q * X + Q * max (azModel_M D γ j) lam) ≤
        k * (I j - max (azModel_M D γ j) lam) := by
      rcases le_total (azModel_M D γ j) lam with hle | hle
      · rw [max_eq_right hle, hk]
        field_simp
        rfl
      · rw [max_eq_left hle, hk]
        have hnn : 0 ≤ I j - azModel_M D γ j := by linarith [hM j hj]
        have hden : q * X + Q * lam ≤ q * X + Q * azModel_M D γ j := by nlinarith
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg hQ.le hnn) hc hden
    linarith
  have hint3 : IntegrableOn (fun j => k * (I j - max (azModel_M D γ j) lam)) (Icc 0 n) :=
    (hI.sub hIoint).const_mul k
  have hint2 : IntegrableOn (fun j => log (q * X + Q * max (azModel_M D γ j) lam) +
      k * (I j - max (azModel_M D γ j) lam)) (Icc 0 n) := hLoint.add hint3
  have hmono := setIntegral_mono_on hlog hint2 measurableSet_Icc hpt
  rw [integral_add hLoint hint3, integral_const_mul, integral_sub hI hIoint] at hmono
  have : k * ((∫ j in Icc 0 n, I j) - ∫ j in Icc 0 n, max (azModel_M D γ j) lam) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith)
  linarith

/-- The shape (17.57) of the water-filling portfolio with `λ = M(j*)`: `I°(j) = M(j*)` for
`j ≤ j*` and `I°(j) = M(j)` for `j ≥ j*` (Figure 17.5). -/
theorem azPlanner_waterfill_shape {D γ jstar j : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) :
    (j ≤ jstar → max (azModel_M D γ j) (azModel_M D γ jstar) = azModel_M D γ jstar) ∧
      (jstar ≤ j → max (azModel_M D γ j) (azModel_M D γ jstar) = azModel_M D γ j) :=
  ⟨fun h => max_eq_right (azModel_M_mono hD hγ1 h),
    fun h => max_eq_left (azModel_M_mono hD hγ1 h)⟩

/-- Acemoglu, Proposition 17.12, second bullet, MS p. 685: if `s ≥ D`, the planner opens all
sectors and invests `I^S(j) = s` in each, which is also the equilibrium allocation
(`n* = 1`). -/
theorem proposition_17_12_full {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hDs : D ≤ s) :
    azPlanner_Feasible q Q D γ s 1 0 (fun _ => s) ∧
      (∀ n X I, azPlanner_Feasible q Q D γ s n X I →
        azPlanner_objective q Q n X I ≤ azPlanner_objective q Q 1 0 (fun _ => s)) ∧
      azModel_nStar q Q D γ s = 1 := by
  have hs : 0 < s := hD.trans_le hDs
  have hQ : 0 < Q := by linarith
  have hval : azPlanner_objective q Q 1 0 (fun _ => s) = log (Q * s) := by
    unfold azPlanner_objective
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp
  refine ⟨⟨zero_le_one, le_rfl, le_rfl, fun h => absurd h (lt_irrefl 1), fun j hj => ?_,
    fun j _ => by simp only [mul_zero, zero_add]; positivity,
    integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne, ?_⟩,
    fun n X I h => ?_, (azModel_nStar_eq_one_iff hq hqQ hγ1 hD hs).2 hDs⟩
  · have := azModel_M_mono hD.le hγ1 hj.2
    rw [azModel_M_one hD.le hγ1] at this
    linarith
  · rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp
  · rw [hval]
    have h1 := azPlanner_le_portfolioMax hq hqQ hs h
    have hV1 : azModel_portfolioMax q Q 1 1 1 s = log (Q * s) := by
      unfold azModel_portfolioMax; simp
    rcases h.2.1.lt_or_eq with hlt | heq
    · have := azModel_portfolioMax_one_strictMono hq hqQ hs h.1 hlt le_rfl
      linarith
    · calc azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 n s := h1
        _ = log (Q * s) := by rw [heq, hV1]

/-- Acemoglu, Exercise 17.29, MS p. 694: when not all sectors can be active (`s < D`, `γ > 0`) the
equilibrium allocation (balanced portfolio on `[0, n*]`) is feasible but not optimal for the
planner, and every planner optimum opens more than `n*` sectors. -/
theorem exercise_17_29 {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    azPlanner_Feasible q Q D γ s (azModel_nStar q Q D γ s)
        (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
        (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) ∧
      (∃ n' X' : ℝ, ∃ I' : ℝ → ℝ, azPlanner_Feasible q Q D γ s n' X' I' ∧
        azPlanner_objective q Q (azModel_nStar q Q D γ s)
            (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
            (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) <
          azPlanner_objective q Q n' X' I') ∧
      (∀ n X I, azPlanner_Feasible q Q D γ s n X I →
        (∀ n' X' I', azPlanner_Feasible q Q D γ s n' X' I' →
          azPlanner_objective q Q n' X' I' ≤ azPlanner_objective q Q n X I) →
        azModel_nStar q Q D γ s < n) := by
  obtain ⟨hf, hv⟩ := azPlanner_eqm_feasible hq hqQ hγ0.le hγ1 hD hQ hs hsD
  obtain ⟨n', X', I', _, hf', hlt⟩ := proposition_17_12_inefficient hq hqQ hγ0 hγ1 hD hQ hs hsD
  exact ⟨hf, ⟨n', X', I', hf', by rw [hv]; exact hlt⟩, fun n X I h hopt =>
    proposition_17_12_more_sectors hq hqQ hγ0 hγ1 hD hQ hs hsD h hopt⟩

end AZEfficiency

end Acemoglu.StochasticGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu Ch. 17.6: Exercises 17.22 and 17.30, and Proposition 17.13

Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 687–688, 693–695.

* `exercise_17_22_i`: for given savings, expected next-period capital is at most `Q s`, the
  capital under full diversification (all savings in risky sectors, all sectors open); it is
  strictly lower whenever some savings are held in the safe asset.
* `exercise_17_22_leontief_limit`: in the extreme-risk-aversion (min-utility) limit, where
  equilibrium requires `c₁ = c₂ = α K'^α`, the economy with only the safe technology `q` ends
  with *less* capital than the fully diversified one (`w = K'/q + α K'^α` versus
  `w = K'/Q + α K'^α`). The counterexample asked for in the hint is not constructed (see the
  notes).
* `exercise_17_30_1`: Bertrand competition between intermediaries forces the share price of every
  active project to `1`.
* `azEx_expectedUtility`, `azEx_expectedUtility_swap`, `exercise_17_30_2`: with `N` projects
  paying `Q` independently with probability `pr ∈ (0, 1)` and strictly concave `v`, any optimal
  portfolio invests equally in all projects.
* `proposition_17_13_complex_security`: what the text defines of §17.6.5 — a coalition offering
  a complex security paying `q X' + Q I'(j)` in state `j` can make every saver better off than in
  equilibrium. The intermediation game of Proposition 17.13 is not defined in the text and is
  not formalised.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Finset

section AZExercises

/-- Acemoglu, Exercise 17.22, first step of the hint, MS p. 694: for given savings `s`, a
portfolio with safe holding `X ≥ 0` and risky holding `I ≥ 0` in each of `n ∈ [0, 1]` open
sectors (`X + n I ≤ s`) produces expected capital `n (q X + Q I) + (1 − n) q X ≤ Q s`, the
capital under full diversification; the inequality is strict if `X > 0`. -/
theorem exercise_17_22_i {q Q n s X I : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hX : 0 ≤ X) (hbud : X + n * I ≤ s) :
    n * (q * X + Q * I) + (1 - n) * (q * X) ≤ Q * s ∧
      (0 < X → n * (q * X + Q * I) + (1 - n) * (q * X) < Q * s) := by
  have hQ : 0 < Q := by linarith
  have e : n * (q * X + Q * I) + (1 - n) * (q * X) = q * X + Q * (n * I) := by ring
  rw [e]
  have h1 : Q * (X + n * I) ≤ Q * s := mul_le_mul_of_nonneg_left hbud hQ.le
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hqQ.le hX], fun hXp => ?_⟩
  nlinarith [mul_lt_mul_of_pos_right hqQ hXp]

/-- Acemoglu, Exercise 17.22, MS p. 694, extreme risk aversion: in the min-utility limit the
equilibrium conditions are `w = K'/ρ + α K'^α` (consumption equalised, `c₂ = α K'^α`), with
`ρ = Q` under full diversification and `ρ = q` when only the safe technology is held (extremely
risk-averse households hold no risky asset when `n < 1`). Then the limited-diversification
economy accumulates strictly less capital. -/
theorem exercise_17_22_leontief_limit {q Q α w kF kL : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hα : 0 < α) (hkF : 0 < kF) (hkL : 0 < kL) (hF : w = kF / Q + α * kF ^ α)
    (hL : w = kL / q + α * kL ^ α) : kL < kF := by
  by_contra hle
  push Not at hle
  have hQ : 0 < Q := by linarith
  have h1 : kF / Q ≤ kL / Q := div_le_div_of_nonneg_right hle hQ.le
  have h2 : kL / Q < kL / q := div_lt_div_of_pos_left hkL hq hqQ
  have h3 : kF ^ α ≤ kL ^ α := Real.rpow_le_rpow hkF.le hle hα.le
  nlinarith

/-- Acemoglu, Exercise 17.30(1), MS p. 695: with Bertrand competition and free entry among
intermediaries, an active project (`K > 0`) has share price `p = 1`: a price below `1` makes
losses, and at a price above `1` a rival could undercut at any `p' ∈ (1, p)` and make positive
profits `(p' − 1) K`. -/
theorem exercise_17_30_1 {p K : ℝ} (hK : 0 < K) (hloss : 0 ≤ (p - 1) * K)
    (hnodev : ∀ p', 1 < p' → p' < p → (p' - 1) * K ≤ 0) : p = 1 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    push Not at h
    nlinarith
  rcases hp1.lt_or_eq with hlt | heq
  · have := hnodev ((1 + p) / 2) (by linarith) (by linarith)
    nlinarith
  · exact heq.symm

/-- Expected utility from a portfolio over `N` projects that pay `Q` per unit independently with
probability `pr` (states `ξ : Fin N → Bool`), plus `q X` from the safe technology. -/
noncomputable def azEx_expectedUtility (N : ℕ) (pr q Q X : ℝ) (v : ℝ → ℝ) (K : Fin N → ℝ) : ℝ :=
  ∑ ξ : Fin N → Bool, (∏ i, if ξ i then pr else 1 - pr) *
    v (q * X + Q * ∑ i, if ξ i then K i else 0)

/-- Expected utility is invariant under relabelling the (symmetric, independent) projects. -/
theorem azEx_expectedUtility_swap {N : ℕ} (pr q Q X : ℝ) (v : ℝ → ℝ) (K : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    azEx_expectedUtility N pr q Q X v (K ∘ σ) = azEx_expectedUtility N pr q Q X v K := by
  unfold azEx_expectedUtility
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun η => η ∘ σ.symm
      invFun := fun η => η ∘ σ
      left_inv := fun η => by funext k; simp
      right_inv := fun η => by funext k; simp }
  refine Fintype.sum_equiv e _ _ (fun ξ => ?_)
  have h1 : (∏ i, if ξ i then pr else 1 - pr) = ∏ i, if (e ξ) i then pr else 1 - pr := by
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    exact (Equiv.prod_comp σ.symm (fun i => if ξ i then pr else 1 - pr)).symm
  have h2 : (∑ i, if ξ i then (K ∘ σ) i else 0) = ∑ i, if (e ξ) i then K i else 0 := by
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun i => if ξ (σ.symm i) then K i else 0)]
    simp
  rw [h1, h2]

/-- Acemoglu, Exercise 17.30(2), MS p. 695 (finitely many projects): if project returns are
independent and identically distributed (pay `Q` with probability `pr ∈ (0, 1)`) and `v` is strictly
concave, then any optimal allocation `K` of a given total across the projects is balanced,
`K(j) = K(j')`. -/
theorem exercise_17_30_2 {N : ℕ} {pr q Q X : ℝ} {v : ℝ → ℝ} (hp0 : 0 < pr) (hp1 : pr < 1)
    (hQ : Q ≠ 0) (hv : StrictConcaveOn ℝ univ v) (K : Fin N → ℝ)
    (hopt : ∀ K' : Fin N → ℝ, ∑ i, K' i = ∑ i, K i →
      azEx_expectedUtility N pr q Q X v K' ≤ azEx_expectedUtility N pr q Q X v K) :
    ∀ i j, K i = K j := by
  intro i j
  by_contra hne
  set σ := Equiv.swap i j with hσ
  set K' : Fin N → ℝ := K ∘ σ with hK'
  set M : Fin N → ℝ := fun k => (K k + K' k) / 2 with hM
  have hsumK' : ∑ k, K' k = ∑ k, K k := Equiv.sum_comp σ K
  have hsumM : ∑ k, M k = ∑ k, K k := by
    simp only [hM, ← Finset.sum_div, Finset.sum_add_distrib, hsumK']
    ring
  have hEU' : azEx_expectedUtility N pr q Q X v K' = azEx_expectedUtility N pr q Q X v K :=
    azEx_expectedUtility_swap pr q Q X v K σ
  have hw : ∀ ξ : Fin N → Bool, 0 < ∏ i, if ξ i then pr else 1 - pr := fun ξ =>
    Finset.prod_pos fun i _ => by split_ifs <;> linarith
  have hmid : ∀ ξ : Fin N → Bool,
      (v (q * X + Q * ∑ k, if ξ k then K k else 0) +
        v (q * X + Q * ∑ k, if ξ k then K' k else 0)) / 2 ≤
      v (q * X + Q * ∑ k, if ξ k then M k else 0) := by
    intro ξ
    have e : q * X + Q * ∑ k, (if ξ k then M k else 0) =
        (1 / 2 : ℝ) • (q * X + Q * ∑ k, if ξ k then K k else 0) +
          (1 / 2 : ℝ) • (q * X + Q * ∑ k, if ξ k then K' k else 0) := by
      simp only [hM, smul_eq_mul]
      have : ∀ k, (if ξ k then (K k + K' k) / 2 else 0) =
          ((if ξ k then K k else 0) + (if ξ k then K' k else 0)) / 2 := fun k => by
        split_ifs <;> ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    rw [e]
    have := hv.concaveOn.2 (mem_univ (q * X + Q * ∑ k, if ξ k then K k else 0))
      (mem_univ (q * X + Q * ∑ k, if ξ k then K' k else 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this ⊢
    linarith
  -- strict at the state where only project `i` pays off
  set ξ₀ : Fin N → Bool := fun k => decide (k = i) with hξ₀
  have hs1 : (∑ k, if ξ₀ k then K k else 0) = K i := by
    simp [hξ₀]
  have hs2 : (∑ k, if ξ₀ k then K' k else 0) = K j := by
    simp [hξ₀, hK', hσ]
  have hstrict : (v (q * X + Q * ∑ k, if ξ₀ k then K k else 0) +
        v (q * X + Q * ∑ k, if ξ₀ k then K' k else 0)) / 2 <
      v (q * X + Q * ∑ k, if ξ₀ k then M k else 0) := by
    have e : q * X + Q * ∑ k, (if ξ₀ k then M k else 0) =
        (1 / 2 : ℝ) • (q * X + Q * K i) + (1 / 2 : ℝ) • (q * X + Q * K j) := by
      have : (∑ k, if ξ₀ k then M k else 0) = M i := by simp [hξ₀]
      rw [this]
      simp only [hM, hK', Function.comp_apply, hσ, Equiv.swap_apply_left, smul_eq_mul]
      ring
    rw [hs1, hs2, e]
    have hneq : q * X + Q * K i ≠ q * X + Q * K j := by
      intro h
      apply hne
      have : Q * K i = Q * K j := by linarith
      exact mul_left_cancel₀ hQ this
    have := hv.2 (mem_univ (q * X + Q * K i)) (mem_univ (q * X + Q * K j)) hneq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this ⊢
    linarith
  have hgt : azEx_expectedUtility N pr q Q X v K < azEx_expectedUtility N pr q Q X v M := by
    have hsum : (azEx_expectedUtility N pr q Q X v K + azEx_expectedUtility N pr q Q X v K') / 2 <
        azEx_expectedUtility N pr q Q X v M := by
      unfold azEx_expectedUtility
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_lt_sum
      · intro ξ _
        have := mul_le_mul_of_nonneg_left (hmid ξ) (hw ξ).le
        linarith
      · exact ⟨ξ₀, mem_univ _, by
          have := mul_lt_mul_of_pos_left hstrict (hw ξ₀)
          linarith⟩
    rw [hEU'] at hsum
    linarith
  have := hopt M hsumM
  linarith

/-- Acemoglu, §17.6.5 and Proposition 17.13, MS pp. 687–688, the part defined in the text: when
`s < D` (and `γ > 0`), a financial coalition collecting all savings could offer a complex security
paying `q X' + Q I'(j)` in state `j` that every saver prefers to the equilibrium portfolio (the
planner's improvement of Proposition 17.12). The intermediation game and its equilibria
(Proposition 17.13 proper, Acemoglu–Zilibotti 1997) are not defined in the book and are not
formalised. -/
theorem proposition_17_13_complex_security {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (hsD : s < D) :
    ∃ n' X' : ℝ, ∃ I' : ℝ → ℝ, azPlanner_Feasible q Q D γ s n' X' I' ∧
      azPlanner_objective q Q (azModel_nStar q Q D γ s)
          (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
          (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) <
        azPlanner_objective q Q n' X' I' :=
  (exercise_17_29 hq hqQ hγ0 hγ1 hD hQ hs hsD).2.1

end AZExercises

end Acemoglu.StochasticGrowth

set_option linter.style.longLine false
#print axioms Acemoglu.StochasticGrowth.brockMirman_SX
#print axioms Acemoglu.StochasticGrowth.brockMirman_SX_convex
#print axioms Acemoglu.StochasticGrowth.brockMirman_mem
#print axioms Acemoglu.StochasticGrowth.brockMirman_ext
#print axioms Acemoglu.StochasticGrowth.brockMirman_pt
#print axioms Acemoglu.StochasticGrowth.brockMirman_pt_apply
#print axioms Acemoglu.StochasticGrowth.brockMirman_pt_self
#print axioms Acemoglu.StochasticGrowth.brockMirman_pt_continuous
#print axioms Acemoglu.StochasticGrowth.brockMirman_coord_continuous
#print axioms Acemoglu.StochasticGrowth.brockMirman_lt_iff
#print axioms Acemoglu.StochasticGrowth.brockMirman_le_iff
#print axioms Acemoglu.StochasticGrowth.brockMirman_res
#print axioms Acemoglu.StochasticGrowth.brockMirman_G
#print axioms Acemoglu.StochasticGrowth.brockMirman_U
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.mk
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.delta_nonneg
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.delta_le_one
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.kbar_nonneg
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.u_cont
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.u_strictMono
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.u_concave
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.f_cont
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.f_strictMono
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.f_strictConcave
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.f_nonneg
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.f_strictMono_z
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp.kbar_max
#print axioms Acemoglu.StochasticGrowth.brockMirman_res_nonneg
#print axioms Acemoglu.StochasticGrowth.brockMirman_res_strictMono
#print axioms Acemoglu.StochasticGrowth.brockMirman_res_strictConcave
#print axioms Acemoglu.StochasticGrowth.brockMirman_res_mono_z
#print axioms Acemoglu.StochasticGrowth.brockMirman_res_le
#print axioms Acemoglu.StochasticGrowth.brockMirman_res_continuous
#print axioms Acemoglu.StochasticGrowth.brockMirman_assumption_16_2
#print axioms Acemoglu.StochasticGrowth.brockMirman_cmb_apply
#print axioms Acemoglu.StochasticGrowth.brockMirman_assumption_16_3
#print axioms Acemoglu.StochasticGrowth.brockMirman_assumption_16_4
#print axioms Acemoglu.StochasticGrowth.brockMirman_assumption_16_6
#print axioms Acemoglu.StochasticGrowth.proposition_17_1
#print axioms Acemoglu.StochasticGrowth.brockMirman_argmax_le
#print axioms Acemoglu.StochasticGrowth.brockMirman_foc
#print axioms Acemoglu.StochasticGrowth.brockMirman_foc_strict
#print axioms Acemoglu.StochasticGrowth.brockMirman_rhs_eq
#print axioms Acemoglu.StochasticGrowth.brockMirman_policy_spec
#print axioms Acemoglu.StochasticGrowth.brockMirman_rhs_le
#print axioms Acemoglu.StochasticGrowth.brockMirman_policy_le
#print axioms Acemoglu.StochasticGrowth.proposition_17_2_mono_k
#print axioms Acemoglu.StochasticGrowth.brockMirman_policy_lt
#print axioms Acemoglu.StochasticGrowth.proposition_17_2_strict_k
#print axioms Acemoglu.StochasticGrowth.brockMirman_IsIID
#print axioms Acemoglu.StochasticGrowth.brockMirman_IsIID_E
#print axioms Acemoglu.StochasticGrowth.proposition_17_2_iid
#print axioms Acemoglu.StochasticGrowth.proposition_17_2_iid_strict
#print axioms Acemoglu.StochasticGrowth.brockMirman_cmb_pt
#print axioms Acemoglu.StochasticGrowth.brockMirman_slice_strictConcave
#print axioms Acemoglu.StochasticGrowth.brockMirman_W_strictConcave
#print axioms Acemoglu.StochasticGrowth.brockMirman_cons_le
#print axioms Acemoglu.StochasticGrowth.exercise_17_1
#print axioms Acemoglu.StochasticGrowth.exercise_17_4_2
#print axioms Acemoglu.StochasticGrowth.brockMirman_envelope
#print axioms Acemoglu.StochasticGrowth.proposition_17_1_deriv
#print axioms Acemoglu.StochasticGrowth.brockMirman_bellman_foc
#print axioms Acemoglu.StochasticGrowth.equation_17_5
#print axioms Acemoglu.StochasticGrowth.equation_17_6
#print axioms Acemoglu.StochasticGrowth.brockMirman_Hyp_instance
#print axioms Acemoglu.StochasticGrowth.brockMirman_logSaving
#print axioms Acemoglu.StochasticGrowth.brockMirman_logSaving_lt
#print axioms Acemoglu.StochasticGrowth.brockMirman_logSaving_mem
#print axioms Acemoglu.StochasticGrowth.brockMirman_logSaving_cons
#print axioms Acemoglu.StochasticGrowth.brockMirman_logRHS
#print axioms Acemoglu.StochasticGrowth.brockMirman_logBellman
#print axioms Acemoglu.StochasticGrowth.brockMirman_E_affine
#print axioms Acemoglu.StochasticGrowth.brockMirman_logBellman_of
#print axioms Acemoglu.StochasticGrowth.brockMirman_linear_system
#print axioms Acemoglu.StochasticGrowth.brockMirman_logBellman_pos
#print axioms Acemoglu.StochasticGrowth.brockMirman_logBellman_value
#print axioms Acemoglu.StochasticGrowth.brockMirman_detChain
#print axioms Acemoglu.StochasticGrowth.brockMirman_detChain_isTransition
#print axioms Acemoglu.StochasticGrowth.brockMirman_detChain_E
#print axioms Acemoglu.StochasticGrowth.brockMirman_detChain_monotone
#print axioms Acemoglu.StochasticGrowth.brockMirman_logPolicy
#print axioms Acemoglu.StochasticGrowth.brockMirman_euler178
#print axioms Acemoglu.StochasticGrowth.brockMirman_euler_term
#print axioms Acemoglu.StochasticGrowth.equation_17_8
#print axioms Acemoglu.StochasticGrowth.example_17_1_unbounded
#print axioms Acemoglu.StochasticGrowth.brockMirman_guess
#print axioms Acemoglu.StochasticGrowth.equation_17_9
#print axioms Acemoglu.StochasticGrowth.exercise_17_5_1
#print axioms Acemoglu.StochasticGrowth.example_17_1_B1
#print axioms Acemoglu.StochasticGrowth.brockMirman_E_const_add_mul
#print axioms Acemoglu.StochasticGrowth.brockMirman_logSystem
#print axioms Acemoglu.StochasticGrowth.example_17_1
#print axioms Acemoglu.StochasticGrowth.exercise_17_5_2
#print axioms Acemoglu.StochasticGrowth.brockMirman_next3
#print axioms Acemoglu.StochasticGrowth.brockMirman_next3_mono
#print axioms Acemoglu.StochasticGrowth.brockMirman_z3
#print axioms Acemoglu.StochasticGrowth.exercise_17_5_2_printed_false
#print axioms Acemoglu.StochasticGrowth.brockMirman_alphaZ
#print axioms Acemoglu.StochasticGrowth.brockMirman_alphaZ_mem
#print axioms Acemoglu.StochasticGrowth.brockMirman_cexV
#print axioms Acemoglu.StochasticGrowth.brockMirman_cex_identity
#print axioms Acemoglu.StochasticGrowth.proposition_17_2_crossing_example
#print axioms Acemoglu.StochasticGrowth.exercise_17_6
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_1_log
#print axioms Acemoglu.StochasticGrowth.brockMirman_path
#print axioms Acemoglu.StochasticGrowth.brockMirman_path_pos
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_1_forget
#print axioms Acemoglu.StochasticGrowth.brockMirman_kSS
#print axioms Acemoglu.StochasticGrowth.brockMirman_log_kSS
#print axioms Acemoglu.StochasticGrowth.brockMirman_kSS_pos
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_1_grow
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_1_decline
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_1_invariant
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_1_contract
#print axioms Acemoglu.StochasticGrowth.brockMirman_stayChain
#print axioms Acemoglu.StochasticGrowth.brockMirman_stayChain_isTransition
#print axioms Acemoglu.StochasticGrowth.brockMirman_lastState_const
#print axioms Acemoglu.StochasticGrowth.exercise_17_7_2
#print axioms Acemoglu.StochasticGrowth.brockMirman_eulerDelta
#print axioms Acemoglu.StochasticGrowth.exercise_17_8
#print axioms Acemoglu.StochasticGrowth.brockMirman_solow
#print axioms Acemoglu.StochasticGrowth.exercise_17_3_loglinear
#print axioms Acemoglu.StochasticGrowth.exercise_17_3_optimal
#print axioms Acemoglu.StochasticGrowth.exercise_17_3_mono
#print axioms Acemoglu.StochasticGrowth.stochEqm_nodeSum_pow
#print axioms Acemoglu.StochasticGrowth.stochEqm_p0
#print axioms Acemoglu.StochasticGrowth.stochEqm_R0
#print axioms Acemoglu.StochasticGrowth.stochEqm_w0
#print axioms Acemoglu.StochasticGrowth.equation_17_12
#print axioms Acemoglu.StochasticGrowth.equation_17_13
#print axioms Acemoglu.StochasticGrowth.equation_17_15
#print axioms Acemoglu.StochasticGrowth.equation_17_16
#print axioms Acemoglu.StochasticGrowth.equation_17_17
#print axioms Acemoglu.StochasticGrowth.stochEqm_netSpend
#print axioms Acemoglu.StochasticGrowth.equation_17_10
#print axioms Acemoglu.StochasticGrowth.stochEqm_util
#print axioms Acemoglu.StochasticGrowth.stochEqm_IsCE
#print axioms Acemoglu.StochasticGrowth.equation_17_18
#print axioms Acemoglu.StochasticGrowth.stochEqm_telescope
#print axioms Acemoglu.StochasticGrowth.stochEqm_exhaust_iff
#print axioms Acemoglu.StochasticGrowth.stochEqm_exhaust_iff_tvc
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_decentralise
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_household
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_household_tsum
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_firm
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_firm_crs
#print axioms Acemoglu.StochasticGrowth.stochEqm_firm_value_printed
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_optimal
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_of_optimal
#print axioms Acemoglu.StochasticGrowth.proposition_17_3
#print axioms Acemoglu.StochasticGrowth.exercise_17_13
#print axioms Acemoglu.StochasticGrowth.proposition_17_3_instance
#print axioms Acemoglu.StochasticGrowth.stochEqm_printed_budget_fails
#print axioms Acemoglu.StochasticGrowth.equation_17_10_printed_false
#print axioms Acemoglu.StochasticGrowth.stochEqm_pbar
#print axioms Acemoglu.StochasticGrowth.stochEqm_Rseq
#print axioms Acemoglu.StochasticGrowth.equation_17_21
#print axioms Acemoglu.StochasticGrowth.exercise_17_16
#print axioms Acemoglu.StochasticGrowth.equation_17_20
#print axioms Acemoglu.StochasticGrowth.stochEqm_seq_euler
#print axioms Acemoglu.StochasticGrowth.stochEqm_seqBudget
#print axioms Acemoglu.StochasticGrowth.exercise_17_14
#print axioms Acemoglu.StochasticGrowth.exercise_17_12
#print axioms Acemoglu.StochasticGrowth.exercise_17_12_firm
#print axioms Acemoglu.StochasticGrowth.exercise_17_9_1
#print axioms Acemoglu.StochasticGrowth.exercise_17_9_2
#print axioms Acemoglu.StochasticGrowth.rbc_logRHS
#print axioms Acemoglu.StochasticGrowth.rbc_logBellman
#print axioms Acemoglu.StochasticGrowth.rbc_log_identity
#print axioms Acemoglu.StochasticGrowth.rbc_logBellman_of
#print axioms Acemoglu.StochasticGrowth.rbc_labour
#print axioms Acemoglu.StochasticGrowth.rbc_logSystem
#print axioms Acemoglu.StochasticGrowth.example_17_2
#print axioms Acemoglu.StochasticGrowth.example_17_2_euler
#print axioms Acemoglu.StochasticGrowth.example_17_2_B
#print axioms Acemoglu.StochasticGrowth.example_17_2_labour
#print axioms Acemoglu.StochasticGrowth.rbc_labour_exists
#print axioms Acemoglu.StochasticGrowth.rbc_labour_unique
#print axioms Acemoglu.StochasticGrowth.exercise_17_19
#print axioms Acemoglu.StochasticGrowth.equation_17_23_labour
#print axioms Acemoglu.StochasticGrowth.equation_17_23_euler
#print axioms Acemoglu.StochasticGrowth.exercise_17_18_resources
#print axioms Acemoglu.StochasticGrowth.exercise_17_18_utility
#print axioms Acemoglu.StochasticGrowth.exercise_17_18_kpr
#print axioms Acemoglu.StochasticGrowth.exercise_17_18_log
#print axioms Acemoglu.StochasticGrowth.rbc_C
#print axioms Acemoglu.StochasticGrowth.rbc_Lset
#print axioms Acemoglu.StochasticGrowth.rbc_phi
#print axioms Acemoglu.StochasticGrowth.rbc_Ured
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.mk
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.delta_nonneg
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.delta_le_one
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.Kbar_nonneg
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.Lbar_nonneg
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.u_cont
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.u_strictMono
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.u_strictConcave
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_cont
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_concave
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_strictConcave_K
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_strictMono_K
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_strictMono_L
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_nonneg
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.F_strictMono_z
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp.Kbar_max
#print axioms Acemoglu.StochasticGrowth.rbc_F_tendsto
#print axioms Acemoglu.StochasticGrowth.rbc_u_tendsto
#print axioms Acemoglu.StochasticGrowth.rbc_C_concave_L
#print axioms Acemoglu.StochasticGrowth.rbc_Ured_spec
#print axioms Acemoglu.StochasticGrowth.rbc_Lset_lsc
#print axioms Acemoglu.StochasticGrowth.rbc_Ured_tendsto
#print axioms Acemoglu.StochasticGrowth.rbc_Ured_concave
#print axioms Acemoglu.StochasticGrowth.rbc_Ured_strictMono_K
#print axioms Acemoglu.StochasticGrowth.rbc_Ured_strictMono_z
#print axioms Acemoglu.StochasticGrowth.rbc_labour_unique'
#print axioms Acemoglu.StochasticGrowth.rbc_U
#print axioms Acemoglu.StochasticGrowth.rbc_G
#print axioms Acemoglu.StochasticGrowth.rbc_bm_Hyp
#print axioms Acemoglu.StochasticGrowth.rbc_G_iff
#print axioms Acemoglu.StochasticGrowth.rbc_assumption_16_2
#print axioms Acemoglu.StochasticGrowth.rbc_assumption_16_3
#print axioms Acemoglu.StochasticGrowth.rbc_assumption_16_4
#print axioms Acemoglu.StochasticGrowth.rbc_assumption_16_6
#print axioms Acemoglu.StochasticGrowth.proposition_17_4
#print axioms Acemoglu.StochasticGrowth.proposition_17_4_deriv
#print axioms Acemoglu.StochasticGrowth.exercise_17_17
#print axioms Acemoglu.StochasticGrowth.rbc_Hyp_instance
#print axioms Acemoglu.StochasticGrowth.bewley_b
#print axioms Acemoglu.StochasticGrowth.bewley_natural_limit_sustainable
#print axioms Acemoglu.StochasticGrowth.bewley_natural_limit_necessary
#print axioms Acemoglu.StochasticGrowth.bewley_borrowing_limit_printed_false
#print axioms Acemoglu.StochasticGrowth.bewley_no_natural_limit
#print axioms Acemoglu.StochasticGrowth.bewley_borrowing_limit_R_lt_one
#print axioms Acemoglu.StochasticGrowth.bewley_V
#print axioms Acemoglu.StochasticGrowth.bewley_pi
#print axioms Acemoglu.StochasticGrowth.bewley_coh_ge
#print axioms Acemoglu.StochasticGrowth.proposition_17_5
#print axioms Acemoglu.StochasticGrowth.exercise_17_20
#print axioms Acemoglu.StochasticGrowth.proposition_17_6
#print axioms Acemoglu.StochasticGrowth.exercise_17_21
#print axioms Acemoglu.StochasticGrowth.proposition_17_6_strict_fails
#print axioms Acemoglu.StochasticGrowth.proposition_17_6_strict_fails_z
#print axioms Acemoglu.StochasticGrowth.bewley_IsStationaryEqm
#print axioms Acemoglu.StochasticGrowth.bewley_law_nondegenerate
#print axioms Acemoglu.StochasticGrowth.equation_17_26
#print axioms Acemoglu.StochasticGrowth.equation_17_27
#print axioms Acemoglu.StochasticGrowth.proposition_17_7
#print axioms Acemoglu.StochasticGrowth.proposition_17_6_printed_fails_in_eqm
#print axioms Acemoglu.StochasticGrowth.bewley_exModel
#print axioms Acemoglu.StochasticGrowth.bewley_ex_xmin
#print axioms Acemoglu.StochasticGrowth.bewley_ex_next
#print axioms Acemoglu.StochasticGrowth.bewley_ex_integral
#print axioms Acemoglu.StochasticGrowth.bewley_sqrt_add_le
#print axioms Acemoglu.StochasticGrowth.bewley_exSolution
#print axioms Acemoglu.StochasticGrowth.proposition_17_7_printed_false
#print axioms Acemoglu.StochasticGrowth.stochOLG_R
#print axioms Acemoglu.StochasticGrowth.stochOLG_w
#print axioms Acemoglu.StochasticGrowth.equation_17_30
#print axioms Acemoglu.StochasticGrowth.stochOLG_U
#print axioms Acemoglu.StochasticGrowth.stochOLG_U_eq
#print axioms Acemoglu.StochasticGrowth.equation_17_31
#print axioms Acemoglu.StochasticGrowth.stochOLG_saving_unique
#print axioms Acemoglu.StochasticGrowth.stochOLG_euler
#print axioms Acemoglu.StochasticGrowth.stochOLG_euler_printed_false
#print axioms Acemoglu.StochasticGrowth.stochOLG_pi
#print axioms Acemoglu.StochasticGrowth.stochOLG_capital_per_worker
#print axioms Acemoglu.StochasticGrowth.equation_17_32
#print axioms Acemoglu.StochasticGrowth.stochOLG_A
#print axioms Acemoglu.StochasticGrowth.stochOLG_pi_eq
#print axioms Acemoglu.StochasticGrowth.stochOLG_rpow_split
#print axioms Acemoglu.StochasticGrowth.stochOLG_gt_iff
#print axioms Acemoglu.StochasticGrowth.stochOLG_lt_iff
#print axioms Acemoglu.StochasticGrowth.equation_17_33
#print axioms Acemoglu.StochasticGrowth.stochOLG_pi_strictMono
#print axioms Acemoglu.StochasticGrowth.stochOLG_corr_between
#print axioms Acemoglu.StochasticGrowth.stochOLG_above_diagonal
#print axioms Acemoglu.StochasticGrowth.stochOLG_below_diagonal
#print axioms Acemoglu.StochasticGrowth.stochOLG_invariant_interval
#print axioms Acemoglu.StochasticGrowth.azModel_log_le
#print axioms Acemoglu.StochasticGrowth.azModel_log_lt
#print axioms Acemoglu.StochasticGrowth.azModel_M
#print axioms Acemoglu.StochasticGrowth.azModel_Istar
#print axioms Acemoglu.StochasticGrowth.azModel_Xstar
#print axioms Acemoglu.StochasticGrowth.azModel_portfolioValue
#print axioms Acemoglu.StochasticGrowth.azModel_portfolioMax
#print axioms Acemoglu.StochasticGrowth.azModel_denom_pos
#print axioms Acemoglu.StochasticGrowth.azModel_portfolio_goodCapital
#print axioms Acemoglu.StochasticGrowth.azModel_portfolio_budget
#print axioms Acemoglu.StochasticGrowth.azModel_Xstar_pos
#print axioms Acemoglu.StochasticGrowth.azModel_Istar_pos
#print axioms Acemoglu.StochasticGrowth.azModel_portfolioMax_eq
#print axioms Acemoglu.StochasticGrowth.azModel_weights_identity
#print axioms Acemoglu.StochasticGrowth.equation_17_48
#print axioms Acemoglu.StochasticGrowth.equation_17_48_unique
#print axioms Acemoglu.StochasticGrowth.equation_17_49
#print axioms Acemoglu.StochasticGrowth.equation_17_48_full
#print axioms Acemoglu.StochasticGrowth.exercise_17_23
#print axioms Acemoglu.StochasticGrowth.exercise_17_23_balanced
#print axioms Acemoglu.StochasticGrowth.equation_17_45
#print axioms Acemoglu.StochasticGrowth.equation_17_45_unique
#print axioms Acemoglu.StochasticGrowth.azModel_portfolioMax_scale
#print axioms Acemoglu.StochasticGrowth.azModel_household_optimum
#print axioms Acemoglu.StochasticGrowth.azModel_IsFreeEntryOpenSet
#print axioms Acemoglu.StochasticGrowth.exercise_17_24
#print axioms Acemoglu.StochasticGrowth.azModel_freeEntry_openSet_eq
#print axioms Acemoglu.StochasticGrowth.azModel_M_mono
#print axioms Acemoglu.StochasticGrowth.azModel_M_of_ge
#print axioms Acemoglu.StochasticGrowth.azModel_M_of_le
#print axioms Acemoglu.StochasticGrowth.azModel_M_one
#print axioms Acemoglu.StochasticGrowth.azModel_M_strict
#print axioms Acemoglu.StochasticGrowth.azModel_M_nonneg
#print axioms Acemoglu.StochasticGrowth.azModel_exists_above
#print axioms Acemoglu.StochasticGrowth.azModel_IsStaticEqm
#print axioms Acemoglu.StochasticGrowth.azModel_h
#print axioms Acemoglu.StochasticGrowth.azModel_M_sub_Istar
#print axioms Acemoglu.StochasticGrowth.azModel_isStaticEqm_iff
#print axioms Acemoglu.StochasticGrowth.azModel_h_strict
#print axioms Acemoglu.StochasticGrowth.azModel_h_one
#print axioms Acemoglu.StochasticGrowth.azModel_nStarFormula
#print axioms Acemoglu.StochasticGrowth.azModel_nStar
#print axioms Acemoglu.StochasticGrowth.azModel_nStarFormula_root
#print axioms Acemoglu.StochasticGrowth.azModel_nStarFormula_at_D
#print axioms Acemoglu.StochasticGrowth.azModel_nStar_ge
#print axioms Acemoglu.StochasticGrowth.azModel_nStar_eq_one_iff
#print axioms Acemoglu.StochasticGrowth.proposition_17_8
#print axioms Acemoglu.StochasticGrowth.exercise_17_25
#print axioms Acemoglu.StochasticGrowth.azModel_multiple_eqm_at_D
#print axioms Acemoglu.StochasticGrowth.azModel_unique_iff
#print axioms Acemoglu.StochasticGrowth.exercise_17_26_i
#print axioms Acemoglu.StochasticGrowth.exercise_17_26_ii
#print axioms Acemoglu.StochasticGrowth.azModel_threshold_iff
#print axioms Acemoglu.StochasticGrowth.equation_17_50
#print axioms Acemoglu.StochasticGrowth.azModel_nStar_mono
#print axioms Acemoglu.StochasticGrowth.azModel_nStar_strictMono
#print axioms Acemoglu.StochasticGrowth.azModel_portfolioMax_one_strictMono
#print axioms Acemoglu.StochasticGrowth.azModel_eqm_oldUtility_eq
#print axioms Acemoglu.StochasticGrowth.azModel_eqm_oldUtility_strictMono
#print axioms Acemoglu.StochasticGrowth.proposition_17_8_saving
#print axioms Acemoglu.StochasticGrowth.proposition_17_8_saving_printed_false
#print axioms Acemoglu.StochasticGrowth.azDynamics_Gamma
#print axioms Acemoglu.StochasticGrowth.azDynamics_Gamma_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_nK
#print axioms Acemoglu.StochasticGrowth.azDynamics_good
#print axioms Acemoglu.StochasticGrowth.azDynamics_bad
#print axioms Acemoglu.StochasticGrowth.azDynamics_next
#print axioms Acemoglu.StochasticGrowth.azDynamics_nK_mem
#print axioms Acemoglu.StochasticGrowth.equation_17_51
#print axioms Acemoglu.StochasticGrowth.azDynamics_bad_lt_good
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_bad_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_nK_mono
#print axioms Acemoglu.StochasticGrowth.azDynamics_nK_strictMono
#print axioms Acemoglu.StochasticGrowth.azDynamics_sigmaE
#print axioms Acemoglu.StochasticGrowth.equation_17_52_closed
#print axioms Acemoglu.StochasticGrowth.equation_17_52_hasDerivAt
#print axioms Acemoglu.StochasticGrowth.proposition_17_9
#print axioms Acemoglu.StochasticGrowth.proposition_17_9_K
#print axioms Acemoglu.StochasticGrowth.azDynamics_KQSSG
#print axioms Acemoglu.StochasticGrowth.azDynamics_KQSSG_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_KQSSG_rpow
#print axioms Acemoglu.StochasticGrowth.azDynamics_split
#print axioms Acemoglu.StochasticGrowth.equation_17_53_good
#print axioms Acemoglu.StochasticGrowth.azDynamics_savings_KQSSG
#print axioms Acemoglu.StochasticGrowth.equation_17_54
#print axioms Acemoglu.StochasticGrowth.equation_17_54_sufficient
#print axioms Acemoglu.StochasticGrowth.azDynamics_Kbar
#print axioms Acemoglu.StochasticGrowth.azDynamics_Kbar_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_savings_Kbar
#print axioms Acemoglu.StochasticGrowth.azDynamics_nK_Kbar
#print axioms Acemoglu.StochasticGrowth.azDynamics_Kbar_lt_KQSSG
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_gt
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_lt
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_mono
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_iterate
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_iterate_tendsto
#print axioms Acemoglu.StochasticGrowth.azDynamics_sigmaBad
#print axioms Acemoglu.StochasticGrowth.equation_17_55
#print axioms Acemoglu.StochasticGrowth.azDynamics_V
#print axioms Acemoglu.StochasticGrowth.proposition_17_11_variance
#print axioms Acemoglu.StochasticGrowth.proposition_17_11_hasDerivAt
#print axioms Acemoglu.StochasticGrowth.proposition_17_11_mono
#print axioms Acemoglu.StochasticGrowth.proposition_17_11_i
#print axioms Acemoglu.StochasticGrowth.azDynamics_Ktilde
#print axioms Acemoglu.StochasticGrowth.proposition_17_11_ii
#print axioms Acemoglu.StochasticGrowth.azDynamics_path
#print axioms Acemoglu.StochasticGrowth.azDynamics_next_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_path_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_absorbed_iff
#print axioms Acemoglu.StochasticGrowth.azDynamics_next_absorbed
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_absorbed
#print axioms Acemoglu.StochasticGrowth.azDynamics_path_absorbed
#print axioms Acemoglu.StochasticGrowth.azDynamics_path_tendsto_of_absorbed
#print axioms Acemoglu.StochasticGrowth.azDynamics_doubling
#print axioms Acemoglu.StochasticGrowth.azDynamics_badFactor_anti
#print axioms Acemoglu.StochasticGrowth.azDynamics_bad_gt_iff
#print axioms Acemoglu.StochasticGrowth.equation_17_53_bad
#print axioms Acemoglu.StochasticGrowth.azDynamics_regionIV_unreachable
#print axioms Acemoglu.StochasticGrowth.azDynamics_path_frequently_ge
#print axioms Acemoglu.StochasticGrowth.azDynamics_exists_L
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_iterate_pos
#print axioms Acemoglu.StochasticGrowth.azDynamics_block_absorbs
#print axioms Acemoglu.StochasticGrowth.azDynamics_frequently_residue
#print axioms Acemoglu.StochasticGrowth.azDynamics_past
#print axioms Acemoglu.StochasticGrowth.azDynamics_past_mono
#print axioms Acemoglu.StochasticGrowth.azDynamics_past_le
#print axioms Acemoglu.StochasticGrowth.azDynamics_W_measurable_past
#print axioms Acemoglu.StochasticGrowth.azDynamics_measurable_nK
#print axioms Acemoglu.StochasticGrowth.azDynamics_measurable_next
#print axioms Acemoglu.StochasticGrowth.azDynamics_path_measurable
#print axioms Acemoglu.StochasticGrowth.proposition_17_10
#print axioms Acemoglu.StochasticGrowth.exercise_17_27_1
#print axioms Acemoglu.StochasticGrowth.azDynamics_clamp
#print axioms Acemoglu.StochasticGrowth.azDynamics_uniform_instance
#print axioms Acemoglu.StochasticGrowth.azDynamics_params_instance
#print axioms Acemoglu.StochasticGrowth.proposition_17_10_uniform_instance
#print axioms Acemoglu.StochasticGrowth.azDynamics_frequently_mem
#print axioms Acemoglu.StochasticGrowth.azDynamics_nK_continuousAt
#print axioms Acemoglu.StochasticGrowth.azDynamics_good_continuousAt
#print axioms Acemoglu.StochasticGrowth.azDynamics_bad_continuousAt
#print axioms Acemoglu.StochasticGrowth.azDynamics_path_not_tendsto
#print axioms Acemoglu.StochasticGrowth.exercise_17_27_2
#print axioms Acemoglu.StochasticGrowth.azPlanner_integral_three
#print axioms Acemoglu.StochasticGrowth.azPlanner_objective
#print axioms Acemoglu.StochasticGrowth.azPlanner_Feasible
#print axioms Acemoglu.StochasticGrowth.azPlanner_le_portfolioMax
#print axioms Acemoglu.StochasticGrowth.azModel_nStar_interior
#print axioms Acemoglu.StochasticGrowth.azPlanner_eqm_feasible
#print axioms Acemoglu.StochasticGrowth.azPlanner_le_eqm_of_le
#print axioms Acemoglu.StochasticGrowth.proposition_17_12_inefficient
#print axioms Acemoglu.StochasticGrowth.proposition_17_12_more_sectors
#print axioms Acemoglu.StochasticGrowth.proposition_17_12_waterfilling
#print axioms Acemoglu.StochasticGrowth.azPlanner_waterfill_shape
#print axioms Acemoglu.StochasticGrowth.proposition_17_12_full
#print axioms Acemoglu.StochasticGrowth.exercise_17_29
#print axioms Acemoglu.StochasticGrowth.exercise_17_22_i
#print axioms Acemoglu.StochasticGrowth.exercise_17_22_leontief_limit
#print axioms Acemoglu.StochasticGrowth.exercise_17_30_1
#print axioms Acemoglu.StochasticGrowth.azEx_expectedUtility
#print axioms Acemoglu.StochasticGrowth.azEx_expectedUtility_swap
#print axioms Acemoglu.StochasticGrowth.exercise_17_30_2
#print axioms Acemoglu.StochasticGrowth.proposition_17_13_complex_security
