/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.ValueFunction
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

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
