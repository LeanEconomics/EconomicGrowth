/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicProgramming.BoundedDP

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
