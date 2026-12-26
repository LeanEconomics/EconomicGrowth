/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import LeanEconomics.FixedPoint.Kakutani
import LeanEconomics.FixedPoint.Brouwer
import LeanEconomics.Topology.Berge
import MWGSimultaneousMoveGames.Existence

/-!
# Appendix A.6: convexity, quasi-concavity, maximisers and fixed points

Acemoglu, *Introduction to Modern Economic Growth*, Appendix A, Section A.6 (MS pp. 1138–1141),
with Exercises A.22 and A.23.

* Definition A.28 (5)–(8): `quasiconcaveOn_iff_A28` matches the book's quasi-concavity with
  Mathlib's `QuasiconcaveOn`; strict quasi-concavity and strict quasi-convexity are
  `StrictQuasiconcaveA28` and `StrictQuasiconvexA28`.
* Theorem A.14 (properties of maximisers): `theorem_A_14_1` (nonempty, compact, upper
  hemicontinuous, closed graph and convex argmax), `theorem_A_14_1_convex`, `theorem_A_14_2`
  (a singleton), `theorem_A_14_3` (a continuous function). The book omits that `G x` must be
  nonempty: `theorem_A_14_needs_nonempty`.
* Theorem A.15 (properties of minimisers): `argminA15`, `theorem_A_15_1`, `theorem_A_15_2`,
  `theorem_A_15_3`.
* Fact A.16 (corrected: `g` is defined on `X`, concavity is not needed): `fact_A_16`.
* Theorem A.16 (Kakutani) for upper hemicontinuous correspondences with closed values:
  `theorem_A_16`; Theorem A.17 (Brouwer): `theorem_A_17`, and the book's derivation from
  Kakutani, `theorem_A_17_of_kakutani`.
* Exercise A.22: `exercise_A_22` (an upper hemicontinuous, non-convex-valued correspondence of
  `[0, 1]` into itself with no fixed point).
* Exercise A.23 (1): `exercise_A_23_1`, with payoffs jointly continuous (the printed exercise
  assumes only continuity in each player's strategy separately, and Berge's theorem needs joint
  continuity); (2): `exercise_A_23_2_compact`, `exercise_A_23_2_convex`,
  `exercise_A_23_2_continuous`, `exercise_A_23_2_quasiconcave`.
-/

namespace Acemoglu.RealAnalysis

open Set Filter Topology Function

/-! ### Definition A.28 -/

/-- Acemoglu, Definition A.28 (6), MS p. 1139: `f` is strictly quasi-concave on `s` if the value
at every strict convex combination of two distinct points exceeds the smaller of the two
values. -/
def StrictQuasiconcaveA28 {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (f : E → ℝ) :
    Prop :=
  ∀ y₁ ∈ s, ∀ y₂ ∈ s, y₁ ≠ y₂ → ∀ t : ℝ, 0 < t → t < 1 →
    min (f y₁) (f y₂) < f (t • y₁ + (1 - t) • y₂)

/-- Acemoglu, Definition A.28 (8), MS p. 1139: strict quasi-convexity. -/
def StrictQuasiconvexA28 {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (f : E → ℝ) :
    Prop :=
  ∀ y₁ ∈ s, ∀ y₂ ∈ s, y₁ ≠ y₂ → ∀ t : ℝ, 0 < t → t < 1 →
    f (t • y₁ + (1 - t) • y₂) < max (f y₁) (f y₂)

/-- Acemoglu, Definition A.28 (5), MS p. 1139: on a convex set, the book's quasi-concavity
(`f (t x + (1 - t) y) ≥ min (f x) (f y)` for `t ∈ (0, 1)`) is Mathlib's `QuasiconcaveOn`. -/
theorem quasiconcaveOn_iff_A28 {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (f : E → ℝ) :
    QuasiconcaveOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 < t → t < 1 →
      min (f x) (f y) ≤ f (t • x + (1 - t) • y) := by
  rw [quasiconcaveOn_iff_min_le]
  constructor
  · rintro ⟨-, h⟩ x hx y hy t ht0 ht1
    exact h hx hy ht0.le (by linarith) (by ring)
  · intro h
    refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
    rcases ha.lt_or_eq with ha' | ha'
    · rcases hb.lt_or_eq with hb' | hb'
      · have hb2 : b = 1 - a := by linarith
        rw [hb2]
        exact h x hx y hy a ha' (by linarith)
      · subst hb'
        have ha1 : a = 1 := by linarith
        subst ha1
        simp
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simp

/-! ### Theorem A.14 -/

section Maximizers

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X → Y → ℝ} {G : X → Set Y}

omit [TopologicalSpace X] in
/-- Acemoglu, Theorem A.14 (1), convexity part, MS p. 1140: if `f x` is quasi-concave on the
convex set `G x`, the set of maximisers is convex. -/
theorem theorem_A_14_1_convex {x : X} (hqc : QuasiconcaveOn ℝ (G x) (f x)) :
    Convex ℝ (LeanEconomics.argmax f G x) := by
  rcases (LeanEconomics.argmax f G x).eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
  · rw [h]
    exact convex_empty
  · have heq : LeanEconomics.argmax f G x = {y ∈ G x | f x y₀ ≤ f x y} := by
      ext y
      constructor
      · rintro ⟨hy, hmax⟩
        exact ⟨hy, isMaxOn_iff.mp hmax y₀ hy₀.1⟩
      · rintro ⟨hy, hle⟩
        exact ⟨hy, isMaxOn_iff.mpr fun z hz => (isMaxOn_iff.mp hy₀.2 z hz).trans hle⟩
    rw [heq]
    exact hqc (f x y₀)

/-- Acemoglu, Theorem A.14 (1), MS p. 1139: with `f` continuous and `G` nonempty-, compact- and
convex-valued and continuous (upper and lower hemicontinuous), and `f x` quasi-concave on `G x`,
the set of maximisers `Π x` is nonempty, compact, upper hemicontinuous at `x`, has a closed graph
at `x` and is convex. (Nonemptiness of `G` is needed and is not stated in the book; see
`theorem_A_14_needs_nonempty`.) -/
theorem theorem_A_14_1 (hf : Continuous ↿f) (hGne : ∀ x, (G x).Nonempty)
    (hGc : ∀ x, IsCompact (G x)) {x : X} (huhc : UpperHemicontinuousAt G x)
    (hlhc : LowerHemicontinuousAt G x) (hqc : QuasiconcaveOn ℝ (G x) (f x)) :
    (LeanEconomics.argmax f G x).Nonempty ∧ IsCompact (LeanEconomics.argmax f G x) ∧
      UpperHemicontinuousAt (LeanEconomics.argmax f G) x ∧
      (∀ (xs : ℕ → X) (ys : ℕ → Y) (y : Y), Tendsto xs atTop (𝓝 x) →
        Tendsto ys atTop (𝓝 y) → (∀ n, ys n ∈ LeanEconomics.argmax f G (xs n)) →
          y ∈ LeanEconomics.argmax f G x) ∧
      Convex ℝ (LeanEconomics.argmax f G x) := by
  have hu : UpperHemicontinuousAt (LeanEconomics.argmax f G) x :=
    LeanEconomics.upperHemicontinuousAt_argmax hf hGne hGc huhc hlhc
  have hcpt : IsCompact (LeanEconomics.argmax f G x) := LeanEconomics.isCompact_argmax hf (hGc x)
  refine ⟨LeanEconomics.argmax_nonempty hf (hGne x) (hGc x), hcpt, hu,
    fun xs ys y hxs hys hmem => ?_, theorem_A_14_1_convex hqc⟩
  exact hu.mem_of_tendsto hcpt.isClosed hxs (Frequently.of_forall hmem) hys

/-- Acemoglu, Theorem A.14 (2), MS p. 1140: if moreover `f x` is strictly quasi-concave on the
convex set `G x`, the maximiser is unique. -/
theorem theorem_A_14_2 (hf : Continuous ↿f) {x : X} (hGne : (G x).Nonempty)
    (hGc : IsCompact (G x)) (hGconv : Convex ℝ (G x)) (hsqc : StrictQuasiconcaveA28 (G x) (f x)) :
    ∃ y, LeanEconomics.argmax f G x = {y} := by
  obtain ⟨y, hy⟩ := LeanEconomics.argmax_nonempty hf hGne hGc
  refine ⟨y, Set.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz => ?_⟩⟩
  by_contra hne
  have hmid := hsqc z hz.1 y hy.1 hne (1 / 2) (by norm_num) (by norm_num)
  have hmem : (1 / 2 : ℝ) • z + (1 - 1 / 2 : ℝ) • y ∈ G x :=
    hGconv hz.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have h1 := isMaxOn_iff.mp hy.2 _ hmem
  have h2 := isMaxOn_iff.mp hz.2 y hy.1
  have h3 := isMaxOn_iff.mp hy.2 z hz.1
  have hmin : min (f x z) (f x y) = f x y := min_eq_right h2
  rw [hmin] at hmid
  linarith

/-- Acemoglu, Theorem A.14 (3), MS p. 1140: if the hypotheses of part 2 hold at every `x`, the
maximiser is a continuous function of `x`. -/
theorem theorem_A_14_3 (hf : Continuous ↿f) (hGne : ∀ x, (G x).Nonempty)
    (hGc : ∀ x, IsCompact (G x)) (hGconv : ∀ x, Convex ℝ (G x))
    (huhc : UpperHemicontinuous G) (hlhc : LowerHemicontinuous G)
    (hsqc : ∀ x, StrictQuasiconcaveA28 (G x) (f x)) :
    ∃ g : X → Y, Continuous g ∧ ∀ x, LeanEconomics.argmax f G x = {g x} := by
  choose g hg using fun x => theorem_A_14_2 hf (hGne x) (hGc x) (hGconv x) (hsqc x)
  refine ⟨g, LeanEconomics.continuous_of_upperHemicontinuous_singleton (fun x => ?_) hg, hg⟩
  exact LeanEconomics.upperHemicontinuousAt_argmax hf hGne hGc (huhc x) (hlhc x)

/-- Acemoglu, Theorem A.14, MS p. 1139: the constraint correspondence must be nonempty-valued
for the set of maximisers to be nonempty (the book does not say so): with `G x = ∅` the
hypotheses on continuity, compactness and convexity all hold but there is no maximiser. -/
theorem theorem_A_14_needs_nonempty (x : ℝ) :
    IsCompact (∅ : Set ℝ) ∧ Convex ℝ (∅ : Set ℝ) ∧
      UpperHemicontinuousAt (fun _ : ℝ => (∅ : Set ℝ)) x ∧
      LowerHemicontinuousAt (fun _ : ℝ => (∅ : Set ℝ)) x ∧
      LeanEconomics.argmax (fun (a : ℝ) (b : ℝ) => a + b) (fun _ => ∅) x = ∅ :=
  ⟨isCompact_empty, convex_empty, LeanEconomics.upperHemicontinuous_const _ x,
    LeanEconomics.lowerHemicontinuous_const _ x, by simp [LeanEconomics.argmax]⟩

end Maximizers

/-! ### Theorem A.15 -/

section Minimizers

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X → Y → ℝ} {G : X → Set Y}

/-- Acemoglu, Theorem A.15, MS p. 1140: the set of minimisers of `f x` over `G x`. -/
def argminA15 (f : X → Y → ℝ) (G : X → Set Y) (x : X) : Set Y :=
  {y ∈ G x | IsMinOn (f x) (G x) y}

omit [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The minimisers of `f` are the maximisers of `-f`. -/
theorem argminA15_eq_argmax_neg (f : X → Y → ℝ) (G : X → Set Y) :
    argminA15 f G = LeanEconomics.argmax (fun x y => -f x y) G := by
  funext x
  ext y
  simp [argminA15, LeanEconomics.argmax, isMinOn_iff, isMaxOn_iff]

/-- Acemoglu, Theorem A.15 (1), MS p. 1140: the minimisers of a continuous quasi-convex
objective over a nonempty-, compact-, convex-valued continuous constraint set are nonempty,
compact, upper hemicontinuous at `x`, and convex. -/
theorem theorem_A_15_1 (hf : Continuous ↿f) (hGne : ∀ x, (G x).Nonempty)
    (hGc : ∀ x, IsCompact (G x)) {x : X} (huhc : UpperHemicontinuousAt G x)
    (hlhc : LowerHemicontinuousAt G x) (hqc : QuasiconvexOn ℝ (G x) (f x)) :
    (argminA15 f G x).Nonempty ∧ IsCompact (argminA15 f G x) ∧
      UpperHemicontinuousAt (argminA15 f G) x ∧ Convex ℝ (argminA15 f G x) := by
  have hf' : Continuous ↿(fun x y => -f x y) := hf.neg
  have hqc' : QuasiconcaveOn ℝ (G x) (fun y => -f x y) := by
    intro r
    have h := hqc (-r)
    convert h using 2 with y
    simp only [le_neg]
  rw [argminA15_eq_argmax_neg]
  obtain ⟨h1, h2, h3, -, h5⟩ := theorem_A_14_1 hf' hGne hGc huhc hlhc hqc'
  exact ⟨h1, h2, h3, h5⟩

/-- Acemoglu, Theorem A.15 (2), MS p. 1141: with a strictly quasi-convex objective the minimiser
is unique. -/
theorem theorem_A_15_2 (hf : Continuous ↿f) {x : X} (hGne : (G x).Nonempty)
    (hGc : IsCompact (G x)) (hGconv : Convex ℝ (G x)) (hsqc : StrictQuasiconvexA28 (G x) (f x)) :
    ∃ y, argminA15 f G x = {y} := by
  have hsqc' : StrictQuasiconcaveA28 (G x) (fun y => -f x y) := by
    intro y₁ hy₁ y₂ hy₂ hne t ht0 ht1
    have h := hsqc y₁ hy₁ y₂ hy₂ hne t ht0 ht1
    rw [min_neg_neg]
    exact neg_lt_neg h
  rw [argminA15_eq_argmax_neg]
  exact theorem_A_14_2 (f := fun x y => -f x y) hf.neg hGne hGc hGconv hsqc'

/-- Acemoglu, Theorem A.15 (3), MS p. 1141: with the hypotheses of part 2 at every `x`, the
minimiser is a continuous function. -/
theorem theorem_A_15_3 (hf : Continuous ↿f) (hGne : ∀ x, (G x).Nonempty)
    (hGc : ∀ x, IsCompact (G x)) (hGconv : ∀ x, Convex ℝ (G x))
    (huhc : UpperHemicontinuous G) (hlhc : LowerHemicontinuous G)
    (hsqc : ∀ x, StrictQuasiconvexA28 (G x) (f x)) :
    ∃ g : X → Y, Continuous g ∧ ∀ x, argminA15 f G x = {g x} := by
  have hsqc' : ∀ x, StrictQuasiconcaveA28 (G x) (fun y => -f x y) := by
    intro x y₁ hy₁ y₂ hy₂ hne t ht0 ht1
    have h := hsqc x y₁ hy₁ y₂ hy₂ hne t ht0 ht1
    rw [min_neg_neg]
    exact neg_lt_neg h
  rw [argminA15_eq_argmax_neg]
  exact theorem_A_14_3 (f := fun x y => -f x y) hf.neg hGne hGc hGconv huhc hlhc hsqc'

end Minimizers

/-! ### Fact A.16 -/

/-- Acemoglu, Fact A.16 (corrected), MS p. 1141: for a continuous `g : X → ℝ` the correspondence
`G x = {y ∈ ℝ : y ≤ g x}` is upper and lower hemicontinuous. As printed, `g` is defined on `Y`
(it must be defined on `X`, since it is evaluated at `x`) and is assumed concave, which plays no
role. -/
theorem fact_A_16 {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) :
    UpperHemicontinuous (fun x => Iic (g x)) ∧ LowerHemicontinuous (fun x => Iic (g x)) := by
  constructor
  · intro x
    apply UpperHemicontinuousAt.of_forall_isOpen
    intro U hU hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (g x) (hsub (mem_Iic.mpr le_rfl))
    have hev : ∀ᶠ x' in 𝓝 x, g x' < g x + ε :=
      (hg.continuousAt).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with x' hx' y hy
    rcases le_or_gt y (g x) with h | h
    · exact hsub h
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [mem_Iic.mp hy]
  · intro x
    refine lowerHemicontinuousAt_iff.mpr ?_
    rintro U hU ⟨y, hy, hyU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    have hev : ∀ᶠ x' in 𝓝 x, y - ε / 2 < g x' :=
      (hg.continuousAt).eventually (lt_mem_nhds (by linarith [mem_Iic.mp hy]))
    filter_upwards [hev] with x' hx'
    refine ⟨y - ε / 2, mem_Iic.mpr hx'.le, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ### Theorems A.16 and A.17 -/

/-- An upper hemicontinuous (on `X`) correspondence with closed values on a closed set `X` of a
metric space has a closed graph over `X`. -/
theorem convexFP_isClosed_graphOn {E : Type*} [MetricSpace E] {X : Set E} {F : E → Set E}
    (hX : IsClosed X) (hFcl : ∀ x ∈ X, IsClosed (F x)) (huhc : UpperHemicontinuousOn F X) :
    IsClosed (LeanEconomics.FixedPoint.graphOn X F) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have h1 : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hpX : p.1 ∈ X := hX.mem_of_tendsto h1 (Eventually.of_forall fun n => (hq n).1)
  refine ⟨hpX, ?_⟩
  by_contra hnot
  -- Separate `p.2` from the closed set `F p.1`.
  obtain ⟨V, hV, W, hW, hFV, hpW, hVW⟩ :
      ∃ V, IsOpen V ∧ ∃ W, IsOpen W ∧ F p.1 ⊆ V ∧ p.2 ∈ W ∧ Disjoint V W := by
    obtain ⟨V, W, hV, hW, hFV, hpW, hVW⟩ :=
      normal_separation (hFcl p.1 hpX) (isClosed_singleton (x := p.2))
        (disjoint_singleton_right.mpr hnot)
    exact ⟨V, hV, W, hW, hFV, hpW (mem_singleton _), hVW⟩
  have h1' : Tendsto (fun n => (q n).1) atTop (𝓝[X] p.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall fun n => (hq n).1⟩
  have hev1 : ∀ᶠ n in atTop, F (q n).1 ⊆ V :=
    h1' ((upperHemicontinuousOn_iff_forall_isOpen.mp huhc) p.1 hpX V hV hFV)
  have hev2 : ∀ᶠ n in atTop, (q n).2 ∈ W := h2 (hW.mem_nhds hpW)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  exact hVW.notMem_of_mem_left (hn1 (hq n).2) hn2

/-- Acemoglu, Theorem A.16 (Kakutani), MS p. 1141: a correspondence `F : X ⇒ X` on a nonempty
compact convex `X ⊆ ℝ^K`, with nonempty convex values and upper hemicontinuous, has a fixed
point. Upper hemicontinuity is Definition A.24 (Mathlib's `UpperHemicontinuousOn`), and the
values are taken closed, as for the compact-valued correspondences of Definition A.25. Proved from
`LeanEconomics.FixedPoint.kakutani_euclidean`. -/
theorem theorem_A_16 {K : ℕ} {X : Set (EuclideanSpace ℝ (Fin K))}
    {F : EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))} (hX : IsCompact X)
    (hconv : Convex ℝ X) (hne : X.Nonempty) (hFX : ∀ x ∈ X, F x ⊆ X)
    (hFne : ∀ x ∈ X, (F x).Nonempty) (hFconv : ∀ x ∈ X, Convex ℝ (F x))
    (hFcl : ∀ x ∈ X, IsClosed (F x)) (huhc : UpperHemicontinuousOn F X) :
    ∃ x ∈ X, x ∈ F x :=
  LeanEconomics.FixedPoint.kakutani_euclidean hX hconv hne hFne hFconv hFX
    (convexFP_isClosed_graphOn hX.isClosed hFcl huhc)

/-- Acemoglu, Theorem A.17 (Brouwer), MS p. 1141: a continuous self-map of a nonempty compact
convex `X ⊆ ℝ^K` has a fixed point. Proved from `LeanEconomics.FixedPoint.brouwer_subtype`. -/
theorem theorem_A_17 {K : ℕ} {X : Set (EuclideanSpace ℝ (Fin K))} (hX : IsCompact X)
    (hconv : Convex ℝ X) (hne : X.Nonempty) {φ : X → X} (hφ : Continuous φ) :
    ∃ x : X, φ x = x :=
  LeanEconomics.FixedPoint.brouwer_subtype hX hconv hne hφ

/-- Acemoglu, Theorem A.17, proof, MS p. 1141: Brouwer from Kakutani. A map continuous on `X`
with `φ(X) ⊆ X`, viewed as the correspondence `x ↦ {φ x}`, meets the hypotheses of
`theorem_A_16`. -/
theorem theorem_A_17_of_kakutani {K : ℕ} {X : Set (EuclideanSpace ℝ (Fin K))} (hX : IsCompact X)
    (hconv : Convex ℝ X) (hne : X.Nonempty)
    {φ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)} (hφ : ContinuousOn φ X)
    (hmaps : MapsTo φ X X) : ∃ x ∈ X, φ x = x := by
  obtain ⟨x, hx, hfx⟩ := theorem_A_16 (F := fun x => {φ x}) hX hconv hne
    (fun x hx => singleton_subset_iff.mpr (hmaps hx)) (fun x _ => singleton_nonempty _)
    (fun x _ => convex_singleton _) (fun x _ => isClosed_singleton) hφ.upperHemicontinuousOn
  exact ⟨x, hx, (mem_singleton_iff.mp hfx).symm⟩

/-! ### Exercise A.22 -/

/-- The correspondence of Exercise A.22: `{1}` below `1/2`, `{0}` above, `{0, 1}` at `1/2`. -/
def exerciseA22Corr (x : ℝ) : Set ℝ :=
  if x < 1 / 2 then {1} else if 1 / 2 < x then {0} else {0, 1}

theorem exerciseA22Corr_subset (x : ℝ) : exerciseA22Corr x ⊆ {0, 1} := by
  unfold exerciseA22Corr
  split_ifs <;> simp

/-- Acemoglu, Exercise A.22, MS p. 1158: a correspondence from `[0, 1]` into `[0, 1]` with
nonempty closed values that is upper hemicontinuous, is not convex-valued (at `1/2`), and has no
fixed point. -/
theorem exercise_A_22 :
    (∀ x ∈ Icc (0 : ℝ) 1, exerciseA22Corr x ⊆ Icc 0 1 ∧ (exerciseA22Corr x).Nonempty ∧
      IsClosed (exerciseA22Corr x)) ∧
    UpperHemicontinuous exerciseA22Corr ∧ ¬ Convex ℝ (exerciseA22Corr (1 / 2)) ∧
    ¬ ∃ x ∈ Icc (0 : ℝ) 1, x ∈ exerciseA22Corr x := by
  refine ⟨fun x _ => ⟨(exerciseA22Corr_subset x).trans ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with rfl | rfl <;> simp
  · unfold exerciseA22Corr
    split_ifs <;> simp
  · unfold exerciseA22Corr
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_singleton
    · exact (Set.toFinite _).isClosed
  · intro x
    apply UpperHemicontinuousAt.of_forall_isOpen
    intro U hU hsub
    rcases lt_trichotomy x (1 / 2) with h | h | h
    · filter_upwards [gt_mem_nhds h] with x' hx'
      have e1 : exerciseA22Corr x' = {1} := by simp only [exerciseA22Corr, hx', ↓reduceIte]
      have e2 : exerciseA22Corr x = {1} := by simp only [exerciseA22Corr, h, ↓reduceIte]
      rw [e1]
      rwa [e2] at hsub
    · subst h
      have e2 : exerciseA22Corr (1 / 2) = {0, 1} := by simp [exerciseA22Corr]
      rw [e2] at hsub
      exact Eventually.of_forall fun x' => (exerciseA22Corr_subset x').trans hsub
    · filter_upwards [lt_mem_nhds h] with x' hx'
      have e1 : exerciseA22Corr x' = {0} := by
        simp only [exerciseA22Corr, not_lt.mpr hx'.le, hx', ↓reduceIte]
      have e2 : exerciseA22Corr x = {0} := by
        simp only [exerciseA22Corr, not_lt.mpr h.le, h, ↓reduceIte]
      rw [e1]
      rwa [e2] at hsub
  · intro hconv
    have e2 : exerciseA22Corr (1 / 2) = {0, 1} := by simp [exerciseA22Corr]
    rw [e2] at hconv
    have hmid := hconv (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ))
      (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hmid
  · rintro ⟨x, -, hx⟩
    unfold exerciseA22Corr at hx
    split_ifs at hx with h1 h2
    · rw [mem_singleton_iff] at hx
      linarith
    · rw [mem_singleton_iff] at hx
      linarith
    · have : x = 1 / 2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      rcases hx with hx | hx <;> rw [this] at hx <;> norm_num at hx

/-! ### Exercise A.23 -/

/-- Acemoglu, Exercise A.23 (1), MS p. 1158 (corrected): if every strategy set `A i` is a
nonempty, compact, convex subset of a real normed space and every payoff `u i` is jointly
continuous on the strategy profiles and quasi-concave in the player's own strategy, a pure
strategy Nash equilibrium exists. The printed exercise asks only for continuity in each player's
strategy separately; the route it prescribes (Berge's theorem) needs joint continuity. Proved from
MWG Proposition 8.D.3 (`MWG.SimultaneousMoveGames.nash_exists_of_quasiconcave`). -/
theorem exercise_A_23_1 {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {u : N → ((i : N) → E i) → ℝ}
    {A : (i : N) → Set (E i)} (hAne : ∀ i, (A i).Nonempty) (hAc : ∀ i, IsCompact (A i))
    (hAconv : ∀ i, Convex ℝ (A i)) (hcont : ∀ i, ContinuousOn (u i) (Set.pi univ A))
    (hqc : ∀ i, ∀ a ∈ Set.pi univ A, QuasiconcaveOn ℝ (A i) fun t => u i (update a i t)) :
    ∃ a ∈ Set.pi univ A, ∀ i, ∀ t ∈ A i, u i (update a i t) ≤ u i a :=
  MWG.SimultaneousMoveGames.nash_exists_of_quasiconcave hAne hAc hAconv hcont hqc

/-- Acemoglu, Exercise A.23 (2), compactness, MS p. 1158: one player choosing `a ∈ ℝ` with payoff
`a`. The strategy set is nonempty and convex and the payoff continuous and quasi-concave, but
the set is not compact and there is no equilibrium. -/
theorem exercise_A_23_2_compact :
    let A : Unit → Set ℝ := fun _ => univ
    let u : Unit → (Unit → ℝ) → ℝ := fun _ a => a ()
    (∀ i, (A i).Nonempty) ∧ (∀ i, Convex ℝ (A i)) ∧ (∀ i, ContinuousOn (u i) (Set.pi univ A)) ∧
      (∀ i, ∀ a ∈ Set.pi univ A, QuasiconcaveOn ℝ (A i) fun t => u i (update a i t)) ∧
      ¬ IsCompact (A ()) ∧ ¬ ∃ a ∈ Set.pi univ A, ∀ i, ∀ t ∈ A i, u i (update a i t) ≤ u i a := by
  intro A u
  refine ⟨fun _ => univ_nonempty, fun _ => convex_univ,
    fun _ => (continuous_apply ()).continuousOn, fun i a _ => ?_, noncompact_univ ℝ, ?_⟩
  · have h : (fun t : ℝ => u i (update a i t)) = id := by
      funext t
      simp [u]
    rw [h]
    exact monotone_id.quasiconcaveOn
  · rintro ⟨a, -, ha⟩
    have h := ha () (a () + 1) (mem_univ _)
    norm_num [u] at h

/-- Acemoglu, Exercise A.23 (2), convexity, MS p. 1158: matching pennies with strategy sets
`{0, 1}`. The sets are nonempty and compact, the payoffs continuous and affine (so quasi-concave
on the convex hull `ℝ`) in the player's own strategy, but the sets are not convex and there is no
pure strategy equilibrium. -/
theorem exercise_A_23_2_convex :
    let A : Fin 2 → Set ℝ := fun _ => {0, 1}
    let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i a =>
      if i = 0 then (2 * a 0 - 1) * (2 * a 1 - 1) else -((2 * a 0 - 1) * (2 * a 1 - 1))
    (∀ i, (A i).Nonempty) ∧ (∀ i, IsCompact (A i)) ∧ (∀ i, Continuous (u i)) ∧
      (∀ i, ∀ a : Fin 2 → ℝ, QuasiconcaveOn ℝ univ fun t => u i (update a i t)) ∧
      ¬ Convex ℝ (A 0) ∧
      ¬ ∃ a ∈ Set.pi univ A, ∀ i, ∀ t ∈ A i, u i (update a i t) ≤ u i a := by
  intro A u
  refine ⟨fun _ => by simp [A], fun _ => (Set.toFinite _).isCompact, fun i => ?_, fun i a => ?_,
    ?_, ?_⟩
  · simp only [u]
    split_ifs <;> fun_prop
  · -- The payoff is affine in the own strategy, hence monotone or antitone.
    obtain ⟨c, d, hcd⟩ : ∃ c d : ℝ, (fun t => u i (update a i t)) = fun t => c * t + d := by
      fin_cases i
      · exact ⟨2 * (2 * a 1 - 1), -(2 * a 1 - 1), by funext t; simp [u]; ring⟩
      · exact ⟨-(2 * (2 * a 0 - 1)), 2 * a 0 - 1, by funext t; simp [u]; ring⟩
    rw [hcd]
    rcases le_total 0 c with hc | hc
    · exact Monotone.quasiconcaveOn (𝕜 := ℝ) fun x y (hxy : x ≤ y) => by nlinarith
    · exact Antitone.quasiconcaveOn (𝕜 := ℝ) fun x y (hxy : x ≤ y) => by nlinarith
  · intro hconv
    have hmid := hconv (by simp [A] : (0 : ℝ) ∈ A 0) (by simp [A] : (1 : ℝ) ∈ A 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [A] at hmid
  · rintro ⟨a, ha, hne⟩
    have h0 : a 0 = 0 ∨ a 0 = 1 := by simpa [A] using ha 0 (mem_univ _)
    have h1 : a 1 = 0 ∨ a 1 = 1 := by simpa [A] using ha 1 (mem_univ _)
    have e0 := hne 0 (1 - a 0) (by rcases h0 with h | h <;> simp [A, h])
    have e1 := hne 1 (1 - a 1) (by rcases h1 with h | h <;> simp [A, h])
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [u, h0, h1] at e0 e1 <;> linarith

/-- Acemoglu, Exercise A.23 (2), continuity, MS p. 1158: one player choosing `a ∈ [0, 1]` with
payoff `a` for `a < 1` and `0` at `a = 1`. The strategy set is nonempty, compact and convex and
the payoff quasi-concave, but it is not continuous and has no maximum. -/
theorem exercise_A_23_2_continuous :
    let A : Unit → Set ℝ := fun _ => Icc 0 1
    let u : Unit → (Unit → ℝ) → ℝ := fun _ a => if a () < 1 then a () else 0
    (∀ i, (A i).Nonempty) ∧ (∀ i, IsCompact (A i)) ∧ (∀ i, Convex ℝ (A i)) ∧
      (∀ i, ∀ a ∈ Set.pi univ A, QuasiconcaveOn ℝ (A i) fun t => u i (update a i t)) ∧
      ¬ ContinuousOn (u ()) (Set.pi univ A) ∧
      ¬ ∃ a ∈ Set.pi univ A, ∀ i, ∀ t ∈ A i, u i (update a i t) ≤ u i a := by
  intro A u
  have hu : ∀ (a : Unit → ℝ) (t : ℝ), u () (update a () t) = if t < 1 then t else 0 := by
    intro a t
    simp [u]
  refine ⟨fun _ => nonempty_Icc.mpr zero_le_one, fun _ => isCompact_Icc, fun _ => convex_Icc 0 1,
    fun i a _ => ?_, ?_, ?_⟩
  · intro r
    rcases le_or_gt r 0 with hr | hr
    · have : {t ∈ A i | r ≤ u i (update a i t)} = Icc 0 1 := by
        ext t
        simp only [A, mem_ofPred_eq, mem_Icc, hu]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          split_ifs <;> linarith
      rw [this]
      exact convex_Icc 0 1
    · have : {t ∈ A i | r ≤ u i (update a i t)} = Icc 0 1 ∩ Ico r 1 := by
        ext t
        simp only [A, mem_ofPred_eq, mem_Icc, mem_inter_iff, mem_Ico, hu]
        constructor
        · rintro ⟨h, h'⟩
          split_ifs at h' with ht
          · exact ⟨h, h', ht⟩
          · linarith
        · rintro ⟨h, h', ht⟩
          refine ⟨h, ?_⟩
          simp only [ht, ↓reduceIte]
          exact h'
      rw [this]
      exact (convex_Icc 0 1).inter (convex_Ico r 1)
  · intro hcont
    -- Along `a_n = 1 - 1/(n+1)` the payoff tends to `1`, but at `a = 1` it is `0`.
    have hmem : (fun _ : Unit => (1 : ℝ)) ∈ Set.pi univ A := fun _ _ => by simp [A]
    have hlim := (hcont _ hmem).tendsto
    have h' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h'
    have hseq : Tendsto (fun n : ℕ => (fun _ : Unit => 1 - 1 / ((n : ℝ) + 1))) atTop
        (𝓝[Set.pi univ A] fun _ : Unit => (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun _ => h2,
        Eventually.of_forall fun n => ?_⟩
      intro _ _
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      simp only [A, mem_Icc]
      constructor <;> linarith
    have hval : ∀ n : ℕ, (u () ∘ fun n : ℕ => (fun _ : Unit => 1 - 1 / ((n : ℝ) + 1))) n =
        1 - 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : 1 - 1 / ((n : ℝ) + 1) < 1 := by linarith
      simp only [Function.comp, u, hlt, ↓reduceIte]
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (u () fun _ => 1)) :=
      (hlim.comp hseq).congr hval
    have := tendsto_nhds_unique h1 h2
    simp [u] at this
  · rintro ⟨a, ha, hne⟩
    have haI : a () ∈ Icc (0 : ℝ) 1 := ha () (mem_univ _)
    by_cases h1 : a () < 1
    · have hmid : (a () + 1) / 2 ∈ A () := by
        simp only [A, mem_Icc]
        constructor <;> linarith [haI.1]
      have h := hne () _ hmid
      have hlt : (a () + 1) / 2 < 1 := by linarith
      simp only [hu, hlt, ↓reduceIte] at h
      simp only [u, h1, ↓reduceIte] at h
      linarith
    · have hhalf : (1 / 2 : ℝ) ∈ A () := by
        simp only [A, mem_Icc]
        constructor <;> norm_num
      have h := hne () _ hhalf
      have hlt : (1 / 2 : ℝ) < 1 := by norm_num
      simp only [hu, hlt, ↓reduceIte] at h
      simp only [u, h1, ↓reduceIte] at h
      linarith

/-- Acemoglu, Exercise A.23 (2), quasi-concavity, MS p. 1158: player `0` wants to match
(`u₀ = -(a₀ - a₁)²`), player `1` to mismatch (`u₁ = (a₀ - a₁)²`), on `[0, 1]`. Strategy sets
are nonempty, compact and convex and payoffs continuous, but `u₁` is not quasi-concave in `a₁`
and there is no pure strategy equilibrium. -/
theorem exercise_A_23_2_quasiconcave :
    let A : Fin 2 → Set ℝ := fun _ => Icc 0 1
    let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i a =>
      if i = 0 then -(a 0 - a 1) ^ 2 else (a 0 - a 1) ^ 2
    (∀ i, (A i).Nonempty) ∧ (∀ i, IsCompact (A i)) ∧ (∀ i, Convex ℝ (A i)) ∧
      (∀ i, Continuous (u i)) ∧
      ¬ (∀ i, ∀ a ∈ Set.pi univ A, QuasiconcaveOn ℝ (A i) fun t => u i (update a i t)) ∧
      ¬ ∃ a ∈ Set.pi univ A, ∀ i, ∀ t ∈ A i, u i (update a i t) ≤ u i a := by
  intro A u
  refine ⟨fun _ => nonempty_Icc.mpr zero_le_one, fun _ => isCompact_Icc, fun _ => convex_Icc 0 1,
    fun i => ?_, ?_, ?_⟩
  · simp only [u]
    split_ifs <;> fun_prop
  · intro h
    have hq := h 1 (fun _ => 1 / 2) (fun _ _ => by simp [A]; norm_num)
    have hc := hq (1 / 16)
    have h0 : (0 : ℝ) ∈ {t ∈ A 1 | 1 / 16 ≤ u 1 (update (fun _ => 1 / 2) 1 t)} := by
      simp [A, u]
      norm_num
    have h1 : (1 : ℝ) ∈ {t ∈ A 1 | 1 / 16 ≤ u 1 (update (fun _ => 1 / 2) 1 t)} := by
      simp [A, u]
      norm_num
    have hmid := hc h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp [A, u] at hmid
    norm_num at hmid
  · rintro ⟨a, ha, hne⟩
    have e0 : a 0 - a 1 = 0 := by simpa [u] using hne 0 (a 1) (ha 1 (mem_univ _))
    have e1 : a 0 ^ 2 ≤ (a 0 - a 1) ^ 2 := by simpa [u] using hne 1 0 (by simp [A])
    have e2 : (a 0 - 1) ^ 2 ≤ (a 0 - a 1) ^ 2 := by simpa [u] using hne 1 1 (by simp [A])
    rw [e0] at e1 e2
    nlinarith [sq_nonneg (a 0 - 1 / 2)]

end Acemoglu.RealAnalysis
