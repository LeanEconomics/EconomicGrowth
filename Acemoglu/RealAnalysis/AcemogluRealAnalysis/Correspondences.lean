/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import LeanEconomics.Topology.Berge
import MathematicalPreliminaries.Correspondences
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Correspondences and Berge's maximum theorem (Acemoglu, Appendix A, §A.5)

Upper and lower hemicontinuity in the open-set form of Definition A.24 and the sequential form
of Definition A.25, closed graphs (Definition A.26), Facts A.13–A.15, Example A.12, Berge's
maximum theorem (Theorem A.13), and Exercises A.17–A.19.

The open-set Definition A.24 is Mathlib's `UpperHemicontinuousAt` / `LowerHemicontinuousAt`
(`definition_A_24_uhc_iff`, `definition_A_24_lhc_iff`). The sequential Definition A.25 is SLP's
`IsUHC` / `IsLHC`
from `MathematicalPreliminaries.Correspondences` (`definition_A_25_uhc_iff_slp`,
`definition_A_25_lhc_iff_slp`).
Berge's theorem is proved from LeanEconomics' `continuousAt_maxValue`, `argmax_nonempty`,
`isCompact_argmax` and `upperHemicontinuousAt_argmax`.

## Main results

* `fact_A_13_uhc`, `fact_A_13_lhc` (Fact A.13: Def A.25 ⇒ Def A.24 in any metric spaces) and the
  converse `exercise_A_17_uhc`, `exercise_A_17_lhc` (Ex A.17, for compact-valued correspondences in
  any metric
  spaces).
* `fact_A_14_seq`, `fact_A_14` (Fact A.14 = Ex A.19), `fact_A_15` (Fact A.15),
  `example_A_12` (Example A.12: boundedness cannot be dropped in Fact A.15).
* `theorem_A_13_berge` (Thm A.13), `theorem_A_13_berge_seq` (with the sequential hypotheses of the
  book's proof), `theorem_A_13_instance` (the hypotheses hold together).
* `exercise_A_18_1` (Ex A.18(1)), `exercise_A_18_2` (Ex A.18(2)).

## Notes

Fact A.14 in the sequential form needs no closedness of values (Definition A.25 already places
the limit in `F x`). Facts A.13 and Exercise A.17 hold in arbitrary metric spaces, not only
Euclidean ones; Fact A.15 is proved for proper `Y` (such as `ℝ^K`).
-/

open Set Filter Topology

namespace Acemoglu.RealAnalysis

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Definition A.24(1) (MS p. 1135): `F` is upper hemicontinuous at `x` if for every open `V ⊇ F x`
some `ε`-neighbourhood of `x` is mapped into `V`. -/
def BookUHCAt (F : X → Set Y) (x : X) : Prop :=
  ∀ V : Set Y, IsOpen V → F x ⊆ V → ∃ ε > 0, ∀ x' ∈ Metric.ball x ε, F x' ⊆ V

/-- Definition A.24(3) (MS p. 1135): `F` is lower hemicontinuous at `x` if every open `V`
meeting `F x` meets `F x'` for all `x'` in some `ε`-neighbourhood of `x`. -/
def BookLHCAt (F : X → Set Y) (x : X) : Prop :=
  ∀ V : Set Y, IsOpen V → (F x ∩ V).Nonempty →
    ∃ ε > 0, ∀ x' ∈ Metric.ball x ε, (F x' ∩ V).Nonempty

/-- Definition A.25(1) (MS p. 1135): sequential upper hemicontinuity. -/
def SeqUHCAt (F : X → Set Y) (x : X) : Prop :=
  ∀ xs : ℕ → X, Tendsto xs atTop (𝓝 x) → ∀ ys : ℕ → Y, (∀ n, ys n ∈ F (xs n)) →
    ∃ y ∈ F x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ys ∘ φ) atTop (𝓝 y)

/-- Definition A.25(2) (MS p. 1136): sequential lower hemicontinuity. -/
def SeqLHCAt (F : X → Set Y) (x : X) : Prop :=
  (F x).Nonempty ∧ ∀ y ∈ F x, ∀ xs : ℕ → X, Tendsto xs atTop (𝓝 x) →
    ∃ N, ∃ ys : ℕ → Y, (∀ n ≥ N, ys n ∈ F (xs n)) ∧ Tendsto ys atTop (𝓝 y)

/-- Definition A.26 (MS p. 1136): `F` has a closed graph at `x`. -/
def ClosedGraphAt (F : X → Set Y) (x : X) : Prop :=
  ∀ (xs : ℕ → X) (ys : ℕ → Y) (y : Y), Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) →
    (∀ n, ys n ∈ F (xs n)) → y ∈ F x

/-- Acemoglu, Definition A.24(1), MS p. 1135: the book's open-set upper hemicontinuity is
Mathlib's `UpperHemicontinuousAt`. -/
theorem definition_A_24_uhc_iff (F : X → Set Y) (x : X) :
    BookUHCAt F x ↔ UpperHemicontinuousAt F x := by
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  exact forall₃_congr fun V _ _ => Metric.eventually_nhds_iff.symm

/-- Acemoglu, Definition A.24(3), MS p. 1135: the book's open-set lower hemicontinuity is
Mathlib's `LowerHemicontinuousAt`. -/
theorem definition_A_24_lhc_iff (F : X → Set Y) (x : X) :
    BookLHCAt F x ↔ LowerHemicontinuousAt F x := by
  rw [lowerHemicontinuousAt_iff]
  exact forall₃_congr fun V _ _ => Metric.eventually_nhds_iff.symm

/-- Acemoglu, Definition A.25(1), MS p. 1135: SLP's `IsUHC` is nonemptiness together with the
book's sequential upper hemicontinuity. -/
theorem definition_A_25_uhc_iff_slp (F : X → Set Y) (x : X) :
    StokeyLucasPrescott.MathematicalPreliminaries.IsUHC F x ↔ (F x).Nonempty ∧ SeqUHCAt F x :=
  Iff.rfl

/-- Acemoglu, Definition A.25(2), MS p. 1136: the book's sequential lower hemicontinuity is SLP's
`IsLHC`. -/
theorem definition_A_25_lhc_iff_slp (F : X → Set Y) (x : X) :
    StokeyLucasPrescott.MathematicalPreliminaries.IsLHC F x ↔ SeqLHCAt F x :=
  Iff.rfl

/-- A sequence whose `n`-th term is within `1/(n+1)` of `x` converges to `x`. -/
theorem correspondences_tendsto_of_dist_lt {xs : ℕ → X} {x : X}
    (h : ∀ n : ℕ, dist (xs n) x < 1 / ((n : ℝ) + 1)) : Tendsto xs atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (h n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Acemoglu, Fact A.13 (upper part), MS p. 1136: sequential upper hemicontinuity (Def A.25)
implies open-set upper hemicontinuity (Def A.24). -/
theorem fact_A_13_uhc {F : X → Set Y} {x : X} (h : SeqUHCAt F x) : UpperHemicontinuousAt F x := by
  rw [← definition_A_24_uhc_iff]
  intro V hV hFV
  by_contra hcon
  push Not at hcon
  have hpt : ∀ n : ℕ, ∃ x', dist x' x < 1 / ((n : ℝ) + 1) ∧ ∃ y ∈ F x', y ∉ V := by
    intro n
    obtain ⟨x', hx', hsub⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨y, hy, hyV⟩ := not_subset.1 hsub
    exact ⟨x', hx', y, hy, hyV⟩
  choose xs hxs ys hys hysV using hpt
  obtain ⟨y, hy, φ, -, hφ⟩ := h xs (correspondences_tendsto_of_dist_lt hxs) ys hys
  have hyc : y ∈ Vᶜ :=
    hV.isClosed_compl.mem_of_tendsto hφ (Eventually.of_forall fun n => hysV (φ n))
  exact hyc (hFV hy)

/-- Acemoglu, Fact A.13 (lower part), MS p. 1136: sequential lower hemicontinuity (Def A.25)
implies open-set lower hemicontinuity (Def A.24). -/
theorem fact_A_13_lhc {F : X → Set Y} {x : X} (h : SeqLHCAt F x) : LowerHemicontinuousAt F x := by
  rw [← definition_A_24_lhc_iff]
  rintro V hV ⟨y, hyF, hyV⟩
  by_contra hcon
  push Not at hcon
  have hpt : ∀ n : ℕ, ∃ x', dist x' x < 1 / ((n : ℝ) + 1) ∧ ¬ (F x' ∩ V).Nonempty := by
    intro n
    obtain ⟨x', hx', hne⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x', hx', not_nonempty_iff_eq_empty.2 hne⟩
  choose xs hxs hempty using hpt
  obtain ⟨N, ys, hys, hlim⟩ := h.2 y hyF xs (correspondences_tendsto_of_dist_lt hxs)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (hV.mem_nhds hyV))
  exact hempty (max N M) ⟨ys (max N M), hys _ (le_max_left _ _), hM _ (le_max_right _ _)⟩

/-- Acemoglu, Exercise A.17 (upper part), MS p. 1157: for compact-valued correspondences the
open-set definition implies the sequential one (in any metric spaces, not only Euclidean). -/
theorem exercise_A_17_uhc {F : X → Set Y} {x : X} (h : UpperHemicontinuousAt F x)
    (hc : IsCompact (F x)) : SeqUHCAt F x := by
  intro xs hxs ys hys
  have hl : map ys atTop ≤ 𝓝ˢ (F x) := by
    intro t ht
    obtain ⟨U, ⟨hUo, hFU⟩, hUt⟩ := (hasBasis_nhdsSet (F x)).mem_iff.1 ht
    have hev := hxs.eventually (upperHemicontinuousAt_iff_forall_isOpen.1 h U hUo hFU)
    rw [mem_map]
    filter_upwards [hev] with n hn
    exact hUt (hn (hys n))
  obtain ⟨y, hy, hcl⟩ : ∃ y ∈ F x, MapClusterPt y atTop ys := by
    by_contra hno
    push Not at hno
    have hdis : Disjoint (𝓝ˢ (F x)) (map ys atTop) :=
      hc.disjoint_nhdsSet_left.2 fun y hy => disjoint_iff.2 (not_neBot.1 (hno y hy))
    exact (map_neBot (f := atTop) (m := ys)).ne (disjoint_self.1 (hdis.mono_left hl))
  obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
  exact ⟨y, hy, φ, hφ, hlim⟩

/-- Acemoglu, Exercise A.17 (lower part), MS p. 1157: the open-set definition of lower
hemicontinuity implies the sequential one (for nonempty `F x`). -/
theorem exercise_A_17_lhc {F : X → Set Y} {x : X} (h : LowerHemicontinuousAt F x)
    (hne : (F x).Nonempty) : SeqLHCAt F x := by
  refine ⟨hne, fun y hy xs hxs => ?_⟩
  obtain ⟨ys, hev, hlim⟩ := h.exists_seq_tendsto hxs hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, ys, hN, hlim⟩

/-- Acemoglu, Fact A.14, MS p. 1136 (Exercise A.19), sequential form: a correspondence that is
upper hemicontinuous at `x` in the sense of Definition A.25 has a closed graph at `x`. -/
theorem fact_A_14_seq {F : X → Set Y} {x : X} (h : SeqUHCAt F x) : ClosedGraphAt F x := by
  intro xs ys y hxs hys hmem
  obtain ⟨y', hy', φ, hφ, hlim⟩ := h xs hxs ys hmem
  have := tendsto_nhds_unique (hys.comp hφ.tendsto_atTop) hlim
  rw [this]
  exact hy'

/-- Acemoglu, Fact A.14, MS p. 1136 (Exercise A.19): an upper hemicontinuous correspondence (Def
A.24) with a closed value at `x` has a closed graph at `x`. -/
theorem fact_A_14 {F : X → Set Y} {x : X} (h : UpperHemicontinuousAt F x) (hcl : IsClosed (F x)) :
    ClosedGraphAt F x := fun _ _ _ hxs hys hmem =>
  h.mem_of_tendsto hcl hxs (Frequently.of_forall hmem) hys

/-- Acemoglu, Fact A.15, MS p. 1137: a correspondence into a proper space (such as `ℝ^K`) with a
closed graph at `x` and bounded on a neighbourhood of `x` is upper hemicontinuous at `x`, in
both the sequential and the open-set sense. -/
theorem fact_A_15 [ProperSpace Y] {F : X → Set Y} {x : X} (hcg : ClosedGraphAt F x)
    (hb : ∃ V ∈ 𝓝 x, Bornology.IsBounded (⋃ x' ∈ V, F x')) :
    SeqUHCAt F x ∧ UpperHemicontinuousAt F x := by
  have hseq : SeqUHCAt F x := by
    intro xs hxs ys hys
    obtain ⟨V, hV, hbdd⟩ := hb
    have hfreq : ∃ᶠ n in atTop, ys n ∈ ⋃ x' ∈ V, F x' :=
      (hxs.eventually hV).frequently.mono fun n hn => mem_biUnion hn (hys n)
    obtain ⟨y, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded hbdd hfreq
    exact ⟨y, hcg (xs ∘ φ) (ys ∘ φ) y (hxs.comp hφ.tendsto_atTop) hlim fun n => hys (φ n),
      φ, hφ, hlim⟩
  exact ⟨hseq, fact_A_13_uhc hseq⟩

/-- The correspondence of Example A.12: `F(x) = {log x, 0}` (in Lean `log 0 = 0`, so
`F(0) = {0}` as in the book). -/
noncomputable def correspondences_exampleA12 (x : ℝ) : Set ℝ := {Real.log x, 0}

/-- Acemoglu, Example A.12, MS p. 1137: `F(x) = {log x, 0}` has a closed graph at `0` but is not
upper hemicontinuous there (in either sense), so by Fact A.15 it is unbounded on every
neighbourhood of `0`: the boundedness hypothesis of Fact A.15 cannot be dropped. -/
theorem example_A_12 :
    ClosedGraphAt correspondences_exampleA12 0 ∧ ¬ SeqUHCAt correspondences_exampleA12 0 ∧
      ¬ UpperHemicontinuousAt correspondences_exampleA12 0 ∧
      ¬ ∃ V ∈ 𝓝 (0 : ℝ), Bornology.IsBounded (⋃ x' ∈ V, correspondences_exampleA12 x') := by
  have hcg : ClosedGraphAt correspondences_exampleA12 0 := by
    intro xs ys y hxs hys hmem
    by_contra hy
    have hy0 : y ≠ 0 := fun h => hy (by simp [correspondences_exampleA12, h])
    have hne : ∀ᶠ n in atTop, ys n ≠ 0 := hys.eventually_ne hy0
    have hlog : ∀ᶠ n in atTop, ys n = Real.log (xs n) := hne.mono fun n hn => by
      rcases hmem n with h | h
      · exact h
      · exact absurd h hn
    have hxne : ∀ᶠ n in atTop, xs n ∈ ({0} : Set ℝ)ᶜ := (hne.and hlog).mono fun n hn => by
      intro h0
      rw [mem_singleton_iff] at h0
      rw [hn.2, h0, Real.log_zero] at hn
      exact hn.1 rfl
    have hwithin : Tendsto xs atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hxs, hxne⟩
    have hbot : Tendsto (fun n => Real.log (xs n)) atTop atBot :=
      Real.tendsto_log_nhdsNE_zero.comp hwithin
    exact not_tendsto_nhds_of_tendsto_atBot hbot y (hys.congr' hlog)
  have hnseq : ¬ SeqUHCAt correspondences_exampleA12 0 := by
    intro h
    have hxs : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    obtain ⟨y, -, φ, hφ, hlim⟩ := h _ hxs (fun n => -(n : ℝ)) fun n => by
      left
      rw [Real.log_exp]
    have hbot : Tendsto ((fun n : ℕ => -(n : ℝ)) ∘ φ) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    exact not_tendsto_nhds_of_tendsto_atBot hbot y hlim
  have hcpt : IsCompact (correspondences_exampleA12 0) :=
    ((Set.finite_singleton 0).insert (Real.log 0)).isCompact
  have hnuhc : ¬ UpperHemicontinuousAt correspondences_exampleA12 0 := fun h =>
    hnseq (exercise_A_17_uhc h hcpt)
  exact ⟨hcg, hnseq, hnuhc, fun hb => hnseq (fact_A_15 hcg hb).1⟩

/-! ### Berge's maximum theorem -/

/-- The value `M(x) = max {f(x,y) : y ∈ G(x)}` of Theorem A.13. -/
noncomputable def correspondences_value (f : X × Y → ℝ) (G : X → Set Y) (x : X) : ℝ :=
  LeanEconomics.maxValue (fun x y => f (x, y)) G x

/-- The maximisers `Π(x) = argmax {f(x,y) : y ∈ G(x)}` of Theorem A.13. -/
def correspondences_argmax (f : X × Y → ℝ) (G : X → Set Y) (x : X) : Set Y :=
  LeanEconomics.argmax (fun x y => f (x, y)) G x

/-- Acemoglu, Theorem A.13 (Berge's Maximum Theorem), MS p. 1137: let `f` be continuous and `G`
nonempty- and compact-valued and continuous (upper and lower hemicontinuous) at `x`. Then
(1) the maximum `M(x)` is attained and `M` is continuous at `x`; (2) the set of maximisers
`Π` is nonempty- and compact-valued, upper hemicontinuous at `x` (in both the open-set and the
sequential sense) and has a closed graph at `x`. -/
theorem theorem_A_13_berge {f : X × Y → ℝ} (hf : Continuous f) {G : X → Set Y}
    (hne : ∀ x, (G x).Nonempty) (hcpt : ∀ x, IsCompact (G x)) {x : X}
    (huhc : UpperHemicontinuousAt G x) (hlhc : LowerHemicontinuousAt G x) :
    (∃ y ∈ G x, correspondences_value f G x = f (x, y) ∧ ∀ z ∈ G x, f (x, z) ≤ f (x, y)) ∧
      ContinuousAt (correspondences_value f G) x ∧
      (∀ x', (correspondences_argmax f G x').Nonempty) ∧
      (∀ x', IsCompact (correspondences_argmax f G x')) ∧
      UpperHemicontinuousAt (correspondences_argmax f G) x ∧
      SeqUHCAt (correspondences_argmax f G) x ∧
      ClosedGraphAt (correspondences_argmax f G) x := by
  have hf' : Continuous (Function.uncurry fun x y => f (x, y)) := hf
  have hPiuhc : UpperHemicontinuousAt (correspondences_argmax f G) x :=
    LeanEconomics.upperHemicontinuousAt_argmax hf' hne hcpt huhc hlhc
  have hPic : ∀ x', IsCompact (correspondences_argmax f G x') := fun x' =>
    LeanEconomics.isCompact_argmax hf' (hcpt x')
  exact ⟨LeanEconomics.exists_maxValue_eq hf' (hne x) (hcpt x),
    LeanEconomics.continuousAt_maxValue hf' hne hcpt huhc hlhc,
    fun x' => LeanEconomics.argmax_nonempty hf' (hne x') (hcpt x'), hPic, hPiuhc,
    exercise_A_17_uhc hPiuhc (hPic x), fact_A_14 hPiuhc (hPic x).isClosed⟩

/-- Acemoglu, Theorem A.13, MS p. 1137, with the sequential hypotheses (Definition A.25) the
book's proof works with: by Fact A.13 they imply the open-set ones, so the value is continuous at
`x` and the maximisers are upper hemicontinuous at `x` in the sequential sense. -/
theorem theorem_A_13_berge_seq {f : X × Y → ℝ} (hf : Continuous f) {G : X → Set Y}
    (hne : ∀ x, (G x).Nonempty) (hcpt : ∀ x, IsCompact (G x)) {x : X}
    (huhc : SeqUHCAt G x) (hlhc : SeqLHCAt G x) :
    ContinuousAt (correspondences_value f G) x ∧ SeqUHCAt (correspondences_argmax f G) x :=
  have h := theorem_A_13_berge hf hne hcpt (fact_A_13_uhc huhc) (fact_A_13_lhc hlhc)
  ⟨h.2.1, h.2.2.2.2.2.1⟩

/-- The hypotheses of Theorem A.13 hold together: `f(x,y) = x y` on `ℝ × ℝ` with the constant
constraint `G(x) = [0,1]`. -/
theorem theorem_A_13_instance :
    Continuous (fun p : ℝ × ℝ => p.1 * p.2) ∧ (Icc (0 : ℝ) 1).Nonempty ∧
      IsCompact (Icc (0 : ℝ) 1) ∧
      (∀ x : ℝ, UpperHemicontinuousAt (fun _ : ℝ => Icc (0 : ℝ) 1) x) ∧
      ∀ x : ℝ, LowerHemicontinuousAt (fun _ : ℝ => Icc (0 : ℝ) 1) x :=
  ⟨continuous_fst.mul continuous_snd, nonempty_Icc.2 zero_le_one, isCompact_Icc,
    fun _ => UpperHemicontinuousAt.const,
    fun _ => LowerHemicontinuousAt.const⟩

/-! ### Exercise A.18 -/

/-- Acemoglu, Exercise A.18(1), MS p. 1157: `G(x) = {y : x y ≤ 0}` is not a continuous
correspondence: it is not lower hemicontinuous at `0` (where `G(0) = ℝ` while
`G(x) = (-∞, 0]` for `x > 0`). It is upper hemicontinuous at `0`. -/
theorem exercise_A_18_1 :
    UpperHemicontinuousAt (fun x : ℝ => {y : ℝ | x * y ≤ 0}) 0 ∧
      ¬ LowerHemicontinuousAt (fun x : ℝ => {y : ℝ | x * y ≤ 0}) 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [upperHemicontinuousAt_iff_forall_isOpen]
    intro V _ hV
    refine Eventually.of_forall fun x' y _ => hV ?_
    simp
  · rw [lowerHemicontinuousAt_iff] at h
    have hev := h (Ioi 0) isOpen_Ioi ⟨1, by simp, by simp⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨y, hy, hy0⟩ := hball (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith)
    simp only [mem_ofPred_eq] at hy
    rw [mem_Ioi] at hy0
    have : 0 < ε / 2 * y := mul_pos (by linarith) hy0
    linarith

/-- Acemoglu, Exercise A.18(2), MS p. 1158: with `a < b`, `G₁(x) = (-∞, x]` and
`G₂(x) = {a, b}` are continuous correspondences but their intersection is not lower
hemicontinuous at `x = b` (it is `{a, b}` at `b` and `{a}` just below `b`). -/
theorem exercise_A_18_2 {a b : ℝ} (hab : a < b) :
    (∀ x : ℝ, UpperHemicontinuousAt (fun x : ℝ => Iic x) x ∧
      LowerHemicontinuousAt (fun x : ℝ => Iic x) x) ∧
      (∀ x : ℝ, UpperHemicontinuousAt (fun _ : ℝ => ({a, b} : Set ℝ)) x ∧
        LowerHemicontinuousAt (fun _ : ℝ => ({a, b} : Set ℝ)) x) ∧
      ¬ LowerHemicontinuousAt (fun x : ℝ => Iic x ∩ {a, b}) b := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun _ => ⟨UpperHemicontinuousAt.const,
    LowerHemicontinuousAt.const⟩, fun h => ?_⟩
  · rw [upperHemicontinuousAt_iff_forall_isOpen]
    intro V hV hxV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x (hxV (mem_Iic.2 le_rfl))
    filter_upwards [Iio_mem_nhds (show x < x + ε / 2 by linarith)] with x' hx' y hy
    rcases le_or_gt y x with hyx | hyx
    · exact hxV hyx
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [mem_Iic] at hy
      rw [mem_Iio] at hx'
      constructor <;> linarith
  · rw [lowerHemicontinuousAt_iff]
    rintro V hV ⟨y, hyx, hyV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV y hyV
    have hz : y - ε / 2 ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    rw [mem_Iic] at hyx
    filter_upwards [Ioi_mem_nhds (show y - ε / 2 < x by linarith)] with x' hx'
    exact ⟨y - ε / 2, mem_Iic.2 (le_of_lt hx'), hz⟩
  · rw [lowerHemicontinuousAt_iff] at h
    have hev := h (Ioi ((a + b) / 2)) isOpen_Ioi
      ⟨b, ⟨mem_Iic.2 le_rfl, Or.inr rfl⟩, by rw [mem_Ioi]; linarith⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set x' := b - min (ε / 2) ((b - a) / 2) with hx'
    have hm1 : 0 < min (ε / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
    have hm2 : min (ε / 2) ((b - a) / 2) ≤ ε / 2 := min_le_left _ _
    have hm3 : min (ε / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
    obtain ⟨y, ⟨hyx, hyab⟩, hyV⟩ := hball (y := x') (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    rw [mem_Iic] at hyx
    rw [mem_Ioi] at hyV
    rcases hyab with rfl | hyb
    · linarith
    · rw [mem_singleton_iff] at hyb
      subst hyb
      linarith

end Acemoglu.RealAnalysis
