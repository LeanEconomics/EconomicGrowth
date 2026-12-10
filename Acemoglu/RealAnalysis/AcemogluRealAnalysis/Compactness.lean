/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A minimal amount of topology: continuity and compactness (Acemoglu, Appendix A, §A.3)

Topological spaces, bases, metrizability, convergence and continuity in topological spaces
(Definitions A.15–A.21, Facts A.8–A.10, Theorems A.4–A.5), compactness (Theorem A.6
Heine–Borel, Lemma A.2 = Fact A.11, Theorem A.7 Bolzano–Weierstrass, Theorem A.8), Weierstrass's
theorem (Theorem A.9) and Corollary A.1, with Exercises A.13–A.14.

## Main results

* `definition_A_15_topology_properties`, `definition_A_16_open_eq_sUnion`, `example_A_9_discrete`,
  `example_A_9_indiscrete` (Def A.15–A.16, Example A.9).
* `fact_A_8` (Fact A.8 for the corrected Definition A.17).
* `definition_A_18_tendsto_iff`, `definition_A_19_continuousAt_iff`, `theorem_A_4` (Thm A.4),
  `theorem_A_5_nets`
  (Thm A.5, nets indexed by directed sets), `fact_A_9` (Fact A.9).
* `definition_A_21_isCompact_iff`, `fact_A_10` (Def A.20–A.21, Fact A.10).
* `theorem_A_6_heineBorel` (Thm A.6), `lemma_A_2_factA11` (Lemma A.2 / Fact A.11, Ex A.14),
  `theorem_A_7_bolzanoWeierstrass` (Thm A.7), `theorem_A_8` (Thm A.8),
  `theorem_A_9_weierstrass` (Thm A.9, corrected), `corollary_A_1` (Cor A.1, corrected),
  `exercise_A_13_t2` (Ex A.13), `example_A_10_not_compact` (Example A.10).

## Corrections

* `definition_A_17_printed_trivial`, `fact_A_8_printed_false`: Definition A.17 as printed asks only
  that
  every open set of `τ` be open for the metric; the discrete metric then makes every topological
  space "metrizable", and Fact A.8 fails (the indiscrete two-point space is not Hausdorff).
* `theorem_A_6_subspace_false`: Heine–Borel needs the ambient Euclidean set to be closed; in
  `X = (0,1)` the set `(0,1/2]` is closed in `X` and bounded but not compact.
* `theorem_A_9_printed_false`, `theorem_A_9_empty_false`: Weierstrass's theorem needs `f`
  continuous and the compact set nonempty.
* `corollary_A_1_printed_false`: Corollary A.1 needs compactness (`f(x) = x` on `ℝ`).
-/

open Set Filter Topology

namespace Acemoglu.RealAnalysis

universe u

/-- Acemoglu, Definition A.15, MS p. 1126: a topology contains `∅` and `X` and is closed under
arbitrary unions and finite intersections. -/
theorem definition_A_15_topology_properties {X : Type*} [TopologicalSpace X] :
    IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) ∧
      (∀ S : Set (Set X), (∀ V ∈ S, IsOpen V) → IsOpen (⋃₀ S)) ∧
      (∀ S : Set (Set X), S.Finite → (∀ V ∈ S, IsOpen V) → IsOpen (⋂₀ S)) :=
  ⟨isOpen_empty, isOpen_univ, fun _ h => isOpen_sUnion h, fun _ hS h => hS.isOpen_sInter h⟩

/-- Acemoglu, Definition A.16, MS p. 1127: every open set is a union of members of a base. -/
theorem definition_A_16_open_eq_sUnion {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hB : TopologicalSpace.IsTopologicalBasis B) {V : Set X} (hV : IsOpen V) :
    ∃ S ⊆ B, V = ⋃₀ S :=
  hB.open_eq_sUnion hV

/-- Acemoglu, Example A.9(2), MS p. 1127: in the discrete topology every set is open. -/
theorem example_A_9_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] (V : Set X) :
    IsOpen V :=
  isOpen_discrete V

/-- Acemoglu, Example A.9(3), MS p. 1127: in the indiscrete topology the only open sets are `∅`
and `X`. -/
theorem example_A_9_indiscrete {X : Type*} (V : Set X) : IsOpen[⊤] V ↔ V = ∅ ∨ V = univ :=
  TopologicalSpace.isOpen_top_iff V

/-- The discrete metric (`d(x,y) = 1` for `x ≠ y`), used for Definition A.17 and Example A.10;
its topology is (definitionally) the discrete topology `⊥`. -/
@[instance_reducible]
noncomputable def compactness_discreteMetric (X : Type*) : MetricSpace X := by
  classical
  exact @MetricSpace.ofDistTopology X ⊥ (fun x y => if x = y then 0 else 1)
    (fun x => by simp)
    (fun x y => by
      by_cases h : x = y
      · simp [h]
      · simp [h, Ne.symm h])
    (fun x y z => by
      by_cases hxz : x = z
      · simp only [hxz, ite_true]
        split_ifs <;> norm_num
      · simp only [hxz, ite_false]
        by_cases hxy : x = y
        · subst hxy
          simp [hxz]
        · simp only [hxy, ite_false]
          split_ifs <;> norm_num)
    (fun s => ⟨fun _ x hx => ⟨1 / 2, by norm_num, fun y hy => by
      by_cases hxy : x = y
      · exact hxy ▸ hx
      · simp only [hxy, ite_false] at hy
        norm_num at hy⟩, fun _ => trivial⟩)
    (fun x y h => by
      by_contra hxy
      simp [hxy] at h)

/-- In the discrete metric every set is open. -/
theorem compactness_discreteMetric_isOpen (X : Type*) (V : Set X) :
    IsOpen[(compactness_discreteMetric X).toUniformSpace.toTopologicalSpace] V :=
  trivial

/-- Definition A.17 as printed (MS p. 1127): `(X, τ)` is "metrizable" if some metric makes every
`τ`-open set open (only one inclusion of open sets is required). -/
def PrintedMetrizable (X : Type*) (τ : TopologicalSpace X) : Prop :=
  ∃ m : MetricSpace X, ∀ V : Set X, IsOpen[τ] V → IsOpen[m.toUniformSpace.toTopologicalSpace] V

/-- **Correction to Definition A.17**, MS p. 1127: as printed, every topological space is
metrizable, via the discrete metric. The definition must ask for the same open sets (Mathlib's
`TopologicalSpace.MetrizableSpace`). -/
theorem definition_A_17_printed_trivial (X : Type*) (τ : TopologicalSpace X) :
    PrintedMetrizable X τ :=
  ⟨compactness_discreteMetric X, fun V _ => compactness_discreteMetric_isOpen X V⟩

/-- **Correction to Fact A.8**, MS p. 1128: with the printed Definition A.17 the fact is false.
The two-point indiscrete space is "metrizable" in the printed sense but is not Hausdorff,
whereas every metric space is (Exercise A.13). -/
theorem fact_A_8_printed_false :
    PrintedMetrizable Bool ⊤ ∧ ¬ @T2Space Bool ⊤ := by
  refine ⟨definition_A_17_printed_trivial Bool ⊤, fun h => ?_⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := @t2_separation Bool ⊤ h true false (by decide)
  rw [TopologicalSpace.isOpen_top_iff] at hU hV
  rcases hU with hU | hU
  · rw [hU] at hxU
    exact hxU
  · rcases hV with hV | hV
    · rw [hV] at hyV
      exact hyV
    · rw [hU, hV] at hUV
      exact (univ_nonempty.mono le_rfl).ne_empty (disjoint_self.1 hUV)

/-- Acemoglu, Fact A.8, MS p. 1128, for the corrected Definition A.17: if a topology has exactly
the open sets of a metric, it has the topological properties of the metric space; for example it
is Hausdorff and its closed sets are the sequentially closed sets. -/
theorem fact_A_8 {X : Type*} (τ : TopologicalSpace X) (m : MetricSpace X)
    (h : ∀ V : Set X, IsOpen[τ] V ↔ IsOpen[m.toUniformSpace.toTopologicalSpace] V) :
    @T2Space X τ ∧ ∀ S : Set X, IsClosed[τ] S ↔ @IsSeqClosed X τ S := by
  have heq : τ = m.toUniformSpace.toTopologicalSpace := TopologicalSpace.ext (funext fun V =>
    propext (h V))
  subst heq
  exact ⟨inferInstance, fun S => isSeqClosed_iff_isClosed.symm⟩

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Acemoglu, Definition A.18, MS p. 1128: a sequence converges to `L` when it is eventually in
every open set containing `L`. -/
theorem definition_A_18_tendsto_iff (x : ℕ → X) (L : X) :
    Tendsto x atTop (𝓝 L) ↔ ∀ V : Set X, IsOpen V → L ∈ V → ∃ N, ∀ n ≥ N, x n ∈ V := by
  rw [(nhds_basis_opens L).tendsto_right_iff]
  simp only [eventually_atTop]
  exact ⟨fun h V hV hL => h V ⟨hL, hV⟩, fun h V hV => h V hV.2 hV.1⟩

/-- Acemoglu, Definition A.19, MS p. 1128: continuity at a point in a topological space. -/
theorem definition_A_19_continuousAt_iff (φ : X → Y) (x : X) :
    ContinuousAt φ x ↔
      ∀ U : Set Y, IsOpen U → φ x ∈ U → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ φ '' V ⊆ U := by
  rw [ContinuousAt, (nhds_basis_opens x).tendsto_iff (nhds_basis_opens (φ x))]
  constructor
  · intro h U hU hxU
    obtain ⟨V, ⟨hxV, hV⟩, hVU⟩ := h U ⟨hxU, hU⟩
    exact ⟨V, hV, hxV, image_subset_iff.2 hVU⟩
  · intro h U hU
    obtain ⟨V, hV, hxV, hVU⟩ := h U hU.2 hU.1
    exact ⟨V, ⟨hxV, hV⟩, image_subset_iff.1 hVU⟩

/-- Acemoglu, Theorem A.4 (Open Sets and Continuity II), MS p. 1128: a map between topological
spaces is continuous if and only if preimages of open sets are open. -/
theorem theorem_A_4 (φ : X → Y) :
    (∀ x, ContinuousAt φ x) ↔ ∀ U : Set Y, IsOpen U → IsOpen (φ ⁻¹' U) := by
  rw [← continuous_iff_continuousAt]
  exact continuous_def

/-- Acemoglu, Fact A.9, MS p. 1129: every real function on a discrete space is continuous. -/
theorem fact_A_9 [DiscreteTopology X] (f : X → ℝ) : Continuous f :=
  continuous_of_discreteTopology

/-- Acemoglu, Definitions A.20–A.21, MS p. 1129: a set is compact when every open cover has a
finite subcover. -/
theorem definition_A_21_isCompact_iff {X : Type u} [TopologicalSpace X] (S : Set X) :
    IsCompact S ↔ ∀ (ι : Type u) (U : ι → Set X),
      (∀ i, IsOpen (U i)) → S ⊆ ⋃ i, U i → ∃ t : Finset ι, S ⊆ ⋃ i ∈ t, U i :=
  ⟨fun h _ U => isCompact_iff_finite_subcover.1 h U, fun h =>
    isCompact_iff_finite_subcover.2 fun {ι} U => h ι U⟩

/-- Acemoglu, Fact A.10, MS p. 1129: every set has an open cover (by `X` itself). -/
theorem fact_A_10 (S : Set X) : ∃ U : Unit → Set X, (∀ i, IsOpen (U i)) ∧ S ⊆ ⋃ i, U i :=
  ⟨fun _ => univ, fun _ => isOpen_univ, fun x _ => mem_iUnion.2 ⟨(), mem_univ x⟩⟩

/-- Acemoglu, Lemma A.2 / Fact A.11, MS p. 1130 (Exercise A.14): a closed subset of a compact
set is compact, and the intersection of a closed set with a compact set is compact. -/
theorem lemma_A_2_factA11 {S T : Set X} (hS : IsCompact S) (hT : IsClosed T) :
    (T ⊆ S → IsCompact T) ∧ IsCompact (T ∩ S) :=
  ⟨fun hTS => hS.of_isClosed_subset hT hTS, hS.inter_left hT⟩

/-- Acemoglu, Theorem A.8 (Continuity and Compact Images), MS p. 1130: the continuous image of a
compact set is compact. -/
theorem theorem_A_8 {φ : X → Y} (hφ : Continuous φ) {S : Set X} (hS : IsCompact S) :
    IsCompact (φ '' S) :=
  hS.image hφ

/-- Acemoglu, Theorem A.9 (Weierstrass's Theorem), MS p. 1131, corrected: a function continuous
on a nonempty compact set attains its maximum and its minimum there, so the argmax and argmin
are nonempty. -/
theorem theorem_A_9_weierstrass {f : X → ℝ} {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    (hf : ContinuousOn f S) : (∃ x ∈ S, IsMaxOn f S x) ∧ ∃ x ∈ S, IsMinOn f S x :=
  ⟨hS.exists_isMaxOn hne hf, hS.exists_isMinOn hne hf⟩

/-- Acemoglu, Corollary A.1, MS p. 1131, corrected: a continuous real function on a compact
space is bounded (`|f x| < M` for some `M`). -/
theorem corollary_A_1 [CompactSpace X] {f : X → ℝ} (hf : Continuous f) : ∃ M, ∀ x, |f x| < M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M + 1, fun x => lt_of_le_of_lt (by simpa using hM x (mem_univ x)) (lt_add_one M)⟩

end Topological

/-- Acemoglu, Theorem A.5 (Continuity and Convergence of Nets), MS p. 1129: `φ` is continuous
at `x` if and only if `φ(x_α) → φ(x)` for every net `x_α → x`. Nets are indexed by nonempty
directed sets; the book's proof of the converse uses the neighbourhoods of `x` ordered by
reverse inclusion, which is directed but not totally ordered. -/
theorem theorem_A_5_nets {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X → Y) (x : X) :
    ContinuousAt φ x ↔ ∀ (A : Type u) [Preorder A] [IsDirectedOrder A] [Nonempty A] (xs : A → X),
      Tendsto xs atTop (𝓝 x) → Tendsto (φ ∘ xs) atTop (𝓝 (φ x)) := by
  constructor
  · intro hφ A _ _ _ xs hxs
    exact hφ.tendsto.comp hxs
  · intro h
    by_contra hφ
    rw [ContinuousAt, tendsto_def] at hφ
    push Not at hφ
    obtain ⟨U, hU, hnot⟩ := hφ
    have hpt : ∀ V : {V : Set X // V ∈ 𝓝 x}, ∃ y ∈ V.1, φ y ∉ U := by
      intro V
      by_contra hc
      push Not at hc
      exact hnot (mem_of_superset V.2 hc)
    choose xs hxsV hxsU using hpt
    have : IsDirectedOrder {V : Set X // V ∈ 𝓝 x}ᵒᵈ :=
      ⟨fun a b => ⟨OrderDual.toDual ⟨(OrderDual.ofDual a).1 ∩ (OrderDual.ofDual b).1,
        inter_mem (OrderDual.ofDual a).2 (OrderDual.ofDual b).2⟩,
        inter_subset_left, inter_subset_right⟩⟩
    have : Nonempty {V : Set X // V ∈ 𝓝 x}ᵒᵈ :=
      ⟨OrderDual.toDual ⟨univ, univ_mem⟩⟩
    have hlim : Tendsto (fun V : {V : Set X // V ∈ 𝓝 x}ᵒᵈ => xs (OrderDual.ofDual V)) atTop
        (𝓝 x) := by
      rw [tendsto_def]
      intro W hW
      rw [mem_atTop_sets]
      refine ⟨OrderDual.toDual ⟨W, hW⟩, fun b hb => ?_⟩
      exact hb (hxsV (OrderDual.ofDual b))
    have := (h _ _ hlim).eventually (IsOpen.mem_nhds (isOpen_interior) (mem_interior_iff_mem_nhds.2
      hU))
    obtain ⟨b, hb⟩ := this.exists
    exact hxsU (OrderDual.ofDual b) (interior_subset hb)

/-- Acemoglu, Theorem A.6 (Heine–Borel), MS p. 1129: a subset of `ℝ^K` is compact if and only if
it is closed and bounded. -/
theorem theorem_A_6_heineBorel {K : ℕ} (S : Set (EuclideanSpace ℝ (Fin K))) :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S :=
  Metric.isCompact_iff_isClosed_bounded

/-- **Correction to Theorem A.6**, MS p. 1129: the ambient set must be all of `ℝ^K` (or closed in
it). In the subspace `X = (0,1)` of `ℝ`, the set `(0,1/2]` is closed in `X` and bounded but not
compact. -/
theorem theorem_A_6_subspace_false :
    IsClosed {y : Ioo (0 : ℝ) 1 | (y : ℝ) ≤ 1 / 2} ∧
      Bornology.IsBounded {y : Ioo (0 : ℝ) 1 | (y : ℝ) ≤ 1 / 2} ∧
      ¬ IsCompact {y : Ioo (0 : ℝ) 1 | (y : ℝ) ≤ 1 / 2} := by
  refine ⟨isClosed_le continuous_subtype_val continuous_const, ?_, fun hc => ?_⟩
  · rw [Metric.isBounded_iff]
    refine ⟨1, fun a _ b _ => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]
  · have hK := (hc.image continuous_subtype_val).isClosed
    have hseq : Tendsto (fun n : ℕ => 1 / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
      rwa [mul_zero] at this
    have hmem : ∀ n : ℕ, 1 / 2 * (1 / ((n : ℝ) + 1)) ∈
        Subtype.val '' {y : Ioo (0 : ℝ) 1 | (y : ℝ) ≤ 1 / 2} := by
      intro n
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have hpos : (0 : ℝ) < 1 / 2 * (1 / ((n : ℝ) + 1)) := by positivity
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hle : 1 / 2 * (1 / ((n : ℝ) + 1)) ≤ 1 / 2 := by nlinarith
      exact ⟨⟨1 / 2 * (1 / ((n : ℝ) + 1)), hpos, by linarith⟩, hle, rfl⟩
    obtain ⟨y, -, hy⟩ := hK.mem_of_tendsto hseq (Eventually.of_forall hmem)
    exact absurd hy (ne_of_gt y.2.1)

/-- Acemoglu, Example A.10, MS p. 1130: with the discrete metric, an infinite set (such as the
set of unit sequences `(1,0,0,...)`, `(0,1,0,...)`, ...) is closed and bounded but not
compact. -/
theorem example_A_10_not_compact {X : Type*} {S : Set X} (hS : S.Infinite) :
    IsClosed[(compactness_discreteMetric X).toUniformSpace.toTopologicalSpace] S ∧
      @Bornology.IsBounded X (compactness_discreteMetric X).toBornology S ∧
      ¬ @IsCompact X (compactness_discreteMetric X).toUniformSpace.toTopologicalSpace S := by
  let := compactness_discreteMetric X
  have : DiscreteTopology X := ⟨rfl⟩
  refine ⟨isClosed_discrete S, ?_, fun hc => hS (isCompact_iff_finite.1 hc)⟩
  rw [Metric.isBounded_iff]
  refine ⟨1, fun a _ b _ => ?_⟩
  classical
  change (if a = b then (0 : ℝ) else 1) ≤ 1
  split_ifs <;> norm_num

section Metric

variable {X : Type*} [MetricSpace X]

/-- Acemoglu, Theorem A.7 (Bolzano–Weierstrass), MS p. 1130: every sequence in a compact metric
space has a convergent subsequence. -/
theorem theorem_A_7_bolzanoWeierstrass [CompactSpace X] (x : ℕ → X) :
    ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) :=
  CompactSpace.tendsto_subseq x

/-- Acemoglu, Exercise A.13, MS p. 1157: every metric space is Hausdorff. -/
theorem exercise_A_13_t2 {x y : X} (hxy : x ≠ y) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  t2_separation hxy

end Metric

/-- **Correction to Theorem A.9**, MS p. 1131: without continuity Weierstrass's theorem fails:
`f(x) = x` for `x < 1`, `f(1) = 0` has no maximum on the compact set `[0,1]`. -/
theorem theorem_A_9_printed_false :
    ¬ ∀ (X : Type) [TopologicalSpace X] (f : X → ℝ) (S : Set X), IsCompact S → S.Nonempty →
      ∃ x ∈ S, IsMaxOn f S x := by
  intro h
  obtain ⟨x, hx, hmax⟩ := h ℝ (fun x => if x < 1 then x else 0) (Icc 0 1) isCompact_Icc
    ⟨0, left_mem_Icc.2 zero_le_one⟩
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hy : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
    have := hmax hy
    have h2 : (x + 1) / 2 < 1 := by linarith
    simp only [mem_ofPred_eq, hx1, h2, ite_true] at this
    linarith
  · have hy : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have := hmax hy
    simp only [mem_ofPred_eq, not_lt.2 hx1, ite_false] at this
    norm_num at this

/-- **Correction to Theorem A.9**, MS p. 1131: the compact set must also be nonempty (the empty
set is compact and a continuous function has no maximiser on it). -/
theorem theorem_A_9_empty_false :
    ¬ ∀ (X : Type) [TopologicalSpace X] (f : X → ℝ) (S : Set X), IsCompact S → Continuous f →
      ∃ x ∈ S, IsMaxOn f S x := by
  intro h
  obtain ⟨x, hx, -⟩ := h ℝ (fun x => x) ∅ isCompact_empty continuous_id
  exact hx

/-- **Correction to Corollary A.1**, MS p. 1131: as printed it is false, since `f(x) = x` is
continuous on `ℝ` but unbounded; compactness is needed (`corollary_A_1`). -/
theorem corollary_A_1_printed_false :
    ¬ ∀ (X : Type) [TopologicalSpace X] (f : X → ℝ), Continuous f → ∃ M, ∀ x, |f x| < M := by
  intro h
  obtain ⟨M, hM⟩ := h ℝ (fun x => x) continuous_id
  have := hM |M|
  simp only [abs_abs] at this
  exact lt_irrefl _ (lt_of_le_of_lt (le_abs_self M) this)

end Acemoglu.RealAnalysis
