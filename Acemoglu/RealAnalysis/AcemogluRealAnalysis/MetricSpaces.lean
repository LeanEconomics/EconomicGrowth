/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.Basic

/-!
# Metric spaces, sequences and continuity (Acemoglu, Appendix A, §A.1–A.2)

The book's review of metric spaces (Definitions A.1–A.5, Fact A.1, Theorem A.1) and of
sequences, limits and continuity (Definitions A.6–A.14, Facts A.2–A.7, Lemma A.1,
Theorems A.2–A.3), with Exercises A.1–A.12. Everything here is in Mathlib; each result is
restated in the book's form and proved from the Mathlib result.

## Main results

* `metricSpaces_defA1_properties` (Def A.1), `exercise_A_1_minkowski`,
  `exercise_A_1_minkowski_tsum` (Ex A.1),
  `exercise_A_2_dp_triangle`, `exercise_A_2_dinf_triangle` (Ex A.2),
  `exercise_A_3_supDist_triangle` (Ex A.3).
* `theorem_A_1_iUnion`, `theorem_A_1_iInter_finite`, `theorem_A_1_iInter_closed`,
  `theorem_A_1_iUnion_closed_finite` (Thm A.1); `example_A_4_iInter_eq`,
  `example_A_4_not_isOpen` (Example A.4).
* `exercise_A_4_isOpenWrt_iff` (Ex A.4, corrected Def A.4), `definition_A_4_nbhdEquiv_of_sameOpen`
  (the
  converse); `definition_A_4_printed_not_equiv` (the printed neighbourhood form of Def A.4 does not
  give
  the same open sets); `exercise_A_5_isOpen_iff` (Ex A.5).
* `fact_A_2_unique` (Fact A.2), `fact_A_3_iff` (Fact A.3), `example_A_7_not_tendsto` (Example A.7),
  `fact_A_4_monotone`, `fact_A_4_antitone` (Fact A.4), `fact_A_5_chain`, `fact_A_5_tendsto_iff`,
  `fact_A_5_mono` (Fact A.5), `lemma_A_1` (Lemma A.1), `example_A_8_cauchy_not_tendsto`
  (Example A.8), `definition_A_13_complete_iff` (Def A.13).
* `fact_A_6` (Fact A.6), `fact_A_7` (Fact A.7, Ex A.12), `theorem_A_2` (Thm A.2), `theorem_A_3_IVT`
  (Thm A.3, the intermediate value theorem), `exercise_A_6_isClosed_iff` (Ex A.6),
  `exercise_A_10_isConnected_image` (Ex A.10).

## Corrections

* `example_A_1_supDist_infinite`: the sup "metric" on `C(X)` (Example A.1(3)) can be infinite
  when `X` is not compact.
* `example_A_3_printed_interior_false`, `example_A_3_interior_eq`: in the subspace `[0,1]` the
  interior of `[0,a] ∪ [b,1]` is `[0,a) ∪ (b,1]`, not the printed `(0,a) ∪ (b,1)`.
* `definition_A_4_printed_not_equiv`: the second (neighbourhood) form of Definition A.4 has its
  quantifiers in the wrong order; as printed it holds for any two bounded metrics.
* `fact_A_4_barMetric_not_tendsto`: with the metric `d/(1+d)` that the book puts on the extended
  reals, `±∞` are isolated points and the monotone sequence `n` does not converge, so Fact A.4
  needs the usual (order) topology of `EReal`, used in `fact_A_4_monotone`.
-/

open Set Filter Topology Metric

namespace Acemoglu.RealAnalysis

/-! ### §A.1 Distances and metric spaces -/

section A1

variable {X : Type*} [MetricSpace X]

/-- Acemoglu, Definition A.1, MS p. 1118: a metric is proper (`d x y = 0 ↔ x = y`), symmetric,
satisfies the triangle inequality, and is nonnegative. Mathlib's metrics satisfy all four. -/
theorem metricSpaces_defA1_properties (x y z : X) :
    (dist x y = 0 ↔ x = y) ∧ dist x y = dist y x ∧ dist x y ≤ dist x z + dist z y ∧
      0 ≤ dist x y :=
  ⟨dist_eq_zero, dist_comm x y, dist_triangle x z y, dist_nonneg⟩

/-- Acemoglu, Exercise A.1(1), MS p. 1156: Minkowski's inequality in `ℝ^K`. -/
theorem exercise_A_1_minkowski {K : ℕ} (x y : Fin K → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ k, |x k + y k| ^ p) ^ (1 / p) ≤
      (∑ k, |x k| ^ p) ^ (1 / p) + (∑ k, |y k| ^ p) ^ (1 / p) :=
  Real.Lp_add_le Finset.univ x y hp

/-- Acemoglu, Exercise A.1(2), MS p. 1157: Minkowski's inequality for sequences (`K = ∞`): if
`∑ |x k|^p` and `∑ |y k|^p` converge then so does `∑ |x k + y k|^p`, and the `ℓ^p` norms satisfy
the triangle inequality. -/
theorem exercise_A_1_minkowski_tsum (x y : ℕ → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hx : Summable fun k => |x k| ^ p) (hy : Summable fun k => |y k| ^ p) :
    (Summable fun k => |x k + y k| ^ p) ∧
      (∑' k, |x k + y k| ^ p) ^ (1 / p) ≤
        (∑' k, |x k| ^ p) ^ (1 / p) + (∑' k, |y k| ^ p) ^ (1 / p) := by
  obtain ⟨hs, hle⟩ := Real.Lp_add_le_tsum_of_nonneg hp (fun k => abs_nonneg (x k))
    (fun k => abs_nonneg (y k)) hx hy
  have hp0 : 0 ≤ p := by linarith
  have hmono : ∀ k, |x k + y k| ^ p ≤ (|x k| + |y k|) ^ p := fun k =>
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0
  have hs' : Summable (fun k => |x k + y k| ^ p) :=
    Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (abs_nonneg _) _) hmono hs
  refine ⟨hs', le_trans ?_ hle⟩
  exact Real.rpow_le_rpow (tsum_nonneg fun k => Real.rpow_nonneg (abs_nonneg _) _)
    (Summable.tsum_le_tsum hmono hs' hs) (by positivity)

/-- Acemoglu, Exercise A.2, MS p. 1157 (Example A.1(1)): the metric
`d_p(x,y) = (∑ |x_i - y_i|^p)^{1/p}` on `ℝ^K` satisfies the triangle inequality for `p ≥ 1`. -/
theorem exercise_A_2_dp_triangle {K : ℕ} (x y z : Fin K → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ k, |x k - z k| ^ p) ^ (1 / p) ≤
      (∑ k, |x k - y k| ^ p) ^ (1 / p) + (∑ k, |y k - z k| ^ p) ^ (1 / p) := by
  have h := exercise_A_1_minkowski (fun k => x k - y k) (fun k => y k - z k) hp
  simpa only [sub_add_sub_cancel] using h

/-- Acemoglu, Example A.1(1), MS p. 1119: Mathlib's metric on `ℝ^K` (as `Fin K → ℝ`) is the
book's `d_∞(x,y) = sup_i |x_i - y_i|`: it is at most `r ≥ 0` exactly when every coordinate
difference is. -/
theorem example_A_1_dinf_le_iff {K : ℕ} (x y : Fin K → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ k, |x k - y k| ≤ r := by
  rw [dist_pi_le_iff hr]
  simp only [Real.dist_eq]

/-- Acemoglu, Exercise A.2, MS p. 1157: the triangle inequality for `d_∞` on `ℝ^K`. -/
theorem exercise_A_2_dinf_triangle {K : ℕ} (x y z : Fin K → ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hxy : ∀ k, |x k - y k| ≤ r) (hyz : ∀ k, |y k - z k| ≤ s) : ∀ k, |x k - z k| ≤ r + s :=
  (example_A_1_dinf_le_iff x z (add_nonneg hr hs)).1 <|
    (dist_triangle x y z).trans (add_le_add ((example_A_1_dinf_le_iff x y hr).2 hxy)
      ((example_A_1_dinf_le_iff y z hs).2 hyz))

/-- The sup distance `d_∞(f,g) = sup_x |f x - g x|` of Example A.1(3), valued in `[0, ∞]`
(it can be infinite, see `example_A_1_supDist_infinite`). -/
noncomputable def metricSpaces_supDist {S : Type*} (f g : S → ℝ) : ENNReal :=
  ⨆ s, ENNReal.ofReal |f s - g s|

/-- Acemoglu, Exercise A.3, MS p. 1157: the sup distance satisfies the triangle inequality. -/
theorem exercise_A_3_supDist_triangle {S : Type*} (f g h : S → ℝ) :
    metricSpaces_supDist f g ≤ metricSpaces_supDist f h + metricSpaces_supDist h g := by
  refine iSup_le fun s => ?_
  calc ENNReal.ofReal |f s - g s| ≤ ENNReal.ofReal (|f s - h s| + |h s - g s|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ ENNReal.ofReal |f s - h s| + ENNReal.ofReal |h s - g s| := ENNReal.ofReal_add_le
    _ ≤ metricSpaces_supDist f h + metricSpaces_supDist h g :=
        add_le_add (le_iSup (fun s => ENNReal.ofReal |f s - h s|) s)
          (le_iSup (fun s => ENNReal.ofReal |h s - g s|) s)

/-- **Correction to Example A.1(3)**, MS p. 1119: on a noncompact `X` the sup distance between
two continuous functions can be infinite (`f(x) = x`, `g = 0` on `ℝ`), so `(C(X), d_∞)` is a
metric space only for compact `X` (or on bounded functions). -/
theorem example_A_1_supDist_infinite : metricSpaces_supDist (fun x : ℝ => x) (fun _ => 0) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  refine le_iSup_of_le (r : ℝ) ?_
  simp

/-- Acemoglu, Definition A.2 and Example A.2, MS p. 1119: the `ε`-neighbourhood
`{y : d(x,y) < ε}` is Mathlib's ball, and in `ℝ` it is `(x - ε, x + ε)`. -/
theorem definition_A_2_nbhd_eq_ball (x : X) (ε : ℝ) : {y | dist x y < ε} = ball x ε := by
  ext y
  simp [dist_comm]

/-- Acemoglu, Example A.2, MS p. 1119. -/
theorem example_A_2 (x ε : ℝ) : ball x ε = Ioo (x - ε) (x + ε) := Real.ball_eq_Ioo x ε

/-- Acemoglu, Definition A.3, MS p. 1119: `Y` is open when every point has an
`ε`-neighbourhood inside `Y`; closed sets are complements of open sets. -/
theorem definition_A_3_isOpen_iff (Y : Set X) : IsOpen Y ↔ ∀ y ∈ Y, ∃ ε > 0, ball y ε ⊆ Y :=
  Metric.isOpen_iff

/-- Acemoglu, Definition A.3, MS p. 1119: closed means open complement. -/
theorem definition_A_3_isClosed_iff (Z : Set X) : IsClosed Z ↔ IsOpen Zᶜ := isOpen_compl_iff.symm

/-- Acemoglu, MS p. 1119: the closure is the set of points every neighbourhood of which meets
`Y`. -/
theorem definition_A_3_mem_closure_iff (Y : Set X) (y : X) :
    y ∈ closure Y ↔ ∀ ε > 0, (ball y ε ∩ Y).Nonempty := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun ε _ => ?_
  constructor
  · rintro ⟨b, hb, hd⟩
    exact ⟨b, mem_ball'.2 hd, hb⟩
  · rintro ⟨b, hb, hY⟩
    exact ⟨b, hY, mem_ball'.1 hb⟩

/-- Acemoglu, MS p. 1119: `Y ⊆ closure Y`, a closed set is its own closure, and the interior
is `Y \ closure (X \ Y)`, equal to `Y` when `Y` is open. -/
theorem definition_A_3_closure_interior (Y : Set X) :
    Y ⊆ closure Y ∧ (IsClosed Y → closure Y = Y) ∧ interior Y = Y \ closure Yᶜ ∧
      (IsOpen Y → interior Y = Y) := by
  refine ⟨subset_closure, IsClosed.closure_eq, ?_, IsOpen.interior_eq⟩
  rw [closure_compl, sdiff_compl, inter_eq_right.2 interior_subset]

/-- The subspace `[0,1]` of Example A.3. -/
abbrev metricSpaces_unitIcc : Type := Icc (0 : ℝ) 1

/-- The set `[0,1] \ (1/4, 3/4) = [0,1/4] ∪ [3/4,1]` of Example A.3, with `x = 1/2`,
`ε = 1/4`. -/
def metricSpaces_exampleA3Set : Set metricSpaces_unitIcc :=
  {y | (y : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (y : ℝ)}

/-- **Correction to Example A.3**, MS p. 1120: in the space `X = [0,1]` the endpoint `0` is an
interior point of `[0,1] \ (x - ε, x + ε)`, so its interior is not the printed
`(0, x - ε) ∪ (x + ε, 1)`. -/
theorem example_A_3_printed_interior_false :
    interior metricSpaces_exampleA3Set ≠
      {y : metricSpaces_unitIcc |
        (0 < (y : ℝ) ∧ (y : ℝ) < 1 / 4) ∨ (3 / 4 < (y : ℝ) ∧ (y : ℝ) < 1)} := by
  intro h
  have h0 : (⟨0, left_mem_Icc.2 zero_le_one⟩ : metricSpaces_unitIcc) ∈
      interior metricSpaces_exampleA3Set := by
    refine interior_maximal (t := {y : metricSpaces_unitIcc | (y : ℝ) < 1 / 4}) ?_
      (isOpen_lt continuous_subtype_val continuous_const) ?_
    · intro y hy
      exact Or.inl (le_of_lt hy)
    · change (0 : ℝ) < 1 / 4
      norm_num
  rw [h] at h0
  rcases h0 with h0 | h0
  · exact lt_irrefl (0 : ℝ) h0.1
  · exact absurd h0.1 (by norm_num)

/-- Acemoglu, Example A.3 corrected, MS p. 1120: the interior of `[0,1/4] ∪ [3/4,1]` in the
space `[0,1]` is `[0,1/4) ∪ (3/4,1]`. -/
theorem example_A_3_interior_eq :
    interior metricSpaces_exampleA3Set =
      {y : metricSpaces_unitIcc | (y : ℝ) < 1 / 4 ∨ 3 / 4 < (y : ℝ)} := by
  ext y
  constructor
  · intro hy
    have hyZ : y ∈ metricSpaces_exampleA3Set := interior_subset hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
    by_contra hcon
    simp only [mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    rcases hyZ with hyZ | hyZ
    · -- `y = 1/4`: points just above `1/4` are outside the set
      have hy4 : (y : ℝ) = 1 / 4 := le_antisymm hyZ h1
      set t : ℝ := 1 / 4 + min (δ / 2) (1 / 4) with ht
      have hmin1 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      have hmin2 : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      have hmin3 : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      have hz : (⟨t, by linarith, by linarith⟩ : metricSpaces_unitIcc) ∈
          ball y δ := by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, hy4]
        rw [abs_of_pos (by simp only [ht]; linarith)]
        linarith
      have hz' := hball hz
      simp only [metricSpaces_exampleA3Set, mem_ofPred_eq] at hz'
      rcases hz' with hz' | hz' <;> linarith
    · -- `y = 3/4`: points just below `3/4` are outside the set
      have hy4 : (y : ℝ) = 3 / 4 := le_antisymm h2 hyZ
      set t : ℝ := 3 / 4 - min (δ / 2) (1 / 4) with ht
      have hmin1 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      have hmin2 : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      have hmin3 : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      have hz : (⟨t, by linarith, by linarith⟩ : metricSpaces_unitIcc) ∈
          ball y δ := by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, hy4]
        rw [abs_of_neg (by simp only [ht]; linarith)]
        linarith
      have hz' := hball hz
      simp only [metricSpaces_exampleA3Set, mem_ofPred_eq] at hz'
      rcases hz' with hz' | hz' <;> linarith
  · intro hy
    rcases hy with hy | hy
    · refine interior_maximal (t := {y : metricSpaces_unitIcc | (y : ℝ) < 1 / 4}) ?_
        (isOpen_lt continuous_subtype_val continuous_const) hy
      intro z hz
      exact Or.inl (le_of_lt hz)
    · refine interior_maximal (t := {y : metricSpaces_unitIcc | 3 / 4 < (y : ℝ)}) ?_
        (isOpen_lt continuous_const continuous_subtype_val) hy
      intro z hz
      exact Or.inr (le_of_lt hz)

/-- Acemoglu, Fact A.1, MS p. 1120: `X` and `∅` are both open and closed. -/
theorem fact_A_1 : IsOpen (univ : Set X) ∧ IsOpen (∅ : Set X) ∧ IsClosed (univ : Set X) ∧
    IsClosed (∅ : Set X) :=
  ⟨isOpen_univ, isOpen_empty, isClosed_univ, isClosed_empty⟩

/-- Acemoglu, Theorem A.1(1), MS p. 1120: any union of open sets is open. -/
theorem theorem_A_1_iUnion {A : Type*} (S : A → Set X) (h : ∀ a, IsOpen (S a)) :
    IsOpen (⋃ a, S a) :=
  isOpen_iUnion h

/-- Acemoglu, Theorem A.1(2), MS p. 1120: a finite intersection of open sets is open. -/
theorem theorem_A_1_iInter_finite {A : Type*} [Finite A] (S : A → Set X) (h : ∀ a, IsOpen (S a)) :
    IsOpen (⋂ a, S a) :=
  isOpen_iInter_of_finite h

/-- Acemoglu, Theorem A.1(3), MS p. 1120: any intersection of closed sets is closed. -/
theorem theorem_A_1_iInter_closed {A : Type*} (S : A → Set X) (h : ∀ a, IsClosed (S a)) :
    IsClosed (⋂ a, S a) :=
  isClosed_iInter h

/-- Acemoglu, Theorem A.1(4), MS p. 1120: a finite union of closed sets is closed. -/
theorem theorem_A_1_iUnion_closed_finite {A : Type*} [Finite A] (S : A → Set X)
    (h : ∀ a, IsClosed (S a)) : IsClosed (⋃ a, S a) :=
  isClosed_iUnion_of_finite h

/-- Acemoglu, Example A.4, MS p. 1121: `⋂_n (0, 1 + 1/n) = (0, 1]`. -/
theorem example_A_4_iInter_eq :
    (⋂ n : ℕ, Ioo (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) = Ioc 0 1 := by
  ext x
  simp only [mem_iInter, mem_Ioo, mem_Ioc]
  constructor
  · intro h
    refine ⟨(h 0).1, ?_⟩
    by_contra hx
    push Not at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - 1))
    have hx1 : 0 < x - 1 := by linarith
    have h2 := (h n).2
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 1 / ((n : ℝ) + 1) < x - 1 := by
      rw [div_lt_iff₀ hn1]
      rw [div_lt_iff₀ hx1] at hn
      nlinarith
    linarith
  · rintro ⟨h0, h1⟩ n
    refine ⟨h0, ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Acemoglu, Example A.4, MS p. 1121: the infinite intersection `(0,1]` of open sets is not
open, so finiteness in Theorem A.1(2) is needed. -/
theorem example_A_4_not_isOpen : ¬ IsOpen (⋂ n : ℕ, Ioo (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) := by
  rw [example_A_4_iInter_eq]
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h 1 ⟨one_pos, le_rfl⟩
  have : (1 + ε / 2 : ℝ) ∈ ball (1 : ℝ) ε := by
    rw [Real.ball_eq_Ioo]
    constructor <;> linarith
  have := (hb this).2
  linarith

end A1

/-! ### Definition A.4 and Exercises A.4–A.5: equivalent metrics

Definition A.4 is about two metrics on the same set, so it is stated for distance functions
`d d' : S → S → ℝ` (the open sets of Definition A.3 being taken with respect to each). -/

section DefA4

variable {S : Type*}

/-- Open with respect to the distance function `d` (Definition A.3). -/
def IsOpenWrt (d : S → S → ℝ) (Y : Set S) : Prop :=
  ∀ y ∈ Y, ∃ ε > 0, {z | d y z < ε} ⊆ Y

/-- The neighbourhood form of Definition A.4, with the quantifiers in the order that makes it
equivalent to "same open sets": each `ε`-ball of one metric contains a `δ`-ball of the other. -/
def NbhdEquiv (d d' : S → S → ℝ) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, {y | d' x y < δ} ⊆ {y | d x y < ε} ∧ {y | d x y < δ} ⊆ {y | d' x y < ε}

/-- The neighbourhood form of Definition A.4 as printed (MS p. 1121): for each `x` and `ε > 0`
there are `δ, δ' > 0` with `N'_ε(x) ⊆ N_δ(x)` and `N_ε(x) ⊆ N'_{δ'}(x)`. -/
def PrintedNbhdEquiv (d d' : S → S → ℝ) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, ∃ δ' > 0,
    {y | d' x y < ε} ⊆ {y | d x y < δ} ∧ {y | d x y < ε} ⊆ {y | d' x y < δ'}

/-- Acemoglu, Exercise A.4, MS p. 1157 (with Definition A.4 in its corrected neighbourhood form):
if `d` and `d'` are equivalent, a set is open for `d` exactly when it is open for `d'`. -/
theorem exercise_A_4_isOpenWrt_iff {d d' : S → S → ℝ} (h : NbhdEquiv d d') (Y : Set S) :
    IsOpenWrt d Y ↔ IsOpenWrt d' Y := by
  constructor
  · intro hY y hy
    obtain ⟨ε, hε, hsub⟩ := hY y hy
    obtain ⟨δ, hδ, h1, -⟩ := h y ε hε
    exact ⟨δ, hδ, h1.trans hsub⟩
  · intro hY y hy
    obtain ⟨ε, hε, hsub⟩ := hY y hy
    obtain ⟨δ, hδ, -, h2⟩ := h y ε hε
    exact ⟨δ, hδ, h2.trans hsub⟩

/-- Acemoglu, Definition A.4, MS p. 1121, the converse: for two metrics (zero on the diagonal
and satisfying the triangle inequality) with the same open sets, the corrected neighbourhood
condition holds, so the two forms of Definition A.4 are equivalent. -/
theorem definition_A_4_nbhdEquiv_of_sameOpen {d d' : S → S → ℝ} (hd0 : ∀ x, d x x = 0)
    (hd'0 : ∀ x, d' x x = 0) (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (hd't : ∀ x y z, d' x z ≤ d' x y + d' y z) (h : ∀ Y, IsOpenWrt d Y ↔ IsOpenWrt d' Y) :
    NbhdEquiv d d' := by
  intro x ε hε
  have hball : ∀ (e : S → S → ℝ), (∀ x y z, e x z ≤ e x y + e y z) →
      IsOpenWrt e {y | e x y < ε} := by
    intro e het y hy
    refine ⟨ε - e x y, by simp only [mem_ofPred_eq] at hy; linarith, fun z hz => ?_⟩
    simp only [mem_ofPred_eq] at hy hz ⊢
    linarith [het x y z]
  obtain ⟨δ₁, hδ₁, h1⟩ := (h _).1 (hball d hdt) x (by simp [hd0 x, hε])
  obtain ⟨δ₂, hδ₂, h2⟩ := (h _).2 (hball d' hd't) x (by simp [hd'0 x, hε])
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => h1 ?_, fun y hy => h2 ?_⟩
  · exact lt_of_lt_of_le (show d' x y < min δ₁ δ₂ from hy) (min_le_left _ _)
  · exact lt_of_lt_of_le (show d x y < min δ₁ δ₂ from hy) (min_le_right _ _)

/-- **Correction to Definition A.4**, MS p. 1121: as printed, the neighbourhood form holds for
any two bounded metrics, so it does not imply "same open sets". Here `d = min(|x - y|, 1)` and
the discrete metric `d'` on `ℝ` satisfy it, yet `{0}` is open for `d'` but not for `d`. -/
theorem definition_A_4_printed_not_equiv :
    PrintedNbhdEquiv (fun x y : ℝ => min |x - y| 1) (fun x y => if x = y then 0 else 1) ∧
      IsOpenWrt (fun x y : ℝ => if x = y then 0 else 1) {0} ∧
      ¬ IsOpenWrt (fun x y : ℝ => min |x - y| 1) {0} := by
  refine ⟨fun x ε _ => ⟨2, two_pos, 2, two_pos, fun y _ => ?_, fun y _ => ?_⟩, ?_, ?_⟩
  · simp only [mem_ofPred_eq]
    exact lt_of_le_of_lt (min_le_right _ _) one_lt_two
  · simp only [mem_ofPred_eq]
    split_ifs <;> norm_num
  · intro y hy
    refine ⟨1 / 2, by norm_num, fun z hz => ?_⟩
    rw [mem_singleton_iff] at hy
    subst hy
    simp only [mem_ofPred_eq] at hz
    split_ifs at hz with h0
    · exact h0.symm
    · norm_num at hz
  · intro h
    obtain ⟨ε, hε, hsub⟩ := h 0 rfl
    have hz : (min (ε / 2) (1 / 2) : ℝ) ∈ {z : ℝ | min |0 - z| 1 < ε} := by
      simp only [mem_ofPred_eq, zero_sub, abs_neg]
      rw [abs_of_pos (lt_min (by linarith) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have := hsub hz
    rw [mem_singleton_iff] at this
    have hpos : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    linarith

end DefA4

/-- Acemoglu, Exercise A.5, MS p. 1157 (and Example A.9(1)): every metric `d_p`, `1 ≤ p ≤ ∞`,
on `ℝ^K` generates the same open sets as the product (= `d_∞`) topology, so all the `d_p` are
equivalent. Here `PiLp p` carries `d_p`. -/
theorem exercise_A_5_isOpen_iff (K : ℕ) (p : ENNReal) [Fact (1 ≤ p)] (s : Set (Fin K → ℝ)) :
    IsOpen ((WithLp.ofLp : PiLp p (fun _ : Fin K => ℝ) → (Fin K → ℝ)) ⁻¹' s) ↔ IsOpen s :=
  (PiLp.homeomorph p (fun _ : Fin K => ℝ)).isOpen_preimage

/-- Acemoglu, Definition A.5 and Example A.5, MS p. 1121: `(0,1)` and `[0,1]` are bounded and
`[0,∞)` is not. -/
theorem example_A_5 :
    Bornology.IsBounded (Ioo (0 : ℝ) 1) ∧ Bornology.IsBounded (Icc (0 : ℝ) 1) ∧
      ¬ Bornology.IsBounded (Ici (0 : ℝ)) := by
  refine ⟨Metric.isBounded_Ioo 0 1, Metric.isBounded_Icc 0 1, fun h => ?_⟩
  rw [isBounded_iff_bddBelow_bddAbove] at h
  exact not_bddAbove_Ici 0 h.2

/-- Acemoglu, Definition A.5, MS p. 1121: bounded means contained in some neighbourhood. -/
theorem definition_A_5_isBounded_iff {X : Type*} [MetricSpace X] [Nonempty X] (Y : Set X) :
    Bornology.IsBounded Y ↔ ∃ x : X, ∃ δ > 0, Y ⊆ ball x δ := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨r, hr⟩ := h.subset_ball x
    exact ⟨x, max r 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hr.trans (ball_subset_ball (le_max_left _ _))⟩
  · rintro ⟨x, δ, -, h⟩
    exact (isBounded_ball).subset h

/-! ### §A.2 Sequences, nets and continuity -/

section A2

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Acemoglu, Definition A.9, MS p. 1122: convergence of a sequence in a metric space. -/
theorem definition_A_9_tendsto_iff (x : ℕ → X) (L : X) :
    Tendsto x atTop (𝓝 L) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (x n) L < ε :=
  Metric.tendsto_atTop

/-- Acemoglu, Definition A.10, MS p. 1122: convergence of a net indexed by a (nonempty) ordered
set. -/
theorem definition_A_10_net_tendsto_iff {A : Type*} [Nonempty A] [LinearOrder A]
    (x : A → X) (L : X) :
    Tendsto x atTop (𝓝 L) ↔ ∀ ε > 0, ∃ a₀, ∀ a ≥ a₀, dist (x a) L < ε :=
  Metric.tendsto_atTop

/-- Acemoglu, Fact A.2, MS p. 1123 (Exercise A.7): the limit of a convergent sequence or net is
unique. Nets are indexed by any nonempty directed set (which covers the book's ordered sets). -/
theorem fact_A_2_unique {A : Type*} [Nonempty A] [Preorder A] [IsDirectedOrder A]
    {x : A → X} {L L' : X} (h : Tendsto x atTop (𝓝 L)) (h' : Tendsto x atTop (𝓝 L')) :
    L = L' :=
  tendsto_nhds_unique h h'

/-- Acemoglu, Fact A.3, MS p. 1123 (Exercise A.8): a sequence converges if and only if every
subsequence converges. -/
theorem fact_A_3_iff (x : ℕ → X) :
    (∃ L, Tendsto x atTop (𝓝 L)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ L, Tendsto (x ∘ φ) atTop (𝓝 L) := by
  constructor
  · rintro ⟨L, hL⟩ φ hφ
    exact ⟨L, hL.comp hφ.tendsto_atTop⟩
  · intro h
    exact h id strictMono_id

/-- Acemoglu, Example A.7, MS p. 1123: `(-1)^n` does not converge, although its subsequence
along the even integers converges to `1`. -/
theorem example_A_7_not_tendsto :
    (¬ ∃ L, Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 L)) ∧
      Tendsto (fun n : ℕ => (-1 : ℝ) ^ (2 * n)) atTop (𝓝 1) := by
  have heven : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (2 * n)) atTop (𝓝 1) := by
    simp only [pow_mul, neg_one_sq, one_pow]
    exact tendsto_const_nhds
  refine ⟨?_, heven⟩
  rintro ⟨L, hL⟩
  have hodd' : ∀ n : ℕ, (-1 : ℝ) ^ (2 * n + 1) = -1 := fun n => by
    rw [pow_succ, pow_mul]
    norm_num
  have hodd : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (2 * n + 1)) atTop (𝓝 (-1)) := by
    simp only [hodd']
    exact tendsto_const_nhds
  have hm2 : StrictMono (fun n : ℕ => 2 * n) := fun a b h => by simp only; omega
  have hm2' : StrictMono (fun n : ℕ => 2 * n + 1) := fun a b h => by simp only; omega
  have h1 := tendsto_nhds_unique (hL.comp hm2.tendsto_atTop) heven
  have h2 := tendsto_nhds_unique (hL.comp hm2'.tendsto_atTop) hodd
  rw [h1] at h2
  norm_num at h2

/-- Acemoglu, Fact A.4, MS p. 1123 (Exercise A.9): a nondecreasing sequence of extended reals
converges (to its supremum), in the usual topology of `EReal`. -/
theorem fact_A_4_monotone {x : ℕ → EReal} (h : Monotone x) :
    Tendsto x atTop (𝓝 (⨆ n, x n)) :=
  tendsto_atTop_iSup h

/-- Acemoglu, Fact A.4, MS p. 1123: a nonincreasing sequence of extended reals converges (to
its infimum). -/
theorem fact_A_4_antitone {x : ℕ → EReal} (h : Antitone x) :
    Tendsto x atTop (𝓝 (⨅ n, x n)) :=
  tendsto_atTop_iInf h

/-- The distance `d/(1+d)` that the book puts on the extended reals (MS p. 1123), with `d`
the Euclidean distance "allowed to take infinite values", i.e. with the convention
`∞/(1+∞) = 1` between distinct points one of which is infinite. -/
noncomputable def metricSpaces_barMetric (x y : EReal) : ℝ :=
  if x = y then 0 else
    if x = ⊤ ∨ x = ⊥ ∨ y = ⊤ ∨ y = ⊥ then 1 else
      |x.toReal - y.toReal| / (1 + |x.toReal - y.toReal|)

/-- **Correction to Fact A.4**, MS p. 1123: with the book's distance `d/(1+d)` on the extended
reals, `∞` is an isolated point and `x_n = n` is monotone but converges to no extended real
(the distance from `n` to `n+1` is `1/2`, and to `±∞` it is `1`). Fact A.4 holds for the usual
order topology of `EReal` (`fact_A_4_monotone`). -/
theorem fact_A_4_barMetric_not_tendsto :
    Monotone (fun n : ℕ => (n : EReal)) ∧
      ¬ ∃ L : EReal, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, metricSpaces_barMetric (n : EReal) L < ε := by
  refine ⟨fun m n h => (by exact_mod_cast h : (m : EReal) ≤ n), ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := hL (1 / 4) (by norm_num)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  by_cases hLt : L = ⊤ ∨ L = ⊥
  · have hne : (N : EReal) ≠ L := by
      rcases hLt with h | h <;> rw [h]
      · exact EReal.natCast_ne_top N
      · exact EReal.natCast_ne_bot N
    unfold metricSpaces_barMetric at h1
    simp only [hne, hLt, or_true, ite_true, ite_false] at h1
    norm_num at h1
  · push Not at hLt
    have hcast : ∀ m : ℕ, (m : EReal).toReal = m := fun m => by
      rw [← EReal.coe_natCast, EReal.toReal_coe]
    have hsmall : ∀ m : ℕ, metricSpaces_barMetric (m : EReal) L < 1 / 4 →
        |(m : ℝ) - L.toReal| < 1 / 3 := by
      intro m hm
      unfold metricSpaces_barMetric at hm
      have hnt : ¬ ((m : EReal) = ⊤ ∨ (m : EReal) = ⊥ ∨ L = ⊤ ∨ L = ⊥) := by
        push Not
        exact ⟨EReal.natCast_ne_top m, EReal.natCast_ne_bot m, hLt.1, hLt.2⟩
      split_ifs at hm with heq
      · rw [← heq, hcast]
        norm_num
      · rw [hcast] at hm
        have ht : 0 ≤ |(m : ℝ) - L.toReal| := abs_nonneg _
        rw [div_lt_iff₀ (by positivity)] at hm
        linarith
    have a1 := abs_lt.1 (hsmall N h1)
    have a2 := abs_lt.1 (hsmall (N + 1) h2)
    push_cast at a2
    linarith [a1.1, a2.2]

/-- Acemoglu, Definition A.11, MS p. 1123: the supremum of a set of extended reals is its least
upper bound (it always exists in `EReal`). -/
theorem definition_A_11_isLUB (s : Set EReal) : IsLUB s (sSup s) := isLUB_sSup s

/-- Acemoglu, MS p. 1123: `x'_n = sup_{k ≥ n} x_k` is nonincreasing and converges to
`limsup x_n`. -/
theorem metricSpaces_limsup_tail (x : ℕ → EReal) :
    Antitone (fun n => ⨆ k ≥ n, x k) ∧
      Tendsto (fun n => ⨆ k ≥ n, x k) atTop (𝓝 (limsup x atTop)) := by
  have ha : Antitone (fun n => ⨆ k ≥ n, x k) := fun m n hmn =>
    biSup_mono fun k hk => le_trans hmn hk
  refine ⟨ha, ?_⟩
  rw [limsup_eq_iInf_iSup_of_nat]
  exact tendsto_atTop_iInf ha

/-- Acemoglu, MS p. 1123: `x''_n = inf_{k ≥ n} x_k` is nondecreasing and converges to
`liminf x_n`. -/
theorem metricSpaces_liminf_tail (x : ℕ → EReal) :
    Monotone (fun n => ⨅ k ≥ n, x k) ∧
      Tendsto (fun n => ⨅ k ≥ n, x k) atTop (𝓝 (liminf x atTop)) := by
  have hm : Monotone (fun n => ⨅ k ≥ n, x k) := fun m n hmn =>
    biInf_mono fun k hk => le_trans hmn hk
  refine ⟨hm, ?_⟩
  rw [liminf_eq_iSup_iInf_of_nat]
  exact tendsto_atTop_iSup hm

/-- Acemoglu, Fact A.5(1), MS p. 1123 (Exercise A.11):
`inf x_n ≤ liminf x_n ≤ limsup x_n ≤ sup x_n`. -/
theorem fact_A_5_chain (x : ℕ → EReal) :
    (⨅ n, x n) ≤ liminf x atTop ∧ liminf x atTop ≤ limsup x atTop ∧
      limsup x atTop ≤ ⨆ n, x n :=
  ⟨iInf_le_liminf, liminf_le_limsup, limsup_le_iSup⟩

/-- Acemoglu, Fact A.5(2), MS p. 1124: a sequence of extended reals converges if and only if
`liminf = limsup`, and then the limit is their common value. -/
theorem fact_A_5_tendsto_iff (x : ℕ → EReal) (L : EReal) :
    Tendsto x atTop (𝓝 L) ↔ liminf x atTop = L ∧ limsup x atTop = L :=
  ⟨fun h => ⟨h.liminf_eq, h.limsup_eq⟩, fun h => tendsto_of_liminf_eq_limsup h.1 h.2⟩

/-- Acemoglu, Fact A.5(3), MS p. 1124: if `x_n ≤ y_n` for all `n`, then the liminf, limsup and
(when they exist) the limits are ordered the same way. -/
theorem fact_A_5_mono {x y : ℕ → EReal} (h : ∀ n, x n ≤ y n) :
    liminf x atTop ≤ liminf y atTop ∧ limsup x atTop ≤ limsup y atTop ∧
      ∀ a b, Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 b) → a ≤ b :=
  ⟨liminf_le_liminf (Eventually.of_forall h), limsup_le_limsup (Eventually.of_forall h),
    fun _ _ ha hb => le_of_tendsto_of_tendsto' ha hb h⟩

/-- Acemoglu, Definition A.12, MS p. 1124: Cauchy sequences in a metric space. -/
theorem definition_A_12_cauchySeq_iff (x : ℕ → X) :
    CauchySeq x ↔ ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ n ≥ M, dist (x m) (x n) < ε :=
  Metric.cauchySeq_iff

/-- Acemoglu, Lemma A.1, MS p. 1124: a convergent sequence is Cauchy. -/
theorem lemma_A_1 {x : ℕ → X} {L : X} (h : Tendsto x atTop (𝓝 L)) : CauchySeq x :=
  h.cauchySeq

/-- The space `(0,1]` of Example A.8. -/
abbrev metricSpaces_unitIoc : Type := Ioc (0 : ℝ) 1

/-- The sequence `x_n = 1/(n+1)` in `(0,1]` of Example A.8. -/
noncomputable def metricSpaces_exampleA8Seq (n : ℕ) : metricSpaces_unitIoc :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith⟩

/-- Acemoglu, Example A.8, MS p. 1124: in `X = (0,1]` the sequence `1/n` is Cauchy but does not
converge, so the converse of Lemma A.1 fails. -/
theorem example_A_8_cauchy_not_tendsto :
    CauchySeq metricSpaces_exampleA8Seq ∧
      ¬ ∃ L, Tendsto metricSpaces_exampleA8Seq atTop (𝓝 L) := by
  have hR : Tendsto (fun n : ℕ => (metricSpaces_exampleA8Seq n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, ?_⟩
  · rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hR.cauchySeq ε hε
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [Subtype.dist_eq]
    exact hM m hm n hn
  · rintro ⟨L, hL⟩
    have h1 : Tendsto (fun n : ℕ => (metricSpaces_exampleA8Seq n : ℝ)) atTop (𝓝 (L : ℝ)) :=
      (continuous_subtype_val.tendsto L).comp hL
    have := tendsto_nhds_unique h1 hR
    exact absurd this (ne_of_gt L.2.1)

/-- Acemoglu, Definition A.13, MS p. 1124: a metric space is complete if and only if every
Cauchy sequence converges. -/
theorem definition_A_13_complete_iff :
    CompleteSpace X ↔ ∀ x : ℕ → X, CauchySeq x → ∃ L, Tendsto x atTop (𝓝 L) :=
  ⟨fun _ _ hx => cauchySeq_tendsto_of_complete hx,
    fun h => Metric.complete_of_cauchySeq_tendsto h⟩

/-- Acemoglu, Definition A.14, MS p. 1124: `ε`-`δ` continuity at a point. -/
theorem definition_A_14_continuousAt_iff (φ : X → Y) (x : X) :
    ContinuousAt φ x ↔ ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ → dist (φ x') (φ x) < ε :=
  Metric.continuousAt_iff

/-- Acemoglu, Fact A.6, MS p. 1125: continuity at `x` is equivalent to sequential continuity at
`x`. -/
theorem fact_A_6 (φ : X → Y) (x : X) :
    ContinuousAt φ x ↔
      ∀ xs : ℕ → X, Tendsto xs atTop (𝓝 x) → Tendsto (φ ∘ xs) atTop (𝓝 (φ x)) :=
  tendsto_nhds_iff_seq_tendsto

/-- Acemoglu, Fact A.7, MS p. 1125 (Exercise A.12): a composition of maps continuous at the
relevant points is continuous. -/
theorem fact_A_7 {φ : X → Y} {γ : Y → Z} {x₀ : X} (hφ : ContinuousAt φ x₀)
    (hγ : ContinuousAt γ (φ x₀)) : ContinuousAt (γ ∘ φ) x₀ :=
  hγ.comp hφ

/-- Acemoglu, MS p. 1125: sums of continuous functions are continuous, and so are ratios when
the denominator does not vanish. -/
theorem metricSpaces_continuousAt_add_div {f g : X → ℝ} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (hg0 : g x ≠ 0) :
    ContinuousAt (fun x => f x + g x) x ∧ ContinuousAt (fun x => f x / g x) x :=
  ⟨hf.add hg, hf.div hg hg0⟩

/-- Acemoglu, Theorem A.2 (Open Sets and Continuity I), MS p. 1125: a map between metric spaces
is (`ε`-`δ`) continuous if and only if preimages of open sets are open. -/
theorem theorem_A_2 (φ : X → Y) :
    (∀ x, ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ → dist (φ x') (φ x) < ε) ↔
      ∀ V : Set Y, IsOpen V → IsOpen (φ ⁻¹' V) := by
  rw [← Metric.continuous_iff]
  exact continuous_def

/-- Acemoglu, Theorem A.3 (Intermediate Value Theorem), MS p. 1125: a continuous `f` on
`[a,b]` with `f a ≠ f b` takes every value strictly between `f a` and `f b` at some point of
`(a,b)`. -/
theorem theorem_A_3_IVT {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {c : ℝ} (hc : (f a < c ∧ c < f b) ∨ (f b < c ∧ c < f a)) :
    ∃ x ∈ Ioo a b, f x = c := by
  rcases hc with hc | hc
  · exact intermediate_value_Ioo hab hf hc
  · exact intermediate_value_Ioo' hab hf hc

/-- Acemoglu, Exercise A.6, MS p. 1157: a set is closed if and only if it contains the limit of
every convergent sequence of its points. -/
theorem exercise_A_6_isClosed_iff (S : Set X) :
    IsClosed S ↔ ∀ (x : ℕ → X) (L : X), (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 L) → L ∈ S := by
  rw [← isSeqClosed_iff_isClosed]
  exact ⟨fun h x L hx hL => h hx hL, fun h x L hx hL => h x L hx hL⟩

/-- Acemoglu, Exercise A.10, MS p. 1157: the continuous image of a connected set is connected. -/
theorem exercise_A_10_isConnected_image {φ : X → Y} (hφ : Continuous φ) {S : Set X}
    (hS : IsConnected S) : IsConnected (φ '' S) :=
  hS.image φ hφ.continuousOn

end A2

end Acemoglu.RealAnalysis
