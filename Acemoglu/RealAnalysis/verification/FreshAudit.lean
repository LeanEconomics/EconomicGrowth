import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.NNReal.Lemmas
import LeanEconomics.Topology.Berge
import MathematicalPreliminaries.Correspondences
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanEconomics.FixedPoint.Kakutani
import LeanEconomics.FixedPoint.Brouwer
import MWGSimultaneousMoveGames.Existence
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Asymptotics.Lemmas
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The product topology (Acemoglu, Appendix A, §A.4)

The product topology and its base (Definition A.22), pointwise convergence (Fact A.12), weaker
topologies (Definition A.23), Theorem A.10 (the product topology is the weakest making the
projections continuous), Theorem A.11 (continuity of discounted sums in the product topology),
Tychonoff's theorem (Theorem A.12), and Exercises A.15, A.16 and A.21.

## Main results

* `definition_A_22_isTopologicalBasis` (Def A.22), `fact_A_12` (Fact A.12), `definition_A_23_iff`
  (Def A.23),
  `theorem_A_10` (Thm A.10), `productTopology_continuous_of_components` (the remark after Thm A.10).
* `theorem_A_11_continuous_tsum` (Thm A.11(1), in general form).
* `theorem_A_12_tychonoff`, `theorem_A_12_tychonoff_pi` (Thm A.12).
* `exercise_A_15_finite` (Ex A.15(1)), `exercise_A_15_infinite` (Ex A.15(2) for real factors),
  `exercise_A_15_proj_continuous` (Ex A.15(3)), `exercise_A_16_t2` (Ex A.16).

## Corrections

* `theorem_A_11_part2_printed_false` (Thm A.11(2) and Ex A.21(1)): with a continuum of
  coordinates the discounted integral is not continuous in the product topology. The net
  `x_F` (indexed by finite sets `F` of dates, `x_F = 0` on `F` and `1` elsewhere) converges to
  `0` in the product topology while its discounted integral is `1/ρ` for every `F`.
* `exercise_A_21_part2_printed_false` (Ex A.21(2)): the feasible set of an optimal control problem
  need
  not be compact in the product topology even when every feasible control is bounded: with
  continuous controls, `ẋ = -max(|y| - 1, 0)`, `x(0) = 0` and `lim x(t) ≥ 0`, the feasible
  controls are the continuous `y` with `|y| ≤ 1`, and a sequence of tents converges pointwise to
  the discontinuous indicator of `{1}`.
* `exercise_A_15_infinite_printed_false` (Ex A.15(2)): for infinitely many factors the box and
  product
  topologies can coincide (one-point factors); some nontrivial factors are needed
  (`exercise_A_15_infinite`).
-/

open Set Filter Topology MeasureTheory

namespace Acemoglu.RealAnalysis

section Product

variable {A : Type*} (X : A → Type*) [∀ a, TopologicalSpace (X a)]

/-- Acemoglu, Definition A.22, MS p. 1132: the products `∏ V_a` with `V_a` open and `V_a = X_a`
for all but finitely many `a` form a base of the product topology. -/
theorem definition_A_22_isTopologicalBasis :
    TopologicalSpace.IsTopologicalBasis {S : Set (∀ a, X a) | ∃ (U : ∀ a, Set (X a))
      (F : Finset A), (∀ a, a ∈ F → IsOpen (U a)) ∧ S = (F : Set A).pi U} :=
  isTopologicalBasis_pi fun _ => TopologicalSpace.isTopologicalBasis_opens

/-- Acemoglu, Fact A.12, MS p. 1132: a sequence or net (any filter `l`) converges in the product
topology if and only if every coordinate converges. -/
theorem fact_A_12 {J : Type*} (l : Filter J) (x : J → ∀ a, X a) (x' : ∀ a, X a) :
    Tendsto x l (𝓝 x') ↔ ∀ a, Tendsto (fun j => x j a) l (𝓝 (x' a)) :=
  tendsto_pi_nhds

end Product

/-- Definition A.23 (MS p. 1132): `τ` is weaker than `τ'` if every `τ`-open set is `τ'`-open. -/
def IsWeakerThan {Z : Type*} (τ τ' : TopologicalSpace Z) : Prop :=
  ∀ V : Set Z, IsOpen[τ] V → IsOpen[τ'] V

/-- Acemoglu, Definition A.23, MS p. 1132: "weaker" is the reverse of Mathlib's order on
topologies (in which smaller means finer). -/
theorem definition_A_23_iff {Z : Type*} (τ τ' : TopologicalSpace Z) : IsWeakerThan τ τ' ↔ τ' ≤ τ :=
  Iff.rfl

/-- Acemoglu, Theorem A.10 (Projection Maps and the Product Topology), MS p. 1132: the
projections are continuous in the product topology, and every topology in which they are all
continuous is finer than the product topology. -/
theorem theorem_A_10 {A : Type*} (X : A → Type*) [∀ a, TopologicalSpace (X a)] :
    (∀ a, Continuous (fun x : (∀ a, X a) => x a)) ∧
      ∀ τ' : TopologicalSpace (∀ a, X a),
        (∀ a, Continuous[τ', inferInstance] (fun x : (∀ a, X a) => x a)) →
          IsWeakerThan Pi.topologicalSpace τ' := by
  refine ⟨continuous_apply, fun τ' h => ?_⟩
  rw [definition_A_23_iff]
  exact le_iInf fun a => continuous_iff_le_induced.1 (h a)

/-- Acemoglu, MS p. 1133 (after Theorem A.10): a map into a product is continuous if each of its
components is. -/
theorem productTopology_continuous_of_components {A Y : Type*} {X : A → Type*}
    [∀ a, TopologicalSpace (X a)]
    [TopologicalSpace Y] {φ : Y → ∀ a, X a} (h : ∀ a, Continuous fun y => φ y a) :
    Continuous φ :=
  continuous_pi h

/-- Acemoglu, Theorem A.11(1), MS p. 1133, in general form: if the `f n : X n → ℝ` are
continuous and uniformly bounded by `M` and `|β| < 1`, then `x ↦ ∑ βⁿ fₙ(xₙ)` is continuous in
the product topology. Compactness and metrizability of the `X n` are not needed. (The book sums
from `n = 1` with `0 ≤ β < 1`; the index shift is immaterial.) -/
theorem theorem_A_11_continuous_tsum {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n, X n → ℝ) (hf : ∀ n, Continuous (f n)) {M : ℝ} (hM : ∀ n x, |f n x| ≤ M)
    {β : ℝ} (hβ : |β| < 1) :
    Continuous (fun x : (∀ n, X n) => ∑' n, β ^ n * f n (x n)) := by
  refine continuous_tsum (u := fun n => |β| ^ n * M)
    (fun n => continuous_const.mul ((hf n).comp (continuous_apply n))) ?_ ?_
  · exact (summable_geometric_of_lt_one (abs_nonneg β) hβ).mul_right M
  · intro n x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (hM n (x n)) (pow_nonneg (abs_nonneg β) n)

/-- Acemoglu, Theorem A.12 (Tychonoff), MS p. 1134: a product of compact spaces is compact in the
product topology. -/
theorem theorem_A_12_tychonoff {A : Type*} (X : A → Type*) [∀ a, TopologicalSpace (X a)]
    (h : ∀ a, IsCompact (univ : Set (X a))) : IsCompact (univ : Set (∀ a, X a)) := by
  have := isCompact_univ_pi h
  rwa [pi_univ] at this

/-- Acemoglu, Theorem A.12, MS p. 1134, for compact subsets: `∏ K_a` is compact when every
`K_a` is. -/
theorem theorem_A_12_tychonoff_pi {A : Type*} {X : A → Type*} [∀ a, TopologicalSpace (X a)]
    {K : ∀ a, Set (X a)} (h : ∀ a, IsCompact (K a)) : IsCompact (pi univ K) :=
  isCompact_univ_pi h

/-! ### Exercises A.15 and A.16: box and product topologies -/

/-- The box topology on `∏ X_a`: generated by all products `∏ V_a` of open sets (MS p. 1132). -/
@[instance_reducible]
def boxTopology {A : Type*} (X : A → Type*) [∀ a, TopologicalSpace (X a)] :
    TopologicalSpace (∀ a, X a) :=
  TopologicalSpace.generateFrom
    {S | ∃ U : ∀ a, Set (X a), (∀ a, IsOpen (U a)) ∧ S = pi univ U}

/-- Acemoglu, Exercise A.15(3), MS p. 1157: the projections are continuous in the box topology. -/
theorem exercise_A_15_proj_continuous {A : Type*} (X : A → Type*) [∀ a, TopologicalSpace (X a)]
    (a : A) : Continuous[boxTopology X, inferInstance] (fun x : (∀ a, X a) => x a) := by
  classical
  rw [continuous_def]
  intro V hV
  refine TopologicalSpace.GenerateOpen.basic _ ⟨Function.update (fun b => (univ : Set (X b)))
    a V, fun b => ?_, eval_preimage⟩
  by_cases hb : b = a
  · subst hb
    simpa using hV
  · simp [Function.update_of_ne hb]

/-- Acemoglu, Exercise A.15(1), MS p. 1157: for finitely many factors the box and product
topologies coincide. -/
theorem exercise_A_15_finite {A : Type*} [Finite A] (X : A → Type*) [∀ a, TopologicalSpace (X a)] :
    boxTopology X = Pi.topologicalSpace := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun a => continuous_iff_le_induced.1 (exercise_A_15_proj_continuous X a)
  · refine le_generateFrom ?_
    rintro S ⟨U, hU, rfl⟩
    exact isOpen_set_pi finite_univ fun a _ => hU a

/-- Acemoglu, Exercise A.15(2), MS p. 1157: for infinitely many real factors the box topology is
strictly finer: `∏ (-1, 1)` is box-open but not open in the product topology. -/
theorem exercise_A_15_infinite {A : Type*} [Infinite A] :
    IsOpen[boxTopology (fun _ : A => ℝ)] (pi univ fun _ => Ioo (-1 : ℝ) 1) ∧
      ¬ IsOpen (pi univ fun _ : A => Ioo (-1 : ℝ) 1) := by
  refine ⟨TopologicalSpace.GenerateOpen.basic _ ⟨_, fun _ => isOpen_Ioo, rfl⟩, fun h => ?_⟩
  have h0 : (0 : A → ℝ) ∈ pi univ fun _ : A => Ioo (-1 : ℝ) 1 := fun _ _ => by
    simp only [Pi.zero_apply, mem_Ioo]
    norm_num
  have hn := h.mem_nhds h0
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, hI, t, ht, hsub⟩ := hn
  obtain ⟨j, hj⟩ := hI.infinite_compl.nonempty
  classical
  have hy : (fun i => if i ∈ I then (0 : ℝ) else 2) ∈ I.pi t := by
    intro i hi
    simp only [hi, ite_true]
    exact mem_of_mem_nhds (ht i)
  have := hsub hy j (mem_univ j)
  simp only [mem_compl_iff] at hj
  simp only [hj, ite_false, mem_Ioo] at this
  linarith [this.2]

/-- **Correction to Exercise A.15(2)**, MS p. 1157: "not finite-dimensional" is not enough for
the box and product topologies to differ; with one-point factors they agree for any index set
(here `ℕ`). -/
theorem exercise_A_15_infinite_printed_false :
    boxTopology (fun _ : ℕ => Unit) = Pi.topologicalSpace := by
  have key : ∀ S : Set (ℕ → Unit), S = ∅ ∨ S = univ := by
    intro S
    rcases S.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact Or.inl h
    · exact Or.inr (eq_univ_of_forall fun x => Subsingleton.elim y x ▸ hy)
  ext S
  rcases key S with rfl | rfl
  · exact iff_of_true (@isOpen_empty _ (boxTopology _)) isOpen_empty
  · exact iff_of_true (@isOpen_univ _ (boxTopology _)) isOpen_univ

/-- Acemoglu, Exercise A.16, MS p. 1157: a product of metric spaces is Hausdorff in the product
topology. -/
theorem exercise_A_16_t2 {A : Type*} {X : A → Type*} [∀ a, MetricSpace (X a)] {x y : ∀ a, X a}
    (hxy : x ≠ y) :
    ∃ U V : Set (∀ a, X a), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  t2_separation hxy

/-! ### Theorem A.11(2) and Exercise A.21(1): a counterexample -/

/-- The objective of Theorem A.11(2): `∫₀^∞ e^{-ρt} f_t(x_t) dt` for `x ∈ ∏_{t ≥ 0} X_t`. -/
noncomputable def productTopology_discountedIntegral {X : NNReal → Type*} (f : ∀ t, X t → ℝ)
    (ρ : ℝ) (x : ∀ t, X t) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * f t.toNNReal (x t.toNNReal)

/-- Theorem A.11(2) as printed (MS p. 1133): for compact metric `X_t`, continuous uniformly
bounded `f_t` and `ρ > 0`, the discounted integral is continuous in the product topology. -/
def TheoremA11Part2Printed : Prop :=
  ∀ (X : NNReal → Type) [∀ t, MetricSpace (X t)] [∀ t, CompactSpace (X t)]
    (f : ∀ t, X t → ℝ), (∀ t, Continuous (f t)) → (∃ M, ∀ t x, |f t x| ≤ M) →
      ∀ ρ > 0, Continuous (productTopology_discountedIntegral f ρ)

/-- The net of the counterexample: `x_F = 0` at the finitely many dates in `F`, `1` elsewhere. -/
noncomputable def productTopology_netPoint (F : Finset NNReal) : NNReal → unitInterval :=
  fun t => by classical exact if t ∈ F then 0 else 1

/-- The net `x_F` converges to `0` in the product topology (Fact A.12: pointwise). -/
theorem productTopology_net_tendsto :
    Tendsto productTopology_netPoint atTop (𝓝 fun _ => (0 : unitInterval)) := by
  classical
  rw [tendsto_pi_nhds]
  intro t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop {t}] with F hF
  have ht : t ∈ F := hF (Finset.mem_singleton_self t)
  simp [productTopology_netPoint, ht]

/-- Every point of the net has discounted integral `1` (with `ρ = 1`, `f_t = id`): it differs
from the constant `1` only at finitely many dates. -/
theorem productTopology_net_integral (F : Finset NNReal) :
    productTopology_discountedIntegral (fun _ (y : unitInterval) => (y : ℝ)) 1
      (productTopology_netPoint F) = 1 := by
  classical
  unfold productTopology_discountedIntegral
  have hnull : volume ((fun i : NNReal => (i : ℝ)) '' (F : Set NNReal)) = 0 :=
    (F.finite_toSet.image _).measure_zero _
  have hae : ∀ᵐ t ∂volume, t ∉ (fun i : NNReal => (i : ℝ)) '' (F : Set NNReal) :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  have hcongr : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Real.exp (-1 * t) * ((productTopology_netPoint F t.toNNReal : unitInterval) : ℝ) =
        Real.exp (-t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with t ht htpos
    have hnot : t.toNNReal ∉ F := by
      intro hmem
      exact ht ⟨t.toNNReal, hmem, Real.coe_toNNReal t (le_of_lt htpos)⟩
    simp [productTopology_netPoint, hnot]
  rw [integral_congr_ae hcongr, integral_exp_neg_Ioi_zero]

/-- **Correction to Theorem A.11(2)** (and Exercise A.21(1)), MS p. 1133: the printed claim is
false. With `X_t = [0,1]`, `f_t = id` and `ρ = 1`, the net `x_F → 0` in the product topology but
the discounted integral is `1` along the net and `0` at the limit. -/
theorem theorem_A_11_part2_printed_false : ¬ TheoremA11Part2Printed := by
  intro h
  have hc := h (fun _ => unitInterval) (fun _ y => (y : ℝ)) (fun _ => continuous_subtype_val)
    ⟨1, fun _ y => by
      rw [abs_of_nonneg y.2.1]
      exact y.2.2⟩ 1 one_pos
  have hlim := (hc.tendsto _).comp productTopology_net_tendsto
  have h0 : productTopology_discountedIntegral (fun _ (y : unitInterval) => (y : ℝ)) 1
      (fun _ => (0 : unitInterval)) = 0 := by
    unfold productTopology_discountedIntegral
    simp
  rw [h0] at hlim
  have h1 : Tendsto (fun F => productTopology_discountedIntegral
      (fun _ (y : unitInterval) => (y : ℝ)) 1 (productTopology_netPoint F)) atTop (𝓝 1) := by
    simp only [productTopology_net_integral]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique hlim h1
  norm_num at this

/-! ### Exercise A.21(2): a counterexample -/

/-- The feasible controls of Exercise A.21(2) (MS p. 1158): continuous `y : [0,∞) → ℝ` for which
the solution of `ẋ = g(x, y)`, `x(0) = x₀` (in integral form) has a limit at least `x₁`. -/
def productTopology_feasibleControls (g : ℝ → ℝ → ℝ) (x₀ x₁ : ℝ) : Set (NNReal → ℝ) :=
  {y | Continuous y ∧ ∃ x : NNReal → ℝ,
    (∀ t : NNReal, x t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), g (x s.toNNReal) (y s.toNNReal)) ∧
      ∃ L, Tendsto x atTop (𝓝 L) ∧ x₁ ≤ L}

/-- Exercise A.21(2) as printed: if every feasible control has `limsup y(t) < ∞`, the feasible
set is compact in the product topology. -/
def ExA21Part2Printed : Prop :=
  ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) → ∀ x₀ x₁ : ℝ,
    (∀ y ∈ productTopology_feasibleControls g x₀ x₁, ∃ B, ∀ᶠ t in atTop, y t ≤ B) →
      IsCompact (productTopology_feasibleControls g x₀ x₁)

/-- The dynamics of the counterexample: `ẋ = -max(|y| - 1, 0)`. -/
def productTopology_gEx (_ y : ℝ) : ℝ := -max (|y| - 1) 0

/-- In the counterexample every feasible control satisfies `|y(t)| ≤ 1`: if `|y(t₀)| > 1`, the
state falls by a fixed amount after `t₀` and its limit is negative. -/
theorem productTopology_feasible_bounded {y : NNReal → ℝ}
    (hy : y ∈ productTopology_feasibleControls productTopology_gEx 0 0) (t : NNReal) :
    |y t| ≤ 1 := by
  obtain ⟨hyc, x, hx, L, hL, hL0⟩ := hy
  by_contra hgt
  push Not at hgt
  set h : ℝ → ℝ := fun s => max (|y s.toNNReal| - 1) 0 with hh
  have hcont : Continuous h := by
    have : Continuous fun s : ℝ => y s.toNNReal := hyc.comp continuous_real_toNNReal
    exact (this.abs.sub continuous_const).max continuous_const
  have hnn : ∀ s, 0 ≤ h s := fun s => le_max_right _ _
  have ht0 : 0 < h t := by
    simp only [hh, Real.toNNReal_coe]
    exact lt_max_of_lt_left (by linarith)
  have hxT : ∀ T : NNReal, x T = -∫ s in (0 : ℝ)..(T : ℝ), h s := by
    intro T
    rw [hx T, zero_add, ← intervalIntegral.integral_neg]
    rfl
  -- `h` stays positive just after `t`
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (lt_mem_nhds ht0))
  set c := ∫ s in (t : ℝ)..((t : ℝ) + δ), h s with hc
  have hcpos : 0 < c := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun s hs => hball ?_) (by linarith)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hbound : ∀ T : NNReal, (t : ℝ) + δ ≤ T → x T ≤ -c := by
    intro T hT
    rw [hxT T]
    have ht0' : (0 : ℝ) ≤ t := t.2
    have hsplit : ∫ s in (0 : ℝ)..(T : ℝ), h s =
        (∫ s in (0 : ℝ)..(t : ℝ), h s) + c + ∫ s in ((t : ℝ) + δ)..(T : ℝ), h s := by
      rw [hc, intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), h s :=
      intervalIntegral.integral_nonneg ht0' fun s _ => hnn s
    have h2 : 0 ≤ ∫ s in ((t : ℝ) + δ)..(T : ℝ), h s :=
      intervalIntegral.integral_nonneg hT fun s _ => hnn s
    linarith
  have hLle : L ≤ -c := by
    refine le_of_tendsto hL (eventually_atTop.2 ⟨((t : ℝ) + δ).toNNReal, fun T hT => ?_⟩)
    refine hbound T ?_
    have := (Real.toNNReal_le_iff_le_coe).1 hT
    exact this
  linarith

/-- The tents `y_n(t) = max(0, 1 - (n+1)|t - 1|)`. -/
noncomputable def productTopology_tent (n : ℕ) (t : NNReal) : ℝ :=
  max 0 (1 - ((n : ℝ) + 1) * |(t : ℝ) - 1|)

/-- The pointwise limit of the tents: the indicator of `{1}`. -/
noncomputable def productTopology_spike (t : NNReal) : ℝ := by
  classical exact if t = 1 then 1 else 0

theorem productTopology_tent_mem (n : ℕ) :
    productTopology_tent n ∈ productTopology_feasibleControls productTopology_gEx 0 0 := by
  have hcont : Continuous (productTopology_tent n) := by
    unfold productTopology_tent
    fun_prop
  refine ⟨hcont, fun _ => 0, fun T => ?_, 0, tendsto_const_nhds, le_rfl⟩
  have hzero : ∀ s : ℝ, productTopology_gEx 0 (productTopology_tent n s.toNNReal) = 0 := by
    intro s
    unfold productTopology_gEx productTopology_tent
    have hnn : 0 ≤ max 0 (1 - ((n : ℝ) + 1) * |((s.toNNReal : NNReal) : ℝ) - 1|) :=
      le_max_left _ _
    have hle : max 0 (1 - ((n : ℝ) + 1) * |((s.toNNReal : NNReal) : ℝ) - 1|) ≤ 1 := by
      refine max_le zero_le_one ?_
      have : 0 ≤ ((n : ℝ) + 1) * |((s.toNNReal : NNReal) : ℝ) - 1| := by positivity
      linarith
    rw [abs_of_nonneg hnn]
    simp only [neg_eq_zero, max_eq_right_iff]
    linarith
  simp [hzero]

theorem productTopology_tent_tendsto :
    Tendsto productTopology_tent atTop (𝓝 productTopology_spike) := by
  classical
  rw [tendsto_pi_nhds]
  intro t
  by_cases ht : t = 1
  · subst ht
    simp [productTopology_tent, productTopology_spike]
  · have hpos : 0 < |(t : ℝ) - 1| := by
      rw [abs_pos, sub_ne_zero]
      exact fun h => ht (NNReal.coe_eq_one.1 h)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |(t : ℝ) - 1|)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    simp only [productTopology_tent, productTopology_spike, ht, ite_false]
    symm
    refine max_eq_left ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hpos] at hN
    nlinarith

theorem productTopology_spike_not_continuous : ¬ Continuous productTopology_spike := by
  classical
  intro hc
  have hseq : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)).toNNReal) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have := (continuous_real_toNNReal.tendsto 1).comp h1
    rw [Real.toNNReal_one] at this
    exact this
  have hlim := (hc.tendsto 1).comp hseq
  have hval : ∀ n : ℕ, productTopology_spike (1 + 1 / ((n : ℝ) + 1)).toNNReal = 0 := by
    intro n
    have hne : (1 + 1 / ((n : ℝ) + 1)).toNNReal ≠ 1 := by
      intro h
      have h' := congrArg (fun r : NNReal => (r : ℝ)) h
      simp only [NNReal.coe_one] at h'
      rw [Real.coe_toNNReal _ (by positivity)] at h'
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    simp only [productTopology_spike, hne, ite_false]
  simp only [Function.comp_def, hval] at hlim
  have := tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : ℝ)))
  simp [productTopology_spike] at this

/-- **Correction to Exercise A.21(2)**, MS p. 1158: the printed claim is false. For
`ẋ = -max(|y| - 1, 0)`, `x(0) = 0`, `lim x(t) ≥ 0`, every feasible control is bounded by `1`,
yet the feasible set is not compact (not even closed) in the product topology. -/
theorem exercise_A_21_part2_printed_false : ¬ ExA21Part2Printed := by
  intro h
  have hg : Continuous (Function.uncurry productTopology_gEx) := by
    unfold productTopology_gEx
    exact ((continuous_snd.abs.sub continuous_const).max continuous_const).neg
  have hK := h productTopology_gEx hg 0 0 fun y hy =>
    ⟨1, Eventually.of_forall fun t => (le_abs_self _).trans (productTopology_feasible_bounded hy t)⟩
  have hmem := hK.isClosed.mem_of_tendsto productTopology_tent_tendsto
    (Eventually.of_forall productTopology_tent_mem)
  exact productTopology_spike_not_continuous hmem.1

end Acemoglu.RealAnalysis

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Appendix A.7: one-variable calculus

Acemoglu, *Introduction to Modern Economic Growth*, Appendix A, Section A.7 (MS pp. 1142–1145),
with Exercises A.24–A.27.

* Fact A.17 (differentiable implies continuous; Exercise A.24): `fact_A_17`, `fact_A_17_at`.
* Example A.13 (a differentiable function whose derivative is not continuous):
  `exampleA13Fn`, `example_A_13`.
* Theorem A.18 (Exercise A.25): (1) Darboux, `theorem_A_18_1`; (2) the mean value theorem,
  `theorem_A_18_2`.
* Theorem A.19, L'Hôpital (Exercise A.26): the `0/0` form at an interior point,
  `theorem_A_19_zero`; the `∞/∞` form, one-sided `theorem_A_19_infty_right`,
  `theorem_A_19_infty_left`, and two-sided `theorem_A_19_infty`. As printed, the `∞/∞` case is
  vacuous, since `f` is assumed differentiable at `c` and so cannot tend to `∞` there:
  `theorem_A_19_printed_infty_vacuous`. The `∞/∞` form is proved here without differentiability
  at `c` and with only `g → ∞`.
* Theorem A.20 (Taylor with the Lagrange remainder): `theorem_A_20`.
* Corollary A.2 (Exercise A.27): (1) corrected, `corollary_A_2_1`; as printed the sum starts at
  `k = 0` and counts `f x` twice, `corollary_A_2_1_printed_false`. (2) As printed (a `C^∞`
  function equals the limit of its Taylor sums, again with `f x` counted twice) it is false twice
  over: `corollary_A_2_2_printed_false` (the double count) and
  `corollary_A_2_2_smooth_not_analytic` (even with the sum from `k = 1`, `C^∞` does not suffice:
  `expNegInvGlue`). A correct version under a uniform bound on all derivatives:
  `corollary_A_2_2`.
* Corollary A.3 (a differentiable concave function lies below its tangent): `corollary_A_3`
  (concavity and differentiability at `x` suffice; the book assumes `C²`).
-/

namespace Acemoglu.RealAnalysis

open Set Filter Topology
open scoped Nat ContDiff

/-! ### Fact A.17 -/

/-- Acemoglu, Fact A.17, MS p. 1142 (Exercise A.24): a function differentiable at `x` (within its
domain `X ⊆ ℝ`) is continuous at `x`. -/
theorem fact_A_17 {X : Set ℝ} {f : ℝ → ℝ} {x f'x : ℝ} (h : HasDerivWithinAt f f'x X x) :
    ContinuousWithinAt f X x :=
  h.continuousWithinAt

/-- Acemoglu, Fact A.17, MS p. 1142, at an interior point. -/
theorem fact_A_17_at {f : ℝ → ℝ} {x f'x : ℝ} (h : HasDerivAt f f'x x) : ContinuousAt f x :=
  h.continuousAt

/-! ### Example A.13 -/

/-- The function of Example A.13, `x² sin(1/x)`, with value `0` at `0` (Lean's `0⁻¹ = 0`). -/
noncomputable def exampleA13Fn (x : ℝ) : ℝ := x ^ 2 * Real.sin x⁻¹

/-- Acemoglu, Example A.13, MS p. 1143: `x² sin(1/x)` is differentiable everywhere, with
derivative `0` at `0` and `2x sin(1/x) - cos(1/x)` elsewhere, but its derivative does not tend to
`0` as `x ↓ 0` (it equals `-1` at every `x = 1/(2πn)`). -/
theorem example_A_13 :
    HasDerivAt exampleA13Fn 0 0 ∧
      (∀ x : ℝ, x ≠ 0 → HasDerivAt exampleA13Fn (2 * x * Real.sin x⁻¹ - Real.cos x⁻¹) x) ∧
      ¬ Tendsto (deriv exampleA13Fn) (𝓝[>] 0) (𝓝 0) := by
  have h0 : HasDerivAt exampleA13Fn 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hO : (fun h : ℝ => h ^ 2 * Real.sin h⁻¹) =O[𝓝 0] fun h => h ^ 2 :=
      Asymptotics.isBigO_of_le _ fun h => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_sin_le_one h⁻¹)
    have := hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num))
    simpa [exampleA13Fn] using this
  have hx : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt exampleA13Fn (2 * x * Real.sin x⁻¹ - Real.cos x⁻¹) x := by
    intro x hx
    have h1 := (hasDerivAt_pow 2 x).mul (hasDerivAt_inv hx).sin
    have heq : 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹ =
        ↑2 * x ^ (2 - 1) * Real.sin x⁻¹ + x ^ 2 * (Real.cos x⁻¹ * -(x ^ 2)⁻¹) := by
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      field_simp
      norm_num
      ring
    rw [heq]
    exact h1
  refine ⟨h0, hx, fun h => ?_⟩
  set xs : ℕ → ℝ := fun n => (((n : ℝ) + 1) * (2 * Real.pi))⁻¹ with hxsdef
  have hxs_pos : ∀ n, 0 < xs n := fun n => by positivity
  have hxs : Tendsto xs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hxs_pos⟩
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 * Real.pi)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact this.inv_tendsto_atTop
  have hval : ∀ n, deriv exampleA13Fn (xs n) = -1 := by
    intro n
    rw [(hx _ (hxs_pos n).ne').deriv]
    have hinv : (xs n)⁻¹ = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp [xs]
    have hsin : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hinv, Real.cos_nat_mul_two_pi, hsin, Real.sin_nat_mul_pi]
    ring
  have hlim := h.comp hxs
  have hconst : Tendsto (deriv exampleA13Fn ∘ xs) atTop (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    simp [hval n]
  have := tendsto_nhds_unique hlim hconst
  norm_num at this

/-! ### Theorem A.18 -/

/-- Acemoglu, Theorem A.18 (1) (Darboux), MS p. 1143 (Exercise A.25): if `f` is differentiable on
`[a, b]` (one-sided at the end points), every value strictly between `f' a` and `f' b` is taken
by `f'` in `(a, b)`. Continuity of `f'`, assumed in the book, is not needed. -/
theorem theorem_A_18_1 {a b : ℝ} {f f' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) {c : ℝ}
    (hc1 : min (f' a) (f' b) < c) (hc2 : c < max (f' a) (f' b)) : ∃ x ∈ Ioo a b, f' x = c := by
  rcases le_total (f' a) (f' b) with h | h
  · rw [min_eq_left h] at hc1
    rw [max_eq_right h] at hc2
    obtain ⟨x, hx, hfx⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hab.le hf hc1 hc2
    exact ⟨x, hx, hfx⟩
  · rw [min_eq_right h] at hc1
    rw [max_eq_left h] at hc2
    obtain ⟨x, hx, hfx⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hab.le hf hc2 hc1
    exact ⟨x, hx, hfx⟩

/-- Acemoglu, Theorem A.18 (2) (mean value theorem), MS p. 1143 (Exercise A.25): if `f` is
continuous on `[a, b]` and differentiable on `(a, b)`, some `x* ∈ (a, b)` has
`f'(x*) = (f b - f a) / (b - a)`. -/
theorem theorem_A_18_2 {a b : ℝ} {f f' : ℝ → ℝ} (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab hfc hf

/-! ### Theorem A.19 -/

/-- Acemoglu, Theorem A.19 (L'Hôpital), `0/0` form, MS p. 1143 (Exercise A.26): `f` and `g`
differentiable on `(a, b)` with `g' ≠ 0` there, `c ∈ (a, b)`, `f, g → 0` at `c` and
`f'/g' → l`; then `f/g → l` (limits taken at `c`, `x ≠ c`). -/
theorem theorem_A_19_zero {a b c : ℝ} {l : Filter ℝ} {f f' g g' : ℝ → ℝ} (hc : c ∈ Ioo a b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) (hf : Tendsto f (𝓝[≠] c) (𝓝 0))
    (hg : Tendsto g (𝓝[≠] c) (𝓝 0)) (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[≠] c) l) :
    Tendsto (fun x => f x / g x) (𝓝[≠] c) l := by
  have hI : Ioo a b ∈ 𝓝[≠] c := nhdsWithin_le_nhds (Ioo_mem_nhds hc.1 hc.2)
  exact HasDerivAt.lhopital_zero_nhdsNE (Filter.mem_of_superset hI hff')
    (Filter.mem_of_superset hI hgg') (Filter.mem_of_superset hI hg') hf hg hdiv

/-- Acemoglu, Theorem A.19, MS p. 1143: as printed, the `∞/∞` case cannot occur, because `f` is
assumed differentiable at `c`, hence continuous there, so `f` does not tend to `∞` at `c`. -/
theorem theorem_A_19_printed_infty_vacuous {f : ℝ → ℝ} {c f'c : ℝ} (h : HasDerivAt f f'c c) :
    ¬ Tendsto f (𝓝[≠] c) atTop := fun ht =>
  not_tendsto_nhds_of_tendsto_atTop ht (f c) (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- The Cauchy mean value step of the `∞/∞` L'Hôpital rule: for `a < x < y < b`,
`f x - f y = (g x - g y) * (f' ξ / g' ξ)` for some `ξ ∈ (x, y)`. -/
theorem oneVar_cauchy_step {a b : ℝ} {f f' g g' : ℝ → ℝ}
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) {x y : ℝ} (hax : a < x) (hxy : x < y) (hyb : y < b) :
    ∃ ξ ∈ Ioo x y, f x - f y = (g x - g y) * (f' ξ / g' ξ) := by
  have hsub : Icc x y ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ξ, hξ, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy
    (fun t ht => (hff' t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hff' t (hsub (Ioo_subset_Icc_self ht))) g g'
    (fun t ht => (hgg' t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hgg' t (hsub (Ioo_subset_Icc_self ht)))
  have hne := hg' ξ (hsub (Ioo_subset_Icc_self hξ))
  refine ⟨ξ, hξ, ?_⟩
  rw [← mul_div_assoc, eq_div_iff hne]
  linear_combination h

/-- Acemoglu, Theorem A.19 (L'Hôpital), `∞/∞` form, right-hand limit at `a` (Exercise A.26): if
`f, g` are differentiable on `(a, b)`, `g' ≠ 0` there, `g → ∞` and `f'/g' → L` as `x ↓ a`, then
`f/g → L`. No assumption on the behaviour of `f` is needed. -/
theorem theorem_A_19_infty_right {a b L : ℝ} {f f' g g' : ℝ → ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) (hg : Tendsto g (𝓝[>] a) atTop)
    (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro L' hL'
    obtain ⟨m, hL'm, hmL⟩ := exists_between hL'
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mp ((tendsto_order.1 hdiv).1 m hmL)
    set y := min u ((a + b) / 2) with hy
    have hay : a < y := lt_min hu (by linarith)
    have hyb : y < b := (min_le_right _ _).trans_lt (by linarith)
    set C := f y - m * g y
    have hC : Tendsto (fun x => C / g x) (𝓝[>] a) (𝓝 0) := tendsto_const_nhds.div_atTop hg
    filter_upwards [Ioo_mem_nhdsGT hay, hg.eventually_gt_atTop (max (g y) 0),
      (tendsto_order.1 hC).1 (L' - m) (by linarith)] with x hx hgx hCx
    have hgpos : 0 < g x := (le_max_right _ _).trans_lt hgx
    have hd : 0 < g x - g y := by linarith [le_max_left (g y) 0]
    obtain ⟨ξ, hξ, hq⟩ := oneVar_cauchy_step hff' hgg' hg' hx.1 hx.2 hyb
    have hqm : m < f' ξ / g' ξ :=
      hsub ⟨hx.1.trans hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
    have h1 := mul_lt_mul_of_pos_left hqm hd
    have h2 := (lt_div_iff₀ hgpos).mp hCx
    rw [lt_div_iff₀ hgpos]
    linarith
  · intro L' hL'
    obtain ⟨m, hLm, hmL'⟩ := exists_between hL'
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mp ((tendsto_order.1 hdiv).2 m hLm)
    set y := min u ((a + b) / 2) with hy
    have hay : a < y := lt_min hu (by linarith)
    have hyb : y < b := (min_le_right _ _).trans_lt (by linarith)
    set C := f y - m * g y
    have hC : Tendsto (fun x => C / g x) (𝓝[>] a) (𝓝 0) := tendsto_const_nhds.div_atTop hg
    filter_upwards [Ioo_mem_nhdsGT hay, hg.eventually_gt_atTop (max (g y) 0),
      (tendsto_order.1 hC).2 (L' - m) (by linarith)] with x hx hgx hCx
    have hgpos : 0 < g x := (le_max_right _ _).trans_lt hgx
    have hd : 0 < g x - g y := by linarith [le_max_left (g y) 0]
    obtain ⟨ξ, hξ, hq⟩ := oneVar_cauchy_step hff' hgg' hg' hx.1 hx.2 hyb
    have hqm : f' ξ / g' ξ < m :=
      hsub ⟨hx.1.trans hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
    have h1 := mul_lt_mul_of_pos_left hqm hd
    have h2 := (div_lt_iff₀ hgpos).mp hCx
    rw [div_lt_iff₀ hgpos]
    linarith

/-- Acemoglu, Theorem A.19 (L'Hôpital), `∞/∞` form, left-hand limit at `b`. -/
theorem theorem_A_19_infty_left {a b L : ℝ} {f f' g g' : ℝ → ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) (hg : Tendsto g (𝓝[<] b) atTop)
    (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[<] b) (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro L' hL'
    obtain ⟨m, hL'm, hmL⟩ := exists_between hL'
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.mp ((tendsto_order.1 hdiv).1 m hmL)
    set y := max u ((a + b) / 2) with hy
    have hyb : y < b := max_lt hu (by linarith)
    have hay : a < y := (by linarith : a < (a + b) / 2).trans_le (le_max_right _ _)
    set C := f y - m * g y
    have hC : Tendsto (fun x => C / g x) (𝓝[<] b) (𝓝 0) := tendsto_const_nhds.div_atTop hg
    filter_upwards [Ioo_mem_nhdsLT hyb, hg.eventually_gt_atTop (max (g y) 0),
      (tendsto_order.1 hC).1 (L' - m) (by linarith)] with x hx hgx hCx
    have hgpos : 0 < g x := (le_max_right _ _).trans_lt hgx
    have hd : 0 < g x - g y := by linarith [le_max_left (g y) 0]
    obtain ⟨ξ, hξ, hq⟩ := oneVar_cauchy_step hff' hgg' hg' hay hx.1 hx.2
    have hqm : m < f' ξ / g' ξ :=
      hsub ⟨(le_max_left _ _).trans_lt hξ.1, hξ.2.trans hx.2⟩
    have h1 := mul_lt_mul_of_pos_left hqm hd
    have h2 := (lt_div_iff₀ hgpos).mp hCx
    rw [lt_div_iff₀ hgpos]
    linarith
  · intro L' hL'
    obtain ⟨m, hLm, hmL'⟩ := exists_between hL'
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.mp ((tendsto_order.1 hdiv).2 m hLm)
    set y := max u ((a + b) / 2) with hy
    have hyb : y < b := max_lt hu (by linarith)
    have hay : a < y := (by linarith : a < (a + b) / 2).trans_le (le_max_right _ _)
    set C := f y - m * g y
    have hC : Tendsto (fun x => C / g x) (𝓝[<] b) (𝓝 0) := tendsto_const_nhds.div_atTop hg
    filter_upwards [Ioo_mem_nhdsLT hyb, hg.eventually_gt_atTop (max (g y) 0),
      (tendsto_order.1 hC).2 (L' - m) (by linarith)] with x hx hgx hCx
    have hgpos : 0 < g x := (le_max_right _ _).trans_lt hgx
    have hd : 0 < g x - g y := by linarith [le_max_left (g y) 0]
    obtain ⟨ξ, hξ, hq⟩ := oneVar_cauchy_step hff' hgg' hg' hay hx.1 hx.2
    have hqm : f' ξ / g' ξ < m :=
      hsub ⟨(le_max_left _ _).trans_lt hξ.1, hξ.2.trans hx.2⟩
    have h1 := mul_lt_mul_of_pos_left hqm hd
    have h2 := (div_lt_iff₀ hgpos).mp hCx
    rw [div_lt_iff₀ hgpos]
    linarith

/-- Acemoglu, Theorem A.19 (L'Hôpital), `∞/∞` form (corrected), MS p. 1143 (Exercise A.26): if
`f, g` are differentiable on `(a, b)` except possibly at `c ∈ (a, b)`, `g' ≠ 0` there, `g → ∞`
and `f'/g' → L` as `x → c`, then `f/g → L`. -/
theorem theorem_A_19_infty {a b c L : ℝ} {f f' g g' : ℝ → ℝ} (hc : c ∈ Ioo a b)
    (hff' : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (f' x) x)
    (hgg' : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, x ≠ c → g' x ≠ 0) (hg : Tendsto g (𝓝[≠] c) atTop)
    (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[≠] c) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[≠] c) (𝓝 L) := by
  rw [← nhdsLT_sup_nhdsGT] at hg hdiv ⊢
  rw [tendsto_sup] at hg hdiv ⊢
  have hL : Ioo a c ⊆ Ioo a b := Ioo_subset_Ioo_right hc.2.le
  have hR : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo_left hc.1.le
  refine ⟨theorem_A_19_infty_left hc.1 (fun x hx => hff' x (hL hx) hx.2.ne)
    (fun x hx => hgg' x (hL hx) hx.2.ne) (fun x hx => hg' x (hL hx) hx.2.ne) hg.1 hdiv.1,
    theorem_A_19_infty_right hc.2 (fun x hx => hff' x (hR hx) hx.1.ne')
    (fun x hx => hgg' x (hR hx) hx.1.ne') (fun x hx => hg' x (hR hx) hx.1.ne') hg.2 hdiv.2⟩

/-! ### Theorem A.20 and Corollary A.2 -/

/-- Rewriting a Taylor sum `∑_{k ≤ n} (h^k / k!) D_k` as `D_0 + ∑_{1 ≤ k ≤ n} D_k / k! h^k`. -/
theorem oneVar_taylor_sum_split (D : ℕ → ℝ) (h : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) • D k =
      D 0 + ∑ k ∈ Finset.Ico 1 (n + 1), D k / k ! * h ^ k := by
  rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, add_comm]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
    mul_one, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm 1 k]
  ring

/-- The Taylor polynomial of a `C^m` function on the interval between `x` and `y`, written with
the ordinary iterated derivatives at `x`. -/
theorem oneVar_taylorWithinEval_uIcc {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ m f) {x y : ℝ}
    (hxy : x ≠ y) :
    taylorWithinEval f m (uIcc x y) x y =
      f x + ∑ k ∈ Finset.Ico 1 (m + 1), iteratedDeriv k f x / k ! * (y - x) ^ k := by
  rw [taylor_within_apply, oneVar_taylor_sum_split]
  have hk : ∀ k ≤ m, iteratedDerivWithin k f (uIcc x y) x = iteratedDeriv k f x := fun k hk =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      (hf.of_le (by exact_mod_cast hk)).contDiffAt left_mem_uIcc
  rw [hk 0 (Nat.zero_le _), iteratedDeriv_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk' => ?_
  rw [hk k (by simp at hk'; omega)]

/-- Acemoglu, Theorem A.20 (Taylor's theorem I), MS p. 1144: for a `C^n` function `f` (`n ≥ 1`)
and `y ≠ x`, some `z` strictly between `x` and `y` has
`f y = f x + ∑_{k=1}^{n-1} f^(k)(x) (y - x)^k / k! + f^(n)(z) (y - x)^n / n!`. The book assumes
`C^{n-1}` on `[a, b]` with an `n`-th derivative on `(a, b)`; that minimal form is Mathlib's
`taylor_mean_remainder_lagrange`. -/
theorem theorem_A_20 {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hf : ContDiff ℝ n f) {x y : ℝ}
    (hxy : y ≠ x) :
    ∃ z ∈ uIoo x y, f y = f x + ∑ k ∈ Finset.Ico 1 n, iteratedDeriv k f x / k ! * (y - x) ^ k +
      iteratedDeriv n f z / n ! * (y - x) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) hxy.symm
    (by exact_mod_cast hf.contDiffOn)
  refine ⟨z, hz, ?_⟩
  rw [oneVar_taylorWithinEval_uIcc (hf.of_le (by exact_mod_cast Nat.le_succ m)) hxy.symm] at h
  rw [mul_div_right_comm] at h
  linarith

/-- The Taylor polynomial on `ℝ`, written with the ordinary iterated derivatives at `x`. -/
theorem oneVar_taylorWithinEval_univ (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    taylorWithinEval f n univ x y =
      f x + ∑ k ∈ Finset.Ico 1 (n + 1), iteratedDeriv k f x / k ! * (y - x) ^ k := by
  rw [taylor_within_apply, oneVar_taylor_sum_split]
  simp only [iteratedDerivWithin_univ, iteratedDeriv_zero]

/-- Acemoglu, Corollary A.2 (1) (corrected), MS p. 1144 (Exercise A.27): for a `C^n` function,
`f y = f x + ∑_{k=1}^{n} f^(k)(x) (y - x)^k / k! + R`, with `R / |y - x|^n → 0` as `y → x`. -/
theorem corollary_A_2_1 {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (x : ℝ) :
    (fun y => f y - (f x + ∑ k ∈ Finset.Ico 1 (n + 1),
      iteratedDeriv k f x / k ! * (y - x) ^ k)) =o[𝓝 x] fun y => |y - x| ^ n := by
  have h := (taylor_isLittleO_univ (x₀ := x) hf).norm_right
  simp only [norm_pow, Real.norm_eq_abs, oneVar_taylorWithinEval_univ] at h
  exact h

/-- Acemoglu, Corollary A.2 (1), MS p. 1144: as printed the sum runs from `k = 0`, so `f x` is
counted twice and the remainder does not vanish: false for `f ≡ 1`, `n = 1`. -/
theorem corollary_A_2_1_printed_false :
    ¬ ∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ), ContDiff ℝ n f →
      (fun y => f y - (f x + ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x / k ! * (y - x) ^ k)) =o[𝓝 x] fun y => |y - x| ^ n := by
  intro h
  have h1 := h (fun _ => 1) 1 0 contDiff_const
  have hlim : Tendsto (fun y : ℝ => |y - 0| ^ 1) (𝓝 0) (𝓝 0) := by
    have : Continuous fun y : ℝ => |y - 0| ^ 1 := by fun_prop
    simpa using this.tendsto 0
  have h2 := h1.trans_tendsto hlim
  have hval : (fun y : ℝ => (fun _ : ℝ => (1 : ℝ)) y - ((fun _ : ℝ => (1 : ℝ)) 0 +
      ∑ k ∈ Finset.range (1 + 1), iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) 0 / k ! * (y - 0) ^ k))
      = fun _ => -1 := by
    funext y
    simp [Finset.sum_range_succ, iteratedDeriv_one]
  rw [hval] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this

/-- Acemoglu, Corollary A.2 (2), MS p. 1145: as printed (`f y = f x + lim ∑_{k=0}^{n} …`) the
value `f x` is counted twice; false already for `f ≡ 1` at `y = x`. -/
theorem corollary_A_2_2_printed_false :
    ¬ ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ x y : ℝ,
      Tendsto (fun n => f x + ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x / k ! * (y - x) ^ k) atTop (𝓝 (f y)) := by
  intro h
  have h1 := h (fun _ => 1) contDiff_const 0 0
  have hval : (fun n : ℕ => (fun _ : ℝ => (1 : ℝ)) 0 + ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) 0 / k ! * (0 - 0) ^ k) = fun _ => 2 := by
    funext n
    rw [Finset.sum_range_succ']
    simp
    norm_num
  rw [hval] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- All derivatives of `expNegInvGlue` vanish at `0`. -/
theorem oneVar_iteratedDeriv_expNegInvGlue_zero (k : ℕ) :
    iteratedDeriv k expNegInvGlue 0 = 0 := by
  have hc : Continuous (iteratedDeriv k expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hsub : Iio (0 : ℝ) ⊆ {x | iteratedDeriv k expNegInvGlue x = 0} := by
    intro x hx
    have hev : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset (Iio_mem_nhds hx) fun t ht => expNegInvGlue.zero_of_nonpos ht.le
    rw [mem_ofPred_eq, hev.iteratedDeriv_eq]
    exact iteratedDeriv_const_zero
  have hcl : IsClosed {x | iteratedDeriv k expNegInvGlue x = 0} := isClosed_eq hc continuous_const
  have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact mem_Iic.mpr le_rfl
  exact hcl.closure_subset_iff.mpr hsub h0

/-- Acemoglu, Corollary A.2 (2), MS p. 1145: even with the sum starting at `k = 1`, a `C^∞`
function need not equal the limit of its Taylor sums (the book identifies `C^∞` with real
analytic, which is false): `expNegInvGlue` (`e^{-1/x}` for `x > 0`, `0` otherwise) is `C^∞`, all
its derivatives vanish at `0`, but it is positive at `1`. -/
theorem corollary_A_2_2_smooth_not_analytic :
    ¬ ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ x y : ℝ,
      Tendsto (fun n => f x + ∑ k ∈ Finset.Ico 1 (n + 1),
        iteratedDeriv k f x / k ! * (y - x) ^ k) atTop (𝓝 (f y)) := by
  intro h
  have h1 := h expNegInvGlue (expNegInvGlue.contDiff (n := ⊤)) 0 1
  have hval : (fun n : ℕ => expNegInvGlue 0 + ∑ k ∈ Finset.Ico 1 (n + 1),
      iteratedDeriv k expNegInvGlue 0 / k ! * (1 - 0) ^ k) = fun _ => 0 := by
    funext n
    simp [oneVar_iteratedDeriv_expNegInvGlue_zero, expNegInvGlue.zero]
  rw [hval] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  exact (expNegInvGlue.pos_of_pos one_pos).ne' this

/-- Acemoglu, Corollary A.2 (2) (a correct version), MS p. 1145: if `f` is `C^∞` and all its
derivatives are bounded by one constant `M` between `x` and `y`, the Taylor sums at `x` converge
to `f y`. -/
theorem corollary_A_2_2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x y M : ℝ}
    (hM : ∀ (n : ℕ), ∀ z ∈ uIcc x y, |iteratedDeriv n f z| ≤ M) :
    Tendsto (fun n => f x + ∑ k ∈ Finset.Ico 1 (n + 1),
      iteratedDeriv k f x / k ! * (y - x) ^ k) atTop (𝓝 (f y)) := by
  rcases eq_or_ne x y with rfl | hxy
  · have hval : (fun n : ℕ => f x + ∑ k ∈ Finset.Ico 1 (n + 1),
        iteratedDeriv k f x / k ! * (x - x) ^ k) = fun _ => f x := by
      funext n
      rw [add_eq_left]
      refine Finset.sum_eq_zero fun k hk => ?_
      have : k ≠ 0 := by simp at hk; omega
      simp [this]
    rw [hval]
    exact tendsto_const_nhds
  · have hbound : ∀ n : ℕ, ‖f y - (f x + ∑ k ∈ Finset.Ico 1 (n + 1),
        iteratedDeriv k f x / k ! * (y - x) ^ k)‖ ≤ M * (|y - x| ^ (n + 1) / (n + 1)!) := by
      intro n
      obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := n) hxy
        (hf.contDiffOn.of_le (by exact_mod_cast le_top))
      rw [oneVar_taylorWithinEval_uIcc (hf.of_le (by exact_mod_cast le_top)) hxy] at h
      rw [Real.norm_eq_abs, h, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hM (n + 1) z (Ioo_subset_Icc_self hz)) (by positivity)
    have hlim : Tendsto (fun n : ℕ => M * (|y - x| ^ (n + 1) / (n + 1)!)) atTop (𝓝 0) := by
      have := ((FloorSemiring.tendsto_pow_div_factorial_atTop |y - x|).comp
        (tendsto_add_atTop_nat 1)).const_mul M
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    rw [norm_sub_rev]
    exact hbound n

/-! ### Corollary A.3 -/

/-- Acemoglu, Corollary A.3, MS p. 1145: a concave function on `[a, b]` that is differentiable at
`x` (one-sided at an end point) lies below its tangent line at `x`:
`f y ≤ f x + f'(x) (y - x)`. The book assumes `f` twice continuously differentiable; concavity
alone suffices. -/
theorem corollary_A_3 {a b f'x : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc a b) f) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hd : HasDerivWithinAt f f'x (Icc a b) x) :
    f y ≤ f x + f'x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hf.slope_le_of_hasDerivWithinAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith
  · simp
  · have h := hf.le_slope_of_hasDerivWithinAt hy hx hyx hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith

end Acemoglu.RealAnalysis

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Appendix A.8: functions of several variables, inverse and implicit functions

Acemoglu, *Introduction to Modern Economic Growth*, Appendix A, Section A.8 (MS pp. 1145–1148),
with Exercise A.28.

* Equation (A.3) (the derivative as a linear map, the Jacobian): `equation_A_3`, uniqueness
  `equation_A_3_unique`; the entries of the Jacobian are the partial derivatives:
  `jacobian_entry_partial`.
* Example A.14 (`|x|` has one-sided derivatives at `0` but is not differentiable there):
  `example_A_14`.
* Fact A.18 (Exercise A.28: continuous partial derivatives on an open set give a `C¹` map):
  `fact_A_18`, with `fact_A_18_hasFDerivAt` (the derivative is the matrix of partials).
* Theorem A.21 (Taylor's theorem II), corrected: the quadratic term carries the factor `1/2` and
  the remainder is `o(‖y - x‖²)`. `theorem_A_21_of_hasFDerivAt` (twice differentiable at `x`
  suffices), `theorem_A_21` (`C²` at `x`). The printed statement (no `1/2`, remainder
  `o(‖y - x‖³)`) is false: `theorem_A_21_printed_false` (`φ = x³` at `0`), and the `1/2` is
  needed even for an `o(‖y - x‖²)` remainder: `theorem_A_21_missing_half_false` (`φ = x²`).
* Theorem A.22 (inverse function theorem): `theorem_A_22`.
* Theorem A.23 (implicit function theorem): `theorem_A_23`, with the derivative of the implicit
  function (`-(D_y φ)⁻¹ D_x φ`, used for comparative statics after (A.4)) and local uniqueness;
  `theorem_A_23_unique` (any continuous solution through `(x*, y*)` agrees with `γ` near `x*`).
-/

namespace Acemoglu.RealAnalysis

open Set Filter Topology Asymptotics Function
open scoped ContDiff

/-! ### Equation (A.3) and the Jacobian -/

/-- Acemoglu, equation (A.3), MS p. 1146: `J` is the derivative of `φ` at `x` exactly when
`‖φ (x + h) - φ x - J h‖ / ‖h‖ → 0` as `h → 0`. -/
theorem equation_A_3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E} {J : E →L[ℝ] F} :
    HasFDerivAt φ J x ↔ Tendsto (fun h => ‖h‖⁻¹ * ‖φ (x + h) - φ x - J h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto]
  constructor
  · intro h
    have hx : Tendsto (fun h : E => x + h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : E) (f := fun h : E => x + h)
    have := h.comp hx
    simp only [Function.comp_def, add_sub_cancel_left] at this
    exact this
  · intro h
    have hx : Tendsto (fun x' : E => x' - x) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto x (f := fun x' : E => x' - x)
    have := h.comp hx
    simp only [Function.comp_def, add_sub_cancel] at this
    exact this

/-- Acemoglu, equation (A.3), MS p. 1146: the derivative `J(x)` is unique. -/
theorem equation_A_3_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E} {J₁ J₂ : E →L[ℝ] F}
    (h₁ : HasFDerivAt φ J₁ x) (h₂ : HasFDerivAt φ J₂ x) : J₁ = J₂ :=
  h₁.unique h₂

/-- Acemoglu, Section A.8, MS pp. 1146–1147: the `(j, k)` entry of the Jacobian, `J e_k` in
coordinate `j`, is the partial derivative of the `j`-th component `φ^j` with respect to `x_k`
(the derivative of `t ↦ φ^j(x_1, …, x_k + t, …, x_K)` at `t = 0`). -/
theorem jacobian_entry_partial {K L : ℕ} {φ : (Fin K → ℝ) → Fin L → ℝ} {x : Fin K → ℝ}
    {J : (Fin K → ℝ) →L[ℝ] Fin L → ℝ} (h : HasFDerivAt φ J x) (j : Fin L) (k : Fin K) :
    HasDerivAt (fun t => φ (update x k (x k + t)) j) (J (Pi.single k 1) j) 0 := by
  have hline : HasDerivAt (fun t : ℝ => update x k (x k + t)) (Pi.single k 1) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    rcases eq_or_ne i k with rfl | hi
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    · simpa [update_of_ne hi, Pi.single_apply, hi] using hasDerivAt_const (0 : ℝ) (x i)
  have hcomp := h.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hasDerivAt_pi.mp hcomp j

/-- Acemoglu, Example A.14, MS p. 1146: `|x|` has a right derivative `1` and a left derivative
`-1` at `0`, but is not differentiable at `0`. -/
theorem example_A_14 :
    HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 ∧ HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨(hasDerivWithinAt_id 0 (Ici 0)).congr (fun y hy => abs_of_nonneg hy) (by simp),
    (hasDerivWithinAt_neg 0 (Iic 0)).congr (fun y hy => abs_of_nonpos hy) (by simp),
    not_differentiableAt_abs_zero⟩

/-! ### Fact A.18 -/

/-- The linear map `h ↦ ∑_k h_k D_k(x)` built from candidate partial derivatives `D k x`. -/
noncomputable def jacobianOfPartials {K : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : Fin K → (Fin K → ℝ) → F) (x : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] F :=
  ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).smulRight (D k x)

/-- Acemoglu, Fact A.18, MS p. 1147 (Exercise A.28), the derivative: if the partial derivatives
`D k` of `φ : ℝ^K → F` exist on an open set `U` and are continuous there, `φ` is differentiable
at every point of `U`, with derivative `h ↦ ∑_k h_k D_k φ(x)`. -/
theorem fact_A_18_hasFDerivAt {K : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin K → ℝ) → F} {U : Set (Fin K → ℝ)} (hU : IsOpen U) (D : Fin K → (Fin K → ℝ) → F)
    (hD : ∀ x ∈ U, ∀ k, HasDerivAt (fun t => φ (update x k t)) (D k x) (x k))
    (hDc : ∀ k, ContinuousOn (D k) U) {x : Fin K → ℝ} (hx : x ∈ U) :
    HasFDerivAt φ (jacobianOfPartials D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  -- The path from `x` to `x + h` changing one coordinate at a time.
  set z : ℕ → (Fin K → ℝ) → Fin K → ℝ := fun j h i => x i + if (i : ℕ) < j then h i else 0
    with hz
  have hz0 : ∀ h, z 0 h = x := fun h => by funext i; simp [z]
  have hzK : ∀ h, z K h = x + h := fun h => by funext i; simp [z, i.isLt]
  have hself : ∀ j (hj : j < K) h, z j h ⟨j, hj⟩ = x ⟨j, hj⟩ := fun j hj h => by simp [z]
  have hsucc : ∀ j (hj : j < K) h,
      update (z j h) ⟨j, hj⟩ (x ⟨j, hj⟩ + h ⟨j, hj⟩) = z (j + 1) h := by
    intro j hj h
    funext i
    rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simp [z]
    · have hi' : (i : ℕ) ≠ j := fun h' => hi (Fin.ext h')
      have hiff : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
      simp only [update_of_ne hi, z, hiff]
  -- The linear part as a sum over `range K`.
  set Dj : ℕ → (Fin K → ℝ) → F := fun j h => if hj : j < K then h ⟨j, hj⟩ • D ⟨j, hj⟩ x else 0
  have hL : ∀ h, (jacobianOfPartials D x) h =
      ∑ j ∈ Finset.range K, Dj j h := by
    intro h
    rw [← Fin.sum_univ_eq_sum_range (fun j => Dj j h)]
    simp [Dj, jacobianOfPartials]
  have hsplit : (fun h => φ (x + h) - φ x - (jacobianOfPartials D x) h)
      = fun h => ∑ j ∈ Finset.range K, (φ (z (j + 1) h) - φ (z j h) - Dj j h) := by
    funext h
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => φ (z j h)), hzK, hz0, hL]
  rw [hsplit]
  refine IsLittleO.fun_sum fun j hj => ?_
  have hjK : j < K := Finset.mem_range.mp hj
  set k : Fin K := ⟨j, hjK⟩ with hk
  -- One coordinate at a time: the one-variable mean value inequality.
  have hDk : ContinuousAt (D k) x := (hDc k).continuousAt (hU.mem_nhds hx)
  rw [isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ q in 𝓝 x, q ∈ U ∧ D k q ∈ Metric.closedBall (D k x) ε :=
    Filter.Eventually.and (hU.mem_nhds hx : ∀ᶠ q in 𝓝 x, q ∈ U)
      (hDk.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  filter_upwards [Metric.ball_mem_nhds (0 : Fin K → ℝ) hδ] with h hh
  have hhδ : ‖h‖ < δ := by simpa using hh
  have hq : ∀ t ∈ uIcc (x k) (x k + h k), dist (update (z j h) k t) x < δ := by
    intro t ht
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun i => ?_) hhδ
    by_cases hi : i = k
    · rw [hi]
      have h1 := abs_sub_left_of_mem_uIcc ht
      rw [add_sub_cancel_left] at h1
      simp only [Pi.sub_apply, update_self, Real.norm_eq_abs]
      exact h1.trans (by simpa using norm_le_pi_norm h k)
    · simp only [Pi.sub_apply, update_of_ne hi, z, add_sub_cancel_left]
      split_ifs
      · exact norm_le_pi_norm h i
      · simp
  set g : ℝ → F := fun t => φ (update (z j h) k t) - t • D k x with hg
  have hgd : ∀ t ∈ uIcc (x k) (x k + h k),
      HasDerivWithinAt g (D k (update (z j h) k t) - D k x) (uIcc (x k) (x k + h k)) t := by
    intro t ht
    have h1 := hD _ (hball (hq t ht)).1 k
    simp only [update_self, update_idem] at h1
    have h2 := h1.sub ((hasDerivAt_id t).smul_const (D k x))
    simp only [one_smul] at h2
    exact h2.hasDerivWithinAt
  have hmv := (convex_uIcc (x k) (x k + h k)).norm_image_sub_le_of_norm_hasDerivWithin_le hgd
    (fun t ht => by
      have := (hball (hq t ht)).2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this) left_mem_uIcc right_mem_uIcc
  have e1 := hsucc j hjK h
  have e2 : update (z j h) k (x k) = z j h := by
    rw [← hself j hjK h]
    exact update_eq_self _ _
  have hT : φ (z (j + 1) h) - φ (z j h) - Dj j h = g (x k + h k) - g (x k) := by
    simp only [g, e2]
    rw [e1]
    simp only [Dj, hjK, ↓reduceDIte, add_smul]
    abel
  rw [hT]
  refine hmv.trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h k) hε.le

/-- Acemoglu, Fact A.18, MS p. 1147 (Exercise A.28): a map `φ : ℝ^K → F` whose partial
derivatives exist and are continuous on an open set `U` is `C¹` on `U`. (For `F = ℝ^{K_Y}`
these are the partial derivatives `φ^j_k` of the components.) -/
theorem fact_A_18 {K : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin K → ℝ) → F} {U : Set (Fin K → ℝ)} (hU : IsOpen U) (D : Fin K → (Fin K → ℝ) → F)
    (hD : ∀ x ∈ U, ∀ k, HasDerivAt (fun t => φ (update x k t)) (D k x) (x k))
    (hDc : ∀ k, ContinuousOn (D k) U) : ContDiffOn ℝ 1 φ U := by
  have hderiv := fun x (hx : x ∈ U) => fact_A_18_hasFDerivAt hU D hD hDc hx
  have hLc : ContinuousOn (fun x => jacobianOfPartials D x) U :=
    continuousOn_finsetSum _ fun k _ =>
      ((ContinuousLinearMap.smulRightL ℝ (Fin K → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k)).continuous
          ).comp_continuousOn (hDc k)
  have h : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) φ U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hLc.congr fun x hx => (hderiv x hx).fderiv
  simpa using h

/-! ### Theorem A.21 -/

/-- Acemoglu, Theorem A.21 (Taylor's theorem II), corrected, MS p. 1147: if `φ : E → ℝ` is
differentiable near `x` and its derivative `φ'` is differentiable at `x` with derivative `φ''`,
then `φ y = φ x + φ'(x)(y - x) + (1/2) φ''(x)(y - x)(y - x) + R` with `R = o(‖y - x‖²)`. -/
theorem theorem_A_21_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ} {φ'' : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (φ' y) y) (hx : HasFDerivAt φ' φ'' x) :
    (fun y => φ y - φ x - φ' x (y - x) - (1 / 2) * φ'' (y - x) (y - x)) =o[𝓝 x]
      fun y => ‖y - x‖ ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  have hlo := hx.isLittleO.def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf.and hlo)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  set u := y - x with hu
  have hun : ‖u‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  set χ : ℝ → ℝ := fun t => φ (x + t • u) - t * φ' x u - (t ^ 2 / 2) * φ'' u u with hχ
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, dist (x + t • u) x < δ := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hun
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt χ
      ((φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u) t := by
    intro t ht
    have hline : HasDerivAt (fun t : ℝ => x + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    have h1 := ((hball (hpt t ht)).1.comp_hasDerivAt t hline)
    have h2 := ((hasDerivAt_id t).mul_const (φ' x u))
    have h3 := (((hasDerivAt_pow 2 t).div_const 2).mul_const (φ'' u u))
    have heq : (φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u =
        φ' (x + t • u) u - 1 * φ' x u - ↑2 * t ^ (2 - 1) / 2 * φ'' u u := by
      simp
    rw [heq]
    exact (h1.sub h2).sub h3
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u‖ ≤ ε * ‖u‖ ^ 2 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have h1 := (hball (hpt t htI)).2
    have h2 : ‖x + t • u - x‖ ≤ ‖u‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1]
      exact mul_le_of_le_one_left (norm_nonneg u) htI.2
    calc ‖(φ' (x + t • u) - φ' x - φ'' (x + t • u - x)) u‖
        ≤ ‖φ' (x + t • u) - φ' x - φ'' (x + t • u - x)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖x + t • u - x‖ * ‖u‖ := by gcongr
      _ ≤ ε * ‖u‖ * ‖u‖ := by gcongr
      _ = ε * ‖u‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1 (right_mem_Icc.mpr zero_le_one)
  have hval : χ 1 - χ 0 = φ y - φ x - φ' x u - (1 / 2) * φ'' u u := by
    simp only [χ, one_smul, zero_smul, add_zero, hu, add_sub_cancel]
    ring
  rw [hval, sub_zero, mul_one] at hmvt
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖y - x‖ ^ 2)]
  exact hmvt

/-- Acemoglu, Theorem A.21 (Taylor's theorem II), corrected, MS p. 1147: for `φ : ℝ^K → ℝ` that
is `C²` at `x`,
`φ y = φ x + Dφ(x)(y - x) + (1/2) (y - x)ᵀ D²φ(x) (y - x) + R` with `R / ‖y - x‖² → 0`. -/
theorem theorem_A_21 {K : ℕ} {φ : EuclideanSpace ℝ (Fin K) → ℝ} {x : EuclideanSpace ℝ (Fin K)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (fun y => φ y - φ x - fderiv ℝ φ x (y - x) -
      (1 / 2) * fderiv ℝ (fderiv ℝ φ) x (y - x) (y - x)) =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  have hf : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (fderiv ℝ φ y) y := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  have hx : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  exact theorem_A_21_of_hasFDerivAt hf hx

/-- An `o(|y|^n)` function cannot equal `c |y|^n`-sized values at points arbitrarily close to
`0`: if `R y = c * y ^ n` near `0` with `c ≠ 0`, then `R` is not `o(|y|^n)`. -/
theorem severalVar_not_isLittleO_pow {R : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) {n : ℕ}
    (hR : ∀ y, R y = c * y ^ n) : ¬ R =o[𝓝 0] fun y => |y - 0| ^ n := by
  intro h
  have hpos : 0 < |c| / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h.bound hpos)
  have hy : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have h1 := hball hy
  rw [hR, sub_zero, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow, abs_abs] at h1
  have h2 : 0 < |δ / 2| ^ n := by positivity
  nlinarith [abs_pos.mpr hc]

/-- Acemoglu, Theorem A.21, MS p. 1147: the printed statement (no `1/2`, remainder
`o(‖y - x‖³)`) is false. In dimension one, where `Dφ(x)ᵀ(y - x) = φ'(x)(y - x)` and
`(y - x)ᵀD²φ(x)(y - x) = φ''(x)(y - x)²`, take `φ = x³` at `x = 0`: the remainder is `y³`. -/
theorem theorem_A_21_printed_false :
    ¬ ∀ φ : ℝ → ℝ, ContDiff ℝ 3 φ → ∀ x : ℝ,
      (fun y => φ y - φ x - deriv φ x * (y - x) - deriv (deriv φ) x * (y - x) ^ 2) =o[𝓝 x]
        fun y => |y - x| ^ 3 := by
  intro h
  have h1 := h (fun y => y ^ 3) (contDiff_id.pow 3) 0
  have hd : deriv (fun y : ℝ => y ^ 3) = fun y => 3 * y ^ 2 := by
    funext y
    simp
  have hdd : deriv (fun y : ℝ => 3 * y ^ 2) 0 = 0 := by simp
  rw [hd, hdd] at h1
  exact severalVar_not_isLittleO_pow (c := 1) one_ne_zero (fun y => by simp) h1

/-- Acemoglu, Theorem A.21, MS p. 1147: without the factor `1/2` the expansion fails even with a
remainder `o(‖y - x‖²)`: for `φ = x²` at `0` the remainder is `-y²`. -/
theorem theorem_A_21_missing_half_false :
    ¬ ∀ φ : ℝ → ℝ, ContDiff ℝ 3 φ → ∀ x : ℝ,
      (fun y => φ y - φ x - deriv φ x * (y - x) - deriv (deriv φ) x * (y - x) ^ 2) =o[𝓝 x]
        fun y => |y - x| ^ 2 := by
  intro h
  have h1 := h (fun y => y ^ 2) (contDiff_id.pow 2) 0
  have hd : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
    funext y
    simp
  have hdd : deriv (fun y : ℝ => 2 * y) 0 = 2 := by simp
  rw [hd, hdd] at h1
  exact severalVar_not_isLittleO_pow (c := -1) (by norm_num) (fun y => by ring) h1

/-! ### Theorems A.22 and A.23 -/

/-- Acemoglu, Theorem A.22 (inverse function theorem), MS p. 1148: if `φ : ℝ^K → ℝ^K` is `C¹`
and its Jacobian at `x*` is invertible, there are open sets `X' ∋ x*` and `X'' ∋ φ x*` with `φ`
one-to-one on `X'`, `φ(X') = X''`, and an inverse `φ⁻¹` that is `C¹` on `X''`. -/
theorem theorem_A_22 {K : ℕ} {φ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hφ : ContDiff ℝ 1 φ) {x₀ : EuclideanSpace ℝ (Fin K)}
    (hJ : ∃ e : EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K),
      fderiv ℝ φ x₀ = (e : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))) :
    ∃ X' X'' : Set (EuclideanSpace ℝ (Fin K)), IsOpen X' ∧ IsOpen X'' ∧ x₀ ∈ X' ∧ φ x₀ ∈ X'' ∧
      InjOn φ X' ∧ φ '' X' = X'' ∧
      ∃ ψ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K), (∀ x ∈ X', ψ (φ x) = x) ∧
        (∀ y ∈ X'', φ (ψ y) = y) ∧ ContDiffOn ℝ 1 ψ X'' := by
  obtain ⟨e₀, he₀⟩ := hJ
  have hf' : HasFDerivAt φ (e₀ : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) x₀ := by
    rw [← he₀]
    exact (hφ.differentiable (by simp) x₀).hasFDerivAt
  set W := fderiv ℝ φ ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K))
    → EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) with hW
  have hWo : IsOpen W :=
    ContinuousLinearEquiv.isOpen.preimage (hφ.continuous_fderiv (by simp))
  have hx₀W : x₀ ∈ W := ⟨e₀, he₀.symm⟩
  set P := (hφ.contDiffAt (x := x₀)).toOpenPartialHomeomorph φ hf' (by simp)
  set Q := P.restrOpen W hWo
  have hQ : (Q : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) = φ := rfl
  refine ⟨Q.source, Q.target, Q.open_source, Q.open_target, ?_, ?_, ?_, ?_, Q.symm,
    fun x hx => Q.left_inv hx, fun y hy => Q.right_inv hy, ?_⟩
  · rw [P.restrOpen_source]
    exact ⟨(hφ.contDiffAt).mem_toOpenPartialHomeomorph_source hf' (by simp), hx₀W⟩
  · rw [← hQ]
    exact Q.map_source (by
      rw [P.restrOpen_source]
      exact ⟨(hφ.contDiffAt).mem_toOpenPartialHomeomorph_source hf' (by simp), hx₀W⟩)
  · rw [← hQ]
    exact Q.injOn
  · rw [← hQ]
    exact Q.image_source_eq_target
  · intro y hy
    have hs : Q.symm y ∈ Q.source := Q.map_target hy
    rw [P.restrOpen_source] at hs
    obtain ⟨e, he⟩ := hs.2
    have hd : HasFDerivAt Q (e : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
        (Q.symm y) := by
      rw [hQ, he]
      exact (hφ.differentiable (by simp) _).hasFDerivAt
    exact (Q.contDiffAt_symm hy hd hφ.contDiffAt).contDiffWithinAt

/-- Acemoglu, Theorem A.23 (implicit function theorem), MS p. 1148: let `φ : ℝ^{K_X} × ℝ^{K_Y} →
ℝ^{K_Y}` be `C¹` at `(x*, y*)` with `φ(x*, y*) = 0` and `D_y φ(x*, y*)` invertible. Then there
are an open `X' ∋ x*` and a `C¹` map `γ` on `X'` with `γ x* = y*` and `φ(x, γ x) = 0` on `X'`
(equation (A.4)); `γ` has derivative `-(D_y φ)⁻¹ D_x φ` at `x*`; and near `(x*, y*)` the zeros
of `φ` are exactly the graph of `γ`. -/
theorem theorem_A_23 {KX KY : ℕ}
    {φ : EuclideanSpace ℝ (Fin KX) × EuclideanSpace ℝ (Fin KY) → EuclideanSpace ℝ (Fin KY)}
    {x₀ : EuclideanSpace ℝ (Fin KX)} {y₀ : EuclideanSpace ℝ (Fin KY)}
    (hφ : ContDiffAt ℝ 1 φ (x₀, y₀)) (h0 : φ (x₀, y₀) = 0)
    (hJ : (fderiv ℝ φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible) :
    ∃ X' : Set (EuclideanSpace ℝ (Fin KX)), IsOpen X' ∧ x₀ ∈ X' ∧
      ∃ γ : EuclideanSpace ℝ (Fin KX) → EuclideanSpace ℝ (Fin KY), γ x₀ = y₀ ∧
        ContDiffOn ℝ 1 γ X' ∧ (∀ x ∈ X', φ (x, γ x) = 0) ∧
        HasFDerivAt γ (-(fderiv ℝ φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ _ _).inverse ∘L
          (fderiv ℝ φ (x₀, y₀) ∘L ContinuousLinearMap.inl ℝ _ _)) x₀ ∧
        ∀ᶠ p in 𝓝 (x₀, y₀), φ p = 0 ↔ γ p.1 = p.2 := by
  set γ := hφ.implicitFunction one_ne_zero hJ
  have hγ0 : γ x₀ = y₀ := hφ.implicitFunction_apply_self one_ne_zero hJ
  have hev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 γ x ∧ φ (x, γ x) = 0 := by
    filter_upwards [(hφ.contDiffAt_implicitFunction one_ne_zero hJ).eventually (by simp),
      hφ.eventually_apply_implicitFunction one_ne_zero hJ] with x h1 h2
    exact ⟨h1, by rw [h2, h0]⟩
  refine ⟨interior {x | ContDiffAt ℝ 1 γ x ∧ φ (x, γ x) = 0}, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hev, γ, hγ0, fun x hx => (interior_subset hx).1.contDiffWithinAt,
    fun x hx => (interior_subset hx).2,
    (hφ.hasStrictFDerivAt_implicitFunction one_ne_zero hJ).hasFDerivAt, ?_⟩
  filter_upwards [hφ.eventually_apply_eq_iff_implicitFunction one_ne_zero hJ] with p hp
  rw [h0] at hp
  exact hp

/-- Acemoglu, Theorem A.23, MS p. 1148, uniqueness: any map `γ'` continuous at `x*` with
`γ' x* = y*` and `φ(x, γ' x) = 0` near `x*` coincides with the implicit function near `x*`. -/
theorem theorem_A_23_unique {KX KY : ℕ}
    {φ : EuclideanSpace ℝ (Fin KX) × EuclideanSpace ℝ (Fin KY) → EuclideanSpace ℝ (Fin KY)}
    {x₀ : EuclideanSpace ℝ (Fin KX)} {y₀ : EuclideanSpace ℝ (Fin KY)}
    {γ γ' : EuclideanSpace ℝ (Fin KX) → EuclideanSpace ℝ (Fin KY)}
    (hγ : ∀ᶠ p in 𝓝 (x₀, y₀), φ p = 0 ↔ γ p.1 = p.2) (hγ'c : ContinuousAt γ' x₀)
    (hγ'0 : γ' x₀ = y₀) (hγ' : ∀ᶠ x in 𝓝 x₀, φ (x, γ' x) = 0) : ∀ᶠ x in 𝓝 x₀, γ x = γ' x := by
  have ht : Tendsto (fun x => (x, γ' x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
    rw [← hγ'0]
    exact (continuousAt_id.prodMk hγ'c).tendsto
  filter_upwards [ht hγ, hγ'] with x h1 h2
  exact h1.mp h2

end Acemoglu.RealAnalysis

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu Appendix A.9: normed spaces, duals and separation

Book items (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 1148–1152, 1158–1159):

* Definition A.31 (norm): `definition_A_31`; the text's "semi-norm" is misdefined:
  `definition_A_31_seminorm_misdefined`.
* Example A.15 / Exercise A.29: `example_A_15_euclidean`, `example_A_15_continuous_sup` (compact
  `X`; `example_A_15_continuous_sup_unbounded` for the noncompact case), `example_A_15_lp_norm`,
  `example_A_15_linfty_norm`, `example_A_15_lp_normed`, `finiteSequences`,
  `example_A_15_finiteSequences_norm`, `example_A_15_finiteSequences_ne_c0` (the `c` vs `c₀`
  misprint), `example_A_15_discrete_not_norm`.
* Definition A.32: `definition_A_32`, `definition_A_32_euclidean`.
* Theorem A.24: `theorem_A_24_part1`, `theorem_A_24_part2`, `theorem_A_24_opNorm`.
* Definition A.33, Fact A.19: `definition_A_33`, `fact_A_19`.
* Example A.16 / Exercise A.30: `example_A_16_part1`, `example_A_16_part1_coordinates`; for `ℓᵖ`
  only the embedding `ℓ^q → (ℓᵖ)*` (`dualPairingHolder`, `example_A_16_part2_norm_le`,
  `example_A_16_part2_injective`).
* Fact A.20(1): `dualPairingL1`, `fact_A_20_part1_injective`, `fact_A_20_part1_norm_le`,
  `fact_A_20_part1_not_surjective`.
* Theorem A.25 (needs `X² ≠ ∅`): `theorem_A_25`, `theorem_A_25_printed_false`.
* Theorem A.26 (false as printed): `theorem_A_26` (nonempty interior), `theorem_A_26_disjoint`
  (disjoint convex sets, no interior hypothesis), `theorem_A_26_printed_false`,
  `theorem_A_26_empty_false`.
* Exercises A.31, A.32: `exercise_A_31`, `exercise_A_31_interior_empty`, `linftyOne`,
  `exercise_A_32`.
-/

namespace Acemoglu.RealAnalysis

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

/-- Acemoglu, Definition A.31 (norm), MS p. 1149: a norm is nonnegative, vanishes
only at the origin, is absolutely homogeneous and satisfies the triangle inequality. -/
theorem definition_A_31 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E)
    (c : ℝ) : (0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0)) ∧ ‖c • x‖ = |c| * ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨⟨norm_nonneg x, norm_eq_zero⟩, by rw [norm_smul, Real.norm_eq_abs], norm_add_le x y⟩

/-- Acemoglu, Definition A.31 (semi-norm), MS p. 1149, correction: the text calls a
semi-norm a function with properness and the triangle inequality but no homogeneity. A standard
seminorm (Mathlib `Seminorm`) is homogeneous and may vanish off the origin, e.g. `(x, y) ↦ |x|`;
conversely `x ↦ min |x| 1` meets the text's conditions but is not homogeneous. -/
theorem definition_A_31_seminorm_misdefined :
    (∃ p : Seminorm ℝ (ℝ × ℝ), ∃ x : ℝ × ℝ, x ≠ 0 ∧ p x = 0) ∧
    ∃ q : ℝ → ℝ, (∀ x, 0 ≤ q x) ∧ (∀ x, q x = 0 ↔ x = 0) ∧ (∀ x y, q (x + y) ≤ q x + q y) ∧
      q (2 * 1) ≠ |2| * q 1 := by
  refine ⟨⟨(normSeminorm ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ), (0, 1), by simp, by simp⟩,
    fun x => min |x| 1, fun x => by positivity, fun x => ?_, fun x y => ?_, ?_⟩
  · constructor
    · intro h
      rcases min_eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact abs_eq_zero.1 h1
      · norm_num at h1
    · rintro rfl
      simp
  · change min |x + y| 1 ≤ min |x| 1 + min |y| 1
    have h0x : 0 ≤ min |x| 1 := by positivity
    have h0y : 0 ≤ min |y| 1 := by positivity
    by_cases hx : 1 ≤ |x|
    · rw [min_eq_right hx]
      linarith [min_le_right |x + y| 1]
    by_cases hy : 1 ≤ |y|
    · rw [min_eq_right hy]
      linarith [min_le_right |x + y| 1]
    push Not at hx hy
    rw [min_eq_left hx.le, min_eq_left hy.le]
    linarith [min_le_left |x + y| 1, abs_add_le x y]
  · norm_num

/-- Acemoglu, Example A.15(1), MS p. 1149: the Euclidean norm on `ℝ^K` is
`(∑ |xᵢ|²)^{1/2}`. -/
theorem example_A_15_euclidean {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) :
    ‖x‖ = Real.sqrt (∑ i, |x i| ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- Acemoglu, Example A.15(2), MS p. 1149 (corrected: `X` compact): on `C(X)` the
norm is the supremum norm. -/
theorem example_A_15_continuous_sup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : ‖f‖ = ⨆ x, |f x| := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  simp

/-- Acemoglu, Example A.15(2), MS p. 1149, correction: for a noncompact
`X ⊂ ℝ^K` the supremum of a continuous function may be infinite (`f = id` on `ℝ`), so `C(X)`
with the sup norm is a normed space only for compact `X` (or bounded functions). -/
theorem example_A_15_continuous_sup_unbounded :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ BddAbove (range fun x => |f x|) := by
  refine ⟨id, continuous_id, fun ⟨M, hM⟩ => ?_⟩
  have := hM ⟨|M| + 1, rfl⟩
  simp only [id_eq] at this
  have := abs_nonneg M
  have h2 : |(|M| + 1)| = |M| + 1 := abs_of_pos (by positivity)
  linarith [le_abs_self M]

/-- Acemoglu, Example A.15(3), MS p. 1149: for `1 ≤ p < ∞` the norm of `ℓᵖ` is
`(∑ |xᵢ|ᵖ)^{1/p}`. -/
theorem example_A_15_lp_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : lp (fun _ : ℕ => ℝ) p) :
    ‖x‖ = (∑' i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp' : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lp.norm_eq_tsum_rpow hp']
  simp

/-- Acemoglu, Example A.15(3), MS p. 1149: the norm of `ℓ∞` is `supᵢ |xᵢ|`. -/
theorem example_A_15_linfty_norm (x : lp (fun _ : ℕ => ℝ) ∞) : ‖x‖ = ⨆ i, |x i| := by
  rw [lp.norm_eq_ciSup]
  simp

/-- Acemoglu, Example A.15(3) and Exercise A.29, MS pp. 1149, 1158: `ℓᵖ` satisfies the
homogeneity and triangle conditions of Definition A.31. -/
theorem example_A_15_lp_normed {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : lp (fun _ : ℕ => ℝ) p)
    (c : ℝ) : ‖c • x‖ = |c| * ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨by rw [norm_smul, Real.norm_eq_abs], norm_add_le x y⟩

/-- Acemoglu, Example A.15(4): eventually-zero sequences, a subspace of `ℓ∞`. -/
def finiteSequences : Submodule ℝ (lp (fun _ : ℕ => ℝ) ∞) where
  carrier := {x | ∃ M, ∀ n ≥ M, x n = 0}
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨M', hM'⟩
    exact ⟨max M M', fun n hn => by
      simp [hM n (le_of_max_le_left hn), hM' n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨0, fun n _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨M, hM⟩
    exact ⟨M, fun n hn => by simp [hM n hn]⟩

/-- Acemoglu, Example A.15(4), MS p. 1149: the eventually-zero sequences carry the
sup norm (as a subspace of `ℓ∞` they are a normed space). -/
theorem example_A_15_finiteSequences_norm (x : finiteSequences) :
    ‖x‖ = ⨆ i, |(x : lp (fun _ : ℕ => ℝ) ∞) i| := by
  rw [← Submodule.norm_coe, lp.norm_eq_ciSup]
  simp

/-- Acemoglu, Example A.15(4) vs Fact A.20, MS pp. 1149, 1151 (misprint): the space
`c` of Example A.15(4) (eventually zero) differs from the `c` of Fact A.20 (null sequences, `c₀`):
`(1/(n+1))` is null but not eventually zero. -/
theorem example_A_15_finiteSequences_ne_c0 :
    ∃ x : lp (fun _ : ℕ => ℝ) ∞, Tendsto (fun n => x n) atTop (𝓝 0) ∧
      x ∉ finiteSequences := by
  have hb : BddAbove (range fun n : ℕ => ‖(1 : ℝ) / (n + 1)‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖(1 : ℝ) / (n + 1)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  refine ⟨⟨fun n => 1 / ((n : ℝ) + 1), memℓp_infty hb⟩,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  rintro ⟨M, hM⟩
  have := hM M le_rfl
  simp only at this
  have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  linarith

/-- Acemoglu, Example A.15(5) and Exercise A.29, MS pp. 1150, 1158: on a real vector
space with a nonzero vector no homogeneous function equals `1` off the origin, so the discrete
metric does not come from a norm. -/
theorem example_A_15_discrete_not_norm {E : Type*} [AddCommGroup E] [Module ℝ E] {x : E}
    (hx : x ≠ 0) : ¬ ∃ n : E → ℝ, (∀ (c : ℝ) y, n (c • y) = |c| * n y) ∧
      ∀ y, y ≠ 0 → n y = 1 := by
  rintro ⟨n, hsmul, hdisc⟩
  have h2 : (2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
  have := hsmul 2 x
  rw [hdisc _ h2, hdisc _ hx] at this
  norm_num at this

/-- Acemoglu, Definition A.32, MS p. 1150: `φ(λx + μy) = λφ(x) + μφ(y)` exactly when `φ` is
a linear map. -/
theorem definition_A_32 {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E → ℝ) :
    (∀ (x y : E) (a b : ℝ), φ (a • x + b • y) = a * φ x + b * φ y) ↔
      ∃ L : E →ₗ[ℝ] ℝ, ⇑L = φ := by
  constructor
  · intro h
    have h0 : φ 0 = 0 := by simpa using h 0 0 0 0
    refine ⟨{ toFun := φ, map_add' := fun x y => ?_, map_smul' := fun a x => ?_ }, rfl⟩
    · simpa using h x y 1 1
    · simpa [h0] using h x 0 a 0
  · rintro ⟨L, rfl⟩ x y a b
    simp [map_add, map_smul]

/-- Acemoglu, MS p. 1150 (after Definition A.32): every linear functional on `ℝ^K` is
`x ↦ η · x`. -/
theorem definition_A_32_euclidean {K : ℕ} (L : (Fin K → ℝ) →ₗ[ℝ] ℝ) :
    ∃ η : Fin K → ℝ, ∀ x, L x = ∑ i, η i * x i := by
  refine ⟨fun i => L (fun j => if i = j then 1 else 0), fun x => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [mul_comm]

/-- Acemoglu, Theorem A.24(1), MS p. 1150: a linear functional is continuous iff it is
continuous at the origin. -/
theorem theorem_A_24_part1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : Continuous φ ↔ ContinuousAt φ 0 :=
  ⟨fun h => h.continuousAt, fun h => continuous_of_continuousAt_zero φ h⟩

/-- Acemoglu, Theorem A.24(2), MS p. 1150: a linear functional is continuous iff it is
bounded, `|φ x| ≤ M ‖x‖`. -/
theorem theorem_A_24_part2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : Continuous φ ↔ ∃ M, ∀ x, |φ x| ≤ M * ‖x‖ := by
  constructor
  · intro h
    obtain ⟨C, -, hC⟩ := SemilinearMapClass.bound_of_continuous φ h
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  · rintro ⟨M, hM⟩
    exact AddMonoidHomClass.continuous_of_bound φ M fun x => by simpa [Real.norm_eq_abs] using hM x

/-- Acemoglu, MS p. 1151 (after Theorem A.24): the operator norm `‖φ‖` is the smallest
bound `M`. -/
theorem theorem_A_24_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E) :
    (∀ x, |φ x| ≤ ‖φ‖ * ‖x‖) ∧ ∀ M, 0 ≤ M → (∀ x, |φ x| ≤ M * ‖x‖) → ‖φ‖ ≤ M :=
  ⟨fun x => by simpa [Real.norm_eq_abs] using φ.le_opNorm x,
    fun M hM h => φ.opNorm_le_bound hM fun x => by simpa [Real.norm_eq_abs] using h x⟩

/-- Acemoglu, Definition A.33, MS p. 1151: the normed dual is the space of continuous linear
functionals (Mathlib `StrongDual`). -/
theorem definition_A_33 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StrongDual ℝ E = (E →L[ℝ] ℝ) := rfl

/-- Acemoglu, Fact A.19, MS p. 1151: the dual of a normed space is a Banach space. -/
theorem fact_A_19 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace (StrongDual ℝ E) := inferInstance

/-- Acemoglu, Example A.16(1) and Exercise A.30, MS pp. 1151, 1158: the dual of `ℝ^K` is
`ℝ^K` (Riesz: an isometric conjugate-linear equivalence, linear over `ℝ`). -/
theorem example_A_16_part1 (K : ℕ) :
    Nonempty (EuclideanSpace ℝ (Fin K) ≃ₗᵢ⋆[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin K))) :=
  ⟨InnerProductSpace.toDual ℝ _⟩

/-- Acemoglu, Example A.16(1), MS p. 1151: each continuous linear functional on `ℝ^K`
is `x ↦ η · x` for a unique `η ∈ ℝ^K`. -/
theorem example_A_16_part1_coordinates {K : ℕ} (φ : StrongDual ℝ (Fin K → ℝ)) :
    ∃! η : Fin K → ℝ, ∀ x, φ x = ∑ i, η i * x i := by
  refine ⟨fun i => φ (fun j => if i = j then 1 else 0), fun x => ?_, fun η hη => ?_⟩
  · rw [show φ x = φ.toLinearMap x from rfl, LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  · funext i
    rw [hη]
    simp

/-- Acemoglu, Theorem A.25 (geometric Hahn–Banach), MS p. 1151, with the missing hypothesis
`X² ≠ ∅` added; from Mathlib `geometric_hahn_banach_of_nonempty_interior`. -/
theorem theorem_A_25 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X1 X2 : Set E}
    (h1 : Convex ℝ X1) (h2 : Convex ℝ X2) (hint : (interior X1).Nonempty) (hne : X2.Nonempty)
    (hdisj : X2 ∩ interior X1 = ∅) :
    ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ X1, φ x ≤ c) ∧ ∀ x ∈ X2, c ≤ φ x := by
  have hd : Disjoint (interior X1) X2 := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
    exact hdisj
  obtain ⟨φ, u, hφ, hX1, hX2⟩ := geometric_hahn_banach_of_nonempty_interior h1 h2 hd hint hne
  exact ⟨φ, hφ, u, hX1, hX2⟩

/-- Acemoglu, Theorem A.25, MS p. 1151, as printed (no `X² ≠ ∅`) is false:
`X¹ = ℝ`, `X² = ∅` (no nonzero functional is bounded above on `ℝ`). -/
theorem theorem_A_25_printed_false :
    ¬ ∀ X1 X2 : Set ℝ, Convex ℝ X1 → Convex ℝ X2 → (interior X1).Nonempty →
      X2 ∩ interior X1 = ∅ →
      ∃ φ : StrongDual ℝ ℝ, φ ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ X1, φ x ≤ c) ∧ ∀ x ∈ X2, c ≤ φ x := by
  intro H
  obtain ⟨φ, hφ, c, h1, -⟩ := H univ ∅ convex_univ convex_empty (by simp) (by simp)
  have h1' : φ 1 ≠ 0 := by
    intro h0
    apply hφ
    ext
    simp [h0]
  have hx := h1 ((c + 1) / φ 1) (mem_univ _)
  have : φ ((c + 1) / φ 1) = (c + 1) / φ 1 * φ 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [this, div_mul_cancel₀ _ h1'] at hx
  linarith

/-- Acemoglu, Theorem A.26 (separating hyperplane), MS p. 1152, corrected: with
`Int X¹ ≠ ∅` and `X² ≠ ∅` there is `η ≠ 0` and `c` with `η·x¹ ≤ c ≤ η·x²`. -/
theorem theorem_A_26 {K : ℕ} {X1 X2 : Set (Fin K → ℝ)} (h1 : Convex ℝ X1)
    (h2 : Convex ℝ X2) (hint : (interior X1).Nonempty) (hne : X2.Nonempty)
    (hdisj : X2 ∩ interior X1 = ∅) :
    ∃ η : Fin K → ℝ, η ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ X1, ∑ i, η i * x i ≤ c) ∧ ∀ x ∈ X2, c ≤ ∑ i, η i * x i := by
  obtain ⟨φ, hφ, c, hX1, hX2⟩ := theorem_A_25 h1 h2 hint hne hdisj
  obtain ⟨η, hη, -⟩ := example_A_16_part1_coordinates φ
  refine ⟨η, fun h0 => hφ ?_, c, fun x hx => (hη x) ▸ hX1 x hx, fun x hx => (hη x) ▸ hX2 x hx⟩
  ext x
  simp [hη, h0]

/-- Acemoglu, Theorem A.26, MS p. 1152, as printed (the text drops `Int X¹ ≠ ∅`) is
false: `X¹ = {0}`, `X² = ℝ` satisfy `X² ∩ Int X¹ = ∅` but cannot be separated. -/
theorem theorem_A_26_printed_false :
    ¬ ∀ (K : ℕ) (X1 X2 : Set (Fin K → ℝ)), Convex ℝ X1 → Convex ℝ X2 →
      X2 ∩ interior X1 = ∅ → ∃ η : Fin K → ℝ, η ≠ 0 ∧ ∃ c : ℝ,
        (∀ x ∈ X1, ∑ i, η i * x i ≤ c) ∧ ∀ x ∈ X2, c ≤ ∑ i, η i * x i := by
  intro H
  have hint : interior ({0} : Set (Fin 1 → ℝ)) = ∅ := interior_singleton 0
  obtain ⟨η, hη, c, h1, h2⟩ := H 1 {0} univ (convex_singleton 0) convex_univ (by simp [hint])
  have hη0 : η 0 ≠ 0 := by
    intro h0
    apply hη
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  have hx := h2 (fun _ => (c - 1) / η 0) (mem_univ _)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hx
  rw [mul_div_cancel₀ _ hη0] at hx
  linarith

/-- Acemoglu, Exercise A.31, MS p. 1158: for `1 ≤ p < ∞`, every ball around a point of `ℓᵖ`
contains a sequence with a negative entry. -/
theorem exercise_A_31 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : lp (fun _ : ℕ => ℝ) p)
    {ε : ℝ} (hε : 0 < ε) : ∃ z : lp (fun _ : ℕ => ℝ) p, dist z x < ε ∧ ∃ n, z n < 0 := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum := (lp.memℓp x).summable hp0
  have ht := hsum.tendsto_atTop_zero
  have hpos : (0 : ℝ) < (ε / 2) ^ p.toReal := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  have hxN : |x N| < ε / 2 := by
    have := hN
    rw [Real.norm_eq_abs] at this
    exact (Real.rpow_lt_rpow_iff (abs_nonneg _) (by linarith) hp0).1 this
  refine ⟨x - lp.single p N (ε / 2), ?_, N, ?_⟩
  · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg,
      lp.norm_single (zero_lt_one.trans_le Fact.out), Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  · simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same]
    linarith [le_abs_self (x N)]

/-- Acemoglu, Exercise A.31 and MS p. 1152: the nonnegative cone of `ℓᵖ`
(`1 ≤ p < ∞`) has empty interior. -/
theorem exercise_A_31_interior_empty {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    interior {x : lp (fun _ : ℕ => ℝ) p | ∀ n, 0 ≤ x n} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  obtain ⟨z, hz, n, hzn⟩ := exercise_A_31 hp x hε
  have := interior_subset (hball (Metric.mem_ball.2 hz)) n
  linarith

/-- The constant sequence `(1, 1, 1, ...)` in `ℓ∞`. -/
def linftyOne : lp (fun _ : ℕ => ℝ) ∞ :=
  ⟨fun _ => 1, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩

/-- Acemoglu, Exercise A.32, MS p. 1159: `(1, 1, 1, ...)` is an interior point of the
nonnegative cone of `ℓ∞`. -/
theorem exercise_A_32 : linftyOne ∈ interior {x : lp (fun _ : ℕ => ℝ) ∞ | ∀ n, 0 ≤ x n} := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds linftyOne one_pos) fun z hz n => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - linftyOne) n
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at h
  have h1 : linftyOne n = 1 := rfl
  rw [h1] at h
  have := neg_abs_le (z n - 1)
  linarith

/-- Acemoglu, Theorem A.26, MS p. 1152: `X² ≠ ∅` is needed even when `Int X¹ ≠ ∅`
(`X¹ = ℝ`, `X² = ∅`). -/
theorem theorem_A_26_empty_false :
    ¬ ∀ (K : ℕ) (X1 X2 : Set (Fin K → ℝ)), Convex ℝ X1 → Convex ℝ X2 →
      (interior X1).Nonempty → X2 ∩ interior X1 = ∅ → ∃ η : Fin K → ℝ, η ≠ 0 ∧ ∃ c : ℝ,
        (∀ x ∈ X1, ∑ i, η i * x i ≤ c) ∧ ∀ x ∈ X2, c ≤ ∑ i, η i * x i := by
  intro H
  obtain ⟨η, hη, c, h1, -⟩ := H 1 univ ∅ convex_univ convex_empty (by simp) (by simp)
  have hη0 : η 0 ≠ 0 := by
    intro h0
    apply hη
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  have hx := h1 (fun _ => (c + 1) / η 0) (mem_univ _)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hx
  rw [mul_div_cancel₀ _ hη0] at hx
  linarith

/-- Helper for the corrected Theorem A.26: in a finite-dimensional space a nonempty
convex set not containing `0` lies in a closed half-space `{φ ≥ 0}` with `φ ≠ 0` (supporting
hyperplane if the interior is nonempty, a hyperplane containing the affine span otherwise). -/
theorem separation_zero_finiteDimensional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : Convex ℝ D) (hne : D.Nonempty) (h0 : (0 : E) ∉ D) :
    ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ d ∈ D, 0 ≤ φ d := by
  by_cases hint : (interior D).Nonempty
  · obtain ⟨f, hf, hfD⟩ := geometric_hahn_banach_of_nonempty_interior_point hD
      (fun h => h0 (interior_subset h)) hint
    refine ⟨-f, neg_ne_zero.2 hf, fun d hd => ?_⟩
    have := hfD d hd
    simp only [map_zero] at this
    simp only [neg_apply]
    linarith
  · have hspan : vectorSpan ℝ D ≠ ⊤ := by
      intro htop
      apply hint
      rw [hD.interior_nonempty_iff_affineSpan_eq_top,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (k := ℝ) (V := E)
          (P := E) hne]
      exact htop
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
    obtain ⟨d0, hd0⟩ := hne
    have hconst : ∀ d ∈ D, ℓ d = ℓ d0 := by
      intro d hd
      have := hker (vsub_mem_vectorSpan ℝ hd hd0)
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this
    let φ : StrongDual ℝ E := LinearMap.toContinuousLinearMap ℓ
    have hφ : φ ≠ 0 := by
      intro h
      apply hℓ
      ext x
      have := congrArg (fun ψ : StrongDual ℝ E => ψ x) h
      simpa [φ] using this
    rcases le_total 0 (ℓ d0) with hk | hk
    · exact ⟨φ, hφ, fun d hd => by simp [φ, hconst d hd, hk]⟩
    · exact ⟨-φ, neg_ne_zero.2 hφ, fun d hd => by simp [φ, hconst d hd, hk]⟩

/-- Acemoglu, Theorem A.26, MS p. 1152, the finite-dimensional version without an
interior hypothesis: two disjoint nonempty convex sets in `ℝ^K` are separated by a hyperplane. -/
theorem theorem_A_26_disjoint {K : ℕ} {X1 X2 : Set (Fin K → ℝ)} (h1 : Convex ℝ X1)
    (h2 : Convex ℝ X2) (hne1 : X1.Nonempty) (hne2 : X2.Nonempty) (hdisj : X1 ∩ X2 = ∅) :
    ∃ η : Fin K → ℝ, η ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ X1, ∑ i, η i * x i ≤ c) ∧ ∀ x ∈ X2, c ≤ ∑ i, η i * x i := by
  have h0 : (0 : Fin K → ℝ) ∉ X2 - X1 := by
    rintro ⟨x2, hx2, x1, hx1, hx⟩
    have : x2 = x1 := sub_eq_zero.1 hx
    rw [this] at hx2
    have hmem : x1 ∈ X1 ∩ X2 := ⟨hx1, hx2⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨φ, hφ, hpos⟩ := separation_zero_finiteDimensional (h2.sub h1) (hne2.sub hne1) h0
  have hle : ∀ x1 ∈ X1, ∀ x2 ∈ X2, φ x1 ≤ φ x2 := by
    intro x1 hx1 x2 hx2
    have := hpos (x2 - x1) ⟨x2, hx2, x1, hx1, rfl⟩
    rw [map_sub] at this
    linarith
  obtain ⟨x2, hx2⟩ := hne2
  have hbdd : BddAbove (φ '' X1) := ⟨φ x2, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx x2 hx2⟩
  obtain ⟨η, hη, -⟩ := example_A_16_part1_coordinates φ
  refine ⟨η, fun h0 => hφ ?_, sSup (φ '' X1), fun x hx => ?_, fun x hx => ?_⟩
  · ext x
    simp [hη, h0]
  · rw [← hη]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  · rw [← hη]
    exact csSup_le (hne1.image φ) (by rintro _ ⟨y, hy, rfl⟩; exact hle y hy x hx)

/-- Helper for Fact A.20(1): `∑ xᵢ yᵢ` converges for `x ∈ ℓ∞`, `y ∈ ℓ¹`. -/
theorem dual_l1_summable (x : lp (fun _ : ℕ => ℝ) ∞) (y : lp (fun _ : ℕ => ℝ) 1) :
    Summable fun i => x i * y i := by
  have hy : Summable fun i => ‖y i‖ := by
    have := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simpa using this
  refine Summable.of_norm_bounded (hy.mul_left ‖x‖) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
    (norm_nonneg _)

/-- Helper for Fact A.20(1): `|∑ xᵢ yᵢ| ≤ ‖y‖₁ ‖x‖∞`. -/
theorem dual_l1_tsum_le (x : lp (fun _ : ℕ => ℝ) ∞) (y : lp (fun _ : ℕ => ℝ) 1) :
    ‖∑' i, x i * y i‖ ≤ ‖y‖ * ‖x‖ := by
  have hy : Summable fun i => ‖y i‖ := by
    have := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simpa using this
  have hyn : ‖y‖ = ∑' i, ‖y i‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp
  calc ‖∑' i, x i * y i‖ ≤ ∑' i, ‖x‖ * ‖y i‖ := by
        refine tsum_of_norm_bounded (hy.mul_left ‖x‖).hasSum fun i => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
          (norm_nonneg _)
    _ = ‖y‖ * ‖x‖ := by rw [tsum_mul_left, hyn, mul_comm]

/-- The functional on `ℓ∞` given by a summable sequence `y ∈ ℓ¹`: `x ↦ ∑ xᵢ yᵢ`. -/
noncomputable def dualPairingL1 (y : lp (fun _ : ℕ => ℝ) 1) :
    StrongDual ℝ (lp (fun _ : ℕ => ℝ) ∞) :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, x i * y i
      map_add' := fun x x' => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (dual_l1_summable x y).tsum_add (dual_l1_summable x' y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact tsum_mul_left }
    ‖y‖ (dual_l1_tsum_le · y)

/-- Helper for Fact A.20(1): the functional of `y ∈ ℓ¹` evaluated at the unit vector
`eᵢ` is `yᵢ`. -/
theorem dualPairingL1_single (y : lp (fun _ : ℕ => ℝ) 1) (i : ℕ) :
    dualPairingL1 y (lp.single ∞ i 1) = y i := by
  simp only [dualPairingL1, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    lp.single_apply]
  rw [tsum_eq_single i fun j hj => by simp [hj]]
  simp

/-- Acemoglu, Fact A.20(1), MS p. 1151 ("the dual of `ℓ∞` contains `ℓ¹`"): the map
`ℓ¹ → (ℓ∞)*` is injective. -/
theorem fact_A_20_part1_injective : Function.Injective dualPairingL1 := by
  intro y y' h
  ext i
  rw [← dualPairingL1_single y i, ← dualPairingL1_single y' i, h]

/-- Acemoglu, Fact A.20(1), MS p. 1151: the map `ℓ¹ → (ℓ∞)*` is bounded by `‖y‖₁`. -/
theorem fact_A_20_part1_norm_le (y : lp (fun _ : ℕ => ℝ) 1) : ‖dualPairingL1 y‖ ≤ ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

/-- Acemoglu, Fact A.20(1), MS p. 1151: the dual of `ℓ∞` is not `ℓ¹`; there is a
continuous linear functional on `ℓ∞` (vanishing on all unit vectors, positive at `(1,1,...)`)
which is not of the form `x ↦ ∑ xᵢ yᵢ` with `y ∈ ℓ¹`. -/
theorem fact_A_20_part1_not_surjective :
    ∃ φ : StrongDual ℝ (lp (fun _ : ℕ => ℝ) ∞), ∀ y, dualPairingL1 y ≠ φ := by
  set M := Submodule.span ℝ (range fun i : ℕ => lp.single ∞ i (1 : ℝ)) with hM
  have hMfin : M ≤ finiteSequences := by
    rw [hM, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, fun n hn => by simp [show n ≠ i by omega]⟩
  have hfar : ∀ z ∈ (M : Set (lp (fun _ : ℕ => ℝ) ∞)), 1 ≤ ‖linftyOne - z‖ := by
    intro z hz
    obtain ⟨N, hN⟩ := hMfin hz
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (linftyOne - z) N
    have hlN : linftyOne N = 1 := rfl
    simp only [lp.coeFn_sub, Pi.sub_apply, hlN, hN N le_rfl, sub_zero, norm_one] at this
    exact this
  have hdisj : Disjoint (Metric.ball linftyOne 1) (M : Set (lp (fun _ : ℕ => ℝ) ∞)) := by
    rw [Set.disjoint_left]
    intro z hz hzM
    rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hz
    linarith [hfar z hzM]
  obtain ⟨φ, u, hball, hMu⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball
    M.convex hdisj
  have hzero : ∀ z ∈ M, φ z = 0 := by
    intro z hz
    by_contra hne
    have := hMu (((u - 1) / φ z) • z) (M.smul_mem _ hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hu : u ≤ 0 := by simpa using hMu 0 M.zero_mem
  have h1 : φ linftyOne < u := hball _ (Metric.mem_ball_self one_pos)
  refine ⟨φ, fun y hy => ?_⟩
  have hy0 : y = 0 := by
    ext i
    have := hzero _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hy, dualPairingL1_single] at this
    simpa using this
  rw [hy0] at hy
  rw [← hy] at h1
  simp [dualPairingL1] at h1
  linarith

/-- The functional on `ℓᵖ` given by `y ∈ ℓ^q` (`1/p + 1/q = 1`): `x ↦ ∑ xᵢ yᵢ` (Hölder). -/
noncomputable def dualPairingHolder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.toReal.HolderConjugate q.toReal) (y : lp (fun _ : ℕ => ℝ) q) :
    StrongDual ℝ (lp (fun _ : ℕ => ℝ) p) :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, x i * y i
      map_add' := fun x x' => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        refine Summable.tsum_add ?_ ?_
        · exact Summable.of_norm (by simpa [norm_mul] using lp.summable_mul hpq x y)
        · exact Summable.of_norm (by simpa [norm_mul] using lp.summable_mul hpq x' y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact tsum_mul_left }
    ‖y‖ fun x => by
      have hs : Summable fun i => ‖x i * y i‖ := by
        simpa [norm_mul] using lp.summable_mul hpq x y
      calc ‖∑' i, x i * y i‖ ≤ ∑' i, ‖x i * y i‖ := norm_tsum_le_tsum_norm hs
        _ = ∑' i, ‖x i‖ * ‖y i‖ := by simp [norm_mul]
        _ ≤ ‖x‖ * ‖y‖ := lp.tsum_mul_le_mul_norm' hpq x y
        _ = ‖y‖ * ‖x‖ := mul_comm _ _

/-- Acemoglu, Example A.16(2) and Exercise A.30, MS pp. 1151, 1158 (easy half): for
conjugate exponents each `y ∈ ℓ^q` defines a functional on `ℓᵖ` of norm at most `‖y‖_q`. -/
theorem example_A_16_part2_norm_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.toReal.HolderConjugate q.toReal) (y : lp (fun _ : ℕ => ℝ) q) :
    ‖dualPairingHolder hpq y‖ ≤ ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

/-- Acemoglu, Example A.16(2), MS p. 1151 (easy half): the map `ℓ^q → (ℓᵖ)*` is
injective. -/
theorem example_A_16_part2_injective {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.toReal.HolderConjugate q.toReal) :
    Function.Injective (dualPairingHolder (p := p) hpq) := by
  have hsingle : ∀ (y : lp (fun _ : ℕ => ℝ) q) i,
      dualPairingHolder hpq y (lp.single p i 1) = y i := by
    intro y i
    simp only [dualPairingHolder, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      lp.single_apply]
    rw [tsum_eq_single i fun j hj => by simp [hj]]
    simp
  intro y y' h
  ext i
  rw [← hsingle y i, ← hsingle y' i, h]

/-- Non-vacuity for Example A.16(2): `p = q = 2` are conjugate exponents. -/
theorem example_A_16_part2_instance :
    (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa using Real.HolderConjugate.two_two

end Acemoglu.RealAnalysis

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu Appendix A.10: the saddle point theorem and (A.10)

Book items (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 1153–1155, 1159), for
problem (A.5) `sup f(x)` over `x ∈ X` subject to `g(x) ≤ 0`:

* Lagrangian: `constrainedLagrangian`. Convexity of the feasible set: `constrained_feasible_convex`.
  Slater vs interior points: `slater_interior_of_continuous`, `slater_iff_interior_printed_false`.
* Theorem A.27 (false as printed for quasi-concave `f`): `theorem_A_27_part1` (concave `f`,
  convex `g`, Slater; (A.6)–(A.9)), `theorem_A_27_part2`, `theorem_A_27_printed_false`.
* (A.10): `equation_A_10_of_saddle`; sufficiency (needs concavity and complementary slackness):
  `equation_A_10_sufficient`, `equation_A_10_sufficiency_printed_false_quasiconcave`,
  `equation_A_10_sufficiency_printed_false_concave`.
* Exercise A.33: `exercise_A_33`. Exercise A.34: `exercise_A_34_unique_solution`,
  `exercise_A_34_not_slater`, `exercise_A_34_no_saddle_multiplier`,
  `exercise_A_34_no_A10_multiplier`.
-/

namespace Acemoglu.RealAnalysis

open Filter Set Topology

/-- Acemoglu, MS p. 1153: the Lagrangian `L(x, λ) = f(x) - λ · g(x)` of problem (A.5). -/
def constrainedLagrangian {E : Type*} {N : ℕ} (f : E → ℝ) (g : Fin N → E → ℝ) (x : E)
    (lam : Fin N → ℝ) : ℝ :=
  f x - ∑ j, lam j * g j x

/-- Helper: `K + c s < u` cannot hold for all `s > 0` when `c > 0`. -/
theorem saddle_false_of_forall_pos {K c u : ℝ} (hc : 0 < c) (h : ∀ s > 0, K + c * s < u) :
    False := by
  have hs : 0 < (|u - K| + 1) / c := div_pos (by positivity) hc
  have := h _ hs
  rw [mul_div_cancel₀ _ hc.ne'] at this
  linarith [le_abs_self (u - K)]

/-- Helper: if `A + s c < B` for all `s > 0` then `A ≤ B`. -/
theorem saddle_le_of_forall_pos {A c B : ℝ} (h : ∀ s > 0, A + s * c < B) : A ≤ B := by
  by_contra hAB
  push Not at hAB
  have hd : 0 < A - B := by linarith
  set s := (A - B) / (2 * (|c| + 1)) with hs
  have hspos : 0 < s := div_pos hd (by positivity)
  have h1 := h s hspos
  have h2 : -(s * |c|) ≤ s * c := by
    have := neg_abs_le c
    nlinarith
  have h3 : s * |c| < (A - B) / 2 := by
    rw [hs, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  linarith

/-- Helper: a continuous linear functional on `ℝ × ℝ^N` is `(a, b) ↦ ρ a + λ · b`. -/
theorem saddle_dual_decomp {N : ℕ} (φ : StrongDual ℝ (ℝ × (Fin N → ℝ))) (p : ℝ × (Fin N → ℝ)) :
    φ p = φ (1, 0) * p.1 + ∑ j, φ (0, Pi.single j 1) * p.2 j := by
  have hp : p = p.1 • ((1 : ℝ), (0 : Fin N → ℝ)) + ∑ j, p.2 j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_sum]
  simp_rw [map_smul, smul_eq_mul, mul_comm (p.2 _)]
  ring

/-- Acemoglu, Theorem A.27(1) (saddle point), MS p. 1153, corrected: with `f` concave
(not merely quasi-concave) on a convex `X`, each `g_j` convex and Slater's condition, a solution
`x*` of (A.5) has `λ* ≥ 0` satisfying the saddle-point inequalities (A.6) and complementary
slackness (A.7). Proof as in the text (A.8)–(A.9), separating `Y¹` (open) from `Y²` with
`geometric_hahn_banach_open`. -/
theorem theorem_A_27_part1 {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} {X : Set E}
    {f : E → ℝ} {g : Fin N → E → ℝ} (hf : ConcaveOn ℝ X f) (hg : ∀ j, ConvexOn ℝ X (g j))
    (hslater : ∃ x0 ∈ X, ∀ j, g j x0 < 0) {xs : E} (hxs : xs ∈ X) (hgxs : ∀ j, g j xs ≤ 0)
    (hsol : ∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs) :
    ∃ lam : Fin N → ℝ, (∀ j, 0 ≤ lam j) ∧
      (∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam) ∧
      (∀ mu : Fin N → ℝ, (∀ j, 0 ≤ mu j) →
        constrainedLagrangian f g xs lam ≤ constrainedLagrangian f g xs mu) ∧
      ∑ j, lam j * g j xs = 0 := by
  set Y1 : Set (ℝ × (Fin N → ℝ)) := {p | f xs < p.1 ∧ ∀ j, p.2 j < 0} with hY1
  set Y2 : Set (ℝ × (Fin N → ℝ)) := {p | ∃ x ∈ X, p.1 ≤ f x ∧ ∀ j, g j x ≤ p.2 j} with hY2
  have hY1conv : Convex ℝ Y1 := by
    rw [convex_iff_forall_pos]
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    refine ⟨?_, fun j => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hfx : f xs = a * f xs + b * f xs := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_pos ha (sub_pos.2 hp1), mul_pos hb (sub_pos.2 hq1)]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_pos ha (neg_pos.2 (hp2 j)), mul_pos hb (neg_pos.2 (hq2 j))]
  have hY1open : IsOpen Y1 := by
    have : Y1 = {p : ℝ × (Fin N → ℝ) | f xs < p.1} ∩ ⋂ j, {p | p.2 j < 0} := by
      ext p
      simp [hY1]
    rw [this]
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).comp continuous_snd) continuous_const)
  have hY2conv : Convex ℝ Y2 := by
    rintro p ⟨x, hx, hp1, hp2⟩ q ⟨y, hy, hq1, hq2⟩ a b ha hb hab
    refine ⟨a • x + b • y, hf.1 hx hy ha hb hab, ?_, fun j => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have := hf.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hg j).2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hp2 j, hq2 j]
  have hdisj : Disjoint Y1 Y2 := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, hp2⟩ ⟨x, hx, hpx, hgx⟩
    have := hsol x hx fun j => ((hgx j).trans (hp2 j).le)
    linarith
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_open hY1conv hY1open hY2conv hdisj
  set α := φ (1, 0) with hα
  set β : Fin N → ℝ := fun j => φ (0, Pi.single j 1) with hβ
  have hφ : ∀ p, φ p = α * p.1 + ∑ j, β j * p.2 j := saddle_dual_decomp φ
  have hmemY2 : ∀ x ∈ X, ((f x, fun j => g j x) : ℝ × (Fin N → ℝ)) ∈ Y2 :=
    fun x hx => ⟨x, hx, le_rfl, fun _ => le_rfl⟩
  -- the separating functional on `Y2`
  have hY2u : ∀ x ∈ X, u ≤ α * f x + ∑ j, β j * g j x := by
    intro x hx
    have := h2 _ (hmemY2 x hx)
    rwa [hφ] at this
  have hαle : α ≤ 0 := by
    by_contra hpos
    push Not at hpos
    refine saddle_false_of_forall_pos hpos (K := α * f xs - ∑ j, β j) (u := u) fun s hs => ?_
    have hmem : ((f xs + s, fun _ => -1) : ℝ × (Fin N → ℝ)) ∈ Y1 :=
      ⟨by linarith, fun _ => by norm_num⟩
    have := h1 _ hmem
    rw [hφ] at this
    simp only [mul_neg, mul_one, Finset.sum_neg_distrib] at this
    linarith
  have hβnn : ∀ j, 0 ≤ β j := by
    intro j
    by_contra hneg
    push Not at hneg
    refine saddle_false_of_forall_pos (neg_pos.2 hneg)
      (K := α * (f xs + 1) - ∑ i, β i) (u := u) fun s hs => ?_
    have hmem : ((f xs + 1, fun i => -1 - s * (Pi.single j (1 : ℝ) : Fin N → ℝ) i) :
        ℝ × (Fin N → ℝ)) ∈ Y1 := by
      refine ⟨by linarith, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp; linarith
      · simp [hij]
    have := h1 _ hmem
    rw [hφ] at this
    simp only [mul_sub, mul_neg, mul_one, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at this
    have hsum : ∑ i, β i * (s * (Pi.single j (1 : ℝ) : Fin N → ℝ) i) = s * β j := by
      simp [Pi.single_apply, mul_comm]
    rw [hsum] at this
    linarith
  -- the key inequality (A.9)
  have hkey : ∀ x ∈ X, α * f xs ≤ α * f x + ∑ j, β j * g j x := by
    intro x hx
    refine saddle_le_of_forall_pos (c := α - ∑ j, β j) fun s hs => ?_
    have hmem : ((f xs + s, fun _ => -s) : ℝ × (Fin N → ℝ)) ∈ Y1 :=
      ⟨by linarith, fun _ => by linarith⟩
    have := h1 _ hmem
    rw [hφ] at this
    have hsum : ∑ j, β j * -s = -(s * ∑ j, β j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at this
    linarith [hY2u x hx]
  have hαlt : α < 0 := by
    refine lt_of_le_of_ne hαle fun hα0 => ?_
    obtain ⟨x0, hx0, hgx0⟩ := hslater
    by_cases hβ0 : ∀ j, β j = 0
    · have hu1 := h1 ((f xs + 1, fun _ => -1) : ℝ × (Fin N → ℝ))
        ⟨by linarith, fun _ => by norm_num⟩
      have hu2 := hY2u xs hxs
      rw [hφ] at hu1
      simp [hβ0, hα0] at hu1 hu2
      linarith
    · push Not at hβ0
      obtain ⟨j0, hj0⟩ := hβ0
      have hlt : ∑ j, β j * g j x0 < ∑ _j : Fin N, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hβnn j) (hgx0 j).le)
          ⟨j0, Finset.mem_univ _, mul_neg_of_pos_of_neg (lt_of_le_of_ne (hβnn j0)
            (Ne.symm hj0)) (hgx0 j0)⟩
      have := hkey x0 hx0
      rw [hα0] at this
      simp at hlt this
      linarith
  set lam : Fin N → ℝ := fun j => β j / (-α) with hlam
  have hlamnn : ∀ j, 0 ≤ lam j := fun j => div_nonneg (hβnn j) (by linarith)
  have hlsum : ∀ x, (-α) * ∑ j, lam j * g j x = ∑ j, β j * g j x := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hαne : α ≠ 0 := hαlt.ne
    simp only [hlam]
    field_simp
  have hmaxL : ∀ x ∈ X, f x - ∑ j, lam j * g j x ≤ f xs := by
    intro x hx
    have h := hkey x hx
    have h' := hlsum x
    nlinarith
  have hcs : ∑ j, lam j * g j xs = 0 := by
    have hle : ∑ j, lam j * g j xs ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlamnn j) (hgxs j)
    have hge := hmaxL xs hxs
    linarith
  refine ⟨lam, hlamnn, fun x hx => ?_, fun mu hmu => ?_, hcs⟩
  · simp only [constrainedLagrangian, hcs, sub_zero]
    exact hmaxL x hx
  · simp only [constrainedLagrangian, hcs, sub_zero]
    have : ∑ j, mu j * g j xs ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hmu j) (hgxs j)
    linarith

/-- Acemoglu, Theorem A.27(2), MS p. 1153: a feasible saddle point `(x*, λ*)` with
`λ* ≥ 0` solves (A.5) and satisfies complementary slackness (no convexity needed). -/
theorem theorem_A_27_part2 {E : Type*} {N : ℕ} {X : Set E} {f : E → ℝ} {g : Fin N → E → ℝ}
    {xs : E} {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hgxs : ∀ j, g j xs ≤ 0)
    (hs1 : ∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam)
    (hs2 : ∀ mu : Fin N → ℝ, (∀ j, 0 ≤ mu j) →
      constrainedLagrangian f g xs lam ≤ constrainedLagrangian f g xs mu) :
    (∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs) ∧ ∑ j, lam j * g j xs = 0 := by
  have hle : ∑ j, lam j * g j xs ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam j) (hgxs j)
  have hge : 0 ≤ ∑ j, lam j * g j xs := by
    have := hs2 0 fun _ => le_rfl
    simp only [constrainedLagrangian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      sub_zero] at this
    linarith
  have hcs : ∑ j, lam j * g j xs = 0 := le_antisymm hle hge
  refine ⟨fun x hx hgx => ?_, hcs⟩
  have h1 := hs1 x hx
  have h2 : ∑ j, lam j * g j x ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam j) (hgx j)
  simp only [constrainedLagrangian, hcs, sub_zero] at h1
  linarith

/-- Acemoglu, Theorem A.27(1), MS p. 1153, as printed (quasi-concave `f`) is false:
`max x³` subject to `x - 1 ≤ 0` on `ℝ` has the solution `x* = 1` and satisfies Slater, but
`x³ - λ(x - 1)` is unbounded above for every `λ ≥ 0`. -/
theorem theorem_A_27_printed_false :
    ¬ ∀ (X : Set ℝ) (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ), Convex ℝ X → QuasiconcaveOn ℝ X f →
      (∀ j, ConvexOn ℝ X (g j)) → (∃ x0 ∈ X, ∀ j, g j x0 < 0) →
      ∀ xs ∈ X, (∀ j, g j xs ≤ 0) → (∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs) →
      ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧
        ∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam := by
  intro H
  have hmono : Monotone fun x : ℝ => x ^ 3 := (Odd.strictMono_pow (by decide)).monotone
  obtain ⟨lam, hlam, hsad⟩ := H univ (fun x => x ^ 3) (fun _ x => x - 1) convex_univ
    hmono.quasiconcaveOn (fun _ => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]; nlinarith⟩) ⟨0, mem_univ _, fun _ => by norm_num⟩ 1 (mem_univ _)
    (fun _ => by norm_num)
    (fun x _ hx => by
      have := hx 0
      have h1 : x ≤ 1 := by linarith
      nlinarith [hmono h1])
  have h := hsad (lam 0 + 2) (mem_univ _)
  have hl := hlam 0
  simp only [constrainedLagrangian, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h
  nlinarith [sq_nonneg (lam 0)]

/-- Helper: a concave function lies below its tangent plane at a point of
differentiability. -/
theorem saddle_concaveOn_le_add_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {φ : E → ℝ} {φ' : StrongDual ℝ E} {xs x : E} (hφ : ConcaveOn ℝ X φ)
    (hxs : xs ∈ X) (hx : x ∈ X) (hd : HasFDerivAt φ φ' xs) : φ x ≤ φ xs + φ' (x - xs) := by
  have hline : HasDerivAt (fun t : ℝ => xs + t • (x - xs)) (x - xs) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (x - xs)).const_add xs
    simpa only [one_smul, id] using this
  have hu : HasDerivAt (fun t : ℝ => φ (xs + t • (x - xs))) (φ' (x - xs)) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have ht := hu.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      φ x - φ xs ≤ t⁻¹ • (φ (xs + (0 + t) • (x - xs)) - φ (xs + (0 : ℝ) • (x - xs))) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
    have hpt : xs + t • (x - xs) = (1 - t) • xs + t • x := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hc := hφ.2 hxs hx (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hpt]
    simp only [smul_eq_mul] at hc
    rw [le_inv_mul_iff₀ ht0]
    nlinarith
  have := ge_of_tendsto ht hev
  linarith

/-- Helper: a convex function lies above its tangent plane at a point of
differentiability. -/
theorem saddle_convexOn_add_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {φ : E → ℝ} {φ' : StrongDual ℝ E} {xs x : E} (hφ : ConvexOn ℝ X φ)
    (hxs : xs ∈ X) (hx : x ∈ X) (hd : HasFDerivAt φ φ' xs) : φ xs + φ' (x - xs) ≤ φ x := by
  have := saddle_concaveOn_le_add_fderiv hφ.neg hxs hx hd.neg
  simp only [Pi.neg_apply, neg_apply] at this
  linarith

/-- Acemoglu, equation (A.10), MS p. 1155: if `x* ∈ Int X` and (A.6) holds then
`Df(x*) = λ* · Dg(x*)`. -/
theorem equation_A_10_of_saddle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {X : Set E} {f : E → ℝ} {g : Fin N → E → ℝ} {f' : StrongDual ℝ E}
    {g' : Fin N → StrongDual ℝ E} {xs : E} {lam : Fin N → ℝ} (hint : xs ∈ interior X)
    (hf : HasFDerivAt f f' xs) (hg : ∀ j, HasFDerivAt (g j) (g' j) xs)
    (hs1 : ∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam) :
    f' = ∑ j, lam j • g' j := by
  have hmax : IsLocalMax (fun x => constrainedLagrangian f g x lam) xs := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with x hx using hs1 x hx
  have hL : HasFDerivAt (fun x => constrainedLagrangian f g x lam)
      (f' - ∑ j, lam j • g' j) xs :=
    hf.sub (HasFDerivAt.fun_sum fun j _ => (hg j).const_mul (lam j))
  exact sub_eq_zero.1 (hmax.hasFDerivAt_eq_zero hL)

/-- Acemoglu, MS p. 1155 (sufficiency of (A.10)), corrected: for concave `f`, convex `g_j`,
`λ ≥ 0`, (A.10) and complementary slackness `λ · g(x*) = 0` (the text omits it), `x*`
solves (A.5). -/
theorem equation_A_10_sufficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {X : Set E} {f : E → ℝ} {g : Fin N → E → ℝ} {f' : StrongDual ℝ E}
    {g' : Fin N → StrongDual ℝ E} {xs : E} {lam : Fin N → ℝ} (hf : ConcaveOn ℝ X f)
    (hg : ∀ j, ConvexOn ℝ X (g j)) (hxs : xs ∈ X) (hdf : HasFDerivAt f f' xs)
    (hdg : ∀ j, HasFDerivAt (g j) (g' j) xs) (hlam : ∀ j, 0 ≤ lam j)
    (hA10 : f' = ∑ j, lam j • g' j) (hcs : ∑ j, lam j * g j xs = 0) :
    ∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs := by
  intro x hx hgx
  have h1 := saddle_concaveOn_le_add_fderiv hf hxs hx hdf
  have h2 : f' (x - xs) ≤ ∑ j, lam j * g j x - ∑ j, lam j * g j xs := by
    rw [hA10, ← Finset.sum_sub_distrib]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have := saddle_convexOn_add_fderiv_le (hg j) hxs hx (hdg j)
    nlinarith [hlam j]
  have h3 : ∑ j, lam j * g j x ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam j) (hgx j)
  linarith

/-- Acemoglu, MS p. 1155: "(A.10) with `g(x*) ≤ 0` is sufficient" is false for
quasi-concave `f`: `max x³` s.t. `x - 1 ≤ 0` at `x = 0` with `λ = 0`. -/
theorem equation_A_10_sufficiency_printed_false_quasiconcave :
    ¬ ∀ (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (f' : StrongDual ℝ ℝ) (g' : Fin 1 → StrongDual ℝ ℝ)
      (xs : ℝ) (lam : Fin 1 → ℝ), QuasiconcaveOn ℝ univ f → (∀ j, ConvexOn ℝ univ (g j)) →
      HasFDerivAt f f' xs → (∀ j, HasFDerivAt (g j) (g' j) xs) → (∀ j, 0 ≤ lam j) →
      f' = ∑ j, lam j • g' j → (∀ j, g j xs ≤ 0) → ∀ x, (∀ j, g j x ≤ 0) → f x ≤ f xs := by
  intro H
  have hmono : Monotone fun x : ℝ => x ^ 3 := (Odd.strictMono_pow (by decide)).monotone
  have hdf : HasFDerivAt (fun x : ℝ => x ^ 3) (0 : StrongDual ℝ ℝ) 0 := by
    have := (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt
    simpa using this
  have hdg : HasFDerivAt (fun x : ℝ => x - 1) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).sub_const 1
  have := H (fun x => x ^ 3) (fun _ x => x - 1) 0 (fun _ => ContinuousLinearMap.id ℝ ℝ) 0 0
    hmono.quasiconcaveOn (fun _ => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]; nlinarith⟩) hdf (fun _ => hdg) (fun _ => le_rfl) (by simp)
    (fun _ => by norm_num) 1 (fun _ => by norm_num)
  norm_num at this

/-- Acemoglu, MS p. 1155: "(A.10) with `g(x*) ≤ 0` is sufficient" is false even for
concave `f` without complementary slackness: `max -(x-2)²` s.t. `x - 1 ≤ 0` at `x = 0`, `λ = 4`. -/
theorem equation_A_10_sufficiency_printed_false_concave :
    ¬ ∀ (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (f' : StrongDual ℝ ℝ) (g' : Fin 1 → StrongDual ℝ ℝ)
      (xs : ℝ) (lam : Fin 1 → ℝ), ConcaveOn ℝ univ f → (∀ j, ConvexOn ℝ univ (g j)) →
      HasFDerivAt f f' xs → (∀ j, HasFDerivAt (g j) (g' j) xs) → (∀ j, 0 ≤ lam j) →
      f' = ∑ j, lam j • g' j → (∀ j, g j xs ≤ 0) → ∀ x, (∀ j, g j x ≤ 0) → f x ≤ f xs := by
  intro H
  have hconc : ConcaveOn ℝ univ fun x : ℝ => -(x - 2) ^ 2 :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      simp only [smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
  have hdf : HasFDerivAt (fun x : ℝ => -(x - 2) ^ 2) ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
    have h2 : HasDerivAt (fun x : ℝ => -(x - 2) ^ 2) 4 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).sub_const 2).pow 2).neg using 1
      · ext x
        simp
      · norm_num
    convert h2.hasFDerivAt using 1
    ext
    simp
  have hdg : HasFDerivAt (fun x : ℝ => x - 1) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).sub_const 1
  have := H (fun x => -(x - 2) ^ 2) (fun _ x => x - 1) ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) 0 (fun _ => 4) hconc
    (fun _ => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]; nlinarith⟩) hdf (fun _ => hdg) (fun _ => by norm_num) (by simp)
    (fun _ => by norm_num) 1 (fun _ => by norm_num)
  norm_num at this

/-- Acemoglu, MS p. 1153: if each `g_j` is convex the feasible set
`G = {x ∈ X : g(x) ≤ 0}` is convex. -/
theorem constrained_feasible_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    {X : Set E} {g : Fin N → E → ℝ} (hX : Convex ℝ X) (hg : ∀ j, ConvexOn ℝ X (g j)) :
    Convex ℝ {x | x ∈ X ∧ ∀ j, g j x ≤ 0} := by
  rintro x ⟨hx, hgx⟩ y ⟨hy, hgy⟩ a b ha hb hab
  refine ⟨hX hx hy ha hb hab, fun j => ?_⟩
  have := (hg j).2 hx hy ha hb hab
  simp only [smul_eq_mul] at this
  nlinarith [hgx j, hgy j]

/-- Acemoglu, Exercise A.33, MS p. 1159: `g(x) = x³` is not convex but `{x : g x ≤ 0}` is
convex. -/
theorem exercise_A_33 :
    ¬ ConvexOn ℝ univ (fun x : ℝ => x ^ 3) ∧ Convex ℝ {x : ℝ | x ^ 3 ≤ 0} := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at this
  · have : {x : ℝ | x ^ 3 ≤ 0} = Iic 0 := by
      ext x
      change x ^ 3 ≤ 0 ↔ x ≤ 0
      constructor
      · intro hx
        by_contra hpos
        push Not at hpos
        have : 0 < x ^ 3 := by positivity
        linarith
      · intro hx
        have : 0 ≤ (-x) ^ 3 := by have : 0 ≤ -x := by linarith
                                  positivity
        nlinarith
    rw [this]
    exact convex_Iic 0

/-- Acemoglu, MS p. 1153: for continuous `g`, Slater's condition gives `G` an interior
point. -/
theorem slater_interior_of_continuous {E : Type*} [TopologicalSpace E] {N : ℕ}
    {g : Fin N → E → ℝ} (hg : ∀ j, Continuous (g j)) (hslater : ∃ x0, ∀ j, g j x0 < 0) :
    (interior {x | ∀ j, g j x ≤ 0}).Nonempty := by
  obtain ⟨x0, hx0⟩ := hslater
  have hopen : IsOpen {x | ∀ j, g j x < 0} := by
    have : {x | ∀ j, g j x < 0} = ⋂ j, {x | g j x < 0} := by
      ext
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hg j) continuous_const
  have hsub : {x | ∀ j, g j x < 0} ⊆ {x | ∀ j, g j x ≤ 0} := fun x hx j => (hx j).le
  exact ⟨x0, interior_mono hsub (by rw [hopen.interior_eq]; exact hx0)⟩

/-- Acemoglu, MS p. 1153: Slater's condition is not equivalent to `G` having an
interior point (`g ≡ 0`: `G = ℝ`, but no `x` has `g x < 0`). -/
theorem slater_iff_interior_printed_false :
    ¬ ∀ g : Fin 1 → ℝ → ℝ, (∀ j, ConvexOn ℝ univ (g j)) →
      ((∃ x0, ∀ j, g j x0 < 0) ↔ (interior {x | ∀ j, g j x ≤ 0}).Nonempty) := by
  intro H
  have h := (H (fun _ _ => 0) fun _ => convexOn_const 0 convex_univ).2 (by simp)
  obtain ⟨x0, hx0⟩ := h
  exact lt_irrefl _ (hx0 0)

/-- Acemoglu, Exercise A.34, MS p. 1159: `x² ≤ 0` only at `x = 0`, so `x* = 0` is the
unique solution of `max x` s.t. `x² ≤ 0`. -/
theorem exercise_A_34_unique_solution (x : ℝ) : x ^ 2 ≤ 0 ↔ x = 0 := by
  constructor
  · intro hx
    nlinarith [sq_nonneg x]
  · rintro rfl
    norm_num

/-- Acemoglu, Exercise A.34, MS p. 1159: Slater's condition fails. -/
theorem exercise_A_34_not_slater : ¬ ∃ x : ℝ, x ^ 2 < 0 := by
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

/-- Acemoglu, Exercise A.34, MS p. 1159: no `λ ≥ 0` satisfies the saddle-point
inequality (A.6) at `x* = 0`. -/
theorem exercise_A_34_no_saddle_multiplier :
    ¬ ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ ∀ x : ℝ,
      constrainedLagrangian (fun x => x) (fun _ x => x ^ 2) x lam ≤
        constrainedLagrangian (fun x => x) (fun _ x => x ^ 2) 0 lam := by
  rintro ⟨lam, hlam, h⟩
  have hl := hlam 0
  have hx := h (1 / (lam 0 + 1))
  simp only [constrainedLagrangian, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hx
  have hpos : 0 < lam 0 + 1 := by linarith
  field_simp at hx
  nlinarith

/-- Acemoglu, Exercise A.34, MS p. 1159: no `λ` satisfies (A.10), `1 = λ · 2x*`, at
`x* = 0`. -/
theorem exercise_A_34_no_A10_multiplier : ¬ ∃ lam : ℝ, (1 : ℝ) = lam * (2 * 0) := by
  rintro ⟨lam, h⟩
  norm_num at h

end Acemoglu.RealAnalysis

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu Appendix A.10: the Kuhn–Tucker theorem

Book items (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 1155–1156, 1159):

* Theorem A.28 (Kuhn–Tucker under linear independence of the active constraint gradients),
  including the sign `λ ≥ 0` that the text's proof sketch does not establish, and (A.11):
  `kuhnTucker_of_eventually` (local maximum), `theorem_A_28` (book form), non-vacuity
  `theorem_A_28_instance`. Differentiability must be strict (e.g. `C¹`):
  `theorem_A_28_differentiable_false` with `kktKinkConstraint`.
* Exercise A.35 (failure of the constraint qualification): `exercise_A_35_unique_solution`,
  `exercise_A_35_hasStrictFDerivAt_g`, `exercise_A_35_no_multiplier`, `exercise_A_35_not_licq`.
-/

namespace Acemoglu.RealAnalysis

open Filter Set Topology

/-- Helper for Theorem A.28: finitely many linearly independent functionals map onto
`ℝ^ι` (full row rank). -/
theorem kkt_pi_range_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] (ℓ : ι → StrongDual ℝ E)
    (hℓ : LinearIndependent ℝ ℓ) : (ContinuousLinearMap.pi ℓ).range = ⊤ := by
  classical
  cases nonempty_fintype ι
  by_contra hne
  obtain ⟨Λ, hΛ0, hΛ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hΛ0
  have hsum : ∑ i, Λ (fun j => if i = j then 1 else 0) • ℓ i = 0 := by
    ext x
    have hx : Λ (ContinuousLinearMap.pi ℓ x) = 0 := hΛ ⟨x, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ] at hx
    simpa [mul_comm] using hx
  have hc := Fintype.linearIndependent_iff.1 hℓ _ hsum
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [hc]

/-- Helper for Theorem A.28: a function with a one-sided maximum at `0` on `[0, ∞)`
has nonpositive derivative there. -/
theorem kkt_deriv_nonpos_of_right_max {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d 0)
    (hmax : ∀ᶠ t in 𝓝 0, 0 ≤ t → u t ≤ u 0) : d ≤ 0 := by
  have hloc : IsLocalMaxOn u (Ici 0) 0 := by
    change ∀ᶠ t in 𝓝[Ici 0] 0, u t ≤ u 0
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with t ht hts using ht hts
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_Icc (by norm_num)]
    exact Icc_subset_Ici_self
  have := hloc.hasFDerivWithinAt_nonpos hu.hasFDerivAt.hasFDerivWithinAt h1
  simpa using this

/-- Acemoglu, Theorem A.28 (Kuhn–Tucker), MS p. 1155, local form: at a local maximum
of `f` subject to `g ≤ 0`, `h = 0`, with all functions strictly differentiable at `x*` and the
active inequality and equality gradients linearly independent, there are `λ ≥ 0` and `μ` with
(A.11) and complementary slackness. Multipliers from Mathlib's Lagrange theorem on the active
constraints; `λ ≥ 0` (missing from the text's proof sketch) from a curve, built with the implicit
function theorem, along which one active constraint decreases and the others stay at zero. -/
theorem kuhnTucker_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N M : ℕ} {f : E → ℝ} {g : Fin N → E → ℝ} {h : Fin M → E → ℝ}
    {f' : StrongDual ℝ E} {g' : Fin N → StrongDual ℝ E} {h' : Fin M → StrongDual ℝ E} {xs : E}
    (hf : HasStrictFDerivAt f f' xs) (hg : ∀ j, HasStrictFDerivAt (g j) (g' j) xs)
    (hh : ∀ k, HasStrictFDerivAt (h k) (h' k) xs)
    (hgx : ∀ j, g j xs ≤ 0) (hhx : ∀ k, h k xs = 0)
    (hmax : ∀ᶠ y in 𝓝 xs, (∀ j, g j y ≤ 0) → (∀ k, h k y = 0) → f y ≤ f xs)
    (hLI : LinearIndependent ℝ (Sum.elim (fun j : {j // g j xs = 0} => g' j.1) h')) :
    ∃ (lam : Fin N → ℝ) (mu : Fin M → ℝ), (∀ j, 0 ≤ lam j) ∧
      f' - ∑ j, lam j • g' j - ∑ k, mu k • h' k = 0 ∧ ∑ j, lam j * g j xs = 0 := by
  classical
  set A := {j // g j xs = 0}
  let Hb : A ⊕ Fin M → E → ℝ := Sum.elim (fun a => g a.1) h
  let Hb' : A ⊕ Fin M → StrongDual ℝ E := Sum.elim (fun a => g' a.1) h'
  have hHb : ∀ i, HasStrictFDerivAt (Hb i) (Hb' i) xs := by
    rintro (a | k)
    exacts [hg a.1, hh k]
  have hHb0 : ∀ i, Hb i xs = 0 := by
    rintro (a | k)
    exacts [a.2, hhx k]
  have hinact : ∀ᶠ y in 𝓝 xs, ∀ j, g j xs ≠ 0 → g j y < 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : g j xs = 0
    · exact Eventually.of_forall (fun _ hj' => absurd hj hj')
    · have hlt : g j xs < 0 := lt_of_le_of_ne (hgx j) hj
      filter_upwards [(hg j).continuousAt.eventually_lt continuousAt_const hlt] with y hy
      exact fun _ => hy
  have hfeas : ∀ y, (∀ j, g j xs ≠ 0 → g j y < 0) → (∀ a : A, g a.1 y ≤ 0) →
      ∀ j, g j y ≤ 0 := by
    intro y hin ha j
    by_cases hj : g j xs = 0
    · exact ha ⟨j, hj⟩
    · exact (hin j hj).le
  -- equality-constrained local maximum on the level set of the active constraints
  have hextr : IsLocalExtrOn f {y | ∀ i, Hb i y = Hb i xs} xs := by
    refine Or.inr ?_
    change ∀ᶠ y in 𝓝[{y | ∀ i, Hb i y = Hb i xs}] xs, f y ≤ f xs
    filter_upwards [nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hinact, self_mem_nhdsWithin]
      with y h1 h2 h3
    refine h1 (hfeas y h2 fun a => ?_) fun k => ?_
    · have := h3 (Sum.inl a)
      simp only [Hb, Sum.elim_inl] at this
      rw [this, a.2]
    · have := h3 (Sum.inr k)
      simp only [Hb, Sum.elim_inr] at this
      rw [this, hhx k]
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hHb hf
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    have h2 : ∑ i, Λ i • Hb' i = 0 := by simpa [h0] using hsum
    have hΛ := Fintype.linearIndependent_iff.1 hLI Λ h2
    exact Prod.ext (funext hΛ) h0
  set mb : A ⊕ Fin M → ℝ := fun i => -Λ i / Λ₀ with hmb
  have hrep : ∀ x, f' x = ∑ i, mb i * Hb' i x := by
    intro x
    have hx := congrArg (fun φ : StrongDual ℝ E => φ x) hsum
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at hx
    have hmul : Λ₀ * ∑ i, mb i * Hb' i x = -∑ i, Λ i * Hb' i x := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hmb]
      field_simp
    apply mul_left_cancel₀ hΛ₀
    linarith
  -- the sign of the multipliers of the active inequality constraints
  have hL : (ContinuousLinearMap.pi Hb').range = ⊤ := kkt_pi_range_eq_top Hb' hLI
  have hH : HasStrictFDerivAt (fun y i => Hb i y) (ContinuousLinearMap.pi Hb') xs :=
    hasStrictFDerivAt_pi.2 hHb
  have hsign : ∀ a : A, 0 ≤ mb (Sum.inl a) := by
    intro a
    let φd := HasStrictFDerivAt.implicitFunctionDataOfComplemented _ _ hH hL
      (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _)
    have hΦ := φd.hasStrictFDerivAt
    set e := φd.leftDeriv.equivProdOfSurjectiveOfIsCompl φd.rightDeriv φd.range_leftDeriv
      φd.range_rightDeriv φd.isCompl_ker with he
    set ψ := hΦ.localInverse _ _ _ with hψ
    set p0 := φd.prodFun xs with hp0
    set w : (A ⊕ Fin M → ℝ) × (ContinuousLinearMap.pi Hb').ker :=
      (-(Pi.single (Sum.inl a) 1), 0) with hw
    set γ : ℝ → E := fun t => ψ (p0 + t • w) with hγ
    have hγ0 : γ 0 = xs := by
      change ψ (p0 + (0 : ℝ) • w) = xs
      rw [zero_smul, add_zero]
      exact hΦ.localInverse_apply_image
    have hlin : HasDerivAt (fun t : ℝ => p0 + t • w) w 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p0
      simpa only [one_smul, id] using this
    have hγd : HasDerivAt γ (e.symm w) 0 :=
      hΦ.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin
        (by rw [zero_smul, add_zero]; rfl)
    have hcont : Tendsto (fun t : ℝ => p0 + t • w) (𝓝 0) (𝓝 p0) := by
      have := hlin.continuousAt.tendsto
      rwa [zero_smul, add_zero] at this
    have hright : ∀ᶠ t in 𝓝 (0 : ℝ), φd.prodFun (γ t) = p0 + t • w :=
      hcont.eventually hΦ.eventually_right_inverse
    have hγx : Tendsto γ (𝓝 0) (𝓝 xs) := by
      simpa [hγ0] using hγd.continuousAt.tendsto
    have hu : HasDerivAt (fun t => f (γ t)) (f' (e.symm w)) 0 :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd hγ0.symm
    have hmax' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → f (γ t) ≤ f (γ 0) := by
      filter_upwards [hright, hγx.eventually hmax, hγx.eventually hinact] with t ht h1 h2 ht0
      have hHt : ∀ i, Hb i (γ t) = Hb i xs + t * w.1 i := by
        intro i
        have := congrArg (fun q => q.1 i) ht
        rw [Prod.fst_add, Prod.smul_fst] at this
        simpa [φd, hp0, ImplicitFunctionData.prodFun] using this
      rw [hγ0]
      refine h1 (hfeas _ h2 fun b => ?_) fun k => ?_
      · have := hHt (Sum.inl b)
        simp only [Hb, Sum.elim_inl, hw] at this
        rw [this, b.2]
        by_cases hb : b = a
        · subst hb; simp [ht0]
        · simp [hb]
      · have := hHt (Sum.inr k)
        simp only [Hb, Sum.elim_inr, hw] at this
        rw [this, hhx k]
        simp
    have hd := kkt_deriv_nonpos_of_right_max hu hmax'
    have hv : ∀ i, Hb' i (e.symm w) = w.1 i := by
      intro i
      have := congrArg (fun q => q.1 i) (e.apply_symm_apply w)
      simp only [he, φd, HasStrictFDerivAt.implicitFunctionDataOfComplemented] at this ⊢
      rw [ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply] at this
      simpa using this
    rw [hrep] at hd
    simp only [hv] at hd
    simp only [ContinuousLinearMap.coe_pi, hw, Pi.neg_apply, Pi.single_apply, mul_neg, mul_ite,
      mul_one, mul_zero, Finset.sum_neg_distrib, Fintype.sum_sum_type, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero, Left.neg_nonpos_iff] at hd
    rw [Finset.sum_ite_eq'] at hd
    simpa using hd
  -- assemble the multipliers
  let lam : Fin N → ℝ := fun j => if hj : g j xs = 0 then mb (Sum.inl ⟨j, hj⟩) else 0
  let mu : Fin M → ℝ := fun k => mb (Sum.inr k)
  refine ⟨lam, mu, fun j => ?_, ?_, ?_⟩
  · by_cases hj : g j xs = 0
    · simpa [lam, hj] using hsign ⟨j, hj⟩
    · simp [lam, hj]
  · have hlam : ∑ j, lam j • g' j = ∑ a : A, mb (Sum.inl a) • g' a.1 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => g j xs = 0)]
      have h0 : ∑ j : {j // ¬ g j xs = 0}, lam j.1 • g' j.1 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [lam, j.2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [lam, j.2]
    ext x
    rw [hlam]
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply, hrep x,
      Fintype.sum_sum_type]
    simp [Hb', mu]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : g j xs = 0
    · simp [hj]
    · simp [lam, hj]

/-- Acemoglu, Theorem A.28 (Kuhn–Tucker), MS p. 1155, in the book's form: `x* ∈ Int X`
solves the problem; the rank condition is the linear independence of the `N₁ + M` gradients.
Differentiability is read as strict differentiability at `x*` (implied by `C¹`). -/
theorem theorem_A_28 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N M : ℕ} (X : Set E) {f : E → ℝ} {g : Fin N → E → ℝ}
    {h : Fin M → E → ℝ} {f' : StrongDual ℝ E} {g' : Fin N → StrongDual ℝ E}
    {h' : Fin M → StrongDual ℝ E} {xs : E}
    (hf : HasStrictFDerivAt f f' xs) (hg : ∀ j, HasStrictFDerivAt (g j) (g' j) xs)
    (hh : ∀ k, HasStrictFDerivAt (h k) (h' k) xs) (hint : xs ∈ interior X)
    (hgx : ∀ j, g j xs ≤ 0) (hhx : ∀ k, h k xs = 0)
    (hsol : ∀ y ∈ X, (∀ j, g j y ≤ 0) → (∀ k, h k y = 0) → f y ≤ f xs)
    (hLI : LinearIndependent ℝ (Sum.elim (fun j : {j // g j xs = 0} => g' j.1) h')) :
    ∃ (lam : Fin N → ℝ) (mu : Fin M → ℝ), (∀ j, 0 ≤ lam j) ∧
      f' - ∑ j, lam j • g' j - ∑ k, mu k • h' k = 0 ∧ ∑ j, lam j * g j xs = 0 :=
  kuhnTucker_of_eventually hf hg hh hgx hhx
    (by filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy using hsol y hy) hLI

/-- Non-vacuity of Theorem A.28: maximise `x` subject to `x - 1 ≤ 0` on `ℝ`. -/
theorem theorem_A_28_instance :
    ∃ (lam : Fin 1 → ℝ) (mu : Fin 0 → ℝ), (∀ j, 0 ≤ lam j) ∧
      ContinuousLinearMap.id ℝ ℝ - ∑ j, lam j • ContinuousLinearMap.id ℝ ℝ
        - ∑ k, mu k • (0 : StrongDual ℝ ℝ) = 0 ∧
      ∑ j : Fin 1, lam j * ((fun _ x => x - 1) j (1 : ℝ)) = 0 := by
  have hLI : LinearIndependent ℝ (Sum.elim
      (fun _ : {j : Fin 1 // (fun (_ : Fin 1) (x : ℝ) => x - 1) j 1 = 0} =>
        ContinuousLinearMap.id ℝ ℝ) (fun _ : Fin 0 => (0 : StrongDual ℝ ℝ))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have a0 : {j : Fin 1 // (fun (_ : Fin 1) (x : ℝ) => x - 1) j 1 = 0} := ⟨0, by norm_num⟩
    have hsub : Subsingleton {j : Fin 1 // (fun (_ : Fin 1) (x : ℝ) => x - 1) j 1 = 0} :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have h1 := congrArg (fun φ : StrongDual ℝ ℝ => φ 1) hc
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] at h1
    rw [Fintype.sum_subsingleton _ a0] at h1
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, zero_apply] at h1
    rintro (a | k)
    · rw [Subsingleton.elim a a0]
      exact h1
    · exact k.elim0
  exact theorem_A_28 (N := 1) (M := 0) (f := fun x : ℝ => x) (g := fun _ x => x - 1)
    (h := fun _ _ => 0) (xs := 1) Set.univ (hasStrictFDerivAt_id 1)
    (fun _ => (hasStrictFDerivAt_id (1 : ℝ)).sub_const 1) (fun k => k.elim0) (by simp)
    (fun _ => by norm_num) (fun k => k.elim0)
    (fun y _ hy _ => by have := hy 0; linarith) hLI

/-- Acemoglu, Exercise A.35, MS p. 1159: `x₁² ≤ x₂`, `x₂ = 0` only at `(0, 0)`. -/
theorem exercise_A_35_unique_solution (y : ℝ × ℝ) (hg : y.1 ^ 2 - y.2 ≤ 0) (hh : y.2 = 0) :
    y = 0 := by
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1]
  exact Prod.ext h1 hh

/-- Acemoglu, Exercise A.35, MS p. 1159: `D(x₁² - x₂)(0, 0) = (0, -1)`. -/
theorem exercise_A_35_hasStrictFDerivAt_g :
    HasStrictFDerivAt (fun y : ℝ × ℝ => y.1 ^ 2 - y.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) := by
  have h1 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).mul
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
  have h2 := h1.sub (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext <;> simp
  · simp [sq]

/-- Acemoglu, Exercise A.35, MS p. 1159: no `(λ, μ)` satisfies (A.11) at `(0, 0)`. -/
theorem exercise_A_35_no_multiplier :
    ¬ ∃ lam mu : ℝ, -ContinuousLinearMap.fst ℝ ℝ ℝ - lam • (-ContinuousLinearMap.snd ℝ ℝ ℝ)
      - mu • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 := by
  rintro ⟨lam, mu, h⟩
  have := congrArg (fun φ : StrongDual ℝ (ℝ × ℝ) => φ (1, 0)) h
  simp at this

/-- Acemoglu, Exercise A.35, MS p. 1159: the active gradients `(0, -1)` and `(0, 1)`
are linearly dependent, so the constraint qualification of Theorem A.28 fails. -/
theorem exercise_A_35_not_licq :
    ¬ LinearIndependent ℝ ![-ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] := by
  rw [LinearIndependent.pair_iff]
  intro h
  have := h 1 1 (by simp)
  norm_num at this

/-- An equality constraint which is differentiable at the origin with derivative `(0, 1)` but
whose zero set is the single point `0`. -/
noncomputable def kktKinkConstraint (p : ℝ × ℝ) : ℝ :=
  if -p.1 ^ 2 / 2 < p.2 then p.2 + p.1 ^ 2 else p.2 - p.1 ^ 2

/-- The zero set of `kktKinkConstraint` is `{0}`. -/
theorem kktKinkConstraint_eq_zero (p : ℝ × ℝ) (hp : kktKinkConstraint p = 0) : p = 0 := by
  unfold kktKinkConstraint at hp
  split_ifs at hp with h
  · nlinarith [sq_nonneg p.1]
  · push Not at h
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1]
    refine Prod.ext h1 ?_
    simp only [Prod.snd_zero]
    rw [h1] at hp
    linarith

/-- `kktKinkConstraint` is differentiable at `0` with derivative `(x, y) ↦ y`. -/
theorem kktKinkConstraint_hasFDerivAt :
    HasFDerivAt kktKinkConstraint (ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id
    (E' := ℝ × ℝ) (by norm_num : 1 < 2))
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
  have h0 : kktKinkConstraint 0 = 0 := by simp [kktKinkConstraint]
  have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hsq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [Real.norm_eq_abs] at hp1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp1 2
  simp only [zero_add, h0, sub_zero, ContinuousLinearMap.coe_snd', one_mul, norm_pow,
    norm_norm]
  unfold kktKinkConstraint
  split_ifs
  · simp only [add_sub_cancel_left, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq
  · simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq

/-- Acemoglu, Theorem A.28, MS p. 1155: mere (Fréchet) differentiability is not enough;
`max x₁` subject to `kktKinkConstraint = 0` (differentiable at `0` with full-rank derivative)
has the solution `0` but no multiplier. -/
theorem theorem_A_28_differentiable_false :
    ¬ ∀ (f h : ℝ × ℝ → ℝ) (f' h' : StrongDual ℝ (ℝ × ℝ)), HasFDerivAt f f' 0 →
      HasFDerivAt h h' 0 → h 0 = 0 → (∀ y, h y = 0 → f y ≤ f 0) →
      LinearIndependent ℝ ![h'] → ∃ mu : ℝ, f' - mu • h' = 0 := by
  intro H
  have hLI : LinearIndependent ℝ ![ContinuousLinearMap.snd ℝ ℝ ℝ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun φ : StrongDual ℝ (ℝ × ℝ) => φ (0, 1)) hc
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at this
    simp only [Fin.isValue, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
      zero_apply] at this
    rw [Subsingleton.elim i 0]
    exact this
  obtain ⟨mu, hmu⟩ := H Prod.fst kktKinkConstraint (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (hasFDerivAt_fst) kktKinkConstraint_hasFDerivAt
    (by simp [kktKinkConstraint]) (fun y hy => by rw [kktKinkConstraint_eq_zero y hy]) hLI
  have := congrArg (fun φ : StrongDual ℝ (ℝ × ℝ) => φ (1, 0)) hmu
  simp at this

end Acemoglu.RealAnalysis

set_option linter.style.longLine false
#print axioms Acemoglu.RealAnalysis.metricSpaces_defA1_properties
#print axioms Acemoglu.RealAnalysis.exercise_A_1_minkowski
#print axioms Acemoglu.RealAnalysis.exercise_A_1_minkowski_tsum
#print axioms Acemoglu.RealAnalysis.exercise_A_2_dp_triangle
#print axioms Acemoglu.RealAnalysis.example_A_1_dinf_le_iff
#print axioms Acemoglu.RealAnalysis.exercise_A_2_dinf_triangle
#print axioms Acemoglu.RealAnalysis.metricSpaces_supDist
#print axioms Acemoglu.RealAnalysis.exercise_A_3_supDist_triangle
#print axioms Acemoglu.RealAnalysis.example_A_1_supDist_infinite
#print axioms Acemoglu.RealAnalysis.definition_A_2_nbhd_eq_ball
#print axioms Acemoglu.RealAnalysis.example_A_2
#print axioms Acemoglu.RealAnalysis.definition_A_3_isOpen_iff
#print axioms Acemoglu.RealAnalysis.definition_A_3_isClosed_iff
#print axioms Acemoglu.RealAnalysis.definition_A_3_mem_closure_iff
#print axioms Acemoglu.RealAnalysis.definition_A_3_closure_interior
#print axioms Acemoglu.RealAnalysis.metricSpaces_unitIcc
#print axioms Acemoglu.RealAnalysis.metricSpaces_exampleA3Set
#print axioms Acemoglu.RealAnalysis.example_A_3_printed_interior_false
#print axioms Acemoglu.RealAnalysis.example_A_3_interior_eq
#print axioms Acemoglu.RealAnalysis.fact_A_1
#print axioms Acemoglu.RealAnalysis.theorem_A_1_iUnion
#print axioms Acemoglu.RealAnalysis.theorem_A_1_iInter_finite
#print axioms Acemoglu.RealAnalysis.theorem_A_1_iInter_closed
#print axioms Acemoglu.RealAnalysis.theorem_A_1_iUnion_closed_finite
#print axioms Acemoglu.RealAnalysis.example_A_4_iInter_eq
#print axioms Acemoglu.RealAnalysis.example_A_4_not_isOpen
#print axioms Acemoglu.RealAnalysis.IsOpenWrt
#print axioms Acemoglu.RealAnalysis.NbhdEquiv
#print axioms Acemoglu.RealAnalysis.PrintedNbhdEquiv
#print axioms Acemoglu.RealAnalysis.exercise_A_4_isOpenWrt_iff
#print axioms Acemoglu.RealAnalysis.definition_A_4_nbhdEquiv_of_sameOpen
#print axioms Acemoglu.RealAnalysis.definition_A_4_printed_not_equiv
#print axioms Acemoglu.RealAnalysis.exercise_A_5_isOpen_iff
#print axioms Acemoglu.RealAnalysis.example_A_5
#print axioms Acemoglu.RealAnalysis.definition_A_5_isBounded_iff
#print axioms Acemoglu.RealAnalysis.definition_A_9_tendsto_iff
#print axioms Acemoglu.RealAnalysis.definition_A_10_net_tendsto_iff
#print axioms Acemoglu.RealAnalysis.fact_A_2_unique
#print axioms Acemoglu.RealAnalysis.fact_A_3_iff
#print axioms Acemoglu.RealAnalysis.example_A_7_not_tendsto
#print axioms Acemoglu.RealAnalysis.fact_A_4_monotone
#print axioms Acemoglu.RealAnalysis.fact_A_4_antitone
#print axioms Acemoglu.RealAnalysis.metricSpaces_barMetric
#print axioms Acemoglu.RealAnalysis.fact_A_4_barMetric_not_tendsto
#print axioms Acemoglu.RealAnalysis.definition_A_11_isLUB
#print axioms Acemoglu.RealAnalysis.metricSpaces_limsup_tail
#print axioms Acemoglu.RealAnalysis.metricSpaces_liminf_tail
#print axioms Acemoglu.RealAnalysis.fact_A_5_chain
#print axioms Acemoglu.RealAnalysis.fact_A_5_tendsto_iff
#print axioms Acemoglu.RealAnalysis.fact_A_5_mono
#print axioms Acemoglu.RealAnalysis.definition_A_12_cauchySeq_iff
#print axioms Acemoglu.RealAnalysis.lemma_A_1
#print axioms Acemoglu.RealAnalysis.metricSpaces_unitIoc
#print axioms Acemoglu.RealAnalysis.metricSpaces_exampleA8Seq
#print axioms Acemoglu.RealAnalysis.example_A_8_cauchy_not_tendsto
#print axioms Acemoglu.RealAnalysis.definition_A_13_complete_iff
#print axioms Acemoglu.RealAnalysis.definition_A_14_continuousAt_iff
#print axioms Acemoglu.RealAnalysis.fact_A_6
#print axioms Acemoglu.RealAnalysis.fact_A_7
#print axioms Acemoglu.RealAnalysis.metricSpaces_continuousAt_add_div
#print axioms Acemoglu.RealAnalysis.theorem_A_2
#print axioms Acemoglu.RealAnalysis.theorem_A_3_IVT
#print axioms Acemoglu.RealAnalysis.exercise_A_6_isClosed_iff
#print axioms Acemoglu.RealAnalysis.exercise_A_10_isConnected_image
#print axioms Acemoglu.RealAnalysis.definition_A_15_topology_properties
#print axioms Acemoglu.RealAnalysis.definition_A_16_open_eq_sUnion
#print axioms Acemoglu.RealAnalysis.example_A_9_discrete
#print axioms Acemoglu.RealAnalysis.example_A_9_indiscrete
#print axioms Acemoglu.RealAnalysis.compactness_discreteMetric
#print axioms Acemoglu.RealAnalysis.compactness_discreteMetric_isOpen
#print axioms Acemoglu.RealAnalysis.PrintedMetrizable
#print axioms Acemoglu.RealAnalysis.definition_A_17_printed_trivial
#print axioms Acemoglu.RealAnalysis.fact_A_8_printed_false
#print axioms Acemoglu.RealAnalysis.fact_A_8
#print axioms Acemoglu.RealAnalysis.definition_A_18_tendsto_iff
#print axioms Acemoglu.RealAnalysis.definition_A_19_continuousAt_iff
#print axioms Acemoglu.RealAnalysis.theorem_A_4
#print axioms Acemoglu.RealAnalysis.fact_A_9
#print axioms Acemoglu.RealAnalysis.definition_A_21_isCompact_iff
#print axioms Acemoglu.RealAnalysis.fact_A_10
#print axioms Acemoglu.RealAnalysis.lemma_A_2_factA11
#print axioms Acemoglu.RealAnalysis.theorem_A_8
#print axioms Acemoglu.RealAnalysis.theorem_A_9_weierstrass
#print axioms Acemoglu.RealAnalysis.corollary_A_1
#print axioms Acemoglu.RealAnalysis.theorem_A_5_nets
#print axioms Acemoglu.RealAnalysis.theorem_A_6_heineBorel
#print axioms Acemoglu.RealAnalysis.theorem_A_6_subspace_false
#print axioms Acemoglu.RealAnalysis.example_A_10_not_compact
#print axioms Acemoglu.RealAnalysis.theorem_A_7_bolzanoWeierstrass
#print axioms Acemoglu.RealAnalysis.exercise_A_13_t2
#print axioms Acemoglu.RealAnalysis.theorem_A_9_printed_false
#print axioms Acemoglu.RealAnalysis.theorem_A_9_empty_false
#print axioms Acemoglu.RealAnalysis.corollary_A_1_printed_false
#print axioms Acemoglu.RealAnalysis.definition_A_22_isTopologicalBasis
#print axioms Acemoglu.RealAnalysis.fact_A_12
#print axioms Acemoglu.RealAnalysis.IsWeakerThan
#print axioms Acemoglu.RealAnalysis.definition_A_23_iff
#print axioms Acemoglu.RealAnalysis.theorem_A_10
#print axioms Acemoglu.RealAnalysis.productTopology_continuous_of_components
#print axioms Acemoglu.RealAnalysis.theorem_A_11_continuous_tsum
#print axioms Acemoglu.RealAnalysis.theorem_A_12_tychonoff
#print axioms Acemoglu.RealAnalysis.theorem_A_12_tychonoff_pi
#print axioms Acemoglu.RealAnalysis.boxTopology
#print axioms Acemoglu.RealAnalysis.exercise_A_15_proj_continuous
#print axioms Acemoglu.RealAnalysis.exercise_A_15_finite
#print axioms Acemoglu.RealAnalysis.exercise_A_15_infinite
#print axioms Acemoglu.RealAnalysis.exercise_A_15_infinite_printed_false
#print axioms Acemoglu.RealAnalysis.exercise_A_16_t2
#print axioms Acemoglu.RealAnalysis.productTopology_discountedIntegral
#print axioms Acemoglu.RealAnalysis.TheoremA11Part2Printed
#print axioms Acemoglu.RealAnalysis.productTopology_netPoint
#print axioms Acemoglu.RealAnalysis.productTopology_net_tendsto
#print axioms Acemoglu.RealAnalysis.productTopology_net_integral
#print axioms Acemoglu.RealAnalysis.theorem_A_11_part2_printed_false
#print axioms Acemoglu.RealAnalysis.productTopology_feasibleControls
#print axioms Acemoglu.RealAnalysis.ExA21Part2Printed
#print axioms Acemoglu.RealAnalysis.productTopology_gEx
#print axioms Acemoglu.RealAnalysis.productTopology_feasible_bounded
#print axioms Acemoglu.RealAnalysis.productTopology_tent
#print axioms Acemoglu.RealAnalysis.productTopology_spike
#print axioms Acemoglu.RealAnalysis.productTopology_tent_mem
#print axioms Acemoglu.RealAnalysis.productTopology_tent_tendsto
#print axioms Acemoglu.RealAnalysis.productTopology_spike_not_continuous
#print axioms Acemoglu.RealAnalysis.exercise_A_21_part2_printed_false
#print axioms Acemoglu.RealAnalysis.BookUHCAt
#print axioms Acemoglu.RealAnalysis.BookLHCAt
#print axioms Acemoglu.RealAnalysis.SeqUHCAt
#print axioms Acemoglu.RealAnalysis.SeqLHCAt
#print axioms Acemoglu.RealAnalysis.ClosedGraphAt
#print axioms Acemoglu.RealAnalysis.definition_A_24_uhc_iff
#print axioms Acemoglu.RealAnalysis.definition_A_24_lhc_iff
#print axioms Acemoglu.RealAnalysis.definition_A_25_uhc_iff_slp
#print axioms Acemoglu.RealAnalysis.definition_A_25_lhc_iff_slp
#print axioms Acemoglu.RealAnalysis.correspondences_tendsto_of_dist_lt
#print axioms Acemoglu.RealAnalysis.fact_A_13_uhc
#print axioms Acemoglu.RealAnalysis.fact_A_13_lhc
#print axioms Acemoglu.RealAnalysis.exercise_A_17_uhc
#print axioms Acemoglu.RealAnalysis.exercise_A_17_lhc
#print axioms Acemoglu.RealAnalysis.fact_A_14_seq
#print axioms Acemoglu.RealAnalysis.fact_A_14
#print axioms Acemoglu.RealAnalysis.fact_A_15
#print axioms Acemoglu.RealAnalysis.correspondences_exampleA12
#print axioms Acemoglu.RealAnalysis.example_A_12
#print axioms Acemoglu.RealAnalysis.correspondences_value
#print axioms Acemoglu.RealAnalysis.correspondences_argmax
#print axioms Acemoglu.RealAnalysis.theorem_A_13_berge
#print axioms Acemoglu.RealAnalysis.theorem_A_13_berge_seq
#print axioms Acemoglu.RealAnalysis.theorem_A_13_instance
#print axioms Acemoglu.RealAnalysis.exercise_A_18_1
#print axioms Acemoglu.RealAnalysis.exercise_A_18_2
#print axioms Acemoglu.RealAnalysis.StrictQuasiconcaveA28
#print axioms Acemoglu.RealAnalysis.StrictQuasiconvexA28
#print axioms Acemoglu.RealAnalysis.quasiconcaveOn_iff_A28
#print axioms Acemoglu.RealAnalysis.theorem_A_14_1_convex
#print axioms Acemoglu.RealAnalysis.theorem_A_14_1
#print axioms Acemoglu.RealAnalysis.theorem_A_14_2
#print axioms Acemoglu.RealAnalysis.theorem_A_14_3
#print axioms Acemoglu.RealAnalysis.theorem_A_14_needs_nonempty
#print axioms Acemoglu.RealAnalysis.argminA15
#print axioms Acemoglu.RealAnalysis.argminA15_eq_argmax_neg
#print axioms Acemoglu.RealAnalysis.theorem_A_15_1
#print axioms Acemoglu.RealAnalysis.theorem_A_15_2
#print axioms Acemoglu.RealAnalysis.theorem_A_15_3
#print axioms Acemoglu.RealAnalysis.fact_A_16
#print axioms Acemoglu.RealAnalysis.convexFP_isClosed_graphOn
#print axioms Acemoglu.RealAnalysis.theorem_A_16
#print axioms Acemoglu.RealAnalysis.theorem_A_17
#print axioms Acemoglu.RealAnalysis.theorem_A_17_of_kakutani
#print axioms Acemoglu.RealAnalysis.exerciseA22Corr
#print axioms Acemoglu.RealAnalysis.exerciseA22Corr_subset
#print axioms Acemoglu.RealAnalysis.exercise_A_22
#print axioms Acemoglu.RealAnalysis.exercise_A_23_1
#print axioms Acemoglu.RealAnalysis.exercise_A_23_2_compact
#print axioms Acemoglu.RealAnalysis.exercise_A_23_2_convex
#print axioms Acemoglu.RealAnalysis.exercise_A_23_2_continuous
#print axioms Acemoglu.RealAnalysis.exercise_A_23_2_quasiconcave
#print axioms Acemoglu.RealAnalysis.fact_A_17
#print axioms Acemoglu.RealAnalysis.fact_A_17_at
#print axioms Acemoglu.RealAnalysis.exampleA13Fn
#print axioms Acemoglu.RealAnalysis.example_A_13
#print axioms Acemoglu.RealAnalysis.theorem_A_18_1
#print axioms Acemoglu.RealAnalysis.theorem_A_18_2
#print axioms Acemoglu.RealAnalysis.theorem_A_19_zero
#print axioms Acemoglu.RealAnalysis.theorem_A_19_printed_infty_vacuous
#print axioms Acemoglu.RealAnalysis.oneVar_cauchy_step
#print axioms Acemoglu.RealAnalysis.theorem_A_19_infty_right
#print axioms Acemoglu.RealAnalysis.theorem_A_19_infty_left
#print axioms Acemoglu.RealAnalysis.theorem_A_19_infty
#print axioms Acemoglu.RealAnalysis.oneVar_taylor_sum_split
#print axioms Acemoglu.RealAnalysis.oneVar_taylorWithinEval_uIcc
#print axioms Acemoglu.RealAnalysis.theorem_A_20
#print axioms Acemoglu.RealAnalysis.oneVar_taylorWithinEval_univ
#print axioms Acemoglu.RealAnalysis.corollary_A_2_1
#print axioms Acemoglu.RealAnalysis.corollary_A_2_1_printed_false
#print axioms Acemoglu.RealAnalysis.corollary_A_2_2_printed_false
#print axioms Acemoglu.RealAnalysis.oneVar_iteratedDeriv_expNegInvGlue_zero
#print axioms Acemoglu.RealAnalysis.corollary_A_2_2_smooth_not_analytic
#print axioms Acemoglu.RealAnalysis.corollary_A_2_2
#print axioms Acemoglu.RealAnalysis.corollary_A_3
#print axioms Acemoglu.RealAnalysis.equation_A_3
#print axioms Acemoglu.RealAnalysis.equation_A_3_unique
#print axioms Acemoglu.RealAnalysis.jacobian_entry_partial
#print axioms Acemoglu.RealAnalysis.example_A_14
#print axioms Acemoglu.RealAnalysis.jacobianOfPartials
#print axioms Acemoglu.RealAnalysis.fact_A_18_hasFDerivAt
#print axioms Acemoglu.RealAnalysis.fact_A_18
#print axioms Acemoglu.RealAnalysis.theorem_A_21_of_hasFDerivAt
#print axioms Acemoglu.RealAnalysis.theorem_A_21
#print axioms Acemoglu.RealAnalysis.severalVar_not_isLittleO_pow
#print axioms Acemoglu.RealAnalysis.theorem_A_21_printed_false
#print axioms Acemoglu.RealAnalysis.theorem_A_21_missing_half_false
#print axioms Acemoglu.RealAnalysis.theorem_A_22
#print axioms Acemoglu.RealAnalysis.theorem_A_23
#print axioms Acemoglu.RealAnalysis.theorem_A_23_unique
#print axioms Acemoglu.RealAnalysis.definition_A_31
#print axioms Acemoglu.RealAnalysis.definition_A_31_seminorm_misdefined
#print axioms Acemoglu.RealAnalysis.example_A_15_euclidean
#print axioms Acemoglu.RealAnalysis.example_A_15_continuous_sup
#print axioms Acemoglu.RealAnalysis.example_A_15_continuous_sup_unbounded
#print axioms Acemoglu.RealAnalysis.example_A_15_lp_norm
#print axioms Acemoglu.RealAnalysis.example_A_15_linfty_norm
#print axioms Acemoglu.RealAnalysis.example_A_15_lp_normed
#print axioms Acemoglu.RealAnalysis.finiteSequences
#print axioms Acemoglu.RealAnalysis.example_A_15_finiteSequences_norm
#print axioms Acemoglu.RealAnalysis.example_A_15_finiteSequences_ne_c0
#print axioms Acemoglu.RealAnalysis.example_A_15_discrete_not_norm
#print axioms Acemoglu.RealAnalysis.definition_A_32
#print axioms Acemoglu.RealAnalysis.definition_A_32_euclidean
#print axioms Acemoglu.RealAnalysis.theorem_A_24_part1
#print axioms Acemoglu.RealAnalysis.theorem_A_24_part2
#print axioms Acemoglu.RealAnalysis.theorem_A_24_opNorm
#print axioms Acemoglu.RealAnalysis.definition_A_33
#print axioms Acemoglu.RealAnalysis.fact_A_19
#print axioms Acemoglu.RealAnalysis.example_A_16_part1
#print axioms Acemoglu.RealAnalysis.example_A_16_part1_coordinates
#print axioms Acemoglu.RealAnalysis.theorem_A_25
#print axioms Acemoglu.RealAnalysis.theorem_A_25_printed_false
#print axioms Acemoglu.RealAnalysis.theorem_A_26
#print axioms Acemoglu.RealAnalysis.theorem_A_26_printed_false
#print axioms Acemoglu.RealAnalysis.exercise_A_31
#print axioms Acemoglu.RealAnalysis.exercise_A_31_interior_empty
#print axioms Acemoglu.RealAnalysis.linftyOne
#print axioms Acemoglu.RealAnalysis.exercise_A_32
#print axioms Acemoglu.RealAnalysis.theorem_A_26_empty_false
#print axioms Acemoglu.RealAnalysis.separation_zero_finiteDimensional
#print axioms Acemoglu.RealAnalysis.theorem_A_26_disjoint
#print axioms Acemoglu.RealAnalysis.dual_l1_summable
#print axioms Acemoglu.RealAnalysis.dual_l1_tsum_le
#print axioms Acemoglu.RealAnalysis.dualPairingL1
#print axioms Acemoglu.RealAnalysis.dualPairingL1_single
#print axioms Acemoglu.RealAnalysis.fact_A_20_part1_injective
#print axioms Acemoglu.RealAnalysis.fact_A_20_part1_norm_le
#print axioms Acemoglu.RealAnalysis.fact_A_20_part1_not_surjective
#print axioms Acemoglu.RealAnalysis.dualPairingHolder
#print axioms Acemoglu.RealAnalysis.example_A_16_part2_norm_le
#print axioms Acemoglu.RealAnalysis.example_A_16_part2_injective
#print axioms Acemoglu.RealAnalysis.example_A_16_part2_instance
#print axioms Acemoglu.RealAnalysis.constrainedLagrangian
#print axioms Acemoglu.RealAnalysis.saddle_false_of_forall_pos
#print axioms Acemoglu.RealAnalysis.saddle_le_of_forall_pos
#print axioms Acemoglu.RealAnalysis.saddle_dual_decomp
#print axioms Acemoglu.RealAnalysis.theorem_A_27_part1
#print axioms Acemoglu.RealAnalysis.theorem_A_27_part2
#print axioms Acemoglu.RealAnalysis.theorem_A_27_printed_false
#print axioms Acemoglu.RealAnalysis.saddle_concaveOn_le_add_fderiv
#print axioms Acemoglu.RealAnalysis.saddle_convexOn_add_fderiv_le
#print axioms Acemoglu.RealAnalysis.equation_A_10_of_saddle
#print axioms Acemoglu.RealAnalysis.equation_A_10_sufficient
#print axioms Acemoglu.RealAnalysis.equation_A_10_sufficiency_printed_false_quasiconcave
#print axioms Acemoglu.RealAnalysis.equation_A_10_sufficiency_printed_false_concave
#print axioms Acemoglu.RealAnalysis.constrained_feasible_convex
#print axioms Acemoglu.RealAnalysis.exercise_A_33
#print axioms Acemoglu.RealAnalysis.slater_interior_of_continuous
#print axioms Acemoglu.RealAnalysis.slater_iff_interior_printed_false
#print axioms Acemoglu.RealAnalysis.exercise_A_34_unique_solution
#print axioms Acemoglu.RealAnalysis.exercise_A_34_not_slater
#print axioms Acemoglu.RealAnalysis.exercise_A_34_no_saddle_multiplier
#print axioms Acemoglu.RealAnalysis.exercise_A_34_no_A10_multiplier
#print axioms Acemoglu.RealAnalysis.kkt_pi_range_eq_top
#print axioms Acemoglu.RealAnalysis.kkt_deriv_nonpos_of_right_max
#print axioms Acemoglu.RealAnalysis.kuhnTucker_of_eventually
#print axioms Acemoglu.RealAnalysis.theorem_A_28
#print axioms Acemoglu.RealAnalysis.theorem_A_28_instance
#print axioms Acemoglu.RealAnalysis.exercise_A_35_unique_solution
#print axioms Acemoglu.RealAnalysis.exercise_A_35_hasStrictFDerivAt_g
#print axioms Acemoglu.RealAnalysis.exercise_A_35_no_multiplier
#print axioms Acemoglu.RealAnalysis.exercise_A_35_not_licq
#print axioms Acemoglu.RealAnalysis.kktKinkConstraint
#print axioms Acemoglu.RealAnalysis.kktKinkConstraint_eq_zero
#print axioms Acemoglu.RealAnalysis.kktKinkConstraint_hasFDerivAt
#print axioms Acemoglu.RealAnalysis.theorem_A_28_differentiable_false
