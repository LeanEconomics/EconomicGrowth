/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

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
