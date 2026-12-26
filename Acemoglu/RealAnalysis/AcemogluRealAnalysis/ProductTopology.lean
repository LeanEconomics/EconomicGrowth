/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.NNReal.Lemmas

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
