/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import MWGAggregateDemand
import MWGPositiveEquilibriumTheory

/-!
# The representative household (Acemoglu §5.2, Exercises 5.3, 5.4, 5.5, 5.11)

Positive representative household.
* `theorem_5_1` (Debreu-Mantel-Sonnenschein): any continuous `x : P_ε → ℝᴺ`, homogeneous of
  degree zero and satisfying Walras' law, is the aggregate **excess** demand on `P_ε` of an
  exchange economy with `N` households (MWG `proposition_17_E_3`).
  `theorem_5_1_printed_codomain_trivial`: with the printed codomain `ℝᴺ₊`, Walras' law forces
  `x = 0` on `P_ε`, so the printed theorem only covers the zero function.
* `theorem_5_2` (Gorman, finitely many households; = `exercise_5_3`): with Gorman indirect
  utilities `vᵢ(p, yᵢ) = aᵢ(p) + b(p) yᵢ` (MWG's hypotheses for Roy's identity), aggregate demand is
  the Roy's-identity demand `-(∇_p v)/(∂_y v)` of `v(p, y) = ∑ᵢ aᵢ(p) + b(p) y` at aggregate
  income `y = ∑ᵢ yᵢ`, and is invariant to redistributions (MWG `roy_gorman`,
  `proposition_4_B_1_sufficiency`).
* `theorem_5_2_continuum`: the book's version for a measure space `H` of households
  (`∫ aⁱ di`), with integrability of individual incomes and of `∇aⁱ(p)`, and (for the
  representative's Roy identity) differentiation under the integral sign;
  `theorem_5_2_continuum_gradient_instance`: that hypothesis holds for `aⁱ = cⁱ a₀`.
* `theorem_5_2_converse`: the converse stated in the text (MWG Proposition 4.B.1 necessity):
  if aggregate demand depends only on aggregate income for every income distribution (two or
  more households, demands differentiable in income), indirect utilities have the Gorman form
  with a common positive `b` (up to monotone transformations).

Normative representative household (Theorem 5.3, restated; see the notes).
* `theorem_5_3_1`: any outcome maximising `v = ∑ᵢ aⁱ(p) + b(p) ∑ᵢ yⁱ` over a feasible set of
  (price, income distribution) pairs is Pareto optimal.
* `theorem_5_3_2`: if `aⁱ(p) = aⁱ` is constant, `b > 0`, and the feasible set depends on
  incomes only through `y = ∑ᵢ yⁱ` (with `yⁱ ≥ 0`) -- as the book's market-clearing constraints
  do -- every Pareto optimal outcome maximises `v`.
  `theorem_5_3_2_nonconstant_a_fails`: without constant `aⁱ` this fails.
  `theorem_5_3_book`, `exercise_5_4`, `exercise_5_5`: the book's exchange economy, the version
  with production, and a continuum of commodities are instances.

* `exercise_5_11`: two groups with discount factors `β_A ≠ β_B` and log utility: aggregate
  saving is not a function of aggregate income, so the economy admits no (positive)
  representative household; with `β_A = β_B` it does (`exercise_5_11_equal_discount`).
-/

namespace Acemoglu.Foundations

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.AggregateDemand MWG.PositiveEquilibriumTheory
open MWG.GeneralEquilibriumExamples MeasureTheory Finset

section RepresentativeHousehold

/-! ### Theorem 5.1 (Debreu-Mantel-Sonnenschein) -/

/-- Acemoglu, Theorem 5.1 (Debreu-Mantel-Sonnenschein), MS p. 183, corrected codomain: for
`ε > 0`, any `x : P_ε → ℝᴺ` continuous on `P_ε = {p ∈ ℝᴺ₊ : p_j/p_{j'} ≥ ε}`, homogeneous of
degree zero and satisfying Walras' law is the aggregate excess demand on `P_ε` of an exchange
economy with `N < ∞` commodities and `N` households (consumption sets `ℝᴺ₊`, endowments `≫ 0`,
continuous, convex, strongly monotone preferences, single-valued demands). From MWG Proposition
17.E.3. -/
theorem theorem_5_1 {N : ℕ} {ε : ℝ} (hε : 0 < ε) {x : (Fin N → ℝ) → Fin N → ℝ}
    (hc : ContinuousOn x (pEps N ε)) (hH : ∀ p ∈ pEps N ε, ∀ α : ℝ, 0 < α → x (α • p) = x p)
    (hW : ∀ p ∈ pEps N ε, p ⬝ᵥ x p = 0) :
    ∃ E : ExchangeEconomy (Fin N) N, (∀ i, E.X i = nonnegOrthant N) ∧
      (∀ i, StrictlyPositive (E.ω i)) ∧
      (∀ i, Continuous (E.u i) ∧ UtilityStronglyMonotone (E.u i) ∧
        PrefConvex (nonnegOrthant N) (utilityPref (E.u i))) ∧
      ∀ p ∈ pEps N ε, (∀ i, ∃ y, E.demand i p = {y}) ∧ excessDemand E p = x p :=
  proposition_17_E_3 hε hc hH hW

/-- Acemoglu, Theorem 5.1, MS p. 183, **as printed** (codomain `ℝᴺ₊`): a function on `P_ε`
with nonnegative values that satisfies Walras' law vanishes on `P_ε`, because prices in `P_ε`
are strictly positive. So the printed theorem says nothing beyond `x = 0`. -/
theorem theorem_5_1_printed_codomain_trivial {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : (Fin N → ℝ) → Fin N → ℝ} (hpos : ∀ p ∈ pEps N ε, ∀ j, 0 ≤ x p j)
    (hW : ∀ p ∈ pEps N ε, p ⬝ᵥ x p = 0) : ∀ p ∈ pEps N ε, x p = 0 := by
  intro p hp
  have hterm : ∀ j, 0 ≤ p j * x p j := fun j =>
    mul_nonneg (pEps_pos hε hp j).le (hpos p hp j)
  have hsum : ∑ j, p j * x p j = 0 := hW p hp
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 hsum j (mem_univ j)
  exact (mul_eq_zero.1 this).resolve_left (pEps_pos hε hp j).ne'

/-! ### Theorem 5.2 (Gorman aggregation) -/

/-- Roy's-identity demand of an indirect utility `v(p, y) = A(p) + b(p) y`:
`x(p, y) = -(∇A(p) + y ∇b(p))/b(p)`. -/
noncomputable def repHH_royDemand {L : ℕ} (A b : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (y : ℝ) :
    Fin L → ℝ :=
  -(b p)⁻¹ • (gradientVec (fderiv ℝ A p) + y • gradientVec (fderiv ℝ b p))

theorem repHH_gradientVec_sum {L I : ℕ} (f : Fin I → (Fin L → ℝ) →L[ℝ] ℝ) :
    gradientVec (∑ i, f i) = ∑ i, gradientVec (f i) := by
  funext n
  simp [gradientVec]

/-- Acemoglu, Theorem 5.2 (Gorman's aggregation theorem), MS p. 184, for finitely many households
(this is also `exercise_5_3`). Suppose household `i`'s utility `uᵢ` (continuous on `ℝᴺ₊`,
locally nonsatiated, strictly convex preferences) has the Gorman indirect utility
`vᵢ(p, yᵢ) = aᵢ(p) + b(p) yᵢ` with `aᵢ`, `b` differentiable at `p ≫ 0` and `b ≠ 0`, and `xᵢ` is a
demand function generated by `uᵢ`. Then aggregate demand at any `p ≫ 0` and incomes `yᵢ > 0` is
the Roy's-identity demand of the representative indirect utility `v(p, y) = ∑ᵢ aᵢ(p) + b(p) y`
at `y = ∑ᵢ yᵢ`, and aggregate demand is invariant to redistributions. -/
theorem theorem_5_2 {N I : ℕ} {us : Fin I → (Fin N → ℝ) → ℝ}
    {rs : Fin I → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i))
    {a : Fin I → (Fin N → ℝ) → ℝ} {b : (Fin N → ℝ) → ℝ}
    (hG : ∀ i, GormanForm (indirectUtility (us i)) (a i) b)
    (ha : ∀ i p, StrictlyPositive p → DifferentiableAt ℝ (a i) p)
    (hb : ∀ p, StrictlyPositive p → DifferentiableAt ℝ b p) (hb0 : ∀ p, b p ≠ 0)
    {xs : Fin I → DemandFunction N}
    (hxs : ∀ i p w, PWDomain p w → xs i p w ∈ walrasianDemand (us i) p w) :
    (∀ p ys, StrictlyPositive p → (∀ i, 0 < ys i) →
      aggDemand xs p ys = repHH_royDemand (fun q => ∑ i, a i q) b p (∑ i, ys i)) ∧
    RedistributionInvariant xs := by
  refine ⟨fun p ys hp hys => ?_,
    (proposition_4_B_1_sufficiency hrep hu hlns hsc hG ha hb hb0 hxs).2⟩
  have hind : ∀ i, xs i p (ys i) =
      -(b p)⁻¹ • (gradientVec (fderiv ℝ (a i) p) + ys i • gradientVec (fderiv ℝ b p)) :=
    fun i => roy_gorman (hrep i) (hu i) (hlns i) (hsc i) (hG i) ⟨hp, hys i⟩
      (ha i p hp).hasFDerivAt (hb p hp).hasFDerivAt (hb0 p) (hxs i p (ys i) ⟨hp, hys i⟩)
  have hsum : HasFDerivAt (fun q => ∑ i, a i q) (∑ i, fderiv ℝ (a i) p) p :=
    HasFDerivAt.fun_sum fun i _ => (ha i p hp).hasFDerivAt
  unfold aggDemand repHH_royDemand
  rw [hsum.fderiv, repHH_gradientVec_sum, sum_congr rfl fun i _ => hind i, ← smul_sum,
    sum_add_distrib, sum_smul]

/-- Acemoglu, Exercise 5.3, MS p. 212: prove Theorem 5.2 (see `theorem_5_2`). -/
theorem exercise_5_3 {N I : ℕ} {us : Fin I → (Fin N → ℝ) → ℝ}
    {rs : Fin I → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i))
    {a : Fin I → (Fin N → ℝ) → ℝ} {b : (Fin N → ℝ) → ℝ}
    (hG : ∀ i, GormanForm (indirectUtility (us i)) (a i) b)
    (ha : ∀ i p, StrictlyPositive p → DifferentiableAt ℝ (a i) p)
    (hb : ∀ p, StrictlyPositive p → DifferentiableAt ℝ b p) (hb0 : ∀ p, b p ≠ 0)
    {xs : Fin I → DemandFunction N}
    (hxs : ∀ i p w, PWDomain p w → xs i p w ∈ walrasianDemand (us i) p w) :
    (∀ p ys, StrictlyPositive p → (∀ i, 0 < ys i) →
      aggDemand xs p ys = repHH_royDemand (fun q => ∑ i, a i q) b p (∑ i, ys i)) ∧
    RedistributionInvariant xs :=
  theorem_5_2 hrep hu hlns hsc hG ha hb hb0 hxs

/-- Acemoglu, Theorem 5.2, MS p. 184, for a measure space `(H, μ)` of households (the book's
`∫_{i ∈ H}`). Fix `p ≫ 0`. Each household has MWG's hypotheses for Roy's identity, the Gorman
form `vⁱ(p, yⁱ) = aⁱ(p) + b(p) yⁱ` with `aⁱ`, `b` differentiable at `p`, `b(p) ≠ 0`, income
`yⁱ > 0` and demand `xⁱ`. If `i ↦ ∇aⁱ(p)` and `i ↦ yⁱ` are integrable, aggregate demand is
`∫ xⁱ = -(∫ ∇aⁱ(p) + (∫ yⁱ) ∇b(p))/b(p)`, a function of aggregate income only; and if
`A = ∫ aⁱ` has gradient `∫ ∇aⁱ(p)` at `p` (differentiation under the integral), this is the
Roy's-identity demand of `v(p, y) = ∫ aⁱ(p) di + b(p) y` at `y = ∫ yⁱ di`. -/
theorem theorem_5_2_continuum {N : ℕ} {H : Type*} [MeasurableSpace H] (μ : Measure H)
    {us : H → (Fin N → ℝ) → ℝ} {rs : H → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i))
    {a : H → (Fin N → ℝ) → ℝ} {b : (Fin N → ℝ) → ℝ}
    (hG : ∀ i, GormanForm (indirectUtility (us i)) (a i) b) {p : Fin N → ℝ}
    (hp : StrictlyPositive p) (ha : ∀ i, DifferentiableAt ℝ (a i) p)
    (hb : DifferentiableAt ℝ b p) (hb0 : b p ≠ 0) {y : H → ℝ} (hy : ∀ i, 0 < y i)
    {x : H → Fin N → ℝ} (hx : ∀ i, x i ∈ walrasianDemand (us i) p (y i))
    (hgi : Integrable (fun i => gradientVec (fderiv ℝ (a i) p)) μ) (hyi : Integrable y μ) :
    ∫ i, x i ∂μ = -(b p)⁻¹ • (∫ i, gradientVec (fderiv ℝ (a i) p) ∂μ +
        (∫ i, y i ∂μ) • gradientVec (fderiv ℝ b p)) ∧
    ∀ A' : (Fin N → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun q => ∫ i, a i q ∂μ) A' p →
      gradientVec A' = ∫ i, gradientVec (fderiv ℝ (a i) p) ∂μ →
      ∫ i, x i ∂μ = repHH_royDemand (fun q => ∫ i, a i q ∂μ) b p (∫ i, y i ∂μ) := by
  have hind : ∀ i, x i =
      -(b p)⁻¹ • (gradientVec (fderiv ℝ (a i) p) + y i • gradientVec (fderiv ℝ b p)) :=
    fun i => roy_gorman (hrep i) (hu i) (hlns i) (hsc i) (hG i) ⟨hp, hy i⟩
      (ha i).hasFDerivAt hb.hasFDerivAt hb0 (hx i)
  have hmain : ∫ i, x i ∂μ = -(b p)⁻¹ • (∫ i, gradientVec (fderiv ℝ (a i) p) ∂μ +
      (∫ i, y i ∂μ) • gradientVec (fderiv ℝ b p)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hind), integral_smul,
      integral_add hgi (hyi.smul_const _), integral_smul_const]
  refine ⟨hmain, fun A' hA hAg => ?_⟩
  rw [hmain, repHH_royDemand, hA.fderiv, hAg]

/-- Acemoglu, Theorem 5.2, MS p. 184, non-vacuity of the differentiation-under-the-integral
hypothesis of `theorem_5_2_continuum`: if `aⁱ(q) = cⁱ a₀(q)` and `a₀` is
differentiable at `p`, then `A = ∫ aⁱ` has derivative `(∫ c) a₀'(p)` at `p`, whose gradient is
`∫ ∇aⁱ(p)`. -/
theorem theorem_5_2_continuum_gradient_instance {N : ℕ} {H : Type*} [MeasurableSpace H]
    (μ : Measure H) (c : H → ℝ) {a0 : (Fin N → ℝ) → ℝ} {p : Fin N → ℝ}
    (ha0 : DifferentiableAt ℝ a0 p) :
    HasFDerivAt (fun q => ∫ i, c i * a0 q ∂μ) ((∫ i, c i ∂μ) • fderiv ℝ a0 p) p ∧
    gradientVec ((∫ i, c i ∂μ) • fderiv ℝ a0 p) =
      ∫ i, gradientVec (fderiv ℝ (fun q => c i * a0 q) p) ∂μ := by
  have hsmul : ∀ (r : ℝ) (f : (Fin N → ℝ) →L[ℝ] ℝ), gradientVec (r • f) = r • gradientVec f := by
    intro r f; funext n; simp [gradientVec]
  refine ⟨?_, ?_⟩
  · have h := ha0.hasFDerivAt.const_mul (∫ i, c i ∂μ)
    simp_rw [integral_mul_const]
    exact h
  · simp_rw [fderiv_const_mul ha0, hsmul]
    rw [integral_smul_const]

/-- Acemoglu, §5.2, MS p. 186 (the converse of Theorem 5.2, stated in the text): with at least
two households whose demands (generated by utilities as in MWG) are differentiable in income, if
aggregate demand is invariant to every redistribution of income, then the indirect utilities
have (up to increasing transformations) the Gorman form `Aᵢ(p) + B(p) y` with a common `B > 0`.
From MWG Proposition 4.B.1 (necessity) and the invariance-implies-parallel-Engel-curves step. -/
theorem theorem_5_2_converse {N I : ℕ} (hI : 2 ≤ I) {us : Fin I → (Fin N → ℝ) → ℝ}
    {rs : Fin I → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant N) (us i) (rs i))
    (hu : ∀ i, ContinuousOn (us i) (nonnegOrthant N))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant N) (rs i))
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant N) (rs i)) {xs : Fin I → DemandFunction N}
    (hxs : ∀ i p w, PWDomain p w → xs i p w ∈ walrasianDemand (us i) p w)
    (hdiff : ∀ i p, StrictlyPositive p → ∀ w, 0 < w → DifferentiableAt ℝ (xs i p) w)
    (hinv : RedistributionInvariant xs) :
    ∃ (A : Fin I → (Fin N → ℝ) → ℝ) (B : (Fin N → ℝ) → ℝ), (∀ p, StrictlyPositive p → 0 < B p) ∧
      ∀ i p w p' w', PWDomain p w → PWDomain p' w' →
        (indirectUtility (us i) p w ≤ indirectUtility (us i) p' w' ↔
          A i p + B p * w ≤ A i p' + B p' * w') :=
  proposition_4_B_1_necessity hrep hu hlns hsc hxs (parallel_of_invariant hI hdiff hinv)

/-! ### Theorem 5.3 (normative representative household), restated -/

variable {H P : Type*}

/-- Utility of household `i` at the outcome `(p, y)` (prices, income distribution) under Gorman
preferences: `vⁱ(p, yⁱ) = aⁱ(p) + b(p) yⁱ`. -/
def repHH_gormanUtility (a : H → P → ℝ) (b : P → ℝ) (i : H) (ω : P × (H → ℝ)) : ℝ :=
  a i ω.1 + b ω.1 * ω.2 i

/-- The representative household's indirect utility `v(p, y) = ∑ᵢ aⁱ(p) + b(p) ∑ᵢ yⁱ`. -/
def repHH_repUtility [Fintype H] (a : H → P → ℝ) (b : P → ℝ) (ω : P × (H → ℝ)) : ℝ :=
  ∑ i, a i ω.1 + b ω.1 * ∑ i, ω.2 i

/-- Pareto optimality of an outcome in a feasible set `Ω` for the utilities `v`. -/
def repHH_ParetoOptimal (v : H → P × (H → ℝ) → ℝ) (Ω : Set (P × (H → ℝ)))
    (ω : P × (H → ℝ)) : Prop :=
  ω ∈ Ω ∧ ¬ ∃ ω' ∈ Ω, (∀ i, v i ω ≤ v i ω') ∧ ∃ i, v i ω < v i ω'

/-- Acemoglu, Theorem 5.3(1), MS p. 186, restated: with Gorman preferences and finitely many
households, any feasible outcome maximising the representative household's
`v(p, y) = ∑ᵢ aⁱ(p) + b(p) ∑ᵢ yⁱ` over the feasible set is Pareto optimal (since `v = ∑ᵢ vⁱ`). -/
theorem theorem_5_3_1 [Fintype H] (a : H → P → ℝ) (b : P → ℝ) (Ω : Set (P × (H → ℝ)))
    {ω : P × (H → ℝ)} (hω : ω ∈ Ω)
    (hmax : ∀ ω' ∈ Ω, repHH_repUtility a b ω' ≤ repHH_repUtility a b ω) :
    repHH_ParetoOptimal (repHH_gormanUtility a b) Ω ω := by
  refine ⟨hω, ?_⟩
  rintro ⟨ω', hω', hle, i, hlt⟩
  have hsum : ∀ ω'', repHH_repUtility a b ω'' = ∑ j, repHH_gormanUtility a b j ω'' := by
    intro ω''
    simp [repHH_repUtility, repHH_gormanUtility, sum_add_distrib, mul_sum]
  have := sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
  rw [← hsum, ← hsum] at this
  linarith [hmax ω' hω']

/-- The feasible outcomes when the constraints restrict incomes only through their total:
`{(p, y) : yⁱ ≥ 0 for all i, C(p, ∑ᵢ yⁱ)}` (the book's observation below (5.7)). -/
def repHH_totalConstraintSet [Fintype H] (C : P → ℝ → Prop) : Set (P × (H → ℝ)) :=
  {ω | (∀ i, 0 ≤ ω.2 i) ∧ C ω.1 (∑ i, ω.2 i)}

/-- Acemoglu, Theorem 5.3(2), MS p. 186, restated and with the hypothesis `b > 0` that the proof
needs: if `aⁱ(p) = aⁱ` does not depend on prices, `b(p) > 0`, and the feasible set depends on
incomes `yⁱ ≥ 0` only through their total, then every Pareto optimal outcome maximises the
representative household's `v(p, y) = ∑ᵢ aⁱ + b(p) ∑ᵢ yⁱ` over the feasible set. (If some
outcome had a higher `b(p')y'`, redistributing `y'` at `p'` would make everyone better off.) -/
theorem theorem_5_3_2 [Fintype H] [Nonempty H] (a : H → ℝ) (b : P → ℝ) (hb : ∀ p, 0 < b p)
    (C : P → ℝ → Prop) {ω : P × (H → ℝ)}
    (hPO : repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b)
      (repHH_totalConstraintSet C) ω) :
    ∀ ω' ∈ repHH_totalConstraintSet C,
      repHH_repUtility (fun i _ => a i) b ω' ≤ repHH_repUtility (fun i _ => a i) b ω := by
  classical
  intro ω' hω'
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨⟨hy0, -⟩, hnot⟩ := hPO
  obtain ⟨p, y⟩ := ω
  obtain ⟨p', y'⟩ := ω'
  simp only [repHH_repUtility] at hlt
  set n : ℝ := (Fintype.card H : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set ε := (b p' * ∑ i, y' i - b p * ∑ i, y i) / n with hε
  have hε0 : 0 < ε := div_pos (by linarith) hn0
  set y'' : H → ℝ := fun i => (b p * y i + ε) / b p' with hy''
  have hb' := hb p'
  have hsum'' : ∑ i, y'' i = ∑ i, y' i := by
    simp only [hy'', ← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    rw [← hn, hε]
    field_simp
    ring
  refine hnot ⟨(p', y''), ⟨fun i => ?_, ?_⟩, fun i => ?_, ?_⟩
  · exact div_nonneg (by nlinarith [hy0 i, hb p]) hb'.le
  · simp only
    rw [hsum'']
    exact hω'.2
  · simp only [repHH_gormanUtility, hy'']
    rw [mul_div_cancel₀ _ hb'.ne']
    linarith
  · obtain ⟨i⟩ := ‹Nonempty H›
    refine ⟨i, ?_⟩
    simp only [repHH_gormanUtility, hy'']
    rw [mul_div_cancel₀ _ hb'.ne']
    linarith

/-- Acemoglu, Theorem 5.3(2), MS p. 186: the hypothesis that `aⁱ` does not depend on prices
cannot be dropped. Two households, two price vectors (`false`, `true`), `b = 1`, aggregate income
`1`; `a(false) = (0, 0)`, `a(true) = (10, -5)`. The outcome `(false, (0, 1))` is Pareto optimal,
but the representative's utility there (`1`) is below that at `(true, (1, 0))` (`6`). -/
theorem theorem_5_3_2_nonconstant_a_fails :
    ∃ (a : Fin 2 → Bool → ℝ) (b : Bool → ℝ) (C : Bool → ℝ → Prop) (ω ω' : Bool × (Fin 2 → ℝ)),
      (∀ p, 0 < b p) ∧
      repHH_ParetoOptimal (repHH_gormanUtility a b) (repHH_totalConstraintSet C) ω ∧
      ω' ∈ repHH_totalConstraintSet C ∧ repHH_repUtility a b ω < repHH_repUtility a b ω' := by
  refine ⟨fun i p => if p then (if i = 0 then 10 else -5) else 0, fun _ => 1,
    fun _ Y => Y = 1, (false, ![0, 1]), (true, ![1, 0]), fun _ => one_pos, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨⟨p', y'⟩, ⟨hy0, hC⟩, hle, i, hlt⟩
    simp only [Fin.sum_univ_two] at hC
    have h0 := hle 0
    have h1 := hle 1
    cases p' <;> simp [repHH_gormanUtility] at h0 h1 hlt
    · fin_cases i <;> simp at hlt <;> linarith
    · have := hy0 0
      simp only at this
      linarith
  · refine ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
  · simp [repHH_repUtility, Fin.sum_univ_two]
    norm_num

/-- Acemoglu, Theorem 5.3, MS p. 186, proof: the book's constraint set for an exchange economy
with endowment `ω`, written on `(p, y)`: `p ≥ 0`, market clearing via Roy's identity
`-(∑ᵢ ∂aⁱ/∂p_j + (∂b/∂p_j) y) = b(p) ω_j`, and `p · ω = y`. It depends on incomes only through
`y = ∑ᵢ yⁱ`. -/
def repHH_bookConstraint {N : ℕ} {I : Type*} [Fintype I] (a : I → (Fin N → ℝ) → ℝ)
    (b : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ) (p : Fin N → ℝ) (Y : ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧
    (∀ j, -(∑ i, fderiv ℝ (a i) p (Pi.single j 1) + fderiv ℝ b p (Pi.single j 1) * Y) =
      b p * ω j) ∧ p ⬝ᵥ ω = Y

/-- Acemoglu, Theorem 5.3, MS p. 186, for the book's exchange economy with price-independent
`aⁱ` and `b > 0`: an outcome maximising `v` on the book's constraint set is Pareto optimal, and
every Pareto optimum maximises `v`. -/
theorem theorem_5_3_book {N : ℕ} {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
    (b : (Fin N → ℝ) → ℝ) (hb : ∀ p, 0 < b p) (ω₀ : Fin N → ℝ) (o : (Fin N → ℝ) × (I → ℝ)) :
    let Ω := repHH_totalConstraintSet (repHH_bookConstraint (fun i _ => a i) b ω₀)
    (o ∈ Ω → (∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤
        repHH_repUtility (fun i _ => a i) b o) →
      repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o) ∧
    (repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o →
      ∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) :=
  ⟨fun ho hmax => theorem_5_3_1 _ b _ ho hmax, fun hPO => theorem_5_3_2 a b hb _ hPO⟩

/-- Acemoglu, Exercise 5.4, MS p. 212: Theorem 5.3 with production. With a production set
`Yₚ`, the constraints become market clearing `-(∂b/∂p_j) y = b(p)(ω_j + z_j)` (Roy's identity;
`∂aⁱ/∂p_j = 0` as `aⁱ` is constant) for some feasible net supply `z`, and `y = p · (ω + z)`;
they still restrict incomes only through their total, so both parts of `theorem_5_3_book`
hold. -/
theorem exercise_5_4 {N : ℕ} {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
    (b : (Fin N → ℝ) → ℝ) (hb : ∀ p, 0 < b p) (ω₀ : Fin N → ℝ) (Yp : Set (Fin N → ℝ))
    (o : (Fin N → ℝ) × (I → ℝ)) :
    let C : (Fin N → ℝ) → ℝ → Prop := fun p Y => (∀ j, 0 ≤ p j) ∧ ∃ z ∈ Yp,
      (∀ j, -(fderiv ℝ b p (Pi.single j 1) * Y) = b p * (ω₀ j + z j)) ∧
        p ⬝ᵥ (ω₀ + z) = Y
    let Ω := repHH_totalConstraintSet (H := I) C
    (o ∈ Ω → (∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤
        repHH_repUtility (fun i _ => a i) b o) →
      repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o) ∧
    (repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b) Ω o →
      ∀ o' ∈ Ω, repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) :=
  ⟨fun ho hmax => theorem_5_3_1 _ b _ ho hmax, fun hPO => theorem_5_3_2 a b hb _ hPO⟩

/-- Acemoglu, Exercise 5.5, MS p. 212 (partial): Theorem 5.3 with a continuum of commodities.
Prices are functions `p : [0, 1] → ℝ` (any price space works); for any market-clearing
predicate `C(p, y)` that restricts incomes only through their total, both parts of Theorem 5.3
hold. (Deriving `C` from Roy's identity in a function space is not formalised.) -/
theorem exercise_5_5 {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
    (b : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ) (hb : ∀ p, 0 < b p)
    (C : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ → Prop) (o : (Set.Icc (0 : ℝ) 1 → ℝ) × (I → ℝ)) :
    (o ∈ repHH_totalConstraintSet C → (∀ o' ∈ repHH_totalConstraintSet C,
        repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) →
      repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b)
        (repHH_totalConstraintSet C) o) ∧
    (repHH_ParetoOptimal (repHH_gormanUtility (fun i _ => a i) b)
        (repHH_totalConstraintSet C) o →
      ∀ o' ∈ repHH_totalConstraintSet C,
        repHH_repUtility (fun i _ => a i) b o' ≤ repHH_repUtility (fun i _ => a i) b o) :=
  ⟨fun ho hmax => theorem_5_3_1 _ b _ ho hmax, fun hPO => theorem_5_3_2 a b hb _ hPO⟩

/-! ### Exercise 5.11 -/

/-- Optimal saving `s ∈ (0, y)` of a household with log utility `log(y - s) + β log(R s)`. -/
def repHH_IsOptSaving (β R y s : ℝ) : Prop :=
  0 < s ∧ s < y ∧ ∀ s' : ℝ, 0 < s' → s' < y →
    Real.log (y - s') + β * Real.log (R * s') ≤ Real.log (y - s) + β * Real.log (R * s)

/-- Acemoglu, Exercise 5.11, MS p. 213: with log utility, `β, R, y > 0`, the optimal saving is
unique and equals `s = β y/(1 + β)`. -/
theorem repHH_isOptSaving_iff {β R y : ℝ} (hβ : 0 < β) (hR : 0 < R) (hy : 0 < y) (s : ℝ) :
    repHH_IsOptSaving β R y s ↔ s = β * y / (1 + β) := by
  set ss := β * y / (1 + β) with hss
  have hss0 : 0 < ss := by positivity
  have hssy : ss < y := by rw [hss, div_lt_iff₀ (by linarith)]; nlinarith
  -- the value at any `s'` is at most the value at `ss`, strictly if `s' ≠ ss`
  have key : ∀ s', 0 < s' → s' < y → s' ≠ ss →
      Real.log (y - s') + β * Real.log (R * s') < Real.log (y - ss) + β * Real.log (R * ss) := by
    intro s' h0 h1 hne
    have hA : Real.log ((y - s') / (y - ss)) ≤ (y - s') / (y - ss) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have hB : Real.log (s' / ss) < s' / ss - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos h0 hss0) (by
        intro h; exact hne (by field_simp at h; linarith))
    rw [Real.log_div (by linarith) (by linarith)] at hA
    rw [Real.log_div h0.ne' hss0.ne'] at hB
    have hlogR : Real.log (R * s') - Real.log (R * ss) = Real.log s' - Real.log ss := by
      rw [Real.log_mul hR.ne' h0.ne', Real.log_mul hR.ne' hss0.ne']; ring
    have hiden : (y - s') / (y - ss) - 1 + β * (s' / ss - 1) = 0 := by
      rw [hss]; field_simp; ring
    nlinarith
  constructor
  · rintro ⟨h0, h1, hopt⟩
    by_contra hne
    exact absurd (hopt ss hss0 hssy) (not_le.2 (key s h0 h1 hne))
  · rintro rfl
    refine ⟨hss0, hssy, fun s' h0 h1 => ?_⟩
    by_cases h : s' = ss
    · rw [h]
    · exact (key s' h0 h1 h).le

/-- Acemoglu, Exercise 5.11, MS p. 213: `N_A` households with discount factor `β_A` and `N_B`
with `β_B ≠ β_A`, log utility, incomes `y_A`, `y_B` and gross return `R`. Whatever optimal
savings the households choose, aggregate saving `N_A s_A + N_B s_B` is not a function of aggregate
income `N_A y_A + N_B y_B`: the economy admits no representative household. -/
theorem exercise_5_11 {βA βB R NA NB : ℝ} (hA : 0 < βA) (hB : 0 < βB) (hne : βB ≠ βA)
    (hR : 0 < R) (hNA : 0 < NA) (hNB : 0 < NB) (sA sB : ℝ → ℝ)
    (hsA : ∀ y, 0 < y → repHH_IsOptSaving βA R y (sA y))
    (hsB : ∀ y, 0 < y → repHH_IsOptSaving βB R y (sB y)) :
    ¬ ∃ Φ : ℝ → ℝ, ∀ yA yB, 0 < yA → 0 < yB → NA * sA yA + NB * sB yB = Φ (NA * yA + NB * yB) := by
  rintro ⟨Φ, hΦ⟩
  have e := fun y hy => (repHH_isOptSaving_iff hA hR hy (sA y)).1 (hsA y hy)
  have f := fun y hy => (repHH_isOptSaving_iff hB hR hy (sB y)).1 (hsB y hy)
  have h1 := hΦ (2 / NA) (1 / NB) (by positivity) (by positivity)
  have h2 := hΦ (1 / NA) (2 / NB) (by positivity) (by positivity)
  have htot : NA * (2 / NA) + NB * (1 / NB) = NA * (1 / NA) + NB * (2 / NB) := by
    field_simp; ring
  rw [htot, ← h2, e _ (by positivity), f _ (by positivity), e _ (by positivity),
    f _ (by positivity)] at h1
  have hkey : βA / (1 + βA) = βB / (1 + βB) := by
    field_simp at h1 ⊢
    nlinarith
  apply hne
  field_simp at hkey
  linarith

/-- Acemoglu, Exercise 5.11, MS p. 213, the positive case: with a common discount factor,
aggregate saving is the function `Y ↦ βY/(1 + β)` of aggregate income. -/
theorem exercise_5_11_equal_discount {β R NA NB : ℝ} (hβ : 0 < β) (hR : 0 < R) (sA sB : ℝ → ℝ)
    (hsA : ∀ y, 0 < y → repHH_IsOptSaving β R y (sA y))
    (hsB : ∀ y, 0 < y → repHH_IsOptSaving β R y (sB y)) :
    ∀ yA yB, 0 < yA → 0 < yB →
      NA * sA yA + NB * sB yB = β * (NA * yA + NB * yB) / (1 + β) := by
  intro yA yB hyA hyB
  rw [(repHH_isOptSaving_iff hβ hR hyA _).1 (hsA yA hyA),
    (repHH_isOptSaving_iff hβ hR hyB _).1 (hsB yB hyB)]
  field_simp

end RepresentativeHousehold

end Acemoglu.Foundations
