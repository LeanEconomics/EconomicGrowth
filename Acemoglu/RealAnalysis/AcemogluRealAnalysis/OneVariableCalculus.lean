/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor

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
