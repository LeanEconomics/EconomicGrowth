/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.DownsUniform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.CDF

/-!
# Probabilistic voting (Acemoglu, Section 22.6.7.1)

Acemoglu, *Introduction to Modern Economic Growth*, Section 22.6.7.1 (pp. 989–992) and
Exercise 22.30 (p. 1018).

Groups `g : ι` (finite) with population shares `λ g`, indirect utilities `U g : E → ℝ` on a
real normed space of policies (`ℝ^K` in the book), and ideological shocks with CDF `H g`
(density `h g`). Party `A`'s expected vote share is (22.44)
`π_A(pA, pB) = ∑ λ g H g (U g pA − U g pB)`; party `B` minimises it.

* (22.43): `equation_22_43`, the share of a group voting for `A` is `H(U(pA) − U(pB))` when the
  ideological shock has no atom.
* (22.45): `equation_22_45`, the first-order condition of a symmetric equilibrium at an
  interior policy; it is the first-order condition of the weighted welfare (22.46)
  (`equation_22_46_foc`).
* Theorem 22.7 corrected: `theorem_22_7` (with concavity of the weighted welfare on a convex
  policy set). As printed ("`p*` maximizes (22.46)") it is false:
  `theorem_22_7_printed_false` (two policies, two groups, a smooth CDF).
* Exercise 22.30: (1) second-order necessary condition, along every direction (the quadratic
  form of the book's matrix, whose `D²U` is the Hessian, printed "Jacobian"):
  `exercise_22_30_1`; (2) a sufficient condition (concavity of both parties' objectives):
  `exercise_22_30_2`; (3) concavity of `H ∘ u` for all concave `u` forces `H` to be both
  concave and convex (`exercise_22_30_3`), which no CDF on `(−∞, ∞)` is
  (`exercise_22_30_3_no_cdf`); with `H` affine on the relevant range (a uniform distribution
  there) the objective is concave (`exercise_22_30_3_uniform`).
-/

namespace Acemoglu.PoliticalEconomy

open Filter Topology Set

section Basics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Acemoglu, (22.44), MS p. 991: party `A`'s expected vote share. -/
noncomputable def probVoting_voteShareA (lam : ι → ℝ) (H : ι → ℝ → ℝ) (U : ι → E → ℝ)
    (pA pB : E) : ℝ :=
  ∑ g, lam g * H g (U g pA - U g pB)

/-- Acemoglu, Theorem 22.7, MS p. 991: `p` is a pure-strategy symmetric equilibrium on the
policy set `P`: `p` maximises `A`'s vote share against `p`, and minimises it (maximises `B`'s
share `1 − π_A`) against `p`. -/
def probVoting_IsSymmetricEqm (P : Set E) (lam : ι → ℝ) (H : ι → ℝ → ℝ) (U : ι → E → ℝ)
    (p : E) : Prop :=
  p ∈ P ∧ (∀ q ∈ P, probVoting_voteShareA lam H U q p ≤ probVoting_voteShareA lam H U p p) ∧
    ∀ q ∈ P, probVoting_voteShareA lam H U p p ≤ probVoting_voteShareA lam H U p q

/-- Acemoglu, (22.46), MS p. 991: the weighted utilitarian welfare `∑ χ g λ g U g p`. -/
noncomputable def probVoting_welfare (χ lam : ι → ℝ) (U : ι → E → ℝ) (p : E) : ℝ :=
  ∑ g, χ g * lam g * U g p

/-- A concave function with zero derivative at a point of a convex set is maximised there. -/
theorem probVoting_concave_max {f : E → ℝ} {P : Set E}
    (hf : ConcaveOn ℝ P f) {x : E} (hx : x ∈ P) (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) :
    ∀ y ∈ P, f y ≤ f x := by
  intro y hy
  set v := y - x
  have hg : HasDerivAt (fun t : ℝ => f (x + t • v)) 0 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hd hl (by simp)
    rw [zero_apply] at this
    exact this
  have hlim := hg.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      f y - f x ≤ t⁻¹ • (f (x + (0 + t) • v) - f (x + (0 : ℝ) • v)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hc := hf.2 hx hy (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring : 1 - t + t = 1)
    have e : (1 - t) • x + t • y = x + t • v := by
      simp only [v, smul_sub, sub_smul, one_smul]
      abel
    rw [e, smul_eq_mul, smul_eq_mul] at hc
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht0]
    nlinarith
  have := ge_of_tendsto hlim hev
  linarith

/-- **(22.43)** (Acemoglu, MS p. 990): if a group's ideological shock `σ` has distribution `μ`
with no atom at `d = U(pA) − U(pB)`, the expected vote for `A` of a member (`1` if `d > σ`,
`1/2` if `d = σ`, `0` if `d < σ`) is the CDF `H(d)`. -/
noncomputable def probVoting_vote (d σ : ℝ) : ℝ := if σ < d then 1 else if σ = d then 1 / 2 else 0

theorem equation_22_43 (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (d : ℝ) (h : μ {d} = 0) :
    ∫ σ, probVoting_vote d σ ∂μ = ProbabilityTheory.cdf μ d := by
  have hae : (fun σ => probVoting_vote d σ) =ᵐ[μ] (Iio d).indicator (fun _ => (1 : ℝ)) := by
    have : ∀ᵐ σ ∂μ, σ ≠ d := by
      rw [MeasureTheory.ae_iff]
      simpa using h
    filter_upwards [this] with σ hσ
    unfold probVoting_vote
    by_cases hlt : σ < d
    · simp [hlt]
    · simp [hlt, hσ]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Iio,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, ProbabilityTheory.cdf_eq_real,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.measure_congr (MeasureTheory.Iio_ae_eq_Iic' h)]

end Basics

section Theorem227

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `A`'s vote share in its own platform. -/
theorem probVoting_hasFDerivAt_voteShareA {lam : ι → ℝ} {H h : ι → ℝ → ℝ} {U : ι → E → ℝ}
    {DU : ι → E →L[ℝ] ℝ} {p pB : E} (hH : ∀ g x, HasDerivAt (H g) (h g x) x)
    (hU : ∀ g, HasFDerivAt (U g) (DU g) p) :
    HasFDerivAt (fun q => probVoting_voteShareA lam H U q pB)
      (∑ g, (lam g * h g (U g p - U g pB)) • DU g) p := by
  unfold probVoting_voteShareA
  refine HasFDerivAt.fun_sum fun g _ => ?_
  have h1 := (hH g (U g p - U g pB)).comp_hasFDerivAt p ((hU g).sub_const (U g pB))
  have h2 := h1.const_mul (lam g)
  rw [smul_smul] at h2
  exact h2

/-- **(22.45)** (Acemoglu, MS p. 991): at a symmetric equilibrium `p` in the interior of the
policy set, with differentiable utilities and CDFs with densities `h g`, the first-order
condition `∑ λ g h g (0) DU g (p) = 0` holds. -/
theorem equation_22_45 {P : Set E} {lam : ι → ℝ} {H h : ι → ℝ → ℝ} {U : ι → E → ℝ}
    {DU : ι → E →L[ℝ] ℝ} {p : E} (heq : probVoting_IsSymmetricEqm P lam H U p)
    (hint : P ∈ 𝓝 p) (hH : ∀ g x, HasDerivAt (H g) (h g x) x)
    (hU : ∀ g, HasFDerivAt (U g) (DU g) p) :
    ∑ g, (lam g * h g 0) • DU g = 0 := by
  have hd := probVoting_hasFDerivAt_voteShareA (lam := lam) (pB := p) hH hU
  simp only [sub_self] at hd
  have hmax : IsLocalMax (fun q => probVoting_voteShareA lam H U q p) p :=
    IsMaxOn.isLocalMax (fun q hq => heq.2.1 q hq) hint
  rw [← hd.fderiv]
  exact hmax.fderiv_eq_zero

/-- **(22.45)–(22.46)** (Acemoglu, MS p. 991): (22.45) is the first-order condition of the
weighted welfare (22.46) with `χ g = h g (0)`. -/
theorem equation_22_46_foc {lam χ : ι → ℝ} {U : ι → E → ℝ} {DU : ι → E →L[ℝ] ℝ} {p : E}
    (hU : ∀ g, HasFDerivAt (U g) (DU g) p) :
    HasFDerivAt (probVoting_welfare χ lam U) (∑ g, (lam g * χ g) • DU g) p := by
  unfold probVoting_welfare
  refine HasFDerivAt.fun_sum fun g _ => ?_
  convert (hU g).const_mul (χ g * lam g) using 1
  rw [mul_comm (χ g) (lam g)]

/-- **Theorem 22.7 (Probabilistic Voting Theorem)** (Acemoglu, MS p. 991), corrected: if a pure
strategy symmetric equilibrium `p` lies in the interior of a convex policy set, utilities are
differentiable, the CDFs have densities `h g`, and the weighted welfare (22.46) with
`χ g = h g (0)` is concave on the policy set, then `p` maximises (22.46). (Without concavity,
`p` is only a critical point of (22.46): `equation_22_45`, `equation_22_46_foc`.) -/
theorem theorem_22_7 {P : Set E} {lam : ι → ℝ} {H h : ι → ℝ → ℝ} {U : ι → E → ℝ}
    {DU : ι → E →L[ℝ] ℝ} {p : E} (heq : probVoting_IsSymmetricEqm P lam H U p)
    (hint : P ∈ 𝓝 p) (hH : ∀ g x, HasDerivAt (H g) (h g x) x)
    (hU : ∀ g, HasFDerivAt (U g) (DU g) p)
    (hconc : ConcaveOn ℝ P (probVoting_welfare (fun g => h g 0) lam U)) :
    ∀ q ∈ P, probVoting_welfare (fun g => h g 0) lam U q ≤
      probVoting_welfare (fun g => h g 0) lam U p := by
  have hfoc := equation_22_45 heq hint hH hU
  have hd := equation_22_46_foc (χ := fun g => h g 0) (lam := lam) hU
  rw [hfoc] at hd
  exact probVoting_concave_max hconc heq.1 hd

end Theorem227

section Counterexample

/-- A smooth CDF on `(−∞, ∞)`: `H₀(x) = (1 + x / √(1 + x²)) / 2`. -/
noncomputable def probVoting_H0 (x : ℝ) : ℝ := (1 + x / Real.sqrt (1 + x ^ 2)) / 2

/-- Its density `h₀(x) = 1 / (2 (1 + x²)^{3/2})`. -/
noncomputable def probVoting_h0 (x : ℝ) : ℝ := 1 / (2 * ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))

theorem probVoting_H0_hasDerivAt (x : ℝ) : HasDerivAt probVoting_H0 (probVoting_h0 x) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 hpos
  have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have hsq := hq.sqrt hpos.ne'
  have hdiv := (hasDerivAt_id x).div hsq hs.ne'
  have hfin := (hdiv.const_add 1).div_const 2
  convert hfin using 1
  · funext y
    simp only [probVoting_H0, Pi.div_apply, id]
  · have e : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
    simp only [id, probVoting_h0]
    rw [e]
    field_simp
    rw [e]
    ring

theorem probVoting_h0_pos (x : ℝ) : 0 < probVoting_h0 x := by
  unfold probVoting_h0
  have : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem probVoting_H0_strictMono : StrictMono probVoting_H0 :=
  strictMono_of_deriv_pos fun x => by
    rw [(probVoting_H0_hasDerivAt x).deriv]
    exact probVoting_h0_pos x

/-- `x / √(1 + x²) = 1 / √(1 + 1/x²)` for `x > 0`. -/
theorem probVoting_ratio_pos {x : ℝ} (hx : 0 < x) :
    x / Real.sqrt (1 + x ^ 2) = (Real.sqrt (x⁻¹ ^ 2 + 1))⁻¹ := by
  have e : 1 + x ^ 2 = x ^ 2 * (x⁻¹ ^ 2 + 1) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have : 0 < Real.sqrt (x⁻¹ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem probVoting_H0_atTop : Tendsto probVoting_H0 atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ => (Real.sqrt (x⁻¹ ^ 2 + 1))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x⁻¹ ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
      ((tendsto_inv_atTop_zero.pow 2).add_const 1)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    have h3 := h2.inv₀ (by norm_num)
    simpa using h3
  have hev : (fun x : ℝ => (Real.sqrt (x⁻¹ ^ 2 + 1))⁻¹) =ᶠ[atTop]
      fun x => x / Real.sqrt (1 + x ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [probVoting_ratio_pos hx]
  have := ((hlim.congr' hev).const_add 1).div_const 2
  unfold probVoting_H0
  convert this using 2
  norm_num

theorem probVoting_H0_neg (x : ℝ) : probVoting_H0 (-x) = 1 - probVoting_H0 x := by
  unfold probVoting_H0
  rw [neg_sq]
  ring

theorem probVoting_H0_atBot : Tendsto probVoting_H0 atBot (𝓝 0) := by
  have h := (probVoting_H0_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  have e : (fun x => 1 - (probVoting_H0 ∘ Neg.neg) x) = probVoting_H0 := by
    funext x
    simp only [Function.comp, probVoting_H0_neg]
    ring
  rw [e] at h
  simpa using h

theorem probVoting_H0_val {x r : ℝ} (hr : 0 < r) (hx : r ^ 2 = 1 + x ^ 2) :
    probVoting_H0 x = (1 + x / r) / 2 := by
  unfold probVoting_H0
  rw [hx.symm, Real.sqrt_sq hr.le]

/-- **Theorem 22.7** (Acemoglu, MS p. 991) as printed is false: two policies `P = {0, 1}`, two
groups with shares `1/3, 2/3`, utilities `U₁(p) = (12/5) p`, `U₂(p) = −(3/4) p`, and the smooth
CDF `H₀` (density `h₀`, `h₀(0) = 1/2`) for both. The policy `0` is a pure-strategy symmetric
equilibrium, but it does not maximise the weighted welfare (22.46), which is larger at `1`. -/
theorem theorem_22_7_printed_false :
    ¬∀ (P : Set ℝ) (lam : Fin 2 → ℝ) (H h : Fin 2 → ℝ → ℝ) (U : Fin 2 → ℝ → ℝ) (p : ℝ),
      (∀ g, StrictMono (H g)) → (∀ g, Tendsto (H g) atTop (𝓝 1)) →
      (∀ g, Tendsto (H g) atBot (𝓝 0)) → (∀ g x, HasDerivAt (H g) (h g x) x) →
      (∀ g, 0 ≤ lam g) → ∑ g, lam g = 1 →
      probVoting_IsSymmetricEqm P lam H U p →
      ∀ q ∈ P, probVoting_welfare (fun g => h g 0) lam U q ≤
        probVoting_welfare (fun g => h g 0) lam U p := by
  intro hclaim
  have hv1 : probVoting_H0 (12 / 5) = (1 + 12 / 13) / 2 := by
    rw [probVoting_H0_val (r := 13 / 5) (by norm_num) (by norm_num)]
    norm_num
  have hv2 : probVoting_H0 (-(3 / 4)) = (1 - 3 / 5) / 2 := by
    rw [probVoting_H0_val (r := 5 / 4) (by norm_num) (by norm_num)]
    norm_num
  have hv3 : probVoting_H0 (-(12 / 5)) = (1 - 12 / 13) / 2 := by
    rw [probVoting_H0_neg, hv1]
    ring
  have hv4 : probVoting_H0 (3 / 4) = (1 + 3 / 5) / 2 := by
    have := probVoting_H0_neg (3 / 4)
    rw [hv2] at this
    linarith
  have hv0 : probVoting_H0 0 = 1 / 2 := by simp [probVoting_H0]
  have h00 : probVoting_h0 0 = 1 / 2 := by simp [probVoting_h0]
  let U : Fin 2 → ℝ → ℝ := ![fun p => 12 / 5 * p, fun p => -(3 / 4) * p]
  let lam : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hshare : ∀ a b : ℝ, probVoting_voteShareA lam (fun _ => probVoting_H0) U a b =
      1 / 3 * probVoting_H0 (12 / 5 * a - 12 / 5 * b) +
        2 / 3 * probVoting_H0 (-(3 / 4) * a - -(3 / 4) * b) := by
    intro a b
    simp [probVoting_voteShareA, Fin.sum_univ_two, U, lam]
  have heq : probVoting_IsSymmetricEqm {0, 1} lam (fun _ => probVoting_H0) U 0 := by
    refine ⟨by simp, fun q hq => ?_, fun q hq => ?_⟩ <;>
      rcases hq with rfl | rfl <;> simp only [hshare] <;> norm_num [hv0, hv1, hv2, hv3, hv4]
  have := hclaim {0, 1} lam (fun _ => probVoting_H0) (fun _ => probVoting_h0) U 0
    (fun _ => probVoting_H0_strictMono) (fun _ => probVoting_H0_atTop)
    (fun _ => probVoting_H0_atBot) (fun _ x => probVoting_H0_hasDerivAt x)
    (fun g => by fin_cases g <;> norm_num [lam]) (by simp [lam, Fin.sum_univ_two]; norm_num)
    heq 1 (by simp)
  simp only [probVoting_welfare, Fin.sum_univ_two, U, lam, h00] at this
  norm_num at this

end Counterexample

section Exercise2230

/-- A local maximum with a second derivative has a non-positive second derivative. -/
theorem probVoting_second_deriv_nonpos {g g' : ℝ → ℝ} {g'' : ℝ} (hmax : IsLocalMax g 0)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' 0) : g'' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have h0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero (hg 0)
  have hlim := hg'.tendsto_slope_zero_right
  have hpos' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (g' (0 + t) - g' 0) :=
    hlim.eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpos'
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0 := hmax
  rw [Metric.eventually_nhds_iff] at hloc
  obtain ⟨ε, hε, hε'⟩ := hloc
  set t := min δ ε / 2 with ht
  have hδ0 : 0 < δ := hδ
  have htpos : 0 < t := by have := lt_min hδ0 hε; rw [ht]; linarith
  have htδ : t < δ := by rw [ht]; linarith [min_le_left δ ε]
  have htε : t < ε := by rw [ht]; linarith [min_le_right δ ε]
  obtain ⟨c, ⟨hc0, hct⟩, hc⟩ := exists_hasDerivAt_eq_slope g g' htpos
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have hgc : 0 < g' c := by
    have := hδ' ⟨hc0, by linarith⟩
    simp only [mem_ofPred_eq, zero_add, h0, sub_zero, smul_eq_mul] at this
    exact (pos_iff_pos_of_mul_pos this).1 (inv_pos.2 hc0)
  have hgt : g t ≤ g 0 := hε' (by rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; exact htε)
  rw [hc] at hgc
  have : 0 < g t - g 0 := by
    have := (div_pos_iff.1 hgc)
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · linarith
  linarith

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a symmetric equilibrium in the interior of the policy set, `A`'s vote share along any
line `t ↦ p + t v` has a local maximum at `t = 0`. -/
theorem probVoting_localMax_line {P : Set E} {lam : ι → ℝ} {H : ι → ℝ → ℝ} {U : ι → E → ℝ}
    {p : E} (heq : probVoting_IsSymmetricEqm P lam H U p) (hint : P ∈ 𝓝 p) (v : E) :
    IsLocalMax (fun t : ℝ => probVoting_voteShareA lam H U (p + t • v) p) 0 := by
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  have hmem : (fun t : ℝ => p + t • v) ⁻¹' P ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hint)
  filter_upwards [hmem] with t ht
  simpa using heq.2.1 _ ht

/-- **Exercise 22.30(1)** (Acemoglu, MS p. 1018): the second-order necessary condition. Write
`u g t = U g (p + t v)` for a direction `v` (so `u g' 0 = DU g (p) v` and
`u g'' 0 = vᵀ D²U g (p) v`, with `D²U` the Hessian, printed "Jacobian"). At a symmetric
equilibrium in the interior of the policy set,
`∑ λ g (h g (0) u g'' 0 + h' g (0) (u g' 0)²) ≤ 0`: the book's matrix is negative
semidefinite. -/
theorem exercise_22_30_1 {P : Set E} {lam : ι → ℝ} {H h : ι → ℝ → ℝ} {h' : ι → ℝ}
    {U : ι → E → ℝ} {p : E} (heq : probVoting_IsSymmetricEqm P lam H U p) (hint : P ∈ 𝓝 p)
    (v : E) {u' : ι → ℝ → ℝ} {u'' : ι → ℝ} (hH : ∀ g x, HasDerivAt (H g) (h g x) x)
    (hh : ∀ g, HasDerivAt (h g) (h' g) 0)
    (hu : ∀ g t, HasDerivAt (fun s : ℝ => U g (p + s • v)) (u' g t) t)
    (hu' : ∀ g, HasDerivAt (u' g) (u'' g) 0) :
    ∑ g, lam g * (h g 0 * u'' g + h' g * u' g 0 ^ 2) ≤ 0 := by
  set u : ι → ℝ → ℝ := fun g s => U g (p + s • v)
  have hd1 : ∀ t, HasDerivAt (fun s => probVoting_voteShareA lam H U (p + s • v) p)
      (∑ g, lam g * (h g (u g t - u g 0) * u' g t)) t := by
    intro t
    unfold probVoting_voteShareA
    refine HasDerivAt.fun_sum fun g _ => ?_
    have := ((hH g (u g t - u g 0)).comp t ((hu g t).sub_const (u g 0))).const_mul (lam g)
    simpa [u] using this
  have hd2 : HasDerivAt (fun t => ∑ g, lam g * (h g (u g t - u g 0) * u' g t))
      (∑ g, lam g * (h g 0 * u'' g + h' g * u' g 0 ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun g _ => ?_
    have hin : HasDerivAt (fun t => u g t - u g 0) (u' g 0) 0 := (hu g 0).sub_const _
    have hc : HasDerivAt (fun t => h g (u g t - u g 0)) (h' g * u' g 0) 0 := by
      have hh0 : HasDerivAt (h g) (h' g) (u g 0 - u g 0) := by rw [sub_self]; exact hh g
      exact hh0.comp 0 hin
    have := (hc.mul (hu' g)).const_mul (lam g)
    convert this using 1
    simp only [sub_self]
    ring
  exact probVoting_second_deriv_nonpos (probVoting_localMax_line heq hint v) hd1 hd2

/-- **Exercise 22.30(2)** (Acemoglu, MS p. 1018), a sufficient condition: on a convex policy set,
if `A`'s vote share against `p` is concave in `A`'s platform, `A`'s vote share with platform
`p` is convex in `B`'s platform, and the first-order condition (22.45) holds at `p` (with
differentiable utilities and CDFs with densities), then `p` is a symmetric equilibrium. (A local
condition such as the matrix of part (1) being negative definite gives only local optimality.) -/
theorem exercise_22_30_2 {P : Set E} {lam : ι → ℝ} {H h : ι → ℝ → ℝ} {U : ι → E → ℝ}
    {DU : ι → E →L[ℝ] ℝ} {p : E} (hp : p ∈ P)
    (hH : ∀ g x, HasDerivAt (H g) (h g x) x) (hU : ∀ g, HasFDerivAt (U g) (DU g) p)
    (hfoc : ∑ g, (lam g * h g 0) • DU g = 0)
    (hA : ConcaveOn ℝ P fun q => probVoting_voteShareA lam H U q p)
    (hB : ConvexOn ℝ P fun q => probVoting_voteShareA lam H U p q) :
    probVoting_IsSymmetricEqm P lam H U p := by
  refine ⟨hp, ?_, ?_⟩
  · have hd := probVoting_hasFDerivAt_voteShareA (lam := lam) (pB := p) hH hU
    simp only [sub_self] at hd
    rw [hfoc] at hd
    exact probVoting_concave_max hA hp hd
  · have hd : HasFDerivAt (fun q => -probVoting_voteShareA lam H U p q) (0 : E →L[ℝ] ℝ) p := by
      unfold probVoting_voteShareA
      have : HasFDerivAt (fun q => ∑ g, lam g * H g (U g p - U g q))
          (∑ g, (lam g * h g (U g p - U g p)) • -DU g) p := by
        refine HasFDerivAt.fun_sum fun g _ => ?_
        have h1 := (hH g (U g p - U g p)).comp_hasFDerivAt p ((hU g).const_sub (U g p))
        have h2 := h1.const_mul (lam g)
        rw [smul_smul] at h2
        exact h2
      have h3 := this.neg
      simp only [sub_self, smul_neg, Finset.sum_neg_distrib, neg_neg, hfoc] at h3
      exact h3
    intro q hq
    have := probVoting_concave_max hB.neg hp hd q hq
    simp only [Pi.neg_apply] at this
    linarith

/-- **Exercise 22.30(3)** (Acemoglu, MS p. 1018): if, for every concave `u : ℝ → ℝ` (one group,
one policy dimension, opponent's utility normalised to `0`), party `A`'s objective `H ∘ u` and
party `B`'s objective `z ↦ 1 − H(−u z)` are concave, then `H` is both concave and convex on `ℝ`
(take `u = id`), i.e. affine: a uniform distribution. -/
theorem exercise_22_30_3 {H : ℝ → ℝ}
    (hA : ∀ u : ℝ → ℝ, ConcaveOn ℝ univ u → ConcaveOn ℝ univ (H ∘ u))
    (hB : ∀ u : ℝ → ℝ, ConcaveOn ℝ univ u → ConcaveOn ℝ univ fun z => 1 - H (-u z)) :
    ConcaveOn ℝ univ H ∧ ConvexOn ℝ univ H := by
  refine ⟨hA id (concaveOn_id convex_univ), ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩⟩
  have h := (hB id (concaveOn_id convex_univ)).2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [id, smul_eq_mul, neg_neg] at h ⊢
  have e : -(a * -x + b * -y) = a * x + b * y := by ring
  rw [e] at h
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

/-- **Exercise 22.30(3)** (Acemoglu, MS p. 1018): no CDF on `(−∞, ∞)` is both concave and
convex (it would be affine and bounded, hence constant), so the condition of
`exercise_22_30_3` cannot be met by any of the distributions `H g` of Theorem 22.7; the book's
"only if all `H g` are uniform" must be read on a bounded range of utility differences
(`exercise_22_30_3_uniform`). -/
theorem exercise_22_30_3_no_cdf {H : ℝ → ℝ} (hc : ConcaveOn ℝ univ H) (hv : ConvexOn ℝ univ H)
    (htop : Tendsto H atTop (𝓝 1)) (hbot : Tendsto H atBot (𝓝 0)) : False := by
  have haff : ∀ x y : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      H (a * x + b * y) = a * H x + b * H y := fun x y a b ha hb hab => by
    have h1 := hc.2 (mem_univ x) (mem_univ y) ha hb hab
    have h2 := hv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1 h2
    linarith
  -- `H` is monotone in the limit sense: compare `H 0` with large and small arguments
  set s := H 1 - H 0
  have hline : ∀ x : ℝ, 1 ≤ x → H x = H 0 + x * s := by
    intro x hx
    have := haff 0 x (1 - 1 / x) (1 / x) (by
      have : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; exact hx
      linarith) (by positivity) (by ring)
    have e : (1 - 1 / x) * 0 + 1 / x * x = 1 := by
      rw [mul_zero, zero_add, one_div, inv_mul_cancel₀ (by linarith)]
    rw [e] at this
    simp only [s]
    field_simp at this ⊢
    linarith
  have hline' : ∀ x : ℝ, x ≤ -1 → H x = H 0 + x * s := by
    intro x hx
    have hx' : 0 < 1 - x := by linarith
    have := haff x 1 (1 / (1 - x)) (-x / (1 - x)) (by positivity)
      (div_nonneg (by linarith) hx'.le) (by field_simp; ring)
    have e : 1 / (1 - x) * x + -x / (1 - x) * 1 = 0 := by field_simp; ring
    rw [e] at this
    simp only [s]
    field_simp at this ⊢
    linarith
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : Tendsto (fun x => H 0 + x * s) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg hs)
    have h2 := htop.congr' (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      exact hline x hx)
    exact not_tendsto_nhds_of_tendsto_atBot this 1 h2
  · have h1 : Tendsto H atTop (𝓝 (H 0)) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [hline x hx, hs, mul_zero, add_zero])
    have h2 : Tendsto H atBot (𝓝 (H 0)) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (-1)] with x hx
      rw [hline' x hx, hs, mul_zero, add_zero])
    have := tendsto_nhds_unique htop h1
    have := tendsto_nhds_unique hbot h2
    linarith
  · have : Tendsto (fun x => H 0 + x * s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hs)
    have h2 := htop.congr' (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      exact hline x hx)
    exact not_tendsto_nhds_of_tendsto_atTop this 1 h2

/-- **Exercise 22.30(3)** (Acemoglu, MS p. 1018), the positive direction: if `H` is affine with
non-negative slope on an interval containing all utility differences `U(q) − U(p)` (a uniform
distribution there) and `U` is concave on a convex policy set, then `q ↦ H(U(q) − U(p))` is
concave. -/
theorem exercise_22_30_3_uniform {P : Set E} {U : E → ℝ} {p : E} {H : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hU : ConcaveOn ℝ P U) (hH : ∀ q ∈ P, H (U q - U p) = c₀ + c₁ * (U q - U p)) :
    ConcaveOn ℝ P fun q => H (U q - U p) := by
  refine ⟨hU.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy := hU.1 hx hy ha hb hab
  change a • H (U x - U p) + b • H (U y - U p) ≤ H (U (a • x + b • y) - U p)
  rw [hH x hx, hH y hy, hH _ hxy]
  have := hU.2 hx hy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : a * (c₀ + c₁ * (U x - U p)) + b * (c₀ + c₁ * (U y - U p)) =
      c₀ + c₁ * (a * U x + b * U y - U p) := by
    have : b = 1 - a := by linarith
    subst this
    ring
  rw [e]
  nlinarith

end Exercise2230

end Acemoglu.PoliticalEconomy
