/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.PowerProducts

/-!
# Distributional conflict and growth: heterogeneity and the median voter (Acemoglu, §22.7)

Acemoglu, *Introduction to Modern Economic Growth*, §22.7, MS pp. 995–1000, and Exercises 22.32
and 22.33. A continuum of yeoman-entrepreneurs with productivities `A_i` and output
`A_i f(k_i)` (effective capital `k_i = K_i/A_i`, full depreciation) vote each period on next
period's linear output tax `τ'`, whose proceeds are rebated lump sum. With linear utility the
investment problem of entrepreneur `i` is `max_{k ≥ 0} A_i (−k + β (1−τ') f(k))`.

The policy objects are a production function `f` and a best-response function `k̂(τ)`, the
optimal effective capital at the tax `τ`. `medianVoter_Optimal` says `k̂(τ)` solves the
investment problem for every `τ ∈ [0, 1]`; `medianVoter_Regular` collects the regularity used in
Proposition 22.23 (all satisfied by Cobb–Douglas: `medianVoter_cd_regular`).

* `proposition_22_21`: the maximisers do not depend on `A_i > 0`; `exercise_22_32` (= (22.51)):
  an interior maximiser satisfies `β (1−τ) f'(k) = 1`; `equation_22_52`: conversely, with `f`
  concave, the first-order condition characterises `k̂(τ)`.
* `equation_22_53`: lump-sum transfer `T = τ Ā f(k̂(τ))` with `Ā = ∫ A dμ`.
* `equation_22_54`: the indirect utility `Ṽ_i(τ') = A_i g(τ') + β τ' Ā f(k̂(τ'))`, with
  `g(τ) = −k̂(τ) + β (1−τ) f(k̂(τ))` (`medianVoter_g`) and continuation value dropped.
* `medianVoter_g_strictAnti`: `g` is strictly decreasing; `medianVoter_singleCrossing`
  (Definition 22.3, single crossing);
  `proposition_22_22` (= `exercise_22_33_2`): `Ṽ` has the single crossing property when voters
  are ordered by `−A_i` (decreasing productivity).
* `exercise_22_33_1`: `Ṽ_i` need not be quasi-concave: for `f(k) = k^{1/12} + (3/2) k^{11/12}`,
  `β = 9/10`, `A_i = 1/10`, `Ā = 1` it is not.
* `proposition_22_23`: (1) a most preferred tax `τ^m ∈ [0, 1)` of the median voter exists;
  (2) if `A^m ≥ Ā` the unique one is `0`; (3) if `A^m < Ā` every one is positive; (4) for
  `A₁ < A₂ < Ā` every maximiser for `A₂` is strictly below every maximiser for `A₁`
  (`τ^m` strictly decreasing in `A^m`); `medianVoter_envelope`: `g'(τ) = −β f(k̂(τ))`.
* `medianVoter_cd_regular`: the Cobb–Douglas economy `f(k) = k^α`,
  `k̂(τ) = (α β (1−τ))^{1/(1−α)}` satisfies all the hypotheses.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real MeasureTheory

section Investment

/-- The investment objective per unit of productivity: `−k + β (1−τ) f(k)`. -/
noncomputable def medianVoter_obj (β : ℝ) (f : ℝ → ℝ) (τ k : ℝ) : ℝ := -k + β * (1 - τ) * f k

/-- Acemoglu, Proposition 22.21, MS p. 997: for an entrepreneur with productivity `A_i > 0`,
`k` solves `max_{k ≥ 0} −A_i k + β (1−τ) A_i f(k)` if and only if it solves the
productivity-free problem `max_{k ≥ 0} −k + β (1−τ) f(k)`: all entrepreneurs choose the same
effective capital–labour ratio `k̂(τ)`. -/
theorem proposition_22_21 {β τ A k : ℝ} {f : ℝ → ℝ} (hA : 0 < A) :
    (∀ k', 0 ≤ k' → -(A * k') + β * (1 - τ) * (A * f k') ≤ -(A * k) + β * (1 - τ) * (A * f k)) ↔
      ∀ k', 0 ≤ k' → medianVoter_obj β f τ k' ≤ medianVoter_obj β f τ k := by
  have e : ∀ x, -(A * x) + β * (1 - τ) * (A * f x) = A * medianVoter_obj β f τ x := by
    intro x; unfold medianVoter_obj; ring
  simp only [e]
  exact forall₂_congr fun k' _ => mul_le_mul_iff_right₀ hA

/-- Acemoglu, Exercise 22.32, MS p. 1019 ((22.51)): an interior solution `k > 0` of the
investment problem at which `f` is differentiable satisfies `β (1−τ) f'(k) = 1`. -/
theorem exercise_22_32 {β τ k : ℝ} {f : ℝ → ℝ} (hk : 0 < k) (hf : DifferentiableAt ℝ f k)
    (hmax : ∀ k', 0 ≤ k' → medianVoter_obj β f τ k' ≤ medianVoter_obj β f τ k) :
    β * (1 - τ) * deriv f k = 1 := by
  have hloc : IsLocalMax (medianVoter_obj β f τ) k :=
    Filter.mem_of_superset (Ioi_mem_nhds hk) fun x hx => hmax x (le_of_lt hx)
  have hd : HasDerivAt (medianVoter_obj β f τ) (-1 + β * (1 - τ) * deriv f k) k :=
    ((hasDerivAt_id k).neg).add (hf.hasDerivAt.const_mul (β * (1 - τ)))
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Acemoglu, (22.52), MS p. 997: with `f` concave on `[0, ∞)` and differentiable at `k > 0`,
the first-order condition `β (1−τ) f'(k) = 1` (for `τ ≤ 1`, `β ≥ 0`) characterises the solution
of the investment problem, so `k̂(τ) = (f')^{-1}(1/(β(1−τ)))`. -/
theorem equation_22_52 {β τ k : ℝ} {f : ℝ → ℝ} (hβ : 0 ≤ β) (hτ : τ ≤ 1) (hk : 0 < k)
    (hconc : ConcaveOn ℝ (Ici 0) f) (hf : DifferentiableAt ℝ f k)
    (hfoc : β * (1 - τ) * deriv f k = 1) :
    ∀ k', 0 ≤ k' → medianVoter_obj β f τ k' ≤ medianVoter_obj β f τ k := by
  have hc : 0 ≤ β * (1 - τ) := mul_nonneg hβ (by linarith)
  -- `−obj` is convex with derivative `0` at `k`
  have hobjc : ConcaveOn ℝ (Ici 0) (medianVoter_obj β f τ) := by
    have h1 := hconc.smul hc
    have h2 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => -x) := (convexOn_id (convex_Ici 0)).neg
    exact (h2.add h1).congr (fun x _ => by simp [medianVoter_obj, smul_eq_mul])
  have hconv : ConvexOn ℝ (Ici 0) (fun x => -medianVoter_obj β f τ x) := hobjc.neg
  have hd0 : HasDerivAt (medianVoter_obj β f τ) (-1 + β * (1 - τ) * deriv f k) k :=
    ((hasDerivAt_id k).neg).add (hf.hasDerivAt.const_mul (β * (1 - τ)))
  have hd : HasDerivAt (fun x => -medianVoter_obj β f τ x) 0 k :=
    hd0.neg.congr_deriv (by linarith)
  intro k' hk'
  rcases lt_trichotomy k' k with h | h | h
  · have := hconv.slope_le_of_hasDerivAt hk' (mem_Ici.2 hk.le) h hd
    rw [slope_def_field] at this
    have hpos : 0 < k - k' := by linarith
    rw [div_le_iff₀ hpos, zero_mul] at this
    linarith
  · rw [h]
  · have := hconv.le_slope_of_hasDerivAt (mem_Ici.2 hk.le) hk' h hd
    rw [slope_def_field] at this
    have hpos : 0 < k' - k := by linarith
    rw [le_div_iff₀ hpos, zero_mul] at this
    linarith

/-- Acemoglu, (22.53), MS p. 997: with every entrepreneur at `k̂(τ)`, the lump-sum transfer is
`T = ∫ τ A f(k̂(τ)) dμ(A) = τ Ā f(k̂(τ))`, `Ā = ∫ A dμ`. -/
theorem equation_22_53 (μ : Measure ℝ) (τ y : ℝ) : ∫ a, τ * a * y ∂μ = τ * (∫ a, a ∂μ) * y := by
  rw [integral_mul_const, integral_const_mul]

/-- `g(τ) = −k̂(τ) + β (1−τ) f(k̂(τ))`: indirect utility per unit of productivity. -/
noncomputable def medianVoter_g (β : ℝ) (f kh : ℝ → ℝ) (τ : ℝ) : ℝ := medianVoter_obj β f τ (kh τ)

/-- The voter's indirect utility (22.54) over the tax `τ'` (the continuation value `Ṽ_i(p^{t+2})`
does not depend on `τ'` and is dropped). -/
noncomputable def medianVoter_Vt (β : ℝ) (f kh : ℝ → ℝ) (Abar A τ : ℝ) : ℝ :=
  A * medianVoter_g β f kh τ + β * τ * Abar * f (kh τ)

/-- Acemoglu, (22.54), MS p. 998: `Ṽ_i(τ') = −A_i k̂(τ') + β [(1−τ') A_i f(k̂(τ')) +
τ' Ā f(k̂(τ'))]`. -/
theorem equation_22_54 (β : ℝ) (f kh : ℝ → ℝ) (Abar A τ : ℝ) :
    medianVoter_Vt β f kh Abar A τ =
      -(A * kh τ) + β * ((1 - τ) * A * f (kh τ) + τ * Abar * f (kh τ)) := by
  unfold medianVoter_Vt medianVoter_g medianVoter_obj; ring

/-- `k̂` solves the investment problem at every tax rate in `[0, 1]`. -/
def medianVoter_Optimal (β : ℝ) (f kh : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ kh τ ∧
    ∀ k, 0 ≤ k → medianVoter_obj β f τ k ≤ medianVoter_obj β f τ (kh τ)

end Investment

section SingleCrossing

variable {β : ℝ} {f kh : ℝ → ℝ}

/-- `g` is strictly decreasing on `[0, 1]`: a higher tax lowers the value of the investment
problem at the old optimum by `β Δτ f(k̂) > 0`. Needs output positive at taxes below one and
`f(0) ≥ 0`. -/
theorem medianVoter_g_strictAnti (hβ : 0 < β) (hopt : medianVoter_Optimal β f kh)
    (hfpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < f (kh τ)) (hf0 : 0 ≤ f 0) :
    StrictAntiOn (medianVoter_g β f kh) (Icc 0 1) := by
  -- the main step, for a larger tax below one
  have main : ∀ τ₁ τ₂, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Ico (0 : ℝ) 1 → τ₁ < τ₂ →
      medianVoter_g β f kh τ₂ < medianVoter_g β f kh τ₁ := by
    intro τ₁ τ₂ h₁ h₂ hlt
    have hk2 := (hopt τ₂ ⟨h₂.1, h₂.2.le⟩).1
    have hopt1 := (hopt τ₁ h₁).2 (kh τ₂) hk2
    have hf := hfpos τ₂ h₂
    unfold medianVoter_g medianVoter_obj at *
    have : β * (τ₂ - τ₁) * f (kh τ₂) > 0 := mul_pos (mul_pos hβ (by linarith)) hf
    nlinarith
  intro τ₁ h₁ τ₂ h₂ hlt
  rcases lt_or_eq_of_le h₂.2 with h | h
  · exact main τ₁ τ₂ h₁ ⟨h₂.1, h⟩ hlt
  · -- `τ₂ = 1`: compare through the midpoint
    subst h
    set τm := (τ₁ + 1) / 2
    have hm : τm ∈ Ico (0 : ℝ) 1 :=
      ⟨by simp only [τm]; linarith [h₁.1], by simp only [τm]; linarith⟩
    have h1 := main τ₁ τm h₁ hm (by simp only [τm]; linarith)
    have hgm : 0 ≤ medianVoter_g β f kh τm := by
      have := (hopt τm ⟨hm.1, hm.2.le⟩).2 0 le_rfl
      unfold medianVoter_g; unfold medianVoter_obj at this ⊢
      have : 0 ≤ β * (1 - τm) * f 0 := mul_nonneg (mul_nonneg hβ.le (by linarith [hm.2])) hf0
      linarith
    have hg1 : medianVoter_g β f kh 1 ≤ 0 := by
      have := (hopt 1 ⟨zero_le_one, le_rfl⟩).1
      unfold medianVoter_g medianVoter_obj; simp; linarith
    linarith

/-- Acemoglu, Definition 22.3, MS p. 988 (restated here; the §22.6 module owns
`definition_22_3`): preferences `U(p; α)` over an ordered policy set `P`
satisfy single crossing if, whenever `p > p'` and `α' > α`, or `p < p'` and `α' < α`,
`U(p; α) > U(p'; α)` implies `U(p; α') > U(p'; α')`. -/
def medianVoter_singleCrossing (U : ℝ → ℝ → ℝ) (P : Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, ∀ a a' : ℝ, (p > p' ∧ a' > a ∨ p < p' ∧ a' < a) → U p a > U p' a →
    U p a' > U p' a'

/-- Acemoglu, Proposition 22.22, MS p. 998: the preferences `Ṽ_i(τ')` of (22.54) over
`τ' ∈ [0, 1]` satisfy single crossing (Definition 22.3) when voters are indexed by
`α_i = −A_i` (less productive voters prefer higher taxes): `Ṽ` is affine in `A_i` with slope
`g(τ')`, and `g` is strictly decreasing. -/
theorem proposition_22_22 (hβ : 0 < β) (hopt : medianVoter_Optimal β f kh)
    (hfpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < f (kh τ)) (hf0 : 0 ≤ f 0) (Abar : ℝ) :
    medianVoter_singleCrossing (fun τ a => medianVoter_Vt β f kh Abar (-a) τ) (Icc 0 1) := by
  have hg := medianVoter_g_strictAnti hβ hopt hfpos hf0
  intro p hp p' hp' a a' hcase hpref
  simp only [medianVoter_Vt] at hpref ⊢
  rcases hcase with ⟨hpp, haa⟩ | ⟨hpp, haa⟩
  · have := hg hp' hp hpp
    nlinarith
  · have := hg hp hp' hpp
    nlinarith

/-- Acemoglu, Exercise 22.33(2), MS p. 1019: prove Proposition 22.22. -/
theorem exercise_22_33_2 (hβ : 0 < β) (hopt : medianVoter_Optimal β f kh)
    (hfpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < f (kh τ)) (hf0 : 0 ≤ f 0) (Abar : ℝ) :
    medianVoter_singleCrossing (fun τ a => medianVoter_Vt β f kh Abar (-a) τ) (Icc 0 1) :=
  proposition_22_22 hβ hopt hfpos hf0 Abar

end SingleCrossing

section NotQuasiconcave

/-- The production function of the counterexample: `f(k) = k^{1/12} + (3/2) k^{11/12}`
(increasing, strictly concave, Inada). -/
noncomputable def medianVoter_fEx (k : ℝ) : ℝ := k ^ ((1 : ℝ) / 12) + 3 / 2 * k ^ ((11 : ℝ) / 12)

/-- Its marginal product at `k = u^{12}` is `(1/12) u^{−11} + (11/8) u^{−1}`. -/
noncomputable def medianVoter_fExDeriv (u : ℝ) : ℝ := 1 / 12 * (u ^ 11)⁻¹ + 11 / 8 * u⁻¹

theorem medianVoter_pow12_rpow {u : ℝ} (hu : 0 < u) (r : ℝ) :
    (u ^ (12 : ℕ)) ^ r = u ^ (12 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num

/-- At `k₀ = u^{12}` the tax `τ = 1 − 1/(β f'(k₀))` has `k₀` as its unique optimal capital. -/
theorem medianVoter_fEx_unique {β u τ k : ℝ} (hu : 0 < u) (hc : 0 < β * (1 - τ))
    (hfoc : β * (1 - τ) * medianVoter_fExDeriv u = 1) (hk : 0 ≤ k) (hne : k ≠ u ^ 12) :
    medianVoter_obj β medianVoter_fEx τ k < medianVoter_obj β medianVoter_fEx τ (u ^ 12) := by
  have hk0 : 0 < u ^ 12 := by positivity
  have t1 := commitment_rpow_tangent_lt (p := 1 / 12) (by norm_num) (by norm_num) hk0 hk hne
  have t2 := commitment_rpow_tangent_lt (p := 11 / 12) (by norm_num) (by norm_num) hk0 hk hne
  have e1 : (u ^ 12) ^ ((1 : ℝ) / 12 - 1) = (u ^ 11)⁻¹ := by
    rw [medianVoter_pow12_rpow hu, show (12 : ℝ) * (1 / 12 - 1) = -(11 : ℕ) by norm_num,
      Real.rpow_neg hu.le, Real.rpow_natCast]
  have e2 : (u ^ 12) ^ ((11 : ℝ) / 12 - 1) = u⁻¹ := by
    rw [medianVoter_pow12_rpow hu, show (12 : ℝ) * (11 / 12 - 1) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [e1] at t1
  rw [e2] at t2
  unfold medianVoter_obj medianVoter_fEx
  unfold medianVoter_fExDeriv at hfoc
  have := mul_lt_mul_of_pos_left (show k ^ ((1 : ℝ) / 12) + 3 / 2 * k ^ ((11 : ℝ) / 12) <
    ((u ^ 12) ^ ((1 : ℝ) / 12) + 1 / 12 * (u ^ 11)⁻¹ * (k - u ^ 12)) +
      3 / 2 * ((u ^ 12) ^ ((11 : ℝ) / 12) + 11 / 12 * u⁻¹ * (k - u ^ 12)) by linarith) hc
  nlinarith

/-- The value `Ṽ(τ)` at a tax whose unique optimal capital is `u^{12}`. -/
theorem medianVoter_fEx_value {β u τ Abar A : ℝ} {kh : ℝ → ℝ} (hu : 0 < u)
    (hc : 0 < β * (1 - τ)) (hfoc : β * (1 - τ) * medianVoter_fExDeriv u = 1)
    (hopt : 0 ≤ kh τ ∧ ∀ k, 0 ≤ k →
      medianVoter_obj β medianVoter_fEx τ k ≤ medianVoter_obj β medianVoter_fEx τ (kh τ)) :
    medianVoter_Vt β medianVoter_fEx kh Abar A τ =
      A * (-(u ^ 12) + β * (1 - τ) * (u + 3 / 2 * u ^ 11)) + β * τ * Abar * (u + 3 / 2 * u ^ 11)
      := by
  have hkh : kh τ = u ^ 12 := by
    by_contra hne
    have := medianVoter_fEx_unique hu hc hfoc hopt.1 hne
    have := hopt.2 (u ^ 12) (by positivity)
    linarith
  have hf : medianVoter_fEx (u ^ 12) = u + 3 / 2 * u ^ 11 := by
    unfold medianVoter_fEx
    rw [medianVoter_pow12_rpow hu, medianVoter_pow12_rpow hu]
    norm_num
  unfold medianVoter_Vt medianVoter_g medianVoter_obj
  rw [hkh, hf]

/-- Acemoglu, Exercise 22.33(1), MS p. 1019: `Ṽ_i(τ')` of (22.54) is not necessarily
quasi-concave. With `f(k) = k^{1/12} + (3/2) k^{11/12}`, `β = 9/10`, `A_i = 1/10`, `Ā = 1`, and
any optimal `k̂`, the taxes `τ₁ < τ₂ < τ₃` whose optimal capitals are `1`, `(9/10)^{12}` and
`(7/10)^{12}` give `Ṽ(τ₂) < min(Ṽ(τ₁), Ṽ(τ₃))` (`Ṽ ≈ 0.607, 0.517, 0.549`). -/
theorem exercise_22_33_1 {kh : ℝ → ℝ} (hopt : medianVoter_Optimal (9 / 10) medianVoter_fEx kh) :
    ¬ QuasiconcaveOn ℝ (Icc 0 1) (medianVoter_Vt (9 / 10) medianVoter_fEx kh 1 (1 / 10)) := by
  have v1 : (1 : ℝ) - 1 / (9 / 10 * medianVoter_fExDeriv 1) = 5 / 21 := by
    simp only [medianVoter_fExDeriv]; norm_num
  have v2 : (1 : ℝ) - 1 / (9 / 10 * medianVoter_fExDeriv (9 / 10)) =
      51381059609 / 135063885233 := by
    simp only [medianVoter_fExDeriv]; norm_num
  have v3 : (1 : ℝ) - 1 / (9 / 10 * medianVoter_fExDeriv (7 / 10)) =
      72146435707 / 87965049651 := by
    simp only [medianVoter_fExDeriv]; norm_num
  have hfoc : ∀ u : ℝ, 0 < u → 9 / 10 * (1 - (1 - 1 / (9 / 10 * medianVoter_fExDeriv u))) *
      medianVoter_fExDeriv u = 1 := by
    intro u hu
    have : 0 < medianVoter_fExDeriv u := by unfold medianVoter_fExDeriv; positivity
    field_simp
    ring
  have hc : ∀ u : ℝ, 0 < u → 0 < 9 / 10 * (1 - (1 - 1 / (9 / 10 * medianVoter_fExDeriv u))) := by
    intro u hu
    have : 0 < medianVoter_fExDeriv u := by unfold medianVoter_fExDeriv; positivity
    have : (1 : ℝ) - (1 - 1 / (9 / 10 * medianVoter_fExDeriv u)) =
        1 / (9 / 10 * medianVoter_fExDeriv u) := by ring
    rw [this]; positivity
  have m1 : (5 / 21 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have m2 : (51381059609 / 135063885233 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have m3 : (72146435707 / 87965049651 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have V1 := medianVoter_fEx_value (Abar := 1) (A := 1 / 10) (u := 1) one_pos (hc 1 one_pos)
    (hfoc 1 one_pos) (by rw [v1]; exact hopt _ m1)
  have V2 := medianVoter_fEx_value (Abar := 1) (A := 1 / 10) (u := 9 / 10) (by norm_num)
    (hc _ (by norm_num)) (hfoc _ (by norm_num)) (by rw [v2]; exact hopt _ m2)
  have V3 := medianVoter_fEx_value (Abar := 1) (A := 1 / 10) (u := 7 / 10) (by norm_num)
    (hc _ (by norm_num)) (hfoc _ (by norm_num)) (by rw [v3]; exact hopt _ m3)
  rw [v1] at V1
  rw [v2] at V2
  rw [v3] at V3
  norm_num at V1 V2 V3
  intro hq
  set V := medianVoter_Vt (9 / 10) medianVoter_fEx kh 1 (1 / 10)
  have hconv := (hq (V (72146435707 / 87965049651))).ordConnected
  have h1 : (5 / 21 : ℝ) ∈ {x ∈ Icc (0 : ℝ) 1 | V (72146435707 / 87965049651) ≤ V x} := by
    refine ⟨m1, ?_⟩; rw [V1, V3]; norm_num
  have h3 : (72146435707 / 87965049651 : ℝ) ∈
      {x ∈ Icc (0 : ℝ) 1 | V (72146435707 / 87965049651) ≤ V x} := ⟨m3, le_rfl⟩
  have h2 := hconv.out h1 h3 (show (51381059609 / 135063885233 : ℝ) ∈
    Icc (5 / 21) (72146435707 / 87965049651) by norm_num)
  have := h2.2
  rw [V2, V3] at this
  norm_num at this

end NotQuasiconcave

section MedianVoterTax

variable {β : ℝ} {f kh : ℝ → ℝ}

/-- The regularity used in Proposition 22.23: `k̂` optimal; the optimum at `τ = 0` unique;
`k̂(τ) > 0` below `τ = 1`; `f > 0` on `(0, ∞)`, `f(0) = 0`; `f` differentiable on `(0, ∞)` and
continuous on `[0, ∞)`; `k̂` continuous on `[0, 1]` and differentiable on `(0, 1)`. -/
def medianVoter_Regular (β : ℝ) (f kh : ℝ → ℝ) : Prop :=
  medianVoter_Optimal β f kh ∧
  (∀ k, 0 ≤ k → k ≠ kh 0 → medianVoter_obj β f 0 k < medianVoter_obj β f 0 (kh 0)) ∧
  (∀ τ ∈ Ico (0 : ℝ) 1, 0 < kh τ) ∧ (∀ k, 0 < k → 0 < f k) ∧ f 0 = 0 ∧
  (∀ k, 0 < k → DifferentiableAt ℝ f k) ∧ ContinuousOn f (Ici 0) ∧
  ContinuousOn kh (Icc 0 1) ∧ (∀ τ ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ kh τ)

theorem medianVoter_kh_one (hR : medianVoter_Regular β f kh) : kh 1 = 0 := by
  have h := hR.1 1 ⟨zero_le_one, le_rfl⟩
  have := h.2 0 le_rfl
  unfold medianVoter_obj at this
  simp at this
  linarith [h.1]

theorem medianVoter_fpos (hR : medianVoter_Regular β f kh) :
    ∀ τ ∈ Ico (0 : ℝ) 1, 0 < f (kh τ) := fun τ hτ => hR.2.2.2.1 _ (hR.2.2.1 τ hτ)

/-- `k̂` is injective in the tax rate: by the first-order condition (22.51) `k̂(τ) = k̂(0)` would
force `βτ f'(k̂) = 0`. -/
theorem medianVoter_kh_ne (hβ : 0 < β) (hR : medianVoter_Regular β f kh) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) : kh τ ≠ kh 0 := by
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  rcases lt_or_eq_of_le hτ.2 with h | h
  · intro heq
    have hk0 := hR.2.2.1 0 h00
    have f0 := exercise_22_32 hk0 (hR.2.2.2.2.2.1 _ hk0) (hR.1 0 ⟨le_rfl, zero_le_one⟩).2
    have fτ := exercise_22_32 (hR.2.2.1 τ ⟨hτ.1.le, h⟩) (hR.2.2.2.2.2.1 _
      (hR.2.2.1 τ ⟨hτ.1.le, h⟩)) (hR.1 τ ⟨hτ.1.le, h.le⟩).2
    rw [heq] at fτ
    have : β * τ * deriv f (kh 0) = 0 := by linarith
    have hd : deriv f (kh 0) = 0 := by
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (mul_pos hβ hτ.1).ne'
      · exact h'
    rw [hd] at f0; simp at f0
  · subst h
    rw [medianVoter_kh_one hR]
    exact (hR.2.2.1 0 h00).ne

/-- Continuity of `Ṽ` on `[0, 1]`. -/
theorem medianVoter_Vt_continuousOn (hR : medianVoter_Regular β f kh) (Abar A : ℝ) :
    ContinuousOn (medianVoter_Vt β f kh Abar A) (Icc 0 1) := by
  have hmaps : MapsTo kh (Icc 0 1) (Ici 0) := fun τ hτ => (hR.1 τ hτ).1
  have hfk : ContinuousOn (fun τ => f (kh τ)) (Icc 0 1) :=
    hR.2.2.2.2.2.2.1.comp hR.2.2.2.2.2.2.2.1 hmaps
  unfold medianVoter_Vt medianVoter_g medianVoter_obj
  exact (continuousOn_const.mul ((hR.2.2.2.2.2.2.2.1.neg).add
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hfk))).add
    ((continuousOn_const.mul continuousOn_id).mul continuousOn_const |>.mul hfk)

/-- The envelope condition: `g'(τ) = −β f(k̂(τ))` at an interior tax. -/
theorem medianVoter_envelope (hR : medianVoter_Regular β f kh) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (medianVoter_g β f kh) (-(β * f (kh τ))) τ := by
  have hk := hR.2.2.1 τ ⟨hτ.1.le, hτ.2⟩
  have hfd := (hR.2.2.2.2.2.1 _ hk).hasDerivAt
  have hkd := (hR.2.2.2.2.2.2.2.2 τ hτ).hasDerivAt
  -- `g` is differentiable
  have hg : HasDerivAt (medianVoter_g β f kh)
      (-deriv kh τ + (β * (-1) * f (kh τ) + β * (1 - τ) * (deriv f (kh τ) * deriv kh τ))) τ := by
    have h1 := hkd.neg
    have h2 := (((hasDerivAt_id τ).const_sub 1).const_mul β).mul (hfd.comp τ hkd)
    have := h1.add h2
    convert this using 1
    · funext x; simp [medianVoter_g, medianVoter_obj]
    · simp
  -- `g` lies above the affine function `τ' ↦ obj τ' (k̂ τ)`, touching at `τ`
  set φ := fun t => medianVoter_obj β f t (kh τ)
  have hφ : HasDerivAt φ (-(β * f (kh τ))) τ := by
    have := (((hasDerivAt_id τ).const_sub 1).const_mul β).mul_const (f (kh τ))
    have := (hasDerivAt_const τ (-kh τ)).add this
    convert this using 1
    · funext x; simp [φ, medianVoter_obj]
    · simp
  have hmin : IsLocalMin (fun t => medianVoter_g β f kh t - φ t) τ := by
    apply Filter.mem_of_superset (Icc_mem_nhds hτ.1 hτ.2)
    intro t ht
    simp only [mem_ofPred_eq, φ, medianVoter_g, sub_self]
    have := (hR.1 t ht).2 (kh τ) (hR.1 τ ⟨hτ.1.le, hτ.2.le⟩).1
    linarith
  have := hmin.hasDerivAt_eq_zero (hg.sub hφ)
  have heq : -deriv kh τ + (β * (-1) * f (kh τ) + β * (1 - τ) * (deriv f (kh τ) * deriv kh τ)) =
      -(β * f (kh τ)) := by linarith
  rwa [heq] at hg

/-- The first-order condition (22.55) at an interior most-preferred tax:
`(Ā − A) f(k̂) + τ Ā f'(k̂) k̂' = 0` (multiplied by `β`). -/
theorem medianVoter_foc (hR : medianVoter_Regular β f kh) {Abar A τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, medianVoter_Vt β f kh Abar A t ≤ medianVoter_Vt β f kh Abar A τ) :
    -(A * (β * f (kh τ))) + β * Abar * (f (kh τ) + τ * (deriv f (kh τ) * deriv kh τ)) = 0 := by
  have hk := hR.2.2.1 τ ⟨hτ.1.le, hτ.2⟩
  have hfd := (hR.2.2.2.2.2.1 _ hk).hasDerivAt
  have hkd := (hR.2.2.2.2.2.2.2.2 τ hτ).hasDerivAt
  have hd : HasDerivAt (medianVoter_Vt β f kh Abar A)
      (A * (-(β * f (kh τ))) +
        β * Abar * (1 * f (kh τ) + τ * (deriv f (kh τ) * deriv kh τ))) τ := by
    have h1 := (medianVoter_envelope hR hτ).const_mul A
    have h2 := ((hasDerivAt_id τ).const_mul (β * Abar)).mul (hfd.comp τ hkd)
    have := h1.add h2
    convert this using 1
    · funext x
      simp only [medianVoter_Vt, Pi.add_apply, Pi.mul_apply, Function.comp, id]; ring
    · simp only [Function.comp, id]; ring
  have hloc : IsLocalMax (medianVoter_Vt β f kh Abar A) τ :=
    Filter.mem_of_superset (Icc_mem_nhds hτ.1 hτ.2) fun t ht => hmax t ht
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Acemoglu, Proposition 22.23, MS p. 999. Assume the regularity `medianVoter_Regular`,
`0 < β`, mean productivity `Ā > 0`, and let the median voter have productivity `A^m ≥ 0`.
(1) A most preferred tax `τ^m ∈ [0, 1)` of the median voter (a maximiser of `Ṽ` over `[0, 1]`)
exists; (2) if `A^m ≥ Ā` (and `A^m > 0`) it is unique and equal to `0`; (3) if `A^m < Ā` every
most preferred tax is positive; (4) for `0 ≤ A₁ < A₂ < Ā`, every most preferred tax of `A₂` is
strictly below every most preferred tax of `A₁`: `τ^m` is strictly decreasing in `A^m`. (That
the median's most preferred tax is the unique MPE outcome is Theorems 22.5–22.6 applied with
Proposition 22.22.) -/
theorem proposition_22_23 (hβ : 0 < β) (hR : medianVoter_Regular β f kh) {Abar : ℝ}
    (hAbar : 0 < Abar) :
    (∀ Am, 0 ≤ Am → ∃ τm ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      medianVoter_Vt β f kh Abar Am t ≤ medianVoter_Vt β f kh Abar Am τm) ∧
    (∀ Am, 0 < Am → Abar ≤ Am → ∀ t ∈ Ioc (0 : ℝ) 1,
      medianVoter_Vt β f kh Abar Am t < medianVoter_Vt β f kh Abar Am 0) ∧
    (∀ Am, 0 ≤ Am → Am < Abar → ∀ τm ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) 1,
      medianVoter_Vt β f kh Abar Am t ≤ medianVoter_Vt β f kh Abar Am τm) → 0 < τm) ∧
    (∀ A₁ A₂, 0 ≤ A₁ → A₁ < A₂ → A₂ < Abar → ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, medianVoter_Vt β f kh Abar A₁ t ≤ medianVoter_Vt β f kh Abar A₁ τ₁) →
      (∀ t ∈ Icc (0 : ℝ) 1, medianVoter_Vt β f kh Abar A₂ t ≤ medianVoter_Vt β f kh Abar A₂ τ₂) →
      τ₂ < τ₁) := by
  have hopt := hR.1
  have hfpos := medianVoter_fpos hR
  have hf0 : f 0 = 0 := hR.2.2.2.2.1
  have hg := medianVoter_g_strictAnti hβ hopt hfpos hf0.ge
  have hk1 := medianVoter_kh_one hR
  have hV1 : ∀ A, medianVoter_Vt β f kh Abar A 1 = 0 := by
    intro A; unfold medianVoter_Vt medianVoter_g medianVoter_obj; rw [hk1, hf0]; ring
  have hgnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ medianVoter_g β f kh τ := by
    intro τ hτ
    have := (hopt τ hτ).2 0 le_rfl
    unfold medianVoter_g; unfold medianVoter_obj at this ⊢
    rw [hf0] at this; linarith
  -- (3) as a lemma: positive taxes beat zero when `A < Ā`
  have part3 : ∀ Am, 0 ≤ Am → Am < Abar → ∃ t ∈ Icc (0 : ℝ) 1,
      medianVoter_Vt β f kh Abar Am 0 < medianVoter_Vt β f kh Abar Am t := by
    intro Am hAm hlt
    have hmaps : MapsTo kh (Icc 0 1) (Ici 0) := fun τ hτ => (hopt τ hτ).1
    have hfk : ContinuousOn (fun τ => f (kh τ)) (Icc 0 1) :=
      hR.2.2.2.2.2.2.1.comp hR.2.2.2.2.2.2.2.1 hmaps
    have hy0 := hfpos 0 ⟨le_rfl, one_pos⟩
    have hc : ContinuousWithinAt (fun τ => f (kh τ)) (Icc 0 1) 0 :=
      hfk 0 ⟨le_rfl, zero_le_one⟩
    -- eventually `Ā f(k̂ τ) > A f(k̂ 0)`
    have hev : ∀ᶠ τ in nhdsWithin 0 (Icc 0 1), Am * f (kh 0) < Abar * f (kh τ) := by
      have : Am * f (kh 0) / Abar < f (kh 0) := by
        rw [div_lt_iff₀ hAbar]; nlinarith
      filter_upwards [hc.eventually (lt_mem_nhds this)] with τ hτ
      rwa [div_lt_iff₀ hAbar, mul_comm (f (kh τ))] at hτ
    obtain ⟨τ, hτ, hτI⟩ : ∃ τ, Am * f (kh 0) < Abar * f (kh τ) ∧ τ ∈ Ioo (0 : ℝ) 1 := by
      have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Ioi 0) := Ioo_mem_nhdsGT one_pos
      have hev' : ∀ᶠ τ in nhdsWithin 0 (Ioi 0), Am * f (kh 0) < Abar * f (kh τ) := by
        have hsub : nhdsWithin (0 : ℝ) (Ioo 0 1) ≤ nhdsWithin 0 (Icc 0 1) :=
          nhdsWithin_mono _ Ioo_subset_Icc_self
        have h' : nhdsWithin (0 : ℝ) (Ioo 0 1) = nhdsWithin 0 (Ioi 0) :=
          nhdsWithin_Ioo_eq_nhdsGT one_pos
        rw [← h']; exact hsub hev
      obtain ⟨τ, h1, h2⟩ := (hev'.and (Filter.eventually_of_mem hmem fun x hx => hx)).exists
      exact ⟨τ, h1, h2⟩
    refine ⟨τ, ⟨hτI.1.le, hτI.2.le⟩, ?_⟩
    have hge := (hopt τ ⟨hτI.1.le, hτI.2.le⟩).2 (kh 0) (hopt 0 ⟨le_rfl, zero_le_one⟩).1
    unfold medianVoter_Vt medianVoter_g; unfold medianVoter_obj at hge ⊢
    have : β * τ * (Am * f (kh 0)) < β * τ * (Abar * f (kh τ)) :=
      mul_lt_mul_of_pos_left hτ (mul_pos hβ hτI.1)
    nlinarith [mul_le_mul_of_nonneg_left hge hAm]
  refine ⟨fun Am hAm => ?_, fun Am hAm hle t ht => ?_, fun Am hAm hlt τm hτm hmax => ?_,
    fun A₁ A₂ hA₁ hA12 hA2 τ₁ hτ₁ τ₂ hτ₂ hmax₁ hmax₂ => ?_⟩
  · -- (1) existence; the maximiser is not `τ = 1` since some tax gives a positive value
    obtain ⟨τm, hτm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (medianVoter_Vt_continuousOn hR Abar Am)
    have hpos : 0 < medianVoter_Vt β f kh Abar Am (1 / 2) := by
      have := hgnn (1 / 2) ⟨by norm_num, by norm_num⟩
      have := hfpos (1 / 2) ⟨by norm_num, by norm_num⟩
      unfold medianVoter_Vt
      have : 0 < β * (1 / 2) * Abar * f (kh (1 / 2)) := by positivity
      nlinarith [mul_nonneg hAm (hgnn (1 / 2) ⟨by norm_num, by norm_num⟩)]
    refine ⟨τm, ⟨hτm.1, ?_⟩, fun t ht => hmax ht⟩
    rcases lt_or_eq_of_le hτm.2 with h | h
    · exact h
    · exfalso
      have := hmax (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      simp only [mem_ofPred_eq] at this
      rw [h, hV1] at this; linarith
  · -- (2) `A^m ≥ Ā`: zero is the unique most preferred tax
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hne := medianVoter_kh_ne hβ hR ht
    have hstrict := hR.2.1 (kh t) (hopt t ⟨ht.1.le, ht.2⟩).1 hne
    have hft : 0 ≤ f (kh t) := by
      rcases lt_or_eq_of_le ht.2 with h | h
      · exact (hfpos t ⟨ht.1.le, h⟩).le
      · rw [h, hk1, hf0]
    unfold medianVoter_Vt medianVoter_g; unfold medianVoter_obj at hstrict ⊢
    have h1 : Am * (-kh t + β * (1 - 0) * f (kh t)) < Am * (-kh 0 + β * (1 - 0) * f (kh 0)) :=
      mul_lt_mul_of_pos_left hstrict hAm
    have h2 : β * t * (Abar - Am) * f (kh t) ≤ 0 := by
      have : β * t * (Abar - Am) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le ht.1.le) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg this hft
    nlinarith
  · -- (3)
    obtain ⟨t, ht, hlt'⟩ := part3 Am hAm hlt
    rcases lt_or_eq_of_le hτm.1 with h | h
    · exact h
    · exfalso; rw [← h] at hmax; have := hmax t ht; linarith
  · -- (4) monotone comparative statics plus the first-order condition
    have hpos1 : 0 < τ₁ := by
      rcases lt_or_eq_of_le hτ₁.1 with h | h
      · exact h
      · exfalso
        obtain ⟨t, ht, hlt'⟩ := part3 A₁ hA₁ (hA12.trans hA2)
        rw [← h] at hmax₁; have := hmax₁ t ht; linarith
    have hpos2 : 0 < τ₂ := by
      rcases lt_or_eq_of_le hτ₂.1 with h | h
      · exact h
      · exfalso
        obtain ⟨t, ht, hlt'⟩ := part3 A₂ (hA₁.trans hA12.le) hA2
        rw [← h] at hmax₂; have := hmax₂ t ht; linarith
    have hlt1 : ∀ A τ, 0 ≤ A → τ ∈ Icc (0 : ℝ) 1 → 0 < τ →
        (∀ t ∈ Icc (0 : ℝ) 1, medianVoter_Vt β f kh Abar A t ≤ medianVoter_Vt β f kh Abar A τ) →
        τ < 1 := by
      intro A τ hA hτ hτ0 hmax
      rcases lt_or_eq_of_le hτ.2 with h | h
      · exact h
      · exfalso
        have hh := hmax (1 / 2) ⟨by norm_num, by norm_num⟩
        rw [h, hV1] at hh
        have : 0 < medianVoter_Vt β f kh Abar A (1 / 2) := by
          have := hfpos (1 / 2) ⟨by norm_num, by norm_num⟩
          unfold medianVoter_Vt
          have : 0 < β * (1 / 2) * Abar * f (kh (1 / 2)) := by positivity
          nlinarith [mul_nonneg hA (hgnn (1 / 2) ⟨by norm_num, by norm_num⟩)]
        linarith
    have hi1 : τ₁ ∈ Ioo (0 : ℝ) 1 := ⟨hpos1, hlt1 A₁ τ₁ hA₁ hτ₁ hpos1 hmax₁⟩
    have hi2 : τ₂ ∈ Ioo (0 : ℝ) 1 := ⟨hpos2, hlt1 A₂ τ₂ (hA₁.trans hA12.le) hτ₂ hpos2 hmax₂⟩
    -- weak monotonicity (single crossing / decreasing differences)
    have hle : τ₂ ≤ τ₁ := by
      by_contra h
      push Not at h
      have hgl := hg hτ₁ hτ₂ h
      have a1 := hmax₁ τ₂ hτ₂
      have a2 := hmax₂ τ₁ hτ₁
      unfold medianVoter_Vt at a1 a2
      nlinarith
    -- not equal, by the first-order condition
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have f1 := medianVoter_foc hR hi1 hmax₁
      have f2 := medianVoter_foc hR hi2 hmax₂
      rw [h] at f2
      have hy := hfpos τ₁ ⟨hi1.1.le, hi1.2⟩
      have : (A₂ - A₁) * (β * f (kh τ₁)) = 0 := by linarith
      have : 0 < (A₂ - A₁) * (β * f (kh τ₁)) := mul_pos (by linarith) (mul_pos hβ hy)
      linarith

end MedianVoterTax

section CobbDouglas

/-- The Cobb–Douglas best response `k̂(τ) = (α β (1−τ))^{1/(1−α)}` for `f(k) = k^α`. -/
noncomputable def medianVoter_cdK (α β τ : ℝ) : ℝ := (β * (1 - τ) * α) ^ (1 / (1 - α))

/-- The Cobb–Douglas economy satisfies all the hypotheses of Propositions 22.22–22.23. -/
theorem medianVoter_cd_regular {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    medianVoter_Regular β (fun k => k ^ α) (medianVoter_cdK α β) := by
  have hα' : 0 < 1 - α := by linarith
  have hp : 0 < 1 / (1 - α) := by positivity
  have hobj : ∀ τ k, medianVoter_obj β (fun k => k ^ α) τ k = β * (1 - τ) * k ^ α - k := by
    intro τ k; unfold medianVoter_obj; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨Real.rpow_nonneg (by have := hτ.2; nlinarith [mul_nonneg hβ.le (sub_nonneg.2 hτ.2)])
      _, fun k hk => ?_⟩
    rcases lt_or_eq_of_le hτ.2 with h | h
    · rw [hobj, hobj]
      exact commitment_invest_max_le hα hα1 (mul_pos hβ (by linarith)) hk
    · subst h
      rw [hobj, hobj]
      unfold medianVoter_cdK
      rw [show β * (1 - 1) * α = 0 by ring, Real.zero_rpow hp.ne', Real.zero_rpow hα.ne']
      nlinarith
  · intro k hk hne
    rw [hobj, hobj]
    have := commitment_invest_max hα hα1 (c := β * (1 - 0)) (by simpa using hβ) hk
      (by unfold medianVoter_cdK at hne; exact hne)
    unfold medianVoter_cdK; exact this
  · intro τ hτ
    unfold medianVoter_cdK
    have : 0 < 1 - τ := by linarith [hτ.2]
    positivity
  · intro k hk; positivity
  · simp [Real.zero_rpow hα.ne']
  · intro k hk
    exact (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).differentiableAt
  · intro k _
    exact (continuousAt_id.rpow_const (Or.inr hα.le)).continuousWithinAt
  · intro τ _
    unfold medianVoter_cdK
    exact (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
      continuousAt_const).rpow_const (Or.inr hp.le)).continuousWithinAt
  · intro τ hτ
    unfold medianVoter_cdK
    have hb : 0 < β * (1 - τ) * α := by have : 0 < 1 - τ := by linarith [hτ.2]
                                        positivity
    have hd : HasDerivAt (fun t : ℝ => β * (1 - t) * α) (β * (-1) * α) τ := by
      have := (((hasDerivAt_id τ).const_sub 1).const_mul β).mul_const α
      simpa using this
    exact (hd.rpow_const (Or.inl hb.ne')).differentiableAt

/-- With Cobb–Douglas technology the hypotheses of Proposition 22.22 hold (non-vacuity). -/
theorem medianVoter_cd_singleCrossing {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (Abar : ℝ) :
    medianVoter_singleCrossing
      (fun τ a => medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (-a) τ)
      (Icc 0 1) := by
  have hR := medianVoter_cd_regular hα hα1 hβ
  exact proposition_22_22 hβ hR.1 (medianVoter_fpos hR) (le_of_eq hR.2.2.2.2.1.symm) Abar

end CobbDouglas

end Acemoglu.PoliticalEconomy
