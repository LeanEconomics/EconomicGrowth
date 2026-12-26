/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Jones's Pareto approach to labour-augmenting technical change (Acemoglu, §15.8)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.8 (MS pp. 595–600), with
Exercises 15.30–15.32. Ideas `(a_i, b_i)` are Leontief techniques `Y = min{b_i K, a_i L}` (15.50)
with independent Pareto coefficients. The Pareto law is Mathlib's `paretoMeasure t r` (scale `t`,
index `r`), whose survival function is `(x/t)^{−r}` for `x ≥ t` (`jonesPareto_measure_Ioi`); the
book's `G(y) = 1 − B y^{−α}` is the case `B = t^α`.

* (15.50)/(15.53): the Leontief technique and the global production function
  (`jonesPareto_leontief`, `jonesPareto_global`).
* (15.51): for independent Pareto `a`, `b`, `Pr[a > a₀, b > b₀] = (b₀/γ_b)^{−β}(a₀/γ_a)^{−α}`
  above the scales (`equation_15_51`; all thresholds: `jonesPareto_joint_survival`).
* (15.52), corrected: `Pr[Ỹ ≤ y] = 1 − γK^βL^α y^{−(α+β)}` for `y ≥ max{γ_b K, γ_a L}`
  (`equation_15_52`); with the printed `min` it is false (`equation_15_52_printed_false`).
* (15.54): the maximum of `N` independent draws has CDF `H^N` (`equation_15_54`); it tends to `0`
  pointwise when `H < 1` (`equation_15_54_tendsto_zero`).
* (15.55)–(15.56): with `n(N) = (γN K^βL^α)^{1/(α+β)}`, `H(n y)^N = (1 − y^{−(α+β)}/N)^N`
  (`equation_15_55`) and `Pr[max ≤ n(N)y] → exp(−y^{−(α+β)})` (`equation_15_56`, from Mathlib's
  `Real.tendsto_one_add_div_pow_exp`); the Fréchet CDF and its limits (`jonesPareto_frechet`).
  Non-vacuity: an iid Pareto sequence (`jonesPareto_iid_instance`).
* Footnote 3, p. 599, **false as stated**: without normalisation the maximum of iid Pareto draws
  has no limiting distribution (`footnote_15_3_printed_false`).
* **Exercise 15.30**: a three-idea economy where using two ideas beats the best single one, so the
  competitive allocation uses several ideas and (15.53) is not the aggregate (`exercise_15_30`).
* **Exercise 15.31**, corrected: the Pareto variance is finite iff `α > 2`
  (`exercise_15_31`); printed "infinite" is false (`exercise_15_31_printed_false`).
* **Exercise 15.32**: `E[y | y > y₀] = αy₀/(α − 1)` for `α > 1` (`exercise_15_32`); the
  conditional mean is infinite iff `α ≤ 1` (`exercise_15_32_integrable_iff`).
-/

namespace Acemoglu.DirectedTechnicalChange

open MeasureTheory ProbabilityTheory Real Filter Topology Set

section JonesParetoLaw

/-- On `(x, ∞)` with `x ≥ t > 0`, the Pareto density is `r t^r y^{−(r+1)}`. -/
theorem jonesPareto_pdf_eq {t r x y : ℝ} (htx : t ≤ x) (hy : x < y) :
    paretoPDFReal t r y = r * t ^ r * y ^ (-(r + 1)) := by
  simp [paretoPDFReal, htx.trans hy.le]

/-- `∫_{(x,∞)} r t^r y^{−(r+1)} dy = (x/t)^{−r}` for `0 < t`, `0 < r`, `0 < x`. -/
theorem jonesPareto_integral_tail {t r x : ℝ} (ht : 0 < t) (hr : 0 < r) (hx : 0 < x) :
    ∫ y in Ioi x, r * t ^ r * y ^ (-(r + 1)) = (x / t) ^ (-r) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx,
    Real.div_rpow hx.le ht.le, Real.rpow_neg ht.le]
  have h1 : -(r + 1) + 1 = -r := by ring
  rw [h1, Real.rpow_neg hx.le]
  have : 0 < t ^ r := by positivity
  field_simp

/-- Acemoglu, §15.8, MS p. 597: the Pareto survival function, `P(y > x) = (x/t)^{−r}` for
`x ≥ t`. -/
theorem jonesPareto_measure_Ioi {t r x : ℝ} (ht : 0 < t) (hr : 0 < r) (htx : t ≤ x) :
    paretoMeasure t r (Ioi x) = ENNReal.ofReal ((x / t) ^ (-r)) := by
  have hx : 0 < x := ht.trans_le htx
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun y => ENNReal.ofReal
    (r * t ^ r * y ^ (-(r + 1)))) (fun y hy => by
      simp only [paretoPDF]; rw [jonesPareto_pdf_eq htx hy])]
  rw [← ofReal_integral_eq_lintegral_ofReal, jonesPareto_integral_tail ht hr hx]
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have : 0 < y := hx.trans hy
    simp only [Pi.zero_apply]
    positivity

/-- The Pareto survival function on all of `ℝ`: `(x/t)^{−r}` above the scale, `1` below. -/
noncomputable def jonesPareto_survival (t r x : ℝ) : ℝ :=
  if t ≤ x then (x / t) ^ (-r) else 1

theorem jonesPareto_measureReal_Ioi {t r x : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (paretoMeasure t r).real (Ioi x) = jonesPareto_survival t r x := by
  have := isProbabilityMeasure_paretoMeasure ht hr
  unfold jonesPareto_survival
  split_ifs with htx
  · rw [measureReal_def, jonesPareto_measure_Ioi ht hr htx, ENNReal.toReal_ofReal]
    have : 0 < x := ht.trans_le htx
    positivity
  · push Not at htx
    have h1 : paretoMeasure t r (Ioi t) = 1 := by
      rw [jonesPareto_measure_Ioi ht hr le_rfl, div_self ht.ne', Real.one_rpow,
        ENNReal.ofReal_one]
    have h2 : paretoMeasure t r (Ioi x) = 1 :=
      le_antisymm prob_le_one (h1 ▸ measure_mono (Ioi_subset_Ioi htx.le))
    rw [measureReal_def, h2, ENNReal.toReal_one]

theorem jonesPareto_survival_pos {t r x : ℝ} (ht : 0 < t) : 0 < jonesPareto_survival t r x := by
  unfold jonesPareto_survival
  split_ifs with h
  · have : 0 < x := ht.trans_le h
    positivity
  · exact one_pos

end JonesParetoLaw

section JonesParetoLeontief

/-- Acemoglu, (15.50), MS p. 597: output from idea `(a, b)` with Leontief technology,
`min{bK, aL}`. -/
noncomputable def jonesPareto_leontief (a b K L : ℝ) : ℝ := min (b * K) (a * L)

/-- Acemoglu, (15.53), MS p. 598: the global production function with `N` ideas and a single
idea in use, `max_{i<N} min{b_i K, a_i L}`. -/
noncomputable def jonesPareto_global (a b : ℕ → ℝ) (N : ℕ) (K L : ℝ) : ℝ :=
  ⨆ i : Fin N, jonesPareto_leontief (a i) (b i) K L

/-- Acemoglu, (15.53)–(15.54), MS p. 598: with `N ≥ 1` ideas, global output is at most `y` iff
every idea produces at most `y`. -/
theorem jonesPareto_global_le_iff {a b : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {K L y : ℝ} :
    jonesPareto_global a b N K L ≤ y ↔ ∀ i < N, jonesPareto_leontief (a i) (b i) K L ≤ y := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold jonesPareto_global
  rw [ciSup_le_iff (Set.finite_range _).bddAbove]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

end JonesParetoLeontief

section JonesParetoJoint

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For independent `a`, `b` with Pareto laws `(γ_a, α)` and `(γ_b, β)`, the joint survival
function is the product of the marginal ones at every threshold. -/
theorem jonesPareto_joint_survival {P : Measure Ω} [IsProbabilityMeasure P] {a b : Ω → ℝ}
    {γa γb α β : ℝ} (hγa : 0 < γa) (hγb : 0 < γb) (hα : 0 < α) (hβ : 0 < β)
    (ha : Measurable a) (hb : Measurable b) (hind : IndepFun a b P)
    (hla : P.map a = paretoMeasure γa α) (hlb : P.map b = paretoMeasure γb β) (a0 b0 : ℝ) :
    P.real {ω | a0 < a ω ∧ b0 < b ω} =
      jonesPareto_survival γb β b0 * jonesPareto_survival γa α a0 := by
  have hset : {ω | a0 < a ω ∧ b0 < b ω} = a ⁻¹' Ioi a0 ∩ b ⁻¹' Ioi b0 := by ext; simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi
    measurableSet_Ioi, ENNReal.toReal_mul, ← Measure.map_apply ha measurableSet_Ioi,
    ← Measure.map_apply hb measurableSet_Ioi, hla, hlb, ← measureReal_def, ← measureReal_def,
    jonesPareto_measureReal_Ioi hγa hα, jonesPareto_measureReal_Ioi hγb hβ]
  ring

/-- Acemoglu, (15.51), MS p. 598: for independent Pareto coefficients and thresholds above the
scales, `Pr[a_i > a and b_i > b] = (b/γ_b)^{−β}(a/γ_a)^{−α}`. (The book writes `≥`; the
laws are continuous, so this makes no difference.) -/
theorem equation_15_51 {P : Measure Ω} [IsProbabilityMeasure P] {a b : Ω → ℝ}
    {γa γb α β a0 b0 : ℝ} (hγa : 0 < γa) (hγb : 0 < γb) (hα : 0 < α) (hβ : 0 < β)
    (ha : Measurable a) (hb : Measurable b) (hind : IndepFun a b P)
    (hla : P.map a = paretoMeasure γa α) (hlb : P.map b = paretoMeasure γb β)
    (ha0 : γa ≤ a0) (hb0 : γb ≤ b0) :
    P.real {ω | a0 < a ω ∧ b0 < b ω} = (b0 / γb) ^ (-β) * (a0 / γa) ^ (-α) := by
  rw [jonesPareto_joint_survival hγa hγb hα hβ ha hb hind hla hlb]
  simp [jonesPareto_survival, ha0, hb0]

/-- Acemoglu, (15.52), MS p. 598, **corrected**: the output `Ỹ = min{bK, aL}` of one idea has
`Pr[Ỹ ≤ y] = 1 − γK^βL^α y^{−(α+β)}`, `γ = γ_a^α γ_b^β`, for `y ≥ max{γ_b K, γ_a L}` (the book
prints `min`). -/
theorem equation_15_52 {P : Measure Ω} [IsProbabilityMeasure P] {a b : Ω → ℝ}
    {γa γb α β K L y : ℝ} (hγa : 0 < γa) (hγb : 0 < γb) (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < K) (hL : 0 < L) (ha : Measurable a) (hb : Measurable b) (hind : IndepFun a b P)
    (hla : P.map a = paretoMeasure γa α) (hlb : P.map b = paretoMeasure γb β)
    (hy : max (γb * K) (γa * L) ≤ y) :
    P.real {ω | jonesPareto_leontief (a ω) (b ω) K L ≤ y} =
      1 - γa ^ α * γb ^ β * K ^ β * L ^ α * y ^ (-(α + β)) := by
  have hyK : γb ≤ y / K := by rw [le_div_iff₀ hK]; linarith [le_max_left (γb * K) (γa * L)]
  have hyL : γa ≤ y / L := by rw [le_div_iff₀ hL]; linarith [le_max_right (γb * K) (γa * L)]
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) (le_max_left (γb * K) (γa * L) |>.trans hy)
  have hcompl : {ω | jonesPareto_leontief (a ω) (b ω) K L ≤ y} =
      {ω | y / L < a ω ∧ y / K < b ω}ᶜ := by
    ext ω
    simp only [jonesPareto_leontief, Set.mem_ofPred_eq, Set.mem_compl_iff, min_le_iff,
      not_and_or, not_lt, le_div_iff₀ hK, le_div_iff₀ hL]
    exact or_comm
  have hmeas : MeasurableSet {ω | y / L < a ω ∧ y / K < b ω} :=
    (measurableSet_lt measurable_const ha).inter (measurableSet_lt measurable_const hb)
  rw [hcompl, measureReal_compl hmeas, probReal_univ,
    equation_15_51 hγa hγb hα hβ ha hb hind hla hlb hyL hyK]
  congr 1
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  ring

/-- Two independent Pareto(1, 1) coordinates on `Fin 2 → ℝ` (a concrete instance of the
hypotheses of `equation_15_51`–`equation_15_52`). -/
theorem jonesPareto_pair_instance :
    IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1) ∧
      IndepFun (fun ω : Fin 2 → ℝ => ω 0) (fun ω => ω 1)
        (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1) ∧
      (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1).map (fun ω => ω 0) = paretoMeasure 1 1 ∧
      (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1).map (fun ω => ω 1) = paretoMeasure 1 1 := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  refine ⟨inferInstance, ?_, (measurePreserving_eval _ 0).map_eq,
    (measurePreserving_eval _ 1).map_eq⟩
  have h := iIndepFun_pi (μ := fun _ : Fin 2 => paretoMeasure 1 1)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  exact h.indepFun (by decide : (0 : Fin 2) ≠ 1)

/-- Acemoglu, (15.52), MS p. 598, **printed range false**: with `y ≥ min{γ_b K, γ_a L}` only, the
formula fails. Instance: `γ_a = γ_b = α = β = 1`, `K = 2`, `L = 1`, `y = 3/2`; then
`Pr[Ỹ ≤ y] = 1/3` while the formula gives `1/9`. -/
theorem equation_15_52_printed_false :
    ¬ ∀ (P : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure P] (a b : (Fin 2 → ℝ) → ℝ)
      (γa γb α β K L y : ℝ), 0 < γa → 0 < γb → 0 < α → 0 < β → 0 < K → 0 < L →
      Measurable a → Measurable b → IndepFun a b P → P.map a = paretoMeasure γa α →
      P.map b = paretoMeasure γb β → min (γb * K) (γa * L) ≤ y →
      P.real {ω | jonesPareto_leontief (a ω) (b ω) K L ≤ y} =
        1 - γa ^ α * γb ^ β * K ^ β * L ^ α * y ^ (-(α + β)) := by
  intro H
  obtain ⟨hP, hind, hla, hlb⟩ := jonesPareto_pair_instance
  have h := H _ (fun ω => ω 0) (fun ω => ω 1) 1 1 1 1 2 1 (3 / 2) one_pos one_pos one_pos
    one_pos two_pos one_pos (measurable_pi_apply 0) (measurable_pi_apply 1) hind hla hlb
    (by norm_num)
  have hcompl : {ω : Fin 2 → ℝ | jonesPareto_leontief (ω 0) (ω 1) 2 1 ≤ 3 / 2} =
      {ω | 3 / 2 < ω 0 ∧ 3 / 4 < ω 1}ᶜ := by
    ext ω
    simp only [jonesPareto_leontief, Set.mem_ofPred_eq, Set.mem_compl_iff, min_le_iff,
      not_and_or, not_lt]
    constructor <;> rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hmeas : MeasurableSet {ω : Fin 2 → ℝ | 3 / 2 < ω 0 ∧ 3 / 4 < ω 1} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  rw [hcompl, measureReal_compl hmeas, probReal_univ,
    jonesPareto_joint_survival one_pos one_pos one_pos one_pos (measurable_pi_apply 0)
      (measurable_pi_apply 1) hind hla hlb] at h
  simp only [jonesPareto_survival] at h
  norm_num at h

end JonesParetoJoint

section JonesParetoMaximum

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Acemoglu, (15.54), MS p. 598: if `Y_0, Y_1, …` are independent with common CDF `H`, the
maximum of the first `N` has CDF `H^N`: `Pr[Y_i ≤ y for all i < N] = H(y)^N`. -/
theorem equation_15_54 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {H : ℝ → ℝ} (hind : iIndepFun Y P) (hH : ∀ i y, P.real {ω | Y i ω ≤ y} = H y)
    (N : ℕ) (y : ℝ) :
    P.real {ω | ∀ i < N, Y i ω ≤ y} = H y ^ N := by
  have hset : {ω | ∀ i < N, Y i ω ≤ y} = ⋂ i ∈ Finset.range N, Y i ⁻¹' Iic y := by
    ext ω; simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  have : ∀ i ∈ Finset.range N, (P (Y i ⁻¹' Iic y)).toReal = H y := fun i _ => by
    rw [← measureReal_def, ← hH i y]; rfl
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]

/-- Acemoglu, §15.8, MS p. 598: when `0 ≤ H(y) < 1`, `H(y)^N → 0`: without normalisation the
maximum of the draws grows without bound. -/
theorem equation_15_54_tendsto_zero {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) :
    Tendsto (fun N : ℕ => h ^ N) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

/-- Acemoglu, (15.55), MS p. 599: with `H(z) = 1 − c z^{−s}` (`c = γK^βL^α`, `s = α + β`) and
the normaliser `n = (cN)^{1/s}`, `H(n y)^N = (1 − y^{−s}/N)^N`. -/
theorem equation_15_55 {c s y : ℝ} {N : ℕ} (hc : 0 < c) (hs : 0 < s) (hy : 0 < y) (hN : 0 < N) :
    (1 - c * ((c * N) ^ (1 / s) * y) ^ (-s)) ^ N = (1 - y ^ (-s) / N) ^ N := by
  congr 2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.56)–(15.57), MS p. 599: **the Fréchet limit**. Let `Y_0, Y_1, …` be independent
with `Pr[Y_i ≤ z] = 1 − c z^{−s}` for all `z ≥ z̄` (`c > 0`, `s = α + β > 0`; (15.52) above
`max{γ_b K, γ_a L}`). Then for every `y > 0`,
`Pr[max_{i<N} Y_i ≤ (cN)^{1/s} y] → exp(−y^{−s})` as `N → ∞`. -/
theorem equation_15_56 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {c s zbar y : ℝ} (hc : 0 < c) (hs : 0 < s) (hy : 0 < y)
    (hind : iIndepFun Y P)
    (hH : ∀ i z, zbar ≤ z → P.real {ω | Y i ω ≤ z} = 1 - c * z ^ (-s)) :
    Tendsto (fun N : ℕ => P.real {ω | ∀ i < N, Y i ω ≤ (c * N) ^ (1 / s) * y}) atTop
      (𝓝 (Real.exp (-y ^ (-s)))) := by
  have hlim := Real.tendsto_one_add_div_pow_exp (-y ^ (-s))
  -- eventually the normalised threshold exceeds `z̄`
  have hgrow : Tendsto (fun N : ℕ => (c * N) ^ (1 / s) * y) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).atTop_mul_const hy
  refine hlim.congr' ?_
  filter_upwards [hgrow.eventually_ge_atTop zbar, eventually_gt_atTop 0] with N hN hN0
  -- the first `N` draws, above `z̄`, are iid with CDF `1 − c z^{−s}`
  have hset : {ω | ∀ i < N, Y i ω ≤ (c * N) ^ (1 / s) * y} =
      ⋂ i ∈ Finset.range N, Y i ⁻¹' Iic ((c * N) ^ (1 / s) * y) := by ext ω; simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  have : ∀ i ∈ Finset.range N, (P (Y i ⁻¹' Iic ((c * N) ^ (1 / s) * y))).toReal =
      1 - c * ((c * N) ^ (1 / s) * y) ^ (-s) := fun i _ => by
    rw [← measureReal_def, ← hH i _ hN]; rfl
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range,
    equation_15_55 hc hs hy hN0]
  congr 2
  ring

/-- Acemoglu, (15.56)–(15.57), MS p. 599: the Fréchet CDF `exp(−y^{−s})` (`s > 0`) is a
distribution function on `(0, ∞)`: it tends to `1` as `y → ∞` and to `0` as `y → 0⁺`. -/
theorem jonesPareto_frechet {s : ℝ} (hs : 0 < s) :
    Tendsto (fun y => Real.exp (-y ^ (-s))) atTop (𝓝 1) ∧
      Tendsto (fun y => Real.exp (-y ^ (-s))) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have h := (tendsto_rpow_neg_atTop hs).neg
    rw [neg_zero] at h
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2
  · have h1 : Tendsto (fun y : ℝ => y ^ (-s)) (𝓝[>] 0) atTop := by
      have := (tendsto_rpow_atTop hs).comp tendsto_inv_nhdsGT_zero
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp, Real.inv_rpow (le_of_lt hy), Real.rpow_neg (le_of_lt hy)]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

/-- Non-vacuity of `equation_15_54`–`equation_15_56`: the coordinates of `ℕ → ℝ` under the
infinite product of `paretoMeasure t r` are independent with common Pareto law; above `t` their
CDF is `1 − t^r z^{−r}`, the form required in `equation_15_56` with `c = t^r`, `s = r`. -/
theorem jonesPareto_iid_instance {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
    iIndepFun (fun i (ω : ℕ → ℝ) => ω i) (Measure.infinitePi fun _ => paretoMeasure t r) ∧
      ∀ i z, t ≤ z → (Measure.infinitePi fun _ => paretoMeasure t r).real
        {ω : ℕ → ℝ | ω i ≤ z} = 1 - t ^ r * z ^ (-r) := by
  intro hP
  refine ⟨iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id), fun i z hz => ?_⟩
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ => paretoMeasure t r) i
  have hset : {ω : ℕ → ℝ | ω i ≤ z} = (fun ω : ℕ → ℝ => ω i) ⁻¹' (Ioi z)ᶜ := by
    ext ω; simp
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply i)
    measurableSet_Ioi.compl, hmap, ← measureReal_def, measureReal_compl measurableSet_Ioi,
    probReal_univ, jonesPareto_measureReal_Ioi ht hr]
  simp only [jonesPareto_survival, hz, ↓reduceIte]
  rw [Real.div_rpow (ht.trans_le hz).le ht.le, Real.rpow_neg ht.le]
  field_simp

end JonesParetoMaximum

section JonesParetoFootnote

/-- The Pareto CDF is strictly below `1` everywhere. -/
theorem jonesPareto_cdf_lt_one {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (y : ℝ) :
    cdf (paretoMeasure t r) y < 1 := by
  have := isProbabilityMeasure_paretoMeasure ht hr
  rw [cdf_eq_real, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    jonesPareto_measureReal_Ioi ht hr]
  linarith [jonesPareto_survival_pos (r := r) (x := y) ht]

/-- Acemoglu, footnote 3, MS p. 599, **false as stated**: "regardless of `F`, the distribution of
the highest of `N` independent draws converges to Weibull, Gumbel or Fréchet". Without
normalisation, for the Pareto law itself `F(y)^N → 0` at every `y`, so the maximum has no
limiting distribution function at all (a limit `G` would have to tend to `1` at `∞`). (With
affine normalisation, a non-degenerate limit exists only for some `F`: Fisher–Tippett–Gnedenko.) -/
theorem footnote_15_3_printed_false {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ¬ ∃ G : ℝ → ℝ, Tendsto G atTop (𝓝 1) ∧
      ∀ y, Tendsto (fun N : ℕ => cdf (paretoMeasure t r) y ^ N) atTop (𝓝 (G y)) := by
  rintro ⟨G, hG1, hG⟩
  have hzero : ∀ y, G y = 0 := fun y =>
    tendsto_nhds_unique (hG y) (equation_15_54_tendsto_zero (cdf_nonneg _ y)
      (jonesPareto_cdf_lt_one ht hr y))
  rw [show G = fun _ => 0 from funext hzero] at hG1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hG1)

end JonesParetoFootnote

section JonesParetoMoments

/-- `(pdf y).toReal = pdf_real y`. -/
theorem jonesPareto_pdf_toReal (t r y : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (paretoPDF t r y).toReal = paretoPDFReal t r y :=
  ENNReal.toReal_ofReal (paretoPDFReal_nonneg ht hr y)

/-- Integrability against the Pareto law reduces to integrability of `pdf · g` on `(t, ∞)`. -/
theorem jonesPareto_integrable_iff {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (g : ℝ → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    IntegrableOn g s (paretoMeasure t r) ↔
      IntegrableOn (fun y => paretoPDFReal t r y * g y) s := by
  rw [IntegrableOn, paretoMeasure, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul'
      (show Measurable (paretoPDF t r) from (measurable_paretoPDFReal t r).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpdf : ∀ x, (ENNReal.ofReal (paretoPDFReal t r x)).toReal = paretoPDFReal t r x :=
    fun x => ENNReal.toReal_ofReal (paretoPDFReal_nonneg ht.le hr.le x)
  simp only [smul_eq_mul, paretoPDF, hpdf]
  rfl

/-- Acemoglu, Exercise 15.31, MS p. 610, **corrected**: the Pareto law with scale `t` and index
`α` has finite variance iff `α > 2`. -/
theorem exercise_15_31 {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    evariance id (paretoMeasure t α) < ⊤ ↔ 2 < α := by
  have := isProbabilityMeasure_paretoMeasure ht hα
  rw [evariance_lt_top_iff_memLp aestronglyMeasurable_id,
    memLp_two_iff_integrable_sq aestronglyMeasurable_id, ← integrableOn_univ,
    jonesPareto_integrable_iff ht hα _ _ MeasurableSet.univ]
  have heq : (fun y => paretoPDFReal t α y * id y ^ 2) =
      (Ici t).indicator (fun y => α * t ^ α * y ^ (1 - α)) := by
    funext y
    simp only [Set.indicator, Set.mem_Ici, paretoPDFReal, id]
    split_ifs with h
    · have hy : 0 < y := ht.trans_le h
      rw [show (1 - α) = -(α + 1) + 2 by ring, Real.rpow_add hy, Real.rpow_two]
      ring
    · ring
  rw [heq, integrableOn_univ, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  rw [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)),
    ← IntegrableOn, integrableOn_Ioi_rpow_iff ht]
  constructor <;> intro h <;> linarith

/-- Acemoglu, p. 597 and Exercise 15.31, MS pp. 597, 610, **printed claim false**: "the variance
of a Pareto-distributed variable is infinite" fails for `α = 3`. -/
theorem exercise_15_31_printed_false :
    ¬ ∀ t α : ℝ, 0 < t → 0 < α → evariance id (paretoMeasure t α) = ⊤ := by
  intro H
  have h := (exercise_15_31 one_pos (by norm_num : (0 : ℝ) < 3)).2 (by norm_num)
  rw [H 1 3 one_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- Acemoglu, Exercise 15.32, MS p. 610: the conditional mean `E[y | y > y₀]` is finite iff
`α > 1`: `y` is integrable on `(y₀, ∞)` (`y₀ ≥ t`) iff `α > 1`. -/
theorem exercise_15_32_integrable_iff {t α y0 : ℝ} (ht : 0 < t) (hα : 0 < α) (hy0 : t ≤ y0) :
    IntegrableOn (fun y => y) (Ioi y0) (paretoMeasure t α) ↔ 1 < α := by
  have hy0p : 0 < y0 := ht.trans_le hy0
  rw [jonesPareto_integrable_iff ht hα _ _ measurableSet_Ioi]
  have heq : EqOn (fun y => paretoPDFReal t α y * y) (fun y => α * t ^ α * y ^ (-α)) (Ioi y0) := by
    intro y hy
    have hyp : 0 < y := hy0p.trans hy
    simp only
    rw [jonesPareto_pdf_eq hy0 hy, show -α = -(α + 1) + 1 by ring, Real.rpow_add hyp,
      Real.rpow_one]
    ring
  rw [integrableOn_congr_fun heq measurableSet_Ioi, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)), ← IntegrableOn,
    integrableOn_Ioi_rpow_iff hy0p]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 15.32, MS p. 610: for `α > 1` and `y₀ ≥ t`,
`E[y | y > y₀] = (∫_{y>y₀} y dP)/P(y > y₀) = α y₀/(α − 1)`, proportional to `y₀`. (The book's
display has a stray factor `C^{−α}`.) -/
theorem exercise_15_32 {t α y0 : ℝ} (ht : 0 < t) (hα : 1 < α) (hy0 : t ≤ y0) :
    (∫ y in Ioi y0, y ∂(paretoMeasure t α)) / (paretoMeasure t α).real (Ioi y0) =
      α * y0 / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hy0p : 0 < y0 := ht.trans_le hy0
  rw [jonesPareto_measureReal_Ioi ht hα0]
  simp only [jonesPareto_survival, hy0, ↓reduceIte]
  rw [paretoMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul'
    _ (show Measurable (paretoPDF t α) from (measurable_paretoPDFReal t α).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : EqOn (fun y => (paretoPDF t α y).toReal • y) (fun y => α * t ^ α * y ^ (-α))
      (Ioi y0) := by
    intro y hy
    have hyp : 0 < y := hy0p.trans hy
    simp only [smul_eq_mul, paretoPDF]
    rw [ENNReal.toReal_ofReal (paretoPDFReal_nonneg ht.le hα0.le y), jonesPareto_pdf_eq hy0 hy,
      show -α = -(α + 1) + 1 by ring, Real.rpow_add hyp,
      Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hy0p, Real.div_rpow hy0p.le ht.le,
    Real.rpow_neg hy0p.le, Real.rpow_neg ht.le, show -α + 1 = -(α - 1) by ring,
    Real.rpow_neg hy0p.le]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : y0 ^ (α - 1) * y0 = y0 ^ α := by
    rw [← Real.rpow_add_one hy0p.ne']; ring_nf
  have : 0 < t ^ α := by positivity
  have : 0 < y0 ^ (α - 1) := by positivity
  field_simp
  rw [← h2]

end JonesParetoMoments

section JonesParetoAggregation

/-- Acemoglu, Exercise 15.30, MS p. 610: **with competitive factor markets several ideas are
used.** Three ideas `(a, b)`: `(1, 1)`, `(9/10, 10)`, `(10, 9/10)`, with `K = L = 1`. Used alone,
idea 1 is best (output `1`; the others give `9/10`). Splitting capital and labour between ideas
2 and 3 (`(k, l) = (81/1000, 9/10)` and `(919/1000, 1/10)`) produces `1.6371 > 1`. So
output-maximising (competitive) allocations use more than one idea, and the single-idea global
production function (15.53) understates output: the exact aggregation of §15.8 fails
(part 2). -/
theorem exercise_15_30 :
    jonesPareto_leontief 1 1 1 1 = 1 ∧ jonesPareto_leontief (9 / 10) 10 1 1 = 9 / 10 ∧
      jonesPareto_leontief 10 (9 / 10) 1 1 = 9 / 10 ∧
      (81 / 1000 : ℝ) + 919 / 1000 = 1 ∧ (9 / 10 : ℝ) + 1 / 10 = 1 ∧
      max (jonesPareto_leontief 1 1 1 1)
          (max (jonesPareto_leontief (9 / 10) 10 1 1) (jonesPareto_leontief 10 (9 / 10) 1 1)) <
        min (10 * (81 / 1000)) (9 / 10 * (9 / 10)) +
          min (9 / 10 * (919 / 1000)) (10 * (1 / 10)) := by
  simp only [jonesPareto_leontief]
  norm_num

end JonesParetoAggregation

end Acemoglu.DirectedTechnicalChange
