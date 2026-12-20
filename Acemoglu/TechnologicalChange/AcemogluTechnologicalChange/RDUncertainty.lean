/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Convex.Deriv

/-! # Individual R&D uncertainty and the stock market (Acemoglu, Example 12.2)

Acemoglu, *Introduction to Modern Economic Growth*, §12.5, Example 12.2, MS pp. 466–467.

A household with endowment `y > 0` and utility `u` (strictly increasing, concave, `u′ → ∞` at
`0`) can invest `x ∈ [0, y]` in a project that returns `1 + R` per unit with probability `p` and
`0` otherwise, `1 + R > 1/p`.

* A single project: expected utility `W(x) = (1 − p)u(y − x) + pu(y + Rx)` (`rdObjective`); at an
  interior optimum `u′(y − x)/u′(y + Rx) = pR/(1 − p)` (`example_12_2_foc`); the Inada condition
  rules out investing everything: some `x < y` beats `x = y` (`example_12_2_not_all`), so every
  optimum on `[0, y]` has `x < y` (`example_12_2_lt`).
* Many independent projects: investing `x/N` in each of `N` projects with i.i.d. returns, the
  strong law of large numbers (Mathlib's `ProbabilityTheory.strong_law_ae`) gives consumption
  `→ y + (p(1 + R) − 1)x` almost surely and utility `→ u(y + (p(1 + R) − 1)x)`
  (`example_12_2_diversified`); this is strictly increasing in `x`, so `x = y` is the unique
  optimum (`example_12_2_risk_neutral`).
* The hypotheses of the diversified case hold for i.i.d. Bernoulli returns on the infinite
  product space `ℕ → Bool` (`example_12_2_instance`).
-/

namespace Acemoglu.TechnologicalChange

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- Expected utility from investing `x` in one risky project (Acemoglu, p. 467):
`(1 − p)u(y − x) + pu(y + Rx)`. -/
noncomputable def rdObjective (u : ℝ → ℝ) (p R y x : ℝ) : ℝ :=
  (1 - p) * u (y - x) + p * u (y + R * x)

/-- Acemoglu, Example 12.2, MS p. 467, the first-order condition: if `x ∈ (0, y)` maximises
expected utility over `[0, y]`, `u` has derivative `u′` at positive consumption levels and
`u′(y + Rx) > 0`, then `u′(y − x)/u′(y + Rx) = pR/(1 − p)`. -/
theorem example_12_2_foc {u u' : ℝ → ℝ} {p R y x : ℝ} (hp1 : p < 1) (hR : 0 < R)
    (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hx : x ∈ Ioo 0 y)
    (hmax : ∀ x' ∈ Icc 0 y, rdObjective u p R y x' ≤ rdObjective u p R y x)
    (hpos : 0 < u' (y + R * x)) : u' (y - x) / u' (y + R * x) = p * R / (1 - p) := by
  have h1 : HasDerivAt (fun x' => y - x') (-1) x := by
    simpa using (hasDerivAt_id x).const_sub y
  have h2 : HasDerivAt (fun x' => y + R * x') R x := by
    simpa using ((hasDerivAt_id x).const_mul R).const_add y
  have hd1 := ((hu (y - x) (by linarith [hx.2])).comp x h1).const_mul (1 - p)
  have hd2 := ((hu (y + R * x) (by have := hx.1; have := hx.2; nlinarith)).comp x h2).const_mul p
  have hd := hd1.add hd2
  have hloc : IsLocalMax (rdObjective u p R y) x := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with x' hx'
    exact hmax x' hx'
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [div_eq_div_iff hpos.ne' (by linarith)]
  linarith

/-- Acemoglu, Example 12.2, MS p. 467 ("the assumption `lim_{c→0} u′(c) = ∞` implies `x < y`"):
with `u` concave on `[0, ∞)`, differentiable at positive consumption, `u′(c) → ∞` as `c → 0⁺`,
`0 < p < 1`, `R > 0`, `y > 0`, some `x ∈ (0, y)` gives strictly higher expected utility than
investing everything. -/
theorem example_12_2_not_all {u u' : ℝ → ℝ} {p R y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hy : 0 < y) (hconc : ConcaveOn ℝ (Ici 0) u) (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hinada : Tendsto u' (𝓝[>] 0) atTop) :
    ∃ x ∈ Ioo 0 y, rdObjective u p R y y < rdObjective u p R y x := by
  set K := p * R * u' y / (1 - p) + 1 with hK
  obtain ⟨b, hbK, hb⟩ := ((hinada.eventually (eventually_gt_atTop K)).and
    (Ioo_mem_nhdsGT hy)).exists
  have hb0 : 0 < b := hb.1
  have hby : b < y := hb.2
  refine ⟨y - b, ⟨by linarith, by linarith⟩, ?_⟩
  -- consumption in the bad state: `u(0) ≤ u(b) − u′(b)b`
  have hA : u' b ≤ slope u 0 b :=
    hconc.le_slope_of_hasDerivAt (mem_Ici.2 le_rfl) (mem_Ici.2 hb0.le) hb0 (hu b hb0)
  rw [slope_def_field, sub_zero, le_div_iff₀ hb0] at hA
  -- the good state: `u(y + Ry) − u(a) ≤ u′(a)Rb` with `a = y + R(y − b)`
  set a := y + R * (y - b) with ha
  have hya : y < a := by rw [ha]; nlinarith
  have hac : a < y + R * y := by rw [ha]; nlinarith
  have hB : slope u a (y + R * y) ≤ u' a :=
    hconc.slope_le_of_hasDerivAt (mem_Ici.2 (by linarith)) (mem_Ici.2 (by nlinarith)) hac
      (hu a (by linarith))
  rw [slope_def_field, div_le_iff₀ (by linarith)] at hB
  -- `u′(a) ≤ u′(y)`
  have hC1 : u' a ≤ slope u y a :=
    hconc.le_slope_of_hasDerivAt (mem_Ici.2 hy.le) (mem_Ici.2 (by linarith)) hya
      (hu a (by linarith))
  have hC2 : slope u y a ≤ u' y :=
    hconc.slope_le_of_hasDerivAt (mem_Ici.2 hy.le) (mem_Ici.2 (by linarith)) hya (hu y hy)
  have hC : u' a ≤ u' y := hC1.trans hC2
  have hgap : y + R * y - a = R * b := by rw [ha]; ring
  rw [hgap] at hB
  have hKb : (1 - p) * u' b > p * R * u' y + (1 - p) := by
    have := mul_lt_mul_of_pos_left hbK (by linarith : (0 : ℝ) < 1 - p)
    rw [hK, mul_add, mul_div_cancel₀ _ (by linarith)] at this
    linarith
  have hRb : p * (u' a * (R * b)) ≤ p * (u' y * (R * b)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) hp0.le
  unfold rdObjective
  rw [sub_self, sub_sub_cancel]
  nlinarith [mul_lt_mul_of_pos_right hKb hb0]

/-- Acemoglu, Example 12.2, MS p. 467: under the hypotheses of `example_12_2_not_all`, every
maximiser of expected utility over `[0, y]` invests strictly less than the endowment. -/
theorem example_12_2_lt {u u' : ℝ → ℝ} {p R y xs : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hy : 0 < y) (hconc : ConcaveOn ℝ (Ici 0) u) (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hinada : Tendsto u' (𝓝[>] 0) atTop) (hxs : xs ∈ Icc 0 y)
    (hmax : ∀ x ∈ Icc 0 y, rdObjective u p R y x ≤ rdObjective u p R y xs) : xs < y := by
  rcases hxs.2.lt_or_eq with h | h
  · exact h
  · obtain ⟨x, hx, hlt⟩ := example_12_2_not_all hp0 hp1 hR hy hconc hu hinada
    have := hmax x ⟨hx.1.le, hx.2.le⟩
    rw [h] at this
    linarith

/-- Acemoglu, Example 12.2, MS p. 467, the diversified portfolio: let `X i` be the gross return
per unit of project `i`, integrable, pairwise independent and identically distributed with mean
`p(1 + R)`. Investing `x/N` in each of the first `N` projects, consumption
`y − x + (x/N)Σ_{i<N} Xᵢ` converges almost surely to `y + (p(1 + R) − 1)x` (strong law of large
numbers), and for continuous `u` so does utility, to `u(y + (p(1 + R) − 1)x)`. -/
theorem example_12_2_diversified {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {u : ℝ → ℝ} {p R y x : ℝ} (hint : Integrable (X 0) P)
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hmean : ∫ ω, X 0 ω ∂P = p * (1 + R))
    (hu : Continuous u) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ => y - x + x * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω)) atTop
          (𝓝 (y + (p * (1 + R) - 1) * x)) ∧
        Tendsto (fun N : ℕ => u (y - x + x * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω))) atTop
          (𝓝 (u (y + (p * (1 + R) - 1) * x))) := by
  filter_upwards [strong_law_ae X hint hindep hident] with ω hω
  simp only [smul_eq_mul] at hω
  rw [hmean] at hω
  have hc : Tendsto (fun N : ℕ => y - x + x * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω)) atTop
      (𝓝 (y + (p * (1 + R) - 1) * x)) := by
    have := (hω.const_mul x).const_add (y - x)
    convert this using 2
    ring
  exact ⟨hc, (hu.tendsto _).comp hc⟩

/-- Acemoglu, Example 12.2, MS p. 467: since `1 + R > 1/p`, the almost-sure utility
`u(y + (p(1 + R) − 1)x)` of the diversified portfolio is strictly increasing in `x` for strictly
increasing `u`, so `x = y` is its unique maximiser on `[0, y]`: the household acts
risk-neutrally. -/
theorem example_12_2_risk_neutral {u : ℝ → ℝ} {p R y : ℝ} (hp0 : 0 < p) (hR : 1 / p < 1 + R)
    (hu : StrictMono u) :
    0 < p * (1 + R) - 1 ∧ StrictMono (fun x => u (y + (p * (1 + R) - 1) * x)) ∧
      ∀ x ∈ Icc 0 y, x ≠ y → u (y + (p * (1 + R) - 1) * x) < u (y + (p * (1 + R) - 1) * y) := by
  have hk : 0 < p * (1 + R) - 1 := by
    rw [div_lt_iff₀ hp0] at hR; linarith
  have hmono : StrictMono (fun x => u (y + (p * (1 + R) - 1) * x)) := fun a b hab =>
    hu (by nlinarith)
  exact ⟨hk, hmono, fun x hx hne => hmono (lt_of_le_of_ne hx.2 hne)⟩

/-- The two-point law on `Bool`: `true` (success) with probability `p`. -/
noncomputable def rdCoin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The gross return of a project: `1 + R` on success, `0` on failure. -/
noncomputable def rdReturn (R : ℝ) (b : Bool) : ℝ := if b then 1 + R else 0

theorem rdCoin_univ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : rdCoin p univ = 1 := by
  simp only [rdCoin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

/-- Acemoglu, Example 12.2, MS p. 467, non-vacuity of `example_12_2_diversified`: on the product
space `ℕ → Bool` with i.i.d. coordinates of law `rdCoin p` (`0 ≤ p ≤ 1`), the returns
`Xᵢ(ω) = rdReturn R (ωᵢ)` are integrable, pairwise independent, identically distributed, with
mean `p(1 + R)`. -/
theorem example_12_2_instance {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    haveI : IsProbabilityMeasure (rdCoin p) := ⟨rdCoin_univ hp0 hp1⟩
    Integrable (fun ω : ℕ → Bool => rdReturn R (ω 0)) (Measure.infinitePi fun _ => rdCoin p) ∧
      (Pairwise fun i j => IndepFun (fun ω : ℕ → Bool => rdReturn R (ω i))
        (fun ω => rdReturn R (ω j)) (Measure.infinitePi fun _ => rdCoin p)) ∧
      (∀ i, IdentDistrib (fun ω : ℕ → Bool => rdReturn R (ω i)) (fun ω => rdReturn R (ω 0))
        (Measure.infinitePi fun _ => rdCoin p) (Measure.infinitePi fun _ => rdCoin p)) ∧
      ∫ ω, rdReturn R (ω 0) ∂(Measure.infinitePi fun _ => rdCoin p) = p * (1 + R) := by
  have : IsProbabilityMeasure (rdCoin p) := ⟨rdCoin_univ hp0 hp1⟩
  have hf : Measurable (rdReturn R) := measurable_of_countable _
  have hev : ∀ i, Measurable fun ω : ℕ → Bool => ω i := fun i => measurable_pi_apply i
  have hmap : ∀ i, (Measure.infinitePi fun _ => rdCoin p).map (fun ω : ℕ → Bool => ω i) =
      rdCoin p := fun i => Measure.infinitePi_map_eval _ i
  have hlaw : ∀ i, (Measure.infinitePi fun _ => rdCoin p).map
      (fun ω : ℕ → Bool => rdReturn R (ω i)) = (rdCoin p).map (rdReturn R) := by
    intro i
    rw [show (fun ω : ℕ → Bool => rdReturn R (ω i)) = rdReturn R ∘ (fun ω => ω i) from rfl,
      ← Measure.map_map hf (hev i), hmap i]
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · refine Integrable.of_bound (C := |1 + R|) ((hf.comp (hev 0)).aestronglyMeasurable) ?_
    filter_upwards with ω
    unfold rdReturn
    split_ifs <;> simp
  · intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ => rdCoin p) (X := fun _ => rdReturn R)
      (fun _ => hf)).indepFun hij
  · exact ⟨(hf.comp (hev i)).aemeasurable, (hf.comp (hev 0)).aemeasurable,
      by rw [hlaw i, hlaw 0]⟩
  · have h1 : ∫ ω, rdReturn R (ω 0) ∂(Measure.infinitePi fun _ => rdCoin p) =
        ∫ b, rdReturn R b ∂(rdCoin p) := by
      have := integral_map (μ := Measure.infinitePi fun _ => rdCoin p) (hev 0).aemeasurable
        (hf.aestronglyMeasurable (μ := (Measure.infinitePi fun _ => rdCoin p).map
          (fun ω : ℕ → Bool => ω 0)))
      rw [hmap 0] at this
      exact this.symm
    rw [h1, rdCoin, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [rdReturn, ENNReal.toReal_ofReal hp0]
    · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

end Acemoglu.TechnologicalChange
