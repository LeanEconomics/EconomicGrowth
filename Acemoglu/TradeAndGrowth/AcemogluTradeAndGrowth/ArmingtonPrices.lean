/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import RealExchangeRate.CESIndex

/-! # Prices in the Acemoglu–Ventura world economy (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.4.2–§19.4.3,
MS pp. 773–783.

* Exercise 19.11, the Cobb–Douglas layer: the technology `χ K^{1−τ} X^τ` (X the bundle of
  intermediates, price index `P`) has unit cost `r^{1−τ} P^τ` exactly when
  `χ = (1−τ)^{−(1−τ)} τ^{−τ}` (`armingtonChi`, `exercise_19_11`); the investment technology
  `ζ^{−1} χ K^{1−τ} X^τ` has unit cost `ζ r^{1−τ} P^τ` (`exercise_19_11_investment`). These are
  (19.26)–(19.27) with `P` the ideal index; with the normalisation (19.31) `P = 1` they give
  (19.32) (`equation_19_32`).
* Exercise 19.11, the CES layer, for two countries (`μ` and `1 − μ` varieties, `N = 1`):
  the ideal price index `(μ p₁^{1−ε} + (1−μ) p₂^{1−ε})^{1/(1−ε)}` is the least cost of one unit
  of the CES bundle (`exercise_19_11_ces`), from Obstfeld–Rogoff's `cesPrice_isLeast_cost`
  through `armington_ces_two_country` (per-variety quantities ↔ country totals).
  (19.31) `1 = Σ μ_j p_j^{1−ε}` (`equation_19_31`).
* Exercise 19.13: (1) the trade balance (19.33) `Y_j = μ_j r_j^{1−ε} Y` from capital-market
  clearing (19.25) (`exercise_19_13_1`); (2) imports equal exports and the import share of GDP
  is `τ(1 − μ_j r_j^{1−ε})`, which is `τ` only in the small-country limit
  (`exercise_19_13_2`).
* §19.4.3: three-factor Cobb–Douglas duality (`armington_cobbDouglas3_cost`); with the corrected
  consumption technology `K^{(1−τ)γ} L^{(1−τ)(1−γ)} X^τ` the unit cost is (19.41)
  `p^C = w^{(1−τ)(1−γ)} r^{(1−τ)γ}` and labour's cost share is `(1−γ)(1−τ)`, as (19.43) uses
  (`equation_19_41`). The production function printed on MS p. 780 has the two exponents
  swapped: no normalising constant makes its unit cost equal to the printed one
  (`armington_consumption_technology_printed_false`).
* MS p. 783: `p^I/p^C = ζ (r/w)^{(1−γ)(1−τ)}` (`armington_relative_investment_price`).
-/

namespace Acemoglu.TradeAndGrowth

open Real
open ObstfeldRogoff.RealExchangeRate.CESIndex

section ArmingtonPrices

/-- Acemoglu, Exercise 19.11, MS p. 803: the normalising constant of (19.23)–(19.24),
`χ = (1−τ)^{−(1−τ)} τ^{−τ}`. -/
noncomputable def armingtonChi (τ : ℝ) : ℝ := (1 - τ) ^ (-(1 - τ)) * τ ^ (-τ)

theorem armingtonChi_pos {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) : 0 < armingtonChi τ := by
  unfold armingtonChi
  have : 0 < 1 - τ := by linarith
  positivity

/-- `(x/y)^a` for nonnegative `x`, positive `y`. -/
theorem armington_div_rpow {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x / y) ^ a = x ^ a / y ^ a := Real.div_rpow hx hy.le a

/-- Acemoglu, Exercise 19.11, MS p. 803 (the Cobb–Douglas layer of (19.26)): with
`χ = armingtonChi τ`, every input bundle `(K, X) ≥ 0` producing at least one unit of
`χ K^{1−τ} X^τ` costs at least `r^{1−τ} P^τ`, and the bundle `K = (1−τ)c/r`, `X = τc/P`,
`c = r^{1−τ} P^τ`, produces exactly one unit at cost `c`. So `r^{1−τ}P^τ` is the unit cost. -/
theorem exercise_19_11 {τ r P : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r) (hP : 0 < P) :
    (∀ K X : ℝ, 0 ≤ K → 0 ≤ X → 1 ≤ armingtonChi τ * K ^ (1 - τ) * X ^ τ →
      r ^ (1 - τ) * P ^ τ ≤ r * K + P * X) ∧
    armingtonChi τ * ((1 - τ) * (r ^ (1 - τ) * P ^ τ) / r) ^ (1 - τ) *
        (τ * (r ^ (1 - τ) * P ^ τ) / P) ^ τ = 1 ∧
    r * ((1 - τ) * (r ^ (1 - τ) * P ^ τ) / r) + P * (τ * (r ^ (1 - τ) * P ^ τ) / P) =
      r ^ (1 - τ) * P ^ τ := by
  have h1τ : 0 < 1 - τ := by linarith
  have hc : 0 < r ^ (1 - τ) * P ^ τ := by positivity
  refine ⟨fun K X hK hX hprod => ?_, ?_, ?_⟩
  · have hAM := Real.geom_mean_le_arith_mean2_weighted h1τ.le hτ.le
      (div_nonneg (mul_nonneg hr.le hK) h1τ.le) (div_nonneg (mul_nonneg hP.le hX) hτ.le)
      (by ring : (1 - τ) + τ = 1)
    have e1 : (1 - τ) * (r * K / (1 - τ)) + τ * (P * X / τ) = r * K + P * X := by
      field_simp
    have e2 : (r * K / (1 - τ)) ^ (1 - τ) * (P * X / τ) ^ τ =
        r ^ (1 - τ) * P ^ τ * (armingtonChi τ * K ^ (1 - τ) * X ^ τ) := by
      rw [armington_div_rpow (mul_nonneg hr.le hK) h1τ, armington_div_rpow (mul_nonneg hP.le hX) hτ,
        Real.mul_rpow hr.le hK, Real.mul_rpow hP.le hX, armingtonChi,
        Real.rpow_neg h1τ.le, Real.rpow_neg hτ.le]
      have := (Real.rpow_pos_of_pos h1τ (1 - τ)).ne'
      have := (Real.rpow_pos_of_pos hτ τ).ne'
      field_simp
    rw [e1, e2] at hAM
    nlinarith
  · set c := r ^ (1 - τ) * P ^ τ with hcdef
    have e : (1 - τ) * c / r = c * ((1 - τ) / r) := by ring
    have e' : τ * c / P = c * (τ / P) := by ring
    rw [e, e', Real.mul_rpow hc.le (div_nonneg h1τ.le hr.le), Real.mul_rpow hc.le
      (div_nonneg hτ.le hP.le), armington_div_rpow h1τ.le hr, armington_div_rpow hτ.le hP,
      armingtonChi, Real.rpow_neg h1τ.le, Real.rpow_neg hτ.le]
    have hcc : c ^ (1 - τ) * c ^ τ = c := by
      rw [← Real.rpow_add hc]; simp
    have := (Real.rpow_pos_of_pos h1τ (1 - τ)).ne'
    have := (Real.rpow_pos_of_pos hτ τ).ne'
    have := (Real.rpow_pos_of_pos hr (1 - τ)).ne'
    have := (Real.rpow_pos_of_pos hP τ).ne'
    calc ((1 - τ) ^ (1 - τ))⁻¹ * (τ ^ τ)⁻¹ * (c ^ (1 - τ) * ((1 - τ) ^ (1 - τ) / r ^ (1 - τ))) *
          (c ^ τ * (τ ^ τ / P ^ τ))
        = (c ^ (1 - τ) * c ^ τ) / (r ^ (1 - τ) * P ^ τ) := by field_simp
      _ = 1 := by rw [hcc, hcdef, div_self hc.ne']
  · field_simp
    ring

/-- Acemoglu, Exercise 19.11 / (19.27), MS p. 775: the investment technology
`ζ^{−1} χ K^{1−τ} X^τ` has unit cost `ζ r^{1−τ} P^τ`: every bundle producing one unit costs at
least that (by homogeneity from `exercise_19_11`). -/
theorem exercise_19_11_investment {τ r P ζ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r)
    (hP : 0 < P) (hζ : 0 < ζ) (K X : ℝ) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hprod : 1 ≤ ζ⁻¹ * armingtonChi τ * K ^ (1 - τ) * X ^ τ) :
    ζ * (r ^ (1 - τ) * P ^ τ) ≤ r * K + P * X := by
  have h1τ : 0 < 1 - τ := by linarith
  have hscale : armingtonChi τ * (K / ζ) ^ (1 - τ) * (X / ζ) ^ τ =
      ζ⁻¹ * armingtonChi τ * K ^ (1 - τ) * X ^ τ := by
    rw [armington_div_rpow hK hζ, armington_div_rpow hX hζ]
    have hζζ : ζ ^ (1 - τ) * ζ ^ τ = ζ := by rw [← Real.rpow_add hζ]; simp
    calc armingtonChi τ * (K ^ (1 - τ) / ζ ^ (1 - τ)) * (X ^ τ / ζ ^ τ)
        = (ζ ^ (1 - τ) * ζ ^ τ)⁻¹ * armingtonChi τ * K ^ (1 - τ) * X ^ τ := by ring
      _ = _ := by rw [hζζ]
  have h := (exercise_19_11 hτ hτ1 hr hP).1 (K / ζ) (X / ζ) (div_nonneg hK hζ.le)
    (div_nonneg hX hζ.le) (by rw [hscale]; exact hprod)
  have e : r * (K / ζ) + P * (X / ζ) = (r * K + P * X) / ζ := by ring
  rw [e, le_div_iff₀ hζ] at h
  linarith

/-- Acemoglu, (19.32), MS p. 776: with the normalisation (19.31) `P = 1`, the unit costs
(19.26)–(19.27) give `p^C = r^{1−τ}` and `p^I = ζ r^{1−τ}`. -/
theorem equation_19_32 (τ r ζ : ℝ) :
    r ^ (1 - τ) * (1 : ℝ) ^ τ = r ^ (1 - τ) ∧
      ζ * (r ^ (1 - τ) * (1 : ℝ) ^ τ) = ζ * r ^ (1 - τ) := by
  simp

/-- Per-variety quantities and country totals in the two-country CES bundle: with `μ ∈ (0,1)`
varieties from country 1 bought in quantity `x₁` each and `1 − μ` from country 2 in quantity
`x₂` each, the CES aggregate `(μ x₁^{(ε−1)/ε} + (1−μ) x₂^{(ε−1)/ε})^{ε/(ε−1)}` equals
Obstfeld–Rogoff's index `cesIndex μ ε (μx₁) ((1−μ)x₂)` of the country totals. -/
theorem armington_ces_two_country {μ ε x₁ x₂ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hε : 0 < ε)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    cesIndex μ ε (μ * x₁) ((1 - μ) * x₂) =
      (μ * x₁ ^ ((ε - 1) / ε) + (1 - μ) * x₂ ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) := by
  unfold cesIndex
  have h1μ : 0 < 1 - μ := by linarith
  have key : ∀ m x : ℝ, 0 < m → 0 ≤ x →
      m ^ (1 / ε) * (m * x) ^ ((ε - 1) / ε) = m * x ^ ((ε - 1) / ε) := by
    intro m x hm hx
    rw [Real.mul_rpow hm.le hx, ← mul_assoc, ← Real.rpow_add hm]
    have : 1 / ε + (ε - 1) / ε = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  rw [key μ x₁ hμ hx₁, key (1 - μ) x₂ h1μ hx₂]

/-- Acemoglu, Exercise 19.11 and (19.31), MS pp. 775–776 (the CES layer, two countries,
`N = 1`): with country 1's varieties priced at the numeraire `1` and country 2's at `p`, any
positive per-variety purchases `x₁, x₂` delivering one unit of the CES bundle cost at least the
ideal price index `(μ + (1−μ)p^{1−ε})^{1/(1−ε)}`, and that cost is attained. From
Obstfeld–Rogoff's `cesPrice_isLeast_cost`. -/
theorem exercise_19_11_ces {μ ε p : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hε : 0 < ε) (hε1 : ε ≠ 1)
    (hp : 0 < p) :
    (∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ →
      (μ * x₁ ^ ((ε - 1) / ε) + (1 - μ) * x₂ ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) = 1 →
      (μ * (1 : ℝ) ^ (1 - ε) + (1 - μ) * p ^ (1 - ε)) ^ (1 / (1 - ε)) ≤
        μ * x₁ + (1 - μ) * (p * x₂)) ∧
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧
      (μ * x₁ ^ ((ε - 1) / ε) + (1 - μ) * x₂ ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) = 1 ∧
      μ * x₁ + (1 - μ) * (p * x₂) =
        (μ * (1 : ℝ) ^ (1 - ε) + (1 - μ) * p ^ (1 - ε)) ^ (1 / (1 - ε)) := by
  have h1μ : 0 < 1 - μ := by linarith
  obtain ⟨hmin, hone, hcost⟩ := cesPrice_isLeast_cost (p := p) hμ hμ1 hε hε1 hp
  have hP : cesPrice μ ε p = (μ * (1 : ℝ) ^ (1 - ε) + (1 - μ) * p ^ (1 - ε)) ^ (1 / (1 - ε)) := by
    rw [cesPrice, Real.one_rpow, mul_one]
  refine ⟨fun x₁ x₂ hx₁ hx₂ h1 => ?_, ?_⟩
  · rw [← armington_ces_two_country hμ hμ1 hε hx₁.le hx₂.le] at h1
    have := hmin (μ * x₁) ((1 - μ) * x₂) (by positivity) (by positivity) h1
    rw [← hP]
    linarith
  · set T := cesDemandT μ ε p (cesPrice μ ε p)
    set NN := cesDemandN μ ε p (cesPrice μ ε p)
    have hPpos := cesPrice_pos (θ := ε) hμ hμ1 hp
    have hD := cesDenom_pos (θ := ε) hμ hμ1 hp
    have hT : 0 < T := by
      simp only [T, cesDemandT_eq]; positivity
    have hN : 0 < NN := by
      simp only [NN, cesDemandN_eq]
      exact mul_pos (by positivity) (div_pos hPpos hD)
    refine ⟨T / μ, NN / (1 - μ), div_pos hT hμ, div_pos hN h1μ, ?_, ?_⟩
    · rw [← armington_ces_two_country hμ hμ1 hε (div_pos hT hμ).le (div_pos hN h1μ).le]
      rw [mul_div_cancel₀ _ hμ.ne', mul_div_cancel₀ _ h1μ.ne']
      exact hone
    · rw [← hP, ← hcost]
      field_simp

/-- Acemoglu, (19.31), MS p. 776: with all `μ_j` varieties of country `j` priced at `p_j`, the
ideal price index `(Σ μ_j p_j^{1−ε})^{1/(1−ε)}` equals the numeraire `1` iff
`Σ_j μ_j p_j^{1−ε} = 1`. -/
theorem equation_19_31 {J : ℕ} {μ p : Fin J → ℝ} {ε : ℝ} (hε : ε ≠ 1)
    (hS : 0 ≤ ∑ j, μ j * p j ^ (1 - ε)) :
    (∑ j, μ j * p j ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔ ∑ j, μ j * p j ^ (1 - ε) = 1 := by
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
  constructor
  · intro h
    have h2 : ((∑ j, μ j * p j ^ (1 - ε)) ^ (1 / (1 - ε))) ^ (1 - ε) = 1 := by
      rw [h, Real.one_rpow]
    rwa [← Real.rpow_mul hS, one_div_mul_cancel hne, Real.rpow_one] at h2
  · intro h
    rw [h, Real.one_rpow]

/-- Acemoglu, Exercise 19.13(1), MS p. 803 (the trade balance (19.33) from capital-market
clearing (19.25)): country `j` earns `Y_j = r_j K_j`, spends the share `1 − τ` of its income on
domestic capital services (Cobb–Douglas demand `(1−τ)Y_j/r_j`) and the world spends `τY` on
intermediates, buying `τ Y r_j^{−ε}` of each of `j`'s `μ_j` varieties (CES demand, `P = 1`).
If capital clears, `K_j = (1−τ)Y_j/r_j + μ_j τ Y r_j^{−ε}`, then (19.33)
`Y_j = μ_j r_j^{1−ε} Y`. -/
theorem exercise_19_13_1 {τ ε r K μ Y : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h1925 : K = (1 - τ) * (r * K) / r + μ * (τ * Y) * r ^ (-ε)) :
    r * K = μ * r ^ (1 - ε) * Y := by
  have hre : r ^ (1 - ε) = r * r ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  have h : r * K = r * ((1 - τ) * (r * K) / r + μ * (τ * Y) * r ^ (-ε)) := by
    rw [← h1925]
  have e : r * ((1 - τ) * (r * K) / r + μ * (τ * Y) * r ^ (-ε)) =
      (1 - τ) * (r * K) + τ * (μ * (r * r ^ (-ε)) * Y) := by
    field_simp
  rw [e, ← hre] at h
  have : τ * (r * K) = τ * (μ * r ^ (1 - ε) * Y) := by linarith
  exact mul_left_cancel₀ hτ.ne' this

/-- Acemoglu, Exercise 19.13(2), MS p. 803: country `j` spends `τ Y_j` on intermediates, of
which the share `s_j = μ_j r_j^{1−ε}` buys its own varieties; its imports are
`τ Y_j (1 − s_j)` and its exports `τ (Y − Y_j) s_j`. Under (19.33) `Y_j = s_j Y` trade is
balanced and the import share of GDP is `τ(1 − s_j)`: it equals `τ` only up to the
small-country term `τ s_j` (gross purchases of intermediates are exactly `τ Y_j`). -/
theorem exercise_19_13_2 {τ s Yj Y : ℝ} (hYj : 0 < Yj) (h1933 : Yj = s * Y) :
    τ * Yj * (1 - s) = τ * (Y - Yj) * s ∧ τ * Yj * (1 - s) / Yj = τ * (1 - s) := by
  refine ⟨by rw [h1933]; ring, ?_⟩
  field_simp

/-- Three-factor Cobb–Douglas duality: for exponents `a, b, c > 0` with `a + b + c = 1` and a
constant `χ > 0`, the least cost of one unit of `χ K^a L^b X^c` at prices `r, w, P` is
`m = (r/a)^a (w/b)^b (P/c)^c / χ`: every bundle producing one unit costs at least `m`, and
`K = am/r`, `L = bm/w`, `X = cm/P` produces one unit at cost `m`. -/
theorem armington_cobbDouglas3_cost {a b c χ r w P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (habc : a + b + c = 1) (hχ : 0 < χ) (hr : 0 < r) (hw : 0 < w) (hP : 0 < P) :
    (∀ K L X : ℝ, 0 ≤ K → 0 ≤ L → 0 ≤ X → 1 ≤ χ * K ^ a * L ^ b * X ^ c →
      (r / a) ^ a * (w / b) ^ b * (P / c) ^ c / χ ≤ r * K + w * L + P * X) ∧
    (let m := (r / a) ^ a * (w / b) ^ b * (P / c) ^ c / χ
     χ * (a * m / r) ^ a * (b * m / w) ^ b * (c * m / P) ^ c = 1 ∧
       r * (a * m / r) + w * (b * m / w) + P * (c * m / P) = m) := by
  have hA : 0 < (r / a) ^ a := by positivity
  have hB : 0 < (w / b) ^ b := by positivity
  have hC : 0 < (P / c) ^ c := by positivity
  refine ⟨fun K L X hK hL hX hprod => ?_, ?_⟩
  · have hAM := Real.geom_mean_le_arith_mean3_weighted ha.le hb.le hc.le
      (div_nonneg (mul_nonneg hr.le hK) ha.le) (div_nonneg (mul_nonneg hw.le hL) hb.le)
      (div_nonneg (mul_nonneg hP.le hX) hc.le) habc
    have e1 : a * (r * K / a) + b * (w * L / b) + c * (P * X / c) = r * K + w * L + P * X := by
      field_simp
    have e2 : (r * K / a) ^ a * (w * L / b) ^ b * (P * X / c) ^ c =
        (r / a) ^ a * (w / b) ^ b * (P / c) ^ c * (K ^ a * L ^ b * X ^ c) := by
      rw [mul_div_right_comm r K a, mul_div_right_comm w L b, mul_div_right_comm P X c,
        Real.mul_rpow (div_nonneg hr.le ha.le) hK, Real.mul_rpow (div_nonneg hw.le hb.le) hL,
        Real.mul_rpow (div_nonneg hP.le hc.le) hX]
      ring
    rw [e1, e2] at hAM
    have hprod' : 1 / χ ≤ K ^ a * L ^ b * X ^ c := by
      rw [div_le_iff₀ hχ]; linarith
    calc (r / a) ^ a * (w / b) ^ b * (P / c) ^ c / χ
        = (r / a) ^ a * (w / b) ^ b * (P / c) ^ c * (1 / χ) := by ring
      _ ≤ (r / a) ^ a * (w / b) ^ b * (P / c) ^ c * (K ^ a * L ^ b * X ^ c) :=
          mul_le_mul_of_nonneg_left hprod' (by positivity)
      _ ≤ _ := hAM
  · intro m
    have hm : 0 < m := by positivity
    have e1 : r * (a * m / r) = a * m := by field_simp
    have e2 : w * (b * m / w) = b * m := by field_simp
    have e3 : P * (c * m / P) = c * m := by field_simp
    refine ⟨?_, by rw [e1, e2, e3, ← add_mul, ← add_mul, habc, one_mul]⟩
    have e : ∀ (e x y : ℝ), 0 < e → 0 < x → 0 < y →
        (e * m / x) ^ e = m ^ e / (x / e) ^ e := by
      intro e x y he hx _
      rw [show e * m / x = m / (x / e) by field_simp, armington_div_rpow hm.le (div_pos hx he)]
    rw [e a r r ha hr hr, e b w w hb hw hw, e c P P hc hP hP]
    have hmm : m ^ a * m ^ b * m ^ c = m := by
      rw [← Real.rpow_add hm, ← Real.rpow_add hm, habc, Real.rpow_one]
    have hmdef : m * χ = (r / a) ^ a * (w / b) ^ b * (P / c) ^ c := by
      simp only [m]; field_simp
    calc χ * (m ^ a / (r / a) ^ a) * (m ^ b / (w / b) ^ b) * (m ^ c / (P / c) ^ c)
        = χ * (m ^ a * m ^ b * m ^ c) / ((r / a) ^ a * (w / b) ^ b * (P / c) ^ c) := by
          field_simp
      _ = 1 := by rw [hmm, ← hmdef]; field_simp

/-- Acemoglu, (19.41) and (19.43), MS p. 781 (with the corrected technology): for the
consumption technology `χ K^{(1−τ)γ} L^{(1−τ)(1−γ)} X^τ`, `χ` normalised so that
`χ · a^a b^b τ^τ = 1` (`a = (1−τ)γ`, `b = (1−τ)(1−γ)`), the unit cost at `P = 1` is
`w^{(1−τ)(1−γ)} r^{(1−τ)γ}`, and at the cost-minimising bundle labour's cost is the share
`(1−γ)(1−τ)` of the unit cost, as (19.43) uses. -/
theorem equation_19_41 {γ τ χ r w : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hχ : χ * (((1 - τ) * γ) ^ ((1 - τ) * γ) * ((1 - τ) * (1 - γ)) ^ ((1 - τ) * (1 - γ)) *
      τ ^ τ) = 1) (hr : 0 < r) (hw : 0 < w) :
    (r / ((1 - τ) * γ)) ^ ((1 - τ) * γ) * (w / ((1 - τ) * (1 - γ))) ^ ((1 - τ) * (1 - γ)) *
        (1 / τ) ^ τ / χ = w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ) ∧
      w * ((1 - τ) * (1 - γ) * (w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)) / w) =
        (1 - γ) * (1 - τ) * (w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have ha : 0 < (1 - τ) * γ := mul_pos h1τ hγ
  have hb : 0 < (1 - τ) * (1 - γ) := mul_pos h1τ h1γ
  refine ⟨?_, by field_simp⟩
  rw [armington_div_rpow hr.le ha, armington_div_rpow hw.le hb,
    armington_div_rpow zero_le_one hτ, Real.one_rpow]
  have hχ' : χ = 1 / (((1 - τ) * γ) ^ ((1 - τ) * γ) * ((1 - τ) * (1 - γ)) ^ ((1 - τ) * (1 - γ)) *
      τ ^ τ) := by
    rw [eq_div_iff (by positivity)]; exact hχ
  rw [hχ']
  have := (Real.rpow_pos_of_pos ha ((1 - τ) * γ)).ne'
  have := (Real.rpow_pos_of_pos hb ((1 - τ) * (1 - γ))).ne'
  have := (Real.rpow_pos_of_pos hτ τ).ne'
  field_simp

/-- Acemoglu, MS p. 780, as printed: the consumption technology
`χ K^{(1−τ)(1−γ)} L^{(1−τ)γ} X^τ` together with the unit cost printed on MS p. 781,
`w^{(1−τ)(1−γ)} r^{(1−τ)γ}` (`P = 1`), is the claim that for some normalising `χ > 0` this
formula is the least cost of one unit at all positive `r, w`. -/
def armington_consumption_technology_printed (γ τ : ℝ) : Prop :=
  ∃ χ : ℝ, 0 < χ ∧ ∀ r w : ℝ, 0 < r → 0 < w →
    (∀ K L X : ℝ, 0 ≤ K → 0 ≤ L → 0 ≤ X →
      1 ≤ χ * K ^ ((1 - τ) * (1 - γ)) * L ^ ((1 - τ) * γ) * X ^ τ →
      w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ) ≤ r * K + w * L + X) ∧
    ∃ K L X : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ 0 ≤ X ∧
      1 ≤ χ * K ^ ((1 - τ) * (1 - γ)) * L ^ ((1 - τ) * γ) * X ^ τ ∧
      r * K + w * L + X = w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)

/-- Acemoglu, MS pp. 780–781, refuted: with `γ = 1/4`, `τ = 1/2` no normalising constant makes
the printed unit cost the least cost of the printed consumption technology (the printed
exponents of `K^C` and `L` are swapped). Proof: the least cost is `κ r^{3/8} w^{1/8}` by
`armington_cobbDouglas3_cost`; equality with `w^{3/8} r^{1/8}` at `(r,w) = (1,1)` forces
`κ = 1` and then fails at `(1, e)`. -/
theorem armington_consumption_technology_printed_false :
    ¬ armington_consumption_technology_printed (1 / 4) (1 / 2) := by
  rintro ⟨χ, hχ, h⟩
  have ea : (1 - 1 / 2 : ℝ) * (1 - 1 / 4) = 3 / 8 := by norm_num
  have eb : (1 - 1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num
  simp only [ea, eb] at h
  -- exponents: a = 3/8 on K, b = 1/8 on L, c = 1/2 on X
  have key : ∀ r w : ℝ, 0 < r → 0 < w →
      w ^ (3 / 8 : ℝ) * r ^ (1 / 8 : ℝ) =
        (r / (3 / 8)) ^ (3 / 8 : ℝ) * (w / (1 / 8)) ^ (1 / 8 : ℝ) * (1 / (1 / 2)) ^ (1 / 2 : ℝ)
          / χ := by
    intro r w hr hw
    obtain ⟨hlow, K, L, X, hK, hL, hX, hprod, hcost⟩ := h r w hr hw
    obtain ⟨hmin, hatt⟩ := armington_cobbDouglas3_cost (a := 3 / 8) (b := 1 / 8) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hχ hr hw one_pos
    simp only at hatt
    apply le_antisymm
    · set m := (r / (3 / 8)) ^ (3 / 8 : ℝ) * (w / (1 / 8)) ^ (1 / 8 : ℝ) *
        (1 / (1 / 2)) ^ (1 / 2 : ℝ) / χ
      have hm : 0 < m := by positivity
      have := hlow (3 / 8 * m / r) (1 / 8 * m / w) (1 / 2 * m / 1) (by positivity)
        (by positivity) (by positivity) hatt.1.ge
      linarith [hatt.2]
    · have := hmin K L X hK hL hX hprod
      linarith
  set κ := (1 / (3 / 8) : ℝ) ^ (3 / 8 : ℝ) * (1 / (1 / 8) : ℝ) ^ (1 / 8 : ℝ) *
    (1 / (1 / 2) : ℝ) ^ (1 / 2 : ℝ) / χ with hκ
  have key' : ∀ r w : ℝ, 0 < r → 0 < w →
      w ^ (3 / 8 : ℝ) * r ^ (1 / 8 : ℝ) = κ * (r ^ (3 / 8 : ℝ) * w ^ (1 / 8 : ℝ)) := by
    intro r w hr hw
    rw [key r w hr hw, hκ, div_eq_mul_one_div r, div_eq_mul_one_div w,
      Real.mul_rpow hr.le (by norm_num), Real.mul_rpow hw.le (by norm_num)]
    ring
  have k1 := key' 1 1 one_pos one_pos
  have k2 := key' 1 (Real.exp 1) one_pos (Real.exp_pos 1)
  have hw : ∀ x : ℝ, Real.exp 1 ^ x = Real.exp x := fun x => by
    rw [← Real.exp_mul, one_mul]
  simp only [Real.one_rpow, one_mul, mul_one, hw] at k1 k2
  rw [← k1, one_mul] at k2
  have := Real.exp_injective k2
  norm_num at this

/-- Acemoglu, MS p. 783: with `p^I = ζ r^{1−τ}` and (19.41) `p^C = w^{(1−τ)(1−γ)} r^{(1−τ)γ}`,
the relative price of investment goods is `p^I/p^C = ζ (r/w)^{(1−γ)(1−τ)}`. -/
theorem armington_relative_investment_price {γ τ ζ r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    ζ * r ^ (1 - τ) / (w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)) =
      ζ * (r / w) ^ ((1 - γ) * (1 - τ)) := by
  rw [armington_div_rpow hr.le hw]
  have hsplit : r ^ (1 - τ) = r ^ ((1 - γ) * (1 - τ)) * r ^ ((1 - τ) * γ) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hw' : w ^ ((1 - τ) * (1 - γ)) = w ^ ((1 - γ) * (1 - τ)) := by rw [mul_comm]
  rw [hsplit, hw']
  have := (Real.rpow_pos_of_pos hr ((1 - τ) * γ)).ne'
  have := (Real.rpow_pos_of_pos hw ((1 - γ) * (1 - τ))).ne'
  field_simp

end ArmingtonPrices

end Acemoglu.TradeAndGrowth
