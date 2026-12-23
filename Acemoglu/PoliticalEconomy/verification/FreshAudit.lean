import Mathlib
import AcemogluEndogenousGrowth.RomerExternality
import DynamicGames.CGRepeated
import LeanEconomics.DynamicProgramming.Bellman
import MWGSocialChoice.ArrowConditions
import ChoicePreferenceUtility.CountableUtility
import ChoicePreferenceUtility.FiniteUtility
import ChoicePreferenceUtility.Lexicographic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.CDF
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The canonical Cobb–Douglas model of distributional conflict (Acemoglu, §22.2.4)

Acemoglu, *Introduction to Modern Economic Growth*, §22.2.4, MS pp. 950–951, and Exercise 22.3
(MS p. 1014).

* A one-variable workhorse: `taxGrowth_G c b γ τ = −c(1 − τ)^{γ+1} + bτ(1 − τ)^γ` is strictly
  increasing on `[0, τ*]` and strictly decreasing on `[τ*, 1]`, `τ* = N/(N + bγ)`,
  `N = c(γ + 1) + b` (`taxGrowth_G_strictMonoOn`, `taxGrowth_G_strictAntiOn`), so `min(τ*, τ̄)` is
  its unique maximiser on `[0, τ̄]` (`taxGrowth_G_lt_min`). With `c = 0` it is the Laffer curve
  `τ(1 − τ)^{α/(1−α)}` with peak `1 − α` (`taxGrowth_peak_laffer`). Used throughout §22.3.
* (22.17): `Y = (1/α)K^α(AL)^{1−α}` has intensive form `f(k) = A^{1−α}k^α/α` (`equation_22_17`).
* (22.18): with `δ = 1` the entrepreneur's capital-labour ratio is `k̂(τ) = (β(1 − τ))^{1/(1−α)}A`;
  it is the unique maximiser of `β(1 − τ)f(k) − k` (`equation_22_18`) and satisfies the
  first-order condition (22.10) `β(1 − τ)f'(k̂) = 1` (`equation_22_18_foc`). Output per worker
  is `f(k̂) = (β(1 − τ))^{α/(1−α)}A/α` (`taxGrowth_cdF_khat`).
* MS p. 950: the elite's revenue-maximising tax is `τ̂ = 1 − α`, the unique maximiser of
  `τ f(k̂(τ))` on `[0, 1]` (`equation_22_2_tauHat`).
* Exercise 22.3: a middle class in power that rebates a share `s ∈ (0, 1]` of the revenue to
  itself gets `s β^{1/(1−α)} A τ(1 − τ)^{α/(1−α)}/α` per worker (`taxGrowth_mcValue_eq`); it
  earns nothing at `τ = 0` (zero profits under constant returns) and strictly prefers the
  positive tax `τ = 1 − α` (`exercise_22_3`), whether the proceeds go to the middle class only
  (`s = 1`) or are shared with everybody (`s = θ^m/(1 + θ^e + θ^m)`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real


/-- The two-motive objective `G(τ) = −c(1 − τ)^{γ+1} + bτ(1 − τ)^γ` (Acemoglu, §22.3: `c` weighs
the elite's own profits, which rise with the tax on competitors, `b` the tax revenue). -/
noncomputable def taxGrowth_G (c b γ τ : ℝ) : ℝ := -c * (1 - τ) ^ (γ + 1) + b * τ * (1 - τ) ^ γ

/-- The peak `τ* = N/(N + bγ)`, `N = c(γ + 1) + b`, of `taxGrowth_G`. -/
noncomputable def taxGrowth_peak (c b γ : ℝ) : ℝ := (c * (γ + 1) + b) / (c * (γ + 1) + b + b * γ)

/-- `G'(τ) = (1 − τ)^{γ−1}(N(1 − τ) − bγτ)` for `τ < 1`. -/
theorem taxGrowth_G_hasDerivAt {c b γ τ : ℝ} (hτ : τ < 1) :
    HasDerivAt (taxGrowth_G c b γ) ((1 - τ) ^ (γ - 1) *
      ((c * (γ + 1) + b) * (1 - τ) - b * γ * τ)) τ := by
  have hne : (1 - τ) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 1
  have hA := h1.rpow_const (p := γ + 1) (Or.inl hne)
  have hB := h1.rpow_const (p := γ) (Or.inl hne)
  have hC := ((hasDerivAt_id τ).const_mul b).mul hB
  have hG := (hA.const_mul (-c)).add hC
  have e2 : (1 - τ) ^ γ = (1 - τ) ^ (γ - 1) * (1 - τ) := by
    rw [← Real.rpow_add_one hne]; ring_nf
  convert hG using 1
  · funext x; simp [taxGrowth_G, mul_assoc]
  · rw [show γ + 1 - 1 = γ by ring, e2]
    simp only [id]
    ring

/-- `G` is continuous for `γ ≥ 0`. -/
theorem taxGrowth_G_continuous {c b γ : ℝ} (hγ : 0 ≤ γ) : Continuous (taxGrowth_G c b γ) := by
  unfold taxGrowth_G
  have h1 : Continuous fun x : ℝ => 1 - x := continuous_const.sub continuous_id
  exact (continuous_const.mul (h1.rpow_const fun _ => Or.inr (by linarith))).add
    ((continuous_const.mul continuous_id).mul (h1.rpow_const fun _ => Or.inr hγ))

/-- The peak lies in `(0, 1)`. -/
theorem taxGrowth_peak_mem {c b γ : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hγ : 0 < γ) :
    0 < taxGrowth_peak c b γ ∧ taxGrowth_peak c b γ < 1 := by
  unfold taxGrowth_peak
  have hN : 0 < c * (γ + 1) + b := by positivity
  have hbg : 0 < b * γ := by positivity
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

/-- `G` is strictly increasing on `[0, τ*]`. -/
theorem taxGrowth_G_strictMonoOn {c b γ : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hγ : 0 < γ) :
    StrictMonoOn (taxGrowth_G c b γ) (Icc 0 (taxGrowth_peak c b γ)) := by
  have hp := taxGrowth_peak_mem hc hb hγ
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (taxGrowth_G_continuous hγ.le).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hx1 : x < 1 := by linarith [hx.2, hp.2]
  rw [(taxGrowth_G_hasDerivAt (c := c) (b := b) (γ := γ) hx1).deriv]
  have hpos : 0 < (1 - x) ^ (γ - 1) := Real.rpow_pos_of_pos (by linarith) _
  apply mul_pos hpos
  have hN : 0 < c * (γ + 1) + b + b * γ := by positivity
  have := hx.2
  unfold taxGrowth_peak at this
  rw [lt_div_iff₀ hN] at this
  nlinarith

/-- `G` is strictly decreasing on `[τ*, 1]`. -/
theorem taxGrowth_G_strictAntiOn {c b γ : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hγ : 0 < γ) :
    StrictAntiOn (taxGrowth_G c b γ) (Icc (taxGrowth_peak c b γ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (taxGrowth_G_continuous hγ.le).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(taxGrowth_G_hasDerivAt (c := c) (b := b) (γ := γ) hx.2).deriv]
  have hpos : 0 < (1 - x) ^ (γ - 1) := Real.rpow_pos_of_pos (by linarith [hx.2]) _
  apply mul_neg_of_pos_of_neg hpos
  have hN : 0 < c * (γ + 1) + b + b * γ := by positivity
  have := hx.1
  unfold taxGrowth_peak at this
  rw [div_lt_iff₀ hN] at this
  nlinarith

/-- Unique maximiser of `G` on `[0, τ̄]`, `τ̄ ≤ 1`: `min(peak, τ̄)`. -/
theorem taxGrowth_G_lt_min {c b γ τbar τ : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hγ : 0 < γ)
    (h0 : 0 ≤ τbar) (h1 : τbar ≤ 1) (hτ : τ ∈ Icc 0 τbar)
    (hne : τ ≠ min (taxGrowth_peak c b γ) τbar) :
    taxGrowth_G c b γ τ < taxGrowth_G c b γ (min (taxGrowth_peak c b γ) τbar) := by
  have hp := taxGrowth_peak_mem hc hb hγ
  set p := taxGrowth_peak c b γ
  rcases le_or_gt τ p with h | h
  · have hm : τ < min p τbar := lt_of_le_of_ne (le_min h hτ.2) hne
    exact taxGrowth_G_strictMonoOn hc hb hγ ⟨hτ.1, h⟩
      ⟨le_min hp.1.le h0, min_le_left _ _⟩ hm
  · have hm : min p τbar = p := min_eq_left (by linarith [hτ.2])
    rw [hm]
    exact taxGrowth_G_strictAntiOn hc hb hγ ⟨le_rfl, hp.2.le⟩ ⟨h.le, hτ.2.trans h1⟩ h



/-- Acemoglu, MS p. 950: the Cobb–Douglas intensive form `f(k) = A^{1−α}k^α/α`. -/
noncomputable def taxGrowth_cdF (α A k : ℝ) : ℝ := A ^ (1 - α) * k ^ α / α

/-- Acemoglu, (22.18)/(22.20), MS pp. 950, 952: `k̂(τ) = (β(1 − τ))^{1/(1−α)}A`. -/
noncomputable def taxGrowth_cdKhat (α β A τ : ℝ) : ℝ := (β * (1 - τ)) ^ (1 / (1 - α)) * A

/-- `1/(1 − α) = α/(1 − α) + 1`. -/
theorem taxGrowth_exp {α : ℝ} (hα1 : α < 1) : 1 / (1 - α) = α / (1 - α) + 1 := by
  have : 1 - α ≠ 0 := by linarith
  field_simp; ring

/-- `k̂(τ) ≥ 0` for `τ ≤ 1`. -/
theorem taxGrowth_cdKhat_nonneg {α β A τ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    0 ≤ taxGrowth_cdKhat α β A τ :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg hβ.le (by linarith)) _) hA.le

/-- Output per worker at `k̂`: `f(k̂(τ)) = (β(1 − τ))^{α/(1−α)}A/α`. -/
theorem taxGrowth_cdF_khat {α β A τ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) = (β * (1 - τ)) ^ (α / (1 - α)) * A / α := by
  have hs : 0 ≤ β * (1 - τ) := mul_nonneg hβ.le (by linarith)
  unfold taxGrowth_cdF taxGrowth_cdKhat
  rw [Real.mul_rpow (Real.rpow_nonneg hs _) hA.le, ← Real.rpow_mul hs]
  have e : A ^ (1 - α) * ((β * (1 - τ)) ^ (1 / (1 - α) * α) * A ^ α) =
      (β * (1 - τ)) ^ (1 / (1 - α) * α) * (A ^ (1 - α) * A ^ α) := by ring
  rw [e, ← Real.rpow_add hA, show 1 - α + α = 1 by ring, Real.rpow_one,
    show 1 / (1 - α) * α = α / (1 - α) by ring]

/-- `k̂^{1−α} = β(1 − τ) A^{1−α}`. -/
theorem taxGrowth_cdKhat_rpow {α β A τ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ ≤ 1) :
    taxGrowth_cdKhat α β A τ ^ (1 - α) = β * (1 - τ) * A ^ (1 - α) := by
  have hs : 0 ≤ β * (1 - τ) := mul_nonneg hβ.le (by linarith)
  unfold taxGrowth_cdKhat
  rw [Real.mul_rpow (Real.rpow_nonneg hs _) hA.le, ← Real.rpow_mul hs,
    show 1 / (1 - α) * (1 - α) = 1 by field_simp [show 1 - α ≠ 0 by linarith], Real.rpow_one]

/-- Young's inequality form of the entrepreneur's problem: for `τ < 1` and any `k ≥ 0`,
`(1 − τ) f(k) − k/β ≤ (1 − α) k̂ / (αβ)`, with equality iff `k = k̂`. -/
theorem taxGrowth_cd_profit_le {α β A τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) (hτ : τ < 1) (hk : 0 ≤ k) :
    (1 - τ) * taxGrowth_cdF α A k - k / β ≤ (1 - α) * taxGrowth_cdKhat α β A τ / (α * β) ∧
    ((1 - τ) * taxGrowth_cdF α A k - k / β = (1 - α) * taxGrowth_cdKhat α β A τ / (α * β) ↔
      k = taxGrowth_cdKhat α β A τ) := by
  set kh := taxGrowth_cdKhat α β A τ with hkh
  have hkh0 : 0 ≤ kh := taxGrowth_cdKhat_nonneg hβ hA hτ.le
  have hr := taxGrowth_cdKhat_rpow (α := α) hα1 hβ hA hτ.le
  rw [← hkh] at hr
  -- (1 − τ) f(k) = k^α kh^{1−α} / (αβ)
  have key : (1 - τ) * taxGrowth_cdF α A k = k ^ α * kh ^ (1 - α) / (α * β) := by
    rw [hr]; unfold taxGrowth_cdF; field_simp
  have amgm := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : (0 : ℝ) ≤ 1 - α)
    hk hkh0 (by ring)
  have hab : 0 < α * β := mul_pos hα0 hβ
  have hkb : k / β = α * k / (α * β) := by field_simp
  rw [key, hkb, div_sub_div_same, div_le_div_iff_of_pos_right hab]
  refine ⟨by linarith, ?_⟩
  rw [div_left_inj' hab.ne']
  have heq := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hα0 (by linarith : (0 : ℝ) < 1 - α)
    hk hkh0 (by ring)
  constructor
  · intro h; exact heq.1 (by linarith)
  · intro h; have := heq.2 h; linarith


/-- With `c = 0` the peak of the Laffer curve `τ(1 − τ)^{α/(1−α)}` is `1 − α`. -/
theorem taxGrowth_peak_laffer {α b : ℝ} (hα1 : α < 1) (hb : 0 < b) :
    taxGrowth_peak 0 b (α / (1 - α)) = 1 - α := by
  unfold taxGrowth_peak
  have h1 : 1 - α ≠ 0 := by linarith
  have e : 0 * (α / (1 - α) + 1) + b + b * (α / (1 - α)) = b / (1 - α) := by
    field_simp; ring
  rw [e, zero_mul, zero_add]
  field_simp

/-- With `c = 0`, `G` is the Laffer curve `bτ(1 − τ)^γ`. -/
theorem taxGrowth_G_zero (b γ τ : ℝ) : taxGrowth_G 0 b γ τ = b * τ * (1 - τ) ^ γ := by
  simp [taxGrowth_G]

/-- The Laffer curve `τ(1 − τ)^{α/(1−α)}` has the unique maximiser `min(1 − α, τ̄)` on
`[0, τ̄]`, `τ̄ ≤ 1`. -/
theorem taxGrowth_laffer_lt {α τbar τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h0 : 0 ≤ τbar)
    (h1 : τbar ≤ 1) (hτ : τ ∈ Icc 0 τbar) (hne : τ ≠ min (1 - α) τbar) :
    τ * (1 - τ) ^ (α / (1 - α)) < min (1 - α) τbar * (1 - min (1 - α) τbar) ^ (α / (1 - α)) := by
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hp := taxGrowth_peak_laffer (b := 1) hα1 one_pos
  have := taxGrowth_G_lt_min (c := 0) (b := 1) le_rfl one_pos hγ h0 h1 hτ (by rw [hp]; exact hne)
  rw [hp, taxGrowth_G_zero, taxGrowth_G_zero] at this
  simpa using this

/-- Acemoglu, (22.17), MS p. 950: `Y = (1/α)K^α(AL)^{1−α} = L f(K/L)`. -/
theorem equation_22_17 {α A K L : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hL : 0 < L) :
    K ^ α * (A * L) ^ (1 - α) / α = L * taxGrowth_cdF α A (K / L) := by
  unfold taxGrowth_cdF
  rw [Real.mul_rpow hA.le hL.le, Real.div_rpow hK hL.le]
  have hLa : L ^ α * L ^ (1 - α) = L := by
    rw [← Real.rpow_add hL, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hLa0 : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL α).ne'
  field_simp
  rw [mul_assoc, mul_comm (L ^ (1 - α)), hLa]

/-- The derivative `f'(k) = A^{1−α}k^{α−1}` of the Cobb–Douglas intensive form, `k > 0`. -/
theorem taxGrowth_cdF_hasDerivAt {α A k : ℝ} (hα0 : 0 < α) (hk : 0 < k) :
    HasDerivAt (taxGrowth_cdF α A) (A ^ (1 - α) * k ^ (α - 1)) k := by
  have h := ((hasDerivAt_id k).rpow_const (p := α) (Or.inl hk.ne')).const_mul (A ^ (1 - α))
  have h2 := h.div_const α
  unfold taxGrowth_cdF
  convert h2 using 1
  · rfl
  · simp only [id]
    field_simp [hα0.ne']

/-- Euler's theorem for the Cobb–Douglas form: `k f'(k) = α f(k)`, so the competitive wage
`f(k) − k f'(k)` equals `(1 − α) f(k)` (MS p. 950). -/
theorem taxGrowth_cd_wage {α A k : ℝ} (hα0 : 0 < α) (hk : 0 < k) :
    taxGrowth_cdF α A k - k * (A ^ (1 - α) * k ^ (α - 1)) = (1 - α) * taxGrowth_cdF α A k := by
  have e : k * k ^ (α - 1) = k ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hk.ne', show α - 1 + 1 = α by ring]
  unfold taxGrowth_cdF
  have : k * (A ^ (1 - α) * k ^ (α - 1)) = A ^ (1 - α) * (k * k ^ (α - 1)) := by ring
  rw [this, e]
  field_simp [hα0.ne']

/-- Acemoglu, (22.18), MS p. 950: with `δ = 1` and `τ < 1`, `k̂(τ) = (β(1 − τ))^{1/(1−α)}A`
is the unique maximiser over `k ≥ 0` of the investment problem `β(1 − τ)f(k) − k`. -/
theorem equation_22_18 {α β A τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) (hτ : τ < 1) (hk : 0 ≤ k) (hne : k ≠ taxGrowth_cdKhat α β A τ) :
    β * (1 - τ) * taxGrowth_cdF α A k - k <
      β * (1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) - taxGrowth_cdKhat α β A τ := by
  have h1 := taxGrowth_cd_profit_le hα0 hα1 hβ hA hτ hk
  have h2 := taxGrowth_cd_profit_le hα0 hα1 hβ hA hτ
    (taxGrowth_cdKhat_nonneg (α := α) hβ hA hτ.le)
  have hlt : (1 - τ) * taxGrowth_cdF α A k - k / β <
      (1 - α) * taxGrowth_cdKhat α β A τ / (α * β) :=
    lt_of_le_of_ne h1.1 (fun h => hne (h1.2.1 h))
  have heq := h2.2.2 rfl
  have e1 : β * (1 - τ) * taxGrowth_cdF α A k - k =
      β * ((1 - τ) * taxGrowth_cdF α A k - k / β) := by
    field_simp
  have e2 : β * (1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) - taxGrowth_cdKhat α β A τ
      = β * ((1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) -
        taxGrowth_cdKhat α β A τ / β) := by
    field_simp
  rw [e1, e2, heq]
  exact mul_lt_mul_of_pos_left hlt hβ

/-- Acemoglu, (22.10) with `δ = 1`, MS p. 944/950: `k̂(τ)` satisfies `β(1 − τ)f'(k̂) = 1`. -/
theorem equation_22_18_foc {α β A τ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A) (hτ : τ < 1) :
    β * (1 - τ) * (A ^ (1 - α) * taxGrowth_cdKhat α β A τ ^ (α - 1)) = 1 := by
  have hk : 0 < taxGrowth_cdKhat α β A τ :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hβ (by linarith)) _) hA
  have hr := taxGrowth_cdKhat_rpow (α := α) hα1 hβ hA hτ.le
  rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hk.le, hr]
  have : 0 < A ^ (1 - α) := Real.rpow_pos_of_pos hA _
  have : 0 < 1 - τ := by linarith
  field_simp

/-- The elite's per-worker revenue `τ f(k̂(τ))` (Acemoglu, (22.14) in the Cobb–Douglas case). -/
noncomputable def taxGrowth_cdRevenue (α β A τ : ℝ) : ℝ :=
  τ * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ)

/-- `τ f(k̂(τ)) = (β^{α/(1−α)}A/α) · τ(1 − τ)^{α/(1−α)}`. -/
theorem taxGrowth_cdRevenue_eq {α β A τ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_cdRevenue α β A τ = β ^ (α / (1 - α)) * A / α * (τ * (1 - τ) ^ (α / (1 - α))) := by
  unfold taxGrowth_cdRevenue
  rw [taxGrowth_cdF_khat hβ hA hτ, Real.mul_rpow hβ.le (by linarith)]
  ring

/-- Acemoglu, MS p. 950: in the canonical Cobb–Douglas model the elite's utility-maximising tax
is `τ̂ = 1 − α`: it is the unique maximiser of the revenue `τ f(k̂(τ))` on `[0, 1]`. -/
theorem equation_22_2_tauHat {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ ∈ Icc 0 1) (hne : τ ≠ 1 - α) :
    taxGrowth_cdRevenue α β A τ < taxGrowth_cdRevenue α β A (1 - α) := by
  have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
  have h := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hτ (by rw [hm]; exact hne)
  rw [hm] at h
  rw [taxGrowth_cdRevenue_eq hβ hA hτ.2, taxGrowth_cdRevenue_eq hβ hA (by linarith)]
  have : 0 < β ^ (α / (1 - α)) * A / α := by positivity
  exact mul_lt_mul_of_pos_left h this

/-- Exercise 22.3: per-worker value of the middle class (in power, entrepreneurs with full
employment) from the tax `τ` on next period's output when a share `s` of the revenue is
rebated to them: `β[(1 − τ)f(k̂) − ŵ(τ) + sτf(k̂)] − k̂`, with the wage
`ŵ(τ) = (1 − τ)(1 − α)f(k̂)` of (22.13) (`taxGrowth_cd_wage`). -/
noncomputable def taxGrowth_mcValue (α β A s τ : ℝ) : ℝ :=
  β * ((1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) -
    (1 - τ) * (1 - α) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) +
    s * τ * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ)) - taxGrowth_cdKhat α β A τ

/-- Exercise 22.3: the middle-class value is `s β^{1/(1−α)}A/α · τ(1 − τ)^{α/(1−α)}`. -/
theorem taxGrowth_mcValue_eq {α β A s τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_mcValue α β A s τ =
      s * β ^ (α / (1 - α) + 1) * A / α * (τ * (1 - τ) ^ (α / (1 - α))) := by
  have hs : 0 ≤ β * (1 - τ) := mul_nonneg hβ.le (by linarith)
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  unfold taxGrowth_mcValue
  rw [taxGrowth_cdF_khat hβ hA hτ]
  unfold taxGrowth_cdKhat
  rw [taxGrowth_exp hα1, Real.rpow_add' hs (by linarith), Real.rpow_one,
    Real.rpow_add' hβ.le (by linarith), Real.rpow_one, Real.mul_rpow hβ.le (by linarith)]
  field_simp
  ring

/-- Exercise 22.3, MS p. 1014: a middle class in power may tax itself. For any rebate share
`s ∈ (0, 1]` (`s = 1`: proceeds to the middle class; `s = θ^m/(1 + θ^e + θ^m)`: lump-sum to
everybody) the middle class earns nothing at `τ = 0` and `τ = 1 − α > 0` is the unique
maximiser of its value on `[0, 1]`: the tax lowers the wage, which raises their net income. -/
theorem exercise_22_3 {α β A s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hs : 0 < s) :
    taxGrowth_mcValue α β A s 0 = 0 ∧ 0 < taxGrowth_mcValue α β A s (1 - α) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 1 - α →
        taxGrowth_mcValue α β A s τ < taxGrowth_mcValue α β A s (1 - α) := by
  have hc : 0 < s * β ^ (α / (1 - α) + 1) * A / α := by positivity
  refine ⟨?_, ?_, fun τ hτ hne => ?_⟩
  · rw [taxGrowth_mcValue_eq hα0 hα1 hβ hA zero_le_one]; simp
  · rw [taxGrowth_mcValue_eq hα0 hα1 hβ hA (by linarith)]
    apply mul_pos hc
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  · have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
    have h := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hτ (by rw [hm]; exact hne)
    rw [hm] at h
    rw [taxGrowth_mcValue_eq hα0 hα1 hβ hA hτ.2, taxGrowth_mcValue_eq hα0 hα1 hβ hA (by linarith)]
    exact mul_lt_mul_of_pos_left h hc

/-- Exercise 22.3, everybody version: with the proceeds rebated lump-sum to all
`1 + θ^e + θ^m` agents the middle class still strictly prefers `τ = 1 − α` to `τ = 0`. -/
theorem exercise_22_3_everybody {α β A θe θm : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) (hθe : 0 ≤ θe) (hθm : 0 < θm) :
    taxGrowth_mcValue α β A (θm / (1 + θe + θm)) 0 <
      taxGrowth_mcValue α β A (θm / (1 + θe + θm)) (1 - α) := by
  have h := exercise_22_3 (s := θm / (1 + θe + θm)) hα0 hα1 hβ hA (by positivity)
  rw [h.1]; exact h.2.1

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Taxation with a Romer (1986) externality (Acemoglu, Exercise 22.2)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 22.2, MS p. 1014: the model of
§22.2 with `Y_i = F(K_i, A L_i)` and `A = BK` (Chapter 11).

* The private return per unit of capital, holding knowledge `A = BK` fixed, is the constant
  `R = f̃(L) − Lf̃'(L)` (`exercise_22_2_return`, from Chapter 11's `equation_11_38`).
* With the linear utility of §22.2 the entrepreneur's investment problem is linear in next
  period's capital: if `β((1 − τ)R + 1 − δ) > 1` it has no solution (unbounded), if `< 1` the
  unique solution is zero investment, and only at equality is positive investment optimal
  (`exercise_22_2_linear`). So under linear utility a positive, finite growth rate is pinned
  down only at one tax rate, and the exercise needs concave utility.
* With CRRA utility (Euler equation `c_{t+1}/c_t = (β((1 − τ)R + 1 − δ))^{1/θ}`), the growth
  factor is strictly decreasing in the tax, so any positive tax by the elite lowers the growth
  rate (`exercise_22_2_growth`). The MPE tax itself is not formalised (it needs the elite's
  dynamic programme with a growing state).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section Romer

/-- Exercise 22.2 (Chapter 11, (11.38)): with `A = BK` taken as given, the private marginal
product of capital is `R = f̃(L) − Lf̃'(L)`, independent of `K`. -/
theorem exercise_22_2_return {F : ℝ → ℝ → ℝ} {B K L φ1 : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K)
    (hφ : HasDerivAt (fun x => F 1 x) φ1 (B * L)) :
    HasDerivAt (fun k => F k (B * K * L))
      (Acemoglu.EndogenousGrowth.romerFtilde F B L - L * (B * φ1)) K :=
  Acemoglu.EndogenousGrowth.equation_11_38 hF hK hφ

/-- Exercise 22.2 with linear utility: the investment problem `max_{K' ≥ 0} (c − 1)K'` with
`c = β((1 − τ)R + 1 − δ)` is unbounded if `c > 1`, has the unique solution `K' = 0` if `c < 1`,
and is solved by every `K'` if `c = 1`. -/
theorem exercise_22_2_linear (c : ℝ) :
    (1 < c → ∀ M, ∃ K' : ℝ, 0 ≤ K' ∧ M < (c - 1) * K') ∧
      (c < 1 → ∀ K' : ℝ, 0 < K' → (c - 1) * K' < (c - 1) * 0) ∧
      (c = 1 → ∀ K' : ℝ, (c - 1) * K' = 0) := by
  refine ⟨fun hc M => ?_, fun hc K' hK => ?_, fun hc K' => by rw [hc]; ring⟩
  · refine ⟨(|M| + 1) / (c - 1), div_nonneg (by positivity) (by linarith), ?_⟩
    rw [mul_div_cancel₀ _ (by linarith)]
    linarith [le_abs_self M]
  · nlinarith

/-- Exercise 22.2 with CRRA utility (`θ > 0`): the consumption growth factor
`(β((1 − τ)R + 1 − δ))^{1/θ}` is strictly decreasing in the tax on `[0, 1]` when `R > 0`, so a
positive tax lowers the growth rate. -/
theorem exercise_22_2_growth {β R δ θ : ℝ} (hβ : 0 < β) (hR : 0 < R) (hδ : δ ≤ 1) (hθ : 0 < θ) :
    StrictAntiOn (fun τ => (β * ((1 - τ) * R + 1 - δ)) ^ (1 / θ)) (Icc 0 1) := by
  intro x hx y hy hxy
  apply Real.rpow_lt_rpow
  · have : 0 ≤ (1 - y) * R := mul_nonneg (by linarith [hy.2]) hR.le
    have : 0 ≤ (1 - y) * R + 1 - δ := by linarith
    positivity
  · apply mul_lt_mul_of_pos_left _ hβ
    nlinarith
  · positivity

end Romer

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Distributional conflict and competition: factor price manipulation (Acemoglu, §22.3–22.3.1)

Acemoglu, *Introduction to Modern Economic Growth*, §22.3 and §22.3.1, MS pp. 951–956, and
Exercises 22.4–22.6 (MS p. 1014). Cobb–Douglas technology, `δ = 1`, elite and middle-class
entrepreneurs with productivities `A^e`, `A^m`, at most `L̄` workers each, group-specific taxes.

* Net revenue per worker at the production date: `π(τ) = (1 − τ)f(k̂(τ)) − k̂(τ)/β =
  (1 − α)k̂(τ)/(αβ)` (`elite_netRev_eq`), the maximal per-worker profit (`elite_netRev_max`).
* (22.21): labour demand of an entrepreneur (`equation_22_21`).
* Proposition 22.3 (corrected): with Condition 22.1 the unique market-clearing wage is
  `min(π^e, π^m)` (`proposition_22_3`), which is `β⁻¹` times the printed (22.22); the printed
  wage clears no market (`equation_22_22_printed_false`). Without Condition 22.1 the wage is 0
  (`proposition_22_3_no_condition`).
* Proposition 22.4 / Exercise 22.4: with zero wages the elite's per-period payoff has the
  unique maximiser `τ^e = 0`, `τ^m = τ^RE = min(1 − α, τ̄)` (`proposition_22_4`); transfers go
  only to the elite (`elite_transfers`). The book's claim that the elite's program is concave
  is false for `α > 1/2` (`exercise_22_4_printed_false`); it is concave on `[0, 2(1 − α)]` only,
  but strictly increasing up to `1 − α`, which is what the result needs.
* Proposition 22.5 / Exercise 22.5: with `φ = 0` and Conditions 22.1–22.2 the unique maximiser
  is `τ^e = 0`, `τ^m = τ̄` (`proposition_22_5`); without Condition 22.2 every tax pair is optimal
  (`exercise_22_5_3`).
* Proposition 22.6 / Exercise 22.6: with `τ^e = 0`, Condition 22.1, `φ > 0`, (22.27) and
  `τ̄ ≥ τ^COM`, the unique maximiser is `τ^COM = κ/(1 + κ)` (`proposition_22_6`,
  `elite_tauCOM_eq`). As printed (the elite also choosing `τ^e`, or `τ̄ < τ^COM`) it is false
  (`proposition_22_6_printed_false`, `proposition_22_6_printed_false_cap`).
* MS pp. 955–956: `(1 − α)/α < κ < ∞`, `1 − α < τ^COM < 1`, `τ^COM` decreasing in `φ`,
  increasing in `θ^e`, decreasing in `α` (`elite_kappa_facts`, `elite_tauCOM_statics`); `R^N`
  does not affect the optimum (`elite_RN_irrelevant`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section NetRevenue

/-- Net revenue per worker at the production date, `π(τ) = (1 − τ)f(k̂(τ)) − k̂(τ)/β`. -/
noncomputable def elite_netRev (α β A τ : ℝ) : ℝ :=
  (1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) - taxGrowth_cdKhat α β A τ / β

/-- `π(τ) = (1 − α) k̂(τ)/(αβ)`. -/
theorem elite_netRev_eq {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ ≤ 1) :
    elite_netRev α β A τ = (1 - α) * taxGrowth_cdKhat α β A τ / (α * β) := by
  rcases hτ.lt_or_eq with h | h
  · exact ((taxGrowth_cd_profit_le hα0 hα1 hβ hA h
      (taxGrowth_cdKhat_nonneg (α := α) hβ hA h.le)).2.2 rfl)
  · subst h
    have hk : taxGrowth_cdKhat α β A 1 = 0 := by
      unfold taxGrowth_cdKhat
      rw [sub_self, mul_zero, Real.zero_rpow (by
        have : 0 < 1 - α := by linarith
        positivity)]
      simp
    unfold elite_netRev
    rw [hk]; simp

/-- Acemoglu, MS p. 952: `π(τ)` is the maximal per-worker profit, attained only at `k̂(τ)`. -/
theorem elite_netRev_max {α β A τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ < 1) (hk : 0 ≤ k) :
    (1 - τ) * taxGrowth_cdF α A k - k / β ≤ elite_netRev α β A τ ∧
    ((1 - τ) * taxGrowth_cdF α A k - k / β = elite_netRev α β A τ ↔
      k = taxGrowth_cdKhat α β A τ) := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ.le]
  exact taxGrowth_cd_profit_le hα0 hα1 hβ hA hτ hk

/-- `π(τ) = (β^{α/(1−α)}/α) (1 − α)(1 − τ)^{1/(1−α)} A`. -/
theorem elite_netRev_eq' {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ ≤ 1) :
    elite_netRev α β A τ =
      β ^ (α / (1 - α)) / α * ((1 - α) * (1 - τ) ^ (α / (1 - α) + 1) * A) := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ]
  unfold taxGrowth_cdKhat
  rw [Real.mul_rpow hβ.le (by linarith), taxGrowth_exp hα1,
    Real.rpow_add' hβ.le (by have : 0 < α / (1 - α) := div_pos hα0 (by linarith); linarith),
    Real.rpow_one]
  field_simp

/-- Output per worker `f(k̂(τ)) = (β^{α/(1−α)}/α)(1 − τ)^{α/(1−α)} A`. -/
theorem elite_output_eq {α β A τ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) =
      β ^ (α / (1 - α)) / α * ((1 - τ) ^ (α / (1 - α)) * A) := by
  rw [taxGrowth_cdF_khat hβ hA hτ, Real.mul_rpow hβ.le (by linarith)]
  ring

/-- `π` is strictly decreasing on `[0, 1]`. -/
theorem elite_netRev_strictAnti {α β A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) : StrictAntiOn (elite_netRev α β A) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [elite_netRev_eq hα0 hα1 hβ hA hx.2, elite_netRev_eq hα0 hα1 hβ hA hy.2]
  have hab : 0 < α * β := mul_pos hα0 hβ
  apply div_lt_div_of_pos_right _ hab
  apply mul_lt_mul_of_pos_left _ (by linarith)
  unfold taxGrowth_cdKhat
  apply mul_lt_mul_of_pos_right _ hA
  exact Real.rpow_lt_rpow (mul_nonneg hβ.le (by linarith [hy.2]))
    (mul_lt_mul_of_pos_left (by linarith) hβ) (div_pos one_pos (by linarith))

/-- `π(τ) > 0` for `τ < 1`. -/
theorem elite_netRev_pos {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ < 1) : 0 < elite_netRev α β A τ := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ.le]
  have : 0 < taxGrowth_cdKhat α β A τ :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hβ (by linarith)) _) hA
  have : 0 < 1 - α := by linarith
  positivity

end NetRevenue

section LabourMarket

/-- Acemoglu, (22.21), MS p. 952: `L` maximises `L(π − w)` over `[0, L̄]` iff `L = 0` when
`w > π` and `L = L̄` when `w < π` (any `L ∈ [0, L̄]` when `w = π`). -/
theorem equation_22_21 {p w Lbar L : ℝ} (hL : L ∈ Icc 0 Lbar) :
    (∀ L' ∈ Icc 0 Lbar, L' * (p - w) ≤ L * (p - w)) ↔ ((p < w → L = 0) ∧ (w < p → L = Lbar)) := by
  constructor
  · intro h
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have := h 0 ⟨le_rfl, hL.1.trans hL.2⟩
      nlinarith [hL.1]
    · have := h Lbar ⟨hL.1.trans hL.2, le_rfl⟩
      nlinarith [hL.2]
  · rintro ⟨h1, h2⟩ L' hL'
    rcases lt_trichotomy p w with hw | hw | hw
    · rw [h1 hw]; nlinarith [hL'.1]
    · rw [hw]; simp
    · rw [h2 hw]; nlinarith [hL'.2]

/-- A labour-market equilibrium (MS p. 952): each group's employment per entrepreneur is a
best response to the wage `w ≥ 0`, labour demand does not exceed the unit supply, and a
positive wage requires full employment. -/
def elite_IsLabourEqm (θe θm Lbar pe pm w Le Lm : ℝ) : Prop :=
  0 ≤ w ∧ Le ∈ Icc 0 Lbar ∧ Lm ∈ Icc 0 Lbar ∧ (pe < w → Le = 0) ∧ (w < pe → Le = Lbar) ∧
    (pm < w → Lm = 0) ∧ (w < pm → Lm = Lbar) ∧ θe * Le + θm * Lm ≤ 1 ∧
    (0 < w → θe * Le + θm * Lm = 1)

/-- Acemoglu, Proposition 22.3, MS p. 952 (corrected wage). With `θ^eL̄ < 1`, `θ^mL̄ < 1` and
Condition 22.1 `(θ^e + θ^m)L̄ > 1`, the unique market-clearing wage at the production date is
`min(π^e, π^m)`, the smaller of the two net revenues per worker, and it is attained. -/
theorem proposition_22_3 {θe θm Lbar pe pm : ℝ} (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hpe : 0 < pe)
    (hpm : 0 < pm) :
    (∃ Le Lm, elite_IsLabourEqm θe θm Lbar pe pm (min pe pm) Le Lm) ∧
      ∀ w Le Lm, elite_IsLabourEqm θe θm Lbar pe pm w Le Lm → w = min pe pm := by
  constructor
  · rcases le_total pm pe with h | h
    · refine ⟨Lbar, (1 - θe * Lbar) / θm, ?_⟩
      rw [min_eq_right h]
      have h1 : (1 - θe * Lbar) / θm ≤ Lbar := by rw [div_le_iff₀ hθm]; nlinarith
      have h0 : 0 ≤ (1 - θe * Lbar) / θm := div_nonneg (by linarith) hθm.le
      refine ⟨hpm.le, ⟨hL.le, le_rfl⟩, ⟨h0, h1⟩, fun h' => absurd h' (not_lt.2 h),
        fun _ => rfl, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _),
        ?_, fun _ => ?_⟩
      · rw [mul_div_cancel₀ _ hθm.ne']; linarith
      · rw [mul_div_cancel₀ _ hθm.ne']; ring
    · refine ⟨(1 - θm * Lbar) / θe, Lbar, ?_⟩
      rw [min_eq_left h]
      have h1 : (1 - θm * Lbar) / θe ≤ Lbar := by rw [div_le_iff₀ hθe]; nlinarith
      have h0 : 0 ≤ (1 - θm * Lbar) / θe := div_nonneg (by linarith) hθe.le
      refine ⟨hpe.le, ⟨h0, h1⟩, ⟨hL.le, le_rfl⟩, fun h' => absurd h' (lt_irrefl _),
        fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (not_lt.2 h), fun _ => rfl,
        ?_, fun _ => ?_⟩
      · rw [mul_div_cancel₀ _ hθe.ne']; linarith
      · rw [mul_div_cancel₀ _ hθe.ne']; ring
  · rintro w Le Lm ⟨hw, hLe, hLm, he0, heL, hm0, hmL, hsup, hfull⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := heL (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 := hmL (lt_of_lt_of_le hlt (min_le_right _ _))
      rw [h1, h2] at hsup
      nlinarith
    · have hwpos : 0 < w := lt_of_le_of_lt (le_min hpe.le hpm.le) hgt
      have hfe := hfull hwpos
      rcases min_lt_iff.1 hgt with h | h
      · rw [he0 h] at hfe
        nlinarith [hLm.2]
      · rw [hm0 h] at hfe
        nlinarith [hLe.2]

/-- Acemoglu, Proposition 22.3, MS p. 952, second case: if `(θ^e + θ^m)L̄ < 1` the unique
equilibrium wage is `0`. -/
theorem proposition_22_3_no_condition {θe θm Lbar pe pm : ℝ} (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hC : (θe + θm) * Lbar < 1) (hpe : 0 < pe) (hpm : 0 < pm) :
    elite_IsLabourEqm θe θm Lbar pe pm 0 Lbar Lbar ∧
      ∀ w Le Lm, elite_IsLabourEqm θe θm Lbar pe pm w Le Lm → w = 0 := by
  refine ⟨⟨le_rfl, ⟨hL.le, le_rfl⟩, ⟨hL.le, le_rfl⟩, fun h => absurd h (not_lt.2 hpe.le),
    fun _ => rfl, fun h => absurd h (not_lt.2 hpm.le), fun _ => rfl, by nlinarith,
    fun h => absurd h (lt_irrefl _)⟩, ?_⟩
  rintro w Le Lm ⟨hw, hLe, hLm, -, -, -, -, -, hfull⟩
  by_contra hne
  have := hfull (lt_of_le_of_ne hw (Ne.symm hne))
  nlinarith [hLe.2, hLm.2]

/-- Acemoglu, (22.22), MS p. 952, as printed: the wage `(1 − α)/α (β(1 − τ))^{1/(1−α)} A`
(the minimum over the two groups) is `β · min(π^e, π^m)`, the net revenue discounted back to
the investment date. Under Condition 22.1 it is not a market-clearing wage. -/
theorem equation_22_22_printed_false {α β Ae Am τe τm θe θm Lbar : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hAe : 0 < Ae) (hAm : 0 < Am) (hτe : τe < 1)
    (hτm : τm < 1) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar) (he : θe * Lbar < 1)
    (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) :
    min ((1 - α) / α * taxGrowth_cdKhat α β Ae τe) ((1 - α) / α * taxGrowth_cdKhat α β Am τm) =
      β * min (elite_netRev α β Ae τe) (elite_netRev α β Am τm) ∧
    ∀ Le Lm, ¬ elite_IsLabourEqm θe θm Lbar (elite_netRev α β Ae τe) (elite_netRev α β Am τm)
      (min ((1 - α) / α * taxGrowth_cdKhat α β Ae τe)
        ((1 - α) / α * taxGrowth_cdKhat α β Am τm)) Le Lm := by
  have hpe := elite_netRev_pos hα0 hα1 hβ hAe hτe
  have hpm := elite_netRev_pos hα0 hα1 hβ hAm hτm
  have key : ∀ A τ, τ < 1 → 0 < A →
      (1 - α) / α * taxGrowth_cdKhat α β A τ = β * elite_netRev α β A τ := by
    intro A τ hτ hA
    rw [elite_netRev_eq hα0 hα1 hβ hA hτ.le]
    field_simp
  have heq : min ((1 - α) / α * taxGrowth_cdKhat α β Ae τe)
      ((1 - α) / α * taxGrowth_cdKhat α β Am τm) =
      β * min (elite_netRev α β Ae τe) (elite_netRev α β Am τm) := by
    rw [key Ae τe hτe hAe, key Am τm hτm hAm, mul_min_of_nonneg _ _ hβ.le]
  refine ⟨heq, fun Le Lm h => ?_⟩
  have := (proposition_22_3 hθe hθm hL he hm hC hpe hpm).2 _ Le Lm h
  rw [heq] at this
  have hpos : 0 < min (elite_netRev α β Ae τe) (elite_netRev α β Am τm) := lt_min hpe hpm
  nlinarith

end LabourMarket

section RevenueExtraction

/-- Output per worker is nonnegative. -/
theorem elite_output_nonneg {α β A τ : ℝ} (hα0 : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    0 ≤ taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) := by
  rw [taxGrowth_cdF_khat hβ hA hτ]
  have := Real.rpow_nonneg (mul_nonneg hβ.le (by linarith : (0 : ℝ) ≤ 1 - τ)) (α / (1 - α))
  positivity

/-- The elite do not tax themselves (MS pp. 953–954): for `0 ≤ φ ≤ 1` and `τ ∈ (0, 1]`,
own net revenue plus the redistributed share of the self-tax, `π(τ) + φτf(k̂(τ))`, is strictly
below the untaxed net revenue `π(0)`. -/
theorem elite_selfTax_lt {α β A φ τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hφ1 : φ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    elite_netRev α β A τ + φ * τ * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) <
      elite_netRev α β A 0 := by
  set k := taxGrowth_cdKhat α β A τ
  have hf := elite_output_nonneg hα0 hβ hA hτ1 (α := α) (β := β) (A := A)
  have hk : 0 ≤ k := taxGrowth_cdKhat_nonneg hβ hA hτ1
  have hmax := elite_netRev_max hα0 hα1 hβ hA (τ := 0) one_pos hk
  have hne : k ≠ taxGrowth_cdKhat α β A 0 := by
    intro h
    have h1 := elite_netRev_strictAnti hα0 hα1 hβ hA ⟨le_rfl, zero_le_one⟩ ⟨hτ0.le, hτ1⟩ hτ0
    rw [elite_netRev_eq hα0 hα1 hβ hA hτ1, elite_netRev_eq hα0 hα1 hβ hA zero_le_one] at h1
    rw [← h] at h1
    exact lt_irrefl _ h1
  have hlt : (1 - 0) * taxGrowth_cdF α A k - k / β < elite_netRev α β A 0 :=
    lt_of_le_of_ne hmax.1 (fun h => hne (hmax.2.1 h))
  have : φ * τ * taxGrowth_cdF α A k ≤ τ * taxGrowth_cdF α A k := by
    have := mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hτ0.le hf)
    nlinarith
  unfold elite_netRev at hlt ⊢
  linarith

/-- The per-period payoff of a group `g` in power when wages are zero (MS p. 953): own net
revenue `L̄π_g(τ^g)`, plus its share of the redistributed revenue
`φ(θ^gL̄τ^g f_g + θ^oL̄τ^o f_o)/θ^g`, plus resource rents `R^N/θ^g`. -/
noncomputable def elite_payoffRE (α β φ θg θo Lbar Ag Ao RN τg τo : ℝ) : ℝ :=
  Lbar * elite_netRev α β Ag τg + φ / θg * (θg * Lbar * τg *
    taxGrowth_cdF α Ag (taxGrowth_cdKhat α β Ag τg) +
    θo * Lbar * τo * taxGrowth_cdF α Ao (taxGrowth_cdKhat α β Ao τo)) + RN / θg

/-- Acemoglu, Proposition 22.4 and Exercise 22.4, MS p. 953 (static part). If Condition 22.1
fails (so `w = 0`, Proposition 22.3) and `0 < φ ≤ 1`, the elite's per-period payoff on
`[0, τ̄]²` (`τ̄ ≤ 1`) has the unique maximiser `τ^e = 0`, `τ^m = τ^RE = min(1 − α, τ̄)`. -/
theorem proposition_22_4 {α β φ θe θm Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar) (hne : (τe, τm) ≠ (0, min (1 - α) τbar)) :
    elite_payoffRE α β φ θe θm Lbar Ae Am RN τe τm <
      elite_payoffRE α β φ θe θm Lbar Ae Am RN 0 (min (1 - α) τbar) := by
  set τRE := min (1 - α) τbar
  have hRE1 : τRE ≤ 1 := (min_le_right _ _).trans hτ1
  have hK : 0 < β ^ (α / (1 - α)) * Am / α := by positivity
  -- the middle-class revenue part
  have hrev : ∀ τ, τ ≤ 1 → τ * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τ) =
      β ^ (α / (1 - α)) * Am / α * (τ * (1 - τ) ^ (α / (1 - α))) := fun τ hτ =>
    taxGrowth_cdRevenue_eq hβ hAm hτ
  have hm1 : τm ≤ 1 := hm.2.trans hτ1
  have hlaf : τm * (1 - τm) ^ (α / (1 - α)) ≤ τRE * (1 - τRE) ^ (α / (1 - α)) := by
    by_cases h : τm = τRE
    · rw [h]
    · exact (taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hm h).le
  have hself : elite_netRev α β Ae τe + φ * τe * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe)
      ≤ elite_netRev α β Ae 0 := by
    rcases he.1.lt_or_eq with h | h
    · exact (elite_selfTax_lt hα0 hα1 hβ hAe hφ1 h (he.2.trans hτ1)).le
    · rw [← h]; simp
  have hc : 0 < φ / θe * (θm * Lbar) := by positivity
  have expand : ∀ x y, x ≤ 1 → y ≤ 1 → elite_payoffRE α β φ θe θm Lbar Ae Am RN x y =
      Lbar * (elite_netRev α β Ae x + φ * x * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae x)) +
      φ / θe * (θm * Lbar) * (β ^ (α / (1 - α)) * Am / α * (y * (1 - y) ^ (α / (1 - α)))) +
      RN / θe := by
    intro x y _ hy
    unfold elite_payoffRE
    rw [← hrev y hy]
    field_simp
    ring
  rw [expand _ _ (he.2.trans hτ1) hm1, expand _ _ zero_le_one hRE1]
  simp only [mul_zero, zero_mul, add_zero]
  by_cases h0 : τe = 0
  · have hmne : τm ≠ τRE := fun h => hne (by rw [h0, h])
    have := taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hm hmne
    subst h0
    simp only [mul_zero, zero_mul, add_zero]
    nlinarith [mul_lt_mul_of_pos_left this hK, mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left this hK) hc]
  · have := elite_selfTax_lt hα0 hα1 hβ hAe hφ1 (lt_of_le_of_ne he.1 (Ne.symm h0))
      (he.2.trans hτ1)
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlaf hK.le) hc.le,
      mul_lt_mul_of_pos_left this hL]

/-- Acemoglu, MS p. 953 (Proposition 22.4): after the revenue is collected the elite give
nothing to workers and the middle class: with nonnegative transfers and the budget
`T^w + θ^mT^m + θ^eT^e ≤ B`, the elite transfer is at most `B/θ^e`, with equality iff
`T^w = T^m = 0` and the budget binds. -/
theorem elite_transfers {θe θm B Tw Tm Te : ℝ} (hθe : 0 < θe) (hθm : 0 < θm) (hw : 0 ≤ Tw)
    (hm : 0 ≤ Tm) (hb : Tw + θm * Tm + θe * Te ≤ B) :
    Te ≤ B / θe ∧ (Te = B / θe ↔ Tw = 0 ∧ Tm = 0 ∧ Tw + θm * Tm + θe * Te = B) := by
  rw [le_div_iff₀ hθe]
  refine ⟨by nlinarith, ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
  · rw [h, mul_div_cancel₀ _ hθe.ne'] at hb
    have h2 : θm * Tm = 0 := by nlinarith
    have : Tm = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hθm.ne'
      · exact h
    refine ⟨by nlinarith, this, ?_⟩
    rw [h, mul_div_cancel₀ _ hθe.ne']; nlinarith
  · rw [h1, h2] at h3
    field_simp
    linarith

/-- Acemoglu, Exercise 22.4, MS p. 1014, as printed: "the maximization program of the elite is
concave". False for `α > 1/2`: with `α = 3/4` the revenue `τ(1 − τ)^{α/(1−α)} = τ(1 − τ)³` is
not concave on `[0, 1]`. (It is concave on `[0, 2(1 − α)]` and strictly increasing on
`[0, 1 − α]`, `taxGrowth_G_strictMonoOn`, which is what `τ̄ < 1 − α ⇒ τ^m = τ̄` needs.) -/
theorem exercise_22_4_printed_false :
    ¬ ∀ α : ℝ, 0 < α → α < 1 →
      ConcaveOn ℝ (Icc 0 1) (fun τ : ℝ => τ * (1 - τ) ^ (α / (1 - α))) := by
  intro h
  have h3 := (h (3 / 4) (by norm_num) (by norm_num)).2
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (3 / 4 : ℝ) / (1 - 3 / 4) = ((3 : ℕ) : ℝ) := by norm_num
  simp only [smul_eq_mul, e, Real.rpow_natCast] at h3
  norm_num at h3

end RevenueExtraction

section FactorPriceManipulation

/-- Acemoglu, Condition 22.2, MS p. 953 (printed with a stray parenthesis):
`A^e > (1 − τ̄)^{1/(1−α)} A^m`. -/
def condition_22_2 (α Ae Am τbar : ℝ) : Prop := (1 - τbar) ^ (1 / (1 - α)) * Am < Ae

/-- Condition 22.2 says that at the maximal tax the middle class's net revenue per worker is
below the elite's untaxed net revenue. -/
theorem condition_22_2_iff {α β Ae Am τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAe : 0 < Ae) (hAm : 0 < Am) (hτ : τbar ≤ 1) :
    condition_22_2 α Ae Am τbar ↔ elite_netRev α β Am τbar < elite_netRev α β Ae 0 := by
  rw [elite_netRev_eq' hα0 hα1 hβ hAm hτ, elite_netRev_eq' hα0 hα1 hβ hAe zero_le_one,
    condition_22_2, taxGrowth_exp hα1]
  have hu : 0 < β ^ (α / (1 - α)) / α * (1 - α) := by
    have : 0 < 1 - α := by linarith
    positivity
  simp only [sub_zero, Real.one_rpow]
  constructor
  · intro h; nlinarith [mul_lt_mul_of_pos_left h hu]
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hu.le]

/-- The elite's per-period payoff with `φ = 0` under Condition 22.1 (MS p. 953): by
Proposition 22.3 the wage is `min(π^e, π^m)`, so each elite entrepreneur earns
`L̄ max(π^e − π^m, 0)`; plus the resource rents `R^N/θ^e`. -/
noncomputable def elite_payoffFPM (α β θe Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  Lbar * max (elite_netRev α β Ae τe - elite_netRev α β Am τm) 0 + RN / θe

/-- The elite profit in any labour-market equilibrium under Condition 22.1 is
`L̄ max(π^e − π^m, 0)` (the derivation of `elite_payoffFPM`). -/
theorem elite_profit_eqm {θe θm Lbar pe pm w Le Lm : ℝ} (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar)
    (hpe : 0 < pe) (hpm : 0 < pm) (h : elite_IsLabourEqm θe θm Lbar pe pm w Le Lm) :
    Le * (pe - w) = Lbar * max (pe - pm) 0 := by
  have hw := (proposition_22_3 hθe hθm hL he hm hC hpe hpm).2 w Le Lm h
  rcases lt_or_ge pm pe with hlt | hge
  · rw [hw, min_eq_right hlt.le, h.2.2.2.2.1 (by rw [hw, min_eq_right hlt.le]; exact hlt),
      max_eq_left (by linarith)]
  · rw [hw, min_eq_left hge, max_eq_right (by linarith)]; simp

/-- Acemoglu, Proposition 22.5 and Exercise 22.5(1), MS p. 953 (static part). With `φ = 0`,
Condition 22.1 (through `elite_payoffFPM`) and Condition 22.2, the elite's payoff on
`[0, τ̄]²` has the unique maximiser `τ^e = 0`, `τ^m = τ^FPM = τ̄`. -/
theorem proposition_22_5 {α β θe Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (h22 : condition_22_2 α Ae Am τbar) (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar)
    (hne : (τe, τm) ≠ (0, τbar)) :
    elite_payoffFPM α β θe Lbar Ae Am RN τe τm < elite_payoffFPM α β θe Lbar Ae Am RN 0 τbar := by
  have hc := (condition_22_2_iff hα0 hα1 hβ hAe hAm hτ1).1 h22
  have hA := elite_netRev_strictAnti hα0 hα1 hβ hAe
  have hM := elite_netRev_strictAnti hα0 hα1 hβ hAm
  have h1 : elite_netRev α β Ae τe ≤ elite_netRev α β Ae 0 := hA.antitoneOn
    ⟨le_rfl, zero_le_one⟩ ⟨he.1, he.2.trans hτ1⟩ he.1
  have h2 : elite_netRev α β Am τbar ≤ elite_netRev α β Am τm := hM.antitoneOn
    ⟨hm.1, hm.2.trans hτ1⟩ ⟨hτ0.le, hτ1⟩ hm.2
  have hstrict : elite_netRev α β Ae τe - elite_netRev α β Am τm <
      elite_netRev α β Ae 0 - elite_netRev α β Am τbar := by
    by_cases h0 : τe = 0
    · have hmne : τm < τbar := lt_of_le_of_ne hm.2 (fun h => hne (by rw [h0, h]))
      have := hM ⟨hm.1, hm.2.trans hτ1⟩ ⟨hτ0.le, hτ1⟩ hmne
      rw [h0]; linarith
    · have := hA ⟨le_rfl, zero_le_one⟩ ⟨he.1, he.2.trans hτ1⟩ (lt_of_le_of_ne he.1 (Ne.symm h0))
      linarith
  unfold elite_payoffFPM
  have hpos : 0 < elite_netRev α β Ae 0 - elite_netRev α β Am τbar := by linarith
  rw [max_eq_left hpos.le]
  have : max (elite_netRev α β Ae τe - elite_netRev α β Am τm) 0 <
      elite_netRev α β Ae 0 - elite_netRev α β Am τbar := max_lt hstrict hpos
  nlinarith

/-- Acemoglu, Exercise 22.5(2)–(3), MS p. 1014: without Condition 22.2 the elite earn zero
profits at every tax pair, so every `(τ^e, τ^m) ∈ [0, τ̄]²` is optimal and the equilibrium of
Proposition 22.5 is not unique; this is why Condition 22.2 is needed. -/
theorem exercise_22_5_3 {α β θe Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ1 : τbar ≤ 1)
    (h22 : ¬ condition_22_2 α Ae Am τbar) (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar) :
    elite_payoffFPM α β θe Lbar Ae Am RN τe τm = RN / θe := by
  have hc : elite_netRev α β Ae 0 ≤ elite_netRev α β Am τbar :=
    not_lt.1 (fun h => h22 ((condition_22_2_iff hα0 hα1 hβ hAe hAm hτ1).2 h))
  have h1 : elite_netRev α β Ae τe ≤ elite_netRev α β Ae 0 :=
    (elite_netRev_strictAnti hα0 hα1 hβ hAe).antitoneOn
    ⟨le_rfl, zero_le_one⟩ ⟨he.1, he.2.trans hτ1⟩ he.1
  have h2 : elite_netRev α β Am τbar ≤ elite_netRev α β Am τm :=
    (elite_netRev_strictAnti hα0 hα1 hβ hAm).antitoneOn
    ⟨hm.1, hm.2.trans hτ1⟩ ⟨hm.1.trans hm.2, hτ1⟩ hm.2
  unfold elite_payoffFPM
  rw [max_eq_right (by linarith)]
  ring

end FactorPriceManipulation

section Competition

/-- The elite's per-period payoff under Condition 22.1 with `φ > 0` (MS pp. 954–955, (22.24)–
(22.26) with the timing made consistent): if the middle class's net revenue is below the
elite's, the wage is `π^m`, each elite entrepreneur employs `L̄` and the middle class the
remaining `1 − θ^eL̄` workers; otherwise (the (22.26) case) the wage is `π^e`, the elite earn no
profit and employ the `1 − θ^mL̄` workers the middle class leave. To this add the elite's share
of the redistributed revenue and `R^N/θ^e`. -/
noncomputable def elite_payoffCOM (α β φ θe θm Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  if elite_netRev α β Am τm < elite_netRev α β Ae τe then
    Lbar * (elite_netRev α β Ae τe - elite_netRev α β Am τm) +
      φ / θe * (θe * Lbar * τe * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe) +
        (1 - θe * Lbar) * τm * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τm)) + RN / θe
  else
    φ / θe * ((1 - θm * Lbar) * τe * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe) +
      θm * Lbar * τm * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τm)) + RN / θe

/-- Acemoglu, (22.29), MS p. 955: `κ(L̄, θ^e, α, φ) = (1 − α)/α · (1 + θ^eL̄/((1 − θ^eL̄)φ))`. -/
noncomputable def equation_22_29 (Lbar θe α φ : ℝ) : ℝ :=
  (1 - α) / α * (1 + θe * Lbar / ((1 - θe * Lbar) * φ))

/-- `τ^COM`: the peak of `taxGrowth_G` with `c = L̄(1 − α)`, `b = φ(1 − θ^eL̄)/θ^e`,
`γ = α/(1 − α)`. -/
noncomputable def elite_tauCOM (α φ θe Lbar : ℝ) : ℝ :=
  taxGrowth_peak (Lbar * (1 - α)) (φ * (1 - θe * Lbar) / θe) (α / (1 - α))

/-- Acemoglu, (22.28), MS p. 955: `τ^COM = κ/(1 + κ)`. -/
theorem elite_tauCOM_eq {α φ θe Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hθe : 0 < θe) (hL : 0 < Lbar) (he : θe * Lbar < 1) :
    elite_tauCOM α φ θe Lbar = equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) := by
  unfold elite_tauCOM taxGrowth_peak equation_22_29
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have h4 : 0 < 1 - α := by linarith
  have h3' : 1 - Lbar * θe ≠ 0 := by rw [mul_comm]; exact h3.ne'
  have hN : Lbar * (1 - α) * (α / (1 - α) + 1) = Lbar := by
    field_simp; ring
  rw [hN]
  have hb : 0 < φ * (1 - θe * Lbar) / θe := by positivity
  have hk : 0 < (1 - α) / α * (1 + θe * Lbar / ((1 - θe * Lbar) * φ)) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

/-- Acemoglu, MS pp. 955–956: `(1 − α)/α < κ`, so `1 − α < τ^COM < 1`. -/
theorem elite_kappa_facts {α φ θe Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hθe : 0 < θe) (hL : 0 < Lbar) (he : θe * Lbar < 1) :
    (1 - α) / α < equation_22_29 Lbar θe α φ ∧ 1 - α < elite_tauCOM α φ θe Lbar ∧
      elite_tauCOM α φ θe Lbar < 1 := by
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have h4 : 0 < 1 - α := by linarith
  have hq : 0 < θe * Lbar / ((1 - θe * Lbar) * φ) := by positivity
  have hk : (1 - α) / α < equation_22_29 Lbar θe α φ := by
    unfold equation_22_29
    have := mul_lt_mul_of_pos_left (by linarith : (1 : ℝ) < 1 + θe * Lbar / ((1 - θe * Lbar) * φ))
      (div_pos h4 hα0)
    linarith
  have hk0 : 0 < equation_22_29 Lbar θe α φ := lt_trans (div_pos h4 hα0) hk
  refine ⟨hk, ?_, ?_⟩
  · rw [elite_tauCOM_eq hα0 hα1 hφ hθe hL he, lt_div_iff₀ (by linarith)]
    have : 1 - α = α * ((1 - α) / α) := by field_simp
    nlinarith
  · rw [elite_tauCOM_eq hα0 hα1 hφ hθe hL he, div_lt_one (by linarith)]
    linarith

/-- `κ ↦ κ/(1 + κ)` is strictly increasing on `κ > 0`. -/
theorem elite_frac_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, MS p. 956: comparative statics of `τ^COM = κ/(1 + κ)`: strictly decreasing in
state capacity `φ`, strictly increasing in the size of the elite `θ^e`, strictly decreasing in
`α`. -/
theorem elite_tauCOM_statics {α α' φ φ' θe θe' Lbar : ℝ} (hα0 : 0 < α) (hαα : α < α')
    (hα1 : α' < 1) (hφ : 0 < φ) (hφφ : φ < φ') (hθe : 0 < θe) (hθθ : θe < θe') (hL : 0 < Lbar)
    (he : θe' * Lbar < 1) :
    equation_22_29 Lbar θe α φ' / (1 + equation_22_29 Lbar θe α φ') <
        equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) ∧
      equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) <
        equation_22_29 Lbar θe' α φ / (1 + equation_22_29 Lbar θe' α φ) ∧
      equation_22_29 Lbar θe α' φ / (1 + equation_22_29 Lbar θe α' φ) <
        equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) := by
  have he0 : θe * Lbar < θe' * Lbar := mul_lt_mul_of_pos_right hθθ hL
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have h3' : 0 < 1 - θe' * Lbar := by linarith
  have hφ' : 0 < φ' := by linarith
  have pos : ∀ a f t, 0 < a → a < 1 → 0 < f → 0 < t → t * Lbar < 1 →
      0 < equation_22_29 Lbar t a f := by
    intro a f t ha ha1 hf ht htl
    unfold equation_22_29
    have : 0 < 1 - t * Lbar := by linarith
    have : 0 < 1 - a := by linarith
    positivity
  refine ⟨elite_frac_lt (pos _ _ _ hα0 (by linarith) hφ' hθe (by linarith)) ?_,
    elite_frac_lt (pos _ _ _ hα0 (by linarith) hφ hθe (by linarith)) ?_,
    elite_frac_lt (pos _ _ _ (by linarith) hα1 hφ hθe (by linarith)) ?_⟩
  · unfold equation_22_29
    apply mul_lt_mul_of_pos_left _ (div_pos (by linarith) hα0)
    apply add_lt_add_right
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact mul_lt_mul_of_pos_left hφφ h3
  · unfold equation_22_29
    apply mul_lt_mul_of_pos_left _ (div_pos (by linarith) hα0)
    apply add_lt_add_right
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right he0 hφ]
  · unfold equation_22_29
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_div_iff₀ (by linarith) hα0]
    nlinarith

/-- Acemoglu, MS p. 956: natural-resource rents `R^N` shift the elite's payoff by the constant
`R^N/θ^e`, so they do not affect the optimal taxes. -/
theorem elite_RN_irrelevant (α β φ θe θm Lbar Ae Am RN τe τm : ℝ) :
    elite_payoffCOM α β φ θe θm Lbar Ae Am RN τe τm =
      elite_payoffCOM α β φ θe θm Lbar Ae Am 0 τe τm + RN / θe := by
  unfold elite_payoffCOM
  split_ifs <;> ring

/-- Acemoglu, Proposition 22.6 and Exercise 22.6, MS p. 955 (corrected). Suppose Condition
22.1, `θ^eL̄ < 1`, `θ^mL̄ < 1`, `0 < φ`, (22.27) `A^e ≥ φα^{α/(1−α)}A^mθ^m/θ^e`, and
`τ̄ ≥ τ^COM`. With `τ^e = 0`, the elite's per-period payoff on `[0, τ̄]` has the unique maximiser
`τ^m = τ^COM = κ/(1 + κ)` (`elite_tauCOM_eq`), and at `τ^COM` the middle class's net revenue
is below the elite's (the case the book assumes). -/
theorem proposition_22_6 {α β φ θe θm Lbar Ae Am RN τbar τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae) (hAm : 0 < Am)
    (h27 : φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae)
    (hτbar : elite_tauCOM α φ θe Lbar ≤ τbar) (hτbar1 : τbar ≤ 1) (hτ : τ ∈ Icc 0 τbar)
    (hne : τ ≠ elite_tauCOM α φ θe Lbar) :
    elite_tauCOM α φ θe Lbar ∈ Icc 0 τbar ∧
    elite_netRev α β Am (elite_tauCOM α φ θe Lbar) < elite_netRev α β Ae 0 ∧
    elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 τ <
      elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 (elite_tauCOM α φ θe Lbar) := by
  set γ := α / (1 - α) with hγdef
  set c := Lbar * (1 - α) with hcdef
  set b := φ * (1 - θe * Lbar) / θe with hbdef
  set tc := elite_tauCOM α φ θe Lbar
  have h4 : 0 < 1 - α := by linarith
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have hγ : 0 < γ := div_pos hα0 h4
  have hc : 0 ≤ c := by positivity
  have hb : 0 < b := by positivity
  have hp := taxGrowth_peak_mem hc hb hγ
  have htc : tc = taxGrowth_peak c b γ := rfl
  rw [← htc] at hp
  set u := β ^ γ / α
  have hu : 0 < u := by positivity
  -- closed forms
  have hN : ∀ A τ, 0 < A → τ ≤ 1 → elite_netRev α β A τ = u * ((1 - α) * (1 - τ) ^ (γ + 1) * A) :=
    fun A τ hA hτ => elite_netRev_eq' hα0 hα1 hβ hA hτ
  have hY : ∀ A τ, 0 < A → τ ≤ 1 →
      taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) = u * ((1 - τ) ^ γ * A) :=
    fun A τ hA hτ => elite_output_eq hβ hA hτ
  set R2 : ℝ → ℝ := fun τ => u * (Lbar * (1 - α) * Ae + Am * taxGrowth_G c b γ τ) + RN / θe
  set R1 : ℝ → ℝ := fun τ => u * (φ * θm * Lbar / θe * Am * (τ * (1 - τ) ^ γ)) + RN / θe
  have hpay : ∀ τ, τ ≤ 1 → elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 τ =
      if (1 - τ) ^ (γ + 1) * Am < Ae then R2 τ else R1 τ := by
    intro τ hτ
    unfold elite_payoffCOM
    rw [hN Am τ hAm hτ, hN Ae 0 hAe zero_le_one, hY Am τ hAm hτ]
    simp only [sub_zero, Real.one_rpow, mul_one, mul_zero, zero_mul, zero_add]
    have hiff : u * ((1 - α) * (1 - τ) ^ (γ + 1) * Am) < u * ((1 - α) * Ae) ↔
        (1 - τ) ^ (γ + 1) * Am < Ae := by
      rw [mul_lt_mul_iff_right₀ hu, mul_assoc, mul_lt_mul_iff_right₀ h4]
    by_cases h : (1 - τ) ^ (γ + 1) * Am < Ae
    · simp only [hiff.2 h, h, ↓reduceIte]
      simp only [R2, taxGrowth_G]
      rw [hcdef, hbdef]
      field_simp
      ring
    · have h' : ¬ u * ((1 - α) * (1 - τ) ^ (γ + 1) * Am) < u * ((1 - α) * Ae) :=
        fun h' => h (hiff.1 h')
      simp only [h', h, ↓reduceIte]
      simp only [R1]
      field_simp
  -- bound on the (22.26) branch
  have hlafmax : ∀ τ ∈ Icc (0 : ℝ) 1, τ * (1 - τ) ^ γ ≤ (1 - α) * α ^ γ := by
    intro τ hτ
    have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
    by_cases h : τ = 1 - α
    · rw [h, show 1 - (1 - α) = α by ring]
    · have := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hτ (by rw [hm]; exact h)
      rw [hm, show 1 - (1 - α) = α by ring] at this
      exact this.le
  have hR1 : ∀ τ ∈ Icc (0 : ℝ) 1, R1 τ ≤ u * (Lbar * (1 - α) * Ae) + RN / θe := by
    intro τ hτ
    simp only [R1]
    have h1 := hlafmax τ hτ
    have hk : 0 ≤ φ * θm * Lbar / θe * Am := by positivity
    have h2 : φ * θm * Lbar / θe * Am * (τ * (1 - τ) ^ γ) ≤
        φ * θm * Lbar / θe * Am * ((1 - α) * α ^ γ) := mul_le_mul_of_nonneg_left h1 hk
    have h3' : φ * θm * Lbar / θe * Am * ((1 - α) * α ^ γ) ≤ Lbar * (1 - α) * Ae := by
      have : φ * θm * Lbar / θe * Am * ((1 - α) * α ^ γ) =
          Lbar * (1 - α) * (φ * α ^ γ * Am * θm / θe) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h27 (by positivity)
    nlinarith
  -- R2 ≤ R1 off the main branch
  have hR21 : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ (1 - τ) ^ (γ + 1) * Am < Ae → R2 τ ≤ R1 τ := by
    intro τ hτ h
    push Not at h
    simp only [R1, R2, taxGrowth_G]
    have hh : 0 ≤ τ * (1 - τ) ^ γ := mul_nonneg hτ.1 (Real.rpow_nonneg (by linarith [hτ.2]) _)
    have hk : (1 - θe * Lbar) - θm * Lbar < 0 := by nlinarith
    have : Lbar * (1 - α) * Ae + Am * (-c * (1 - τ) ^ (γ + 1) + b * τ * (1 - τ) ^ γ) -
        φ * θm * Lbar / θe * Am * (τ * (1 - τ) ^ γ) =
        Lbar * (1 - α) * (Ae - (1 - τ) ^ (γ + 1) * Am) +
          φ / θe * Am * (τ * (1 - τ) ^ γ) * ((1 - θe * Lbar) - θm * Lbar) := by
      simp only [c, b]; field_simp; ring
    have h5 : Lbar * (1 - α) * (Ae - (1 - τ) ^ (γ + 1) * Am) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h6 : φ / θe * Am * (τ * (1 - τ) ^ γ) * ((1 - θe * Lbar) - θm * Lbar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hk.le
    nlinarith
  -- G(τ^COM) > G(1) = 0
  have hG1 : taxGrowth_G c b γ 1 = 0 := by
    simp [taxGrowth_G, Real.zero_rpow hγ.ne', Real.zero_rpow (by linarith : γ + 1 ≠ 0)]
  have hGtc : 0 < taxGrowth_G c b γ tc := by
    have := taxGrowth_G_lt_min hc hb hγ zero_le_one le_rfl (τ := 1) ⟨zero_le_one, le_rfl⟩
      (by rw [← htc, min_eq_left hp.2.le]; exact hp.2.ne')
    rw [← htc, min_eq_left hp.2.le, hG1] at this
    exact this
  have hR2tc : u * (Lbar * (1 - α) * Ae) + RN / θe < R2 tc := by
    simp only [R2]
    nlinarith [mul_pos hu (mul_pos hAm hGtc)]
  have htc1 : tc ≤ 1 := hp.2.le
  have htcI : tc ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, htc1⟩
  -- τ^COM lies on the main branch
  have hbranch : (1 - tc) ^ (γ + 1) * Am < Ae := by
    by_contra h
    have := hR21 tc htcI h
    have := hR1 tc htcI
    linarith
  refine ⟨⟨hp.1.le, hτbar⟩, ?_, ?_⟩
  · rw [hN Am tc hAm htc1, hN Ae 0 hAe zero_le_one]
    simp only [sub_zero, Real.one_rpow, mul_one]
    rw [mul_lt_mul_iff_right₀ hu, mul_assoc, mul_lt_mul_iff_right₀ h4]
    exact hbranch
  · have hτ1 : τ ≤ 1 := hτ.2.trans hτbar1
    rw [hpay τ hτ1, hpay tc htc1]
    simp only [hbranch, ↓reduceIte]
    split_ifs with h
    · simp only [R2]
      have := taxGrowth_G_lt_min hc hb hγ zero_le_one le_rfl (τ := τ) ⟨hτ.1, hτ1⟩
        (by rw [← htc, min_eq_left hp.2.le]; exact hne)
      rw [← htc, min_eq_left hp.2.le] at this
      nlinarith [mul_lt_mul_of_pos_left this (mul_pos hu hAm)]
    · have := hR1 τ ⟨hτ.1, hτ1⟩
      linarith


/-- Closed form at `α = β = 1/2`: `π(τ) = (1 − τ)²A/2`. -/
theorem elite_half_netRev {A τ : ℝ} (hA : 0 < A) (hτ : τ ≤ 1) :
    elite_netRev (1 / 2) (1 / 2) A τ = (1 - τ) ^ 2 * A / 2 := by
  rw [elite_netRev_eq' (by norm_num) (by norm_num) (by norm_num) hA hτ]
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [e, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  ring

/-- Closed form at `α = β = 1/2`: `f(k̂(τ)) = (1 − τ)A`. -/
theorem elite_half_output {A τ : ℝ} (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_cdF (1 / 2) A (taxGrowth_cdKhat (1 / 2) (1 / 2) A τ) = (1 - τ) * A := by
  rw [elite_output_eq (by norm_num) hA hτ]
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [e, Real.rpow_one, Real.rpow_one]
  ring

/-- Acemoglu, Proposition 22.6, MS p. 955, as printed (`τ̄ = 1`): the elite's best policy is
`τ^e = 0`, `τ^m = τ^COM`. False when the elite may also tax themselves: with `α = β = 1/2`,
`φ = 1`, `θ^e = 4/5`, `θ^m = 3/10`, `L̄ = 1`, `A^e = 1/5`, `A^m = 1` (Condition 22.1 and (22.27)
hold, `τ^COM = 5/6`), the pair `τ^e = τ^m = 1/2` gives `11/80 > 29/240`. Taxing their own
output lowers the elite's net revenue below the middle class's, so the wage falls to `π^e` and
the elite collect revenue from both sectors. -/
theorem proposition_22_6_printed_false :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → θe * Lbar < 1 → θm * Lbar < 1 → 1 < (θe + θm) * Lbar →
      0 < Ae → 0 < Am → φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae →
      ∀ τe ∈ Icc (0 : ℝ) 1, ∀ τm ∈ Icc (0 : ℝ) 1,
        elite_payoffCOM α β φ θe θm Lbar Ae Am RN τe τm ≤
          elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 (elite_tauCOM α φ θe Lbar) := by
  intro h
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h1 := h (1 / 2) (1 / 2) 1 (4 / 5) (3 / 10) 1 (1 / 5) 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [e, Real.rpow_one]; norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have htc : elite_tauCOM (1 / 2) 1 (4 / 5) 1 = 5 / 6 := by
    unfold elite_tauCOM taxGrowth_peak; rw [e]; norm_num
  rw [htc] at h1
  unfold elite_payoffCOM at h1
  simp (disch := norm_num) only [elite_half_netRev, elite_half_output] at h1
  norm_num at h1

/-- Acemoglu, Proposition 22.6, MS p. 955, as printed with a binding cap (`τ̄ < τ^COM`): even
with `τ^e = 0`, `τ^m = min(τ^COM, τ̄)` need not be optimal. With `α = β = 1/2`, `φ = 1/16`,
`θ^e = 1/2`, `θ^m = 3/4`, `L̄ = 1`, `A^e = 1/16`, `A^m = 1`, `τ̄ = 7/10` (`τ^COM = 17/18`), the
cap `7/10` keeps the middle class more productive than the elite, and `τ^m = 1/2` does
strictly better (`3/128 > 189/9600`). -/
theorem proposition_22_6_printed_false_cap :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN τbar : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → θe * Lbar < 1 → θm * Lbar < 1 → 1 < (θe + θm) * Lbar →
      0 < Ae → 0 < Am → φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae → 0 < τbar → τbar ≤ 1 →
      ∀ τm ∈ Icc (0 : ℝ) τbar,
        elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 τm ≤
          elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 (min (elite_tauCOM α φ θe Lbar) τbar) := by
  intro h
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h1 := h (1 / 2) (1 / 2) (1 / 16) (1 / 2) (3 / 4) 1 (1 / 16) 1 0 (7 / 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [e, Real.rpow_one]; norm_num) (by norm_num) (by norm_num) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have htc : elite_tauCOM (1 / 2) (1 / 16) (1 / 2) 1 = 17 / 18 := by
    unfold elite_tauCOM taxGrowth_peak; rw [e]; norm_num
  rw [htc, min_eq_right (by norm_num)] at h1
  unfold elite_payoffCOM at h1
  simp (disch := norm_num) only [elite_half_netRev, elite_half_output] at h1
  norm_num at h1

end Competition

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Subgame perfect versus Markov perfect equilibria; holdup (Acemoglu, §§22.3.3–22.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, §§22.3.3–22.3.4, MS pp. 959–962, and
Exercises 22.9 and 22.11 (MS p. 1014).

The elite are the only strategic player; entrepreneurs are infinitesimal and play their unique
best response. We use the government–private-sector repeated game of Miao (Chari–Kehoe,
`DynamicGames.CGRepeated`): `CGProfile X Y = List (X × Y) → X × Y`, `cg_IsSPE δ r C σ` is
subgame perfection with only the government (here the elite) deviating, `C` the set of
competitive (private best-response) pairs.

* Without holdup (taxes for `t + 1` committed at `t`, investment after), the entrepreneurs'
  response is pinned down, so the elite face a payoff `R(y)` of the current policy only (`X`
  trivial). Then `σ` is an SPE iff it prescribes a maximiser of `R` after every history
  (`oligarchy_spe_iff`); with a unique maximiser the unique SPE is the constant (Markov)
  strategy (`oligarchy_unique_spe`). This is Proposition 22.7 / Exercise 22.9, applied to the
  equilibria of Propositions 22.4–22.6 (`proposition_22_7_RE`, `proposition_22_7_FPM`,
  `proposition_22_7_COM`); and the uniqueness part of Proposition 22.2 in the Cobb–Douglas case
  (`proposition_22_2_cd`).
* Holdup (taxes set after investment): households choose `x` (the tax they expect, hence
  `k̂(x)`) before the elite choose `y`; competitive pairs have `x = y`. The elite's revenue is
  `K y (1 − x)^{α/(1−α)}`, `K > 0` (zero wages, Condition 22.1 failing).
  - Proposition 22.8: the unique Markov (history-independent) SPE has `τ = τ̄`
    (`proposition_22_8`).
  - Trigger strategies (`oligarchy_trigger`): a general characterisation
    (`oligarchy_trigger_spe_iff`).
  - Proposition 22.9 (corrected hypothesis: Condition 22.1 fails, `τ̄ = 1`): the trigger profile
    with `τ = 1 − α` is an SPE iff `β ≥ α` (`proposition_22_9`); (22.31) ≥ (22.32) iff `β ≥ α`
    (`equation_22_31_22_32`); the MPE gives the elite `0`, the trigger SPE a positive revenue
    (`proposition_22_9_improves`).
  - Exercise 22.11(2) (`τ̄ < 1`): the MPE value is the worst SPE value
    (`exercise_22_11_worst`); a constant path `τ₀` is supported by some SPE iff
    `(1 − β)τ̄(1 − τ₀)^γ + βτ̄(1 − τ̄)^γ ≤ τ₀(1 − τ₀)^γ` (`exercise_22_11_stationary`); no SPE value
    exceeds the revenue at `1 − α` (`exercise_22_11_best`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Miao.DynamicGames

section NoHoldup

variable {Y : Type*}

/-- The value of every profile is at most `b` when `R ≤ b`. -/
theorem oligarchy_U_le {δ M b : ℝ} {R : Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ y, |R y| ≤ M) (hb : ∀ y, R y ≤ b) (σ : CGProfile Unit Y) :
    cg_U δ (fun _ y => R y) σ ≤ b :=
  cg_pathValue_le hδ0 hδ1 (fun _ y => hM y) (fun _ => hb _)

/-- Acemoglu, Proposition 22.7 / Exercise 22.9 (abstract form), MS p. 959. When the private
response is pinned down and the elite's payoff `R` depends only on the current policy and has a
maximiser, a history-dependent strategy is an SPE iff it prescribes a maximiser of `R` after
every history: there is no room for history-dependent punishments. -/
theorem oligarchy_spe_iff {δ M : ℝ} {R : Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ y, |R y| ≤ M) {ystar : Y} (hmax : ∀ y, R y ≤ R ystar) (σ : CGProfile Unit Y) :
    cg_IsSPE δ (fun _ y => R y) univ σ ↔ ∀ h y, R y ≤ R (σ h).2 := by
  have hM' : ∀ (x : Unit) (y : Y), |(fun (_ : Unit) y => R y) x y| ≤ M := fun _ y => hM y
  constructor
  · intro hS h y
    -- every SPE has value `R ystar`
    have hval : ∀ ρ : CGProfile Unit Y, cg_IsSPE δ (fun _ y => R y) univ ρ →
        cg_U δ (fun _ y => R y) ρ = R ystar := by
      intro ρ hρ
      refine le_antisymm (oligarchy_U_le hδ0 hδ1 hM hmax ρ) ?_
      exact cg_V_lower hδ0 hδ1 hM' (fun _ _ _ => ⟨ystar, le_rfl⟩) _ ⟨ρ, hρ, rfl⟩
    have hρ := hS.cont hδ0 hδ1 hM' h
    have hos := (hρ.root hδ0 hδ1 hM').2 y
    have h1 := hval _ (hρ.cont hδ0 hδ1 hM' [((cg_cont σ h []).1, y)])
    have h2 := hval _ hρ
    have hrec := cg_U_rec hδ0 hδ1 hM' (cg_cont σ h)
    have h3 := hval _ (hρ.cont hδ0 hδ1 hM' [cg_cont σ h []])
    rw [h1, h2] at hos
    rw [h2, h3] at hrec
    have e : cg_cont σ h [] = σ h := by simp [cg_cont]
    rw [e] at hos hrec
    have hd : 0 < 1 - δ := by linarith
    have : R (σ h).2 = R ystar := by nlinarith
    rw [this]
    nlinarith
  · intro hopt h
    refine ⟨mem_univ _, fun g => ?_⟩
    have hb : ∀ y, R y ≤ R (σ h).2 := hopt h
    refine (oligarchy_U_le hδ0 hδ1 hM hb _).trans ?_
    apply cg_le_pathValue hδ0 hδ1 hM'
    intro t
    rw [cg_path_spec]
    simp only [cg_cont]
    exact hopt _ _

/-- Acemoglu, Proposition 22.7 / Exercise 22.9, MS p. 959: with a unique maximiser `y*` of the
elite's payoff, the unique SPE prescribes `y*` after every history; it is the (history
independent, hence Markov) MPE. -/
theorem oligarchy_unique_spe {δ M : ℝ} {R : Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ y, |R y| ≤ M) {ystar : Y} (hmax : ∀ y, y ≠ ystar → R y < R ystar)
    (σ : CGProfile Unit Y) :
    cg_IsSPE δ (fun _ y => R y) univ σ ↔ σ = fun _ => ((), ystar) := by
  have hle : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  rw [oligarchy_spe_iff hδ0 hδ1 hM hle]
  constructor
  · intro h
    funext k
    have := h k ystar
    have hk : (σ k).2 = ystar := by
      by_contra hne
      exact absurd (hmax _ hne) (not_lt.2 this)
    exact Prod.ext rfl hk
  · rintro rfl h y
    exact hle y

/-- A bound `|R| ≤ |a| + |b|` from `a ≤ R ≤ b`. -/
theorem oligarchy_abs_le {R : Y → ℝ} {a b : ℝ} (ha : ∀ y, a ≤ R y) (hb : ∀ y, R y ≤ b) (y : Y) :
    |R y| ≤ |a| + |b| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, ha y],
    by linarith [le_abs_self b, abs_nonneg a, hb y]⟩

end NoHoldup

section Instances

/-- Net revenue per worker is nonnegative on `τ ≤ 1`. -/
theorem oligarchy_netRev_nonneg {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) (hτ : τ ≤ 1) : 0 ≤ elite_netRev α β A τ := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ]
  have := taxGrowth_cdKhat_nonneg (α := α) hβ hA hτ
  have : 0 < 1 - α := by linarith
  positivity

/-- Acemoglu, Proposition 22.2 (Cobb–Douglas case, MS pp. 948 and 950) together with
Proposition 22.7: the elite's per-period payoff is `T^e = τ f(k̂(τ))/θ^e`; the unique SPE of
the elite's tax game prescribes `τ̂ = 1 − α` after every history, and it is the MPE. -/
theorem proposition_22_2_cd {α β A θe : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hA : 0 < A) (hθe : 0 < θe) (σ : CGProfile Unit ↥(Icc (0 : ℝ) 1)) :
    cg_IsSPE β (fun _ (y : ↥(Icc (0 : ℝ) 1)) => taxGrowth_cdRevenue α β A y / θe) univ σ ↔
      σ = fun _ => ((), ⟨1 - α, by constructor <;> linarith⟩) := by
  set ystar : ↥(Icc (0 : ℝ) 1) := ⟨1 - α, by constructor <;> linarith⟩
  have hmax : ∀ y : ↥(Icc (0 : ℝ) 1), y ≠ ystar →
      taxGrowth_cdRevenue α β A y / θe < taxGrowth_cdRevenue α β A ystar / θe := by
    intro y hy
    apply div_lt_div_of_pos_right _ hθe
    exact equation_22_2_tauHat hα0 hα1 hβ hA y.2 (fun h => hy (Subtype.ext h))
  have hlo : ∀ y : ↥(Icc (0 : ℝ) 1), 0 ≤ taxGrowth_cdRevenue α β A y / θe := by
    intro y
    unfold taxGrowth_cdRevenue
    have := elite_output_nonneg hα0 hβ hA y.2.2 (α := α) (β := β) (A := A)
    have := y.2.1
    positivity
  have hhi : ∀ y : ↥(Icc (0 : ℝ) 1), taxGrowth_cdRevenue α β A y / θe ≤
      taxGrowth_cdRevenue α β A ystar / θe := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  exact oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ

/-- Acemoglu, Proposition 22.7, MS p. 959, for Proposition 22.4 (MS p. 953): with zero wages
and `0 < φ ≤ 1`, the unique SPE of the elite's game prescribes `τ^e = 0`,
`τ^m = min(1 − α, τ̄)` after every history; it is the unique MPE. -/
theorem proposition_22_7_RE {α β φ θe θm Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ y => elite_payoffRE α β φ θe θm Lbar Ae Am RN y.1.1 y.1.2) univ σ ↔
      σ = fun _ => ((), ⟨(0, min (1 - α) τbar),
        ⟨⟨le_rfl, hτ0.le⟩, ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩⟩⟩) := by
  set ystar : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) := ⟨(0, min (1 - α) τbar),
        ⟨⟨le_rfl, hτ0.le⟩, ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩⟩⟩
  set R : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) → ℝ :=
    fun y => elite_payoffRE α β φ θe θm Lbar Ae Am RN y.1.1 y.1.2
  have hmax : ∀ y, y ≠ ystar → R y < R ystar := by
    intro y hy
    exact proposition_22_4 hα0 hα1 hβ hφ0 hφ1 hθe hθm hL hAe hAm hτ0 hτ1 y.2.1 y.2.2
      (fun h => hy (Subtype.ext h))
  have hlo : ∀ y, RN / θe ≤ R y := by
    intro y
    have h1 := y.2.1; have h2 := y.2.2
    simp only [R, elite_payoffRE]
    have := oligarchy_netRev_nonneg hα0 hα1 hβ hAe (h1.2.trans hτ1)
    have := elite_output_nonneg hα0 hβ hAe (h1.2.trans hτ1) (α := α) (β := β) (A := Ae)
    have := elite_output_nonneg hα0 hβ hAm (h2.2.trans hτ1) (α := α) (β := β) (A := Am)
    have := h1.1; have := h2.1
    have : 0 ≤ φ / θe * (θe * Lbar * y.1.1 *
        taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae y.1.1) +
        θm * Lbar * y.1.2 * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am y.1.2)) := by positivity
    nlinarith
  have hhi : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  exact oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ

/-- Acemoglu, Proposition 22.7, MS p. 959, for Proposition 22.5 (MS p. 953): with `φ = 0`,
Conditions 22.1–22.2, the unique SPE prescribes `τ^e = 0`, `τ^m = τ̄` after every history. -/
theorem proposition_22_7_FPM {α β θe Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (h22 : condition_22_2 α Ae Am τbar)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ y => elite_payoffFPM α β θe Lbar Ae Am RN y.1.1 y.1.2) univ σ ↔
      σ = fun _ => ((), ⟨(0, τbar), ⟨⟨le_rfl, hτ0.le⟩, ⟨hτ0.le, le_rfl⟩⟩⟩) := by
  set ystar : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) := ⟨(0, τbar), ⟨⟨le_rfl, hτ0.le⟩,
    ⟨hτ0.le, le_rfl⟩⟩⟩
  set R : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) → ℝ :=
    fun y => elite_payoffFPM α β θe Lbar Ae Am RN y.1.1 y.1.2
  have hmax : ∀ y, y ≠ ystar → R y < R ystar := by
    intro y hy
    exact proposition_22_5 hα0 hα1 hβ hL hAe hAm hτ0 hτ1 h22 y.2.1 y.2.2
      (fun h => hy (Subtype.ext h))
  have hlo : ∀ y, RN / θe ≤ R y := by
    intro y
    simp only [R, elite_payoffFPM]
    nlinarith [le_max_right (elite_netRev α β Ae y.1.1 - elite_netRev α β Am y.1.2) 0]
  have hhi : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  exact oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ

/-- Acemoglu, Proposition 22.7, MS p. 959, for Proposition 22.6 (corrected, MS p. 955): with
`τ^e = 0`, Condition 22.1, `0 < φ`, (22.27) and `τ^COM ≤ τ̄ ≤ 1`, the unique SPE prescribes
`τ^m = τ^COM` after every history. -/
theorem proposition_22_7_COM {α β φ θe θm Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae)
    (hAm : 0 < Am) (h27 : φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae)
    (hτbar : elite_tauCOM α φ θe Lbar ≤ τbar) (hτbar1 : τbar ≤ 1)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ (y : ↥(Icc (0 : ℝ) τbar)) =>
      elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 y) univ σ ↔
      ∀ h, ((σ h).2 : ℝ) = elite_tauCOM α φ θe Lbar := by
  have hb : 0 < φ * (1 - θe * Lbar) / θe := by have := sub_pos.2 he; positivity
  have h4 : 0 < 1 - α := by linarith
  have hp := taxGrowth_peak_mem (c := Lbar * (1 - α)) (by positivity) hb (div_pos hα0 h4)
  have hmem : elite_tauCOM α φ θe Lbar ∈ Icc (0 : ℝ) τbar := ⟨hp.1.le, hτbar⟩
  set ystar : ↥(Icc (0 : ℝ) τbar) := ⟨elite_tauCOM α φ θe Lbar, hmem⟩
  set R : ↥(Icc (0 : ℝ) τbar) → ℝ := fun y => elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 y
  have hmax : ∀ y, y ≠ ystar → R y < R ystar := by
    intro y hy
    exact (proposition_22_6 hα0 hα1 hβ hφ hθe hθm hL he hC hAe hAm h27 hτbar hτbar1 y.2
      (fun h => hy (Subtype.ext h))).2.2
  have hlo : ∀ y, RN / θe ≤ R y := by
    intro y
    have h2 := y.2
    simp only [R, elite_payoffCOM]
    have := elite_output_nonneg hα0 hβ hAe zero_le_one (α := α) (β := β) (A := Ae)
    have := elite_output_nonneg hα0 hβ hAm (h2.2.trans hτbar1) (α := α) (β := β) (A := Am)
    have := h2.1
    have h1e : 0 ≤ 1 - θe * Lbar := by linarith
    have h1m : 0 ≤ 1 - θm * Lbar := by linarith
    split_ifs with hc
    · have : 0 ≤ φ / θe * (θe * Lbar * 0 * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae 0) +
          (1 - θe * Lbar) * y * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am y)) := by positivity
      nlinarith
    · have : 0 ≤ φ / θe * ((1 - θm * Lbar) * 0 * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae 0) +
          θm * Lbar * y * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am y)) := by positivity
      linarith
  have hhi : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  rw [oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ]
  constructor
  · rintro rfl h; rfl
  · intro h
    funext k
    exact Prod.ext rfl (Subtype.ext (h k))

end Instances

section Trigger

variable {X Y : Type*}

/-- A history-independent profile repeating `q` is an SPE iff `q` is competitive and the
government's action is a static best response to the private action (the "only if" direction
of Miao's `cg_nash_repetition_spe`). -/
theorem oligarchy_const_spe_iff {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (q : X × Y) :
    cg_IsSPE δ r C (fun _ => q) ↔ q ∈ C ∧ ∀ y, r q.1 y ≤ r q.1 q.2 := by
  constructor
  · intro hS
    have hroot := hS.root hδ0 hδ1 hM
    refine ⟨hroot.1, fun y => ?_⟩
    have h := hroot.2 y
    have e : ∀ k, cg_cont (fun _ : List (X × Y) => q) k = fun _ => q := fun k => rfl
    rw [e, cg_U_const hδ0 hδ1] at h
    have : 0 < 1 - δ := by linarith
    nlinarith
  · rintro ⟨hC, hN⟩
    exact (cg_nash_repetition_spe hδ0 hδ1 hM hC hN).1

/-- The trigger-strategy profile (MS p. 961): play `q₀` as long as every past outcome was `q₀`,
otherwise play the punishment `q^N` forever. -/
noncomputable def oligarchy_trigger (q0 qN : X × Y) : CGProfile X Y := fun h =>
  @ite _ (∀ p ∈ h, p = q0) (Classical.propDecidable _) q0 qN

/-- Along any on-path history the trigger profile keeps playing `q₀`. -/
theorem oligarchy_trigger_path (q0 qN : X × Y) (h : List (X × Y)) (hon : ∀ p ∈ h, p = q0) :
    cg_path (cg_cont (oligarchy_trigger q0 qN) h) = fun _ => q0 := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [cg_path_spec]
    simp only [cg_cont, oligarchy_trigger]
    rw [ite_eq_left]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hon p hp
    · simp only [cg_prefix, List.mem_map, List.mem_range] at hp
      obtain ⟨s, hs, rfl⟩ := hp
      exact ih s hs

/-- On-path value of the trigger profile: `r(q₀)`. -/
theorem oligarchy_trigger_U_on {δ : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (q0 qN : X × Y) (h : List (X × Y)) (hon : ∀ p ∈ h, p = q0) :
    cg_U δ r (cg_cont (oligarchy_trigger q0 qN) h) = r q0.1 q0.2 := by
  unfold cg_U
  rw [oligarchy_trigger_path q0 qN h hon, cg_pathValue_const hδ0 hδ1]

/-- Off the path the trigger profile is the constant punishment. -/
theorem oligarchy_trigger_off (q0 qN : X × Y) (h : List (X × Y)) (hoff : ¬ ∀ p ∈ h, p = q0) :
    cg_cont (oligarchy_trigger q0 qN) h = fun _ => qN := by
  funext k
  simp only [cg_cont, oligarchy_trigger]
  rw [ite_eq_right]
  intro hall
  exact hoff (fun p hp => hall p (List.mem_append_left _ hp))

/-- Trigger strategies (MS pp. 961–962): with `q₀, q^N` competitive and `q^N` a static best
response (so reverting to it forever is an SPE), the trigger profile is an SPE iff no one-shot
deviation `η ≠ q₀.2` followed by punishment pays:
`(1 − δ) r(q₀.1, η) + δ r(q^N) ≤ r(q₀)`. -/
theorem oligarchy_trigger_spe_iff {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {q0 qN : X × Y} (hq0 : q0 ∈ C) (hqN : qN ∈ C)
    (hN : ∀ y, r qN.1 y ≤ r qN.1 qN.2) :
    cg_IsSPE δ r C (oligarchy_trigger q0 qN) ↔
      ∀ η, η ≠ q0.2 → (1 - δ) * r q0.1 η + δ * r qN.1 qN.2 ≤ r q0.1 q0.2 := by
  have hroot : oligarchy_trigger q0 qN [] = q0 := by
    simp [oligarchy_trigger]
  have hdev : ∀ (h : List (X × Y)) (η : Y), η ≠ q0.2 →
      ¬ ∀ p ∈ h ++ [(q0.1, η)], p = q0 := by
    intro h η hη hall
    have := hall (q0.1, η) (List.mem_append_right _ (List.mem_singleton_self _))
    exact hη (by rw [← this])
  rw [cg_isSPE_iff_oneShot hδ0 hδ1 hM]
  constructor
  · intro hO η hη
    have h := (hO []).2 η
    rw [cg_cont_nil, hroot] at h
    have e := oligarchy_trigger_off q0 qN [(q0.1, η)] (by simpa using hdev [] η hη)
    rw [e, cg_U_const hδ0 hδ1] at h
    have e2 := oligarchy_trigger_U_on (r := r) hδ0 hδ1 q0 qN [] (by simp)
    rw [cg_cont_nil] at e2
    rw [e2] at h
    exact h
  · intro hcond h
    by_cases hon : ∀ p ∈ h, p = q0
    · have h0 : cg_cont (oligarchy_trigger q0 qN) h [] = q0 := by
        have hon' : ∀ p ∈ h ++ [], p = q0 := by simpa using hon
        simp only [cg_cont, oligarchy_trigger]
        exact ite_eq_left hon'
      refine ⟨by rw [h0]; exact hq0, fun η => ?_⟩
      rw [h0, cg_cont_cont, oligarchy_trigger_U_on hδ0 hδ1 q0 qN h hon]
      by_cases hη : η = q0.2
      · have hon' : ∀ p ∈ h ++ [(q0.1, η)], p = q0 := by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hon p hp
          · rw [List.mem_singleton.1 hp, hη]
        rw [oligarchy_trigger_U_on hδ0 hδ1 q0 qN _ hon', hη]
        linarith
      · rw [oligarchy_trigger_off q0 qN _ (hdev h η hη), cg_U_const hδ0 hδ1]
        exact hcond η hη
    · rw [oligarchy_trigger_off q0 qN h hon]
      exact ((oligarchy_const_spe_iff hδ0 hδ1 hM qN).2 ⟨hqN, hN⟩).root hδ0 hδ1 hM

end Trigger

section Holdup

/-- The holdup game (MS p. 960): private action `x` = the tax entrepreneurs expect when they
invest (capital `k̂(x)`), government action `y` = the tax set afterwards, both in `[0, τ̄]`; the
elite's revenue is `K y (1 − x)^γ` (`γ = α/(1 − α)`, zero wages, `K > 0` collects
`φβ^γA^mθ^mL̄/α`). -/
noncomputable def oligarchy_holdupR (K γ τbar : ℝ) (x y : ↥(Icc (0 : ℝ) τbar)) : ℝ :=
  K * (y : ℝ) * (1 - (x : ℝ)) ^ γ

/-- Competitive pairs of the holdup game: investment anticipates the tax correctly. -/
def oligarchy_holdupC (τbar : ℝ) : Set (↥(Icc (0 : ℝ) τbar) × ↥(Icc (0 : ℝ) τbar)) :=
  {p | (p.1 : ℝ) = p.2}

/-- The holdup payoff is bounded by `K`. -/
theorem oligarchy_holdupR_abs {K γ τbar : ℝ} (hK : 0 < K) (hγ : 0 ≤ γ) (hτ : τbar ≤ 1)
    (x y : ↥(Icc (0 : ℝ) τbar)) : |oligarchy_holdupR K γ τbar x y| ≤ K := by
  unfold oligarchy_holdupR
  have hx := x.2; have hy := y.2
  have h1 : 0 ≤ (1 - (x : ℝ)) ^ γ := Real.rpow_nonneg (by linarith [hx.2]) _
  have h2 : (1 - (x : ℝ)) ^ γ ≤ 1 := Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hγ
  rw [abs_of_nonneg (by have := hy.1; positivity)]
  have : (y : ℝ) * (1 - (x : ℝ)) ^ γ ≤ 1 := by
    calc (y : ℝ) * (1 - (x : ℝ)) ^ γ ≤ 1 * 1 :=
          mul_le_mul (hy.2.trans hτ) h2 h1 zero_le_one
      _ = 1 := by ring
  nlinarith

/-- Acemoglu, Proposition 22.8, MS p. 960: with holdup the unique Markov (history-independent)
SPE has `τ^m = τ^HP = τ̄`: a constant profile `q` is an SPE iff `q = (τ̄, τ̄)`. -/
theorem proposition_22_8 {K γ τbar δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (q : ↥(Icc (0 : ℝ) τbar) × ↥(Icc (0 : ℝ) τbar)) :
    cg_IsSPE δ (oligarchy_holdupR K γ τbar) (oligarchy_holdupC τbar) (fun _ => q) ↔
      (q.1 : ℝ) = τbar ∧ (q.2 : ℝ) = τbar := by
  rw [oligarchy_const_spe_iff hδ0 hδ1 (oligarchy_holdupR_abs hK hγ.le hτ1)]
  set top : ↥(Icc (0 : ℝ) τbar) := ⟨τbar, hτ0.le, le_rfl⟩
  constructor
  · rintro ⟨hC, hN⟩
    have hC' : (q.1 : ℝ) = q.2 := hC
    have h := hN top
    unfold oligarchy_holdupR at h
    have htop : (top : ℝ) = τbar := rfl
    rw [htop] at h
    by_cases hx : (q.1 : ℝ) < 1
    · have hp : 0 < (1 - (q.1 : ℝ)) ^ γ := Real.rpow_pos_of_pos (by linarith) _
      have : τbar ≤ q.2 := by
        have h' : (K * (1 - (q.1 : ℝ)) ^ γ) * τbar ≤ (K * (1 - (q.1 : ℝ)) ^ γ) * q.2 := by
          linarith [h]
        exact le_of_mul_le_mul_left h' (mul_pos hK hp)
      have h2 := q.2.2.2
      constructor <;> linarith
    · have h1 := q.1.2.2
      constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨show (q.1 : ℝ) = q.2 by rw [h1, h2], fun y => ?_⟩
    unfold oligarchy_holdupR
    rw [h2]
    have hy := y.2.2
    have h0 : 0 ≤ (1 - (q.1 : ℝ)) ^ γ := Real.rpow_nonneg (by linarith [q.1.2.2]) _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK.le) h0
    linarith

/-- Acemoglu, (22.31)–(22.32), MS p. 961: the trigger profile's discounted transfers (22.31)
exceed the best one-period deviation (22.32) iff `β ≥ α`. -/
theorem equation_22_31_22_32 {α β φ Am θm Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hφ : 0 < φ) (hAm : 0 < Am) (hθm : 0 < θm) (hL : 0 < Lbar) :
    φ * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am * θm * Lbar ≤
        φ / (1 - β) * (1 - α) * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am *
          θm * Lbar ↔ α ≤ β := by
  set P := φ * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am * θm * Lbar with hP
  have hP0 : 0 < P := by
    have := Real.rpow_pos_of_pos hα0 (-(1 - 2 * α) / (1 - α))
    have := Real.rpow_pos_of_pos hβ0 (α / (1 - α))
    positivity
  have e : φ / (1 - β) * (1 - α) * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am *
      θm * Lbar = (1 - α) / (1 - β) * P := by rw [hP]; ring
  have hb : 0 < 1 - β := by linarith
  rw [e]
  constructor
  · intro h
    have h2 : 1 * P ≤ (1 - α) / (1 - β) * P := by linarith
    have h3 := le_of_mul_le_mul_right h2 hP0
    rw [le_div_iff₀ hb] at h3
    linarith
  · intro h
    have h3 : 1 ≤ (1 - α) / (1 - β) := by rw [le_div_iff₀ hb]; linarith
    nlinarith

/-- The maximal Laffer revenue: `τ(1 − τ)^{α/(1−α)} ≤ (1 − α)α^{α/(1−α)}` on `[0, 1]`. -/
theorem oligarchy_laffer_le {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    τ * (1 - τ) ^ (α / (1 - α)) ≤ (1 - α) * α ^ (α / (1 - α)) := by
  have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
  by_cases h : τ = 1 - α
  · rw [h, show 1 - (1 - α) = α by ring]
  · have := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hτ (by rw [hm]; exact h)
    rw [hm, show 1 - (1 - α) = α by ring] at this
    exact this.le

/-- Acemoglu, Proposition 22.9 and Exercise 22.11(1), MS p. 961 (corrected hypothesis: the
derivation, with zero wages and (22.31)–(22.32), is the case where Condition 22.1 *fails*; the
statement says it holds). With `τ̄ = 1`, the trigger profile "tax `1 − α` while the history is
`(1 − α, 1 − α)` only, else tax `1` (and entrepreneurs invest nothing) forever" is an SPE iff
`β ≥ α`, and its path taxes `1 − α` at every date. -/
theorem proposition_22_9 {α β K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hK : 0 < K) :
    let a : ↥(Icc (0 : ℝ) 1) := ⟨1 - α, by constructor <;> linarith⟩
    let one : ↥(Icc (0 : ℝ) 1) := ⟨1, zero_le_one, le_rfl⟩
    (cg_IsSPE β (oligarchy_holdupR K (α / (1 - α)) 1) (oligarchy_holdupC 1)
        (oligarchy_trigger (a, a) (one, one)) ↔ α ≤ β) ∧
      cg_path (oligarchy_trigger (a, a) (one, one)) = fun _ => (a, a) := by
  intro a one
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  refine ⟨?_, by simpa [cg_cont_nil] using oligarchy_trigger_path (a, a) (one, one) [] (by simp)⟩
  have hM := oligarchy_holdupR_abs hK hγ.le le_rfl
  have hr0 : ∀ y, oligarchy_holdupR K (α / (1 - α)) 1 one y = 0 := by
    intro y
    simp [oligarchy_holdupR, one, Real.zero_rpow hγ.ne']
  rw [oligarchy_trigger_spe_iff hβ0 hβ1 hM (show (a, a) ∈ oligarchy_holdupC 1 from rfl)
    (show (one, one) ∈ oligarchy_holdupC 1 from rfl) (fun y => by rw [hr0, hr0])]
  have hra : ∀ η : ↥(Icc (0 : ℝ) 1), oligarchy_holdupR K (α / (1 - α)) 1 a η =
      K * η * α ^ (α / (1 - α)) := by
    intro η; simp [oligarchy_holdupR, a]
  have hp : 0 < α ^ (α / (1 - α)) := Real.rpow_pos_of_pos hα0 _
  simp only [hra, hr0, mul_zero, add_zero]
  constructor
  · intro h
    have h1 := h one (fun h' => by
      have := congrArg Subtype.val h'
      simp [one, a] at this
      linarith)
    simp only [one] at h1
    have : (1 - β) * (K * α ^ (α / (1 - α))) ≤ (1 - α) * (K * α ^ (α / (1 - α))) := by
      nlinarith
    have := le_of_mul_le_mul_right this (mul_pos hK hp)
    linarith
  · intro h η _
    have hη := η.2.2
    simp only [a]
    have h1 : (1 - β) * (η : ℝ) ≤ 1 - α := by nlinarith [η.2.1]
    have := mul_le_mul_of_nonneg_right h1 (mul_pos hK hp).le
    nlinarith

/-- Acemoglu, MS pp. 960–961: with `τ̄ = 1` the holdup MPE gives the elite nothing (the middle
class stop investing), while the trigger SPE of Proposition 22.9 gives `K(1 − α)α^{α/(1−α)} > 0`
per period (and the middle class invest): the MPE is Pareto inefficient. -/
theorem proposition_22_9_improves {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 < K) :
    oligarchy_holdupR K (α / (1 - α)) 1 ⟨1, zero_le_one, le_rfl⟩ ⟨1, zero_le_one, le_rfl⟩ = 0 ∧
      0 < oligarchy_holdupR K (α / (1 - α)) 1 ⟨1 - α, by constructor <;> linarith⟩
        ⟨1 - α, by constructor <;> linarith⟩ := by
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  constructor
  · simp [oligarchy_holdupR, Real.zero_rpow hγ.ne']
  · simp only [oligarchy_holdupR, sub_sub_cancel]
    have := Real.rpow_pos_of_pos hα0 (α / (1 - α))
    have : 0 < 1 - α := by linarith
    positivity

/-- Acemoglu, Exercise 22.11(2), MS p. 1015 (`τ̄ < 1`): the MPE value `Kτ̄(1 − τ̄)^γ`
(Proposition 22.8) is the worst SPE value. -/
theorem exercise_22_11_worst {K γ τbar δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : CGProfile ↥(Icc (0 : ℝ) τbar) ↥(Icc (0 : ℝ) τbar))
    (hσ : cg_IsSPE δ (oligarchy_holdupR K γ τbar) (oligarchy_holdupC τbar) σ) :
    K * τbar * (1 - τbar) ^ γ ≤ cg_U δ (oligarchy_holdupR K γ τbar) σ := by
  have hM := oligarchy_holdupR_abs hK hγ.le hτ1
  refine cg_V_lower hδ0 hδ1 hM (fun x y hxy => ⟨⟨τbar, hτ0.le, le_rfl⟩, ?_⟩) _ ⟨σ, hσ, rfl⟩
  unfold oligarchy_holdupR
  have hx := x.2
  have : (1 - τbar) ^ γ ≤ (1 - (x : ℝ)) ^ γ :=
    Real.rpow_le_rpow (by linarith) (by linarith [hx.2]) hγ.le
  exact mul_le_mul_of_nonneg_left this (mul_pos hK hτ0).le

/-- Acemoglu, Exercise 22.11(2), MS p. 1015: stationary SPE with `τ̄ < 1`. A constant tax path
`τ₀ ∈ [0, τ̄]` is the outcome of some SPE iff
`(1 − δ)Kτ̄(1 − τ₀)^γ + δKτ̄(1 − τ̄)^γ ≤ Kτ₀(1 − τ₀)^γ` (deviate to `τ̄` once, then the worst
SPE, which is the MPE); the trigger profile with Nash reversion to `(τ̄, τ̄)` then supports it. -/
theorem exercise_22_11_stationary {K γ τbar δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (t0 : ↥(Icc (0 : ℝ) τbar)) :
    (∃ σ, cg_IsSPE δ (oligarchy_holdupR K γ τbar) (oligarchy_holdupC τbar) σ ∧
        cg_path σ = fun _ => (t0, t0)) ↔
      (1 - δ) * (K * τbar * (1 - (t0 : ℝ)) ^ γ) + δ * (K * τbar * (1 - τbar) ^ γ) ≤
        K * t0 * (1 - (t0 : ℝ)) ^ γ := by
  have hM := oligarchy_holdupR_abs hK hγ.le hτ1
  set top : ↥(Icc (0 : ℝ) τbar) := ⟨τbar, hτ0.le, le_rfl⟩
  constructor
  · rintro ⟨σ, hσ, hpath⟩
    have h0 : σ [] = (t0, t0) := by
      have := congrFun hpath 0
      simpa [cg_path] using this
    have hroot := (hσ.root hδ0 hδ1 hM).2 top
    have hU : cg_U δ (oligarchy_holdupR K γ τbar) σ = oligarchy_holdupR K γ τbar t0 t0 := by
      unfold cg_U; rw [hpath, cg_pathValue_const hδ0 hδ1]
    have hw := exercise_22_11_worst hK hγ hτ0 hτ1 hδ0 hδ1 _
      (hσ.cont hδ0 hδ1 hM [((σ []).1, top)])
    rw [hU, h0] at hroot
    rw [h0] at hw
    simp only [oligarchy_holdupR] at hroot ⊢
    have := mul_le_mul_of_nonneg_left hw hδ0
    linarith
  · intro h
    refine ⟨oligarchy_trigger (t0, t0) (top, top), ?_,
      by simpa [cg_cont_nil] using oligarchy_trigger_path (t0, t0) (top, top) [] (by simp)⟩
    have hN : ∀ y, oligarchy_holdupR K γ τbar top y ≤ oligarchy_holdupR K γ τbar top top := by
      intro y
      unfold oligarchy_holdupR
      have hy := y.2.2
      have h0 : 0 ≤ (1 - τbar) ^ γ := Real.rpow_nonneg (by linarith) _
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK.le) h0
      simpa [top] using this
    rw [oligarchy_trigger_spe_iff hδ0 hδ1 hM (show (t0, t0) ∈ oligarchy_holdupC τbar from rfl)
      (show (top, top) ∈ oligarchy_holdupC τbar from rfl) hN]
    intro η _
    unfold oligarchy_holdupR
    have hη := η.2.2
    have h0 : 0 ≤ (1 - (t0 : ℝ)) ^ γ := Real.rpow_nonneg (by linarith [t0.2.2]) _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη hK.le) h0) (by linarith : (0 : ℝ) ≤ 1 - δ)
    simp only [top] at h ⊢
    nlinarith

/-- Acemoglu, Exercise 22.11(2), MS p. 1015: no SPE of the holdup game gives the elite more
than the revenue-maximising `K(1 − α)α^{α/(1−α)}`, so whenever `1 − α ≤ τ̄` and the stationary
condition holds at `τ₀ = 1 − α`, the trigger profile at `1 − α` is the best SPE. -/
theorem exercise_22_11_best {α K τbar δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 < K)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : CGProfile ↥(Icc (0 : ℝ) τbar) ↥(Icc (0 : ℝ) τbar))
    (hσ : cg_IsSPE δ (oligarchy_holdupR K (α / (1 - α)) τbar) (oligarchy_holdupC τbar) σ) :
    cg_U δ (oligarchy_holdupR K (α / (1 - α)) τbar) σ ≤ K * ((1 - α) * α ^ (α / (1 - α))) := by
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hM := oligarchy_holdupR_abs hK hγ.le hτ1
  have := cg_V_subset_Icc hδ0 hδ1 hM (a := 0) (b := K * ((1 - α) * α ^ (α / (1 - α))))
    (fun p hp => by
      have hp' : (p.1 : ℝ) = p.2 := hp
      unfold oligarchy_holdupR
      rw [hp']
      have hx := p.2.2
      have h0 : 0 ≤ (1 - (p.2 : ℝ)) ^ (α / (1 - α)) := Real.rpow_nonneg (by linarith [hx.2]) _
      refine ⟨by have := hx.1; positivity, ?_⟩
      have := oligarchy_laffer_le hα0 hα1 ⟨hx.1, hx.2.trans hτ1⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hK.le) ⟨σ, hσ, rfl⟩
  exact this.2

end Holdup

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The baseline model of distributional conflict and growth (Acemoglu, §§22.2.1–22.2.3)

Acemoglu, *Introduction to Modern Economic Growth*, §§22.2.1–22.2.3, MS pp. 938–949, and
Exercise 22.1 (MS p. 1014). Risk-neutral agents, a neoclassical per-worker technology `f` with
derivative `f'`, one-period tax commitment, full employment ((22.6)); quantities per worker.

Assumptions on `f` (`taxGrowth_Neoclassical`): `f` continuous on `[0, ∞)`, `f(0) = 0`,
differentiable on `(0, ∞)` with `f' > 0` strictly decreasing and continuous, and the Inada
limits `f' → ∞` at `0⁺`, `f' → 0` at `∞`. Instance: `f(k) = 2√k` (`taxGrowth_sqrt_neoclassical`).

* `f'` maps `(0, ∞)` onto `(0, ∞)` (`taxGrowth_fp_surj`); (22.11) defines
  `k̂(τ) = (f')⁻¹((β⁻¹ + δ − 1)/(1 − τ))` for `τ < 1` (`taxGrowth_khat`, `equation_22_11`), and
  `k* = k̂(0)` solves (22.4) (`equation_22_4`).
* (22.10): `k > 0` satisfies the Euler equation iff `k = k̂(τ)` (`equation_22_10`), and `k̂(τ)` is
  the unique maximiser over `k ≥ 0` of the per-period investment problem
  `β((1 − τ)f(k) + (1 − δ)k) − k` (`taxGrowth_khat_max`).
* (22.9): with linear utility the entrepreneur's lifetime payoff splits into the initial term
  and one investment problem per date (`equation_22_9`).
* Proposition 22.1: for every tax sequence with `τ(s) < 1` the unique economic equilibrium is
  `k(s) = k̂(τ(s))` (`proposition_22_1`), with wage `ŵ(τ(s))` of (22.13).
* (22.12): `k̂' = f'(k̂)/((1 − τ)f''(k̂)) < 0` (`equation_22_12`); `k̂` is strictly decreasing and
  continuous (`taxGrowth_khat_strictAnti`, `taxGrowth_khat_continuousAt`), tends to `0` as
  `τ → 1` (`taxGrowth_khat_tendsto`).
* (22.14)–(22.16), Exercise 22.1: the revenue `R(τ) = τf(k̂(τ))` vanishes at `0`, is positive on
  `(0, 1)`, tends to `0` at `1` and has a global maximiser `τ̂ ∈ (0, 1)` on `[0, 1)`
  (`exercise_22_1`); at it the first-order condition (22.16) holds (`equation_22_16`).
* Proposition 22.2: `k̂(τ̂) < k*` and `ŵ(τ̂) < w*` (`proposition_22_2`); the elite's SPE prescribe a
  revenue maximiser after every history, and with a unique maximiser the unique SPE is the
  constant (Markov) tax `τ̂` (`proposition_22_2_spe`). Uniqueness of the equilibrium as printed
  needs a unique global maximiser of `R` (which (22.16) does not give; it holds in the
  Cobb–Douglas case, `proposition_22_2_cd`).
* MS p. 948: the equilibrium is not Pareto inefficient given the linear-tax instruments: a policy
  giving the elite at least their equilibrium transfer in every period must tax at a revenue
  maximiser and give nothing to workers and the middle class (`taxGrowth_not_pareto`,
  `taxGrowth_not_pareto_seq`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter Topology

section Technology

/-- The book's Assumptions 1–2 on the per-worker technology, as used in §22.2. -/
def taxGrowth_Neoclassical (f fp : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ f 0 = 0 ∧ (∀ k, 0 < k → HasDerivAt f (fp k) k) ∧
    (∀ k, 0 < k → 0 < fp k) ∧ StrictAntiOn fp (Ioi 0) ∧ ContinuousOn fp (Ioi 0) ∧
    Tendsto fp (𝓝[>] 0) atTop ∧ Tendsto fp atTop (𝓝 0)

/-- Inada and continuity: `f'` maps `(0, ∞)` onto `(0, ∞)`. -/
theorem taxGrowth_fp_surj {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {y : ℝ}
    (hy : 0 < y) : ∃ k, 0 < k ∧ fp k = y := by
  obtain ⟨-, -, -, -, hanti, hcont, h0, hinf⟩ := hF
  obtain ⟨a, ha1, ha0⟩ := ((h0.eventually (eventually_gt_atTop y)).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb1, hb2⟩ := ((hinf.eventually (gt_mem_nhds hy)).and
    (eventually_gt_atTop a)).exists
  have ha0' : (0 : ℝ) < a := ha0
  have hab : a ≤ b := hb2.le
  have hsub := intermediate_value_Icc' hab (hcont.mono (fun x hx => lt_of_lt_of_le ha0' hx.1))
  obtain ⟨k, hk, hfk⟩ := hsub ⟨hb1.le, ha1.le⟩
  exact ⟨k, lt_of_lt_of_le ha0' hk.1, hfk⟩

/-- `f'` is injective on `(0, ∞)`. -/
theorem taxGrowth_fp_inj {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {k k' : ℝ}
    (hk : 0 < k) (hk' : 0 < k') (h : fp k = fp k') : k = k' :=
  hF.2.2.2.2.1.injOn hk hk' h

/-- The user cost `β⁻¹ + δ − 1 > 0`. -/
theorem taxGrowth_cost_pos {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    0 < β⁻¹ + δ - 1 := by
  have : 1 < β⁻¹ := one_lt_inv₀ hβ0 |>.2 hβ1
  linarith

/-- Acemoglu, (22.11), MS p. 945: `k̂(τ) = (f')⁻¹((β⁻¹ + δ − 1)/(1 − τ))`. -/
noncomputable def taxGrowth_khat (fp : ℝ → ℝ) (β δ τ : ℝ) : ℝ :=
  Function.invFunOn fp (Ioi 0) ((β⁻¹ + δ - 1) / (1 - τ))

/-- Acemoglu, (22.11), MS p. 945: for `τ < 1`, `k̂(τ) > 0` and `f'(k̂(τ)) = (β⁻¹ + δ − 1)/(1 − τ)`;
it is the only such `k > 0`. -/
theorem equation_22_11 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) :
    0 < taxGrowth_khat fp β δ τ ∧ fp (taxGrowth_khat fp β δ τ) = (β⁻¹ + δ - 1) / (1 - τ) ∧
      ∀ k, 0 < k → fp k = (β⁻¹ + δ - 1) / (1 - τ) → k = taxGrowth_khat fp β δ τ := by
  have hy : 0 < (β⁻¹ + δ - 1) / (1 - τ) :=
    div_pos (taxGrowth_cost_pos hβ0 hβ1 hδ) (by linarith)
  have hex := taxGrowth_fp_surj hF hy
  have hex' : ∃ k ∈ Ioi (0 : ℝ), fp k = (β⁻¹ + δ - 1) / (1 - τ) := by
    obtain ⟨k, hk, h⟩ := hex; exact ⟨k, hk, h⟩
  have hmem : 0 < taxGrowth_khat fp β δ τ := Function.invFunOn_mem hex'
  have heq : fp (taxGrowth_khat fp β δ τ) = (β⁻¹ + δ - 1) / (1 - τ) :=
    Function.invFunOn_eq hex'
  exact ⟨hmem, heq, fun k hk h => taxGrowth_fp_inj hF hk hmem (h.trans heq.symm)⟩

/-- Acemoglu, (22.4), MS p. 940: `k* = k̂(0)` satisfies `f'(k*) = β⁻¹ + δ − 1`. -/
theorem equation_22_4 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    0 < taxGrowth_khat fp β δ 0 ∧ fp (taxGrowth_khat fp β δ 0) = β⁻¹ + δ - 1 := by
  have h := equation_22_11 hF hβ0 hβ1 hδ zero_lt_one
  simpa using And.intro h.1 h.2.1

/-- Acemoglu, (22.10), MS p. 944: for `k > 0` and `τ < 1`, the Euler equation
`β((1 − τ)f'(k) + 1 − δ) = 1` holds iff `k = k̂(τ)`. -/
theorem equation_22_10 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ k : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) (hk : 0 < k) :
    β * ((1 - τ) * fp k + (1 - δ)) = 1 ↔ k = taxGrowth_khat fp β δ τ := by
  have h := equation_22_11 hF hβ0 hβ1 hδ hτ
  have h1 : (1 - τ) ≠ 0 := by linarith
  constructor
  · intro he
    apply h.2.2 k hk
    field_simp
    have : β * (1 - τ) * fp k = 1 - β * (1 - δ) := by linarith
    field_simp at this ⊢
    nlinarith
  · rintro rfl
    rw [h.2.1]
    field_simp
    ring

/-- The instance `f(k) = 2√k`, `f'(k) = 1/√k` satisfies the assumptions. -/
theorem taxGrowth_sqrt_neoclassical :
    taxGrowth_Neoclassical (fun k => 2 * √k) (fun k => 1 / √k) := by
  refine ⟨(continuous_const.mul Real.continuous_sqrt).continuousOn, by simp, fun k hk => ?_,
    fun k hk => by have := Real.sqrt_pos.2 hk; positivity, ?_, ?_, ?_, ?_⟩
  · have := (Real.hasDerivAt_sqrt hk.ne').const_mul 2
    convert this using 1
    have := Real.sqrt_pos.2 hk
    field_simp
  · intro x hx y hy hxy
    have h1 := Real.sqrt_pos.2 (show (0 : ℝ) < x from hx)
    exact one_div_lt_one_div_of_lt h1 (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)
  · intro x hx
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.2 (show (0 : ℝ) < x from hx)).ne').continuousWithinAt
  · have h : Tendsto (fun k : ℝ => √k) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · exact eventually_nhdsWithin_of_forall (fun x hx => Real.sqrt_pos.2 hx)
    have := tendsto_inv_nhdsGT_zero.comp h
    simp only [one_div]
    exact this
  · have := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simp only [one_div]
    exact this

end Technology

section Investment

/-- The entrepreneur's per-period investment problem (MS p. 944): choosing next period's
capital-labour ratio `k` at unit cost, with `β((1 − τ)f(k) + (1 − δ)k)` returned next period. -/
noncomputable def taxGrowth_invest (f : ℝ → ℝ) (β δ τ k : ℝ) : ℝ :=
  β * ((1 - τ) * f k + (1 - δ) * k) - k

/-- `f` is continuous on `[0, ∞)` and differentiable on `(0, ∞)`. -/
theorem taxGrowth_invest_continuousOn {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    (β δ τ : ℝ) : ContinuousOn (taxGrowth_invest f β δ τ) (Ici 0) := by
  unfold taxGrowth_invest
  exact ((continuousOn_const.mul ((continuousOn_const.mul hF.1).add
    (continuousOn_const.mul continuousOn_id))).sub continuousOn_id)

theorem taxGrowth_invest_hasDerivAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    {β δ τ k : ℝ} (hk : 0 < k) :
    HasDerivAt (taxGrowth_invest f β δ τ) (β * ((1 - τ) * fp k + (1 - δ)) - 1) k := by
  have h := (((hF.2.2.1 k hk).const_mul (1 - τ)).add
    ((hasDerivAt_id k).const_mul (1 - δ))).const_mul β |>.sub (hasDerivAt_id k)
  convert h using 1
  · funext y; simp [taxGrowth_invest]
  · ring

/-- Acemoglu, (22.10), MS p. 944: for `τ < 1`, `k̂(τ)` is the unique maximiser over `k ≥ 0` of
the investment problem `β((1 − τ)f(k) + (1 − δ)k) − k`. -/
theorem taxGrowth_khat_max {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ k : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) (hk : 0 ≤ k)
    (hne : k ≠ taxGrowth_khat fp β δ τ) :
    taxGrowth_invest f β δ τ k < taxGrowth_invest f β δ τ (taxGrowth_khat fp β δ τ) := by
  obtain ⟨hk0, hfk, -⟩ := equation_22_11 hF hβ0 hβ1 hδ hτ
  set kh := taxGrowth_khat fp β δ τ
  have h1τ : 0 < 1 - τ := by linarith
  have hzero : β * ((1 - τ) * fp kh + (1 - δ)) - 1 = 0 := by
    rw [hfk]; field_simp; ring
  have hanti := hF.2.2.2.2.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (taxGrowth_invest f β δ τ) (Icc 0 kh) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((taxGrowth_invest_continuousOn hF β δ τ).mono (fun x hx => hx.1))
      intro x hx
      rw [interior_Icc] at hx
      rw [(taxGrowth_invest_hasDerivAt hF (β := β) (δ := δ) (τ := τ) hx.1).deriv]
      have : fp kh < fp x := hanti hx.1 hk0 hx.2
      nlinarith [mul_lt_mul_of_pos_left this h1τ]
    exact hmono ⟨hk, hlt.le⟩ ⟨hk0.le, le_rfl⟩ hlt
  · have hmono : StrictAntiOn (taxGrowth_invest f β δ τ) (Ici kh) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        ((taxGrowth_invest_continuousOn hF β δ τ).mono (fun x hx => le_trans hk0.le hx))
      intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans hk0 hx
      rw [(taxGrowth_invest_hasDerivAt hF (β := β) (δ := δ) (τ := τ) hx0).deriv]
      have : fp x < fp kh := hanti hk0 hx0 hx
      nlinarith [mul_lt_mul_of_pos_left this h1τ]
    exact hmono (show kh ∈ Ici kh from le_refl kh) (show k ∈ Ici kh from hgt.le) hgt

/-- Acemoglu, (22.9), MS p. 943: with linear utility the lifetime payoff
`∑ β^s (P_s − K_{s+1} + Q_s)` (with `P_s = (1 − τ_s)f(K_s) + (1 − δ)K_s` and `Q_s` the wage bill
and transfers) regroups as the initial term plus one investment problem per date,
`P_0 + ∑ β^s(βP_{s+1} − K_{s+1}) + ∑ β^s Q_s`. -/
theorem equation_22_9 {β : ℝ} (P K Q : ℕ → ℝ) (hP : Summable fun s => β ^ s * P s)
    (hK : Summable fun s => β ^ s * K (s + 1)) (hQ : Summable fun s => β ^ s * Q s) :
    ∑' s, β ^ s * (P s - K (s + 1) + Q s) =
      P 0 + ∑' s, β ^ s * (β * P (s + 1) - K (s + 1)) + ∑' s, β ^ s * Q s := by
  have hP1 : Summable fun s => β ^ s * (β * P (s + 1)) := by
    have := (summable_nat_add_iff 1).2 hP
    refine this.congr (fun s => ?_)
    ring
  have e1 : ∑' s, β ^ s * P s = P 0 + ∑' s, β ^ s * (β * P (s + 1)) := by
    rw [hP.tsum_eq_zero_add]
    congr 1
    · simp
    · congr 1; funext s; ring
  have e2 : (fun s => β ^ s * (P s - K (s + 1) + Q s)) =
      fun s => (β ^ s * P s - β ^ s * K (s + 1)) + β ^ s * Q s := by funext s; ring
  have e3 : (fun s => β ^ s * (β * P (s + 1) - K (s + 1))) =
      fun s => β ^ s * (β * P (s + 1)) - β ^ s * K (s + 1) := by funext s; ring
  rw [e2, e3, (hP.sub hK).tsum_add hQ, hP.tsum_sub hK, hP1.tsum_sub hK, e1]
  ring

/-- An economic equilibrium given a tax sequence (MS p. 943): at every date the capital-labour
ratio solves that date's investment problem. -/
def taxGrowth_IsEcoEqm (f : ℝ → ℝ) (β δ : ℝ) (τ k : ℕ → ℝ) : Prop :=
  ∀ s, 0 ≤ k s ∧ ∀ k', 0 ≤ k' → taxGrowth_invest f β δ (τ s) k' ≤ taxGrowth_invest f β δ (τ s) (k s)

/-- Acemoglu, Proposition 22.1, MS p. 945 (with the needed `τ(s) < 1`): for every tax sequence
the unique economic equilibrium is `k(s) = k̂(τ(s))` at every date. -/
theorem proposition_22_1 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (τ k : ℕ → ℝ) (hτ : ∀ s, τ s < 1) :
    taxGrowth_IsEcoEqm f β δ τ k ↔ k = fun s => taxGrowth_khat fp β δ (τ s) := by
  constructor
  · intro h
    funext s
    by_contra hne
    have := h s
    have hlt := taxGrowth_khat_max hF hβ0 hβ1 hδ (hτ s) this.1 hne
    have hle := this.2 _ (equation_22_11 hF hβ0 hβ1 hδ (hτ s)).1.le
    linarith
  · rintro rfl s
    refine ⟨(equation_22_11 hF hβ0 hβ1 hδ (hτ s)).1.le, fun k' hk' => ?_⟩
    by_cases h : k' = taxGrowth_khat fp β δ (τ s)
    · rw [h]
    · exact (taxGrowth_khat_max hF hβ0 hβ1 hδ (hτ s) hk' h).le

end Investment

section Khat

/-- The inverse of `f'` is strictly decreasing on `(0, ∞)` and maps it onto `(0, ∞)`. -/
theorem taxGrowth_inv_facts {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) :
    (∀ y, 0 < y → 0 < Function.invFunOn fp (Ioi 0) y ∧ fp (Function.invFunOn fp (Ioi 0) y) = y)
      ∧ StrictAntiOn (Function.invFunOn fp (Ioi 0)) (Ioi 0) ∧
      Function.invFunOn fp (Ioi 0) '' Ioi 0 = Ioi 0 := by
  have hinv : ∀ y, 0 < y → 0 < Function.invFunOn fp (Ioi 0) y ∧
      fp (Function.invFunOn fp (Ioi 0) y) = y := by
    intro y hy
    obtain ⟨k, hk, h⟩ := taxGrowth_fp_surj hF hy
    exact ⟨Function.invFunOn_mem ⟨k, hk, h⟩, Function.invFunOn_eq ⟨k, hk, h⟩⟩
  refine ⟨hinv, fun x hx y hy hxy => ?_, ?_⟩
  · by_contra h
    push Not at h
    have := hF.2.2.2.2.1.antitoneOn (hinv x hx).1 (hinv y hy).1 h
    rw [(hinv x hx).2, (hinv y hy).2] at this
    linarith
  · ext k
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hinv y hy).1
    · intro hk
      have hk' : (0 : ℝ) < k := hk
      refine ⟨fp k, hF.2.2.2.1 k hk', ?_⟩
      have h := hinv (fp k) (hF.2.2.2.1 k hk')
      exact taxGrowth_fp_inj hF h.1 hk' h.2

/-- The inverse of `f'` is continuous on `(0, ∞)`. -/
theorem taxGrowth_inv_continuousAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {y : ℝ}
    (hy : 0 < y) : ContinuousAt (Function.invFunOn fp (Ioi 0)) y := by
  obtain ⟨hinv, hanti, himg⟩ := taxGrowth_inv_facts hF
  set g := Function.invFunOn fp (Ioi 0)
  have hmono : StrictMonoOn (fun x => -g x) (Ioi 0) := fun a ha b hb hab => by
    simp only [neg_lt_neg_iff]; exact hanti ha hb hab
  have himg' : (fun x => -g x) '' Ioi 0 = Iio 0 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [mem_Iio, neg_lt_zero]
      exact (hinv x hx).1
    · intro hz
      have : -z ∈ g '' Ioi 0 := by rw [himg]; simpa using hz
      obtain ⟨x, hx, hgx⟩ := this
      exact ⟨x, hx, by simp [hgx]⟩
  have hc := hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hy)
    (by rw [himg']; exact Iio_mem_nhds (by simpa using (hinv y hy).1))
  have := hc.neg
  convert this using 1
  funext x
  simp

/-- `k̂` is strictly decreasing on `τ < 1`. -/
theorem taxGrowth_khat_strictAnti {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    StrictAntiOn (taxGrowth_khat fp β δ) (Iio 1) := by
  intro x hx y hy hxy
  have hx1 : (0 : ℝ) < 1 - x := by have : x < 1 := hx; linarith
  have hy1 : (0 : ℝ) < 1 - y := by have : y < 1 := hy; linarith
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  exact (taxGrowth_inv_facts hF).2.1 (div_pos hc hx1) (div_pos hc hy1)
    (div_lt_div_of_pos_left hc hy1 (by linarith))

/-- `k̂` is continuous at every `τ < 1`. -/
theorem taxGrowth_khat_continuousAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    {β δ τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) :
    ContinuousAt (taxGrowth_khat fp β δ) τ := by
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  have h1 : ContinuousAt (fun τ : ℝ => (β⁻¹ + δ - 1) / (1 - τ)) τ :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
  exact ContinuousAt.comp (f := fun τ : ℝ => (β⁻¹ + δ - 1) / (1 - τ))
    (taxGrowth_inv_continuousAt hF (div_pos hc (by linarith))) h1

/-- Acemoglu, (22.12), MS p. 945: if `f'` has derivative `f''(k̂) < 0` at `k̂(τ)`, then
`k̂'(τ) = f'(k̂)/((1 − τ)f''(k̂)) < 0`. -/
theorem equation_22_12 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ fpp : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1)
    (hfpp : HasDerivAt fp fpp (taxGrowth_khat fp β δ τ)) (hneg : fpp < 0) :
    HasDerivAt (taxGrowth_khat fp β δ)
      (fp (taxGrowth_khat fp β δ τ) / ((1 - τ) * fpp)) τ ∧
      fp (taxGrowth_khat fp β δ τ) / ((1 - τ) * fpp) < 0 := by
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  have h1τ : (0 : ℝ) < 1 - τ := by linarith
  set y0 := (β⁻¹ + δ - 1) / (1 - τ)
  have hy0 : 0 < y0 := div_pos hc h1τ
  obtain ⟨hinv, -, -⟩ := taxGrowth_inv_facts hF
  have hg : HasDerivAt (Function.invFunOn fp (Ioi 0)) fpp⁻¹ y0 :=
    HasDerivAt.of_local_left_inverse (taxGrowth_inv_continuousAt hF hy0) hfpp hneg.ne
      (Filter.eventually_of_mem (Ioi_mem_nhds hy0) fun y hy => (hinv y hy).2)
  have hy : HasDerivAt (fun τ : ℝ => (β⁻¹ + δ - 1) / (1 - τ))
      ((β⁻¹ + δ - 1) / (1 - τ) ^ 2) τ := by
    have := (hasDerivAt_const τ (β⁻¹ + δ - 1)).div ((hasDerivAt_id τ).const_sub 1) h1τ.ne'
    convert this using 1
    · funext x; simp
    · simp
  have hk := hg.comp τ hy
  have hfk : fp (taxGrowth_khat fp β δ τ) = y0 := (equation_22_11 hF hβ0 hβ1 hδ hτ).2.1
  refine ⟨?_, ?_⟩
  · convert hk using 1
    · rfl
    · rw [hfk]
      simp only [y0]
      field_simp
  · rw [hfk]
    exact div_neg_of_pos_of_neg hy0 (mul_neg_of_pos_of_neg h1τ hneg)

/-- `k̂(τ) → 0` as `τ → 1⁻` (MS p. 944, "there will never be 100% taxation"). -/
theorem taxGrowth_khat_tendsto {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    Tendsto (taxGrowth_khat fp β δ) (𝓝[<] 1) (𝓝 0) := by
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact eventually_nhdsWithin_of_forall fun τ hτ =>
      lt_trans ha (equation_22_11 hF hβ0 hβ1 hδ hτ).1
  · have hfa := hF.2.2.2.1 a ha
    have hlt : 1 - (β⁻¹ + δ - 1) / fp a < 1 := by
      have := div_pos hc hfa; linarith
    filter_upwards [Ioo_mem_nhdsLT hlt] with τ hτ
    have hτ1 : τ < 1 := hτ.2
    have h1τ : 0 < 1 - τ := by linarith
    obtain ⟨hk0, hfk, -⟩ := equation_22_11 hF hβ0 hβ1 hδ hτ1
    by_contra hge
    push Not at hge
    have h1 := hF.2.2.2.2.1.antitoneOn ha hk0 hge
    rw [hfk] at h1
    have h2 : 1 - τ < (β⁻¹ + δ - 1) / fp a := by linarith [hτ.1]
    rw [lt_div_iff₀ hfa] at h2
    rw [div_le_iff₀ h1τ] at h1
    nlinarith

end Khat

section Elite

/-- The competitive wage per worker `w(k) = f(k) − kf'(k)` ((22.7), (22.13)). -/
noncomputable def taxGrowth_wage (f fp : ℝ → ℝ) (k : ℝ) : ℝ := f k - k * fp k

/-- `w(k) > 0` for `k > 0`. -/
theorem taxGrowth_wage_pos {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {k : ℝ}
    (hk : 0 < k) : 0 < taxGrowth_wage f fp k := by
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f fp hk (hF.1.mono Icc_subset_Ici_self)
    (fun x hx => hF.2.2.1 x hx.1)
  have h1 : fp k < fp c := hF.2.2.2.2.1 hc.1 hk hc.2
  rw [hfc, hF.2.1, sub_zero, sub_zero, lt_div_iff₀ hk] at h1
  unfold taxGrowth_wage
  linarith

/-- `w` is strictly increasing on `(0, ∞)`. -/
theorem taxGrowth_wage_strictMono {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) :
    StrictMonoOn (taxGrowth_wage f fp) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f fp hxy
    (hF.1.mono (fun z hz => le_trans hx0.le hz.1))
    (fun z hz => hF.2.2.1 z (lt_trans hx0 hz.1))
  have h1 : fp y < fp c := hF.2.2.2.2.1 (lt_trans hx0 hc.1) hy hc.2
  have h2 : fp y < fp x := hF.2.2.2.2.1 hx hy hxy
  rw [hfc, lt_div_iff₀ (by linarith)] at h1
  unfold taxGrowth_wage
  nlinarith

/-- Output per worker is positive at positive capital. -/
theorem taxGrowth_f_pos {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {k : ℝ}
    (hk : 0 < k) : 0 < f k := by
  have := taxGrowth_wage_pos hF hk
  have := hF.2.2.2.1 k hk
  unfold taxGrowth_wage at *
  nlinarith

/-- Acemoglu, (22.14), MS p. 947: tax revenue per worker `τ f(k̂(τ))` (the elite's transfer is
this over `θ^e`). -/
noncomputable def taxGrowth_revenue (f fp : ℝ → ℝ) (β δ τ : ℝ) : ℝ :=
  τ * f (taxGrowth_khat fp β δ τ)

/-- The revenue is continuous at every `τ < 1`. -/
theorem taxGrowth_revenue_continuousAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    {β δ τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) :
    ContinuousAt (taxGrowth_revenue f fp β δ) τ := by
  have hk := (equation_22_11 hF hβ0 hβ1 hδ hτ).1
  have hf : ContinuousAt f (taxGrowth_khat fp β δ τ) := (hF.2.2.1 _ hk).continuousAt
  exact continuousAt_id.mul (hf.comp (taxGrowth_khat_continuousAt hF hβ0 hβ1 hδ hτ))

/-- Acemoglu, Exercise 22.1, MS p. 1014 (with MS pp. 944, 947). The revenue vanishes at `τ = 0`,
is positive on `(0, 1)` and tends to `0` as `τ → 1` (no investment under full taxation), so it
has a global maximiser `τ̂` on `[0, 1)`, and every such maximiser lies in `(0, 1)`. -/
theorem exercise_22_1 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    taxGrowth_revenue f fp β δ 0 = 0 ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, 0 < taxGrowth_revenue f fp β δ τ) ∧
      Tendsto (taxGrowth_revenue f fp β δ) (𝓝[<] 1) (𝓝 0) ∧
      (∃ τh ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
        taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh) ∧
      ∀ τh ∈ Ico (0 : ℝ) 1, (∀ τ ∈ Ico (0 : ℝ) 1,
        taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh) → τh ∈ Ioo (0 : ℝ) 1 := by
  set R := taxGrowth_revenue f fp β δ
  have hR0 : R 0 = 0 := by simp [R, taxGrowth_revenue]
  have hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < R τ := fun τ hτ =>
    mul_pos hτ.1 (taxGrowth_f_pos hF (equation_22_11 hF hβ0 hβ1 hδ hτ.2).1)
  have hlim : Tendsto R (𝓝[<] 1) (𝓝 0) := by
    have hk : Tendsto (taxGrowth_khat fp β δ) (𝓝[<] 1) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨taxGrowth_khat_tendsto hF hβ0 hβ1 hδ,
        eventually_nhdsWithin_of_forall fun τ hτ =>
          (equation_22_11 hF hβ0 hβ1 hδ hτ).1.le⟩
    have hf := ((hF.1 0 (Set.mem_Ici.2 le_rfl)).tendsto).comp hk
    rw [hF.2.1] at hf
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := hid.mul hf
    rw [mul_zero] at this
    exact this
  have hhalf : 0 < R (1 / 2) := hpos _ ⟨by norm_num, by norm_num⟩
  have hev : ∀ᶠ τ in 𝓝[<] (1 : ℝ), R τ < R (1 / 2) := hlim.eventually (gt_mem_nhds hhalf)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  set b := max l (1 / 2)
  have hb1 : b < 1 := max_lt (by simpa using hl) (by norm_num)
  have hcont : ContinuousOn R (Icc 0 b) := fun τ hτ =>
    (taxGrowth_revenue_continuousAt hF hβ0 hβ1 hδ (lt_of_le_of_lt hτ.2 hb1)).continuousWithinAt
  obtain ⟨τh, hτh, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, le_trans (by norm_num) (le_max_right l (1 / 2))⟩ hcont
  have hhalfmem : (1 / 2 : ℝ) ∈ Icc 0 b := ⟨by norm_num, le_max_right _ _⟩
  have hge : R (1 / 2) ≤ R τh := hmax hhalfmem
  have hglob : ∀ τ ∈ Ico (0 : ℝ) 1, R τ ≤ R τh := by
    intro τ hτ
    by_cases h : τ ≤ b
    · exact hmax ⟨hτ.1, h⟩
    · push Not at h
      have : R τ < R (1 / 2) := hsub ⟨lt_of_le_of_lt (le_max_left _ _) h, hτ.2⟩
      linarith
  have hτh0 : τh ≠ 0 := by
    intro h; rw [h, hR0] at hge; linarith
  refine ⟨hR0, hpos, hlim, ⟨τh, ⟨lt_of_le_of_ne hτh.1 (Ne.symm hτh0),
    lt_of_le_of_lt hτh.2 hb1⟩, hglob⟩, fun t ht hmt => ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩⟩
  intro h
  have := hmt (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← h, hR0] at this
  linarith

/-- Acemoglu, (22.16), MS p. 947: at an interior maximiser `τ̂ ∈ (0, 1)` of the revenue (with
`f''(k̂(τ̂)) < 0`), `f(k̂) + τ̂/(1 − τ̂) · f'(k̂)²/f''(k̂) = 0`. -/
theorem equation_22_16 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τh fpp : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτh : τh ∈ Ioo (0 : ℝ) 1)
    (hmax : ∀ τ ∈ Ico (0 : ℝ) 1, taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh)
    (hfpp : HasDerivAt fp fpp (taxGrowth_khat fp β δ τh)) (hneg : fpp < 0) :
    f (taxGrowth_khat fp β δ τh) + τh / (1 - τh) * fp (taxGrowth_khat fp β δ τh) ^ 2 / fpp = 0
    := by
  have hk := (equation_22_11 hF hβ0 hβ1 hδ hτh.2).1
  have hd := (equation_22_12 hF hβ0 hβ1 hδ hτh.2 hfpp hneg).1
  have hR : HasDerivAt (taxGrowth_revenue f fp β δ)
      (1 * f (taxGrowth_khat fp β δ τh) + τh * (fp (taxGrowth_khat fp β δ τh) *
        (fp (taxGrowth_khat fp β δ τh) / ((1 - τh) * fpp)))) τh :=
    (hasDerivAt_id τh).mul ((hF.2.2.1 _ hk).comp τh hd)
  have hloc : IsLocalMax (taxGrowth_revenue f fp β δ) τh :=
    Filter.eventually_of_mem (Ico_mem_nhds hτh.1 hτh.2) hmax
  have h0 := hloc.hasDerivAt_eq_zero hR
  have h1 : (1 - τh) ≠ 0 := by linarith [hτh.2]
  rw [← h0]
  field_simp

/-- Acemoglu, Proposition 22.2, MS p. 948 (static part). Let `τ̂` maximise the revenue on
`[0, 1)` (it exists, `exercise_22_1`). Then `τ̂ ∈ (0, 1)`, `k̂(τ̂) < k* = k̂(0)` and
`ŵ(τ̂) = (1 − τ̂)w(k̂(τ̂)) < w* = w(k*)`. -/
theorem proposition_22_2 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τh : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτh : τh ∈ Ico (0 : ℝ) 1)
    (hmax : ∀ τ ∈ Ico (0 : ℝ) 1, taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh) :
    τh ∈ Ioo (0 : ℝ) 1 ∧ taxGrowth_khat fp β δ τh < taxGrowth_khat fp β δ 0 ∧
      (1 - τh) * taxGrowth_wage f fp (taxGrowth_khat fp β δ τh) <
        taxGrowth_wage f fp (taxGrowth_khat fp β δ 0) := by
  have hin := (exercise_22_1 hF hβ0 hβ1 hδ).2.2.2.2 τh hτh hmax
  have hk := taxGrowth_khat_strictAnti hF hβ0 hβ1 hδ (Set.mem_Iio.2 zero_lt_one)
    (show τh ∈ Iio 1 from hin.2) hin.1
  have hk0 := (equation_22_11 hF hβ0 hβ1 hδ hin.2).1
  have hk1 := (equation_22_11 hF hβ0 hβ1 hδ zero_lt_one).1
  have hw := taxGrowth_wage_strictMono hF hk0 hk1 hk
  have hwp := taxGrowth_wage_pos hF hk0
  refine ⟨hin, hk, ?_⟩
  nlinarith [hin.1]

/-- Acemoglu, Proposition 22.2 with Proposition 22.7, MS pp. 947–948 (dynamic part): in the
elite's game (taxes in `[0, 1)`, revenue `R(τ)/θ^e`) a strategy is an SPE iff it prescribes a
revenue maximiser after every history; if `τ̂` is the unique maximiser, the unique SPE is the
constant (Markov) tax `τ̂`. -/
theorem proposition_22_2_spe {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ θe : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hθe : 0 < θe) (τh : ↥(Ico (0 : ℝ) 1))
    (hmax : ∀ τ ∈ Ico (0 : ℝ) 1, taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh)
    (σ : Miao.DynamicGames.CGProfile Unit ↥(Ico (0 : ℝ) 1)) :
    (Miao.DynamicGames.cg_IsSPE β (fun _ (y : ↥(Ico (0 : ℝ) 1)) =>
        taxGrowth_revenue f fp β δ y / θe) univ σ ↔
      ∀ h (y : ↥(Ico (0 : ℝ) 1)), taxGrowth_revenue f fp β δ y ≤
        taxGrowth_revenue f fp β δ (σ h).2) ∧
    ((∀ τ ∈ Ico (0 : ℝ) 1, τ ≠ τh → taxGrowth_revenue f fp β δ τ <
        taxGrowth_revenue f fp β δ τh) →
      (Miao.DynamicGames.cg_IsSPE β (fun _ (y : ↥(Ico (0 : ℝ) 1)) =>
        taxGrowth_revenue f fp β δ y / θe) univ σ ↔ σ = fun _ => ((), τh))) := by
  set R : ↥(Ico (0 : ℝ) 1) → ℝ := fun y => taxGrowth_revenue f fp β δ y / θe
  have hlo : ∀ y : ↥(Ico (0 : ℝ) 1), 0 ≤ R y := by
    intro y
    have hk := (equation_22_11 hF hβ0 hβ1 hδ y.2.2).1
    have := taxGrowth_f_pos hF hk
    have := y.2.1
    simp only [R, taxGrowth_revenue]
    positivity
  have hhi : ∀ y, R y ≤ R τh := fun y => div_le_div_of_nonneg_right (hmax y y.2) hθe.le
  have hM := oligarchy_abs_le hlo hhi
  refine ⟨?_, fun huniq => ?_⟩
  · rw [oligarchy_spe_iff hβ0.le hβ1 hM hhi]
    constructor
    · intro h k y
      have := h k y
      exact (div_le_div_iff_of_pos_right hθe).1 this
    · intro h k y
      exact div_le_div_of_nonneg_right (h k y) hθe.le
  · exact oligarchy_unique_spe hβ0.le hβ1 hM (fun y hy => div_lt_div_of_pos_right
      (huniq y y.2 (fun h => hy (Subtype.ext h))) hθe) σ

/-- Acemoglu, MS p. 948: the equilibrium is not Pareto inefficient given the instruments (one
period). If a feasible policy `(τ, T^w, T^m, T^e)` with nonnegative transfers and the budget
`T^w + θ^mT^m + θ^eT^e ≤ R(τ)` gives the elite at least their equilibrium transfer `R(τ̂)/θ^e`,
then `T^w = T^m = 0`, `T^e = R(τ̂)/θ^e` and `τ` is itself a revenue maximiser; so with a unique
maximiser nobody else can be made better off. -/
theorem taxGrowth_not_pareto {R : ℝ → ℝ} {θe θm τ τh Tw Tm Te : ℝ} (hθe : 0 < θe)
    (hθm : 0 < θm) (hmax : R τ ≤ R τh) (hw : 0 ≤ Tw) (hm : 0 ≤ Tm)
    (hb : Tw + θm * Tm + θe * Te ≤ R τ) (he : R τh / θe ≤ Te) :
    Tw = 0 ∧ Tm = 0 ∧ Te = R τh / θe ∧ R τ = R τh := by
  rw [div_le_iff₀ hθe] at he
  have h1 : θm * Tm = 0 := by nlinarith
  have hTm : Tm = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hθm.ne'
    · exact h
  refine ⟨by nlinarith, hTm, ?_, by nlinarith⟩
  rw [eq_div_iff hθe.ne']; nlinarith

/-- Acemoglu, MS p. 948 (all periods): if each period's elite transfer is at most `R(τ̂)/θ^e`
and the discounted sum is at least that of the equilibrium, every period's transfer equals
`R(τ̂)/θ^e`. Combined with `taxGrowth_not_pareto`, no feasible policy sequence is a Pareto
improvement on the equilibrium when the revenue maximiser is unique. -/
theorem taxGrowth_not_pareto_seq {β c : ℝ} {Te : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : ∀ t, Te t ≤ c) (hs : Summable fun t => β ^ t * Te t)
    (hge : ∑' t, β ^ t * c ≤ ∑' t, β ^ t * Te t) : ∀ t, Te t = c := by
  intro t
  by_contra hne
  have hlt : Te t < c := lt_of_le_of_ne (hle t) hne
  have hc : Summable fun t : ℕ => β ^ t * c :=
    (summable_geometric_of_lt_one hβ0.le hβ1).mul_right c
  have := Summable.tsum_lt_tsum (f := fun t => β ^ t * Te t) (g := fun t => β ^ t * c) (i := t)
    (fun s => mul_le_mul_of_nonneg_left (hle s) (pow_nonneg hβ0.le s))
    (mul_lt_mul_of_pos_left hlt (pow_pos hβ0 t)) hs hc
  linarith

end Elite

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Political competition: the political replacement effect (Acemoglu, §22.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §22.3.2, MS pp. 956–959, and Exercises
22.7–22.8 (MS p. 1014). Condition 22.1 fails (zero wages); the elite lose power for ever with
probability `η`, which depends on the middle class's income and hence on the tax `τ^m`.

The elite's objective when choosing `τ^m` is
`J(τ) = own + Kτ(1 − τ)^γ + β[(1 − η(τ))V^e(E) + η(τ)V^e(M)]` (`elite_replacementJ`), with
`K = φβ^γA^mθ^mL̄/(αθ^e)`, `γ = α/(1 − α)`.

* (22.30): `η` strictly increasing in middle-class income, which is strictly decreasing in the
  tax, so `η` is decreasing in `τ` (`elite_eta_antitone`).
* FOC, MS p. 957: `J'(τ) = K(1 − τ)^{γ−1}((1 − τ) − γτ) − βη'(τ)(V^e(E) − V^e(M))`
  (`elite_replacement_foc`); with `η' = 0` it gives `τ^RE`.
* MS p. 958: with `V^e(E) ≥ V^e(M)` every maximiser of `J` is at least `τ^RE = min(1 − α, τ̄)`
  (`elite_replacement_ge`), and with `η' < 0` at `1 − α < τ̄` and `V^e(E) > V^e(M)` it is strictly
  above: `τ^PC > τ^RE` (`elite_replacement_gt`).
* Exercise 22.7: the middle class in power set `τ^m = 0`, `τ^e = τ^RE` (`exercise_22_7_mpe`);
  with a constant replacement probability, `V^e(E) − V^e(M) = (u_E − u_M)/(1 − β(1 − η)) > 0`
  (`exercise_22_7_gap`), strictly increasing in `R^N` and in `φ` (`exercise_22_7_statics`), the
  "dark side of state capacity" of MS p. 958.
* Exercise 22.8: if `η` increases with the tax (`η' < 0` in income), every maximiser is at most
  `τ^RE`, and strictly below `1 − α` when `η'(1 − α) > 0` (`exercise_22_8_le`,
  `exercise_22_8_lt`); the elite's payoff is strictly increasing in middle-class productivity,
  so they never block technology (`exercise_22_8_noBlock`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter

section Replacement

/-- The elite's objective with political replacement (MS p. 957). -/
noncomputable def elite_replacementJ (own K γ β VE VM : ℝ) (η : ℝ → ℝ) (τ : ℝ) : ℝ :=
  own + K * τ * (1 - τ) ^ γ + β * ((1 - η τ) * VE + η τ * VM)

/-- Acemoglu, (22.30), MS p. 957: with `η` strictly increasing in middle-class income and that
income strictly decreasing in the tax, the replacement probability is decreasing in the tax. -/
theorem elite_eta_antitone {ηt Y : ℝ → ℝ} {s : Set ℝ} (hη : StrictMono ηt)
    (hY : StrictAntiOn Y s) : StrictAntiOn (fun τ => ηt (Y τ)) s :=
  fun _ hx _ hy hxy => hη (hY hx hy hxy)

/-- Acemoglu, MS p. 957: the first-order condition of the elite's problem,
`J'(τ) = K(1 − τ)^{γ−1}((1 − τ) − γτ) − βη'(τ)(V^e(E) − V^e(M))`. -/
theorem elite_replacement_foc {own K γ β VE VM η' τ : ℝ} {η : ℝ → ℝ} (hτ : τ < 1)
    (hη : HasDerivAt η η' τ) :
    HasDerivAt (elite_replacementJ own K γ β VE VM η)
      ((1 - τ) ^ (γ - 1) * (K * (1 - τ) - K * γ * τ) - β * η' * (VE - VM)) τ := by
  have hG := taxGrowth_G_hasDerivAt (c := 0) (b := K) (γ := γ) hτ
  have hT : HasDerivAt (fun x => β * ((1 - η x) * VE + η x * VM)) (β * (-η' * VE + η' * VM)) τ :=
    (((hη.const_sub 1).mul_const VE).add (hη.mul_const VM)).const_mul β
  have hsum := (hG.const_add own).add hT
  convert hsum using 1
  · funext x; simp [elite_replacementJ, taxGrowth_G]
  · ring

/-- The Laffer part `Kτ(1 − τ)^γ` has zero derivative at `1 − α` (`γ = α/(1 − α)`). -/
theorem elite_laffer_deriv_zero {α K : ℝ} (hα1 : α < 1) :
    (1 - (1 - α)) ^ (α / (1 - α) - 1) * (K * (1 - (1 - α)) - K * (α / (1 - α)) * (1 - α)) = 0 := by
  have : K * (1 - (1 - α)) - K * (α / (1 - α)) * (1 - α) = 0 := by
    field_simp [show 1 - α ≠ 0 by linarith]; ring
  rw [this, mul_zero]

/-- Acemoglu, MS p. 958: if `η` is antitone in the tax on `[0, τ̄]` and `V^e(E) ≥ V^e(M)`, then
every tax below `τ^RE = min(1 − α, τ̄)` does strictly worse than `τ^RE`: maximisers of `J` are
`≥ τ^RE`. -/
theorem elite_replacement_ge {α own K β VE VM τbar τ : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 ≤ β) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (hη : AntitoneOn η (Icc 0 τbar)) (hV : VM ≤ VE) (hτ : τ ∈ Icc 0 τbar)
    (hlt : τ < min (1 - α) τbar) :
    elite_replacementJ own K (α / (1 - α)) β VE VM η τ <
      elite_replacementJ own K (α / (1 - α)) β VE VM η (min (1 - α) τbar) := by
  have hRE : min (1 - α) τbar ∈ Icc 0 τbar := ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩
  have hlaf := taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hτ hlt.ne
  have hηle : η (min (1 - α) τbar) ≤ η τ := hη hτ hRE hlt.le
  unfold elite_replacementJ
  have h1 := mul_lt_mul_of_pos_left hlaf hK
  have h2 : β * ((1 - η τ) * VE + η τ * VM) ≤
      β * ((1 - η (min (1 - α) τbar)) * VE + η (min (1 - α) τbar) * VM) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    nlinarith
  nlinarith

/-- Acemoglu, MS p. 958: the political replacement effect, `τ^PC > τ^RE`. If `1 − α < τ̄`,
`η` is antitone with `η'(1 − α) < 0` (richer middle classes are more likely to take power),
`β > 0` and `V^e(E) > V^e(M)`, every maximiser of `J` on `[0, τ̄]` lies strictly above
`τ^RE = 1 − α`: the elite tax beyond the peak of the Laffer curve. -/
theorem elite_replacement_gt {α own K β VE VM τbar η' τPC : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 < β) (hτ : 1 - α < τbar) (hτ1 : τbar ≤ 1)
    (hη : AntitoneOn η (Icc 0 τbar)) (hd : HasDerivAt η η' (1 - α)) (hd' : η' < 0)
    (hV : VM < VE) (hmax : IsMaxOn (elite_replacementJ own K (α / (1 - α)) β VE VM η)
      (Icc 0 τbar) τPC) (hmem : τPC ∈ Icc 0 τbar) :
    1 - α < τPC := by
  have hm : min (1 - α) τbar = 1 - α := min_eq_left hτ.le
  have hτ0 : 0 < τbar := by linarith
  have hge : 1 - α ≤ τPC := by
    by_contra h
    push Not at h
    have := elite_replacement_ge hα0 hα1 hK hβ.le hτ0 hτ1 hη hV.le (own := own) hmem
      (by rw [hm]; exact h)
    rw [hm] at this
    have h2 : elite_replacementJ own K (α / (1 - α)) β VE VM η (1 - α) ≤
        elite_replacementJ own K (α / (1 - α)) β VE VM η τPC :=
      hmax (show 1 - α ∈ Icc 0 τbar from ⟨by linarith, hτ.le⟩)
    linarith
  refine lt_of_le_of_ne hge (fun heq => ?_)
  have hloc : IsLocalMax (elite_replacementJ own K (α / (1 - α)) β VE VM η) (1 - α) := by
    rw [heq] at hmax ⊢
    exact hmax.isLocalMax (Icc_mem_nhds (by linarith) (by rw [← heq]; exact hτ))
  have hder := elite_replacement_foc (own := own) (K := K) (γ := α / (1 - α)) (β := β)
    (VE := VE) (VM := VM) (by linarith : 1 - α < 1) hd
  have h0 := hloc.hasDerivAt_eq_zero hder
  rw [elite_laffer_deriv_zero hα1] at h0
  nlinarith [mul_pos hβ (mul_pos (neg_pos.2 hd') (sub_pos.2 hV))]

end Replacement

section Exercises

/-- Acemoglu, Exercise 22.7, MS p. 1014 (static part): with the middle class in power and zero
wages, their per-period payoff (`elite_payoffRE` with the groups' roles exchanged) has the
unique maximiser `τ^m = 0`, `τ^e = min(1 − α, τ̄)`. -/
theorem exercise_22_7_mpe {α β φ θe θm Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar) (hne : (τm, τe) ≠ (0, min (1 - α) τbar)) :
    elite_payoffRE α β φ θm θe Lbar Am Ae RN τm τe <
      elite_payoffRE α β φ θm θe Lbar Am Ae RN 0 (min (1 - α) τbar) :=
  proposition_22_4 hα0 hα1 hβ hφ0 hφ1 hθm hθe hL hAm hAe hτ0 hτ1 hm he hne

/-- The elite's value in power with a constant replacement probability `η`: the solution of
`V_E = u_E + β((1 − η)V_E + ηV_M)` with `V_M = u_M/(1 − β)`. -/
noncomputable def elite_VE (uE uM β η : ℝ) : ℝ := (uE + β * η * (uM / (1 - β))) / (1 - β * (1 - η))

/-- Acemoglu, Exercise 22.7, MS p. 1014: `V_E` solves the Bellman equation, and
`V^e(E) − V^e(M) = (u_E − u_M)/(1 − β(1 − η))`, positive when `u_E > u_M`. -/
theorem exercise_22_7_gap {uE uM β η : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη0 : 0 ≤ η) :
    elite_VE uE uM β η = uE + β * ((1 - η) * elite_VE uE uM β η + η * (uM / (1 - β))) ∧
      elite_VE uE uM β η - uM / (1 - β) = (uE - uM) / (1 - β * (1 - η)) ∧
      (uM < uE → uM / (1 - β) < elite_VE uE uM β η) := by
  have hb : 0 < 1 - β := by linarith
  have hd : 0 < 1 - β * (1 - η) := by nlinarith
  unfold elite_VE
  refine ⟨by field_simp; ring, by field_simp; ring, fun h => ?_⟩
  have : (uE + β * η * (uM / (1 - β))) / (1 - β * (1 - η)) - uM / (1 - β) =
      (uE - uM) / (1 - β * (1 - η)) := by field_simp; ring
  have : 0 < (uE - uM) / (1 - β * (1 - η)) := div_pos (by linarith) hd
  linarith

/-- Acemoglu, Exercise 22.7 and MS p. 958: the elite's per-period payoff in power is
`u_E = L̄π^e(0) + φθ^mL̄τ^RE f_m/θ^e + R^N/θ^e`, out of power `u_M = L̄π^e(τ^RE)`. The stake
`V^e(E) − V^e(M)` is positive and strictly increasing in natural-resource rents `R^N` and in
state capacity `φ`. -/
theorem exercise_22_7_statics {α β φ φ' θe θm Lbar Ae Am RN RN' η τRE : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 ≤ φ) (hφφ : φ < φ') (hθe : 0 < θe)
    (hθm : 0 < θm) (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hRN : 0 ≤ RN)
    (hRR : RN < RN') (hη0 : 0 ≤ η) (hτ0 : 0 < τRE) (hτ1 : τRE < 1) :
    let uE := fun (f r : ℝ) => Lbar * elite_netRev α β Ae 0 +
      f / θe * (θm * Lbar * τRE * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE)) + r / θe
    let uM := Lbar * elite_netRev α β Ae τRE
    uM < uE φ RN ∧
      elite_VE (uE φ RN) uM β η - uM / (1 - β) < elite_VE (uE φ RN') uM β η - uM / (1 - β) ∧
      elite_VE (uE φ RN) uM β η - uM / (1 - β) < elite_VE (uE φ' RN) uM β η - uM / (1 - β) := by
  intro uE uM
  have hd : 0 < 1 - β * (1 - η) := by nlinarith
  have hf := elite_output_nonneg hα0 hβ hAm hτ1.le (α := α) (β := β) (A := Am)
  have hpos : 0 < taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE) := by
    rw [taxGrowth_cdF_khat hβ hAm hτ1.le]
    have := Real.rpow_pos_of_pos (mul_pos hβ (by linarith : (0 : ℝ) < 1 - τRE)) (α / (1 - α))
    positivity
  have hnet := elite_netRev_strictAnti hα0 hα1 hβ hAe ⟨le_rfl, zero_le_one⟩ ⟨hτ0.le, hτ1.le⟩ hτ0
  have hu : uM < uE φ RN := by
    simp only [uE, uM]
    have : 0 ≤ φ / θe * (θm * Lbar * τRE * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE)) := by
      positivity
    have : 0 ≤ RN / θe := by positivity
    nlinarith [mul_lt_mul_of_pos_left hnet hL]
  refine ⟨hu, ?_, ?_⟩
  · rw [(exercise_22_7_gap (uE := uE φ RN) (uM := uM) hβ.le hβ1 hη0).2.1,
      (exercise_22_7_gap (uE := uE φ RN') (uM := uM) hβ.le hβ1 hη0).2.1]
    apply div_lt_div_of_pos_right _ hd
    simp only [uE]
    have := div_lt_div_of_pos_right hRR hθe
    linarith
  · rw [(exercise_22_7_gap (uE := uE φ RN) (uM := uM) hβ.le hβ1 hη0).2.1,
      (exercise_22_7_gap (uE := uE φ' RN) (uM := uM) hβ.le hβ1 hη0).2.1]
    apply div_lt_div_of_pos_right _ hd
    simp only [uE]
    have h1 : 0 < θm * Lbar * τRE * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τRE) := by
      positivity
    have := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hφφ hθe) h1
    linarith

/-- Acemoglu, Exercise 22.8, MS p. 1014: if richer middle classes are *less* likely to take
power (`η' < 0` in income), `η` is monotone increasing in the tax, and with `V^e(E) ≥ V^e(M)`
every tax above `τ^RE` does strictly worse than `τ^RE`: maximisers are `≤ τ^RE`. -/
theorem exercise_22_8_le {α own K β VE VM τbar τ : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 ≤ β) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (hη : MonotoneOn η (Icc 0 τbar)) (hV : VM ≤ VE) (hτ : τ ∈ Icc 0 τbar)
    (hgt : min (1 - α) τbar < τ) :
    elite_replacementJ own K (α / (1 - α)) β VE VM η τ <
      elite_replacementJ own K (α / (1 - α)) β VE VM η (min (1 - α) τbar) := by
  have hRE : min (1 - α) τbar ∈ Icc 0 τbar := ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩
  have hlaf := taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hτ hgt.ne'
  have hηle : η (min (1 - α) τbar) ≤ η τ := hη hRE hτ hgt.le
  unfold elite_replacementJ
  have h1 := mul_lt_mul_of_pos_left hlaf hK
  have h2 : β * ((1 - η τ) * VE + η τ * VM) ≤
      β * ((1 - η (min (1 - α) τbar)) * VE + η (min (1 - α) τbar) * VM) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    nlinarith
  nlinarith

/-- Acemoglu, Exercise 22.8, MS p. 1014: with `η'(1 − α) > 0` (in the tax), `β > 0`,
`V^e(E) > V^e(M)` and `1 − α < τ̄`, every maximiser of `J` on `[0, τ̄]` lies strictly below
`1 − α`. -/
theorem exercise_22_8_lt {α own K β VE VM τbar η' τ' : ℝ} {η : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (hβ : 0 < β) (hτ : 1 - α < τbar) (hτ1 : τbar ≤ 1)
    (hη : MonotoneOn η (Icc 0 τbar)) (hd : HasDerivAt η η' (1 - α)) (hd' : 0 < η')
    (hV : VM < VE) (hmax : IsMaxOn (elite_replacementJ own K (α / (1 - α)) β VE VM η)
      (Icc 0 τbar) τ') (hmem : τ' ∈ Icc 0 τbar) :
    τ' < 1 - α := by
  have hm : min (1 - α) τbar = 1 - α := min_eq_left hτ.le
  have hτ0 : 0 < τbar := by linarith
  have hle : τ' ≤ 1 - α := by
    by_contra h
    push Not at h
    have := exercise_22_8_le hα0 hα1 hK hβ.le hτ0 hτ1 hη hV.le (own := own) hmem
      (by rw [hm]; exact h)
    rw [hm] at this
    have h2 : elite_replacementJ own K (α / (1 - α)) β VE VM η (1 - α) ≤
        elite_replacementJ own K (α / (1 - α)) β VE VM η τ' :=
      hmax (show 1 - α ∈ Icc 0 τbar from ⟨by linarith, hτ.le⟩)
    linarith
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hloc : IsLocalMax (elite_replacementJ own K (α / (1 - α)) β VE VM η) (1 - α) := by
    rw [heq] at hmax
    exact hmax.isLocalMax (Icc_mem_nhds (by linarith) hτ)
  have hder := elite_replacement_foc (own := own) (K := K) (γ := α / (1 - α)) (β := β)
    (VE := VE) (VM := VM) (by linarith : 1 - α < 1) hd
  have h0 := hloc.hasDerivAt_eq_zero hder
  rw [elite_laffer_deriv_zero hα1] at h0
  nlinarith [mul_pos hβ (mul_pos hd' (sub_pos.2 hV))]

/-- Acemoglu, Exercise 22.8, MS p. 1014: no blocking of technology. If tax revenue `R(A)` is
strictly increasing in middle-class productivity `A` and the replacement probability `η(A)` is
antitone in `A` (richer middle classes are less likely to take power), then with
`V^e(E) ≥ V^e(M)` the elite's payoff is strictly increasing in `A`. -/
theorem exercise_22_8_noBlock {own β VE VM : ℝ} {R η : ℝ → ℝ} {s : Set ℝ} (hβ : 0 ≤ β)
    (hR : StrictMonoOn R s) (hη : AntitoneOn η s) (hV : VM ≤ VE) :
    StrictMonoOn (fun A => own + R A + β * ((1 - η A) * VE + η A * VM)) s := by
  intro x hx y hy hxy
  have h1 := hR hx hy hxy
  have h2 := hη hx hy hxy.le
  have : β * ((1 - η x) * VE + η x * VM) ≤ β * ((1 - η y) * VE + η y * VM) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    nlinarith
  simp only
  linarith

end Exercises

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Technology adoption and commitment (Acemoglu, §22.3.5)

Acemoglu, *Introduction to Modern Economic Growth*, §22.3.5, MS pp. 962–964. At `t = 0` the
middle class choose productivity `A^m` at cost `Γ(A^m)`; afterwards the game is as before (so the
MPE/SPE taxes are those of Propositions 22.4–22.5, see `proposition_22_7_RE`,
`proposition_22_7_FPM`). The question is what the elite would choose if they could commit at
`t = 0`.

* (22.33): with zero wages and a constant tax, a middle-class entrepreneur's discounted net
  revenue per worker is `(1 − αβ)/((1 − β)αβ) · (β(1 − τ))^{1/(1−α)} A`, linear in `A`
  (`elite_tech_value`); an interior optimum satisfies `Γ'(A) = L̄(1 − αβ)/((1 − β)αβ) ·
  (β(1 − τ))^{1/(1−α)}` (`equation_22_33`).
* `dA^m/dτ`: differentiating (22.33) gives
  `Γ''(A)·A' = −L̄(1 − αβ)β^{1/(1−α)}(1 − τ)^{α/(1−α)}/((1 − β)αβ(1 − α))` (`elite_tech_dA`),
  negative when `Γ'' > 0` (a hypothesis the book weakens to convexity). The printed formula
  omits the factor `(1 − αβ)L̄/(β(1 − α))` (`elite_tech_dA_printed_false`, with `Γ = A²/2`).
* Proposition 22.10: with `φ = 0`, any technology response that is antitone in `τ`, and
  Condition 22.2 at `τ̄`, the elite's commitment payoff is uniquely maximised at `τ̄`
  (`proposition_22_10`).
* Proposition 22.11 (the garbled hypothesis "and that 1" read as `τ̄ = 1`): with zero wages and
  a technology response `A(τ)` antitone, positive, with `A'(1 − α) < 0`, every maximiser of the
  commitment revenue `τ(1 − τ)^{α/(1−α)}A(τ)` on `[0, 1]` is strictly below `τ^RE = 1 − α`
  (`proposition_22_11`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter

section Technology

/-- Acemoglu, (22.33), MS p. 963: with a constant tax `τ < 1` and zero wages, the middle-class
entrepreneur's discounted net revenue per worker, `∑ β^t ((1 − τ) f(k̂) − k̂)`, equals
`(1 − αβ)/((1 − β)αβ) · (β(1 − τ))^{1/(1−α)} A`. -/
theorem elite_tech_value {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hA : 0 < A) (hτ : τ < 1) :
    ∑' t : ℕ, β ^ t * ((1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) -
        taxGrowth_cdKhat α β A τ) =
      (1 - α * β) / ((1 - β) * α * β) * ((β * (1 - τ)) ^ (1 / (1 - α)) * A) := by
  have hn := elite_netRev_eq hα0 hα1 hβ hA hτ.le
  unfold elite_netRev at hn
  have hf : (1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) =
      taxGrowth_cdKhat α β A τ / (α * β) := by
    field_simp at hn ⊢; linarith
  rw [hf, tsum_mul_right, tsum_geometric_of_lt_one hβ.le hβ1]
  unfold taxGrowth_cdKhat
  have : 1 - β ≠ 0 := by linarith
  field_simp

/-- Acemoglu, (22.33), MS p. 963: if `A* > 0` maximises the middle class's net value
`L̄ s A − Γ(A)` over `A > 0` (with `s` the coefficient of `elite_tech_value`) and `Γ` has
derivative `g` at `A*`, then `g = L̄ s`. -/
theorem equation_22_33 {α β τ Lbar Astar g : ℝ} {Γ : ℝ → ℝ} (hA : 0 < Astar)
    (hmax : ∀ A, 0 < A → Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α)))
      * A - Γ A ≤ Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α))) *
        Astar - Γ Astar)
    (hΓ : HasDerivAt Γ g Astar) :
    g = Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α))) := by
  set s := Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α)))
  have hloc : IsLocalMax (fun A => s * A - Γ A) Astar :=
    Filter.eventually_of_mem (Ioi_mem_nhds hA) (fun A hA' => hmax A hA')
  have hd : HasDerivAt (fun A => s * A - Γ A) (s - g) Astar := by
    have := ((hasDerivAt_id Astar).const_mul s).sub hΓ
    simp only [mul_one] at this
    exact this
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Acemoglu, MS p. 963 (corrected): differentiating (22.33). If
`Γ'(A(τ)) = S(1 − τ)^{1/(1−α)}` near `τ₀ < 1`, `A` has derivative `A'` at `τ₀` and `Γ'` has
derivative `Γ'' > 0` at `A(τ₀)`, then `Γ''·A' = −S/(1 − α)·(1 − τ₀)^{α/(1−α)}`, so `A' < 0`
for `S > 0`. With `S = L̄(1 − αβ)β^{1/(1−α)}/((1 − β)αβ)` this is the response of technology to
expected taxes. -/
theorem elite_tech_dA {α S τ0 A' G2 : ℝ} {A dΓ : ℝ → ℝ} (hα1 : α < 1) (hτ : τ0 < 1)
    (hfoc : ∀ᶠ τ in nhds τ0, dΓ (A τ) = S * (1 - τ) ^ (1 / (1 - α)))
    (hA : HasDerivAt A A' τ0) (hΓ : HasDerivAt dΓ G2 (A τ0)) :
    G2 * A' = -(S / (1 - α)) * (1 - τ0) ^ (α / (1 - α)) := by
  have h1 : HasDerivAt (fun τ => dΓ (A τ)) (G2 * A') τ0 := hΓ.comp τ0 hA
  have hne : (1 - τ0) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun τ => S * (1 - τ) ^ (1 / (1 - α)))
      (S * (-1 * (1 / (1 - α)) * (1 - τ0) ^ (1 / (1 - α) - 1))) τ0 := by
    have := (((hasDerivAt_id τ0).const_sub 1).rpow_const (p := 1 / (1 - α)) (Or.inl hne))
    simpa using this.const_mul S
  have h3 := h1.congr_of_eventuallyEq (hfoc.mono fun τ h => h.symm)
  have he : 1 / (1 - α) - 1 = α / (1 - α) := by
    field_simp [show 1 - α ≠ 0 by linarith]; ring
  rw [h3.unique h2, he]
  ring

/-- Acemoglu, MS p. 963, as printed: `dA^m/dτ^m = −β^{1/(1−α)}(1 − τ)^{α/(1−α)}/((1 − β)α Γ'')`.
False: with `Γ(A) = A²/2` (`Γ'' = 1`), `α = β = 1/2`, `L̄ = 1`, (22.33) gives
`A(τ) = (3/2)(1 − τ)²`, whose derivative at `τ = 0` is `−3`, not the printed `−1`. -/
theorem elite_tech_dA_printed_false :
    ¬ ∀ (α β Lbar τ0 A' : ℝ) (A : ℝ → ℝ), 0 < α → α < 1 → 0 < β → β < 1 → 0 < Lbar → τ0 < 1 →
      (∀ τ, A τ = Lbar * ((1 - α * β) / ((1 - β) * α * β) * (β * (1 - τ)) ^ (1 / (1 - α)))) →
      HasDerivAt A A' τ0 →
      A' = -(β ^ (1 / (1 - α)) * (1 - τ0) ^ (α / (1 - α)) / ((1 - β) * α * 1)) := by
  intro h
  have hA : HasDerivAt (fun τ : ℝ => 3 / 2 * (1 - τ) ^ 2) (-3) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2 |>.const_mul (3 / 2 : ℝ)
    convert this using 1
    · funext τ; simp
    · norm_num
  have e1 : (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) := by norm_num
  have e2 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hfun : ∀ τ : ℝ, 3 / 2 * (1 - τ) ^ 2 = 1 * ((1 - 1 / 2 * (1 / 2)) /
      ((1 - 1 / 2) * (1 / 2) * (1 / 2)) * (1 / 2 * (1 - τ)) ^ (1 / (1 - 1 / 2 : ℝ))) := by
    intro τ
    rw [e1, Real.rpow_natCast]
    ring
  have := h (1 / 2) (1 / 2) 1 0 (-3) (fun τ => 3 / 2 * (1 - τ) ^ 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num) hfun hA
  rw [e1, e2, Real.rpow_natCast, Real.rpow_one] at this
  norm_num at this

/-- Acemoglu, Proposition 22.10, MS p. 962 (commitment part). With `φ = 0` (and Condition 22.1,
so the elite earn `L̄ max(π^e − π^m, 0)`), let the middle class's technology respond to the
committed tax by an antitone `A(τ) > 0` with Condition 22.2 at `(A(τ̄), τ̄)`. Then the elite's
commitment payoff is uniquely maximised at `τ̄`: committing to lower taxes would only raise the
middle class's labour demand. -/
theorem proposition_22_10 {α β θe Lbar Ae RN τbar τ : ℝ} {A : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hL : 0 < Lbar) (hAe : 0 < Ae) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hApos : ∀ τ ∈ Icc 0 τbar, 0 < A τ) (hAanti : AntitoneOn A (Icc 0 τbar))
    (h22 : condition_22_2 α Ae (A τbar) τbar) (hτ : τ ∈ Icc 0 τbar) (hne : τ ≠ τbar) :
    elite_payoffFPM α β θe Lbar Ae (A τ) RN 0 τ < elite_payoffFPM α β θe Lbar Ae (A τbar) RN 0 τbar
    := by
  have hbar : τbar ∈ Icc 0 τbar := ⟨hτ0.le, le_rfl⟩
  have hAt := hApos τ hτ
  have hAb := hApos τbar hbar
  have hc := (condition_22_2_iff hα0 hα1 hβ hAe hAb hτ1).1 h22
  have hlt : τ < τbar := lt_of_le_of_ne hτ.2 hne
  -- `π^m` with technology `A(τ)` at `τ` exceeds `π^m` with `A(τ̄)` at `τ̄`
  have hπ : elite_netRev α β (A τbar) τbar < elite_netRev α β (A τ) τ := by
    rw [elite_netRev_eq' hα0 hα1 hβ hAb hτ1, elite_netRev_eq' hα0 hα1 hβ hAt (hτ.2.trans hτ1)]
    have hu : 0 < β ^ (α / (1 - α)) / α * (1 - α) := by
      have : 0 < 1 - α := by linarith
      positivity
    have hγ : 0 < α / (1 - α) + 1 := by have := div_pos hα0 (by linarith : 0 < 1 - α); linarith
    have h1 : (1 - τbar) ^ (α / (1 - α) + 1) < (1 - τ) ^ (α / (1 - α) + 1) :=
      Real.rpow_lt_rpow (by linarith) (by linarith) hγ
    have h2 : A τbar ≤ A τ := hAanti hτ hbar hτ.2
    have h0 : 0 ≤ (1 - τbar) ^ (α / (1 - α) + 1) := Real.rpow_nonneg (by linarith) _
    have : (1 - τbar) ^ (α / (1 - α) + 1) * A τbar < (1 - τ) ^ (α / (1 - α) + 1) * A τ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 h0) (mul_lt_mul_of_pos_right h1 hAt)
    nlinarith [mul_lt_mul_of_pos_left this hu]
  unfold elite_payoffFPM
  have hpos : 0 < elite_netRev α β Ae 0 - elite_netRev α β (A τbar) τbar := by linarith
  rw [max_eq_left hpos.le]
  have : max (elite_netRev α β Ae 0 - elite_netRev α β (A τ) τ) 0 <
      elite_netRev α β Ae 0 - elite_netRev α β (A τbar) τbar := max_lt (by linarith) hpos
  nlinarith

/-- Acemoglu, Proposition 22.11, MS p. 964 (with `τ̄ = 1`; the printed hypothesis "and that 1."
is garbled). If the technology response `A(τ)` to a committed tax is antitone and positive on
`[0, 1]` with `A'(1 − α) < 0`, every maximiser of the commitment revenue `τ(1 − τ)^{α/(1−α)}A(τ)`
on `[0, 1]` satisfies `τ^TA < τ^RE = 1 − α`. -/
theorem proposition_22_11 {α A' τTA : ℝ} {A : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hApos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < A τ) (hAanti : AntitoneOn A (Icc 0 1))
    (hd : HasDerivAt A A' (1 - α)) (hd' : A' < 0)
    (hmax : IsMaxOn (fun τ => τ * (1 - τ) ^ (α / (1 - α)) * A τ) (Icc 0 1) τTA)
    (hmem : τTA ∈ Icc (0 : ℝ) 1) : τTA < 1 - α := by
  have hRE : 1 - α ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
  have hle : τTA ≤ 1 - α := by
    by_contra h
    push Not at h
    have hl := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hmem (by rw [hm]; exact h.ne')
    rw [hm] at hl
    have hA1 : A τTA ≤ A (1 - α) := hAanti hRE hmem h.le
    have h0 : 0 ≤ τTA * (1 - τTA) ^ (α / (1 - α)) :=
      mul_nonneg hmem.1 (Real.rpow_nonneg (by linarith [hmem.2]) _)
    have h3 : (1 - α) * (1 - (1 - α)) ^ (α / (1 - α)) * A (1 - α) ≤
        τTA * (1 - τTA) ^ (α / (1 - α)) * A τTA := hmax hRE
    have := mul_le_mul_of_nonneg_left hA1 h0
    nlinarith [mul_lt_mul_of_pos_right hl (hApos _ hRE)]
  refine lt_of_le_of_ne hle (fun heq => ?_)
  rw [heq] at hmax
  have hloc : IsLocalMax (fun τ => τ * (1 - τ) ^ (α / (1 - α)) * A τ) (1 - α) :=
    hmax.isLocalMax (Icc_mem_nhds (by linarith) (by linarith))
  have hG := taxGrowth_G_hasDerivAt (c := 0) (b := 1) (γ := α / (1 - α))
    (by linarith : 1 - α < 1)
  have hW : HasDerivAt (fun τ => τ * (1 - τ) ^ (α / (1 - α)) * A τ)
      ((1 - (1 - α)) ^ (α / (1 - α) - 1) * ((0 * (α / (1 - α) + 1) + 1) * (1 - (1 - α)) -
        1 * (α / (1 - α)) * (1 - α)) * A (1 - α) +
        taxGrowth_G 0 1 (α / (1 - α)) (1 - α) * A') (1 - α) := by
    have := hG.mul hd
    convert this using 1
    funext τ; simp [taxGrowth_G]
  have h0 := hloc.hasDerivAt_eq_zero hW
  have hz : (0 * (α / (1 - α) + 1) + 1) * (1 - (1 - α)) - 1 * (α / (1 - α)) * (1 - α) = 0 := by
    field_simp [show 1 - α ≠ 0 by linarith]; ring
  rw [hz, mul_zero, zero_mul, zero_add, taxGrowth_G_zero] at h0
  have hpos : 0 < 1 * (1 - α) * (1 - (1 - α)) ^ (α / (1 - α)) := by
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - (1 - α)) (α / (1 - α))
    have : 0 < 1 - α := by linarith
    positivity
  nlinarith [mul_neg_of_pos_of_neg hpos hd']

end Technology

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Power products `τ^a (1 − τ)^b` and the elite's commitment objective (tools for §§22.4–22.8)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 22. Every closed-form tax rate of
§§22.4–22.8 (the revenue-maximising `1 − α`, the competition tax `τ^COM = κ/(1+κ)`, the
technology-adoption tax, the output-, elite- and citizen-maximising strengths of the state
`τ̄*`, `τ̄^e`, `τ̄^c`) is the peak of a function of the form `τ^a (1 − τ)^b` or of the
competition objective `C − p (1−τ)^{1/(1−α)} + q τ (1−τ)^{α/(1−α)}`. This module proves the
unimodality facts once.

* `commitment_powProd`: `u(τ) = τ^a (1 − τ)^b`; `commitment_powProd_hasDerivAt` its derivative;
  `commitment_powProd_strictMonoOn`, `commitment_powProd_strictAntiOn`: strictly increasing on
  `[0, a/(a+b)]` and strictly decreasing on `[a/(a+b), 1]`; `commitment_powProd_lt_peak`: the
  peak `a/(a+b)` is the unique maximiser on `[0, 1]`.
* `commitment_Pi`: the elite's competition objective (the consistent-timing version of (22.24));
  `commitment_kappa`: `κ = (1−α)/α · (1 + p/((1−α) q))`; `commitment_Pi_strictMonoOn`,
  `commitment_Pi_strictAntiOn`, `commitment_Pi_lt_peak`: `Π` is strictly increasing up to
  `κ/(1+κ)` and strictly decreasing after it.
* `commitment_rpow_tangent_le`, `commitment_rpow_tangent_lt`, `commitment_rpow_tangent_ge`,
  `commitment_rpow_tangent_gt`: tangent-line (Bernoulli) bounds for `k^p`;
  `commitment_invest_max`: `max_{k≥0} c k^a − k` is attained only at `(c a)^{1/(1−a)}`;
  `commitment_linPow_max`: `max_{A≥0} c A − d A^φ` (`φ > 1`) only at `(c/(dφ))^{1/(φ−1)}`.
* `commitment_capped_max`: if a function is strictly increasing up to a peak `τ*` and strictly
  decreasing after it, its maximum over `[0, c]` is attained only at `min c τ*`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section PowerProducts

/-- The power product `τ^a (1 − τ)^b`. -/
noncomputable def commitment_powProd (a b τ : ℝ) : ℝ := τ ^ a * (1 - τ) ^ b

/-- The derivative of `τ^a (1−τ)^b` at an interior point:
`τ^{a−1} (1−τ)^{b−1} (a (1−τ) − b τ)`. -/
theorem commitment_powProd_hasDerivAt (a b : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasDerivAt (commitment_powProd a b)
      (τ ^ (a - 1) * (1 - τ) ^ (b - 1) * (a * (1 - τ) - b * τ)) τ := by
  have h1' : 0 < 1 - τ := by linarith
  have hA : HasDerivAt (fun x : ℝ => x ^ a) (a * τ ^ (a - 1)) τ :=
    Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have hB : HasDerivAt (fun x : ℝ => (1 - x) ^ b) (b * (1 - τ) ^ (b - 1) * (-1)) τ := by
    have := ((hasDerivAt_id τ).const_sub 1).rpow_const (p := b) (Or.inl h1'.ne')
    simpa using this
  have hprod := hA.mul hB
  have e1 : τ ^ a = τ ^ (a - 1) * τ := by
    rw [← Real.rpow_add_one h0.ne']; ring_nf
  have e2 : (1 - τ) ^ b = (1 - τ) ^ (b - 1) * (1 - τ) := by
    rw [← Real.rpow_add_one h1'.ne']; ring_nf
  have hfun : commitment_powProd a b = (fun x : ℝ => x ^ a) * fun x : ℝ => (1 - x) ^ b := rfl
  rw [hfun]
  convert hprod using 1
  rw [e1, e2]; ring

theorem commitment_powProd_continuousOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (commitment_powProd a b) (Icc 0 1) := by
  intro x _
  apply ContinuousAt.continuousWithinAt
  unfold commitment_powProd
  exact (continuousAt_id.rpow_const (Or.inr ha.le)).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hb.le))

theorem commitment_powProd_pos {a b τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    0 < commitment_powProd a b τ := by
  unfold commitment_powProd
  have : 0 < 1 - τ := by linarith
  positivity

theorem commitment_powProd_zero {a b : ℝ} (ha : 0 < a) : commitment_powProd a b 0 = 0 := by
  simp [commitment_powProd, Real.zero_rpow ha.ne']

theorem commitment_powProd_one {a b : ℝ} (hb : 0 < b) : commitment_powProd a b 1 = 0 := by
  simp [commitment_powProd, Real.zero_rpow hb.ne']

theorem commitment_peak_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a / (a + b) ∧ a / (a + b) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

/-- The sign of the bracket `a (1 − t) − b t` in the derivative of `t^a (1−t)^b`. -/
theorem commitment_lin_pos_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a * (1 - t) - b * t ↔ t < a / (a + b) := by
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem commitment_lin_neg_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (1 - t) - b * t < 0 ↔ a / (a + b) < t := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- `τ^a (1−τ)^b` is strictly increasing on `[0, a/(a+b)]`. -/
theorem commitment_powProd_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (commitment_powProd a b) (Icc 0 (a / (a + b))) := by
  have hp := commitment_peak_mem ha hb
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (commitment_powProd_continuousOn ha hb).mono (Icc_subset_Icc le_rfl hp.2.le)
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := hx.2.trans hp.2
    rw [(commitment_powProd_hasDerivAt a b hx.1 hx1).deriv]
    have h1' : 0 < 1 - x := by linarith
    have hlin : 0 < a * (1 - x) - b * x := by
      have := hx.2
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith
    have hx0 := hx.1
    exact mul_pos (by positivity) hlin

/-- `τ^a (1−τ)^b` is strictly decreasing on `[a/(a+b), 1]`. -/
theorem commitment_powProd_strictAntiOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (commitment_powProd a b) (Icc (a / (a + b)) 1) := by
  have hp := commitment_peak_mem ha hb
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (commitment_powProd_continuousOn ha hb).mono (Icc_subset_Icc hp.1.le le_rfl)
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hp.1.trans hx.1
    rw [(commitment_powProd_hasDerivAt a b hx0 hx.2).deriv]
    have h1' : 0 < 1 - x := by linarith [hx.2]
    have hlin : a * (1 - x) - b * x < 0 := by
      have := hx.1
      rw [div_lt_iff₀ (by linarith)] at this
      nlinarith
    have hpos : 0 < x ^ (a - 1) * (1 - x) ^ (b - 1) := by positivity
    exact mul_neg_of_pos_of_neg hpos hlin

/-- The peak `a/(a+b)` is the unique maximiser of `τ^a (1−τ)^b` on `[0, 1]`. -/
theorem commitment_powProd_lt_peak {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hne : τ ≠ a / (a + b)) :
    commitment_powProd a b τ < commitment_powProd a b (a / (a + b)) := by
  have hp := commitment_peak_mem ha hb
  rcases lt_or_gt_of_ne hne with h | h
  · exact commitment_powProd_strictMonoOn ha hb ⟨hτ.1, h.le⟩ ⟨hp.1.le, le_rfl⟩ h
  · exact commitment_powProd_strictAntiOn ha hb ⟨le_rfl, hp.2.le⟩ ⟨h.le, hτ.2⟩ h

end PowerProducts

section CappedMaximum

/-- A function that rises strictly up to `τ*` and falls strictly after it: under a cap `c ≥ 0`
its maximum over `[0, c]` is attained exactly at `min c τ*`. This is the "elite set the tax at
the cap or at their unconstrained optimum, whichever is lower" step of §§22.3–22.4. -/
theorem commitment_capped_max {g : ℝ → ℝ} {τs c : ℝ} (hτs : 0 ≤ τs) (hτs1 : τs ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hinc : StrictMonoOn g (Icc 0 τs))
    (hdec : StrictAntiOn g (Icc τs 1)) {τ : ℝ} (hτ : τ ∈ Icc 0 c) (hne : τ ≠ min c τs) :
    g τ < g (min c τs) := by
  rcases le_total c τs with h | h
  · rw [min_eq_left h] at hne ⊢
    exact hinc ⟨hτ.1, hτ.2.trans h⟩ ⟨hc, h⟩ (lt_of_le_of_ne hτ.2 hne)
  · rw [min_eq_right h] at hne ⊢
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hinc ⟨hτ.1, h'.le⟩ ⟨hτs, le_rfl⟩ h'
    · exact hdec ⟨le_rfl, hτs1⟩ ⟨h'.le, hτ.2.trans hc1⟩ h'

end CappedMaximum

section CompetitionObjective

/-- The elite's commitment objective in the competition regime of Proposition 22.6 (consistent
timing, see the corrections): own profits minus the wage effect plus transfers,
`Π(τ) = C − p (1−τ)^{1/(1−α)} + q τ (1−τ)^{α/(1−α)}` with `p ≥ 0` (factor price manipulation)
and `q > 0` (revenue extraction). -/
noncomputable def commitment_Pi (α p q C τ : ℝ) : ℝ :=
  C - p * (1 - τ) ^ (1 / (1 - α)) + q * τ * (1 - τ) ^ (α / (1 - α))

/-- (22.29) in reduced form: `κ = (1−α)/α · (1 + p/((1−α) q))`. -/
noncomputable def commitment_kappa (α p q : ℝ) : ℝ := (1 - α) / α * (1 + p / ((1 - α) * q))

theorem commitment_kappa_pos {α p q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < commitment_kappa α p q := by
  unfold commitment_kappa
  have : 0 < 1 - α := by linarith
  positivity

theorem commitment_peak_lt_one {κ : ℝ} (hκ : 0 < κ) : 0 < κ / (1 + κ) ∧ κ / (1 + κ) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

theorem commitment_Pi_hasDerivAt (α p q C : ℝ) (hα1 : α < 1) {τ : ℝ} (h1 : τ < 1) :
    HasDerivAt (commitment_Pi α p q C)
      ((1 - τ) ^ (α / (1 - α) - 1) *
        ((p / (1 - α) + q) * (1 - τ) - q * (α / (1 - α)) * τ)) τ := by
  have h1' : 0 < 1 - τ := by linarith
  have hα' : 0 < 1 - α := by linarith
  have hB : ∀ r : ℝ, HasDerivAt (fun x : ℝ => (1 - x) ^ r) (r * (1 - τ) ^ (r - 1) * (-1)) τ := by
    intro r
    have := ((hasDerivAt_id τ).const_sub 1).rpow_const (p := r) (Or.inl h1'.ne')
    simpa using this
  have hsum := ((hasDerivAt_const τ C).sub ((hB (1 / (1 - α))).const_mul p)).add
    ((((hasDerivAt_id τ).const_mul q)).mul (hB (α / (1 - α))))
  have e1 : (1 - τ) ^ (1 / (1 - α) - 1) = (1 - τ) ^ (α / (1 - α)) := by
    congr 1; field_simp; ring
  have e2 : (1 - τ) ^ (α / (1 - α)) = (1 - τ) ^ (α / (1 - α) - 1) * (1 - τ) := by
    rw [← Real.rpow_add_one h1'.ne']; ring_nf
  convert hsum using 1
  · funext x; simp [commitment_Pi]
  · rw [e1, e2]; simp only [id]; ring

theorem commitment_Pi_continuousOn {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ContinuousOn (commitment_Pi α p q C) (Icc 0 1) := by
  intro x _
  apply ContinuousAt.continuousWithinAt
  have hα' : 0 < 1 - α := by linarith
  unfold commitment_Pi
  exact (continuousAt_const.sub (continuousAt_const.mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity))))).add
    ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity))))

/-- The bracket in the derivative of `Π` is a positive multiple of `κ − τ (1 + κ)`. -/
theorem commitment_Pi_lin_eq {α p q τ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hq : 0 < q) :
    (p / (1 - α) + q) * (1 - τ) - q * (α / (1 - α)) * τ =
      (commitment_kappa α p q - τ * (1 + commitment_kappa α p q)) * (α * q / (1 - α)) := by
  have hα' : (1 - α) ≠ 0 := by linarith
  unfold commitment_kappa
  field_simp; ring

/-- `Π` is strictly increasing on `[0, κ/(1+κ)]`. -/
theorem commitment_Pi_strictMonoOn {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) :
    StrictMonoOn (commitment_Pi α p q C)
      (Icc 0 (commitment_kappa α p q / (1 + commitment_kappa α p q))) := by
  have hκ := commitment_kappa_pos hα hα1 hp hq
  have hpk := commitment_peak_lt_one hκ
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (commitment_Pi_continuousOn hα hα1).mono (Icc_subset_Icc le_rfl hpk.2.le)
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := hx.2.trans hpk.2
    rw [(commitment_Pi_hasDerivAt α p q C hα1 hx1).deriv, commitment_Pi_lin_eq hα hα1 hq]
    have h1' : 0 < 1 - x := by linarith
    have hα' : 0 < 1 - α := by linarith
    have hlt : x * (1 + commitment_kappa α p q) < commitment_kappa α p q := by
      have := hx.2; rwa [lt_div_iff₀ (by linarith)] at this
    exact mul_pos (by positivity) (mul_pos (by linarith) (by positivity))

/-- `Π` is strictly decreasing on `[κ/(1+κ), 1]`. -/
theorem commitment_Pi_strictAntiOn {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) :
    StrictAntiOn (commitment_Pi α p q C)
      (Icc (commitment_kappa α p q / (1 + commitment_kappa α p q)) 1) := by
  have hκ := commitment_kappa_pos hα hα1 hp hq
  have hpk := commitment_peak_lt_one hκ
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (commitment_Pi_continuousOn hα hα1).mono (Icc_subset_Icc hpk.1.le le_rfl)
  · intro x hx
    rw [interior_Icc] at hx
    rw [(commitment_Pi_hasDerivAt α p q C hα1 hx.2).deriv, commitment_Pi_lin_eq hα hα1 hq]
    have h1' : 0 < 1 - x := by linarith [hx.2]
    have hα' : 0 < 1 - α := by linarith
    have hlt : commitment_kappa α p q < x * (1 + commitment_kappa α p q) := by
      have := hx.1; rwa [div_lt_iff₀ (by linarith)] at this
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (by linarith) (by positivity))

/-- `κ/(1+κ)` is the unique maximiser of `Π` on `[0, 1]`. -/
theorem commitment_Pi_lt_peak {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hne : τ ≠ commitment_kappa α p q / (1 + commitment_kappa α p q)) :
    commitment_Pi α p q C τ <
      commitment_Pi α p q C (commitment_kappa α p q / (1 + commitment_kappa α p q)) := by
  have hpk := commitment_peak_lt_one (commitment_kappa_pos hα hα1 hp hq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact commitment_Pi_strictMonoOn hα hα1 hp hq ⟨hτ.1, h.le⟩ ⟨hpk.1.le, le_rfl⟩ h
  · exact commitment_Pi_strictAntiOn hα hα1 hp hq ⟨le_rfl, hpk.2.le⟩ ⟨h.le, hτ.2⟩ h

/-- With no factor price manipulation (`p = 0`) the peak is the revenue-maximising `1 − α`. -/
theorem commitment_kappa_peak_zero {α q : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    commitment_kappa α 0 q / (1 + commitment_kappa α 0 q) = 1 - α := by
  unfold commitment_kappa
  have : (1 - α) ≠ 0 := by linarith
  have : α ≠ 0 := hα.ne'
  simp only [zero_div, add_zero, mul_one]
  field_simp; ring

/-- With factor price manipulation (`p > 0`) the peak is strictly above `1 − α`. -/
theorem commitment_kappa_peak_gt {α p q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 < p)
    (hq : 0 < q) : 1 - α < commitment_kappa α p q / (1 + commitment_kappa α p q) := by
  have hκ := commitment_kappa_pos hα hα1 hp.le hq
  rw [lt_div_iff₀ (by linarith)]
  have hα' : (1 - α) ≠ 0 := by linarith
  have e : α * commitment_kappa α p q = (1 - α) + p / q := by
    unfold commitment_kappa; field_simp
  have h1 : 0 < p / q := by positivity
  nlinarith

end CompetitionObjective

section Tangents

/-- Tangent-line form of Bernoulli's inequality for a concave power: for `p ∈ [0, 1]`, `k₀ > 0`
and `k ≥ 0`, `k^p ≤ k₀^p + p k₀^{p−1} (k − k₀)`. -/
theorem commitment_rpow_tangent_le {p k0 k : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk0 : 0 < k0)
    (hk : 0 ≤ k) : k ^ p ≤ k0 ^ p + p * k0 ^ (p - 1) * (k - k0) := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hp0 hp1
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_le_mul_of_nonneg_left hb hpos.le
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

/-- The strict version for `p ∈ (0, 1)` and `k ≠ k₀`. -/
theorem commitment_rpow_tangent_lt {p k0 k : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk0 : 0 < k0)
    (hk : 0 ≤ k) (hne : k ≠ k0) : k ^ p < k0 ^ p + p * k0 ^ (p - 1) * (k - k0) := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hs0 : k / k0 - 1 ≠ 0 := by
    intro h; apply hne; field_simp at h; linarith
  have hb := rpow_one_add_lt_one_add_mul_self hs hs0 hp0 hp1
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_lt_mul_of_pos_left hb hpos
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

/-- Tangent-line form of Bernoulli's inequality for a convex power: for `p ≥ 1`,
`k^p ≥ k₀^p + p k₀^{p−1} (k − k₀)`, strictly if `p > 1` and `k ≠ k₀`. -/
theorem commitment_rpow_tangent_ge {p k0 k : ℝ} (hp : 1 ≤ p) (hk0 : 0 < k0) (hk : 0 ≤ k) :
    k0 ^ p + p * k0 ^ (p - 1) * (k - k0) ≤ k ^ p := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hp
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_le_mul_of_nonneg_left hb hpos.le
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

theorem commitment_rpow_tangent_gt {p k0 k : ℝ} (hp : 1 < p) (hk0 : 0 < k0) (hk : 0 ≤ k)
    (hne : k ≠ k0) : k0 ^ p + p * k0 ^ (p - 1) * (k - k0) < k ^ p := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hs0 : k / k0 - 1 ≠ 0 := by
    intro h; apply hne; field_simp at h; linarith
  have hb := one_add_mul_self_lt_rpow_one_add hs hs0 hp
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_lt_mul_of_pos_left hb hpos
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

/-- The investment problem `max_{k ≥ 0} c k^a − k` with `c > 0`, `a ∈ (0, 1)` has the unique
solution `k* = (c a)^{1/(1−a)}` (the first-order condition `c a k^{a−1} = 1`). -/
theorem commitment_invest_max {a c k : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (hk : 0 ≤ k) (hne : k ≠ (c * a) ^ (1 / (1 - a))) :
    c * k ^ a - k < c * ((c * a) ^ (1 / (1 - a))) ^ a - (c * a) ^ (1 / (1 - a)) := by
  set ks := (c * a) ^ (1 / (1 - a)) with hks
  have hca : 0 < c * a := mul_pos hc ha0
  have hks0 : 0 < ks := Real.rpow_pos_of_pos hca _
  have hfoc : c * a * ks ^ (a - 1) = 1 := by
    rw [hks, ← Real.rpow_mul hca.le]
    have : 1 / (1 - a) * (a - 1) = -1 := by
      have : (1 - a) ≠ 0 := by linarith
      field_simp; ring
    rw [this, Real.rpow_neg_one]; field_simp
  have ht := commitment_rpow_tangent_lt ha0 ha1 hks0 hk hne
  have := mul_lt_mul_of_pos_left ht hc
  nlinarith

theorem commitment_invest_max_le {a c k : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (hk : 0 ≤ k) :
    c * k ^ a - k ≤ c * ((c * a) ^ (1 / (1 - a))) ^ a - (c * a) ^ (1 / (1 - a)) := by
  by_cases h : k = (c * a) ^ (1 / (1 - a))
  · rw [h]
  · exact (commitment_invest_max ha0 ha1 hc hk h).le

/-- The public-good problem `max_{A ≥ 0} c A − d A^φ` with `c, d > 0`, `φ > 1` has the unique
solution `A* = (c/(d φ))^{1/(φ−1)}`. -/
theorem commitment_linPow_max {φ c d A : ℝ} (hφ : 1 < φ) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 ≤ A) (hne : A ≠ (c / (d * φ)) ^ (1 / (φ - 1))) :
    c * A - d * A ^ φ < c * (c / (d * φ)) ^ (1 / (φ - 1)) - d * ((c / (d * φ)) ^ (1 / (φ - 1))) ^ φ
    := by
  set As := (c / (d * φ)) ^ (1 / (φ - 1)) with hAs
  have hcd : 0 < c / (d * φ) := by have : 0 < φ := by linarith
                                   positivity
  have hAs0 : 0 < As := Real.rpow_pos_of_pos hcd _
  have hfoc : d * φ * As ^ (φ - 1) = c := by
    rw [hAs, ← Real.rpow_mul hcd.le]
    have : 1 / (φ - 1) * (φ - 1) = 1 := by
      have : (φ - 1) ≠ 0 := by linarith
      field_simp
    rw [this, Real.rpow_one]; field_simp
  have ht := commitment_rpow_tangent_gt hφ hAs0 hA hne
  have := mul_lt_mul_of_pos_left ht hd
  nlinarith

theorem commitment_linPow_max_le {φ c d A : ℝ} (hφ : 1 < φ) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 ≤ A) :
    c * A - d * A ^ φ ≤ c * (c / (d * φ)) ^ (1 / (φ - 1)) - d * ((c / (d * φ)) ^ (1 / (φ - 1))) ^ φ
    := by
  by_cases h : A = (c / (d * φ)) ^ (1 / (φ - 1))
  · rw [h]
  · exact (commitment_linPow_max hφ hc hd hA h).le

end Tangents

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Inefficient economic institutions: a first pass (Acemoglu, §22.4)

Acemoglu, *Introduction to Modern Economic Growth*, §22.4, MS pp. 964–969, and Exercises
22.12–22.15. The canonical Cobb–Douglas model of §22.3, with the elite choosing at `t = 0` a
constitutional cap `τ̄ ≤ τ̄^H` on future taxes (§22.4.1) or a technology policy `g ∈ {0, 1}`
with `A^m(1) > A^m(0)` (§22.4.2).

The equilibrium objects of §22.3 enter in reduced form, each stated where it is used:
* the elite's per-period payoff when the tax `τ` is anticipated (no holdup) in the competition
  regime of Proposition 22.6 is `commitment_eliteCOM` (the consistent-timing version of (22.24));
  `commitment_eliteCOM_eq_Pi` writes it as `commitment_Pi α p q C`, and
  `commitment_kappa_eq_book` shows that its peak is `τ^COM = κ/(1+κ)` with `κ` exactly (22.29);
* with holdup the tax is set after investment, so the elite's payoff `a + (φ/θ^e) τ Y` is
  strictly increasing in the actual tax (`commitment_holdup_unique_br`).

Results.
* `proposition_22_12`: without holdup or technology adoption the elite's value is weakly
  increasing in the cap, so they prefer `τ̄ = τ̄^H`; `proposition_22_12_competition`: the
  Cobb–Douglas instance (value `Π(min(τ̄, τ^COM))`).
* `proposition_22_13` (= `exercise_22_12`): with holdup the unique MPE tax is the cap, and if
  `τ^COM < τ̄^H` the elite strictly prefer the cap `τ̄ = τ^COM`, which maximises their payoff.
* `proposition_22_14` (= `exercise_22_13`): with technology adoption the MPE tax under a cap
  `c` is `min(c, τ^COM)` whatever the productivity; if the technology-adjusted committed optimum
  `τ^TA` lies below `τ^COM` the elite prefer the cap `τ̄ = τ^TA`.
  `proposition_22_14_instance`: a quadratic adoption cost with pure revenue extraction gives
  `τ^TA = (1−α)/2 < 1 − α = τ^COM`.
* `proposition_22_15`: with zero wages (Condition 22.1 fails) and `φ > 0` the elite prefer
  `g = 1`; `commitment_wage_zero` is the labour-market step (demand below supply).
* `proposition_22_16` (= `exercise_22_14`): factor price manipulation (`φ = 0`, Conditions 22.1
  and 22.2, `τ̄ < 1`): whatever tax the elite set under `g = 1`, they get strictly less than
  under `g = 0`.
* `proposition_22_17` (= `exercise_22_15_1`): political replacement: the elite's value
  `V^e(E) = (π + β η V^e(M)) / (1 − β (1 − η))` is strictly decreasing in the replacement
  probability `η` when `V^e(M) < V^e(E)`, and `η` rises with `A^m`, so they prefer `g = 0`.
  The strict preference needs `V^e(M) < V^e(E)` (see the corrections).
* `exercise_22_15_2`, `exercise_22_15_3`: numerical examples with transfers (`φ > 0`) and with
  capped lump-sum taxes in which the elite still prefer `g = 0`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section PropertyRights

/-- (22.20): the capital–labour ratio `k̂_i(τ) = (β (1−τ))^{1/(1−α)} A_i` chosen by an
entrepreneur of productivity `A_i` when the tax `τ` is anticipated. -/
noncomputable def commitment_capitalLabour (α β A τ : ℝ) : ℝ := (β * (1 - τ)) ^ (1 / (1 - α)) * A

/-- The elite's per-period payoff in the competition regime of Proposition 22.6 as a function of
the anticipated tax `τ` on the middle class, with production-date timing throughout: elite
profits `((1−α)/α) (k^e − k^m(τ)) L̄` (the wage equals the middle class's net revenue per worker)
plus the discounted transfer `β (φ/θ^e) [τ (β(1−τ))^{α/(1−α)} A^m (1 − θ^e L̄)/α + R^N]`. -/
noncomputable def commitment_eliteCOM (α β Ae Am θe Lbar φ RN τ : ℝ) : ℝ :=
  (1 - α) / α * (commitment_capitalLabour α β Ae 0 - commitment_capitalLabour α β Am τ) * Lbar +
    β * (φ / θe) * (τ / α * (β * (1 - τ)) ^ (α / (1 - α)) * Am * (1 - θe * Lbar) + RN)

/-- (22.29): `κ(L̄, θ^e, α, φ) = ((1−α)/α) (1 + θ^e L̄ / ((1 − θ^e L̄) φ))`. -/
noncomputable def commitment_kappaBook (Lbar θe α φ : ℝ) : ℝ :=
  (1 - α) / α * (1 + θe * Lbar / ((1 - θe * Lbar) * φ))

/-- The two coefficients of the reduced form. -/
noncomputable def commitment_pCOM (α β Am Lbar : ℝ) : ℝ :=
  (1 - α) / α * β ^ (1 / (1 - α)) * Am * Lbar

noncomputable def commitment_qCOM (α β Am θe Lbar φ : ℝ) : ℝ :=
  φ / (θe * α) * β ^ (1 / (1 - α)) * Am * (1 - θe * Lbar)

/-- The competition objective is of the reduced form `commitment_Pi`. -/
theorem commitment_eliteCOM_eq_Pi {α β Ae Am θe Lbar φ RN : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {τ : ℝ} (hτ : τ ≤ 1) :
    commitment_eliteCOM α β Ae Am θe Lbar φ RN τ =
      commitment_Pi α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ)
        ((1 - α) / α * commitment_capitalLabour α β Ae 0 * Lbar + β * (φ / θe) * RN) τ := by
  have hα' : 0 < 1 - α := by linarith
  have h1 : 0 ≤ 1 - τ := by linarith
  have e1 : (β * (1 - τ)) ^ (1 / (1 - α)) = β ^ (1 / (1 - α)) * (1 - τ) ^ (1 / (1 - α)) :=
    Real.mul_rpow hβ.le h1
  have e2 : (β * (1 - τ)) ^ (α / (1 - α)) = β ^ (α / (1 - α)) * (1 - τ) ^ (α / (1 - α)) :=
    Real.mul_rpow hβ.le h1
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  unfold commitment_eliteCOM commitment_Pi commitment_pCOM commitment_qCOM
  rw [commitment_capitalLabour, commitment_capitalLabour, e1, e2, e3]
  field_simp
  ring

/-- The peak of the reduced form is `τ^COM`: `commitment_kappa α p q` is exactly (22.29). -/
theorem commitment_kappa_eq_book {α β Am θe Lbar φ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAm : 0 < Am) (hθe : 0 < θe) (hφ : 0 < φ) (hθL : θe * Lbar < 1) :
    commitment_kappa α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ) =
      commitment_kappaBook Lbar θe α φ := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hb : 0 < β ^ (1 / (1 - α)) := by positivity
  have h1 : (1 - θe * Lbar) ≠ 0 := by linarith
  unfold commitment_kappa commitment_pCOM commitment_qCOM commitment_kappaBook
  congr 2
  field_simp

/-- The competition tax `τ^COM = κ/(1+κ)` of (22.28) (before the cap). -/
noncomputable def commitment_tauCOM (Lbar θe α φ : ℝ) : ℝ :=
  commitment_kappaBook Lbar θe α φ / (1 + commitment_kappaBook Lbar θe α φ)

theorem commitment_qCOM_pos {α β Am θe Lbar φ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hAm : 0 < Am)
    (hθe : 0 < θe) (hφ : 0 < φ) (hθL : θe * Lbar < 1) : 0 < commitment_qCOM α β Am θe Lbar φ := by
  unfold commitment_qCOM
  have : 0 < 1 - θe * Lbar := by linarith
  positivity

theorem commitment_pCOM_nonneg {α β Am Lbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAm : 0 < Am) (hL : 0 ≤ Lbar) : 0 ≤ commitment_pCOM α β Am Lbar := by
  unfold commitment_pCOM
  have : 0 < 1 - α := by linarith
  positivity

/-- Acemoglu, Proposition 22.12, MS p. 965 (general form): without holdup or technology
adoption the elite solve the same static problem every period, so a cap `c ≤ τ̄^H` only shrinks
their choice set: if `τ_c` is optimal under the cap `c` and `τ_H` under `τ̄^H`, the elite's value
(stationary, `π/(1−β)`) is no larger under `c`. -/
theorem proposition_22_12 {pE : ℝ → ℝ} {β c τH τc τh : ℝ} (hβ : β < 1) (hc : c ≤ τH)
    (hτc : τc ∈ Icc 0 c) (hτh : ∀ τ ∈ Icc 0 τH, pE τ ≤ pE τh) :
    pE τc / (1 - β) ≤ pE τh / (1 - β) := by
  have h1 : 0 < 1 - β := by linarith
  exact div_le_div_of_nonneg_right (hτh τc ⟨hτc.1, hτc.2.trans hc⟩) h1.le

/-- Acemoglu, Proposition 22.12, Cobb–Douglas competition instance: under a cap `c` the elite
set `min(c, τ^COM)` (`commitment_capped_max`), so their per-period payoff is
`Π(min(c, τ^COM))`, which is weakly increasing in the cap: `τ̄ = τ̄^H` is preferred. -/
theorem proposition_22_12_competition {α p q C c τH : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) (hc : 0 ≤ c) (hcH : c ≤ τH) (hH1 : τH ≤ 1) :
    commitment_Pi α p q C (min c (commitment_kappa α p q / (1 + commitment_kappa α p q))) ≤
      commitment_Pi α p q C (min τH (commitment_kappa α p q / (1 + commitment_kappa α p q))) := by
  set τs := commitment_kappa α p q / (1 + commitment_kappa α p q)
  have hpk := commitment_peak_lt_one (commitment_kappa_pos hα hα1 hp hq)
  by_cases h : min c τs = min τH τs
  · rw [h]
  · exact (commitment_capped_max hpk.1.le hpk.2.le (hc.trans hcH) hH1
      (commitment_Pi_strictMonoOn hα hα1 hp hq) (commitment_Pi_strictAntiOn hα hα1 hp hq)
      ⟨le_min hc hpk.1.le, (min_le_left _ _).trans hcH⟩ h).le

/-- The holdup stage (Proposition 22.8): with investment sunk and middle-class output `Y > 0`,
the elite's current payoff `a + (φ/θ^e) τ Y` is strictly increasing in the tax, so under a cap
`c` their unique best response is `τ = c`. -/
theorem commitment_holdup_unique_br {a φ θe Y c τ : ℝ} (hφ : 0 < φ) (hθe : 0 < θe) (hY : 0 < Y)
    (hτ : τ ∈ Icc 0 c) (hne : τ ≠ c) : a + φ / θe * τ * Y < a + φ / θe * c * Y := by
  have hlt : τ < c := lt_of_le_of_ne hτ.2 hne
  have : 0 < φ / θe := div_pos hφ hθe
  have := mul_lt_mul_of_pos_left hlt this
  nlinarith

/-- Acemoglu, Proposition 22.13, MS p. 965 (Exercise 22.12): consider the holdup game in the
competition regime (Conditions 22.1 and 22.2, `φ > 0`). (1) For any sunk middle-class output
`Y > 0` the elite's unique best response is the cap, so the unique MPE has `τ^m(t) = τ̄^H`.
(2) In an MPE under a cap `c` the anticipated and actual taxes coincide and equal `c`, so the
elite's payoff is the commitment payoff `Π(c)` (the consistent-timing (22.24)); if
`τ^COM < τ̄^H`, the cap `τ̄ = τ^COM` maximises `Π` over all caps in `[0, τ̄^H]` and is strictly
better than no cap. -/
theorem proposition_22_13 {α β Ae Am θe Lbar φ RN τH : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAm : 0 < Am) (hθe : 0 < θe) (hφ : 0 < φ) (hL : 0 ≤ Lbar)
    (hθL : θe * Lbar < 1) (hH1 : τH ≤ 1) :
    (∀ a Y τ, 0 < Y → τ ∈ Icc 0 τH → τ ≠ τH → a + φ / θe * τ * Y < a + φ / θe * τH * Y) ∧
    (commitment_tauCOM Lbar θe α φ < τH →
      commitment_eliteCOM α β Ae Am θe Lbar φ RN τH <
        commitment_eliteCOM α β Ae Am θe Lbar φ RN (commitment_tauCOM Lbar θe α φ) ∧
      ∀ c ∈ Icc 0 τH, commitment_eliteCOM α β Ae Am θe Lbar φ RN c ≤
        commitment_eliteCOM α β Ae Am θe Lbar φ RN (commitment_tauCOM Lbar θe α φ)) := by
  refine ⟨fun a Y τ hY hτ hne => commitment_holdup_unique_br hφ hθe hY hτ hne, fun hlt => ?_⟩
  have hp := commitment_pCOM_nonneg (β := β) (Am := Am) hα hα1 hβ hAm hL
  have hq := commitment_qCOM_pos (α := α) hα hβ hAm hθe hφ hθL
  have hk := commitment_kappa_eq_book hα hα1 hβ hAm hθe hφ hθL
  have hpk := commitment_peak_lt_one (commitment_kappa_pos hα hα1 hp hq)
  have hτc : commitment_tauCOM Lbar θe α φ =
      commitment_kappa α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ) /
        (1 + commitment_kappa α (commitment_pCOM α β Am Lbar)
          (commitment_qCOM α β Am θe Lbar φ)) := by
    rw [hk]; rfl
  have hτc1 : commitment_tauCOM Lbar θe α φ ≤ 1 := by rw [hτc]; exact hpk.2.le
  rw [commitment_eliteCOM_eq_Pi hα hα1 hβ hH1, commitment_eliteCOM_eq_Pi hα hα1 hβ hτc1, hτc]
  refine ⟨commitment_Pi_lt_peak hα hα1 hp hq ⟨hpk.1.le.trans (hτc ▸ hlt.le), hH1⟩
    (by rw [← hτc]; exact hlt.ne'), fun c hc => ?_⟩
  rw [commitment_eliteCOM_eq_Pi hα hα1 hβ (hc.2.trans hH1)]
  by_cases h : c = commitment_kappa α (commitment_pCOM α β Am Lbar)
      (commitment_qCOM α β Am θe Lbar φ) / (1 + commitment_kappa α (commitment_pCOM α β Am Lbar)
        (commitment_qCOM α β Am θe Lbar φ))
  · rw [h]
  · exact (commitment_Pi_lt_peak hα hα1 hp hq ⟨hc.1, hc.2.trans hH1⟩ h).le

/-- Acemoglu, Exercise 22.12, MS p. 1015: prove Proposition 22.13. -/
theorem exercise_22_12 {α β Ae Am θe Lbar φ RN τH : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAm : 0 < Am) (hθe : 0 < θe) (hφ : 0 < φ) (hL : 0 ≤ Lbar)
    (hθL : θe * Lbar < 1) (hH1 : τH ≤ 1) (hlt : commitment_tauCOM Lbar θe α φ < τH) :
    ∀ c ∈ Icc 0 τH, commitment_eliteCOM α β Ae Am θe Lbar φ RN c ≤
      commitment_eliteCOM α β Ae Am θe Lbar φ RN (commitment_tauCOM Lbar θe α φ) :=
  ((proposition_22_13 (Ae := Ae) (RN := RN) hα hα1 hβ hAm hθe hφ hL hθL hH1).2 hlt).2

/-- The competition tax does not depend on the middle class's productivity `A^m` (the ratio
`p/q` is free of `A^m`): this is why, once `A^m` is sunk, the MPE tax is `τ^COM` for every
technology choice. -/
theorem commitment_tauCOM_indep_Am {α β Am Am' θe Lbar φ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAm : 0 < Am) (hAm' : 0 < Am') (hθe : 0 < θe) (hφ : 0 < φ)
    (hθL : θe * Lbar < 1) :
    commitment_kappa α (commitment_pCOM α β Am Lbar) (commitment_qCOM α β Am θe Lbar φ) =
      commitment_kappa α (commitment_pCOM α β Am' Lbar) (commitment_qCOM α β Am' θe Lbar φ) := by
  rw [commitment_kappa_eq_book hα hα1 hβ hAm hθe hφ hθL,
    commitment_kappa_eq_book hα hα1 hβ hAm' hθe hφ hθL]

/-- Acemoglu, Proposition 22.14, MS p. 966 (Exercise 22.13), technology-adoption game. Once the
productivity is sunk the per-period problem is the commitment problem, which rises strictly up
to `τ^COM` and falls after it; so under a cap `c ∈ [0, 1]` the unique MPE tax is
`min(c, τ^COM)` (part 1), and with `c = 1` it is `τ^COM`. Let `W(τ)` be the elite's payoff from
a constant anticipated tax `τ` when the middle class's technology responds to it, and let
`τ^TA ≤ τ^COM` maximise `W` on `[0, 1]`. Then the cap `τ̄ = τ^TA` is optimal among all caps
(part 2), strictly better than no cap if `τ^TA` is the unique maximiser and `τ^TA < τ^COM`
(part 3). -/
theorem proposition_22_14 {Pc W : ℝ → ℝ} {τCOM τTA : ℝ} (h0 : 0 ≤ τCOM) (h1 : τCOM ≤ 1)
    (hinc : StrictMonoOn Pc (Icc 0 τCOM)) (hdec : StrictAntiOn Pc (Icc τCOM 1))
    (hTA : τTA ∈ Icc 0 τCOM) (hW : ∀ τ ∈ Icc (0 : ℝ) 1, W τ ≤ W τTA) :
    (∀ c ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 c, τ ≠ min c τCOM → Pc τ < Pc (min c τCOM)) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, W (min c τCOM) ≤ W (min τTA τCOM)) ∧
    ((∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ τTA → W τ < W τTA) → τTA < τCOM →
      W (min 1 τCOM) < W (min τTA τCOM)) := by
  have hm : min τTA τCOM = τTA := min_eq_left hTA.2
  refine ⟨fun c hc τ hτ hne => commitment_capped_max h0 h1 hc.1 hc.2 hinc hdec hτ hne,
    fun c hc => ?_, fun hstrict hlt => ?_⟩
  · rw [hm]
    exact hW _ ⟨le_min hc.1 h0, (min_le_left _ _).trans hc.2⟩
  · rw [hm, min_eq_right h1]
    exact hstrict τCOM ⟨h0, h1⟩ hlt.ne'

/-- Acemoglu, Exercise 22.13, MS p. 1015: prove Proposition 22.14 (the cap `τ^TA` is optimal). -/
theorem exercise_22_13 {Pc W : ℝ → ℝ} {τCOM τTA : ℝ} (h0 : 0 ≤ τCOM) (h1 : τCOM ≤ 1)
    (hinc : StrictMonoOn Pc (Icc 0 τCOM)) (hdec : StrictAntiOn Pc (Icc τCOM 1))
    (hTA : τTA ∈ Icc 0 τCOM) (hW : ∀ τ ∈ Icc (0 : ℝ) 1, W τ ≤ W τTA) :
    ∀ c ∈ Icc (0 : ℝ) 1, W (min c τCOM) ≤ W (min τTA τCOM) :=
  (proposition_22_14 h0 h1 hinc hdec hTA hW).2.1

/-- With a quadratic adoption cost `Γ(A) = A²/(2γ)` and marginal private return
`M (1−τ)^{1/(1−α)}` per unit of `A`, the middle class's technology choice is
`A(τ) = γ M (1−τ)^{1/(1−α)}` (the first-order condition (22.33) in this case): it is the unique
maximiser of `M (1−τ)^{1/(1−α)} A − A²/(2γ)`. -/
theorem commitment_technology_choice {γ M x A : ℝ} (hγ : 0 < γ) :
    M * x * A - A ^ 2 / (2 * γ) ≤ M * x * (γ * M * x) - (γ * M * x) ^ 2 / (2 * γ) := by
  have : 0 ≤ (A - γ * M * x) ^ 2 / (2 * γ) := by positivity
  have e : M * x * (γ * M * x) - (γ * M * x) ^ 2 / (2 * γ) - (M * x * A - A ^ 2 / (2 * γ)) =
      (A - γ * M * x) ^ 2 / (2 * γ) := by field_simp; ring
  linarith

/-- Acemoglu, Proposition 22.14, a concrete instance (pure revenue extraction, quadratic
adoption cost). The per-period objective is `τ (1−τ)^{α/(1−α)}` times a positive constant, with
peak `τ^COM = 1 − α`; with the technology response `A(τ) ∝ (1−τ)^{1/(1−α)}` the committed
objective is `τ (1−τ)^{(1+α)/(1−α)}`, with unique peak `τ^TA = (1−α)/2 < 1 − α`. So the
hypotheses of `proposition_22_14` hold and the elite strictly prefer the cap `τ̄ = (1−α)/2`. -/
theorem proposition_22_14_instance {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ (1 - α) / 2 →
      commitment_powProd 1 ((1 + α) / (1 - α)) τ <
        commitment_powProd 1 ((1 + α) / (1 - α)) ((1 - α) / 2)) ∧
    (1 - α) / 2 < 1 - α ∧
    StrictMonoOn (commitment_powProd 1 (α / (1 - α))) (Icc 0 (1 - α)) ∧
    StrictAntiOn (commitment_powProd 1 (α / (1 - α))) (Icc (1 - α) 1) := by
  have hα' : 0 < 1 - α := by linarith
  have hpk1 : (1 : ℝ) / (1 + (1 + α) / (1 - α)) = (1 - α) / 2 := by field_simp; ring
  have hpk2 : (1 : ℝ) / (1 + α / (1 - α)) = 1 - α := by field_simp; ring
  have hb1 : 0 < (1 + α) / (1 - α) := by positivity
  have hb2 : 0 < α / (1 - α) := by positivity
  refine ⟨fun τ hτ hne => ?_, by linarith, ?_, ?_⟩
  · have := commitment_powProd_lt_peak one_pos hb1 hτ (by rw [hpk1]; exact hne)
    rwa [hpk1] at this
  · have := commitment_powProd_strictMonoOn one_pos hb2; rwa [hpk2] at this
  · have := commitment_powProd_strictAntiOn one_pos hb2; rwa [hpk2] at this

end PropertyRights

section BlockingDevelopment

/-- Labour market when Condition 22.1 fails (`(θ^e + θ^m) L̄ < 1`): each entrepreneur hires at
most `L̄`, so employment is below the inelastic labour supply `1` at any wage; market clearing
then forces `w = 0`. -/
theorem commitment_wage_zero {θe θm Lbar L : ℝ} (hcond : (θe + θm) * Lbar < 1)
    (hL : L ≤ (θe + θm) * Lbar) : L < 1 := lt_of_le_of_lt hL hcond

/-- Acemoglu, Proposition 22.15, MS p. 967: suppose Condition 22.1 fails (so `w = 0`) and
`φ > 0`. The elite's per-period payoff is `E₀ + A^m M τ (1−τ)^{α/(1−α)}` (own profits, which do
not depend on `A^m`, plus transfers `M > 0` per unit of middle-class productivity); under a cap
`τ̄ ∈ (0, 1]` they tax at `τ_RE = min(τ̄, 1−α)` (Proposition 22.4). The resulting value is
strictly higher with the better technology `A^m(1) > A^m(0)`, so the elite choose `g = 1`. -/
theorem proposition_22_15 {α E0 M A0 A1 τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hM : 0 < M)
    (hA : A0 < A1) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1) :
    E0 + A0 * M * commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) <
      E0 + A1 * M * commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) ∧
    ∀ τ ∈ Icc 0 τbar, E0 + A0 * M * commitment_powProd 1 (α / (1 - α)) τ ≤
      E0 + A0 * M * commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) ∨ A0 < 0 := by
  have hα' : 0 < 1 - α := by linarith
  have hb2 : 0 < α / (1 - α) := by positivity
  have hpk2 : (1 : ℝ) / (1 + α / (1 - α)) = 1 - α := by field_simp; ring
  have hm0 : 0 < min τbar (1 - α) := lt_min hτ0 hα'
  have hm1 : min τbar (1 - α) < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hu := commitment_powProd_pos (a := 1) (b := α / (1 - α)) hm0 hm1
  refine ⟨by nlinarith [mul_pos hM hu], fun τ hτ => ?_⟩
  rcases lt_or_ge A0 0 with h | h
  · exact Or.inr h
  · left
    have hinc := commitment_powProd_strictMonoOn one_pos hb2
    have hdec := commitment_powProd_strictAntiOn one_pos hb2
    rw [hpk2] at hinc hdec
    have hle : commitment_powProd 1 (α / (1 - α)) τ ≤
        commitment_powProd 1 (α / (1 - α)) (min τbar (1 - α)) := by
      by_cases hne : τ = min τbar (1 - α)
      · rw [hne]
      · exact (commitment_capped_max hα'.le (by linarith) hτ0.le hτ1 hinc hdec hτ hne).le
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg h hM.le)
    nlinarith

/-- The elite's factor-price-manipulation payoff (`φ = 0`, Condition 22.1 holds): profits
`K (A^e − min(A^e, (1−τ)^{1/(1−α)} A^m))`, where `K > 0` collects `((1−α)/α) β^{1/(1−α)} L̄`;
the wage is set by the less productive group's net productivity (Proposition 22.3). -/
noncomputable def commitment_eliteFPM (α K Ae Am τ : ℝ) : ℝ :=
  K * (Ae - min Ae ((1 - τ) ^ (1 / (1 - α)) * Am))

/-- Acemoglu, Proposition 22.16, MS p. 968 (Exercise 22.14): suppose Condition 22.1 holds,
`φ = 0`, `τ̄ < 1` and Condition 22.2 holds with `A^m(0)`: `A^e > (1−τ̄)^{1/(1−α)} A^m(0)`.
Under `g = 0` the elite's best tax is `τ̄` (part 1); and under `g = 1` (productivity
`A^m(1) > A^m(0)`) every tax `τ ∈ [0, τ̄]` gives them strictly less than they get under `g = 0`
(part 2). Hence in any MPE or SPE the elite choose `g = 0`. -/
theorem proposition_22_16 {α K Ae A0 A1 τbar : ℝ} (hα1 : α < 1) (hK : 0 < K) (hA0 : 0 < A0)
    (hA : A0 < A1) (hτ1 : τbar < 1) (hcond : (1 - τbar) ^ (1 / (1 - α)) * A0 < Ae) :
    (∀ τ ∈ Icc 0 τbar, commitment_eliteFPM α K Ae A0 τ ≤ commitment_eliteFPM α K Ae A0 τbar) ∧
    ∀ τ ∈ Icc 0 τbar, commitment_eliteFPM α K Ae A1 τ < commitment_eliteFPM α K Ae A0 τbar := by
  have hα0 : 0 < 1 - α := by linarith
  have hα' : 0 < 1 / (1 - α) := by positivity
  have hpos : 0 < (1 - τbar) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (by linarith) _
  have hmono : ∀ τ ∈ Icc 0 τbar, (1 - τbar) ^ (1 / (1 - α)) ≤ (1 - τ) ^ (1 / (1 - α)) :=
    fun τ hτ => Real.rpow_le_rpow (by linarith) (by linarith [hτ.2]) hα'.le
  constructor
  · intro τ hτ
    unfold commitment_eliteFPM
    have h1 := mul_le_mul_of_nonneg_right (hmono τ hτ) hA0.le
    have : min Ae ((1 - τbar) ^ (1 / (1 - α)) * A0) ≤ min Ae ((1 - τ) ^ (1 / (1 - α)) * A0) :=
      min_le_min le_rfl h1
    nlinarith
  · intro τ hτ
    unfold commitment_eliteFPM
    rw [min_eq_right hcond.le]
    have h1 : (1 - τbar) ^ (1 / (1 - α)) * A0 < (1 - τ) ^ (1 / (1 - α)) * A1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hA hpos)
        (mul_le_mul_of_nonneg_right (hmono τ hτ) (hA0.trans hA).le)
    have : (1 - τbar) ^ (1 / (1 - α)) * A0 < min Ae ((1 - τ) ^ (1 / (1 - α)) * A1) :=
      lt_min hcond h1
    nlinarith

/-- Acemoglu, Exercise 22.14, MS p. 1015: prove Proposition 22.16. -/
theorem exercise_22_14 {α K Ae A0 A1 τbar : ℝ} (hα1 : α < 1) (hK : 0 < K) (hA0 : 0 < A0)
    (hA : A0 < A1) (hτ1 : τbar < 1) (hcond : (1 - τbar) ^ (1 / (1 - α)) * A0 < Ae) :
    ∀ τ ∈ Icc 0 τbar, commitment_eliteFPM α K Ae A1 τ < commitment_eliteFPM α K Ae A0 τbar :=
  (proposition_22_16 hα1 hK hA0 hA hτ1 hcond).2

/-- The elite's value in the political replacement model when in power:
`V^e(E) = (π + β η V^e(M)) / (1 − β (1 − η))`, the solution of
`V = π + β ((1 − η) V + η V^e(M))`. -/
noncomputable def commitment_VE (β pE η VM : ℝ) : ℝ := (pE + β * η * VM) / (1 - β * (1 - η))

theorem commitment_VE_rec {β pE η VM : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) (hη0 : 0 ≤ η) :
    commitment_VE β pE η VM = pE + β * ((1 - η) * commitment_VE β pE η VM + η * VM) := by
  have h : 0 < 1 - β * (1 - η) := by nlinarith [mul_nonneg hβ0 hη0]
  unfold commitment_VE
  field_simp
  ring

/-- `V^e(E) > V^e(M)` is equivalent to `V^e(M) < π/(1−β)`: the elite gain from staying in power
exactly when their payoff under middle-class rule is below their payoff from permanent power. -/
theorem commitment_VE_gt_iff {β pE η VM : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) (hη0 : 0 ≤ η) :
    VM < commitment_VE β pE η VM ↔ VM * (1 - β) < pE := by
  have h : 0 < 1 - β * (1 - η) := by nlinarith [mul_nonneg hβ0 hη0]
  unfold commitment_VE
  rw [lt_div_iff₀ h]
  constructor <;> intro hh <;> nlinarith

/-- `V^e(E)` is strictly decreasing in the replacement probability when `V^e(M) (1−β) < π`. -/
theorem commitment_VE_strictAnti {β pE VM : ℝ} (hβ0 : 0 < β) (hβ : β < 1)
    (hVM : VM * (1 - β) < pE) :
    StrictAntiOn (fun η => commitment_VE β pE η VM) (Icc 0 1) := by
  intro η₁ h₁ η₂ h₂ hlt
  have d1 : 0 < 1 - β * (1 - η₁) := by nlinarith [mul_nonneg hβ0.le h₁.1]
  have d2 : 0 < 1 - β * (1 - η₂) := by nlinarith [mul_nonneg hβ0.le h₂.1]
  simp only [commitment_VE]
  rw [div_lt_div_iff₀ d2 d1]
  have : 0 < (η₂ - η₁) * β * (pE - VM * (1 - β)) := by
    apply mul_pos (mul_pos (by linarith) hβ0); linarith
  nlinarith

/-- Acemoglu, Proposition 22.17, MS p. 968 (Exercise 22.15(1)): political replacement with
Condition 22.1 failing and `φ = 0`. The elite's per-period payoff `π` (own profits) does not
depend on `A^m`; the replacement probability is `η(θ^m C^m)` with `η` strictly increasing and
middle-class net income `C^m = c A^m`, `c > 0` (positive at any tax `τ̄ < 1`). With
`A^m(1) > A^m(0)` the replacement probability is higher under `g = 1`, so, provided the elite
lose from replacement (`V^e(M) < V^e(E)`, equivalently `V^e(M)(1−β) < π`), they strictly prefer
`g = 0`. -/
theorem proposition_22_17 {β pE VM θm c A0 A1 : ℝ} {η : ℝ → ℝ} (hβ0 : 0 < β) (hβ : β < 1)
    (hVM : VM * (1 - β) < pE) (hη : StrictMono η) (hηr : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hθm : 0 < θm) (hc : 0 < c) (hA : A0 < A1) :
    commitment_VE β pE (η (θm * (c * A1))) VM < commitment_VE β pE (η (θm * (c * A0))) VM := by
  apply commitment_VE_strictAnti hβ0 hβ hVM (hηr _) (hηr _)
  apply hη
  have := mul_lt_mul_of_pos_left hA hc
  exact mul_lt_mul_of_pos_left this hθm

/-- Acemoglu, Exercise 22.15(1), MS p. 1015: prove Proposition 22.17. -/
theorem exercise_22_15_1 {β pE VM θm c A0 A1 : ℝ} {η : ℝ → ℝ} (hβ0 : 0 < β) (hβ : β < 1)
    (hVM : VM * (1 - β) < pE) (hη : StrictMono η) (hηr : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hθm : 0 < θm) (hc : 0 < c) (hA : A0 < A1) :
    commitment_VE β pE (η (θm * (c * A1))) VM < commitment_VE β pE (η (θm * (c * A0))) VM :=
  proposition_22_17 hβ0 hβ hVM hη hηr hθm hc hA

/-- Acemoglu, Exercise 22.15(2), MS p. 1015: with `φ > 0` the better technology raises the
elite's per-period payoff (`π(1) = 11/10 > π(0) = 1`, the extra transfers) but also the
replacement probability (`η(1) = 1/2 > η(0) = 0`); with `β = 1/2` and `V^e(M) = 0` the elite's
value is `22/15` under `g = 1` and `2` under `g = 0`, so they still prefer `g = 0`. -/
theorem exercise_22_15_2 :
    commitment_VE (1 / 2) (11 / 10) (1 / 2) 0 = 22 / 15 ∧ commitment_VE (1 / 2) 1 0 0 = 2 ∧
      commitment_VE (1 / 2) (11 / 10) (1 / 2) 0 < commitment_VE (1 / 2) 1 0 0 := by
  unfold commitment_VE; norm_num

/-- Acemoglu, Exercise 22.15(3), MS p. 1015: lump-sum taxes capped at a fraction `s` of
middle-class income `y(g)` (`y(0) = 1`, `y(1) = 2`, `s = 1/2`): the elite's payoff is their
own profit `1` plus `s y(g)`, and the replacement probability is `η = C^m/4` with
`C^m = (1 − s) y(g)`. With `β = 9/10` and `V^e(M) = 0`, the elite's value is `120/17` under
`g = 0` (`η = 1/8`) and `80/13` under `g = 1` (`η = 1/4`): they still prefer `g = 0`. -/
theorem exercise_22_15_3 :
    commitment_VE (9 / 10) (1 + 1 / 2 * 1) ((1 - 1 / 2) * 1 / 4) 0 = 120 / 17 ∧
      commitment_VE (9 / 10) (1 + 1 / 2 * 2) ((1 - 1 / 2) * 2 / 4) 0 = 80 / 13 ∧
      commitment_VE (9 / 10) (1 + 1 / 2 * 2) ((1 - 1 / 2) * 2 / 4) 0 <
        commitment_VE (9 / 10) (1 + 1 / 2 * 1) ((1 - 1 / 2) * 1 / 4) 0 := by
  unfold commitment_VE; norm_num

end BlockingDevelopment

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Distributional conflict and growth with concave preferences (Acemoglu, §22.5*)

Acemoglu, *Introduction to Modern Economic Growth*, §22.5, MS pp. 969–975, and Exercises
22.16–22.18. Entrepreneurs and the elite have a strictly increasing, strictly concave utility
`U`; there are no financial markets, the elite cannot save, and capital fully depreciates.

The two recursive problems are parametric dynamic programs, conditioned on an arbitrary
best-response function `κ(k, τ, τ')` of the other entrepreneurs and an arbitrary elite policy
function `P(k)`. They are built as `LeanEconomics.DynamicProgram`s (bounded continuous reward on
a compact state space, Blackwell contraction, Berge's maximum theorem).

* `equation_22_35`: the Euler equation `U'(C_t) = β (1 − τ_{t+1}) f'(k_{t+1}) U'(C_{t+1})` at an
  interior optimum.
* `persistence_entrepreneurDP`: the problem (22.36)–(22.37), state `(k_i, k, τ, τ') ∈
  [0, k̄]² × [0, 1]²`, choice `k' ∈ [0, k̄]`, consumption `(1−τ) f(k_i) − k' − w(k, τ)`, next
  state `(k', κ(k, τ, τ'), τ', P(κ(k, τ, τ')))`.
* `proposition_22_18` (= `exercise_22_16`): for any continuous `κ` and `P`, the value function
  `V` exists, is the unique bounded continuous solution of (22.36), is continuous in all its
  arguments, and an optimal `k'` exists; `proposition_22_18_policy`: if moreover `U` is
  increasing and strictly concave and `f` concave, `V` is concave in own capital `k_i` and the
  optimal `k'(k_i, k, τ, τ')` is unique and continuous in all four arguments.
* `persistence_eliteDP`: the elite's problem (22.38), state `(k, τ)`, choice `τ' ∈ [0, 1]`;
  `proposition_22_19` (= `exercise_22_17`): `W` is uniquely defined and continuous.
* `equation_22_38_foc`, `equation_22_38_envelope_k`, `equation_22_38_envelope_tau`,
  `equation_22_38_euler`: the elite's first-order condition, the (corrected) envelope
  conditions and the combined condition, under the book's differentiability assumptions;
  `equation_22_38_envelope_printed_false`: the printed envelope condition for `W₁` (with
  `W₂ κ₁` in the continuation term) is false.
* `exercise_22_18`: log utility, `Y = A K^α`, yeoman producers: entrepreneurs save the fraction
  `αβ` of net output whatever the future taxes (budget and Euler equation verified), and the
  elite's Bellman equation `V(K) = max_τ ln(τ A K^α) + β V(αβ (1−τ) A K^α)` is solved by
  `V(K) = a + (α/(1−αβ)) ln K` with the unique optimal tax `τ = 1 − αβ` (guess and verify).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real LeanEconomics BoundedContinuousFunction
open scoped NNReal

section Euler

/-- Acemoglu, (22.35), MS p. 970: if `k'` is an interior maximiser of
`x ↦ U(C₀ − x) + β U((1 − τ') f(x) + Z)` (the terms of the entrepreneur's sequence problem that
involve `k_{t+1}`) and `U`, `f` are differentiable, then
`U'(C_t) = β (1 − τ') f'(k') U'(C_{t+1})` with `C_t = C₀ − k'`, `C_{t+1} = (1−τ') f(k') + Z`. -/
theorem equation_22_35 {U f : ℝ → ℝ} {β τ' C0 Z k' : ℝ}
    (hU1 : DifferentiableAt ℝ U (C0 - k')) (hU2 : DifferentiableAt ℝ U ((1 - τ') * f k' + Z))
    (hf : DifferentiableAt ℝ f k')
    (hmax : IsLocalMax (fun x => U (C0 - x) + β * U ((1 - τ') * f x + Z)) k') :
    deriv U (C0 - k') = β * (1 - τ') * deriv f k' * deriv U ((1 - τ') * f k' + Z) := by
  have h1 : HasDerivAt (fun x => U (C0 - x)) (deriv U (C0 - k') * (-1)) k' :=
    hU1.hasDerivAt.comp k' ((hasDerivAt_id k').const_sub C0)
  have h2 : HasDerivAt (fun x => U ((1 - τ') * f x + Z))
      (deriv U ((1 - τ') * f k' + Z) * ((1 - τ') * deriv f k')) k' :=
    hU2.hasDerivAt.comp k' ((hf.hasDerivAt.const_mul (1 - τ')).add_const Z)
  have := hmax.hasDerivAt_eq_zero (h1.add (h2.const_mul β))
  linarith

end Euler

section Entrepreneur

/-- Capital (and capital–labour ratio) values `[0, k̄]`. -/
abbrev persistence_I (kb : ℝ) : Type := ↥(Icc (0 : ℝ) kb)

/-- Tax rates `[0, 1]`. -/
abbrev persistence_J : Type := ↥(Icc (0 : ℝ) 1)

/-- The entrepreneur's state `(k_i, k, τ, τ')`. -/
abbrev persistence_S (kb : ℝ) : Type :=
  persistence_I kb × persistence_I kb × persistence_J × persistence_J

/-- Consumption (22.37) of an entrepreneur at state `s` choosing `k'`:
`(1 − τ) f(k_i) − k' − w(k, τ)` (the book divides by `θ^m`; that constant is absorbed in `w`
and `f`). -/
def persistence_cons {kb : ℝ} (f : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : persistence_S kb)
    (a : persistence_I kb) : ℝ :=
  (1 - s.2.2.1.val) * f s.1.val - a.val - w s.2.1.val s.2.2.1.val

/-- The entrepreneur's next state: `(k', κ(k, τ, τ'), τ', P(κ(k, τ, τ')))`. -/
def persistence_next {kb : ℝ}
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (s : persistence_S kb) (a : persistence_I kb) :
    persistence_S kb :=
  (a, κ (s.2.1, s.2.2.1, s.2.2.2), s.2.2.2, P (κ (s.2.1, s.2.2.1, s.2.2.2)))

/-- Acemoglu, (22.36)–(22.37), MS p. 972: the entrepreneur's problem as a dynamic program,
for given continuous `U`, `f`, `w`, best-response function `κ` and elite policy `P`. -/
noncomputable def persistence_entrepreneurDP (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P) :
    DynamicProgram (persistence_S kb) (persistence_I kb) where
  feasible _ := univ
  isCompact_feasible _ := isCompact_univ
  feasible_nonempty _ := ⟨⟨0, le_rfl, hkb⟩, trivial⟩
  upperHemicontinuous_feasible := upperHemicontinuous_const _
  lowerHemicontinuous_feasible := lowerHemicontinuous_const _
  reward := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => U (persistence_cons f w p.1 p.2), by
      have hw' : Continuous fun p : persistence_S kb × persistence_I kb =>
          w p.1.2.1.val p.1.2.2.1.val :=
        hw.comp ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
          continuous_fst))).prodMk (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
      unfold persistence_cons
      exact hU.comp ((((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))))).mul
        (hf.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).sub
        (continuous_subtype_val.comp continuous_snd)).sub hw')⟩
  transition := ⟨fun p => persistence_next κ P p.1 p.2, by
    have hk : Continuous fun p : persistence_S kb × persistence_I kb =>
        κ (p.1.2.1, p.1.2.2.1, p.1.2.2.2) :=
      hκ.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
    unfold persistence_next
    exact continuous_snd.prodMk (hk.prodMk
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        (hP.comp hk)))⟩
  discount := ⟨β, hβ0⟩
  discount_lt_one := by
    exact hβ1

/-- Acemoglu, Proposition 22.18, MS p. 973 (Exercise 22.16), existence part, with the missing
hypothesis added: `κ` and `P` continuous (the book says "for any `κ(·)` and `P(·)`"; without
continuity the right-hand side of (22.36) need not be continuous in the state). Then the value
function `V` solves (22.36), is the unique bounded continuous solution, is continuous in all its
arguments `(k_i, k, τ, τ')`, and an optimal `k'` exists at every state. -/
theorem proposition_22_18 (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P) :
    let D := persistence_entrepreneurDP kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP
    D.bellman D.valueFunction = D.valueFunction ∧
    (∀ v, D.bellman v = v → v = D.valueFunction) ∧ Continuous D.valueFunction ∧
    ∀ s, ∃ a, D.valueFunction s = U (persistence_cons f w s a) +
      β * D.valueFunction (persistence_next κ P s a) := by
  intro D
  refine ⟨D.bellman_valueFunction, fun v hv => D.eq_valueFunction hv,
    D.valueFunction.continuous, fun s => ?_⟩
  obtain ⟨a, -, ha⟩ := D.exists_optimal_policy s
  exact ⟨a, ha⟩

/-- Acemoglu, Exercise 22.16, MS p. 1015: prove Proposition 22.18 (existence and uniqueness). -/
theorem exercise_22_16 (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P) :
    let D := persistence_entrepreneurDP kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP
    ∀ v, D.bellman v = v → v = D.valueFunction :=
  (proposition_22_18 kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP).2.1

/-- The slice through own capital: `e ↦ (proj e, k, τ, τ')`. -/
noncomputable def persistence_slice {kb : ℝ} (hkb : 0 ≤ kb)
    (i : persistence_I kb × persistence_J × persistence_J) (e : ℝ) : persistence_S kb :=
  (projIcc 0 kb hkb e, i)

/-- Acemoglu, Proposition 22.18, MS p. 973, policy part, with the hypotheses that make it true:
`U` increasing and strictly concave, `f` concave on `[0, k̄]`. Then (1) `V` is concave in own
capital `k_i` for every `(k, τ, τ')`; (2) the optimal `k'` is unique at every state, and (3) the
optimal policy `k'(k_i, k, τ, τ')` is continuous in all its arguments (Berge's theorem with a
singleton argmax). -/
theorem proposition_22_18_policy (kb β : ℝ) (hkb : 0 ≤ kb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U f : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (P : persistence_I kb → persistence_J) (hU : Continuous U) (hf : Continuous f)
    (hw : Continuous (Function.uncurry w)) (hκ : Continuous κ) (hP : Continuous P)
    (hUm : Monotone U) (hUc : StrictConcaveOn ℝ univ U) (hfc : ConcaveOn ℝ (Icc 0 kb) f) :
    let D := persistence_entrepreneurDP kb β hkb hβ0 hβ1 U f w κ P hU hf hw hκ hP
    (∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => D.valueFunction (persistence_slice hkb i e)) ∧
    ∃ pol : persistence_S kb → persistence_I kb, Continuous pol ∧
      ∀ s a, D.objective D.valueFunction s a ≤ D.objective D.valueFunction s (pol s) ∧
        (D.objective D.valueFunction s a = D.objective D.valueFunction s (pol s) → a = pol s) := by
  intro D
  -- the objective in terms of the real choice `x`
  have hobj : ∀ (v : persistence_S kb →ᵇ ℝ) s a, D.objective v s a =
      U (persistence_cons f w s a) + β * v (persistence_next κ P s a) := fun _ _ _ => rfl
  have hproj : ∀ a : persistence_I kb, projIcc 0 kb hkb a.val = a := fun a => projIcc_val _ a
  -- the Bellman operator preserves concavity along own-capital slices
  have hT : ∀ v : persistence_S kb →ᵇ ℝ,
      (∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => v (persistence_slice hkb i e)) →
      ∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => (D.bellman v) (persistence_slice hkb i e) := by
    intro v hv i
    refine ⟨convex_Icc 0 kb, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨ax, -, hax, -⟩ := D.exists_optimal_action v (persistence_slice hkb i x)
    obtain ⟨ay, -, hay, -⟩ := D.exists_optimal_action v (persistence_slice hkb i y)
    have hmix : a * ax.val + b * ay.val ∈ Icc (0 : ℝ) kb := by
      constructor
      · have := ax.2.1; have := ay.2.1; positivity
      · have := ax.2.2; have := ay.2.2; nlinarith
    set am : persistence_I kb := ⟨a * ax.val + b * ay.val, hmix⟩
    have hle : D.objective v (persistence_slice hkb i (a • x + b • y)) am ≤
        D.bellman v (persistence_slice hkb i (a • x + b • y)) := D.le_bellmanFn v trivial
    dsimp only
    rw [hax, hay]
    refine le_trans ?_ hle
    simp only [smul_eq_mul, hobj]
    -- consumption is jointly concave in `(k_i, k')`
    have hxm : a * x + b * y ∈ Icc (0 : ℝ) kb := (convex_Icc 0 kb) hx hy ha hb hab
    have hc : a * persistence_cons f w (persistence_slice hkb i x) ax +
        b * persistence_cons f w (persistence_slice hkb i y) ay ≤
        persistence_cons f w (persistence_slice hkb i (a * x + b * y)) am := by
      unfold persistence_cons persistence_slice
      simp only [projIcc_of_mem _ hx, projIcc_of_mem _ hy, projIcc_of_mem _ hxm, am]
      have hf' := hfc.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hf'
      have h1τ : 0 ≤ 1 - i.2.1.val := by linarith [i.2.1.2.2]
      have := mul_le_mul_of_nonneg_left hf' h1τ
      have hab' : b = 1 - a := by linarith
      subst hab'
      nlinarith
    have hU1 := hUc.concaveOn.2 (mem_univ (persistence_cons f w (persistence_slice hkb i x) ax))
      (mem_univ (persistence_cons f w (persistence_slice hkb i y) ay)) ha hb hab
    simp only [smul_eq_mul] at hU1
    have hU2 := hUm hc
    -- the continuation value is concave in the choice
    have hnext : ∀ (z : ℝ) (az : persistence_I kb), persistence_next κ P
        (persistence_slice hkb i z) az = persistence_slice hkb
          (κ (i.1, i.2.1, i.2.2), i.2.2, P (κ (i.1, i.2.1, i.2.2))) az.val := by
      intro z az
      unfold persistence_next persistence_slice; rw [hproj]
    have hv' := (hv (κ (i.1, i.2.1, i.2.2), i.2.2, P (κ (i.1, i.2.1, i.2.2)))).2 ax.2 ay.2 ha hb
      hab
    simp only [smul_eq_mul] at hv'
    simp only [hnext]
    have hβv := mul_le_mul_of_nonneg_left hv' hβ0
    nlinarith
  have hconc : ∀ i, ConcaveOn ℝ (Icc 0 kb) fun e => D.valueFunction (persistence_slice hkb i e) :=
    Blackwell.forall_concaveOn_valueFunction (convex_Icc 0 kb)
      (persistence_slice hkb) D.blackwell D.discount_lt_one hT
  refine ⟨hconc, ?_⟩
  -- uniqueness of the maximiser: the objective is strictly concave in the choice
  have huniq : ∀ s (a₁ a₂ : persistence_I kb),
      (∀ a, D.objective D.valueFunction s a ≤ D.objective D.valueFunction s a₁) →
      D.objective D.valueFunction s a₂ = D.objective D.valueFunction s a₁ → a₂ = a₁ := by
    intro s a₁ a₂ hmax heq
    by_contra hne
    have hne' : a₁.val ≠ a₂.val := fun h => hne (Subtype.ext h).symm
    have hmix : (1 / 2 : ℝ) * a₁.val + 1 / 2 * a₂.val ∈ Icc (0 : ℝ) kb := by
      constructor
      · have := a₁.2.1; have := a₂.2.1; positivity
      · have := a₁.2.2; have := a₂.2.2; linarith
    set am : persistence_I kb := ⟨1 / 2 * a₁.val + 1 / 2 * a₂.val, hmix⟩
    have h := hmax am
    rw [hobj, hobj] at h heq
    -- strict concavity of `U` in consumption
    have hcm : persistence_cons f w s am = 1 / 2 * persistence_cons f w s a₁ +
        1 / 2 * persistence_cons f w s a₂ := by
      unfold persistence_cons; simp only [am]; ring
    have hcne : persistence_cons f w s a₁ ≠ persistence_cons f w s a₂ := by
      unfold persistence_cons; intro h'; apply hne'; linarith
    have hUs := hUc.2 (mem_univ _) (mem_univ _) hcne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hUs
    rw [← hcm] at hUs
    -- concavity of the continuation value in the choice
    have hnext : ∀ az : persistence_I kb, persistence_next κ P s az = persistence_slice hkb
        (κ (s.2.1, s.2.2.1, s.2.2.2), s.2.2.2, P (κ (s.2.1, s.2.2.1, s.2.2.2))) az.val := by
      intro az; unfold persistence_next persistence_slice; rw [hproj]
    have hv := (hconc (κ (s.2.1, s.2.2.1, s.2.2.2), s.2.2.2, P (κ (s.2.1, s.2.2.1, s.2.2.2)))).2
      a₁.2 a₂.2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hv
    simp only [hnext] at h heq
    have : (1 / 2 : ℝ) * a₁.val + 1 / 2 * a₂.val = am.val := rfl
    rw [this] at hv
    have hβv := mul_le_mul_of_nonneg_left hv hβ0
    nlinarith
  -- the policy
  choose pol hpol using fun s => D.exists_optimal_action D.valueFunction s
  refine ⟨pol, ?_, fun s a => ⟨(hpol s).2.2 a trivial, fun heq => huniq s (pol s) a
    (fun a' => (hpol s).2.2 a' trivial) heq⟩⟩
  apply continuous_of_upperHemicontinuous_singleton (D.upperHemicontinuous_argmax D.valueFunction)
  intro s
  ext a
  simp only [argmax, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨-, ha⟩
    apply huniq s (pol s) a (fun a' => (hpol s).2.2 a' trivial)
    exact le_antisymm ((hpol s).2.2 a trivial) (ha (mem_univ (pol s)))
  · rintro rfl
    exact ⟨trivial, fun a' _ => (hpol s).2.2 a' trivial⟩

/-- Non-vacuity of `proposition_22_18_policy`: `U(c) = −exp(−c)` is increasing and strictly
concave, `f(k) = k` is concave, with any continuous `w`, `κ`, `P`. -/
theorem proposition_22_18_instance :
    Monotone (fun c : ℝ => -Real.exp (-c)) ∧ StrictConcaveOn ℝ univ (fun c : ℝ => -Real.exp (-c)) ∧
    ConcaveOn ℝ (Icc 0 1) (fun k : ℝ => k) := by
  refine ⟨fun x y h => by simp only [neg_le_neg_iff]; exact Real.exp_le_exp.2 (by linarith), ?_,
    concaveOn_id (convex_Icc 0 1)⟩
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have h := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) (by intro h; apply hxy; linarith)
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * -x + b * -y = -(a * x + b * y) := by ring
  rw [e] at h
  linarith

end Entrepreneur

section Elite

/-- The elite's state `(k, τ)`. -/
abbrev persistence_T (kb : ℝ) : Type := persistence_I kb × persistence_J

/-- Acemoglu, (22.38), MS p. 974: the elite's problem
`W(k, τ | κ) = max_{τ'} U(τ f(k)) + β W(κ(k, τ, τ'), τ' | κ)` as a dynamic program (elite of
size one, no saving). -/
noncomputable def persistence_eliteDP (kb β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (U f : ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (hU : Continuous U) (hf : Continuous f) (hκ : Continuous κ) :
    DynamicProgram (persistence_T kb) persistence_J where
  feasible _ := univ
  isCompact_feasible _ := isCompact_univ
  feasible_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩, trivial⟩
  upperHemicontinuous_feasible := upperHemicontinuous_const _
  lowerHemicontinuous_feasible := lowerHemicontinuous_const _
  reward := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => U (p.1.2.val * f p.1.1.val), hU.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (hf.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))⟩
  transition := ⟨fun p => (κ (p.1.1, p.1.2, p.2), p.2),
    (hκ.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).prodMk continuous_snd⟩
  discount := ⟨β, hβ0⟩
  discount_lt_one := hβ1

/-- Acemoglu, Proposition 22.19, MS p. 974 (Exercise 22.17): for a continuous best-response
function `κ` (missing hypothesis: the book allows any `κ`) and continuous `U` on the relevant
consumption range (so `U(0)` must be finite, which fails for `U = ln`), the elite's value
function `W` of (22.38) is the unique bounded continuous solution and is continuous in
`(k, τ)`; an optimal announced tax `τ'` exists at every state. -/
theorem proposition_22_19 (kb β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (U f : ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (hU : Continuous U) (hf : Continuous f) (hκ : Continuous κ) :
    let D := persistence_eliteDP kb β hβ0 hβ1 U f κ hU hf hκ
    D.bellman D.valueFunction = D.valueFunction ∧
    (∀ v, D.bellman v = v → v = D.valueFunction) ∧ Continuous D.valueFunction ∧
    ∀ s : persistence_T kb, ∃ τ' : persistence_J, D.valueFunction s =
      U (s.2.val * f s.1.val) + β * D.valueFunction (κ (s.1, s.2, τ'), τ') := by
  intro D
  refine ⟨D.bellman_valueFunction, fun v hv => D.eq_valueFunction hv,
    D.valueFunction.continuous, fun s => ?_⟩
  obtain ⟨a, -, ha⟩ := D.exists_optimal_policy s
  exact ⟨a, ha⟩

/-- Acemoglu, Exercise 22.17, MS p. 1015: prove Proposition 22.19. -/
theorem exercise_22_17 (kb β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (U f : ℝ → ℝ)
    (κ : persistence_I kb × persistence_J × persistence_J → persistence_I kb)
    (hU : Continuous U) (hf : Continuous f) (hκ : Continuous κ) :
    let D := persistence_eliteDP kb β hβ0 hβ1 U f κ hU hf hκ
    ∀ v, D.bellman v = v → v = D.valueFunction :=
  (proposition_22_19 kb β hβ0 hβ1 U f κ hU hf hκ).2.1

/-- Acemoglu, MS p. 974, the elite's first-order condition: if the announced tax `τ'₀` is an
interior (local) maximiser of `τ' ↦ U(τ f(k)) + β W(κ(k, τ, τ'), τ')`, `W` is differentiable at
`(κ(k, τ, τ'₀), τ'₀)` with partial derivatives `W₁ = L(1, 0)`, `W₂ = L(0, 1)`, and `κ` has
derivative `κ₃` in `τ'`, then `W₂ + W₁ κ₃ = 0` (for `β > 0`). -/
theorem equation_22_38_foc {U f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ}
    {β k τ τ' κ3 : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} (hβ : 0 < β)
    (hW : HasFDerivAt (fun p : ℝ × ℝ => W p.1 p.2) L (κ k τ τ', τ'))
    (hκ : HasDerivAt (κ k τ) κ3 τ')
    (hmax : IsLocalMax (fun t => U (τ * f k) + β * W (κ k τ t) t) τ') :
    L (0, 1) + L (1, 0) * κ3 = 0 := by
  have hpath : HasDerivAt (fun t => (κ k τ t, t)) (κ3, 1) τ' := hκ.prodMk (hasDerivAt_id τ')
  have hcomp : HasDerivAt (fun t => W (κ k τ t) t) (L (κ3, 1)) τ' := by
    have := HasFDerivAt.comp_hasDerivAt (f := fun t => (κ k τ t, t)) τ' hW hpath
    exact this
  have hd := (hcomp.const_mul β).const_add (U (τ * f k))
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hL : L (κ3, 1) = L (1, 0) * κ3 + L (0, 1) := by
    have : ((κ3, 1) : ℝ × ℝ) = κ3 • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [this, L.map_add, L.map_smul, smul_eq_mul]; ring
  rw [hL] at h0
  have : β * (L (1, 0) * κ3 + L (0, 1)) = 0 := h0
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hβ.ne'
  · linarith

/-- Acemoglu, MS p. 974, the envelope condition for `W₁`, corrected. Suppose that at every
capital `x` near `k` announcing `τ'₀` is feasible, so
`W(x, τ) ≥ U(τ f(x)) + β W(κ(x, τ, τ'₀), τ'₀)`, with equality at `k` (where `τ'₀` is optimal).
If both sides are differentiable in the capital at `k` then
`W₁(k, τ) = τ f'(k) U'(τ f(k)) + β W₁(κ(k, τ, τ'₀), τ'₀) κ₁(k, τ, τ'₀)`, where `W₁` at the
continuation point is the derivative of `x ↦ W(x, τ'₀)` (the second argument `τ'₀` does not move
with `k`; the book writes `W₂` here). -/
theorem equation_22_38_envelope_k {U f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ}
    {β k τ τ' W1 W1' U' f' κ1 : ℝ} (hWk : HasDerivAt (fun x => W x τ) W1 k)
    (hU : HasDerivAt U U' (τ * f k)) (hf : HasDerivAt f f' k)
    (hκ : HasDerivAt (fun x => κ x τ τ') κ1 k) (hW' : HasDerivAt (fun x => W x τ') W1' (κ k τ τ'))
    (hge : ∀ᶠ x in nhds k, U (τ * f x) + β * W (κ x τ τ') τ' ≤ W x τ)
    (heq : W k τ = U (τ * f k) + β * W (κ k τ τ') τ') :
    W1 = τ * f' * U' + β * W1' * κ1 := by
  have hc : HasDerivAt (fun x => W (κ x τ τ') τ') (W1' * κ1) k :=
    HasDerivAt.comp (h := fun x => κ x τ τ') k hW' hκ
  have hu : HasDerivAt (fun x => U (τ * f x)) (U' * (τ * f')) k := hU.comp k (hf.const_mul τ)
  have hg : HasDerivAt (fun x => U (τ * f x) + β * W (κ x τ τ') τ')
      (U' * (τ * f') + β * (W1' * κ1)) k := hu.add (hc.const_mul β)
  have hmin : IsLocalMin (fun x => W x τ - (U (τ * f x) + β * W (κ x τ τ') τ')) k := by
    filter_upwards [hge] with x hx
    simp only [heq, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero (hWk.sub hg)
  linarith

/-- Acemoglu, MS p. 974, the envelope condition for `W₂`, corrected:
`W₂(k, τ) = f(k) U'(τ f(k)) + β W₁(κ(k, τ, τ'₀), τ'₀) κ₂(k, τ, τ'₀)` (the book writes `W₁` here
correctly but `W₂` in the other condition). -/
theorem equation_22_38_envelope_tau {U f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ}
    {β k τ τ' W2 W1' U' κ2 : ℝ} (hWt : HasDerivAt (fun t => W k t) W2 τ)
    (hU : HasDerivAt U U' (τ * f k))
    (hκ : HasDerivAt (fun t => κ k t τ') κ2 τ) (hW' : HasDerivAt (fun x => W x τ') W1' (κ k τ τ'))
    (hge : ∀ᶠ t in nhds τ, U (t * f k) + β * W (κ k t τ') τ' ≤ W k t)
    (heq : W k τ = U (τ * f k) + β * W (κ k τ τ') τ') :
    W2 = f k * U' + β * W1' * κ2 := by
  have hc : HasDerivAt (fun t => W (κ k t τ') τ') (W1' * κ2) τ :=
    HasDerivAt.comp (h := fun t => κ k t τ') τ hW' hκ
  have hu : HasDerivAt (fun t => U (t * f k)) (U' * (1 * f k)) τ :=
    hU.comp τ ((hasDerivAt_id τ).mul_const (f k))
  have hg : HasDerivAt (fun t => U (t * f k) + β * W (κ k t τ') τ')
      (U' * (1 * f k) + β * (W1' * κ2)) τ := hu.add (hc.const_mul β)
  have hmin : IsLocalMin (fun t => W k t - (U (t * f k) + β * W (κ k t τ') τ')) τ := by
    filter_upwards [hge] with t ht
    simp only [heq, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero (hWt.sub hg)
  linarith

/-- Acemoglu, MS p. 974–975, the combined condition for the elite's tax, corrected: with
`k₁ = κ(k, τ, τ')`, `k₂ = κ(k₁, τ', τ'')`, the first-order condition at `t` and the envelope
conditions at `(k₁, τ')` give
`[f(k₁) + τ' f'(k₁) κ₃(k, τ, τ')] U'(τ' f(k₁)) +
  β W₁(k₂, τ'') [κ₂(k₁, τ', τ'') + κ₁(k₁, τ', τ'') κ₃(k, τ, τ')] = 0`.
(The book prints `U'(τ f(k))` and `W₃`, an argument `W` does not have; the correct terms are
`U'(τ' f(k₁))` and `W₁`.) -/
theorem equation_22_38_euler {W1 W2 κ3 fk1 f'k1 U'1 τ' β W1n κ1n κ2n : ℝ}
    (hfoc : W2 + W1 * κ3 = 0) (henvk : W1 = τ' * f'k1 * U'1 + β * W1n * κ1n)
    (henvt : W2 = fk1 * U'1 + β * W1n * κ2n) :
    (fk1 + τ' * f'k1 * κ3) * U'1 + β * W1n * (κ2n + κ1n * κ3) = 0 := by
  rw [henvk, henvt] at hfoc; linarith

/-- The utility of the counterexample, `U(c) = c − c²/4` (increasing and strictly concave on
`[0, 2]`). -/
noncomputable def persistence_Uex (c : ℝ) : ℝ := c - c ^ 2 / 4

/-- The elite's value in the counterexample (`f(k) = k`, `κ(k, τ, τ') = k`, `β = 1/2`):
`W(k, τ) = U(τ k) + U(k)`. -/
noncomputable def persistence_Wex (k τ : ℝ) : ℝ := persistence_Uex (τ * k) + persistence_Uex k

theorem persistence_Uex_hasDerivAt (c : ℝ) : HasDerivAt persistence_Uex (1 - c / 2) c := by
  have h : HasDerivAt (fun x : ℝ => x - x ^ 2 / 4) (1 - (2 : ℕ) * c ^ (2 - 1) / 4) c :=
    (hasDerivAt_id c).sub ((hasDerivAt_pow 2 c).div_const 4)
  exact h.congr_deriv (by norm_num; ring)

/-- In the counterexample `W` solves (22.38) on `[0, 1]²`: announcing `τ' = 1` is optimal. -/
theorem persistence_Wex_bellman {k τ : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun t => persistence_Uex (τ * k) + 1 / 2 * persistence_Wex k t) '' Icc 0 1)
      (persistence_Wex k τ) := by
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
  · simp only [persistence_Wex, one_mul]; ring
  · rintro _ ⟨t, ht, rfl⟩
    simp only [persistence_Wex, persistence_Uex]
    have h1 : t * k ≤ k := by nlinarith [ht.2, hk.1]
    have h2 : 0 ≤ t * k := mul_nonneg ht.1 hk.1
    nlinarith [hk.2]

/-- Acemoglu, MS p. 974: the printed envelope condition
`W₁(k, τ) = τ f'(k) U'(τ f(k)) + β W₂(κ(k, τ, τ'), τ') κ₁(k, τ, τ')` is false. In the example
(`U(c) = c − c²/4`, `f(k) = k`, `κ = k`, `β = 1/2`, `W(k, τ) = U(τk) + U(k)`, optimal `τ' = 1`)
at `k = τ = 1/2` the left side is `19/16` and the printed right side `5/8`; the corrected
condition (`equation_22_38_envelope_k`, with `W₁`) gives `19/16`. -/
theorem equation_22_38_envelope_printed_false :
    deriv (fun x => persistence_Wex x (1 / 2)) (1 / 2) = 19 / 16 ∧
    1 / 2 * 1 * deriv persistence_Uex (1 / 2 * (1 / 2)) +
        1 / 2 * deriv (fun y => persistence_Wex (1 / 2) y) 1 * 1 = 5 / 8 ∧
    1 / 2 * 1 * deriv persistence_Uex (1 / 2 * (1 / 2)) +
        1 / 2 * deriv (fun x => persistence_Wex x 1) (1 / 2) * 1 = 19 / 16 := by
  have hW1 : ∀ τ k : ℝ, HasDerivAt (fun x => persistence_Wex x τ)
      ((1 - τ * k / 2) * τ + (1 - k / 2)) k := by
    intro τ k
    have h : HasDerivAt (fun x => persistence_Uex (τ * x) + persistence_Uex x)
        ((1 - τ * k / 2) * (τ * 1) + (1 - k / 2)) k :=
      ((persistence_Uex_hasDerivAt (τ * k)).comp k ((hasDerivAt_id k).const_mul τ)).add
        (persistence_Uex_hasDerivAt k)
    exact h.congr_deriv (by ring)
  have hW2 : ∀ τ k : ℝ, HasDerivAt (fun t => persistence_Wex k t) ((1 - τ * k / 2) * k) τ := by
    intro τ k
    have h : HasDerivAt (fun t => persistence_Uex (t * k) + persistence_Uex k)
        ((1 - τ * k / 2) * k + 0) τ :=
      (HasDerivAt.comp (h := fun t => t * k) τ (persistence_Uex_hasDerivAt (τ * k))
        (hasDerivAt_mul_const k)).add (hasDerivAt_const τ (persistence_Uex k))
    exact h.congr_deriv (by ring)
  rw [(hW1 (1 / 2) (1 / 2)).deriv, (hW2 1 (1 / 2)).deriv, (hW1 1 (1 / 2)).deriv,
    (persistence_Uex_hasDerivAt _).deriv]
  norm_num

end Elite

section LogCobbDouglas

variable {α β A : ℝ}

/-- Exercise 22.18: capital accumulation when producers save the fraction `αβ` of net output:
`K(t+1) = αβ (1 − τ(t)) A K(t)^α`. -/
noncomputable def persistence_K (α β A K0 : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => α * β * (1 - τ t) * A * persistence_K α β A K0 τ t ^ α

/-- Exercise 22.18, MS p. 1015, producers: for any tax sequence `τ(t) < 1` and `K(0) > 0`,
saving the fraction `αβ` of net output `Y^N(t) = (1 − τ(t)) A K(t)^α` satisfies the budget
constraint and the log-utility Euler equation
`1/C(t) = β (1 − τ(t+1)) α A K(t+1)^{α−1} / C(t+1)`, with `C(t) = (1 − αβ) Y^N(t)`: the
saving rate does not depend on future taxes. -/
theorem exercise_22_18_producers {K0 : ℝ} {τ : ℕ → ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hA : 0 < A) (hK0 : 0 < K0) (hτ : ∀ t, τ t < 1) (t : ℕ) :
    let K := persistence_K α β A K0 τ
    let C := fun s => (1 - α * β) * ((1 - τ s) * A * K s ^ α)
    0 < K t ∧ C t + K (t + 1) = (1 - τ t) * A * K t ^ α ∧
      C (t + 1) = β * (1 - τ (t + 1)) * α * A * K (t + 1) ^ (α - 1) * C t := by
  intro K C
  have hpos : ∀ s, 0 < K s := by
    intro s
    induction s with
    | zero => exact hK0
    | succ n ih =>
      simp only [K, persistence_K]
      have := hτ n
      have : 0 < 1 - τ n := by linarith
      have : 0 < persistence_K α β A K0 τ n ^ α := Real.rpow_pos_of_pos ih α
      positivity
  refine ⟨hpos t, ?_, ?_⟩
  · simp only [C, K, persistence_K]; ring
  · have hK1 : K (t + 1) = α * β * (1 - τ t) * A * K t ^ α := rfl
    have e : K (t + 1) ^ α = K (t + 1) ^ (α - 1) * K (t + 1) := by
      rw [← Real.rpow_add_one (hpos (t + 1)).ne']; ring_nf
    have e2 : K (t + 1) ^ (α - 1) * K (t + 1) =
        K (t + 1) ^ (α - 1) * (α * β * (1 - τ t) * A * K t ^ α) :=
      congrArg (K (t + 1) ^ (α - 1) * ·) hK1
    simp only [C]
    rw [e, e2]
    ring

/-- The elite's value in Exercise 22.18: `V(K) = a + b ln K`, `b = α/(1−αβ)`,
`a = [ln((1−αβ) A) + β b ln((αβ)² A)]/(1−β)`. -/
noncomputable def persistence_Vlog (α β A K : ℝ) : ℝ :=
  (Real.log ((1 - α * β) * A) + β * (α / (1 - α * β)) * Real.log ((α * β) ^ 2 * A)) / (1 - β) +
    α / (1 - α * β) * Real.log K

/-- Exercise 22.18, MS p. 1015, elite: the guess `V(K) = a + (α/(1−αβ)) ln K` solves the elite's
Bellman equation `V(K) = max_{τ ∈ (0, 1)} ln(τ A K^α) + β V(αβ (1−τ) A K^α)` (they consume the
revenue `τ A K^α`; next period's capital is the producers' saving), with the unique optimal tax
`τ = 1 − αβ`, constant (trivially a function of `Y^N`). -/
theorem exercise_22_18 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hA : 0 < A)
    {K : ℝ} (hK : 0 < K) :
    Real.log ((1 - α * β) * A * K ^ α) +
        β * persistence_Vlog α β A (α * β * (1 - (1 - α * β)) * A * K ^ α) =
      persistence_Vlog α β A K ∧
    ∀ τ ∈ Ioo (0 : ℝ) 1, τ ≠ 1 - α * β →
      Real.log (τ * A * K ^ α) + β * persistence_Vlog α β A (α * β * (1 - τ) * A * K ^ α) <
        persistence_Vlog α β A K := by
  have hab : 0 < α * β := mul_pos hα hβ
  have hab1 : α * β < 1 := by nlinarith
  have hs : 0 < 1 - α * β := by linarith
  have hβ' : 0 < 1 - β := by linarith
  have hKa : 0 < K ^ α := Real.rpow_pos_of_pos hK α
  set b := α / (1 - α * β) with hb
  have hbeq : b = α + α * β * b := by rw [hb]; field_simp; ring
  have hlogK : Real.log (K ^ α) = α * Real.log K := Real.log_rpow hK α
  -- objective = ln τ + βb ln(1−τ) + M
  set M := Real.log A + α * Real.log K + β * ((Real.log ((1 - α * β) * A) +
      β * b * Real.log ((α * β) ^ 2 * A)) / (1 - β)) +
      β * b * (Real.log (α * β) + Real.log A + α * Real.log K) with hM
  have hobj : ∀ τ ∈ Ioo (0 : ℝ) 1, Real.log (τ * A * K ^ α) +
      β * persistence_Vlog α β A (α * β * (1 - τ) * A * K ^ α) =
      Real.log τ + β * b * Real.log (1 - τ) + M := by
    intro τ hτ
    have h1 : 0 < 1 - τ := by linarith [hτ.2]
    have L1 : Real.log (τ * A * K ^ α) = Real.log τ + Real.log A + α * Real.log K := by
      rw [Real.log_mul (mul_pos hτ.1 hA).ne' hKa.ne', Real.log_mul hτ.1.ne' hA.ne', hlogK]
    have L2 : Real.log (α * β * (1 - τ) * A * K ^ α) =
        Real.log (α * β) + Real.log (1 - τ) + Real.log A + α * Real.log K := by
      rw [Real.log_mul (mul_pos (mul_pos hab h1) hA).ne' hKa.ne',
        Real.log_mul (mul_pos hab h1).ne' hA.ne', Real.log_mul hab.ne' h1.ne', hlogK]
    unfold persistence_Vlog
    rw [← hb, L1, L2, hM]
    ring
  have hV : persistence_Vlog α β A K =
      Real.log (1 - α * β) + β * b * Real.log (1 - (1 - α * β)) + M := by
    have q1 : Real.log ((1 - α * β) * A) = Real.log (1 - α * β) + Real.log A :=
      Real.log_mul hs.ne' hA.ne'
    have q2 : Real.log ((α * β) ^ 2 * A) = 2 * Real.log (α * β) + Real.log A := by
      rw [Real.log_mul (by positivity) hA.ne', Real.log_pow]; push_cast; ring
    have hbK : b * Real.log K = α * Real.log K + α * β * b * Real.log K := by
      linear_combination Real.log K * hbeq
    unfold persistence_Vlog
    rw [← hb, hbK, hM, show (1 : ℝ) - (1 - α * β) = α * β by ring, q1, q2]
    field_simp
    ring
  have hτs : (1 - α * β) ∈ Ioo (0 : ℝ) 1 := ⟨hs, by linarith⟩
  refine ⟨by rw [hobj _ hτs, hV], fun τ hτ hne => ?_⟩
  rw [hobj τ hτ, hV]
  -- `ln τ + βb ln(1−τ)` is maximised uniquely at `τ = 1 − αβ`
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  have hsne : (1 - α * β) ≠ 0 := hs.ne'
  have l1 := Real.log_lt_sub_one_of_pos (div_pos hτ.1 hs) (by
    intro h; apply hne; rw [div_eq_one_iff_eq hsne] at h; exact h)
  have l2 := Real.log_le_sub_one_of_pos (div_pos h1 hab)
  rw [Real.log_div hτ.1.ne' hs.ne'] at l1
  rw [Real.log_div h1.ne' hab.ne'] at l2
  have hβb : 0 ≤ β * b := by rw [hb]; positivity
  have key : β * b * ((1 - τ) / (α * β) - 1) + (τ / (1 - α * β) - 1) = 0 := by
    have := hα.ne'; have := hβ.ne'
    have h' : 1 - β * α ≠ 0 := by rw [mul_comm]; exact hsne
    rw [hb]; field_simp; ring
  have := mul_le_mul_of_nonneg_left l2 hβb
  rw [show (1 : ℝ) - (1 - α * β) = α * β by ring]
  nlinarith

end LogCobbDouglas

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Social orderings and Arrow's theorem (Acemoglu, Sections 22.6.1–22.6.2)

Acemoglu, *Introduction to Modern Economic Growth*, Section 22.6.1 (pp. 976–977) and
Section 22.6.2 (pp. 977–981), with Exercise 22.19 (p. 1015).

Preferences are relations `r : X → X → Prop` (`r p p'` reads `p ≿ p'`); a profile `ρ` is in
`𝓡^H` (`MWG.SocialChoice.RationalProfiles`). A *social ordering* is a map
`φ : 𝓡^H → 𝓘` to reflexive and complete relations (`arrow_IsSocialOrdering`). We state the
book's conditions (`arrow_Transitive`, `arrow_WeaklyParetian`, `arrow_IIA` in the book's
"restriction" form, `arrow_DecisiveBetween`, `arrow_DictatorialBetween`, `arrow_Dictatorial`,
`arrow_StronglyDecisiveBetween`) and bridge them to the LeanMicroeconomics (MWG Chapter 21)
vocabulary, from which Arrow's theorem is imported.

* `theorem_22_1`: Arrow's theorem, with the hypotheses it needs: finitely many individuals
  and at least three alternatives (the book assumes `H` finite in Section 22.6.1 but never
  states `|P| ≥ 3`). `theorem_22_1_printed_false`: with two alternatives majority rule is a
  counterexample; `theorem_22_1_infinite_society`: with infinitely many individuals the
  ultrafilter rule (a hyperfilter on `ℕ`) is a counterexample.
* The two steps of the book's proof: `theorem_22_1_step_1` (a set strongly decisive between
  one pair is strongly decisive between every pair and imposes its unanimous strict
  preferences on every pair), `theorem_22_1_step_2` (some singleton is strongly decisive).
  `theorem_22_1_step_1_printed_false`: the book's Step 1 conclusion "`J` is dictatorial" (in
  its weak sense of decisiveness) is false for `|J| ≥ 2`.
* Exercise 22.19: rational preferences have a utility representation for countable
  (`exercise_22_19`) and finite (`exercise_22_19_finite`) `P`; as printed (for every `P`) it is
  false (`exercise_22_19_printed_false`, the lexicographic order on the unit square).
  `socialChoice_rational_of_represents`: the converse direction used on p. 977.
-/

namespace Acemoglu.PoliticalEconomy

open Kreps.ChoicePreferenceUtility MWG.SocialChoice Finset

variable {ι X : Type*}

section UtilityRepresentation

/-- Acemoglu, Section 22.6.1, MS p. 977: a preference represented by a utility function
`U(·; αᵢ)` is reflexive, complete and transitive. -/
theorem socialChoice_rational_of_represents {u : X → ℝ} {r : X → X → Prop}
    (hu : Represents u r) : (∀ x, r x x) ∧ Rational r := by
  refine ⟨fun x => (hu x x).2 le_rfl, fun x y => ?_, fun x y z hxy hyz => ?_⟩
  · rcases le_total (u y) (u x) with h | h
    · exact Or.inl ((hu x y).2 h)
    · exact Or.inr ((hu y x).2 h)
  · exact (hu x z).2 (((hu y z).1 hyz).trans ((hu x y).1 hxy))

/-- **Exercise 22.19** (Acemoglu, MS p. 1015), corrected: a reflexive, complete and transitive
preference on a countable set of policies has a real-valued utility representation (Kreps,
Proposition 1.11). -/
theorem exercise_22_19 [Countable X] {r : X → X → Prop} (hr : Rational r) :
    ∃ u : X → ℝ, Represents u r :=
  proposition_1_11 hr

/-- **Exercise 22.19** (Acemoglu, MS p. 1015), the finite case used in Section 22.6.2 (`P`
finite): the number of policies no better than `p` represents the preference (Kreps,
Proposition 1.8). -/
theorem exercise_22_19_finite [Finite X] {r : X → X → Prop} (hr : Rational r) :
    Represents (FiniteUtility r) r :=
  proposition_1_8 hr

/-- **Exercise 22.19** (Acemoglu, MS p. 1015) as printed is false: the lexicographic order on
the unit square is reflexive, complete and transitive but has no real-valued utility
representation (Kreps, Problem 1.10). -/
theorem exercise_22_19_printed_false :
    ¬∀ (Y : Type) (r : Y → Y → Prop), (∀ y, r y y) → Complete r → TransitivePref r →
      ∃ u : Y → ℝ, Represents u r := by
  intro h
  have hr := lexicographic_rational
  exact lexicographic_not_representable
    (h _ LexicographicPreference (complete_refl hr.1) hr.1 hr.2)

end UtilityRepresentation

section ArrowDefinitions

/-- Acemoglu, Section 22.6.2, MS p. 978: `φ : 𝓡^H → 𝓘` is a social ordering: for every profile
of weak orders it gives a reflexive and complete (not necessarily transitive) relation. -/
def arrow_IsSocialOrdering (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, (∀ p, φ ρ p p) ∧ Complete (φ ρ)

/-- Acemoglu, Theorem 22.1, MS p. 979: the social ordering `φ` is transitive. -/
def arrow_Transitive (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, TransitivePref (φ ρ)

/-- Acemoglu, Section 22.6.2, MS p. 978: `φ` is weakly Paretian: unanimous strict preference
for `p` over `p'` makes `p` socially strictly preferred. -/
def arrow_WeaklyParetian (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, ∀ p p', (∀ i, Strict (ρ i) p p') → Strict (φ ρ) p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: given `ρ`, the set `D` is decisive between `p` and
`p'`: if all of `D` weakly prefer `p` and some member strictly prefers it, society strictly
prefers `p`. -/
def arrow_DecisiveBetween (φ : Profile ι X → X → X → Prop) (ρ : Profile ι X) (D : Set ι)
    (p p' : X) : Prop :=
  (∀ i ∈ D, ρ i p p') → (∃ i ∈ D, Strict (ρ i) p p') → Strict (φ ρ) p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: `D` is dictatorial between `p` and `p'`: decisive
between them for every profile. -/
def arrow_DictatorialBetween (φ : Profile ι X → X → X → Prop) (D : Set ι) (p p' : X) :
    Prop :=
  ∀ ρ ∈ RationalProfiles ι X, arrow_DecisiveBetween φ ρ D p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: `D` is dictatorial (between every pair). -/
def arrow_IsDictatorialSet (φ : Profile ι X → X → X → Prop) (D : Set ι) : Prop :=
  ∀ p p', arrow_DictatorialBetween φ D p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: `φ` is dictatorial: some singleton is dictatorial;
its element is a dictator. -/
def arrow_Dictatorial (φ : Profile ι X → X → X → Prop) : Prop :=
  ∃ h, arrow_IsDictatorialSet φ {h}

/-- Acemoglu, Section 22.6.2, MS p. 978: independence from irrelevant alternatives:
`ρ|{p,p'} = ρ'|{p,p'}` implies `φ(ρ)|{p,p'} = φ(ρ')|{p,p'}`. -/
def arrow_IIA (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, ∀ ρ' ∈ RationalProfiles ι X, ∀ p p',
    (∀ i, restrictPair (ρ i) p p' = restrictPair (ρ' i) p p') →
      restrictPair (φ ρ) p p' = restrictPair (φ ρ') p p'

/-- Acemoglu, proof of Theorem 22.1, Step 1, MS p. 979: `J` is strongly decisive between `p₁`
and `p₂`: whenever all of `J` strictly prefer `p₁` and all others strictly prefer `p₂`,
society strictly prefers `p₁`. -/
def arrow_StronglyDecisiveBetween (φ : Profile ι X → X → X → Prop) (J : Set ι) (p₁ p₂ : X) :
    Prop :=
  ∀ ρ ∈ RationalProfiles ι X, (∀ i ∈ J, Strict (ρ i) p₁ p₂) → (∀ j ∉ J, Strict (ρ j) p₂ p₁) →
    Strict (φ ρ) p₁ p₂

/-- A transitive social ordering is exactly a social welfare functional on `𝓡^H` in the
sense of MWG Definition 21.C.1. -/
theorem arrow_isSWF_iff (φ : Profile ι X → X → X → Prop) :
    (arrow_IsSocialOrdering φ ∧ arrow_Transitive φ) ↔ IsSWF (RationalProfiles ι X) φ := by
  constructor
  · rintro ⟨h1, h2⟩ ρ hρ
    exact ⟨(h1 ρ hρ).2, h2 ρ hρ⟩
  · intro h
    exact ⟨fun ρ hρ => ⟨complete_refl (h ρ hρ).1, (h ρ hρ).1⟩, fun ρ hρ => (h ρ hρ).2⟩

/-- Weakly Paretian is MWG's Pareto property on `𝓡^H`. -/
theorem arrow_weaklyParetian_iff (φ : Profile ι X → X → X → Prop) :
    arrow_WeaklyParetian φ ↔ Paretian (RationalProfiles ι X) φ :=
  Iff.rfl

/-- Strong decisiveness is MWG's decisiveness (Definition 21.C.4(i)) on `𝓡^H`. -/
theorem arrow_stronglyDecisive_iff (φ : Profile ι X → X → X → Prop) (J : Set ι) (p₁ p₂ : X) :
    arrow_StronglyDecisiveBetween φ J p₁ p₂ ↔ DecisiveFor (RationalProfiles ι X) φ J p₁ p₂ :=
  Iff.rfl

/-- For a social ordering, the book's restriction form of independence from irrelevant
alternatives is MWG's pairwise independence (MWG footnote 7); transitivity is not needed. -/
theorem arrow_IIA_iff {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ) :
    arrow_IIA φ ↔ PairwiseIndependent (RationalProfiles ι X) φ := by
  have hrefl : ∀ ρ ∈ RationalProfiles ι X, ∀ i a, ρ i a a := fun ρ hρ i a =>
    complete_refl (hρ i).1 a
  constructor
  · intro hI ρ hρ ρ' hρ' x y hag
    refine (restrictPair_eq_iff (hφ ρ hρ).1 (hφ ρ' hρ').1 x y).1 (hI ρ hρ ρ' hρ' x y ?_)
    exact fun i => (restrictPair_eq_iff (hrefl ρ hρ i) (hrefl ρ' hρ' i) x y).2 (hag i)
  · intro hI ρ hρ ρ' hρ' x y h
    refine (restrictPair_eq_iff (hφ ρ hρ).1 (hφ ρ' hρ').1 x y).2 (hI ρ hρ ρ' hρ' x y ?_)
    exact fun i => (restrictPair_eq_iff (hrefl ρ hρ i) (hrefl ρ' hρ' i) x y).1 (h i)

/-- A singleton `{h}` is dictatorial exactly when `h` is a dictator in MWG's sense: every
strict preference of `h` is a strict social preference. -/
theorem arrow_isDictatorialSet_singleton_iff (φ : Profile ι X → X → X → Prop) (h : ι) :
    arrow_IsDictatorialSet φ {h} ↔ IsDictator (RationalProfiles ι X) φ h := by
  constructor
  · intro hd ρ hρ p p' hs
    exact hd p p' ρ hρ (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact hs.1) ⟨h, rfl, hs⟩
  · rintro hd p p' ρ hρ - ⟨i, hi, hs⟩
    rw [Set.mem_singleton_iff.1 hi] at hs
    exact hd ρ hρ p p' hs

/-- The book's dictatorship is MWG's (Proposition 21.C.1). -/
theorem arrow_dictatorial_iff (φ : Profile ι X → X → X → Prop) :
    arrow_Dictatorial φ ↔ Dictatorial (RationalProfiles ι X) φ := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (arrow_isDictatorialSet_singleton_iff φ h).1 hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, (arrow_isDictatorialSet_singleton_iff φ h).2 hh⟩

end ArrowDefinitions

section ArrowTheorem

/-- **Theorem 22.1, proof, Step 1** (Acemoglu, MS p. 979), corrected conclusion: a set `J`
strongly decisive between one pair `p₁ ≠ p₂` is strongly decisive between every pair of
distinct policies, and for every profile, a strict preference shared by all members of `J`
is a strict social preference (MWG, Steps 3 and 9). The book's conclusion "`J` is
dictatorial" in its weak sense of decisiveness fails for `|J| ≥ 2`
(`theorem_22_1_step_1_printed_false`); the book's last line "`p₄ ≻ᵢ p₃` for all `i ∈ J`" means
`p₄ ≻_S p₃`. -/
theorem theorem_22_1_step_1 (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ)
    (ht : arrow_Transitive φ) (hP : arrow_WeaklyParetian φ) (hI : arrow_IIA φ) {J : Set ι}
    {p₁ p₂ : X} (h12 : p₁ ≠ p₂) (hJ : arrow_StronglyDecisiveBetween φ J p₁ p₂) :
    (∀ p p', p ≠ p' → arrow_StronglyDecisiveBetween φ J p p') ∧
      ∀ ρ ∈ RationalProfiles ι X, ∀ p p', p ≠ p' → (∀ i ∈ J, Strict (ρ i) p p') →
        Strict (φ ρ) p p' := by
  have hF : IsSWF (RationalProfiles ι X) φ := (arrow_isSWF_iff φ).1 ⟨hφ, ht⟩
  have hI' := (arrow_IIA_iff hφ).1 hI
  have hA : StandardDomain (RationalProfiles ι X) := Or.inl rfl
  have hD := arrow_step_3 hX hA hF hP hI' h12 hJ
  refine ⟨fun p p' hpp' => hD p p' hpp', fun ρ hρ p p' hpp' hall => ?_⟩
  exact arrow_step_9 hX hA hF hP hI' hD hpp' ρ hρ hall

/-- **Theorem 22.1, proof, Step 2** (Acemoglu, MS pp. 979–980): with finitely many individuals,
some singleton `{h}` is strongly decisive between every pair of distinct policies (MWG, Steps
5–8: the minimal strongly decisive set is a singleton). -/
theorem theorem_22_1_step_2 [Finite ι] (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ)
    (ht : arrow_Transitive φ) (hP : arrow_WeaklyParetian φ) (hI : arrow_IIA φ) :
    ∃ h, ∀ p p', p ≠ p' → arrow_StronglyDecisiveBetween φ {h} p p' := by
  have hF : IsSWF (RationalProfiles ι X) φ := (arrow_isSWF_iff φ).1 ⟨hφ, ht⟩
  obtain ⟨h, hh⟩ := arrow_step_8 hX (Or.inl rfl) hF hP ((arrow_IIA_iff hφ).1 hI)
  exact ⟨h, fun p p' hpp' => hh p p' hpp'⟩

/-- **Theorem 22.1 (Arrow's (Im)Possibility Theorem)** (Acemoglu, MS p. 979), with the
hypotheses it needs: finitely many individuals (Section 22.6.1) and at least three policies
(missing in the book). A transitive, weakly Paretian social ordering satisfying independence
from irrelevant alternatives is dictatorial. Proof: MWG Proposition 21.C.1. -/
theorem theorem_22_1 [Finite ι] (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ)
    (ht : arrow_Transitive φ) (hP : arrow_WeaklyParetian φ) (hI : arrow_IIA φ) :
    arrow_Dictatorial φ := by
  have hF : IsSWF (RationalProfiles ι X) φ := (arrow_isSWF_iff φ).1 ⟨hφ, ht⟩
  exact (arrow_dictatorial_iff φ).2
    (proposition_21_C_1 hX (Or.inl rfl) hF hP ((arrow_IIA_iff hφ).1 hI))

/-- **Theorem 22.1**, the dictatorial ordering of p. 978 (`φ(ρ) = R_h`) satisfies all the
hypotheses (non-vacuity), here with two individuals and three policies. -/
theorem theorem_22_1_nonvacuous :
    arrow_IsSocialOrdering (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_Transitive (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_WeaklyParetian (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_IIA (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_Dictatorial (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := dictatorSWF_spec (ι := Fin 2) (X := Fin 3) (Or.inl rfl) 0
  have hS := (arrow_isSWF_iff _).2 h1
  exact ⟨hS.1, hS.2, h2, (arrow_IIA_iff hS.1).2 h3, (arrow_dictatorial_iff _).2 ⟨0, h4⟩⟩

/-- **Theorem 22.1** as printed (no lower bound on the number of policies) is false: with
three individuals and two policies, pairwise majority voting is a transitive, weakly Paretian
social ordering satisfying independence from irrelevant alternatives, and it is not
dictatorial (MWG Exercise 21.C.2(a)). -/
theorem theorem_22_1_printed_false :
    ¬∀ φ : Profile (Fin 3) (Fin 2) → Fin 2 → Fin 2 → Prop, arrow_IsSocialOrdering φ →
      arrow_Transitive φ → arrow_WeaklyParetian φ → arrow_IIA φ → arrow_Dictatorial φ := by
  intro h
  obtain ⟨-, hS, hP, hI, hnd⟩ := exercise_21_C_2a
  have hS' := (arrow_isSWF_iff _).2 hS
  exact hnd ((arrow_dictatorial_iff _).1 (h _ hS'.1 hS'.2 hP ((arrow_IIA_iff hS'.1).2 hI)))

/-- The ultrafilter social ordering: `p` is socially at least as good as `p'` when the set of
individuals with `p ≿ᵢ p'` belongs to a free ultrafilter (the hyperfilter) on `ℕ`. -/
def arrow_ultrafilterRule (ρ : Profile ℕ X) (p p' : X) : Prop :=
  {i | ρ i p p'} ∈ Filter.hyperfilter ℕ

/-- **Theorem 22.1** needs a finite society (assumed in Section 22.6.1, MS p. 976): with
infinitely many individuals and three policies, the ultrafilter rule is a transitive, weakly
Paretian social ordering satisfying independence from irrelevant alternatives, and it is not
dictatorial. -/
theorem theorem_22_1_infinite_society :
    arrow_IsSocialOrdering (arrow_ultrafilterRule (X := Fin 3)) ∧
      arrow_Transitive (arrow_ultrafilterRule (X := Fin 3)) ∧
      arrow_WeaklyParetian (arrow_ultrafilterRule (X := Fin 3)) ∧
      arrow_IIA (arrow_ultrafilterRule (X := Fin 3)) ∧
      ¬arrow_Dictatorial (arrow_ultrafilterRule (X := Fin 3)) := by
  have hcompl : ∀ ρ ∈ RationalProfiles ℕ (Fin 3), Complete (arrow_ultrafilterRule ρ) := by
    intro ρ hρ p p'
    rcases (Filter.hyperfilter ℕ).mem_or_compl_mem {i | ρ i p p'} with h | h
    · exact Or.inl h
    · refine Or.inr (Filter.mem_of_superset h fun i hi => ?_)
      rcases (hρ i).1 p p' with h' | h'
      · exact absurd h' hi
      · exact h'
  have htr : ∀ ρ ∈ RationalProfiles ℕ (Fin 3), TransitivePref (arrow_ultrafilterRule ρ) :=
    fun ρ hρ p q r hpq hqr =>
      Filter.mem_of_superset (Filter.inter_mem hpq hqr) fun i hi => (hρ i).2 p q r hi.1 hi.2
  have hS : IsSWF (RationalProfiles ℕ (Fin 3)) arrow_ultrafilterRule :=
    fun ρ hρ => ⟨hcompl ρ hρ, htr ρ hρ⟩
  have hS' := (arrow_isSWF_iff _).2 hS
  refine ⟨hS'.1, hS'.2, ?_, ?_, ?_⟩
  · intro ρ _ p p' hall
    refine ⟨Filter.univ_mem' fun i => (hall i).1, fun h => ?_⟩
    have : {i | ρ i p' p} = (∅ : Set ℕ) := Set.eq_empty_of_forall_notMem fun i hi => (hall i).2 hi
    rw [arrow_ultrafilterRule, this] at h
    exact (Filter.hyperfilter ℕ).neBot.ne (Filter.empty_mem_iff_bot.1 h)
  · refine (arrow_IIA_iff hS'.1).2 fun ρ _ ρ' _ p p' hag => ?_
    have e1 : {i | ρ i p p'} = {i | ρ' i p p'} := Set.ext fun i => (hag i).1
    have e2 : {i | ρ i p' p} = {i | ρ' i p' p} := Set.ext fun i => (hag i).2
    exact ⟨by rw [arrow_ultrafilterRule, arrow_ultrafilterRule, e1],
      by rw [arrow_ultrafilterRule, arrow_ultrafilterRule, e2]⟩
  · rintro ⟨h, hh⟩
    classical
    let ρ : Profile ℕ (Fin 3) := fun i => natPref (if i = h then ![1, 0, 0] else ![0, 1, 0])
    have hρ : ρ ∈ RationalProfiles ℕ (Fin 3) := fun i => natPref_rational _
    have hs : Strict (ρ h) 0 1 := by simp [ρ, natPref_strict_iff]
    have hsoc := hh 0 1 ρ hρ (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact hs.1)
      ⟨h, rfl, hs⟩
    have hset : {i | ρ i 0 1} = {h} := by
      ext i
      by_cases hi : i = h
      · subst hi
        simp [ρ, natPref]
      · simp [ρ, natPref, hi]
    have hmem : {i | ρ i 0 1} ∈ Filter.hyperfilter ℕ := hsoc.1
    rw [hset] at hmem
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton h) hmem

/-- **Theorem 22.1, proof, Step 1** (Acemoglu, MS p. 979) as printed is false: the book
concludes that a strongly decisive set `J` is "dictatorial", i.e. decisive between every pair
for every profile in the weak sense of p. 978 (all of `J` weakly prefer, one strictly). For
the dictatorship of individual `0` among two individuals, `J = H` is strongly decisive
between every pair (it is the whole society and `φ` is Paretian), but not dictatorial between
policies `0` and `1`: if individual `0` is indifferent and individual `1` strictly prefers
`0`, society is indifferent. -/
theorem theorem_22_1_step_1_printed_false :
    arrow_StronglyDecisiveBetween (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) Set.univ 0 1 ∧
      ¬arrow_DictatorialBetween (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) Set.univ 0 1 := by
  refine ⟨fun ρ _ hJ _ => hJ 0 (Set.mem_univ 0), fun h => ?_⟩
  let ρ : Profile (Fin 2) (Fin 3) := fun i => natPref (![![0, 0, 0], ![1, 0, 0]] i)
  have hρ : ρ ∈ RationalProfiles (Fin 2) (Fin 3) := fun i => natPref_rational _
  have hs := h ρ hρ (fun i _ => by fin_cases i <;> simp [ρ, natPref])
    ⟨1, Set.mem_univ 1, by simp [ρ, natPref_strict_iff]⟩
  exact hs.2 (by simp [ρ, dictatorSWF, natPref])

end ArrowTheorem

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Voting, the Condorcet paradox and the median voter (Acemoglu, Sections 22.6.3–22.6.4)

Acemoglu, *Introduction to Modern Economic Growth*, Sections 22.6.3–22.6.4 (pp. 981–985) and
Exercises 22.20–22.24 (pp. 1015–1017).

Voters `i : H` (finite) have indirect utilities `U i : P → V` over policies (`V` any linear
order: `ℝ` in the book, `ℕ` in the computed examples). Under sincere voting (A2), `p` beats
`q` in a pairwise vote (`socialChoice_Beats`) when more voters strictly prefer `p` to `q` than
`q` to `p`; a Condorcet winner beats every other policy (Definition 22.1).

* Example 22.1 (the Condorcet paradox): `example_22_1`. Exercise 22.21: for none of the six
  orderings of `{a, b, c}` is the profile single peaked (`exercise_22_21`).
* Definition 22.2 (`socialChoice_SinglePeaked`), its equivalence with strict quasi-concavity
  (`definition_22_2_iff_quasiconcave`), sufficiency of strict concavity
  (`definition_22_2_of_strictConcave`) and that concavity is not necessary
  (`definition_22_2_not_concave`).
* Theorem 22.2 (the median voter theorem, H odd): `theorem_22_2`, via MWG Proposition 21.D.1.
  The printed proof's coalition `{i : pₘ < p(αᵢ)}` is not a majority
  (`theorem_22_2_proof_printed_false`); it must be `{i : p(αᵢ) ≥ pₘ}`. Exercise 22.23 (H even):
  `exercise_22_23` and `exercise_22_23_no_strict_winner`.
* Theorem 22.3 (sincere voting is weakly dominant in a pairwise vote; the median wins):
  `theorem_22_3_dominant`, `theorem_22_3`.
* Example 22.2 and Exercises 22.22(1) = 22.24 (SPNE of the two-stage agenda):
  `example_22_2`, `exercise_22_22_1`, `exercise_22_22_1_all_outcomes`. Exercise 22.22(2):
  the sophisticated (stagewise undominated) outcome of an `M`-stage amendment agenda is the
  median bliss point (`exercise_22_22_2`); "the unique SPNE" is false as printed
  (`exercise_22_22_2_printed_false`).
* Example 22.3 (strategic voting and agenda setting): `example_22_3`.
* Exercise 22.20: (1) `exercise_22_20_1` (corrected: four rules, two of them not dictatorial) and
  `exercise_22_20_1_printed_false`, (2) `exercise_22_20_2`, (3) `exercise_22_20_3`,
  (4) `exercise_22_20_4`, `exercise_22_20_4_arrow`, (5) `exercise_22_20_5`,
  (6) `exercise_22_20_6`.
-/

namespace Acemoglu.PoliticalEconomy

open Kreps.ChoicePreferenceUtility MWG.SocialChoice Finset

section Majority

variable {H P V : Type*} [Fintype H] [LinearOrder V]

/-- Acemoglu, Section 22.6.3, MS p. 982 (A1–A2): the number of voters who strictly prefer `p`
to `q`, hence vote for `p` when voting sincerely. -/
abbrev socialChoice_support (U : H → P → V) (p q : P) : ℕ :=
  (univ.filter fun i => U i q < U i p).card

/-- Acemoglu, Section 22.6.3, MS p. 982: under sincere majoritarian voting, `p` beats `q` in a
pairwise vote. -/
abbrev socialChoice_Beats (U : H → P → V) (p q : P) : Prop :=
  socialChoice_support U q p < socialChoice_support U p q

/-- **Definition 22.1** (Acemoglu, MS p. 982): a Condorcet winner beats every other feasible
policy in a pairwise vote. -/
abbrev definition_22_1 (U : H → P → V) (p : P) : Prop :=
  ∀ q, q ≠ p → socialChoice_Beats U p q

/-- Beating is asymmetric. -/
theorem socialChoice_beats_asymm {U : H → P → V} {p q : P} (h : socialChoice_Beats U p q) :
    ¬socialChoice_Beats U q p := fun h' => lt_asymm h h'

/-- The profile of relations `p ≿ᵢ q ↔ U i q ≤ U i p` induced by utilities. -/
def socialChoice_rel (U : H → P → V) : Profile H P := fun i a b => U i b ≤ U i a

omit [Fintype H] in
theorem socialChoice_rel_strict (U : H → P → V) (i : H) (a b : P) :
    Strict (socialChoice_rel U i) a b ↔ U i b < U i a := by
  simp only [Strict, socialChoice_rel, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

omit [Fintype H] in
theorem socialChoice_rel_rational (U : H → P → V) (i : H) : Rational (socialChoice_rel U i) :=
  ⟨fun a b => le_total (U i b) (U i a), fun _ _ _ h1 h2 => h2.trans h1⟩

/-- MWG's majority relation of the induced profile: `p` is not defeated by `q`. -/
theorem socialChoice_majorityRel_iff (U : H → P → V) (p q : P) :
    majorityRel (socialChoice_rel U) p q ↔ ¬socialChoice_Beats U q p := by
  classical
  rw [majorityRel_iff, socialChoice_Beats, not_lt, socialChoice_support, socialChoice_support]
  simp only [socialChoice_rel_strict]

end Majority

section SinglePeaked

variable {P V : Type*} [LinearOrder P] [LinearOrder V]

/-- **Definition 22.2** (Acemoglu, MS p. 982): the preferences `u` of a voter with bliss point
`b` are single peaked: for `p'' < p' ≤ b` or `p'' > p' ≥ b`, `u p'' < u p'`. -/
abbrev socialChoice_SinglePeaked (u : P → V) (b : P) : Prop :=
  ∀ p'' p', (p'' < p' ∧ p' ≤ b) ∨ (b ≤ p' ∧ p' < p'') → u p'' < u p'

/-- Under Definition 22.2 the bliss point is the unique best policy. -/
theorem socialChoice_SinglePeaked.bliss {u : P → V} {b : P} (h : socialChoice_SinglePeaked u b)
    {q : P} (hq : q ≠ b) : u q < u b := by
  rcases lt_or_gt_of_ne hq with hl | hl
  · exact h q b (Or.inl ⟨hl, le_rfl⟩)
  · exact h q b (Or.inr ⟨le_rfl, hl⟩)

/-- Definition 22.2 is MWG's peak (Definition 21.D.3) for the induced relation. -/
theorem socialChoice_SinglePeaked.isPeak {u : P → V} {b : P}
    (h : socialChoice_SinglePeaked u b) : IsPeak (fun x y => u y ≤ u x) b := by
  intro y z
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have := h y z (Or.inl ⟨h2, h1⟩)
    exact ⟨this.le, not_le.2 this⟩
  · have := h y z (Or.inr ⟨h1, h2⟩)
    exact ⟨this.le, not_le.2 this⟩

/-- A policy strictly between two others is not the worst of a single-peaked preference. -/
theorem socialChoice_SinglePeaked.middle {u : P → V} {b : P} (h : socialChoice_SinglePeaked u b)
    {a m c : P} (ham : a < m) (hmc : m < c) : u a < u m ∨ u c < u m := by
  by_cases hmb : m ≤ b
  · exact Or.inl (h a m (Or.inl ⟨ham, hmb⟩))
  · exact Or.inr (h c m (Or.inr ⟨(not_le.1 hmb).le, hmc⟩))

/-- **Definition 22.2** (Acemoglu, MS p. 982), "single-peakedness is equivalent to strict
quasi-concavity": for a preference with a unique bliss point `b`, Definition 22.2 holds iff
`u q > min (u p) (u r)` whenever `p < q < r`. -/
theorem definition_22_2_iff_quasiconcave {u : P → V} {b : P} (hb : ∀ q, q ≠ b → u q < u b) :
    socialChoice_SinglePeaked u b ↔ ∀ p q r, p < q → q < r → min (u p) (u r) < u q := by
  constructor
  · intro h p q r hpq hqr
    rcases h.middle hpq hqr with h' | h'
    · exact min_lt_of_left_lt h'
    · exact min_lt_of_right_lt h'
  · intro h p'' p' hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_lt_of_le h2 with e | e
      · subst e
        exact hb p'' (ne_of_lt h1)
      · have := h p'' p' b h1 e
        rcases lt_or_ge (u p'') (u b) with hl | hl
        · rwa [min_eq_left hl.le] at this
        · exact absurd (hb p'' (ne_of_lt (h1.trans e))) (not_lt.2 hl)
    · rcases eq_or_lt_of_le h1 with e | e
      · subst e
        exact hb p'' (ne_of_gt h2)
      · have := h b p' p'' e h2
        rcases lt_or_ge (u p'') (u b) with hl | hl
        · rwa [min_eq_right hl.le] at this
        · exact absurd (hb p'' (ne_of_gt (e.trans h2))) (not_lt.2 hl)

end SinglePeaked

section Concavity

/-- **Definition 22.2** (Acemoglu, MS p. 982), "strict concavity is sufficient": the restriction
of a strictly concave `f : ℝ → ℝ` to a set of policies `S ⊆ ℝ` with a unique best policy `b`
is single peaked at `b`. -/
theorem definition_22_2_of_strictConcave {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    {S : Set ℝ} {b : S} (hb : ∀ q : S, q ≠ b → f q < f b) :
    socialChoice_SinglePeaked (fun q : S => f q) b := by
  refine (definition_22_2_iff_quasiconcave hb).2 fun p q r hpq hqr => ?_
  have hpq' : (p : ℝ) < q := hpq
  have hqr' : (q : ℝ) < r := hqr
  set t := ((r : ℝ) - q) / (r - p) with ht
  have hrp : (0 : ℝ) < r - p := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hrp
  have ht1 : 0 < 1 - t := by
    rw [ht, one_sub_div hrp.ne']
    exact div_pos (by linarith) hrp
  have hq : t • (p : ℝ) + (1 - t) • (r : ℝ) = q := by
    simp only [smul_eq_mul, ht]
    field_simp
    ring
  have hne : (p : ℝ) ≠ r := by linarith
  have := hf.2 (Set.mem_univ (p : ℝ)) (Set.mem_univ (r : ℝ)) hne ht0 ht1 (by ring)
  rw [hq, smul_eq_mul, smul_eq_mul] at this
  rcases le_total (f p) (f r) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- The single-peaked utility `0, 1, 3` on the policies `0 < 1 < 2`. -/
def socialChoice_convexPeak : Fin 3 → ℝ := ![0, 1, 3]

/-- **Definition 22.2** (Acemoglu, MS p. 982), "strict concavity is not necessary": the utility
`0, 1, 3` on the policies `0 < 1 < 2` is single peaked (at `2`) but agrees with no concave
function on `ℝ`. -/
theorem definition_22_2_not_concave :
    socialChoice_SinglePeaked socialChoice_convexPeak 2 ∧
      ¬∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ ∀ k : Fin 3, f k = socialChoice_convexPeak k := by
  refine ⟨fun p'' p' h => ?_, ?_⟩
  · fin_cases p'' <;> fin_cases p' <;> simp_all [socialChoice_convexPeak]
  · rintro ⟨f, hf, hk⟩
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp only [socialChoice_convexPeak, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have := hf.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [h0, h1, h2] at this

end Concavity

section MedianVoter

variable {H P V : Type*} [Fintype H] [LinearOrder P] [LinearOrder V]

open Classical in
/-- **Theorem 22.2 (the Median Voter Theorem)** (Acemoglu, MS p. 983). With an odd number of
voters, each with single-peaked preferences and bliss point `bliss i`, the bliss point of a
median voter is a Condorcet winner; it is the only Condorcet winner, and the only stable point
of open-agenda majoritarian voting (A1–A3): the only policy that no other policy beats. Every
median voter has the same bliss point. -/
theorem theorem_22_2 {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H)) :
    ∃ pm, definition_22_1 U pm ∧ (∃ m, IsMedianAgent bliss m ∧ bliss m = pm) ∧
      (∀ m, IsMedianAgent bliss m → bliss m = pm) ∧
      (∀ q, definition_22_1 U q → q = pm) ∧
      ∀ q, (∀ q', ¬socialChoice_Beats U q' q) ↔ q = pm := by
  have hne : Nonempty H := Fintype.card_pos_iff.1 hodd.pos
  have hwin : ∀ m, IsMedianAgent bliss m → definition_22_1 U (bliss m) := by
    intro m hm q hq
    have := (proposition_21_D_1 (p := socialChoice_rel U) (fun i => (hSP i).isPeak) hm).2
      hodd q hq
    simp only [socialChoice_rel_strict] at this
    convert this
  have huniq : ∀ p q, definition_22_1 U p → definition_22_1 U q → q = p := by
    intro p q hp hq
    by_contra hne
    exact socialChoice_beats_asymm (hp q hne) (hq p (Ne.symm hne))
  obtain ⟨m, hm⟩ := median_exists bliss
  refine ⟨bliss m, hwin m hm, ⟨m, hm, rfl⟩, fun m' hm' => huniq _ _ (hwin m hm) (hwin m' hm'),
    fun q hq => huniq _ _ (hwin m hm) hq, fun q => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hq
    exact h _ (hwin m hm q hq)
  · rintro rfl q' hq'
    by_cases e : q' = bliss m
    · subst e
      exact lt_irrefl _ hq'
    · exact socialChoice_beats_asymm (hwin m hm q' e) hq'

/-- **Theorem 22.2**, non-vacuity: three voters with bliss points `0, 1, 2` on `Fin 3`
(utility `2` minus distance) are single peaked, and the median bliss point `1` is the Condorcet
winner. -/
theorem theorem_22_2_nonvacuous :
    ∀ i : Fin 3, socialChoice_SinglePeaked (![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] i : Fin 3 → ℕ) i ∧
      definition_22_1 (![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → ℕ) 1 := by
  decide

/-- **Theorem 22.2, proof** (Acemoglu, MS p. 983) as printed is false: with three voters with
bliss points `0, 1, 2`, the median bliss point is `1` but the voters with `pₘ < p(αᵢ)` are a
minority; the supporting majority is `{i : p(αᵢ) ≥ pₘ}`. -/
theorem theorem_22_2_proof_printed_false :
    IsMedianAgent (fun i : Fin 3 => i) 1 ∧
      2 * (univ.filter fun i : Fin 3 => (1 : Fin 3) < i).card < Fintype.card (Fin 3) ∧
      Fintype.card (Fin 3) < 2 * (univ.filter fun i : Fin 3 => (1 : Fin 3) ≤ i).card := by
  refine ⟨?_, by decide, by decide⟩
  unfold IsMedianAgent
  decide

/-- **Exercise 22.23** (Acemoglu, MS p. 1017): Theorem 22.2 for any number of voters (in
particular `H` even): the bliss point of every median voter (at least half the bliss points
weakly on each side) is not beaten by any policy, and a Condorcet winner, if one exists, is a
policy no other policy beats. -/
theorem exercise_22_23 [Nonempty H] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) :
    ∃ m, IsMedianAgent bliss m ∧ ∀ m', IsMedianAgent bliss m' →
      ∀ q, ¬socialChoice_Beats U q (bliss m') := by
  obtain ⟨m, hm⟩ := median_exists bliss
  refine ⟨m, hm, fun m' hm' q => ?_⟩
  have := (proposition_21_D_1 (p := socialChoice_rel U) (fun i => (hSP i).isPeak) hm').1 q
  exact (socialChoice_majorityRel_iff U _ _).1 this

/-- **Exercise 22.23** (Acemoglu, MS p. 1017): with an even number of voters a Condorcet winner
in the strict sense of Definition 22.1 need not exist: two voters with bliss points `0` and `1`
on `{0, 1}`. Both bliss points are median and neither beats the other. -/
theorem exercise_22_23_no_strict_winner :
    (∀ i : Fin 2, socialChoice_SinglePeaked (fun p : Fin 2 => if p = i then 1 else 0) i) ∧
      ¬∃ p : Fin 2, definition_22_1 (fun i : Fin 2 => fun p : Fin 2 => if p = i then 1 else 0)
        p := by
  refine ⟨by decide, ?_⟩
  unfold definition_22_1
  decide

end MedianVoter

section StrategicVoting

variable {H P V : Type*} [Fintype H] [LinearOrder V]

/-- Acemoglu, A2′, MS p. 984: the majoritarian voting rule `V^M` for a pairwise contest between
`p'` and `p''`, given votes `v i = true` (for `p'`) or `false` (for `p''`): `p'` is picked when it
receives more votes. -/
def socialChoice_majorityRule (p' p'' : P) (v : H → Bool) : P :=
  if (univ.filter fun i => v i = false).card < (univ.filter fun i => v i = true).card then p'
  else p''

theorem socialChoice_majorityRule_cases (p' p'' : P) (v : H → Bool) :
    socialChoice_majorityRule p' p'' v = p' ∨ socialChoice_majorityRule p' p'' v = p'' := by
  unfold socialChoice_majorityRule
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Changing one's vote from `p''` to `p'` cannot turn a win of `p'` into a loss. -/
theorem socialChoice_majorityRule_mono [DecidableEq H] (p' p'' : P) (v : H → Bool) (i : H)
    (h : socialChoice_majorityRule p' p'' (Function.update v i false) = p') (hne : p' ≠ p'') :
    socialChoice_majorityRule p' p'' (Function.update v i true) = p' := by
  unfold socialChoice_majorityRule at h ⊢
  split_ifs at h with h1
  · rw [ite_eq_left]
    have s1 : (univ.filter fun j => Function.update v i true j = false) ⊆
        univ.filter fun j => Function.update v i false j = false := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp at hj
      · rwa [Function.update_of_ne hji] at hj ⊢
    have s2 : (univ.filter fun j => Function.update v i false j = true) ⊆
        univ.filter fun j => Function.update v i true j = true := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp at hj
      · rwa [Function.update_of_ne hji] at hj ⊢
    exact (card_le_card s1).trans_lt (h1.trans_le (card_le_card s2))
  · exact absurd h.symm hne

/-- **Theorem 22.3** (Acemoglu, MS p. 984), first part: in a pairwise majoritarian vote,
sincere voting (vote for `p'` iff `U i p'' ≤ U i p'`) is a weakly dominant strategy: whatever
the others' votes `v`, no other vote gives voter `i` a strictly better outcome. -/
theorem theorem_22_3_dominant [DecidableEq H] (U : H → P → V) (p' p'' : P) (i : H)
    (v : H → Bool) (b : Bool) :
    U i (socialChoice_majorityRule p' p'' (Function.update v i b)) ≤
      U i (socialChoice_majorityRule p' p'' (Function.update v i (decide (U i p'' ≤ U i p')))) := by
  by_cases hne : p' = p''
  · subst hne
    have hc : ∀ w : H → Bool, socialChoice_majorityRule p' p' w = p' := fun w => by
      unfold socialChoice_majorityRule
      split_ifs <;> rfl
    simp only [hc, le_refl]
  have mono := socialChoice_majorityRule_mono p' p'' v i
  by_cases hs : U i p'' ≤ U i p'
  · simp only [hs, decide_true]
    cases b
    · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i false) with h | h
      · simp only [h, mono h hne, le_refl]
      · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i true) with h' | h'
        · simp only [h, h', hs]
        · simp only [h, h', le_refl]
    · exact le_rfl
  · have hs' : U i p' < U i p'' := not_le.1 hs
    simp only [hs, decide_false]
    cases b
    · exact le_rfl
    · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i false) with h | h
      · simp only [h, mono h hne, le_refl]
      · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i true) with h' | h'
        · simp only [h, h', hs'.le]
        · simp only [h, h', le_refl]

/-- **Theorem 22.3 (the MVT with strategic voting)** (Acemoglu, MS p. 984), second part: when
every voter votes sincerely in a contest between the median bliss point `pₘ` and any other
policy `q`, `pₘ` wins (by Theorem 22.2, H odd, single-peaked preferences). -/
theorem theorem_22_3 [LinearOrder P] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H)) :
    ∃ pm, definition_22_1 U pm ∧ ∀ q, socialChoice_majorityRule pm q
      (fun i => decide (U i q ≤ U i pm)) = pm := by
  obtain ⟨pm, hpm, -⟩ := theorem_22_2 hSP hodd
  refine ⟨pm, hpm, fun q => ?_⟩
  by_cases hq : q = pm
  · subst hq
    unfold socialChoice_majorityRule
    split_ifs <;> rfl
  have hb := hpm q hq
  unfold socialChoice_Beats socialChoice_support at hb
  unfold socialChoice_majorityRule
  rw [ite_eq_left]
  have s1 : (univ.filter fun i => decide (U i q ≤ U i pm) = false) ⊆
      univ.filter fun i => U i pm < U i q := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_le] at hi ⊢
    exact hi
  have s2 : (univ.filter fun i => U i q < U i pm) ⊆
      univ.filter fun i => decide (U i q ≤ U i pm) = true := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi ⊢
    exact hi.le
  exact (card_le_card s1).trans_lt (hb.trans_le (card_le_card s2))

end StrategicVoting

section CondorcetParadox

/-- Acemoglu, Example 22.1, MS p. 981: the Condorcet profile with `a, b, c = 0, 1, 2`:
`a ≻₁ c ≻₁ b`, `b ≻₂ a ≻₂ c`, `c ≻₃ b ≻₃ a` (utilities are ranks). -/
def socialChoice_condorcetU : Fin 3 → Fin 3 → ℕ := ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]

/-- **Example 22.1 (the Condorcet paradox)** (Acemoglu, MS pp. 981–982): `b` beats `a`, `c` beats
`b` and `a` beats `c`, so open-agenda voting cycles and there is no Condorcet winner. -/
theorem example_22_1 :
    socialChoice_Beats socialChoice_condorcetU 1 0 ∧
      socialChoice_Beats socialChoice_condorcetU 2 1 ∧
      socialChoice_Beats socialChoice_condorcetU 0 2 ∧
      ∀ p, ¬definition_22_1 socialChoice_condorcetU p := by
  unfold definition_22_1
  decide

/-- Three voters whose worst policies `x`, `y`, `z` are distinct cannot all be single peaked
for the same ordering: one of `x, y, z` lies between the other two. -/
theorem socialChoice_not_all_singlePeaked {P V : Type*} [LinearOrder P] [LinearOrder V]
    {u v w : P → V} {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : ∀ t, u x ≤ u t) (hv : ∀ t, v y ≤ v t) (hw : ∀ t, w z ≤ w t) :
    ¬((∃ b, socialChoice_SinglePeaked u b) ∧ (∃ b, socialChoice_SinglePeaked v b) ∧
      ∃ b, socialChoice_SinglePeaked w b) := by
  rintro ⟨⟨bu, hbu⟩, ⟨bv, hbv⟩, ⟨bw, hbw⟩⟩
  have worst : ∀ {f : P → V} {b m : P}, socialChoice_SinglePeaked f b → (∀ t, f m ≤ f t) →
      ∀ {a c : P}, a < m → m < c → False := by
    intro f b m hf hm a c h1 h2
    rcases hf.middle h1 h2 with h | h
    · exact absurd (hm a) (not_le.2 h)
    · exact absurd (hm c) (not_le.2 h)
  rcases three_middle hxy hxz hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩
  · exact worst hbv hv h1 h2
  · exact worst hbv hv h1 h2
  · exact worst hbu hu h1 h2
  · exact worst hbu hu h1 h2
  · exact worst hbw hw h1 h2
  · exact worst hbw hw h1 h2

/-- **Exercise 22.21** (Acemoglu, MS p. 1016) and the claim on p. 983: for every ordering of
`{a, b, c}`, the preferences of at least one voter of the Condorcet profile are not single
peaked (the worst policies of voters `1, 2, 3` are `b, c, a`). -/
theorem exercise_22_21 (L : LinearOrder (Fin 3)) :
    ¬∀ i, ∃ b, @socialChoice_SinglePeaked (Fin 3) ℕ L _ (socialChoice_condorcetU i) b := by
  intro h
  exact @socialChoice_not_all_singlePeaked (Fin 3) ℕ L _ _ _ _ 1 2 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨h 0, h 1, h 2⟩

end CondorcetParadox

section Agendas

variable {H P V : Type*} [Fintype H] [LinearOrder V]

/-- The sophisticated outcome of an amendment agenda (Acemoglu, Example 22.2 and Exercise
22.22, MS pp. 985 and 1016–1017): the incumbent `w` faces the challengers in order; at each
stage every voter votes sincerely between the two continuation outcomes (the weakly dominant
vote at that stage, Theorem 22.3), and the challenger wins only if its continuation outcome
beats the incumbent's. -/
def socialChoice_agendaOutcome (U : H → P → V) : P → List P → P
  | w, [] => w
  | w, q :: rest =>
    if socialChoice_Beats U (socialChoice_agendaOutcome U q rest)
        (socialChoice_agendaOutcome U w rest) then socialChoice_agendaOutcome U q rest
    else socialChoice_agendaOutcome U w rest

/-- If the agenda contains a Condorcet winner, the sophisticated agenda outcome is that winner
(no transitivity of majority voting is needed). -/
theorem socialChoice_agendaOutcome_condorcet {U : H → P → V} {pm : P}
    (hpm : definition_22_1 U pm) (R : List P) :
    ∀ w, pm ∈ w :: R → socialChoice_agendaOutcome U w R = pm := by
  induction R with
  | nil =>
    intro w hw
    have e : pm = w := by simpa using hw
    rw [e]
    rfl
  | cons q rest ih =>
    intro w hw
    simp only [socialChoice_agendaOutcome]
    have hw' : pm = w ∨ pm = q ∨ pm ∈ rest := by simpa using hw
    rcases hw' with h | h | h
    · have e1 : socialChoice_agendaOutcome U w rest = pm := ih w (by simp [h])
      rw [e1]
      by_cases hq : socialChoice_agendaOutcome U q rest = pm
      · rw [hq, ite_eq_right (lt_irrefl _)]
      · rw [ite_eq_right (socialChoice_beats_asymm (hpm _ hq))]
    · have e1 : socialChoice_agendaOutcome U q rest = pm := ih q (by simp [h])
      rw [e1]
      by_cases hw2 : socialChoice_agendaOutcome U w rest = pm
      · rw [hw2, ite_eq_right (lt_irrefl _)]
      · rw [ite_eq_left (hpm _ hw2)]
    · rw [ih q (by simp [h]), ih w (by simp [h]), ite_eq_right (lt_irrefl _)]

/-- **Exercise 22.22(2)** (Acemoglu, MS pp. 1016–1017), corrected: with an odd number of voters
with single-peaked preferences, the `M − 1`-stage amendment agenda `p₁` vs `p₂`, the winner vs
`p₃`, …, over all policies, played in stagewise weakly undominated (sophisticated) votes,
implements the median bliss point. -/
theorem exercise_22_22_2 [LinearOrder P] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H))
    (p₁ : P) (R : List P) (hall : ∀ p, p ∈ p₁ :: R) :
    ∃ m, IsMedianAgent bliss m ∧ socialChoice_agendaOutcome U p₁ R = bliss m := by
  obtain ⟨pm, hpm, ⟨m, hm, rfl⟩, -⟩ := theorem_22_2 hSP hodd
  exact ⟨m, hm, socialChoice_agendaOutcome_condorcet hpm R p₁ (hall _)⟩

/-- Acemoglu, Example 22.2, MS p. 985: `a ≻₁ b ≻₁ c`, `b ≻₂ c ≻₂ a`, `c ≻₃ b ≻₃ a`, with
`a, b, c = 0, 1, 2`. -/
def socialChoice_example222U : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![0, 2, 1], ![0, 1, 2]]

/-- A voter's strategy in the two-stage agenda of Example 22.2: the first-round vote (`true` =
`a`, `false` = `b`), the vote in the subgame `a` vs `c` (`true` = `a`) and the vote in the
subgame `b` vs `c` (`true` = `b`). -/
abbrev socialChoice_TwoStageStrategy := Bool × Bool × Bool

/-- Majority among three votes. -/
def socialChoice_maj3 (v : Fin 3 → Bool) : Bool := decide (2 ≤ (univ.filter fun i => v i).card)

/-- The outcome of the two-stage agenda (`a` vs `b`, then the winner vs `c`). -/
def socialChoice_twoStageOutcome (σ : Fin 3 → socialChoice_TwoStageStrategy) : Fin 3 :=
  if socialChoice_maj3 fun i => (σ i).1 then
    (if socialChoice_maj3 fun i => (σ i).2.1 then 0 else 2)
  else (if socialChoice_maj3 fun i => (σ i).2.2 then 1 else 2)

/-- A subgame perfect Nash equilibrium of the two-stage agenda with utilities `U`: Nash in each
second-round subgame (`a` vs `c`, `b` vs `c`) and Nash in the whole game. -/
abbrev socialChoice_IsTwoStageSPNE (U : Fin 3 → Fin 3 → ℕ)
    (σ : Fin 3 → socialChoice_TwoStageStrategy) : Prop :=
  (∀ i b, U i (if socialChoice_maj3 (Function.update (fun j => (σ j).2.1) i b) then 0 else 2) ≤
      U i (if socialChoice_maj3 (fun j => (σ j).2.1) then 0 else 2)) ∧
    (∀ i b, U i (if socialChoice_maj3 (Function.update (fun j => (σ j).2.2) i b) then 1 else 2) ≤
      U i (if socialChoice_maj3 (fun j => (σ j).2.2) then 1 else 2)) ∧
    ∀ i s, U i (socialChoice_twoStageOutcome (Function.update σ i s)) ≤
      U i (socialChoice_twoStageOutcome σ)

/-- Sincere voting in both rounds of Example 22.2: first-round votes `a`, `b`, `b`; sincere
votes in both second-round subgames. -/
def socialChoice_sincere222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(true, true, true), (false, false, true), (false, false, false)]

/-- **Example 22.2** (Acemoglu, MS p. 985): the preferences are single peaked for `a < b < c`;
`b` is the Condorcet winner; sincere voting in the two-stage agenda yields `b`; but if voter `3`
deviates in the first round to `a`, the outcome is `c`, voter `3`'s bliss point, so sincere
first-round voting is not an equilibrium. -/
theorem example_22_2 :
    (∀ i, socialChoice_SinglePeaked (socialChoice_example222U i) i) ∧
      definition_22_1 socialChoice_example222U 1 ∧
      socialChoice_twoStageOutcome socialChoice_sincere222 = 1 ∧
      socialChoice_twoStageOutcome
        (Function.update socialChoice_sincere222 2 (true, false, false)) = 2 ∧
      socialChoice_example222U 2 1 < socialChoice_example222U 2 2 := by
  unfold definition_22_1
  decide

/-- The stagewise-undominated profile of Exercise 22.22(1): second-round votes are sincere,
first-round votes are sincere over the continuation outcomes (`a` leads to `c`, `b` to `b`):
voters `1` and `2` vote `b`, voter `3` votes `a`. -/
def socialChoice_spne222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(false, true, true), (false, false, true), (true, false, false)]

/-- A voter's strategy is stagewise weakly undominated (sophisticated): sincere in each
second-round subgame, and in the first round sincere over the continuation outcomes (the
sincere majority outcomes of the two subgames). -/
abbrev socialChoice_IsSophisticated222 (U : Fin 3 → Fin 3 → ℕ) (i : Fin 3)
    (s : socialChoice_TwoStageStrategy) : Prop :=
  s.2.1 = decide (U i 2 < U i 0) ∧ s.2.2 = decide (U i 2 < U i 1) ∧
    s.1 = decide
      (U i (if socialChoice_maj3 (fun j => decide (U j 2 < U j 1)) then 1 else 2) <
        U i (if socialChoice_maj3 (fun j => decide (U j 2 < U j 0)) then 0 else 2))

/-- **Exercise 22.22(1) = Exercise 22.24** (Acemoglu, MS pp. 1016–1017): in the two-stage agenda
of Example 22.2 the profile in which voters `1`, `2` vote `b` and voter `3` votes `a` in the
first round, with sincere second-round votes, is a subgame perfect Nash equilibrium with
outcome `b` (the median bliss point); it is the unique profile of stagewise weakly undominated
strategies. -/
theorem exercise_22_22_1 :
    socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_spne222 ∧
      socialChoice_twoStageOutcome socialChoice_spne222 = 1 ∧
      ∀ i s, socialChoice_IsSophisticated222 socialChoice_example222U i s ↔
        s = socialChoice_spne222 i := by
  decide

/-- **Exercise 22.24** (Acemoglu, MS p. 1017), a duplicate of Exercise 22.22(1): the subgame
perfect equilibrium of the game of Example 22.2 in stagewise undominated strategies. -/
theorem exercise_22_24 :
    socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_spne222 ∧
      socialChoice_twoStageOutcome socialChoice_spne222 = 1 ∧
      ∀ i s, socialChoice_IsSophisticated222 socialChoice_example222U i s ↔
        s = socialChoice_spne222 i :=
  exercise_22_22_1

/-- The profile in which everybody votes `a` in the first round and `a` in the subgame `a` vs
`c` (and sincerely in `b` vs `c`). -/
def socialChoice_allA222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(true, true, true), (true, true, true), (true, true, false)]

/-- The profile in which everybody votes `a` in the first round and `c` in the subgame `a` vs
`c` (and sincerely in `b` vs `c`). -/
def socialChoice_allC222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(true, false, true), (true, false, true), (true, false, false)]

/-- **Exercise 22.22(1)** (Acemoglu, MS p. 1016): the subgame perfect equilibria of the voting
game are not unique: unanimous votes make nobody pivotal, and each of `a`, `b`, `c` is the
outcome of some SPNE. -/
theorem exercise_22_22_1_all_outcomes :
    socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_allA222 ∧
      socialChoice_twoStageOutcome socialChoice_allA222 = 0 ∧
      socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_allC222 ∧
      socialChoice_twoStageOutcome socialChoice_allC222 = 2 := by
  decide

/-- **Exercise 22.22(2)** (Acemoglu, MS p. 1017) as printed ("the unique subgame perfect Nash
equilibrium implements the bliss point of the median voter") is false: in the case `M = 3`
of Example 22.2 (single-peaked, `H = 3`) there is an SPNE with outcome `c`, while the
median bliss point is `b`. The corrected statement is `exercise_22_22_2`. -/
theorem exercise_22_22_2_printed_false :
    (∀ i, socialChoice_SinglePeaked (socialChoice_example222U i) i) ∧
      IsMedianAgent (fun i : Fin 3 => i) 1 ∧
      ¬∀ σ, socialChoice_IsTwoStageSPNE socialChoice_example222U σ →
        socialChoice_twoStageOutcome σ = 1 := by
  refine ⟨by decide, by unfold IsMedianAgent; decide, fun h => ?_⟩
  have := h socialChoice_allC222 exercise_22_22_1_all_outcomes.2.2.1
  rw [exercise_22_22_1_all_outcomes.2.2.2] at this
  exact absurd this (by decide)

/-- Sincere voting in the agenda `a` vs `b`, then the winner vs `c` (Example 22.3). -/
def socialChoice_sincereAgendaOutcome (U : Fin 3 → Fin 3 → ℕ) (v1 : Fin 3 → Bool) : Fin 3 :=
  if socialChoice_maj3 v1 then
    (if socialChoice_maj3 (fun i => decide (U i 2 < U i 0)) then 0 else 2)
  else (if socialChoice_maj3 (fun i => decide (U i 2 < U i 1)) then 1 else 2)

/-- **Example 22.3** (Acemoglu, MS p. 985), for the Condorcet profile: with sincere voting in the
agenda `a` vs `b` then vs `c`, `b` wins the first round and `c` the second; if voter `2` votes
`a` in the first round, `a` wins both rounds, which voter `2` prefers to `c`. Agenda setting:
the sophisticated outcomes of the three agendas are `a` (`a` vs `b` first), `c` (`a` vs `c`
first) and `b` (`b` vs `c` first), so agent `1` picks the first and obtains `a`, agent `3` picks
the second and obtains `c`; in the second agenda agent `1` votes for `c` in the first round
(continuation `c` vs `b`), although `a ≻₁ c`. -/
theorem example_22_3 :
    socialChoice_sincereAgendaOutcome socialChoice_condorcetU ![true, false, false] = 2 ∧
      socialChoice_sincereAgendaOutcome socialChoice_condorcetU ![true, true, false] = 0 ∧
      socialChoice_condorcetU 1 2 < socialChoice_condorcetU 1 0 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 0 [1, 2] = 0 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 0 [2, 1] = 2 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 1 [2, 0] = 1 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 2 [1] = 2 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 0 [1] = 1 ∧
      socialChoice_condorcetU 0 1 < socialChoice_condorcetU 0 2 ∧
      socialChoice_condorcetU 0 2 < socialChoice_condorcetU 0 0 := by
  decide

end Agendas

section Exercise2220

/-- Exercise 22.20(1): a strict ranking of `{a, b, c}` recorded by its pairwise comparisons
`(a ≻ b, a ≻ c, b ≻ c)`. -/
abbrev arrow_Ranking3 := Bool × Bool × Bool

/-- The pairwise comparisons form a (transitive) strict ordering: no cycle `a ≻ b ≻ c ≻ a` or
`a ≺ b ≺ c ≺ a`. -/
abbrev arrow_IsLinear3 (s : arrow_Ranking3) : Prop :=
  (s.1 = true → s.2.2 = true → s.2.1 = true) ∧ (s.1 = false → s.2.2 = false → s.2.1 = false)

/-- Exercise 22.20(1): `φ` is Paretian when individual `1` has `a ≻ b ≻ c`: if individual `2`
agrees on a pair, so does society. -/
abbrev arrow_Paretian3 (φ : arrow_Ranking3 → arrow_Ranking3) : Prop :=
  ∀ s, arrow_IsLinear3 s → (s.1 = true → (φ s).1 = true) ∧ (s.2.1 = true → (φ s).2.1 = true) ∧
    (s.2.2 = true → (φ s).2.2 = true)

/-- Exercise 22.20(1): independence from irrelevant alternatives (individual `1` is fixed): the
social ranking of a pair depends only on individual `2`'s ranking of that pair. -/
abbrev arrow_IIA3 (φ : arrow_Ranking3 → arrow_Ranking3) : Prop :=
  ∀ s t, arrow_IsLinear3 s → arrow_IsLinear3 t → (s.1 = t.1 → (φ s).1 = (φ t).1) ∧
    (s.2.1 = t.2.1 → (φ s).2.1 = (φ t).2.1) ∧ (s.2.2 = t.2.2 → (φ s).2.2 = (φ t).2.2)

/-- **Exercise 22.20(1)** (Acemoglu, MS pp. 1015–1016), corrected: with two individuals, three
policies, strict orderings and individual `1`'s ranking fixed at `a ≻ b ≻ c`, the Paretian
social orderings `s = φ(s₂)` with strict transitive values satisfying independence from
irrelevant alternatives are exactly four: the two dictatorships `φ ≡ abc` and `φ(s₂) = s₂`, and
two non-dictatorial rules, "`c` last, individual `2` ranks `a` against `b`" and "`a` first,
individual `2` ranks `b` against `c`". (Individual `1`'s ranking does not vary, so the
unrestricted domain of Theorem 22.1 fails; see `exercise_22_20_1_printed_false`.) -/
theorem exercise_22_20_1 (φ : arrow_Ranking3 → arrow_Ranking3) (hP : arrow_Paretian3 φ)
    (hI : arrow_IIA3 φ) (hL : ∀ s, arrow_IsLinear3 s → arrow_IsLinear3 (φ s)) :
    (∀ s, arrow_IsLinear3 s → φ s = (true, true, true)) ∨ (∀ s, arrow_IsLinear3 s → φ s = s) ∨
      (∀ s, arrow_IsLinear3 s → φ s = (s.1, true, true)) ∨
      ∀ s, arrow_IsLinear3 s → φ s = (true, true, s.2.2) := by
  have h0 : arrow_IsLinear3 (false, false, false) := by decide
  have key : ∀ s, arrow_IsLinear3 s → φ s = (s.1 || (φ (false, false, false)).1,
      s.2.1 || (φ (false, false, false)).2.1, s.2.2 || (φ (false, false, false)).2.2) := by
    rintro ⟨a, b, c⟩ hs
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a
      · simpa using (hI _ _ hs h0).1 rfl
      · simpa using (hP _ hs).1 rfl
    · cases b
      · simpa using (hI _ _ hs h0).2.1 rfl
      · simpa using (hP _ hs).2.1 rfl
    · cases c
      · simpa using (hI _ _ hs h0).2.2 rfl
      · simpa using (hP _ hs).2.2 rfl
  have gen : ∀ f : arrow_Ranking3, (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
      arrow_IsLinear3 (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2)) →
      (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = (true, true, true)) ∨
      (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = s) ∨
      (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = (s.1, true, true)) ∨
      ∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = (true, true, s.2.2) := by
    rintro ⟨a, b, c⟩ hf
    cases a <;> cases b <;> cases c <;>
      first
        | exact Or.inl (by decide)
        | exact Or.inr (Or.inl (by decide))
        | exact Or.inr (Or.inr (Or.inl (by decide)))
        | exact Or.inr (Or.inr (Or.inr (by decide)))
        | exact absurd hf (by decide)
  rcases gen (φ (false, false, false)) (fun s hs => by rw [← key s hs]; exact hL s hs) with
    h | h | h | h
  · exact Or.inl fun s hs => by rw [key s hs]; exact h s hs
  · exact Or.inr (Or.inl fun s hs => by rw [key s hs]; exact h s hs)
  · exact Or.inr (Or.inr (Or.inl fun s hs => by rw [key s hs]; exact h s hs))
  · exact Or.inr (Or.inr (Or.inr fun s hs => by rw [key s hs]; exact h s hs))

/-- The rule "`c` last, individual `2` ranks `a` against `b`" of Exercise 22.20(1). -/
def arrow_mixedRule3 (s : arrow_Ranking3) : arrow_Ranking3 := (s.1, true, true)

/-- **Exercise 22.20(1)** (Acemoglu, MS pp. 1015–1016) as printed is false: with individual
`1`'s ranking fixed, the rule "`c` last, individual `2` ranks `a` against `b`" is Paretian,
satisfies independence from irrelevant alternatives and has strict transitive values, but it is
neither individual `1`'s ranking (`φ(bac) = bac`) nor individual `2`'s (`φ(cba) = bac`). -/
theorem exercise_22_20_1_printed_false :
    arrow_Paretian3 arrow_mixedRule3 ∧ arrow_IIA3 arrow_mixedRule3 ∧
      (∀ s, arrow_IsLinear3 s → arrow_IsLinear3 (arrow_mixedRule3 s)) ∧
      arrow_mixedRule3 (false, true, true) ≠ (true, true, true) ∧
      arrow_mixedRule3 (false, false, false) ≠ (false, false, false) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩ <;> unfold arrow_mixedRule3 <;> decide

/-- **Exercise 22.20(1)**, non-vacuity: both dictatorships satisfy the conditions. -/
theorem exercise_22_20_1_nonvacuous :
    (arrow_Paretian3 (fun _ => (true, true, true)) ∧ arrow_IIA3 (fun _ => (true, true, true)) ∧
      ∀ s, arrow_IsLinear3 s → arrow_IsLinear3 ((fun _ => (true, true, true)) s)) ∧
    (arrow_Paretian3 id ∧ arrow_IIA3 id ∧ ∀ s, arrow_IsLinear3 s → arrow_IsLinear3 (id s)) :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Exercise 22.20(2): the points of individual `1` (`6, 3, 1`) and of individual `2`
(`8, 4, 0`) by position (`0` = top); a ranking `r` gives the position `r x` of policy `x`. -/
def arrow_scoreTotal (r₁ r₂ : Fin 3 → Fin 3) (x : Fin 3) : ℕ :=
  (![6, 3, 1] : Fin 3 → ℕ) (r₁ x) + (![8, 4, 0] : Fin 3 → ℕ) (r₂ x)

/-- **Exercise 22.20(2)** (Acemoglu, MS p. 1016): the scoring rule is Paretian (if both rank `x`
above `y`, `x` gets more points) and not dictatorial, and it violates independence from
irrelevant alternatives: with `r₁ = abc`, the profiles `r₂ = cab` and `r₂ = cba` rank `a`
against `c` identically, yet society ranks `a` above `c` in the first and `c` above `a` in the
second. -/
theorem exercise_22_20_2 :
    (∀ r₁ r₂ : Fin 3 → Fin 3, ∀ x y, r₁ x < r₁ y → r₂ x < r₂ y →
      arrow_scoreTotal r₁ r₂ y < arrow_scoreTotal r₁ r₂ x) ∧
    (arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] 0 < arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] 1) ∧
    (arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] 2 < arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] 0) ∧
    (arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] 0 < arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] 2) := by
  refine ⟨fun r₁ r₂ x y h1 h2 => ?_, by decide, by decide, by decide⟩
  unfold arrow_scoreTotal
  generalize r₁ x = a at h1
  generalize r₁ y = b at h1
  generalize r₂ x = c at h2
  generalize r₂ y = d at h2
  revert a b c d
  decide

/-- **Exercise 22.20(3)** (Acemoglu, MS p. 1016): with the scoring rule, each individual can gain
by misreporting. If the true rankings are `abc` and `bac`, the winner is `b`; individual `1`
reporting `acb` makes `a` (his favourite) the winner. If the true rankings are `abc` and `cab`,
the winner is `a`; individual `2` reporting `cba` makes `c` (her favourite) the winner. -/
theorem exercise_22_20_3 :
    (∀ x, x ≠ 1 → arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] x <
        arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] 1) ∧
      (∀ x, x ≠ 0 → arrow_scoreTotal ![0, 2, 1] ![1, 0, 2] x <
        arrow_scoreTotal ![0, 2, 1] ![1, 0, 2] 0) ∧
      (∀ x, x ≠ 0 → arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] x <
        arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] 0) ∧
      ∀ x, x ≠ 2 → arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] x <
        arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] 2 := by
  decide

/-- Exercise 22.20(4): `a ≻₁ b ≻₁ c`, `c ≻₂ a ≻₂ b`, `b ≻₃ c ≻₃ a`. -/
def socialChoice_ex2220U : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]]

/-- **Exercise 22.20(4)** (Acemoglu, MS p. 1016): sincere pairwise voting gives `a ≻ b`, `b ≻ c`
and `c ≻ a`: the social ordering is intransitive, and there is no Condorcet winner. -/
theorem exercise_22_20_4 :
    socialChoice_Beats socialChoice_ex2220U 0 1 ∧ socialChoice_Beats socialChoice_ex2220U 1 2 ∧
      socialChoice_Beats socialChoice_ex2220U 2 0 ∧
      ∀ p, ¬definition_22_1 socialChoice_ex2220U p := by
  decide

/-- **Exercise 22.20(4)** (Acemoglu, MS p. 1016), relation to Theorem 22.1: with three
individuals and three policies, pairwise majority voting is a weakly Paretian social ordering
satisfying independence from irrelevant alternatives and is not dictatorial; by Theorem 22.1 it
cannot be transitive. -/
theorem exercise_22_20_4_arrow :
    arrow_IsSocialOrdering (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      arrow_WeaklyParetian (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      arrow_IIA (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      ¬arrow_Dictatorial (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      ¬arrow_Transitive (majorityRel (ι := Fin 3) (X := Fin 3)) := by
  have hS : arrow_IsSocialOrdering (majorityRel (ι := Fin 3) (X := Fin 3)) :=
    fun ρ _ => ⟨complete_refl (majorityRel_complete ρ), majorityRel_complete ρ⟩
  have hP : arrow_WeaklyParetian (majorityRel (ι := Fin 3) (X := Fin 3)) :=
    majorityRel_paretian _
  have hI : arrow_IIA (majorityRel (ι := Fin 3) (X := Fin 3)) :=
    (arrow_IIA_iff hS).2 (majorityRel_independent _)
  have hnd : ¬arrow_Dictatorial (majorityRel (ι := Fin 3) (X := Fin 3)) := by
    rw [arrow_dictatorial_iff]
    refine majorityRel_not_dictatorial (by decide) (x := 0) (y := 1) fun h => ?_
    refine ⟨splitProfile h ![1, 0, 0] ![0, 1, 0], fun i => natPref_rational _, ?_, fun i hi => ?_⟩
    · simp [splitProfile, natPref_strict_iff]
    · simp [splitProfile, hi, natPref_strict_iff]
  exact ⟨hS, hP, hI, hnd, fun ht => hnd (theorem_22_1 ⟨0, 1, 2, by decide, by decide, by decide⟩
    hS ht hP hI)⟩

/-- Exercise 22.20(5): individual `2` now has `b ≻ a ≻ c`. -/
def socialChoice_ex2220U5 : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 2, 0], ![0, 2, 1]]

/-- **Exercise 22.20(5)** (Acemoglu, MS p. 1016): with `b ≻₂ a ≻₂ c` the majority ordering is
`b ≻ a ≻ c`, transitive, with Condorcet winner `b`; all three preferences are single peaked for
`a < b < c` (bliss points `a, b, b`). -/
theorem exercise_22_20_5 :
    socialChoice_Beats socialChoice_ex2220U5 1 0 ∧ socialChoice_Beats socialChoice_ex2220U5 0 2 ∧
      socialChoice_Beats socialChoice_ex2220U5 1 2 ∧ definition_22_1 socialChoice_ex2220U5 1 ∧
      ∀ i, socialChoice_SinglePeaked (socialChoice_ex2220U5 i) (![0, 1, 1] i) := by
  decide

/-- **Exercise 22.20(6)** (Acemoglu, MS p. 1016): with an odd number of individuals whose strict
preferences are single peaked for a common ordering, the pairwise majority relation is
transitive (MWG Proposition 21.D.2), so no Condorcet cycle arises; this restricts the
unrestricted domain assumed in Theorem 22.1. -/
theorem exercise_22_20_6 {ι X : Type*} [Fintype ι] [LinearOrder X]
    (hodd : Odd (Fintype.card ι)) {ρ : Profile ι X} (hρ : ρ ∈ StrictSinglePeakedProfiles ι X) :
    TransitivePref (majorityRel ρ) :=
  ((proposition_21_D_2 hodd).1 ρ hρ).2

end Exercise2220

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Party competition and single crossing (Acemoglu, Sections 22.6.5–22.6.6)

Acemoglu, *Introduction to Modern Economic Growth*, Sections 22.6.5–22.6.6 (pp. 985–989) and
Exercises 22.25, 22.27–22.29 (pp. 1017–1018).

Two office-seeking parties announce platforms `pA, pB`; party `A` wins with probability
`P(pA, pB)` and the parties maximise `P Q` and `(1 − P) Q` ((22.39)). With sincere majority
voting, `P` is `1`, `0` or `1/2` (Assumption A4 at ties) (`downs_winProb`).

* (22.39)–(22.40) and Theorem 22.4: `equation_22_40`, `downs_nash_iff` (abstract form),
  `theorem_22_4` (H odd, single-peaked). As printed (no `H` odd, "the median-ranked bliss
  point") it is false: `theorem_22_4_printed_false`.
* Exercise 22.25 (without A4): `exercise_22_25`, `exercise_22_25_unique`,
  `exercise_22_25_not_unique`.
* The claim of p. 987 that with cycling there is no pure-strategy equilibrium:
  `downs_no_nash_of_cycle`, `downs_condorcet_no_nash`.
* Definition 22.3 (`definition_22_3`), Example 22.4 (`example_22_4`, and
  `example_22_4_printed_false`: with the printed order `a > b > c` the profile is not single
  crossing).
* Theorem 22.5 (extended MVT): `theorem_22_5`, with `H` odd (missing in the book;
  `theorem_22_5_printed_false`).
* Theorem 22.6 = Exercise 22.27: `theorem_22_6`, `exercise_22_27`.
* Exercise 22.28 (intermediate preferences, H odd): `exercise_22_28`; without `H` odd it is
  false: `exercise_22_28_printed_false`.
* Exercise 22.29 (divide the dollar): `exercise_22_29_2` (no Condorcet winner),
  `exercise_22_29_1_singleCrossing`, `exercise_22_29_1_intermediate`.
-/

namespace Acemoglu.PoliticalEconomy

open Kreps.ChoicePreferenceUtility MWG.SocialChoice Finset

section DownsAbstract

variable {X : Type*}

/-- Acemoglu, (22.39), MS p. 986: `(pA, pB)` is a Nash equilibrium of the platform game in which
party `A` maximises `P(pA, pB) Q` and party `B` maximises `(1 − P(pA, pB)) Q`. -/
def downs_IsNash (Pw : X → X → ℝ) (Q : ℝ) (pA pB : X) : Prop :=
  (∀ a, Pw a pB * Q ≤ Pw pA pB * Q) ∧ ∀ b, (1 - Pw pA b) * Q ≤ (1 - Pw pA pB) * Q

/-- Acemoglu, (22.40), MS p. 986: the median bliss point `pm` wins against every other
platform. -/
def downs_MedianWins (Pw : X → X → ℝ) (pm : X) : Prop :=
  (∀ a, a ≠ pm → Pw a pm = 0) ∧ ∀ b, b ≠ pm → Pw pm b = 1

/-- **Theorem 22.4**, abstract form (Acemoglu, MS pp. 986–987): under (22.40) and A4
(`P(pm, pm) = 1/2`), with `Q > 0`, `(pA, pB)` is an equilibrium iff `pA = pB = pm`. -/
theorem downs_nash_iff {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hA4 : Pw pm pm = 1 / 2) (pA pB : X) :
    downs_IsNash Pw Q pA pB ↔ pA = pm ∧ pB = pm := by
  constructor
  · rintro ⟨hA, hB⟩
    have hpA : pA = pm := by
      by_contra hne
      by_cases hpB : pB = pm
      · subst hpB
        have := hA pB
        rw [hA4, h40.1 pA hne] at this
        nlinarith
      · have h1 := hA pm
        have h2 := hB pm
        rw [h40.2 pB hpB] at h1
        rw [h40.1 pA hne] at h2
        nlinarith
    subst hpA
    refine ⟨rfl, ?_⟩
    by_contra hne
    have := hB pA
    rw [hA4, h40.2 pB hne] at this
    nlinarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · by_cases ha : a = pm
      · rw [ha]
      · rw [h40.1 a ha, hA4]
        nlinarith
    · by_cases hb : b = pm
      · rw [hb]
      · rw [h40.2 b hb, hA4]
        nlinarith

/-- **Exercise 22.25** (Acemoglu, MS p. 1017): Theorem 22.4 without A4. Let `P(pm, pm) = π` be
arbitrary. Then `(pm, pm)` is an equilibrium, and in every equilibrium the implemented policy
is `pm` with probability one: a party with a platform other than `pm` wins with probability
zero. -/
theorem exercise_22_25 {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hπ : 0 ≤ Pw pm pm ∧ Pw pm pm ≤ 1) :
    downs_IsNash Pw Q pm pm ∧ ∀ pA pB, downs_IsNash Pw Q pA pB →
      (pA ≠ pm → Pw pA pB = 0) ∧ (pB ≠ pm → Pw pA pB = 1) := by
  refine ⟨⟨fun a => ?_, fun b => ?_⟩, fun pA pB hN => ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · by_cases ha : a = pm
    · rw [ha]
    · rw [h40.1 a ha]
      nlinarith
  · by_cases hb : b = pm
    · rw [hb]
    · rw [h40.2 b hb]
      nlinarith
  · by_cases hpB : pB = pm
    · rw [hpB]
      exact h40.1 pA hA
    · have h1 := hN.2 pm
      rw [h40.1 pA hA] at h1
      have h2 := hN.1 pm
      rw [h40.2 pB hpB] at h2
      nlinarith
  · by_cases hpA : pA = pm
    · rw [hpA]
      exact h40.2 pB hB
    · have h1 := hN.1 pm
      rw [h40.2 pB hB] at h1
      have h2 := hN.2 pm
      rw [h40.1 pA hpA] at h2
      nlinarith

/-- **Exercise 22.25** (Acemoglu, MS p. 1017): if `0 < P(pm, pm) < 1`, `(pm, pm)` is the unique
equilibrium. -/
theorem exercise_22_25_unique {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hπ : 0 < Pw pm pm ∧ Pw pm pm < 1) (pA pB : X) :
    downs_IsNash Pw Q pA pB ↔ pA = pm ∧ pB = pm := by
  refine ⟨fun hN => ?_, ?_⟩
  · have key := (exercise_22_25 hQ h40 ⟨hπ.1.le, hπ.2.le⟩).2 pA pB hN
    have hpA : pA = pm := by
      by_contra hne
      have h0 := key.1 hne
      by_cases hpB : pB = pm
      · have := hN.1 pm
        rw [h0, hpB] at this
        nlinarith
      · rw [key.2 hpB] at h0
        norm_num at h0
    subst hpA
    refine ⟨rfl, ?_⟩
    by_contra hne
    have := hN.2 pA
    rw [h40.2 pB hne] at this
    nlinarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact (exercise_22_25 hQ h40 ⟨hπ.1.le, hπ.2.le⟩).1

/-- **Exercise 22.25** (Acemoglu, MS p. 1017): if `P(pm, pm) = 1` (and winning probabilities are
at most one), platform convergence fails: `(pm, b)` is an equilibrium for every `b` (party `A`
wins for sure and party `B` cannot change that). -/
theorem exercise_22_25_not_unique {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hπ : Pw pm pm = 1) (hP1 : ∀ a b, Pw a b ≤ 1) (b : X) :
    downs_IsNash Pw Q pm b := by
  have hone : ∀ b', Pw pm b' = 1 := by
    intro b'
    by_cases h : b' = pm
    · rw [h, hπ]
    · exact h40.2 b' h
  refine ⟨fun a => ?_, fun b' => ?_⟩
  · rw [hone b]
    nlinarith [hP1 a b]
  · rw [hone b', hone b]

end DownsAbstract

section DownsVoting

variable {H P V : Type*} [Fintype H] [LinearOrder V]

open Classical in
/-- A coalition of at least half of an odd electorate strictly preferring `p` to `q` makes `p`
beat `q` (the counting step of the MVT proofs; MWG `majority_of_supporters`). -/
theorem downs_beats_of_coalition {U : H → P → V} {p q : P} (S : Finset H)
    (hS : Fintype.card H ≤ 2 * S.card) (hodd : Odd (Fintype.card H))
    (hpref : ∀ i ∈ S, U i q < U i p) : socialChoice_Beats U p q := by
  have := (majority_of_supporters (socialChoice_rel U) S hS
    fun i hi => (socialChoice_rel_strict U i p q).2 (hpref i hi)).2 hodd
  simp only [socialChoice_rel_strict] at this
  convert this

/-- Beating depends only on the strict preferences. -/
theorem socialChoice_beats_congr {V' : Type*} [LinearOrder V'] {U : H → P → V}
    {U' : H → P → V'} (h : ∀ i x y, U i x < U i y ↔ U' i x < U' i y) (p q : P) :
    socialChoice_Beats U p q ↔ socialChoice_Beats U' p q := by
  unfold socialChoice_Beats socialChoice_support
  rw [filter_congr (fun i _ => h i p q), filter_congr (fun i _ => h i q p)]

/-- Acemoglu, (22.39)–(22.40), A4, MS p. 986: with sincere majority voting, party `A` wins for
sure if its platform beats `B`'s, loses for sure if it is beaten, and wins with probability
`1/2` otherwise. -/
noncomputable def downs_winProb (U : H → P → V) (pA pB : P) : ℝ :=
  if socialChoice_Beats U pA pB then 1 else if socialChoice_Beats U pB pA then 0 else 1 / 2

/-- **(22.40)** (Acemoglu, MS p. 986): if `pm` is a Condorcet winner, it wins against every other
platform, and A4 holds at `(pm, pm)`. -/
theorem equation_22_40 {U : H → P → V} {pm : P} (h : definition_22_1 U pm) :
    downs_MedianWins (downs_winProb U) pm ∧ downs_winProb U pm pm = 1 / 2 := by
  refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [downs_winProb, ite_eq_right (socialChoice_beats_asymm (h a ha)), ite_eq_left (h a ha)]
  · rw [downs_winProb, ite_eq_left (h b hb)]
  · rw [downs_winProb, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]

/-- Without a Condorcet winner (every platform is beaten by some other), the platform game has
no pure-strategy equilibrium (Acemoglu, MS p. 987). -/
theorem downs_no_nash_of_cycle {U : H → P → V} {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ x, ∃ y, socialChoice_Beats U y x) (pA pB : P) :
    ¬downs_IsNash (downs_winProb U) Q pA pB := by
  rintro ⟨hA, hB⟩
  obtain ⟨y, hy⟩ := h pB
  have hy1 : downs_winProb U y pB = 1 := by rw [downs_winProb, ite_eq_left hy]
  by_cases hAB : socialChoice_Beats U pA pB
  · obtain ⟨z, hz⟩ := h pA
    have hz0 : downs_winProb U pA z = 0 := by
      rw [downs_winProb, ite_eq_right (socialChoice_beats_asymm hz), ite_eq_left hz]
    have h1 : downs_winProb U pA pB = 1 := by rw [downs_winProb, ite_eq_left hAB]
    have := hB z
    rw [hz0, h1] at this
    nlinarith
  · have hle : downs_winProb U pA pB ≤ 1 / 2 := by
      unfold downs_winProb
      split_ifs <;> norm_num
    have := hA y
    rw [hy1] at this
    nlinarith

/-- Acemoglu, MS p. 987 ("there is no pure strategy equilibrium in the political competition
game" with the Condorcet profile of Example 22.1; the book refers to Exercise 22.27, which is
the proof of Theorem 22.6). -/
theorem downs_condorcet_no_nash {Q : ℝ} (hQ : 0 < Q) (pA pB : Fin 3) :
    ¬downs_IsNash (downs_winProb socialChoice_condorcetU) Q pA pB :=
  downs_no_nash_of_cycle hQ (by decide) pA pB

/-- **Theorem 22.4 (Downsian Policy Convergence Theorem)** (Acemoglu, MS p. 986), with `H` odd:
two office-seeking parties, sincere voters with single-peaked preferences and A4; then `(pA, pB)`
is an equilibrium iff both parties choose the median bliss point `pm`. -/
theorem theorem_22_4 [LinearOrder P] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H))
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ pm, (∃ m, IsMedianAgent bliss m ∧ bliss m = pm) ∧
      ∀ pA pB, downs_IsNash (downs_winProb U) Q pA pB ↔ pA = pm ∧ pB = pm := by
  obtain ⟨pm, hpm, hmed, -⟩ := theorem_22_2 hSP hodd
  obtain ⟨h40, hA4⟩ := equation_22_40 hpm
  exact ⟨pm, hmed, downs_nash_iff hQ h40 hA4⟩

/-- **Theorem 22.4** (Acemoglu, MS p. 986) as printed (no parity assumption) is false: with two
voters with bliss points `0` and `1` on `{0, 1}` (single peaked), every pair of platforms
ties, so `(0, 1)` is an equilibrium without convergence, whichever bliss point is called the
median-ranked one. -/
theorem theorem_22_4_printed_false :
    (∀ i : Fin 2, socialChoice_SinglePeaked (fun p : Fin 2 => if p = i then 1 else 0) i) ∧
      ∀ pm : Fin 2, ¬∀ pA pB, downs_IsNash
        (downs_winProb fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) 1 pA pB →
          pA = pm ∧ pB = pm := by
  refine ⟨exercise_22_23_no_strict_winner.1, fun pm h => ?_⟩
  have hb : ∀ a b : Fin 2, ¬socialChoice_Beats
      (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) a b := by decide
  have hw : ∀ a b : Fin 2, downs_winProb
      (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) a b = 1 / 2 := by
    intro a b
    rw [downs_winProb, ite_eq_right (hb a b), ite_eq_right (hb b a)]
  have hN : ∀ a b : Fin 2, downs_IsNash
      (downs_winProb fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) 1 a b :=
    fun a b => ⟨fun a' => by rw [hw, hw], fun b' => by rw [hw, hw]⟩
  have h1 := h 0 1 (hN 0 1)
  have h2 := h 1 0 (hN 1 0)
  rw [← h1.1] at h2
  exact absurd h2.1 (by decide)

end DownsVoting

section SingleCrossing

variable {H A P V : Type*}

/-- **Definition 22.3** (Acemoglu, MS p. 988): with policies and voters ordered (voter `i` by
`α i`), preferences are single crossing if for `p > p'` and `α i' > α i`, or `p < p'` and
`α i' < α i`, `U(p; αᵢ) > U(p'; αᵢ)` implies `U(p; αᵢ') > U(p'; αᵢ')`. -/
abbrev definition_22_3 [LinearOrder A] [LinearOrder P] [LinearOrder V] (U : H → P → V)
    (α : H → A) : Prop :=
  ∀ p p' i i', ((p' < p ∧ α i < α i') ∨ (p < p' ∧ α i' < α i)) → U i p' < U i p →
    U i' p' < U i' p

variable [Fintype H] [LinearOrder A] [LinearOrder P] [LinearOrder V]

/-- **Theorem 22.5 (Extended Median Voter Theorem)** (Acemoglu, MS p. 988), with the hypotheses
it needs: an odd number of voters (missing in the book), each with a unique bliss point, and
voters with the same `α` having the same preferences (as in the book's `U(p; αᵢ)`). Under
single crossing, the bliss point of the voter with the median `α` is a Condorcet winner. The
book's proof transfers `pₘ ≻ p'` for `p' > pₘ` to the voters with `αᵢ > αₘ`; Definition 22.3
transfers it to `αᵢ < αₘ` (used here). -/
theorem theorem_22_5 {U : H → P → V} {α : H → A} {bliss : H → P}
    (hbliss : ∀ i q, q ≠ bliss i → U i q < U i (bliss i))
    (hsame : ∀ i j, α i = α j → ∀ p q, U i p < U i q → U j p < U j q)
    (hSC : definition_22_3 U α) (hodd : Odd (Fintype.card H)) :
    ∃ m, IsMedianAgent α m ∧ ∀ m', IsMedianAgent α m' → definition_22_1 U (bliss m') := by
  have hne : Nonempty H := Fintype.card_pos_iff.1 hodd.pos
  obtain ⟨m, hm⟩ := median_exists α
  refine ⟨m, hm, fun m' hm' q hq => ?_⟩
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · refine downs_beats_of_coalition (univ.filter fun i => α m' ≤ α i) hm'.1 hodd fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases eq_or_lt_of_le hi with e | e
    · exact hsame m' i e _ _ (hbliss m' q hq)
    · exact hSC (bliss m') q m' i (Or.inl ⟨hlt, e⟩) (hbliss m' q hq)
  · refine downs_beats_of_coalition (univ.filter fun i => α i ≤ α m') hm'.2 hodd fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases eq_or_lt_of_le hi with e | e
    · exact hsame m' i e.symm _ _ (hbliss m' q hq)
    · exact hSC (bliss m') q m' i (Or.inr ⟨hgt, e⟩) (hbliss m' q hq)

/-- **Theorem 22.6 (Extended Downsian Policy Convergence)** (Acemoglu, MS p. 989), under the
hypotheses of `theorem_22_5`: with A4, `(pA, pB)` is an equilibrium iff both parties choose the
bliss point of the median voter. -/
theorem theorem_22_6 {U : H → P → V} {α : H → A} {bliss : H → P}
    (hbliss : ∀ i q, q ≠ bliss i → U i q < U i (bliss i))
    (hsame : ∀ i j, α i = α j → ∀ p q, U i p < U i q → U j p < U j q)
    (hSC : definition_22_3 U α) (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ m, IsMedianAgent α m ∧
      ∀ pA pB, downs_IsNash (downs_winProb U) Q pA pB ↔ pA = bliss m ∧ pB = bliss m := by
  obtain ⟨m, hm, hw⟩ := theorem_22_5 hbliss hsame hSC hodd
  obtain ⟨h40, hA4⟩ := equation_22_40 (hw m hm)
  exact ⟨m, hm, downs_nash_iff hQ h40 hA4⟩

/-- **Exercise 22.27** (Acemoglu, MS p. 1017): prove Theorem 22.6. -/
theorem exercise_22_27 {U : H → P → V} {α : H → A} {bliss : H → P}
    (hbliss : ∀ i q, q ≠ bliss i → U i q < U i (bliss i))
    (hsame : ∀ i j, α i = α j → ∀ p q, U i p < U i q → U j p < U j q)
    (hSC : definition_22_3 U α) (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ m, IsMedianAgent α m ∧
      ∀ pA pB, downs_IsNash (downs_winProb U) Q pA pB ↔ pA = bliss m ∧ pB = bliss m :=
  theorem_22_6 hbliss hsame hSC hodd hQ

end SingleCrossing

section Example224

/-- Acemoglu, Example 22.4, MS p. 988, with the policies ordered `a < b < c` (`a, b, c = 0, 1, 2`):
`a ≻₁ b ≻₁ c`, `a ≻₂ c ≻₂ b`, `c ≻₃ b ≻₃ a`. -/
def downs_ex224U : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![2, 0, 1], ![0, 1, 2]]

/-- Example 22.4 with the printed order `a > b > c` (`a, b, c = 2, 1, 0`). -/
def downs_ex224Uprinted : Fin 3 → Fin 3 → ℕ := ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0]]

/-- **Example 22.4** (Acemoglu, MS p. 988), corrected: for the order `a < b < c` and voters
`1 < 2 < 3` the profile satisfies single crossing; it is single peaked for no ordering of the
policies; and the bliss point `a` of the median voter `2` is the Condorcet winner. -/
theorem example_22_4 :
    definition_22_3 downs_ex224U (fun i : Fin 3 => i) ∧
      (∀ L : LinearOrder (Fin 3), ¬∀ i, ∃ b, @socialChoice_SinglePeaked (Fin 3) ℕ L _
        (downs_ex224U i) b) ∧
      definition_22_1 downs_ex224U 0 := by
  refine ⟨by decide, fun L h => ?_, by decide⟩
  exact @socialChoice_not_all_singlePeaked (Fin 3) ℕ L _ _ _ _ 2 1 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨h 0, h 1, h 2⟩

/-- **Example 22.4** (Acemoglu, MS p. 988) as printed is false: with the stated order
`a > b > c` and voters `1 < 2 < 3`, the profile does not satisfy single crossing (voter `1`
prefers the higher policy `a` to `b`, voter `3` does not). -/
theorem example_22_4_printed_false :
    ¬definition_22_3 downs_ex224Uprinted (fun i : Fin 3 => i) := by
  decide

/-- **Theorem 22.5** (Acemoglu, MS p. 988) as printed (no parity assumption) is false: two
voters `α = 0, 1` with bliss points `0`, `1` on `{0, 1}` satisfy single crossing, every voter is
a median voter, and there is no Condorcet winner. -/
theorem theorem_22_5_printed_false :
    definition_22_3 (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0)
        (fun i : Fin 2 => i) ∧
      IsMedianAgent (fun i : Fin 2 => i) 0 ∧ IsMedianAgent (fun i : Fin 2 => i) 1 ∧
      ∀ p, ¬definition_22_1 (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) p :=
  by
  refine ⟨by decide, ?_, ?_, fun p h => exercise_22_23_no_strict_winner.2 ⟨p, h⟩⟩ <;>
    unfold IsMedianAgent <;> decide

end Example224

section IntermediatePreferences

variable {H A P : Type*} [Fintype H] [LinearOrder A]

/-- **Exercise 22.28** (Acemoglu, MS pp. 1017–1018), intermediate preferences
`U(p; αᵢ) = J₁(p) + K(αᵢ) J₂(p)` with `K` monotone, on any policy set (e.g. `P ⊆ ℝ^I`), with an
odd number of voters (needed, as in Theorem 22.5): the bliss point of the voter with the median
`α`, if it is that voter's unique best policy, is a Condorcet winner. -/
theorem exercise_22_28 (J₁ J₂ : P → ℝ) (K : A → ℝ) (hK : Monotone K ∨ Antitone K) (α : H → A)
    (hodd : Odd (Fintype.card H)) {m : H} (hm : IsMedianAgent α m) {pm : P}
    (hpm : ∀ q, q ≠ pm → J₁ q + K (α m) * J₂ q < J₁ pm + K (α m) * J₂ pm) :
    definition_22_1 (fun i p => J₁ p + K (α i) * J₂ p) pm := by
  intro q hq
  have h0 := hpm q hq
  have up : 0 ≤ J₂ pm - J₂ q → ∀ k, K (α m) ≤ k → J₁ q + k * J₂ q < J₁ pm + k * J₂ pm :=
    fun hd k hk => by nlinarith
  have dn : J₂ pm - J₂ q ≤ 0 → ∀ k, k ≤ K (α m) → J₁ q + k * J₂ q < J₁ pm + k * J₂ pm :=
    fun hd k hk => by nlinarith
  rcases le_total 0 (J₂ pm - J₂ q) with hd | hd <;> rcases hK with hK | hK
  · exact downs_beats_of_coalition (univ.filter fun i => α m ≤ α i) hm.1 hodd fun i hi =>
      up hd _ (hK (by simpa using hi))
  · exact downs_beats_of_coalition (univ.filter fun i => α i ≤ α m) hm.2 hodd fun i hi =>
      up hd _ (hK (by simpa using hi))
  · exact downs_beats_of_coalition (univ.filter fun i => α i ≤ α m) hm.2 hodd fun i hi =>
      dn hd _ (hK (by simpa using hi))
  · exact downs_beats_of_coalition (univ.filter fun i => α m ≤ α i) hm.1 hodd fun i hi =>
      dn hd _ (hK (by simpa using hi))

/-- **Exercise 22.28** (Acemoglu, MS pp. 1017–1018) as printed (no parity assumption) is false:
two voters with intermediate preferences `U(p; α) = K(α) (p − 1/2)` on `P = {0, 1}`, with
`K(0) = −1`, `K(1) = 1` (monotone), have bliss points `0` and `1`; both are median voters and
there is no Condorcet winner. -/
theorem exercise_22_28_printed_false :
    Monotone (![-1, 1] : Fin 2 → ℝ) ∧ IsMedianAgent (fun i : Fin 2 => i) 0 ∧
      IsMedianAgent (fun i : Fin 2 => i) 1 ∧
      ∀ pm : Fin 2, ¬definition_22_1
        (fun i (p : Fin 2) => (0 : ℝ) + (![-1, 1] : Fin 2 → ℝ) i * ((p : ℝ) - 1 / 2)) pm := by
  refine ⟨fun a b hab => ?_, by unfold IsMedianAgent; decide, by unfold IsMedianAgent; decide,
    fun pm h => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · have hrep : ∀ (i : Fin 2) (x y : Fin 2),
        (0 : ℝ) + (![-1, 1] : Fin 2 → ℝ) i * ((x : ℝ) - 1 / 2) <
            0 + (![-1, 1] : Fin 2 → ℝ) i * ((y : ℝ) - 1 / 2) ↔
          (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) i x <
            (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) i y := by
      intro i x y
      fin_cases i <;> fin_cases x <;> fin_cases y <;> norm_num
    refine exercise_22_23_no_strict_winner.2 ⟨pm, fun q hq => ?_⟩
    exact (socialChoice_beats_congr hrep pm q).1 (h q hq)

end IntermediatePreferences

section DivideTheDollar

/-- Acemoglu, Exercise 22.29, MS p. 1018: the policies `(x₁, x₂)` with `x₁, x₂ ≥ 0`,
`x₁ + x₂ ≤ 1`; individual `3` receives `1 − x₁ − x₂`. -/
abbrev downs_Simplex := {x : ℝ × ℝ // 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- Individual `i`'s share (and utility) under the policy `x`. -/
def downs_share (i : Fin 3) (x : downs_Simplex) : ℝ :=
  (![x.1.1, x.1.2, 1 - x.1.1 - x.1.2] : Fin 3 → ℝ) i

/-- **Exercise 22.29(2)** (Acemoglu, MS p. 1018): every division of the dollar is beaten by
another (take the share of one individual with a positive share and split it between the other
two), so there is no Condorcet winner. -/
theorem exercise_22_29_2 (x : downs_Simplex) :
    (∃ y, socialChoice_Beats downs_share y x) ∧ ¬definition_22_1 downs_share x := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := x
  have key : ∃ y, socialChoice_Beats downs_share y ⟨(a, b), ha, hb, hab⟩ := by
    rcases lt_or_eq_of_le ha with ha' | ha'
    · refine ⟨⟨(0, b + a / 2), le_rfl, by linarith, by simp only; linarith⟩,
        downs_beats_of_coalition {1, 2} (by decide) hodd fun i hi => ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [downs_share] <;> linarith
    rcases lt_or_eq_of_le hb with hb' | hb'
    · refine ⟨⟨(a + b / 2, 0), by linarith, le_rfl, by simp only; linarith⟩,
        downs_beats_of_coalition {0, 2} (by decide) hodd fun i hi => ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [downs_share] <;> linarith
    · subst ha' hb'
      refine ⟨⟨(1 / 2, 1 / 2), by norm_num, by norm_num, by norm_num⟩,
        downs_beats_of_coalition {0, 1} (by decide) hodd fun i hi => ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [downs_share]
  refine ⟨key, fun h => ?_⟩
  obtain ⟨y, hy⟩ := key
  have hne : y ≠ ⟨(a, b), ha, hb, hab⟩ := by
    rintro rfl
    exact lt_irrefl _ hy
  exact socialChoice_beats_asymm hy (h y hne)

/-- The bliss points of Exercise 22.29: everything to individual `i`. -/
def downs_dollarBliss (i : Fin 3) : downs_Simplex :=
  (![⟨(1, 0), by norm_num⟩, ⟨(0, 1), by norm_num⟩, ⟨(0, 0), by norm_num⟩] : Fin 3 → downs_Simplex) i

/-- Each individual's unique best division gives him the whole dollar. -/
theorem downs_dollarBliss_spec (i : Fin 3) (q : downs_Simplex) (hq : q ≠ downs_dollarBliss i) :
    downs_share i q < downs_share i (downs_dollarBliss i) := by
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := q
  simp only at ha hb hab
  fin_cases i <;> simp only [downs_dollarBliss, downs_share, Fin.zero_eta, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.mk_one, Fin.reduceFinMk, ne_eq, Subtype.mk.injEq, Prod.mk.injEq]
    at hq ⊢
  · by_contra h
    exact hq ⟨by linarith, by linarith⟩
  · by_contra h
    exact hq ⟨by linarith, by linarith⟩
  · by_contra h
    exact hq ⟨by linarith, by linarith⟩

/-- **Exercise 22.29(1)** (Acemoglu, MS p. 1018), single crossing: for no ordering of the
divisions and no ordering `α` of the individuals that distinguishes them are the preferences
single crossing (otherwise Theorem 22.5 would give a Condorcet winner, contradicting
`exercise_22_29_2`). -/
theorem exercise_22_29_1_singleCrossing (LP : LinearOrder downs_Simplex) {A : Type*}
    [LinearOrder A] (α : Fin 3 → A) (hα : Function.Injective α) :
    ¬@definition_22_3 (Fin 3) A downs_Simplex ℝ _ LP _ downs_share α := by
  intro hSC
  obtain ⟨m, hm, hw⟩ := @theorem_22_5 (Fin 3) A downs_Simplex ℝ _ _ LP _ downs_share α
    downs_dollarBliss downs_dollarBliss_spec (fun i j hij p q h => by rwa [← hα hij]) hSC
    (by decide)
  exact (exercise_22_29_2 (downs_dollarBliss m)).2 (hw m hm)

/-- **Exercise 22.29(1)** (Acemoglu, MS p. 1018), intermediate preferences: for no ordering `α`
of the individuals are the preferences intermediate in the sense of Exercise 22.28, i.e. no
`J₁`, `J₂` and monotone `K` make `J₁ + K(αᵢ) J₂` represent individual `i`'s strict preferences
(otherwise Exercise 22.28 would give a Condorcet winner). -/
theorem exercise_22_29_1_intermediate {A : Type*} [LinearOrder A] (α : Fin 3 → A)
    (J₁ J₂ : downs_Simplex → ℝ) (K : A → ℝ) (hK : Monotone K ∨ Antitone K) :
    ¬∀ i x y, downs_share i x < downs_share i y ↔
      J₁ x + K (α i) * J₂ x < J₁ y + K (α i) * J₂ y := by
  intro hrep
  obtain ⟨m, hm⟩ := median_exists α
  have hpm : ∀ q, q ≠ downs_dollarBliss m → J₁ q + K (α m) * J₂ q <
      J₁ (downs_dollarBliss m) + K (α m) * J₂ (downs_dollarBliss m) := fun q hq =>
    (hrep m q _).1 (downs_dollarBliss_spec m q hq)
  have hw := exercise_22_28 J₁ J₂ K hK α (by decide) hm hpm
  obtain ⟨y, hy⟩ := (exercise_22_29_2 (downs_dollarBliss m)).1
  have hy' := (socialChoice_beats_congr hrep y (downs_dollarBliss m)).1 hy
  have hne : y ≠ downs_dollarBliss m := by
    rintro rfl
    exact lt_irrefl _ hy
  exact socialChoice_beats_asymm hy' (hw y hne)

end DivideTheDollar

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Downsian competition with a uniform electorate (Acemoglu, Exercise 22.26)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 22.26 (p. 1017). A continuum of
voters with bliss points uniform on `[0, 1]` votes for the nearest platform (symmetric
single-peaked preferences); parties at the same position split their voters equally.

* Two parties: `downs_share2` is the vote share of the party at `x` against a party at `y`;
  `downs_share2_eq_volume` checks it against the Lebesgue measure of the voters closer to `x`.
  `exercise_22_26_1_share` and `exercise_22_26_1_prob`: with either objective (vote share,
  probability of winning) the unique equilibrium is `pA = pB = 1/2`.
* Three parties: `downs_share3` (the length of a party's cell divided by the number of parties
  at its position) and `downs_win3` (winning probability under plurality with equal tie
  breaking). `exercise_22_26_2_no_convergence` (no equilibrium with all three parties at the
  same position) and `exercise_22_26_2_example` (`(1/8, 1/8, 3/4)` is an equilibrium) for
  probability-maximising parties; the full characterisation is not formalised.
  `exercise_22_26_3`: with vote-share-maximising parties there is no pure-strategy equilibrium.
  Part (4) (the mixed equilibrium) is not formalised.
-/

namespace Acemoglu.PoliticalEconomy

section TwoParties

/-- Exercise 22.26(1): the vote share of a party at `x` against a party at `y`, voters uniform on
`[0, 1]` voting for the nearest platform (equal split if `x = y`). -/
noncomputable def downs_share2 (x y : ℝ) : ℝ :=
  if x < y then (x + y) / 2 else if y < x then 1 - (x + y) / 2 else 1 / 2

/-- The two vote shares add up to one. -/
theorem downs_share2_add (x y : ℝ) : downs_share2 x y + downs_share2 y x = 1 := by
  unfold downs_share2
  split_ifs <;> linarith

/-- For `0 ≤ x < y ≤ 1`, `downs_share2 x y` is the Lebesgue measure of the voters in `[0, 1]`
strictly closer to `x` than to `y`. -/
theorem downs_share2_eq_volume {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) 1 | |t - x| < |t - y|}).toReal =
      downs_share2 x y := by
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 | |t - x| < |t - y|} = Set.Ico 0 ((x + y) / 2) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    rw [← sq_lt_sq]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, by nlinarith⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by linarith⟩, by nlinarith⟩
  rw [hset, Real.volume_Ico, downs_share2, ite_eq_left hxy, sub_zero,
    ENNReal.toReal_ofReal (by linarith)]

/-- A party facing an opponent at `y` can always secure a vote share of one half (by copying). -/
theorem downs_share2_copy (y : ℝ) : downs_share2 y y = 1 / 2 := by
  simp [downs_share2]

/-- If the vote shares are one half but the platforms are not both `1/2`, some deviation of
party `A` within `[0, 1]` wins more than half of the votes. -/
theorem downs_share2_improve {pA pB : ℝ} (hA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hB : pB ∈ Set.Icc (0 : ℝ) 1) (h : downs_share2 pA pB = 1 / 2)
    (hne : ¬(pA = 1 / 2 ∧ pB = 1 / 2)) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < downs_share2 a pB := by
  obtain ⟨hA0, hA1⟩ := hA
  obtain ⟨hB0, hB1⟩ := hB
  unfold downs_share2 at h
  rcases lt_trichotomy pA pB with hl | he | hg
  · rw [ite_eq_left hl] at h
    refine ⟨(pA + pB) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [downs_share2, ite_eq_left (by linarith)]
    linarith
  · subst he
    rcases lt_trichotomy pA (1 / 2) with h1 | h1 | h1
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [downs_share2, ite_eq_right (by linarith), ite_eq_left h1]
      linarith
    · exact absurd ⟨h1, h1⟩ hne
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [downs_share2, ite_eq_left h1]
      linarith
  · rw [ite_eq_right (by linarith), ite_eq_left hg] at h
    refine ⟨(pA + pB) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [downs_share2, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    linarith

/-- At `(1/2, 1/2)` no deviation of a party wins more than half of the votes. -/
theorem downs_share2_half (a : ℝ) : downs_share2 a (1 / 2) ≤ 1 / 2 := by
  unfold downs_share2
  split_ifs <;> linarith

/-- **Exercise 22.26(1)** (Acemoglu, MS p. 1017), vote-share-maximising parties: `(pA, pB)` is an
equilibrium (each platform in `[0, 1]` maximises its party's vote share given the other) iff
`pA = pB = 1/2`. -/
theorem exercise_22_26_1_share {pA pB : ℝ} (hA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hB : pB ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ a ∈ Set.Icc (0 : ℝ) 1, downs_share2 a pB ≤ downs_share2 pA pB) ∧
        ∀ b ∈ Set.Icc (0 : ℝ) 1, downs_share2 b pA ≤ downs_share2 pB pA) ↔
      pA = 1 / 2 ∧ pB = 1 / 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have s1 := h1 pB hB
    have s2 := h2 pA hA
    rw [downs_share2_copy] at s1 s2
    have hsum := downs_share2_add pA pB
    have hh : downs_share2 pA pB = 1 / 2 := by linarith
    by_contra hne
    obtain ⟨a, ha, hlt⟩ := downs_share2_improve hA hB hh hne
    linarith [h1 a ha]
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun a _ => by rw [downs_share2_copy]; exact downs_share2_half a,
      fun b _ => by rw [downs_share2_copy]; exact downs_share2_half b⟩

/-- Exercise 22.26(1): the probability that the party at `x` wins against a party at `y`. -/
noncomputable def downs_win2 (x y : ℝ) : ℝ :=
  if 1 / 2 < downs_share2 x y then 1 else if downs_share2 x y < 1 / 2 then 0 else 1 / 2

theorem downs_win2_add (x y : ℝ) : downs_win2 x y + downs_win2 y x = 1 := by
  have := downs_share2_add x y
  unfold downs_win2
  split_ifs <;> linarith

/-- **Exercise 22.26(1)** (Acemoglu, MS p. 1017), parties maximising the probability of coming to
power: `(pA, pB)` is an equilibrium iff `pA = pB = 1/2`. -/
theorem exercise_22_26_1_prob {pA pB : ℝ} (hA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hB : pB ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ a ∈ Set.Icc (0 : ℝ) 1, downs_win2 a pB ≤ downs_win2 pA pB) ∧
        ∀ b ∈ Set.Icc (0 : ℝ) 1, downs_win2 b pA ≤ downs_win2 pB pA) ↔
      pA = 1 / 2 ∧ pB = 1 / 2 := by
  have hcopy : ∀ y, downs_win2 y y = 1 / 2 := fun y => by
    simp [downs_win2, downs_share2_copy]
  constructor
  · rintro ⟨h1, h2⟩
    have s1 := h1 pB hB
    have s2 := h2 pA hA
    rw [hcopy] at s1 s2
    have hsum := downs_win2_add pA pB
    have hw : downs_win2 pA pB = 1 / 2 := by linarith
    have hh : downs_share2 pA pB = 1 / 2 := by
      unfold downs_win2 at hw
      split_ifs at hw with c1 c2 <;> linarith
    by_contra hne
    obtain ⟨a, ha, hlt⟩ := downs_share2_improve hA hB hh hne
    have := h1 a ha
    rw [downs_win2, ite_eq_left hlt, hw] at this
    norm_num at this
  · rintro ⟨rfl, rfl⟩
    have hle : ∀ a, downs_win2 a (1 / 2) ≤ 1 / 2 := fun a => by
      have := downs_share2_half a
      unfold downs_win2
      split_ifs <;> linarith
    exact ⟨fun a _ => by rw [hcopy]; exact hle a, fun b _ => by rw [hcopy]; exact hle b⟩

end TwoParties

section ThreeParties

/-- The left end of the cell of a party at `x` caused by a party at `y`. -/
noncomputable def downs_lowB (x y : ℝ) : ℝ := if y < x then (x + y) / 2 else 0

/-- The right end of the cell of a party at `x` caused by a party at `y`. -/
noncomputable def downs_highB (x y : ℝ) : ℝ := if x < y then (x + y) / 2 else 1

/-- Exercise 22.26(2)–(3): the vote share of a party at `x` when the other two parties are at `y`
and `z`: the length of the set of voters for whom `x` is a nearest platform, divided by the
number of parties at `x`. -/
noncomputable def downs_share3 (x y z : ℝ) : ℝ :=
  (min (downs_highB x y) (downs_highB x z) - max (downs_lowB x y) (downs_lowB x z)) /
    (1 + (if y = x then 1 else 0) + (if z = x then 1 else 0))

theorem downs_share3_left {x y z : ℝ} (hxy : x < y) (hxz : x < z) (_hy : y ≤ 1) (_hz : z ≤ 1) :
    downs_share3 x y z = min ((x + y) / 2) ((x + z) / 2) := by
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_left hxy, ite_eq_left hxz, ite_eq_right (not_lt.2 hxy.le),
      ite_eq_right (not_lt.2 hxz.le),
    ite_eq_right (ne_of_gt hxy), ite_eq_right (ne_of_gt hxz), max_self]
  norm_num

theorem downs_share3_right {x y z : ℝ} (hyx : y < x) (hzx : z < x) (_hy : 0 ≤ y) (_hz : 0 ≤ z) :
    downs_share3 x y z = 1 - max ((x + y) / 2) ((x + z) / 2) := by
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_left hyx, ite_eq_left hzx, ite_eq_right (not_lt.2 hyx.le),
      ite_eq_right (not_lt.2 hzx.le),
    ite_eq_right (ne_of_lt hyx), ite_eq_right (ne_of_lt hzx), min_self]
  norm_num

theorem downs_share3_mid {x y z : ℝ} (hyx : y < x) (hxz : x < z) (hy : 0 ≤ y) (hz : z ≤ 1) :
    downs_share3 x y z = (z - y) / 2 := by
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_left hyx, ite_eq_right (not_lt.2 hyx.le), ite_eq_left hxz,
      ite_eq_right (not_lt.2 hxz.le),
    ite_eq_right (ne_of_lt hyx), ite_eq_right (ne_of_gt hxz), min_eq_right (by linarith),
    max_eq_left (by linarith)]
  ring

theorem downs_share3_pairLeft {x y z : ℝ} (hyx : y = x) (hxz : x < z) (hz : z ≤ 1) :
    downs_share3 x y z = (x + z) / 4 := by
  subst hyx
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_right (lt_irrefl _), ite_eq_left hxz, ite_eq_right (lt_irrefl _),
      ite_eq_right (not_lt.2 hxz.le),
    ite_eq_left rfl, ite_eq_right (ne_of_gt hxz), min_eq_right (by linarith), max_self]
  ring

theorem downs_share3_pairRight {x y z : ℝ} (hyx : y = x) (hzx : z < x) (hz : 0 ≤ z) :
    downs_share3 x y z = (1 - (x + z) / 2) / 2 := by
  subst hyx
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_right (lt_irrefl _), ite_eq_right (not_lt.2 hzx.le), ite_eq_right (lt_irrefl _),
      ite_eq_left hzx,
    ite_eq_left rfl, ite_eq_right (ne_of_lt hzx), min_self, max_eq_right (by linarith)]
  ring

theorem downs_share3_all (x : ℝ) : downs_share3 x x x = 1 / 3 := by
  unfold downs_share3 downs_highB downs_lowB
  simp only [lt_irrefl, ite_false, ite_true, min_self, max_self]
  norm_num

theorem downs_share3_comm (x y z : ℝ) : downs_share3 x y z = downs_share3 x z y := by
  unfold downs_share3
  rw [min_comm, max_comm, add_assoc, add_comm (if y = x then (1 : ℝ) else 0), ← add_assoc]

/-- Exercise 22.26(2): the probability that a party with vote share `s₀` wins against parties
with shares `s₁`, `s₂` under plurality rule with equal tie breaking. -/
noncomputable def downs_win3 (s₀ s₁ s₂ : ℝ) : ℝ :=
  if s₁ < s₀ ∧ s₂ < s₀ then 1 else if s₀ < s₁ ∨ s₀ < s₂ then 0
  else if s₁ = s₀ ∧ s₂ = s₀ then 1 / 3 else 1 / 2

theorem downs_win3_le_one (s₀ s₁ s₂ : ℝ) : downs_win3 s₀ s₁ s₂ ≤ 1 := by
  unfold downs_win3
  split_ifs <;> norm_num

theorem downs_win3_zero {s₀ s₁ s₂ : ℝ} (h : s₀ < s₁ ∨ s₀ < s₂) : downs_win3 s₀ s₁ s₂ = 0 := by
  unfold downs_win3
  rw [ite_eq_right (fun h' => by rcases h with h | h <;> linarith [h'.1, h'.2]), ite_eq_left h]

/-- The winning probability of a party at `x` when the others are at `y` and `z`. -/
noncomputable def downs_winAt3 (x y z : ℝ) : ℝ :=
  downs_win3 (downs_share3 x y z) (downs_share3 y x z) (downs_share3 z x y)

/-- Exercise 22.26(2)–(3): `(a, b, c)` is a pure-strategy equilibrium for the payoff `f` of a
party at its first argument when the other two are at the remaining ones. -/
def downs_IsNash3 (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) 1, f q b c ≤ f a b c ∧ f q a c ≤ f b a c ∧ f q a b ≤ f c a b

/-- **Exercise 22.26(2)** (Acemoglu, MS p. 1017), probability-maximising parties: Downsian
convergence fails, there is no equilibrium with all three parties at the same position (a
party moving slightly towards the larger side wins for sure). -/
theorem exercise_22_26_2_no_convergence {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ¬downs_IsNash3 downs_winAt3 x x x := by
  obtain ⟨hx0, hx1⟩ := hx
  intro hN
  have hcur : downs_winAt3 x x x = 1 / 3 := by
    unfold downs_winAt3 downs_win3
    rw [downs_share3_all]
    norm_num
  have hwin : ∀ q, downs_share3 x x q < downs_share3 q x x → downs_winAt3 q x x = 1 := by
    intro q hq
    rw [downs_share3_comm x x q] at hq
    unfold downs_winAt3 downs_win3
    rw [ite_eq_left ⟨hq, hq⟩]
  rcases le_or_gt x (1 / 2) with h | h
  · have hq : downs_share3 x x ((x + 1) / 2) < downs_share3 ((x + 1) / 2) x x := by
      rw [downs_share3_pairLeft rfl (by linarith) (by linarith),
        downs_share3_right (by linarith) (by linarith) hx0 hx0, max_self]
      linarith
    have := (hN ((x + 1) / 2) ⟨by linarith, by linarith⟩).1
    rw [hwin _ hq, hcur] at this
    norm_num at this
  · have hq : downs_share3 x x (x / 2) < downs_share3 (x / 2) x x := by
      rw [downs_share3_pairRight rfl (by linarith) (by linarith),
        downs_share3_left (by linarith) (by linarith) hx1 hx1, min_self]
      linarith
    have := (hN (x / 2) ⟨by linarith, by linarith⟩).1
    rw [hwin _ hq, hcur] at this
    norm_num at this

/-- **Exercise 22.26(2)** (Acemoglu, MS p. 1017), probability-maximising parties: `(1/8, 1/8, 3/4)`
is a pure-strategy equilibrium (the party at `3/4` wins with vote share `9/16`, and neither of
the other two can win or tie by moving). -/
theorem exercise_22_26_2_example : downs_IsNash3 downs_winAt3 (1 / 8) (1 / 8) (3 / 4) := by
  have hloser : downs_winAt3 (1 / 8) (1 / 8) (3 / 4) = 0 := by
    unfold downs_winAt3
    refine downs_win3_zero (Or.inr ?_)
    rw [downs_share3_pairLeft rfl (by norm_num) (by norm_num),
      downs_share3_right (by norm_num) (by norm_num) (by norm_num) (by norm_num), max_self]
    norm_num
  have hdev : ∀ q ∈ Set.Icc (0 : ℝ) 1, downs_winAt3 q (1 / 8) (3 / 4) = 0 := by
    rintro q ⟨hq0, hq1⟩
    unfold downs_winAt3
    refine downs_win3_zero ?_
    rcases lt_trichotomy q (1 / 8) with h1 | h1 | h1
    · left
      rw [downs_share3_left h1 (by linarith) (by norm_num) (by norm_num),
        downs_share3_mid h1 (by norm_num) hq0 (by norm_num), min_eq_left (by linarith)]
      linarith
    · right
      subst h1
      rw [downs_share3_pairLeft rfl (by norm_num) (by norm_num),
        downs_share3_right (by norm_num) (by norm_num) (by norm_num) (by norm_num), max_self]
      norm_num
    rcases lt_trichotomy q (3 / 4) with h2 | h2 | h2
    · rw [downs_share3_mid h1 h2 (by norm_num) (by norm_num),
        downs_share3_left h1 (by norm_num) hq1 (by norm_num),
        downs_share3_right h2 (by norm_num) (by linarith) (by norm_num),
        min_eq_left (by linarith), max_eq_left (by linarith)]
      by_contra hc
      push Not at hc
      linarith [hc.1, hc.2]
    · left
      subst h2
      rw [downs_share3_comm, downs_share3_pairRight rfl (by norm_num) (by norm_num),
        downs_share3_left (by norm_num) (by norm_num) (by norm_num) (by norm_num), min_self]
      norm_num
    · left
      rw [downs_share3_right (by linarith) h2 (by norm_num) (by norm_num),
        downs_share3_left (by linarith) (by norm_num) hq1 (by norm_num),
        max_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
  have hC : downs_winAt3 (3 / 4) (1 / 8) (1 / 8) = 1 := by
    unfold downs_winAt3 downs_win3
    rw [downs_share3_right (x := 3 / 4) (y := 1 / 8) (z := 1 / 8) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      downs_share3_comm (1 / 8) (3 / 4) (1 / 8),
      downs_share3_pairLeft rfl (by norm_num) (by norm_num), max_self,
      ite_eq_left (by norm_num)]
  intro q hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hdev q hq, hloser]
  · rw [hdev q hq, hloser]
  · rw [hC]
    exact downs_win3_le_one _ _ _

/-- A party alone at the left of the other two gains votes by moving towards them. -/
theorem downs_share3_moveRight {x y z : ℝ} (hxy : x < y) (hxz : x < z) (hy : y ≤ 1)
    (hz : z ≤ 1) :
    downs_share3 x y z < downs_share3 ((x + min y z) / 2) y z := by
  have hm1 : x < min y z := lt_min hxy hxz
  have hq1 : (x + min y z) / 2 < y := by linarith [min_le_left y z]
  have hq2 : (x + min y z) / 2 < z := by linarith [min_le_right y z]
  rw [downs_share3_left hxy hxz hy hz, downs_share3_left hq1 hq2 hy hz]
  rcases le_total y z with h | h
  · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]
    linarith

/-- A party alone at the right of the other two gains votes by moving towards them. -/
theorem downs_share3_moveLeft {x y z : ℝ} (hyx : y < x) (hzx : z < x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    downs_share3 x y z < downs_share3 ((x + max y z) / 2) y z := by
  have hm1 : max y z < x := max_lt hyx hzx
  have hq1 : y < (x + max y z) / 2 := by linarith [le_max_left y z]
  have hq2 : z < (x + max y z) / 2 := by linarith [le_max_right y z]
  rw [downs_share3_right hyx hzx hy hz, downs_share3_right hq1 hq2 hy hz]
  rcases le_total y z with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

/-- **Exercise 22.26(3)** (Acemoglu, MS p. 1017): if the three parties maximise their vote
shares, there is no pure-strategy equilibrium: a party alone at an extreme position moves
inwards; if all three coincide, any party moves towards the larger side. -/
theorem exercise_22_26_3 {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : ¬downs_IsNash3 downs_share3 a b c := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  intro hN
  have hmem : ∀ {u v w : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      (u + min v w) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (u + max v w) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun {u v w} h1 h2 h3 h4 h5 h6 => ⟨⟨by linarith [le_min h3 h5], by linarith [min_le_left v w]⟩,
      ⟨by linarith [le_max_left v w], by linarith [max_le h4 h6]⟩⟩
  have lA : a < b → a < c → False := fun h1 h2 => by
    have := (hN _ (hmem ha0 ha1 hb0 hb1 hc0 hc1).1).1
    linarith [downs_share3_moveRight h1 h2 hb1 hc1]
  have lB : b < a → b < c → False := fun h1 h2 => by
    have := (hN _ (hmem hb0 hb1 ha0 ha1 hc0 hc1).1).2.1
    linarith [downs_share3_moveRight h1 h2 ha1 hc1]
  have lC : c < a → c < b → False := fun h1 h2 => by
    have := (hN _ (hmem hc0 hc1 ha0 ha1 hb0 hb1).1).2.2
    linarith [downs_share3_moveRight h1 h2 ha1 hb1]
  have rA : b < a → c < a → False := fun h1 h2 => by
    have := (hN _ (hmem ha0 ha1 hb0 hb1 hc0 hc1).2).1
    linarith [downs_share3_moveLeft h1 h2 hb0 hc0]
  have rB : a < b → c < b → False := fun h1 h2 => by
    have := (hN _ (hmem hb0 hb1 ha0 ha1 hc0 hc1).2).2.1
    linarith [downs_share3_moveLeft h1 h2 ha0 hc0]
  have rC : a < c → b < c → False := fun h1 h2 => by
    have := (hN _ (hmem hc0 hc1 ha0 ha1 hb0 hb1).2).2.2
    linarith [downs_share3_moveLeft h1 h2 ha0 hb0]
  have eq3 : a = b → a = c → False := fun h1 h2 => by
    subst h1 h2
    rcases le_or_gt a (1 / 2) with h | h
    · have := (hN ((a + 1) / 2) ⟨by linarith, by linarith⟩).1
      rw [downs_share3_all, downs_share3_right (by linarith) (by linarith) ha0 ha0,
        max_self] at this
      linarith
    · have := (hN (a / 2) ⟨by linarith, by linarith⟩).1
      rw [downs_share3_all, downs_share3_left (by linarith) (by linarith) ha1 ha1,
        min_self] at this
      linarith
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy a c with h2 | h2 | h2 <;>
    rcases lt_trichotomy b c with h3 | h3 | h3 <;>
    first
      | exact lA (by linarith) (by linarith)
      | exact lB (by linarith) (by linarith)
      | exact lC (by linarith) (by linarith)
      | exact rA (by linarith) (by linarith)
      | exact rB (by linarith) (by linarith)
      | exact rC (by linarith) (by linarith)
      | exact eq3 (by linarith) (by linarith)

end ThreeParties

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Lobbying (Acemoglu, Section 22.6.7.2)

Acemoglu, *Introduction to Modern Economic Growth*, Section 22.6.7.2 (pp. 992–995): the
Grossman–Helpman menu-auction model of lobbying.

Organized lobbies `g : ι` (finite; the unorganized groups enter only through aggregate welfare
`W`) with population shares `λ g > 0` and utilities `U g` offer contribution schedules
`γ g : P → ℝ`, `γ g ≥ 0`; the politician then picks `p` to maximise (22.47)
`V(p) = ∑ λ g γ g (p) + a W(p)`. A politician strategy `σ` maps schedule profiles to policies.

* `probVoting_IsLobbyingSPNE`: subgame perfect Nash equilibrium (the politician is optimal after
  every profile of schedules; no lobby gains by changing its schedule).
* Proposition 22.20 (stated as "if"): `proposition_22_20`, sufficiency of conditions (2)–(4)
  for every subgame-optimal politician strategy that picks `p*` on path (the upper bound in
  condition (1) is not needed). The book's proof sketch argues necessity:
  `proposition_22_20_necessary` proves conditions (2) and (3) in every SPNE (with the book's
  deviation `γ̃`); necessity of (4) is not formalised. `proposition_22_20_nonvacuous`: a
  concrete SPNE satisfying (1)–(4).
* (22.49): `equation_22_49` (with differentiable schedules at an interior `p*`,
  `∂γ̂ g/∂p = ∂U g/∂p`), `equation_22_49_critical` (`p*` is a critical point of
  `∑ λ g U g + a W`, the weighted welfare with weights `1 + a` and `a`,
  `equation_22_49_weights`), and `equation_22_49_truthful` (with truthful schedules `p*`
  maximises it). The book's "`p* = argmax`" for arbitrary differentiable schedules is only the
  critical-point statement.
-/

namespace Acemoglu.PoliticalEconomy

open Filter Topology

section MenuAuction

variable {ι P : Type*} [Fintype ι] [DecidableEq ι]

/-- Acemoglu, (22.47), MS p. 992: the politician's objective given the schedules `γ`. -/
noncomputable def probVoting_lobbyV (lam : ι → ℝ) (a : ℝ) (W : P → ℝ) (γ : ι → P → ℝ)
    (p : P) : ℝ :=
  ∑ g, lam g * γ g p + a * W p

/-- Acemoglu, Proposition 22.20, MS p. 993: `(σ, γ)` is a subgame perfect Nash equilibrium of
the lobbying game: schedules are non-negative; after every profile of non-negative schedules
the politician's choice maximises (22.47); no lobby `g` gains (welfare `λ g (U g − γ g)`) by
switching to another non-negative schedule. -/
def probVoting_IsLobbyingSPNE (lam : ι → ℝ) (a : ℝ) (W : P → ℝ) (U : ι → P → ℝ)
    (σ : (ι → P → ℝ) → P) (γ : ι → P → ℝ) : Prop :=
  (∀ g p, 0 ≤ γ g p) ∧
    (∀ γ' : ι → P → ℝ, (∀ g p, 0 ≤ γ' g p) → ∀ p,
      probVoting_lobbyV lam a W γ' p ≤ probVoting_lobbyV lam a W γ' (σ γ')) ∧
    ∀ g (c : P → ℝ), (∀ p, 0 ≤ c p) →
      lam g * (U g (σ (Function.update γ g c)) - c (σ (Function.update γ g c))) ≤
        lam g * (U g (σ γ) - γ g (σ γ))

/-- Changing lobby `g`'s schedule to `c` changes the politician's objective by
`λ g (c − γ g)`. -/
theorem probVoting_lobbyV_update (lam : ι → ℝ) (a : ℝ) (W : P → ℝ) (γ : ι → P → ℝ) (g : ι)
    (c : P → ℝ) (p : P) :
    probVoting_lobbyV lam a W (Function.update γ g c) p =
      probVoting_lobbyV lam a W γ p + lam g * (c p - γ g p) := by
  unfold probVoting_lobbyV
  have : ∀ g', lam g' * Function.update γ g c g' p =
      lam g' * γ g' p + if g' = g then lam g * (c p - γ g p) else 0 := by
    intro g'
    by_cases h : g' = g
    · subst h
      simp only [Function.update_self, ite_true]
      ring
    · simp only [Function.update_of_ne h, h, ite_false, add_zero]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Proposition 22.20 (Lobbying Equilibrium)** (Acemoglu, MS p. 993), sufficiency: let the
schedules `γ̂` be non-negative and `p*` satisfy (3) for every lobby `g`, `p*` maximises
`λ g (U g − γ̂ g) + V`, (4) for every lobby `g` some
maximiser `p g` of the politician's objective has `γ̂ g (p g) = 0`. Then for every politician
strategy that is optimal after every profile of schedules and picks `p*` after `γ̂` (which is
condition (2)), the schedules and that strategy form a subgame perfect Nash equilibrium. -/
theorem proposition_22_20 {lam : ι → ℝ} {a : ℝ} {W : P → ℝ} {U : ι → P → ℝ}
    {γ : ι → P → ℝ} {pstar : P} (hγ : ∀ g p, 0 ≤ γ g p)
    (h3 : ∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
      lam g * (U g pstar - γ g pstar) + probVoting_lobbyV lam a W γ pstar)
    (h4 : ∀ g, ∃ pg, (∀ p, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pg) ∧
      γ g pg = 0)
    (hlam : ∀ g, 0 ≤ lam g) {σ : (ι → P → ℝ) → P}
    (hσ : ∀ γ' : ι → P → ℝ, (∀ g p, 0 ≤ γ' g p) → ∀ p,
      probVoting_lobbyV lam a W γ' p ≤ probVoting_lobbyV lam a W γ' (σ γ'))
    (hσγ : σ γ = pstar) :
    probVoting_IsLobbyingSPNE lam a W U σ γ := by
  refine ⟨hγ, hσ, fun g c hc => ?_⟩
  rw [hσγ]
  set p' := σ (Function.update γ g c)
  obtain ⟨pg, hpg, hpg0⟩ := h4 g
  have hnn : ∀ g' p, 0 ≤ Function.update γ g c g' p := by
    intro g' p
    by_cases h : g' = g
    · subst h
      simp only [Function.update_self]
      exact hc p
    · simp only [Function.update_of_ne h]
      exact hγ g' p
  have hopt := hσ _ hnn pg
  rw [probVoting_lobbyV_update, probVoting_lobbyV_update, hpg0] at hopt
  have hmax := hpg pstar
  have hcpg := mul_nonneg (hlam g) (hc pg)
  have h3' := h3 g p'
  nlinarith

/-- **Proposition 22.20** (Acemoglu, MS pp. 993–994), necessity of conditions (2) and (3), the
direction argued in the book's proof sketch: in every subgame perfect Nash equilibrium the
policy `p* = σ(γ̂)` maximises the politician's objective, and for every lobby `g` (with
`λ g > 0`) it maximises `λ g (U g − γ̂ g) + V`. The deviation is the book's `γ̃`, with `c₁` the
indicator of the better policy `p̂`. -/
theorem proposition_22_20_necessary {lam : ι → ℝ} {a : ℝ} {W : P → ℝ} {U : ι → P → ℝ}
    {σ : (ι → P → ℝ) → P} {γ : ι → P → ℝ} (hlam : ∀ g, 0 < lam g)
    (hE : probVoting_IsLobbyingSPNE lam a W U σ γ) :
    (∀ p, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ (σ γ)) ∧
      ∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
        lam g * (U g (σ γ) - γ g (σ γ)) + probVoting_lobbyV lam a W γ (σ γ) := by
  classical
  obtain ⟨hγ, hσ, hdev⟩ := hE
  have h2 := hσ γ hγ
  refine ⟨h2, fun g phat => ?_⟩
  by_contra hlt
  push Not at hlt
  set pstar := σ γ
  set V := probVoting_lobbyV lam a W γ
  set Δ := lam g * (U g phat - γ g phat) + V phat - (lam g * (U g pstar - γ g pstar) + V pstar)
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hl := hlam g
  let c : P → ℝ := fun p =>
    (V pstar - (V p - lam g * γ g p) + Δ / 2 * (if p = phat then 1 else 0)) / lam g
  have hc : ∀ p, 0 ≤ c p := by
    intro p
    have h1 := h2 p
    have h0 := mul_nonneg hl.le (hγ g p)
    have hi : 0 ≤ Δ / 2 * (if p = phat then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    exact div_nonneg (by linarith) hl.le
  have hV' : ∀ p, probVoting_lobbyV lam a W (Function.update γ g c) p =
      V pstar + Δ / 2 * (if p = phat then 1 else 0) := by
    intro p
    rw [probVoting_lobbyV_update]
    simp only [c, V]
    field_simp
    ring
  set p' := σ (Function.update γ g c)
  have hnn : ∀ g' p, 0 ≤ Function.update γ g c g' p := by
    intro g' p
    by_cases h : g' = g
    · subst h
      simp only [Function.update_self]
      exact hc p
    · simp only [Function.update_of_ne h]
      exact hγ g' p
  have hp' : p' = phat := by
    have := hσ _ hnn phat
    rw [hV', hV'] at this
    by_contra hne
    rw [ite_eq_right hne, ite_eq_left rfl] at this
    linarith
  have hd := hdev g c hc
  rw [show σ (Function.update γ g c) = phat from hp'] at hd
  have hcval : lam g * c phat = V pstar - (V phat - lam g * γ g phat) + Δ / 2 := by
    simp only [c, ite_true, mul_one]
    field_simp
  have : lam g * (U g phat - c phat) = lam g * U g phat - lam g * c phat := by ring
  rw [this, hcval] at hd
  simp only [Δ] at hΔ hd
  linarith

/-- **Proposition 22.20**, non-vacuity: one organized lobby (share `1/2`, utilities `0, 2` over
two policies), an unorganized group (share `1/2`, utilities `3, 0`), `a = 1`, so aggregate welfare
`W = (3/2, 1)`; the truthful schedule `γ̂ = (0, 1)`, `p* = 1`. Conditions (1)–(4) hold, and with
a politician who breaks ties towards policy `1`, this is a subgame perfect Nash equilibrium. -/
theorem proposition_22_20_nonvacuous :
    let lam : Fin 1 → ℝ := fun _ => 1 / 2
    let W : Fin 2 → ℝ := ![3 / 2, 1]
    let U : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 2]
    let γ : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 1]
    let σ : (Fin 1 → Fin 2 → ℝ) → Fin 2 := fun γ' => by
      classical
      exact if probVoting_lobbyV lam 1 W γ' 0 ≤ probVoting_lobbyV lam 1 W γ' 1 then 1 else 0
    (∀ g p, 0 ≤ γ g p ∧ γ g p ≤ U g p) ∧
      (∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ 1) ∧
      (∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam 1 W γ p ≤
        lam g * (U g 1 - γ g 1) + probVoting_lobbyV lam 1 W γ 1) ∧
      (∀ g, ∃ pg, (∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ pg) ∧
        γ g pg = 0) ∧
      σ γ = 1 ∧ probVoting_IsLobbyingSPNE lam 1 W U σ γ := by
  intro lam W U γ σ
  have hV : ∀ p, probVoting_lobbyV lam 1 W γ p = 3 / 2 := by
    intro p
    fin_cases p <;> norm_num [probVoting_lobbyV, lam, W, γ]
  have hσ : ∀ γ' : Fin 1 → Fin 2 → ℝ, (∀ g p, 0 ≤ γ' g p) → ∀ p,
      probVoting_lobbyV lam 1 W γ' p ≤ probVoting_lobbyV lam 1 W γ' (σ γ') := by
    intro γ' _ p
    simp only [σ]
    split_ifs with h
    · fin_cases p
      · exact h
      · exact le_rfl
    · fin_cases p
      · exact le_rfl
      · exact (not_le.1 h).le
  have hσγ : σ γ = 1 := by
    simp only [σ, hV, le_refl, ite_true]
  have h1 : ∀ g p, 0 ≤ γ g p ∧ γ g p ≤ U g p := by
    intro g p
    fin_cases p <;> simp [γ, U]
  have h2 : ∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ 1 := by
    intro p
    rw [hV, hV]
  have h3 : ∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam 1 W γ p ≤
      lam g * (U g 1 - γ g 1) + probVoting_lobbyV lam 1 W γ 1 := by
    intro g p
    rw [hV, hV]
    fin_cases p <;> simp [lam, U, γ]
  have h4 : ∀ g, ∃ pg, (∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ pg) ∧
      γ g pg = 0 := fun g => ⟨0, fun p => by rw [hV, hV], by simp [γ]⟩
  exact ⟨h1, h2, h3, h4, hσγ, proposition_22_20 (fun g p => (h1 g p).1) h3 h4
    (fun _ => by norm_num [lam]) hσ hσγ⟩

end MenuAuction

section FirstOrderConditions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **(22.49)** (Acemoglu, MS p. 995): if the schedules `γ̂ g`, utilities `U g` and welfare `W`
are differentiable at a policy `p*` in the interior of the policy set `P` at which conditions
(2) and (3) of Proposition 22.20 hold, then `Dγ̂ g (p*) = DU g (p*)` for every lobby with
`λ g ≠ 0` ("at the margin each lobby pays exactly its marginal gain"). -/
theorem equation_22_49 {P : Set E} {lam : ι → ℝ} {a : ℝ} {W : E → ℝ} {U γ : ι → E → ℝ}
    {DW : E →L[ℝ] ℝ} {DU Dγ : ι → E →L[ℝ] ℝ} {pstar : E} (hint : P ∈ 𝓝 pstar)
    (hW : HasFDerivAt W DW pstar) (hU : ∀ g, HasFDerivAt (U g) (DU g) pstar)
    (hγ : ∀ g, HasFDerivAt (γ g) (Dγ g) pstar)
    (h2 : ∀ p ∈ P, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pstar)
    (h3 : ∀ g, ∀ p ∈ P, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
      lam g * (U g pstar - γ g pstar) + probVoting_lobbyV lam a W γ pstar)
    (g : ι) (hl : lam g ≠ 0) : Dγ g = DU g := by
  have hV : HasFDerivAt (probVoting_lobbyV lam a W γ) (∑ g', lam g' • Dγ g' + a • DW) pstar := by
    unfold probVoting_lobbyV
    refine (HasFDerivAt.fun_sum fun g' _ => (hγ g').const_mul (lam g')).add (hW.const_mul a)
  have hV0 : ∑ g', lam g' • Dγ g' + a • DW = 0 := by
    rw [← hV.fderiv]
    exact (IsMaxOn.isLocalMax (f := probVoting_lobbyV lam a W γ) (fun p hp => h2 p hp)
      hint).fderiv_eq_zero
  have h3d : HasFDerivAt (fun p => lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p)
      (lam g • (DU g - Dγ g) + (∑ g', lam g' • Dγ g' + a • DW)) pstar :=
    (((hU g).sub (hγ g)).const_mul (lam g)).add hV
  have h30 : lam g • (DU g - Dγ g) + (∑ g', lam g' • Dγ g' + a • DW) = 0 := by
    rw [← h3d.fderiv]
    exact (IsMaxOn.isLocalMax
      (f := fun p => lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p)
      (fun p hp => h3 g p hp) hint).fderiv_eq_zero
  rw [hV0, add_zero] at h30
  have := (smul_eq_zero.1 h30).resolve_left hl
  exact (sub_eq_zero.1 this).symm

/-- **(22.49)**, consequence (Acemoglu, MS p. 995), corrected: under the hypotheses of
`equation_22_49` (all lobbies with `λ g ≠ 0`), `p*` is a critical point of the weighted welfare
`∑ λ g U g + a W`. -/
theorem equation_22_49_critical {P : Set E} {lam : ι → ℝ} {a : ℝ} {W : E → ℝ} {U γ : ι → E → ℝ}
    {DW : E →L[ℝ] ℝ} {DU Dγ : ι → E →L[ℝ] ℝ} {pstar : E} (hint : P ∈ 𝓝 pstar)
    (hW : HasFDerivAt W DW pstar) (hU : ∀ g, HasFDerivAt (U g) (DU g) pstar)
    (hγ : ∀ g, HasFDerivAt (γ g) (Dγ g) pstar)
    (h2 : ∀ p ∈ P, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pstar)
    (h3 : ∀ g, ∀ p ∈ P, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
      lam g * (U g pstar - γ g pstar) + probVoting_lobbyV lam a W γ pstar)
    (hl : ∀ g, lam g ≠ 0) :
    HasFDerivAt (fun p => ∑ g, lam g * U g p + a * W p) (0 : E →L[ℝ] ℝ) pstar := by
  have hV : HasFDerivAt (probVoting_lobbyV lam a W γ) (∑ g', lam g' • Dγ g' + a • DW) pstar := by
    unfold probVoting_lobbyV
    refine (HasFDerivAt.fun_sum fun g' _ => (hγ g').const_mul (lam g')).add (hW.const_mul a)
  have hV0 : ∑ g', lam g' • Dγ g' + a • DW = 0 := by
    rw [← hV.fderiv]
    exact (IsMaxOn.isLocalMax (f := probVoting_lobbyV lam a W γ) (fun p hp => h2 p hp)
      hint).fderiv_eq_zero
  have heq : ∀ g, Dγ g = DU g := fun g => equation_22_49 hint hW hU hγ h2 h3 g (hl g)
  have : HasFDerivAt (fun p => ∑ g, lam g * U g p + a * W p) (∑ g', lam g' • DU g' + a • DW)
      pstar :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun g' _ => (hU g').const_mul (lam g')).add
      (hW.const_mul a)
  simp only [← heq, hV0] at this
  exact this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **(22.49)**, weights (Acemoglu, MS p. 995): if aggregate welfare is `W = ∑ λ g U g` over the
organized groups plus `∑ μ k U' k` over the unorganized ones, the objective
`∑ λ g U g + a W` gives weight `1 + a` to organized and `a` to unorganized groups. -/
theorem equation_22_49_weights {κ : Type*} [Fintype κ] (lam : ι → ℝ) (μ : κ → ℝ) (a : ℝ)
    (U : ι → E → ℝ) (U' : κ → E → ℝ) (p : E) :
    ∑ g, lam g * U g p + a * (∑ g, lam g * U g p + ∑ k, μ k * U' k p) =
      ∑ g, (1 + a) * lam g * U g p + ∑ k, a * μ k * U' k p := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun g _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- **(22.49)**, the "argmax" form (Acemoglu, MS p. 995), for truthful schedules
`γ̂ g = U g − b g`: then condition (2) alone makes `p*` maximise `∑ λ g U g + a W`. -/
theorem equation_22_49_truthful {P : Type*} {lam : ι → ℝ} {a : ℝ} {W : P → ℝ}
    {U γ : ι → P → ℝ} {b : ι → ℝ} {pstar : P} (htr : ∀ g p, γ g p = U g p - b g)
    (h2 : ∀ p, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pstar) (p : P) :
    ∑ g, lam g * U g p + a * W p ≤ ∑ g, lam g * U g pstar + a * W pstar := by
  have h := h2 p
  unfold probVoting_lobbyV at h
  simp only [htr, mul_sub, Finset.sum_sub_distrib] at h
  linarith

end FirstOrderConditions

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Redistribution exercises of §22.7 (Acemoglu, Exercises 22.31, 22.34, 22.35)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 22 exercises, MS pp. 1018–1020.

* Exercise 22.31(1) (one-period voting over a distortionary linear income tax, revenue
  `(τ − v(τ)) Ȳ` rebated lump sum): `exercise_22_31_concave` (utility concave in `τ` when `v`
  is convex: single-peaked preferences); `exercise_22_31_zero` (voters with income at least the
  mean want `τ = 0`); `exercise_22_31_pos` (with `v'(0) = 0`, voters below the mean want a
  positive tax); `exercise_22_31_mono` (ideal taxes fall with income).
* Exercise 22.34 (three income groups, mean–median gap): `redistribution_IsMPS` (mean
  preserving spread via the integrated distribution function, Rothschild–Stiglitz);
  `exercise_22_34_1` (a mean-preserving change that widens the gap but is not a mean
  preserving spread); `exercise_22_34_2` (a mean preserving spread that closes the gap).
* Exercise 22.35 (Alesina and Rodrik): `redistribution_factorPrices` (with `G = τ K̄` the
  marginal product of capital is `(1−α) A τ^α` and the wage `α A τ^α K̄`);
  `exercise_22_35_1` (log-utility consumption rule, budget, Euler equation, growth factor
  `β R(τ)`, positive growth iff `A` large, human wealth `ω K̄/(1−β)`); `exercise_22_35_2`
  (`K_i(t) = θ_i K̄(t)`); `exercise_22_35_3` (lifetime utility; preferred tax maximises
  `J_θ(τ) = ln(θ R + ω/(1−β)) + (β/(1−β)) ln R`); `exercise_22_35_4` (strict concavity of `J_θ`
  — single-peakedness — and the most preferred tax falls with the capital share `θ`; it is never
  below the growth-maximising tax, so a lower median share lowers growth).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter Topology

section Exercise31

/-- The voter's utility in Exercise 22.31(1): `(1 − τ) y + (τ − v(τ)) Ȳ`. -/
noncomputable def redistribution_W (v : ℝ → ℝ) (Ybar y τ : ℝ) : ℝ := (1 - τ) * y + (τ - v τ) * Ybar

/-- Exercise 22.31(1), MS p. 1018: with `v` convex and `Ȳ ≥ 0` the utility is concave in `τ`,
so preferences over `τ ∈ [0, 1]` are single-peaked (quasi-concave). -/
theorem exercise_22_31_concave {v : ℝ → ℝ} {Ybar y : ℝ} (hv : ConvexOn ℝ (Icc 0 1) v)
    (hY : 0 ≤ Ybar) : ConcaveOn ℝ (Icc 0 1) (redistribution_W v Ybar y) := by
  have h1 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun τ => (1 - τ) * y + τ * Ybar) := by
    have : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun τ => y + τ * (Ybar - y)) :=
      (LinearMap.mulRight ℝ (Ybar - y)).concaveOn (convex_Icc 0 1) |>.add_const y |>.congr
        (fun x _ => by simp [add_comm])
    exact this.congr fun x _ => by ring
  have h2 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun τ => -(v τ * Ybar)) := by
    have := (hv.smul hY).neg
    exact this.congr fun x _ => by simp [smul_eq_mul, mul_comm]
  exact (h1.add h2).congr fun x _ => by simp [redistribution_W]; ring

/-- Exercise 22.31(1): with `v ≥ 0` on `[0, 1]` (as `v(0) = 0` and `v` increasing), a voter
whose income is at least the mean prefers `τ = 0`. -/
theorem exercise_22_31_zero {v : ℝ → ℝ} {Ybar y : ℝ} (hv0 : v 0 = 0)
    (hvnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ v τ) (hY : 0 ≤ Ybar) (hy : Ybar ≤ y) :
    ∀ τ ∈ Icc (0 : ℝ) 1, redistribution_W v Ybar y τ ≤ redistribution_W v Ybar y 0 := by
  intro τ hτ
  unfold redistribution_W
  rw [hv0]
  have := hvnn τ hτ
  nlinarith [mul_nonneg this hY, mul_nonneg hτ.1 (sub_nonneg.2 hy)]

/-- Exercise 22.31(1): if `v(τ)/τ → 0` as `τ ↓ 0` (that is `v(0) = v'(0) = 0`), a voter with
income below the mean `Ȳ > 0` strictly prefers some positive tax to `τ = 0`. -/
theorem exercise_22_31_pos {v : ℝ → ℝ} {Ybar y : ℝ} (hv0 : v 0 = 0)
    (hlim : Tendsto (fun τ => v τ / τ) (𝓝[>] 0) (𝓝 0)) (hY : 0 < Ybar) (hy : y < Ybar) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, redistribution_W v Ybar y 0 < redistribution_W v Ybar y τ := by
  have hε : 0 < (Ybar - y) / Ybar := div_pos (by linarith) hY
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), v τ / τ < (Ybar - y) / Ybar ∧ τ ∈ Ioo (0 : ℝ) 1 :=
    (hlim.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨τ, h1, h2⟩ := hev.exists
  refine ⟨τ, h2, ?_⟩
  unfold redistribution_W
  rw [hv0]
  have hτ := h2.1
  rw [div_lt_div_iff₀ hτ hY] at h1
  nlinarith

/-- Exercise 22.31(1): ideal taxes are decreasing in income (decreasing differences in
`(τ, y)`): if `y₁ < y₂` and `τ_j` is an ideal tax of the voter with income `y_j`, then
`τ₂ ≤ τ₁`. -/
theorem exercise_22_31_mono {v : ℝ → ℝ} {Ybar y₁ y₂ τ₁ τ₂ : ℝ} (hy : y₁ < y₂)
    (h₁ : ∀ τ ∈ Icc (0 : ℝ) 1, redistribution_W v Ybar y₁ τ ≤ redistribution_W v Ybar y₁ τ₁)
    (h₂ : ∀ τ ∈ Icc (0 : ℝ) 1, redistribution_W v Ybar y₂ τ ≤ redistribution_W v Ybar y₂ τ₂)
    (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Icc (0 : ℝ) 1) : τ₂ ≤ τ₁ := by
  by_contra h
  push Not at h
  have a := h₁ τ₂ hτ₂
  have b := h₂ τ₁ hτ₁
  unfold redistribution_W at a b
  nlinarith

end Exercise31

section Exercise34

/-- Mean income with group shares `θ_p`, `θ_m`, `1 − θ_p − θ_m`. -/
def redistribution_mean (θp θm yp ym yr : ℝ) : ℝ := θp * yp + θm * ym + (1 - θp - θm) * yr

/-- The integrated distribution function `S(t) = E max(t − y, 0)`. -/
noncomputable def redistribution_S (θp θm yp ym yr t : ℝ) : ℝ :=
  θp * max (t - yp) 0 + θm * max (t - ym) 0 + (1 - θp - θm) * max (t - yr) 0

/-- `(yp', ym', yr')` is a mean preserving spread of `(yp, ym, yr)` (same shares): equal means
and a pointwise larger integrated distribution function (Rothschild–Stiglitz). -/
def redistribution_IsMPS (θp θm yp ym yr yp' ym' yr' : ℝ) : Prop :=
  redistribution_mean θp θm yp ym yr = redistribution_mean θp θm yp' ym' yr' ∧
    ∀ t, redistribution_S θp θm yp ym yr t ≤ redistribution_S θp θm yp' ym' yr' t

/-- Acemoglu, Exercise 22.34(1), MS p. 1019: equal thirds with incomes `(1, 2, 6)` (median
`2`, mean `3`). Moving to `(8/5, 9/5, 28/5)` keeps the mean, widens the mean–median gap from
`1` to `6/5`, and is not a mean preserving spread. -/
theorem exercise_22_34_1 :
    redistribution_mean (1 / 3) (1 / 3) 1 2 6 = redistribution_mean (1 / 3) (1 / 3) (8 / 5) (9 / 5)
      (28 / 5) ∧
    redistribution_mean (1 / 3) (1 / 3) 1 2 6 - 2 <
      redistribution_mean (1 / 3) (1 / 3) (8 / 5) (9 / 5) (28 / 5) - 9 / 5 ∧
    ¬ redistribution_IsMPS (1 / 3) (1 / 3) 1 2 6 (8 / 5) (9 / 5) (28 / 5) := by
  refine ⟨by unfold redistribution_mean; norm_num, by unfold redistribution_mean; norm_num, ?_⟩
  rintro ⟨-, h⟩
  have := h (8 / 5)
  unfold redistribution_S at this
  norm_num at this

/-- Acemoglu, Exercise 22.34(2), MS p. 1019: from `(1, 2, 6)`, lowering the poor's income to `0`
and raising the middle class's to `3` (holding the rich at `6`) is a mean preserving spread
that closes the mean–median gap (from `1` to `0`). -/
theorem exercise_22_34_2 :
    redistribution_IsMPS (1 / 3) (1 / 3) 1 2 6 0 3 6 ∧
    redistribution_mean (1 / 3) (1 / 3) 0 3 6 - 3 < redistribution_mean (1 / 3) (1 / 3) 1 2 6 - 2
    := by
  refine ⟨⟨by unfold redistribution_mean; norm_num, fun t => ?_⟩,
    by unfold redistribution_mean; norm_num⟩
  unfold redistribution_S
  simp only [max_def]
  split_ifs <;> linarith

end Exercise34

section Exercise35

variable {α A β τ : ℝ}

/-- The gross return on capital net of the tax, `R(τ) = 1 + (1−α) A τ^α − τ`. -/
noncomputable def redistribution_R (α A τ : ℝ) : ℝ := 1 + (1 - α) * A * τ ^ α - τ

/-- The wage per unit of average capital, `ω(τ) = α A τ^α`. -/
noncomputable def redistribution_ω (α A τ : ℝ) : ℝ := α * A * τ ^ α

/-- Exercise 22.35, MS p. 1020: with `Y_i = A K_i^{1−α} G^α L_i^α`, `G = τ K̄` and the common
capital–labour ratio `K̄`, the marginal product of capital is `(1−α) A τ^α` and the wage is
`α A τ^α K̄`: an AK structure in which the tax rate sets the return. -/
theorem redistribution_factorPrices {K : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) :
    (1 - α) * A * K ^ (-α) * (τ * K) ^ α = (1 - α) * A * τ ^ α ∧
      α * A * K ^ (1 - α) * (τ * K) ^ α = redistribution_ω α A τ * K := by
  rw [Real.mul_rpow hτ hK.le]
  have e1 : K ^ (-α) * K ^ α = 1 := by rw [← Real.rpow_add hK]; simp
  have e2 : K ^ (1 - α) * K ^ α = K := by rw [← Real.rpow_add hK]; simp
  unfold redistribution_ω
  constructor
  · calc (1 - α) * A * K ^ (-α) * (τ ^ α * K ^ α) = (1 - α) * A * τ ^ α * (K ^ (-α) * K ^ α)
          := by ring
      _ = _ := by rw [e1, mul_one]
  · calc α * A * K ^ (1 - α) * (τ ^ α * K ^ α) = α * A * τ ^ α * (K ^ (1 - α) * K ^ α) := by ring
      _ = _ := by rw [e2]

/-- Average capital on the balanced growth path. -/
noncomputable def redistribution_Kbar (β R K0 : ℝ) (t : ℕ) : ℝ := K0 * (β * R) ^ t

/-- Consumption of an individual with capital `k` when average capital is `K̄`:
`c = (1 − β) (R k + ω K̄/(1−β))`, a fraction `1 − β` of total (financial plus human) wealth. -/
noncomputable def redistribution_c (β R ω k Kb : ℝ) : ℝ := (1 - β) * (R * k + ω * Kb / (1 - β))

/-- Exercise 22.35(1), MS p. 1020: with log utility and a constant tax, (a) human wealth, the
value of current and future wages `ω K̄(t+s)` discounted at `R`, is `ω K̄(t)/(1−β)` when `K̄`
grows at the factor `β R`; (b) the consumption rule `c = (1−β)(R k + ω K̄/(1−β))` implies
`k(t+1) = β R k(t)` for every individual, whatever their capital, (c) satisfies the Euler
equation `c(t+1) = β R c(t)`; (d) aggregate capital grows at the factor `β R(τ)`, independent
of the distribution; (e) growth is positive (`β R > 1`) iff
`A > (1/β − 1 + τ)/((1−α) τ^α)`. -/
theorem exercise_22_35_1 {ω K0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hα1 : α < 1) (hτ : 0 < τ)
    (hR : 0 < redistribution_R α A τ) :
    (∀ t : ℕ, HasSum (fun s : ℕ => ω * redistribution_Kbar β (redistribution_R α A τ) K0 (t + s) /
      redistribution_R α A τ ^ s) (ω * redistribution_Kbar β (redistribution_R α A τ) K0 t /
        (1 - β))) ∧
    (∀ k Kb R', R' = redistribution_R α A τ →
      R' * k + ω * Kb - redistribution_c β R' ω k Kb = β * R' * k) ∧
    (∀ θ : ℝ, ∀ t : ℕ, redistribution_c β (redistribution_R α A τ) ω
        (θ * redistribution_Kbar β (redistribution_R α A τ) K0 (t + 1))
        (redistribution_Kbar β (redistribution_R α A τ) K0 (t + 1)) =
      β * redistribution_R α A τ * redistribution_c β (redistribution_R α A τ) ω
        (θ * redistribution_Kbar β (redistribution_R α A τ) K0 t)
        (redistribution_Kbar β (redistribution_R α A τ) K0 t)) ∧
    (∀ t : ℕ, redistribution_Kbar β (redistribution_R α A τ) K0 (t + 1) =
      β * redistribution_R α A τ * redistribution_Kbar β (redistribution_R α A τ) K0 t) ∧
    (1 < β * redistribution_R α A τ ↔ (1 / β - 1 + τ) / ((1 - α) * τ ^ α) < A) := by
  set R := redistribution_R α A τ with hRdef
  have hβ' : 0 < 1 - β := by linarith
  refine ⟨fun t => ?_, fun k Kb R' hR' => ?_, fun θ t => ?_, fun t => ?_, ?_⟩
  · have hg := hasSum_geometric_of_lt_one hβ0.le hβ1
    have := hg.mul_left (ω * K0 * (β * R) ^ t)
    convert this using 1
    · funext s
      unfold redistribution_Kbar
      rw [pow_add, mul_pow]
      field_simp
      ring
    · unfold redistribution_Kbar; field_simp
  · subst hR'; unfold redistribution_c; field_simp; ring
  · unfold redistribution_c redistribution_Kbar; rw [pow_succ]; field_simp
  · unfold redistribution_Kbar; rw [pow_succ]; ring
  · have hα' : 0 < 1 - α := by linarith
    have hp : 0 < (1 - α) * τ ^ α := by positivity
    rw [div_lt_iff₀ hp]
    simp only [hRdef, redistribution_R]
    constructor
    · intro h
      have : 1 / β < 1 + (1 - α) * A * τ ^ α - τ := by
        rw [div_lt_iff₀ hβ0]; linarith
      nlinarith
    · intro h
      have : 1 / β < 1 + (1 - α) * A * τ ^ α - τ := by nlinarith
      rw [div_lt_iff₀ hβ0] at this; linarith

/-- Exercise 22.35(2), MS p. 1020: an individual who starts with `K_i(0) = θ_i K̄(0)` and follows
the consumption rule keeps `K_i(t) = θ_i K̄(t)` for all `t`. -/
theorem exercise_22_35_2 {θ ω K0 R : ℝ} (hβ1 : β < 1) (k : ℕ → ℝ) (hk0 : k 0 = θ * K0)
    (hk : ∀ t, k (t + 1) = R * k t + ω * redistribution_Kbar β R K0 t -
      redistribution_c β R ω (k t) (redistribution_Kbar β R K0 t)) :
    ∀ t, k t = θ * redistribution_Kbar β R K0 t := by
  have hβ' : (1 - β) ≠ 0 := by linarith
  intro t
  induction t with
  | zero => simp [redistribution_Kbar, hk0]
  | succ n ih =>
    rw [hk n, ih]
    unfold redistribution_c redistribution_Kbar
    rw [pow_succ]; field_simp; ring

/-- The objective `J_θ(τ) = ln(θ R(τ) + ω(τ)/(1−β)) + (β/(1−β)) ln R(τ)` whose maximiser is the
most preferred constant tax of an individual with capital share `θ`. -/
noncomputable def redistribution_J (α A β θ τ : ℝ) : ℝ :=
  Real.log (θ * redistribution_R α A τ + redistribution_ω α A τ / (1 - β)) +
    β / (1 - β) * Real.log (redistribution_R α A τ)

/-- Exercise 22.35(3), MS p. 1020: with `K̄(0) = K₀ > 0`, an individual with share `θ` has
consumption `c(t) = (1−β) K₀ (θ R + ω/(1−β)) (β R)^t` and lifetime utility
`Σ β^t ln c(t) = [ln((1−β) K₀) + J_θ(τ) − (β/(1−β)) ln R]/(1−β) + β ln(β R)/(1−β)²`,
which up to terms independent of `τ` is `J_θ(τ)/(1−β) + β ln β/(1−β)²`; the most preferred
tax maximises `J_θ`. -/
theorem exercise_22_35_3 {θ K0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK0 : 0 < K0)
    (hR : 0 < redistribution_R α A τ)
    (hW : 0 < θ * redistribution_R α A τ + redistribution_ω α A τ / (1 - β)) :
    HasSum (fun t : ℕ => β ^ t * Real.log (redistribution_c β (redistribution_R α A τ)
      (redistribution_ω α A τ) (θ * redistribution_Kbar β (redistribution_R α A τ) K0 t)
      (redistribution_Kbar β (redistribution_R α A τ) K0 t)))
      ((Real.log ((1 - β) * K0) + redistribution_J α A β θ τ) / (1 - β) +
        β * Real.log β / (1 - β) ^ 2) := by
  set R := redistribution_R α A τ
  set ω := redistribution_ω α A τ
  have hβ' : 0 < 1 - β := by linarith
  set C := (1 - β) * K0 * (θ * R + ω / (1 - β)) with hC
  have hCpos : 0 < C := by positivity
  have hc : ∀ t : ℕ, redistribution_c β R ω (θ * redistribution_Kbar β R K0 t)
      (redistribution_Kbar β R K0 t) = C * (β * R) ^ t := by
    intro t; unfold redistribution_c redistribution_Kbar; rw [hC]; field_simp
  have hlog : ∀ t : ℕ, β ^ t * Real.log (C * (β * R) ^ t) =
      Real.log C * β ^ t + Real.log (β * R) * ((t : ℝ) * β ^ t) := by
    intro t
    rw [Real.log_mul hCpos.ne' (by positivity), Real.log_pow]; ring
  simp only [hc, hlog]
  have h1 := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left (Real.log C)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_pos hβ0]; exact hβ1)).mul_left (Real.log (β * R))
  convert h1.add h2 using 1
  rw [hC, Real.log_mul (by positivity) hW.ne', Real.log_mul hβ0.ne' hR.ne']
  unfold redistribution_J
  field_simp
  ring

/-- `log ∘ g` is strictly concave when `g` is strictly concave and positive. -/
theorem redistribution_log_strictConcave {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ s g)
    (hpos : ∀ x ∈ s, 0 < g x) : StrictConcaveOn ℝ s (fun x => Real.log (g x)) := by
  refine ⟨hg.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 (hpos x hx)) (mem_Ioi.2 (hpos y hy))
    ha.le hb.le hab
  have h2 := hg.2 hx hy hxy ha hb hab
  have hpos' : 0 < a • g x + b • g y := by
    simp only [smul_eq_mul]; have := hpos x hx; have := hpos y hy; positivity
  have h3 := Real.log_lt_log hpos' h2
  simp only [smul_eq_mul] at h1 h3 ⊢
  linarith

/-- `R` is positive on `[0, 1]`. -/
theorem redistribution_R_pos (hα1 : α < 1) (hA : 0 < A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < redistribution_R α A t := by
  unfold redistribution_R
  have hα' : 0 < 1 - α := by linarith
  rcases lt_or_eq_of_le ht.2 with h | h
  · have : 0 ≤ (1 - α) * A * t ^ α := by have := Real.rpow_nonneg ht.1 α; positivity
    linarith
  · subst h
    simp only [one_rpow, mul_one, add_sub_cancel_left]
    positivity

/-- A positive multiple of `τ^α` plus an affine function is strictly concave on `[0, 1]`. -/
theorem redistribution_affine_rpow_strictConcave (hα : 0 < α) (hα1 : α < 1) {c a b : ℝ}
    (hc : 0 < c) : StrictConcaveOn ℝ (Icc 0 1) (fun t => a + b * t + c * t ^ α) := by
  have h1 : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => t ^ α) :=
    (Real.strictConcaveOn_rpow hα hα1).subset Icc_subset_Ici_self (convex_Icc 0 1)
  have h2 : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => c * t ^ α) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h1.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    nlinarith [mul_lt_mul_of_pos_left this hc]
  have h3 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => a + b * t) :=
    ((LinearMap.mulRight ℝ b).concaveOn (convex_Icc 0 1)).add_const a |>.congr
      (fun x _ => by simp [add_comm, mul_comm])
  exact (h2.add_concaveOn h3).congr fun x _ => by simp; ring

/-- `ω/R` is strictly increasing on `(0, 1]`: `ω/R = α A/(τ^{−α}(1−τ) + (1−α) A)`. -/
theorem redistribution_ratio_strictMono (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) :
    StrictMonoOn (fun t => redistribution_ω α A t / redistribution_R α A t) (Ioc 0 1) := by
  have hα' : 0 < 1 - α := by linarith
  intro x hx y hy hxy
  have hRx := redistribution_R_pos hα1 hA ⟨hx.1.le, hx.2⟩
  have hRy := redistribution_R_pos hα1 hA ⟨hy.1.le, hy.2⟩
  simp only
  rw [div_lt_div_iff₀ hRx hRy]
  unfold redistribution_ω redistribution_R
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
  have hya : 0 < y ^ α := Real.rpow_pos_of_pos hy.1 α
  have hmono : x ^ α < y ^ α := Real.rpow_lt_rpow hx.1.le hxy hα
  -- `x^α (1 − y) < y^α (1 − x)`
  have key : x ^ α * (1 - y) < y ^ α * (1 - x) := by
    have h1 : x ^ α * (1 - y) ≤ x ^ α * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith) hxa.le
    have h2 : x ^ α * (1 - x) < y ^ α * (1 - x) ∨ x = 1 := by
      rcases lt_or_eq_of_le hx.2 with h | h
      · left; exact mul_lt_mul_of_pos_right hmono (by linarith)
      · right; exact h
    rcases h2 with h2 | h2
    · linarith
    · exfalso; linarith [hy.2]
  have hαA : 0 < α * A := mul_pos hα hA
  nlinarith [mul_lt_mul_of_pos_left key hαA]

/-- Acemoglu, Exercise 22.35(4), MS p. 1020: for `α, β ∈ (0, 1)`, `A > 0` and capital share
`θ > 0`: (1) `J_θ` is strictly concave on `[0, 1]`, so preferences over the constant tax are
single-peaked; (2) if `0 ≤ θ₁ < θ₂` and `τ_j ∈ (0, 1]` maximises `J_{θ_j}` on `[0, 1]`, then
`τ₂ ≤ τ₁`: the lower the capital share, the higher the preferred tax (so the median voter's
tax rises as the median share falls); (3) every maximiser of `J_θ` lies weakly above any
growth-maximising tax `τ_g` (maximiser of `R`), and on `[τ_g, 1]` the growth factor `β R` is
non-increasing in `τ`: a lower median share lowers growth. -/
theorem exercise_22_35_4 (hα : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) :
    (∀ θ, 0 < θ → StrictConcaveOn ℝ (Icc 0 1) (redistribution_J α A β θ)) ∧
    (∀ θ₁ θ₂ τ₁ τ₂, 0 ≤ θ₁ → θ₁ < θ₂ → τ₁ ∈ Ioc (0 : ℝ) 1 → τ₂ ∈ Ioc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_J α A β θ₁ t ≤ redistribution_J α A β θ₁ τ₁) →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_J α A β θ₂ t ≤ redistribution_J α A β θ₂ τ₂) →
      τ₂ ≤ τ₁) ∧
    (∀ θ τg τs, 0 ≤ θ → τg ∈ Ioc (0 : ℝ) 1 → τs ∈ Ioc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_R α A t ≤ redistribution_R α A τg) →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_J α A β θ t ≤ redistribution_J α A β θ τs) →
      τg ≤ τs) ∧
    (∀ τg t₁ t₂, τg ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, redistribution_R α A t ≤ redistribution_R α A τg) →
      τg ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
      β * redistribution_R α A t₂ ≤ β * redistribution_R α A t₁) := by
  have hα' : 0 < 1 - α := by linarith
  have hβ' : 0 < 1 - β := by linarith
  have hb : 0 ≤ β / (1 - β) := by positivity
  -- `R` strictly concave on `[0, 1]`
  have hRc : StrictConcaveOn ℝ (Icc 0 1) (redistribution_R α A) := by
    have := redistribution_affine_rpow_strictConcave hα hα1 (a := 1) (b := -1)
      (mul_pos hα' hA)
    exact this.congr fun x _ => by simp [redistribution_R]; ring
  have hRpos := fun t (ht : t ∈ Icc (0 : ℝ) 1) => redistribution_R_pos hα1 hA ht
  -- `J = (1 + b) ln R + ln(θ + ω̃/R)` on `(0, 1]`
  have hJsplit : ∀ θ t, 0 ≤ θ → t ∈ Ioc (0 : ℝ) 1 → redistribution_J α A β θ t =
      (1 + β / (1 - β)) * Real.log (redistribution_R α A t) +
        Real.log (θ + redistribution_ω α A t / redistribution_R α A t / (1 - β)) := by
    intro θ t hθ ht
    have hR := hRpos t ⟨ht.1.le, ht.2⟩
    have hω : 0 < redistribution_ω α A t := by
      unfold redistribution_ω; have := Real.rpow_pos_of_pos ht.1 α; positivity
    unfold redistribution_J
    have : θ * redistribution_R α A t + redistribution_ω α A t / (1 - β) =
        redistribution_R α A t * (θ + redistribution_ω α A t / redistribution_R α A t / (1 - β))
        := by field_simp
    rw [this, Real.log_mul hR.ne' (by positivity)]
    ring
  refine ⟨fun θ hθ => ?_, fun θ₁ θ₂ τ₁ τ₂ hθ₁0 hθ h₁ h₂ hm₁ hm₂ => ?_,
    fun θ τg τs hθ hg hs hRmax hJmax => ?_, fun τg t₁ t₂ hg hRmax h1 h2 h3 => ?_⟩
  · -- (1) strict concavity
    have hg1 : StrictConcaveOn ℝ (Icc 0 1) (fun t => θ * redistribution_R α A t +
        redistribution_ω α A t / (1 - β)) := by
      have := redistribution_affine_rpow_strictConcave hα hα1 (a := θ) (b := -θ)
        (c := (θ * (1 - α) + α / (1 - β)) * A) (by positivity)
      exact this.congr fun x _ => by simp [redistribution_R, redistribution_ω]; ring
    have hpos1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < θ * redistribution_R α A t +
        redistribution_ω α A t / (1 - β) := by
      intro t ht
      have := hRpos t ht
      have : 0 ≤ redistribution_ω α A t := by
        unfold redistribution_ω; have := Real.rpow_nonneg ht.1 α; positivity
      positivity
    have hL1 := redistribution_log_strictConcave hg1 hpos1
    have hL2 := ((redistribution_log_strictConcave hRc hRpos).concaveOn).smul hb
    exact (hL1.add_concaveOn hL2).congr fun x _ => by simp [redistribution_J, smul_eq_mul]
  · -- (2) decreasing differences in `(τ, θ)`
    by_contra h
    push Not at h
    have hθ₂0 : 0 ≤ θ₂ := hθ₁0.trans hθ.le
    have a := hm₁ τ₂ ⟨h₂.1.le, h₂.2⟩
    have b := hm₂ τ₁ ⟨h₁.1.le, h₁.2⟩
    rw [hJsplit θ₁ τ₂ hθ₁0 h₂, hJsplit θ₁ τ₁ hθ₁0 h₁] at a
    rw [hJsplit θ₂ τ₁ hθ₂0 h₁, hJsplit θ₂ τ₂ hθ₂0 h₂] at b
    set x₁ := redistribution_ω α A τ₁ / redistribution_R α A τ₁ / (1 - β)
    set x₂ := redistribution_ω α A τ₂ / redistribution_R α A τ₂ / (1 - β)
    have hx : x₁ < x₂ :=
      div_lt_div_of_pos_right (redistribution_ratio_strictMono hα hα1 hA h₁ h₂ h) hβ'
    have hx1 : 0 < x₁ := by
      have := hRpos τ₁ ⟨h₁.1.le, h₁.2⟩
      have : 0 < redistribution_ω α A τ₁ := by
        unfold redistribution_ω; have := Real.rpow_pos_of_pos h₁.1 α; positivity
      positivity
    have key : Real.log (θ₂ + x₂) - Real.log (θ₂ + x₁) <
        Real.log (θ₁ + x₂) - Real.log (θ₁ + x₁) := by
      have p1 : 0 < θ₁ + x₁ := by linarith
      have p2 : 0 < θ₂ + x₁ := by linarith
      have p3 : 0 < θ₁ + x₂ := by linarith
      have p4 : 0 < θ₂ + x₂ := by linarith
      rw [← Real.log_div p4.ne' p2.ne', ← Real.log_div p3.ne' p1.ne']
      apply Real.log_lt_log (div_pos p4 p2)
      rw [div_lt_div_iff₀ p2 p1]
      nlinarith [mul_pos (sub_pos.2 hθ) (sub_pos.2 hx)]
    linarith
  · -- (3) never below the growth-maximising tax
    by_contra h
    push Not at h
    have hRle : redistribution_R α A τs ≤ redistribution_R α A τg := hRmax τs ⟨hs.1.le, hs.2⟩
    have hrat := redistribution_ratio_strictMono hα hα1 hA hs hg h
    have hJ := hJmax τg ⟨hg.1.le, hg.2⟩
    rw [hJsplit θ τg hθ hg, hJsplit θ τs hθ hs] at hJ
    have hRs := hRpos τs ⟨hs.1.le, hs.2⟩
    have hωs : 0 < redistribution_ω α A τs := by
      unfold redistribution_ω; have := Real.rpow_pos_of_pos hs.1 α; positivity
    have l1 : Real.log (redistribution_R α A τs) ≤ Real.log (redistribution_R α A τg) :=
      Real.log_le_log hRs hRle
    have l2 : Real.log (θ + redistribution_ω α A τs / redistribution_R α A τs / (1 - β)) <
        Real.log (θ + redistribution_ω α A τg / redistribution_R α A τg / (1 - β)) := by
      apply Real.log_lt_log (by positivity)
      have := div_lt_div_of_pos_right hrat hβ'
      linarith
    have : 0 ≤ 1 + β / (1 - β) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 this]
  · -- (4) `R` is non-increasing to the right of its maximiser (concavity)
    have ht1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hg.1.trans h1, h2.trans h3⟩
    have ht2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨hg.1.trans (h1.trans h2), h3⟩
    rcases eq_or_lt_of_le h2 with h | h
    · rw [h]
    rcases eq_or_lt_of_le h1 with h' | h'
    · subst h'; exact mul_le_mul_of_nonneg_left (hRmax t₂ ht2) hβ0.le
    -- `t₁` is a convex combination of `τg` and `t₂`
    set a := (t₂ - t₁) / (t₂ - τg)
    set b := (t₁ - τg) / (t₂ - τg)
    have hd : 0 < t₂ - τg := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
    have hb' : 0 ≤ b := div_nonneg (by linarith) hd.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hmix : a • τg + b • t₂ = t₁ := by
      simp only [a, b, smul_eq_mul]; field_simp; ring
    have := hRc.concaveOn.2 hg ht2 ha hb' hab
    rw [hmix] at this
    simp only [smul_eq_mul] at this
    have hle := hRmax t₂ ht2
    apply mul_le_mul_of_nonneg_left _ hβ0.le
    have hb'' : b = 1 - a := by linarith
    rw [hb''] at this
    nlinarith [mul_nonneg ha (sub_nonneg.2 hle)]

end Exercise35

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The provision of public goods: weak versus strong states (Acemoglu, §22.8)

Acemoglu, *Introduction to Modern Economic Growth*, §22.8, MS pp. 1001–1007 (based on Acemoglu,
2005), and Exercise 22.36. Yeoman citizens produce `Y_i = (1/α) K_i^α A^{1−α}` (22.56); the elite
tax output at `τ ≤ τ̄` after investment (holdup timing) and buy next period's public good
`A(t+1) = [α φ G(t)/(1−α)]^{1/φ}` (22.58), `φ > 1`. Parameters: `α ∈ (0, 1)`, `β ∈ (0, 1)`,
`φ > 1`; `e = α/(1−α)`.

* `equation_22_58`: `G = ((1−α)/(αφ)) A^φ` inverts (22.58) (`stateCapacity_G`).
* `equation_22_59`: first-best public good `A^fb = β^{1/((φ−1)(1−α))}` is the unique maximiser
  of the surplus `β^{1/(1−α)} ((1−α)/α) A − G(A)`; `equation_22_59_k`, `equation_22_59_Y`: the
  first-best capital `k^fb` and output `Y^fb`; `stateCapacity_netReturn`: the surplus per unit
  of `A` when citizens invest optimally.
* `equation_22_60`: the unique MPE tax is `τ̄` (revenue `τ Y` up to `τ̄`, zero above).
* `equation_22_61`: the citizens' unique investment `k = (β(1−τ̄))^{1/(1−α)} A`;
  `stateCapacity_output_eq`: the implied output; `equation_22_62`: tax revenue `T(A)`.
* `equation_22_63`, `equation_22_66`, `equation_22_67`: the affine value
  `V^e(A) = T'(A) A + D` solves the elite's Bellman equation (22.63), the optimal public good is
  `A[τ̄]` of (22.66), uniquely, and `V^e` has the closed form (22.67);
  `equation_22_64_65`: the first-order condition (22.64) with the envelope value (22.65).
  `stateCapacity_bellman_unique`: (22.63) has no other solution.
* `proposition_22_24` (= `exercise_22_36_1`): the unique MPE; `equation_22_68`: output `Y[τ̄]`.
* `stateCapacity_Y_eq`, `stateCapacity_elite_eq`, `stateCapacity_citizen_eq`: steady-state output,
  elite payoff and citizen payoff are positive multiples of `τ̄^a (1−τ̄)^b`.
* `equation_22_69` (= `exercise_22_36_2`): output is maximised uniquely at
  `τ̄* = (1−α)/(1−α+αφ)`; `proposition_22_25` (= `exercise_22_36_3`): `τ̄^e = 1 − α`,
  `τ̄^c = (1−α)/φ`, `0 < τ̄^c < τ̄* < τ̄^e < 1`, and every maximiser `τ̄^wm` of the equally
  weighted sum of elite and citizen payoffs (one exists) satisfies `τ̄^c < τ̄^wm < τ̄^e`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section Model

/-- Government spending needed for public good `A`: the inverse of (22.58). -/
noncomputable def stateCapacity_G (α φ A : ℝ) : ℝ := (1 - α) / (α * φ) * A ^ φ

/-- Acemoglu, (22.58), MS p. 1002: `A = [αφ G/(1−α)]^{1/φ}` exactly when `G = ((1−α)/(αφ)) A^φ`
(for `A ≥ 0`). -/
theorem equation_22_58 {α φ A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) (hA : 0 ≤ A) :
    (α * φ / (1 - α) * stateCapacity_G α φ A) ^ (1 / φ) = A := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  unfold stateCapacity_G
  have : α * φ / (1 - α) * ((1 - α) / (α * φ) * A ^ φ) = A ^ φ := by
    field_simp
  rw [this, one_div, Real.rpow_rpow_inv hA hφ0]

/-- The first-best public good (22.59). -/
noncomputable def stateCapacity_Afb (α β φ : ℝ) : ℝ := β ^ (1 / ((φ - 1) * (1 - α)))

/-- The net return per unit of public good when citizens invest optimally without taxes:
investing `k = β^{1/(1−α)} A` at `t` returns `β Y = β (1/α) β^{α/(1−α)} A` at `t+1`, a net
`β^{1/(1−α)} ((1−α)/α) A`. -/
theorem stateCapacity_netReturn {α β A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    -(β ^ (1 / (1 - α)) * A) + β * (1 / α * β ^ (α / (1 - α)) * A) =
      β ^ (1 / (1 - α)) * ((1 - α) / α) * A := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  rw [e3]; field_simp; ring

/-- Acemoglu, (22.59), MS p. 1003: the first-best public good `A^fb = β^{1/((φ−1)(1−α))}` is the
unique maximiser over `A ≥ 0` of the surplus `β^{1/(1−α)} ((1−α)/α) A − G(A)`. -/
theorem equation_22_59 {α β φ A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hA : 0 ≤ A) (hne : A ≠ stateCapacity_Afb α β φ) :
    β ^ (1 / (1 - α)) * ((1 - α) / α) * A - stateCapacity_G α φ A <
      β ^ (1 / (1 - α)) * ((1 - α) / α) * stateCapacity_Afb α β φ -
        stateCapacity_G α φ (stateCapacity_Afb α β φ) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  have hc : 0 < β ^ (1 / (1 - α)) * ((1 - α) / α) := by positivity
  have hd : 0 < (1 - α) / (α * φ) := by positivity
  have hAs : (β ^ (1 / (1 - α)) * ((1 - α) / α) / ((1 - α) / (α * φ) * φ)) ^ (1 / (φ - 1)) =
      stateCapacity_Afb α β φ := by
    have : β ^ (1 / (1 - α)) * ((1 - α) / α) / ((1 - α) / (α * φ) * φ) = β ^ (1 / (1 - α)) := by
      field_simp
    rw [this, ← Real.rpow_mul hβ.le, stateCapacity_Afb]
    congr 1; field_simp
  have := commitment_linPow_max hφ hc hd hA (by rw [hAs]; exact hne)
  rw [hAs] at this
  unfold stateCapacity_G
  linarith

/-- Acemoglu, (22.59), MS p. 1003: first-best capital
`k^fb = β^{1/(1−α)} A^fb = β^{φ/((φ−1)(1−α))}`. -/
theorem equation_22_59_k {α β φ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) :
    β ^ (1 / (1 - α)) * stateCapacity_Afb α β φ = β ^ (φ / ((φ - 1) * (1 - α))) := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  rw [stateCapacity_Afb, ← Real.rpow_add hβ]
  congr 1; field_simp; ring

/-- Acemoglu, (22.59), MS p. 1003: first-best output
`Y^fb = (1/α) (k^fb)^α (A^fb)^{1−α} = (1/α) β^{(φα+1−α)/((φ−1)(1−α))}`. -/
theorem equation_22_59_Y {α β φ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) :
    1 / α * (β ^ (φ / ((φ - 1) * (1 - α)))) ^ α * (stateCapacity_Afb α β φ) ^ (1 - α) =
      1 / α * β ^ ((φ * α + 1 - α) / ((φ - 1) * (1 - α))) := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  rw [stateCapacity_Afb, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le, mul_assoc,
    ← Real.rpow_add hβ]
  congr 2; field_simp; ring

/-- Tax revenue when the elite announce `τ` and the state's strength is `τ̄`: producers move to
the informal sector above `τ̄`. -/
noncomputable def stateCapacity_revenue (τbar Y τ : ℝ) : ℝ := if τ ≤ τbar then τ * Y else 0

/-- Acemoglu, (22.60), MS p. 1003: with investment sunk and output `Y > 0`, the unique
revenue-maximising tax is `τ̄` (for `τ̄ > 0`). -/
theorem equation_22_60 {τbar Y τ : ℝ} (hY : 0 < Y) (hτb : 0 < τbar)
    (hne : τ ≠ τbar) : stateCapacity_revenue τbar Y τ < stateCapacity_revenue τbar Y τbar := by
  unfold stateCapacity_revenue
  simp only [le_refl, ite_true]
  split_ifs with h
  · exact mul_lt_mul_of_pos_right (lt_of_le_of_ne h hne) hY
  · positivity

/-- The citizens' investment (22.61). -/
noncomputable def stateCapacity_k (α β τbar A : ℝ) : ℝ := (β * (1 - τbar)) ^ (1 / (1 - α)) * A

/-- Acemoglu, (22.61), MS p. 1003: given the anticipated tax `τ̄ < 1` and public good `A > 0`,
`k = (β(1−τ̄))^{1/(1−α)} A` is the unique maximiser over `k ≥ 0` of
`−k + β (1−τ̄) (1/α) k^α A^{1−α}`. -/
theorem equation_22_61 {α β τbar A k : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ1 : τbar < 1) (hA : 0 < A) (hk : 0 ≤ k) (hne : k ≠ stateCapacity_k α β τbar A) :
    -k + β * (1 - τbar) * (1 / α * k ^ α * A ^ (1 - α)) <
      -stateCapacity_k α β τbar A +
        β * (1 - τbar) * (1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α)) := by
  have hα' : 0 < 1 - α := by linarith
  have h1 : 0 < 1 - τbar := by linarith
  have hc : 0 < β * (1 - τbar) * A ^ (1 - α) / α := by positivity
  have hks : (β * (1 - τbar) * A ^ (1 - α) / α * α) ^ (1 / (1 - α)) =
      stateCapacity_k α β τbar A := by
    have : β * (1 - τbar) * A ^ (1 - α) / α * α = (β * (1 - τbar)) * A ^ (1 - α) := by
      field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
      show (1 - α) * (1 / (1 - α)) = 1 by field_simp, Real.rpow_one, stateCapacity_k]
  have := commitment_invest_max hα hα1 hc hk (by rw [hks]; exact hne)
  rw [hks] at this
  have e : ∀ x : ℝ, β * (1 - τbar) * A ^ (1 - α) / α * x ^ α - x =
      -x + β * (1 - τbar) * (1 / α * x ^ α * A ^ (1 - α)) := fun x => by ring
  rw [e, e] at this
  exact this

/-- Output when citizens invest (22.61): `Y = (1/α) k^α A^{1−α} = (1/α) (β(1−τ̄))^{α/(1−α)} A`. -/
theorem stateCapacity_output_eq {α β τbar A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ1 : τbar ≤ 1)
    (hA : 0 ≤ A) :
    1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α) =
      1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * A := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hb : 0 ≤ β * (1 - τbar) := mul_nonneg hβ.le (by linarith)
  unfold stateCapacity_k
  rw [Real.mul_rpow (by positivity) hA, ← Real.rpow_mul hb]
  have hA1 : A ^ α * A ^ (1 - α) = A := by
    rcases hA.lt_or_eq with h | h
    · rw [← Real.rpow_add h]; simp
    · subst h; rw [Real.zero_rpow hα.ne', zero_mul]
  rw [show 1 / (1 - α) * α = α / (1 - α) by field_simp]
  calc 1 / α * ((β * (1 - τbar)) ^ (α / (1 - α)) * A ^ α) * A ^ (1 - α)
      = 1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * (A ^ α * A ^ (1 - α)) := by ring
    _ = _ := by rw [hA1]

/-- The marginal tax revenue from public goods, `T'(A) = (β(1−τ̄))^{α/(1−α)} τ̄ / α`. -/
noncomputable def stateCapacity_c (α β τbar : ℝ) : ℝ := (β * (1 - τbar)) ^ (α / (1 - α)) * τbar / α

/-- Acemoglu, (22.62), MS p. 1004: tax revenue `T(A) = τ̄ Y = (β(1−τ̄))^{α/(1−α)} τ̄ A / α`. -/
theorem equation_22_62 {α β τbar A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ1 : τbar ≤ 1) (hA : 0 ≤ A) :
    τbar * (1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α)) =
      stateCapacity_c α β τbar * A := by
  rw [stateCapacity_output_eq hα hα1 hβ hτ1 hA, stateCapacity_c]; ring

/-- The MPE public good (22.66):
`A[τ̄] = (β^{1/(1−α)} (1−α)^{−1} (1−τ̄)^{α/(1−α)} τ̄)^{1/(φ−1)}`. -/
noncomputable def stateCapacity_Abar (α β φ τbar : ℝ) : ℝ :=
  (β ^ (1 / (1 - α)) / (1 - α) * ((1 - τbar) ^ (α / (1 - α)) * τbar)) ^ (1 / (φ - 1))

/-- The constant of the elite's value function. -/
noncomputable def stateCapacity_D (α β φ τbar : ℝ) : ℝ :=
  β * stateCapacity_c α β τbar * stateCapacity_Abar α β φ τbar * (1 - 1 / φ) / (1 - β)

/-- The elite's value function: `V^e(A) = T'(A) A + D`. -/
noncomputable def stateCapacity_Ve (α β φ τbar A : ℝ) : ℝ :=
  stateCapacity_c α β τbar * A + stateCapacity_D α β φ τbar

theorem stateCapacity_Abar_eq {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hφ : 1 < φ) (hτ1 : τbar ≤ 1) :
    (β * stateCapacity_c α β τbar / ((1 - α) / (α * φ) * φ)) ^ (1 / (φ - 1)) =
      stateCapacity_Abar α β φ τbar := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  unfold stateCapacity_c stateCapacity_Abar
  congr 1
  rw [Real.mul_rpow hβ.le (by linarith), e3]
  field_simp

/-- Acemoglu, (22.63) and (22.66), MS p. 1004: with `V^e(A) = T'(A) A + D`, for every state `A`
and every choice `A' ≥ 0` the right-hand side of (22.63),
`T(A) − G(A') + β V^e(A')`, is at most `V^e(A)`, with equality exactly at `A' = A[τ̄]`
(for `0 < τ̄ < 1`). So `V^e` solves the Bellman equation and `A[τ̄]` is the unique optimal
public good. -/
theorem equation_22_63 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) (A A' : ℝ) (hA' : 0 ≤ A') :
    (stateCapacity_c α β τbar * A - stateCapacity_G α φ A' + β * stateCapacity_Ve α β φ τbar A'
        ≤ stateCapacity_Ve α β φ τbar A) ∧
    (stateCapacity_c α β τbar * A - stateCapacity_G α φ (stateCapacity_Abar α β φ τbar) +
        β * stateCapacity_Ve α β φ τbar (stateCapacity_Abar α β φ τbar) =
      stateCapacity_Ve α β φ τbar A) ∧
    (A' ≠ stateCapacity_Abar α β φ τbar →
      stateCapacity_c α β τbar * A - stateCapacity_G α φ A' + β * stateCapacity_Ve α β φ τbar A'
        < stateCapacity_Ve α β φ τbar A) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  have h1 : 0 < 1 - τbar := by linarith
  have hc : 0 < stateCapacity_c α β τbar := by unfold stateCapacity_c; positivity
  have hβc : 0 < β * stateCapacity_c α β τbar := mul_pos hβ hc
  have hd : 0 < (1 - α) / (α * φ) := by positivity
  have hAb := stateCapacity_Abar_eq hα hα1 hβ hφ hτ1.le
  set Ab := stateCapacity_Abar α β φ τbar
  have hAb0 : 0 < Ab := by
    rw [← hAb]; apply Real.rpow_pos_of_pos; positivity
  have hfoc : (1 - α) / (α * φ) * φ * Ab ^ (φ - 1) = β * stateCapacity_c α β τbar := by
    rw [← hAb, ← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel (by linarith : (φ - 1) ≠ 0), Real.rpow_one]
    field_simp
  have hAphi : Ab ^ φ = Ab * Ab ^ (φ - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hAb0.ne']; ring_nf
  -- value of the maximisation
  have hmax : β * stateCapacity_c α β τbar * Ab - (1 - α) / (α * φ) * Ab ^ φ =
      β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ) := by
    rw [hAphi]
    have : (1 - α) / (α * φ) * (Ab * Ab ^ (φ - 1)) = Ab * (β * stateCapacity_c α β τbar) / φ := by
      rw [← hfoc]; field_simp
    rw [this]; field_simp
  have hβ' : (1 - β) ≠ 0 := by linarith
  have hD : stateCapacity_D α β φ τbar * (1 - β) = β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ)
      := by simp only [Ab, stateCapacity_D]; field_simp
  have key : ∀ x : ℝ, stateCapacity_c α β τbar * A - stateCapacity_G α φ x +
      β * stateCapacity_Ve α β φ τbar x - stateCapacity_Ve α β φ τbar A =
      (β * stateCapacity_c α β τbar * x - (1 - α) / (α * φ) * x ^ φ) -
        β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ) := by
    intro x
    unfold stateCapacity_Ve stateCapacity_G
    have : β * stateCapacity_D α β φ τbar - stateCapacity_D α β φ τbar =
        -(β * stateCapacity_c α β τbar * Ab * (1 - 1 / φ)) := by linarith
    linarith
  have hle := commitment_linPow_max_le hφ hβc hd hA'
  rw [hAb] at hle
  refine ⟨?_, ?_, fun hne => ?_⟩
  · have := key A'; linarith
  · have := key Ab; linarith
  · have hlt := commitment_linPow_max hφ hβc hd hA' (by rw [hAb]; exact hne)
    rw [hAb] at hlt
    have := key A'; linarith

/-- Acemoglu, (22.64)–(22.65), MS p. 1004: the first-order condition
`((1−α)/α) A(t+1)^{φ−1} = β (V^e)'(A(t+1))` with the envelope value `(V^e)' = T'(A)` holds at
`A[τ̄]`, and `V^e` has derivative `T'(A)` everywhere. -/
theorem equation_22_64_65 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 < τbar) (hτ1 : τbar < 1) :
    (1 - α) / α * stateCapacity_Abar α β φ τbar ^ (φ - 1) = β * stateCapacity_c α β τbar ∧
    ∀ A, HasDerivAt (stateCapacity_Ve α β φ τbar) (stateCapacity_c α β τbar) A := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  have h1 : 0 < 1 - τbar := by linarith
  have hc : 0 < stateCapacity_c α β τbar := by unfold stateCapacity_c; positivity
  have hAb := stateCapacity_Abar_eq hα hα1 hβ hφ hτ1.le
  refine ⟨?_, fun A => ?_⟩
  · rw [← hAb, ← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel (by linarith : (φ - 1) ≠ 0), Real.rpow_one]
    field_simp
  · unfold stateCapacity_Ve
    simpa using ((hasDerivAt_id A).const_mul (stateCapacity_c α β τbar)).add_const
      (stateCapacity_D α β φ τbar)

/-- Acemoglu, (22.66), MS p. 1004: `A[τ̄]` is the unique optimal public good. -/
theorem equation_22_66 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) {A A' : ℝ} (hA' : 0 ≤ A')
    (hopt : stateCapacity_c α β τbar * A - stateCapacity_G α φ A' +
      β * stateCapacity_Ve α β φ τbar A' = stateCapacity_Ve α β φ τbar A) :
    A' = stateCapacity_Abar α β φ τbar := by
  by_contra hne
  have := (equation_22_63 hα hα1 hβ hβ1 hφ hτ0 hτ1 A A' hA').2.2 hne
  linarith

/-- Acemoglu, (22.67), MS p. 1004: the closed form of the elite's value,
`V^e(A) = (β(1−τ̄))^{α/(1−α)} τ̄ A / α +
  β^{1/(1−α)} (φ−1) (1−τ̄)^{α/(1−α)} τ̄ A[τ̄] / ((1−β) φ α)`. -/
theorem equation_22_67 {α β φ τbar A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 1 < φ) (hτ1 : τbar ≤ 1) :
    stateCapacity_Ve α β φ τbar A = (β * (1 - τbar)) ^ (α / (1 - α)) * τbar * A / α +
      β ^ (1 / (1 - α)) * (φ - 1) * (1 - τbar) ^ (α / (1 - α)) * τbar /
        ((1 - β) * φ * α) * stateCapacity_Abar α β φ τbar := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  have hβ' : (1 - β) ≠ 0 := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  unfold stateCapacity_Ve stateCapacity_D stateCapacity_c
  rw [Real.mul_rpow hβ.le (by linarith), e3]
  field_simp

/-- Uniqueness of the elite's value: any `V` such that for every `A ≥ 0`, `V A` is the
greatest value of `T'(A) A − G(A') + β V(A')` over `A' ≥ 0`, equals `V^e` on `A ≥ 0`. (The
maximisation does not depend on the state, so `V − T` is a constant, which the Bellman
equation pins down.) -/
theorem stateCapacity_bellman_unique {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) {V : ℝ → ℝ}
    (hV : ∀ A, 0 ≤ A → IsGreatest ((fun A' => stateCapacity_c α β τbar * A -
      stateCapacity_G α φ A' + β * V A') '' Ici 0) (V A)) :
    ∀ A, 0 ≤ A → V A = stateCapacity_Ve α β φ τbar A := by
  set c := stateCapacity_c α β τbar
  -- `s` is the common value of `V A − c A`
  have hshift : ∀ A, 0 ≤ A → V A - c * A = V 0 := by
    intro A hA
    have h0 := hV 0 le_rfl
    have hA' := hV A hA
    apply le_antisymm
    · obtain ⟨x, hx, hxe⟩ := hA'.1
      have := h0.2 ⟨x, hx, rfl⟩
      simp only at hxe this
      linarith
    · obtain ⟨x, hx, hxe⟩ := h0.1
      have := hA'.2 ⟨x, hx, rfl⟩
      simp only at hxe this
      linarith
  have hVform : ∀ A, 0 ≤ A → V A = c * A + V 0 := fun A hA => by linarith [hshift A hA]
  -- the Bellman equation at the optimum
  have hall := equation_22_63 hα hα1 hβ hβ1 hφ hτ0 hτ1 0
  have hAb0 : 0 ≤ stateCapacity_Abar α β φ τbar := by
    unfold stateCapacity_Abar
    apply Real.rpow_nonneg
    have : 0 ≤ 1 - τbar := by linarith
    have : 0 < 1 - α := by linarith
    positivity
  have h0 := hV 0 le_rfl
  have hup : V 0 ≤ stateCapacity_D α β φ τbar := by
    obtain ⟨x, hx, hxe⟩ := h0.1
    have hxe' : c * 0 - stateCapacity_G α φ x + β * (c * x + V 0) = V 0 := by
      rw [← hVform x hx]; exact hxe
    have := (hall x hx).1
    unfold stateCapacity_Ve at this
    nlinarith
  have hlow : stateCapacity_D α β φ τbar ≤ V 0 := by
    have hmem := h0.2 ⟨_, hAb0, rfl⟩
    simp only at hmem
    rw [hVform _ hAb0] at hmem
    have := (hall _ hAb0).2.1
    unfold stateCapacity_Ve at this
    nlinarith
  intro A hA
  rw [hVform A hA, le_antisymm hup hlow]
  rfl

/-- Acemoglu, Proposition 22.24, MS p. 1005 (Exercise 22.36(1)): in the economy of §22.8 with
`0 < τ̄ < 1` there is a unique MPE: (1) the tax is `τ̄` (unique best response to any sunk output
`Y > 0`); (2) each citizen invests `k = (β(1−τ̄))^{1/(1−α)} A`, uniquely; (3) the elite's value is
`V^e` (the unique solution of (22.63)) and their unique public good choice is `A[τ̄]`; (4)
output for `t > 0` is `Y[τ̄] = (1/α) (β(1−τ̄))^{α/(1−α)} A[τ̄]` (22.68). -/
theorem proposition_22_24 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) :
    (∀ Y τ, 0 < Y → τ ≠ τbar →
      stateCapacity_revenue τbar Y τ < stateCapacity_revenue τbar Y τbar) ∧
    (∀ A k, 0 < A → 0 ≤ k → k ≠ stateCapacity_k α β τbar A →
      -k + β * (1 - τbar) * (1 / α * k ^ α * A ^ (1 - α)) <
        -stateCapacity_k α β τbar A +
          β * (1 - τbar) * (1 / α * stateCapacity_k α β τbar A ^ α * A ^ (1 - α))) ∧
    (∀ V : ℝ → ℝ, (∀ A, 0 ≤ A → IsGreatest ((fun A' => stateCapacity_c α β τbar * A -
      stateCapacity_G α φ A' + β * V A') '' Ici 0) (V A)) →
        ∀ A, 0 ≤ A → V A = stateCapacity_Ve α β φ τbar A) ∧
    (∀ A A', 0 ≤ A' → stateCapacity_c α β τbar * A - stateCapacity_G α φ A' +
      β * stateCapacity_Ve α β φ τbar A' = stateCapacity_Ve α β φ τbar A →
        A' = stateCapacity_Abar α β φ τbar) ∧
    1 / α * stateCapacity_k α β τbar (stateCapacity_Abar α β φ τbar) ^ α *
        (stateCapacity_Abar α β φ τbar) ^ (1 - α) =
      1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * stateCapacity_Abar α β φ τbar := by
  have hAb0 : 0 ≤ stateCapacity_Abar α β φ τbar := by
    unfold stateCapacity_Abar
    apply Real.rpow_nonneg
    have : 0 ≤ 1 - τbar := by linarith
    have : 0 < 1 - α := by linarith
    positivity
  exact ⟨fun Y τ hY hne => equation_22_60 hY hτ0 hne,
    fun A k hA hk hne => equation_22_61 hα hα1 hβ hτ1 hA hk hne,
    fun V hV => stateCapacity_bellman_unique hα hα1 hβ hβ1 hφ hτ0 hτ1 hV,
    fun A A' hA' hopt => equation_22_66 hα hα1 hβ hβ1 hφ hτ0 hτ1 hA' hopt,
    stateCapacity_output_eq hα hα1 hβ hτ1.le hAb0⟩

/-- Acemoglu, Exercise 22.36(1), MS p. 1021: prove Proposition 22.24 (the unique optimal public
good and the unique value function). -/
theorem exercise_22_36_1 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 1 < φ) (hτ0 : 0 < τbar) (hτ1 : τbar < 1) {A A' : ℝ} (hA' : 0 ≤ A')
    (hopt : stateCapacity_c α β τbar * A - stateCapacity_G α φ A' +
      β * stateCapacity_Ve α β φ τbar A' = stateCapacity_Ve α β φ τbar A) :
    A' = stateCapacity_Abar α β φ τbar :=
  (proposition_22_24 hα hα1 hβ hβ1 hφ hτ0 hτ1).2.2.2.1 A A' hA' hopt

/-- Steady-state output `Y[τ̄]` of (22.68). -/
noncomputable def stateCapacity_Y (α β φ τbar : ℝ) : ℝ :=
  1 / α * (β * (1 - τbar)) ^ (α / (1 - α)) * stateCapacity_Abar α β φ τbar

/-- Acemoglu, (22.68), MS p. 1005: output in the MPE for `t > 0`. -/
theorem equation_22_68 {α β φ τbar : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ0 : 0 ≤ τbar)
    (hτ1 : τbar ≤ 1) :
    1 / α * stateCapacity_k α β τbar (stateCapacity_Abar α β φ τbar) ^ α *
        (stateCapacity_Abar α β φ τbar) ^ (1 - α) = stateCapacity_Y α β φ τbar := by
  have hAb0 : 0 ≤ stateCapacity_Abar α β φ τbar := by
    unfold stateCapacity_Abar
    apply Real.rpow_nonneg
    have : 0 ≤ 1 - τbar := by linarith
    have : 0 < 1 - α := by linarith
    positivity
  rw [stateCapacity_output_eq hα hα1 hβ hτ1 hAb0]; rfl

/-- The elite's steady-state per-period payoff `τ̄ Y[τ̄] − G(A[τ̄])`. -/
noncomputable def stateCapacity_eliteSS (α β φ τbar : ℝ) : ℝ :=
  τbar * stateCapacity_Y α β φ τbar - stateCapacity_G α φ (stateCapacity_Abar α β φ τbar)

/-- The citizens' steady-state per-period payoff `(1 − τ̄) Y[τ̄] − k`. -/
noncomputable def stateCapacity_citizenSS (α β φ τbar : ℝ) : ℝ :=
  (1 - τbar) * stateCapacity_Y α β φ τbar - stateCapacity_k α β τbar (stateCapacity_Abar α β φ τbar)

end Model

section Representation

variable {α β φ τbar : ℝ}

/-- The constant `B^{1/(φ−1)}`, `B = β^{1/(1−α)}/(1−α)`. -/
noncomputable def stateCapacity_B (α β φ : ℝ) : ℝ := (β ^ (1 / (1 - α)) / (1 - α)) ^ (1 / (φ - 1))

theorem stateCapacity_B_pos (hα1 : α < 1) (hβ : 0 < β) : 0 < stateCapacity_B α β φ := by
  unfold stateCapacity_B
  have : 0 < 1 - α := by linarith
  positivity

theorem stateCapacity_Abar_rep (hα1 : α < 1) (hβ : 0 < β) (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_Abar α β φ τbar =
      stateCapacity_B α β φ * (τbar ^ (1 / (φ - 1)) * (1 - τbar) ^ (α / (1 - α) / (φ - 1))) := by
  have hα' : 0 < 1 - α := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  unfold stateCapacity_Abar stateCapacity_B
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hτ0,
    ← Real.rpow_mul h1, div_eq_mul_one_div (α / (1 - α)) (φ - 1)]
  ring

/-- `Y[τ̄] = (1/α) β^{α/(1−α)} B · τ̄^{1/(φ−1)} (1−τ̄)^{eφ/(φ−1)}`, `e = α/(1−α)`. -/
theorem stateCapacity_Y_eq (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_Y α β φ τbar = 1 / α * β ^ (α / (1 - α)) * stateCapacity_B α β φ *
      commitment_powProd (1 / (φ - 1)) (α / (1 - α) * φ / (φ - 1)) τbar := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  unfold stateCapacity_Y commitment_powProd
  rw [stateCapacity_Abar_rep hα1 hβ hτ0 hτ1, Real.mul_rpow hβ.le h1]
  have e : (1 - τbar) ^ (α / (1 - α) * φ / (φ - 1)) =
      (1 - τbar) ^ (α / (1 - α)) * (1 - τbar) ^ (α / (1 - α) / (φ - 1)) := by
    rw [← Real.rpow_add' h1 (by positivity)]
    congr 1; field_simp; ring
  rw [e]; ring

/-- The elite's steady-state payoff is `(1/α) β^{α/(1−α)} (1 − β/φ) B · τ̄^{φ/(φ−1)}
(1−τ̄)^{eφ/(φ−1)}`. -/
theorem stateCapacity_elite_eq (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_eliteSS α β φ τbar =
      1 / α * β ^ (α / (1 - α)) * (1 - β / φ) * stateCapacity_B α β φ *
        commitment_powProd (φ / (φ - 1)) (α / (1 - α) * φ / (φ - 1)) τbar := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have hφ0 : 0 < φ := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  have hx : 0 ≤ β ^ (1 / (1 - α)) / (1 - α) * ((1 - τbar) ^ (α / (1 - α)) * τbar) := by
    positivity
  -- `A^φ = A · B x`
  have hAphi : stateCapacity_Abar α β φ τbar ^ φ = stateCapacity_Abar α β φ τbar *
      (β ^ (1 / (1 - α)) / (1 - α) * ((1 - τbar) ^ (α / (1 - α)) * τbar)) := by
    unfold stateCapacity_Abar
    rw [← Real.rpow_mul hx, show 1 / (φ - 1) * φ = 1 / (φ - 1) + 1 by field_simp; ring,
      Real.rpow_add' hx (by positivity), Real.rpow_one]
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  have step : stateCapacity_eliteSS α β φ τbar = 1 / α * β ^ (α / (1 - α)) * (1 - β / φ) *
      (stateCapacity_Abar α β φ τbar * ((1 - τbar) ^ (α / (1 - α)) * τbar)) := by
    unfold stateCapacity_eliteSS stateCapacity_Y stateCapacity_G
    rw [hAphi, Real.mul_rpow hβ.le h1, e3]
    field_simp
  rw [step, stateCapacity_Abar_rep hα1 hβ hτ0 hτ1]
  unfold commitment_powProd
  have ea : τbar ^ (φ / (φ - 1)) = τbar ^ (1 / (φ - 1)) * τbar := by
    rw [show φ / (φ - 1) = 1 / (φ - 1) + 1 by field_simp; ring,
      Real.rpow_add' hτ0 (by positivity), Real.rpow_one]
  have eb : (1 - τbar) ^ (α / (1 - α) * φ / (φ - 1)) =
      (1 - τbar) ^ (α / (1 - α) / (φ - 1)) * (1 - τbar) ^ (α / (1 - α)) := by
    rw [← Real.rpow_add' h1 (by positivity)]
    congr 1; field_simp; ring
  rw [ea, eb]; ring

/-- The citizens' steady-state payoff is `β^{α/(1−α)} (1/α − β) B · τ̄^{1/(φ−1)}
(1−τ̄)^{e/(φ−1) + 1/(1−α)}`. -/
theorem stateCapacity_citizen_eq (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ)
    (hτ0 : 0 ≤ τbar) (hτ1 : τbar ≤ 1) :
    stateCapacity_citizenSS α β φ τbar =
      β ^ (α / (1 - α)) * (1 / α - β) * stateCapacity_B α β φ *
        commitment_powProd (1 / (φ - 1)) (α / (1 - α) / (φ - 1) + 1 / (1 - α)) τbar := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have h1 : 0 ≤ 1 - τbar := by linarith
  have e3 : β ^ (1 / (1 - α)) = β * β ^ (α / (1 - α)) := by
    rw [show (1 / (1 - α)) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hβ,
      Real.rpow_one]
  have e4 : (1 - τbar) ^ (1 / (1 - α)) = (1 - τbar) * (1 - τbar) ^ (α / (1 - α)) := by
    rw [show 1 / (1 - α) = 1 + α / (1 - α) by field_simp; ring,
      Real.rpow_add' h1 (by positivity), Real.rpow_one]
  have step : stateCapacity_citizenSS α β φ τbar = β ^ (α / (1 - α)) * (1 / α - β) *
      (stateCapacity_Abar α β φ τbar * (1 - τbar) ^ (1 / (1 - α))) := by
    unfold stateCapacity_citizenSS stateCapacity_Y stateCapacity_k
    rw [Real.mul_rpow hβ.le h1, Real.mul_rpow hβ.le h1, e3, e4]
    ring
  rw [step, stateCapacity_Abar_rep hα1 hβ hτ0 hτ1]
  unfold commitment_powProd
  have eb : (1 - τbar) ^ (α / (1 - α) / (φ - 1) + 1 / (1 - α)) =
      (1 - τbar) ^ (α / (1 - α) / (φ - 1)) * (1 - τbar) ^ (1 / (1 - α)) :=
    Real.rpow_add' h1 (by positivity)
  rw [eb]; ring

end Representation

section WeakStrong

variable {α β φ : ℝ}

/-- The output-maximising strength of the state (22.69). -/
noncomputable def stateCapacity_tauStar (α φ : ℝ) : ℝ := (1 - α) / (1 - α + α * φ)

theorem stateCapacity_peak_Y (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    1 / (φ - 1) / (1 / (φ - 1) + α / (1 - α) * φ / (φ - 1)) = stateCapacity_tauStar α φ := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  have : 1 - α + α * φ ≠ 0 := by nlinarith
  unfold stateCapacity_tauStar
  field_simp

theorem stateCapacity_peak_elite (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    φ / (φ - 1) / (φ / (φ - 1) + α / (1 - α) * φ / (φ - 1)) = 1 - α := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

theorem stateCapacity_peak_citizen (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    1 / (φ - 1) / (1 / (φ - 1) + (α / (1 - α) / (φ - 1) + 1 / (1 - α))) = (1 - α) / φ := by
  have hα' : (1 - α) ≠ 0 := by linarith
  have hφ' : (φ - 1) ≠ 0 := by linarith
  have hφ0 : φ ≠ 0 := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

/-- Acemoglu, (22.69), MS p. 1005 (Exercise 22.36(2)): steady-state output `Y[τ̄]` is maximised
over `τ̄ ∈ [0, 1]` uniquely at `τ̄* = (1−α)/(1−α+αφ)`. -/
theorem equation_22_69 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) {τbar : ℝ}
    (hτ : τbar ∈ Icc (0 : ℝ) 1) (hne : τbar ≠ stateCapacity_tauStar α φ) :
    stateCapacity_Y α β φ τbar < stateCapacity_Y α β φ (stateCapacity_tauStar α φ) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have ha : 0 < 1 / (φ - 1) := by positivity
  have hb : 0 < α / (1 - α) * φ / (φ - 1) := by have : 0 < φ := by linarith
                                                positivity
  have hpk := commitment_peak_mem ha hb
  rw [stateCapacity_peak_Y hα hα1 hφ] at hpk
  rw [stateCapacity_Y_eq hα hα1 hβ hφ hτ.1 hτ.2,
    stateCapacity_Y_eq hα hα1 hβ hφ hpk.1.le hpk.2.le]
  have hK : 0 < 1 / α * β ^ (α / (1 - α)) * stateCapacity_B α β φ := by
    have := stateCapacity_B_pos (φ := φ) hα1 hβ; positivity
  apply mul_lt_mul_of_pos_left _ hK
  have := commitment_powProd_lt_peak ha hb hτ (by rw [stateCapacity_peak_Y hα hα1 hφ]; exact hne)
  rwa [stateCapacity_peak_Y hα hα1 hφ] at this

/-- Acemoglu, Exercise 22.36(2), MS p. 1021: derive (22.69). -/
theorem exercise_22_36_2 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ : 1 < φ) {τbar : ℝ}
    (hτ : τbar ∈ Icc (0 : ℝ) 1) (hne : τbar ≠ stateCapacity_tauStar α φ) :
    stateCapacity_Y α β φ τbar < stateCapacity_Y α β φ (stateCapacity_tauStar α φ) :=
  equation_22_69 hα hα1 hβ hφ hτ hne

/-- The derivative of `K₁ u₁ + K₂ u₂` (two power products) at an interior point. -/
theorem stateCapacity_sum_hasDerivAt {K1 K2 a1 b1 a2 b2 τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasDerivAt (fun t => K1 * commitment_powProd a1 b1 t + K2 * commitment_powProd a2 b2 t)
      (K1 * (τ ^ (a1 - 1) * (1 - τ) ^ (b1 - 1) * (a1 * (1 - τ) - b1 * τ)) +
        K2 * (τ ^ (a2 - 1) * (1 - τ) ^ (b2 - 1) * (a2 * (1 - τ) - b2 * τ))) τ :=
  ((commitment_powProd_hasDerivAt a1 b1 h0 h1).const_mul K1).add
    ((commitment_powProd_hasDerivAt a2 b2 h0 h1).const_mul K2)

/-- Acemoglu, Proposition 22.25, MS p. 1006 (Exercise 22.36(3)). For `α, β ∈ (0, 1)` and
`φ > 1`: (1) the elite's steady-state payoff is maximised uniquely at `τ̄^e = 1 − α`; (2) the
citizens' uniquely at `τ̄^c = (1−α)/φ`; (3) `0 < τ̄^c < τ̄* < τ̄^e < 1`; (4) the equally weighted
sum of the two payoffs has a maximiser on `[0, 1]`, and every maximiser `τ̄^wm` satisfies
`τ̄^c < τ̄^wm < τ̄^e`. -/
theorem proposition_22_25 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hφ : 1 < φ) :
    (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 1 - α →
      stateCapacity_eliteSS α β φ τ < stateCapacity_eliteSS α β φ (1 - α)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ (1 - α) / φ →
      stateCapacity_citizenSS α β φ τ < stateCapacity_citizenSS α β φ ((1 - α) / φ)) ∧
    (0 < (1 - α) / φ ∧ (1 - α) / φ < stateCapacity_tauStar α φ ∧
      stateCapacity_tauStar α φ < 1 - α ∧ 1 - α < 1) ∧
    (∃ τwm ∈ Icc (0 : ℝ) 1, IsMaxOn (fun τ => stateCapacity_eliteSS α β φ τ +
      stateCapacity_citizenSS α β φ τ) (Icc 0 1) τwm) ∧
    (∀ τwm ∈ Icc (0 : ℝ) 1, IsMaxOn (fun τ => stateCapacity_eliteSS α β φ τ +
      stateCapacity_citizenSS α β φ τ) (Icc 0 1) τwm → (1 - α) / φ < τwm ∧ τwm < 1 - α) := by
  have hα' : 0 < 1 - α := by linarith
  have hφ' : 0 < φ - 1 := by linarith
  have hφ0 : 0 < φ := by linarith
  set e := α / (1 - α) with he
  have he0 : 0 < e := by positivity
  -- exponents
  have ha1 : 0 < φ / (φ - 1) := by positivity
  have hb1 : 0 < e * φ / (φ - 1) := by positivity
  have ha2 : 0 < 1 / (φ - 1) := by positivity
  have hb2 : 0 < e / (φ - 1) + 1 / (1 - α) := by positivity
  have pe := stateCapacity_peak_elite hα hα1 hφ
  have pc := stateCapacity_peak_citizen hα hα1 hφ
  have hB := stateCapacity_B_pos (φ := φ) hα1 hβ
  have hbφ : 0 < 1 - β / φ := by
    have : β / φ < 1 := by rw [div_lt_one hφ0]; linarith
    linarith
  have hαβ : 0 < 1 / α - β := by
    have : 1 < 1 / α := by rw [lt_div_iff₀ hα]; linarith
    linarith
  set KE := 1 / α * β ^ e * (1 - β / φ) * stateCapacity_B α β φ with hKE
  set KC := β ^ e * (1 / α - β) * stateCapacity_B α β φ with hKC
  have hKE0 : 0 < KE := by positivity
  have hKC0 : 0 < KC := by positivity
  have hEr : ∀ τ ∈ Icc (0 : ℝ) 1, stateCapacity_eliteSS α β φ τ =
      KE * commitment_powProd (φ / (φ - 1)) (e * φ / (φ - 1)) τ :=
    fun τ hτ => stateCapacity_elite_eq hα hα1 hβ hφ hτ.1 hτ.2
  have hCr : ∀ τ ∈ Icc (0 : ℝ) 1, stateCapacity_citizenSS α β φ τ =
      KC * commitment_powProd (1 / (φ - 1)) (e / (φ - 1) + 1 / (1 - α)) τ :=
    fun τ hτ => stateCapacity_citizen_eq hα hα1 hβ hφ hτ.1 hτ.2
  have hpe := commitment_peak_mem ha1 hb1
  have hpc := commitment_peak_mem ha2 hb2
  rw [pe] at hpe
  rw [pc] at hpc
  have hτe : (1 - α) ∈ Icc (0 : ℝ) 1 := ⟨hpe.1.le, hpe.2.le⟩
  have hτc : (1 - α) / φ ∈ Icc (0 : ℝ) 1 := ⟨hpc.1.le, hpc.2.le⟩
  -- (3) the ordering
  have hord : 0 < (1 - α) / φ ∧ (1 - α) / φ < stateCapacity_tauStar α φ ∧
      stateCapacity_tauStar α φ < 1 - α ∧ 1 - α < 1 := by
    unfold stateCapacity_tauStar
    have hden : 0 < 1 - α + α * φ := by nlinarith
    refine ⟨hpc.1, ?_, ?_, by linarith⟩
    · rw [div_lt_div_iff₀ hφ0 hden]
      nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]
    · rw [div_lt_iff₀ hden]; nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]
  refine ⟨fun τ hτ hne => ?_, fun τ hτ hne => ?_, hord, ?_, ?_⟩
  · rw [hEr τ hτ, hEr _ hτe]
    apply mul_lt_mul_of_pos_left _ hKE0
    have := commitment_powProd_lt_peak ha1 hb1 hτ (by rw [pe]; exact hne)
    rwa [pe] at this
  · rw [hCr τ hτ, hCr _ hτc]
    apply mul_lt_mul_of_pos_left _ hKC0
    have := commitment_powProd_lt_peak ha2 hb2 hτ (by rw [pc]; exact hne)
    rwa [pc] at this
  · -- existence by compactness
    have hcont : ContinuousOn (fun τ => KE * commitment_powProd (φ / (φ - 1)) (e * φ / (φ - 1)) τ
        + KC * commitment_powProd (1 / (φ - 1)) (e / (φ - 1) + 1 / (1 - α)) τ) (Icc 0 1) :=
      ((commitment_powProd_continuousOn ha1 hb1).const_smul KE).add
        ((commitment_powProd_continuousOn ha2 hb2).const_smul KC)
    obtain ⟨τm, hτm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
    refine ⟨τm, hτm, fun τ hτ => ?_⟩
    have := hmax hτ
    simp only [mem_ofPred_eq] at this ⊢
    rw [hEr τ hτ, hCr τ hτ, hEr τm hτm, hCr τm hτm]
    exact this
  · intro τ hτ hmax
    -- the sum in power-product form
    set S := fun t => KE * commitment_powProd (φ / (φ - 1)) (e * φ / (φ - 1)) t +
      KC * commitment_powProd (1 / (φ - 1)) (e / (φ - 1) + 1 / (1 - α)) t with hS
    have hmaxS : ∀ t ∈ Icc (0 : ℝ) 1, S t ≤ S τ := by
      intro t ht
      have := hmax ht
      simp only [mem_ofPred_eq] at this
      rw [hEr t ht, hCr t ht, hEr τ hτ, hCr τ hτ] at this
      exact this
    -- the endpoints are not maximisers: `S` vanishes there and is positive inside
    have hSpos : 0 < S ((1 - α) / φ) := by
      have h1 := commitment_powProd_pos (a := φ / (φ - 1)) (b := e * φ / (φ - 1)) hpc.1 hpc.2
      have h2 := commitment_powProd_pos (a := 1 / (φ - 1)) (b := e / (φ - 1) + 1 / (1 - α))
        hpc.1 hpc.2
      simp only [hS]; positivity
    have hS0 : S 0 = 0 := by
      simp only [hS]; rw [commitment_powProd_zero ha1, commitment_powProd_zero ha2]; ring
    have hS1 : S 1 = 0 := by
      simp only [hS]; rw [commitment_powProd_one hb1, commitment_powProd_one hb2]; ring
    have hτ0 : τ ≠ 0 := by
      rintro rfl; have := hmaxS _ hτc; linarith
    have hτ1 : τ ≠ 1 := by
      rintro rfl; have := hmaxS _ hτc; linarith
    have hin0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    have hin1 : τ < 1 := lt_of_le_of_ne hτ.2 hτ1
    -- interior maximiser: zero derivative
    have hloc : IsLocalMax S τ := by
      apply Filter.mem_of_superset (Icc_mem_nhds hin0 hin1)
      intro t ht; exact hmaxS t ht
    have hd := stateCapacity_sum_hasDerivAt (K1 := KE) (K2 := KC) (a1 := φ / (φ - 1))
      (b1 := e * φ / (φ - 1)) (a2 := 1 / (φ - 1)) (b2 := e / (φ - 1) + 1 / (1 - α)) hin0 hin1
    have hzero := hloc.hasDerivAt_eq_zero hd
    have hp1 : 0 < τ ^ (φ / (φ - 1) - 1) * (1 - τ) ^ (e * φ / (φ - 1) - 1) := by
      have : 0 < 1 - τ := by linarith
      positivity
    have hp2 : 0 < τ ^ (1 / (φ - 1) - 1) * (1 - τ) ^ (e / (φ - 1) + 1 / (1 - α) - 1) := by
      have : 0 < 1 - τ := by linarith
      positivity
    -- signs of the two linear factors relative to the peaks
    rw [← he] at pe pc
    have lin1p := commitment_lin_pos_iff (t := τ) ha1 hb1
    have lin1n := commitment_lin_neg_iff (t := τ) ha1 hb1
    have lin2p := commitment_lin_pos_iff (t := τ) ha2 hb2
    have lin2n := commitment_lin_neg_iff (t := τ) ha2 hb2
    rw [pe] at lin1p lin1n
    rw [pc] at lin2p lin2n
    set D1 := φ / (φ - 1) * (1 - τ) - e * φ / (φ - 1) * τ
    set D2 := 1 / (φ - 1) * (1 - τ) - (e / (φ - 1) + 1 / (1 - α)) * τ
    have hsum : KE * (τ ^ (φ / (φ - 1) - 1) * (1 - τ) ^ (e * φ / (φ - 1) - 1) * D1) +
        KC * (τ ^ (1 / (φ - 1) - 1) * (1 - τ) ^ (e / (φ - 1) + 1 / (1 - α) - 1) * D2) = 0 :=
      hzero
    constructor
    · by_contra hle
      push Not at hle
      have hA : 0 < D1 := lin1p.2 (hle.trans_lt (hord.2.1.trans hord.2.2.1))
      have hB2 : 0 ≤ D2 := by
        by_contra h; push Not at h
        exact absurd (lin2n.1 h) (not_lt.2 hle)
      have := mul_pos hKE0 (mul_pos hp1 hA)
      have := mul_nonneg hKC0.le (mul_nonneg hp2.le hB2)
      linarith
    · by_contra hle
      push Not at hle
      have hC : D2 < 0 := lin2n.2 (lt_of_lt_of_le (hord.2.1.trans hord.2.2.1) hle)
      have hA' : D1 ≤ 0 := by
        by_contra h; push Not at h
        exact absurd (lin1p.1 h) (not_lt.2 hle)
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hKE0.le hp1.le) hA'
      have := mul_neg_of_pos_of_neg (mul_pos hKC0 hp2) hC
      nlinarith

/-- Acemoglu, Exercise 22.36(3), MS p. 1021: the ordering of Proposition 22.25. -/
theorem exercise_22_36_3 (hα : 0 < α) (hα1 : α < 1) (hφ : 1 < φ) :
    0 < (1 - α) / φ ∧ (1 - α) / φ < stateCapacity_tauStar α φ ∧
      stateCapacity_tauStar α φ < 1 - α ∧ 1 - α < 1 := by
  have hα' : 0 < 1 - α := by linarith
  have hφ0 : 0 < φ := by linarith
  unfold stateCapacity_tauStar
  have hden : 0 < 1 - α + α * φ := by nlinarith
  refine ⟨by positivity, ?_, ?_, by linarith⟩
  · rw [div_lt_div_iff₀ hφ0 hden]
    nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]
  · rw [div_lt_iff₀ hden]; nlinarith [mul_pos hα' (mul_pos hα (by linarith : (0:ℝ) < φ - 1))]

end WeakStrong

end Acemoglu.PoliticalEconomy

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The median voter decides the tax: Proposition 22.23 and Exercise 22.35(4) via §22.6

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 22.23 (MS p. 999) and Exercise
22.35(4) (MS p. 1020), connected to the median voter theorems of §22.6 (Theorems 22.2, 22.4,
22.5, 22.6). In both models the continuation value does not depend on the tax being voted on,
so in a Markov perfect equilibrium each period's vote is a static majority vote over the tax
with the indirect preferences of the period; the equilibrium tax is the Condorcet winner, which
is also the unique Downsian (two-party) equilibrium platform. The electorate is a finite odd
set of voters `H` (the library's MVT is for finite electorates); policies are taxes in
`[0, 1]` (the subtype `Icc 0 1`).

* Proposition 22.23 (yeoman entrepreneurs, voters ordered by `−A_i`): single crossing
  (Proposition 22.22) gives Theorems 22.5–22.6. With each voter's most preferred tax unique
  (needed by Theorem 22.5; Exercise 22.33(1) shows `Ṽ` need not be quasi-concave), the most
  preferred tax `τ^m` of the voter with the median productivity is the unique Condorcet winner
  and the unique Downsian equilibrium platform, `τ^m < 1`, `τ^m = 0` iff `A^m ≥ Ā`:
  `proposition_22_23_medianVoter`. With Cobb–Douglas technology every voter's most preferred
  tax is unique (`medianVoterLink_cd_unique`), so the result holds without that hypothesis:
  `proposition_22_23_medianVoter_cd`.
* Exercise 22.35(4) (Alesina–Rodrik, voters ordered by capital share `θ_i`): strict concavity
  gives a unique most preferred tax, single-peaked preferences
  (`medianVoterLink_singlePeaked_of_strictConcave`), a positive most preferred tax
  (`medianVoterLink_J_exists_max`), and Theorems 22.2 and 22.4: the most preferred tax of the
  voter with the median capital share is the unique Condorcet winner and the unique Downsian
  equilibrium platform: `exercise_22_35_4_medianVoter`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Kreps.ChoicePreferenceUtility MWG.SocialChoice

section Helpers

/-- On a convex set, if `b` maximises a strictly concave `u` and `x ≠ b`, then `u` is strictly
larger than `u x` at every point `a x + (1 − a) b` with `0 ≤ a < 1`. -/
theorem medianVoterLink_strictConcave_between {s : Set ℝ} {u : ℝ → ℝ} {x b a : ℝ}
    (hu : StrictConcaveOn ℝ s u) (hx : x ∈ s) (hb : b ∈ s) (hxb : x ≠ b)
    (hmax : ∀ t ∈ s, u t ≤ u b) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    u x < u (a * x + (1 - a) * b) := by
  rcases eq_or_lt_of_le ha0 with h | h
  · subst h
    have hmid := hu.2 hx hb hxb (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hm := hmax _ (hu.1 hx hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
    simp only [smul_eq_mul] at hmid hm
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    linarith
  · have hc := hu.2 hx hb hxb h (by linarith : 0 < 1 - a) (by ring)
    simp only [smul_eq_mul] at hc
    have := hmax x hx
    nlinarith

/-- A strictly concave function on `[0, 1]` with maximiser `b` gives single-peaked preferences
(Definition 22.2) over taxes in `[0, 1]` with bliss point `b`. -/
theorem medianVoterLink_singlePeaked_of_strictConcave {u : ℝ → ℝ}
    (hu : StrictConcaveOn ℝ (Icc 0 1) u) (b : Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ u b) :
    socialChoice_SinglePeaked (fun p : Icc (0 : ℝ) 1 => u p) b := by
  intro p'' p' h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (p'' : ℝ) < p' := h1
    have h2' : (p' : ℝ) ≤ b := h2
    have hd : 0 < (b : ℝ) - p'' := by linarith
    have := medianVoterLink_strictConcave_between hu p''.2 b.2 (by linarith) hmax
      (a := ((b : ℝ) - p') / ((b : ℝ) - p'')) (div_nonneg (by linarith) hd.le)
      ((div_lt_one hd).2 (by linarith))
    have e : ((b : ℝ) - p') / ((b : ℝ) - p'') * p'' + (1 - ((b : ℝ) - p') / ((b : ℝ) - p'')) * b
        = p' := by field_simp; ring
    rw [e] at this; exact this
  · have h1' : (b : ℝ) ≤ p' := h1
    have h2' : (p' : ℝ) < p'' := h2
    have hd : 0 < (p'' : ℝ) - b := by linarith
    have := medianVoterLink_strictConcave_between hu p''.2 b.2 (by linarith) hmax
      (a := ((p' : ℝ) - b) / ((p'' : ℝ) - b)) (div_nonneg (by linarith) hd.le)
      ((div_lt_one hd).2 (by linarith))
    have e : ((p' : ℝ) - b) / ((p'' : ℝ) - b) * p'' + (1 - ((p' : ℝ) - b) / ((p'' : ℝ) - b)) * b
        = p' := by field_simp; ring
    rw [e] at this; exact this

/-- A Condorcet winner is unique. -/
theorem medianVoterLink_condorcet_unique {H P V : Type*} [Fintype H] [LinearOrder V]
    {U : H → P → V} {p q : P} (hp : definition_22_1 U p) (hq : definition_22_1 U q) : q = p := by
  by_contra hne
  exact socialChoice_beats_asymm (hp q hne) (hq p (Ne.symm hne))

/-- A median agent for `A` is a median agent for `−A`. -/
theorem medianVoterLink_median_neg {H : Type*} [Fintype H] {A : H → ℝ} {m : H} :
    IsMedianAgent (fun i => -A i) m ↔ IsMedianAgent A m := by
  simp only [IsMedianAgent, neg_le_neg_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- If `b` is antitone in `θ`, a median agent for `θ` is a median agent for `b`. -/
theorem medianVoterLink_median_antitone {H X : Type*} [Fintype H] [LinearOrder X] {θ : H → ℝ}
    {b : H → X} (hanti : ∀ i j, θ i ≤ θ j → b j ≤ b i) {m : H} (hm : IsMedianAgent θ m) :
    IsMedianAgent b m := by
  obtain ⟨h1, h2⟩ := hm
  refine ⟨le_trans h2 ?_, le_trans h1 ?_⟩
  · exact Nat.mul_le_mul_left 2 (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hanti i m hi))
  · exact Nat.mul_le_mul_left 2 (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hanti m i hi))

end Helpers

section Proposition23

variable {H : Type*} [Fintype H] {β : ℝ} {f kh : ℝ → ℝ}

/-- Acemoglu, Proposition 22.23, MS p. 999, with Theorems 22.5–22.6 (MS pp. 988–989): with an
odd number of voters with productivities `A_i ≥ 0`, each with a unique most preferred tax
`bliss i ∈ [0, 1]` of the indirect utility (22.54), the most preferred tax `τ^m` of a voter `m`
with the median productivity is the Condorcet winner, the only Condorcet winner, and the only
Downsian equilibrium platform (both parties propose `τ^m`); moreover `τ^m < 1`, `τ^m = 0` if
`A^m ≥ Ā`, and `τ^m > 0` if `A^m < Ā`. Single crossing (Proposition 22.22) holds with voters
ordered by `−A_i`. -/
theorem proposition_22_23_medianVoter (hβ : 0 < β) (hR : medianVoter_Regular β f kh)
    {Abar : ℝ} (hAbar : 0 < Abar) (A : H → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hodd : Odd (Fintype.card H)) (bliss : H → Icc (0 : ℝ) 1)
    (hbliss : ∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
      medianVoter_Vt β f kh Abar (A i) q < medianVoter_Vt β f kh Abar (A i) (bliss i))
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ m, IsMedianAgent A m ∧
      definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p)
        (bliss m) ∧
      (∀ q, definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p) q →
        q = bliss m) ∧
      (∀ pA pB, downs_IsNash (downs_winProb
          (fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p)) Q pA pB ↔
        pA = bliss m ∧ pB = bliss m) ∧
      (bliss m : ℝ) < 1 ∧ (Abar ≤ A m → (bliss m : ℝ) = 0) ∧ (A m < Abar → 0 < (bliss m : ℝ)) := by
  set U := fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p with hU
  have hfpos := medianVoter_fpos hR
  have hf0 : 0 ≤ f 0 := le_of_eq hR.2.2.2.2.1.symm
  have hSC : definition_22_3 U (fun i => -A i) := by
    intro p p' i i' hcase hpref
    have := proposition_22_22 hβ hR.1 hfpos hf0 Abar p p.2 p' p'.2 (-A i) (-A i')
      (by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩)
      (by simpa [hU] using hpref)
    simpa [hU] using this
  have hsame : ∀ i j, (fun i => -A i) i = (fun i => -A i) j → ∀ p q, U i p < U i q →
      U j p < U j q := by
    intro i j hij p q h
    have : A i = A j := by simpa using hij
    simpa [hU, this] using h
  obtain ⟨m, hm, hw⟩ := theorem_22_5 hbliss hsame hSC hodd
  have hcw := hw m hm
  obtain ⟨h40, hA4⟩ := equation_22_40 hcw
  have hmaxb : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      medianVoter_Vt β f kh Abar (A i) t ≤ medianVoter_Vt β f kh Abar (A i) (bliss i) := by
    intro i t ht
    by_cases h : (⟨t, ht⟩ : Icc (0 : ℝ) 1) = bliss i
    · rw [← h]
    · exact (hbliss i ⟨t, ht⟩ h).le
  obtain ⟨p1, p2, p3, -⟩ := proposition_22_23 hβ hR hAbar
  refine ⟨m, medianVoterLink_median_neg.1 hm, hcw,
    fun q hq => medianVoterLink_condorcet_unique hcw hq, downs_nash_iff hQ h40 hA4, ?_, ?_, ?_⟩
  · obtain ⟨τm, hτm, hτmax⟩ := p1 (A m) (hA m)
    by_contra hge
    have hne : (⟨τm, Ico_subset_Icc_self hτm⟩ : Icc (0 : ℝ) 1) ≠ bliss m := by
      intro e
      have : (bliss m : ℝ) = τm := by rw [← e]
      linarith [hτm.2]
    have := hbliss m _ hne
    have := hτmax _ (bliss m).2
    simp only at *
    linarith
  · intro hle
    by_contra hne
    have hpos : 0 < (bliss m : ℝ) := lt_of_le_of_ne (bliss m).2.1 (Ne.symm hne)
    have := p2 (A m) (lt_of_lt_of_le hAbar hle) hle (bliss m) ⟨hpos, (bliss m).2.2⟩
    have := hmaxb m 0 ⟨le_rfl, zero_le_one⟩
    linarith
  · intro hlt
    exact p3 (A m) (hA m) hlt (bliss m) (bliss m).2 (hmaxb m)

end Proposition23

section Exercise35

variable {α A β : ℝ}

theorem medianVoterLink_J_continuousOn (hα : 0 < α) (hα1 : α < 1) (hβ1 : β < 1) (hA : 0 < A)
    {θ : ℝ} (hθ : 0 < θ) : ContinuousOn (redistribution_J α A β θ) (Icc 0 1) := by
  have hβ' : 0 < 1 - β := by linarith
  have hp : Continuous (fun t : ℝ => t ^ α) := Real.continuous_rpow_const hα.le
  have hRc : Continuous (redistribution_R α A) := by
    unfold redistribution_R; fun_prop
  have hωc : Continuous (redistribution_ω α A) := by
    unfold redistribution_ω; fun_prop
  have hRpos := fun t (ht : t ∈ Icc (0 : ℝ) 1) => redistribution_R_pos hα1 hA ht
  have hω0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ redistribution_ω α A t := fun t ht => by
    unfold redistribution_ω; have := Real.rpow_nonneg ht.1 α; positivity
  unfold redistribution_J
  apply ContinuousOn.add
  · apply ContinuousOn.log ((continuousOn_const.mul hRc.continuousOn).add
      (hωc.div_const _).continuousOn)
    intro t ht
    have := hRpos t ht
    have := hω0 t ht
    have : 0 < θ * redistribution_R α A t + redistribution_ω α A t / (1 - β) := by positivity
    exact this.ne'
  · exact continuousOn_const.mul (hRc.continuousOn.log fun t ht => (hRpos t ht).ne')

/-- For capital share `θ > 0`, `J_θ` has a maximiser on `[0, 1]`, and every maximiser is
positive: a small tax raises the return `R` above `R(0) = 1` (as `(1 − α)Aτ^α > τ` for small
`τ`) and the wage `ω` above `ω(0) = 0`. -/
theorem medianVoterLink_J_exists_max (hα : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hA : 0 < A) {θ : ℝ} (hθ : 0 < θ) :
    (∃ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      redistribution_J α A β θ t ≤ redistribution_J α A β θ τ) ∧
    ∃ t0 ∈ Ioc (0 : ℝ) 1, redistribution_J α A β θ 0 < redistribution_J α A β θ t0 := by
  have hβ' : 0 < 1 - β := by linarith
  have hα' : 0 < 1 - α := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (medianVoterLink_J_continuousOn hα hα1 hβ1 hA hθ)
    exact ⟨τ, hτ, fun t ht => hmax ht⟩
  set c := (1 - α) * A / 2 with hc
  have hc0 : 0 < c := by positivity
  set t0 := min 1 (c ^ (1 - α)⁻¹) with ht0
  have ht0pos : 0 < t0 := lt_min one_pos (Real.rpow_pos_of_pos hc0 _)
  have ht01 : t0 ≤ 1 := min_le_left _ _
  have hpow : t0 ^ (1 - α) ≤ c := by
    calc t0 ^ (1 - α) ≤ (c ^ (1 - α)⁻¹) ^ (1 - α) :=
          Real.rpow_le_rpow ht0pos.le (min_le_right _ _) hα'.le
      _ = c := Real.rpow_inv_rpow hc0.le hα'.ne'
  have hsplit : t0 = t0 ^ α * t0 ^ (1 - α) := by
    rw [← Real.rpow_add ht0pos]; simp
  have hta : 0 < t0 ^ α := Real.rpow_pos_of_pos ht0pos α
  have hR1 : 1 < redistribution_R α A t0 := by
    unfold redistribution_R
    have : t0 ^ α * t0 ^ (1 - α) ≤ t0 ^ α * c := mul_le_mul_of_nonneg_left hpow hta.le
    have : t0 ^ α * c < t0 ^ α * ((1 - α) * A) := mul_lt_mul_of_pos_left (by linarith) hta
    nlinarith
  have hω : 0 < redistribution_ω α A t0 := by unfold redistribution_ω; positivity
  have hR0 : redistribution_R α A 0 = 1 := by
    simp [redistribution_R, Real.zero_rpow hα.ne']
  have hω0 : redistribution_ω α A 0 = 0 := by simp [redistribution_ω, Real.zero_rpow hα.ne']
  refine ⟨t0, ⟨ht0pos, ht01⟩, ?_⟩
  unfold redistribution_J
  rw [hR0, hω0]
  simp only [mul_one, zero_div, add_zero, Real.log_one, mul_zero]
  have h1 : θ < θ * redistribution_R α A t0 + redistribution_ω α A t0 / (1 - β) := by
    have : θ < θ * redistribution_R α A t0 := by nlinarith
    have : 0 < redistribution_ω α A t0 / (1 - β) := by positivity
    linarith
  have h2 := Real.log_lt_log hθ h1
  have h3 : 0 ≤ β / (1 - β) * Real.log (redistribution_R α A t0) :=
    mul_nonneg (by positivity) (Real.log_nonneg hR1.le)
  linarith

/-- Acemoglu, Exercise 22.35(4), MS p. 1020, with Theorems 22.2 and 22.4 (MS pp. 983, 986):
with an odd number of voters with capital shares `θ_i > 0`, every voter has a unique most
preferred constant tax `bliss i ∈ (0, 1]` (strict concavity of `J_θ`), preferences over the tax
are single peaked, and the most preferred tax of a voter `m` with the median capital share is
the Condorcet winner, the only Condorcet winner, and the only Downsian equilibrium platform. -/
theorem exercise_22_35_4_medianVoter {H : Type*} [Fintype H] (hα : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (θ : H → ℝ) (hθ : ∀ i, 0 < θ i)
    (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ bliss : H → Icc (0 : ℝ) 1,
      (∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
        redistribution_J α A β (θ i) q < redistribution_J α A β (θ i) (bliss i)) ∧
      (∀ i, 0 < (bliss i : ℝ)) ∧
      (∀ i, socialChoice_SinglePeaked (fun p : Icc (0 : ℝ) 1 => redistribution_J α A β (θ i) p)
        (bliss i)) ∧
      ∃ m, IsMedianAgent θ m ∧
        definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => redistribution_J α A β (θ i) p)
          (bliss m) ∧
        (∀ q, definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => redistribution_J α A β (θ i) p) q →
          q = bliss m) ∧
        (∀ pA pB, downs_IsNash (downs_winProb
            (fun i (p : Icc (0 : ℝ) 1) => redistribution_J α A β (θ i) p)) Q pA pB ↔
          pA = bliss m ∧ pB = bliss m) := by
  obtain ⟨hconc, hmono, -, -⟩ := exercise_22_35_4 hα hα1 hβ0 hβ1 hA
  have hex : ∀ i, ∃ b : Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      redistribution_J α A β (θ i) t ≤ redistribution_J α A β (θ i) b := fun i => by
    obtain ⟨⟨τ, hτ, hmax⟩, -⟩ := medianVoterLink_J_exists_max hα hα1 hβ0 hβ1 hA (hθ i)
    exact ⟨⟨τ, hτ⟩, hmax⟩
  choose bliss hbmax using hex
  have huniq : ∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
      redistribution_J α A β (θ i) q < redistribution_J α A β (θ i) (bliss i) := by
    intro i q hq
    have hq' : (q : ℝ) ≠ bliss i := fun e => hq (Subtype.ext e)
    have := medianVoterLink_strictConcave_between (hconc (θ i) (hθ i)) q.2 (bliss i).2 hq'
      (hbmax i) le_rfl one_pos
    simpa using this
  have hpos : ∀ i, 0 < (bliss i : ℝ) := by
    intro i
    obtain ⟨-, t0, ht0, hlt⟩ := medianVoterLink_J_exists_max hα hα1 hβ0 hβ1 hA (hθ i)
    by_contra hle
    have h0 : (bliss i : ℝ) = 0 := le_antisymm (not_lt.1 hle) (bliss i).2.1
    have := hbmax i t0 ⟨ht0.1.le, ht0.2⟩
    rw [h0] at this
    linarith
  have hSP : ∀ i, socialChoice_SinglePeaked
      (fun p : Icc (0 : ℝ) 1 => redistribution_J α A β (θ i) p) (bliss i) :=
    fun i => medianVoterLink_singlePeaked_of_strictConcave (hconc (θ i) (hθ i)) _ (hbmax i)
  have hanti : ∀ i j, θ i ≤ θ j → bliss j ≤ bliss i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with e | e
    · have : bliss j = bliss i := by
        by_contra hne
        have := huniq i (bliss j) hne
        have := hbmax j (bliss i) (bliss i).2
        rw [← e] at this
        linarith
      rw [this]
    · exact hmono (θ i) (θ j) (bliss i) (bliss j) (hθ i).le e ⟨hpos i, (bliss i).2.2⟩
        ⟨hpos j, (bliss j).2.2⟩ (hbmax i) (hbmax j)
  obtain ⟨pm, hcw, -, hall, -⟩ := theorem_22_2 hSP hodd
  have hne : Nonempty H := Fintype.card_pos_iff.1 hodd.pos
  obtain ⟨m, hm⟩ := median_exists θ
  have hbm : bliss m = pm := hall m (medianVoterLink_median_antitone hanti hm)
  rw [← hbm] at hcw
  obtain ⟨h40, hA4⟩ := equation_22_40 hcw
  exact ⟨bliss, huniq, hpos, hSP, m, hm, hcw,
    fun q hq => medianVoterLink_condorcet_unique hcw hq, downs_nash_iff hQ h40 hA4⟩

end Exercise35

section CobbDouglasUnique

/-- The peak of `χ(s) = s^e (Ā − D s)` on `[0, 1]`: `s₀ = 1` if `(1 + e) D ≤ e Ā`, else
`s₀ = e Ā/((1 + e) D)` (the root of `χ'`). -/
noncomputable def medianVoterLink_peak (e Abar D : ℝ) : ℝ :=
  if (1 + e) * D ≤ e * Abar then 1 else e * Abar / ((1 + e) * D)

/-- `χ(s) = s^e (Ā − D s)` (`e > 0`, `Ā > 0`) has the unique maximiser `s₀ ∈ (0, 1]` on
`[0, 1]`: `χ' = (s^e/s)(eĀ − (1 + e)D s)` is positive below `s₀` and negative above. -/
theorem medianVoterLink_chi_unique {e Abar D : ℝ} (he : 0 < e) (hAbar : 0 < Abar) :
    0 < medianVoterLink_peak e Abar D ∧ medianVoterLink_peak e Abar D ≤ 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ medianVoterLink_peak e Abar D →
        s ^ e * (Abar - D * s) <
          medianVoterLink_peak e Abar D ^ e * (Abar - D * medianVoterLink_peak e Abar D) := by
  set s0 := medianVoterLink_peak e Abar D with hs0
  have heA : 0 < e * Abar := mul_pos he hAbar
  -- position of `s₀` and sign of `eĀ − (1 + e)Ds`
  have hpos : 0 < s0 ∧ s0 ≤ 1 ∧ (∀ s, 0 < s → s < s0 → 0 < e * Abar - (1 + e) * D * s) ∧
      ∀ s, s0 < s → s < 1 → e * Abar - (1 + e) * D * s < 0 := by
    rw [hs0]; unfold medianVoterLink_peak
    split_ifs with h
    · refine ⟨one_pos, le_rfl, fun s hs hs1 => ?_, fun s hs hs1 => absurd hs1 (not_lt.2 hs.le)⟩
      rcases le_or_gt D 0 with hD | hD
      · have : (1 + e) * D * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hD) hs.le
        linarith
      · have : (1 + e) * D * s < (1 + e) * D * 1 :=
          mul_lt_mul_of_pos_left hs1 (by positivity)
        linarith
    · push Not at h
      have hD : 0 < (1 + e) * D := lt_trans heA h
      refine ⟨div_pos heA hD, (div_le_one hD).2 h.le, fun s hs hs1 => ?_, fun s hs hs1 => ?_⟩
      · rw [lt_div_iff₀ hD] at hs1; nlinarith
      · rw [div_lt_iff₀ hD] at hs; nlinarith
  obtain ⟨h0, h1, hup, hdown⟩ := hpos
  set χ := fun s : ℝ => s ^ e * (Abar - D * s) with hχ
  have hcont : ContinuousOn χ (Icc 0 1) :=
    ((Real.continuous_rpow_const he.le).mul (by fun_prop)).continuousOn
  have hder : ∀ s, 0 < s → HasDerivAt χ (s ^ e / s * (e * Abar - (1 + e) * D * s)) s := by
    intro s hs
    have h1 := Real.hasDerivAt_rpow_const (p := e) (Or.inl hs.ne')
    have h2 := ((hasDerivAt_id s).const_mul D).const_sub Abar
    have h3 : HasDerivAt (fun x => x ^ e * (Abar - D * id x)) _ s := h1.mul h2
    rw [Real.rpow_sub_one hs.ne'] at h3
    simp only [id] at h3
    convert h3 using 1
    field_simp
    ring
  have hmono : StrictMonoOn χ (Icc 0 s0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 s0) (hcont.mono (Icc_subset_Icc
      le_rfl h1)) (fun s hs => by rw [interior_Icc] at hs; exact (hder s hs.1).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have := hup s hs.1 hs.2
    have : 0 < s ^ e / s := div_pos (Real.rpow_pos_of_pos hs.1 e) hs.1
    positivity
  have hanti : StrictAntiOn χ (Icc s0 1) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s0 1) (hcont.mono (Icc_subset_Icc
      h0.le le_rfl)) (fun s hs => by
        rw [interior_Icc] at hs; exact (hder s (lt_trans h0 hs.1)).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have := hdown s hs.1 hs.2
    have : 0 < s ^ e / s := div_pos (Real.rpow_pos_of_pos (lt_trans h0 hs.1) e) (lt_trans h0 hs.1)
    nlinarith
  refine ⟨h0, h1, fun s hs hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hs.1, hlt.le⟩ ⟨h0.le, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, h1⟩ ⟨hgt.le, hs.2⟩ hgt

variable {α β : ℝ}

/-- The Cobb–Douglas indirect utility (22.54) in closed form: with `x = αβ(1 − τ)` and
`e = α/(1 − α)`, `Ṽ(τ) = β x^e (Ā − (Ā − (1 − α)A)(1 − τ))`. -/
theorem medianVoterLink_cd_Vt (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (Abar A : ℝ) {τ : ℝ}
    (hτ : τ ≤ 1) :
    medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar A τ =
      β * (β * α) ^ (α / (1 - α)) * ((1 - τ) ^ (α / (1 - α)) *
        (Abar - (Abar - A * (1 - α)) * (1 - τ))) := by
  have hα' : 0 < 1 - α := by linarith
  have hx : 0 ≤ β * (1 - τ) * α := by have : 0 ≤ 1 - τ := by linarith
                                      positivity
  have hfk : medianVoter_cdK α β τ ^ α = (β * (1 - τ) * α) ^ (α / (1 - α)) := by
    unfold medianVoter_cdK
    rw [← Real.rpow_mul hx]; congr 1; field_simp
  have hk : medianVoter_cdK α β τ =
      (β * (1 - τ) * α) * (β * (1 - τ) * α) ^ (α / (1 - α)) := by
    unfold medianVoter_cdK
    rw [show 1 / (1 - α) = 1 + α / (1 - α) by field_simp; ring,
      Real.rpow_add' hx (by have : 0 < α / (1 - α) := by positivity
                            linarith), Real.rpow_one]
  have hsplit : (β * (1 - τ) * α) ^ (α / (1 - α)) =
      (β * α) ^ (α / (1 - α)) * (1 - τ) ^ (α / (1 - α)) := by
    rw [show β * (1 - τ) * α = (β * α) * (1 - τ) by ring,
      Real.mul_rpow (by positivity) (by linarith)]
  unfold medianVoter_Vt medianVoter_g medianVoter_obj
  simp only
  rw [hfk, hk, hsplit]
  ring

/-- With Cobb–Douglas technology `f(k) = k^α`, every voter (`A ≥ 0`, `Ā > 0`) has a unique most
preferred tax `τ* = 1 − s₀` with `s₀ = medianVoterLink_peak (α/(1 − α)) Ā (Ā − (1 − α)A)`. -/
theorem medianVoterLink_cd_unique (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) {Abar : ℝ}
    (hAbar : 0 < Abar) (A : ℝ) :
    1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) ∈ Icc (0 : ℝ) 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        τ ≠ 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) →
        medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar A τ <
          medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar A
            (1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α))) := by
  have hα' : 0 < 1 - α := by linarith
  have he : 0 < α / (1 - α) := by positivity
  obtain ⟨h0, h1, hu⟩ := medianVoterLink_chi_unique (D := Abar - A * (1 - α)) he hAbar
  refine ⟨⟨by linarith, by linarith⟩, fun τ hτ hne => ?_⟩
  rw [medianVoterLink_cd_Vt hα hα1 hβ Abar A hτ.2, medianVoterLink_cd_Vt hα hα1 hβ Abar A
    (by linarith), sub_sub_cancel]
  have hK : 0 < β * (β * α) ^ (α / (1 - α)) := mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _)
  exact mul_lt_mul_of_pos_left (hu (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    (fun e => hne (by linarith))) hK

/-- The Cobb–Douglas most preferred tax in closed form: `τ* = 0` if `A ≥ Ā`, and
`τ* = (1 − α)(Ā − A)/(Ā − (1 − α)A)` if `A < Ā`. -/
theorem medianVoterLink_cd_tax (hα : 0 < α) (hα1 : α < 1) {Abar A : ℝ} (hA : 0 ≤ A) :
    (Abar ≤ A → 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) = 0) ∧
      (A < Abar → 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) =
        (1 - α) * (Abar - A) / (Abar - (1 - α) * A)) := by
  have hα' : 0 < 1 - α := by linarith
  have hcond : (1 + α / (1 - α)) * (Abar - A * (1 - α)) ≤ α / (1 - α) * Abar ↔ Abar ≤ A := by
    rw [show (1 + α / (1 - α)) * (Abar - A * (1 - α)) = (Abar - A * (1 - α)) / (1 - α) by
      field_simp; ring, show α / (1 - α) * Abar = α * Abar / (1 - α) by ring,
      div_le_div_iff_of_pos_right hα']
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  unfold medianVoterLink_peak
  split_ifs with hc
  · exact ⟨fun _ => by ring, fun h => absurd (hcond.1 hc) (not_le.2 h)⟩
  refine ⟨fun h => absurd (hcond.2 h) hc, fun h => ?_⟩
  have hD : 0 < Abar - (1 - α) * A := by nlinarith
  field_simp
  ring

/-- Acemoglu, Proposition 22.23, MS p. 999, Cobb–Douglas case, with Theorems 22.5–22.6: for
`f(k) = k^α`, an odd number of voters with productivities `A_i ≥ 0` and `Ā > 0`, every voter's
most preferred tax is unique (`τ_i = 0` if `A_i ≥ Ā`, else `(1 − α)(Ā − A_i)/(Ā − (1 − α)A_i)`,
`medianVoterLink_cd_tax`), and the most preferred tax of a voter with the median productivity
is the unique Condorcet winner and the unique Downsian equilibrium platform; it is below one,
zero iff `A^m ≥ Ā`. -/
theorem proposition_22_23_medianVoter_cd {H : Type*} [Fintype H] (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {Abar : ℝ} (hAbar : 0 < Abar) (A : H → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ bliss : H → Icc (0 : ℝ) 1,
      (∀ i, (bliss i : ℝ) = 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A i * (1 - α))) ∧
      ∃ m, IsMedianAgent A m ∧
        definition_22_1 (fun i (p : Icc (0 : ℝ) 1) =>
          medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) p) (bliss m) ∧
        (∀ q, definition_22_1 (fun i (p : Icc (0 : ℝ) 1) =>
          medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) p) q →
          q = bliss m) ∧
        (∀ pA pB, downs_IsNash (downs_winProb (fun i (p : Icc (0 : ℝ) 1) =>
            medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) p)) Q pA pB ↔
          pA = bliss m ∧ pB = bliss m) ∧
        (bliss m : ℝ) < 1 ∧ (Abar ≤ A m → (bliss m : ℝ) = 0) ∧
        (A m < Abar → 0 < (bliss m : ℝ)) := by
  set bliss : H → Icc (0 : ℝ) 1 := fun i =>
    ⟨_, (medianVoterLink_cd_unique hα hα1 hβ hAbar (A i)).1⟩ with hb
  have hbliss : ∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
      medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) q <
        medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) (bliss i) :=
    fun i q hq => (medianVoterLink_cd_unique hα hα1 hβ hAbar (A i)).2 q q.2
      (fun e => hq (Subtype.ext e))
  exact ⟨bliss, fun i => rfl, proposition_22_23_medianVoter hβ (medianVoter_cd_regular hα hα1 hβ)
    hAbar A hA hodd bliss hbliss hQ⟩

end CobbDouglasUnique

end Acemoglu.PoliticalEconomy

set_option linter.style.longLine false
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_peak
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G_continuous
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_peak_mem
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G_strictMonoOn
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G_strictAntiOn
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G_lt_min
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdF
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdKhat
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_exp
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdKhat_nonneg
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdF_khat
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdKhat_rpow
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cd_profit_le
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_peak_laffer
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_G_zero
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_laffer_lt
#print axioms Acemoglu.PoliticalEconomy.equation_22_17
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdF_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cd_wage
#print axioms Acemoglu.PoliticalEconomy.equation_22_18
#print axioms Acemoglu.PoliticalEconomy.equation_22_18_foc
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdRevenue
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cdRevenue_eq
#print axioms Acemoglu.PoliticalEconomy.equation_22_2_tauHat
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_mcValue
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_mcValue_eq
#print axioms Acemoglu.PoliticalEconomy.exercise_22_3
#print axioms Acemoglu.PoliticalEconomy.exercise_22_3_everybody
#print axioms Acemoglu.PoliticalEconomy.exercise_22_2_return
#print axioms Acemoglu.PoliticalEconomy.exercise_22_2_linear
#print axioms Acemoglu.PoliticalEconomy.exercise_22_2_growth
#print axioms Acemoglu.PoliticalEconomy.elite_netRev
#print axioms Acemoglu.PoliticalEconomy.elite_netRev_eq
#print axioms Acemoglu.PoliticalEconomy.elite_netRev_max
#print axioms Acemoglu.PoliticalEconomy.elite_netRev_eq'
#print axioms Acemoglu.PoliticalEconomy.elite_output_eq
#print axioms Acemoglu.PoliticalEconomy.elite_netRev_strictAnti
#print axioms Acemoglu.PoliticalEconomy.elite_netRev_pos
#print axioms Acemoglu.PoliticalEconomy.equation_22_21
#print axioms Acemoglu.PoliticalEconomy.elite_IsLabourEqm
#print axioms Acemoglu.PoliticalEconomy.proposition_22_3
#print axioms Acemoglu.PoliticalEconomy.proposition_22_3_no_condition
#print axioms Acemoglu.PoliticalEconomy.equation_22_22_printed_false
#print axioms Acemoglu.PoliticalEconomy.elite_output_nonneg
#print axioms Acemoglu.PoliticalEconomy.elite_selfTax_lt
#print axioms Acemoglu.PoliticalEconomy.elite_payoffRE
#print axioms Acemoglu.PoliticalEconomy.proposition_22_4
#print axioms Acemoglu.PoliticalEconomy.elite_transfers
#print axioms Acemoglu.PoliticalEconomy.exercise_22_4_printed_false
#print axioms Acemoglu.PoliticalEconomy.condition_22_2
#print axioms Acemoglu.PoliticalEconomy.condition_22_2_iff
#print axioms Acemoglu.PoliticalEconomy.elite_payoffFPM
#print axioms Acemoglu.PoliticalEconomy.elite_profit_eqm
#print axioms Acemoglu.PoliticalEconomy.proposition_22_5
#print axioms Acemoglu.PoliticalEconomy.exercise_22_5_3
#print axioms Acemoglu.PoliticalEconomy.elite_payoffCOM
#print axioms Acemoglu.PoliticalEconomy.equation_22_29
#print axioms Acemoglu.PoliticalEconomy.elite_tauCOM
#print axioms Acemoglu.PoliticalEconomy.elite_tauCOM_eq
#print axioms Acemoglu.PoliticalEconomy.elite_kappa_facts
#print axioms Acemoglu.PoliticalEconomy.elite_frac_lt
#print axioms Acemoglu.PoliticalEconomy.elite_tauCOM_statics
#print axioms Acemoglu.PoliticalEconomy.elite_RN_irrelevant
#print axioms Acemoglu.PoliticalEconomy.proposition_22_6
#print axioms Acemoglu.PoliticalEconomy.elite_half_netRev
#print axioms Acemoglu.PoliticalEconomy.elite_half_output
#print axioms Acemoglu.PoliticalEconomy.proposition_22_6_printed_false
#print axioms Acemoglu.PoliticalEconomy.proposition_22_6_printed_false_cap
#print axioms Acemoglu.PoliticalEconomy.oligarchy_U_le
#print axioms Acemoglu.PoliticalEconomy.oligarchy_spe_iff
#print axioms Acemoglu.PoliticalEconomy.oligarchy_unique_spe
#print axioms Acemoglu.PoliticalEconomy.oligarchy_abs_le
#print axioms Acemoglu.PoliticalEconomy.oligarchy_netRev_nonneg
#print axioms Acemoglu.PoliticalEconomy.proposition_22_2_cd
#print axioms Acemoglu.PoliticalEconomy.proposition_22_7_RE
#print axioms Acemoglu.PoliticalEconomy.proposition_22_7_FPM
#print axioms Acemoglu.PoliticalEconomy.proposition_22_7_COM
#print axioms Acemoglu.PoliticalEconomy.oligarchy_const_spe_iff
#print axioms Acemoglu.PoliticalEconomy.oligarchy_trigger
#print axioms Acemoglu.PoliticalEconomy.oligarchy_trigger_path
#print axioms Acemoglu.PoliticalEconomy.oligarchy_trigger_U_on
#print axioms Acemoglu.PoliticalEconomy.oligarchy_trigger_off
#print axioms Acemoglu.PoliticalEconomy.oligarchy_trigger_spe_iff
#print axioms Acemoglu.PoliticalEconomy.oligarchy_holdupR
#print axioms Acemoglu.PoliticalEconomy.oligarchy_holdupC
#print axioms Acemoglu.PoliticalEconomy.oligarchy_holdupR_abs
#print axioms Acemoglu.PoliticalEconomy.proposition_22_8
#print axioms Acemoglu.PoliticalEconomy.equation_22_31_22_32
#print axioms Acemoglu.PoliticalEconomy.oligarchy_laffer_le
#print axioms Acemoglu.PoliticalEconomy.proposition_22_9
#print axioms Acemoglu.PoliticalEconomy.proposition_22_9_improves
#print axioms Acemoglu.PoliticalEconomy.exercise_22_11_worst
#print axioms Acemoglu.PoliticalEconomy.exercise_22_11_stationary
#print axioms Acemoglu.PoliticalEconomy.exercise_22_11_best
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_Neoclassical
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_fp_surj
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_fp_inj
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_cost_pos
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_khat
#print axioms Acemoglu.PoliticalEconomy.equation_22_11
#print axioms Acemoglu.PoliticalEconomy.equation_22_4
#print axioms Acemoglu.PoliticalEconomy.equation_22_10
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_sqrt_neoclassical
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_invest
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_invest_continuousOn
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_invest_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_khat_max
#print axioms Acemoglu.PoliticalEconomy.equation_22_9
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_IsEcoEqm
#print axioms Acemoglu.PoliticalEconomy.proposition_22_1
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_inv_facts
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_inv_continuousAt
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_khat_strictAnti
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_khat_continuousAt
#print axioms Acemoglu.PoliticalEconomy.equation_22_12
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_khat_tendsto
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_wage
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_wage_pos
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_wage_strictMono
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_f_pos
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_revenue
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_revenue_continuousAt
#print axioms Acemoglu.PoliticalEconomy.exercise_22_1
#print axioms Acemoglu.PoliticalEconomy.equation_22_16
#print axioms Acemoglu.PoliticalEconomy.proposition_22_2
#print axioms Acemoglu.PoliticalEconomy.proposition_22_2_spe
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_not_pareto
#print axioms Acemoglu.PoliticalEconomy.taxGrowth_not_pareto_seq
#print axioms Acemoglu.PoliticalEconomy.elite_replacementJ
#print axioms Acemoglu.PoliticalEconomy.elite_eta_antitone
#print axioms Acemoglu.PoliticalEconomy.elite_replacement_foc
#print axioms Acemoglu.PoliticalEconomy.elite_laffer_deriv_zero
#print axioms Acemoglu.PoliticalEconomy.elite_replacement_ge
#print axioms Acemoglu.PoliticalEconomy.elite_replacement_gt
#print axioms Acemoglu.PoliticalEconomy.exercise_22_7_mpe
#print axioms Acemoglu.PoliticalEconomy.elite_VE
#print axioms Acemoglu.PoliticalEconomy.exercise_22_7_gap
#print axioms Acemoglu.PoliticalEconomy.exercise_22_7_statics
#print axioms Acemoglu.PoliticalEconomy.exercise_22_8_le
#print axioms Acemoglu.PoliticalEconomy.exercise_22_8_lt
#print axioms Acemoglu.PoliticalEconomy.exercise_22_8_noBlock
#print axioms Acemoglu.PoliticalEconomy.elite_tech_value
#print axioms Acemoglu.PoliticalEconomy.equation_22_33
#print axioms Acemoglu.PoliticalEconomy.elite_tech_dA
#print axioms Acemoglu.PoliticalEconomy.elite_tech_dA_printed_false
#print axioms Acemoglu.PoliticalEconomy.proposition_22_10
#print axioms Acemoglu.PoliticalEconomy.proposition_22_11
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_continuousOn
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_pos
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_zero
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_one
#print axioms Acemoglu.PoliticalEconomy.commitment_peak_mem
#print axioms Acemoglu.PoliticalEconomy.commitment_lin_pos_iff
#print axioms Acemoglu.PoliticalEconomy.commitment_lin_neg_iff
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_strictMonoOn
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_strictAntiOn
#print axioms Acemoglu.PoliticalEconomy.commitment_powProd_lt_peak
#print axioms Acemoglu.PoliticalEconomy.commitment_capped_max
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi
#print axioms Acemoglu.PoliticalEconomy.commitment_kappa
#print axioms Acemoglu.PoliticalEconomy.commitment_kappa_pos
#print axioms Acemoglu.PoliticalEconomy.commitment_peak_lt_one
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi_continuousOn
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi_lin_eq
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi_strictMonoOn
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi_strictAntiOn
#print axioms Acemoglu.PoliticalEconomy.commitment_Pi_lt_peak
#print axioms Acemoglu.PoliticalEconomy.commitment_kappa_peak_zero
#print axioms Acemoglu.PoliticalEconomy.commitment_kappa_peak_gt
#print axioms Acemoglu.PoliticalEconomy.commitment_rpow_tangent_le
#print axioms Acemoglu.PoliticalEconomy.commitment_rpow_tangent_lt
#print axioms Acemoglu.PoliticalEconomy.commitment_rpow_tangent_ge
#print axioms Acemoglu.PoliticalEconomy.commitment_rpow_tangent_gt
#print axioms Acemoglu.PoliticalEconomy.commitment_invest_max
#print axioms Acemoglu.PoliticalEconomy.commitment_invest_max_le
#print axioms Acemoglu.PoliticalEconomy.commitment_linPow_max
#print axioms Acemoglu.PoliticalEconomy.commitment_linPow_max_le
#print axioms Acemoglu.PoliticalEconomy.commitment_capitalLabour
#print axioms Acemoglu.PoliticalEconomy.commitment_eliteCOM
#print axioms Acemoglu.PoliticalEconomy.commitment_kappaBook
#print axioms Acemoglu.PoliticalEconomy.commitment_pCOM
#print axioms Acemoglu.PoliticalEconomy.commitment_qCOM
#print axioms Acemoglu.PoliticalEconomy.commitment_eliteCOM_eq_Pi
#print axioms Acemoglu.PoliticalEconomy.commitment_kappa_eq_book
#print axioms Acemoglu.PoliticalEconomy.commitment_tauCOM
#print axioms Acemoglu.PoliticalEconomy.commitment_qCOM_pos
#print axioms Acemoglu.PoliticalEconomy.commitment_pCOM_nonneg
#print axioms Acemoglu.PoliticalEconomy.proposition_22_12
#print axioms Acemoglu.PoliticalEconomy.proposition_22_12_competition
#print axioms Acemoglu.PoliticalEconomy.commitment_holdup_unique_br
#print axioms Acemoglu.PoliticalEconomy.proposition_22_13
#print axioms Acemoglu.PoliticalEconomy.exercise_22_12
#print axioms Acemoglu.PoliticalEconomy.commitment_tauCOM_indep_Am
#print axioms Acemoglu.PoliticalEconomy.proposition_22_14
#print axioms Acemoglu.PoliticalEconomy.exercise_22_13
#print axioms Acemoglu.PoliticalEconomy.commitment_technology_choice
#print axioms Acemoglu.PoliticalEconomy.proposition_22_14_instance
#print axioms Acemoglu.PoliticalEconomy.commitment_wage_zero
#print axioms Acemoglu.PoliticalEconomy.proposition_22_15
#print axioms Acemoglu.PoliticalEconomy.commitment_eliteFPM
#print axioms Acemoglu.PoliticalEconomy.proposition_22_16
#print axioms Acemoglu.PoliticalEconomy.exercise_22_14
#print axioms Acemoglu.PoliticalEconomy.commitment_VE
#print axioms Acemoglu.PoliticalEconomy.commitment_VE_rec
#print axioms Acemoglu.PoliticalEconomy.commitment_VE_gt_iff
#print axioms Acemoglu.PoliticalEconomy.commitment_VE_strictAnti
#print axioms Acemoglu.PoliticalEconomy.proposition_22_17
#print axioms Acemoglu.PoliticalEconomy.exercise_22_15_1
#print axioms Acemoglu.PoliticalEconomy.exercise_22_15_2
#print axioms Acemoglu.PoliticalEconomy.exercise_22_15_3
#print axioms Acemoglu.PoliticalEconomy.equation_22_35
#print axioms Acemoglu.PoliticalEconomy.persistence_I
#print axioms Acemoglu.PoliticalEconomy.persistence_J
#print axioms Acemoglu.PoliticalEconomy.persistence_S
#print axioms Acemoglu.PoliticalEconomy.persistence_cons
#print axioms Acemoglu.PoliticalEconomy.persistence_next
#print axioms Acemoglu.PoliticalEconomy.persistence_entrepreneurDP
#print axioms Acemoglu.PoliticalEconomy.proposition_22_18
#print axioms Acemoglu.PoliticalEconomy.exercise_22_16
#print axioms Acemoglu.PoliticalEconomy.persistence_slice
#print axioms Acemoglu.PoliticalEconomy.proposition_22_18_policy
#print axioms Acemoglu.PoliticalEconomy.proposition_22_18_instance
#print axioms Acemoglu.PoliticalEconomy.persistence_T
#print axioms Acemoglu.PoliticalEconomy.persistence_eliteDP
#print axioms Acemoglu.PoliticalEconomy.proposition_22_19
#print axioms Acemoglu.PoliticalEconomy.exercise_22_17
#print axioms Acemoglu.PoliticalEconomy.equation_22_38_foc
#print axioms Acemoglu.PoliticalEconomy.equation_22_38_envelope_k
#print axioms Acemoglu.PoliticalEconomy.equation_22_38_envelope_tau
#print axioms Acemoglu.PoliticalEconomy.equation_22_38_euler
#print axioms Acemoglu.PoliticalEconomy.persistence_Uex
#print axioms Acemoglu.PoliticalEconomy.persistence_Wex
#print axioms Acemoglu.PoliticalEconomy.persistence_Uex_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.persistence_Wex_bellman
#print axioms Acemoglu.PoliticalEconomy.equation_22_38_envelope_printed_false
#print axioms Acemoglu.PoliticalEconomy.persistence_K
#print axioms Acemoglu.PoliticalEconomy.exercise_22_18_producers
#print axioms Acemoglu.PoliticalEconomy.persistence_Vlog
#print axioms Acemoglu.PoliticalEconomy.exercise_22_18
#print axioms Acemoglu.PoliticalEconomy.socialChoice_rational_of_represents
#print axioms Acemoglu.PoliticalEconomy.exercise_22_19
#print axioms Acemoglu.PoliticalEconomy.exercise_22_19_finite
#print axioms Acemoglu.PoliticalEconomy.exercise_22_19_printed_false
#print axioms Acemoglu.PoliticalEconomy.arrow_IsSocialOrdering
#print axioms Acemoglu.PoliticalEconomy.arrow_Transitive
#print axioms Acemoglu.PoliticalEconomy.arrow_WeaklyParetian
#print axioms Acemoglu.PoliticalEconomy.arrow_DecisiveBetween
#print axioms Acemoglu.PoliticalEconomy.arrow_DictatorialBetween
#print axioms Acemoglu.PoliticalEconomy.arrow_IsDictatorialSet
#print axioms Acemoglu.PoliticalEconomy.arrow_Dictatorial
#print axioms Acemoglu.PoliticalEconomy.arrow_IIA
#print axioms Acemoglu.PoliticalEconomy.arrow_StronglyDecisiveBetween
#print axioms Acemoglu.PoliticalEconomy.arrow_isSWF_iff
#print axioms Acemoglu.PoliticalEconomy.arrow_weaklyParetian_iff
#print axioms Acemoglu.PoliticalEconomy.arrow_stronglyDecisive_iff
#print axioms Acemoglu.PoliticalEconomy.arrow_IIA_iff
#print axioms Acemoglu.PoliticalEconomy.arrow_isDictatorialSet_singleton_iff
#print axioms Acemoglu.PoliticalEconomy.arrow_dictatorial_iff
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1_step_1
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1_step_2
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1_nonvacuous
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1_printed_false
#print axioms Acemoglu.PoliticalEconomy.arrow_ultrafilterRule
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1_infinite_society
#print axioms Acemoglu.PoliticalEconomy.theorem_22_1_step_1_printed_false
#print axioms Acemoglu.PoliticalEconomy.socialChoice_support
#print axioms Acemoglu.PoliticalEconomy.socialChoice_Beats
#print axioms Acemoglu.PoliticalEconomy.definition_22_1
#print axioms Acemoglu.PoliticalEconomy.socialChoice_beats_asymm
#print axioms Acemoglu.PoliticalEconomy.socialChoice_rel
#print axioms Acemoglu.PoliticalEconomy.socialChoice_rel_strict
#print axioms Acemoglu.PoliticalEconomy.socialChoice_rel_rational
#print axioms Acemoglu.PoliticalEconomy.socialChoice_majorityRel_iff
#print axioms Acemoglu.PoliticalEconomy.socialChoice_SinglePeaked
#print axioms Acemoglu.PoliticalEconomy.socialChoice_SinglePeaked.bliss
#print axioms Acemoglu.PoliticalEconomy.socialChoice_SinglePeaked.isPeak
#print axioms Acemoglu.PoliticalEconomy.socialChoice_SinglePeaked.middle
#print axioms Acemoglu.PoliticalEconomy.definition_22_2_iff_quasiconcave
#print axioms Acemoglu.PoliticalEconomy.definition_22_2_of_strictConcave
#print axioms Acemoglu.PoliticalEconomy.socialChoice_convexPeak
#print axioms Acemoglu.PoliticalEconomy.definition_22_2_not_concave
#print axioms Acemoglu.PoliticalEconomy.theorem_22_2
#print axioms Acemoglu.PoliticalEconomy.theorem_22_2_nonvacuous
#print axioms Acemoglu.PoliticalEconomy.theorem_22_2_proof_printed_false
#print axioms Acemoglu.PoliticalEconomy.exercise_22_23
#print axioms Acemoglu.PoliticalEconomy.exercise_22_23_no_strict_winner
#print axioms Acemoglu.PoliticalEconomy.socialChoice_majorityRule
#print axioms Acemoglu.PoliticalEconomy.socialChoice_majorityRule_cases
#print axioms Acemoglu.PoliticalEconomy.socialChoice_majorityRule_mono
#print axioms Acemoglu.PoliticalEconomy.theorem_22_3_dominant
#print axioms Acemoglu.PoliticalEconomy.theorem_22_3
#print axioms Acemoglu.PoliticalEconomy.socialChoice_condorcetU
#print axioms Acemoglu.PoliticalEconomy.example_22_1
#print axioms Acemoglu.PoliticalEconomy.socialChoice_not_all_singlePeaked
#print axioms Acemoglu.PoliticalEconomy.exercise_22_21
#print axioms Acemoglu.PoliticalEconomy.socialChoice_agendaOutcome
#print axioms Acemoglu.PoliticalEconomy.socialChoice_agendaOutcome_condorcet
#print axioms Acemoglu.PoliticalEconomy.exercise_22_22_2
#print axioms Acemoglu.PoliticalEconomy.socialChoice_example222U
#print axioms Acemoglu.PoliticalEconomy.socialChoice_TwoStageStrategy
#print axioms Acemoglu.PoliticalEconomy.socialChoice_maj3
#print axioms Acemoglu.PoliticalEconomy.socialChoice_twoStageOutcome
#print axioms Acemoglu.PoliticalEconomy.socialChoice_IsTwoStageSPNE
#print axioms Acemoglu.PoliticalEconomy.socialChoice_sincere222
#print axioms Acemoglu.PoliticalEconomy.example_22_2
#print axioms Acemoglu.PoliticalEconomy.socialChoice_spne222
#print axioms Acemoglu.PoliticalEconomy.socialChoice_IsSophisticated222
#print axioms Acemoglu.PoliticalEconomy.exercise_22_22_1
#print axioms Acemoglu.PoliticalEconomy.exercise_22_24
#print axioms Acemoglu.PoliticalEconomy.socialChoice_allA222
#print axioms Acemoglu.PoliticalEconomy.socialChoice_allC222
#print axioms Acemoglu.PoliticalEconomy.exercise_22_22_1_all_outcomes
#print axioms Acemoglu.PoliticalEconomy.exercise_22_22_2_printed_false
#print axioms Acemoglu.PoliticalEconomy.socialChoice_sincereAgendaOutcome
#print axioms Acemoglu.PoliticalEconomy.example_22_3
#print axioms Acemoglu.PoliticalEconomy.arrow_Ranking3
#print axioms Acemoglu.PoliticalEconomy.arrow_IsLinear3
#print axioms Acemoglu.PoliticalEconomy.arrow_Paretian3
#print axioms Acemoglu.PoliticalEconomy.arrow_IIA3
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_1
#print axioms Acemoglu.PoliticalEconomy.arrow_mixedRule3
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_1_printed_false
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_1_nonvacuous
#print axioms Acemoglu.PoliticalEconomy.arrow_scoreTotal
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_2
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_3
#print axioms Acemoglu.PoliticalEconomy.socialChoice_ex2220U
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_4
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_4_arrow
#print axioms Acemoglu.PoliticalEconomy.socialChoice_ex2220U5
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_5
#print axioms Acemoglu.PoliticalEconomy.exercise_22_20_6
#print axioms Acemoglu.PoliticalEconomy.downs_IsNash
#print axioms Acemoglu.PoliticalEconomy.downs_MedianWins
#print axioms Acemoglu.PoliticalEconomy.downs_nash_iff
#print axioms Acemoglu.PoliticalEconomy.exercise_22_25
#print axioms Acemoglu.PoliticalEconomy.exercise_22_25_unique
#print axioms Acemoglu.PoliticalEconomy.exercise_22_25_not_unique
#print axioms Acemoglu.PoliticalEconomy.downs_beats_of_coalition
#print axioms Acemoglu.PoliticalEconomy.socialChoice_beats_congr
#print axioms Acemoglu.PoliticalEconomy.downs_winProb
#print axioms Acemoglu.PoliticalEconomy.equation_22_40
#print axioms Acemoglu.PoliticalEconomy.downs_no_nash_of_cycle
#print axioms Acemoglu.PoliticalEconomy.downs_condorcet_no_nash
#print axioms Acemoglu.PoliticalEconomy.theorem_22_4
#print axioms Acemoglu.PoliticalEconomy.theorem_22_4_printed_false
#print axioms Acemoglu.PoliticalEconomy.definition_22_3
#print axioms Acemoglu.PoliticalEconomy.theorem_22_5
#print axioms Acemoglu.PoliticalEconomy.theorem_22_6
#print axioms Acemoglu.PoliticalEconomy.exercise_22_27
#print axioms Acemoglu.PoliticalEconomy.downs_ex224U
#print axioms Acemoglu.PoliticalEconomy.downs_ex224Uprinted
#print axioms Acemoglu.PoliticalEconomy.example_22_4
#print axioms Acemoglu.PoliticalEconomy.example_22_4_printed_false
#print axioms Acemoglu.PoliticalEconomy.theorem_22_5_printed_false
#print axioms Acemoglu.PoliticalEconomy.exercise_22_28
#print axioms Acemoglu.PoliticalEconomy.exercise_22_28_printed_false
#print axioms Acemoglu.PoliticalEconomy.downs_Simplex
#print axioms Acemoglu.PoliticalEconomy.downs_share
#print axioms Acemoglu.PoliticalEconomy.exercise_22_29_2
#print axioms Acemoglu.PoliticalEconomy.downs_dollarBliss
#print axioms Acemoglu.PoliticalEconomy.downs_dollarBliss_spec
#print axioms Acemoglu.PoliticalEconomy.exercise_22_29_1_singleCrossing
#print axioms Acemoglu.PoliticalEconomy.exercise_22_29_1_intermediate
#print axioms Acemoglu.PoliticalEconomy.downs_share2
#print axioms Acemoglu.PoliticalEconomy.downs_share2_add
#print axioms Acemoglu.PoliticalEconomy.downs_share2_eq_volume
#print axioms Acemoglu.PoliticalEconomy.downs_share2_copy
#print axioms Acemoglu.PoliticalEconomy.downs_share2_improve
#print axioms Acemoglu.PoliticalEconomy.downs_share2_half
#print axioms Acemoglu.PoliticalEconomy.exercise_22_26_1_share
#print axioms Acemoglu.PoliticalEconomy.downs_win2
#print axioms Acemoglu.PoliticalEconomy.downs_win2_add
#print axioms Acemoglu.PoliticalEconomy.exercise_22_26_1_prob
#print axioms Acemoglu.PoliticalEconomy.downs_lowB
#print axioms Acemoglu.PoliticalEconomy.downs_highB
#print axioms Acemoglu.PoliticalEconomy.downs_share3
#print axioms Acemoglu.PoliticalEconomy.downs_share3_left
#print axioms Acemoglu.PoliticalEconomy.downs_share3_right
#print axioms Acemoglu.PoliticalEconomy.downs_share3_mid
#print axioms Acemoglu.PoliticalEconomy.downs_share3_pairLeft
#print axioms Acemoglu.PoliticalEconomy.downs_share3_pairRight
#print axioms Acemoglu.PoliticalEconomy.downs_share3_all
#print axioms Acemoglu.PoliticalEconomy.downs_share3_comm
#print axioms Acemoglu.PoliticalEconomy.downs_win3
#print axioms Acemoglu.PoliticalEconomy.downs_win3_le_one
#print axioms Acemoglu.PoliticalEconomy.downs_win3_zero
#print axioms Acemoglu.PoliticalEconomy.downs_winAt3
#print axioms Acemoglu.PoliticalEconomy.downs_IsNash3
#print axioms Acemoglu.PoliticalEconomy.exercise_22_26_2_no_convergence
#print axioms Acemoglu.PoliticalEconomy.exercise_22_26_2_example
#print axioms Acemoglu.PoliticalEconomy.downs_share3_moveRight
#print axioms Acemoglu.PoliticalEconomy.downs_share3_moveLeft
#print axioms Acemoglu.PoliticalEconomy.exercise_22_26_3
#print axioms Acemoglu.PoliticalEconomy.probVoting_voteShareA
#print axioms Acemoglu.PoliticalEconomy.probVoting_IsSymmetricEqm
#print axioms Acemoglu.PoliticalEconomy.probVoting_welfare
#print axioms Acemoglu.PoliticalEconomy.probVoting_concave_max
#print axioms Acemoglu.PoliticalEconomy.probVoting_vote
#print axioms Acemoglu.PoliticalEconomy.equation_22_43
#print axioms Acemoglu.PoliticalEconomy.probVoting_hasFDerivAt_voteShareA
#print axioms Acemoglu.PoliticalEconomy.equation_22_45
#print axioms Acemoglu.PoliticalEconomy.equation_22_46_foc
#print axioms Acemoglu.PoliticalEconomy.theorem_22_7
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0
#print axioms Acemoglu.PoliticalEconomy.probVoting_h0
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.probVoting_h0_pos
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0_strictMono
#print axioms Acemoglu.PoliticalEconomy.probVoting_ratio_pos
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0_atTop
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0_neg
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0_atBot
#print axioms Acemoglu.PoliticalEconomy.probVoting_H0_val
#print axioms Acemoglu.PoliticalEconomy.theorem_22_7_printed_false
#print axioms Acemoglu.PoliticalEconomy.probVoting_second_deriv_nonpos
#print axioms Acemoglu.PoliticalEconomy.probVoting_localMax_line
#print axioms Acemoglu.PoliticalEconomy.exercise_22_30_1
#print axioms Acemoglu.PoliticalEconomy.exercise_22_30_2
#print axioms Acemoglu.PoliticalEconomy.exercise_22_30_3
#print axioms Acemoglu.PoliticalEconomy.exercise_22_30_3_no_cdf
#print axioms Acemoglu.PoliticalEconomy.exercise_22_30_3_uniform
#print axioms Acemoglu.PoliticalEconomy.probVoting_lobbyV
#print axioms Acemoglu.PoliticalEconomy.probVoting_IsLobbyingSPNE
#print axioms Acemoglu.PoliticalEconomy.probVoting_lobbyV_update
#print axioms Acemoglu.PoliticalEconomy.proposition_22_20
#print axioms Acemoglu.PoliticalEconomy.proposition_22_20_necessary
#print axioms Acemoglu.PoliticalEconomy.proposition_22_20_nonvacuous
#print axioms Acemoglu.PoliticalEconomy.equation_22_49
#print axioms Acemoglu.PoliticalEconomy.equation_22_49_critical
#print axioms Acemoglu.PoliticalEconomy.equation_22_49_weights
#print axioms Acemoglu.PoliticalEconomy.equation_22_49_truthful
#print axioms Acemoglu.PoliticalEconomy.medianVoter_obj
#print axioms Acemoglu.PoliticalEconomy.proposition_22_21
#print axioms Acemoglu.PoliticalEconomy.exercise_22_32
#print axioms Acemoglu.PoliticalEconomy.equation_22_52
#print axioms Acemoglu.PoliticalEconomy.equation_22_53
#print axioms Acemoglu.PoliticalEconomy.medianVoter_g
#print axioms Acemoglu.PoliticalEconomy.medianVoter_Vt
#print axioms Acemoglu.PoliticalEconomy.equation_22_54
#print axioms Acemoglu.PoliticalEconomy.medianVoter_Optimal
#print axioms Acemoglu.PoliticalEconomy.medianVoter_g_strictAnti
#print axioms Acemoglu.PoliticalEconomy.medianVoter_singleCrossing
#print axioms Acemoglu.PoliticalEconomy.proposition_22_22
#print axioms Acemoglu.PoliticalEconomy.exercise_22_33_2
#print axioms Acemoglu.PoliticalEconomy.medianVoter_fEx
#print axioms Acemoglu.PoliticalEconomy.medianVoter_fExDeriv
#print axioms Acemoglu.PoliticalEconomy.medianVoter_pow12_rpow
#print axioms Acemoglu.PoliticalEconomy.medianVoter_fEx_unique
#print axioms Acemoglu.PoliticalEconomy.medianVoter_fEx_value
#print axioms Acemoglu.PoliticalEconomy.exercise_22_33_1
#print axioms Acemoglu.PoliticalEconomy.medianVoter_Regular
#print axioms Acemoglu.PoliticalEconomy.medianVoter_kh_one
#print axioms Acemoglu.PoliticalEconomy.medianVoter_fpos
#print axioms Acemoglu.PoliticalEconomy.medianVoter_kh_ne
#print axioms Acemoglu.PoliticalEconomy.medianVoter_Vt_continuousOn
#print axioms Acemoglu.PoliticalEconomy.medianVoter_envelope
#print axioms Acemoglu.PoliticalEconomy.medianVoter_foc
#print axioms Acemoglu.PoliticalEconomy.proposition_22_23
#print axioms Acemoglu.PoliticalEconomy.medianVoter_cdK
#print axioms Acemoglu.PoliticalEconomy.medianVoter_cd_regular
#print axioms Acemoglu.PoliticalEconomy.medianVoter_cd_singleCrossing
#print axioms Acemoglu.PoliticalEconomy.redistribution_W
#print axioms Acemoglu.PoliticalEconomy.exercise_22_31_concave
#print axioms Acemoglu.PoliticalEconomy.exercise_22_31_zero
#print axioms Acemoglu.PoliticalEconomy.exercise_22_31_pos
#print axioms Acemoglu.PoliticalEconomy.exercise_22_31_mono
#print axioms Acemoglu.PoliticalEconomy.redistribution_mean
#print axioms Acemoglu.PoliticalEconomy.redistribution_S
#print axioms Acemoglu.PoliticalEconomy.redistribution_IsMPS
#print axioms Acemoglu.PoliticalEconomy.exercise_22_34_1
#print axioms Acemoglu.PoliticalEconomy.exercise_22_34_2
#print axioms Acemoglu.PoliticalEconomy.redistribution_R
#print axioms Acemoglu.PoliticalEconomy.redistribution_ω
#print axioms Acemoglu.PoliticalEconomy.redistribution_factorPrices
#print axioms Acemoglu.PoliticalEconomy.redistribution_Kbar
#print axioms Acemoglu.PoliticalEconomy.redistribution_c
#print axioms Acemoglu.PoliticalEconomy.exercise_22_35_1
#print axioms Acemoglu.PoliticalEconomy.exercise_22_35_2
#print axioms Acemoglu.PoliticalEconomy.redistribution_J
#print axioms Acemoglu.PoliticalEconomy.exercise_22_35_3
#print axioms Acemoglu.PoliticalEconomy.redistribution_log_strictConcave
#print axioms Acemoglu.PoliticalEconomy.redistribution_R_pos
#print axioms Acemoglu.PoliticalEconomy.redistribution_affine_rpow_strictConcave
#print axioms Acemoglu.PoliticalEconomy.redistribution_ratio_strictMono
#print axioms Acemoglu.PoliticalEconomy.exercise_22_35_4
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_G
#print axioms Acemoglu.PoliticalEconomy.equation_22_58
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Afb
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_netReturn
#print axioms Acemoglu.PoliticalEconomy.equation_22_59
#print axioms Acemoglu.PoliticalEconomy.equation_22_59_k
#print axioms Acemoglu.PoliticalEconomy.equation_22_59_Y
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_revenue
#print axioms Acemoglu.PoliticalEconomy.equation_22_60
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_k
#print axioms Acemoglu.PoliticalEconomy.equation_22_61
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_output_eq
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_c
#print axioms Acemoglu.PoliticalEconomy.equation_22_62
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Abar
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_D
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Ve
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Abar_eq
#print axioms Acemoglu.PoliticalEconomy.equation_22_63
#print axioms Acemoglu.PoliticalEconomy.equation_22_64_65
#print axioms Acemoglu.PoliticalEconomy.equation_22_66
#print axioms Acemoglu.PoliticalEconomy.equation_22_67
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_bellman_unique
#print axioms Acemoglu.PoliticalEconomy.proposition_22_24
#print axioms Acemoglu.PoliticalEconomy.exercise_22_36_1
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Y
#print axioms Acemoglu.PoliticalEconomy.equation_22_68
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_eliteSS
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_citizenSS
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_B
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_B_pos
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Abar_rep
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_Y_eq
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_elite_eq
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_citizen_eq
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_tauStar
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_peak_Y
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_peak_elite
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_peak_citizen
#print axioms Acemoglu.PoliticalEconomy.equation_22_69
#print axioms Acemoglu.PoliticalEconomy.exercise_22_36_2
#print axioms Acemoglu.PoliticalEconomy.stateCapacity_sum_hasDerivAt
#print axioms Acemoglu.PoliticalEconomy.proposition_22_25
#print axioms Acemoglu.PoliticalEconomy.exercise_22_36_3
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_strictConcave_between
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_singlePeaked_of_strictConcave
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_condorcet_unique
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_median_neg
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_median_antitone
#print axioms Acemoglu.PoliticalEconomy.proposition_22_23_medianVoter
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_J_continuousOn
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_J_exists_max
#print axioms Acemoglu.PoliticalEconomy.exercise_22_35_4_medianVoter
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_peak
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_chi_unique
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_cd_Vt
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_cd_unique
#print axioms Acemoglu.PoliticalEconomy.medianVoterLink_cd_tax
#print axioms Acemoglu.PoliticalEconomy.proposition_22_23_medianVoter_cd
