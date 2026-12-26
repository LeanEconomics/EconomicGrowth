/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
