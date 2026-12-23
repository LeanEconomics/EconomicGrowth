/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDevelopmentTraps.Benabou
import Mathlib.Analysis.MeanInequalities

/-!
# Banerjee–Newman occupational choice (Acemoglu, Exercise 21.13)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, Exercise 21.13 (MS pp. 919–921).
Preferences `(1-δ)^{-(1-δ)} δ^{-δ} c^{1-δ} b^δ - z`, subsistence return `r̂ < 1/δ`, project return
`r̄ > r̂`, investment `I` (self-employment) or `μ I` with `μ` workers (entrepreneurship).

* (1) `exercise_21_13_1`: the indirect utility is income minus effort, with bequest `δ y`;
  `exercise_21_13_1_reservation`: nobody works for a wage below `1`.
* (2) `exercise_21_13_2`: the two sides of the assumption are the private gains from
  entrepreneurship and self-employment over subsistence at wage `1`; it implies `v̄ > 1`.
* (4) `exercise_21_13_4`: self-employment is preferred to entrepreneurship iff `v > v̄`.
* (5)–(6) the demand and supply correspondences `banerjeeNewman_demand`,
  `banerjeeNewman_supply`; (7) `exercise_21_13_7` (excess supply: the unique market-clearing wage
  is `1`); (8) `exercise_21_13_8` (excess demand: the unique market-clearing wage is `v̄`).
* (9)–(10) `exercise_21_13_10`: the steady-state wealths `w_w(v) = δv/(1-δr̂)`,
  `w_se = δ(r̄-r̂)I/(1-δr̂)`, `w_e(v) = δ(r̄μI - r̂μI - μv)/(1-δr̂)`, global convergence of each
  bequest map, and `w_e` decreasing in `v` (so with `w_w(1) < w*` and `w_e(v̄) > w**` workers stay
  workers while entrepreneurs stay entrepreneurs at `v = 1`): `exercise_21_13_10_trap`.
* (3), (11), (12): discussion; not formalised (see the notes).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section BanerjeeNewman

/-- Acemoglu, Exercise 21.13(1) and (9), MS pp. 920–921: with `c + b ≤ y`, `y > 0`, the utility
`(1-δ)^{-(1-δ)} δ^{-δ} c^{1-δ} b^δ - z` is at most `y - z`, attained at `b = δ y`. -/
theorem exercise_21_13_1 {δ y z c b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hcb : c + b ≤ y) :
    (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (c ^ (1 - δ) * b ^ δ) - z ≤ y - z ∧
      (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (((1 - δ) * y) ^ (1 - δ) * (δ * y) ^ δ) - z = y - z := by
  have h1δ : 0 < 1 - δ := by linarith
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - δ) (w₂ := δ)
    (p₁ := c / (1 - δ)) (p₂ := b / δ) h1δ.le hδ0.le (by positivity) (by positivity) (by ring)
  have hsum : (1 - δ) * (c / (1 - δ)) + δ * (b / δ) = c + b := by field_simp
  rw [hsum, Real.div_rpow hc h1δ.le, Real.div_rpow hb hδ0.le] at key
  have hlhs : (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (c ^ (1 - δ) * b ^ δ) =
      c ^ (1 - δ) / (1 - δ) ^ (1 - δ) * (b ^ δ / δ ^ δ) := by
    rw [Real.rpow_neg h1δ.le, Real.rpow_neg hδ0.le]; field_simp
  have heq : (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (((1 - δ) * y) ^ (1 - δ) * (δ * y) ^ δ) = y := by
    rw [Real.mul_rpow h1δ.le hy.le, Real.mul_rpow hδ0.le hy.le, Real.rpow_neg h1δ.le,
      Real.rpow_neg hδ0.le]
    have hy' : y ^ (1 - δ) * y ^ δ = y := by
      rw [← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]
    have ha : 0 < (1 - δ) ^ (1 - δ) := by positivity
    have hb' : 0 < δ ^ δ := by positivity
    calc ((1 - δ) ^ (1 - δ))⁻¹ * (δ ^ δ)⁻¹ * ((1 - δ) ^ (1 - δ) * y ^ (1 - δ) * (δ ^ δ * y ^ δ))
        = y ^ (1 - δ) * y ^ δ := by field_simp
      _ = y := hy'
  exact ⟨by rw [hlhs]; linarith, by rw [heq]⟩

/-- Acemoglu, Exercise 21.13(1), MS p. 920: working for wage `v` (effort cost `1`) beats
subsistence only if `v ≥ 1`. -/
theorem exercise_21_13_1_reservation {rhat w v : ℝ} :
    rhat * w ≤ rhat * w + v - 1 ↔ 1 ≤ v := by
  constructor <;> intro <;> linarith

/-- The threshold wage `v̄ = (μ-1)(r̄-r̂)I/μ` of Exercise 21.13(4). -/
noncomputable def banerjeeNewman_vbar (μ rbar rhat I : ℝ) : ℝ := (μ - 1) / μ * (rbar - rhat) * I

/-- Acemoglu, Exercise 21.13(2), MS p. 920: at the minimum wage `1`, the gains over subsistence of
entrepreneurship and self-employment are `μ[I(r̄-r̂) - 1] - 1` and `I(r̄-r̂) - 1`; the assumption
`μ[I(r̄-r̂) - 1] - 1 > I(r̄-r̂) - 1 > 0` says both occupations are profitable and entrepreneurship
the more so, and it implies `v̄ > 1`. -/
theorem exercise_21_13_2 {μ rbar rhat I w : ℝ} (hμ : 0 < μ)
    (hA : μ * (I * (rbar - rhat) - 1) - 1 > I * (rbar - rhat) - 1)
    (hB : I * (rbar - rhat) - 1 > 0) :
    (rbar * μ * I + rhat * (w - μ * I) - μ * 1 - 1) - rhat * w = μ * (I * (rbar - rhat) - 1) - 1 ∧
      (rbar * I + rhat * (w - I) - 1) - rhat * w = I * (rbar - rhat) - 1 ∧
      1 < banerjeeNewman_vbar μ rbar rhat I ∧
      banerjeeNewman_vbar μ rbar rhat I < (rbar - rhat) * I := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · unfold banerjeeNewman_vbar
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hμ]
    nlinarith
  · unfold banerjeeNewman_vbar
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hμ]
    nlinarith

/-- Acemoglu, Exercise 21.13(4), MS p. 920: self-employment (`r̄ I + r̂(w - I) - 1`) is strictly
preferred to entrepreneurship (`r̄ μ I + r̂(w - μ I) - μ v - 1`) iff `v > v̄`. -/
theorem exercise_21_13_4 {μ rbar rhat I w v : ℝ} (hμ : 0 < μ) :
    rbar * μ * I + rhat * (w - μ * I) - μ * v - 1 < rbar * I + rhat * (w - I) - 1 ↔
      banerjeeNewman_vbar μ rbar rhat I < v := by
  unfold banerjeeNewman_vbar
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hμ]
  constructor <;> intro <;> nlinarith

/-- Acemoglu, Exercise 21.13(5), MS p. 920: labour demand, with `D = μ(1 - G_t(w**))`. -/
def banerjeeNewman_demand (vbar D v : ℝ) : Set ℝ :=
  if vbar < v then {0} else if v = vbar then Icc 0 D else {D}

/-- Acemoglu, Exercise 21.13(6), MS p. 920: labour supply, with `S = G_t(w*)` and `ṽ = (r̄-r̂)I`. -/
def banerjeeNewman_supply (vtilde S v : ℝ) : Set ℝ :=
  if v < 1 then {0} else if v = 1 then Icc 0 S else if v < vtilde then {S}
  else if v = vtilde then Icc S 1 else {1}

/-- Acemoglu, Exercise 21.13(7), MS p. 920: with `1 < v̄ < ṽ`, positive demand `D` and excess
supply `G_t(w*) > μ(1 - G_t(w**))`, the only wage at which supply meets demand is `v = 1`. -/
theorem exercise_21_13_7 {vbar vtilde S D : ℝ} (h1 : 1 < vbar) (h2 : vbar < vtilde)
    (hD : 0 < D) (hS1 : S ≤ 1) (hex : D < S) (v : ℝ) :
    (∃ q, q ∈ banerjeeNewman_supply vtilde S v ∧ q ∈ banerjeeNewman_demand vbar D v) ↔ v = 1 := by
  unfold banerjeeNewman_supply banerjeeNewman_demand
  constructor
  · rintro ⟨q, hq1, hq2⟩
    by_contra hv
    split_ifs at hq1 hq2 <;> simp_all <;> linarith
  · rintro rfl
    refine ⟨D, ?_, ?_⟩
    · rw [ite_eq_right (lt_irrefl 1), ite_eq_left rfl]; exact ⟨hD.le, hex.le⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl

/-- Acemoglu, Exercise 21.13(8), MS p. 921: with `1 < v̄ < ṽ` and excess demand
`0 < G_t(w*) < μ(1 - G_t(w**))`, the only market-clearing wage is `v = v̄`. -/
theorem exercise_21_13_8 {vbar vtilde S D : ℝ} (h1 : 1 < vbar) (h2 : vbar < vtilde)
    (hS : 0 < S) (hex : S < D) (v : ℝ) :
    (∃ q, q ∈ banerjeeNewman_supply vtilde S v ∧ q ∈ banerjeeNewman_demand vbar D v) ↔
      v = vbar := by
  unfold banerjeeNewman_supply banerjeeNewman_demand
  constructor
  · rintro ⟨q, hq1, hq2⟩
    by_contra hv
    split_ifs at hq1 hq2 <;> simp_all <;> linarith
  · rintro rfl
    refine ⟨S, ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]; rfl
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact ⟨hS.le, hex.le⟩

/-- Acemoglu, Exercise 21.13(10), MS p. 921: steady-state wealth of a worker. -/
noncomputable def banerjeeNewman_ww (δ rhat v : ℝ) : ℝ := δ * v / (1 - δ * rhat)

/-- Steady-state wealth of a self-employed agent. -/
noncomputable def banerjeeNewman_wse (δ rhat rbar I : ℝ) : ℝ :=
  δ * (rbar - rhat) * I / (1 - δ * rhat)

/-- Steady-state wealth of an entrepreneur. -/
noncomputable def banerjeeNewman_we (δ rhat rbar μ I v : ℝ) : ℝ :=
  δ * (rbar * μ * I - rhat * μ * I - μ * v) / (1 - δ * rhat)

/-- Acemoglu, Exercise 21.13(9)–(10), MS p. 921: with `0 ≤ δ r̂ < 1` the bequest maps
`w ↦ δ(r̂w + v)`, `w ↦ δ(r̄I + r̂(w - I))`, `w ↦ δ(r̄μI + r̂(w - μI) - μv)` have the fixed points
`w_w(v)`, `w_se`, `w_e(v)`, and every wealth path converges to them. -/
theorem exercise_21_13_10 {δ rhat rbar μ I v : ℝ} (h0 : 0 ≤ δ * rhat) (h1 : δ * rhat < 1)
    {ww wse we : ℕ → ℝ} (hww : ∀ t, ww (t + 1) = δ * (rhat * ww t + v))
    (hwse : ∀ t, wse (t + 1) = δ * (rbar * I + rhat * (wse t - I)))
    (hwe : ∀ t, we (t + 1) = δ * (rbar * μ * I + rhat * (we t - μ * I) - μ * v)) :
    Tendsto ww atTop (𝓝 (banerjeeNewman_ww δ rhat v)) ∧
      Tendsto wse atTop (𝓝 (banerjeeNewman_wse δ rhat rbar I)) ∧
      Tendsto we atTop (𝓝 (banerjeeNewman_we δ rhat rbar μ I v)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact benabou_affine_forced_tendsto (u := fun _ => δ * v) h0 h1 tendsto_const_nhds
      (fun t => by rw [hww]; ring)
  · have := benabou_affine_forced_tendsto (x := wse) (u := fun _ => δ * (rbar - rhat) * I) h0 h1
      tendsto_const_nhds (fun t => by rw [hwse]; ring)
    exact this
  · have := benabou_affine_forced_tendsto (x := we)
      (u := fun _ => δ * (rbar * μ * I - rhat * μ * I - μ * v)) h0 h1 tendsto_const_nhds
      (fun t => by rw [hwe]; ring)
    exact this

/-- Acemoglu, Exercise 21.13(10), MS p. 921: `w_e(v)` is decreasing in the wage, so if
`w_e(v̄) > w**` entrepreneurs at the wage `1 < v̄` also end above `w**` (they stay entrepreneurs),
while if `w_w(1) < w*` workers' wealth converges below the self-employment threshold. -/
theorem exercise_21_13_10_trap {δ rhat rbar μ I wstar wstar2 vbar : ℝ} (hδ : 0 < δ)
    (hμ : 0 < μ) (h1 : δ * rhat < 1) (hv : 1 < vbar)
    (hww : banerjeeNewman_ww δ rhat 1 < wstar)
    (hwe : wstar2 < banerjeeNewman_we δ rhat rbar μ I vbar) :
    banerjeeNewman_we δ rhat rbar μ I vbar < banerjeeNewman_we δ rhat rbar μ I 1 ∧
      wstar2 < banerjeeNewman_we δ rhat rbar μ I 1 ∧ banerjeeNewman_ww δ rhat 1 < wstar := by
  have hlt : banerjeeNewman_we δ rhat rbar μ I vbar < banerjeeNewman_we δ rhat rbar μ I 1 := by
    unfold banerjeeNewman_we
    apply div_lt_div_of_pos_right _ (by linarith)
    nlinarith [mul_pos hδ hμ]
  exact ⟨hlt, hwe.trans hlt, hww⟩

end BanerjeeNewman

end Acemoglu.DevelopmentTraps
