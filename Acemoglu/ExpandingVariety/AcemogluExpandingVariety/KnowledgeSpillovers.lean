/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMGrowth.Jones
import AcemogluNeoclassicalGrowth.Household

/-! # Growth with knowledge spillovers (Acemoglu, §13.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 13, §13.2 (MS pp. 485–488), with
Exercises 13.16–13.17. The lab-equipment economy of §13.1 with the innovation possibilities
frontier `Ṅ = ηNL_R` (13.24): final good `Y = (1−β)⁻¹(∫₀^N x^{1−β})L_E^β`, machines at marginal
cost `ψ = 1 − β`, labour `L_E + L_R = L`, CRRA households with parameter `θ`.

This is the model of AKMM, §13.5.1 (Romer 1990), with AKMM's `(A, φ, ψ, σ, L_y)` equal to
Acemoglu's `(1, β, 1 − β, θ, L_E)`; AKMM's `romerX 1 β (1 − β) = 1` (`spillover_X_one`).

* The household lemma used for every balanced growth path of the chapter: a plan growing at
  a constant rate with constant `r`, satisfying the budget, the CRRA Euler equation and
  `g + n < r`, is optimal (`spillover_household_bgp`, from Ch 8 `household_sufficiency`).
* Statics: the monopolist's problem gives `x = L_E` at price `1` and profit `βL_E` (13.26)
  (`equation_13_26`, from AKMM `eq_13_33`); output (13.25) and the wage `βN/(1−β)`
  (`equation_13_25`); consumption `C = β(2−β)NL_E/(1−β)` (`spillover_consumption`).
* (13.24) (`equation_13_24`); free entry (13.27) gives `V = β/((1−β)η)` (`equation_13_27`);
  the HJB equation then gives (13.28) `r* = (1−β)ηL_E*` (`equation_13_28`, from AKMM
  `eq_13_41`); the Euler equation (13.29) (`equation_13_29`).
* (13.30): `L_E* = (θηL + ρ)/((1−β)η + θη)` is the unique solution (`equation_13_30`, from
  AKMM `eq_13_44`); `L_R*`, `r*`, `g*` in closed form (`spillover_LR_star`,
  `spillover_r_star`, `spillover_g_star`); (13.31) is `g* > 0` together with the TVC
  `(1−θ)g* < ρ` (`equation_13_31`); the scale effect (`spillover_scale_effect`).
* **Proposition 13.4**: under (13.31) the balanced growth path exists from every `N(0) > 0`,
  with growth `g* > 0`, and the household plan on it is optimal (`proposition_13_4`); instance
  `proposition_13_4_instance`.
* **Exercise 13.16**: along any equilibrium the dynamics of `L_E` reduce to one ODE
  (`exercise_13_16_ode`, from AKMM `eq_13_43`); with the TVC the only solution is
  `L_E ≡ L_E*` (no transitional dynamics) (`exercise_13_16`, from AKMM `romer_footnote_33`),
  and the TVC holds on the BGP iff (13.31) (`exercise_13_16_tvc`).
* **Exercise 13.17**: the planner's static machine choice and net output
  (`exercise_13_17_static`); its growth rate `g^S = (ηL − ρ)/θ` and `L_E^S`
  (`exercise_13_17_growth`); the path with constant `L_E^S` from date 0 is optimal from every
  `N(0)` (no transitional dynamics) (`exercise_13_17_optimal`); `g^S > g*`
  (`exercise_13_17_gt`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set AKMM.Growth Acemoglu.NeoclassicalGrowth

section SpilloverHousehold

/-- `e^{kt}`, scaled by a positive constant, tends to `0` iff `k < 0`. -/
theorem spillover_exp_tendsto_zero_iff {C k : ℝ} (hC : 0 < C) :
    Tendsto (fun t => C * Real.exp (k * t)) atTop (𝓝 0) ↔ k < 0 :=
  istc_exp_tendsto_zero_iff hC

/-- Acemoglu, §§13.2–13.4 with Ch 8, MS pp. 314–316: **the household on a balanced growth
path**. With a constant interest rate `r`, per-capita wage `w₀e^{gt}`, assets `a₀e^{gt}` and
consumption `c₀e^{gt}` (`c₀ > 0`), if the per-capita budget `ȧ = (r − n)a + w − c` holds
(`ga₀ = (r − n)a₀ + w₀ − c₀`), the CRRA Euler equation `θg = r − ρ` holds, and `g + n < r`, then
the plan is optimal for the household of Ch 8 (utility `u` concave with `u'(c) = c^{−θ}`) and
satisfies the strict no-Ponzi condition. -/
theorem spillover_household_bgp {θ ρ n r g a0 w0 c0 : ℝ} {u : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hc0 : 0 < c0) (hbudget : g * a0 = (r - n) * a0 + w0 - c0) (heuler : θ * g = r - ρ)
    (htvc : g + n < r) :
    Tendsto (fun t => household_discount n (fun _ => r) t * (a0 * Real.exp (g * t))) atTop
        (𝓝 0) ∧
      HouseholdOptimal ρ n u (fun _ => r) (fun t => w0 * Real.exp (g * t)) a0
        (fun t => a0 * Real.exp (g * t)) (fun t => c0 * Real.exp (g * t)) := by
  have hμ : ∀ t, (c0 * Real.exp (g * t)) ^ (-θ) = c0 ^ (-θ) * Real.exp (-θ * g * t) := by
    intro t
    rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  refine household_sufficiency (u' := fun y => y ^ (-θ))
    (μ := fun t => (c0 * Real.exp (g * t)) ^ (-θ)) continuous_const hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => rfl) (fun t _ => ?_) ?_
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul a0
    convert h using 1
    linear_combination (-Real.exp (g * t)) * hbudget
  · simp only [hμ]
    have h := ((hasDerivAt_id' t).const_mul (-θ * g)).exp.const_mul (c0 ^ (-θ))
    convert h using 1
    linear_combination (c0 ^ (-θ) * Real.exp (-θ * g * t)) * heuler
  · have e : (fun t => Real.exp (-(ρ - n) * t) * (c0 * Real.exp (g * t)) ^ (-θ) *
        (a0 * Real.exp (g * t))) = fun t => a0 * c0 ^ (-θ) * Real.exp ((g + n - r) * t) := by
      funext t
      rw [hμ, show (g + n - r) * t = -(ρ - n) * t + -θ * g * t + g * t by
        linear_combination t * heuler, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr htvc))).const_mul (a0 * c0 ^ (-θ))
    simpa [Function.comp_def] using h

end SpilloverHousehold

section SpilloverStatics

/-- With AKMM's `(A, φ, ψ) = (1, β, 1 − β)`, the Romer constant `X = A(1−φ)/ψ` is `1`. -/
theorem spillover_X_one {β : ℝ} (hβ1 : β < 1) : romerX 1 β (1 - β) = 1 := by
  have : (1 - β) ≠ 0 := by linarith
  unfold romerX; field_simp

/-- With AKMM's `(A, φ, ψ) = (1, β, 1 − β)`, the monopoly quantity `X^{1/φ}L_y` is `L_E`. -/
theorem spillover_XMon {β LE : ℝ} (hβ1 : β < 1) : romerXMon 1 β (1 - β) LE = LE := by
  unfold romerXMon; rw [spillover_X_one hβ1, Real.one_rpow, one_mul]

/-- Acemoglu, (13.25), MS p. 487: with `L_E` workers in production and every machine at
`x = L_E`, output `(1−β)⁻¹L_E^β(Nx^{1−β})` is `NL_E/(1−β)`, and the wage (the marginal product
of production labour) is `w = βN/(1−β)` (as in (13.13)). From AKMM `eq_13_23`. -/
theorem equation_13_25 {β N LE : ℝ} (hβ1 : β < 1) (hLE : 0 < LE) :
    1 / (1 - β) * LE ^ β * (N * LE ^ (1 - β)) = N * LE / (1 - β) ∧
      HasDerivAt (fun l => 1 / (1 - β) * l ^ β * (N * LE ^ (1 - β))) (β * N / (1 - β)) LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hpow : LE ^ β * LE ^ (1 - β) = LE := by
    rw [← Real.rpow_add hLE, show β + (1 - β) = 1 by ring, Real.rpow_one]
  have e : 1 / (1 - β) * LE ^ β * (N * LE ^ (1 - β)) = N * LE / (1 - β) := by
    rw [show 1 / (1 - β) * LE ^ β * (N * LE ^ (1 - β)) =
      N * (LE ^ β * LE ^ (1 - β)) / (1 - β) by field_simp, hpow]
  refine ⟨e, ?_⟩
  have h := eq_13_23 (A := 1) (φ := β) (S := N * LE ^ (1 - β)) hLE
  convert h using 1
  rw [e]
  field_simp

/-- Acemoglu, (13.26), MS p. 487: **the monopolist's problem**. Facing the inverse demand
`p(x) = L_E^βx^{−β}` and marginal cost `ψ = 1 − β`, profit `L_E^βx^{1−β} − (1−β)x` is maximised
over `x ≥ 0` at `x = L_E`, where the price is `1` and profit is `π = βL_E`. From AKMM
`eq_13_33`. -/
theorem equation_13_26 {β LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hLE : 0 < LE) (hx : 0 ≤ x) :
    LE ^ β * x ^ (1 - β) - (1 - β) * x ≤ LE ^ β * LE ^ (1 - β) - (1 - β) * LE ∧
      LE ^ β * LE ^ (1 - β) - (1 - β) * LE = β * LE ∧ LE ^ β * LE ^ (-β) = 1 := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := eq_13_33 (A := 1) (φ := β) (ψ := 1 - β) one_pos hβ0 hβ1 (by linarith) hLE hx
  rw [spillover_XMon hβ1] at h
  simp only [one_mul] at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [← Real.rpow_add hLE, show β + (1 - β) = 1 by ring, Real.rpow_one]; ring
  · rw [h.2, div_self h1β]

/-- Acemoglu, MS p. 487: goods-market clearing. Consumption is output net of machine spending
`ψNx = (1−β)NL_E`: `C = NL_E/(1−β) − (1−β)NL_E = β(2−β)NL_E/(1−β)`. -/
theorem spillover_consumption {β N LE : ℝ} (hβ1 : β < 1) :
    N * LE / (1 - β) - (1 - β) * N * LE = β * (2 - β) / (1 - β) * N * LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  field_simp; ring

end SpilloverStatics

section SpilloverBGP

/-- Acemoglu, (13.24), MS p. 486: with `Ṅ = ηNL_R` and `L_R = L − L_E`, the growth rate of
varieties is `Ṅ/N = η(L − L_E)` (AKMM `eq_13_42`); with `L_R` constant, `N(t) = N(0)e^{ηL_Rt}`
solves (13.24). -/
theorem equation_13_24 {η L LE N Ndot N0 : ℝ} (hN : 0 < N) (h : Ndot = η * N * (L - LE)) :
    Ndot / N = η * (L - LE) ∧ ∀ t, HasDerivAt (fun s => N0 * Real.exp (η * (L - LE) * s))
      (η * (N0 * Real.exp (η * (L - LE) * t)) * (L - LE)) t := by
  refine ⟨eq_13_42 hN h, fun t => ?_⟩
  have h := ((hasDerivAt_id' t).const_mul (η * (L - LE))).exp.const_mul N0
  convert h using 1; ring

/-- Acemoglu, (13.27), MS p. 487: free entry `ηNV = w` with the wage `w = βN/(1−β)` holds iff
the value of a blueprint is the constant `V = β/((1−β)η)`. -/
theorem equation_13_27 {β η N V : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hN : 0 < N) :
    η * N * V = β * N / (1 - β) ↔ V = β / ((1 - β) * η) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp at h ⊢; nlinarith [h]
  · rw [h]; field_simp

/-- Acemoglu, (13.28), MS p. 487: with `V = β/((1−β)η)` constant (`V̇ = 0`), the HJB equation
`rV − V̇ = π = βL_E` gives `r = (1−β)ηL_E`. From AKMM `eq_13_41`. -/
theorem equation_13_28 {β η LE r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hjb : r * (β / ((1 - β) * η)) - 0 = β * LE) : r = (1 - β) * η * LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := eq_13_41 (A := 1) (φ := β) (ψ := 1 - β) (Ly := LE) (r := r) one_pos hβ0 hβ1
    (by linarith) hη (by
      rw [spillover_X_one hβ1, Real.one_rpow, Real.one_rpow]
      field_simp at hjb ⊢; linarith)
  linarith

/-- Acemoglu, (13.29), MS p. 487: if consumption `C(t) = C(0)e^{gt}` (`C(0) ≠ 0`) satisfies the
Euler equation `Ċ/C = (r − ρ)/θ` (13.16) at a constant `r`, then `g = (r − ρ)/θ`. -/
theorem equation_13_29 {θ r ρ g C0 t : ℝ} (hC0 : C0 ≠ 0)
    (heuler : HasDerivAt (fun s => C0 * Real.exp (g * s))
      (C0 * Real.exp (g * t) * ((r - ρ) / θ)) t) : g = (r - ρ) / θ := by
  have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul C0
  have := heuler.unique h
  have hE : C0 * Real.exp (g * t) ≠ 0 := mul_ne_zero hC0 (Real.exp_pos _).ne'
  apply mul_left_cancel₀ hE
  linear_combination -this

/-- Acemoglu, (13.30), MS p. 488: the BGP production employment. AKMM's `romerLyStar` at
`(φ, σ) = (β, θ)` is `(θηL + ρ)/((1−β)η + θη)`. -/
theorem spillover_LE_star_eq {β η θ ρ L : ℝ} (hη : 0 < η) :
    romerLyStar β η θ ρ L = (θ * η * L + ρ) / ((1 - β) * η + θ * η) := by
  unfold romerLyStar
  rw [show (1 - β) * η + θ * η = (1 - β + θ) * η by ring]
  field_simp

/-- Acemoglu, (13.30), MS p. 488: **the BGP employment level**. The Euler growth rate
`((1−β)ηL_E − ρ)/θ` equals the rate of technological progress `η(L − L_E)` iff
`L_E = L_E* = (θηL + ρ)/((1−β)η + θη)`. From AKMM `eq_13_44`. -/
theorem equation_13_30 {β η θ ρ L LE : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    ((1 - β) * η * LE - ρ) / θ = η * (L - LE) ↔
      LE = (θ * η * L + ρ) / ((1 - β) * η + θ * η) := by
  rw [← spillover_LE_star_eq hη, ← eq_13_44 hβ1 hη hθ]
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- The BGP rate of technological progress `g* = η(L − L_E*)` of §13.2. -/
noncomputable def spilloverG (β η θ ρ L : ℝ) : ℝ := η * (L - romerLyStar β η θ ρ L)

/-- The BGP interest rate `r* = (1−β)ηL_E*` of §13.2. -/
noncomputable def spilloverR (β η θ ρ L : ℝ) : ℝ := (1 - β) * η * romerLyStar β η θ ρ L

/-- Acemoglu, MS p. 487: research employment on the BGP,
`L_R* = L − L_E* = ((1−β)L − ρ/η)/(1−β+θ)`, positive iff `ρ < (1−β)ηL`. AKMM
`romer_Lr_star`. -/
theorem spillover_LR_star {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    L - romerLyStar β η θ ρ L = ((1 - β) * L - ρ / η) / (1 - β + θ) ∧
      (0 < L - romerLyStar β η θ ρ L ↔ ρ < (1 - β) * η * L) :=
  romer_Lr_star hβ1 hη hθ

/-- Acemoglu, MS p. 487: the BGP interest rate `r* = (1−β)ηL_E* = (1−β)(θηL + ρ)/(1−β+θ)`.
AKMM `eq_13_45`. -/
theorem spillover_r_star {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    spilloverR β η θ ρ L = (1 - β) * (η * θ * L + ρ) / (1 - β + θ) := by
  rw [← eq_13_45 hβ1 hη hθ]; unfold spilloverR; ring

/-- Acemoglu, (13.29)–(13.30), MS pp. 487–488: the BGP growth rate
`g* = η(L − L_E*) = ((1−β)ηL − ρ)/(1−β+θ)`, and it equals the Euler rate `(r* − ρ)/θ`. AKMM
`eq_13_46`. -/
theorem spillover_g_star {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    spilloverG β η θ ρ L = ((1 - β) * η * L - ρ) / (1 - β + θ) ∧
      spilloverG β η θ ρ L = (spilloverR β η θ ρ L - ρ) / θ := by
  have h := eq_13_46 (ρ := ρ) (L := L) hβ1 hη hθ
  refine ⟨h.1, ?_⟩
  unfold spilloverG spilloverR
  rw [h.1, show (1 - β) * η * romerLyStar β η θ ρ L = η * (1 - β) * romerLyStar β η θ ρ L by
    ring, h.2]

/-- Acemoglu, (13.31), MS p. 488: with `g = (r − ρ)/θ` (`θ > 0`), condition (13.31)
`(1−θ)r < ρ < r` is equivalent to `g > 0` together with the transversality condition
`(1−θ)g < ρ` (i.e. `r > g`). -/
theorem equation_13_31 {θ ρ r : ℝ} (hθ : 0 < θ) :
    ((1 - θ) * r < ρ ∧ ρ < r) ↔ (0 < (r - ρ) / θ ∧ (1 - θ) * ((r - ρ) / θ) < ρ) := by
  have e : θ * ((1 - θ) * ((r - ρ) / θ) - ρ) = (1 - θ) * r - ρ := by field_simp; ring
  rw [div_pos_iff_of_pos_right hθ, sub_pos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hc)]
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    nlinarith [mul_pos hθ (sub_pos.mpr h1)]

/-- Acemoglu, MS p. 488: **the scale effect**. Under `ρ < (1−β)ηL` the BGP growth rate
`((1−β)ηL − ρ)/(1−β+θ)` is strictly increasing in `L` (and strictly decreasing in `ρ` and in
`θ > 0`). AKMM `romer_comparative_statics`. -/
theorem spillover_scale_effect {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (h : ρ < (1 - β) * η * L) :
    StrictMono (fun L' => ((1 - β) * η * L' - ρ) / (1 - β + θ)) ∧
      StrictAnti (fun ρ' => ((1 - β) * η * L - ρ') / (1 - β + θ)) ∧
      StrictAntiOn (fun θ' => ((1 - β) * η * L - ρ) / (1 - β + θ')) (Ioi 0) := by
  obtain ⟨h1, h2, h3⟩ := romer_comparative_statics hβ1 hη hθ h
  exact ⟨h3, h1, h2⟩

/-- Acemoglu, **Proposition 13.4**, MS p. 488. In the knowledge-spillover model with
`0 < β < 1`, `η, θ, ρ, L > 0`, under (13.31) `(1−θ)r* < ρ < r*` (`r* = (1−β)ηL_E*`, `L_E*` from
(13.30)), from any `N(0) > 0` there is a balanced growth path: `0 < L_E* < L`; technology
`N(t) = N(0)e^{g*t}` grows at `g* = η(L − L_E*) = (r* − ρ)/θ > 0` and satisfies (13.24); free
entry (13.27) holds with `V = β/((1−β)η)`; the HJB equation holds (`r*V = βL_E*`); and the
per-capita household plan (assets `VN/L`, wage `βN/(1−β)`, consumption
`β(2−β)L_E*N/((1−β)L)`, all growing at `g*`) is optimal at the interest rate `r*` (Ch 8
`HouseholdOptimal`, CRRA `u'(c) = c^{−θ}`). Consumption and output grow at `g*` too. -/
theorem proposition_13_4 {β η θ ρ L N0 : ℝ} {u : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : 0 < η) (hθ : 0 < θ) (hρ : 0 < ρ) (hL : 0 < L) (hN0 : 0 < N0)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (h1331 : (1 - θ) * spilloverR β η θ ρ L < ρ ∧ ρ < spilloverR β η θ ρ L) :
    0 < romerLyStar β η θ ρ L ∧ romerLyStar β η θ ρ L < L ∧ 0 < spilloverG β η θ ρ L ∧
      spilloverG β η θ ρ L = (spilloverR β η θ ρ L - ρ) / θ ∧
      (∀ t, HasDerivAt (fun s => N0 * Real.exp (spilloverG β η θ ρ L * s))
        (η * (N0 * Real.exp (spilloverG β η θ ρ L * t)) * (L - romerLyStar β η θ ρ L)) t) ∧
      (∀ t, η * (N0 * Real.exp (spilloverG β η θ ρ L * t)) * (β / ((1 - β) * η)) =
        β * (N0 * Real.exp (spilloverG β η θ ρ L * t)) / (1 - β)) ∧
      spilloverR β η θ ρ L * (β / ((1 - β) * η)) - 0 = β * romerLyStar β η θ ρ L ∧
      HouseholdOptimal ρ 0 u (fun _ => spilloverR β η θ ρ L)
        (fun t => β * N0 / (1 - β) * Real.exp (spilloverG β η θ ρ L * t))
        (β / ((1 - β) * η) * N0 / L)
        (fun t => β / ((1 - β) * η) * N0 / L * Real.exp (spilloverG β η θ ρ L * t))
        (fun t => β * (2 - β) / (1 - β) * romerLyStar β η θ ρ L * N0 / L *
          Real.exp (spilloverG β η θ ρ L * t)) := by
  have h1β : 0 < 1 - β := by linarith
  have hLE : 0 < romerLyStar β η θ ρ L := by unfold romerLyStar; positivity
  obtain ⟨hgdef, hgeul⟩ := spillover_g_star hβ1 hη hθ
  have hg : 0 < spilloverG β η θ ρ L := by
    rw [hgeul]; exact div_pos (by linarith [h1331.2]) hθ
  have hLEL : romerLyStar β η θ ρ L < L := by
    have : 0 < η * (L - romerLyStar β η θ ρ L) := hg
    nlinarith [(mul_pos_iff_of_pos_left hη).mp this]
  have htvc := ((equation_13_31 hθ).1 h1331).2
  rw [← hgeul] at htvc
  have hr : spilloverR β η θ ρ L = θ * spilloverG β η θ ρ L + ρ := by
    rw [hgeul]; field_simp; ring
  refine ⟨hLE, hLEL, hg, hgeul, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (spilloverG β η θ ρ L)).exp.const_mul N0
    convert h using 1
    unfold spilloverG; ring
  · field_simp
  · unfold spilloverR; field_simp; ring
  · have h2β : 0 < 2 - β := by linarith
    refine (spillover_household_bgp hconc hu (by positivity) ?_ (by rw [hr]; ring)
      (by rw [hr]; nlinarith)).2
    have hgL : spilloverG β η θ ρ L = η * (L - romerLyStar β η θ ρ L) := rfl
    unfold spilloverR
    rw [hgL]
    field_simp
    ring

/-- Non-vacuity of Proposition 13.4: `β = 1/2`, `η = θ = L = N(0) = 1`, `ρ = 1/10` and log
utility (`θ = 1`) satisfy its hypotheses: `L_E* = 11/15`, `r* = 11/30`, `g* = 4/15`. -/
theorem proposition_13_4_instance :
    romerLyStar (1 / 2) 1 1 (1 / 10) 1 = 11 / 15 ∧ spilloverR (1 / 2) 1 1 (1 / 10) 1 = 11 / 30 ∧
      spilloverG (1 / 2) 1 1 (1 / 10) 1 = 4 / 15 ∧
      HouseholdOptimal (1 / 10) 0 Real.log (fun _ => spilloverR (1 / 2) 1 1 (1 / 10) 1)
        (fun t => 1 / 2 * 1 / (1 - 1 / 2) * Real.exp (spilloverG (1 / 2) 1 1 (1 / 10) 1 * t))
        (1 / 2 / ((1 - 1 / 2) * 1) * 1 / 1)
        (fun t => 1 / 2 / ((1 - 1 / 2) * 1) * 1 / 1 *
          Real.exp (spilloverG (1 / 2) 1 1 (1 / 10) 1 * t))
        (fun t => 1 / 2 * (2 - 1 / 2) / (1 - 1 / 2) * romerLyStar (1 / 2) 1 1 (1 / 10) 1 *
          1 / 1 * Real.exp (spilloverG (1 / 2) 1 1 (1 / 10) 1 * t)) := by
  have hLE : romerLyStar (1 / 2) 1 1 (1 / 10) 1 = 11 / 15 := by unfold romerLyStar; norm_num
  have hR : spilloverR (1 / 2) 1 1 (1 / 10) 1 = 11 / 30 := by
    unfold spilloverR; rw [hLE]; norm_num
  refine ⟨hLE, hR, by unfold spilloverG; rw [hLE]; norm_num, ?_⟩
  refine (proposition_13_4 (by norm_num) (by norm_num) one_pos one_pos (by norm_num) one_pos
    one_pos strictConcaveOn_log_Ioi.concaveOn (fun y hy => ?_) ?_).2.2.2.2.2.2.2
  · rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'
  · rw [hR]; norm_num

end SpilloverBGP

section SpilloverDynamics

/-- Acemoglu, Exercise 13.16 (first step), MS p. 501: **the single ODE**. With free entry at all
dates `V` is constant, so the HJB equation gives `r(t) = (1−β)ηL_E(t)`; if consumption is
`C = κL_EN` with `κ = β(2−β)/(1−β)` (goods-market clearing), the Euler equation
`Ċ/C = (r − ρ)/θ` holds and `Ṅ = η(L − L_E)N`, then
`L̇_E/L_E = (η(1−β+θ)L_E − ρ)/θ − ηL`. From AKMM `eq_13_43`. -/
theorem exercise_13_16_ode {β η θ ρ L t LEdot : ℝ} {LE N C : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hθ : 0 < θ) (hLE : 0 < LE t) (hN : 0 < N t)
    (hC : C = fun s => β * (2 - β) / (1 - β) * LE s * N s) (hLEd : HasDerivAt LE LEdot t)
    (hNd : HasDerivAt N (η * (L - LE t) * N t) t)
    (heuler : HasDerivAt C (C t * ((1 - β) * η * LE t - ρ) / θ) t) :
    LEdot / LE t = (η * (1 - β + θ) * LE t - ρ) / θ - η * L := by
  have h1β : 0 < 1 - β := by linarith
  have hκ : β * (2 - β) / (1 - β) ≠ 0 := by
    have : 0 < 2 - β := by linarith
    positivity
  exact eq_13_43 (φ := β) hκ hθ hLE hN hC hLEd hNd (by
    convert heuler using 2; ring)

/-- Acemoglu, Exercise 13.16 and MS p. 488 ("no transitional dynamics"; the text's pointer to
Exercise 13.17 should be to Exercise 13.16). If `L_E > 0` solves the ODE of
`exercise_13_16_ode` on `[0, ∞)`, `M` is the market discount factor (`Ṁ = −r M`,
`r = (1−β)ηL_E`), `N` follows (13.24), and the TVC `M(T)VN(T) → 0` holds for the constant
blueprint value `V > 0` (household wealth is `VN`), then `L_E(t) = L_E*` for all `t ≥ 0`: the
economy is on the BGP from date 0. From AKMM `romer_footnote_33`. -/
theorem exercise_13_16 {β η θ ρ L V : ℝ} {LE M N : ℝ → ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hθ : 0 < θ) (hρ : 0 < ρ) (hL : 0 < L) (hV : 0 < V) (hpos : ∀ t, 0 ≤ t → 0 < LE t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt LE (LE t * ((η * (1 - β + θ) * LE t - ρ) / θ - η * L)) t)
    (hM : ∀ t, 0 ≤ t → 0 < M t) (hN : ∀ t, 0 ≤ t → 0 < N t)
    (hMd : ∀ t, 0 ≤ t → HasDerivAt M (-((1 - β) * η * LE t) * M t) t)
    (hNd : ∀ t, 0 ≤ t → HasDerivAt N (η * (L - LE t) * N t) t)
    (htvc : Tendsto (fun T => M T * V * N T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → LE t = romerLyStar β η θ ρ L :=
  romer_footnote_33 hβ1 hη hθ hρ hL hV hpos hode hM hN
    (fun t ht => by convert hMd t ht using 2; ring) hNd htvc

/-- Acemoglu, Exercise 13.16 (TVC), MS p. 501: on the BGP household wealth is
`a(T) = a₀e^{g*T}` (`a₀ > 0`) and `r* = θg* + ρ`, so the TVC `e^{−r*T}a(T) → 0` holds iff
`(1−θ)g* < ρ`, which under `θ > 0` is the left inequality of (13.31) (`equation_13_31`). AKMM
`romer_tvc_iff`. -/
theorem exercise_13_16_tvc {β η θ ρ L a0 : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (ha0 : 0 < a0) :
    Tendsto (fun T => Real.exp (-spilloverR β η θ ρ L * T) *
        (a0 * Real.exp (spilloverG β η θ ρ L * T))) atTop (𝓝 0) ↔
      (1 - θ) * spilloverR β η θ ρ L < ρ := by
  have hr : spilloverR β η θ ρ L = θ * spilloverG β η θ ρ L + ρ := by
    rw [(spillover_g_star hβ1 hη hθ).2]; field_simp; ring
  rw [hr, romer_tvc_iff ha0]
  have e : θ * ((1 - θ) * spilloverG β η θ ρ L - ρ) =
      (1 - θ) * (θ * spilloverG β η θ ρ L + ρ) - ρ := by ring
  constructor <;> intro h
  · nlinarith [mul_pos hθ (sub_pos.mpr h)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hc)]

end SpilloverDynamics

section SpilloverPlanner

/-- Acemoglu, Exercise 13.17 (static part), MS p. 501: per variety the planner maximises net
output `(1−β)⁻¹L_E^βx^{1−β} − (1−β)x` at `x^S = (1/(1−β))^{1/β}L_E = (1−β)^{−1/β}L_E`, and with
every variety there consumption is `C = M L_EN` with `M = β(1−β)^{−1/β}`. From AKMM
`eq_13_A_16`, `eq_13_A_17`. -/
theorem exercise_13_17_static {β LE N x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hLE : 0 < LE)
    (hx : 0 ≤ x) :
    1 / (1 - β) * LE ^ β * x ^ (1 - β) - (1 - β) * x ≤
        1 / (1 - β) * LE ^ β * ((1 / (1 - β)) ^ (1 / β) * LE) ^ (1 - β) -
          (1 - β) * ((1 / (1 - β)) ^ (1 / β) * LE) ∧
      (1 / (1 - β)) ^ (1 / β) = (1 - β) ^ (-(1 / β)) ∧
      1 / (1 - β) * LE ^ β * (N * ((1 / (1 - β)) ^ (1 / β) * LE) ^ (1 - β)) -
          (1 - β) * N * ((1 / (1 - β)) ^ (1 / β) * LE) =
        β * (1 - β) ^ (-(1 / β)) * LE * N := by
  have h1β : 0 < 1 - β := by linarith
  have hinv : (1 / (1 - β)) ^ (1 / β) = (1 - β) ^ (-(1 / β)) := by
    rw [one_div (1 - β), Real.inv_rpow h1β.le, Real.rpow_neg h1β.le]
  refine ⟨(eq_13_A_16 one_pos hβ0 hβ1 h1β hLE hx).1, hinv, ?_⟩
  rw [eq_13_A_17 one_pos hβ0 hβ1 h1β hLE, hinv]
  field_simp

/-- Acemoglu, Exercise 13.17 (growth), MS p. 501: the planner's Euler equation gives
`Ċ/C = (ηL − ρ)/θ`; on a path with constant `L_E` this equals `η(L − L_E)` iff
`L_E^S = ((θ − 1)L + ρ/η)/θ`, and then `g^S = η(L − L_E^S) = (ηL − ρ)/θ`. AKMM
`romer_planner_Ly`, `eq_13_50`. -/
theorem exercise_13_17_growth {η θ ρ L LE : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : (η * L - ρ) / θ = η * (L - LE)) :
    LE = ((θ - 1) * L + ρ / η) / θ ∧ η * (L - ((θ - 1) * L + ρ / η) / θ) = (η * L - ρ) / θ :=
  ⟨romer_planner_Ly hθ hη h, eq_13_50 hθ hη⟩

/-- Acemoglu, Exercise 13.17 (optimality, no transitional dynamics), MS p. 501. With net
consumption `C = M L_EN` (`M > 0`, `exercise_13_17_static`) and `Ṅ = η(L − L_E)N`, i.e.
`Ṅ = ηLN − ηC/M`, and `(1−θ)ηL < ρ`, the path with consumption
`C(t) = (ηL − g^S)(M/η)N(0)e^{g^St}`, `g^S = (ηL − ρ)/θ` — constant `L_E = L_E^S` from date
0 — is catching-up optimal from every `N(0) > 0` against all feasible paths. AKMM
`romer_planner_optimal`. -/
theorem exercise_13_17_optimal {θ ρ η L M N0 : ℝ} {u : ℝ → ℝ} {N' c' : ℝ → ℝ} (hθ : 0 < θ)
    (hη : 0 < η) (hM : 0 < M) (hN0 : 0 < N0) (hbound : (1 - θ) * η * L < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hN' : ∀ t, 0 ≤ t → 0 ≤ N' t) (hc' : ∀ t, 0 ≤ t → 0 < c' t)
    (hcc' : ContinuousOn c' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (η * L * N' t - η * c' t / M) t) (h0 : N' 0 = N0) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u ((η * L - (η * L - ρ) / θ) *
        (M / η * N0 * Real.exp ((η * L - ρ) / θ * t)))) + ε :=
  romer_planner_optimal hθ hη hM hN0 hbound hconc hu hN' hc' hcc' hNd' h0

/-- Acemoglu, Exercise 13.17 and MS p. 488: **the equilibrium grows too slowly**. If
`0 < β < 1`, `θ > 0` and `ρ < ηL`, then `g* = η(L − L_E*) < g^S = (ηL − ρ)/θ`. AKMM
`romer_planner_growth_gt`. -/
theorem exercise_13_17_gt {β η θ ρ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hθ : 0 < θ) (hL : 0 < L) (hρL : ρ < η * L) :
    spilloverG β η θ ρ L < (η * L - ρ) / θ := by
  rw [(spillover_g_star hβ1 hη hθ).1]
  exact romer_planner_growth_gt hβ0 hβ1 hθ hη hL hρL

end SpilloverPlanner

end Acemoglu.ExpandingVariety
