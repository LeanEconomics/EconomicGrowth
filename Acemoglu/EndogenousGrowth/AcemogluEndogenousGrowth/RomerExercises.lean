/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.RomerExternality

/-! # Exercises 11.15–11.19: the Romer model (Acemoglu, §11.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, Exercises 11.15–11.19
(MS pp. 439–440).

* Exercise 11.15: with Euler consumption, a consumption level too high for the capital stock
  makes capital negative in finite time (`exercise_11_15_infeasible`); any other departure from
  the balanced path violates the transversality condition (`exercise_11_15_tvc`).
* Exercise 11.16: the transversality condition holds on the equilibrium path
  (`exercise_11_16`); no transitional dynamics is `proposition_11_5_unique`.
* Exercise 11.17: with population growing at `n > 0` the market return, hence the Euler growth
  rate, rises strictly over time, so there is no balanced growth path (`exercise_11_17`).
* Exercise 11.18: a capital-income subsidy at rate `Lf̃'/(f̃ − Lf̃')`
  (`exercise_11_18_capital_subsidy`) and an investment subsidy at rate `Lf̃'/f̃`
  (`exercise_11_18_investment_subsidy`), both financed lump-sum, make the planner's path a
  competitive equilibrium.
* Exercise 11.19 (discrete time, `A = K`, `δ = 1`): the unique BGP gross growth rate
  `γ = (βR)^{1/θ}` (`exercise_11_19_unique`), positive growth iff `βR > 1`, and under
  `βR > 1`, `γ < R` the BGP path is feasible, satisfies the Euler equation and the
  transversality condition (`exercise_11_19_3`); the TVC holds iff `γ < R`
  (`exercise_11_19_tvc_iff`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set
open Acemoglu.NeoclassicalGrowth

section RomerExercises

/-- Acemoglu, Exercise 11.15, MS p. 439, first part: **`g_C > g` is not feasible**. Let
consumption follow the Euler equation `C(t) = C(0)e^{g*t}`, capital
`K̇ = (f̃(L) − δ)K − C`, with `m = f̃ − δ − g* > 0`. If `C(0) > mK(0)` (so `C/K` rises without
bound), capital becomes negative in finite time. -/
theorem exercise_11_15_infeasible {ft δ g : ℝ} {K C : ℝ → ℝ} (hm : 0 < ft - δ - g)
    (hC : ∀ t, 0 ≤ t → C t = Real.exp (g * t) * C 0)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((ft - δ) * K t - C t) t)
    (hhigh : (ft - δ - g) * K 0 < C 0) :
    ∃ T, 0 ≤ T ∧ K T < 0 := by
  have hgen := romer_capital_general (b := ft - δ) (q := g) (c0 := C 0) (by linarith)
    (fun t ht => (hK t ht).congr_deriv (by rw [hC t ht]))
  set m := ft - δ - g
  set Ξ := K 0 - C 0 / m
  have hΞ : Ξ < 0 := by
    simp only [Ξ]
    rw [sub_neg, lt_div_iff₀ hm]
    linarith
  have hgrow : Tendsto (fun T => -Ξ * Real.exp (m * T)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm)).const_mul_atTop (by linarith)
  obtain ⟨T, hT1, hT0⟩ := ((hgrow.eventually_gt_atTop (C 0 / m)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨T, hT0, ?_⟩
  rw [hgen T hT0]
  have e : Real.exp ((ft - δ) * T) = Real.exp (m * T) * Real.exp (g * T) := by
    rw [← Real.exp_add]; simp only [m]; ring_nf
  rw [e]
  have hE := Real.exp_pos (g * T)
  have : Ξ * Real.exp (m * T) + C 0 / m < 0 := by linarith
  nlinarith

/-- Acemoglu, Exercise 11.15, MS p. 439, second part: **`g_C < g` violates the transversality
condition**. Under the hypotheses of `proposition_11_5_unique`, any path with
`C(0) ≠ (f̃ − δ − g*)K(0)` (so capital asymptotically grows at `f̃ − δ`, faster than
consumption) violates the transversality condition. -/
theorem exercise_11_15_tvc {ft L ftd δ ρ θ : ℝ} {K C : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) (hC0 : 0 < C 0)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt C ((ft - L * ftd - δ - ρ) / θ * C t) t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((ft - δ) * K t - C t) t)
    (hoff : C 0 ≠ (ft - δ - romerGStar ft L ftd δ ρ θ) * K 0) :
    ¬ Tendsto (fun T => Real.exp (-ρ * T) * (C T / L) ^ (-θ) * (K T / L)) atTop (𝓝 0) :=
  fun htvc => hoff (proposition_11_5_unique hθ hL hftd h41 hC0 heuler hK htvc).1

/-- Acemoglu, Exercise 11.16, MS p. 439: **the transversality condition** holds on the
equilibrium path of Proposition 11.5: with `K = K₀e^{g*t}`, `C = (f̃ − δ − g*)K`,
`e^{−ρT}u'(C/L)(K/L) → 0` under (11.41). (No transitional dynamics:
`proposition_11_5_unique`.) -/
theorem exercise_11_16 {ft L ftd δ ρ θ K0 : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hK0 : 0 < K0)
    (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) :
    Tendsto (fun T => Real.exp (-ρ * T) *
      ((ft - δ - romerGStar ft L ftd δ ρ θ) * (K0 * Real.exp (romerGStar ft L ftd δ ρ θ * T)) /
        L) ^ (-θ) * (K0 * Real.exp (romerGStar ft L ftd δ ρ θ * T) / L)) atTop (𝓝 0) := by
  set g := romerGStar ft L ftd δ ρ θ
  obtain ⟨he, hlt, hm⟩ : θ * g = (ft - L * ftd - δ) - ρ ∧ g < ft - L * ftd - δ ∧
      0 < ft - δ - g := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  set c0 := (ft - δ - g) * K0 / L
  have hc0 : 0 < c0 := div_pos (mul_pos hm hK0) hL
  have e : ∀ T, Real.exp (-ρ * T) * ((ft - δ - g) * (K0 * Real.exp (g * T)) / L) ^ (-θ) *
      (K0 * Real.exp (g * T) / L) =
      (c0 ^ (-θ) * (K0 / L)) * Real.exp ((g - (ft - L * ftd - δ)) * T) := fun T => by
    rw [show (ft - δ - g) * (K0 * Real.exp (g * T)) / L = c0 * Real.exp (g * T) by
      simp only [c0]; ring, Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp (g * T) =
        Real.exp ((g - (ft - L * ftd - δ)) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linear_combination (-T) * he
    rw [← this]; ring
  simp only [e]
  exact investSpecific_const_mul_exp_tendsto (by linarith)

/-- Acemoglu, Exercise 11.17, MS p. 439: **population growth**. With `L(t) = L₀e^{nt}`, `n > 0`,
and `f̃'' < 0`, the market return `f̃(L(t)) − L(t)f̃'(L(t)) − δ` and hence the Euler growth rate
`(r(t) − ρ)/θ` are strictly increasing in `t`, so no path has a constant growth rate. -/
theorem exercise_11_17 {ft ftd ftdd : ℝ → ℝ} {L0 n δ ρ θ : ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAt ft (ftd x) x) (h2 : ∀ x, 0 < x → HasDerivAt ftd (ftdd x) x)
    (hneg : ∀ x, 0 < x → ftdd x < 0) (hL0 : 0 < L0) (hn : 0 < n) (hθ : 0 < θ) :
    StrictMono (fun t => (ft (L0 * Real.exp (n * t)) -
        L0 * Real.exp (n * t) * ftd (L0 * Real.exp (n * t)) - δ - ρ) / θ) ∧
      ∀ g : ℝ, ¬ ∀ t, (ft (L0 * Real.exp (n * t)) -
        L0 * Real.exp (n * t) * ftd (L0 * Real.exp (n * t)) - δ - ρ) / θ = g := by
  have hmono := romer_scale_effect_mono h1 h2 hneg
  have hsm : StrictMono (fun t => (ft (L0 * Real.exp (n * t)) -
      L0 * Real.exp (n * t) * ftd (L0 * Real.exp (n * t)) - δ - ρ) / θ) := by
    intro s t hst
    have hLs : L0 * Real.exp (n * s) < L0 * Real.exp (n * t) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hL0
    have := hmono (show L0 * Real.exp (n * s) ∈ Ioi 0 from mul_pos hL0 (Real.exp_pos _))
      (show L0 * Real.exp (n * t) ∈ Ioi 0 from mul_pos hL0 (Real.exp_pos _)) hLs
    exact div_lt_div_of_pos_right (by linarith) hθ
  refine ⟨hsm, fun g hg => ?_⟩
  have h0 := hg 0
  have h1 := hg 1
  have := hsm (zero_lt_one' ℝ)
  simp only at this
  linarith

/-- Acemoglu, Exercise 11.18, MS p. 439: **a capital-income subsidy**. With `R = f̃ − Lf̃' > 0`
and the subsidy `τ = Lf̃'/R` on the rental rate, financed by a lump-sum tax `τRK/L` per worker,
the household's return is `(1 + τ)R − δ = f̃ − δ`. Under the planner's condition
`(1 − θ)(f̃ − δ) < ρ`, the planner's path `K = K₀e^{g^S t}`, `C = (f̃ − δ − g^S)K` satisfies
the resource constraint and is optimal for the household: it is a competitive equilibrium. -/
theorem exercise_11_18_capital_subsidy {ft L ftd δ ρ θ K0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ)
    (hL : 0 < L) (hK0 : 0 < K0) (hR : 0 < ft - L * ftd)
    (hplanner : (1 - θ) * (ft - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let τ := L * ftd / (ft - L * ftd)
    let g := romerGPlanner ft δ ρ θ
    let K := fun t => K0 * Real.exp (g * t)
    let C := fun t => (ft - δ - g) * K t
    (1 + τ) * (ft - L * ftd) - δ = ft - δ ∧
      (∀ t, HasDerivAt K (ft * K t - δ * K t - C t) t) ∧
      HouseholdOptimal ρ 0 u (fun _ => (1 + τ) * (ft - L * ftd) - δ)
        (fun t => K t * ftd - τ * (ft - L * ftd) * K t / L) (K0 / L)
        (fun t => K t / L) (fun t => C t / L) := by
  intro τ g K C
  have hτ : (1 + τ) * (ft - L * ftd) = ft := by simp only [τ]; field_simp; ring
  have hm : 0 < ft - δ - g := romer_planner_ratio_pos hθ hplanner
  have he : θ * g = (ft - δ) - ρ := by simp only [g, romerGPlanner]; field_simp
  have hKd : ∀ t, HasDerivAt K (g * K t) t := fun t =>
    (((hasDerivAt_id' t).const_mul g).exp.const_mul K0).congr_deriv (by simp only [K]; ring)
  refine ⟨by rw [hτ], fun t => (hKd t).congr_deriv (by simp only [C]; ring), ?_⟩
  have ha : (fun t => K t / L) = fun s => (K0 / L) * Real.exp (g * s) := by
    funext s; simp only [K]; ring
  have hc : (fun t => C t / L) = fun s => ((ft - δ - g) * K0 / L) * Real.exp (g * s) := by
    funext s; simp only [C, K]; ring
  rw [ha, hc, hτ]
  refine investSpecific_household_exp hconc hu (div_pos (mul_pos hm hK0) hL) he (by linarith)
    (fun t _ => ?_)
  simp only [K, τ]
  have := hL.ne'
  have := hR.ne'
  field_simp
  ring

/-- Acemoglu, Exercise 11.18, MS p. 439: **an investment subsidy**. With `R = f̃ − Lf̃' > 0`,
`f̃ > 0`, and a subsidy `s = Lf̃'/f̃` to the price of capital goods (so a unit of capital costs
`1 − s`), financed by the lump-sum tax `s(K̇ + δK)/L` per worker, wealth `a = (1 − s)K/L` earns
`R/(1 − s) − δ = f̃ − δ`, and under the planner's condition the planner's path is optimal for the
household: it is a competitive equilibrium. -/
theorem exercise_11_18_investment_subsidy {ft L ftd δ ρ θ K0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ)
    (hL : 0 < L) (hK0 : 0 < K0) (hR : 0 < ft - L * ftd) (hft : 0 < ft)
    (hplanner : (1 - θ) * (ft - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let s := L * ftd / ft
    let g := romerGPlanner ft δ ρ θ
    let K := fun t => K0 * Real.exp (g * t)
    let C := fun t => (ft - δ - g) * K t
    (ft - L * ftd) / (1 - s) - δ = ft - δ ∧
      HouseholdOptimal ρ 0 u (fun _ => (ft - L * ftd) / (1 - s) - δ)
        (fun t => K t * ftd - s * (g * K t + δ * K t) / L) ((1 - s) * K0 / L)
        (fun t => (1 - s) * K t / L) (fun t => C t / L) := by
  intro s g K C
  have h1s : 1 - s = (ft - L * ftd) / ft := by simp only [s]; field_simp
  have hs : (ft - L * ftd) / (1 - s) = ft := by
    rw [h1s]; field_simp
  have hm : 0 < ft - δ - g := romer_planner_ratio_pos hθ hplanner
  have he : θ * g = (ft - δ) - ρ := by simp only [g, romerGPlanner]; field_simp
  refine ⟨by rw [hs], ?_⟩
  have ha : (fun t => (1 - s) * K t / L) = fun x => ((1 - s) * K0 / L) * Real.exp (g * x) := by
    funext x; simp only [K]; ring
  have hc : (fun t => C t / L) = fun x => ((ft - δ - g) * K0 / L) * Real.exp (g * x) := by
    funext x; simp only [C, K]; ring
  rw [ha, hc, hs]
  refine investSpecific_household_exp hconc hu (div_pos (mul_pos hm hK0) hL) he (by linarith)
    (fun t _ => ?_)
  simp only [K, s]
  have := hL.ne'
  have := hft.ne'
  field_simp
  ring

/-- Acemoglu, Exercise 11.19(3), MS p. 440: **uniqueness of the BGP growth rate**. On a BGP the
Euler equation `C_{t+1}/C_t = γ` with `γ^θ = βR` has the unique positive solution
`γ = (βR)^{1/θ}`. -/
theorem exercise_11_19_unique {β R θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (heuler : γ ^ θ = β * R) :
    γ = (β * R) ^ (1 / θ) := by
  rw [← heuler, one_div, Real.rpow_rpow_inv hγ.le hθ.ne']

/-- Acemoglu, Exercise 11.19(3), MS p. 440: **the BGP of the discrete Romer model** (`A = K`,
`δ = 1`, output `Y = Kφ` with `φ = F(1, L)`, gross return `R = F₁(1, L) ≤ φ`). With
`β ∈ (0, 1)`, `θ > 0`, `βR > 1` and `γ = (βR)^{1/θ} < R`: growth is positive (`γ > 1`), the
path `K_t = K₀γ^t`, `C_t = (φ − γ)K_t` has positive consumption, satisfies the resource
constraint `K_{t+1} = φK_t − C_t` and the Euler equation `C_t^{−θ} = βR C_{t+1}^{−θ}`, and the
transversality condition `β^t C_t^{−θ} K_{t+1} → 0`. -/
theorem exercise_11_19_3 {β θ R φ K0 : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hR : 0 < R)
    (hRφ : R ≤ φ) (hK0 : 0 < K0) (h1 : 1 < β * R) (h2 : (β * R) ^ (1 / θ) < R) :
    let γ := (β * R) ^ (1 / θ)
    let K := fun t : ℕ => K0 * γ ^ t
    let C := fun t : ℕ => (φ - γ) * K t
    1 < γ ∧ (∀ t, 0 < C t) ∧ (∀ t, K (t + 1) = φ * K t - C t) ∧
      (∀ t, C t ^ (-θ) = β * R * C (t + 1) ^ (-θ)) ∧
      Tendsto (fun t : ℕ => β ^ t * C t ^ (-θ) * K (t + 1)) atTop (𝓝 0) := by
  intro γ K C
  have hβR : 0 < β * R := mul_pos hβ hR
  have hγ1 : 1 < γ := Real.one_lt_rpow h1 (by positivity)
  have hγ : 0 < γ := by linarith
  have hγθ : γ ^ θ = β * R := by
    simp only [γ]; rw [← Real.rpow_mul hβR.le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hm : 0 < φ - γ := by linarith
  have hC : ∀ t : ℕ, C t ^ (-θ) = ((φ - γ) * K0) ^ (-θ) * ((γ ^ θ) ^ t)⁻¹ := fun t => by
    simp only [C, K]
    rw [show (φ - γ) * (K0 * γ ^ t) = ((φ - γ) * K0) * γ ^ t by ring,
      Real.mul_rpow (mul_pos hm hK0).le (pow_nonneg hγ.le t),
      Real.rpow_neg (pow_nonneg hγ.le t), ← Real.rpow_natCast_mul hγ.le, mul_comm (t : ℝ) θ,
      Real.rpow_mul_natCast hγ.le]
  refine ⟨hγ1, fun t => mul_pos hm (mul_pos hK0 (pow_pos hγ t)),
    fun t => by simp only [C, K]; ring, fun t => ?_, ?_⟩
  · rw [hC, hC, hγθ, pow_succ]
    have : 0 < (β * R) ^ t := pow_pos hβR t
    field_simp
  · have e : ∀ t : ℕ, β ^ t * C t ^ (-θ) * K (t + 1) =
        (((φ - γ) * K0) ^ (-θ) * K0 * γ) * (γ / R) ^ t := fun t => by
      rw [hC, hγθ]
      simp only [K]
      rw [mul_pow, div_pow, pow_succ]
      have : 0 < (β * R) ^ t := pow_pos hβR t
      have : 0 < R ^ t := pow_pos hR t
      field_simp
    simp only [e]
    have hlt : γ / R < 1 := (div_lt_one hR).mpr h2
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hγ hR).le hlt).const_mul
      (((φ - γ) * K0) ^ (-θ) * K0 * γ)

/-- Acemoglu, Exercise 11.19(3), MS p. 440: on the BGP, `β γ^{1−θ} = γ/R`, so the
transversality term `β^t C_t^{−θ}K_{t+1}`, proportional to `(γ/R)^t`, vanishes iff `γ < R`, i.e.
`β^{1/θ}R^{(1−θ)/θ} < 1`; and growth is positive iff `βR > 1`. -/
theorem exercise_11_19_tvc_iff {β θ R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hR : 0 < R) :
    β * ((β * R) ^ (1 / θ)) ^ (1 - θ) = (β * R) ^ (1 / θ) / R ∧
      (Tendsto (fun t : ℕ => ((β * R) ^ (1 / θ) / R) ^ t) atTop (𝓝 0) ↔
        (β * R) ^ (1 / θ) < R) ∧
      (1 < (β * R) ^ (1 / θ) ↔ 1 < β * R) := by
  have hβR : 0 < β * R := mul_pos hβ hR
  set γ := (β * R) ^ (1 / θ)
  have hγ : 0 < γ := by positivity
  have hγθ : γ ^ θ = β * R := by
    simp only [γ]; rw [← Real.rpow_mul hβR.le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_sub hγ, Real.rpow_one, hγθ]
    field_simp
  · constructor
    · intro h
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ γ / R := (one_le_div hR).mpr hge
      have hle : ∀ t : ℕ, 1 ≤ (γ / R) ^ t := fun t => one_le_pow₀ h1
      have := ge_of_tendsto' h hle
      norm_num at this
    · intro h
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hγ hR).le ((div_lt_one hR).mpr h)
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      have := Real.rpow_le_one hβR.le hle (by positivity : (0 : ℝ) ≤ 1 / θ)
      linarith
    · intro h
      exact Real.one_lt_rpow h (by positivity)

end RomerExercises

end Acemoglu.EndogenousGrowth
