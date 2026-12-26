/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.InvestmentSpecific

/-! # Growth with externalities: Romer (1986) (Acemoglu, §11.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.4 (MS pp. 430–434). Firms
produce `Y_i = F(K_i, A L_i)` with CRS `F`, and knowledge is `A = BK` (11.36), external to firms.

* Technology: `F(K, BKL) = K f̃(L)` with `f̃(L) = F(1, BL)` (`equation_11_36`,
  `romer_crs_intensive`), output per worker `k f̃(L)` (`romer_output_per_worker`).
* Factor prices (11.37)–(11.38): `w = K f̃'(L)` (`equation_11_37`) and
  `R = f̃(L) − L f̃'(L)` (`equation_11_38`).
* Scale effect: `d/dL[f̃ − Lf̃'] = −Lf̃'' > 0` (`romer_scale_effect`), so the return is strictly
  increasing in `L` (`romer_scale_effect_mono`).
* (11.39) (`equation_11_39`); Proposition 11.5: under (11.40)–(11.41), the path with capital,
  output and consumption growing at `g*` is an equilibrium, with the household optimal at
  `r = R − δ` and the wage path `w = K f̃'(L) ≠ 0` (`proposition_11_5`); every path satisfying
  the Euler equation and the transversality condition is this one (`proposition_11_5_unique`;
  the general solution of the capital equation `romer_capital_general`, from AKMM
  `ak_footnote_24_general`).
* The planner: Euler equation (`romer_planner_euler`, from AKMM `eq_13_19`) and optimality of
  growth at `g^S = (f̃(L) − δ − ρ)/θ` (`romer_planner_optimal`, from AKMM `ak_optimal`).
  This needs `(1 − θ)(f̃(L) − δ) < ρ`, which (11.41) does not give.
* Proposition 11.6, corrected: `g* < g^S` and, with strictly concave utility, the equilibrium
  is not optimal for the planner (`proposition_11_6`; log utility satisfies its utility
  hypotheses, `romer_log_utility`). As printed (only (11.40)–(11.41)) it is
  false: the planner's candidate has negative consumption and feasible paths have unbounded
  utility (`proposition_11_6_printed_false`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set MeasureTheory
open Acemoglu.NeoclassicalGrowth

section RomerTechnology

/-- Acemoglu, MS p. 431: the normalised production function `f̃(L) = F(1, BL)`. -/
noncomputable def romerFtilde (F : ℝ → ℝ → ℝ) (B L : ℝ) : ℝ := F 1 (B * L)

/-- Constant returns to scale give the intensive form `F(K, N) = K F(1, N/K)` for `K > 0`. -/
theorem romer_crs_intensive {F : ℝ → ℝ → ℝ} {K N : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K) :
    F K N = K * F 1 (N / K) := by
  have h := hF K 1 (N / K) hK
  rwa [mul_one, mul_div_cancel₀ _ hK.ne'] at h

/-- Acemoglu, (11.36) and MS p. 431: with `A = BK` and CRS, aggregate output is
`F(K, BKL) = K f̃(L)`. -/
theorem equation_11_36 {F : ℝ → ℝ → ℝ} {B K L : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K) :
    F K (B * K * L) = K * romerFtilde F B L := by
  rw [romer_crs_intensive hF hK, romerFtilde]
  congr 2
  field_simp

/-- Acemoglu, MS p. 432: output per worker is `y = k f̃(L)` with `k = K/L`. -/
theorem romer_output_per_worker {F : ℝ → ℝ → ℝ} {B K L : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K) :
    F K (B * K * L) / L = K / L * romerFtilde F B L := by
  rw [equation_11_36 hF hK]; ring

/-- Acemoglu, (11.37), MS p. 432: **the wage**. With knowledge `A = BK` taken as given by firms,
the marginal product of labour `∂F(K, Aℓ)/∂ℓ` at `ℓ = L` is `K f̃'(L)`, where
`f̃'(L) = B ∂₂F(1, BL)`. -/
theorem equation_11_37 {F : ℝ → ℝ → ℝ} {B K L φ1 : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K)
    (hφ : HasDerivAt (fun x => F 1 x) φ1 (B * L)) :
    HasDerivAt (fun ℓ => romerFtilde F B ℓ) (B * φ1) L ∧
      HasDerivAt (fun ℓ => F K (B * K * ℓ)) (K * (B * φ1)) L := by
  have hin : HasDerivAt (fun ℓ => B * ℓ) B L := by simpa using (hasDerivAt_id L).const_mul B
  have h1 : HasDerivAt (fun ℓ => romerFtilde F B ℓ) (φ1 * B) L := hφ.comp L hin
  refine ⟨h1.congr_deriv (by ring), ?_⟩
  have e : (fun ℓ => F K (B * K * ℓ)) = fun ℓ => K * romerFtilde F B ℓ := by
    funext ℓ
    rw [romer_crs_intensive hF hK, romerFtilde]
    congr 2
    field_simp
  rw [e]
  exact (h1.const_mul K).congr_deriv (by ring)

/-- Acemoglu, (11.38), MS p. 432: **the rental rate**. With `A = BK` taken as given, the
marginal product of capital `∂F(k, AL)/∂k` at `k = K` is `R = f̃(L) − L f̃'(L)`, constant. -/
theorem equation_11_38 {F : ℝ → ℝ → ℝ} {B K L φ1 : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K)
    (hφ : HasDerivAt (fun x => F 1 x) φ1 (B * L)) :
    HasDerivAt (fun k => F k (B * K * L)) (romerFtilde F B L - L * (B * φ1)) K := by
  set c := B * K * L
  have hpt : c * K⁻¹ = B * L := by simp only [c]; field_simp
  have hφ' : HasDerivAt (fun x => F 1 x) φ1 (c * K⁻¹) := by rw [hpt]; exact hφ
  have hin : HasDerivAt (fun k => c * k⁻¹) (c * -(K ^ 2)⁻¹) K :=
    (hasDerivAt_inv hK.ne').const_mul c
  have hprod := (hasDerivAt_id K).mul (hφ'.comp K hin)
  have heq : (fun k => F k c) =ᶠ[𝓝 K] fun k => id k * F 1 (c * k⁻¹) := by
    filter_upwards [Ioi_mem_nhds hK] with k hk
    rw [romer_crs_intensive hF hk, div_eq_mul_inv]
    rfl
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [id, Function.comp_apply, romerFtilde]
  rw [hpt]
  simp only [c]
  field_simp
  ring

/-- Acemoglu, MS p. 433: **the scale effect**. If `f̃` has derivative `f̃'` and `f̃'` has
derivative `f̃'' < 0` at `L > 0`, then `d/dL[f̃(L) − Lf̃'(L)] = −Lf̃''(L) > 0`. -/
theorem romer_scale_effect {ft ftd : ℝ → ℝ} {L f2 : ℝ} (hL : 0 < L)
    (h1 : HasDerivAt ft (ftd L) L) (h2 : HasDerivAt ftd f2 L) (hf2 : f2 < 0) :
    HasDerivAt (fun ℓ => ft ℓ - ℓ * ftd ℓ) (-L * f2) L ∧ 0 < -L * f2 := by
  refine ⟨(h1.sub ((hasDerivAt_id L).mul h2)).congr_deriv (by simp only [id]; ring), ?_⟩
  nlinarith

/-- Acemoglu, MS p. 433: with `f̃'' < 0` on `(0, ∞)`, the return `f̃(L) − Lf̃'(L)` (hence the
growth rate (11.39)) is strictly increasing in `L`. -/
theorem romer_scale_effect_mono {ft ftd ftdd : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAt ft (ftd x) x) (h2 : ∀ x, 0 < x → HasDerivAt ftd (ftdd x) x)
    (hneg : ∀ x, 0 < x → ftdd x < 0) :
    StrictMonoOn (fun ℓ => ft ℓ - ℓ * ftd ℓ) (Ioi 0) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun ℓ => ft ℓ - ℓ * ftd ℓ) (-x * ftdd x) x :=
    fun x hx => (romer_scale_effect hx (h1 x hx) (h2 x hx) (hneg x hx)).1
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]
  exact (romer_scale_effect hx (h1 x hx) (h2 x hx) (hneg x hx)).2

end RomerTechnology

section RomerEquilibrium

/-- Acemoglu, (11.39), MS p. 432: the equilibrium growth rate
`g* = (f̃(L) − Lf̃'(L) − δ − ρ)/θ`, written with `ft = f̃(L)` and `ftd = f̃'(L)`. -/
noncomputable def romerGStar (ft L ftd δ ρ θ : ℝ) : ℝ := (ft - L * ftd - δ - ρ) / θ

/-- Acemoglu, MS p. 433: the planner's growth rate `g^S = (f̃(L) − δ − ρ)/θ`. -/
noncomputable def romerGPlanner (ft δ ρ θ : ℝ) : ℝ := (ft - δ - ρ) / θ

/-- Acemoglu, (11.39), MS p. 432: the Euler equation `θg = r − ρ` at the constant market return
`r = R − δ = f̃(L) − Lf̃'(L) − δ` gives `g = g*`. -/
theorem equation_11_39 {ft L ftd δ ρ θ g : ℝ} (hθ : 0 < θ)
    (heuler : θ * g = (ft - L * ftd - δ) - ρ) : g = romerGStar ft L ftd δ ρ θ := by
  unfold romerGStar; rw [eq_div_iff hθ.ne']; linarith

/-- Under (11.41), `g* < r = f̃ − Lf̃' − δ` and `f̃ − δ − g* > 0` (given `Lf̃' ≥ 0`). -/
theorem romer_gstar_facts {ft L ftd δ ρ θ : ℝ} (hθ : 0 < θ) (hLftd : 0 ≤ L * ftd)
    (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) :
    θ * romerGStar ft L ftd δ ρ θ = (ft - L * ftd - δ) - ρ ∧
      romerGStar ft L ftd δ ρ θ < ft - L * ftd - δ ∧ 0 < ft - δ - romerGStar ft L ftd δ ρ θ := by
  have he : θ * romerGStar ft L ftd δ ρ θ = (ft - L * ftd - δ) - ρ := by
    unfold romerGStar; field_simp
  have hlt : romerGStar ft L ftd δ ρ θ < ft - L * ftd - δ := by
    by_contra h
    push Not at h
    nlinarith
  exact ⟨he, hlt, by linarith⟩

/-- Acemoglu, Proposition 11.5, MS pp. 432–433 (existence). Let `θ, L, K(0) > 0`,
`f̃'(L) > 0`, and (11.40)–(11.41) hold. The path `K(t) = K(0)e^{g*t}`,
`C(t) = (f̃(L) − δ − g*)K(t)` has positive growth and positive consumption, satisfies the
resource constraint `K̇ = f̃(L)K − δK − C`, has `C` (and output `f̃(L)K`) growing at `g*`, and is
optimal for the household (per-capita assets `K/L`, consumption `C/L`) at the return
`r = f̃ − Lf̃' − δ` and the wage path `w(t) = K(t)f̃'(L)`. -/
theorem proposition_11_5 {ft L ftd δ ρ θ K0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hK0 : 0 < K0) (hftd : 0 < ftd) (h40 : 0 < ft - L * ftd - δ - ρ)
    (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := romerGStar ft L ftd δ ρ θ
    let K := fun t => K0 * Real.exp (g * t)
    let C := fun t => (ft - δ - g) * K t
    0 < g ∧ (∀ t, 0 < C t) ∧ (∀ t, HasDerivAt K (ft * K t - δ * K t - C t) t) ∧
      (∀ t, HasDerivAt C (g * C t) t) ∧ (∀ t, HasDerivAt (fun s => ft * K s) (g * (ft * K t)) t) ∧
      HouseholdOptimal ρ 0 u (fun _ => ft - L * ftd - δ) (fun t => K t * ftd) (K0 / L)
        (fun t => K t / L) (fun t => C t / L) := by
  intro g K C
  obtain ⟨he, hlt, hm⟩ : θ * g = (ft - L * ftd - δ) - ρ ∧ g < ft - L * ftd - δ ∧
      0 < ft - δ - g := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  have hKd : ∀ t, HasDerivAt K (g * K t) t := fun t =>
    (((hasDerivAt_id' t).const_mul g).exp.const_mul K0).congr_deriv (by simp only [K]; ring)
  have hKpos : ∀ t, 0 < K t := fun t => mul_pos hK0 (Real.exp_pos _)
  refine ⟨div_pos h40 hθ, fun t => mul_pos hm (hKpos t),
    fun t => (hKd t).congr_deriv (by simp only [C]; ring),
    fun t => ((hKd t).const_mul (ft - δ - g)).congr_deriv (by simp only [C]; ring),
    fun t => ((hKd t).const_mul ft).congr_deriv (by ring), ?_⟩
  have ha : (fun t => K t / L) = fun s => (K0 / L) * Real.exp (g * s) := by
    funext s; simp only [K]; ring
  have hc : (fun t => C t / L) = fun s => ((ft - δ - g) * K0 / L) * Real.exp (g * s) := by
    funext s; simp only [C, K]; ring
  rw [ha, hc]
  refine investSpecific_household_exp hconc hu (div_pos (mul_pos hm hK0) hL) he hlt
    (fun t _ => ?_)
  simp only [K]
  have := hL.ne'
  field_simp
  ring

/-- The general solution of `K̇ = bK − c₀e^{qt}` (`b ≠ q`) on `[0, ∞)`:
`K(t) = (K(0) − c₀/(b − q))e^{bt} + c₀/(b − q)e^{qt}` (AKMM `ak_footnote_24_general` with
`A = ρ = b`, `δ = 0`, `σ = 1`, `n = q`). -/
theorem romer_capital_general {b q c0 : ℝ} {K : ℝ → ℝ} (hbq : b - q ≠ 0)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K (b * K t - Real.exp (q * t) * c0) t) :
    ∀ t, 0 ≤ t → K t = (K 0 - c0 / (b - q)) * Real.exp (b * t) +
      c0 / (b - q) * Real.exp (q * t) := by
  have hg : AKMM.Growth.akG b 0 b 1 = 0 := by unfold AKMM.Growth.akG; ring
  have hm : b - 0 - q - AKMM.Growth.akG b 0 b 1 ≠ 0 := by rw [hg]; simpa using hbq
  have h := AKMM.Growth.ak_footnote_24_general (A := b) (δ := 0) (ρ := b) (σ := 1) (n := q)
    (c0 := c0) hm
    (fun t ht => (hK t ht).congr_deriv (by rw [hg]; ring_nf))
  intro t ht
  rw [h t ht, hg]
  ring_nf

/-- Acemoglu, Proposition 11.5 and Exercise 11.16, MS pp. 433, 439: **no transitional
dynamics**. Let `θ, L > 0`, `f̃'(L) > 0` and (11.41). If consumption satisfies the household's
Euler equation `Ċ = ((r − ρ)/θ)C` with `r = f̃ − Lf̃' − δ` and `C(0) > 0`, capital satisfies
`K̇ = (f̃(L) − δ)K − C`, and the transversality condition `e^{−ρT}u'(c)a → 0` holds for
`c = C/L`, `a = K/L`, then `C(0) = (f̃ − δ − g*)K(0)` and `K(t) = K(0)e^{g*t}`. -/
theorem proposition_11_5_unique {ft L ftd δ ρ θ : ℝ} {K C : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) (hC0 : 0 < C 0)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt C ((ft - L * ftd - δ - ρ) / θ * C t) t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((ft - δ) * K t - C t) t)
    (htvc : Tendsto (fun T => Real.exp (-ρ * T) * (C T / L) ^ (-θ) * (K T / L)) atTop (𝓝 0)) :
    C 0 = (ft - δ - romerGStar ft L ftd δ ρ θ) * K 0 ∧
      ∀ t, 0 ≤ t → K t = K 0 * Real.exp (romerGStar ft L ftd δ ρ θ * t) := by
  set g := romerGStar ft L ftd δ ρ θ with hgdef
  obtain ⟨he, hlt, hm⟩ : θ * g = (ft - L * ftd - δ) - ρ ∧ g < ft - L * ftd - δ ∧
      0 < ft - δ - g := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  have hCexp : ∀ t, 0 ≤ t → C t = Real.exp (g * t) * C 0 := fun t ht =>
    SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt rfl (fun s hs => heuler s hs) ht
  have hgen := romer_capital_general (b := ft - δ) (q := g) (c0 := C 0) hm.ne'
    (fun t ht => (hK t ht).congr_deriv (by rw [hCexp t ht]))
  set m := ft - δ - g
  set Ξ := K 0 - C 0 / m
  set r := ft - L * ftd - δ
  set M := (C 0 / L) ^ (-θ) / L
  have hM : 0 < M := by positivity
  have hform : ∀ T, 0 ≤ T → Real.exp (-ρ * T) * (C T / L) ^ (-θ) * (K T / L) =
      M * (Ξ * Real.exp ((L * ftd) * T)) + M * (C 0 / m) * Real.exp ((g - r) * T) :=
    fun T hT => by
      rw [hgen T hT, hCexp T hT,
        show Real.exp (g * T) * C 0 / L = (C 0 / L) * Real.exp (g * T) by ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      have e1 : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp ((ft - δ) * T) =
          Real.exp ((L * ftd) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        simp only [r] at he; linear_combination (-T) * he
      have e2 : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp (g * T) =
          Real.exp ((g - r) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        simp only [r] at he ⊢; linear_combination (-T) * he
      rw [← e1, ← e2]
      simp only [M]
      have := hL.ne'
      field_simp
  have hsec : Tendsto (fun T => M * (C 0 / m) * Real.exp ((g - r) * T)) atTop (𝓝 0) :=
    investSpecific_const_mul_exp_tendsto (by linarith)
  have hfirst : Tendsto (fun T => M * (Ξ * Real.exp ((L * ftd) * T))) atTop (𝓝 0) := by
    have h := htvc.sub hsec
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [hform T hT]; ring
  have hΞ : Ξ = 0 := by
    have hdec : Tendsto (fun T => Real.exp (-(L * ftd) * T)) atTop (𝓝 0) := by
      simpa using investSpecific_const_mul_exp_tendsto (C := 1)
        (by nlinarith [mul_pos hL hftd] : -(L * ftd) < 0)
    have h := (hfirst.mul hdec).div_const M
    rw [zero_mul, zero_div] at h
    have hconst : (fun T => M * (Ξ * Real.exp ((L * ftd) * T)) * Real.exp (-(L * ftd) * T) / M) =
        fun _ => Ξ := by
      funext T
      have : Real.exp ((L * ftd) * T) * Real.exp (-(L * ftd) * T) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [show M * (Ξ * Real.exp ((L * ftd) * T)) * Real.exp (-(L * ftd) * T) / M =
          Ξ * (Real.exp ((L * ftd) * T) * Real.exp (-(L * ftd) * T)) * (M / M) by ring,
        div_self hM.ne', this]
      ring
    rw [hconst] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hC0K : C 0 = m * K 0 := by
    have : K 0 - C 0 / m = 0 := hΞ
    field_simp at this
    linarith
  refine ⟨hC0K, fun t ht => ?_⟩
  rw [hgen t ht]
  rw [hΞ, hC0K]
  field_simp
  ring

end RomerEquilibrium

section RomerPlanner

/-- Acemoglu, MS p. 433: **the planner's Euler equation**. With the present-value costate
`μ = e^{−ρt}c^{−θ}` (the current-value condition `Ĥ_c = 0`) and `μ̇ = −μ(f̃(L) − δ)` (the
current-value condition `Ĥ_k = ρμ̂ − dμ̂/dt`), consumption grows at `g^S = (f̃(L) − δ − ρ)/θ`
(AKMM `eq_13_19` with `n = 0`, `A = f̃(L)`). -/
theorem romer_planner_euler {ft δ ρ θ t cdot : ℝ} {c μ : ℝ → ℝ} (hθ : 0 < θ) (hc : 0 < c t)
    (hcd : HasDerivAt c cdot t) (hfoc : ∀ s, Real.exp (-ρ * s) * c s ^ (-θ) = μ s)
    (hcost : HasDerivAt μ (-(μ t * (ft - δ))) t) :
    cdot / c t = romerGPlanner ft δ ρ θ :=
  AKMM.Growth.eq_13_19 (n := 0) hθ hc hcd (fun s => by rw [← hfoc s]; simp) hcost

/-- Acemoglu, MS p. 433: **the planner's optimum**, with the bounded-utility condition
`(1 − θ)(f̃(L) − δ) < ρ` (not implied by (11.41)). The path `k(t) = k₀e^{g^S t}`,
`c(t) = (f̃(L) − δ − g^S)k(t)` is catching-up optimal against every path from `k₀` with
`k̇ = (f̃(L) − δ)k − c`, `k ≥ 0` and positive continuous consumption (AKMM `ak_optimal` with
`A = f̃(L)`, `n = 0`). -/
theorem romer_planner_optimal {ft δ ρ θ k0 : ℝ} {u k' c' : ℝ → ℝ} (hθ : 0 < θ) (hk0 : 0 < k0)
    (hplanner : (1 - θ) * (ft - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hk' : ∀ t, 0 ≤ t → 0 ≤ k' t) (hc' : ∀ t, 0 ≤ t → 0 < c' t)
    (hcc' : ContinuousOn c' (Ici 0))
    (hkd' : ∀ t, 0 ≤ t → HasDerivAt k' ((ft - δ) * k' t - c' t) t) (h0 : k' 0 = k0) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        u ((ft - δ - romerGPlanner ft δ ρ θ) * (k0 * Real.exp (romerGPlanner ft δ ρ θ * t)))) +
        ε := by
  have h := AKMM.Growth.ak_optimal (A := ft) (δ := δ) (ρ := ρ) (σ := θ) (n := 0) hθ hk0
    (by nlinarith) hconc hu hk' hc'
    hcc' (fun t ht => (hkd' t ht).congr_deriv (by ring)) h0
  have e : AKMM.Growth.akG ft δ ρ θ = romerGPlanner ft δ ρ θ := rfl
  simp only [sub_zero, e] at h
  exact h

/-- Under the planner's condition `(1 − θ)(f̃(L) − δ) < ρ`, consumption on the planner's path is
positive: `f̃(L) − δ − g^S > 0`. -/
theorem romer_planner_ratio_pos {ft δ ρ θ : ℝ} (hθ : 0 < θ) (hplanner : (1 - θ) * (ft - δ) < ρ) :
    0 < ft - δ - romerGPlanner ft δ ρ θ := by
  have h := (AKMM.Growth.ak_bounded_iff (A := ft) (δ := δ) (ρ := ρ) (n := 0) hθ).1.mp
    (by nlinarith)
  rw [sub_zero] at h
  exact h

/-- Non-vacuity of the utility hypotheses of `proposition_11_6`: log utility (`θ = 1`) is
strictly concave on `(0, ∞)` with `u'(y) = y^{−1}`. -/
theorem romer_log_utility :
    StrictConcaveOn ℝ (Ioi 0) Real.log ∧ ∀ y : ℝ, 0 < y → HasDerivAt Real.log (y ^ (-(1 : ℝ))) y :=
  ⟨strictConcaveOn_log_Ioi, fun y hy => by
    rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'⟩

/-- Acemoglu, Proposition 11.6, MS pp. 433–434, **corrected** (with the planner's condition
`(1 − θ)(f̃(L) − δ) < ρ`, and strictly concave utility). The equilibrium grows more slowly than
the planner's optimum, `g* < g^S`, and the equilibrium allocation (consumption
`(f̃ − δ − g*)k₀e^{g*t}`) is not optimal for the planner: it is not catching-up optimal against
all feasible paths. The proof compares it with the planner's path and with the midpoint of the
two, which strict concavity makes strictly better than the average on `[0, 1]`. -/
theorem proposition_11_6 {ft L ftd δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hk0 : 0 < k0) (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ)
    (hplanner : (1 - θ) * (ft - δ) < ρ) (hsc : StrictConcaveOn ℝ (Ioi 0) u)
    (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    romerGStar ft L ftd δ ρ θ < romerGPlanner ft δ ρ θ ∧
      ¬ ∀ k' c' : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ k' t) → (∀ t, 0 ≤ t → 0 < c' t) →
        ContinuousOn c' (Ici 0) → (∀ t, 0 ≤ t → HasDerivAt k' ((ft - δ) * k' t - c' t) t) →
        k' 0 = k0 → ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
          (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u ((ft - δ - romerGStar ft L ftd δ ρ θ) *
            (k0 * Real.exp (romerGStar ft L ftd δ ρ θ * t)))) + ε := by
  set gE := romerGStar ft L ftd δ ρ θ
  set gS := romerGPlanner ft δ ρ θ
  obtain ⟨-, -, hmE⟩ : θ * gE = (ft - L * ftd - δ) - ρ ∧ gE < ft - L * ftd - δ ∧
      0 < ft - δ - gE := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  have hmS : 0 < ft - δ - gS := romer_planner_ratio_pos hθ hplanner
  have hglt : gE < gS := by
    simp only [gE, gS, romerGStar, romerGPlanner]
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos hL hftd]) hθ
  refine ⟨hglt, fun hopt => ?_⟩
  -- the two exponential paths and their midpoint
  set kE := fun t => k0 * Real.exp (gE * t)
  set cE := fun t => (ft - δ - gE) * kE t
  set kS := fun t => k0 * Real.exp (gS * t)
  set cS := fun t => (ft - δ - gS) * kS t
  set cM := fun t => (cE t + cS t) / 2
  have hpath : ∀ g t, HasDerivAt (fun s => k0 * Real.exp (g * s))
      ((ft - δ) * (k0 * Real.exp (g * t)) - (ft - δ - g) * (k0 * Real.exp (g * t))) t :=
    fun g t => (((hasDerivAt_id' t).const_mul g).exp.const_mul k0).congr_deriv (by ring)
  have hcE : ∀ t, 0 < cE t := fun t => mul_pos hmE (mul_pos hk0 (Real.exp_pos _))
  have hcS : ∀ t, 0 < cS t := fun t => mul_pos hmS (mul_pos hk0 (Real.exp_pos _))
  have hcM : ∀ t, 0 < cM t := fun t => by simp only [cM]; linarith [hcE t, hcS t]
  have hcEc : Continuous cE := by simp only [cE, kE]; fun_prop
  have hcSc : Continuous cS := by simp only [cS, kS]; fun_prop
  have hcMc : Continuous cM := by simp only [cM]; fun_prop
  have hint : ∀ c : ℝ → ℝ, Continuous c → (∀ t, 0 < c t) →
      Continuous (fun t => Real.exp (-ρ * t) * u (c t)) := fun c hc hpos => by
    refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun t => ?_)
    exact (hu (c t) (hpos t)).continuousAt.comp hc.continuousAt
  have hEi := hint cE hcEc hcE
  have hSi := hint cS hcSc hcS
  have hMi := hint cM hcMc hcM
  -- the gap from strict concavity
  set D := fun t => Real.exp (-ρ * t) * u (cM t) -
    (Real.exp (-ρ * t) * u (cE t) + Real.exp (-ρ * t) * u (cS t)) / 2
  have hDc : Continuous D := by simp only [D]; exact hMi.sub ((hEi.add hSi).div_const 2)
  have hmid : ∀ t, cM t = (1 / 2 : ℝ) • cE t + (1 / 2 : ℝ) • cS t := fun t => by
    simp only [cM, smul_eq_mul]; ring
  have hD0 : ∀ t, 0 ≤ D t := fun t => by
    have h := hsc.concaveOn.2 (show cE t ∈ Ioi 0 from hcE t) (show cS t ∈ Ioi 0 from hcS t)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid t, smul_eq_mul, smul_eq_mul] at h
    have he := Real.exp_pos (-ρ * t)
    simp only [D]
    nlinarith
  have hne : cE 0 ≠ cS 0 := by
    simp only [cE, cS, kE, kS, mul_zero, Real.exp_zero, mul_one]
    intro h
    have := mul_right_cancel₀ hk0.ne' h
    linarith
  have hDpos : 0 < D 0 := by
    have h := hsc.2 (show cE 0 ∈ Ioi 0 from hcE 0) (show cS 0 ∈ Ioi 0 from hcS 0) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [← hmid 0, smul_eq_mul, smul_eq_mul] at h
    simp only [D, mul_zero, Real.exp_zero, one_mul]
    linarith
  set gap := ∫ t in (0 : ℝ)..1, D t
  have hgap : 0 < gap := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := D) zero_lt_one continuousOn_const hDc.continuousOn
      (fun t _ => hD0 t) ⟨0, by simp, hDpos⟩
    simpa using h
  have hbig : ∀ T, 1 ≤ T → (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cE t)) / 2 +
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cS t)) / 2 + gap ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cM t) := fun T hT => by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hDc.intervalIntegrable 0 1) (hDc.intervalIntegrable 1 T)
    have hnn : 0 ≤ ∫ t in (1 : ℝ)..T, D t := intervalIntegral.integral_nonneg hT fun t _ => hD0 t
    have hlin : ∫ t in (0 : ℝ)..T, D t = (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cM t)) -
        ((∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cE t)) +
          (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cS t))) / 2 := by
      have hsum : Continuous (fun t => (Real.exp (-ρ * t) * u (cE t) +
          Real.exp (-ρ * t) * u (cS t)) / 2) := (hEi.add hSi).div_const 2
      simp only [D]
      rw [intervalIntegral.integral_sub (hMi.intervalIntegrable 0 T)
        (hsum.intervalIntegrable 0 T), intervalIntegral.integral_div,
        intervalIntegral.integral_add (hEi.intervalIntegrable 0 T) (hSi.intervalIntegrable 0 T)]
    linarith
  -- the three catching-up comparisons
  have h1 := romer_planner_optimal (k' := kE) (c' := cE) hθ hk0 hplanner hsc.concaveOn hu
    (fun t _ => (mul_pos hk0 (Real.exp_pos _)).le) (fun t _ => hcE t) hcEc.continuousOn
    (fun t _ => hpath gE t) (by simp [kE])
  have h2 := hopt kS cS (fun t _ => (mul_pos hk0 (Real.exp_pos _)).le) (fun t _ => hcS t)
    hcSc.continuousOn (fun t _ => hpath gS t) (by simp [kS])
  have h3 := hopt (fun t => (kE t + kS t) / 2) cM
    (fun t _ => by have := mul_pos hk0 (Real.exp_pos (gE * t))
                   have := mul_pos hk0 (Real.exp_pos (gS * t)); simp only [kE, kS]; linarith)
    (fun t _ => hcM t) hcMc.continuousOn
    (fun t _ => (((hpath gE t).add (hpath gS t)).div_const 2).congr_deriv (by
      simp only [cM, cE, cS, kE, kS]; ring)) (by simp [kE, kS])
  obtain ⟨T, hT1, hT2, hT3, hT⟩ := ((h1 (gap / 2) (by linarith)).and ((h2 (gap / 2)
    (by linarith)).and ((h3 (gap / 2) (by linarith)).and (eventually_ge_atTop 1)))).exists
  have := hbig T hT
  linarith

/-- Acemoglu, Proposition 11.6, MS pp. 433–434, **as printed** (only (11.40)–(11.41)): false.
Take `θ = 1/2`, `δ = 0`, `f̃(L) = 1/5`, `L = 1`, `f̃'(L) = 1/10`, `ρ = 3/50` and
`u(c) = (c^{1/2} − 1)/(1/2)`. Then (11.40) and (11.41) hold, but the planner's candidate has
negative consumption, `f̃ − δ − g^S < 0`, and the feasible path `k(t) = 50e^{(3/25)t}`,
`c(t) = 4e^{(3/25)t}` (with `k̇ = f̃k − c`) has utility `∫_0^T e^{−ρt}u(c) → ∞`: there is no
utility-maximising allocation growing at `g^S`. -/
theorem proposition_11_6_printed_false :
    0 < (1 / 5 : ℝ) - 1 * (1 / 10) - 0 - 3 / 50 ∧
      (1 - 1 / 2 : ℝ) * (1 / 5 - 1 * (1 / 10) - 0) < 3 / 50 ∧
      (1 / 5 : ℝ) - 0 - romerGPlanner (1 / 5) 0 (3 / 50) (1 / 2) < 0 ∧
      (∀ t, HasDerivAt (fun s => 50 * Real.exp (3 / 25 * s))
        ((1 / 5 - 0) * (50 * Real.exp (3 / 25 * t)) - 4 * Real.exp (3 / 25 * t)) t) ∧
      Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-(3 / 50) * t) *
        (((4 * Real.exp (3 / 25 * t)) ^ (1 / 2 : ℝ) - 1) / (1 / 2))) atTop atTop := by
  refine ⟨by norm_num, by norm_num, by unfold romerGPlanner; norm_num,
    fun t => (((hasDerivAt_id' t).const_mul (3 / 25)).exp.const_mul 50).congr_deriv (by ring),
    ?_⟩
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hint : (fun t : ℝ => Real.exp (-(3 / 50) * t) *
      (((4 * Real.exp (3 / 25 * t)) ^ (1 / 2 : ℝ) - 1) / (1 / 2))) =
      fun t => 4 - 2 * Real.exp (-(3 / 50) * t) := by
    funext t
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, h4, ← Real.exp_mul]
    have : Real.exp (-(3 / 50) * t) * Real.exp (3 / 25 * t * (1 / 2)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination 4 * this
  rw [hint]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (2 : ℝ)) hT
    (continuous_const.intervalIntegrable 0 T)
    ((by fun_prop : Continuous fun t : ℝ => 4 - 2 * Real.exp (-(3 / 50) * t)).intervalIntegrable
      0 T)
    (fun t ht => by
      have : Real.exp (-(3 / 50) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  simpa [mul_comm] using hle

end RomerPlanner

end Acemoglu.EndogenousGrowth
