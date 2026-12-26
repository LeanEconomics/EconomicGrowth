/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.AKModel

/-! # The AK model with physical and human capital (Acemoglu, §11.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.2 (MS pp. 424–426).
Output `Y = F(K, H)` with `F` neoclassical (11.21); per capita assets `a` and human capital `h`,
with the flow budget (11.22) `ȧ = (r − n)a + wh − c − i_h` and accumulation (11.23)
`ḣ = i_h − δ_h h`. The book dilutes `a` by `n` but not `h`; we carry a general dilution rate
`n_h` of human capital (`n_h = 0` as printed, `n_h = n` when `h = H/L` with
`Ḣ = I_H − δ_h H`). Investment `i_h` is unrestricted in sign, and at `t = 0` the household may
split its total wealth `x₀ = a(0⁻) + h(0⁻)` freely between the two assets (the **instantaneous
jump convention**: only `a(0) + h(0) = x₀` is fixed, so "any initial condition" means any
`x₀ > 0`).

* (11.24): factor prices `R = f′(k)`, `w = f(k) − kf′(k)` with `k = K/H`
  (`equation_11_24`, from AKMM `market_firm_marginal_products`).
* `f′` strictly decreasing makes `f` strictly concave (`akh_strictConcaveOn`), the wage
  `f − kf′` strictly increasing (`akh_wage_strictMono`) and `f′ − (f − kf′)` strictly
  decreasing (`akh_psi_strictAnti`); hence (11.26) has a unique root `k*`, which exists under
  Inada-type limits (`equation_11_26`).
* The household: `AKHFeasible`, `AKHOptimal`; the current-value Hamiltonian
  (`akh_hamiltonian`, `akh_hamiltonian_derivs`) and its conditions (11.25):
  `μ_a = μ_h`, `w − δ_h − n_h = r − n`, `ċ/c = (r − ρ)/θ` (`equation_11_25`, `exercise_11_8`).
* **No arbitrage** (proved directly, by a smooth bump perturbation of the portfolio): at any
  household optimum with continuous prices and `h > 0`, the two returns are equal at every
  `t ≥ 0` (`akh_returns_equal`). With equal returns total wealth `a + h` follows the one-asset
  budget (`akh_total_wealth`).
* The balanced path from `x₀` is optimal at the constant prices (`akh_candidate_optimal`).
* `AKHEquilibrium`; **Proposition 11.3**: under (11.26) and
  `f′(k*) > ρ + δ_k > (1 − θ)(f′(k*) − δ_k) + nθ + δ_k` (the printed `δ` is `δ_k`), there is
  an equilibrium in which `c`, `a`, `h` and output grow at `g* = (f′(k*) − δ_k − ρ)/θ > 0` from
  any `x₀ > 0`, it is the **unique** equilibrium, `k(t) = k*` for all `t ≥ 0`, and the capital
  share is constant (`proposition_11_3`; `exercise_11_9`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section AKHFirms

/-- Acemoglu, (11.24), MS p. 424: with `F` homogeneous of degree one and `f(k) = F(k, 1)`
differentiable at `k = K/H`, the rental rate is `R = F_K = f′(k)` and the wage per unit of human
capital is `w = F_H = f(k) − kf′(k)`. From AKMM `market_firm_marginal_products`. -/
theorem equation_11_24 {F : ℝ → ℝ → ℝ}
    (hcrs : ∀ l > 0, ∀ K N, F (l * K) (l * N) = l * F K N) {K H f'k : ℝ} (hH : 0 < H)
    (hf : HasDerivAt (fun k => F k 1) f'k (K / H)) :
    F K H = H * F (K / H) 1 ∧ HasDerivAt (fun x => F x H) f'k K ∧
      HasDerivAt (fun x => F K x) (F (K / H) 1 - K / H * f'k) H :=
  AKMM.ContinuousTime.market_firm_marginal_products hcrs hH hf

/-- A function with strictly decreasing derivative on `(0, ∞)` is strictly concave there. -/
theorem akh_strictConcaveOn {f f' : ℝ → ℝ} (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) : StrictConcaveOn ℝ (Ioi 0) f := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun y hy => (hfd y hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hfd x hx).deriv, (hfd y hy).deriv]
  exact hanti hx hy hxy

/-- Acemoglu, MS p. 425 ("the right-hand side is increasing"): the wage `f(k) − kf′(k)` is
strictly increasing in `k` when `f′` is strictly decreasing. -/
theorem akh_wage_strictMono {f f' : ℝ → ℝ} (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) : StrictMonoOn (fun k => f k - k * f' k) (Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have hs := RamseyCassKoopmans.concave_support (akh_strictConcaveOn hfd hanti).concaveOn hk2 hk1
    (hfd k2 hk2)
  have h2 := hanti hk1 hk2 h12
  have h3 : 0 < k1 * (f' k1 - f' k2) := mul_pos hk1 (by linarith)
  simp only
  nlinarith

/-- Acemoglu, MS p. 425 ("the left-hand side is decreasing in `k`, while the right-hand side is
increasing"): `ψ(k) = f′(k) − (f(k) − kf′(k))` is strictly decreasing. -/
theorem akh_psi_strictAnti {f f' : ℝ → ℝ} (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) :
    StrictAntiOn (fun k => f' k - (f k - k * f' k)) (Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have := hanti hk1 hk2 h12
  have := akh_wage_strictMono hfd hanti hk1 hk2 h12
  simp only at *
  linarith

/-- Acemoglu, (11.26), MS p. 425: **the effective capital–labor ratio `k*`**. With `f′`
strictly decreasing and continuous, `ψ(k) = f′(k) − (f(k) − kf′(k)) → +∞` as `k → 0⁺` and
`→ −∞` as `k → ∞` (Inada-type conditions), the equation
`f′(k) − δ_k − n = f(k) − kf′(k) − δ_h − n_h` has exactly one positive root. -/
theorem equation_11_26 {f f' : ℝ → ℝ} {n nh δk δh : ℝ}
    (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k) (hanti : StrictAntiOn f' (Ioi 0))
    (hf'c : ContinuousOn f' (Ioi 0))
    (hlo : Tendsto (fun k => f' k - (f k - k * f' k)) (𝓝[>] 0) atTop)
    (hhi : Tendsto (fun k => f' k - (f k - k * f' k)) atTop atBot) :
    ∃! k, 0 < k ∧ f' k - δk - n = f k - k * f' k - δh - nh := by
  set C := δk + n - δh - nh
  set ψ := fun k => f' k - (f k - k * f' k) with hψ
  have hiff : ∀ k, (f' k - δk - n = f k - k * f' k - δh - nh) ↔ ψ k = C := fun k => by
    simp only [hψ, C]; constructor <;> intro h <;> linarith
  simp only [hiff]
  have hfc : ContinuousOn f (Ioi 0) := fun y hy => (hfd y hy).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Ioi 0) :=
    hf'c.sub (hfc.sub (continuousOn_id.mul hf'c))
  obtain ⟨k1, hk1C, hk1⟩ := ((hlo.eventually (eventually_ge_atTop C)).and
    self_mem_nhdsWithin).exists
  obtain ⟨k2, hk2C, hk2⟩ := ((hhi.eventually (eventually_le_atBot C)).and
    (eventually_ge_atTop (k1 + 1))).exists
  have hk1' : (0 : ℝ) < k1 := hk1
  have hsub : Icc k1 k2 ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hk1' hx.1
  obtain ⟨k, hk, hkC⟩ := intermediate_value_Icc' (by linarith) (hψc.mono hsub) ⟨hk2C, hk1C⟩
  refine ⟨k, ⟨hsub hk, hkC⟩, fun k' ⟨hk', hk'C⟩ => ?_⟩
  exact (akh_psi_strictAnti hfd hanti).injOn hk' (hsub hk) (show ψ k' = ψ k by rw [hk'C, hkC])

end AKHFirms

section AKHHousehold

/-- Acemoglu, (11.22)–(11.23), MS p. 424: a feasible plan of the household with physical
assets `a`, human capital `h ≥ 0`, consumption `c > 0` and human-capital investment `i_h`. The
budget is `ȧ = (r − n)a + wh − c − i_h`, human capital follows `ḣ = i_h − (δ_h + n_h)h`
(`n_h = 0` as printed), the no-Ponzi-game condition (11.3) applies to `a`, and only total
initial wealth `a(0) + h(0) = x₀` is given (the jump convention). -/
structure AKHFeasible (n nh δh : ℝ) (r w : ℝ → ℝ) (x0 : ℝ) (a h c ih : ℝ → ℝ) : Prop where
  init : a 0 + h 0 = x0
  hnonneg : ∀ t, 0 ≤ t → 0 ≤ h t
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t * h t - c t - ih t) t
  human : ∀ t, 0 ≤ t → HasDerivAt h (ih t - (δh + nh) * h t) t
  npg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ household_discount n r T * a T

/-- Acemoglu, §11.2, MS p. 424: the plan maximises (11.1) subject to (11.3), (11.22), (11.23)
(catching-up optimality against every feasible plan from the same total wealth `x₀`). -/
def AKHOptimal (ρ n nh δh : ℝ) (u r w : ℝ → ℝ) (x0 : ℝ) (a h c ih : ℝ → ℝ) : Prop :=
  AKHFeasible n nh δh r w x0 a h c ih ∧ ∀ a' h' c' ih', AKHFeasible n nh δh r w x0 a' h' c' ih' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- The two-asset household's feasible set depends on `r`, `w` only on `[0, ∞)`. -/
theorem akh_feasible_congr {n nh δh x0 : ℝ} {r w r' w' a h c ih : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → r t = r' t) (hw : ∀ t, 0 ≤ t → w t = w' t) :
    AKHFeasible n nh δh r w x0 a h c ih ↔ AKHFeasible n nh δh r' w' x0 a h c ih := by
  have key : ∀ {r w r' w' : ℝ → ℝ}, (∀ t, 0 ≤ t → r t = r' t) → (∀ t, 0 ≤ t → w t = w' t) →
      AKHFeasible n nh δh r w x0 a h c ih → AKHFeasible n nh δh r' w' x0 a h c ih := by
    intro r w r' w' hr hw hf
    refine ⟨hf.init, hf.hnonneg, hf.cpos, hf.ccont, fun t ht => ?_, hf.human, fun η hη => ?_⟩
    · rw [← hr t ht, ← hw t ht]; exact hf.budget t ht
    · filter_upwards [hf.npg η hη, eventually_ge_atTop (0 : ℝ)] with T h1 hT
      rwa [← ak_discount_congr hr hT]
  exact ⟨key hr hw, key (fun t ht => (hr t ht).symm) (fun t ht => (hw t ht).symm)⟩

/-- The two-asset household's problem depends on `r`, `w` only on `[0, ∞)`. -/
theorem akh_optimal_congr {ρ n nh δh x0 : ℝ} {u r w r' w' a h c ih : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → r t = r' t) (hw : ∀ t, 0 ≤ t → w t = w' t) :
    AKHOptimal ρ n nh δh u r w x0 a h c ih ↔ AKHOptimal ρ n nh δh u r' w' x0 a h c ih := by
  simp only [AKHOptimal, akh_feasible_congr hr hw]

/-- Acemoglu, MS p. 425: the household's current-value Hamiltonian
`u(c) + μ_a[(r − n)a + wh − c − i_h] + μ_h[i_h − (δ_h + n_h)h]` (the printed argument list
`(…, μ_a, μ_k)` should read `μ_h`). -/
noncomputable def akh_hamiltonian (u : ℝ → ℝ) (n nh δh r w a h c ih μa μh : ℝ) : ℝ :=
  u c + μa * ((r - n) * a + w * h - c - ih) + μh * (ih - (δh + nh) * h)

/-- Acemoglu, MS p. 425: the partial derivatives of the Hamiltonian:
`H_c = u′(c) − μ_a`, `H_{i_h} = μ_h − μ_a`, `H_a = μ_a(r − n)`, `H_h = μ_a w − μ_h(δ_h + n_h)`. -/
theorem akh_hamiltonian_derivs {u : ℝ → ℝ} {u'c n nh δh r w a h c ih μa μh : ℝ}
    (hu : HasDerivAt u u'c c) :
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w a h x ih μa μh) (u'c - μa) c ∧
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w a h c x μa μh) (μh - μa) ih ∧
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w x h c ih μa μh) (μa * (r - n)) a ∧
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w a x c ih μa μh)
      (μa * w - μh * (δh + nh)) h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hu.add (((hasDerivAt_id' c).const_mul (-μa)).const_add
      (μa * ((r - n) * a + w * h - ih) + μh * (ih - (δh + nh) * h)))
    convert this using 1
    · funext x; simp only [akh_hamiltonian, Pi.add_apply]; ring
    · ring
  · have := ((hasDerivAt_id' ih).const_mul (μh - μa)).const_add
      (u c + μa * ((r - n) * a + w * h - c) - μh * ((δh + nh) * h))
    convert this using 1
    · funext x; simp only [akh_hamiltonian]; ring
    · ring
  · have := ((hasDerivAt_id' a).const_mul (μa * (r - n))).const_add
      (u c + μa * (w * h - c - ih) + μh * (ih - (δh + nh) * h))
    convert this using 1
    · funext x; simp only [akh_hamiltonian]; ring
    · ring
  · have := ((hasDerivAt_id' h).const_mul (μa * w - μh * (δh + nh))).const_add
      (u c + μa * ((r - n) * a - c - ih) + μh * ih)
    convert this using 1
    · funext x; simp only [akh_hamiltonian]; ring
    · ring

/-- Acemoglu, (11.25), MS p. 425 (Exercise 11.8): **the household's necessary conditions**.
With `H_c = 0` (`c^{−θ} = μ_a`), `H_{i_h} = 0` (`μ_a = μ_h`) and the costate equations
`μ̇_a = (ρ − n)μ_a − H_a`, `μ̇_h = (ρ − n)μ_h − H_h`: the costates are equal, the returns are
equal, `w − δ_h − n_h = r − n` (printed with `n_h = 0`: `w − δ_h = r − n`), and the Euler
equation `ċ/c = (r − ρ)/θ` holds. -/
theorem equation_11_25 {θ ρ n nh δh r w t cd : ℝ} {c μa μh : ℝ → ℝ} (hθ : 0 < θ)
    (hc : 0 < c t) (hcd : HasDerivAt c cd t) (hfocc : ∀ s, μa s = c s ^ (-θ))
    (hfoci : ∀ s, μa s = μh s) (hμa : HasDerivAt μa ((ρ - n) * μa t - μa t * (r - n)) t)
    (hμh : HasDerivAt μh ((ρ - n) * μh t - (μa t * w - μh t * (δh + nh))) t) :
    μa t = μh t ∧ w - δh - nh = r - n ∧ cd / c t = (r - ρ) / θ := by
  have hμeq : μa = μh := funext hfoci
  have hpos : 0 < μa t := by rw [hfocc t]; exact Real.rpow_pos_of_pos hc _
  have h3 : HasDerivAt μa ((ρ - n) * μa t - (μa t * w - μa t * (δh + nh))) t := by
    have := hμh
    rw [← hfoci t, ← hμeq] at this
    exact this
  have h2 := hμa.unique h3
  refine ⟨hfoci t, ?_, ?_⟩
  · have : μa t * ((w - δh - nh) - (r - n)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpos.ne'
    · linarith
  · exact equation_11_4 hθ hc hcd hfocc (by convert hμa using 1; ring)

/-- Acemoglu, Exercise 11.8, MS p. 438: the necessary conditions of §11.2 give (11.25)
(`equation_11_25`). -/
theorem exercise_11_8 {θ ρ n nh δh r w t cd : ℝ} {c μa μh : ℝ → ℝ} (hθ : 0 < θ)
    (hc : 0 < c t) (hcd : HasDerivAt c cd t) (hfocc : ∀ s, μa s = c s ^ (-θ))
    (hfoci : ∀ s, μa s = μh s) (hμa : HasDerivAt μa ((ρ - n) * μa t - μa t * (r - n)) t)
    (hμh : HasDerivAt μh ((ρ - n) * μh t - (μa t * w - μh t * (δh + nh))) t) :
    μa t = μh t ∧ w - δh - nh = r - n ∧ cd / c t = (r - ρ) / θ :=
  equation_11_25 hθ hc hcd hfocc hfoci hμa hμh

end AKHHousehold

section AKHArbitrage

/-- Acemoglu, §11.2, MS p. 425: **no arbitrage between physical and human capital**, proved
directly. At a household optimum with prices continuous on `[0, ∞)`, `u` increasing and
`h > 0`, the returns on the two assets are equal at every `t ≥ 0`:
`r(t) − n = w(t) − δ_h − n_h`. If they differed at some `t₀ > 0`, shifting a small smooth bump
of wealth into the asset with the higher return around `t₀` (financed through `i_h`) would
raise consumption near `t₀` and leave it unchanged elsewhere. -/
theorem akh_returns_equal {ρ n nh δh x0 : ℝ} {u u' r w a h c ih : ℝ → ℝ}
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (hr : ContinuousOn r (Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hopt : AKHOptimal ρ n nh δh u r w x0 a h c ih) (hh : ∀ t, 0 ≤ t → 0 < h t) :
    ∀ t, 0 ≤ t → r t - n = w t - δh - nh := by
  obtain ⟨hf, hbest⟩ := hopt
  set gap : ℝ → ℝ := fun t => (w t - δh - nh) - (r t - n) with hgap
  have hgapc : ContinuousOn gap (Ici 0) :=
    ((hw.sub continuousOn_const).sub continuousOn_const).sub (hr.sub continuousOn_const)
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have humono : StrictMonoOn u (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hucont fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hu x hx).deriv]
    exact hu'pos x hx
  have hpos : ∀ t0, 0 < t0 → gap t0 = 0 := by
    intro t0 ht0
    by_contra hne
    obtain ⟨s, hs1, hs2, hsg⟩ : ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ 0 < s * gap t0 := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨-1, le_rfl, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, le_rfl, by linarith⟩
    have hgapat : ContinuousAt gap t0 := hgapc.continuousAt (Ici_mem_nhds ht0)
    have hhc : ContinuousAt h t0 := (hf.human t0 ht0.le).continuousAt
    have hh0 := hh t0 ht0.le
    have hev : ∀ᶠ t in 𝓝 t0, 0 < s * gap t ∧ h t0 / 2 < h t :=
      ((hgapat.const_mul s).eventually (lt_mem_nhds hsg)).and
        (hhc.eventually (lt_mem_nhds (by linarith : h t0 / 2 < h t0)))
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set R' := min R (t0 / 2) with hR'def
    have hR' : 0 < R' := lt_min hR (by linarith)
    set φ : ContDiffBump t0 := ⟨R' / 2, R', by positivity, by linarith⟩ with hφdef
    have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
      ((φ.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt
    have hφ0 : ∀ t, 0 ≤ φ t := fun t => φ.nonneg
    have hφ1 : ∀ t, φ t ≤ 1 := fun t => φ.le_one
    have hφout : ∀ t, R' ≤ dist t t0 → φ t = 0 := fun t ht => by
      refine Function.notMem_support.mp ?_
      rw [φ.support_eq, Metric.mem_ball]
      exact not_lt.mpr ht
    have hφin : ∀ t, dist t t0 < R' → 0 < s * gap t ∧ h t0 / 2 < h t := fun t ht =>
      hball (lt_of_lt_of_le ht (min_le_left _ _))
    have hφt0 : φ t0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    set ε := h t0 / 2 with hεdef
    have hε : 0 < ε := by linarith
    have hspg : ∀ t, 0 ≤ s * φ t * gap t := by
      intro t
      by_cases hd : dist t t0 < R'
      · have h1 := (hφin t hd).1
        have h2 := hφ0 t
        have : s * φ t * gap t = φ t * (s * gap t) := by ring
        rw [this]
        exact mul_nonneg h2 h1.le
      · rw [hφout t (not_lt.mp hd)]; simp
    set a' : ℝ → ℝ := fun t => a t - s * ε * φ t with ha'
    set h' : ℝ → ℝ := fun t => h t + s * ε * φ t with hh'
    set ih' : ℝ → ℝ := fun t => ih t + s * ε * (deriv φ t + (δh + nh) * φ t) with hih'
    set c' : ℝ → ℝ := fun t => c t + s * ε * φ t * gap t with hc'
    have hc'ge : ∀ t, c t ≤ c' t := fun t => by
      simp only [hc']
      have := mul_nonneg hε.le (hspg t)
      nlinarith
    have hfeas : AKHFeasible n nh δh r w x0 a' h' c' ih' := by
      refine ⟨?_, fun t ht => ?_, fun t ht => lt_of_lt_of_le (hf.cpos t ht) (hc'ge t), ?_,
        fun t ht => ?_, fun t ht => ?_, fun η hη => ?_⟩
      · simp only [ha', hh']; rw [← hf.init]; ring
      · simp only [hh']
        by_cases hd : dist t t0 < R'
        · have h1 := (hφin t hd).2
          have h2 := hφ0 t
          have h3 := hφ1 t
          have : -ε ≤ s * ε * φ t := by nlinarith [mul_nonneg hε.le h2]
          linarith
        · rw [hφout t (not_lt.mp hd)]; simpa using hf.hnonneg t ht
      · exact hf.ccont.add (((continuousOn_const.mul φ.continuous.continuousOn)).mul hgapc)
      · have := (hf.budget t ht).sub ((hφd t).const_mul (s * ε))
        convert this using 1
        simp only [ha', hh', hc', hih', hgap]
        ring
      · have := (hf.human t ht).add ((hφd t).const_mul (s * ε))
        convert this using 1
        simp only [hh', hih']
        ring
      · filter_upwards [hf.npg η hη, eventually_ge_atTop (t0 + R')] with T h1 hT
        have hd : R' ≤ dist T t0 := by
          rw [Real.dist_eq]; exact le_trans (by linarith) (le_abs_self _)
        simp only [ha', hφout T hd, mul_zero, sub_zero]
        exact h1
    set E : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) with hE
    have hEc : Continuous E := by simp only [hE]; fun_prop
    have hc'pos : ∀ t, 0 ≤ t → 0 < c' t := hfeas.cpos
    set d : ℝ → ℝ := fun t => E t * u (c' t) - E t * u (c t) with hd
    have hdc : ContinuousOn d (Ici 0) :=
      (hEc.continuousOn.mul (hucont.comp hfeas.ccont fun t ht => hc'pos t ht)).sub
        (hEc.continuousOn.mul (hucont.comp hf.ccont fun t ht => hf.cpos t ht))
    have hd0 : ∀ t, 0 ≤ t → 0 ≤ d t := fun t ht => by
      have := humono.monotoneOn (mem_Ioi.mpr (hf.cpos t ht)) (mem_Ioi.mpr (hc'pos t ht))
        (hc'ge t)
      have hEp : 0 < E t := Real.exp_pos _
      simp only [hd]
      nlinarith
    have hdt0 : 0 < d t0 := by
      have hlt : c t0 < c' t0 := by
        simp only [hc', hφt0]
        nlinarith
      have := humono (mem_Ioi.mpr (hf.cpos t0 ht0.le)) (mem_Ioi.mpr (hc'pos t0 ht0.le)) hlt
      have hEp : 0 < E t0 := Real.exp_pos _
      simp only [hd]
      nlinarith
    have hII : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → ∀ p q, 0 ≤ p → 0 ≤ q →
        IntervalIntegrable g volume p q := fun hg p q hp hq =>
      (hg.mono fun x hx => by
        rcases le_total p q with h'' | h''
        · rw [uIcc_of_le h''] at hx; exact le_trans hp hx.1
        · rw [uIcc_of_ge h''] at hx; exact le_trans hq hx.1).intervalIntegrable
    set γ := ∫ t in (0 : ℝ)..(t0 + 1), d t with hγ
    have hγpos : 0 < γ :=
      intervalIntegral.integral_pos (by linarith) (hdc.mono Icc_subset_Ici_self)
        (fun x hx => hd0 x hx.1.le) ⟨t0, ⟨ht0.le, by linarith⟩, hdt0⟩
    have hsplit : ∀ T, t0 + 1 ≤ T → γ ≤ ∫ t in (0 : ℝ)..T, d t := fun T hT => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := t0 + 1)
        (hII hdc 0 (t0 + 1) le_rfl (by linarith)) (hII hdc (t0 + 1) T (by linarith)
          (by linarith))]
      have : 0 ≤ ∫ t in (t0 + 1)..T, d t :=
        intervalIntegral.integral_nonneg hT fun x hx => hd0 x (by linarith [hx.1])
      linarith
    have hU : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < g t) → ContinuousOn g (Ici 0) →
        ContinuousOn (fun t => E t * u (g t)) (Ici 0) := fun g hg hgc =>
      hEc.continuousOn.mul (hucont.comp hgc fun t ht => hg t ht)
    have hJ : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, d t =
        household_objective ρ n u c' T - household_objective ρ n u c T := fun T hT => by
      simp only [household_objective, hd]
      exact intervalIntegral.integral_sub (hII (hU c' hc'pos hfeas.ccont) 0 T le_rfl hT)
        (hII (hU c hf.cpos hf.ccont) 0 T le_rfl hT)
    obtain ⟨T, hT1, hT2⟩ :=
      ((hbest a' h' c' ih' hfeas (γ / 2) (by linarith)).and (eventually_ge_atTop (t0 + 1))).exists
    have := hsplit T hT2
    rw [hJ T (by linarith)] at this
    linarith
  intro t ht
  rcases ht.lt_or_eq with ht' | ht'
  · have := hpos t ht'; simp only [hgap] at this; linarith
  · subst ht'
    have hlim : Tendsto gap (𝓝[>] 0) (𝓝 (gap 0)) :=
      ((hgapc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have hlim0 : Tendsto gap (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs using (hpos s hs).symm)
    have := tendsto_nhds_unique hlim hlim0
    simp only [hgap] at this
    linarith

/-- Acemoglu, §11.2, MS p. 425: with equal returns `r − n = w − δ_h − n_h` on `[0, ∞)`, total
wealth `x = a + h` of any feasible plan follows the one-asset budget `ẋ = (r − n)x − c` and
satisfies the no-Ponzi-game condition (because `h ≥ 0`). -/
theorem akh_total_wealth {n nh δh x0 : ℝ} {r w a h c ih : ℝ → ℝ}
    (hret : ∀ t, 0 ≤ t → r t - n = w t - δh - nh) (hf : AKHFeasible n nh δh r w x0 a h c ih) :
    HouseholdFeasible n r (fun _ => 0) x0 (fun t => a t + h t) c := by
  refine ⟨hf.init, hf.cpos, hf.ccont, fun t ht => ?_, fun η hη => ?_⟩
  · have := (hf.budget t ht).add (hf.human t ht)
    convert this using 1
    rw [show w t = r t - n + δh + nh by linarith [hret t ht]]
    ring
  · filter_upwards [hf.npg η hη, eventually_ge_atTop (0 : ℝ)] with T h1 hT
    have := mul_nonneg (household_discount_pos n r T).le (hf.hnonneg T hT)
    nlinarith

/-- Acemoglu, §11.2, MS p. 425: **the balanced plan is optimal at constant prices**. Let
`R = A` (so `r = A − δ_k`) and `w = W` be constant with equal returns `A − δ_k − n = W − δ_h − n_h`,
`θ(A − δ_k − n) > A − δ_k − ρ`, `x₀ > 0`, `k* > 0`, `g = (A − δ_k − ρ)/θ`. The plan
`x(t) = x₀e^{gt}`, `a = k*x/(1 + k*)`, `h = x/(1 + k*)`, `c = (A − δ_k − n − g)x`,
`i_h = (g + δ_h + n_h)h` is optimal. From `ak_household_optimal` on total wealth. -/
theorem akh_candidate_optimal {ρ θ n nh δk δh x0 ks A W : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hret : A - δk - n = W - δh - nh)
    (hbound : A - δk - ρ < θ * (A - δk - n)) (hconc : ConcaveOn ℝ (Ioi 0) u)
    (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    AKHOptimal ρ n nh δh u (fun _ => A - δk) (fun _ => W) x0
      (fun t => ks / (1 + ks) * (x0 * Real.exp (akG A δk ρ θ * t)))
      (fun t => 1 / (1 + ks) * (x0 * Real.exp (akG A δk ρ θ * t)))
      (fun t => (A - δk - n - akG A δk ρ θ) * (x0 * Real.exp (akG A δk ρ θ * t)))
      (fun t => (akG A δk ρ θ + δh + nh) *
        (1 / (1 + ks) * (x0 * Real.exp (akG A δk ρ θ * t)))) := by
  set g := akG A δk ρ θ
  have hm : 0 < A - δk - n - g := (ak_bounded_iff hθ).1.mp hbound
  have hAK := ak_household_optimal (n := n) hθ hx0 hbound hconc hu
  have hxd : ∀ t, HasDerivAt (fun s => x0 * Real.exp (g * s)) (g * (x0 * Real.exp (g * t))) t :=
    fun t => by
      have := ((hasDerivAt_id' t).const_mul g).exp.const_mul x0
      convert this using 1
      ring
  have h1k : (1 + ks) ≠ 0 := by positivity
  refine ⟨⟨by simp only [mul_zero, Real.exp_zero, mul_one]; field_simp; ring,
    fun t _ => by positivity, fun t _ => by positivity,
    by fun_prop, fun t _ => ?_, fun t _ => ?_, ?_⟩, ?_⟩
  · have := (hxd t).const_mul (ks / (1 + ks))
    convert this using 1
    rw [show W = A - δk - n + δh + nh by linarith]
    field_simp
    ring
  · have := (hxd t).const_mul (1 / (1 + ks))
    convert this using 1
    ring
  · refine household_npg_of_strict ?_
    have e : ∀ T, household_discount n (fun _ => A - δk) T *
        (ks / (1 + ks) * (x0 * Real.exp (g * T))) =
        ks / (1 + ks) * x0 * Real.exp (-(A - δk - n - g) * T) := fun T => by
      rw [ak_discount_const]
      have : Real.exp (-(A - δk - n) * T) * Real.exp (g * T) =
          Real.exp (-(A - δk - n - g) * T) := by rw [← Real.exp_add]; ring_nf
      rw [← this]; ring
    simp only [e]
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul (ks / (1 + ks) * x0)
  · intro a' h' c' ih' hf' ε hε
    exact hAK.2 _ c' (akh_total_wealth (fun _ _ => hret) hf') ε hε

end AKHArbitrage

section AKHEquilibrium

/-- Acemoglu, §11.2, MS p. 424: a competitive equilibrium with physical and human capital.
Paths `a = k` (physical capital per capita), `h > 0`, `c`, `i_h` such that, with the effective
ratio `k = a/h` and factor prices (11.24) `R = f′(k)`, `r = R − δ_k`, `w = f(k) − kf′(k)`, the
household's plan is optimal from total initial wealth `x₀`. -/
structure AKHEquilibrium (ρ n nh δk δh : ℝ) (u f f' : ℝ → ℝ) (x0 : ℝ) (a h c i : ℝ → ℝ) : Prop where
  apos : ∀ t, 0 ≤ t → 0 < a t
  hpos : ∀ t, 0 ≤ t → 0 < h t
  household : AKHOptimal ρ n nh δh u (fun t => f' (a t / h t) - δk)
    (fun t => f (a t / h t) - a t / h t * f' (a t / h t)) x0 a h c i

/-- Acemoglu, **Proposition 11.3**, MS p. 425 (Exercise 11.9). Let `f′` be strictly
decreasing and continuous on `(0, ∞)` with `f′ = df/dk`, `k* > 0` solve (11.26)
`f′(k*) − δ_k − n = f(k*) − k*f′(k*) − δ_h − n_h`, and assume
`f′(k*) > ρ + δ_k > (1 − θ)(f′(k*) − δ_k) + nθ + δ_k` (printed with `δ` for `δ_k`), `θ > 0`,
`u` strictly concave with `u′(c) = c^{−θ}`. Then for every initial total wealth `x₀ > 0`
(jump convention), with `g* = (f′(k*) − δ_k − ρ)/θ`:
1. `g* > 0`;
2. the balanced plan of `akh_candidate_optimal` (with `A = f′(k*)`) is an equilibrium;
3. it is the **unique** equilibrium: every equilibrium has the same `a`, `h`, `c` on `[0, ∞)`,
   in particular `k(t) = a(t)/h(t) = k*` for all `t ≥ 0`;
4. `c`, `a`, `h` and output per capita `y = h f(a/h)` all grow at rate `g*`;
5. the capital share `f′(k)k/f(k)` is constant. -/
theorem proposition_11_3 {ρ θ n nh δk δh x0 ks : ℝ} {u f f' : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) (hf'c : ContinuousOn f' (Ioi 0))
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh)
    (hcond : f' ks > ρ + δk ∧ ρ + δk > (1 - θ) * (f' ks - δk) + n * θ + δk)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := akG (f' ks) δk ρ θ
    let a := fun t => ks / (1 + ks) * (x0 * Real.exp (g * t))
    let h := fun t => 1 / (1 + ks) * (x0 * Real.exp (g * t))
    let c := fun t => (f' ks - δk - n - g) * (x0 * Real.exp (g * t))
    let ih := fun t => (g + δh + nh) * (1 / (1 + ks) * (x0 * Real.exp (g * t)))
    0 < g ∧ AKHEquilibrium ρ n nh δk δh u f f' x0 a h c ih ∧
      (∀ a' h' c' ih', AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih' →
        ∀ t, 0 ≤ t → a' t = a t ∧ h' t = h t ∧ c' t = c t ∧ a' t / h' t = ks) ∧
      (∀ t, HasDerivAt c (g * c t) t ∧ HasDerivAt a (g * a t) t ∧ HasDerivAt h (g * h t) t ∧
        HasDerivAt (fun s => h s * f (a s / h s)) (g * (h t * f (a t / h t))) t) ∧
      (∀ t, f' (a t / h t) * (a t / h t) / f (a t / h t) = f' ks * ks / f ks) := by
  intro g a h c ih
  obtain ⟨hg, hm⟩ := (equation_11_12 (A := f' ks) (δ := δk) (ρ := ρ) (n := n) hθ).1.mp
    ⟨hcond.1, by linarith [hcond.2]⟩
  have hbound : f' ks - δk - ρ < θ * (f' ks - δk - n) := (ak_bounded_iff hθ).1.mpr hm
  have h1k : 0 < 1 + ks := by linarith
  have hk : ∀ t, a t / h t = ks := fun t => by
    simp only [a, h]
    have : 0 < x0 * Real.exp (g * t) := by positivity
    field_simp
  have hcand := akh_candidate_optimal (nh := nh) (δh := δh) (W := f ks - ks * f' ks) hθ hx0 hks
    (by linarith) hbound hconc.concaveOn hu
  have hfc : ContinuousOn f (Ioi 0) := fun y hy => (hfd y hy).continuousAt.continuousWithinAt
  have hxd : ∀ t, HasDerivAt (fun s => x0 * Real.exp (g * s)) (g * (x0 * Real.exp (g * t))) t :=
    fun t => by
      have := ((hasDerivAt_id' t).const_mul g).exp.const_mul x0
      convert this using 1
      ring
  have heq : AKHEquilibrium ρ n nh δk δh u f f' x0 a h c ih := by
    refine ⟨fun t _ => by simp only [a]; positivity, fun t _ => by simp only [h]; positivity, ?_⟩
    simp only [hk]
    exact hcand
  refine ⟨hg, heq, fun a' h' c' ih' he t ht => ?_, fun t => ⟨?_, ?_, ?_, ?_⟩, fun t => by
    rw [hk]⟩
  · -- uniqueness
    have hf' := he.household.1
    have hac : ContinuousOn a' (Ici 0) := fun s hs =>
      (hf'.budget s hs).continuousAt.continuousWithinAt
    have hhc : ContinuousOn h' (Ici 0) := fun s hs =>
      (hf'.human s hs).continuousAt.continuousWithinAt
    have hkc : ContinuousOn (fun s => a' s / h' s) (Ici 0) :=
      hac.div hhc fun s hs => (he.hpos s hs).ne'
    have hkpos : ∀ s, 0 ≤ s → a' s / h' s ∈ Ioi (0 : ℝ) := fun s hs =>
      div_pos (he.apos s hs) (he.hpos s hs)
    have hrc : ContinuousOn (fun s => f' (a' s / h' s) - δk) (Ici 0) :=
      (hf'c.comp hkc hkpos).sub continuousOn_const
    have hwc : ContinuousOn (fun s => f (a' s / h' s) - a' s / h' s * f' (a' s / h' s))
        (Ici 0) := (hfc.comp hkc hkpos).sub (hkc.mul (hf'c.comp hkc hkpos))
    have hret := akh_returns_equal (u' := fun y => y ^ (-θ)) hu
      (fun y hy => Real.rpow_pos_of_pos hy _) hrc hwc he.household he.hpos
    have hks' : ∀ s, 0 ≤ s → a' s / h' s = ks := fun s hs => by
      refine (akh_psi_strictAnti hfd hanti).injOn (hkpos s hs) (mem_Ioi.mpr hks) ?_
      have := hret s hs
      linarith
    have hopt' : AKHOptimal ρ n nh δh u (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0
        a' h' c' ih' :=
      (akh_optimal_congr (fun s hs => by simp only [hks' s hs])
        (fun s hs => by simp only [hks' s hs])).1 he.household
    -- consumption is unique
    have hmid : ∀ {a1 h1 c1 i1 a2 h2 c2 i2 : ℝ → ℝ},
        AKHFeasible n nh δh (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0 a1 h1 c1 i1 →
        AKHFeasible n nh δh (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0 a2 h2 c2 i2 →
        AKHFeasible n nh δh (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0
          (fun t => (a1 t + a2 t) / 2) (fun t => (h1 t + h2 t) / 2) (fun t => (c1 t + c2 t) / 2)
          (fun t => (i1 t + i2 t) / 2) := by
      intro a1 h1 c1 i1 a2 h2 c2 i2 f1 f2
      refine ⟨?_, fun t ht => ?_, fun t ht => ?_, (f1.ccont.add f2.ccont).div_const 2,
        fun t ht => ?_, fun t ht => ?_, fun η hη => ?_⟩
      · linarith [f1.init, f2.init]
      · linarith [f1.hnonneg t ht, f2.hnonneg t ht]
      · linarith [f1.cpos t ht, f2.cpos t ht]
      · have := ((f1.budget t ht).add (f2.budget t ht)).div_const 2
        convert this using 1; ring
      · have := ((f1.human t ht).add (f2.human t ht)).div_const 2
        convert this using 1; ring
      · filter_upwards [f1.npg η hη, f2.npg η hη] with T hT1 hT2
        have : household_discount n (fun _ => f' ks - δk) T * ((a1 T + a2 T) / 2) =
            (household_discount n (fun _ => f' ks - δk) T * a1 T +
              household_discount n (fun _ => f' ks - δk) T * a2 T) / 2 := by ring
        rw [this]; linarith
    have hucont : ContinuousOn u (Ioi 0) := fun y hy =>
      (hu y hy).continuousAt.continuousWithinAt
    have hcu := ak_catching_up_unique (ρ := ρ) (n := n) (c1 := c) (c2 := c')
      (S := fun c => ∃ a h ih, AKHFeasible n nh δh (fun _ => f' ks - δk)
        (fun _ => f ks - ks * f' ks) x0 a h c ih)
      hconc hucont (fun c ⟨_, _, _, hf⟩ => ⟨hf.cpos, hf.ccont⟩) ⟨a, h, ih, hcand.1⟩
      ⟨a', h', ih', hopt'.1⟩ ⟨_, _, _, hmid hcand.1 hopt'.1⟩
      (fun c ⟨a, h, ih, hf⟩ => hcand.2 a h c ih hf) (hopt'.2 a h c ih hcand.1)
    -- total wealth is unique
    have hretc : ∀ s : ℝ, 0 ≤ s → f' ks - δk - n = f ks - ks * f' ks - δh - nh := fun _ _ => h1126
    have hx1 := akh_total_wealth hretc hopt'.1
    have hx2 := akh_total_wealth hretc hcand.1
    have hxu := ak_linear_ode_unique (x1 := fun s => a' s + h' s) (x2 := fun s => a s + h s)
      (b := fun _ => f' ks - δk - n) (d := fun s => -c s) (by rw [hx1.init, hx2.init])
      (fun s hs => by convert hx1.budget s hs using 1; rw [← hcu s hs]; ring)
      (fun s hs => by convert hx2.budget s hs using 1; ring) continuous_const t ht
    have hkt := hks' t ht
    have hht : 0 < h' t := he.hpos t ht
    have ha't : a' t = ks * h' t := by field_simp at hkt; linarith
    have hsum : a t + h t = x0 * Real.exp (g * t) := by
      simp only [a, h]; field_simp; ring
    rw [hsum, ha't] at hxu
    have hh't : h' t = 1 / (1 + ks) * (x0 * Real.exp (g * t)) := by
      field_simp; linarith
    refine ⟨?_, hh't, (hcu t ht).symm, hkt⟩
    rw [ha't, hh't]
    ring
  · have := (hxd t).const_mul (f' ks - δk - n - g)
    convert this using 1; ring
  · have := (hxd t).const_mul (ks / (1 + ks))
    convert this using 1; ring
  · have := (hxd t).const_mul (1 / (1 + ks))
    convert this using 1; ring
  · simp only [hk]
    have := ((hxd t).const_mul (1 / (1 + ks))).mul_const (f ks)
    convert this using 1
    simp only [h]; ring

/-- Acemoglu, Exercise 11.9, MS p. 438: prove Proposition 11.3 (`proposition_11_3`); here the
uniqueness and the constant effective ratio. -/
theorem exercise_11_9 {ρ θ n nh δk δh x0 ks : ℝ} {u f f' : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) (hf'c : ContinuousOn f' (Ioi 0))
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh)
    (hcond : f' ks > ρ + δk ∧ ρ + δk > (1 - θ) * (f' ks - δk) + n * θ + δk)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    {a' h' c' ih' : ℝ → ℝ} (he : AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih') :
    ∀ t, 0 ≤ t → a' t / h' t = ks ∧
      c' t = (f' ks - δk - n - akG (f' ks) δk ρ θ) * (x0 * Real.exp (akG (f' ks) δk ρ θ * t)) :=
  fun t ht => by
    obtain ⟨-, -, huniq, -, -⟩ := proposition_11_3 hθ hx0 hks hfd hanti hf'c h1126 hcond hconc hu
    have := huniq a' h' c' ih' he t ht
    exact ⟨this.2.2.2, this.2.2.1⟩

end AKHEquilibrium

end Acemoglu.EndogenousGrowth
