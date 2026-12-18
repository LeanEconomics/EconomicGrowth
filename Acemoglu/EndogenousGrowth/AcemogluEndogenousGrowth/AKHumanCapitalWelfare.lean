/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.AKHumanCapital

/-! # Physical and human capital: optimality, population growth, instances (Acemoglu, §11.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.2 (MS pp. 424–426) and
Exercises 11.10–11.11 (MS p. 438).

* The planner's problem with both capital stocks (`AKHPlannerFeasible`, `AKHPlannerOptimal`);
  the static bound `hf(k/h) − (δ_k + n)k − (δ_h + n_h)h ≤ (f′(k*) − δ_k − n)(k + h)`
  (`akh_resource_bound`) and the resource identity along equilibrium prices
  (`akh_resource_identity`). **Exercise 11.10**: the equilibrium of Proposition 11.3 solves the
  optimal growth problem, and so does every equilibrium (`exercise_11_10`).
* **Exercise 11.11** (§11.2 part): when human capital is diluted by population growth like
  physical capital (`n_h = n`), (11.26) reads `f′(k) − δ_k = f(k) − kf′(k) − δ_h`, so `k*` and
  `g*` do not depend on `n` (`exercise_11_11_human_capital`). With (11.23) as printed
  (`n_h = 0`) they do: with `f(k) = 2√k`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, `θ = 1`, the economies
  with `n = 0` and `n = 9/20` both satisfy Proposition 11.3, with `k* = 1`, `g* = 9/20` and
  `k* = 16/25`, `g* = 7/10` (`exercise_11_11_human_capital_printed_false`).
* Non-vacuity: `f(k) = 2√k` satisfies the hypotheses of (11.26) (`akh_sqrt_technology`,
  `equation_11_26_instance`) and of Proposition 11.3 (`proposition_11_3_instance`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section AKHPlanner

/-- Acemoglu, Exercise 11.10, MS p. 438: a feasible path of the optimal growth problem with
physical capital `k > 0` and human capital `h > 0` per capita (output `hf(k/h)`), both
investments unrestricted in sign, and `k(0) + h(0) = x₀` (the jump convention). -/
structure AKHPlannerFeasible (n nh δk δh : ℝ) (f : ℝ → ℝ) (x0 : ℝ) (k h c ih : ℝ → ℝ) : Prop where
  init : k 0 + h 0 = x0
  kpos : ∀ t, 0 ≤ t → 0 < k t
  hpos : ∀ t, 0 ≤ t → 0 < h t
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  resource : ∀ t, 0 ≤ t → HasDerivAt k (h t * f (k t / h t) - (δk + n) * k t - c t - ih t) t
  human : ∀ t, 0 ≤ t → HasDerivAt h (ih t - (δh + nh) * h t) t

/-- Acemoglu, Exercise 11.10, MS p. 438: the path solves the optimal growth problem
(catching-up optimality against every feasible path from the same `x₀`). -/
def AKHPlannerOptimal (ρ n nh δk δh : ℝ) (u f : ℝ → ℝ) (x0 : ℝ) (k h c ih : ℝ → ℝ) : Prop :=
  AKHPlannerFeasible n nh δk δh f x0 k h c ih ∧ ∀ k' h' c' ih',
    AKHPlannerFeasible n nh δk δh f x0 k' h' c' ih' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- Exercise 11.10, the static step: with `f` concave (`f′` strictly decreasing) and `k*` solving
(11.26), net output is bounded by the AK technology with return `f′(k*) − δ_k − n` on total
capital: `hf(k/h) − (δ_k + n)k − (δ_h + n_h)h ≤ (f′(k*) − δ_k − n)(k + h)`. -/
theorem akh_resource_bound {f f' : ℝ → ℝ} {n nh δk δh ks k h : ℝ}
    (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hanti : StrictAntiOn f' (Ioi 0)) (hks : 0 < ks)
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh) (hk : 0 < k) (hh : 0 < h) :
    h * f (k / h) - (δk + n) * k - (δh + nh) * h ≤ (f' ks - δk - n) * (k + h) := by
  have hs := RamseyCassKoopmans.concave_support (akh_strictConcaveOn hfd hanti).concaveOn
    (mem_Ioi.mpr hks) (mem_Ioi.mpr (div_pos hk hh)) (hfd ks hks)
  have h1 : h * f (k / h) ≤ h * f ks + f' ks * (k - ks * h) := by
    have := mul_le_mul_of_nonneg_left (by linarith : f (k / h) ≤ f ks + f' ks * (k / h - ks))
      hh.le
    have e : h * (f ks + f' ks * (k / h - ks)) = h * f ks + f' ks * (k - ks * h) := by
      field_simp
    linarith
  nlinarith

/-- Acemoglu, §11.2, MS pp. 424–425: at the equilibrium prices `r = f′(k) − δ_k`,
`w = f(k) − kf′(k)` with `k = a/h`, the household's budget is the economy's resource
constraint: `(r − n)a + wh = hf(a/h) − (δ_k + n)a`. -/
theorem akh_resource_identity {f f' : ℝ → ℝ} {n δk a h : ℝ} (hh : 0 < h) :
    (f' (a / h) - δk - n) * a + (f (a / h) - a / h * f' (a / h)) * h =
      h * f (a / h) - (δk + n) * a := by
  field_simp
  ring

/-- Acemoglu, **Exercise 11.10**, MS p. 438: under the hypotheses of Proposition 11.3, the
equilibrium path solves the optimal growth problem with physical and human capital (Pareto
optimality), and so does every equilibrium. The planner's path is compared, via
`akh_resource_bound`, with the AK planner on total capital (AKMM `ak_optimal`). -/
theorem exercise_11_10 {ρ θ n nh δk δh x0 ks : ℝ} {u f f' : ℝ → ℝ} (hθ : 0 < θ)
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
    AKHPlannerOptimal ρ n nh δk δh u f x0 a h c ih ∧
      ∀ a' h' c' ih', AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih' →
        AKHPlannerOptimal ρ n nh δk δh u f x0 a' h' c' ih' := by
  intro g a h c ih
  obtain ⟨-, heq, huniq, -, -⟩ :=
    proposition_11_3 hθ hx0 hks hfd hanti hf'c h1126 hcond hconc hu
  obtain ⟨-, hm⟩ := (equation_11_12 (A := f' ks) (δ := δk) (ρ := ρ) (n := n) hθ).1.mp
    ⟨hcond.1, by linarith [hcond.2]⟩
  have hbound : f' ks - δk - ρ < θ * (f' ks - δk - n) := (ak_bounded_iff hθ).1.mpr hm
  have hfc : ContinuousOn f (Ioi 0) := fun y hy => (hfd y hy).continuousAt.continuousWithinAt
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have humono : MonotoneOn u (Ioi 0) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi 0) hucont fun x hx => ?_).monotoneOn
    rw [interior_Ioi] at hx
    rw [(hu x hx).deriv]
    exact Real.rpow_pos_of_pos hx _
  -- every equilibrium is planner-feasible
  have hfeas : ∀ a' h' c' ih', AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih' →
      AKHPlannerFeasible n nh δk δh f x0 a' h' c' ih' := by
    intro a' h' c' ih' he
    have hf := he.household.1
    refine ⟨hf.init, he.apos, he.hpos, hf.cpos, hf.ccont, fun t ht => ?_, hf.human⟩
    convert hf.budget t ht using 1
    have := akh_resource_identity (f := f) (f' := f') (n := n) (δk := δk) (a := a' t)
      (he.hpos t ht)
    linarith
  -- the candidate beats every planner-feasible path
  have hbest : ∀ k' h' c' ih', AKHPlannerFeasible n nh δk δh f x0 k' h' c' ih' → ∀ ε > 0,
      ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε := by
    intro k' h' c' ih' hp ε hε
    have hkc : ContinuousOn k' (Ici 0) := fun s hs =>
      (hp.resource s hs).continuousAt.continuousWithinAt
    have hhc : ContinuousOn h' (Ici 0) := fun s hs =>
      (hp.human s hs).continuousAt.continuousWithinAt
    have hrc : ContinuousOn (fun s => k' s / h' s) (Ici 0) :=
      hkc.div hhc fun s hs => (hp.hpos s hs).ne'
    set σ : ℝ → ℝ := fun s => (f' ks - δk - n) * (k' s + h' s) -
      (h' s * f (k' s / h' s) - (δk + n) * k' s - (δh + nh) * h' s) with hσ
    have hσ0 : ∀ s, 0 ≤ s → 0 ≤ σ s := fun s hs => by
      have := akh_resource_bound (nh := nh) (δh := δh) hfd hanti hks h1126 (hp.kpos s hs)
        (hp.hpos s hs)
      simp only [hσ]
      linarith
    have hσc : ContinuousOn σ (Ici 0) :=
      (continuousOn_const.mul (hkc.add hhc)).sub
        (((hhc.mul (hfc.comp hrc fun s hs => div_pos (hp.kpos s hs) (hp.hpos s hs))).sub
          (continuousOn_const.mul hkc)).sub (continuousOn_const.mul hhc))
    set c'' : ℝ → ℝ := fun s => c' s + σ s with hc''
    have hc''pos : ∀ s, 0 ≤ s → 0 < c'' s := fun s hs => by
      simp only [hc'']; linarith [hp.cpos s hs, hσ0 s hs]
    have hAK := ak_optimal (A := f' ks) (δ := δk) (n := n) (k0 := x0) (u := u)
      (k' := fun s => k' s + h' s) (c' := c'') hθ hx0 hbound hconc.concaveOn hu
      (fun s hs => by linarith [hp.kpos s hs, hp.hpos s hs]) hc''pos (hp.ccont.add hσc)
      (fun s hs => by
        have := (hp.resource s hs).add (hp.human s hs)
        convert this using 1
        simp only [hc'', hσ]
        ring) hp.init ε hε
    filter_upwards [hAK, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    have hII : ∀ {q : ℝ → ℝ}, (∀ s, 0 ≤ s → 0 < q s) → ContinuousOn q (Ici 0) →
        IntervalIntegrable (fun s => Real.exp (-(ρ - n) * s) * u (q s)) volume 0 T :=
      fun hq hqc => ((Real.continuous_exp.comp_continuousOn
        ((continuous_const.mul continuous_id).continuousOn)).mul
        (hucont.comp hqc fun s hs => hq s hs)).mono (by
          rw [uIcc_of_le hT0]; exact Icc_subset_Ici_self) |>.intervalIntegrable
    have hmono : household_objective ρ n u c' T ≤ household_objective ρ n u c'' T := by
      refine intervalIntegral.integral_mono_on hT0 (hII hp.cpos hp.ccont)
        (hII hc''pos (hp.ccont.add hσc)) fun s hs => ?_
      have := humono (mem_Ioi.mpr (hp.cpos s hs.1)) (mem_Ioi.mpr (hc''pos s hs.1))
        (by simp only [hc'']; linarith [hσ0 s hs.1])
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    exact le_trans hmono hT
  refine ⟨⟨hfeas a h c ih heq, hbest⟩, fun a' h' c' ih' he => ⟨hfeas _ _ _ _ he, ?_⟩⟩
  intro k'' h'' c'' ih'' hp ε hε
  filter_upwards [hbest k'' h'' c'' ih'' hp ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  have : household_objective ρ n u c' T = household_objective ρ n u c T := by
    simp only [household_objective]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT0] at hs
    rw [(huniq a' h' c' ih' he s hs.1).2.2.1]
  rw [this]
  exact hT

end AKHPlanner

section AKHPopulation

/-- Acemoglu, **Exercise 11.11**, MS p. 438, for §11.2 with human capital diluted like
physical capital (`n_h = n`): (11.26) becomes `f′(k) − δ_k = f(k) − kf′(k) − δ_h`, free of `n`.
So for any two population growth rates the effective ratios `k*` coincide and so do the
growth rates `g* = (f′(k*) − δ_k − ρ)/θ` of Proposition 11.3. -/
theorem exercise_11_11_human_capital {f f' : ℝ → ℝ} {δk δh ρ θ n1 n2 k1 k2 : ℝ}
    (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k) (hanti : StrictAntiOn f' (Ioi 0))
    (hk1 : 0 < k1) (hk2 : 0 < k2) (h1 : f' k1 - δk - n1 = f k1 - k1 * f' k1 - δh - n1)
    (h2 : f' k2 - δk - n2 = f k2 - k2 * f' k2 - δh - n2) :
    k1 = k2 ∧ akG (f' k1) δk ρ θ = akG (f' k2) δk ρ θ := by
  have hk : k1 = k2 := (akh_psi_strictAnti hfd hanti).injOn hk1 hk2
    (show f' k1 - (f k1 - k1 * f' k1) = f' k2 - (f k2 - k2 * f' k2) by linarith)
  exact ⟨hk, by rw [hk]⟩

/-- `f(k) = 2√k` has `f′(k) = 1/√k`, strictly decreasing and continuous on `(0, ∞)`. -/
theorem akh_sqrt_technology :
    (∀ k : ℝ, 0 < k → HasDerivAt (fun x => 2 * √x) (1 / √k) k) ∧
      StrictAntiOn (fun x : ℝ => 1 / √x) (Ioi 0) ∧
      ContinuousOn (fun x : ℝ => 1 / √x) (Ioi 0) := by
  refine ⟨fun k hk => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · refine ((Real.hasDerivAt_sqrt hk.ne').const_mul 2).congr_deriv ?_
    have : 0 < √k := Real.sqrt_pos.mpr hk
    field_simp
  · have hx' : 0 < √x := Real.sqrt_pos.mpr hx
    exact one_div_lt_one_div_of_lt hx' (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)
  · exact continuousOn_const.div Real.continuous_sqrt.continuousOn
      fun x hx => (Real.sqrt_pos.mpr hx).ne'

/-- Acemoglu, (11.26), MS p. 425, a concrete instance of the hypotheses of `equation_11_26`:
for `f(k) = 2√k`, `ψ(k) = f′(k) − (f(k) − kf′(k)) = 1/√k − √k` tends to `+∞` as `k → 0⁺` and
to `−∞` as `k → ∞`. -/
theorem equation_11_26_instance :
    Tendsto (fun k : ℝ => 1 / √k - (2 * √k - k * (1 / √k))) (𝓝[>] 0) atTop ∧
      Tendsto (fun k : ℝ => 1 / √k - (2 * √k - k * (1 / √k))) atTop atBot := by
  have e : ∀ k : ℝ, 0 < k → 1 / √k - (2 * √k - k * (1 / √k)) = (√k)⁻¹ + -√k := fun k hk => by
    rw [show k * (1 / √k) = √k by rw [mul_one_div, Real.div_sqrt]]
    ring
  refine ⟨?_, ?_⟩
  · have hs : Tendsto (fun k : ℝ => √k) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with k hk using Real.sqrt_pos.mpr hk)
    have h2 : Tendsto (fun k : ℝ => -√k) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).neg
    refine ((tendsto_inv_nhdsGT_zero.comp hs).atTop_add h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using (e k hk).symm
  · have h1 : Tendsto (fun k : ℝ => -√k) atTop atBot :=
      tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun k : ℝ => (√k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    refine (h1.atBot_add h2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [e k hk]
    ring

/-- `√(16/25) = 4/5`. -/
theorem akh_sqrt_16_25 : √(16 / 25 : ℝ) = 4 / 5 := by
  rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Acemoglu, Exercise 11.11, MS p. 438, **false for §11.2 as printed** (human capital not
diluted, `n_h = 0`). With `f(k) = 2√k`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, `θ = 1`: at `n = 0` the
root of (11.26) is `k* = 1` and at `n = 9/20` it is `k* = 16/25`; both economies satisfy the
hypotheses of Proposition 11.3, and their growth rates are `9/20` and `7/10`. So the claim
"population growth has no effect on the equilibrium growth rate" fails for the printed model. -/
theorem exercise_11_11_human_capital_printed_false :
    ¬ ∀ n1 n2 k1 k2 : ℝ, 0 < k1 → 0 < k2 →
      1 / √k1 - 1 / 20 - n1 = 2 * √k1 - k1 * (1 / √k1) - 1 / 20 - 0 →
      (1 / √k1 > 1 / 2 + 1 / 20 ∧ 1 / 2 + 1 / 20 > (1 - 1) * (1 / √k1 - 1 / 20) + n1 * 1 + 1 / 20) →
      1 / √k2 - 1 / 20 - n2 = 2 * √k2 - k2 * (1 / √k2) - 1 / 20 - 0 →
      (1 / √k2 > 1 / 2 + 1 / 20 ∧ 1 / 2 + 1 / 20 > (1 - 1) * (1 / √k2 - 1 / 20) + n2 * 1 + 1 / 20) →
      akG (1 / √k1) (1 / 20) (1 / 2) 1 = akG (1 / √k2) (1 / 20) (1 / 2) 1 := by
  intro h
  have := h 0 (9 / 20) 1 (16 / 25) one_pos (by norm_num)
    (by simp only [Real.sqrt_one]; norm_num) (by simp only [Real.sqrt_one]; norm_num)
    (by rw [akh_sqrt_16_25]; norm_num) (by rw [akh_sqrt_16_25]; norm_num)
  rw [Real.sqrt_one, akh_sqrt_16_25] at this
  unfold akG at this
  norm_num at this

/-- Acemoglu, Proposition 11.3, MS p. 425, a concrete instance (non-vacuity): `f(k) = 2√k`,
`n = n_h = 0`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, log utility, `x₀ = 1`: (11.26) holds at
`k* = 1`, the hypotheses hold, and the balanced plan is an equilibrium with `g* = 9/20`. -/
theorem proposition_11_3_instance :
    akG (1 / √1) (1 / 20) (1 / 2) 1 = 9 / 20 ∧
    AKHEquilibrium (1 / 2) 0 0 (1 / 20) (1 / 20) Real.log (fun x => 2 * √x) (fun x => 1 / √x) 1
      (fun t => 1 / (1 + 1) * (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))
      (fun t => 1 / (1 + 1) * (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))
      (fun t => (1 / √1 - 1 / 20 - 0 - akG (1 / √1) (1 / 20) (1 / 2) 1) *
        (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))
      (fun t => (akG (1 / √1) (1 / 20) (1 / 2) 1 + 1 / 20 + 0) *
        (1 / (1 + 1) * (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))) := by
  obtain ⟨hfd, hanti, hf'c⟩ := akh_sqrt_technology
  refine ⟨by simp only [Real.sqrt_one]; unfold akG; norm_num, ?_⟩
  exact (proposition_11_3 (ρ := 1 / 2) (θ := 1) (n := 0) (nh := 0) (δk := 1 / 20)
    (δh := 1 / 20) (x0 := 1) (ks := 1) one_pos one_pos one_pos hfd hanti hf'c
    (by simp only [Real.sqrt_one]; norm_num)
    ⟨by simp only [Real.sqrt_one]; norm_num, by simp only [Real.sqrt_one]; norm_num⟩
    ak_log_utility.1 ak_log_utility.2).2.1

end AKHPopulation

end Acemoglu.EndogenousGrowth
