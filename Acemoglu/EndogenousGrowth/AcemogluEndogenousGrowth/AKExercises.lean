/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.AKModel

/-! # Exercises 11.3, 11.4 and 11.6 (Acemoglu, variants of the AK model of §11.1)

Acemoglu, *Introduction to Modern Economic Growth*, §11.7, MS pp. 436–437.

* **Exercise 11.3**, `Y = AK + BL` (no population growth, `r = A − δ`, `w = B`). With
  `b = B/(A − δ)`, total wealth `x = k + b` follows the AK budget, so the equilibrium is
  `x(t) = (k₀ + b)e^{g*t}`, `k = x − b`, `c = (A − δ − g*)x` (`ak_ex113_x`, `ak_ex113_k`,
  `ak_ex113_c`):
  (1) it is a competitive equilibrium, and the unique one (`exercise_11_3_1`, via the
  household's optimum `exercise_11_3_household`);
  (2) consumption grows at `g*` from `t = 0` but capital does not: `k̇/k = g*x/k > g*`, strictly
  decreasing in `t` and tending to `g*` (`exercise_11_3_2`);
  (3) the labor share `B/(Ak + B)` falls strictly and tends to zero (`exercise_11_3_3`);
  (4) an unanticipated rise in `B` raises `c(0) = (A − δ − g*)(k(0) + B/(A − δ))` and leaves
  `g*` unchanged (`exercise_11_3_4`);
  (5) the equilibrium solves the optimal growth problem (`exercise_11_3_5`, AKMM `ak_optimal`).
* **Exercise 11.4**, CES `f(k) = A(1 + k^p)^{1/p}` with `p = (σ − 1)/σ` (`ak_ces`) and
  `f′(k) = A(1 + k^{−p})^{(1−p)/p}` (`ak_ces'`, `ak_ces_hasDerivAt`, `ak_ces'_eq`):
  (4) for `σ < 1` (`p < 0`) output per capita is at most `A`, every feasible path has bounded
  capital, and `f′(k) → 0` (`exercise_11_4_4`);
  (5) for `σ > 1` (`0 < p`) `f′(k) > A` and `f′(k) → A`, so along any Euler path
  `c(t) ≥ c(0)e^{(A−δ−ρ)t/θ}`: sustained growth when `A − δ > ρ` (`exercise_11_4_5`);
  (7) the capital share is `k^p/(1 + k^p)`, tending to `1` for `σ > 1` and to `0` for `σ < 1`
  (`exercise_11_4_7`);
  (8) with returns taxed at `τ` the asymptotic Euler growth rate is
  `((1 − τ)(A − δ) − ρ)/θ` (`exercise_11_4_8`).
* **Exercise 11.6**, `y = Ak^α`, log utility: the steady state
  `k*(α) = (αA/(ρ + δ))^{1/(1−α)}` (`exercise_11_6_steady_state`); as `α → 1⁻` the marginal
  product, hence the Euler growth rate, converges to the AK one at every `k`, and `k*(α) → ∞`
  when `A > ρ + δ` (`exercise_11_6_limit`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section Exercise113

/-- Exercise 11.3: total wealth `x(t) = (k₀ + B/(A − δ))e^{g*t}` (capital plus the value of
labor income). -/
noncomputable def ak_ex113_x (A B δ ρ θ k0 t : ℝ) : ℝ :=
  (k0 + B / (A - δ)) * Real.exp (akG A δ ρ θ * t)

/-- Exercise 11.3: equilibrium capital `k(t) = x(t) − B/(A − δ)`. -/
noncomputable def ak_ex113_k (A B δ ρ θ k0 t : ℝ) : ℝ := ak_ex113_x A B δ ρ θ k0 t - B / (A - δ)

/-- Exercise 11.3: equilibrium consumption `c(t) = (A − δ − g*)x(t)`. -/
noncomputable def ak_ex113_c (A B δ ρ θ k0 t : ℝ) : ℝ :=
  (A - δ - 0 - akG A δ ρ θ) * ak_ex113_x A B δ ρ θ k0 t

/-- Acemoglu, Exercise 11.3(2), MS pp. 436–437: the household with `r = A − δ > 0`, wage
`w = B > 0`, no population growth, `θ > 0` and `θ(A − δ) > A − δ − ρ` maximises utility with
the plan `(ak_ex113_k, ak_ex113_c)` from `k₀ > 0`. -/
theorem exercise_11_3_household {A B δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hB : 0 < B) (hk0 : 0 < k0) (hbound : A - δ - ρ < θ * (A - δ - 0))
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    HouseholdOptimal ρ 0 u (fun _ => A - δ) (fun _ => B) k0 (ak_ex113_k A B δ ρ θ k0)
      (ak_ex113_c A B δ ρ θ k0) := by
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hx0 : 0 < k0 + b := by linarith
  have hAK := ak_household_optimal (n := 0) hθ hx0 hbound hconc hu
  have hbr : (A - δ) * b = B := by simp only [hb]; field_simp
  set g := akG A δ ρ θ
  have hm : 0 < A - δ - 0 - g := (ak_bounded_iff hθ).1.mp hbound
  have hkfun : ak_ex113_k A B δ ρ θ k0 = fun s => (k0 + b) * Real.exp (g * s) - b := rfl
  have hcfun : ak_ex113_c A B δ ρ θ k0 = fun s => (A - δ - 0 - g) * ((k0 + b) * Real.exp (g * s)) :=
    rfl
  refine ⟨⟨by simp [hkfun], by rw [hcfun]; exact hAK.1.cpos, by rw [hcfun]; exact hAK.1.ccont,
    fun t ht => ?_, ?_⟩, ?_⟩
  · have := (hAK.1.budget t ht).sub_const b
    rw [hkfun, hcfun]
    convert this using 1
    rw [← hbr]
    ring
  · refine household_npg_of_strict ?_
    have e : ∀ T, household_discount 0 (fun _ => A - δ) T * ak_ex113_k A B δ ρ θ k0 T =
        (k0 + b) * Real.exp (-(A - δ - 0 - g) * T) - b * Real.exp (-(A - δ - 0) * T) :=
      fun T => by
        rw [ak_discount_const]
        simp only [ak_ex113_k, ak_ex113_x]
        have : Real.exp (-(A - δ - 0) * T) * Real.exp (g * T) =
            Real.exp (-(A - δ - 0 - g) * T) := by rw [← Real.exp_add]; ring_nf
        rw [← this]; ring
    simp only [e]
    have h1 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul (k0 + b)
    have h2 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto (ρ := A - δ - 0)
      (by linarith)).const_mul b
    simpa using h1.sub h2
  · intro a' c' hf ε hε
    refine hAK.2 (fun t => a' t + b) c' ⟨by simp [hf.init], hf.cpos, hf.ccont, fun t ht => ?_,
      fun η hη => ?_⟩ ε hε
    · have := (hf.budget t ht).add_const b
      convert this using 1
      rw [← hbr]
      ring
    · filter_upwards [hf.npg η hη] with T hT
      have := mul_nonneg (household_discount_pos 0 (fun _ => A - δ) T).le hb0.le
      nlinarith

/-- Acemoglu, Exercise 11.3(1)–(2), MS pp. 436–437: with `f(k) = Ak + B` (so `R = A`, `w = B`), the
path `(ak_ex113_c, ak_ex113_k)` is a competitive equilibrium (Definition 8.2) and every
competitive equilibrium coincides with it on `[0, ∞)`. -/
theorem exercise_11_3_1 {A B δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hB : 0 < B) (hk0 : 0 < k0) (hg : 0 < akG A δ ρ θ) (hbound : A - δ - ρ < θ * (A - δ - 0))
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    definition_8_2 ρ 0 δ u (fun x => A * x + B) (fun _ => A) k0 (ak_ex113_c A B δ ρ θ k0)
        (ak_ex113_k A B δ ρ θ k0) (fun _ => B) (fun _ => A) ∧
      ∀ c' k' w' R' : ℝ → ℝ,
        definition_8_2 ρ 0 δ u (fun x => A * x + B) (fun _ => A) k0 c' k' w' R' →
        ∀ t, 0 ≤ t → c' t = ak_ex113_c A B δ ρ θ k0 t ∧ k' t = ak_ex113_k A B δ ρ θ k0 t := by
  have hopt := exercise_11_3_household hθ hr hB hk0 hbound hconc.concaveOn hu
  refine ⟨⟨fun t ht => ?_, fun _ _ => rfl, fun _ _ => by ring, hopt⟩, fun c' k' w' R' he t ht => ?_⟩
  · simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (akG A δ ρ θ * t) := Real.one_le_exp (by positivity)
    have hb0 : 0 < B / (A - δ) := div_pos hB hr
    nlinarith
  · have hR : ∀ t, 0 ≤ t → R' t = A := he.rental
    have hw : ∀ t, 0 ≤ t → w' t = B := fun t ht => by rw [he.wage t ht]; ring
    have hopt' : HouseholdOptimal ρ 0 u (fun _ => A - δ) (fun _ => B) k0 k' c' :=
      (ak_householdOptimal_congr (fun t ht => by simp only [hR t ht]) hw).1 he.household
    exact ak_household_unique (u' := fun y => y ^ (-θ)) continuous_const hconc hu hopt' hopt t ht

/-- Acemoglu, Exercise 11.3(2), MS p. 437: **transitional dynamics**. Consumption grows at `g*`
from `t = 0`, but the growth rate of capital `k̇/k = g*x/k` exceeds `g*`, falls strictly over
time and converges to `g*`. -/
theorem exercise_11_3_2 {A B δ ρ θ k0 : ℝ} (hr : 0 < A - δ) (hB : 0 < B) (hk0 : 0 < k0)
    (hg : 0 < akG A δ ρ θ) :
    (∀ t, HasDerivAt (ak_ex113_c A B δ ρ θ k0) (akG A δ ρ θ * ak_ex113_c A B δ ρ θ k0 t) t) ∧
    (∀ t, HasDerivAt (ak_ex113_k A B δ ρ θ k0) (akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t) t) ∧
    (∀ t, 0 ≤ t → akG A δ ρ θ <
      akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t) ∧
    StrictAntiOn (fun t => akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t)
      (Ici 0) ∧
    Tendsto (fun t => akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t)
      atTop (𝓝 (akG A δ ρ θ)) := by
  set g := akG A δ ρ θ
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hxd : ∀ t, HasDerivAt (ak_ex113_x A B δ ρ θ k0) (g * ak_ex113_x A B δ ρ θ k0 t) t :=
    fun t => by
      have := ((hasDerivAt_id' t).const_mul g).exp.const_mul (k0 + b)
      convert this using 1
      · rfl
      · simp only [ak_ex113_x, hb]; ring
  have hk : ∀ t, 0 ≤ t → k0 ≤ ak_ex113_k A B δ ρ θ k0 t := fun t ht => by
    simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
    nlinarith
  have hform : ∀ t, 0 ≤ t → g * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t =
      g + g * b / ak_ex113_k A B δ ρ θ k0 t := fun t ht => by
    have hkp : 0 < ak_ex113_k A B δ ρ θ k0 t := lt_of_lt_of_le hk0 (hk t ht)
    field_simp
    simp only [ak_ex113_k]
    ring
  have hkmono : StrictMonoOn (ak_ex113_k A B δ ρ θ k0) (Ici 0) := fun s _ t _ hst => by
    simp only [ak_ex113_k, ak_ex113_x]
    have : Real.exp (g * s) < Real.exp (g * t) := Real.exp_lt_exp.mpr (by nlinarith)
    have : 0 < k0 + b := by linarith
    nlinarith
  have hktop : Tendsto (ak_ex113_k A B δ ρ θ k0) atTop atTop := by
    have h1 : Tendsto (fun t => Real.exp (g * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)
    have h2 := (h1.const_mul_atTop (by linarith : (0 : ℝ) < k0 + b)).atTop_add
      (tendsto_const_nhds (x := -b))
    refine h2.congr fun t => ?_
    simp only [ak_ex113_k, ak_ex113_x, hb]
    ring
  refine ⟨fun t => ?_, fun t => (hxd t).sub_const b, fun t ht => ?_,
    fun s hs t ht hst => ?_, ?_⟩
  · have := (hxd t).const_mul (A - δ - 0 - g)
    exact this.congr_deriv (show _ = g * ((A - δ - 0 - g) * ak_ex113_x A B δ ρ θ k0 t) by ring)
  · have hkp : 0 < ak_ex113_k A B δ ρ θ k0 t := lt_of_lt_of_le hk0 (hk t ht)
    rw [hform t ht]
    have := div_pos (mul_pos hg hb0) hkp
    linarith
  · have hsp : 0 < ak_ex113_k A B δ ρ θ k0 s := lt_of_lt_of_le hk0 (hk s hs)
    simp only
    rw [hform s hs, hform t ht]
    have := div_lt_div_of_pos_left (mul_pos hg hb0) hsp (hkmono hs ht hst)
    linarith
  · have h := (tendsto_const_nhds (x := g * b)).div_atTop hktop
    have h2 := (tendsto_const_nhds (x := g)).add h
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hform t ht).symm

/-- Acemoglu, Exercise 11.3(3), MS p. 437: **the labor share** `wL/Y = B/(Ak + B)` falls
strictly over time and tends to zero. -/
theorem exercise_11_3_3 {A B δ ρ θ k0 : ℝ} (hA : 0 < A) (hr : 0 < A - δ) (hB : 0 < B)
    (hk0 : 0 < k0) (hg : 0 < akG A δ ρ θ) :
    StrictAntiOn (fun t => B / (A * ak_ex113_k A B δ ρ θ k0 t + B)) (Ici 0) ∧
      Tendsto (fun t => B / (A * ak_ex113_k A B δ ρ θ k0 t + B)) atTop (𝓝 0) := by
  set g := akG A δ ρ θ
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hk : ∀ t, 0 ≤ t → k0 ≤ ak_ex113_k A B δ ρ θ k0 t := fun t ht => by
    simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
    nlinarith
  refine ⟨fun s hs t ht hst => ?_, ?_⟩
  · have hsp : 0 < ak_ex113_k A B δ ρ θ k0 s := lt_of_lt_of_le hk0 (hk s hs)
    have hlt : ak_ex113_k A B δ ρ θ k0 s < ak_ex113_k A B δ ρ θ k0 t := by
      simp only [ak_ex113_k, ak_ex113_x]
      have : Real.exp (g * s) < Real.exp (g * t) := Real.exp_lt_exp.mpr (by nlinarith)
      have : 0 < k0 + b := by linarith
      nlinarith
    simp only
    apply div_lt_div_of_pos_left hB (by positivity)
    nlinarith
  · have h1 : Tendsto (fun t => Real.exp (g * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)
    have h2 : Tendsto (fun t => A * ak_ex113_k A B δ ρ θ k0 t + B) atTop atTop := by
      have := ((h1.const_mul_atTop (by positivity : (0 : ℝ) < A * (k0 + b))).atTop_add
        (tendsto_const_nhds (x := B - A * b)))
      refine this.congr fun t => ?_
      simp only [ak_ex113_k, ak_ex113_x, hb]
      ring
    exact (tendsto_const_nhds (x := B)).div_atTop h2

/-- Acemoglu, Exercise 11.3(4), MS p. 437: **an unanticipated increase in `B`** raises initial
consumption `c(0) = (A − δ − g*)(k₀ + B/(A − δ))` (consumption jumps) and leaves the growth
rate `g* = (A − δ − ρ)/θ`, which does not involve `B`, unchanged. -/
theorem exercise_11_3_4 {A B B' δ ρ θ k0 : ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hbound : A - δ - ρ < θ * (A - δ - 0)) (hBB : B < B') :
    ak_ex113_c A B δ ρ θ k0 0 < ak_ex113_c A B' δ ρ θ k0 0 ∧
      ∀ t, ak_ex113_c A B' δ ρ θ k0 t =
        ak_ex113_c A B' δ ρ θ k0 0 * Real.exp (akG A δ ρ θ * t) := by
  have hm : 0 < A - δ - 0 - akG A δ ρ θ := (ak_bounded_iff hθ).1.mp hbound
  refine ⟨?_, fun t => ?_⟩
  · simp only [ak_ex113_c, ak_ex113_x, mul_zero, Real.exp_zero, mul_one]
    have : B / (A - δ) < B' / (A - δ) := div_lt_div_of_pos_right hBB hr
    nlinarith
  · simp only [ak_ex113_c, ak_ex113_x, mul_zero, Real.exp_zero, mul_one]
    ring

/-- Acemoglu, Exercise 11.3(5), MS p. 437: **the equilibrium is Pareto optimal**: it solves the
optimal growth problem with `f(k) = Ak + B`. Total wealth `k + B/(A − δ)` of any feasible path
follows the AK resource constraint, so AKMM `ak_optimal` applies. -/
theorem exercise_11_3_5 {A B δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hB : 0 < B) (hk0 : 0 < k0) (hg : 0 < akG A δ ρ θ) (hbound : A - δ - ρ < θ * (A - δ - 0))
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    PlannerOptimal ρ 0 δ u (fun x => A * x + B) k0 (ak_ex113_k A B δ ρ θ k0)
      (ak_ex113_c A B δ ρ θ k0) := by
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hbr : (A - δ) * b = B := by simp only [hb]; field_simp
  have hopt := exercise_11_3_household hθ hr hB hk0 hbound hconc hu
  refine ⟨⟨hopt.1.init, fun t ht => ?_, hopt.1.cpos, hopt.1.ccont, fun t ht => ?_⟩,
    fun k' c' hf ε hε => ?_⟩
  · simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (akG A δ ρ θ * t) := Real.one_le_exp (by positivity)
    nlinarith
  · convert hopt.1.budget t ht using 1
    ring
  · have := ak_optimal (n := 0) (k0 := k0 + b) (k' := fun t => k' t + b) hθ (by linarith) hbound
      hconc hu (fun t ht => by linarith [hf.knonneg t ht]) hf.cpos hf.ccont (fun t ht => by
        have := (hf.resource t ht).add_const b
        convert this using 1
        rw [← hbr]
        ring) (by simp [hf.init]) ε hε
    exact this

end Exercise113

section Exercise114

/-- Exercise 11.4: the CES technology per worker, `f(k) = A(1 + k^p)^{1/p}`,
`p = (σ − 1)/σ`. -/
noncomputable def ak_ces (A p k : ℝ) : ℝ := A * (1 + k ^ p) ^ (1 / p)

/-- Exercise 11.4: the CES marginal product `f′(k) = A(1 + k^{−p})^{(1−p)/p}`. -/
noncomputable def ak_ces' (A p k : ℝ) : ℝ := A * (1 + k ^ (-p)) ^ ((1 - p) / p)

/-- The CES marginal product equals `A(1 + k^p)^{1/p − 1}k^{p−1}`. -/
theorem ak_ces'_eq {A p k : ℝ} (hp : p ≠ 0) (hk : 0 < k) :
    ak_ces' A p k = A * (1 + k ^ p) ^ (1 / p - 1) * k ^ (p - 1) := by
  have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
  have h1 : 1 + k ^ (-p) = (1 + k ^ p) * k ^ (-p) := by
    rw [Real.rpow_neg hk.le]; field_simp; ring
  have h2 : (k ^ (-p)) ^ ((1 - p) / p) = k ^ (p - 1) := by
    rw [← Real.rpow_mul hk.le]; congr 1; field_simp; ring
  rw [ak_ces', h1, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hk _).le, h2,
    show (1 - p) / p = 1 / p - 1 by field_simp]
  ring

/-- Exercise 11.4: `f(k) = A(1 + k^p)^{1/p}` has derivative `ak_ces' A p k` at `k > 0`. -/
theorem ak_ces_hasDerivAt {A p k : ℝ} (hp : p ≠ 0) (hk : 0 < k) :
    HasDerivAt (ak_ces A p) (ak_ces' A p k) k := by
  have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
  have hin : HasDerivAt (fun x => 1 + x ^ p) (p * k ^ (p - 1)) k :=
    (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_add 1
  have h := (hin.rpow_const (p := 1 / p) (Or.inl (by positivity))).const_mul A
  rw [ak_ces'_eq hp hk]
  refine h.congr_deriv ?_
  field_simp

/-- Acemoglu, Exercise 11.4(4), MS p. 437: **for `σ < 1` sustained growth is impossible**. With
`p < 0` and `A > 0`: output per capita is at most `A`; every feasible path of the optimal growth
problem with `n + δ > 0` has `k(t) ≤ max(k₀, A/(n + δ))`; and `f′(k) → 0` as `k → ∞`. -/
theorem exercise_11_4_4 {A p n δ k0 : ℝ} (hA : 0 < A) (hp : p < 0) (hnδ : 0 < n + δ) :
    (∀ k, 0 ≤ k → ak_ces A p k ≤ A) ∧
    (∀ k c : ℝ → ℝ, PlannerFeasible n δ (ak_ces A p) k0 k c →
      ∀ t, 0 ≤ t → k t ≤ max k0 (A / (n + δ))) ∧
    Tendsto (ak_ces' A p) atTop (𝓝 0) := by
  have hbound : ∀ k, 0 ≤ k → ak_ces A p k ≤ A := fun k hk => by
    have h0 : 0 ≤ k ^ p := Real.rpow_nonneg hk p
    have : (1 + k ^ p) ^ (1 / p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by rw [one_div]; exact
        (inv_neg''.mpr hp).le)
    unfold ak_ces
    nlinarith
  refine ⟨hbound, fun k c hf t ht => ?_, ?_⟩
  · set d := n + δ
    set φ : ℝ → ℝ := fun s => Real.exp (d * s) * (k s - A / d) with hφ
    have hφd : ∀ s, 0 ≤ s → HasDerivAt φ (Real.exp (d * s) * (ak_ces A p (k s) - A - c s)) s :=
      fun s hs => by
        have := (((hasDerivAt_id' s).const_mul d).exp).mul ((hf.resource s hs).sub_const (A / d))
        convert this using 1
        field_simp
        ring
    have hanti : AntitoneOn φ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (hφd s (le_of_lt hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      rw [(hφd s hs.le).deriv]
      have := hbound (k s) (hf.knonneg s hs.le)
      have := hf.cpos s hs.le
      have hE : 0 < Real.exp (d * s) := Real.exp_pos _
      nlinarith
    have h := hanti self_mem_Ici ht ht
    simp only [hφ, mul_zero, Real.exp_zero, one_mul, hf.init] at h
    have hE : 1 ≤ Real.exp (d * t) := Real.one_le_exp (by positivity)
    rcases le_total k0 (A / d) with h' | h'
    · rw [max_eq_right h']
      by_contra hc
      push Not at hc
      nlinarith
    · rw [max_eq_left h']
      by_contra hc
      push Not at hc
      nlinarith
  · have h1 : Tendsto (fun k : ℝ => 1 + k ^ (-p)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_rpow_atTop (by linarith))
    have hneg : 0 < -((1 - p) / p) := by
      rw [neg_pos]; exact div_neg_of_pos_of_neg (by linarith) hp
    have h2 := (tendsto_rpow_neg_atTop hneg).comp h1
    simp only [neg_neg] at h2
    have h3 := h2.const_mul A
    rw [mul_zero] at h3
    exact h3

/-- Acemoglu, Exercise 11.4(5), MS p. 437: **for `σ > 1` growth is sustained**. With `0 < p`
(`σ > 1`) and `A > 0`, `f′(k) > A` for every `k > 0` and `f′(k) → A` as `k → ∞`; hence along
any path satisfying the Euler equation `ċ = c(f′(k) − δ − ρ)/θ` (`θ > 0`),
`c(t) ≥ c(0)e^{(A−δ−ρ)t/θ}`, which grows without bound when `A − δ > ρ`. -/
theorem exercise_11_4_5 {A p δ ρ θ : ℝ} (hA : 0 < A) (hp : 0 < p) (hp1 : p < 1)
    (hθ : 0 < θ) :
    (∀ k, 0 < k → A < ak_ces' A p k) ∧ Tendsto (ak_ces' A p) atTop (𝓝 A) ∧
    ∀ k c : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < k t) → (∀ t, 0 ≤ t → 0 < c t) →
      (∀ t, 0 ≤ t → HasDerivAt c (c t * ((ak_ces' A p (k t) - δ - ρ) / θ)) t) →
      ∀ t, 0 ≤ t → c 0 * Real.exp (akG A δ ρ θ * t) ≤ c t := by
  have hgt : ∀ k, 0 < k → A < ak_ces' A p k := fun k hk => by
    have : 1 < (1 + k ^ (-p)) ^ ((1 - p) / p) :=
      Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hk (-p)]) (div_pos (by linarith) hp)
    unfold ak_ces'
    nlinarith
  refine ⟨hgt, ?_, fun k c hk hc hcd t ht => ?_⟩
  · have h1 : Tendsto (fun k : ℝ => 1 + k ^ (-p)) atTop (𝓝 (1 + 0)) :=
      (tendsto_rpow_neg_atTop hp).const_add 1
    rw [add_zero] at h1
    have h2 := ((Real.continuousAt_rpow_const 1 ((1 - p) / p) (Or.inl one_ne_zero)).tendsto.comp
      h1).const_mul A
    rw [Real.one_rpow, mul_one] at h2
    exact h2
  · set g := akG A δ ρ θ
    set φ : ℝ → ℝ := fun s => c s * Real.exp (-g * s) with hφ
    have hφd : ∀ s, 0 ≤ s → HasDerivAt φ (c s * Real.exp (-g * s) *
        ((ak_ces' A p (k s) - δ - ρ) / θ - g)) s := fun s hs => by
      have := (hcd s hs).mul ((hasDerivAt_id' s).const_mul (-g)).exp
      convert this using 1
      ring
    have hmono : MonotoneOn φ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (hφd s (le_of_lt hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      rw [(hφd s hs.le).deriv]
      have h1 := hgt (k s) (hk s hs.le)
      have h2 : 0 ≤ (ak_ces' A p (k s) - δ - ρ) / θ - g := by
        simp only [g, akG]
        rw [← sub_div]
        exact div_nonneg (by linarith) hθ.le
      have := hc s hs.le
      positivity
    have h := hmono self_mem_Ici ht ht
    simp only [hφ, mul_zero, Real.exp_zero, mul_one] at h
    have hE : 0 < Real.exp (g * t) := Real.exp_pos _
    have : c t * Real.exp (-g * t) * Real.exp (g * t) = c t := by
      rw [mul_assoc, ← Real.exp_add]; simp
    nlinarith

/-- Acemoglu, Exercise 11.4(7), MS p. 437: **the capital share** `kf′(k)/f(k)` equals
`k^p/(1 + k^p)`; it tends to `1` for `σ > 1` (`p > 0`) and to `0` for `σ < 1` (`p < 0`). -/
theorem exercise_11_4_7 {A p : ℝ} (hA : 0 < A) (hp : p ≠ 0) :
    (∀ k, 0 < k → k * ak_ces' A p k / ak_ces A p k = k ^ p / (1 + k ^ p)) ∧
    (0 < p → Tendsto (fun k : ℝ => k ^ p / (1 + k ^ p)) atTop (𝓝 1)) ∧
    (p < 0 → Tendsto (fun k : ℝ => k ^ p / (1 + k ^ p)) atTop (𝓝 0)) := by
  refine ⟨fun k hk => ?_, fun hp' => ?_, fun hp' => ?_⟩
  · have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
    have h1 : 0 < 1 + k ^ p := by linarith
    rw [ak_ces'_eq hp hk, ak_ces, Real.rpow_sub_one h1.ne', Real.rpow_sub_one hk.ne']
    have : 0 < (1 + k ^ p) ^ (1 / p) := Real.rpow_pos_of_pos h1 _
    field_simp
  · have h1 : Tendsto (fun k : ℝ => k ^ p) atTop atTop := tendsto_rpow_atTop hp'
    have h2 : Tendsto (fun k : ℝ => 1 - (1 + k ^ p)⁻¹) atTop (𝓝 (1 - 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 h1)).const_sub 1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have : 0 < 1 + k ^ p := by linarith [Real.rpow_pos_of_pos hk p]
    field_simp
    ring
  · have h1 : Tendsto (fun k : ℝ => k ^ p) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := -p) (by linarith)
    have h2 : Tendsto (fun k : ℝ => k ^ p / (1 + k ^ p)) atTop (𝓝 (0 / (1 + 0))) :=
      h1.div (h1.const_add 1) (by norm_num)
    rw [add_zero, zero_div] at h2
    exact h2

/-- Acemoglu, Exercise 11.4(8), MS p. 437: with returns to capital taxed at rate `τ`, the
Euler growth rate `((1 − τ)(f′(k) − δ) − ρ)/θ` tends, as `k → ∞` and for `σ > 1`, to the AK
rate `((1 − τ)(A − δ) − ρ)/θ`. -/
theorem exercise_11_4_8 {A p δ ρ θ τ : ℝ} (hA : 0 < A) (hp : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    Tendsto (fun k => ((1 - τ) * (ak_ces' A p k - δ) - ρ) / θ) atTop
      (𝓝 (((1 - τ) * (A - δ) - ρ) / θ)) := by
  have h := (exercise_11_4_5 (δ := δ) (ρ := ρ) hA hp hp1 hθ).2.1
  exact (((h.sub_const δ).const_mul (1 - τ)).sub_const ρ).div_const θ

end Exercise114

section Exercise116

/-- Acemoglu, Exercise 11.6, MS p. 437: with `y = Ak^α` (`0 < α < 1`) and log utility, the
Euler equation `ċ/c = αAk^{α−1} − δ − ρ` vanishes at `k*(α) = (αA/(ρ + δ))^{1/(1−α)}`. -/
theorem exercise_11_6_steady_state {A δ ρ α : ℝ} (hA : 0 < A) (hρδ : 0 < ρ + δ) (hα0 : 0 < α)
    (hα1 : α < 1) :
    α * A * ((α * A / (ρ + δ)) ^ (1 / (1 - α))) ^ (α - 1) = ρ + δ := by
  have hb : 0 < α * A / (ρ + δ) := by positivity
  rw [← Real.rpow_mul hb.le, show 1 / (1 - α) * (α - 1) = -1 by
    field_simp [show (1 - α) ≠ 0 by linarith]; ring, Real.rpow_neg_one]
  field_simp

/-- Acemoglu, Exercise 11.6, MS p. 437 ("as `α → 1` the equilibrium path approaches that of the
AK economy"), the parts formalised: as `α → 1⁻`, at every `k > 0` the marginal product
`αAk^{α−1}` (hence the Euler growth rate) tends to the AK value `A`; and if `A > ρ + δ` the
steady state `k*(α)` tends to `+∞`, so in the limit there is no steady state and growth is
sustained, as in the AK model. -/
theorem exercise_11_6_limit {A δ ρ : ℝ} (hρδ : 0 < ρ + δ) (hAK : ρ + δ < A) :
    (∀ k, 0 < k → Tendsto (fun α => α * A * k ^ (α - 1)) (𝓝[<] 1) (𝓝 A)) ∧
    Tendsto (fun α => (α * A / (ρ + δ)) ^ (1 / (1 - α))) (𝓝[<] 1) atTop := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hc : ContinuousAt (fun α => α * A * k ^ (α - 1)) 1 :=
      (continuousAt_id.mul continuousAt_const).mul
        ((Real.continuousAt_const_rpow hk.ne').comp (continuousAt_id.sub continuousAt_const))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  · set q := (1 + A / (ρ + δ)) / 2 with hq
    have hAρ : 1 < A / (ρ + δ) := by rw [one_lt_div hρδ]; exact hAK
    have hq1 : 1 < q := by simp only [hq]; linarith
    have hqA : q < A / (ρ + δ) := by simp only [hq]; linarith
    have hbase : ∀ᶠ α in 𝓝[<] (1 : ℝ), q ≤ α * A / (ρ + δ) := by
      have hc : ContinuousAt (fun α : ℝ => α * A / (ρ + δ)) 1 := by fun_prop
      have := hc.tendsto.eventually (eventually_ge_nhds (by simpa using hqA))
      exact this.filter_mono nhdsWithin_le_nhds
    have hexp : Tendsto (fun α : ℝ => 1 / (1 - α)) (𝓝[<] 1) atTop := by
      have h1 : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : ContinuousAt (fun α : ℝ => 1 - α) 1 := by fun_prop
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with α hα
          exact sub_pos.mpr (show α < 1 from hα)
      refine (tendsto_inv_nhdsGT_zero.comp h1).congr fun α => ?_
      simp only [Function.comp, one_div]
    have hlow := (tendsto_rpow_atTop_of_base_gt_one q hq1).comp hexp
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hbase, self_mem_nhdsWithin] with α hα hα1
    have hα1' : α < 1 := hα1
    exact Real.rpow_le_rpow (by linarith) hα
      (show (0 : ℝ) ≤ 1 / (1 - α) from div_nonneg zero_le_one (by linarith))

end Exercise116

end Acemoglu.EndogenousGrowth
