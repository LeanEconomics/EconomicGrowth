/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Growth regressions: population OLS biases (Acemoglu §3.2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 3, MS pp. 93–96.
Countries are draws `ω` from a probability space `(Ω, μ)`; the regressor is initial log income
`x = log y_{i,t−1}`. The population OLS slope of `G` on `x` is `Cov(G, x)/Var(x)`
(`growthRegSlope`, with `Var(x) = Cov(x, x)`). Everything is exact covariance algebra
(Mathlib's `covariance`), with no sampling or asymptotics.

* (3.9) estimated when (3.10) is true: `equation_3_10_omitted_bias` (slope
  `= b₁ + Cov(b_{0i}, x)/Var(x)`, so it is below `b₁` iff `Cov(b_{0i}, x) < 0`);
  `equation_3_10_omitted_bias_instance` (a Gaussian example with `Cov(b_{0i}, x) < 0`).
* Point (2), MS p. 95, measurement error `ỹ = y e^u` in both measured growth and initial income:
  `growth_regression_measurement_error` (slope `= (b₁ Var x − Var u)/(Var x + Var u)`; the bias is
  `−(1 + b₁) Var u/(Var x + Var u)`, negative iff `b₁ > −1`; with `b₁ = 0`, a negative slope with
  no convergence); `growth_regression_measurement_error_instance` (Gaussian instance, slope
  `(b₁ − 1)/2`); `growth_regression_measurement_bias_printed_false` (the bias is positive when
  `b₁ < −1`, so "negative bias" needs `b₁ > −1`).
* Classical errors in the regressor only: `growth_regression_attenuation` (slope
  `= b₁ Var x/(Var x + Var u)`: same sign, strictly smaller in absolute value).
* Point (1), MS p. 95 (endogenous controls): `growth_regression_endogenous_control` (with a
  control `X` correlated with the error, the population coefficient on `x` in the regression on
  `(X, x)` is `b₁ − Cov(X, x) Cov(ε, X)/det`, so it equals `b₁` iff `Cov(X, x) = 0` or
  `Cov(ε, X) = 0`).
-/

open MeasureTheory ProbabilityTheory

namespace Acemoglu.SolowData

section GrowthRegressions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Population OLS slope of `G` on `x` (with a constant): `Cov(G, x)/Var(x)`. -/
noncomputable def growthRegSlope (G x : Ω → ℝ) (μ : Measure Ω) : ℝ := cov[G, x; μ] / cov[x, x; μ]

theorem growthReg_cov_add_left [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[fun ω => X ω + Y ω, Z; μ] = cov[X, Z; μ] + cov[Y, Z; μ] :=
  covariance_add_left hX hY hZ

theorem growthReg_cov_add_right [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[Z, fun ω => X ω + Y ω; μ] = cov[Z, X; μ] + cov[Z, Y; μ] := by
  rw [covariance_comm, growthReg_cov_add_left hX hY hZ, covariance_comm, covariance_comm Y]

theorem growthReg_cov_sub_left [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[fun ω => X ω - Y ω, Z; μ] = cov[X, Z; μ] - cov[Y, Z; μ] :=
  covariance_sub_left hX hY hZ

/-- Covariance of `b₀ + b₁ x + ε` with `z`. -/
theorem growthReg_cov_linear [IsFiniteMeasure μ] {b0 x e z : Ω → ℝ} (b1 : ℝ) (hb0 : MemLp b0 2 μ)
    (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hz : MemLp z 2 μ) :
    cov[fun ω => b0 ω + b1 * x ω + e ω, z; μ] =
      cov[b0, z; μ] + b1 * cov[x, z; μ] + cov[e, z; μ] := by
  rw [growthReg_cov_add_left (X := fun ω => b0 ω + b1 * x ω) (hb0.add (hx.const_mul b1)) he hz,
    growthReg_cov_add_left hb0 (hx.const_mul b1) hz, covariance_const_mul_left]

/-- Acemoglu, MS p. 94: if the true model is (3.10), `g = b_{0i} + b₁ log y_{i,t−1} + ε` with
`Cov(ε, x) = 0`, the population slope of (3.9) is `b₁ + Cov(b_{0i}, x)/Var(x)`: it is below `b₁`
(negative bias) iff `Cov(b_{0i}, log y_{i,t−1}) < 0`. -/
theorem equation_3_10_omitted_bias [IsFiniteMeasure μ] {b0 x e : Ω → ℝ} {b1 : ℝ}
    (hb0 : MemLp b0 2 μ) (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hex : cov[e, x; μ] = 0)
    (hvar : 0 < cov[x, x; μ]) :
    growthRegSlope (fun ω => b0 ω + b1 * x ω + e ω) x μ = b1 + cov[b0, x; μ] / cov[x, x; μ] ∧
      (growthRegSlope (fun ω => b0 ω + b1 * x ω + e ω) x μ < b1 ↔ cov[b0, x; μ] < 0) := by
  have hs : growthRegSlope (fun ω => b0 ω + b1 * x ω + e ω) x μ =
      b1 + cov[b0, x; μ] / cov[x, x; μ] := by
    unfold growthRegSlope
    rw [growthReg_cov_linear b1 hb0 hx he hx, hex]
    field_simp
    ring
  refine ⟨hs, ?_⟩
  rw [hs, add_lt_iff_neg_left, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h, hvar⟩

theorem growthReg_gaussian_var : cov[id, id; gaussianReal 0 1] = 1 := by
  rw [covariance_self aemeasurable_id, variance_id_gaussianReal]
  rfl

/-- Non-vacuity of `equation_3_10_omitted_bias`: countries with `log y ∼ N(0, 1)` and intercept
`b_{0i} = −log y_i`, so `Cov(b_{0i}, x) = −1 < 0`: the population slope of (3.9) is
`b₁ − 1 < b₁`. -/
theorem equation_3_10_omitted_bias_instance (b1 : ℝ) :
    growthRegSlope (fun ω : ℝ => -ω + b1 * id ω + 0) id (gaussianReal 0 1) = b1 - 1 := by
  have hx : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have h := (equation_3_10_omitted_bias (μ := gaussianReal 0 1) (b0 := fun ω : ℝ => -ω)
    (e := fun _ => 0) (b1 := b1) hx.neg hx (memLp_const 0) (covariance_const_left 0)
    (by rw [growthReg_gaussian_var]; norm_num)).1
  have hneg : cov[fun ω : ℝ => -ω, id; gaussianReal 0 1] = -cov[id, id; gaussianReal 0 1] :=
    covariance_fun_neg_left (X := id)
  rw [h, hneg, growthReg_gaussian_var]
  ring

/-- Acemoglu, point (2), MS p. 95: measured income is `ỹ = y e^u`, so the regressor is
`x̃ = x + u_{t−1}` and measured growth is `g + u_t − u_{t−1}`. With the true model
`g = c + b₁ x + ε` and `ε, u_t, u_{t−1}, x` pairwise uncorrelated (`u` serially uncorrelated), the
population slope is `(b₁ Var x − Var u)/(Var x + Var u)`; its bias is
`−(1 + b₁) Var u/(Var x + Var u)`, negative iff `b₁ > −1`; in particular with no convergence
(`b₁ = 0`) the slope is negative. -/
theorem growth_regression_measurement_error [IsProbabilityMeasure μ] {x e u v : Ω → ℝ} {c b1 : ℝ}
    (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hex : cov[e, x; μ] = 0) (heu : cov[e, u; μ] = 0) (hux : cov[u, x; μ] = 0)
    (hvx : cov[v, x; μ] = 0) (hvu : cov[v, u; μ] = 0) (hvarx : 0 < cov[x, x; μ])
    (hvaru : 0 < cov[u, u; μ]) :
    growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ =
        (b1 * cov[x, x; μ] - cov[u, u; μ]) / (cov[x, x; μ] + cov[u, u; μ]) ∧
      growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ - b1 =
        -((1 + b1) * cov[u, u; μ] / (cov[x, x; μ] + cov[u, u; μ])) ∧
      (growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ < b1 ↔
        -1 < b1) := by
  have hxu : MemLp (fun ω => x ω + u ω) 2 μ := hx.add hu
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hG1 : MemLp (fun ω => c + b1 * x ω + e ω) 2 μ := (hc.add (hx.const_mul b1)).add he
  have hnum : cov[fun ω => c + b1 * x ω + e ω + v ω - u ω, fun ω => x ω + u ω; μ] =
      b1 * cov[x, x; μ] - cov[u, u; μ] := by
    rw [growthReg_cov_sub_left (X := fun ω => c + b1 * x ω + e ω + v ω) (hG1.add hv) hu hxu,
      growthReg_cov_add_left (X := fun ω => c + b1 * x ω + e ω) hG1 hv hxu,
      growthReg_cov_linear b1 hc hx he hxu, covariance_const_left,
      growthReg_cov_add_right hx hu hx, growthReg_cov_add_right hx hu he,
      growthReg_cov_add_right hx hu hv, growthReg_cov_add_right hx hu hu,
      hex, heu, hvx, hvu, covariance_comm x u, hux]
    ring
  have hden : cov[fun ω => x ω + u ω, fun ω => x ω + u ω; μ] = cov[x, x; μ] + cov[u, u; μ] := by
    rw [growthReg_cov_add_left hx hu hxu, growthReg_cov_add_right hx hu hx,
      growthReg_cov_add_right hx hu hu, covariance_comm x u, hux]
    ring
  have hs : growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ =
      (b1 * cov[x, x; μ] - cov[u, u; μ]) / (cov[x, x; μ] + cov[u, u; μ]) := by
    unfold growthRegSlope
    rw [hnum, hden]
  have hpos : 0 < cov[x, x; μ] + cov[u, u; μ] := by linarith
  have hb : growthRegSlope (fun ω => c + b1 * x ω + e ω + v ω - u ω) (fun ω => x ω + u ω) μ - b1 =
      -((1 + b1) * cov[u, u; μ] / (cov[x, x; μ] + cov[u, u; μ])) := by
    rw [hs]
    field_simp
    ring
  refine ⟨hs, hb, ?_⟩
  rw [← sub_neg, hb, neg_lt_zero, div_pos_iff_of_pos_right hpos]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith
  · intro h
    exact mul_pos (by linarith) hvaru

theorem growthReg_prod_memLp :
    MemLp (fun p : ℝ × ℝ => p.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      MemLp (fun p : ℝ × ℝ => p.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hx : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  exact ⟨hx.comp_fst _, hx.comp_snd _⟩

theorem growthReg_prod_cov :
    cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.1;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.1;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 := by
  have hx : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := covariance_map_fun (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (X := id) (Y := id) (Z := Prod.fst) aestronglyMeasurable_id aestronglyMeasurable_id
      measurable_fst.aemeasurable
    rw [Measure.map_fst_prod, measure_univ, one_smul, growthReg_gaussian_var] at h
    exact h.symm
  · have h := covariance_map_fun (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (X := id) (Y := id) (Z := Prod.snd) aestronglyMeasurable_id aestronglyMeasurable_id
      measurable_snd.aemeasurable
    rw [Measure.map_snd_prod, measure_univ, one_smul, growthReg_gaussian_var] at h
    exact h.symm
  · rw [covariance_comm]
    exact covariance_fst_snd_prod (X := id) (Y := id) hx hx

/-- Non-vacuity of `growth_regression_measurement_error`: `x, u` independent `N(0, 1)`,
`ε = u_t = 0`. The population slope is `(b₁ − 1)/2`. -/
theorem growth_regression_measurement_error_instance (c b1 : ℝ) :
    growthRegSlope (fun p : ℝ × ℝ => c + b1 * p.1 + 0 + 0 - p.2) (fun p => p.1 + p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) = (b1 - 1) / 2 := by
  obtain ⟨hx, hu⟩ := growthReg_prod_memLp
  obtain ⟨h11, h22, h21⟩ := growthReg_prod_cov
  have h := (growth_regression_measurement_error (c := c) (b1 := b1) (x := fun p : ℝ × ℝ => p.1)
    (u := fun p : ℝ × ℝ => p.2) (e := fun _ => 0) (v := fun _ => 0) hx (memLp_const 0) hu
    (memLp_const 0)
    (covariance_const_left 0) (covariance_const_left 0) h21 (covariance_const_left 0)
    (covariance_const_left 0) (by rw [h11]; norm_num) (by rw [h22]; norm_num)).1
  rw [h, h11, h22]
  ring

/-- Acemoglu, MS p. 95, says the shared measurement error leads "to a negative bias" in `b₁`
without qualification. As printed this fails: with `b₁ = −2 < −1` the population slope in the
Gaussian instance is `−3/2 > b₁` (positive bias). The correct statement (bias negative iff
`b₁ > −1`, which holds for the convergence coefficients of interest) is
`growth_regression_measurement_error`. -/
theorem growth_regression_measurement_bias_printed_false :
    ¬ ∀ (c b1 : ℝ), growthRegSlope (fun p : ℝ × ℝ => c + b1 * p.1 + 0 + 0 - p.2)
      (fun p => p.1 + p.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) < b1 := by
  intro h
  have := h 0 (-2)
  rw [growth_regression_measurement_error_instance] at this
  norm_num at this

/-- Classical errors in variables (error only in the regressor `x̃ = x + u`, `u` uncorrelated with
`x` and `ε`): the population slope is `b₁ Var x/(Var x + Var u)`, so it has the sign of `b₁` and is
strictly smaller in absolute value when `b₁ ≠ 0` (attenuation towards zero). -/
theorem growth_regression_attenuation [IsProbabilityMeasure μ] {x e u : Ω → ℝ} {c b1 : ℝ}
    (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hu : MemLp u 2 μ) (hex : cov[e, x; μ] = 0)
    (heu : cov[e, u; μ] = 0) (hux : cov[u, x; μ] = 0) (hvarx : 0 < cov[x, x; μ])
    (hvaru : 0 < cov[u, u; μ]) :
    growthRegSlope (fun ω => c + b1 * x ω + e ω) (fun ω => x ω + u ω) μ =
        b1 * (cov[x, x; μ] / (cov[x, x; μ] + cov[u, u; μ])) ∧
      0 < cov[x, x; μ] / (cov[x, x; μ] + cov[u, u; μ]) ∧
      cov[x, x; μ] / (cov[x, x; μ] + cov[u, u; μ]) < 1 := by
  have hxu : MemLp (fun ω => x ω + u ω) 2 μ := hx.add hu
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hpos : 0 < cov[x, x; μ] + cov[u, u; μ] := by linarith
  refine ⟨?_, div_pos hvarx hpos, (div_lt_one hpos).mpr (by linarith)⟩
  unfold growthRegSlope
  rw [growthReg_cov_linear b1 hc hx he hxu, covariance_const_left,
    growthReg_cov_add_right hx hu hx, growthReg_cov_add_right hx hu he,
    growthReg_cov_add_left hx hu hxu, growthReg_cov_add_right hx hu hx,
    growthReg_cov_add_right hx hu hu, hex, heu, covariance_comm x u, hux]
  field_simp
  ring

/-- Acemoglu, point (1), MS p. 95: the population regression of `g = β X + b₁ x + ε` on a control
`X` and `x` (with `Cov(ε, x) = 0` but possibly `Cov(ε, X) ≠ 0`, `X` endogenous). With
`det = Var X · Var x − Cov(X, x)² > 0` the normal equations have a unique solution `(β̂, b̂)`, and
`b̂ = b₁ − Cov(X, x) Cov(ε, X)/det`; so `b̂ = b₁` iff `Cov(X, x) = 0` or `Cov(ε, X) = 0`. -/
theorem growth_regression_endogenous_control [IsFiniteMeasure μ] {X x e : Ω → ℝ} {β b1 : ℝ}
    (hX : MemLp X 2 μ) (hx : MemLp x 2 μ) (he : MemLp e 2 μ) (hex : cov[e, x; μ] = 0)
    (hdet : 0 < cov[X, X; μ] * cov[x, x; μ] - cov[X, x; μ] ^ 2) :
    ∃! p : ℝ × ℝ,
      cov[fun ω => β * X ω + b1 * x ω + e ω, X; μ] = p.1 * cov[X, X; μ] + p.2 * cov[x, X; μ] ∧
      cov[fun ω => β * X ω + b1 * x ω + e ω, x; μ] = p.1 * cov[X, x; μ] + p.2 * cov[x, x; μ] ∧
      p.2 = b1 - cov[X, x; μ] * cov[e, X; μ] /
        (cov[X, X; μ] * cov[x, x; μ] - cov[X, x; μ] ^ 2) ∧
      (p.2 = b1 ↔ cov[X, x; μ] = 0 ∨ cov[e, X; μ] = 0) := by
  have hcX : cov[fun ω => β * X ω + b1 * x ω + e ω, X; μ] =
      β * cov[X, X; μ] + b1 * cov[x, X; μ] + cov[e, X; μ] := by
    rw [growthReg_cov_linear b1 (hX.const_mul β) hx he hX, covariance_const_mul_left]
  have hcx : cov[fun ω => β * X ω + b1 * x ω + e ω, x; μ] =
      β * cov[X, x; μ] + b1 * cov[x, x; μ] := by
    rw [growthReg_cov_linear b1 (hX.const_mul β) hx he hx, covariance_const_mul_left, hex,
      add_zero]
  rw [hcX, hcx, covariance_comm x X]
  set a := cov[X, X; μ]
  set b := cov[X, x; μ]
  set d := cov[x, x; μ]
  set r := cov[e, X; μ]
  have hD : a * d - b ^ 2 ≠ 0 := hdet.ne'
  have key : ∀ p : ℝ × ℝ, (β * a + b1 * b + r = p.1 * a + p.2 * b ∧
      β * b + b1 * d = p.1 * b + p.2 * d) ↔
      p = (β + r * d / (a * d - b ^ 2), b1 - b * r / (a * d - b ^ 2)) := by
    intro p
    constructor
    · rintro ⟨h1, h2⟩
      have e2' : b1 - p.2 = b * r / (a * d - b ^ 2) := by
        rw [eq_div_iff hD]
        linear_combination (-b) * h1 + a * h2
      have e1' : p.1 - β = r * d / (a * d - b ^ 2) := by
        rw [eq_div_iff hD]
        linear_combination (-d) * h1 + b * h2
      have e2 : p.2 = b1 - b * r / (a * d - b ^ 2) := by linarith
      have e1 : p.1 = β + r * d / (a * d - b ^ 2) := by linarith
      exact Prod.ext e1 e2
    · rintro rfl
      constructor <;> field_simp <;> ring
  refine ⟨(β + r * d / (a * d - b ^ 2), b1 - b * r / (a * d - b ^ 2)), ?_, ?_⟩
  · refine ⟨((key _).mpr rfl).1, ((key _).mpr rfl).2, rfl, ?_⟩
    simp only [sub_eq_self, div_eq_zero_iff, mul_eq_zero, hD, or_false]
  · rintro p ⟨h1, h2, -, -⟩
    exact (key p).mp ⟨h1, h2⟩

/-- Non-vacuity of `growth_regression_endogenous_control` with a correlated control: with
`(z₁, z₂)` independent `N(0, 1)`, `X = z₁`, `x = z₁ + z₂` and error `ε = z₁ − z₂` (uncorrelated
with `x`, correlated with `X`), `det = 1 > 0`, `Cov(X, x) = Cov(ε, X) = 1`, so the coefficient on
`x` is `b₁ − 1 ≠ b₁`. -/
theorem growth_regression_endogenous_control_instance :
    cov[fun p : ℝ × ℝ => p.1 - p.2, fun p => p.1 + p.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 ∧
      cov[fun p : ℝ × ℝ => p.1, fun p => p.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] *
          cov[fun p : ℝ × ℝ => p.1 + p.2, fun p => p.1 + p.2;
            (gaussianReal 0 1).prod (gaussianReal 0 1)] -
        cov[fun p : ℝ × ℝ => p.1, fun p => p.1 + p.2;
            (gaussianReal 0 1).prod (gaussianReal 0 1)] ^ 2 = 1 ∧
      cov[fun p : ℝ × ℝ => p.1, fun p => p.1 + p.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun p : ℝ × ℝ => p.1 - p.2, fun p => p.1;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
  obtain ⟨hx, hu⟩ := growthReg_prod_memLp
  obtain ⟨h11, h22, h21⟩ := growthReg_prod_cov
  have h12 : cov[fun p : ℝ × ℝ => p.1, fun p => p.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 := by
    rw [covariance_comm]; exact h21
  have hs : MemLp (fun p : ℝ × ℝ => p.1 + p.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hx.add hu
  have hxs : cov[fun p : ℝ × ℝ => p.1, fun p => p.1 + p.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    rw [growthReg_cov_add_right hx hu hx, h11, h12, add_zero]
  refine ⟨?_, ?_, hxs, ?_⟩
  · rw [growthReg_cov_sub_left hx hu hs, growthReg_cov_add_right hx hu hx,
      growthReg_cov_add_right hx hu hu, h11, h12, h21, h22]
    norm_num
  · rw [hxs, growthReg_cov_add_left hx hu hs, growthReg_cov_add_right hx hu hx,
      growthReg_cov_add_right hx hu hu, h11, h12, h21, h22]
    norm_num
  · rw [growthReg_cov_sub_left hx hu hx, h11, h21]
    norm_num

end GrowthRegressions

end Acemoglu.SolowData
