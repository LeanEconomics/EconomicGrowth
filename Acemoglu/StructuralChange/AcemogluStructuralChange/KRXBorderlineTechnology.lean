/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXNoSteadyState

/-!
# The borderline economy: technology and capital path

Ingredients of the counterexample in `KRXBorderline`. With `h(τ) = (τ/20) sin(log(1 + τ²))`, the
intensive production function is `f(k) = 2√(k(1 + h(log k)²)) + k`: strictly concave, increasing,
`f(0) = 0`, but `f' > 1` everywhere with `f'(∞) = 1`, so there is no steady state when
`ρ + εg = n + g = 1`.

* `krx_bl_h_hasDerivAt`, `krx_bl_h1_hasDerivAt`, `krx_bl_h1_abs`, `krx_bl_h2_abs`: `h` is slowly
  varying.
* `krx_bl_f_facts`: the standing assumptions on `f`.
* `krx_bl_scalar_ode`: solutions of `τ̇ = 1/W(τ)` by inverting an integral.
* `krx_bl_path`: a path with `k̇ = z = √(k(1 + h(log k)²))` from `k(0) = 1`, `k → ∞`; it solves
  the resource constraint and the Euler equation, and `k/z² = 1/(1 + h(log k)²)`.
* `krx_bl_oscillates`: `k/z²` equals `1` at arbitrarily late dates, and is below every `η > 0` at
  arbitrarily late dates.
* `krx_bl_sojourn`: `log k` changes by a bounded amount on any late interval on which `k/z²` is
  bounded away from `0`.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory

section KRXBorderlineTechnology

/-- `h(τ) = (τ/20) sin(log(1 + τ²))`. -/
noncomputable def krx_bl_h (τ : ℝ) : ℝ := τ / 20 * Real.sin (Real.log (1 + τ ^ 2))

/-- `h'`. -/
noncomputable def krx_bl_h1 (τ : ℝ) : ℝ :=
  (Real.sin (Real.log (1 + τ ^ 2)) +
    2 * τ ^ 2 / (1 + τ ^ 2) * Real.cos (Real.log (1 + τ ^ 2))) / 20

/-- `h''`. -/
noncomputable def krx_bl_h2 (τ : ℝ) : ℝ :=
  (Real.cos (Real.log (1 + τ ^ 2)) * (2 * τ / (1 + τ ^ 2)) +
    (4 * τ / (1 + τ ^ 2) ^ 2 * Real.cos (Real.log (1 + τ ^ 2)) -
      2 * τ ^ 2 / (1 + τ ^ 2) * (Real.sin (Real.log (1 + τ ^ 2)) * (2 * τ / (1 + τ ^ 2))))) / 20

theorem krx_bl_log_hasDerivAt (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.log (1 + τ ^ 2)) (2 * τ / (1 + τ ^ 2)) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
    simpa using (hasDerivAt_pow 2 τ).const_add 1
  exact h1.log (by positivity)

theorem krx_bl_h_hasDerivAt (τ : ℝ) : HasDerivAt krx_bl_h (krx_bl_h1 τ) τ := by
  have h1 := ((hasDerivAt_id' τ).div_const 20).mul (krx_bl_log_hasDerivAt τ).sin
  refine h1.congr_deriv ?_
  unfold krx_bl_h1
  have : (1 + τ ^ 2) ≠ 0 := by positivity
  field_simp

theorem krx_bl_h1_hasDerivAt (τ : ℝ) : HasDerivAt krx_bl_h1 (krx_bl_h2 τ) τ := by
  have h0 : (1 + τ ^ 2) ≠ 0 := by positivity
  have hq : HasDerivAt (fun τ : ℝ => 2 * τ ^ 2 / (1 + τ ^ 2)) (4 * τ / (1 + τ ^ 2) ^ 2) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => 2 * τ ^ 2) (4 * τ) τ := by
      refine ((hasDerivAt_pow 2 τ).const_mul 2).congr_deriv ?_
      norm_num; ring
    have h2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_add 1
    refine (h1.div h2 h0).congr_deriv ?_
    field_simp
    ring
  refine (((krx_bl_log_hasDerivAt τ).sin.add (hq.mul (krx_bl_log_hasDerivAt τ).cos)).div_const
    20).congr_deriv ?_
  unfold krx_bl_h2
  ring

theorem krx_bl_ratio_bounds (τ : ℝ) : |2 * τ / (1 + τ ^ 2)| ≤ 1 ∧
    0 ≤ 2 * τ ^ 2 / (1 + τ ^ 2) ∧ 2 * τ ^ 2 / (1 + τ ^ 2) ≤ 2 ∧
    |4 * τ / (1 + τ ^ 2) ^ 2| ≤ 2 := by
  have h0 : 0 < 1 + τ ^ 2 := by positivity
  have h1 : |2 * τ / (1 + τ ^ 2)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> nlinarith [sq_nonneg (τ - 1), sq_nonneg (τ + 1)]
  refine ⟨h1, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ h0]; nlinarith
  · have e : 4 * τ / (1 + τ ^ 2) ^ 2 = 2 * τ / (1 + τ ^ 2) * (2 / (1 + τ ^ 2)) := by
      field_simp; ring
    have h2 : |2 / (1 + τ ^ 2)| ≤ 2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ h0]; nlinarith [sq_nonneg τ]
    rw [e, abs_mul]
    calc |2 * τ / (1 + τ ^ 2)| * |2 / (1 + τ ^ 2)| ≤ 1 * 2 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2

theorem krx_bl_h1_abs (τ : ℝ) : |krx_bl_h1 τ| ≤ 3 / 20 := by
  obtain ⟨-, h2, h3, -⟩ := krx_bl_ratio_bounds τ
  unfold krx_bl_h1
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  have h4 := Real.abs_sin_le_one (Real.log (1 + τ ^ 2))
  have h5 := Real.abs_cos_le_one (Real.log (1 + τ ^ 2))
  rw [abs_mul, abs_of_nonneg h2]
  have := mul_le_mul h3 h5 (abs_nonneg _) (by norm_num)
  linarith

theorem krx_bl_h2_abs (τ : ℝ) : |krx_bl_h2 τ| ≤ 1 / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := krx_bl_ratio_bounds τ
  unfold krx_bl_h2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have hs := Real.abs_sin_le_one (Real.log (1 + τ ^ 2))
  have hc := Real.abs_cos_le_one (Real.log (1 + τ ^ 2))
  set S := Real.sin (Real.log (1 + τ ^ 2))
  set C := Real.cos (Real.log (1 + τ ^ 2))
  have e1 : |C * (2 * τ / (1 + τ ^ 2))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hc h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have e2 : |4 * τ / (1 + τ ^ 2) ^ 2 * C| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul h4 hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e3 : |2 * τ ^ 2 / (1 + τ ^ 2) * (S * (2 * τ / (1 + τ ^ 2)))| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h2]
    have := mul_le_mul hs h1 (abs_nonneg _) zero_le_one
    exact (mul_le_mul h3 this (by positivity) (by norm_num)).trans (by norm_num)
  have e4 := (abs_add_le (C * (2 * τ / (1 + τ ^ 2))) (4 * τ / (1 + τ ^ 2) ^ 2 * C -
    2 * τ ^ 2 / (1 + τ ^ 2) * (S * (2 * τ / (1 + τ ^ 2)))))
  have e5 := abs_sub (4 * τ / (1 + τ ^ 2) ^ 2 * C)
    (2 * τ ^ 2 / (1 + τ ^ 2) * (S * (2 * τ / (1 + τ ^ 2))))
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem krx_bl_h_abs (τ : ℝ) : |krx_bl_h τ| ≤ |τ| := by
  unfold krx_bl_h
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have h1 := Real.abs_sin_le_one (Real.log (1 + τ ^ 2))
  have h2 := abs_nonneg τ
  have h3 := abs_nonneg (Real.sin (Real.log (1 + τ ^ 2)))
  nlinarith

/-- `√(1 + h²)`, positive. -/
noncomputable def krx_bl_s (τ : ℝ) : ℝ := Real.sqrt (1 + krx_bl_h τ ^ 2)

theorem krx_bl_s_pos (τ : ℝ) : 0 < krx_bl_s τ := Real.sqrt_pos.mpr (by positivity)

theorem krx_bl_s_sq (τ : ℝ) : krx_bl_s τ ^ 2 = 1 + krx_bl_h τ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem krx_bl_s_le (τ : ℝ) : krx_bl_s τ ≤ 1 + |τ| := by
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  have h1 := krx_bl_h_abs τ
  have h2 : krx_bl_h τ ^ 2 ≤ |τ| ^ 2 := by
    rw [← sq_abs (krx_bl_h τ)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [abs_nonneg τ]

theorem krx_bl_s_hasDerivAt (τ : ℝ) :
    HasDerivAt krx_bl_s (krx_bl_h τ * krx_bl_h1 τ / krx_bl_s τ) τ := by
  have h1 : HasDerivAt (fun τ => 1 + krx_bl_h τ ^ 2) (2 * krx_bl_h τ * krx_bl_h1 τ) τ := by
    simpa using ((krx_bl_h_hasDerivAt τ).pow 2).const_add 1
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have := (krx_bl_s_pos τ).ne'
  change 2 * krx_bl_h τ * krx_bl_h1 τ / (2 * krx_bl_s τ) = _
  field_simp

/-- The net marginal product as a function of `τ = log k`:
`Γ(τ) = e^{−τ/2}(1 + h² + 2hh')/√(1 + h²)`. -/
noncomputable def krx_bl_Γ (τ : ℝ) : ℝ :=
  Real.exp (-(τ / 2)) * ((1 + krx_bl_h τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h1 τ) / krx_bl_s τ)

theorem krx_bl_Γ_pos (τ : ℝ) : 0 < krx_bl_Γ τ := by
  have h1 := abs_le.mp (krx_bl_h1_abs τ)
  have h2 : 0 < 1 + krx_bl_h τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h1 τ := by
    nlinarith [sq_nonneg (krx_bl_h τ + krx_bl_h1 τ)]
  exact mul_pos (Real.exp_pos _) (div_pos h2 (krx_bl_s_pos τ))

theorem krx_bl_Γ_strictAnti : StrictAnti krx_bl_Γ := by
  have hd : ∀ τ, HasDerivAt krx_bl_Γ (Real.exp (-(τ / 2)) / krx_bl_s τ *
      (-(1 + krx_bl_h τ ^ 2) / 2 + (2 * krx_bl_h1 τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h2 τ) -
        (2 * krx_bl_h τ * krx_bl_h1 τ) ^ 2 / (2 * (1 + krx_bl_h τ ^ 2)))) τ := fun τ => by
    have hs := (krx_bl_s_pos τ).ne'
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-(τ / 2))) (Real.exp (-(τ / 2)) * (-(1 / 2))) τ :=
      ((hasDerivAt_id' τ).div_const 2).neg.exp
    have hn : HasDerivAt (fun τ => 1 + krx_bl_h τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h1 τ)
        (2 * krx_bl_h τ * krx_bl_h1 τ + (2 * krx_bl_h1 τ * krx_bl_h1 τ +
          2 * krx_bl_h τ * krx_bl_h2 τ)) τ := by
      refine (((krx_bl_h_hasDerivAt τ).pow 2).const_add 1 |>.add
        (((krx_bl_h_hasDerivAt τ).const_mul 2).mul (krx_bl_h1_hasDerivAt τ))).congr_deriv ?_
      norm_num
    refine (he.mul (hn.div (krx_bl_s_hasDerivAt τ) hs)).congr_deriv ?_
    simp only [Pi.div_apply]
    rw [← krx_bl_s_sq τ]
    have h2 : krx_bl_h τ ^ 2 = krx_bl_s τ ^ 2 - 1 := by rw [krx_bl_s_sq]; ring
    field_simp
    ring
  refine strictAnti_of_deriv_neg fun τ => ?_
  rw [(hd τ).deriv]
  refine mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) (krx_bl_s_pos τ)) ?_
  have h1 := abs_le.mp (krx_bl_h1_abs τ)
  have h2 := abs_le.mp (krx_bl_h2_abs τ)
  have h3 : 0 ≤ (2 * krx_bl_h τ * krx_bl_h1 τ) ^ 2 / (2 * (1 + krx_bl_h τ ^ 2)) := by positivity
  have h4 : krx_bl_h1 τ ^ 2 ≤ 9 / 400 := by nlinarith
  have h5 : 2 * krx_bl_h τ * krx_bl_h2 τ ≤ 1 / 4 * (1 + krx_bl_h τ ^ 2) := by
    rcases le_or_gt 0 (krx_bl_h τ) with h | h
    · nlinarith [sq_nonneg (krx_bl_h τ - 1)]
    · nlinarith [sq_nonneg (krx_bl_h τ + 1)]
  nlinarith [sq_nonneg (krx_bl_h τ)]

/-- The production function `f(k) = 2√k √(1 + h(log k)²) + k`. -/
noncomputable def krx_bl_f (k : ℝ) : ℝ := 2 * (Real.sqrt k * krx_bl_s (Real.log k)) + k

theorem krx_bl_f_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt krx_bl_f (krx_bl_Γ (Real.log k) + 1) k := by
  have h1 := ((Real.hasDerivAt_sqrt hk.ne').mul ((krx_bl_s_hasDerivAt (Real.log k)).comp k
    (Real.hasDerivAt_log hk.ne'))).const_mul 2
  refine (h1.add (hasDerivAt_id' k)).congr_deriv ?_
  have hsk := Real.sqrt_pos.mpr hk
  have hs := krx_bl_s_pos (Real.log k)
  have he : Real.exp (-(Real.log k / 2)) = (Real.sqrt k)⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk]
    congr 2; ring
  simp only [krx_bl_Γ, he, Function.comp]
  rw [← krx_bl_s_sq]
  have hk2 : k = Real.sqrt k ^ 2 := (Real.sq_sqrt hk.le).symm
  have hkinv : k⁻¹ = (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt hk.le]
  rw [hkinv]
  field_simp

/-- The standing assumptions on `f`: strictly concave on `[0, ∞)`, differentiable with `f' > 0`
(indeed `f' > 1`) on `(0, ∞)`, `f(0) = 0`. -/
theorem krx_bl_f_facts : StrictConcaveOn ℝ (Ici 0) krx_bl_f ∧
    (∀ k, 0 < k → DifferentiableAt ℝ krx_bl_f k) ∧ (∀ k, 0 < k → 1 < deriv krx_bl_f k) ∧
    krx_bl_f 0 = 0 := by
  have h0 : krx_bl_f 0 = 0 := by simp [krx_bl_f]
  refine ⟨?_, fun k hk => (krx_bl_f_hasDerivAt hk).differentiableAt, fun k hk => ?_, h0⟩
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (fun k hk => ?_) ?_
    · have hk0 : (0 : ℝ) ≤ k := hk
      rcases hk0.eq_or_lt with h | h
      · subst h
        have hw : ContinuousWithinAt krx_bl_f (Ioi 0) 0 := by
          change Tendsto krx_bl_f (𝓝[>] 0) (𝓝 (krx_bl_f 0))
          rw [h0]
          have h1 : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
            have := (Real.continuous_sqrt.tendsto 0).mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            rwa [Real.sqrt_zero] at this
          have h2 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).abs
          rw [abs_zero] at h2
          have h3 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          have h4 := ((h1.add h2).const_mul 2).add h3
          simp only [add_zero, mul_zero] at h4
          refine squeeze_zero' ?_ ?_ h4
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hx0 : 0 < x := hx
            have := krx_bl_s_pos (Real.log x)
            unfold krx_bl_f; positivity
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hx0 : 0 < x := hx
            have hsx := Real.sqrt_pos.mpr hx0
            have h5 := mul_le_mul_of_nonneg_left (krx_bl_s_le (Real.log x)) hsx.le
            have h6 : |Real.log x * x ^ (1 / 2 : ℝ)| = |Real.log x| * Real.sqrt x := by
              rw [abs_mul, ← Real.sqrt_eq_rpow, abs_of_pos hsx]
            rw [h6]
            unfold krx_bl_f
            nlinarith
        exact (continuousWithinAt_Ioi_iff_Ici).mp hw
      · exact (krx_bl_f_hasDerivAt h).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx y hy hxy
      rw [(krx_bl_f_hasDerivAt hx).deriv, (krx_bl_f_hasDerivAt hy).deriv]
      have := krx_bl_Γ_strictAnti (Real.log_lt_log hx hxy)
      linarith
  · rw [(krx_bl_f_hasDerivAt hk).deriv]
    linarith [krx_bl_Γ_pos (Real.log k)]

/-- The scalar equation `τ̇ = 1/W(τ)`, `τ(0) = 0`, for `W` continuous and bounded below by `c > 0`:
a global solution, increasing to `∞`. -/
theorem krx_bl_scalar_ode {W : ℝ → ℝ} {c : ℝ} (hW : Continuous W) (hc : 0 < c)
    (hcW : ∀ s, c ≤ W s) : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      ∀ t, HasDerivAt τ (1 / W (τ t)) t := by
  set Θ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, W s with hΘ
  have hd : ∀ x, HasDerivAt Θ (W x) x := fun x => (hW.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hmono : StrictMono Θ := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]; exact hc.trans_le (hcW x)
  have hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hlin : Monotone fun x => Θ x - c * x := by
    have hd2 : ∀ x, HasDerivAt (fun x => Θ x - c * x) (W x - c * 1) x := fun x =>
      (hd x).sub ((hasDerivAt_id' x).const_mul c)
    refine monotone_of_deriv_nonneg (fun x => (hd2 x).differentiableAt) fun x => ?_
    rw [(hd2 x).deriv]
    linarith [hcW x]
  have h0 : Θ 0 = 0 := by simp [hΘ]
  have htop : Tendsto Θ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := hlin hx
    simp only [h0, mul_zero, sub_zero, id] at this ⊢
    linarith
  have hbot : Tendsto Θ atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc)
    filter_upwards [eventually_le_atBot 0] with x hx
    have := hlin hx
    simp only [h0, mul_zero, sub_zero, id] at this ⊢
    linarith
  have hsurj : Function.Surjective Θ := hcont.surjective htop hbot
  set I := hmono.orderIsoOfSurjective Θ hsurj with hI
  have hIv : ∀ x, I x = Θ x := fun x => rfl
  refine ⟨I.symm, ?_, I.symm.strictMono, I.symm.tendsto_atTop, fun t => ?_⟩
  · rw [OrderIso.symm_apply_eq, hIv, h0]
  · rw [one_div]
    refine HasDerivAt.of_local_left_inverse I.symm.continuous.continuousAt (hd _)
      (hc.trans_le (hcW _)).ne' (Eventually.of_forall fun y => ?_)
    rw [← hIv]; exact I.apply_symm_apply y

/-- The path `k = e^τ`, `z = e^{τ/2}√(1 + h(τ)²)` with `τ̇ = e^{−τ/2}√(1 + h(τ)²)` for `t ≥ 0`,
`τ(0) = 0`, `τ → ∞`. It satisfies `k̇ = f(k) − k − z` (`= z`), `ż = zΓ(τ)/2`, and
`k/z² = 1/(1 + h(τ)²)`. -/
theorem krx_bl_path : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
    (∀ t, 0 ≤ t → HasDerivAt τ (Real.exp (-(τ t / 2)) * krx_bl_s (τ t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun t => Real.exp (τ t)) (krx_bl_f (Real.exp (τ t)) -
      Real.exp (τ t) - Real.exp (τ t / 2) * krx_bl_s (τ t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun t => Real.exp (τ t / 2) * krx_bl_s (τ t))
      (Real.exp (τ t / 2) * krx_bl_s (τ t) * (krx_bl_Γ (τ t) / 2)) t) := by
  set W : ℝ → ℝ := fun s => Real.exp (max s 0 / 2) / krx_bl_s (max s 0) with hWdef
  have hsc : Continuous krx_bl_s :=
    continuous_iff_continuousAt.mpr fun x => (krx_bl_s_hasDerivAt x).continuousAt
  have hWc : Continuous W := by
    have hm : Continuous fun s : ℝ => max s 0 := continuous_id.max continuous_const
    exact (Real.continuous_exp.comp (hm.div_const 2)).div (hsc.comp hm)
      fun s => (krx_bl_s_pos _).ne'
  have hWge : ∀ s, 1 / 2 ≤ W s := fun s => by
    simp only [hWdef]
    rw [le_div_iff₀ (krx_bl_s_pos _)]
    have h1 := krx_bl_s_le (max s 0)
    rw [abs_of_nonneg (le_max_right s 0)] at h1
    have h2 := Real.add_one_le_exp (max s 0 / 2)
    linarith
  obtain ⟨τ, h0, hmono, htop, hd⟩ := krx_bl_scalar_ode hWc (by norm_num) hWge
  have hτd : ∀ t, 0 ≤ t → HasDerivAt τ (Real.exp (-(τ t / 2)) * krx_bl_s (τ t)) t :=
    fun t ht => by
      have hτ0 : 0 ≤ τ t := h0 ▸ hmono.monotone ht
      refine (hd t).congr_deriv ?_
      simp only [hWdef, max_eq_left hτ0]
      rw [Real.exp_neg, one_div_div, div_eq_mul_inv, mul_comm]
  have hee : ∀ x : ℝ, Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := fun x => by
    rw [← Real.exp_add]; congr 1; ring
  have hei : ∀ x : ℝ, Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := fun x => Real.exp_neg _
  refine ⟨τ, h0, hmono, htop, hτd, fun t ht => ?_, fun t ht => ?_⟩
  · refine (hτd t ht).exp.congr_deriv ?_
    have hsq : Real.sqrt (Real.exp (τ t)) = Real.exp (τ t / 2) := by
      rw [hee (τ t)]; exact Real.sqrt_mul_self (Real.exp_pos _).le
    unfold krx_bl_f
    rw [Real.log_exp, hsq, hei, hee (τ t)]
    have := (Real.exp_pos (τ t / 2)).ne'
    field_simp
    ring
  · have h1 := ((hτd t ht).div_const 2).exp.mul
      ((krx_bl_s_hasDerivAt (τ t)).comp t (hτd t ht))
    refine h1.congr_deriv ?_
    have h2 := (Real.exp_pos (τ t / 2)).ne'
    have h3 := (krx_bl_s_pos (τ t)).ne'
    unfold krx_bl_Γ
    rw [hei, ← krx_bl_s_sq]
    simp only [Function.comp]
    field_simp

/-- `1/(1 + h²)` returns to `1`, and falls below every `η > 0`, at arbitrarily large `τ`. -/
theorem krx_bl_oscillates : (∃ᶠ τ in atTop, krx_bl_h τ = 0) ∧
    ∀ M : ℝ, ∃ᶠ τ in atTop, M < krx_bl_h τ ^ 2 := by
  have hinv : ∀ v : ℝ, 0 ≤ v → 1 + Real.sqrt (Real.exp v - 1) ^ 2 = Real.exp v := fun v hv => by
    rw [Real.sq_sqrt (by linarith [Real.one_le_exp hv])]; ring
  have hbig : ∀ T v : ℝ, 0 ≤ v → T ^ 2 ≤ v → T ≤ Real.sqrt (Real.exp v - 1) := fun T v hv hT => by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [Real.add_one_le_exp v]
  constructor
  · refine frequently_atTop.mpr fun T => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (T ^ 2)
    have hv : (0 : ℝ) ≤ n * Real.pi := by positivity
    have hvT : T ^ 2 ≤ n * Real.pi := by
      have := Real.pi_gt_three
      have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    refine ⟨Real.sqrt (Real.exp (n * Real.pi) - 1), hbig T _ hv hvT, ?_⟩
    unfold krx_bl_h
    rw [hinv _ hv, Real.log_exp, Real.sin_nat_mul_pi, mul_zero]
  · intro M
    refine frequently_atTop.mpr fun T => ?_
    set T' := max T (20 * (|M| + 1)) with hT'
    obtain ⟨n, hn⟩ := exists_nat_ge (T' ^ 2)
    have hv : (0 : ℝ) ≤ Real.pi / 2 + n * (2 * Real.pi) := by positivity
    have hvT : T' ^ 2 ≤ Real.pi / 2 + n * (2 * Real.pi) := by
      have := Real.pi_gt_three
      have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h1 := hbig T' _ hv hvT
    refine ⟨_, (le_max_left _ _).trans h1, ?_⟩
    unfold krx_bl_h
    rw [hinv _ hv, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    have h2 : |M| + 1 ≤ Real.sqrt (Real.exp (Real.pi / 2 + n * (2 * Real.pi)) - 1) / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith [(le_max_right T (20 * (|M| + 1))).trans h1]
    have h3 := le_abs_self M
    have h4 := abs_nonneg M
    nlinarith

/-- Far out, an interval on which `|h| ≤ M` has length at most `40M`: there `|h'| ≥ 1/20`. -/
theorem krx_bl_sojourn {M : ℝ} (hM : 0 < M) : ∃ T, 0 < T ∧ ∀ a b, T ≤ a → a ≤ b →
    (∀ τ, a ≤ τ → τ ≤ b → |krx_bl_h τ| ≤ M) → b - a ≤ 40 * M := by
  refine ⟨200 * M + 10, by positivity, fun a b ha hab hh => ?_⟩
  by_contra hcon
  push Not at hcon
  have hab' : a < b := by linarith
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope krx_bl_h krx_bl_h1 hab'
    (fun x _ => (krx_bl_h_hasDerivAt x).continuousAt.continuousWithinAt)
    fun x _ => krx_bl_h_hasDerivAt x
  have hcT : 200 * M + 10 ≤ c := ha.trans hc.1.le
  have hc0 : 0 < c := by linarith
  -- upper bound on `|h'(c)|`
  have hup : |krx_bl_h1 c| < 1 / 20 := by
    rw [hce, abs_div, abs_of_pos (sub_pos.mpr hab'), div_lt_iff₀ (sub_pos.mpr hab')]
    have h1 := hh a le_rfl hab
    have h2 := hh b hab le_rfl
    have h3 := abs_sub (krx_bl_h b) (krx_bl_h a)
    linarith
  -- lower bound on `|h'(c)|`
  have hsin : |Real.sin (Real.log (1 + c ^ 2))| ≤ 1 / 10 := by
    have h1 := hh c hc.1.le hc.2.le
    unfold krx_bl_h at h1
    rw [abs_mul, abs_of_pos (by positivity : 0 < c / 20)] at h1
    by_contra h2
    push Not at h2
    have h3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < c / 20)
    linarith
  have hratio : 19 / 10 ≤ 2 * c ^ 2 / (1 + c ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcos : 9 / 10 ≤ |Real.cos (Real.log (1 + c ^ 2))| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]
    have h1 := Real.sin_sq_add_cos_sq (Real.log (1 + c ^ 2))
    have h2 := abs_le.mp hsin
    nlinarith
  unfold krx_bl_h1 at hup
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hup
  have h1 := abs_sub_abs_le_abs_add (2 * c ^ 2 / (1 + c ^ 2) * Real.cos (Real.log (1 + c ^ 2)))
    (Real.sin (Real.log (1 + c ^ 2)))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 / (1 + c ^ 2)),
    add_comm _ (Real.sin (Real.log (1 + c ^ 2)))] at h1
  have h2 := mul_le_mul hratio hcos (by norm_num) (by positivity)
  linarith

end KRXBorderlineTechnology

end Acemoglu.StructuralChange
