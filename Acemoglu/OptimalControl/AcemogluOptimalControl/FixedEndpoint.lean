/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.MaximumPrinciple

/-! # Fixed terminal state: Theorem 7.2, the Euler–Lagrange equation (Acemoglu, §7.1)

Acemoglu, *Introduction to Modern Economic Growth*, §7.1 (MS pp. 264–265), Exercises 7.3–7.5,
7.8.

* Theorem 7.2 (fixed endpoint): printed `theorem_7_2_printed` is false
  (`theorem_7_2_printed_false`: `f = y`, `ẋ = y²`, `x(0) = x(1) = 0`, only `y = 0` is
  feasible, `theorem_7_2_only_zero`). Corrected conclusion with the multiplier `λ₀ ∈ {0, 1}`:
  `theorem_7_2_conclusion`; the general statement `theorem_7_2_statement` is deferred
  (decision 6) and proved in the abnormal counterexample (`theorem_7_2_abnormal`) and in the
  normal calculus-of-variations case `g = y` (`theorem_7_2_euler_lagrange`).
* Exercise 7.5: `exercise_7_5` (no nontrivial feasible variations in the counterexample).
* Exercise 7.3 (Euler–Lagrange): `eulerLagrange_first_variation`, the du Bois-Reymond form
  `eulerLagrange_integrated`, and `exercise_7_3`.
* Mangasarian with fixed endpoint `theorem_7_4_fixed`; Exercise 7.8 (Arrow with fixed endpoint,
  maximum condition assumed): `exercise_7_8`.
* Exercise 7.4 (shortest path): `shortestPath_C1`, `shortestPath_tangent`,
  `shortestPath_injective`, sufficiency `exercise_7_4_line_optimal`, necessity `exercise_7_4`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section FixedEndpoint

/-- Theorem 7.2 as printed (MS p. 265): for the fixed-endpoint problem (7.11), an optimal
uniformly interior continuous control admits a `C¹` costate with (7.9) and (7.10). -/
def theorem_7_2_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 x1 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))

/-- The conclusion of Theorem 7.2 corrected (Pontryagin's form, cf. footnote 3, MS p. 268):
there are `λ₀ ∈ {0, 1}` and a `C¹` costate `λ`, not both zero, with `λ₀ f_y + λ g_y = 0` and
`λ̇ = −(λ₀ f_x + λ g_x)` on `[0, t₁]`. The problem is *normal* when `λ₀ = 1` can be taken. -/
def theorem_7_2_conclusion (fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (t1 : ℝ) (xh yh : ℝ → ℝ) :
    Prop :=
  ∃ (lam0 : ℝ) (lam lam' : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧
    (lam0 = 1 ∨ ∃ t ∈ Icc 0 t1, lam t ≠ 0) ∧ Continuous lam' ∧
    (∀ t, HasDerivAt lam (lam' t) t) ∧
    (∀ t ∈ Icc 0 t1, lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
    (∀ t ∈ Icc 0 t1, lam' t = -(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))

/-- Theorem 7.2 corrected (deferred, programme decision 6): every optimal uniformly interior
continuous control of the fixed-endpoint problem satisfies `theorem_7_2_conclusion`. Proved
here in the abnormal counterexample (`theorem_7_2_abnormal`) and in the normal
calculus-of-variations case `g = y` (`theorem_7_2_euler_lagrange`). -/
def theorem_7_2_statement : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 x1 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    theorem_7_2_conclusion fx fy gx gy t1 xh yh

/-- In the problem `ẋ = y²`, `x(0) = x(1) = 0`, every admissible pair with a continuous control
has `y = 0` on `[0, 1]`: `∫ y² = x(1) − x(0) = 0`. -/
theorem theorem_7_2_only_zero {x y : ℝ → ℝ}
    (h : finiteHorizon_AdmissibleFixed (fun _ _ y => y ^ 2) (fun _ => univ) 0 0 1 x y)
    (hy : ContinuousOn y (Icc 0 1)) : ∀ t ∈ Icc (0 : ℝ) 1, y t = 0 := by
  obtain ⟨⟨hx0, hxd, -⟩, hx1⟩ := h
  have hxc : ContinuousOn x (Icc 0 1) := fun t ht => (hxd t ht).continuousWithinAt
  have hI : ∫ t in (0 : ℝ)..1, y t * y t = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hxc
      (fun t ht => ((hxd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
      ((hy.pow 2).intervalIntegrable_of_Icc zero_le_one)
    rw [hx0, hx1, sub_zero] at this
    simpa [sq] using this
  exact variational_eq_zero_of_integral_sq one_pos hy hI

/-- **Theorem 7.2 as printed is false** (missing normality, MS p. 265; Exercise 7.5's "what if
there are no feasible variations"): `f = y`, `ẋ = y²`, `x(0) = x(1) = 0`, `Y = ℝ`. The only
admissible continuous control is `ŷ = 0` (`theorem_7_2_only_zero`), so it is optimal and
interior, but `f_y + λ g_y = 1 + 2λ·0 = 1 ≠ 0` for every `λ`. -/
theorem theorem_7_2_printed_false : ¬ theorem_7_2_printed := by
  intro h
  have hf : variational_C1 (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 1) :=
    ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
      by fun_prop⟩
  obtain ⟨lam, -, -, -, h79, -⟩ := h (fun _ _ y => y) (fun _ _ y => y ^ 2) (fun _ _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ y => 2 * y) (fun _ => univ) 0 0 1 (fun _ => 0)
    (fun _ => 0) hf finiteHorizon_C1_sq one_pos
    ⟨⟨rfl, fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ),
      fun _ _ => mem_univ _⟩, rfl⟩
    continuousOn_const ⟨1, one_pos, fun _ _ => subset_univ _⟩
    (fun x y hxy hy => by
      have h0 := theorem_7_2_only_zero hxy hy
      have : finiteHorizon_W (fun _ _ y => y) 1 x y = 0 := by
        unfold finiteHorizon_W
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht; exact h0 t ht]
        simp
      rw [this]
      simp [finiteHorizon_W])
  have := h79 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-- The corrected conclusion holds in the counterexample with the **abnormal** multiplier
`λ₀ = 0`, `λ = 1` (Exercise 7.5, the case with no feasible variations). -/
theorem theorem_7_2_abnormal :
    theorem_7_2_conclusion (fun _ _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 0)
      (fun _ _ y => 2 * y) 1 (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun _ => 1, fun _ => 0, Or.inl rfl, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, one_ne_zero⟩,
    continuous_const, fun _ => hasDerivAt_const _ _, fun _ _ => by ring, fun _ _ => by ring⟩

/-- Acemoglu, Exercise 7.5, MS p. 302: in the counterexample there are no nontrivial feasible
variations: every admissible continuous control equals `ŷ = 0` on `[0, 1]`, so no `y(t, ε)`
with `∂y/∂ε ≠ 0` keeps `x(1, ε) = 0` (and the conclusion holds only with `λ₀ = 0`,
`theorem_7_2_abnormal`). -/
theorem exercise_7_5 {η : ℝ → ℝ} (hη : ∃ t ∈ Icc (0 : ℝ) 1, η t ≠ 0)
    (hηc : ContinuousOn η (Icc 0 1)) {ε : ℝ} (hε : ε ≠ 0) (x : ℝ → ℝ) :
    ¬ finiteHorizon_AdmissibleFixed (fun _ _ y => y ^ 2) (fun _ => univ) 0 0 1 x
      (fun t => 0 + ε * η t) := by
  intro h
  obtain ⟨t, ht, hne⟩ := hη
  have := theorem_7_2_only_zero h (continuousOn_const.add (continuousOn_const.mul hηc)) t ht
  simp only [zero_add, mul_eq_zero] at this
  tauto

/-- First variation for the calculus-of-variations problem (`ẋ = y`, fixed endpoints): for an
optimal `C¹` path `x̂` (with `ŷ = x̂'` continuous) and every `C¹` `ξ` with `ξ(0) = ξ(t₁) = 0`,
`∫_0^{t₁} (F_x ξ + F_ẋ ξ̇) dt = 0`. -/
theorem eulerLagrange_first_variation {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh)
    {ξ ξ' : ℝ → ℝ} (hξ : ∀ t, HasDerivAt ξ (ξ' t) t) (hξ'c : Continuous ξ') (hξ0 : ξ 0 = 0)
    (hξ1 : ξ t1 = 0) :
    ∫ t in (0 : ℝ)..t1, (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) = 0 := by
  obtain ⟨⟨hx0, hxd, -⟩, hx1⟩ := had
  set S := Icc (0 : ℝ) t1
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hξc.continuousOn (s := S)
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ'c.continuousOn (s := S)
  set B := max B1 0 + max B2 0
  have hB : 0 ≤ B := by positivity
  have hb1 : ∀ t ∈ S, |ξ t| ≤ B := fun t ht =>
    (hB1 t ht).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
  have hb2 : ∀ t ∈ S, |ξ' t| ≤ B := fun t ht =>
    (hB2 t ht).trans ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _)))
  set W : ℝ → ℝ := fun ε => ∫ t in (0 : ℝ)..t1, F t (xh t + ε * ξ t) (yh t + ε * ξ' t)
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  refine variational_derivative_zero (W := W) (K := 2 * B * t1) ⟨1, one_pos, fun ε _ => ?_⟩
    fun ω hω => ?_
  · have h0 : W 0 = finiteHorizon_W F t1 xh yh := by simp [W, finiteHorizon_W]
    rw [h0]
    refine hopt _ _ ⟨⟨by simp [hx0, hξ0], fun t ht => ?_, fun _ _ => mem_univ _⟩, ?_⟩
      (hyc.add (continuousOn_const.mul hξ'c.continuousOn))
    · exact (hxd t ht).add ((hξ t).hasDerivWithinAt.const_mul ε)
    · simp [hx1, hξ1]
  · obtain ⟨δ, hδ, hlin⟩ := variational_linearise hF isCompact_Icc hxc hyc hω
    refine ⟨δ / (B + 1), by positivity, fun ε hε => ?_⟩
    have hεB : |ε| * B ≤ δ := by
      rw [le_div_iff₀ (by positivity)] at hε
      nlinarith [abs_nonneg ε]
    have h1i : IntervalIntegrable (fun t => F t (xh t + ε * ξ t) (yh t + ε * ξ' t)) volume 0 t1 :=
      hI (variational_continuousOn_comp hF.2.2.1 (hxc.add (continuousOn_const.mul hξc.continuousOn))
        (hyc.add (continuousOn_const.mul hξ'c.continuousOn)))
    have h0i : IntervalIntegrable (fun t => F t (xh t) (yh t)) volume 0 t1 :=
      hI (variational_continuousOn_comp hF.2.2.1 hxc hyc)
    have hLi : IntervalIntegrable
        (fun t => Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) volume 0 t1 :=
      hI (((variational_continuousOn_comp hF.2.2.2.1 hxc hyc).mul hξc.continuousOn).add
        ((variational_continuousOn_comp hF.2.2.2.2 hxc hyc).mul hξ'c.continuousOn))
    have hsplit : W ε - W 0 - ε * ∫ t in (0 : ℝ)..t1,
        (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) =
        ∫ t in (0 : ℝ)..t1, (F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
          ε * (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t)) := by
      simp only [W, zero_mul, add_zero]
      rw [intervalIntegral.integral_sub (h1i.sub h0i) (hLi.const_mul ε),
        intervalIntegral.integral_sub h1i h0i, intervalIntegral.integral_const_mul]
    rw [hsplit]
    have hbound : ∀ t ∈ uIoc 0 t1, ‖F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
        ε * (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t)‖ ≤ ω * (2 * B * |ε|) := by
      intro t ht
      rw [uIoc_of_le ht1.le] at ht
      have htS : t ∈ S := Ioc_subset_Icc_self ht
      have ha : |xh t + ε * ξ t - xh t| ≤ |ε| * B := by
        rw [add_sub_cancel_left, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb1 t htS) (abs_nonneg ε)
      have hb : |yh t + ε * ξ' t - yh t| ≤ |ε| * B := by
        rw [add_sub_cancel_left, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb2 t htS) (abs_nonneg ε)
      have := hlin t htS _ _ (ha.trans hεB) (hb.trans hεB)
      rw [Real.norm_eq_abs]
      have heq : F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
          ε * (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) =
          F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
            Fx t (xh t) (yh t) * (xh t + ε * ξ t - xh t) -
            Fy t (xh t) (yh t) * (yh t + ε * ξ' t - yh t) := by ring
      rw [heq]
      refine this.trans ?_
      nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht1] at this
    refine this.trans (le_of_eq ?_)
    ring

/-- **Du Bois-Reymond form of the Euler–Lagrange equation.** For an optimal `C¹` path of the
fixed-endpoint calculus-of-variations problem, `F_ẋ(t, x̂, x̂') = c + ∫_0^t F_x(s, x̂, x̂') ds` on
`[0, t₁]` for a constant `c`. -/
theorem eulerLagrange_integrated {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh) :
    ∃ (c : ℝ) (a : ℝ → ℝ), Continuous a ∧ (∀ t ∈ Icc 0 t1, a t = Fx t (xh t) (yh t)) ∧
      ∀ t ∈ Icc 0 t1, Fy t (xh t) (yh t) = c + ∫ s in (0 : ℝ)..t, a s := by
  have hxc : ContinuousOn xh (Icc 0 t1) := fun t ht => (had.1.2.1 t ht).continuousWithinAt
  set p : ℝ → ℝ := fun t => (projIcc 0 t1 ht1.le t : ℝ)
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpS : ∀ t, p t ∈ Icc 0 t1 := fun t => (projIcc 0 t1 ht1.le t).2
  have hpeq : ∀ t ∈ Icc 0 t1, p t = t := fun t ht => by simp [p, projIcc_of_mem ht1.le ht]
  have hextG : ∀ {G : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) →
      Continuous (fun t => G (p t) (xh (p t)) (yh (p t))) := fun hG =>
    hG.comp (hpc.prodMk ((hxc.comp_continuous hpc hpS).prodMk (hyc.comp_continuous hpc hpS)))
  set a : ℝ → ℝ := fun t => Fx (p t) (xh (p t)) (yh (p t))
  set b : ℝ → ℝ := fun t => Fy (p t) (xh (p t)) (yh (p t))
  have ha : Continuous a := hextG hF.2.2.2.1
  have hb : Continuous b := hextG hF.2.2.2.2
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s
  have hA : ∀ t, HasDerivAt A (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter volume _) ha.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  set B : ℝ → ℝ := fun t => b t - A t
  have hBc : Continuous B := hb.sub hAc
  set c : ℝ := (∫ t in (0 : ℝ)..t1, B t) / t1
  set ξ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (B s - c)
  have hξ : ∀ t, HasDerivAt ξ (B t - c) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hBc.sub continuous_const).intervalIntegrable _ _)
      ((hBc.sub continuous_const).stronglyMeasurableAtFilter volume _)
      (hBc.sub continuous_const).continuousAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  have hξ0 : ξ 0 = 0 := by simp [ξ]
  have hξ1 : ξ t1 = 0 := by
    simp only [ξ]
    rw [intervalIntegral.integral_sub (hBc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp only [c]
    field_simp
    ring
  have hfv := eulerLagrange_first_variation hF ht1 had hyc hopt hξ (hBc.sub continuous_const)
    hξ0 hξ1
  -- integration by parts: `∫ a ξ = −∫ A ξ'`
  have hibp : ∫ t in (0 : ℝ)..t1, (a t * ξ t + A t * (B t - c)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hA t).mul (hξ t))
      (((ha.mul hξc).add (hAc.mul (hBc.sub continuous_const))).intervalIntegrable _ _)]
    simp [hξ0, hξ1]
  have hsq : ∫ t in (0 : ℝ)..t1, (B t - c) * (B t - c) = 0 := by
    have hc0 : ∫ t in (0 : ℝ)..t1, c * (B t - c) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have : ∫ t in (0 : ℝ)..t1, (B t - c) = ξ t1 := rfl
      rw [this, hξ1, mul_zero]
    have hcongr : ∫ t in (0 : ℝ)..t1, (B t - c) * (B t - c) =
        (∫ t in (0 : ℝ)..t1, (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * (B t - c))) -
          (∫ t in (0 : ℝ)..t1, (a t * ξ t + A t * (B t - c))) -
          ∫ t in (0 : ℝ)..t1, c * (B t - c) := by
      have hi1 : IntervalIntegrable (fun t => Fx t (xh t) (yh t) * ξ t +
          Fy t (xh t) (yh t) * (B t - c)) volume 0 t1 := by
        refine (ContinuousOn.intervalIntegrable_of_Icc ht1.le ?_)
        exact ((variational_continuousOn_comp hF.2.2.2.1 hxc hyc).mul hξc.continuousOn).add
          ((variational_continuousOn_comp hF.2.2.2.2 hxc hyc).mul
            (hBc.sub continuous_const).continuousOn)
      have hi2 : IntervalIntegrable (fun t => a t * ξ t + A t * (B t - c)) volume 0 t1 :=
        ((ha.mul hξc).add (hAc.mul (hBc.sub continuous_const))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun t => c * (B t - c)) volume 0 t1 :=
        (continuous_const.mul (hBc.sub continuous_const)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht1.le] at ht
      simp only [a, b, B, hpeq t ht]
      ring
    rw [hcongr, hfv, hibp, hc0]
    ring
  have h0 := variational_eq_zero_of_integral_sq ht1 (hBc.sub continuous_const).continuousOn hsq
  refine ⟨c, a, ha, fun t ht => by simp only [a, hpeq t ht], fun t ht => ?_⟩
  have h1 : b t - A t - c = 0 := h0 t ht
  have hbt : b t = Fy t (xh t) (yh t) := by simp only [b, hpeq t ht]
  have : Fy t (xh t) (yh t) = c + A t := by linarith
  exact this

/-- Acemoglu, **Exercise 7.3**, MS p. 301 (the Euler–Lagrange equation from the fixed-endpoint
problem with `y = ẋ`): if `x̂` is a `C¹` path maximizing `∫_0^{t₁} F(t, x, ẋ) dt` among `C¹`
paths with `x(0) = x₀`, `x(t₁) = x₁`, then `∂F/∂ẋ` is differentiable along `x̂` and
`∂F/∂x − d/dt (∂F/∂ẋ) = 0`. (Printed with `∂²F/∂ẋ∂t` for the total derivative
`d/dt (∂F/∂ẋ)`, and with the constraint "`x(t) = 0`".) -/
theorem exercise_7_3 {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh) :
    ∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun s => Fy s (xh s) (yh s)) (Fx t (xh t) (yh t))
      (Icc 0 t1) t := by
  obtain ⟨c, a, ha, hae, hEL⟩ := eulerLagrange_integrated hF ht1 had hyc hopt
  intro t ht
  have hd : HasDerivAt (fun s => c + ∫ u in (0 : ℝ)..s, a u) (a t) t :=
    (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter volume _) ha.continuousAt).const_add c
  rw [← hae t ht]
  exact hd.hasDerivWithinAt.congr (fun s hs => hEL s hs) (hEL t ht)

/-- **Theorem 7.2, normal case `g = y`** (calculus of variations): the corrected conclusion
holds with `λ₀ = 1` and `λ = −F_ẋ` along the optimum. -/
theorem theorem_7_2_euler_lagrange {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh) :
    theorem_7_2_conclusion Fx Fy (fun _ _ _ => 0) (fun _ _ _ => 1) t1 xh yh := by
  obtain ⟨c, a, ha, hae, hEL⟩ := eulerLagrange_integrated hF ht1 had hyc hopt
  have hd : ∀ t, HasDerivAt (fun s => -(c + ∫ u in (0 : ℝ)..s, a u)) (-a t) t := fun t =>
    ((intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter volume _) ha.continuousAt).const_add c).neg
  refine ⟨1, fun s => -(c + ∫ u in (0 : ℝ)..s, a u), fun t => -a t, Or.inr rfl, Or.inl rfl,
    ha.neg, hd, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [hEL t ht]; ring
  · simp only [hae t ht]; ring

/-- **Mangasarian, fixed terminal state** (scalar, the fixed-endpoint version of Theorem 7.4
used with Theorem 7.2; MS p. 269): (7.13)–(7.15) and joint concavity of `H` give optimality
among admissible pairs with `x(t₁) = x̂(t₁)`, with no condition on `λ(t₁)`. -/
theorem theorem_7_4_fixed {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 x1 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_mangasarian (E := ℝ) (F := ℝ) ht1 hadm.1
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm.1 hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt hf hg t (xh t) (yh t) (lam t))
    (fun t ht v => by simp [h713 t ht]) (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht => (hconc t ht).congr fun p _ => by
      simp only [finiteHorizon_H, finiteHorizon_inner_real]) hxy.1 hfi
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

/-- Acemoglu, **Exercise 7.8**, MS p. 302: Arrow's theorem for the fixed-endpoint problem
(7.11): instead of `λ(t₁) = 0` the proof uses `x(t₁) = x̂(t₁) = x₁`. As in `theorem_7_5`, the
maximum condition `M(t, x̂, λ) = H(t, x̂, ŷ, λ)` is assumed (it does not follow from (7.13)). -/
theorem exercise_7_8 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 x1 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_arrow (E := ℝ) (F := ℝ) ht1 hadm.1
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm.1 hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht u v hv => by
      have := (hM t ht u).1 (mem_image_of_mem _ hv)
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this)
    (fun t ht => by rw [finiteHorizon_inner_real]; simpa only [finiteHorizon_H] using hmax t ht)
    hMconc hxy.1 hfi
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

/-- The tangent-line inequality for `√(1 + y²)` (Cauchy–Schwarz for `(1, m)·(1, y)`):
`√(1 + m²) + m (y − m)/√(1 + m²) ≤ √(1 + y²)`. -/
theorem shortestPath_tangent (m y : ℝ) :
    √(1 + m ^ 2) + m / √(1 + m ^ 2) * (y - m) ≤ √(1 + y ^ 2) := by
  have hs : 0 < √(1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hss : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : 1 + m * y ≤ √(1 + m ^ 2) * √(1 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (m - y)]
  have : √(1 + m ^ 2) + m / √(1 + m ^ 2) * (y - m) = (1 + m * y) / √(1 + m ^ 2) := by
    field_simp
    nlinarith [hss]
  rw [this, div_le_iff₀ hs]
  linarith

/-- `s ↦ s / √(1 + s²)` is injective. -/
theorem shortestPath_injective {a b : ℝ} (h : a / √(1 + a ^ 2) = b / √(1 + b ^ 2)) : a = b := by
  have ha : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  have haa : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hbb : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  have hsq : a ^ 2 = b ^ 2 := by
    have := congrArg (· ^ 2) h
    simp only [mul_pow, haa, hbb] at this
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hab | hab
  · exact hab
  · subst hab
    have : √(1 + (-b) ^ 2) = √(1 + b ^ 2) := by rw [neg_sq]
    rw [this] at h
    nlinarith [mul_pos ha hb]

/-- The arc-length integrand `F(t, x, ẋ) = −√(1 + ẋ²)` of Exercise 7.4 is `C¹`, with
`F_ẋ = −ẋ/√(1 + ẋ²)`. -/
theorem shortestPath_C1 : variational_C1 (fun _ _ y => -√(1 + y ^ 2)) (fun _ _ _ => 0)
    (fun _ _ y => -(y / √(1 + y ^ 2))) := by
  refine ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => ?_, by fun_prop, by fun_prop, ?_⟩
  · have hpos : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h := (((hasDerivAt_pow 2 y).const_add 1).sqrt (by positivity)).neg
    convert h using 1
    field_simp
    ring
  · refine (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_).neg
    exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- Acemoglu, **Exercise 7.4**, MS pp. 301–302, sufficiency: the straight line
`x(t) = x₀ + m t`, `m = (x₁ − x₀)/t₁`, maximizes `−∫_0^{t₁} √(1 + ẋ²) dt` (minimizes arc
length) among all admissible paths with `x(0) = x₀`, `x(t₁) = x₁` (Mangasarian with the
constant costate `λ = m/√(1 + m²)`). -/
theorem exercise_7_4_line_optimal {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {x y : ℝ → ℝ}
    (hxy : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y)
    (hi : IntervalIntegrable (fun t => -√(1 + y t ^ 2)) volume 0 t1) :
    finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 x y ≤
      finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 (fun t => x0 + (x1 - x0) / t1 * t)
        (fun _ => (x1 - x0) / t1) := by
  set m := (x1 - x0) / t1
  have hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun t => x0 + m * t) m (Icc 0 t1) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).const_mul m).const_add x0 |>.hasDerivWithinAt
  have hcore := finiteHorizon_sufficiency_core (E := ℝ) (lam := fun _ => m / √(1 + m ^ 2))
    (lam' := fun _ => 0) (fc := fun t => -√(1 + y t ^ 2)) (fh := fun _ => -√(1 + m ^ 2))
    ht1.le (fun t _ => hasDerivWithinAt_const _ _ _) hxy.1.2.1 hxh
    (by rw [hxy.1.1]; simp) hi intervalIntegrable_const (fun t _ => by
      simp only [finiteHorizon_inner_real, zero_mul, sub_zero]
      have := shortestPath_tangent m (y t)
      linarith)
  have hend : x t1 - (x0 + m * t1) = 0 := by
    rw [hxy.2]; simp only [m]; field_simp; ring
  rw [hend, inner_zero_right, sub_zero] at hcore
  simpa [finiteHorizon_W] using hcore

/-- Acemoglu, **Exercise 7.4**, necessity: a `C¹` path minimizing arc length between
`(0, x₀)` and `(t₁, x₁)` satisfies the Euler–Lagrange equation
`d/dt [ẋ (1 + ẋ²)^{−1/2}] = 0` (printed as `d/dt [ẋ (1 + ẋ²)] = 0`), hence has constant slope
(`ẍ = 0`): it is the straight line. -/
theorem exercise_7_4 {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 x y ≤
        finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 xh yh) :
    (∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun s => yh s / √(1 + yh s ^ 2)) 0 (Icc 0 t1) t) ∧
    ∀ t ∈ Icc 0 t1, yh t = (x1 - x0) / t1 ∧ xh t = x0 + (x1 - x0) / t1 * t := by
  have hEL := exercise_7_3 shortestPath_C1 ht1 had hyc hopt
  have hEL' : ∀ t ∈ Icc 0 t1,
      HasDerivWithinAt (fun s => yh s / √(1 + yh s ^ 2)) 0 (Icc 0 t1) t := fun t ht => by
    have h := (hEL t ht).neg
    rw [neg_zero] at h
    exact h.congr (fun s _ => by simp) (by simp)
  refine ⟨hEL', ?_⟩
  set φ := fun s => yh s / √(1 + yh s ^ 2)
  have hφc : ContinuousOn φ (Icc 0 t1) := fun t ht => (hEL' t ht).continuousWithinAt
  have hright : ∀ {u : ℝ → ℝ} {u' : ℝ → ℝ},
      (∀ t ∈ Icc 0 t1, HasDerivWithinAt u (u' t) (Icc 0 t1) t) →
      ∀ t ∈ Ico 0 t1, HasDerivWithinAt u (u' t) (Ici t) t := fun hu t ht =>
    (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hconst := constant_of_has_deriv_right_zero hφc (hright (u' := fun _ => 0) hEL')
  have hy : ∀ t ∈ Icc 0 t1, yh t = yh 0 := fun t ht => shortestPath_injective (hconst t ht)
  -- the state is affine
  set k := yh 0
  have hd : ∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun s => xh s - (x0 + k * s)) 0 (Icc 0 t1) t := by
    intro t ht
    have h1 := had.1.2.1 t ht
    have h2 : HasDerivWithinAt (fun s => x0 + k * s) k (Icc 0 t1) t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add x0 |>.hasDerivWithinAt
    have := h1.sub h2
    simp only at this
    rwa [hy t ht, sub_self] at this
  have hxc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousWithinAt) (hright (u' := fun _ => 0) hd)
  have hx : ∀ t ∈ Icc 0 t1, xh t = x0 + k * t := fun t ht => by
    have := hxc t ht
    simp only [had.1.1, mul_zero, add_zero, sub_self] at this
    linarith
  have hk : k = (x1 - x0) / t1 := by
    have := hx t1 ⟨ht1.le, le_rfl⟩
    rw [had.2] at this
    field_simp
    linarith
  exact fun t ht => ⟨(hy t ht).trans hk, (hx t ht).trans (by rw [hk])⟩

end FixedEndpoint

end Acemoglu.OptimalControl
