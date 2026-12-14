/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.FixedEndpoint

/-! # Vector states and controls (Acemoglu, §7.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.2.2 (MS pp. 271–273), Exercise 7.10.
States live in a finite-dimensional real inner product space `E` (the book's `ℝ^K`), controls in
`F` (the book's `ℝ^N`); `λ(t) ∈ E` and `λ g` is the inner product.

* Theorem 7.6: as printed false, `theorem_7_6_printed`, `theorem_7_6_printed_false`; corrected
  conclusion `theorem_7_6_conclusion` with `λ₀`; the general `theorem_7_6_statement` (which is
  also Exercise 7.10) is deferred (decision 6); abnormal instance `theorem_7_6_abnormal`.
* Theorem 7.7 (Mangasarian, vector, fixed endpoint): `theorem_7_7`, `theorem_7_7_unique`.
* Theorem 7.8 (Arrow, vector, fixed endpoint, with the maximum condition): `theorem_7_8`,
  `theorem_7_8_unique` (state path only).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section Vector

/-- Theorem 7.6 as printed (MS p. 272): for (7.21)–(7.23) with `C¹` data and an optimal
uniformly interior continuous control, there is a `C¹` costate with (7.25)
`D_y H = 0` and (7.26) `λ̇ = −D_x H`. -/
def theorem_7_6_printed : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 x1 : E) (t1 : ℝ)
    (xh : ℝ → E) (yh : ℝ → F),
    ContDiff ℝ 1 (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → E, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1,
        fderiv ℝ (fun v => f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, ∀ u : E,
        fderiv ℝ (fun w => f t w (yh t) + inner ℝ (lam t) (g t w (yh t))) (xh t) u =
          -inner ℝ (lam' t) u)

/-- **Theorem 7.6 as printed is false** (missing normality; also Exercise 7.10): the scalar
counterexample of `theorem_7_2_printed_false` (`K = N = 1`): `f = y`, `ẋ = y²`,
`x(0) = x(1) = 0`; `D_y H = (1 + 2λ·0) = 1 ≠ 0`. -/
theorem theorem_7_6_printed_false : ¬ theorem_7_6_printed := by
  intro h
  obtain ⟨lam, -, -, -, h725, -⟩ := h ℝ ℝ (fun _ _ y => y) (fun _ _ y => y ^ 2)
    (fun _ => univ) 0 0 1 (fun _ => 0) (fun _ => 0) (by fun_prop) (by fun_prop) one_pos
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
  have h0 := h725 0 ⟨le_rfl, zero_le_one⟩
  have hd : HasDerivAt (fun v : ℝ => v + inner ℝ (lam 0) (v ^ 2)) 1 0 := by
    have := (hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (lam 0))
    simp only [finiteHorizon_inner_real]
    convert this using 1
    · funext v; simp
    · simp
  rw [hd.hasFDerivAt.fderiv] at h0
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h0
  simp at this

/-- The conclusion of Theorem 7.6 corrected (Pontryagin's form): `λ₀ ∈ {0, 1}` and a `C¹`
costate `λ`, not both zero, with `D_y (λ₀ f + ⟪λ, g⟫) = 0` and
`⟪λ̇, u⟫ = −D_x (λ₀ f + ⟪λ, g⟫) u`. -/
def theorem_7_6_conclusion {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E)
    (t1 : ℝ) (xh : ℝ → E) (yh : ℝ → F) : Prop :=
  ∃ (lam0 : ℝ) (lam lam' : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧
    (lam0 = 1 ∨ ∃ t ∈ Icc 0 t1, lam t ≠ 0) ∧ Continuous lam' ∧
    (∀ t, HasDerivAt lam (lam' t) t) ∧
    (∀ t ∈ Icc 0 t1,
      fderiv ℝ (fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) (yh t) = 0) ∧
    (∀ t ∈ Icc 0 t1, ∀ u : E,
      fderiv ℝ (fun w => lam0 * f t w (yh t) + inner ℝ (lam t) (g t w (yh t))) (xh t) u =
        -inner ℝ (lam' t) u)

/-- Theorem 7.6 corrected (deferred, programme decision 6; Exercise 7.10 asks for its proof):
every optimal uniformly interior continuous control of (7.21)–(7.23) satisfies
`theorem_7_6_conclusion`. The general proof needs a controllability (or needle-variation)
argument; the scalar normal case `g = y` is `theorem_7_2_euler_lagrange` and the abnormal
counterexample satisfies it (`theorem_7_6_abnormal`). -/
def theorem_7_6_statement : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 x1 : E) (t1 : ℝ)
    (xh : ℝ → E) (yh : ℝ → F),
    ContDiff ℝ 1 (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    theorem_7_6_conclusion f g t1 xh yh

/-- The corrected conclusion holds in the counterexample of `theorem_7_6_printed_false` with
`λ₀ = 0`, `λ = 1`. -/
theorem theorem_7_6_abnormal :
    theorem_7_6_conclusion (fun _ _ y => y) (fun _ _ y => y ^ 2) 1 (fun _ => (0 : ℝ))
      (fun _ => (0 : ℝ)) := by
  refine ⟨0, fun _ => 1, fun _ => 0, Or.inl rfl, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, one_ne_zero⟩,
    continuous_const, fun _ => hasDerivAt_const _ _, fun t _ => ?_, fun t _ u => ?_⟩
  · have hd : HasDerivAt (fun v : ℝ => 0 * v + inner ℝ (1 : ℝ) (v ^ 2)) 0 0 := by
      have := (hasDerivAt_pow 2 (0 : ℝ))
      simp only [finiteHorizon_inner_real, zero_mul, one_mul, zero_add]
      simpa using this
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  · simp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Theorem 7.7** (Acemoglu, Mangasarian's Sufficient Conditions, vector form, MS pp. 272–273):
for (7.21)–(7.23) (fixed terminal state `x(t₁) = x₁`), if `(x̂, ŷ)` and a `C¹` costate satisfy
(7.25) `D_y H = 0`, (7.26) `λ̇ = −D_x H` (with `L t` the derivative of
`H(t, ·, ·, λ(t)) = f + ⟪λ, g⟫` at `(x̂, ŷ)`), (7.27), and `H(t, ·, ·, λ(t))` is jointly
concave on `E × Y(t)`, then `(x̂, ŷ)` maximizes (7.21) among admissible pairs with integrable
payoff. -/
theorem theorem_7_7 {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (h725 : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_mangasarian ht1 hadm.1 hfh hlam hH h725 h726 hconc hxy.1 hf
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

/-- **Theorem 7.7, uniqueness** (MS p. 273): with strict joint concavity, continuous `f`, `g`
and `λ̇`, every admissible pair with a continuous control attaining the maximum coincides with
`(x̂, ŷ)` on `[0, t₁]`. -/
theorem theorem_7_7_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (h725 : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t := by
  refine finiteHorizon_mangasarian_unique hfc hgc ht1 hadm.1 hyhc hlam hlam'c hH h725 h726 hconc
    hxy.1 hyc ?_
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero]
  exact hge

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **Theorem 7.8** (Acemoglu, Arrow's Sufficient Conditions, vector form, MS p. 273),
corrected: with `M(t, ·)` the maximized Hamiltonian (least upper bound over `Y(t)`), concave,
attained by `ŷ(t)` at `x̂(t)` (the maximum condition), and (7.26)–(7.27), `(x̂, ŷ)` maximizes
(7.21) among admissible pairs with integrable payoff. -/
theorem theorem_7_8 {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E} {M : ℝ → E → ℝ}
    {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u,
      IsLUB ((fun v => f t u v + inner ℝ (lam t) (g t u v)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_arrow ht1 hadm.1 hfh hlam hH h726
    (fun t ht u v hv => (hM t ht u).1 (mem_image_of_mem _ hv)) hmax hMconc hxy.1 hf
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

omit [NormedSpace ℝ F] in
/-- **Theorem 7.8, uniqueness** (corrected): with `M(t, ·)` strictly concave, every admissible
pair with a continuous control attaining the maximum has the same state path. The book's
uniqueness of the pair fails (`theorem_7_5_printed_unique_false` is also a counterexample with
fixed endpoint: both pairs end at `x(1) = 0`). -/
theorem theorem_7_8_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E} {M : ℝ → E → ℝ}
    {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u,
      IsLUB ((fun v => f t u v + inner ℝ (lam t) (g t u v)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t := by
  refine finiteHorizon_arrow_unique hfc hgc ht1 hadm.1 hyhc hlam hlam'c hH h726
    (fun t ht u v hv => (hM t ht u).1 (mem_image_of_mem _ hv)) hmax hMconc hxy.1 hyc ?_
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero]
  exact hge

end Vector

end Acemoglu.OptimalControl
