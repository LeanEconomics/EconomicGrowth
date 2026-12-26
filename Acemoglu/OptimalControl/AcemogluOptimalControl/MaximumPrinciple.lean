/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.Sufficiency

/-! # The Hamiltonian, the Maximum Principle and Mangasarian–Arrow (Acemoglu, §7.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.2.1 (MS pp. 268–271).

* (7.12) `finiteHorizon_H`; its derivatives `finiteHorizon_H_hasFDerivAt`,
  `finiteHorizon_H_hasFDerivAt_x`; `finiteHorizon_integrable`.
* Theorem 7.3 (Maximum Principle): `theorem_7_3` ((7.13)–(7.15), `λ(t₁) = 0` from Theorem 7.1,
  and the maximum condition when `H` is concave in `y`); the general maximum condition for a
  constant convex `Y` is the deferred `theorem_7_3_statement` (decision 6). As printed, for all
  `t` and all `y ∈ Y(t)`, it is false: `theorem_7_3_printed`, `theorem_7_3_printed_false`
  (control set jumping at one date, `finiteHorizon_jumpY`, `finiteHorizon_jumpY_bound`).
* MS p. 269: an interior maximum of (7.16) satisfies (7.13): `finiteHorizon_max_implies_7_13`.
* Theorem 7.4 (Mangasarian): `theorem_7_4`, `theorem_7_4_unique`; Exercise 7.7: `exercise_7_7`.
* Theorem 7.5 (Arrow), corrected with the maximum condition: `theorem_7_5`, and uniqueness of
  the state path `theorem_7_5_unique`. As printed both parts are false:
  `theorem_7_5_printed_false` ((7.13) does not give `M(x̂) = H(x̂, ŷ)`),
  `theorem_7_5_printed_unique_false` (controls are not unique).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section MaximumPrinciple

/-- The real inner product is multiplication. -/
theorem finiteHorizon_inner_real (a b : ℝ) : inner ℝ a b = a * b := by
  simp [mul_comm]

/-- Acemoglu, (7.12), MS p. 268: the Hamiltonian `H(t, x, y, λ) = f(t, x, y) + λ g(t, x, y)`. -/
def finiteHorizon_H (f g : ℝ → ℝ → ℝ → ℝ) (t x y lam : ℝ) : ℝ := f t x y + lam * g t x y

/-- The derivative of the Hamiltonian in `(x, y)` for `C¹` data: `(u, v) ↦ H_x u + H_y v`. -/
theorem finiteHorizon_H_hasFDerivAt {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) (t a b lam : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + inner ℝ lam (g t p.1 p.2))
      ((fx t a b + lam * gx t a b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fy t a b + lam * gy t a b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have h := (variational_hasFDerivAt hf t a b).add
    ((variational_hasFDerivAt hg t a b).const_mul lam)
  simp only [finiteHorizon_inner_real]
  convert h using 1
  ext <;> simp

/-- The derivative of the Hamiltonian in `x` at a fixed control, as a continuous linear map. -/
theorem finiteHorizon_H_hasFDerivAt_x {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) (t a b lam : ℝ) :
    HasFDerivAt (fun u : ℝ => f t u b + inner ℝ lam (g t u b))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fx t a b + lam * gx t a b)) a := by
  have h := ((hf.1 t a b).add ((hg.1 t a b).const_mul lam)).hasFDerivAt
  simp only [finiteHorizon_inner_real]
  exact h

/-- The payoff along an admissible pair with continuous control is integrable. -/
theorem finiteHorizon_integrable {f g : ℝ → ℝ → ℝ → ℝ}
    (hfc : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) {Y : ℝ → Set ℝ} {x0 t1 : ℝ}
    (ht1 : 0 ≤ t1) {x y : ℝ → ℝ} (h : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1)) :
    IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1 :=
  (variational_continuousOn_comp hfc (fun t ht => (h.2.1 t ht).continuousWithinAt) hy)
    |>.intervalIntegrable_of_Icc ht1

/-- **Theorem 7.4** (Acemoglu, Mangasarian's Sufficient Conditions, MS p. 269). If `(x̂, ŷ)`
is admissible and, with a `C¹` costate `λ`, satisfies (7.13) `H_y = 0`, (7.14)
`λ̇ = −H_x`, (7.15) (admissibility) and `λ(t₁) = 0`, and `H(t, ·, ·, λ(t))` is jointly
concave on `ℝ × Y(t)`, then `(x̂, ŷ)` maximizes (7.1) among all admissible pairs (any controls
with integrable payoff). Interiority of `ŷ` is not needed. -/
theorem theorem_7_4 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_mangasarian (E := ℝ) (F := ℝ) ht1 hadm
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt hf hg t (xh t) (yh t) (lam t))
    (fun t ht v => by simp [h713 t ht]) (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht => (hconc t ht).congr fun p _ => by
      simp only [finiteHorizon_H, finiteHorizon_inner_real]) hxy hfi
  rw [hT, inner_zero_left, sub_zero] at key
  exact key

/-- **Theorem 7.4, uniqueness** (Acemoglu, MS p. 269): if `H(t, ·, ·, λ(t))` is strictly
concave, any admissible pair with a continuous control attaining the maximum coincides with
`(x̂, ŷ)` on `[0, t₁]`. -/
theorem theorem_7_4_unique {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hconc : ∀ t ∈ Icc 0 t1,
      StrictConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t := by
  have hxhc : ContinuousOn xh (Icc 0 t1) := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam (Icc 0 t1) := fun t ht => (hlam t ht).continuousWithinAt
  have hlam'c : ContinuousOn lam' (Icc 0 t1) := by
    refine ContinuousOn.congr (f := fun t => -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
      ?_ h714
    exact ((variational_continuousOn_comp hf.2.2.2.1 hxhc hyc).add
      (hlc.mul (variational_continuousOn_comp hg.2.2.2.1 hxhc hyc))).neg
  refine finiteHorizon_mangasarian_unique (E := ℝ) (F := ℝ) hf.2.2.1 hg.2.2.1 ht1 hadm hyc hlam
    hlam'c (fun t _ => finiteHorizon_H_hasFDerivAt hf hg t (xh t) (yh t) (lam t))
    (fun t ht v => by simp [h713 t ht]) (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht => (hconc t ht).congr fun p _ => by
      simp only [finiteHorizon_H, finiteHorizon_inner_real]) hxy hy ?_
  rw [hT, inner_zero_left, sub_zero]
  exact hge

/-- Acemoglu, Exercise 7.7, MS p. 302: prove Theorem 7.4 (it is `theorem_7_4`). -/
theorem exercise_7_7 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh :=
  theorem_7_4 hf hg ht1 hadm hyc hlam h713 h714 hT hconc hxy hfi

/-- Acemoglu, MS p. 269 (after (7.16)): the necessary condition for an interior maximum in
(7.16) is (7.13): if `ŷ(t)` maximizes `H(t, x̂(t), ·, λ(t))` over `Y(t)` and is interior, then
`H_y = 0`. -/
theorem finiteHorizon_max_implies_7_13 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {Yt : Set ℝ} {t a b lam : ℝ}
    (hint : Yt ∈ 𝓝 b) (hmax : ∀ v ∈ Yt, finiteHorizon_H f g t a v lam ≤
      finiteHorizon_H f g t a b lam) :
    fy t a b + lam * gy t a b = 0 := by
  have hd : HasDerivAt (fun v => finiteHorizon_H f g t a v lam) (fy t a b + lam * gy t a b) b :=
    (hf.2.1 t a b).add ((hg.2.1 t a b).const_mul lam)
  exact (show IsLocalMax (fun v => finiteHorizon_H f g t a v lam) b from
    Filter.mem_of_superset hint fun v hv => hmax v hv).hasDerivAt_eq_zero hd

/-- **Theorem 7.5** (Acemoglu, Arrow's Sufficient Conditions, MS p. 270), corrected. Let `M` be
the maximized Hamiltonian (7.16) (`M(t, x)` the least upper bound of `H(t, x, y, λ(t))` over
`y ∈ Y(t)`), concave in `x`. If `(x̂, ŷ)` is admissible, `ŷ(t)` attains the maximum at `x̂(t)`
(`M(t, x̂, λ) = H(t, x̂, ŷ, λ)`; the book derives this from (7.13), which is false:
`theorem_7_5_printed_false_max`), (7.14) holds and `λ(t₁) = 0`, then `(x̂, ŷ)` maximizes (7.1)
among all admissible pairs with integrable payoff. -/
theorem theorem_7_5 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} {M : ℝ → ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_arrow (E := ℝ) (F := ℝ) ht1 hadm
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht u v hv => by
      have := (hM t ht u).1 (mem_image_of_mem _ hv)
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this)
    (fun t ht => by rw [finiteHorizon_inner_real]; simpa only [finiteHorizon_H] using hmax t ht)
    hMconc hxy hfi
  rw [hT, inner_zero_left, sub_zero] at key
  exact key

/-- **Theorem 7.5, uniqueness** (corrected): if `M(t, ·)` is strictly concave, every admissible
pair with a continuous control attaining the maximum has the same state path `x = x̂`. The
control need not be unique (`theorem_7_5_printed_false`). -/
theorem theorem_7_5_unique {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1)
    {xh yh lam lam' : ℝ → ℝ} {M : ℝ → ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t := by
  have hxhc : ContinuousOn xh (Icc 0 t1) := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam (Icc 0 t1) := fun t ht => (hlam t ht).continuousWithinAt
  have hlam'c : ContinuousOn lam' (Icc 0 t1) := by
    refine ContinuousOn.congr (f := fun t => -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
      ?_ h714
    exact ((variational_continuousOn_comp hf.2.2.2.1 hxhc hyc).add
      (hlc.mul (variational_continuousOn_comp hg.2.2.2.1 hxhc hyc))).neg
  refine finiteHorizon_arrow_unique (E := ℝ) (F := ℝ) hf.2.2.1 hg.2.2.1 ht1 hadm hyc hlam hlam'c
    (fun t _ => finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht u v hv => by
      have := (hM t ht u).1 (mem_image_of_mem _ hv)
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this)
    (fun t ht => by rw [finiteHorizon_inner_real]; simpa only [finiteHorizon_H] using hmax t ht)
    hMconc hxy hy ?_
  rw [hT, inner_zero_left, sub_zero]
  exact hge

/-- Theorem 7.5 as printed (MS p. 270): (7.13)–(7.15), `λ(t₁) = 0` and concavity of the
maximized Hamiltonian `M` in `x` imply that `(x̂, ŷ)` is a global maximum. -/
def theorem_7_5_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh lam lam' : ℝ → ℝ)
    (M : ℝ → ℝ → ℝ), variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    (∀ t, Convex ℝ (Y t)) → finiteHorizon_Admissible g Y x0 t1 xh yh →
    ContinuousOn yh (Icc 0 t1) → (∀ t ∈ Icc 0 t1, yh t ∈ interior (Y t)) →
    (∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t) →
    (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) →
    (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) →
    lam t1 = 0 →
    (∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u)) →
    (∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t)) →
    ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh

/-- `f(t, x, y) = y²` is `C¹`. -/
theorem finiteHorizon_C1_sq : variational_C1 (fun _ _ y => y ^ 2) (fun _ _ _ => 0)
    (fun _ _ y => 2 * y) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => by simpa using hasDerivAt_pow 2 y,
    by fun_prop, by fun_prop, by fun_prop⟩

/-- The zero function is `C¹`. -/
theorem finiteHorizon_C1_zero : variational_C1 (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _,
    by fun_prop, by fun_prop, by fun_prop⟩

/-- A constant state and any control are admissible when `g = 0`. -/
theorem finiteHorizon_admissible_zero {Y : ℝ → Set ℝ} {c t1 : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t ∈ Icc 0 t1, y t ∈ Y t) :
    finiteHorizon_Admissible (fun _ _ _ => (0 : ℝ)) Y c t1 (fun _ => c) y :=
  ⟨rfl, fun _ _ => hasDerivWithinAt_const _ _ _, hy⟩

/-- **Theorem 7.5 as printed is false** (missing maximum condition): `f = y²`, `g = 0`,
`Y(t) = [−1, 1]`, `t₁ = 1`, `x₀ = 0`. The interior control `ŷ = 0` with `λ = 0` satisfies
(7.13)–(7.15) and `λ(1) = 0`, and the maximized Hamiltonian `M = 1` is concave, but `y = 1`
gives `W = 1 > 0`. The condition `H_y = 0` only makes `ŷ` a critical point of `H`, here its
minimum. -/
theorem theorem_7_5_printed_false : ¬ theorem_7_5_printed := by
  intro h
  have := h (fun _ _ y => y ^ 2) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ y => 2 * y)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => Icc (-1) 1) 0 1 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ => 1) finiteHorizon_C1_sq finiteHorizon_C1_zero one_pos
    (fun _ => convex_Icc _ _)
    (finiteHorizon_admissible_zero fun _ _ => ⟨by norm_num, by norm_num⟩) continuousOn_const
    (fun _ _ => by rw [interior_Icc]; norm_num) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun _ _ => by ring) (fun _ _ => by ring) rfl
    (fun _ _ u => by
      refine ⟨?_, fun b hb => hb ⟨1, ⟨by norm_num, le_rfl⟩, by simp [finiteHorizon_H]⟩⟩
      rintro _ ⟨v, hv, rfl⟩
      simp only [finiteHorizon_H, mul_zero, add_zero]
      nlinarith [hv.1, hv.2])
    (fun _ _ => concaveOn_const _ convex_univ) (fun _ => 0) (fun _ => 1)
    (finiteHorizon_admissible_zero fun _ _ => ⟨by norm_num, le_rfl⟩) continuousOn_const
  norm_num [finiteHorizon_W] at this

/-- The uniqueness clause of Theorem 7.5 as printed (MS p. 270): if moreover `M` is strictly
concave in `x`, the pair `(x̂, ŷ)` is the unique maximum. -/
def theorem_7_5_printed_unique : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh lam lam' : ℝ → ℝ)
    (M : ℝ → ℝ → ℝ), variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    (∀ t, Convex ℝ (Y t)) → finiteHorizon_Admissible g Y x0 t1 xh yh →
    ContinuousOn yh (Icc 0 t1) → (∀ t ∈ Icc 0 t1, yh t ∈ interior (Y t)) →
    (∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t) →
    (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) →
    (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) →
    lam t1 = 0 →
    (∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u)) →
    (∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t)) →
    ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y →
      ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t

/-- **The uniqueness clause of Theorem 7.5 is false** (only the state path is unique,
`theorem_7_5_unique`): `f = −x²`, `g = 0`, `Y = ℝ`, `x₀ = 0`. Then `M(t, x) = −x²` is strictly
concave and `ŷ = 0` satisfies all the conditions (including the maximum condition), but every
control is optimal, e.g. `y = 1`. -/
theorem theorem_7_5_printed_unique_false : ¬ theorem_7_5_printed_unique := by
  intro h
  have hC1 : variational_C1 (fun _ x _ => -x ^ 2) (fun _ x _ => -(2 * x)) (fun _ _ _ => 0) :=
    ⟨fun _ x _ => by
        have h := (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
        convert h using 1
        · funext y; ring
        · simp,
      fun _ _ _ => hasDerivAt_const _ _,
      by fun_prop, by fun_prop, by fun_prop⟩
  have hsc : StrictConcaveOn ℝ univ (fun u : ℝ => -u ^ 2) :=
    (Even.strictConvexOn_pow even_two two_ne_zero).neg
  have := h (fun _ x _ => -x ^ 2) (fun _ _ _ => 0) (fun _ x _ => -(2 * x)) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => univ) 0 1 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ u => -u ^ 2) hC1 finiteHorizon_C1_zero one_pos
    (fun _ => convex_univ) (finiteHorizon_admissible_zero fun _ _ => mem_univ _)
    continuousOn_const (fun _ _ => by simp) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun _ _ => by ring) (fun _ _ => by ring) rfl
    (fun t _ u => by
      have : (fun v => finiteHorizon_H (fun _ x _ => -x ^ 2) (fun _ _ _ => 0) t u v 0) '' univ =
          {-u ^ 2} := by
        ext z; simp [finiteHorizon_H]
      rw [this]
      exact isLUB_singleton)
    (fun _ _ => hsc) (fun _ => 0) (fun _ => 1)
    (finiteHorizon_admissible_zero fun _ _ => mem_univ _) continuousOn_const
    (by simp [finiteHorizon_W]) 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-- **Theorem 7.3** (Acemoglu, Maximum Principle, MS p. 268), proved when the Hamiltonian is
concave in the control: under the hypotheses of Theorem 7.1 there is a `C¹` costate with
(7.13) `H_y = 0`, (7.14) `λ̇ = −H_x`, (7.15) (admissibility, a hypothesis) and `λ(t₁) = 0`; if
moreover `H(t, x̂(t), ·, λ)` is concave on `Y(t)` (e.g. `f` concave and `g` affine in `y`), the
maximum condition `H(t, x̂, ŷ, λ) ≥ H(t, x̂, y, λ)` holds for all `y ∈ Y(t)`. The book cites
Theorem 7.2, but `λ(t₁) = 0` comes from the free-endpoint Theorem 7.1; for non-concave `H` the
maximum condition needs needle variations (`theorem_7_3_statement`, deferred) and must be
restricted (`theorem_7_3_printed_false`). -/
theorem theorem_7_3 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh)
    (hconcY : ∀ t ∈ Icc 0 t1, ∀ lam,
      ConcaveOn ℝ (Y t) (fun v => finiteHorizon_H f g t (xh t) v lam)) :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧
      ∀ t ∈ Icc 0 t1, ∀ v ∈ Y t,
        finiteHorizon_H f g t (xh t) v (lam t) ≤ finiteHorizon_H f g t (xh t) (yh t) (lam t) := by
  obtain ⟨lam, lam', hc, hd, h713, h714, hT⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  refine ⟨lam, lam', hc, hd, h713, h714, hT, fun t ht v hv => ?_⟩
  have hD : HasDerivAt (fun v => finiteHorizon_H f g t (xh t) v (lam t))
      (fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t)) (yh t) :=
    (hf.2.1 t (xh t) (yh t)).add ((hg.2.1 t (xh t) (yh t)).const_mul (lam t))
  have := DPExtensions.EulerTransversality.concave_tangent (hconcY t ht (lam t))
    (had.2.2 t ht) hv hD
  rw [h713 t ht, zero_mul, add_zero] at this
  exact this

/-- Theorem 7.3 as printed (MS p. 268), with the uniform interiority that Theorem 7.1 needs:
an optimal interior continuous control admits a `C¹` costate with (7.13), (7.14), `λ(t₁) = 0`
and the maximum condition at every `t ∈ [0, t₁]` and every `y ∈ Y(t)`. -/
def theorem_7_3_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 → (∀ t, Convex ℝ (Y t)) →
    finiteHorizon_Admissible g Y x0 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧
      ∀ t ∈ Icc 0 t1, ∀ v ∈ Y t,
        finiteHorizon_H f g t (xh t) v (lam t) ≤ finiteHorizon_H f g t (xh t) (yh t) (lam t)

/-- The control set of `theorem_7_3_printed_false`: all of `ℝ` at `t = 1/2`, `(−1/2, 1/2)`
otherwise. -/
def finiteHorizon_jumpY (t : ℝ) : Set ℝ := if t = 1 / 2 then univ else Metric.ball 0 (1 / 2)

/-- A continuous control with values in `finiteHorizon_jumpY` on `[0, 1]` stays in
`[−1/2, 1/2]`. -/
theorem finiteHorizon_jumpY_bound {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 1))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ finiteHorizon_jumpY t) :
    ∀ t ∈ Icc (0 : ℝ) 1, |y t| ≤ 1 / 2 := by
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 → |y t| < 1 / 2 := fun t ht hne => by
    have := hY t ht
    simp only [finiteHorizon_jumpY, hne, ite_false, Metric.mem_ball, Real.dist_eq,
      sub_zero] at this
    exact this
  intro t ht
  by_cases hne : t = 1 / 2
  · subst hne
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 / 2 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
    have hc := ((hy (1 / 2) ht).mono_of_mem_nhdsWithin hmem).tendsto.abs
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact (hoff s ⟨hs.1.le, by linarith [hs.2]⟩ hs.2.ne).le
  · exact (hoff t ht hne).le

/-- **Theorem 7.3 as printed is false**: the maximum condition cannot hold at every `t` when
`Y(t)` jumps. With `f = y⁴ − y²`, `g = 0`, `x₀ = 0`, `t₁ = 1` and `Y(t) = (−1/2, 1/2)` except
`Y(1/2) = ℝ` (convex, and `ball 0 (1/2) ⊆ Y(t)` for all `t`), `ŷ = 0` is optimal among
continuous controls (they stay in `[−1/2, 1/2]`, where `f ≤ 0`), but at `t = 1/2` the
Hamiltonian is larger at `y = 2` (`H = 12 > 0`) whatever `λ` is. -/
theorem theorem_7_3_printed_false : ¬ theorem_7_3_printed := by
  intro h
  have hC1 : variational_C1 (fun _ _ y => y ^ 4 - y ^ 2) (fun _ _ _ => 0)
      (fun _ _ y => 4 * y ^ 3 - 2 * y) := by
    refine ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => ?_, by fun_prop, by fun_prop,
      by fun_prop⟩
    have := (hasDerivAt_pow 4 y).sub (hasDerivAt_pow 2 y)
    convert this using 1
    simp
  have hopt : ∀ x y, finiteHorizon_Admissible (fun _ _ _ => (0 : ℝ)) finiteHorizon_jumpY 0 1 x y →
      ContinuousOn y (Icc 0 1) → finiteHorizon_W (fun _ _ y => y ^ 4 - y ^ 2) 1 x y ≤
        finiteHorizon_W (fun _ _ y => y ^ 4 - y ^ 2) 1 (fun _ => 0) (fun _ => 0) := by
    intro x y hxy hy
    have hb := finiteHorizon_jumpY_bound hy hxy.2.2
    have hint : IntervalIntegrable (fun t => y t ^ 4 - y t ^ 2) volume 0 1 :=
      ((hy.pow 4).sub (hy.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have := intervalIntegral.integral_mono_on zero_le_one hint
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
        have h1 := hb t ht
        have h2 : y t ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg (y t), sq_abs (y t)]
        nlinarith [sq_nonneg (y t)]
    simpa [finiteHorizon_W] using this
  obtain ⟨lam, -, -, -, -, -, -, hmax⟩ := h (fun _ _ y => y ^ 4 - y ^ 2) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ y => 4 * y ^ 3 - 2 * y) (fun _ _ _ => 0) (fun _ _ _ => 0)
    finiteHorizon_jumpY 0 1 (fun _ => 0) (fun _ => 0) hC1 finiteHorizon_C1_zero one_pos
    (fun t => by unfold finiteHorizon_jumpY; split_ifs; exacts [convex_univ, convex_ball _ _])
    (finiteHorizon_admissible_zero fun t _ => by
      unfold finiteHorizon_jumpY; split_ifs <;> simp)
    continuousOn_const ⟨1 / 2, by norm_num, fun t _ => by
      unfold finiteHorizon_jumpY; split_ifs <;> simp⟩ hopt
  have := hmax (1 / 2) ⟨by norm_num, by norm_num⟩ 2 (by simp [finiteHorizon_jumpY])
  norm_num [finiteHorizon_H] at this

/-- Theorem 7.3, corrected statement (deferred, programme decision 6): for a constant convex
control set `Y` and an optimal, uniformly interior, continuous control, the costate of
Theorem 7.1 also satisfies the maximum condition. The general proof needs needle (or spike)
variations; it is proved here when the Hamiltonian is concave in the control
(`theorem_7_3`). -/
def theorem_7_3_statement : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Yc : Set ℝ) (x0 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 → Convex ℝ Yc →
    finiteHorizon_Admissible g (fun _ => Yc) x0 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Yc) →
    (∀ x y, finiteHorizon_Admissible g (fun _ => Yc) x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧
      ∀ t ∈ Icc 0 t1, ∀ v ∈ Yc,
        finiteHorizon_H f g t (xh t) v (lam t) ≤ finiteHorizon_H f g t (xh t) (yh t) (lam t)

end MaximumPrinciple

end Acemoglu.OptimalControl
