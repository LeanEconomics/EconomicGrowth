/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.InfiniteHorizon

/-! # Existence of solutions (Acemoglu, §7.6, Theorem 7.17)

Acemoglu, *Introduction to Modern Economic Growth*, §7.6, MS p. 290.

(7.59) defines the feasible controls as the Lebesgue integrable `y : ℝ₊ → Y` whose state
`x(t) = x₀ + ∫_0^t g(x, y)` satisfies the constraints; Theorem 7.17 claims a maximiser of
`∫_0^∞ e^{−ρt}f(x, y)` exists when `f`, `g` are continuous, `ρ > 0`, `Y`, `X` are compact and the
feasible set is nonempty.

* `ExistenceFeasible` is (7.59) as printed (controls integrable on `ℝ₊`), `existenceObjective` is
  (7.47) as a Lebesgue integral over `(0, ∞)`.
* Theorem 7.17 is false as printed: `theorem_7_17_printed_false`. With `f = y`, `g = 0`,
  `Y = {0, 1}`, `X = {0}`, the objective of every feasible control is `< 1` (an integrable
  `{0, 1}`-valued control is `0` on a set of infinite measure), while `y = 1_{[0, T]}` gives
  `1 − e^{−T} → 1`. The book's proof uses a compactness in the product topology that the space
  of integrable controls does not have.
* The survey's counterexample (`Y = {−1, 1}`, `f = −x²`, `ẋ = y`: chattering) needs controls that
  are only locally integrable (under the printed (7.59) it has no feasible control at all); it
  refutes the theorem for measurable controls (`ExistenceFeasibleLocal`,
  `theorem_7_17_printed_false_nonconvex` in `ExistenceChattering`). Both
  defects are removed by the Filippov–Cesari conditions with measurable controls (`Y` convex,
  `g` affine and `f` concave in `y`): `ExistenceFilippovCesari` (statement of the corrected
  theorem; its proof, by weak compactness, is deferred, decision 6) with the conditions holding in
  `existence_filippovCesari_instance_hyp` and the conclusion in
  `existence_filippovCesari_instance`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section Existence

/-- Acemoglu, (7.59), MS p. 290, as printed: `y` is Lebesgue integrable on `ℝ₊` with values in
`Y`, the state solves `x(t) = x₀ + ∫_0^t g(x, y)`, stays in `X`, and `lim x ≥ x₁`. -/
def ExistenceFeasible (g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  IntegrableOn y (Ioi 0) ∧ Measurable y ∧ (∀ t, 0 ≤ t → y t ∈ Y) ∧
    (∀ T, IntervalIntegrable (fun s => g (x s) (y s)) volume 0 T) ∧
    (∀ t, 0 ≤ t → x t = x0 + ∫ s in (0 : ℝ)..t, g (x s) (y s)) ∧ (∀ t, 0 ≤ t → x t ∈ X) ∧
    infHorizon_LimGe x x1

/-- Acemoglu, (7.47), MS p. 285: the objective `∫_0^∞ e^{−ρt}f(x(t), y(t)) dt` (Lebesgue). -/
noncomputable def existenceObjective (ρ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-ρ * t) * f (x t) (y t)

/-- Acemoglu, Theorem 7.17 (existence of solutions) as printed, MS p. 290. -/
def printedTheorem_7_17 : Prop :=
  ∀ (ρ : ℝ) (f g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ), 0 < ρ →
    Continuous (fun p : ℝ × ℝ => f p.1 p.2) → Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
    IsCompact Y → IsCompact X → (∃ x y, ExistenceFeasible g Y X x0 x1 x y) →
    ∃ x y, ExistenceFeasible g Y X x0 x1 x y ∧
      ∀ x' y', ExistenceFeasible g Y X x0 x1 x' y' →
        existenceObjective ρ f x' y' ≤ existenceObjective ρ f x y

/-- The counterexample's controls `y_T = 1_{(−∞, T]}` are feasible with objective `1 − e^{−T}`. -/
theorem existence_counterexample_family {T : ℝ} (hT : 0 ≤ T) :
    ExistenceFeasible (fun _ _ => 0) {0, 1} {0} 0 0 (fun _ => 0) ((Iic T).indicator fun _ => 1) ∧
      existenceObjective 1 (fun _ v => v) (fun _ => 0) ((Iic T).indicator fun _ => 1) =
        1 - Real.exp (-T) := by
  refine ⟨⟨?_, measurable_const.indicator measurableSet_Iic, fun t _ => ?_, fun _ => by simp,
    fun t _ => by simp, fun t _ => rfl, fun ε hε => Eventually.of_forall fun _ => by linarith⟩, ?_⟩
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    refine (integrableOn_const_iff (C := (1 : ℝ))).2 (Or.inr ?_)
    refine lt_of_le_of_lt (measure_mono (t := Icc 0 T) fun s hs => ⟨le_of_lt hs.2, hs.1⟩) ?_
    simp
  · by_cases h : t ≤ T <;> simp [indicator, h]
  · unfold existenceObjective
    have : (fun t => Real.exp (-1 * t) * (Iic T).indicator (fun _ => (1 : ℝ)) t) =
        (Iic T).indicator fun t => Real.exp (-t) := by
      funext t
      by_cases h : t ∈ Iic T <;> simp [indicator, h]
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t :=
      fun t _ => by convert ((hasDerivAt_neg t).exp).fun_neg using 1; ring
    rw [this, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring

/-- In the counterexample every feasible control has objective `< 1`. -/
theorem existence_counterexample_lt_one {x y : ℝ → ℝ}
    (h : ExistenceFeasible (fun _ _ => 0) {0, 1} {0} 0 0 x y) :
    existenceObjective 1 (fun _ v => v) x y < 1 := by
  obtain ⟨hint, hmeas, hY, -⟩ := h
  have hE : IntegrableOn (fun t => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hEy : IntegrableOn (fun t => Real.exp (-1 * t) * y t) (Ioi 0) := by
    refine Integrable.bdd_mul (c := 1) hint (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    simp only [mem_Ioi] at ht
    linarith
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) = 1 := by simpa using integral_exp_neg_Ioi_zero
  have hdiff : 1 - existenceObjective 1 (fun _ v => v) x y =
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - y t) := by
    have : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - y t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t)) - ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * y t := by
      rw [← integral_sub hE hEy]
      congr 1
      funext t
      ring
    rw [this, h1]
    rfl
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-1 * t) * (1 - y t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := hY t (le_of_lt ht)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h0 | h0 <;> simp [h0, (Real.exp_pos _).le]
  have hi : Integrable (fun t => Real.exp (-1 * t) * (1 - y t)) (volume.restrict (Ioi 0)) := by
    have := hE.sub hEy
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  suffices hpos : 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - y t) by linarith
  rcases (integral_nonneg_of_ae hnn).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 heq.symm
  have hy1 : y =ᵐ[volume.restrict (Ioi 0)] fun _ => 1 := by
    filter_upwards [hz] with t ht
    simp only [Pi.zero_apply, mul_eq_zero, (Real.exp_pos _).ne', false_or] at ht
    linarith
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := hint.congr_fun_ae hy1
  rw [integrableOn_const_iff] at hc
  simp at hc

/-- Acemoglu, Theorem 7.17, MS p. 290: false as printed. With `f = y`, `g = 0`, `Y = {0, 1}`,
`X = {0}`, `x₀ = x₁ = 0`, `ρ = 1`, every feasible control has objective `< 1` and
`1_{[0, T]}` has objective `1 − e^{−T}`: the supremum `1` is not attained. -/
theorem theorem_7_17_printed_false : ¬ printedTheorem_7_17 := by
  intro h
  obtain ⟨x, y, hxy, hmax⟩ := h 1 (fun _ v => v) (fun _ _ => 0) {0, 1} {0} 0 0 one_pos
    (by fun_prop) continuous_const (Set.toFinite _).isCompact isCompact_singleton
    ⟨_, _, (existence_counterexample_family le_rfl).1⟩
  have hlt := existence_counterexample_lt_one hxy
  obtain ⟨T, hT, hTe⟩ : ∃ T : ℝ, 0 ≤ T ∧ Real.exp (-T) <
      1 - existenceObjective 1 (fun _ v => v) x y := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (sub_pos.2 hlt))).and
      (eventually_ge_atTop 0)
    obtain ⟨T, h1, h2⟩ := this.exists
    exact ⟨T, h2, h1⟩
  obtain ⟨hf, hv⟩ := existence_counterexample_family hT
  have := hmax _ _ hf
  rw [hv] at this
  linarith

/-- The local reading of (7.59): measurable `Y`-valued controls (locally integrable), with no
integrability over `ℝ₊`. -/
def ExistenceFeasibleLocal (g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  Measurable y ∧ (∀ t, 0 ≤ t → y t ∈ Y) ∧
    (∀ T, IntervalIntegrable (fun s => g (x s) (y s)) volume 0 T) ∧
    (∀ t, 0 ≤ t → x t = x0 + ∫ s in (0 : ℝ)..t, g (x s) (y s)) ∧ (∀ t, 0 ≤ t → x t ∈ X) ∧
    infHorizon_LimGe x x1

/-- Theorem 7.17 corrected (Filippov–Cesari, measurable controls): with `f`, `g` continuous,
`ρ > 0`, `Y` compact and convex, `X` compact, `g` affine in `y` (`g(x, y) = a(x) + b(x) y`) and
`f` concave in `y`, and a feasible control, an optimum exists. This is the statement; the general
proof (weak compactness of controls) is deferred (decision 6). -/
def ExistenceFilippovCesari (ρ : ℝ) (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (Y X : Set ℝ)
    (x0 x1 : ℝ) : Prop :=
  0 < ρ → Continuous (fun p : ℝ × ℝ => f p.1 p.2) → Continuous a → Continuous b →
    IsCompact Y → Convex ℝ Y → IsCompact X → (∀ z, ConcaveOn ℝ Y (f z)) →
    (∃ x y, ExistenceFeasibleLocal (fun z v => a z + b z * v) Y X x0 x1 x y) →
    ∃ x y, ExistenceFeasibleLocal (fun z v => a z + b z * v) Y X x0 x1 x y ∧
      ∀ x' y', ExistenceFeasibleLocal (fun z v => a z + b z * v) Y X x0 x1 x' y' →
        existenceObjective ρ f x' y' ≤ existenceObjective ρ f x y

/-- The corrected existence statement, instance: `f = −x²`, `ẋ = y`, `Y = X = [−1, 1]`,
`x₀ = 0`, `x₁ = −1`, `ρ = 1`: the conclusion holds (`y = 0` is optimal with objective `0`). -/
theorem existence_filippovCesari_instance :
    ExistenceFilippovCesari 1 (fun z _ => -z ^ 2) (fun _ => 0) (fun _ => 1) (Icc (-1) 1)
      (Icc (-1) 1) 0 (-1) := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨fun _ => 0, fun _ => 0, ⟨measurable_const, fun _ _ => by simp, fun _ => by simp,
    fun t _ => by simp, fun _ _ => by simp, fun ε hε => Eventually.of_forall fun _ => by linarith⟩,
    fun x' y' _ => ?_⟩
  have h0 : existenceObjective 1 (fun z _ => -z ^ 2) (fun _ => 0) (fun _ => 0) = 0 := by
    simp [existenceObjective]
  rw [h0, existenceObjective]
  refine integral_nonpos fun t => ?_
  change Real.exp (-1 * t) * -x' t ^ 2 ≤ 0
  have := sq_nonneg (x' t)
  have := (Real.exp_pos (-1 * t)).le
  nlinarith

/-- The hypotheses of the corrected statement hold in the instance (so the instance is not
vacuous). -/
theorem existence_filippovCesari_instance_hyp :
    Continuous (fun p : ℝ × ℝ => -p.1 ^ 2) ∧ IsCompact (Icc (-1 : ℝ) 1) ∧
      Convex ℝ (Icc (-1 : ℝ) 1) ∧ (∀ z : ℝ, ConcaveOn ℝ (Icc (-1 : ℝ) 1) fun _ => -z ^ 2) ∧
      ExistenceFeasibleLocal (fun z v => (fun _ => (0 : ℝ)) z + (fun _ => (1 : ℝ)) z * v)
        (Icc (-1) 1) (Icc (-1) 1) 0 (-1) (fun _ => 0) (fun _ => 0) :=
  ⟨by fun_prop, isCompact_Icc, convex_Icc _ _, fun z => concaveOn_const _ (convex_Icc _ _),
    measurable_const, fun _ _ => by simp, fun _ => by simp, fun t _ => by simp,
    fun _ _ => by simp, fun ε hε => Eventually.of_forall fun _ => by linarith⟩

end Existence

end Acemoglu.OptimalControl
