/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.Discounted

/-! # Discounted problems: counterexamples, Hotelling (Example 7.3), Exercises 7.13, 7.19, 7.22

Acemoglu, *Introduction to Modern Economic Growth*, §7.5, MS pp. 285–290, and Exercises 7.13,
7.19 and 7.22 (MS pp. 302–305).

* The exhaustion problem `max ∫ e^{−t} y` subject to `ẋ = −e^y`, `x(0) = x₀`, `lim x ≥ a`
  (`F = y`, `G = −e^y`: weakly monotone, `C¹`, `Ĥ` concave): the path `ŷ = log(x₀ − a) − t`,
  `x̂ = a + (x₀ − a)e^{−t}` is admissible with payoff `log(x₀ − a) − 1`
  (`exhaust_admissible`) and optimal (`exhaust_optimal`); `V(t, z) = e^{−t}(log(z − a) − 1)`
  (`exhaust_value`).
* Theorem 7.14, strong transversality (7.56), is false as printed: with `x₀ = 1`, `x₁ = 1/2` the
  unique multiplier is `μ = 2eᵗ` and `e^{−t}μx̂ → 1` (`theorem_7_14_printed_false`). The
  transversality condition that holds is `e^{−ρt}μ(x̂ − x₁) → 0`
  (`theorem_7_14_corrected_tvc_instance`). Conditions (7.52)–(7.54) also fail in the abnormal case
  (`exercise_7_13_printed_false`, also refuting Theorem 7.14's first part).
* Theorems 7.15 and 7.16 are false as printed: (i) without a sign condition, the candidate that
  exhausts to `0` when `x₁ = −1/2` satisfies (7.52)–(7.54), (7.56), concavity, weak monotonicity,
  and `lim V` exists, but is beaten by exhausting to `−1/2` (`theorem_7_15_printed_false`,
  `theorem_7_16_printed_false`); (ii) "unique" fails for `F = G = 0`
  (`theorem_7_15_printed_false_unique`).
* Example 7.3 (Hotelling): `example_7_3` (optimality of the path with `u'(ŷ) = μ₀e^{ρt}` and
  `x̂ → 0` against admissible competitors with positive consumption), `example_7_3_decreasing`
  (consumption decreases), `example_7_3_resource` (`x̂(t) = 1 − ∫_0^t ŷ`, so `∫_0^∞ ŷ = 1`),
  `exercise_7_22` ((7.56) holds), and the instance `u = log`, `ρ = 1`: `example_7_3_log`.
* Exercise 7.19: the claimed solution violates (7.52) unless `ρ = 1`
  (`exercise_7_19_claimed_violates_7_52`), the problem has no optimum at all (payoffs unbounded,
  `exercise_7_19_no_optimum`), and part (4) (`exercise_7_19_part4`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section DiscountedExamples

/-- Acemoglu, MS p. 286: `F` is weakly monotone if it is monotone in each argument. -/
def DiscountedWeaklyMonotone (F : ℝ → ℝ → ℝ) : Prop :=
  ((∀ v, Monotone fun z => F z v) ∨ ∀ v, Antitone fun z => F z v) ∧
    ((∀ z, Monotone (F z)) ∨ ∀ z, Antitone (F z))

/-- `∫_0^T e^{−t}(L − t) dt = (T + 1 − L)e^{−T} − (1 − L)`. -/
theorem discounted_integral_lin (L T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (L - t) = (T + 1 - L) * Real.exp (-T) - (1 - L) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => (s + 1 - L) * Real.exp (-s))
      (Real.exp (-1 * t) * (L - t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => (s + 1 - L) * Real.exp (-s))
        (1 * Real.exp (-t) + (t + 1 - L) * (Real.exp (-t) * -1)) t :=
      (((hasDerivAt_id' t).add_const 1).sub_const L).mul (hasDerivAt_neg t).exp
    have : Real.exp (-1 * t) * (L - t) =
        1 * Real.exp (-t) + (t + 1 - L) * (Real.exp (-t) * -1) := by
      rw [show -1 * t = -t by ring]
      ring
    rw [this]
    exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The truncated integrals `∫_0^T e^{−t}(L − t)` converge to `L − 1`. -/
theorem discounted_integral_lin_tendsto (L : ℝ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (L - t)) atTop (𝓝 (L - 1)) := by
  simp_rw [discounted_integral_lin]
  have h1 : Tendsto (fun T : ℝ => T * Real.exp (-T)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : Tendsto (fun T : ℝ => (T + 1 - L) * Real.exp (-T)) atTop (𝓝 0) := by
    have := h1.add (h2.const_mul (1 - L))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun T => ?_
    ring
  simpa using h3.sub_const (1 - L)

/-- The exhaustion problem's payoff flow `F(x, y) = y`. -/
def exhaustF : ℝ → ℝ → ℝ := fun _ v => v

/-- The exhaustion problem's law of motion `G(x, y) = −e^y`. -/
noncomputable def exhaustG : ℝ → ℝ → ℝ := fun _ v => -Real.exp v

/-- The exhaustion path's state `a + (x₀ − a)e^{−t}`. -/
noncomputable def exhaustX (x0 a t : ℝ) : ℝ := a + (x0 - a) * Real.exp (-t)

/-- The exhaustion path's control `log(x₀ − a) − t`. -/
noncomputable def exhaustY (x0 a t : ℝ) : ℝ := Real.log (x0 - a) - t

/-- The exhaustion path is admissible (for any `x₁ ≤ a`) with payoff `log(x₀ − a) − 1`. -/
theorem exhaust_admissible {x0 a x1 : ℝ} (ha : a < x0) (hx1 : x1 ≤ a) :
    InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 x0 x1 (exhaustX x0 a)
        (exhaustY x0 a) ∧
      infHorizonPayoff (discountedF 1 exhaustF) 0 (exhaustX x0 a) (exhaustY x0 a) =
        Real.log (x0 - a) - 1 := by
  have hc : 0 < x0 - a := by linarith
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF 1 exhaustF t (exhaustX x0 a t) (exhaustY x0 a t)) atTop
      (𝓝 (Real.log (x0 - a) - 1)) := by
    simpa [discountedF, exhaustF, exhaustY] using
      discounted_integral_lin_tendsto (Real.log (x0 - a))
  refine ⟨InfHorizonAdmissible.of_continuous (by simp [exhaustX]) (by unfold exhaustX; fun_prop)
    (fun t _ => ?_) (by simp only [discountedF, exhaustF, exhaustY]; fun_prop)
    (by simp only [autonomousG, exhaustG, exhaustY]; fun_prop) (fun ε hε => ?_) ⟨_, hlim⟩,
    infHorizonPayoff_eq_of_tendsto hlim⟩
  · have h2 : HasDerivAt (fun t => a + (x0 - a) * Real.exp (-t))
        ((x0 - a) * (Real.exp (-t) * -1)) t :=
      (((hasDerivAt_neg t).exp).const_mul (x0 - a)).const_add a
    have hval : autonomousG exhaustG t (exhaustX x0 a t) (exhaustY x0 a t) =
        (x0 - a) * (Real.exp (-t) * -1) := by
      simp only [autonomousG, exhaustG, exhaustY, Real.exp_sub, Real.exp_log hc, Real.exp_neg]
      field_simp
    rw [hval]
    exact h2
  · refine Eventually.of_forall fun t => ?_
    have : 0 ≤ (x0 - a) * Real.exp (-t) := mul_nonneg hc.le (Real.exp_pos _).le
    simp only [exhaustX]
    linarith

/-- The exhaustion path to `a = x₁` is optimal (Theorem 7.11's argument with `λ = 1/(x₀ − a)`). -/
theorem exhaust_optimal {x0 a : ℝ} (ha : a < x0) :
    InfHorizonOptimal (discountedF 1 exhaustF) (autonomousG exhaustG) 0 x0 a (exhaustX x0 a)
      (exhaustY x0 a) := by
  have hc : 0 < x0 - a := by linarith
  obtain ⟨hh, -⟩ := exhaust_admissible ha le_rfl
  refine ⟨hh, fun x y hxy => ?_⟩
  have key := infHorizon_payoff_le_of_remainder (c := 0) (lam := fun _ => (x0 - a)⁻¹)
    (Hx := fun _ => 0) hh hxy continuousOn_const
    ⟨∅, countable_empty, fun t _ _ => by simpa using hasDerivAt_const t (x0 - a)⁻¹⟩
    (fun _ => intervalIntegrable_const) ?_ ?_
  · linarith
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine infHorizon_integral_nonpos hT countable_empty fun t _ _ => ?_
    have hrem : infHorizonRemainder (discountedF 1 exhaustF) (autonomousG exhaustG)
        (fun _ => (x0 - a)⁻¹) (fun _ => 0) (exhaustX x0 a) (exhaustY x0 a) x y t =
        Real.exp (-t) * ((y t - (Real.log (x0 - a) - t)) + 1 -
          Real.exp (y t - (Real.log (x0 - a) - t))) := by
      simp only [infHorizonRemainder, discountedF, autonomousG, exhaustF, exhaustG, exhaustY,
        neg_mul, one_mul, zero_mul, sub_zero, Real.exp_sub, Real.exp_log hc, Real.exp_neg]
      field_simp
      ring
    rw [hrem]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [Real.add_one_le_exp (y t - (Real.log (x0 - a) - t))])
  · intro ε hε
    refine Eventually.frequently ?_
    have hx : Tendsto (exhaustX x0 a) atTop (𝓝 a) := by
      change Tendsto (fun t => a + (x0 - a) * Real.exp (-t)) atTop (𝓝 a)
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (x0 - a)).const_add a
      simpa [exhaustX] using this
    filter_upwards [hx.eventually (gt_mem_nhds (show a < a + (x0 - a) * ε / 2 by
      have := mul_pos hc hε; linarith)), hxy.limGe ((x0 - a) * ε / 2) (by positivity)]
      with t h1 h2
    rw [inv_mul_le_iff₀ hc]
    linarith

/-- The value of the exhaustion problem: `V(t, z) = e^{−t}(log(z − a) − 1)` for `z > a`. -/
theorem exhaust_value {a z : ℝ} (hz : a < z) (t : ℝ) :
    infHorizonValue (discountedF 1 exhaustF) (autonomousG exhaustG) a t z =
      Real.exp (-t) * (Real.log (z - a) - 1) := by
  rw [discounted_value_shift, infHorizonValue_eq_of_optimal (exhaust_optimal hz),
    (exhaust_admissible hz le_rfl).2]
  ring_nf

/-- Acemoglu, Theorem 7.14 (strong transversality (7.56)) as printed, MS p. 286: for weakly
monotone `C¹` `F`, `G`, an optimal pair with continuous control and `lim V(t, x̂(t))` existing
admits `μ` with (7.52)–(7.53) and `lim e^{−ρt}μ(t)x̂(t) = 0`. -/
def printedTheorem_7_14_strongTVC : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    DiscountedWeaklyMonotone F → DiscountedWeaklyMonotone G →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh → Continuous yh →
    (∃ l, Tendsto (fun t => infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 l)) →
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t) ∧
      Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0)

/-- The exhaustion problem's data are weakly monotone and `C¹`, with partial derivatives
`F_x = 0`, `F_y = 1`, `G_x = 0`, `G_y = −e^y`. -/
theorem exhaust_data :
    DiscountedWeaklyMonotone exhaustF ∧ DiscountedWeaklyMonotone exhaustG ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ => exhaustF p.1 p.2) ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ => exhaustG p.1 p.2) ∧
      (∀ z v, HasDerivAt (fun z => exhaustF z v) 0 z) ∧
      (∀ z v, HasDerivAt (fun v => exhaustF z v) 1 v) ∧
      (∀ z v, HasDerivAt (fun z => exhaustG z v) 0 z) ∧
      (∀ z v, HasDerivAt (fun v => exhaustG z v) (-Real.exp v) v) := by
  refine ⟨⟨Or.inl fun v => monotone_const, Or.inl fun z => monotone_id⟩,
    ⟨Or.inl fun v => monotone_const, Or.inr fun z => fun a b hab => by
      simp only [exhaustG, neg_le_neg_iff]; exact Real.exp_le_exp.2 hab⟩,
    by unfold exhaustF; fun_prop, by unfold exhaustG; fun_prop,
    fun z v => hasDerivAt_const z v, fun z v => hasDerivAt_id' v,
    fun z v => hasDerivAt_const z _, fun z v => (Real.hasDerivAt_exp v).neg⟩

/-- Acemoglu, Theorem 7.14, MS p. 286: the strong transversality condition (7.56) is false as
printed. In the exhaustion problem with `x₀ = 1`, `x₁ = 1/2`, (7.52) forces `μ = e^{−ŷ} = 2eᵗ`,
and `e^{−t}μ(t)x̂(t) = 1 + e^{−t} → 1`. (The book's proof assumes `λ(t)x̂(t) → 0` from
`λ → κ` without using `x₁ = 0`.) -/
theorem theorem_7_14_printed_false : ¬ printedTheorem_7_14_strongTVC := by
  intro h
  obtain ⟨hF, hG, hFc, hGc, hFx, hFy, hGx, hGy⟩ := exhaust_data
  have hopt := exhaust_optimal (x0 := 1) (a := 1 / 2) (by norm_num)
  obtain ⟨μ, h752, -, h756⟩ := h 1 exhaustF exhaustG (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => 0) (fun _ v => -Real.exp v) 1 (1 / 2) (exhaustX 1 (1 / 2)) (exhaustY 1 (1 / 2))
    one_pos hFc hGc hFx hFy hGx hGy hF hG hopt (by unfold exhaustY; fun_prop)
    ⟨0, infHorizonValue_along_tendsto_zero hopt⟩
  have hμ : ∀ t, 0 ≤ t → μ t = 2 * Real.exp t := by
    intro t ht
    have := h752 t ht
    simp only [exhaustY] at this
    rw [Real.exp_sub, Real.exp_log (by norm_num)] at this
    have hpos := Real.exp_pos t
    field_simp at this
    linarith
  have hlim : Tendsto (fun t => Real.exp (-1 * t) * μ t * exhaustX 1 (1 / 2) t) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atTop (𝓝 (1 + 0)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hμ t ht, exhaustX, neg_mul, one_mul, Real.exp_neg]
    field_simp
    ring
  have := tendsto_nhds_unique hlim h756
  norm_num at this

/-- Theorem 7.14 corrected transversality, instance: in the same problem
`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`. (Kamihigashi 2001 gives conditions for this form in general;
the general proof is deferred.) -/
theorem theorem_7_14_corrected_tvc_instance :
    Tendsto (fun t => Real.exp (-1 * t) * (2 * Real.exp t) * (exhaustX 1 (1 / 2) t - 1 / 2))
      atTop (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => ?_
  rw [exhaustX, neg_mul, one_mul, Real.exp_neg]
  field_simp
  ring

/-- Acemoglu, Exercise 7.13 and Theorem 7.14 (first part), MS pp. 286 and 302, as printed:
conditions (7.52)–(7.53) are necessary for every `C¹` discounted problem. -/
def printedExercise_7_13 : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh → Continuous yh →
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t)

/-- Acemoglu, Exercise 7.13 and Theorem 7.14, MS pp. 286 and 302: false as printed (abnormal
case). For `F = y`, `G = −y²`, `x₀ = x₁ = 0`, only `y = 0` is admissible, and
`Ĥ_y = 1 − 2μ·0 = 1 ≠ 0`. -/
theorem exercise_7_13_printed_false : ¬ printedExercise_7_13 := by
  intro h
  have hopt := infHorizon_abnormal_optimal (w := fun t => Real.exp (-1 * t)) (by fun_prop)
  obtain ⟨μ, h752, -⟩ := h 1 (fun _ v => v) (fun _ v => -v ^ 2) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => 0) (fun _ v => -(2 * v)) 0 0 (fun _ => 0) (fun _ => 0) one_pos (by fun_prop)
    (by fun_prop) (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_id' v)
    (fun z _ => hasDerivAt_const z _) (fun _ v => infHorizon_hasDerivAt_neg_sq v)
    hopt continuous_const
  have := h752 0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.15 as printed, MS p. 288: for weakly monotone `C¹` `F`, `G`, a pair
satisfying (7.52)–(7.54) and (7.56), with `lim V(t, x̂(t))` existing and `Ĥ(·, ·, μ(t))` jointly
concave, achieves the **unique** global maximum. -/
def printedTheorem_7_15 : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh μ : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    DiscountedWeaklyMonotone F → DiscountedWeaklyMonotone G →
    InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh →
    (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) →
    (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t) →
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0) →
    (∃ l, Tendsto (fun t => infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 l)) →
    (∀ t, 0 ≤ t → ConcaveOn ℝ univ (fun p : ℝ × ℝ => F p.1 p.2 + μ t * G p.1 p.2)) →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh ∧
      ∀ x y, InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 x y →
        ∀ t, 0 ≤ t → x t = xh t ∧ y t = yh t

/-- `Ĥ = y − μe^y` is jointly concave for `μ ≥ 0`. -/
theorem exhaust_concave {μ : ℝ} (hμ : 0 ≤ μ) :
    ConcaveOn ℝ univ (fun p : ℝ × ℝ => exhaustF p.1 p.2 + μ * exhaustG p.1 p.2) := by
  have h1 : ConvexOn ℝ univ (Real.exp ∘ (LinearMap.snd ℝ ℝ ℝ)) := by
    simpa using convexOn_exp.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)
  have h3 : ConcaveOn ℝ univ (fun p : ℝ × ℝ => p.2) := (LinearMap.snd ℝ ℝ ℝ).concaveOn convex_univ
  convert h3.add (h1.smul hμ).neg using 1
  funext p
  simp [exhaustF, exhaustG]

/-- Acemoglu, Theorem 7.15, MS p. 288: false as printed (missing sign hypothesis). With
`x₀ = 1`, `x₁ = −1/2`, the candidate exhausting to `0` (`x̂ = e^{−t}`, `ŷ = −t`, `μ = eᵗ`)
satisfies every printed hypothesis, but exhausting to `−1/2` gives the larger payoff
`log(3/2) − 1 > −1`. -/
theorem theorem_7_15_printed_false : ¬ printedTheorem_7_15 := by
  intro h
  obtain ⟨hF, hG, hFc, hGc, hFx, hFy, hGx, hGy⟩ := exhaust_data
  obtain ⟨hh, hpay⟩ := exhaust_admissible (x0 := 1) (a := 0) (x1 := -1 / 2) (by norm_num)
    (by norm_num)
  have hyh : ∀ t, exhaustY 1 0 t = -t := fun t => by simp [exhaustY]
  have hxh : ∀ t, exhaustX 1 0 t = Real.exp (-t) := fun t => by simp [exhaustX]
  have hopt := (h 1 exhaustF exhaustG (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ v => -Real.exp v) 1 (-1 / 2) (exhaustX 1 0) (exhaustY 1 0) Real.exp one_pos hFc hGc
    hFx hFy hGx hGy hF hG hh (fun t _ => by
      rw [hyh, Real.exp_neg]; field_simp; ring)
    (fun t _ => by simpa using Real.hasDerivAt_exp t)
    (Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => by
      rw [hxh, neg_mul, one_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf)
    ⟨0, ?_⟩ (fun t _ => exhaust_concave (Real.exp_pos t).le)).1
  · obtain ⟨hh2, hpay2⟩ := exhaust_admissible (x0 := 1) (a := -1 / 2) (x1 := -1 / 2)
      (by norm_num) le_rfl
    have := hopt.2 _ _ hh2
    rw [hpay, hpay2, sub_zero, Real.log_one] at this
    have hlog : Real.log 1 < Real.log (1 - -1 / 2) := Real.log_lt_log one_pos (by norm_num)
    rw [Real.log_one] at hlog
    linarith
  · have hval : ∀ t, infHorizonValue (discountedF 1 exhaustF) (autonomousG exhaustG) (-1 / 2) t
        (exhaustX 1 0 t) = Real.exp (-t) * (Real.log (Real.exp (-t) + 1 / 2) - 1) := by
      intro t
      rw [exhaust_value (by rw [hxh]; linarith [Real.exp_pos (-t)]), hxh]
      ring_nf
    simp_rw [hval]
    have h1 : Tendsto (fun t : ℝ => Real.log (Real.exp (-t) + 1 / 2) - 1) atTop
        (𝓝 (Real.log (0 + 1 / 2) - 1)) :=
      ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.add_const _)).sub_const 1
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul h1

/-- Acemoglu, Theorem 7.15, MS p. 288: the printed uniqueness claim is false (`F = G = 0`,
`μ = 0`: every control is optimal). -/
theorem theorem_7_15_printed_false_unique : ¬ printedTheorem_7_15 := by
  intro h
  have hpay : ∀ x y, infHorizonPayoff (discountedF 1 fun _ _ => 0) 0 x y = 0 := fun x y =>
    infHorizonPayoff_eq_of_tendsto (by simp [discountedF])
  have hadm : ∀ c : ℝ, InfHorizonAdmissible (discountedF 1 fun _ _ => 0)
      (autonomousG fun _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => c) := fun c =>
    InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa [autonomousG] using hasDerivAt_const t (0 : ℝ))
      (by simpa [discountedF] using continuous_const)
      (by simpa [autonomousG] using continuous_const)
      (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, by simp [discountedF]⟩
  have hopt : ∀ c : ℝ, InfHorizonOptimal (discountedF 1 fun _ _ => 0)
      (autonomousG fun _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => c) :=
    fun c => ⟨hadm c, fun x y _ => by rw [hpay, hpay]⟩
  have := (h 1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) one_pos contDiff_const
    contDiff_const (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_const v _)
    (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_const v _)
    ⟨Or.inl fun _ => monotone_const, Or.inl fun _ => monotone_const⟩
    ⟨Or.inl fun _ => monotone_const, Or.inl fun _ => monotone_const⟩ (hadm 0)
    (fun _ _ => by ring) (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (by simp) ⟨0, infHorizonValue_along_tendsto_zero (hopt 0)⟩
    (fun _ _ => by simpa using concaveOn_const (𝕜 := ℝ) (0 : ℝ) convex_univ)).2 _ _ (hopt 1)
    0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.16 as printed, MS p. 288: as Theorem 7.15 with concavity of the maximised
current-value Hamiltonian `M̂(t, x) = sup_y Ĥ(x, y, μ(t))` in `x` in place of joint concavity. -/
def printedTheorem_7_16 : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh μ : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    DiscountedWeaklyMonotone F → DiscountedWeaklyMonotone G →
    InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh →
    (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) →
    (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t) →
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0) →
    (∃ l, Tendsto (fun t => infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 l)) →
    (∀ t, 0 ≤ t → ConcaveOn ℝ univ (infHorizonArrowM (fun _ z v => F z v) (autonomousG G) μ t)) →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh ∧
      ∀ x y, InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 x y →
        ∀ t, 0 ≤ t → x t = xh t ∧ y t = yh t

/-- Acemoglu, Theorem 7.16, MS p. 288: false as printed (same counterexample as
`theorem_7_15_printed_false`; `M̂` does not depend on `x`, so it is concave). -/
theorem theorem_7_16_printed_false : ¬ printedTheorem_7_16 := by
  intro h
  obtain ⟨hF, hG, hFc, hGc, hFx, hFy, hGx, hGy⟩ := exhaust_data
  obtain ⟨hh, hpay⟩ := exhaust_admissible (x0 := 1) (a := 0) (x1 := -1 / 2) (by norm_num)
    (by norm_num)
  have hyh : ∀ t, exhaustY 1 0 t = -t := fun t => by simp [exhaustY]
  have hxh : ∀ t, exhaustX 1 0 t = Real.exp (-t) := fun t => by simp [exhaustX]
  have hopt := (h 1 exhaustF exhaustG (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ v => -Real.exp v) 1 (-1 / 2) (exhaustX 1 0) (exhaustY 1 0) Real.exp one_pos hFc hGc
    hFx hFy hGx hGy hF hG hh (fun t _ => by
      rw [hyh, Real.exp_neg]; field_simp; ring)
    (fun t _ => by simpa using Real.hasDerivAt_exp t)
    (Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => by
      rw [hxh, neg_mul, one_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf)
    ⟨0, ?_⟩ (fun t _ => by
      change ConcaveOn ℝ univ fun _ => sSup (range fun v => v + Real.exp t * -Real.exp v)
      exact concaveOn_const _ convex_univ)).1
  · obtain ⟨hh2, hpay2⟩ := exhaust_admissible (x0 := 1) (a := -1 / 2) (x1 := -1 / 2)
      (by norm_num) le_rfl
    have := hopt.2 _ _ hh2
    rw [hpay, hpay2, sub_zero, Real.log_one] at this
    have hlog : Real.log 1 < Real.log (1 - -1 / 2) := Real.log_lt_log one_pos (by norm_num)
    rw [Real.log_one] at hlog
    linarith
  · have hval : ∀ t, infHorizonValue (discountedF 1 exhaustF) (autonomousG exhaustG) (-1 / 2) t
        (exhaustX 1 0 t) = Real.exp (-t) * (Real.log (Real.exp (-t) + 1 / 2) - 1) := by
      intro t
      rw [exhaust_value (by rw [hxh]; linarith [Real.exp_pos (-t)]), hxh]
      ring_nf
    simp_rw [hval]
    have h1 : Tendsto (fun t : ℝ => Real.log (Real.exp (-t) + 1 / 2) - 1) atTop
        (𝓝 (Real.log (0 + 1 / 2) - 1)) :=
      ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.add_const _)).sub_const 1
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul h1


end DiscountedExamples

end Acemoglu.OptimalControl
