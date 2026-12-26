/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.InfHorizonSufficiency
import RamseyCassKoopmans.Stationary

/-! # Infinite-horizon necessity: Theorems 7.9 and 7.13, Example 7.2, Exercise 7.20

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.1 and §7.4, MS pp. 276–285, and
Exercise 7.20 (MS p. 305).

* Theorem 7.9 (infinite-horizon maximum principle) is false as printed: it omits the abnormal
  multiplier `λ₀`. For `f = w(t) y`, `g = −y²`, `x₀ = 0`, `lim x ≥ 0` only `y = 0` is admissible
  (`infHorizon_abnormal_payoff`, `infHorizon_abnormal_optimal`), and
  `H_y = w(t) − 2λ·0 = w(t) ≠ 0`: `theorem_7_9_printed_false`. The corrected statement (Halkin
  1974) carries `λ₀ ≥ 0`, `(λ₀, λ(t₀)) ≠ 0`: `InfHorizonMaxPrincipleMult`, with an abnormal
  instance `theorem_7_9_abnormal_instance` (where necessarily `λ₀ = 0`,
  `theorem_7_9_abnormal_lam0_zero`) and a normal one `theorem_7_9_normal_instance`. The general
  proof (needle variations on `[0, ∞)`) is deferred (decision 6); §7.3.3 gives the book's sketch
  under a twice differentiable value function (`InfiniteHorizon`).
* Theorem 7.13 (`lim H = 0`) is false as printed: `theorem_7_13_printed_false`, with
  `f = a(t) − y²`, `g = y`, `a(t) = sin(eᵗ)e⁻ᵗ − cos(eᵗ)`: `ŷ = 0`, `λ = 0`, `V(t, 0) → 0`, yet
  `H(t) = a(t)` equals `−1` at `t = log(2πn)`. What the book's proof does show: along the path
  `H(t) = −V_t(t, x̂(t))` whenever `V` is differentiable there (`theorem_7_13_hamiltonian_eq`), so
  `H → 0` exactly when `V_t(t, x̂(t)) → 0` (`theorem_7_13_iff`); the existence of `lim V` does not
  give that. For discounted problems see `theorem_7_14_tvc_7_55` (`Discounted`).
* Example 7.2 and Exercise 7.20 (undiscounted growth): the golden rule maximises steady-state
  consumption (`example_7_2_golden_rule`, reusing RamseyCassKoopmans), and along any path with
  `c → c*`, `k → k*` and `λ = u'(c)`: `λ → u'(c*) > 0` (so `lim λ = 0`, (7.38), fails),
  `λk → u'(c*)k* ≠ 0` (Exercise 7.20(3)) and `H → 0`: `exercise_7_20`, `example_7_2`. That the
  optimal path has `c → c*` is asserted by the book and not formalised.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section InfHorizonNecessity

/-- The abnormal problem `f = w(t) y`, `g = −y²`, `x(0) = 0`, `lim x ≥ 0`: every admissible pair
has `x ≡ 0`, `y = 0` almost everywhere and payoff `0`. -/
theorem infHorizon_abnormal_payoff {w : ℝ → ℝ} {x y : ℝ → ℝ}
    (hc : InfHorizonAdmissible (fun t _ v => w t * v) (fun _ _ v => -v ^ 2) 0 0 0 x y) :
    (∀ t, 0 ≤ t → x t = 0) ∧ infHorizonPayoff (fun t _ v => w t * v) 0 x y = 0 := by
  obtain ⟨S, hS, hd⟩ := hc.deriv
  have hanti : ∀ s t, 0 ≤ s → s ≤ t → x t ≤ x s := by
    intro s t hs hst
    have hsub : uIcc s t ⊆ Ici 0 := by
      rw [uIcc_of_le hst]
      exact fun u hu => le_trans hs hu.1
    have hint : IntervalIntegrable (fun u => -y u ^ 2) volume s t :=
      (hc.intg s).symm.trans (hc.intg t)
    have hFTC := integral_eq_of_hasDerivAt_off_countable x (fun u => -y u ^ 2) hS
      (hc.cont.mono hsub) (fun u hu => by
        rw [min_eq_left hst, max_eq_right hst] at hu
        exact hd u (lt_of_le_of_lt hs hu.1.1) hu.2) hint
    have := infHorizon_integral_nonpos (δ := fun u => -y u ^ 2) hst countable_empty
      fun u _ _ => by
        have := sq_nonneg (y u)
        linarith
    linarith
  have hzero : ∀ t, 0 ≤ t → x t = 0 := by
    intro t ht
    have hle : x t ≤ 0 := by have := hanti 0 t le_rfl ht; rwa [hc.init] at this
    by_contra hne
    have hlt : x t < 0 := lt_of_le_of_ne hle hne
    obtain ⟨u, hu1, hu2⟩ := ((hc.limGe (-x t / 2) (by linarith)).and
      (eventually_ge_atTop t)).exists
    have := hanti t u ht hu2
    linarith
  refine ⟨hzero, infHorizonPayoff_eq_of_tendsto (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hy : ∀ t, 0 < t → t ∉ S → y t = 0 := by
    intro t ht hts
    have hev : x =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => hzero s (le_of_lt hs)
    have h1 := (hd t ht hts).congr_of_eventuallyEq hev.symm
    have h2 := (hasDerivAt_const t (0 : ℝ)).unique h1
    have : y t ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
  · simp
  filter_upwards [hS.ae_notMem volume] with t hts ht
  rw [uIoc_of_le hT] at ht
  simp [hy t ht.1 hts]

/-- The abnormal problem: `(x̂, ŷ) = (0, 0)` is optimal. -/
theorem infHorizon_abnormal_optimal {w : ℝ → ℝ} (hw : Continuous w) :
    InfHorizonOptimal (fun t _ v => w t * v) (fun _ _ v => -v ^ 2) 0 0 0 (fun _ => 0)
      (fun _ => 0) := by
  have hadm : InfHorizonAdmissible (fun t _ v => w t * v) (fun _ _ v => -v ^ 2) 0 0 0
      (fun _ => 0) (fun _ => 0) :=
    InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)) (by fun_prop) (by fun_prop)
      (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, by simp⟩
  refine ⟨hadm, fun x y hc => ?_⟩
  rw [(infHorizon_abnormal_payoff hc).2, (infHorizon_abnormal_payoff hadm).2]

/-- Acemoglu, Theorem 7.9 (infinite-horizon maximum principle) as printed, MS p. 276: for `C¹`
`f`, `g` (with partial derivatives `fx`, `fy`, `gx`, `gy`), an optimal pair from `(0, x₀)` with
continuous control admits a costate with the maximum principle, (7.34) and (7.35). -/
def printedTheorem_7_9 : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
    (∀ t z v, HasDerivAt (fun z => f t z v) (fx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => f t z v) (fy t z v) v) →
    (∀ t z v, HasDerivAt (fun z => g t z v) (gx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => g t z v) (gy t z v) v) →
    InfHorizonOptimal f g 0 x0 x1 xh yh → Continuous yh →
    ∃ lam : ℝ → ℝ,
      (∀ t, 0 ≤ t → ∀ v, f t (xh t) v + lam t * g t (xh t) v ≤
        f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) ∧
      (∀ t, 0 ≤ t → fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt lam (-(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t)

/-- `−v²` has derivative `−2v`. -/
theorem infHorizon_hasDerivAt_neg_sq (v : ℝ) : HasDerivAt (fun v : ℝ => -v ^ 2) (-(2 * v)) v := by
  convert (hasDerivAt_pow 2 v).fun_neg using 1
  ring

/-- Acemoglu, Theorem 7.9, MS p. 276: false as printed (the abnormal case). For `f = y`,
`g = −y²`, `x(0) = 0`, `lim x ≥ 0`, the only admissible control is `0`, which is optimal, but
`H_y = 1 − 2λ·0 = 1 ≠ 0` for every costate. -/
theorem theorem_7_9_printed_false : ¬ printedTheorem_7_9 := by
  intro h
  obtain ⟨lam, -, h734, -⟩ := h (fun _ _ v => v) (fun _ _ v => -v ^ 2) (fun _ _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ v => -(2 * v)) 0 0 (fun _ => 0) (fun _ => 0)
    (by fun_prop) (by fun_prop) (fun _ z _ => hasDerivAt_const z _)
    (fun _ _ v => hasDerivAt_id' v) (fun _ z _ => hasDerivAt_const z _)
    (fun _ _ v => infHorizon_hasDerivAt_neg_sq v)
    (by simpa using infHorizon_abnormal_optimal (w := fun _ => 1) continuous_const)
    continuous_const
  have := h734 0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.9 corrected (Halkin 1974): the maximum principle with a multiplier
`λ₀ ≥ 0` on the payoff, `(λ₀, λ(t₀)) ≠ 0`, the maximum condition, `λ₀f_y + λg_y = 0` and
`λ̇ = −(λ₀f_x + λg_x)` along `(x̂, ŷ)`. The general theorem (every optimal pair with continuous
control satisfies it) is deferred (decision 6). -/
def InfHorizonMaxPrincipleMult (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (t0 : ℝ) (xh yh : ℝ → ℝ) :
    Prop :=
  ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam t0 ≠ 0) ∧
    (∀ t, t0 ≤ t → ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
      lam0 * f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) ∧
    (∀ t, t0 ≤ t → lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
    (∀ t, t0 ≤ t →
      HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t)

/-- Theorem 7.9 corrected, abnormal instance: the counterexample satisfies the multiplier form
with `λ₀ = 0`, `λ = 1`. -/
theorem theorem_7_9_abnormal_instance :
    InfHorizonMaxPrincipleMult (fun _ _ v => v) (fun _ _ v => -v ^ 2) (fun _ _ _ => 0)
      (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ v => -(2 * v)) 0 (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun _ => 1, le_rfl, Or.inr one_ne_zero, fun _ _ v => by nlinarith [sq_nonneg v],
    fun _ _ => by norm_num, fun t _ => by simpa using hasDerivAt_const t (1 : ℝ)⟩

/-- In the abnormal counterexample every multiplier pair has `λ₀ = 0`. -/
theorem theorem_7_9_abnormal_lam0_zero {lam0 : ℝ} {lam : ℝ → ℝ}
    (h734 : ∀ t, 0 ≤ t → lam0 * (1 : ℝ) + lam t * (-(2 * 0)) = 0) : lam0 = 0 := by
  have := h734 0 le_rfl
  linarith

/-- Theorem 7.9 corrected, normal instance: `f = −y²`, `g = y`, `x₀ = 0`, `lim x ≥ 0`, with
`(x̂, ŷ) = (0, 0)` optimal, `λ₀ = 1`, `λ = 0`. -/
theorem theorem_7_9_normal_instance :
    InfHorizonOptimal (fun _ _ v => -v ^ 2) (fun _ _ v => v) 0 0 0 (fun _ => 0) (fun _ => 0) ∧
    InfHorizonMaxPrincipleMult (fun _ _ v => -v ^ 2) (fun _ _ v => v) (fun _ _ _ => 0)
      (fun _ _ v => -(2 * v)) (fun _ _ _ => 0) (fun _ _ _ => 1) 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)) (by fun_prop) (by fun_prop)
      (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, by simp⟩, fun x y hc => ?_⟩,
    ⟨1, fun _ => 0, zero_le_one, Or.inl one_ne_zero, fun _ _ v => by nlinarith [sq_nonneg v],
      fun _ _ => by norm_num, fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)⟩⟩
  have h0 : infHorizonPayoff (fun _ _ v => -v ^ 2) 0 (fun _ => (0 : ℝ)) (fun _ => 0) = 0 :=
    infHorizonPayoff_eq_of_tendsto (by simp)
  rw [h0]
  refine le_of_tendsto hc.tendsto_payoff ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have := infHorizon_integral_nonpos (δ := fun t => -y t ^ 2) hT countable_empty
    fun t _ _ => by nlinarith [sq_nonneg (y t)]
  exact this

/-- The flow of the Theorem 7.13 counterexample: `a(t) = sin(eᵗ)e⁻ᵗ − cos(eᵗ)`. -/
noncomputable def infHorizonSpike (t : ℝ) : ℝ :=
  Real.sin (Real.exp t) * Real.exp (-t) - Real.cos (Real.exp t)

/-- `b(t) = sin(eᵗ)e⁻ᵗ` has derivative `−a(t)`. -/
theorem infHorizonSpike_antideriv (t : ℝ) :
    HasDerivAt (fun s => Real.sin (Real.exp s) * Real.exp (-s)) (-infHorizonSpike t) t := by
  have h1 := ((Real.hasDerivAt_exp t).sin).mul ((hasDerivAt_neg t).exp)
  convert h1 using 1
  simp only [infHorizonSpike]
  have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -(Real.cos (Real.exp t)) * this

/-- `∫_s^T a = b(s) − b(T)`. -/
theorem infHorizonSpike_integral (s T : ℝ) :
    ∫ t in s..T, infHorizonSpike t =
      Real.sin (Real.exp s) * Real.exp (-s) - Real.sin (Real.exp T) * Real.exp (-T) := by
  have hc : Continuous infHorizonSpike := by unfold infHorizonSpike; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => infHorizonSpike_antideriv t)
    (hc.neg.intervalIntegrable s T)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- `b(T) = sin(e^T)e^{−T} → 0`. -/
theorem infHorizonSpike_tail_tendsto :
    Tendsto (fun T => Real.sin (Real.exp T) * Real.exp (-T)) atTop (𝓝 0) := by
  have he : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  refine squeeze_zero_norm (fun T => ?_) he
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)

/-- `a(t)` does not tend to `0`: it equals `−1` at `t = log(2πn)`. -/
theorem infHorizonSpike_not_tendsto : ¬ Tendsto infHorizonSpike atTop (𝓝 0) := by
  intro h
  obtain ⟨T, -, hT⟩ := (atTop_basis.tendsto_iff Metric.nhds_basis_ball).1 h (1 / 2)
    (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp T)
  have hpi := Real.pi_gt_three
  have hpos : 0 < 2 * Real.pi * n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (Real.exp_pos T).le hn
    positivity
  have hge : T ≤ Real.log (2 * Real.pi * n) := by
    rw [Real.le_log_iff_exp_le hpos]
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith
    nlinarith [Real.exp_pos T]
  have := hT _ hge
  rw [Metric.mem_ball, dist_zero_right, infHorizonSpike, Real.exp_log hpos] at this
  have hs : Real.sin (2 * Real.pi * n) = 0 := by
    have := Real.sin_nat_mul_pi (2 * n)
    rw [← this]
    push_cast
    ring_nf
  have hc : Real.cos (2 * Real.pi * n) = 1 := by
    rw [← Real.cos_nat_mul_two_pi n]
    ring_nf
  rw [hs, hc] at this
  norm_num at this

/-- Acemoglu, Theorem 7.13 as printed, MS p. 284: under the hypotheses of Theorem 7.9 and the
existence of `lim V(t, x̂(t))`, there is a costate with (7.34)–(7.35) and `lim H = 0` (7.45). -/
def printedTheorem_7_13 : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
    (∀ t z v, HasDerivAt (fun z => f t z v) (fx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => f t z v) (fy t z v) v) →
    (∀ t z v, HasDerivAt (fun z => g t z v) (gx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => g t z v) (gy t z v) v) →
    InfHorizonOptimal f g 0 x0 x1 xh yh → Continuous yh →
    (∃ l, Tendsto (fun t => infHorizonValue f g x1 t (xh t)) atTop (𝓝 l)) →
    ∃ lam : ℝ → ℝ,
      (∀ t, 0 ≤ t → fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt lam (-(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      Tendsto (fun t => f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) atTop (𝓝 0)

/-- The Theorem 7.13 counterexample: `(0, 0)` is optimal for `f = a(t) − y²`, `g = y`,
`x(0) = 0`, `lim x ≥ 0`. -/
theorem theorem_7_13_counterexample_optimal :
    InfHorizonOptimal (fun t _ v => infHorizonSpike t - v ^ 2) (fun _ _ v => v) 0 0 0
      (fun _ => 0) (fun _ => 0) := by
  have hc : Continuous infHorizonSpike := by unfold infHorizonSpike; fun_prop
  have hlimA : Tendsto (fun T => ∫ t in (0 : ℝ)..T, infHorizonSpike t) atTop
      (𝓝 (Real.sin 1)) := by
    simp_rw [infHorizonSpike_integral]
    simpa using infHorizonSpike_tail_tendsto.const_sub (Real.sin (Real.exp 0) * Real.exp (-0))
  have hadm : InfHorizonAdmissible (fun t _ v => infHorizonSpike t - v ^ 2) (fun _ _ v => v) 0 0 0
      (fun _ => 0) (fun _ => 0) :=
    InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)) (by simpa using hc)
      continuous_const (fun ε hε => Eventually.of_forall fun _ => by linarith)
      ⟨_, by simpa using hlimA⟩
  refine ⟨hadm, fun x y hxy => ?_⟩
  rw [infHorizonPayoff_eq_of_tendsto (f := fun t _ v => infHorizonSpike t - v ^ 2)
    (x := fun _ => 0) (y := fun _ => 0) (by simpa using hlimA)]
  refine le_of_tendsto_of_tendsto hxy.tendsto_payoff hlimA ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hi := hxy.intf T
  have hsq : IntervalIntegrable (fun t => y t ^ 2) volume 0 T := by
    have := (hc.intervalIntegrable 0 T).sub hi
    simpa using this
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 T) hsq]
  have : 0 ≤ ∫ t in (0 : ℝ)..T, y t ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg (y t)
  linarith

/-- Acemoglu, Theorem 7.13, MS p. 284: false as printed. In the counterexample `λ` is forced to
be `0` by (7.34), and `H(t) = a(t)` does not tend to `0`, although `lim V(t, x̂(t))` exists. -/
theorem theorem_7_13_printed_false : ¬ printedTheorem_7_13 := by
  intro h
  have hopt := theorem_7_13_counterexample_optimal
  obtain ⟨lam, h734, -, hlim⟩ := h (fun t _ v => infHorizonSpike t - v ^ 2) (fun _ _ v => v)
    (fun _ _ _ => 0) (fun _ _ v => -(2 * v)) (fun _ _ _ => 0) (fun _ _ _ => 1) 0 0
    (fun _ => 0) (fun _ => 0) (by unfold infHorizonSpike; fun_prop) (by fun_prop)
    (fun _ z _ => hasDerivAt_const z _)
    (fun t _ v => by
      have := (infHorizon_hasDerivAt_neg_sq v).const_add (infHorizonSpike t)
      simp only [← sub_eq_add_neg] at this
      exact this)
    (fun _ z _ => hasDerivAt_const z _) (fun _ _ v => hasDerivAt_id' v) hopt continuous_const
    ⟨0, infHorizonValue_along_tendsto_zero hopt⟩
  have hlam : ∀ t, 0 ≤ t → lam t = 0 := fun t ht => by
    have := h734 t ht
    simpa using this
  apply infHorizonSpike_not_tendsto
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [hlam t ht]

/-- What the proof of Theorem 7.13 does show (MS pp. 284–285): where `V` is differentiable at
`(t, x̂(t))` (and the conditions of Theorem 7.10 hold), with `λ(t) = V_x` (7.44), the Hamiltonian
along the optimal path is `H(t) = −V_t(t, x̂(t))` (7.46). -/
theorem theorem_7_13_hamiltonian_eq {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 x y) {t : ℝ} (ht : t0 < t)
    (hx : HasDerivAt x (g t (x t) (y t)) t)
    (hfc : ContinuousAt (fun s => f s (x s) (y s)) t) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => infHorizonValue f g x1 p.1 p.2) L (t, x t)) :
    f t (x t) (y t) + L (0, 1) * g t (x t) (y t) = -L (1, 0) := by
  have := theorem_7_10 h ht hx hfc hV
  linarith

/-- Theorem 7.13 corrected: if the HJB conditions hold at all large dates, then `lim H = 0`
(7.45) holds exactly when `V_t(t, x̂(t)) → 0`; the existence of `lim V(t, x̂(t))` (which always
holds, `infHorizonValue_along_tendsto_zero`) is not enough (`theorem_7_13_printed_false`). -/
theorem theorem_7_13_iff {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 x y) {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hall : ∀ᶠ t in atTop, HasDerivAt x (g t (x t) (y t)) t ∧
      ContinuousAt (fun s => f s (x s) (y s)) t ∧
      HasFDerivAt (fun p : ℝ × ℝ => infHorizonValue f g x1 p.1 p.2) (L t) (t, x t)) :
    Tendsto (fun t => f t (x t) (y t) + L t (0, 1) * g t (x t) (y t)) atTop (𝓝 0) ↔
      Tendsto (fun t => L t (1, 0)) atTop (𝓝 0) := by
  have hev : (fun t => f t (x t) (y t) + L t (0, 1) * g t (x t) (y t)) =ᶠ[atTop]
      fun t => -L t (1, 0) := by
    filter_upwards [hall, eventually_gt_atTop t0] with t ht ht0
    exact theorem_7_13_hamiltonian_eq h ht0 ht.1 ht.2.1 ht.2.2
  rw [tendsto_congr' hev]
  constructor
  · intro h1
    simpa using h1.neg
  · intro h1
    simpa using h1.neg

/-- Acemoglu, Exercise 7.20 (undiscounted optimal growth), MS p. 305, parts (1) and (3), and the
claims of Example 7.2 (MS pp. 283–284). The Hamiltonian is
`H = u(c) − u(c*) + λ(f(k) − c − δk)` with `c* = f(k*) − δk*`. Along any path with `c → c* > 0`,
`k → k* > 0`, `u'` continuous at `c*` with `u'(c*) > 0`, and the first-order condition
`λ = u'(c)`: `λ → u'(c*) > 0`, `λk → u'(c*)k* ≠ 0` (so the standard transversality condition
fails) and, if `u` and `f` are continuous at `c*` and `k*`, `H → 0`. -/
theorem exercise_7_20 {u u' F : ℝ → ℝ} {δ kstar : ℝ} {k c : ℝ → ℝ}
    (hk : Tendsto k atTop (𝓝 kstar)) (hkpos : 0 < kstar)
    (hc : Tendsto c atTop (𝓝 (F kstar - δ * kstar)))
    (hu' : ContinuousAt u' (F kstar - δ * kstar)) (hu'pos : 0 < u' (F kstar - δ * kstar))
    (hu : ContinuousAt u (F kstar - δ * kstar)) (hF : ContinuousAt F kstar) :
    Tendsto (fun t => u' (c t)) atTop (𝓝 (u' (F kstar - δ * kstar))) ∧
      0 < u' (F kstar - δ * kstar) ∧
      Tendsto (fun t => u' (c t) * k t) atTop (𝓝 (u' (F kstar - δ * kstar) * kstar)) ∧
      u' (F kstar - δ * kstar) * kstar ≠ 0 ∧
      Tendsto (fun t => u (c t) - u (F kstar - δ * kstar) +
        u' (c t) * (F (k t) - c t - δ * k t)) atTop (𝓝 0) := by
  have hl : Tendsto (fun t => u' (c t)) atTop (𝓝 (u' (F kstar - δ * kstar))) := hu'.tendsto.comp hc
  refine ⟨hl, hu'pos, hl.mul hk, (mul_pos hu'pos hkpos).ne', ?_⟩
  have h1 : Tendsto (fun t => u (c t) - u (F kstar - δ * kstar)) atTop (𝓝 0) := by
    simpa using (hu.tendsto.comp hc).sub_const (u (F kstar - δ * kstar))
  have h2 : Tendsto (fun t => F (k t) - c t - δ * k t) atTop
      (𝓝 (F kstar - (F kstar - δ * kstar) - δ * kstar)) :=
    ((hF.tendsto.comp hk).sub hc).sub (hk.const_mul δ)
  have h3 := h1.add (hl.mul h2)
  simpa using h3

/-- Acemoglu, Example 7.2, MS pp. 283–284: the golden-rule capital stock
`k* = (α/δ)^{1/(1−α)}` satisfies `αk*^{α−1} = δ` and strictly maximises steady-state consumption
`k^α − δk` over `k ≥ 0` (reusing
`RamseyCassKoopmans.golden_rule_strictly_maximizes_consumption`). -/
theorem example_7_2_golden_rule {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {k : ℝ}
    (hk : 0 ≤ k) (hne : k ≠ (α / δ) ^ (1 / (1 - α))) :
    α * ((α / δ) ^ (1 / (1 - α))) ^ (α - 1) = δ ∧
      k ^ α - δ * k < ((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)) := by
  set ks := (α / δ) ^ (1 / (1 - α)) with hks
  have had : 0 < α / δ := div_pos hα0 hδ
  have hkspos : 0 < ks := Real.rpow_pos_of_pos had _
  have hpow : ks ^ (α - 1) = δ / α := by
    rw [hks, ← Real.rpow_mul had.le]
    have h1a : 1 - α ≠ 0 := by linarith
    have : 1 / (1 - α) * (α - 1) = -1 := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff h1a]
      ring
    rw [this, Real.rpow_neg_one, inv_div]
  have hfoc : α * ks ^ (α - 1) = δ := by
    rw [hpow]
    field_simp
  refine ⟨hfoc, ?_⟩
  have hd : HasDerivAt (fun x => x ^ α) (α * ks ^ (α - 1)) ks :=
    Real.hasDerivAt_rpow_const (Or.inl hkspos.ne')
  have := RamseyCassKoopmans.golden_rule_strictly_maximizes_consumption (fun x => x ^ α) ks k δ
    (Real.strictConcaveOn_rpow hα0 hα1) hkspos hk hne hd.differentiableAt
    (by rw [hd.deriv, hfoc])
  simpa [mul_comm] using this

/-- Acemoglu, Example 7.2, MS p. 284: with `u = log`, `λ = 1/c`, along any path with `c → c*`
and `k → k*`: `lim λ = 1/c* > 0` (so (7.38) fails) and `lim H = 0` (7.39). -/
theorem example_7_2 {α δ : ℝ} (hα0 : 0 < α) (hδ : 0 < δ) {k c : ℝ → ℝ}
    (hcs : 0 < ((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)))
    (hk : Tendsto k atTop (𝓝 ((α / δ) ^ (1 / (1 - α)))))
    (hc : Tendsto c atTop
      (𝓝 (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α))))) :
    Tendsto (fun t => (c t)⁻¹) atTop
        (𝓝 (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)))⁻¹) ∧
      0 < (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)))⁻¹ ∧
      Tendsto (fun t => Real.log (c t) -
        Real.log (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α))) +
        (c t)⁻¹ * (k t ^ α - c t - δ * k t)) atTop (𝓝 0) := by
  have hkspos : 0 < (α / δ) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (div_pos hα0 hδ) _
  have := exercise_7_20 (u := Real.log) (u' := fun c => c⁻¹) (F := fun x => x ^ α) (δ := δ) hk
    hkspos hc (continuousAt_inv₀ hcs.ne') (inv_pos.2 hcs) (Real.continuousAt_log hcs.ne')
    (Real.continuousAt_rpow_const _ _ (Or.inl hkspos.ne'))
  exact ⟨this.1, this.2.1, this.2.2.2.2⟩

end InfHorizonNecessity

end Acemoglu.OptimalControl
