/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.QualityLadderStatic
import AKMMGrowth.ISTCBGP
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.StrongLaw

/-! # The value of a monopolist under creative destruction, and aggregate quality

Acemoglu, §14.1.2–14.1.3 (MS pp. 510–512): the HJB equation (14.12) with replacement hazard
`z`, the free-entry consequences (14.16)–(14.18), the Euler equation (14.19), and the law of
motion of average quality (14.20).

**Values with a hazard.** The value of the leader of a line is the present value of its profit
flow discounted at `r + z`: `V(t) = ∫_t^∞ e^{−∫_t^s (r+z)} π(s) ds` (`qualityLadder_pv`), the
expected value when the probability of not yet being replaced is `e^{−∫_t^s z}`
(`qualityLadder_survival`, `qualityLadder_hazard_discount`). For continuous, time-varying `r` and
`z` this value solves (14.12) `rV − V̇ = π − zV` (`equation_14_12`), is nonnegative
(`qualityLadder_value_nonneg`), and conversely every solution of (14.12) with no bubble is the
present value (`qualityLadder_pv_of_hjb`); the proofs use the integrating factor
`e^{−∫_0 (r+z)}`.

**Free entry.** Binding free entry gives `V = q/(λη)` (14.16) and then, by (14.12), `r + z = ληβL`
on every line, so the replacement rate is common to all lines (`equation_14_16`,
`qualityLadder_common_rate`). With constant rates, the no-bubble value is (14.17)
`V = βqL/(r* + z*)` (AKMM `quality_value`), and together they give (14.18) (`equation_14_17`,
`equation_14_18`). The Euler equation on a balanced path gives (14.19) (`equation_14_19`).

**Aggregate quality (programme decision 6).** The book's "`Q` is nonstochastic" is an exact law
of large numbers over a continuum of independently innovating lines, which is not available in
Mathlib. We formalise `Q` as the *expected* quality of one line: if the number of innovations by
`t` is Poisson with mean `∫_0^t z` (Mathlib's `poissonMeasure`), then
`E[q(t)] = q(0)e^{(λ−1)∫_0^t z}` (`qualityLadder_expected_quality`, via AKMM
`quality_single_ladder`), which solves `Q̇ = (λ−1)zQ`, and on a balanced path `g = (λ−1)z*`
(14.20) (`equation_14_20`). The exact-LLN claim for a continuum is the Prop
`qualityLadder_ExactLLN`, with a proved (deterministic) instance
(`qualityLadder_exactLLN_deterministic`); for countably many i.i.d. lines the strong law of large
numbers holds and the average quality converges almost surely to `q(0)e^{(λ−1)m}`
(`qualityLadder_lines_strong_law`, from Mathlib's `strong_law_ae`). The continuum version is
deferred.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory

section QualityLadderValue

/-- Acemoglu, (14.12), MS p. 510: the truncated present value
`∫_t^T exp(−∫_t^s d) π(s) ds` of a flow `π` at the effective discount rate `d`; for the leader
of a line, `d = r + z` (interest plus replacement hazard). -/
noncomputable def qualityLadder_pv (d prof : ℝ → ℝ) (t T : ℝ) : ℝ :=
  ∫ s in t..T, Real.exp (-∫ τ in t..s, d τ) * prof s

/-- The cumulative integral `D(u) = ∫_0^u d` has derivative `d u`. -/
theorem qualityLadder_cum_hasDerivAt {d : ℝ → ℝ} (hd : Continuous d) (u : ℝ) :
    HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, d τ) (d u) u :=
  (hd.integral_hasStrictDerivAt 0 u).hasDerivAt

/-- `∫_t^s d = D(s) − D(t)`. -/
theorem qualityLadder_integral_split {d : ℝ → ℝ} (hd : Continuous d) (t s : ℝ) :
    ∫ τ in t..s, d τ = (∫ τ in (0 : ℝ)..s, d τ) - ∫ τ in (0 : ℝ)..t, d τ :=
  (intervalIntegral.integral_interval_sub_left (hd.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)).symm

/-- The discounted integrand `e^{−D(s)}π(s)` is continuous. -/
theorem qualityLadder_disc_continuous {d prof : ℝ → ℝ} (hd : Continuous d)
    (hprof : Continuous prof) :
    Continuous fun s => Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s := by
  have hD : Continuous fun x => ∫ τ in (0 : ℝ)..x, d τ :=
    continuous_iff_continuousAt.mpr fun u => (qualityLadder_cum_hasDerivAt hd u).continuousAt
  exact (hD.neg.rexp).mul hprof

/-- The present value through the integrating factor:
`∫_t^T e^{−∫_t^s d}π = e^{D(t)}(F(T) − F(t))` with `F = ∫_0 e^{−D}π`. -/
theorem qualityLadder_pv_eq {d prof : ℝ → ℝ} (hd : Continuous d)
    (hprof : Continuous prof) (t T : ℝ) :
    qualityLadder_pv d prof t T = Real.exp (∫ τ in (0 : ℝ)..t, d τ) *
      ((∫ s in (0 : ℝ)..T, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s) -
        ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s) := by
  unfold qualityLadder_pv
  have hc := qualityLadder_disc_continuous hd hprof
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [qualityLadder_integral_split hd t s, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- If `V(t)` is the present value for every `t ≥ 0`, then
`V(t) = e^{D(t)}(V(0) − ∫_0^t e^{−D}π)` for `t ≥ 0`. -/
theorem qualityLadder_value_formula {d prof V : ℝ → ℝ} (hd : Continuous d) (hprof : Continuous prof)
    (hV : ∀ t, 0 ≤ t → Tendsto (qualityLadder_pv d prof t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    V t = Real.exp (∫ τ in (0 : ℝ)..t, d τ) *
      (V 0 - ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s) := by
  set F := fun u => ∫ s in (0 : ℝ)..u, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s
  have hF : Tendsto F atTop (𝓝 (V 0)) := by
    refine (hV 0 le_rfl).congr fun T => ?_
    rw [qualityLadder_pv_eq hd hprof]
    simp only [intervalIntegral.integral_same, Real.exp_zero, sub_zero, one_mul, F]
  have h1 : Tendsto (qualityLadder_pv d prof t) atTop
      (𝓝 (Real.exp (∫ τ in (0 : ℝ)..t, d τ) * (V 0 - F t))) := by
    refine ((hF.sub_const (F t)).const_mul (Real.exp (∫ τ in (0 : ℝ)..t, d τ))).congr
      fun T => ?_
    rw [qualityLadder_pv_eq hd hprof]
  exact tendsto_nhds_unique (hV t ht) h1

/-- Acemoglu, (14.12), MS p. 510, with time-varying continuous `r` and `z`: **the HJB equation
with creative destruction**. If `V(t)` is the present value of the continuous profit flow `π`
discounted at `r + z`, for every `t ≥ 0`, then `r(t)V(t) − V̇(t) = π(t) − z(t)V(t)` (the
derivative from the right at `t = 0`, two-sided for `t > 0`). -/
theorem equation_14_12 {r z prof V : ℝ → ℝ} (hr : Continuous r) (hz : Continuous z)
    (hprof : Continuous prof)
    (hV : ∀ t, 0 ≤ t → Tendsto (qualityLadder_pv (fun s => r s + z s) prof t) atTop (𝓝 (V t)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt V ((r t + z t) * V t - prof t) (Ici t) t ∧
      (0 < t → HasDerivAt V ((r t + z t) * V t - prof t) t) := by
  set d := fun s => r s + z s with hddef
  have hd : Continuous d := hr.add hz
  set D := fun x => ∫ τ in (0 : ℝ)..x, d τ
  set F := fun u => ∫ s in (0 : ℝ)..u, Real.exp (-D s) * prof s
  set W := fun u => Real.exp (D u) * (V 0 - F u)
  have hW : HasDerivAt W (d t * W t - prof t) t := by
    have hDd := qualityLadder_cum_hasDerivAt hd t
    have hFd : HasDerivAt F (Real.exp (-D t) * prof t) t :=
      ((qualityLadder_disc_continuous hd hprof).integral_hasStrictDerivAt 0 t).hasDerivAt
    have h := hDd.exp.mul (hFd.const_sub (V 0))
    convert h using 1
    simp only [W]
    rw [show Real.exp (D t) * -(Real.exp (-D t) * prof t) =
      -(Real.exp (D t) * Real.exp (-D t)) * prof t by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    ring
  have hVW : ∀ u, 0 ≤ u → V u = W u := fun u hu => qualityLadder_value_formula hd hprof hV hu
  refine ⟨?_, fun htp => ?_⟩
  · rw [hVW t ht]
    exact hW.hasDerivWithinAt.congr_of_mem (fun u hu => hVW u (ht.trans hu))
      (Set.mem_Ici.mpr le_rfl)
  · have hev : V =ᶠ[𝓝 t] W := by
      filter_upwards [lt_mem_nhds htp] with u hu using hVW u hu.le
    rw [hVW t ht]
    exact hW.congr_of_eventuallyEq hev

/-- Acemoglu, (14.12), MS p. 510, the same equation in the book's arrangement
`rV − V̇ = π − zV`. -/
theorem equation_14_12_book {r z prof V : ℝ → ℝ} {t Vdot : ℝ}
    (h : Vdot = (r t + z t) * V t - prof t) : r t * V t - Vdot = prof t - z t * V t := by
  rw [h]; ring

/-- With `π ≥ 0`, the present value is nonnegative. -/
theorem qualityLadder_value_nonneg {d prof V : ℝ → ℝ} (hprof0 : ∀ s, 0 ≤ prof s)
    (hV : ∀ t, 0 ≤ t → Tendsto (qualityLadder_pv d prof t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ V t := by
  refine ge_of_tendsto (hV t ht) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact intervalIntegral.integral_nonneg hT fun s _ => mul_nonneg (Real.exp_pos _).le (hprof0 s)

/-- Acemoglu, (14.12), MS p. 510: **the converse of the HJB equation**. If `V` solves
`V̇ = dV − π` on `[0, ∞)` and has no bubble, `exp(−∫_t^T d)V(T) → 0` for each `t ≥ 0`, then
`V(t)` is the present value of `π` discounted at `d`. -/
theorem qualityLadder_pv_of_hjb {d prof V : ℝ → ℝ} (hd : Continuous d) (hprof : Continuous prof)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (d t * V t - prof t) t)
    (hnb : ∀ t, 0 ≤ t → Tendsto (fun T => Real.exp (-∫ τ in t..T, d τ) * V T) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (qualityLadder_pv d prof t) atTop (𝓝 (V t)) := by
  have key : ∀ T, t ≤ T →
      qualityLadder_pv d prof t T = V t - Real.exp (-∫ τ in t..T, d τ) * V T := by
    intro T hT
    have hG : ∀ s ∈ uIcc t T, HasDerivAt (fun x => -(Real.exp (-∫ τ in t..x, d τ) * V x))
        (Real.exp (-∫ τ in t..s, d τ) * prof s) s := by
      intro s hs
      rw [uIcc_of_le hT] at hs
      have hI : HasDerivAt (fun x => ∫ τ in t..x, d τ) (d s) s :=
        (hd.integral_hasStrictDerivAt t s).hasDerivAt
      have h := (hI.neg.exp.mul (hV s (ht.trans hs.1))).neg
      convert h using 1
      simp only [Pi.neg_apply]
      ring
    have hcont : Continuous fun s => Real.exp (-∫ τ in t..s, d τ) * prof s := by
      have : Continuous fun x => ∫ τ in t..x, d τ :=
        continuous_iff_continuousAt.mpr fun u =>
          (hd.integral_hasStrictDerivAt t u).hasDerivAt.continuousAt
      exact this.neg.rexp.mul hprof
    unfold qualityLadder_pv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable _ _)]
    simp
    ring
  have h := (hnb t ht).const_sub (V t)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT using (key T hT).symm

/-- Acemoglu, MS p. 510: **survival**. The probability that the leader at `t` has not been
replaced by `s`, `S(s) = e^{−∫_t^s z}`, solves the hazard equation `Ṡ = −zS` with `S(t) = 1`. -/
theorem qualityLadder_survival {z : ℝ → ℝ} (hz : Continuous z) (t s : ℝ) :
    HasDerivAt (fun x => Real.exp (-∫ τ in t..x, z τ)) (-z s * Real.exp (-∫ τ in t..s, z τ)) s ∧
      Real.exp (-∫ τ in t..t, z τ) = 1 := by
  refine ⟨?_, by simp⟩
  have h := ((hz.integral_hasStrictDerivAt t s).hasDerivAt.neg).exp
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- Acemoglu, MS p. 510: **the hazard enters as a discount**. The expected discounted profit at
`s`, `e^{−∫_t^s r}·e^{−∫_t^s z}·π(s)` (interest discount times survival probability), equals the
integrand `e^{−∫_t^s (r+z)}π(s)` of `qualityLadder_pv`. -/
theorem qualityLadder_hazard_discount {r z : ℝ → ℝ} (hr : Continuous r) (hz : Continuous z)
    (prof t s : ℝ) :
    Real.exp (-∫ τ in t..s, r τ) * Real.exp (-∫ τ in t..s, z τ) * prof =
      Real.exp (-∫ τ in t..s, (r τ + z τ)) * prof := by
  rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _) (hz.intervalIntegrable _ _),
    ← Real.exp_add]
  ring_nf

/-- Acemoglu, (14.16), MS p. 512: **binding free entry fixes the value**. If
`ηV = λ⁻¹q` (14.13) with `η > 0`, then `V = q/(λη)`; it is constant while the incumbent's
quality `q` is unchanged, so `V̇ = 0`. -/
theorem equation_14_16 {η lam q V : ℝ} (hη : 0 < η) (hlam : 0 < lam) (h : η * V = lam⁻¹ * q) :
    V = q / (lam * η) := by
  field_simp
  field_simp at h
  linarith

/-- Acemoglu, MS p. 512: **a common replacement rate**. On a line of quality `q > 0` whose value
solves (14.12) with profit `βqL`, if free entry binds from `t` on, `V(s) = q/(λη)` for `s ≥ t`,
then `r(t) + z(t) = ληβL`: the replacement rate `z(t) = ληβL − r(t)` does not depend on the line
or its quality. -/
theorem qualityLadder_common_rate {η lam β L q t : ℝ} {r z V : ℝ → ℝ} (hη : 0 < η)
    (hlam : 0 < lam) (hq : 0 < q)
    (hV : HasDerivWithinAt V ((r t + z t) * V t - β * q * L) (Ici t) t)
    (hfe : ∀ s, t ≤ s → V s = q / (lam * η)) :
    r t + z t = lam * η * β * L := by
  have hc : HasDerivWithinAt V 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (q / (lam * η))).congr_of_mem
      (fun y hy => hfe y hy) (Set.mem_Ici.mpr le_rfl)
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ hV hc
  rw [hfe t le_rfl] at h
  field_simp at h
  have hq' : q ≠ 0 := hq.ne'
  have : q * (r t + z t) = q * (lam * η * β * L) := by linarith
  exact mul_left_cancel₀ hq' this

/-- Acemoglu, (14.17), MS p. 512: **the value on a balanced path**. With constant `r*` and `z*`
(`r* + z* > 0`), the solution of (14.12) with profit `βqL` and no bubble is
`V = βqL/(r* + z*)` (AKMM `quality_value`). -/
theorem equation_14_17 {rs zs β q L : ℝ} {V : ℝ → ℝ} (hrz : 0 < rs + zs)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((rs + zs) * V t - β * q * L) t)
    (hnb : Tendsto (fun T => Real.exp (-(rs + zs) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * q * L / (rs + zs) :=
  AKMM.Growth.quality_value hrz hV hnb

/-- Acemoglu, (14.18), MS p. 512: combining (14.16) and (14.17), `r* + z* = ληβL`. -/
theorem equation_14_18 {rs zs β q L η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hq : 0 < q)
    (hrz : 0 < rs + zs) (h : β * q * L / (rs + zs) = q / (lam * η)) :
    rs + zs = lam * η * β * L := by
  field_simp at h
  linarith

/-- Acemoglu, (14.14) and (14.19), MS pp. 511–512: **the Euler equation on a balanced path**. If
consumption `C(t) = C₀e^{gt}` (`C₀ > 0`) satisfies `Ċ = C(r − ρ)/θ` at some `t` with a constant
interest rate `r*`, then `r* = θg + ρ`. -/
theorem equation_14_19 {C0 g rs ρ θ t : ℝ} (hC0 : 0 < C0) (hθ : 0 < θ)
    (h : HasDerivAt (fun s => C0 * Real.exp (g * s))
      (C0 * Real.exp (g * t) * ((rs - ρ) / θ)) t) : rs = θ * g + ρ := by
  have h2 : HasDerivAt (fun s => C0 * Real.exp (g * s)) (C0 * Real.exp (g * t) * g) t := by
    have := (((hasDerivAt_id' t).const_mul g).exp).const_mul C0
    convert this using 1; ring
  have e := h.unique h2
  have hpos : 0 < C0 * Real.exp (g * t) := by positivity
  have : (rs - ρ) / θ = g := mul_left_cancel₀ hpos.ne' e
  field_simp at this
  linarith

/-- Acemoglu, MS p. 512: **expected quality of one line**. If the number of innovations on a line
is Poisson with mean `m ≥ 0` (Mathlib's `poissonMeasure`), the expected quality is
`E[q(0)λ^N] = q(0)e^{(λ−1)m}` (AKMM `quality_single_ladder`). -/
theorem qualityLadder_expected_quality (m : NNReal) (q0 lam : ℝ) :
    ∫ n, q0 * lam ^ n ∂(poissonMeasure m) = q0 * Real.exp ((lam - 1) * m) := by
  rw [integral_poissonMeasure]
  have h := (AKMM.Growth.quality_single_ladder (z := (m : ℝ)) (lam := lam) (q0 := q0)
    (t := 1)).1
  simp only [mul_one] at h
  rw [← h]
  simp only [smul_eq_mul]

/-- Acemoglu, (14.20), MS p. 512: **the law of motion of (expected) quality**. If innovations on
a line arrive with continuous intensity `z ≥ 0`, so that the number by `t ≥ 0` is Poisson with
mean `∫_0^t z`, then the expected quality is `Q(t) = Q(0)e^{(λ−1)∫_0^t z}`, which satisfies
`Q̇ = (λ−1)zQ`; with a constant rate `z*` it grows at `g* = (λ−1)z*`. -/
theorem equation_14_20 {z : ℝ → ℝ} (hz : Continuous z) (hz0 : ∀ s, 0 ≤ s → 0 ≤ z s)
    (Q0 lam : ℝ) :
    (∀ t, 0 ≤ t → ∫ n, Q0 * lam ^ n ∂(poissonMeasure (∫ s in (0 : ℝ)..t, z s).toNNReal) =
      Q0 * Real.exp ((lam - 1) * ∫ s in (0 : ℝ)..t, z s)) ∧
    (∀ t, HasDerivAt (fun u => Q0 * Real.exp ((lam - 1) * ∫ s in (0 : ℝ)..u, z s))
      ((lam - 1) * z t * (Q0 * Real.exp ((lam - 1) * ∫ s in (0 : ℝ)..t, z s))) t) ∧
    (∀ zs t : ℝ, Q0 * Real.exp ((lam - 1) * ∫ _ in (0 : ℝ)..t, zs) =
      Q0 * Real.exp ((lam - 1) * zs * t)) := by
  refine ⟨fun t ht => ?_, fun t => ?_, fun zs t => ?_⟩
  · rw [qualityLadder_expected_quality, Real.coe_toNNReal _
      (intervalIntegral.integral_nonneg ht fun s hs => hz0 s hs.1)]
  · have h := (((qualityLadder_cum_hasDerivAt hz t).const_mul (lam - 1)).exp).const_mul Q0
    convert h using 1
    ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf

/-- Acemoglu, MS p. 511, the claim "`Q` is nonstochastic" as a proposition: for a family of line
qualities `q(ν, ω)`, `ν ∈ [0, 1]`, on a probability space, average quality `∫_0^1 q(ν, ω)dν` equals
its expectation for almost every `ω` (an exact law of large numbers over the continuum of lines,
not available in Mathlib: deferred). -/
def qualityLadder_ExactLLN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ → Ω → ℝ) :
    Prop :=
  ∀ᵐ ω ∂P, ∫ ν in (0 : ℝ)..1, q ν ω = ∫ ν in (0 : ℝ)..1, ∫ ω', q ν ω' ∂P

/-- A proved instance of `qualityLadder_ExactLLN`: when line qualities are deterministic (for
example with no research, `z ≡ 0`, so `N ≡ 0`), average quality is nonstochastic. -/
theorem qualityLadder_exactLLN_deterministic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ℝ → ℝ) : qualityLadder_ExactLLN P (fun ν _ => f ν) := by
  refine Filter.Eventually.of_forall fun ω => ?_
  simp

/-- Acemoglu, MS p. 511, **countably many lines**: if lines `i = 0, 1, …` have pairwise
independent innovation counts `N_i`, each Poisson with mean `m`, and `λ > 0`, then the average
quality of the first `n` lines, `(1/n)∑_{i<n} q(0)λ^{N_i}`, converges almost surely to the
expected quality `q(0)e^{(λ−1)m}` (Mathlib's strong law `strong_law_ae`). -/
theorem qualityLadder_lines_strong_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (q0 : ℝ) (m : NNReal) (N : ℕ → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hlaw : ∀ i, P.map (N i) = poissonMeasure m)
    (hind : Pairwise fun i j => IndepFun (N i) (N j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, q0 * lam ^ (N i ω))
      atTop (𝓝 (q0 * Real.exp ((lam - 1) * m))) := by
  set f : ℕ → ℝ := fun n => q0 * lam ^ n with hfdef
  have hf : Measurable f := measurable_of_countable f
  set X : ℕ → Ω → ℝ := fun i ω => f (N i ω) with hXdef
  have hfint : Integrable f (poissonMeasure m) := by
    rw [integrable_poissonMeasure_iff]
    have hs := (Real.summable_pow_div_factorial (lam * m)).mul_left (Real.exp (-m) * |q0|)
    refine hs.congr fun n => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hlam, mul_pow]
    ring
  have hint : Integrable (X 0) P := by
    have h := (integrable_map_measure (μ := P) (f := N 0) hf.aestronglyMeasurable
      (hN 0).aemeasurable).mp (by rw [hlaw 0]; exact hfint)
    exact h
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    (IdentDistrib.mk (hN i).aemeasurable (hN 0).aemeasurable (by rw [hlaw i, hlaw 0])).comp hf
  have hindX : Pairwise (Function.onFun (fun a b => IndepFun a b P) X) :=
    fun i j hij => (hind hij).comp hf hf
  have hlim := strong_law_ae X hint hindX hid
  have hE : ∫ ω, X 0 ω ∂P = q0 * Real.exp ((lam - 1) * m) := by
    have : ∫ ω, X 0 ω ∂P = ∫ n, f n ∂(P.map (N 0)) :=
      (integral_map (hN 0).aemeasurable hf.aestronglyMeasurable).symm
    rw [this, hlaw 0]
    exact qualityLadder_expected_quality m q0 lam
  rw [hE] at hlim
  filter_upwards [hlim] with ω hω
  simpa [smul_eq_mul, hXdef, hfdef] using hω

end QualityLadderValue

end Acemoglu.Schumpeterian
