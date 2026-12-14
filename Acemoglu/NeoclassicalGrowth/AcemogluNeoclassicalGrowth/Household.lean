/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMContinuousTime.Mangasarian
import AKMMContinuousTime.ContinuousBudget
import AKMMContinuousTime.MarketEquilibrium
import AcemogluOptimalControl.OptimalGrowth

/-! # The household of the neoclassical growth model (Acemoglu, §§8.1–8.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 8, §8.1 (MS pp. 309–313) and §8.2.2
(MS pp. 314–317). The household holds assets `a(t) ∈ ℝ` (no lower bound), faces a time-varying
interest rate `r(t)` and wage `w(t)`, and population grows at rate `n`.

* Assumption 3 as printed ("concave") does not keep `ε_u` away from zero:
  `assumption_3_printed`, refuted by `assumption_3_printed_false` (`u = log c + 1/c − 1/(6c²)`,
  with `u''(1) = 0`; helpers `household_flatU`, `household_flatU'`, `household_flatU''`,
  `household_flatU_derivs`, `household_flatU'_pos`). Assumption 4′ (`ρ > n`) is exactly what
  makes (8.3) finite along constant consumption (`assumption_4'`).
* Discounting: `household_discount n r t = exp(−∫_0^t (r − n))`; (8.17)–(8.18) the average
  interest rate `r̄(t)` (`equation_8_17`, `equation_8_18`).
* Budget: the aggregate flow budget `Ȧ = rA + wL − cL` is (8.7) per capita
  (`equation_8_7`); (8.9) implies (8.7) (`exercise_8_2`) and conversely (`equation_8_9`); the
  discounted per-capita budget (`household_budget_discounted`); the no-Ponzi-game condition
  (8.10) is the lifetime budget constraint, (8.11) its equality form (`equation_8_10_iff_lbc`).
* `HouseholdFeasible`, `HouseholdOptimal` (catching-up optimality against every plan from the
  same `a(0)` satisfying the flow budget and (8.10)).
* Hamiltonian: `household_hamiltonian`, its partial derivatives
  (`household_hamiltonian_hasDerivAt_c`, `household_hamiltonian_hasDerivAt_a`), concavity for
  `μ ≥ 0` (`household_hamiltonian_concave`); (8.12) and (8.13) (`equation_8_12`,
  `equation_8_13`).
* Euler equation (8.14) with general `ε_u` (`equation_8_14`, from AKMM `eq_9_26`), (8.15)
  `household_elasticity`, (8.16) the IES as a limit (`equation_8_16`); (8.20)
  (`equation_8_20`).
* TVC ⇔ strict no-Ponzi-game condition (8.11) and the market-value form
  (`household_tvc_iff_strict_npg`).
* The consumption path `c(t) = c(0) exp ∫(r − ρ)/ε_u` (`household_consumption_path`) and its
  CRRA form (`household_consumption_path_crra`).
* (8.19), corrected: `c(0) = [∫_0^∞ exp(((1−θ)/θ)∫_0^t r − (ρ/θ − n)t) dt]⁻¹ (a(0) + PV w)`
  (`equation_8_19`; constant `r`: `equation_8_19_constant_rate`); the printed integral (no
  inverse, opposite sign) diverges whenever the correct one converges
  (`equation_8_19_printed_false`).
* Sufficiency with assets on `ℝ`: `household_sufficiency` (from AKMM `mangasarian_catching_up`:
  the Hamiltonian conditions (8.12)–(8.13) and the TVC make the plan optimal against every plan
  satisfying (8.10)).
-/

namespace Acemoglu.NeoclassicalGrowth

open MeasureTheory Filter Topology Set

section Household

/-- Acemoglu, MS p. 312: the market discount factor `exp(−∫_0^t (r(s) − n) ds)` per capita. -/
noncomputable def household_discount (n : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, (r s - n))

/-- Acemoglu, (8.3), MS p. 310: the household objective truncated at `T`,
`∫_0^T e^{−(ρ−n)t} u(c(t)) dt`. -/
noncomputable def household_objective (ρ n : ℝ) (u c : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * u (c t)

/-- Acemoglu, Definition 8.2, MS p. 314: a plan `(a, c)` from `a(0) = a₀` that satisfies the flow
budget (8.7) `ȧ = (r − n)a + w − c` and the no-Ponzi-game condition (8.10)
`lim_{t→∞} a(t) exp(−∫_0^t (r − n)) ≥ 0` (in liminf form), with positive continuous
consumption. Assets may be negative. -/
structure HouseholdFeasible (n : ℝ) (r w : ℝ → ℝ) (a0 : ℝ) (a c : ℝ → ℝ) : Prop where
  init : a 0 = a0
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t
  npg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ household_discount n r T * a T

/-- Acemoglu, Definition 8.2, MS p. 314: the plan `(a, c)` maximises (8.3) subject to (8.7) and
(8.10), in the catching-up sense: against every feasible plan from the same `a(0)`, its
truncated objective is eventually within any `ε > 0` of the candidate's. -/
def HouseholdOptimal (ρ n : ℝ) (u r w : ℝ → ℝ) (a0 : ℝ) (a c : ℝ → ℝ) : Prop :=
  HouseholdFeasible n r w a0 a c ∧ ∀ a' c', HouseholdFeasible n r w a0 a' c' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- Catching-up optimality orders the objectives whenever both converge. -/
theorem HouseholdOptimal.le_of_tendsto {ρ n a0 : ℝ} {u r w a c a' c' : ℝ → ℝ}
    (h : HouseholdOptimal ρ n u r w a0 a c) (h' : HouseholdFeasible n r w a0 a' c') {J J' : ℝ}
    (hJ : Tendsto (household_objective ρ n u c) atTop (𝓝 J))
    (hJ' : Tendsto (household_objective ρ n u c') atTop (𝓝 J')) : J' ≤ J := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto_of_tendsto hJ' (hJ.add_const ε) (h.2 a' c' h' ε hε)

/-- The cumulative integral `∫_0^t b` of a continuous `b` has derivative `b t`. -/
theorem household_hasDerivAt_integral {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, b s) (b t) t :=
  (hb.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The discount factor has derivative `−(r(t) − n)` times itself. -/
theorem household_discount_hasDerivAt {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    HasDerivAt (household_discount n r) (-(r t - n) * household_discount n r t) t := by
  have h := (household_hasDerivAt_integral (b := fun s => r s - n)
    (hr.sub continuous_const) t).neg.exp
  unfold household_discount
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- The discount factor is positive. -/
theorem household_discount_pos (n : ℝ) (r : ℝ → ℝ) (t : ℝ) : 0 < household_discount n r t :=
  Real.exp_pos _

/-- The discount factor at `0` is `1`. -/
theorem household_discount_zero (n : ℝ) (r : ℝ → ℝ) : household_discount n r 0 = 1 := by
  simp [household_discount]

/-- The discount factor is continuous. -/
theorem household_discount_continuous {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) :
    Continuous (household_discount n r) :=
  continuous_iff_continuousAt.mpr fun t => (household_discount_hasDerivAt hr t).continuousAt

/-- Acemoglu, MS p. 316 (and Appendix B, (B.8)): a solution of the linear equation
`ẏ = b(t)y` on `[0, ∞)`, with `b` continuous, is `y(t) = y(0) exp(∫_0^t b)` for `t ≥ 0`. -/
theorem household_linear_ode {b y : ℝ → ℝ} (hb : Continuous b)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (b t * y t) t) {T : ℝ} (hT : 0 ≤ T) :
    y T = y 0 * Real.exp (∫ s in (0 : ℝ)..T, b s) := by
  have hg : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun x => y x * Real.exp (-∫ s in (0 : ℝ)..x, b s)) 0 t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    refine ((hy t ht.1).mul (household_hasDerivAt_integral hb t).neg.exp).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero, mul_one] at h
  have h2 : y T = y T * Real.exp (-∫ s in (0 : ℝ)..T, b s) *
      Real.exp (∫ s in (0 : ℝ)..T, b s) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h2]
  congr 1
  linarith

/-- Acemoglu, (8.17)–(8.18), MS p. 316: with the average interest rate
`r̄(t) = (1/t)∫_0^t r`, the discount factor is `exp(−(r̄(t) − n)t)` for `t > 0`. -/
theorem equation_8_17 {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) {t : ℝ} (ht : 0 < t) :
    household_discount n r t =
      Real.exp (-(((1 / t) * ∫ s in (0 : ℝ)..t, r s) - n) * t) := by
  unfold household_discount
  congr 1
  rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- Acemoglu, (8.18), MS p. 316: the transversality condition written with the average interest
rate, `lim exp(−(r̄(t) − n)t) a(t) = 0`, is (8.11). -/
theorem equation_8_18 {n : ℝ} {r a : ℝ → ℝ} (hr : Continuous r) :
    Tendsto (fun t => Real.exp (-(((1 / t) * ∫ s in (0 : ℝ)..t, r s) - n) * t) * a t) atTop
        (𝓝 0) ↔
      Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 0) := by
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [equation_8_17 hr ht]

/-- Acemoglu, (8.7), MS p. 311: with population `L(t) = e^{nt}` (8.2) and total assets
`A = La`, the aggregate flow budget `Ȧ = rA + wL − cL` holds at `t` if and only if the
per-capita budget (8.7) `ȧ = (r − n)a + w − c` does. -/
theorem equation_8_7 {n : ℝ} {r w c a : ℝ → ℝ} (t : ℝ) :
    HasDerivAt (fun s => Real.exp (n * s) * a s)
        (r t * (Real.exp (n * t) * a t) + w t * Real.exp (n * t) - c t * Real.exp (n * t)) t ↔
      HasDerivAt a ((r t - n) * a t + w t - c t) t := by
  have hL : ∀ m : ℝ, HasDerivAt (fun s => Real.exp (m * s)) (m * Real.exp (m * t)) t := by
    intro m
    have := ((hasDerivAt_id t).const_mul m).exp
    simpa [mul_comm] using this
  constructor
  · intro hA
    have h : HasDerivAt (fun s => Real.exp (-n * s) * (Real.exp (n * s) * a s))
        (-n * Real.exp (-n * t) * (Real.exp (n * t) * a t) + Real.exp (-n * t) *
          (r t * (Real.exp (n * t) * a t) + w t * Real.exp (n * t) - c t * Real.exp (n * t))) t :=
      (hL (-n)).mul hA
    have hev : (fun s => Real.exp (-n * s) * (Real.exp (n * s) * a s)) = a := by
      funext s
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [hev] at h
    convert h using 1
    have e : Real.exp (-n * t) * Real.exp (n * t) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (n * a t - r t * a t - w t + c t) * e
  · intro ha
    convert (hL n).mul ha using 1
    ring

/-- The identity `exp(∫_t^T r) = exp(R(T)) exp(−R(t))`, `R(x) = ∫_0^x r`. -/
theorem household_exp_integral_split {r : ℝ → ℝ} (hr : Continuous r) (t T : ℝ) :
    Real.exp (∫ s in t..T, r s) =
      Real.exp (∫ s in (0 : ℝ)..T, r s) * Real.exp (-∫ s in (0 : ℝ)..t, r s) := by
  rw [← Real.exp_add, ← intervalIntegral.integral_interval_sub_left
    (hr.intervalIntegrable 0 T) (hr.intervalIntegrable 0 t)]
  ring_nf

/-- Acemoglu, Exercise 8.2 (MS p. 338), "derive (8.7) from (8.9)": if the lifetime budget (8.9)
`∫_0^T cL e^{∫_t^T r} + A(T) = ∫_0^T wL e^{∫_t^T r} + A(0)e^{∫_0^T r}` holds for every `T ≥ 0`,
with `L(t) = e^{nt}`, `A = La` and `r, w, c` continuous, then differentiating in `T` gives the
per-capita flow budget (8.7) `ȧ = (r − n)a + w − c` at every `t > 0`. -/
theorem exercise_8_2 {n : ℝ} {r w c a : ℝ → ℝ} (hr : Continuous r) (hw : Continuous w)
    (hc : Continuous c)
    (h89 : ∀ T, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, c t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s)) +
          Real.exp (n * T) * a T =
        (∫ t in (0 : ℝ)..T, w t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s)) +
          Real.exp (n * 0) * a 0 * Real.exp (∫ s in (0 : ℝ)..T, r s))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt a ((r t - n) * a t + w t - c t) t := by
  set R : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, r s with hR
  set g : ℝ → ℝ := fun x => (w x - c x) * Real.exp (n * x) * Real.exp (-R x) with hg
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun x =>
    (household_hasDerivAt_integral hr x).continuousAt
  have hgc : Continuous g := by
    simp only [hg]
    exact ((hw.sub hc).mul (by fun_prop)).mul (hRc.neg.rexp)
  have hform : ∀ T, 0 ≤ T → Real.exp (n * T) * a T =
      Real.exp (R T) * (a 0 + ∫ x in (0 : ℝ)..T, g x) := by
    intro T hT
    have h := h89 T hT
    have hs : ∀ (v : ℝ → ℝ), Continuous v →
        ∫ x in (0 : ℝ)..T, v x * Real.exp (n * x) * Real.exp (∫ s in x..T, r s) =
          Real.exp (R T) * ∫ x in (0 : ℝ)..T, v x * Real.exp (n * x) * Real.exp (-R x) := by
      intro v _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hR]
      rw [household_exp_integral_split hr x T]
      ring
    rw [hs c hc, hs w hw] at h
    have hsub : ∫ x in (0 : ℝ)..T, g x =
        (∫ x in (0 : ℝ)..T, w x * Real.exp (n * x) * Real.exp (-R x)) -
          ∫ x in (0 : ℝ)..T, c x * Real.exp (n * x) * Real.exp (-R x) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [hg]
        ring
      · exact ((hw.mul (by fun_prop)).mul hRc.neg.rexp).intervalIntegrable _ _
      · exact ((hc.mul (by fun_prop)).mul hRc.neg.rexp).intervalIntegrable _ _
    rw [hsub]
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    simp only [hR] at h ⊢
    linarith
  have hD : HasDerivAt (fun T => Real.exp (R T) * (a 0 + ∫ x in (0 : ℝ)..T, g x))
      (r t * (Real.exp (R t) * (a 0 + ∫ x in (0 : ℝ)..t, g x)) +
        Real.exp (R t) * g t) t := by
    have h1 := (household_hasDerivAt_integral hr t).exp
    have h2 := (household_hasDerivAt_integral hgc t).const_add (a 0)
    convert h1.mul h2 using 1
    ring
  have hev : (fun s => Real.exp (n * s) * a s) =ᶠ[𝓝 t]
      fun T => Real.exp (R T) * (a 0 + ∫ x in (0 : ℝ)..T, g x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hform s (le_of_lt hs)
  have hA := hD.congr_of_eventuallyEq hev
  refine (equation_8_7 t).1 ?_
  convert hA using 1
  rw [← hform t ht.le]
  simp only [hg]
  have e : Real.exp (R t) * Real.exp (-R t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(w t - c t) * Real.exp (n * t)) * e

/-- Acemoglu, (8.9), MS p. 311, the converse of Exercise 8.2: if the per-capita flow budget
(8.7) holds on `[0, ∞)` (with `r, w, c` continuous), the lifetime budget (8.9) holds for every
`T ≥ 0` (from AKMM `appendix_9A3_continuous_budget_forward`). -/
theorem equation_8_9 {n : ℝ} {r w c a : ℝ → ℝ} (hr : Continuous r) (hw : Continuous w)
    (hc : Continuous c) (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, c t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s)) +
        Real.exp (n * T) * a T =
      (∫ t in (0 : ℝ)..T, w t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s)) +
        Real.exp (n * 0) * a 0 * Real.exp (∫ s in (0 : ℝ)..T, r s) := by
  have hA : ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.exp (n * s) * a s)
      ((fun s => w s * Real.exp (n * s)) t + r t * (Real.exp (n * t) * a t) -
        (fun s => c s * Real.exp (n * s)) t) t := fun t ht => by
    have := (equation_8_7 (r := r) (w := w) (c := c) t).2 (ha t ht)
    convert this using 1
    ring
  have h := AKMM.ContinuousTime.appendix_9A3_continuous_budget_forward
    (w := fun s => w s * Real.exp (n * s)) (c := fun s => c s * Real.exp (n * s)) hr
    (hw.mul (by fun_prop)) (hc.mul (by fun_prop)) hA hT
  have hcont : ∀ v : ℝ → ℝ, Continuous v →
      IntervalIntegrable (fun t => v t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s))
        volume 0 T := by
    intro v hv
    have hR : Continuous fun t => ∫ s in t..T, r s := by
      have : (fun t => ∫ s in t..T, r s) =
          fun t => (∫ s in (0 : ℝ)..T, r s) - ∫ s in (0 : ℝ)..t, r s := by
        funext t
        rw [intervalIntegral.integral_interval_sub_left (hr.intervalIntegrable 0 T)
          (hr.intervalIntegrable 0 t)]
      rw [this]
      exact continuous_const.sub (continuous_iff_continuousAt.mpr fun x =>
        (household_hasDerivAt_integral hr x).continuousAt)
    exact ((hv.mul (by fun_prop)).mul hR.rexp).intervalIntegrable _ _
  have hsplit : ∫ t in (0 : ℝ)..T, Real.exp (∫ s in t..T, r s) *
      (w t * Real.exp (n * t) - c t * Real.exp (n * t)) =
      (∫ t in (0 : ℝ)..T, w t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s)) -
        ∫ t in (0 : ℝ)..T, c t * Real.exp (n * t) * Real.exp (∫ s in t..T, r s) := by
    rw [← intervalIntegral.integral_sub (hcont w hw) (hcont c hc)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hsplit] at h
  simp only [mul_zero, Real.exp_zero, one_mul] at h ⊢
  linarith

/-- Acemoglu, MS p. 313 (the display after (8.11)): the per-capita budget in present value,
`e^{−∫_0^T (r−n)} a(T) = a(0) + ∫_0^T e^{−∫_0^t (r−n)} (w − c) dt` (from AKMM
`appendix_9A3_continuous_budget`). -/
theorem household_budget_discounted {n : ℝ} {r w c a : ℝ → ℝ} (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t) {T : ℝ} (hT : 0 ≤ T) :
    household_discount n r T * a T =
      a 0 + ∫ t in (0 : ℝ)..T, household_discount n r t * (w t - c t) := by
  have h := AKMM.ContinuousTime.appendix_9A3_continuous_budget (r := fun s => r s - n)
    (hr.sub continuous_const) hw hc (fun t ht => by convert ha t ht using 1; ring) hT
  exact h

/-- Acemoglu, (8.10)–(8.11), MS pp. 312–313: if the present values of wages and of consumption
converge, `e^{−∫_0^T (r−n)} a(T)` converges to `a(0) + PV(w) − PV(c)`; so the no-Ponzi-game
condition (8.10) (`lim ≥ 0`) is the lifetime budget constraint `PV(c) ≤ a(0) + PV(w)`, and
(8.11) (`lim = 0`) is the lifetime budget with equality (from AKMM
`appendix_9A3_continuous_npg_iff_lbc`). -/
theorem equation_8_10_iff_lbc {n : ℝ} {r w c a : ℝ → ℝ} (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t) {Iw Ic : ℝ}
    (hIw : Tendsto (fun T => ∫ t in (0 : ℝ)..T, household_discount n r t * w t) atTop (𝓝 Iw))
    (hIc : Tendsto (fun T => ∫ t in (0 : ℝ)..T, household_discount n r t * c t) atTop (𝓝 Ic)) :
    Tendsto (fun T => household_discount n r T * a T) atTop (𝓝 (a 0 + Iw - Ic)) ∧
      (0 ≤ a 0 + Iw - Ic ↔ Ic ≤ a 0 + Iw) ∧ (a 0 + Iw - Ic = 0 ↔ Ic = a 0 + Iw) :=
  AKMM.ContinuousTime.appendix_9A3_continuous_npg_iff_lbc (r := fun s => r s - n)
    (hr.sub continuous_const) hw hc (fun t ht => by convert ha t ht using 1; ring) hIw hIc

/-- Acemoglu, MS p. 314: the household's current-value Hamiltonian
`Ĥ(a, c, μ) = u(c) + μ(w + (r − n)a − c)` at given prices `r, w`. -/
noncomputable def household_hamiltonian (u : ℝ → ℝ) (n r w a c μ : ℝ) : ℝ :=
  u c + μ * (w + (r - n) * a - c)

/-- Acemoglu, MS p. 314: `Ĥ_c = u'(c) − μ`. -/
theorem household_hamiltonian_hasDerivAt_c {u : ℝ → ℝ} {u'c n r w a c μ : ℝ}
    (hu : HasDerivAt u u'c c) :
    HasDerivAt (fun c => household_hamiltonian u n r w a c μ) (u'c - μ) c := by
  have := hu.add (((hasDerivAt_id c).const_sub (w + (r - n) * a)).const_mul μ)
  refine this.congr_deriv ?_
  ring

/-- Acemoglu, MS p. 314: `Ĥ_a = μ(r − n)`. -/
theorem household_hamiltonian_hasDerivAt_a (u : ℝ → ℝ) (n r w a c μ : ℝ) :
    HasDerivAt (fun a => household_hamiltonian u n r w a c μ) (μ * (r - n)) a := by
  have := ((((hasDerivAt_id a).const_mul (r - n)).const_add w).sub_const c).const_mul μ
  refine (this.const_add (u c)).congr_deriv ?_
  simp

/-- Acemoglu, MS p. 314: for `μ ≥ 0` and `u` concave, `Ĥ` is jointly concave in `(a, c)` on
`ℝ × (0, ∞)` (assets unrestricted in sign). -/
theorem household_hamiltonian_concave {u : ℝ → ℝ} {n r w μ : ℝ} (hμ : 0 ≤ μ)
    (hu : ConcaveOn ℝ (Ioi 0) u) :
    ConcaveOn ℝ (univ ×ˢ Ioi 0) (fun p : ℝ × ℝ => household_hamiltonian u n r w p.1 p.2 μ) := by
  have hcv : Convex ℝ (univ ×ˢ Ioi (0 : ℝ)) :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_Ioi 0)
  have h1 : ConcaveOn ℝ (univ ×ˢ Ioi 0) (fun p : ℝ × ℝ => u p.2) :=
    (hu.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).subset (fun p hp => hp.2) hcv
  have h3 : ConcaveOn ℝ (univ ×ˢ Ioi 0) (fun p : ℝ × ℝ => w + ((r - n) * p.1 - p.2)) :=
    ((LinearMap.concaveOn (((r - n) • LinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ) -
      LinearMap.snd ℝ ℝ ℝ) hcv).add_const w).congr fun p _ => by simp [add_comm]
  have := h1.add (h3.smul hμ)
  refine this.congr fun p _ => ?_
  simp only [household_hamiltonian, Pi.add_apply, smul_eq_mul]
  ring

/-- Acemoglu, (8.12), MS p. 314: the costate condition `Ĥ_a = −μ̇ + (ρ − n)μ` is
`μ̇ = −(r − ρ)μ`, i.e. `μ̇/μ = −(r − ρ)` when `μ ≠ 0`. -/
theorem equation_8_12 {ρ n r μ μdot : ℝ} (hμ : μ ≠ 0) :
    (μ * (r - n) = -μdot + (ρ - n) * μ ↔ μdot = -(r - ρ) * μ) ∧
      (μdot = -(r - ρ) * μ ↔ μdot / μ = -(r - ρ)) := by
  refine ⟨⟨fun h => by linarith, fun h => by rw [h]; ring⟩, ?_⟩
  rw [div_eq_iff hμ]

/-- Acemoglu, (8.13), MS p. 314: `Ĥ_c = 0` is `u'(c) = μ`, and with `u' > 0` it gives
`μ > 0`. -/
theorem equation_8_13 {u'c μ : ℝ} (hfoc : u'c - μ = 0) (hu' : 0 < u'c) : u'c = μ ∧ 0 < μ :=
  ⟨by linarith, by linarith⟩

/-- Acemoglu, (8.15), MS p. 315: the elasticity of marginal utility
`ε_u(c) = −u''(c)c/u'(c)`. -/
noncomputable def household_elasticity (u'c u''c c : ℝ) : ℝ := -(u''c * c / u'c)

/-- Acemoglu, (8.14), MS p. 315: the consumer Euler equation with a general elasticity of
marginal utility. If `μ(s) = u'(c(s))` near `t` (8.13), `μ̇ = −(r − ρ)μ` (8.12), and
`u'' (c(t)) < 0` (strict concavity at `c(t)`, which Assumption 3's "concave" does not give), then
`ċ/c = (r − ρ)/ε_u(c)`. Proved from AKMM `eq_9_26`. -/
theorem equation_8_14 {ρ n r t cdot μdot u''c : ℝ} {c μ u' : ℝ → ℝ} (hc : HasDerivAt c cdot t)
    (hu' : HasDerivAt u' u''c (c t)) (hμ : μ =ᶠ[𝓝 t] fun s => u' (c s))
    (hμd : HasDerivAt μ μdot t) (h812 : μdot = -(r - ρ) * μ t) (hpos : 0 < u' (c t))
    (hc0 : 0 < c t) (hu'' : u''c < 0) :
    cdot / c t = (r - ρ) / household_elasticity (u' (c t)) u''c (c t) := by
  set lam : ℝ → ℝ := fun s => Real.exp (-(ρ - n) * s) * μ s with hlam
  have hE : HasDerivAt (fun s => Real.exp (-(ρ - n) * s))
      (Real.exp (-(ρ - n) * t) * (-(ρ - n))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(ρ - n))).exp
  have hlamd : HasDerivAt lam (Real.exp (-(ρ - n) * t) * (-(ρ - n)) * μ t +
      Real.exp (-(ρ - n) * t) * μdot) t := hE.mul hμd
  have hlamev : lam =ᶠ[𝓝 t] fun s => Real.exp (-(ρ - n) * s) * u' (c s) := by
    filter_upwards [hμ] with s hs
    simp only [hlam, hs]
  have h925 : (r - n) * lam t + (Real.exp (-(ρ - n) * t) * (-(ρ - n)) * μ t +
      Real.exp (-(ρ - n) * t) * μdot) = 0 := by
    simp only [hlam, h812]
    ring
  have h := (AKMM.ContinuousTime.eq_9_26 hc hu' hlamev hlamd h925 hpos.ne' hc0.ne').2.2.2
  have hε : 0 < household_elasticity (u' (c t)) u''c (c t) := by
    unfold household_elasticity
    have : u''c * c t / u' (c t) < 0 := div_neg_of_neg_of_pos (by nlinarith) hpos
    linarith
  unfold household_elasticity at hε ⊢
  rw [eq_div_iff hε.ne']
  linarith

/-- Acemoglu, (8.16), MS p. 315: the intertemporal elasticity of substitution between `c` and
`x`, `σ_u = −(log x − log c)/(log u'(x) − log u'(c))`, tends to `1/ε_u(c)` as `x → c`
(the book's `s ↓ t` along a path through `c`). -/
theorem equation_8_16 {u' : ℝ → ℝ} {c u''c : ℝ} (hc : 0 < c) (hu' : HasDerivAt u' u''c c)
    (hpos : 0 < u' c) (hu'' : u''c < 0) :
    Tendsto (fun x => -(Real.log x - Real.log c) / (Real.log (u' x) - Real.log (u' c)))
      (𝓝[≠] c) (𝓝 (1 / household_elasticity (u' c) u''c c)) := by
  have hlogu : HasDerivAt (fun x => Real.log (u' x)) (u''c / u' c) c :=
    hu'.log hpos.ne'
  have hlog : HasDerivAt Real.log c⁻¹ c := Real.hasDerivAt_log hc.ne'
  have s1 := hlog.tendsto_slope
  have s2 := hlogu.tendsto_slope
  have hne : u''c / u' c ≠ 0 := div_ne_zero hu''.ne hpos.ne'
  have hq := (s1.div s2 hne).neg
  have hval : -(c⁻¹ / (u''c / u' c)) = 1 / household_elasticity (u' c) u''c c := by
    unfold household_elasticity
    field_simp
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x - c ≠ 0 := sub_ne_zero.mpr hx
  simp only [Pi.div_apply, slope_def_field]
  rw [div_div_div_cancel_right₀ hx', neg_div]

/-- Acemoglu, (8.20), MS p. 317: in equilibrium `r(t) = f'(k(t)) − δ` (8.8), so (8.14) reads
`ċ/c = (f'(k) − δ − ρ)/ε_u(c)`. -/
theorem equation_8_20 {ρ n δ t cdot μdot u''c fk : ℝ} {c μ u' : ℝ → ℝ}
    (hc : HasDerivAt c cdot t) (hu' : HasDerivAt u' u''c (c t))
    (hμ : μ =ᶠ[𝓝 t] fun s => u' (c s)) (hμd : HasDerivAt μ μdot t)
    (h812 : μdot = -((fk - δ) - ρ) * μ t) (hpos : 0 < u' (c t)) (hc0 : 0 < c t)
    (hu'' : u''c < 0) :
    cdot / c t = (fk - δ - ρ) / household_elasticity (u' (c t)) u''c (c t) :=
  equation_8_14 (n := n) hc hu' hμ hμd h812 hpos hc0 hu''

/-- Acemoglu, MS p. 316: integrating (8.12) gives the current-value costate
`μ(t) = μ(0) exp(−∫_0^t (r − ρ))`, and the present-value costate
`e^{−(ρ−n)t}μ(t) = μ(0) exp(−∫_0^t (r − n))`. -/
theorem household_costate_formula {ρ n : ℝ} {r μ : ℝ → ℝ} (hr : Continuous r)
    (h812 : ∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t) {T : ℝ} (hT : 0 ≤ T) :
    μ T = μ 0 * Real.exp (-∫ s in (0 : ℝ)..T, (r s - ρ)) ∧
      Real.exp (-(ρ - n) * T) * μ T = μ 0 * household_discount n r T := by
  have h1 := household_linear_ode (b := fun s => -(r s - ρ)) (hr.sub continuous_const).neg
    h812 hT
  rw [intervalIntegral.integral_neg] at h1
  refine ⟨h1, ?_⟩
  rw [h1, household_discount, mul_comm, mul_assoc, ← Real.exp_add]
  congr 2
  rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (hr.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Acemoglu, MS p. 316: with `μ(0) = u'(c(0)) > 0` and (8.12), the transversality condition
`lim e^{−(ρ−n)t}μ(t)a(t) = 0` is equivalent to the strict no-Ponzi-game condition (8.11)
`lim a(t) exp(−∫_0^t (r − n)) = 0`; with `a = k` the latter is the market-value form. -/
theorem household_tvc_iff_strict_npg {ρ n : ℝ} {r μ a : ℝ → ℝ} (hr : Continuous r)
    (h812 : ∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t) (hμ0 : 0 < μ 0) :
    Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) atTop (𝓝 0) ↔
      Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 0) := by
  have hev : (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) =ᶠ[atTop]
      fun t => μ 0 * (household_discount n r t * a t) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(household_costate_formula (n := n) hr h812 ht).2]
    ring
  rw [tendsto_congr' hev]
  constructor
  · intro h
    have := h.const_mul (μ 0)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hμ0.ne'] using this
  · intro h
    simpa using h.const_mul (μ 0)

/-- Acemoglu, MS p. 316: the consumption function. If (8.14) `ċ = c (r − ρ)/ε_u(c)` holds on
`[0, ∞)` and `b(t) = (r(t) − ρ)/ε_u(c(t))` is continuous, then
`c(t) = c(0) exp(∫_0^t (r − ρ)/ε_u(c))`. -/
theorem household_consumption_path {ρ : ℝ} {r c ε : ℝ → ℝ}
    (hb : Continuous fun t => (r t - ρ) / ε t)
    (h814 : ∀ t, 0 ≤ t → HasDerivAt c (c t * ((r t - ρ) / ε t)) t) {T : ℝ} (hT : 0 ≤ T) :
    c T = c 0 * Real.exp (∫ s in (0 : ℝ)..T, (r s - ρ) / ε s) :=
  household_linear_ode hb (fun t ht => (h814 t ht).congr_deriv (mul_comm _ _)) hT

/-- Acemoglu, MS p. 317: with a constant elasticity `ε_u = θ` and continuous `r`, the consumption
function is `c(t) = c(0) exp((r̄(t) − ρ)t/θ)`, written `c(0) exp((∫_0^t r − ρt)/θ)`. -/
theorem household_consumption_path_crra {ρ θ : ℝ} {r c : ℝ → ℝ} (hr : Continuous r)
    (h814 : ∀ t, 0 ≤ t → HasDerivAt c (c t * ((r t - ρ) / θ)) t) {T : ℝ} (hT : 0 ≤ T) :
    c T = c 0 * Real.exp (((∫ s in (0 : ℝ)..T, r s) - ρ * T) / θ) := by
  rw [household_consumption_path (ε := fun _ => θ) ((hr.sub continuous_const).div_const θ)
    h814 hT]
  congr 2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hr.intervalIntegrable _ _)
    intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- (8.11) implies (8.10). -/
theorem household_npg_of_strict {n : ℝ} {r a : ℝ → ℝ}
    (h : Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ T in atTop, -η ≤ household_discount n r T * a T := by
  intro η hη
  filter_upwards [h.eventually (lt_mem_nhds (neg_lt_zero.mpr hη))] with T hT
  exact hT.le

/-- Acemoglu, §8.2.2, MS p. 314 ("Theorem 7.15 implies that these conditions are sufficient"),
for a household whose assets are unrestricted in sign. Let `u` be concave on `(0, ∞)` with
`u' > 0`, `r` continuous, and let the plan `(a, c)` from `a(0) = a₀` satisfy the flow budget
(8.7), with a current-value costate `μ` obeying (8.13) `μ = u'(c)`, (8.12) `μ̇ = −(r − ρ)μ` and
the transversality condition `lim e^{−(ρ−n)t}μ(t)a(t) = 0`. Then the plan satisfies (8.11) and
is optimal (catching-up) against every plan satisfying (8.7) and the no-Ponzi-game condition
(8.10). Proved from AKMM `mangasarian_catching_up`; the infinite-horizon Mangasarian theorems
of Chapter 7 (`theorem_7_11`, `theorem_7_15`) need a Hamiltonian concave on all of `ℝ²`, which
fails for utilities defined on `(0, ∞)` only. -/
theorem household_sufficiency {ρ n a0 : ℝ} {u u' r w a c μ : ℝ → ℝ} (hr : Continuous r)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (h0 : a 0 = a0) (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0))
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t)
    (h813 : ∀ t, 0 ≤ t → μ t = u' (c t))
    (h812 : ∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) atTop (𝓝 0)) :
    Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 0) ∧
      HouseholdOptimal ρ n u r w a0 a c := by
  have hμ0 : 0 < μ 0 := by rw [h813 0 le_rfl]; exact hu'pos _ (hc 0 le_rfl)
  have hstrict := (household_tvc_iff_strict_npg (n := n) hr h812 hμ0).1 htvc
  refine ⟨hstrict, ⟨h0, hc, hcc, ha, household_npg_of_strict hstrict⟩, ?_⟩
  intro a' c' hf ε hε
  set lam : ℝ → ℝ := fun s => Real.exp (-(ρ - n) * s) * μ s with hlam
  have hlamd : ∀ t, 0 ≤ t → HasDerivAt lam (-(lam t * (r t - n))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-(ρ - n) * s))
        (Real.exp (-(ρ - n) * t) * (-(ρ - n))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(ρ - n))).exp
    refine (hE.mul (h812 t ht)).congr_deriv ?_
    simp only [hlam]
    ring
  have hlamfoc : ∀ t, 0 ≤ t → lam t = Real.exp (-(ρ - n) * t) * u' (c t) := by
    intro t ht
    simp only [hlam, h813 t ht]
  have hlam0 : ∀ t, 0 ≤ t → 0 ≤ lam t := fun t ht => by
    rw [hlamfoc t ht]
    exact mul_nonneg (Real.exp_pos _).le (hu'pos _ (hc t ht)).le
  have hlamD : ∀ T, 0 ≤ T → lam T = μ 0 * household_discount n r T := fun T hT =>
    (household_costate_formula hr h812 hT).2
  have hterm : ∀ δ > 0, ∀ᶠ T in atTop, lam T * (a T - a' T) ≤ δ := by
    intro δ hδ
    set K := μ 0
    set η := δ / (2 * K)
    have hη : 0 < η := div_pos hδ (by positivity)
    filter_upwards [hf.npg η hη, htvc.eventually (gt_mem_nhds (half_pos hδ)),
      eventually_ge_atTop (0 : ℝ)] with T h1 h2 hT
    have e1 : lam T * a' T = K * (household_discount n r T * a' T) := by
      rw [hlamD T hT]; ring
    have e2 : K * η = δ / 2 := by
      simp only [η]
      field_simp
    have h3 : -(δ / 2) ≤ lam T * a' T := by
      rw [e1, ← e2]
      nlinarith
    have h4 : lam T * a T < δ / 2 := by simpa [hlam] using h2
    nlinarith
  have hmain := AKMM.ContinuousTime.mangasarian_catching_up (ρ := ρ - n) (u := u) (u' := u')
    (G := fun t x => (r t - n) * x + w t) (Gx := fun t _ => r t - n) (x := a) (c := c)
    (μ := lam) (x' := a') (c' := c') hconc hu hc hcc
    (fun t ht => by convert ha t ht using 1) hlamd hlamfoc hlam0 hf.cpos hf.ccont
    (fun t ht => by convert hf.budget t ht using 1) (by rw [hf.init, h0])
    (fun t _ => le_of_eq (by ring)) hterm
  exact hmain.1 ε hε

/-- `∫_0^T e^{λt} dt = (e^{λT} − 1)/λ` for `λ ≠ 0`. -/
theorem household_integral_exp {l : ℝ} (hl : l ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (l * t) = (Real.exp (l * T) - 1) / l := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t => Real.exp (l * t) / l) (Real.exp (l * x)) x :=
    fun x _ => by
      have := (((hasDerivAt_id x).const_mul l).exp).div_const l
      simp only [id, mul_one] at this
      convert this using 1
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => Real.exp (l * t)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- `∫_0^T e^{−λt} dt → 1/λ` for `λ > 0`. -/
theorem household_integral_exp_neg_tendsto {l : ℝ} (hl : 0 < l) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-l * t)) atTop (𝓝 (1 / l)) := by
  have hE : Tendsto (fun T : ℝ => Real.exp (-l * T)) atTop (𝓝 0) :=
    AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hl
  have h : Tendsto (fun T : ℝ => (Real.exp (-l * T) - 1) / -l) atTop (𝓝 ((0 - 1) / -l)) :=
    (hE.sub_const 1).div_const (-l)
  have hv : (0 - 1) / -l = 1 / l := by rw [zero_sub, neg_div_neg_eq]
  rw [hv] at h
  refine h.congr fun T => ?_
  rw [household_integral_exp (neg_ne_zero.mpr hl.ne')]

/-- Acemoglu, (8.19), MS p. 317, corrected. With CRRA utility (`ε_u = θ > 0`), continuous `r`,
the consumption path `c(t) = c(0) exp((∫_0^t r − ρt)/θ)` with `c(0) > 0`, and the lifetime budget
constraint with equality `∫_0^∞ e^{−∫_0^t (r−n)} c = a(0) + ∫_0^∞ e^{−∫_0^t (r−n)} w`
(the limit `a(0) + I_w` of the truncations), the kernel
`κ(t) = exp(((1 − θ)/θ)∫_0^t r − (ρ/θ − n)t)` has a convergent positive integral `I` and
`c(0) = (a(0) + I_w)/I`: the integral is inverted, and its exponent has the sign opposite to
the printed one (written with `r̄(t)t = ∫_0^t r`). -/
theorem equation_8_19 {ρ n θ a0 Iw : ℝ} {r c : ℝ → ℝ} (hr : Continuous r) (hθ : 0 < θ)
    (hc0 : 0 < c 0)
    (hpath : ∀ t, 0 ≤ t → c t = c 0 * Real.exp (((∫ s in (0 : ℝ)..t, r s) - ρ * t) / θ))
    (hlbc : Tendsto (fun T => ∫ t in (0 : ℝ)..T, household_discount n r t * c t) atTop
      (𝓝 (a0 + Iw))) :
    ∃ I, 0 < I ∧
      Tendsto (fun T => ∫ t in (0 : ℝ)..T,
        Real.exp ((1 - θ) / θ * (∫ s in (0 : ℝ)..t, r s) - (ρ / θ - n) * t)) atTop (𝓝 I) ∧
      c 0 = (a0 + Iw) / I := by
  set κ : ℝ → ℝ := fun t =>
    Real.exp ((1 - θ) / θ * (∫ s in (0 : ℝ)..t, r s) - (ρ / θ - n) * t) with hκ
  have hRc : Continuous fun t => ∫ s in (0 : ℝ)..t, r s := continuous_iff_continuousAt.mpr
    fun x => (household_hasDerivAt_integral hr x).continuousAt
  have hκc : Continuous κ := by
    simp only [hκ]
    exact ((hRc.const_mul _).sub (continuous_id.const_mul _)).rexp
  have hpt : ∀ t, 0 ≤ t → household_discount n r t * c t = c 0 * κ t := by
    intro t ht
    rw [hpath t ht, household_discount, intervalIntegral.integral_sub (hr.intervalIntegrable _ _)
      intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hκ]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hint : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, household_discount n r t * c t =
      c 0 * ∫ t in (0 : ℝ)..T, κ t := by
    intro T hT
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    exact hpt t ht.1
  have hlimκ : Tendsto (fun T => ∫ t in (0 : ℝ)..T, κ t) atTop (𝓝 ((a0 + Iw) / c 0)) := by
    have := hlbc.div_const (c 0)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [hint T hT]
    field_simp
  have hpos1 : 0 < ∫ t in (0 : ℝ)..1, κ t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hκc.intervalIntegrable _ _)
      (fun t _ => Real.exp_pos _) one_pos
  have hmono : ∀ T, 1 ≤ T → ∫ t in (0 : ℝ)..1, κ t ≤ ∫ t in (0 : ℝ)..T, κ t := by
    intro T hT
    rw [← intervalIntegral.integral_add_adjacent_intervals (hκc.intervalIntegrable 0 1)
      (hκc.intervalIntegrable 1 T)]
    have : 0 ≤ ∫ t in (1 : ℝ)..T, κ t :=
      intervalIntegral.integral_nonneg hT fun t _ => (Real.exp_pos _).le
    linarith
  have hIpos : 0 < (a0 + Iw) / c 0 := by
    have := ge_of_tendsto hlimκ (by
      filter_upwards [eventually_ge_atTop 1] with T hT
      exact hmono T hT)
    linarith
  have hA : 0 < a0 + Iw := (div_pos_iff_of_pos_right hc0).mp hIpos
  refine ⟨(a0 + Iw) / c 0, hIpos, hlimκ, ?_⟩
  field_simp [hA.ne']

/-- Acemoglu, (8.19), MS p. 317, with a constant interest rate `r`: the kernel is
`e^{−λt}` with `λ = (ρ − (1 − θ)r)/θ − n > 0`, so `c(0) = λ(a(0) + I_w)`; for log utility
(`θ = 1`) this is `c(0) = (ρ − n)(a(0) + I_w)`. -/
theorem equation_8_19_constant_rate {ρ n θ r a0 Iw : ℝ} {c : ℝ → ℝ} (hθ : 0 < θ)
    (hc0 : 0 < c 0) (hl : 0 < (ρ - (1 - θ) * r) / θ - n)
    (hpath : ∀ t, 0 ≤ t → c t = c 0 * Real.exp ((r * t - ρ * t) / θ))
    (hlbc : Tendsto (fun T => ∫ t in (0 : ℝ)..T, household_discount n (fun _ => r) t * c t)
      atTop (𝓝 (a0 + Iw))) :
    c 0 = ((ρ - (1 - θ) * r) / θ - n) * (a0 + Iw) := by
  obtain ⟨I, hI, hlim, hc⟩ := equation_8_19 (ρ := ρ) (n := n) (r := fun _ => r) continuous_const
    hθ hc0
    (fun t ht => by
      rw [hpath t ht]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring_nf) hlbc
  have hlim2 := household_integral_exp_neg_tendsto hl
  have hfun : (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp ((1 - θ) / θ * (∫ _ in (0 : ℝ)..t, r) - (ρ / θ - n) * t)) =
      fun T => ∫ t in (0 : ℝ)..T, Real.exp (-((ρ - (1 - θ) * r) / θ - n) * t) := by
    funext T
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    congr 1
    field_simp
    ring
  rw [hfun] at hlim
  have hIl : I = 1 / ((ρ - (1 - θ) * r) / θ - n) := tendsto_nhds_unique hlim hlim2
  rw [hc, hIl]
  field_simp

/-- Acemoglu, (8.19), MS p. 317, as printed: `c(0) = ∫_0^∞ exp(−((1−θ)r̄/θ − ρ/θ + n)t) dt ·
[a(0) + PV w]` is false. With a constant interest rate the printed integrand is `e^{λt}` with
`λ = (ρ − (1 − θ)r)/θ − n`, and whenever the correct integral converges (`λ > 0`) the printed
one diverges: its truncations have no finite limit. -/
theorem equation_8_19_printed_false {ρ n θ r : ℝ} (hl : 0 < (ρ - (1 - θ) * r) / θ - n) :
    ¬ ∃ I, Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-((1 - θ) * r / θ - ρ / θ + n) * t)) atTop (𝓝 I) := by
  rintro ⟨I, hI⟩
  set l := (ρ - (1 - θ) * r) / θ - n
  have he : -((1 - θ) * r / θ - ρ / θ + n) = l := by
    simp only [l]
    ring
  have hval : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-((1 - θ) * r / θ - ρ / θ + n) * t) =
      (Real.exp (l * T) - 1) / l := fun T => by
    rw [he, household_integral_exp hl.ne']
  have htop : Tendsto (fun T => (Real.exp (l * T) - 1) / l) atTop atTop := by
    refine Tendsto.atTop_div_const hl (tendsto_atTop_add_const_right _ (-1) ?_)
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hl)
  rw [funext hval] at hI
  exact not_tendsto_nhds_of_tendsto_atTop htop I hI

/-- Acemoglu, Assumption 4′, MS p. 310: `ρ > n` makes (8.3) finite. For a constant consumption
level with `u(c̄) > 0`, the objective converges (to `u(c̄)/(ρ − n)`) if and only if `ρ > n`;
otherwise it is infinite. -/
theorem assumption_4' {ρ n cbar : ℝ} {u : ℝ → ℝ} (hu : 0 < u cbar) :
    (ρ > n → Tendsto (household_objective ρ n u fun _ => cbar) atTop (𝓝 (u cbar / (ρ - n)))) ∧
      (ρ > n ↔ ∃ J, Tendsto (household_objective ρ n u fun _ => cbar) atTop (𝓝 J)) := by
  have hobj : ∀ T, household_objective ρ n u (fun _ => cbar) T =
      u cbar * ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) := by
    intro T
    unfold household_objective
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
  have hconv : ρ > n →
      Tendsto (household_objective ρ n u fun _ => cbar) atTop (𝓝 (u cbar / (ρ - n))) := by
    intro h
    have := (household_integral_exp_neg_tendsto (sub_pos.mpr h)).const_mul (u cbar)
    rw [funext hobj, div_eq_mul_one_div]
    exact this
  refine ⟨hconv, ⟨fun h => ⟨_, hconv h⟩, ?_⟩⟩
  rintro ⟨J, hJ⟩
  by_contra hle
  have hle : ρ ≤ n := not_lt.mp hle
  have htop : Tendsto (household_objective ρ n u fun _ => cbar) atTop atTop := by
    rw [funext hobj]
    refine Tendsto.const_mul_atTop hu ?_
    rcases hle.lt_or_eq with hlt | heq
    · have hl : 0 < n - ρ := sub_pos.mpr hlt
      have hval : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) =
          (Real.exp ((n - ρ) * T) - 1) / (n - ρ) := fun T => by
        rw [← household_integral_exp hl.ne']
        exact intervalIntegral.integral_congr fun t _ => by ring_nf
      rw [funext hval]
      refine Tendsto.atTop_div_const hl (tendsto_atTop_add_const_right _ (-1) ?_)
      exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hl)
    · have hval : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) = T := fun T => by
        simp [heq]
      rw [funext hval]
      exact tendsto_id
  exact not_tendsto_nhds_of_tendsto_atTop htop J hJ

end Household

section HouseholdAssumption3

/-- Acemoglu, Assumption 3, MS p. 309, as printed, with the claim the Euler equation (8.14)
relies on: a utility function that is strictly increasing, concave and twice continuously
differentiable on `(0, ∞)` with `u'(0+) = ∞` and `u'(∞) = 0` has a nonzero elasticity of
marginal utility `ε_u(c) = −u''(c)c/u'(c)` at every `c > 0`, so (8.14) can divide by it. -/
def assumption_3_printed : Prop :=
  ∀ u u' u'' : ℝ → ℝ, (∀ c, 0 < c → HasDerivAt u (u' c) c) →
    (∀ c, 0 < c → HasDerivAt u' (u'' c) c) → ContinuousOn u'' (Ioi 0) →
    StrictMonoOn u (Ioi 0) → ConcaveOn ℝ (Ioi 0) u → Tendsto u' (𝓝[>] 0) atTop →
    Tendsto u' atTop (𝓝 0) → ∀ c, 0 < c → household_elasticity (u' c) (u'' c) c ≠ 0

/-- The counterexample utility `u(c) = log c + 1/c − 1/(6c²)`. -/
noncomputable def household_flatU (c : ℝ) : ℝ := Real.log c + c⁻¹ - c⁻¹ ^ 2 / 6

/-- Its marginal utility `u'(c) = 1/c − 1/c² + 1/(3c³)`. -/
noncomputable def household_flatU' (c : ℝ) : ℝ := c⁻¹ - c⁻¹ ^ 2 + c⁻¹ ^ 3 / 3

/-- Its second derivative `u''(c) = −(c − 1)²/c⁴`. -/
noncomputable def household_flatU'' (c : ℝ) : ℝ := -((c - 1) ^ 2 * c⁻¹ ^ 4)

/-- The derivatives of the counterexample utility. -/
theorem household_flatU_derivs {c : ℝ} (hc : 0 < c) :
    HasDerivAt household_flatU (household_flatU' c) c ∧
      HasDerivAt household_flatU' (household_flatU'' c) c := by
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(c ^ 2)⁻¹) c := hasDerivAt_inv hc.ne'
  have hlog : HasDerivAt Real.log c⁻¹ c := Real.hasDerivAt_log hc.ne'
  have hc0 : c ≠ 0 := hc.ne'
  constructor
  · have h := (hlog.add hinv).sub ((hinv.pow 2).div_const 6)
    unfold household_flatU household_flatU'
    convert h using 1
    norm_num
    field_simp
    ring
  · have h := (hinv.sub (hinv.pow 2)).add ((hinv.pow 3).div_const 3)
    unfold household_flatU' household_flatU''
    convert h using 1
    norm_num
    field_simp
    ring

/-- The counterexample marginal utility is positive: `3c² − 3c + 1 > 0`. -/
theorem household_flatU'_pos {c : ℝ} (hc : 0 < c) : 0 < household_flatU' c := by
  unfold household_flatU'
  have h3 : 0 < c ^ 3 := by positivity
  have e : c⁻¹ - c⁻¹ ^ 2 + c⁻¹ ^ 3 / 3 = (3 * c ^ 2 - 3 * c + 1) / (3 * c ^ 3) := by
    field_simp
  rw [e]
  exact div_pos (by nlinarith [sq_nonneg (c - 1 / 2)]) (by positivity)

/-- Acemoglu, Assumption 3, MS p. 309: "concave" is too weak for (8.14). The utility
`u(c) = log c + 1/c − 1/(6c²)` is strictly increasing, concave and `C²` on `(0, ∞)` with
`u'(0+) = ∞` and `u'(∞) = 0`, but `u''(1) = 0`, so `ε_u(1) = 0` and the Euler equation (8.14)
divides by zero; `equation_8_14` assumes `u''(c) < 0`. -/
theorem assumption_3_printed_false : ¬ assumption_3_printed := by
  intro h
  have hD := fun c (hc : 0 < c) => household_flatU_derivs hc
  have hint : interior (Ioi (0 : ℝ)) = Ioi 0 := interior_Ioi
  have hcont : ContinuousOn household_flatU (Ioi 0) := fun c hc =>
    (hD c hc).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn household_flatU (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := household_flatU') (convex_Ioi 0)
      hcont (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [hint] at hx ⊢
      exact (hD x hx).1.hasDerivWithinAt
    · rw [hint] at hx
      exact household_flatU'_pos hx
  have hconc : ConcaveOn ℝ (Ioi 0) household_flatU := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := household_flatU')
      (f'' := household_flatU'') (convex_Ioi 0) hcont (fun x hx => ?_)
      (fun x hx => ?_) (fun x _ => ?_)
    · rw [hint] at hx ⊢
      exact (hD x hx).1.hasDerivWithinAt
    · rw [hint] at hx ⊢
      exact (hD x hx).2.hasDerivWithinAt
    · unfold household_flatU''
      have : 0 ≤ (x - 1) ^ 2 * x⁻¹ ^ 4 := by positivity
      linarith
  have hc'' : ContinuousOn household_flatU'' (Ioi 0) := by
    unfold household_flatU''
    exact (((continuousOn_id.sub continuousOn_const).pow 2).mul
      ((continuousOn_id.inv₀ fun x hx => (ne_of_gt hx)).pow 4)).neg
  have hzero : Tendsto household_flatU' (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun c : ℝ => c⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hlow : Tendsto (fun c : ℝ => c⁻¹ ^ 3 / 12) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hinv |>.atTop_div_const
        (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    unfold household_flatU'
    have hx : 0 < c⁻¹ := inv_pos.mpr hc'
    set x := c⁻¹
    nlinarith [mul_nonneg hx.le (sq_nonneg (1 - x / 2))]
  have hinf : Tendsto household_flatU' atTop (𝓝 0) := by
    have hinv : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have := (hinv.sub (hinv.pow 2)).add ((hinv.pow 3).div_const 3)
    change Tendsto (fun c : ℝ => c⁻¹ - c⁻¹ ^ 2 + c⁻¹ ^ 3 / 3) atTop (𝓝 0)
    simpa using this
  have := h household_flatU household_flatU' household_flatU'' (fun c hc => (hD c hc).1)
    (fun c hc => (hD c hc).2) hc'' hmono hconc hzero hinf 1 one_pos
  apply this
  simp [household_elasticity, household_flatU'']

end HouseholdAssumption3

end Acemoglu.NeoclassicalGrowth
