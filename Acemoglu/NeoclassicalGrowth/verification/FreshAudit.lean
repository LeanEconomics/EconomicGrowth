import AKMMContinuousTime.Mangasarian
import AKMMContinuousTime.ContinuousBudget
import AKMMContinuousTime.MarketEquilibrium
import AcemogluOptimalControl.OptimalGrowth
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import RamseyCassKoopmans
import AKMMContinuousTime.RamseyPhase
import RCKDiscreteTime
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Competitive equilibrium and optimal growth (Acemoglu, §§8.1–8.3, Proposition 8.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 8, (8.5)–(8.6) (MS p. 311),
Definitions 8.1–8.2 (MS pp. 313–314), §8.3 and Proposition 8.1 (MS pp. 317–318).

* Factor prices (8.5)–(8.6): `equation_8_5_8_6` (from AKMM `market_firm_marginal_products` and
  `market_firm_optimal`: `R = f'(k)`, `w = f(k) − kf'(k)`, zero and maximal profit).
* Aggregate household (`HouseholdAggregateFeasible`, `HouseholdAggregateOptimal`) and its
  per-capita reduction (`household_aggregate_objective_eq`, `household_aggregate_feasible_iff`,
  `household_aggregate_optimal_iff`).
* Definition 8.1 (`definition_8_1`, aggregates `C, K, w, R`) and Definition 8.2
  (`definition_8_2`, per capita, assets `a = k` unrestricted in sign, no-Ponzi-game condition
  (8.10)); their equivalence `definition_8_1_iff_definition_8_2`.
* The optimal growth problem (`PlannerFeasible`, `PlannerOptimal`), its Hamiltonian conditions
  (`section_8_3_planner_hamiltonian`), the planner's Euler equation is (8.20)
  (`section_8_3_planner_euler`) and its transversality condition is (8.11)
  (`section_8_3_planner_tvc`).
* Proposition 8.1, without irreversible investment and with households holding bonds:
  a path satisfying the planner's conditions is a competitive equilibrium
  (`proposition_8_1_decentralization`, second welfare theorem); every competitive equilibrium
  is optimal against every feasible path with `k ≥ 0`, disinvestment allowed
  (`proposition_8_1_pareto`, first welfare theorem, via `welfare_objective_mono`); together
  `proposition_8_1`.
* Non-vacuity: `proposition_8_1_instance` (log utility, `f(k) = 2√k`: the steady state is an
  equilibrium in the sense of Definition 8.2 and optimal) and `definition_8_1_instance`.
-/

namespace Acemoglu.NeoclassicalGrowth

open MeasureTheory Filter Topology Set

section Welfare

/-- Acemoglu, (8.5)–(8.6), MS p. 311: with constant returns `F(λK, λL) = λF(K, L)` and
`f(k) = F(k, 1)` concave and differentiable at `k = K/L`, the competitive factor prices are
`R = F_K(K, L) = f'(k)` (8.5) and `w = F_L(K, L) = f(k) − kf'(k)` (8.6); at these prices the
firm earns zero profit and no input choice earns more (from AKMM). -/
theorem equation_8_5_8_6 {F : ℝ → ℝ → ℝ}
    (hcrs : ∀ l > 0, ∀ K N, F (l * K) (l * N) = l * F K N)
    (hconc : ConcaveOn ℝ (Ici 0) fun k => F k 1) {K L f'k : ℝ} (hK : 0 ≤ K) (hL : 0 < L)
    (hf : HasDerivAt (fun k => F k 1) f'k (K / L)) :
    HasDerivAt (fun x => F x L) f'k K ∧
      HasDerivAt (fun y => F K y) (F (K / L) 1 - K / L * f'k) L ∧
      F K L - f'k * K - (F (K / L) 1 - K / L * f'k) * L = 0 ∧
      ∀ K' L', 0 ≤ K' → 0 < L' → F K' L' - f'k * K' - (F (K / L) 1 - K / L * f'k) * L' ≤ 0 :=
  ⟨(AKMM.ContinuousTime.market_firm_marginal_products hcrs hL hf).2.1,
    (AKMM.ContinuousTime.market_firm_marginal_products hcrs hL hf).2.2,
    AKMM.ContinuousTime.market_firm_optimal hcrs hconc hK hL hf⟩

/-- Acemoglu, MS pp. 310–313: the aggregate household problem's objective, truncated at `T`:
`∫_0^T e^{−ρt} L(t) u(C(t)/L(t)) dt` with `L(t) = e^{nt}` (8.2). -/
noncomputable def household_aggregate_objective (ρ n : ℝ) (u C : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (Real.exp (n * t) * u (C t / Real.exp (n * t)))

/-- Acemoglu, MS p. 311: an aggregate household plan `(A, C)` from `A(0) = A₀`: the flow budget
`Ȧ = rA + wL − C` with `L = e^{nt}` and the no-Ponzi-game condition
`lim A(t) exp(−∫_0^t r) ≥ 0`, with positive continuous total consumption. -/
structure HouseholdAggregateFeasible (n : ℝ) (r w : ℝ → ℝ) (A0 : ℝ) (A C : ℝ → ℝ) : Prop where
  init : A 0 = A0
  cpos : ∀ t, 0 ≤ t → 0 < C t
  ccont : ContinuousOn C (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt A (r t * A t + w t * Real.exp (n * t) - C t) t
  npg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ Real.exp (-∫ s in (0 : ℝ)..T, r s) * A T

/-- Acemoglu, Definition 8.1, MS p. 313: the aggregate household's plan is optimal
(catching-up) among aggregate plans. -/
def HouseholdAggregateOptimal (ρ n : ℝ) (u r w : ℝ → ℝ) (A0 : ℝ) (A C : ℝ → ℝ) : Prop :=
  HouseholdAggregateFeasible n r w A0 A C ∧ ∀ A' C', HouseholdAggregateFeasible n r w A0 A' C' →
    ∀ ε > 0, ∀ᶠ T in atTop,
      household_aggregate_objective ρ n u C' T ≤ household_aggregate_objective ρ n u C T + ε

/-- Acemoglu, (8.3), MS p. 310: with `C = Lc`, `e^{−ρt}L(t)u(C/L) = e^{−(ρ−n)t}u(c)`, so the
aggregate objective is (8.3). -/
theorem household_aggregate_objective_eq (ρ n : ℝ) (u c : ℝ → ℝ) (T : ℝ) :
    household_aggregate_objective ρ n u (fun t => Real.exp (n * t) * c t) T =
      household_objective ρ n u c T := by
  unfold household_aggregate_objective household_objective
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only
  rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne', ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The aggregate discount factor times aggregate assets is the per-capita discount factor
times per-capita assets: `e^{−∫_0^T r} e^{nT} a(T) = e^{−∫_0^T (r−n)} a(T)`. -/
theorem household_aggregate_discount {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) (a : ℝ → ℝ)
    (T : ℝ) :
    Real.exp (-∫ s in (0 : ℝ)..T, r s) * (Real.exp (n * T) * a T) =
      household_discount n r T * a T := by
  rw [← mul_assoc, ← Real.exp_add, household_discount,
    intervalIntegral.integral_sub (hr.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring_nf

/-- Acemoglu, MS pp. 310–313 (and Exercise 8.1(2)): the aggregate plan `(La, Lc)` is feasible if
and only if the per-capita plan `(a, c)` is: (8.7) is the aggregate budget per capita and the
two no-Ponzi-game conditions coincide. -/
theorem household_aggregate_feasible_iff {n a0 : ℝ} {r w a c : ℝ → ℝ} (hr : Continuous r) :
    HouseholdAggregateFeasible n r w a0 (fun t => Real.exp (n * t) * a t)
        (fun t => Real.exp (n * t) * c t) ↔ HouseholdFeasible n r w a0 a c := by
  have hcont : ContinuousOn (fun t => Real.exp (n * t) * c t) (Ici 0) ↔
      ContinuousOn c (Ici 0) := by
    constructor
    · intro h
      have := (by fun_prop : Continuous fun t : ℝ => Real.exp (-(n * t))).continuousOn.mul h
      refine this.congr fun t _ => ?_
      rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add]
      simp
    · intro h
      exact (by fun_prop : Continuous fun t : ℝ => Real.exp (n * t)).continuousOn.mul h
  constructor
  · rintro ⟨h0, hc, hcc, hb, hnpg⟩
    refine ⟨by simpa using h0, fun t ht => ?_, hcont.1 hcc, fun t ht => ?_, ?_⟩
    · exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hc t ht)
    · refine (equation_8_7 t).1 ?_
      convert hb t ht using 1
      ring
    · intro η hη
      filter_upwards [hnpg η hη] with T hT
      rwa [household_aggregate_discount hr] at hT
  · rintro ⟨h0, hc, hcc, hb, hnpg⟩
    refine ⟨by simpa using h0, fun t ht => mul_pos (Real.exp_pos _) (hc t ht), hcont.2 hcc,
      fun t ht => ?_, ?_⟩
    · convert (equation_8_7 t).2 (hb t ht) using 1
      ring
    · intro η hη
      filter_upwards [hnpg η hη] with T hT
      rwa [household_aggregate_discount hr]

/-- Every function is `L` times its per-capita version. -/
theorem household_aggregate_eta (n : ℝ) (A : ℝ → ℝ) :
    (fun t => Real.exp (n * t) * (Real.exp (-(n * t)) * A t)) = A := by
  funext t
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- Acemoglu, MS pp. 310–313: the aggregate household's optimum is the per-capita optimum:
`(La, Lc)` solves the aggregate problem if and only if `(a, c)` maximises (8.3) subject to (8.7)
and (8.10). -/
theorem household_aggregate_optimal_iff {ρ n a0 : ℝ} {u r w a c : ℝ → ℝ} (hr : Continuous r) :
    HouseholdAggregateOptimal ρ n u r w a0 (fun t => Real.exp (n * t) * a t)
        (fun t => Real.exp (n * t) * c t) ↔ HouseholdOptimal ρ n u r w a0 a c := by
  constructor
  · rintro ⟨hf, hopt⟩
    refine ⟨(household_aggregate_feasible_iff hr).1 hf, fun a' c' hf' ε hε => ?_⟩
    have := hopt _ _ ((household_aggregate_feasible_iff hr).2 hf') ε hε
    simpa only [household_aggregate_objective_eq] using this
  · rintro ⟨hf, hopt⟩
    refine ⟨(household_aggregate_feasible_iff hr).2 hf, fun A' C' hf' ε hε => ?_⟩
    rw [← household_aggregate_eta n A', ← household_aggregate_eta n C'] at hf'
    have := hopt _ _ ((household_aggregate_feasible_iff hr).1 hf') ε hε
    rw [← household_aggregate_eta n C']
    simpa only [household_aggregate_objective_eq] using this

/-- Acemoglu, Definition 8.1, MS p. 313: a competitive equilibrium in aggregates. Paths of total
consumption `C`, capital `K`, wages `w` and rental rates `R` such that factor prices are the
marginal products (`R = F_K(K, L)`, `w = F_L(K, L)`, `L = e^{nt}`), and the representative
household, holding assets `A = K` (bonds are in zero net supply) and earning `r = R − δ` (8.8),
maximises its utility from `K(0) = K₀` subject to its flow budget and the no-Ponzi-game
condition. Capital is positive. -/
structure definition_8_1 (ρ n δ : ℝ) (u : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (K0 : ℝ)
    (C K w R : ℝ → ℝ) : Prop where
  kpos : ∀ t, 0 ≤ t → 0 < K t
  rental : ∀ t, 0 ≤ t → HasDerivAt (fun x => F x (Real.exp (n * t))) (R t) (K t)
  wage : ∀ t, 0 ≤ t → HasDerivAt (fun y => F (K t) y) (w t) (Real.exp (n * t))
  household : HouseholdAggregateOptimal ρ n u (fun t => R t - δ) w K0 K C

/-- Acemoglu, Definition 8.2, MS p. 314: a competitive equilibrium per capita. Paths
`c, k, w, R` with `k > 0`, factor prices (8.5) `R = f'(k)` and (8.6) `w = f(k) − kf'(k)`, and
the household maximising (8.3) subject to (8.7) and (8.10) from `a(0) = k(0) = k₀` at the
interest rate (8.8) `r = R − δ`, with its assets equal to the capital-labor ratio (`a = k`). -/
structure definition_8_2 (ρ n δ : ℝ) (u f f' : ℝ → ℝ) (k0 : ℝ) (c k w R : ℝ → ℝ) : Prop where
  kpos : ∀ t, 0 ≤ t → 0 < k t
  rental : ∀ t, 0 ≤ t → R t = f' (k t)
  wage : ∀ t, 0 ≤ t → w t = f (k t) - k t * f' (k t)
  household : HouseholdOptimal ρ n u (fun t => R t - δ) w k0 k c

/-- Acemoglu, MS pp. 313–314 ("everything can be equivalently defined in terms of per capita
variables"): with constant returns, `f(k) = F(k, 1)` differentiable with derivative `f'(k)` at
`k > 0`, and a continuous rental rate, the aggregate paths `(Lc, Lk, w, R)` form an equilibrium
in the sense of Definition 8.1 if and only if `(c, k, w, R)` does in the sense of
Definition 8.2. -/
theorem definition_8_1_iff_definition_8_2 {ρ n δ k0 : ℝ} {u f' : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hcrs : ∀ l > 0, ∀ K N, F (l * K) (l * N) = l * F K N)
    (hf : ∀ k, 0 < k → HasDerivAt (fun x => F x 1) (f' k) k) {c k w R : ℝ → ℝ}
    (hR : Continuous R) :
    definition_8_1 ρ n δ u F k0 (fun t => Real.exp (n * t) * c t)
        (fun t => Real.exp (n * t) * k t) w R ↔
      definition_8_2 ρ n δ u (fun x => F x 1) f' k0 c k w R := by
  have hr : Continuous fun t => R t - δ := hR.sub continuous_const
  have hratio : ∀ t, Real.exp (n * t) * k t / Real.exp (n * t) = k t := fun t =>
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  have hmp : ∀ t, 0 < k t →
      HasDerivAt (fun x => F x (Real.exp (n * t))) (f' (k t)) (Real.exp (n * t) * k t) ∧
        HasDerivAt (fun y => F (Real.exp (n * t) * k t) y)
          (F (k t) 1 - k t * f' (k t)) (Real.exp (n * t)) := by
    intro t hk
    have h := AKMM.ContinuousTime.market_firm_marginal_products (K := Real.exp (n * t) * k t)
      hcrs (Real.exp_pos (n * t)) (by rw [hratio t]; exact hf (k t) hk)
    rw [hratio t] at h
    exact h.2
  have hkpos : ∀ t, 0 < Real.exp (n * t) * k t ↔ 0 < k t := fun t =>
    mul_pos_iff_of_pos_left (Real.exp_pos _)
  constructor
  · rintro ⟨hk, hRt, hwt, hh⟩
    have hk' : ∀ t, 0 ≤ t → 0 < k t := fun t ht => (hkpos t).1 (hk t ht)
    exact ⟨hk', fun t ht => (hRt t ht).unique (hmp t (hk' t ht)).1,
      fun t ht => (hwt t ht).unique (hmp t (hk' t ht)).2,
      (household_aggregate_optimal_iff hr).1 hh⟩
  · rintro ⟨hk, hRt, hwt, hh⟩
    refine ⟨fun t ht => (hkpos t).2 (hk t ht), fun t ht => ?_, fun t ht => ?_,
      (household_aggregate_optimal_iff hr).2 hh⟩
    · rw [hRt t ht]
      exact (hmp t (hk t ht)).1
    · rw [hwt t ht]
      exact (hmp t (hk t ht)).2

/-- Acemoglu, §8.3, MS p. 317: a feasible path of the optimal growth problem from `k(0) = k₀`:
`k̇ = f(k) − (n + δ)k − c`, `k ≥ 0`, positive continuous consumption. Investment may be
negative (no irreversibility constraint). -/
structure PlannerFeasible (n δ : ℝ) (f : ℝ → ℝ) (k0 : ℝ) (k c : ℝ → ℝ) : Prop where
  init : k 0 = k0
  knonneg : ∀ t, 0 ≤ t → 0 ≤ k t
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  resource : ∀ t, 0 ≤ t → HasDerivAt k (f (k t) - (n + δ) * k t - c t) t

/-- Acemoglu, §8.3, MS p. 317: the path solves the optimal growth problem (maximises (8.3)
over feasible paths, in the catching-up sense). -/
def PlannerOptimal (ρ n δ : ℝ) (u f : ℝ → ℝ) (k0 : ℝ) (k c : ℝ → ℝ) : Prop :=
  PlannerFeasible n δ f k0 k c ∧ ∀ k' c', PlannerFeasible n δ f k0 k' c' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- Acemoglu, §8.3, MS p. 318: the planner's current-value Hamiltonian
`Ĥ = u(c) + μ(f(k) − (n + δ)k − c)` is Chapter 7's `optimalGrowthHamiltonian` with depreciation
`n + δ`; `Ĥ_c = u'(c) − μ`, `Ĥ_k = μ(f'(k) − δ − n)`, and `Ĥ` is jointly concave for `μ ≥ 0`. -/
theorem section_8_3_planner_hamiltonian {u f : ℝ → ℝ} {n δ k c μ u'c f'k : ℝ}
    (hu : HasDerivAt u u'c c) (hf : HasDerivAt f f'k k) :
    HasDerivAt (fun c => OptimalControl.optimalGrowthHamiltonian u f (n + δ) k c μ)
        (u'c - μ) c ∧
      HasDerivAt (fun k => OptimalControl.optimalGrowthHamiltonian u f (n + δ) k c μ)
        (μ * (f'k - δ - n)) k := by
  refine ⟨OptimalControl.equation_7_60_hasDerivAt_c hu, ?_⟩
  refine (OptimalControl.equation_7_60_hasDerivAt_k hf).congr_deriv ?_
  ring

/-- Acemoglu, §8.3, MS p. 318: for `μ ≥ 0`, concave `u` and concave `f`, the planner's
Hamiltonian is jointly concave in `(k, c)` (Chapter 7's `section_7_7_concave`). -/
theorem section_8_3_planner_concave {u f : ℝ → ℝ} {n δ μ : ℝ} (hμ : 0 ≤ μ)
    (hu : ConcaveOn ℝ (Ioi 0) u) (hf : ConcaveOn ℝ (Ici 0) f) :
    ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0)
      (fun p : ℝ × ℝ => OptimalControl.optimalGrowthHamiltonian u f (n + δ) p.1 p.2 μ) :=
  OptimalControl.section_7_7_concave hμ hu hf

/-- Acemoglu, §8.3, MS p. 318: the planner's conditions `u'(c) = μ` and
`−μ̇ + (ρ − n)μ = μ(f'(k) − δ − n)` give `ċ/c = (f'(k) − δ − ρ)/ε_u(c)`, identical to (8.20). -/
theorem section_8_3_planner_euler {ρ n δ t cdot μdot u''c fk : ℝ} {c μ u' : ℝ → ℝ}
    (hc : HasDerivAt c cdot t) (hu' : HasDerivAt u' u''c (c t))
    (hμ : μ =ᶠ[𝓝 t] fun s => u' (c s)) (hμd : HasDerivAt μ μdot t)
    (hcost : -μdot + (ρ - n) * μ t = μ t * (fk - δ - n)) (hpos : 0 < u' (c t))
    (hc0 : 0 < c t) (hu'' : u''c < 0) :
    cdot / c t = (fk - δ - ρ) / household_elasticity (u' (c t)) u''c (c t) :=
  equation_8_20 (n := n) hc hu' hμ hμd (by linarith) hpos hc0 hu''

/-- Acemoglu, §8.3, MS p. 318: the planner's transversality condition
`lim e^{−(ρ−n)t}μ(t)k(t) = 0` is `lim k(t) exp(−∫_0^t (f'(k) − δ − n)) = 0`, identical to
(8.11) at `r = f'(k) − δ`. -/
theorem section_8_3_planner_tvc {ρ n δ : ℝ} {f' k μ : ℝ → ℝ} (hfk : Continuous fun t => f' (k t))
    (hcost : ∀ t, 0 ≤ t → HasDerivAt μ (-(f' (k t) - δ - ρ) * μ t) t) (hμ0 : 0 < μ 0) :
    Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * k t) atTop (𝓝 0) ↔
      Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, (f' (k s) - δ - n)) * k t) atTop (𝓝 0) :=
  household_tvc_iff_strict_npg (r := fun t => f' (k t) - δ) (hfk.sub continuous_const) hcost hμ0

/-- Acemoglu, Proposition 8.1, MS p. 318, the decentralisation half (second welfare theorem):
a path satisfying the planner's conditions (the resource constraint, `μ = u'(c)`,
`μ̇ = −(f'(k) − δ − ρ)μ`, the transversality condition) is a competitive equilibrium in the
sense of Definition 8.2, with prices `R = f'(k)`, `w = f(k) − kf'(k)`, `r = R − δ`. The household
may hold any (also negative) amount of assets subject to (8.10); `u` concave with `u' > 0`,
`f'(k(·))` continuous. -/
theorem proposition_8_1_decentralization {ρ n δ k0 : ℝ} {u u' f f' k c μ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hfk : Continuous fun t => f' (k t))
    (h0 : k 0 = k0) (hk : ∀ t, 0 ≤ t → 0 < k t) (hc : ∀ t, 0 ≤ t → 0 < c t)
    (hcc : ContinuousOn c (Ici 0))
    (hres : ∀ t, 0 ≤ t → HasDerivAt k (f (k t) - (n + δ) * k t - c t) t)
    (hfoc : ∀ t, 0 ≤ t → μ t = u' (c t))
    (hcost : ∀ t, 0 ≤ t → HasDerivAt μ (-(f' (k t) - δ - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * k t) atTop (𝓝 0)) :
    definition_8_2 ρ n δ u f f' k0 c k (fun t => f (k t) - k t * f' (k t)) fun t => f' (k t) :=
  ⟨hk, fun _ _ => rfl, fun _ _ => rfl,
    (household_sufficiency (r := fun t => f' (k t) - δ) (hfk.sub continuous_const) hconc hu
      hu'pos h0 hc hcc (fun t ht => by convert hres t ht using 1; ring) hfoc hcost htvc).2⟩

/-- Higher consumption at every date gives a higher truncated objective (`u` increasing). -/
theorem welfare_objective_mono {ρ n T : ℝ} {u u' c1 c2 : ℝ → ℝ} (hT : 0 ≤ T)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hc1 : ∀ t, 0 ≤ t → 0 < c1 t)
    (hc1c : ContinuousOn c1 (Ici 0)) (hc2c : ContinuousOn c2 (Ici 0))
    (hle : ∀ t, 0 ≤ t → c1 t ≤ c2 t) :
    household_objective ρ n u c1 T ≤ household_objective ρ n u c2 T := by
  have hc2 : ∀ t, 0 ≤ t → 0 < c2 t := fun t ht => lt_of_lt_of_le (hc1 t ht) (hle t ht)
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hsub : uIcc 0 T ⊆ Ici 0 := by
    rw [uIcc_of_le hT]
    exact Icc_subset_Ici_self
  have hint : ∀ c : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < c t) → ContinuousOn c (Ici 0) →
      IntervalIntegrable (fun t => Real.exp (-(ρ - n) * t) * u (c t)) volume 0 T := by
    intro c hc hcc
    refine ContinuousOn.intervalIntegrable ?_
    exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(ρ - n) * t)).continuousOn.mul
      (hucont.comp hcc fun t ht => hc t ht)).mono hsub
  refine intervalIntegral.integral_mono_on hT (hint c1 hc1 hc1c) (hint c2 hc2 hc2c) ?_
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hs := RamseyCassKoopmans.concave_support hconc (mem_Ioi.mpr (hc2 t ht0))
    (mem_Ioi.mpr (hc1 t ht0)) (hu _ (hc2 t ht0))
  have : u (c1 t) ≤ u (c2 t) := by
    nlinarith [hu'pos _ (hc2 t ht0), hle t ht0]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-- Acemoglu, Proposition 8.1, MS p. 318, the Pareto-optimality half (first welfare theorem):
every competitive equilibrium (Definition 8.2: the household holds bonds, assets unrestricted in
sign, no-Ponzi-game condition (8.10)) solves the optimal growth problem against every feasible
path with `k ≥ 0`, disinvestment allowed. Here `u` is concave with `u' > 0`, `f` concave and
continuous on `[0, ∞)` with derivative `f'` on `(0, ∞)`, and the rental rate is continuous. A
planner's path is turned into a household plan by giving the household the concavity slack
`f(k) + f'(k)(k̃ − k) − f(k̃) ≥ 0` as extra consumption. -/
theorem proposition_8_1_pareto {ρ n δ k0 : ℝ} {u u' f f' c k w R : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hf : ConcaveOn ℝ (Ici 0) f)
    (hfc : ContinuousOn f (Ici 0)) (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hR : Continuous R) (he : definition_8_2 ρ n δ u f f' k0 c k w R) :
    PlannerOptimal ρ n δ u f k0 k c := by
  obtain ⟨hk, hRt, hwt, ⟨hh, hopt⟩⟩ := he
  have hfeas : PlannerFeasible n δ f k0 k c := by
    refine ⟨hh.init, fun t ht => (hk t ht).le, hh.cpos, hh.ccont, fun t ht => ?_⟩
    convert hh.budget t ht using 1
    rw [hRt t ht, hwt t ht]
    ring
  refine ⟨hfeas, fun k' c' hp ε hε => ?_⟩
  set s : ℝ → ℝ := fun t => f (k t) + f' (k t) * (k' t - k t) - f (k' t) with hs
  set c'' : ℝ → ℝ := fun t => c' t + s t with hc''
  have hs0 : ∀ t, 0 ≤ t → 0 ≤ s t := by
    intro t ht
    have := RamseyCassKoopmans.concave_support hf (mem_Ici.mpr (hk t ht).le)
      (mem_Ici.mpr (hp.knonneg t ht)) (hfd _ (hk t ht))
    simp only [hs]
    linarith
  have hkc : ∀ t, 0 ≤ t → ContinuousAt k t := fun t ht => (hh.budget t ht).continuousAt
  have hk'c : ContinuousOn k' (Ici 0) := fun t ht =>
    (hp.resource t ht).continuousAt.continuousWithinAt
  have hfkc : ContinuousOn (fun t => f (k t)) (Ici 0) := fun t ht =>
    ((hfd _ (hk t ht)).continuousAt.comp (f := k) (hkc t ht)).continuousWithinAt
  have hf'kc : ContinuousOn (fun t => f' (k t)) (Ici 0) :=
    hR.continuousOn.congr fun t ht => (hRt t ht).symm
  have hfk'c : ContinuousOn (fun t => f (k' t)) (Ici 0) :=
    hfc.comp hk'c fun t ht => mem_Ici.mpr (hp.knonneg t ht)
  have hkcon : ContinuousOn k (Ici 0) := fun t ht => (hkc t ht).continuousWithinAt
  have hc''c : ContinuousOn c'' (Ici 0) :=
    hp.ccont.add ((hfkc.add (hf'kc.mul (hk'c.sub hkcon))).sub hfk'c)
  have hhf : HouseholdFeasible n (fun t => R t - δ) w k0 k' c'' := by
    refine ⟨hp.init, fun t ht => ?_, hc''c, fun t ht => ?_, fun η hη => ?_⟩
    · exact add_pos_of_pos_of_nonneg (hp.cpos t ht) (hs0 t ht)
    · convert hp.resource t ht using 1
      rw [hRt t ht, hwt t ht]
      simp only [hc'', hs]
      ring
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have := mul_nonneg (household_discount_pos n (fun t => R t - δ) T).le (hp.knonneg T hT)
      linarith
  filter_upwards [hopt k' c'' hhf ε hε, eventually_ge_atTop (0 : ℝ)] with T h1 hT
  have h2 := welfare_objective_mono (ρ := ρ) (n := n) hT hconc hu hu'pos hp.cpos hp.ccont hc''c
    (fun t ht => by simp only [hc'']; linarith [hs0 t ht])
  linarith

/-- Acemoglu, Proposition 8.1, MS p. 318: in Acemoglu's economy (households holding bonds with
assets unrestricted in sign, no irreversibility of investment), a path satisfying the planner's
conditions is a competitive equilibrium and an optimal growth path; and every competitive
equilibrium is an optimal growth path. -/
theorem proposition_8_1 {ρ n δ k0 : ℝ} {u u' f f' k c μ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hf : ConcaveOn ℝ (Ici 0) f)
    (hfc : ContinuousOn f (Ici 0)) (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hfk : Continuous fun t => f' (k t))
    (h0 : k 0 = k0) (hk : ∀ t, 0 ≤ t → 0 < k t) (hc : ∀ t, 0 ≤ t → 0 < c t)
    (hcc : ContinuousOn c (Ici 0))
    (hres : ∀ t, 0 ≤ t → HasDerivAt k (f (k t) - (n + δ) * k t - c t) t)
    (hfoc : ∀ t, 0 ≤ t → μ t = u' (c t))
    (hcost : ∀ t, 0 ≤ t → HasDerivAt μ (-(f' (k t) - δ - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * k t) atTop (𝓝 0)) :
    (definition_8_2 ρ n δ u f f' k0 c k (fun t => f (k t) - k t * f' (k t)) (fun t => f' (k t)) ∧
      PlannerOptimal ρ n δ u f k0 k c) ∧
    ∀ c' k' w' R' : ℝ → ℝ, Continuous R' → definition_8_2 ρ n δ u f f' k0 c' k' w' R' →
      PlannerOptimal ρ n δ u f k0 k' c' := by
  have he := proposition_8_1_decentralization hconc hu hu'pos hfk h0 hk hc hcc hres hfoc hcost
    htvc
  exact ⟨⟨he, proposition_8_1_pareto hconc hu hu'pos hf hfc hfd hfk he⟩,
    fun _ _ _ _ hR' he' => proposition_8_1_pareto hconc hu hu'pos hf hfc hfd hR' he'⟩

/-- Acemoglu, Proposition 8.1, MS p. 318, a concrete instance (non-vacuity of Definition 8.2
and of the planner's conditions): log utility, `f(k) = 2√k`, `ρ = δ = 1/2`, `n = 0`. The
modified golden rule `f'(k*) = ρ + δ` gives `k* = 1`, `c* = f(k*) − δk* = 3/2`; the steady state
is a competitive equilibrium (with `R = 1`, `w = 1`) and an optimal growth path. -/
theorem proposition_8_1_instance :
    definition_8_2 (1 / 2) 0 (1 / 2) Real.log (fun x => 2 * √x) (fun x => 1 / √x) 1
        (fun _ => 3 / 2) (fun _ => 1) (fun _ => 2 * √1 - 1 * (1 / √1)) (fun _ => 1 / √1) ∧
      PlannerOptimal (1 / 2) 0 (1 / 2) Real.log (fun x => 2 * √x) 1
        (fun _ => 1) fun _ => 3 / 2 := by
  have h := (proposition_8_1 (ρ := 1 / 2) (n := 0) (δ := 1 / 2) (u' := fun y => y⁻¹)
    (μ := fun _ => 2 / 3)
    (f := fun x => 2 * √x) (f' := fun x => 1 / √x) (k := fun _ => 1) (c := fun _ => 3 / 2)
    strictConcaveOn_log_Ioi.concaveOn (fun y hy => Real.hasDerivAt_log hy.ne')
    (fun y hy => inv_pos.mpr hy)
    ((Real.strictConcaveOn_sqrt.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 2)).congr fun x _ => rfl)
    (by fun_prop) (fun x hx => ?_) continuous_const rfl (fun _ _ => one_pos)
    (fun _ _ => by norm_num) continuousOn_const (fun t _ => ?_) (fun _ _ => by norm_num)
    (fun t _ => ?_) ?_).1
  · exact h
  · refine ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv ?_
    have : 0 < √x := Real.sqrt_pos.mpr hx
    field_simp
  · convert hasDerivAt_const t (1 : ℝ) using 1
    simp only [Real.sqrt_one]
    norm_num
  · convert hasDerivAt_const t (2 / 3 : ℝ) using 1
    simp only [Real.sqrt_one]
    norm_num
  · have := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto (by norm_num : (0 : ℝ) < 1 / 2 - 0))
    simpa using this.mul_const (2 / 3 : ℝ)

/-- Acemoglu, Definition 8.1, MS p. 313, a concrete instance (non-vacuity): with
`F(K, L) = 2√(KL)` (so `f(k) = 2√k`), the steady state of `proposition_8_1_instance` in
aggregates, `C = (3/2)L`, `K = L`, `L = e^{0·t}`, is a competitive equilibrium. -/
theorem definition_8_1_instance :
    definition_8_1 (1 / 2) 0 (1 / 2) Real.log (fun K L => 2 * √(K * L)) 1
      (fun t => Real.exp (0 * t) * (3 / 2)) (fun t => Real.exp (0 * t) * 1)
      (fun _ => 2 * √1 - 1 * (1 / √1)) (fun _ => 1 / √1) := by
  have hcrs : ∀ l > 0, ∀ K N : ℝ, 2 * √(l * K * (l * N)) = l * (2 * √(K * N)) := by
    intro l hl K N
    rw [show l * K * (l * N) = l ^ 2 * (K * N) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hl.le]
    ring
  have hf : ∀ k : ℝ, 0 < k → HasDerivAt (fun x => 2 * √(x * 1)) (1 / √k) k := by
    intro k hk
    have h := (Real.hasDerivAt_sqrt hk.ne').const_mul 2
    have hs : 0 < √k := Real.sqrt_pos.mpr hk
    simp only [mul_one]
    refine h.congr_deriv ?_
    field_simp
  refine (definition_8_1_iff_definition_8_2 (F := fun K L => 2 * √(K * L))
    (f' := fun x => 1 / √x) (fun l hl K N => hcrs l hl K N) hf continuous_const).2 ?_
  have h := proposition_8_1_instance.1
  simp only [mul_one] at h ⊢
  exact h

end Welfare

end Acemoglu.NeoclassicalGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 8.1, 8.3, 8.19 and 8.20 (Acemoglu, Chapter 8)

Acemoglu, *Introduction to Modern Economic Growth*, §8.13, MS pp. 337–344.

* Exercise 8.1: within a period, the equal split `c_i = C/L` maximises the utilitarian sum
  `∫_0^L u(c_i) di` subject to `∫_0^L c_i ≤ C` (`exercise_8_1_1`), uniquely among continuous
  allocations when `u` is strictly concave (`exercise_8_1_1_unique`); the household's problem
  then becomes (8.3) subject to (8.7) (`exercise_8_1_2`).
* Exercise 8.3: without the no-Ponzi-game condition, every plan satisfying the flow budget is
  strictly beaten by consuming `η > 0` more for ever and borrowing the difference
  (`exercise_8_3`); the borrowing plan violates (8.10) (`exercise_8_3_violates_npg`); so the
  problem without (8.10) has no optimum (`exercise_8_3_no_optimum`).
* Exercise 8.19 (Ricardian equivalence): with the per-capita government budget
  `ḃ = (r − n)b + g − T` and the government's no-Ponzi-game condition, the present value of
  taxes is pinned down (`exercise_8_19_tax_pv`) and any two tax paths support the same
  consumption and capital paths (`exercise_8_19`, from the plan transfer
  `household_ricardian_feasible`). As printed, `ḃ = rb + g − T` with the discount rate `r − n`
  is inconsistent when `n ≠ 0`: two admissible tax paths then have different present values
  (`exercise_8_19_printed_pv_differs`).
* Exercise 8.20 (small open economy, `n = 0`, CRRA): capital jumps at once to `k*` with
  `f'(k*) = r* + δ` (`exercise_8_20_capital`); a steady state requires `r* = ρ`
  (`exercise_8_20_steady_state`, `exercise_8_20_printed_false`); with `r* = ρ` the household
  keeps its assets constant, consumes `w* + ρa(0)` and services the foreign debt `k* − a(0)` for
  ever without repaying it (`exercise_8_20`).
-/

namespace Acemoglu.NeoclassicalGrowth

open MeasureTheory Filter Topology Set

section HouseholdExercises

/-- Acemoglu, Exercise 8.1(1), MS pp. 337–338: with `u` concave and increasing on `(0, ∞)`, any
allocation `c_i > 0` of total consumption `∫_0^L c_i ≤ C` among the `L > 0` household members
gives a utilitarian sum `∫_0^L u(c_i) di` at most `L u(C/L)`, the value of the equal split. -/
theorem exercise_8_1_1 {u u' ci : ℝ → ℝ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hci : ∀ i ∈ Icc 0 L, 0 < ci i)
    (hint : IntervalIntegrable ci volume 0 L)
    (huint : IntervalIntegrable (fun i => u (ci i)) volume 0 L)
    (hbud : ∫ i in (0 : ℝ)..L, ci i ≤ C) :
    ∫ i in (0 : ℝ)..L, u (ci i) ≤ L * u (C / L) ∧
      ∫ _ in (0 : ℝ)..L, u (C / L) = L * u (C / L) ∧ ∫ _ in (0 : ℝ)..L, C / L = C := by
  set m := C / L with hm
  have hm0 : 0 < m := div_pos hC hL
  have hsup : ∀ i ∈ Icc 0 L, u (ci i) ≤ u m + u' m * (ci i - m) := by
    intro i hi
    have := RamseyCassKoopmans.concave_support hconc (mem_Ioi.mpr hm0)
      (mem_Ioi.mpr (hci i hi)) (hu m hm0)
    linarith
  have h1 : ∫ i in (0 : ℝ)..L, u (ci i) ≤ ∫ i in (0 : ℝ)..L, (u m + u' m * (ci i - m)) :=
    intervalIntegral.integral_mono_on hL.le huint
      (intervalIntegrable_const.add ((hint.sub intervalIntegrable_const).const_mul _)) hsup
  have h2 : ∫ i in (0 : ℝ)..L, (u m + u' m * (ci i - m)) =
      L * u m + u' m * ((∫ i in (0 : ℝ)..L, ci i) - L * m) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hint.sub intervalIntegrable_const).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hint intervalIntegrable_const]
    simp
  have hLm : L * m = C := by rw [hm]; field_simp
  refine ⟨?_, by simp, by simp [hm]; field_simp⟩
  have := mul_nonpos_of_nonneg_of_nonpos (hu'pos m hm0).le
    (by linarith : (∫ i in (0 : ℝ)..L, ci i) - L * m ≤ 0)
  linarith

/-- Acemoglu, Exercise 8.1(1), MS p. 338 ("as long as `u` is strictly concave"): with `u`
strictly concave, a continuous allocation that does as well as the equal split is the equal
split: `c_i = C/L` for every member `i ∈ [0, L]`. -/
theorem exercise_8_1_1_unique {u u' ci : ℝ → ℝ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hci : ∀ i ∈ Icc 0 L, 0 < ci i)
    (hcc : ContinuousOn ci (Icc 0 L)) (hbud : ∫ i in (0 : ℝ)..L, ci i ≤ C)
    (hge : L * u (C / L) ≤ ∫ i in (0 : ℝ)..L, u (ci i)) :
    ∀ i ∈ Icc 0 L, ci i = C / L := by
  set m := C / L with hm
  have hm0 : 0 < m := div_pos hC hL
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hU : ContinuousOn (fun i => u (ci i)) (Icc 0 L) := hucont.comp hcc fun i hi => hci i hi
  set g : ℝ → ℝ := fun i => u m + u' m * (ci i - m) - u (ci i) with hg
  have hgc : ContinuousOn g (Icc 0 L) :=
    (continuousOn_const.add (continuousOn_const.mul (hcc.sub continuousOn_const))).sub hU
  have hg0 : ∀ i ∈ Icc 0 L, 0 ≤ g i := by
    intro i hi
    have := RamseyCassKoopmans.concave_support hconc.concaveOn (mem_Ioi.mpr hm0)
      (mem_Ioi.mpr (hci i hi)) (hu m hm0)
    simp only [hg]
    linarith
  have hUi : IntervalIntegrable (fun i => u (ci i)) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hL.le]
  have hcii : IntervalIntegrable ci volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hL.le]
  have hgi : ∫ i in (0 : ℝ)..L, g i =
      L * u m + u' m * ((∫ i in (0 : ℝ)..L, ci i) - L * m) - ∫ i in (0 : ℝ)..L, u (ci i) := by
    simp only [hg]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add
      ((hcii.sub intervalIntegrable_const).const_mul _)) hUi,
      intervalIntegral.integral_add intervalIntegrable_const
      ((hcii.sub intervalIntegrable_const).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hcii intervalIntegrable_const]
    simp
  have hLm : L * m = C := by rw [hm]; field_simp
  have hgle : ∫ i in (0 : ℝ)..L, g i ≤ 0 := by
    rw [hgi]
    have := mul_nonpos_of_nonneg_of_nonpos (hu'pos m hm0).le
      (by linarith : (∫ i in (0 : ℝ)..L, ci i) - L * m ≤ 0)
    linarith
  intro i hi
  by_contra hne
  have hpos : 0 < g i := by
    have := RamseyCassKoopmans.strict_concave_support hconc (mem_Ioi.mpr hm0)
      (mem_Ioi.mpr (hci i hi)) (hu m hm0) hne
    simp only [hg]
    linarith
  have hint_pos : 0 < ∫ i in (0 : ℝ)..L, g i :=
    intervalIntegral.integral_pos hL hgc (fun x hx => hg0 x (Ioc_subset_Icc_self hx)) ⟨i, hi, hpos⟩
  linarith

/-- Acemoglu, Exercise 8.1(2), MS p. 338: with the equal split, the household's objective
`∫ e^{−ρt} L(t)u(C(t)/L(t))` is (8.3) `∫ e^{−(ρ−n)t}u(c)` (`L = e^{nt}`, `C = Lc`), and the
aggregate problem with budget `Ȧ = rA + W − C`, `W = wL`, is solved by `(La, Lc)` exactly when
`(a, c)` maximises (8.3) subject to (8.7) `ȧ = (r − n)a + w − c` and (8.10). -/
theorem exercise_8_1_2 {ρ n a0 : ℝ} {u r w a c : ℝ → ℝ} (hr : Continuous r) :
    (∀ T, household_aggregate_objective ρ n u (fun t => Real.exp (n * t) * c t) T =
      household_objective ρ n u c T) ∧
    (HouseholdAggregateOptimal ρ n u r w a0 (fun t => Real.exp (n * t) * a t)
        (fun t => Real.exp (n * t) * c t) ↔ HouseholdOptimal ρ n u r w a0 a c) :=
  ⟨household_aggregate_objective_eq ρ n u c, household_aggregate_optimal_iff hr⟩

/-- Acemoglu, Exercise 8.3, MS p. 338: a plan satisfying the flow budget (8.7) from `a(0) = a₀`,
with positive continuous consumption, without the no-Ponzi-game condition. -/
structure HouseholdFlowFeasible (n : ℝ) (r w : ℝ → ℝ) (a0 : ℝ) (a c : ℝ → ℝ) : Prop where
  init : a 0 = a0
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t

/-- The debt of the Ponzi scheme of Exercise 8.3 per unit of extra consumption:
`exp(∫_0^t (r − n)) ∫_0^t exp(−∫_0^s (r − n)) ds`, the value at `t` of a unit flow of
borrowing since `0`. -/
noncomputable def household_ponzi (n : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, (r s - n)) * ∫ s in (0 : ℝ)..t, household_discount n r s

/-- The Ponzi debt grows as `ḋ = (r − n)d + 1`, starts at `0`, and its discounted value is
`∫_0^t exp(−∫_0^s (r − n)) ds`. -/
theorem household_ponzi_props {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) :
    household_ponzi n r 0 = 0 ∧
      (∀ t, HasDerivAt (household_ponzi n r) ((r t - n) * household_ponzi n r t + 1) t) ∧
      ∀ t, household_discount n r t * household_ponzi n r t =
        ∫ s in (0 : ℝ)..t, household_discount n r s := by
  have hED : ∀ t, Real.exp (∫ s in (0 : ℝ)..t, (r s - n)) * household_discount n r t = 1 := by
    intro t
    rw [household_discount, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨by simp [household_ponzi], fun t => ?_, fun t => ?_⟩
  · have hE := (household_hasDerivAt_integral (b := fun s => r s - n)
      (hr.sub continuous_const) t).exp
    have hP := household_hasDerivAt_integral (household_discount_continuous (n := n) hr) t
    unfold household_ponzi
    convert hE.mul hP using 1
    rw [hED t]
    ring
  · rw [household_ponzi, ← mul_assoc, mul_comm (household_discount n r t), hED t, one_mul]

/-- Acemoglu, Exercise 8.3, MS p. 338: without the no-Ponzi-game condition every plan is
strictly dominated. If `(a, c)` satisfies the flow budget (8.7) (`r` continuous, `u` concave with
`u' > 0`), then for every `η > 0` the plan that consumes `c + η` and borrows the difference,
`ã(t) = a(t) − η exp(∫_0^t (r−n)) ∫_0^t exp(−∫_0^s (r−n)) ds`, also satisfies (8.7) from the
same `a(0)`, and its truncated objective exceeds that of `(a, c)` by at least a fixed `δ > 0`
from `T = 1` on. -/
theorem exercise_8_3 {ρ n a0 η : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r) (hη : 0 < η)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hf : HouseholdFlowFeasible n r w a0 a c) :
    HouseholdFlowFeasible n r w a0 (fun t => a t - η * household_ponzi n r t)
        (fun t => c t + η) ∧
      ∃ δ > 0, ∀ T, 1 ≤ T →
        household_objective ρ n u c T + δ ≤ household_objective ρ n u (fun t => c t + η) T := by
  obtain ⟨hP0, hPd, -⟩ := household_ponzi_props (n := n) hr
  refine ⟨⟨by simp [hf.init, hP0], fun t ht => by linarith [hf.cpos t ht],
    hf.ccont.add continuousOn_const, fun t ht => ?_⟩, ?_⟩
  · convert (hf.budget t ht).sub ((hPd t).const_mul η) using 1
    ring
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) * (u (c t + η) - u (c t)) with hg
  have hcη : ContinuousOn (fun t => c t + η) (Ici 0) := hf.ccont.add continuousOn_const
  have hU1 : ContinuousOn (fun t => u (c t)) (Ici 0) :=
    hucont.comp hf.ccont fun t ht => hf.cpos t ht
  have hU2 : ContinuousOn (fun t => u (c t + η)) (Ici 0) :=
    hucont.comp hcη fun t ht => (by linarith [hf.cpos t ht] : (0 : ℝ) < c t + η)
  have hE : Continuous fun t : ℝ => Real.exp (-(ρ - n) * t) := by fun_prop
  have hgc : ContinuousOn g (Ici 0) := hE.continuousOn.mul (hU2.sub hU1)
  have hgpos : ∀ t, 0 ≤ t → 0 < g t := by
    intro t ht
    have hc := hf.cpos t ht
    have hs := RamseyCassKoopmans.concave_support hconc (mem_Ioi.mpr (by linarith : 0 < c t + η))
      (mem_Ioi.mpr hc) (hu _ (by linarith))
    have := hu'pos (c t + η) (by linarith)
    exact mul_pos (Real.exp_pos _) (by nlinarith)
  have hsub : ∀ T : ℝ, 0 ≤ T → uIcc 0 T ⊆ Ici 0 := fun T hT => by
    rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
  have hgi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T := fun T hT =>
    (hgc.mono (hsub T hT)).intervalIntegrable
  refine ⟨∫ t in (0 : ℝ)..1, g t, intervalIntegral.integral_pos one_pos
    (hgc.mono Icc_subset_Ici_self) (fun t ht => (hgpos t ht.1.le).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hgpos 0 le_rfl⟩, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hdiff : household_objective ρ n u (fun t => c t + η) T - household_objective ρ n u c T =
      ∫ t in (0 : ℝ)..T, g t := by
    unfold household_objective
    have i2 : IntervalIntegrable (fun t => Real.exp (-(ρ - n) * t) * u (c t + η)) volume 0 T :=
      ((hE.continuousOn.mul hU2).mono (hsub T hT0)).intervalIntegrable
    have i1 : IntervalIntegrable (fun t => Real.exp (-(ρ - n) * t) * u (c t)) volume 0 T :=
      ((hE.continuousOn.mul hU1).mono (hsub T hT0)).intervalIntegrable
    rw [← intervalIntegral.integral_sub i2 i1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg]
    ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hgi 1 zero_le_one)
    ((hgi T hT0).symm.trans (hgi 1 zero_le_one) |>.symm)
  have hrest : 0 ≤ ∫ t in (1 : ℝ)..T, g t :=
    intervalIntegral.integral_nonneg hT fun t ht => (hgpos t (by linarith [ht.1])).le
  linarith

/-- Acemoglu, Exercise 8.3, MS p. 338: the borrowing plan violates the no-Ponzi-game condition
(8.10) whenever the original plan satisfies (8.11): its discounted assets end up below a fixed
negative bound. -/
theorem exercise_8_3_violates_npg {n η : ℝ} {r a : ℝ → ℝ} (hr : Continuous r) (hη : 0 < η)
    (h811 : Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 0)) :
    ∃ η' > 0, ∀ᶠ T in atTop,
      household_discount n r T * (a T - η * household_ponzi n r T) ≤ -η' := by
  obtain ⟨-, -, hDP⟩ := household_ponzi_props (n := n) hr
  have hDc := household_discount_continuous (n := n) hr
  set P1 := ∫ s in (0 : ℝ)..1, household_discount n r s with hP1
  have hP1pos : 0 < P1 := intervalIntegral.integral_pos one_pos hDc.continuousOn
    (fun t _ => (household_discount_pos n r t).le) ⟨0, ⟨le_rfl, zero_le_one⟩,
      household_discount_pos n r 0⟩
  refine ⟨η * P1 / 2, by positivity, ?_⟩
  filter_upwards [h811.eventually (gt_mem_nhds (by positivity : 0 < η * P1 / 2)),
    eventually_ge_atTop 1] with T h1 hT
  have hmono : P1 ≤ ∫ s in (0 : ℝ)..T, household_discount n r s := by
    rw [hP1, ← intervalIntegral.integral_add_adjacent_intervals (hDc.intervalIntegrable 0 1)
      (hDc.intervalIntegrable 1 T)]
    have : 0 ≤ ∫ s in (1 : ℝ)..T, household_discount n r s :=
      intervalIntegral.integral_nonneg hT fun t _ => (household_discount_pos n r t).le
    linarith
  have e : household_discount n r T * (a T - η * household_ponzi n r T) =
      household_discount n r T * a T - η * ∫ s in (0 : ℝ)..T, household_discount n r s := by
    rw [← hDP T]
    ring
  rw [e]
  nlinarith

/-- Acemoglu, Exercise 8.3, MS p. 338: without the no-Ponzi-game condition the household's
problem has no solution: no plan satisfying only the flow budget is (catching-up) at least as
good as every other such plan. -/
theorem exercise_8_3_no_optimum {ρ n a0 : ℝ} {u u' r w : ℝ → ℝ} (hr : Continuous r)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) :
    ¬ ∃ a c, HouseholdFlowFeasible n r w a0 a c ∧ ∀ a' c', HouseholdFlowFeasible n r w a0 a' c' →
      ∀ ε > 0, ∀ᶠ T in atTop,
        household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε := by
  rintro ⟨a, c, hf, hopt⟩
  obtain ⟨hf', δ, hδ, hgain⟩ := exercise_8_3 (ρ := ρ) hr one_pos hconc hu hu'pos hf
  obtain ⟨T, h1, h2⟩ := ((hopt _ _ hf' (δ / 2) (half_pos hδ)).and
    (eventually_ge_atTop 1)).exists
  linarith [hgain T h2]

/-- Acemoglu, Exercise 8.19, MS p. 342: the plan transfer behind Ricardian equivalence. Let
two debt paths satisfy the per-capita government budget `ḃ_i = (r − n)b_i + g − T_i` from the
same `b(0)` and the government's no-Ponzi-game condition `lim b_i exp(−∫(r − n)) = 0`. If
`(a, c)` is feasible for the household under taxes `T₁` (income `w − T₁`), then
`(a − b₁ + b₂, c)` is feasible under `T₂`. -/
theorem household_ricardian_feasible {n a0 : ℝ} {r w g T1 T2 b1 b2 a c : ℝ → ℝ}
    (hb1 : ∀ t, 0 ≤ t → HasDerivAt b1 ((r t - n) * b1 t + g t - T1 t) t)
    (hb2 : ∀ t, 0 ≤ t → HasDerivAt b2 ((r t - n) * b2 t + g t - T2 t) t) (h0 : b1 0 = b2 0)
    (hn1 : Tendsto (fun t => household_discount n r t * b1 t) atTop (𝓝 0))
    (hn2 : Tendsto (fun t => household_discount n r t * b2 t) atTop (𝓝 0))
    (hf : HouseholdFeasible n r (fun t => w t - T1 t) a0 a c) :
    HouseholdFeasible n r (fun t => w t - T2 t) a0 (fun t => a t - b1 t + b2 t) c := by
  refine ⟨by simp [hf.init, h0], hf.cpos, hf.ccont, fun t ht => ?_, fun η hη => ?_⟩
  · convert ((hf.budget t ht).sub (hb1 t ht)).add (hb2 t ht) using 1
    ring
  · have h3 : 0 < η / 3 := by positivity
    filter_upwards [hf.npg (η / 3) h3, hn1.eventually (gt_mem_nhds h3),
      hn2.eventually (lt_mem_nhds (neg_lt_zero.mpr h3))] with T h1 h2 h4
    have e : household_discount n r T * (a T - b1 T + b2 T) = household_discount n r T * a T -
        household_discount n r T * b1 T + household_discount n r T * b2 T := by ring
    rw [e]
    linarith

/-- Acemoglu, Exercise 8.19, MS p. 342 (Ricardian equivalence), with the per-capita government
budget `ḃ = (r − n)b + g − T`. If, under taxes `T₁` with debt `b₁`, consumption `c` and capital
`k` are an equilibrium allocation (the household holding `a = k + b₁` solves its problem at the
prices `r, w`), then under any other admissible taxes `T₂` with debt `b₂` from the same `b(0)`,
the same `c` and `k` are an equilibrium allocation (the household holds `k + b₂`). -/
theorem exercise_8_19 {ρ n k0 b0 : ℝ} {u r w g T1 T2 b1 b2 k c : ℝ → ℝ}
    (hb1 : ∀ t, 0 ≤ t → HasDerivAt b1 ((r t - n) * b1 t + g t - T1 t) t)
    (hb2 : ∀ t, 0 ≤ t → HasDerivAt b2 ((r t - n) * b2 t + g t - T2 t) t)
    (h01 : b1 0 = b0) (h02 : b2 0 = b0)
    (hn1 : Tendsto (fun t => household_discount n r t * b1 t) atTop (𝓝 0))
    (hn2 : Tendsto (fun t => household_discount n r t * b2 t) atTop (𝓝 0))
    (hopt : HouseholdOptimal ρ n u r (fun t => w t - T1 t) (k0 + b0) (fun t => k t + b1 t) c) :
    HouseholdOptimal ρ n u r (fun t => w t - T2 t) (k0 + b0) (fun t => k t + b2 t) c := by
  have e : (fun t => k t + b1 t - b1 t + b2 t) = fun t => k t + b2 t := by funext t; ring
  have hf := household_ricardian_feasible hb1 hb2 (h01.trans h02.symm) hn1 hn2 hopt.1
  simp only [add_sub_cancel_right] at hf
  refine ⟨hf, fun a' c' hf' => hopt.2 (fun t => a' t - b2 t + b1 t) c' ?_⟩
  exact household_ricardian_feasible hb2 hb1 (h02.trans h01.symm) hn2 hn1 hf'

/-- Acemoglu, Exercise 8.19, MS p. 342: with `ḃ = (r − n)b + g − T` (continuous `r, g, T`) and
the government's no-Ponzi-game condition, the present value of taxes equals the initial debt
plus the present value of spending: `∫_0^∞ e^{−∫(r−n)}T = b(0) + ∫_0^∞ e^{−∫(r−n)}g`. -/
theorem exercise_8_19_tax_pv {n PVg : ℝ} {r g T b : ℝ → ℝ} (hr : Continuous r)
    (hg : Continuous g) (hT : Continuous T)
    (hb : ∀ t, 0 ≤ t → HasDerivAt b ((r t - n) * b t + g t - T t) t)
    (hn : Tendsto (fun t => household_discount n r t * b t) atTop (𝓝 0))
    (hPVg : Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount n r t * g t) atTop
      (𝓝 PVg)) :
    Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount n r t * T t) atTop
      (𝓝 (b 0 + PVg)) := by
  have hD := household_discount_continuous (n := n) hr
  have h := ((hPVg.const_add (b 0)).sub hn)
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with S hS
  rw [household_budget_discounted hr hg hT hb hS]
  have hs : ∫ t in (0 : ℝ)..S, household_discount n r t * (g t - T t) =
      (∫ t in (0 : ℝ)..S, household_discount n r t * g t) -
        ∫ t in (0 : ℝ)..S, household_discount n r t * T t := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub ((hD.mul hg).intervalIntegrable _ _)
      ((hD.mul hT).intervalIntegrable _ _)
  rw [hs]
  ring

/-- With `r ≡ 2` and `n = 1`, the discount factor is `e^{−t}`. -/
theorem household_discount_two_one (t : ℝ) :
    household_discount 1 (fun _ => 2) t = Real.exp (-t) := by
  simp only [household_discount, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num

/-- Acemoglu, Exercise 8.19, MS p. 342, as printed: the government budget `ḃ = rb + g − T`
together with the no-Ponzi-game condition at the rate `r − n` does not pin down the present
value of taxes when `n ≠ 0`. With `r = 2`, `n = 1`, `g = 0`: the debt `b₁ ≡ 0` with taxes
`T₁ ≡ 0`, and the debt `b₂(t) = t` with taxes `T₂(t) = 2t − 1`, both satisfy the printed budget
and `lim b e^{−∫(r−n)} = 0`, but the present values of taxes at the household's discount rate
are `0` and `1`. Taxes then change the household's lifetime budget and Ricardian equivalence
fails; with the per-capita budget `ḃ = (r − n)b + g − T` it holds (`exercise_8_19`). -/
theorem exercise_8_19_printed_pv_differs :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * 0 + 0 - 0) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => s) (2 * t + 0 - (2 * t - 1)) t) ∧
      Tendsto (fun t => household_discount 1 (fun _ => 2) t * 0) atTop (𝓝 0) ∧
      Tendsto (fun t => household_discount 1 (fun _ => 2) t * t) atTop (𝓝 0) ∧
      Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount 1 (fun _ => 2) t * 0) atTop
        (𝓝 0) ∧
      Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount 1 (fun _ => 2) t * (2 * t - 1))
        atTop (𝓝 1) := by
  have hte : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  refine ⟨fun t => by simpa using hasDerivAt_const t (0 : ℝ), fun t => ?_, by simp, ?_,
    by simp, ?_⟩
  · convert hasDerivAt_id t using 1
    · rfl
    · ring
  · simp only [household_discount_two_one]
    simpa [mul_comm] using hte
  · have hval : ∀ S, ∫ t in (0 : ℝ)..S, household_discount 1 (fun _ => 2) t * (2 * t - 1) =
        1 - (2 * S + 1) * Real.exp (-S) := by
      intro S
      simp only [household_discount_two_one]
      have hd : ∀ x ∈ uIcc (0 : ℝ) S, HasDerivAt (fun t => -((2 * t + 1) * Real.exp (-t)))
          (Real.exp (-x) * (2 * x - 1)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        convert (h1.mul h2).neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t) * (2 * t - 1)).intervalIntegrable
          _ _)]
      simp
      ring
    simp only [hval]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hte.const_mul 2).add he)
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr fun S => ?_
    ring

/-- Acemoglu, Exercise 8.20, MS p. 342: in the small open economy the domestic rental rate is
pinned by the world rate, `f'(k) − δ = r*`; with `f'` strictly decreasing, capital equals `k*`
(`f'(k*) = r* + δ`) at every date, so it jumps to `k*` at once, financed by foreign
borrowing. -/
theorem exercise_8_20_capital {f' k : ℝ → ℝ} {rstar δ kstar : ℝ}
    (hanti : StrictAntiOn f' (Ioi 0)) (hks : 0 < kstar) (hfk : f' kstar = rstar + δ)
    (hk : ∀ t, 0 ≤ t → 0 < k t) (hR : ∀ t, 0 ≤ t → f' (k t) - δ = rstar) :
    ∀ t, 0 ≤ t → k t = kstar := fun t ht =>
  hanti.injOn (mem_Ioi.mpr (hk t ht)) (mem_Ioi.mpr hks) (by rw [hfk]; linarith [hR t ht])

/-- Acemoglu, Exercise 8.20, MS p. 342: with CRRA utility (`ε_u = θ > 0`) and the world rate
`r*`, consumption follows `ċ = c(r* − ρ)/θ`; it is constant (a steady state) if and only if
`r* = ρ`. -/
theorem exercise_8_20_steady_state {ρ θ rstar : ℝ} {c : ℝ → ℝ} (hθ : 0 < θ) (hc0 : 0 < c 0)
    (h814 : ∀ t, 0 ≤ t → HasDerivAt c (c t * ((rstar - ρ) / θ)) t) :
    (∀ t, 0 ≤ t → c t = c 0) ↔ rstar = ρ := by
  have hpath : ∀ t, 0 ≤ t → c t = c 0 * Real.exp ((rstar * t - ρ * t) / θ) := by
    intro t ht
    have := household_consumption_path_crra (r := fun _ => rstar) continuous_const h814 ht
    simpa [mul_comm] using this
  constructor
  · intro h
    have h1 := (hpath 1 zero_le_one).symm.trans (h 1 zero_le_one)
    have h2 : Real.exp ((rstar * 1 - ρ * 1) / θ) = 1 := by
      have := mul_left_cancel₀ hc0.ne' (h1.trans (mul_one (c 0)).symm)
      exact this
    rw [Real.exp_eq_one_iff] at h2
    have : rstar * 1 - ρ * 1 = 0 := by
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact h
      · exact absurd h hθ.ne'
    linarith
  · intro h t ht
    rw [hpath t ht, h, sub_self, zero_div, Real.exp_zero, mul_one]

/-- Acemoglu, Exercise 8.20, MS p. 342, as printed ("characterize the steady state equilibrium"
with an arbitrary world rate): if `r* ≠ ρ` there is no steady state, because no positive
consumption path satisfying the Euler equation is constant. -/
theorem exercise_8_20_printed_false {ρ θ rstar : ℝ} (hθ : 0 < θ) (hne : rstar ≠ ρ) :
    ¬ ∃ c : ℝ → ℝ, 0 < c 0 ∧ (∀ t, 0 ≤ t → HasDerivAt c (c t * ((rstar - ρ) / θ)) t) ∧
      ∀ t, 0 ≤ t → c t = c 0 := by
  rintro ⟨c, hc0, h814, hconst⟩
  exact hne ((exercise_8_20_steady_state hθ hc0 h814).1 hconst)

/-- Acemoglu, Exercise 8.20, MS p. 342, with `r* = ρ > 0`, `n = 0`: at the world rate the
domestic wage is `w* = f(k*) − k*f'(k*)` with `f'(k*) = ρ + δ`. A household with initial
assets `a(0)` (its capital `k(0)`) keeps its assets constant and consumes
`c* = w* + ρa(0) > 0` for ever, which is optimal (against every plan satisfying (8.10)). Its
net foreign position `a(0) − k*` is constant: a country starting with `k(0) < k*` borrows
`k* − k(0)` at once and never repays it, servicing the debt by paying `ρ(k* − k(0))` each
period out of output: `c* = f(k*) − δk* − ρ(k* − a(0))`. -/
theorem exercise_8_20 {ρ δ kstar a0 : ℝ} {u u' f f' : ℝ → ℝ} (hρ : 0 < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hfk : f' kstar = ρ + δ)
    (hc : 0 < f kstar - kstar * f' kstar + ρ * a0) :
    HouseholdOptimal ρ 0 u (fun _ => ρ) (fun _ => f kstar - kstar * f' kstar) a0 (fun _ => a0)
        (fun _ => f kstar - kstar * f' kstar + ρ * a0) ∧
      f kstar - kstar * f' kstar + ρ * a0 = f kstar - δ * kstar - ρ * (kstar - a0) := by
  have hid : f kstar - kstar * f' kstar + ρ * a0 = f kstar - δ * kstar - ρ * (kstar - a0) := by
    rw [hfk]; ring
  set cs := f kstar - kstar * f' kstar + ρ * a0
  refine ⟨(household_sufficiency (ρ := ρ) (n := 0) (a := fun _ => a0) (r := fun _ => ρ)
    (w := fun _ => f kstar - kstar * f' kstar) (μ := fun _ => u' cs) continuous_const hconc hu
    hu'pos rfl (fun _ _ => hc) continuousOn_const (fun t _ => ?_) (fun _ _ => rfl)
    (fun t _ => ?_) ?_).2, hid⟩
  · convert hasDerivAt_const t a0 using 1
    simp only [cs]
    ring
  · convert hasDerivAt_const t (u' cs) using 1
    ring
  · have := ((AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hρ).mul_const (u' cs)).mul_const a0
    simpa using this

end HouseholdExercises

end Acemoglu.NeoclassicalGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Transitional dynamics: the global saddle path with disinvestment (Acemoglu §8.5)

Acemoglu, *Introduction to Modern Economic Growth*, §8.5, MS pp. 320–323.

**Proposition 8.4 for every `k(0) > 0`, disinvestment allowed** (`proposition_8_4`).
EconomicGrowth's `cass_general_dynamic` proves Cass's theorem under irreversible investment
`c ≤ f(k)`; AKMM's `ramseySaddle_path` gets the book's (unconstrained) saddle path where the
Cass optimum happens to invest strictly (`k(0) ≤ k*` and a bounded slice above). Here the
gap is closed for every `k(0) > 0` under Acemoglu's Assumption 3, which includes `u'(∞) = 0`.

*Route.* Tilt the technology: `f̃ = f + B h_K`, `m̃ = m + B`, with `h_K` a smooth concave function
equal to `k` on `[0, K]` whose slope falls to `0` beyond `K` (`saddle_h`, built from Mathlib's
smooth transition function). On `[0, K]` the tilted resource equation `k̇ = f̃(k) − m̃k − c` is
the original one, while the tilted irreversibility constraint `c ≤ f(k) + Bk` allows
disinvestment up to `Bk`. The tilted economy satisfies the Cass assumptions
(`saddle_tilt_primitives`) and has the same steady state (`saddle_tilt_steady`), so
EconomicGrowth's certified optimum exists in it. `saddle_tilt_interior`: for `B` large, the
constraint never binds. A date with zero tilted investment means `c ≥ BL`; the costate obeys
`q̇ ≤ (d + m) q` (Gronwall), so `u'(c) ≤ u'(BL) e^{(d+m)t}` stays tiny (here `u'(∞) = 0`
is used) and consumption exceeds `f(K) + 1` for a time `K`, exhausting capital: a contradiction.
Hence the path solves the unconstrained first-order system (`saddle_exists`), is catching-up
optimal against every path with disinvestment (`saddle_catchingUp_of_solution`, AKMM
`mangasarian_planner`) and is the unique such solution (`saddle_eq_of_catchingUp`: the average
of two optima is strictly better).

Also: the linearisation, its two real eigenvalues of opposite sign
(`saddle_linearization_eigenvalues`), the identification of the stable one with
EconomicGrowth's exact speed `β*` (`saddle_stable_root_eq_speed`), Exercise 8.11
(`exercise_8_11`, `exercise_8_11_speed`), and the non-vacuity instance
(`proposition_8_4_hypotheses_cobbDouglas_crra`).

Notation: EconomicGrowth's `(d, m)` is Acemoglu's `(ρ − n, n + δ)`. The transversality
condition is stated in costate form `e^{−(ρ−n)t}u'(c(t))k(t) → 0`, which is the book's form
`k(t) exp(−∫₀ᵗ (f'(k) − δ − n)) → 0` up to the positive constant `u'(c(0))`.
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans

/-- The slope of the tilt: `1` up to `K`, falling smoothly to `0` on `[K, K + 1]`. -/
noncomputable def saddle_g (K s : ℝ) : ℝ := 1 - Real.smoothTransition (s - K)

/-- The tilt `h_K(k) = ∫₀ᵏ g_K`: equal to `k` on `[0, K]`, concave, with slope tending to `0`. -/
noncomputable def saddle_h (K k : ℝ) : ℝ := ∫ s in (0 : ℝ)..k, saddle_g K s

/-- The tilted technology `f(k) + B h_K(k)`. -/
noncomputable def saddle_tilt (f : ℝ → ℝ) (B K k : ℝ) : ℝ := f k + B * saddle_h K k

theorem saddle_g_contDiff (K : ℝ) : ContDiff ℝ 2 (saddle_g K) := by
  unfold saddle_g
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem saddle_g_continuous (K : ℝ) : Continuous (saddle_g K) :=
  (saddle_g_contDiff K).continuous

theorem saddle_g_eq_one {K s : ℝ} (hs : s ≤ K) : saddle_g K s = 1 := by
  simp [saddle_g, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)]

theorem saddle_g_eq_zero {K s : ℝ} (hs : K + 1 ≤ s) : saddle_g K s = 0 := by
  simp [saddle_g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - K)]

theorem saddle_g_nonneg (K s : ℝ) : 0 ≤ saddle_g K s := by
  simp only [saddle_g]
  linarith [Real.smoothTransition.le_one (s - K)]

theorem saddle_g_antitone (K : ℝ) : Antitone (saddle_g K) := by
  intro x y hxy
  simp only [saddle_g]
  linarith [Real.smoothTransition.monotone (by linarith : x - K ≤ y - K)]

theorem saddle_h_hasDerivAt (K k : ℝ) : HasDerivAt (saddle_h K) (saddle_g K k) k :=
  ((saddle_g_continuous K).integral_hasStrictDerivAt 0 k).hasDerivAt

theorem saddle_h_deriv (K : ℝ) : deriv (saddle_h K) = saddle_g K :=
  funext fun k => (saddle_h_hasDerivAt K k).deriv

theorem saddle_h_eq {K k : ℝ} (hK : 0 ≤ K) (hk : k ≤ K) : saddle_h K k = k := by
  have h : ∫ s in (0 : ℝ)..k, saddle_g K s = ∫ _ in (0 : ℝ)..k, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => saddle_g_eq_one ?_
    rcases mem_uIcc.mp hs with h | h
    · exact h.2.trans hk
    · exact h.2.trans hK
  simp [saddle_h, h]

theorem saddle_h_concave (K : ℝ) : ConcaveOn ℝ univ (saddle_h K) :=
  Antitone.concaveOn_univ_of_deriv (fun k => (saddle_h_hasDerivAt K k).differentiableAt)
    (by rw [saddle_h_deriv]; exact saddle_g_antitone K)

variable {f U : ℝ → ℝ} {d m : ℝ}

theorem saddle_tilt_hasDerivAt (P : CassPrimitives f U d m) (B K : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (saddle_tilt f B K) (deriv f k + B * saddle_g K k) k :=
  (P.f_diff k hk).hasDerivAt.add ((saddle_h_hasDerivAt K k).const_mul B)

theorem saddle_tilt_deriv_eventually (P : CassPrimitives f U d m) (B K : ℝ) {k : ℝ}
    (hk : 0 < k) :
    deriv (saddle_tilt f B K) =ᶠ[𝓝 k] fun x => deriv f x + B * saddle_g K x := by
  filter_upwards [Ioi_mem_nhds hk] with x hx
  exact (saddle_tilt_hasDerivAt P B K hx).deriv

/-- The tilted economy `(f + B h_K, U, d, m + B)` satisfies the Cass assumptions. -/
theorem saddle_tilt_primitives (P : CassPrimitives f U d m) {B : ℝ} (hB : 0 < B) (K : ℝ) :
    CassPrimitives (saddle_tilt f B K) U d (m + B) := by
  have hgd : Differentiable ℝ (saddle_g K) :=
    (saddle_g_contDiff K).differentiable (by norm_num)
  have hgdc : Continuous (deriv (saddle_g K)) :=
    (saddle_g_contDiff K).continuous_deriv (by norm_num)
  have hD2 : ∀ k, 0 < k → deriv (deriv (saddle_tilt f B K)) k =
      deriv (deriv f) k + B * deriv (saddle_g K) k := by
    intro k hk
    rw [(saddle_tilt_deriv_eventually P B K hk).deriv_eq]
    exact (((P.f_second k hk).hasDerivAt).add
      ((hgd k).hasDerivAt.const_mul B)).deriv
  refine ⟨P.d_pos, add_pos P.m_pos hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.U_conc, P.U_diff,
    P.U_prime_pos, P.U_second, P.U_second_cont, P.U_second_neg, P.U_inada0⟩
  · have hh : ConcaveOn ℝ (Ici 0) (fun k => B * saddle_h K k) := by
      have := ((saddle_h_concave K).subset (subset_univ _) (convex_Ici 0)).smul hB.le
      simpa [smul_eq_mul] using this
    exact P.f_conc.add_concaveOn hh
  · simp [saddle_tilt, saddle_h, P.f_zero]
  · exact fun k hk => (saddle_tilt_hasDerivAt P B K hk).differentiableAt
  · have hc : ContinuousOn (fun x => deriv f x + B * saddle_g K x) (Ioi 0) :=
      P.f_prime_cont.add (continuousOn_const.mul (saddle_g_continuous K).continuousOn)
    exact hc.congr fun k hk => (saddle_tilt_hasDerivAt P B K hk).deriv
  · intro k hk
    rw [(saddle_tilt_hasDerivAt P B K hk).deriv]
    exact add_pos_of_pos_of_nonneg (P.f_prime_pos k hk) (mul_nonneg hB.le (saddle_g_nonneg K k))
  · intro k hk
    exact ((P.f_second k hk).add ((hgd k).const_mul B)).congr_of_eventuallyEq
      (saddle_tilt_deriv_eventually P B K hk)
  · have hc : ContinuousOn (fun x => deriv (deriv f) x + B * deriv (saddle_g K) x) (Ioi 0) :=
      P.f_second_cont.add (continuousOn_const.mul hgdc.continuousOn)
    exact hc.congr hD2
  · refine tendsto_atTop_mono' _ ?_ P.f_inada0
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [(saddle_tilt_hasDerivAt P B K hk).deriv]
    linarith [mul_nonneg hB.le (saddle_g_nonneg K k)]
  · refine P.f_inadaTop.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1), eventually_gt_atTop (0 : ℝ)] with k hk hk0
    rw [(saddle_tilt_hasDerivAt P B K hk0).deriv, saddle_g_eq_zero hk]
    ring


/-- A certified Cass path stays between its initial stock and the steady state. -/
theorem saddle_capital_between (P : CassPrimitives f U d m) {a : FeasiblePath f m}
    {q : ℝ → ℝ} (hc : CassCertificate f U d m a q) {t : ℝ} (ht : 0 ≤ t) :
    min (a.capital 0) (cassSteady P) ≤ a.capital t ∧
      a.capital t ≤ max (a.capital 0) (cassSteady P) := by
  obtain ⟨hk, -, hbelow, habove, hconst⟩ := hc.dynamics P
  rcases lt_trichotomy (a.capital 0) (cassSteady P) with hlt | heq | hgt
  · have hM := (hbelow hlt).1.monotoneOn
    refine ⟨(min_le_left _ _).trans (hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht),
      le_trans ?_ (le_max_right _ _)⟩
    refine ge_of_tendsto hk ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hM (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hs)) hs
  · rw [(hconst heq t ht).1, heq]
    simp
  · have hA := (habove hgt).1.antitoneOn
    refine ⟨le_trans (min_le_right _ _) ?_,
      (hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans (le_max_left _ _)⟩
    refine le_of_tendsto hk ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hA (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hs)) hs

/-- Output is positive at positive capital: `f(k) ≥ f'(k) k > 0`. -/
theorem saddle_f_pos (P : CassPrimitives f U d m) {k : ℝ} (hk : 0 < k) : 0 < f k := by
  have h := concave_support P.f_conc.concaveOn (mem_Ici.mpr hk.le) (mem_Ici.mpr le_rfl)
    (P.f_diff k hk).hasDerivAt
  rw [P.f_zero] at h
  nlinarith [P.f_prime_pos k hk]

/-- Output is increasing on `[0, ∞)`. -/
theorem saddle_f_mono (P : CassPrimitives f U d m) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    f x ≤ f y := by
  have h := concave_support P.f_conc.concaveOn (mem_Ici.mpr (hx.le.trans hxy))
    (mem_Ici.mpr hx.le) (P.f_diff y (hx.trans_le hxy)).hasDerivAt
  nlinarith [P.f_prime_pos y (hx.trans_le hxy)]


/-- The steady state of the tilted economy is the original one when `k* ≤ K`. -/
theorem saddle_tilt_steady (P : CassPrimitives f U d m) {B : ℝ} (hB : 0 < B) {K : ℝ}
    (hK : cassSteady P ≤ K) : cassSteady (saddle_tilt_primitives P hB K) = cassSteady P := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  refine cassSteady_eq _ hks ?_
  rw [(saddle_tilt_hasDerivAt P B K hks).deriv, saddle_g_eq_one hK, hks']
  ring

/-- **The key estimate.** With `u'(∞) = 0`, for a large enough tilt `B` the certified optimum of
the tilted economy from `k₀` invests strictly at every date: a date with zero investment would
force consumption so high, for so long, that capital would be exhausted. -/
theorem saddle_tilt_eq {B K k : ℝ} (hK0 : 0 ≤ K) (hk : k ≤ K) :
    saddle_tilt f B K k = f k + B * k := by
  simp only [saddle_tilt, saddle_h_eq hK0 hk]

theorem saddle_tilt_deriv_eq (P : CassPrimitives f U d m) (B : ℝ) {K k : ℝ} (hk : 0 < k)
    (hkK : k ≤ K) : deriv (saddle_tilt f B K) k = deriv f k + B := by
  rw [(saddle_tilt_hasDerivAt P B K hk).deriv, saddle_g_eq_one hkK]
  ring

/-- **The global saddle path with disinvestment allowed.** Under the Cass assumptions and
`u'(∞) = 0`, from every `k₀ > 0` there is a solution of the planner's first-order system
(`k̇ = f(k) − mk − c`, `μ = e^{−dt}u'(c)`, `μ̇ = −μ(f'(k) − m)`) with positive capital, the
transversality condition, the Euler equation `ċ = −(u'/u'')(c)(f'(k) − (d + m))`, converging to
`(k*, c*)`, monotonically in both coordinates. It is the certified optimum of a tilted economy
(`saddle_tilt_interior`) in which the irreversibility constraint never binds. -/
theorem saddle_tilt_interior (P : CassPrimitives f U d m)
    (hUtop : Tendsto (deriv U) atTop (𝓝 0)) {k0 : ℝ} (hk0 : 0 < k0) :
    ∃ B, ∃ hB : 0 < B, ∃ a : FeasiblePath (saddle_tilt f B (max k0 (cassSteady P) + 1)) (m + B),
      ∃ q : ℝ → ℝ, a.capital 0 = k0 ∧
        CassCertificate (saddle_tilt f B (max k0 (cassSteady P) + 1)) U d (m + B) a q ∧
        (∀ t, 0 ≤ t → 0 < a.investment t) ∧
        cassSteady (saddle_tilt_primitives P hB (max k0 (cassSteady P) + 1)) = cassSteady P := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  set ks := cassSteady P
  set K := max k0 ks with hKdef
  set L := min k0 ks with hLdef
  have hL : 0 < L := lt_min hk0 hks
  have hK0 : 0 ≤ K := hk0.le.trans (le_max_left _ _)
  have hKpos : 0 < K := hk0.trans_le (le_max_left _ _)
  have hLK : L ≤ K := (min_le_left _ _).trans (le_max_left _ _)
  set cbar := f K + 1 with hcbar
  have hcbar0 : 0 < cbar := by linarith [saddle_f_pos P hKpos]
  set Λ := d + m with hΛ
  have hΛ0 : 0 ≤ Λ := (add_pos P.d_pos P.m_pos).le
  set ε := deriv U cbar * Real.exp (-(Λ * K)) with hεdef
  have hε : 0 < ε := mul_pos (P.U_prime_pos cbar hcbar0) (Real.exp_pos _)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hUtop.eventually (gt_mem_nhds hε))
  set B := (|X| + cbar + 1) / L with hBdef
  have hB : 0 < B := div_pos (by positivity) hL
  have hBL : B * L = |X| + cbar + 1 := by rw [hBdef]; field_simp
  have hUBL : deriv U (B * L) < ε := hX _ (by rw [hBL]; linarith [le_abs_self X])
  have hBLpos : 0 < B * L := mul_pos hB hL
  set P' := saddle_tilt_primitives P hB (K + 1)
  have hsteady : cassSteady P' = ks :=
    saddle_tilt_steady P hB ((le_max_right k0 ks).trans (by linarith))
  obtain ⟨a, q, h0, hc⟩ := exists_certified P' hk0
  refine ⟨B, hB, a, q, h0, hc, ?_, hsteady⟩
  have hbd : ∀ t, 0 ≤ t → L ≤ a.capital t ∧ a.capital t ≤ K := fun t ht => by
    have h := saddle_capital_between P' hc ht
    rwa [h0, hsteady] at h
  have hkpos : ∀ t, 0 ≤ t → 0 < a.capital t := fun t ht => hL.trans_le (hbd t ht).1
  have hfeq : ∀ t, 0 ≤ t →
      saddle_tilt f B (K + 1) (a.capital t) = f (a.capital t) + B * a.capital t :=
    fun t ht => saddle_tilt_eq (by linarith) (by linarith [(hbd t ht).2])
  have hfd : ∀ t, 0 ≤ t →
      deriv (saddle_tilt f B (K + 1)) (a.capital t) = deriv f (a.capital t) + B :=
    fun t ht => saddle_tilt_deriv_eq P B (hkpos t ht) (by linarith [(hbd t ht).2])
  have hkd : ∀ t, 0 ≤ t → HasDerivAt a.capital
      (f (a.capital t) - m * a.capital t - a.consumption t) t := fun t ht => by
    have h := a.hasDerivAt_capital' ht
    rw [hfeq t ht] at h
    convert h using 1
    ring
  have hUanti := AKMM.ContinuousTime.ramseyPhase_uprime_anti P
  -- a date with zero investment has huge consumption
  have hcorner : ∀ s, 0 ≤ s → a.investment s = 0 → B * L ≤ a.consumption s := fun s hs hz => by
    have hr := a.resource s hs
    rw [hz, hfeq s hs] at hr
    have := mul_le_mul_of_nonneg_left (hbd s hs).1 hB.le
    linarith [saddle_f_pos P (hkpos s hs)]
  intro t1 ht1
  by_contra hz
  have hz0 : a.investment t1 = 0 := le_antisymm (not_lt.mp hz) (hc.investment_nonneg t1 ht1)
  have hq1 : q t1 < ε := by
    have hw := hc.wedge t1 ht1
    have hanti := hUanti.antitoneOn (mem_Ioi.mpr hBLpos)
      (mem_Ioi.mpr (a.consumption_pos t1 ht1)) (hcorner t1 ht1 hz0)
    linarith
  -- Gronwall: `q(s) ≤ q(t₁) e^{Λ (s - t₁)}`
  have hφd : ∀ s, 0 ≤ s → HasDerivAt (fun x => Real.exp (-(Λ * x)) * q x)
      (Real.exp (-(Λ * s)) * ((d + (m + B)) * q s - deriv U (a.consumption s) *
        deriv (saddle_tilt f B (K + 1)) (a.capital s)) + Real.exp (-(Λ * s)) * (-Λ) * q s) s :=
    fun s hs => by
      have he : HasDerivAt (fun x => Real.exp (-(Λ * x))) (Real.exp (-(Λ * s)) * (-Λ)) s := by
        have h1 : HasDerivAt (fun x : ℝ => -(Λ * x)) (-Λ) s := by
          simpa using ((hasDerivAt_id s).const_mul Λ).fun_neg
        exact h1.exp
      convert he.mul (hc.costate s hs) using 1
      ring
  have hgron : ∀ s, t1 ≤ s → Real.exp (-(Λ * s)) * q s ≤ Real.exp (-(Λ * t1)) * q t1 := by
    have hanti : AntitoneOn (fun x => Real.exp (-(Λ * x)) * q x) (Ici t1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici t1)
        (HasDerivAt.continuousOn fun s hs => hφd s (ht1.trans hs))
        (fun s hs => (hφd s (ht1.trans (interior_subset hs))).differentiableAt
          |>.differentiableWithinAt) fun s hs => ?_
      have hs0 : 0 ≤ s := ht1.trans (interior_subset hs)
      rw [(hφd s hs0).deriv, hfd s hs0]
      have hw := hc.wedge s hs0
      have hq0 := hc.price_nonneg s hs0
      have hfp := P.f_prime_pos _ (hkpos s hs0)
      have he := Real.exp_pos (-(Λ * s))
      have key : (d + (m + B)) * q s - deriv U (a.consumption s) * (deriv f (a.capital s) + B)
          - Λ * q s ≤ 0 := by
        rw [hΛ]; nlinarith
      nlinarith
    exact fun s hs => hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hwin : ∀ s, t1 ≤ s → s ≤ t1 + K → q s < deriv U cbar := by
    intro s hs1 hs2
    have h := hgron s hs1
    have hq0 := hc.price_nonneg t1 ht1
    have hexp : Real.exp (-(Λ * t1)) = Real.exp (-(Λ * s)) * Real.exp (Λ * (s - t1)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, mul_assoc] at h
    have hqs : q s ≤ Real.exp (Λ * (s - t1)) * q t1 :=
      le_of_mul_le_mul_left h (Real.exp_pos _)
    have hle : Real.exp (Λ * (s - t1)) ≤ Real.exp (Λ * K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hΛ0)
    have hεe : ε * Real.exp (Λ * K) = deriv U cbar := by
      rw [hεdef, mul_assoc, ← Real.exp_add]; simp
    calc q s ≤ Real.exp (Λ * (s - t1)) * q t1 := hqs
      _ ≤ Real.exp (Λ * K) * q t1 := mul_le_mul_of_nonneg_right hle hq0
      _ < Real.exp (Λ * K) * ε := mul_lt_mul_of_pos_left hq1 (Real.exp_pos _)
      _ = deriv U cbar := by rw [mul_comm]; exact hεe
  have hcbig : ∀ s, t1 ≤ s → s ≤ t1 + K → cbar < a.consumption s := by
    intro s hs1 hs2
    have hs0 : 0 ≤ s := ht1.trans hs1
    by_contra hle
    push Not at hle
    have h1 := hUanti.antitoneOn (mem_Ioi.mpr (a.consumption_pos s hs0)) (mem_Ioi.mpr hcbar0) hle
    have hlt : q s - deriv U (a.consumption s) ≠ 0 := by linarith [hwin s hs1 hs2]
    have hzs : a.investment s = 0 := (mul_eq_zero.mp (hc.slack s hs0)).resolve_left hlt
    have := hcorner s hs0 hzs
    rw [hBL] at this
    linarith [abs_nonneg X]
  -- capital falls at rate at least one on `[t₁, t₁ + K]`
  have hψd : ∀ s, 0 ≤ s → HasDerivAt (fun x => a.capital x + x)
      (f (a.capital s) - m * a.capital s - a.consumption s + 1) s :=
    fun s hs => (hkd s hs).add (hasDerivAt_id s)
  have hψ : AntitoneOn (fun x => a.capital x + x) (Icc t1 (t1 + K)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (HasDerivAt.continuousOn fun s hs => hψd s (ht1.trans hs.1))
      (fun s hs => (hψd s (ht1.trans (interior_subset hs).1)).differentiableAt
        |>.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs0 : 0 ≤ s := ht1.trans hs.1.le
    rw [(hψd s hs0).deriv]
    have hfK := saddle_f_mono P (hkpos s hs0) (hbd s hs0).2
    have hmk := mul_pos P.m_pos (hkpos s hs0)
    linarith [hcbig s hs.1.le hs.2.le]
  have h := hψ (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    (by linarith : t1 ≤ t1 + K)
  simp only at h
  have := hkpos (t1 + K) (by linarith)
  linarith [(hbd t1 ht1).2]


theorem saddle_exists (P : CassPrimitives f U d m)
    (hUtop : Tendsto (deriv U) atTop (𝓝 0)) {k0 : ℝ} (hk0 : 0 < k0) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧ AKMM.ContinuousTime.ramseyPhaseSolution f U d m k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      (k0 = cassSteady P → ∀ t, 0 ≤ t → k t = cassSteady P ∧ c t = cassSteadyConsumption P) ∧
      (∀ t, 0 < t → HasDerivAt c
        (-(deriv U (c t)) / deriv (deriv U) (c t) * (deriv f (k t) - (d + m))) t) ∧
      (deriv (deriv f) (cassSteady P) < 0 → k0 ≠ cassSteady P →
        Tendsto (fun t => (f (k t) - m * k t - c t) / (k t - cassSteady P)) atTop
          (𝓝 (-cassSpeed P)) ∧
        Tendsto (fun t => Real.log |k t - cassSteady P| / t) atTop (𝓝 (-cassSpeed P)) ∧
        Tendsto (fun t => Real.log |c t - cassSteadyConsumption P| / t) atTop
          (𝓝 (-cassSpeed P))) := by
  obtain ⟨B, hB, a, q, h0, hc, hint, hsteady⟩ := saddle_tilt_interior P hUtop hk0
  set P' := saddle_tilt_primitives P hB ((max k0 (cassSteady P) + 1))
  have hK0 : 0 ≤ (max k0 (cassSteady P) + 1) := by linarith [le_max_left k0 (cassSteady P)]
  have hbd : ∀ t, 0 ≤ t → a.capital t ≤ (max k0 (cassSteady P) + 1) := fun t ht => by
    have h := (saddle_capital_between P' hc ht).2
    rw [h0, hsteady] at h
    linarith
  have hkpos : ∀ t, 0 ≤ t → 0 < a.capital t := hc.capital_pos
  have hqU : ∀ t, 0 ≤ t → q t = deriv U (a.consumption t) := fun t ht => by
    have h := hc.slack t ht
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h (hint t ht).ne'
  have hkd : ∀ t, 0 ≤ t → HasDerivAt a.capital
      (f (a.capital t) - m * a.capital t - a.consumption t) t := fun t ht => by
    have h := a.hasDerivAt_capital' ht
    rw [saddle_tilt_eq hK0 (hbd t ht)] at h
    convert h using 1
    ring
  have hks := cassSteady_spec P
  have hcssP : cassSteadyConsumption P' = cassSteadyConsumption P := by
    simp only [cassSteadyConsumption]
    rw [hsteady, saddle_tilt_eq hK0 (by linarith [le_max_right k0 (cassSteady P)])]
    ring
  have hf2eq : deriv (deriv (saddle_tilt f B (max k0 (cassSteady P) + 1))) (cassSteady P) =
      deriv (deriv f) (cassSteady P) := by
    rw [(saddle_tilt_deriv_eventually P B _ hks.1).deriv_eq]
    have hg : saddle_g (max k0 (cassSteady P) + 1) =ᶠ[𝓝 (cassSteady P)] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (by linarith [le_max_right k0 (cassSteady P)] :
        cassSteady P < max k0 (cassSteady P) + 1)] with x hx
      exact saddle_g_eq_one hx.le
    have hgd : HasDerivAt (saddle_g (max k0 (cassSteady P) + 1)) 0 (cassSteady P) :=
      (hasDerivAt_const _ _).congr_of_eventuallyEq hg
    have h := ((P.f_second _ hks.1).hasDerivAt).fun_add (hgd.const_mul B)
    rw [h.deriv]
    ring
  have hspeed : cassSpeed P' = cassSpeed P := by
    simp only [cassSpeed, cassCurvature]
    rw [hsteady, hcssP, hf2eq]
  have hrate : deriv (deriv f) (cassSteady P) < 0 → k0 ≠ cassSteady P →
      Tendsto (fun t => (f (a.capital t) - m * a.capital t - a.consumption t) /
        (a.capital t - cassSteady P)) atTop (𝓝 (-cassSpeed P)) ∧
      Tendsto (fun t => Real.log |a.capital t - cassSteady P| / t) atTop (𝓝 (-cassSpeed P)) ∧
      Tendsto (fun t => Real.log |a.consumption t - cassSteadyConsumption P| / t) atTop
        (𝓝 (-cassSpeed P)) := by
    intro hf2 hne
    have hf2' : deriv (deriv (saddle_tilt f B (max k0 (cassSteady P) + 1))) (cassSteady P') < 0 :=
      by rw [hsteady, hf2eq]; exact hf2
    have hne' : a.capital 0 ≠ cassSteady P' := by rw [h0, hsteady]; exact hne
    have h1 := speed_tendsto P' hf2' hc hne'
    have h2 := capital_rate P' hf2' hc hne'
    have h3 := consumption_rate P' hf2' hc hne'
    rw [hspeed, hsteady] at h1 h2
    rw [hspeed, hcssP] at h3
    refine ⟨h1.congr' ?_, h2, h3⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [saddle_tilt_eq hK0 (hbd t ht)]
    ring
  obtain ⟨hk, hcon, hbelow, habove, hconst⟩ := hc.dynamics P'
  have hcss : saddle_tilt f B ((max k0 (cassSteady P) + 1)) (cassSteady P) -
      (m + B) * cassSteady P =
      cassSteadyConsumption P := by
    rw [saddle_tilt_eq hK0 (by linarith [le_max_right k0 (cassSteady P)]), cassSteadyConsumption]
    ring
  rw [hsteady] at hk hcon hbelow habove hconst
  rw [hcss] at hcon hconst
  rw [h0] at hbelow habove hconst
  refine ⟨a.capital, a.consumption, fun t => discount d t * q t, h0,
    ⟨a.consumption_pos, a.consumption_continuous, hkd, fun t ht => ?_, fun t ht => ?_⟩,
    hkpos, ?_, hk, hcon, hbelow, habove, ?_, fun t ht => ?_, hrate⟩
  · simp only [discount]
    rw [hqU t ht]
  · have h := hasDerivAt_discounted_costate (hc.costate t ht)
    convert h using 1
    rw [saddle_tilt_deriv_eq P B (hkpos t ht) (hbd t ht), ← hqU t ht]
    ring
  · have h := hc.transversality.mul hk
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp only [discount]
    rw [hqU T hT]
  · intro heq t ht
    exact hconst heq t ht
  · rcases eq_or_ne k0 (cassSteady P) with heq | hne
    · have hct : a.consumption =ᶠ[𝓝 t] fun _ => cassSteadyConsumption P := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (hconst heq s (le_of_lt hs)).2
      have hkt := (hconst heq t ht.le).1
      rw [hkt, hks.2, sub_self, mul_zero]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hct
    · have h := hc.hasDerivAt_consumption P' (by rw [h0, hsteady]; exact hne) le_rfl hint ht
      convert h using 2
      rw [saddle_tilt_deriv_eq P B (hkpos t ht.le) (hbd t ht.le)]
      ring


/-- A path `(k, c)` from `k₀` is **catching-up optimal** in the planner's problem with
disinvestment allowed: against every path from `k₀` with `k' ≥ 0`, positive continuous
consumption and `k̇' = f(k') − mk' − c'`, its finite-horizon welfare advantage is eventually
below any `ε > 0`. -/
def saddle_CatchingUp (f U : ℝ → ℝ) (d m k0 : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ k' c' : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ k' t) → (∀ t, 0 ≤ t → 0 < c' t) →
    ContinuousOn c' (Ici 0) → (∀ t, 0 ≤ t → HasDerivAt k' (f (k' t) - m * k' t - c' t) t) →
    k' 0 = k0 → ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c t)) + ε

/-- Utility is strictly increasing on `(0, ∞)`. -/
theorem saddle_U_strictMono (P : CassPrimitives f U d m) : StrictMonoOn U (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) P.U_cont fun y hy => ?_
  rw [interior_Ioi] at hy
  exact P.U_prime_pos y hy

/-- **Uniqueness of the optimum.** Two catching-up optimal paths from the same stock coincide:
otherwise the average of the two capital paths, with the consumption it leaves (at least the
average consumption, strictly more where the capital stocks differ, by strict concavity of `f`),
beats both by a fixed margin, by strict concavity and monotonicity of `u`. -/
theorem saddle_eq_of_catchingUp (P : CassPrimitives f U d m) {k1 c1 k2 c2 : ℝ → ℝ}
    (hk1 : ∀ t, 0 ≤ t → 0 < k1 t) (hc1 : ∀ t, 0 ≤ t → 0 < c1 t)
    (hcc1 : ContinuousOn c1 (Ici 0))
    (hkd1 : ∀ t, 0 ≤ t → HasDerivAt k1 (f (k1 t) - m * k1 t - c1 t) t)
    (hk2 : ∀ t, 0 ≤ t → 0 < k2 t) (hc2 : ∀ t, 0 ≤ t → 0 < c2 t)
    (hcc2 : ContinuousOn c2 (Ici 0))
    (hkd2 : ∀ t, 0 ≤ t → HasDerivAt k2 (f (k2 t) - m * k2 t - c2 t) t) (h0 : k1 0 = k2 0)
    (hopt1 : saddle_CatchingUp f U d m (k1 0) c1) (hopt2 : saddle_CatchingUp f U d m (k2 0) c2) :
    ∀ t, 0 ≤ t → k1 t = k2 t ∧ c1 t = c2 t := by
  by_contra hne
  push Not at hne
  obtain ⟨t1, ht1, hne1⟩ := hne
  have hgap1 : k1 t1 ≠ k2 t1 ∨ c1 t1 ≠ c2 t1 := by
    by_cases h : k1 t1 = k2 t1
    · exact Or.inr (hne1 h)
    · exact Or.inl h
  have hd := P.d_pos
  set km : ℝ → ℝ := fun t => (k1 t + k2 t) / 2 with hkmdef
  set cm : ℝ → ℝ := fun t => f (km t) - m * km t -
    ((f (k1 t) - m * k1 t - c1 t) + (f (k2 t) - m * k2 t - c2 t)) / 2 with hcmdef
  have hkm : ∀ t, 0 ≤ t → 0 < km t := fun t ht => by
    simp only [km]; linarith [hk1 t ht, hk2 t ht]
  have hkmd : ∀ t, 0 ≤ t → HasDerivAt km (f (km t) - m * km t - cm t) t := fun t ht => by
    have h := ((hkd1 t ht).add (hkd2 t ht)).div_const 2
    convert h using 1
    simp only [cm]
    ring
  have hmid : ∀ t, 0 ≤ t → 1 / 2 * f (k1 t) + 1 / 2 * f (k2 t) ≤ f (km t) := fun t ht => by
    have h := P.f_conc.concaveOn.2 (mem_Ici.mpr (hk1 t ht).le) (mem_Ici.mpr (hk2 t ht).le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    simp only [km]
    convert h using 2; ring
  have hcm : ∀ t, 0 ≤ t → (c1 t + c2 t) / 2 ≤ cm t := fun t ht => by
    have := hmid t ht
    simp only [cm, km] at this ⊢
    linarith
  have hcavg : ∀ t, 0 ≤ t → 0 < (c1 t + c2 t) / 2 := fun t ht => by
    linarith [hc1 t ht, hc2 t ht]
  have hcmpos : ∀ t, 0 ≤ t → 0 < cm t := fun t ht => (hcavg t ht).trans_le (hcm t ht)
  have hfc : ContinuousOn f (Ioi 0) := fun x hx =>
    (P.f_diff x hx).continuousAt.continuousWithinAt
  have hkc1 : ContinuousOn k1 (Ici 0) := fun t ht =>
    (hkd1 t ht).continuousAt.continuousWithinAt
  have hkc2 : ContinuousOn k2 (Ici 0) := fun t ht =>
    (hkd2 t ht).continuousAt.continuousWithinAt
  have hkmc : ContinuousOn km (Ici 0) := (hkc1.add hkc2).div_const 2
  have hfk1 : ContinuousOn (fun t => f (k1 t)) (Ici 0) := hfc.comp hkc1 fun t ht => hk1 t ht
  have hfk2 : ContinuousOn (fun t => f (k2 t)) (Ici 0) := hfc.comp hkc2 fun t ht => hk2 t ht
  have hfkm : ContinuousOn (fun t => f (km t)) (Ici 0) := hfc.comp hkmc fun t ht => hkm t ht
  have hcmc : ContinuousOn cm (Ici 0) :=
    (hfkm.sub (continuousOn_const.mul hkmc)).sub
      ((((hfk1.sub (continuousOn_const.mul hkc1)).sub hcc1).add
        ((hfk2.sub (continuousOn_const.mul hkc2)).sub hcc2)).div_const 2)
  have hA := hopt1 km cm (fun t ht => (hkm t ht).le) hcmpos hcmc hkmd
    (by simp only [km]; rw [h0]; ring)
  have hB := hopt2 km cm (fun t ht => (hkm t ht).le) hcmpos hcmc hkmd
    (by simp only [km]; rw [h0]; ring)
  -- the gap
  have hUc := P.U_cont
  have hUm := saddle_U_strictMono P
  set G : ℝ → ℝ := fun t => U (cm t) - (U (c1 t) + U (c2 t)) / 2 with hGdef
  have havg : ∀ t, 0 ≤ t → (U (c1 t) + U (c2 t)) / 2 ≤ U ((c1 t + c2 t) / 2) := fun t ht => by
    have h := P.U_conc.concaveOn.2 (mem_Ioi.mpr (hc1 t ht)) (mem_Ioi.mpr (hc2 t ht))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : (c1 t + c2 t) / 2 = 1 / 2 * c1 t + 1 / 2 * c2 t := by ring
    rw [e]
    linarith
  have hGnn : ∀ t, 0 ≤ t → 0 ≤ G t := fun t ht => by
    have := hUm.monotoneOn (mem_Ioi.mpr (hcavg t ht)) (mem_Ioi.mpr (hcmpos t ht)) (hcm t ht)
    simp only [G]
    linarith [havg t ht]
  have hG1 : 0 < G t1 := by
    simp only [G]
    rcases hgap1 with hk | hc
    · have hs := P.f_conc.2 (mem_Ici.mpr (hk1 t1 ht1).le) (mem_Ici.mpr (hk2 t1 ht1).le) hk
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hs
      have hlt : (c1 t1 + c2 t1) / 2 < cm t1 := by
        simp only [cm, km]
        have e : (k1 t1 + k2 t1) / 2 = 1 / 2 * k1 t1 + 1 / 2 * k2 t1 := by ring
        rw [e]
        linarith
      have := hUm (mem_Ioi.mpr (hcavg t1 ht1)) (mem_Ioi.mpr (hcmpos t1 ht1)) hlt
      linarith [havg t1 ht1]
    · have h := P.U_conc.2 (mem_Ioi.mpr (hc1 t1 ht1)) (mem_Ioi.mpr (hc2 t1 ht1)) hc
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      have e : (c1 t1 + c2 t1) / 2 = 1 / 2 * c1 t1 + 1 / 2 * c2 t1 := by ring
      have := hUm.monotoneOn (mem_Ioi.mpr (hcavg t1 ht1)) (mem_Ioi.mpr (hcmpos t1 ht1))
        (hcm t1 ht1)
      rw [e] at this
      linarith
  -- continuity of the integrands
  have hE : Continuous fun t : ℝ => Real.exp (-d * t) := by fun_prop
  have hUcc1 : ContinuousOn (fun t => U (c1 t)) (Ici 0) := hUc.comp hcc1 fun t ht => hc1 t ht
  have hUcc2 : ContinuousOn (fun t => U (c2 t)) (Ici 0) := hUc.comp hcc2 fun t ht => hc2 t ht
  have hUcmc : ContinuousOn (fun t => U (cm t)) (Ici 0) := hUc.comp hcmc fun t ht => hcmpos t ht
  have hGc : ContinuousOn G (Ici 0) := hUcmc.sub ((hUcc1.add hUcc2).div_const 2)
  have hint : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun t => Real.exp (-d * t) * g t) MeasureTheory.volume a b := by
    intro g hg a b ha hb
    refine ((hE.continuousOn).mul hg).mono ?_ |>.intervalIntegrable
    intro t ht
    rcases mem_uIcc.mp ht with h | h
    · exact ha.trans h.1
    · exact hb.trans h.1
  -- a fixed welfare margin from the gap near `t₁`
  have hev : ∀ᶠ t in 𝓝[≥] t1, G t1 / 2 < G t :=
    ((hGc t1 (mem_Ici.mpr ht1)).mono (Ici_subset_Ici.mpr ht1)).eventually
      (lt_mem_nhds (half_lt_self hG1))
  obtain ⟨t2, ht2, ht2sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
  have ht20 : 0 ≤ t2 := ht1.trans ht2.le
  set η := (t2 - t1) * (Real.exp (-d * t2) * (G t1 / 2)) with hηdef
  have hη : 0 < η := mul_pos (sub_pos.mpr ht2) (mul_pos (Real.exp_pos _) (half_pos hG1))
  have hgap : ∀ T, t2 ≤ T → η ≤ ∫ t in (0 : ℝ)..T, Real.exp (-d * t) * G t := by
    intro T hT
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint hGc 0 t1 le_rfl ht1)
      (hint hGc t1 T ht1 (ht20.trans hT)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint hGc t1 t2 ht1 ht20)
      (hint hGc t2 T ht20 (ht20.trans hT))]
    have h0' : 0 ≤ ∫ t in (0 : ℝ)..t1, Real.exp (-d * t) * G t :=
      intervalIntegral.integral_nonneg ht1 fun t htt =>
        mul_nonneg (Real.exp_pos _).le (hGnn t htt.1)
    have h1 : η ≤ ∫ t in t1..t2, Real.exp (-d * t) * G t := by
      have h := intervalIntegral.integral_mono_on ht2.le
        (intervalIntegrable_const (μ := MeasureTheory.volume)
          (c := Real.exp (-d * t2) * (G t1 / 2))) (hint hGc t1 t2 ht1 ht20)
        fun t htt => by
          have hGt := ht2sub htt
          simp only [mem_ofPred_eq] at hGt
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) hGt.le (half_pos hG1).le
            (Real.exp_pos _).le
          nlinarith [htt.2]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      exact h
    have h2 : 0 ≤ ∫ t in t2..T, Real.exp (-d * t) * G t :=
      intervalIntegral.integral_nonneg hT fun t htt =>
        mul_nonneg (Real.exp_pos _).le (hGnn t (ht20.trans htt.1))
    linarith
  have hlow : ∀ T, 0 ≤ T → (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c1 t)) / 2 +
      (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (c2 t)) / 2 +
      (∫ t in (0 : ℝ)..T, Real.exp (-d * t) * G t) =
      ∫ t in (0 : ℝ)..T, Real.exp (-d * t) * U (cm t) := by
    intro T hT
    have e : (fun t => Real.exp (-d * t) * U (cm t)) = fun t =>
        (1 / 2 * (Real.exp (-d * t) * U (c1 t)) + 1 / 2 * (Real.exp (-d * t) * U (c2 t))) +
          Real.exp (-d * t) * G t := by
      funext t; simp only [G]; ring
    rw [e, intervalIntegral.integral_add (((hint hUcc1 0 T le_rfl hT).const_mul (1 / 2)).add
      ((hint hUcc2 0 T le_rfl hT).const_mul (1 / 2))) (hint hGc 0 T le_rfl hT),
      intervalIntegral.integral_add ((hint hUcc1 0 T le_rfl hT).const_mul (1 / 2))
        ((hint hUcc2 0 T le_rfl hT).const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  obtain ⟨T, hT⟩ := ((hA (η / 4) (by positivity)).and ((hB (η / 4) (by positivity)).and
    (eventually_ge_atTop t2))).exists
  have h1 := hlow T (ht20.trans hT.2.2)
  have h2 := hgap T hT.2.2
  linarith [hT.1, hT.2.1]


/-- Mangasarian sufficiency: a solution of the first-order system with positive capital and
the transversality condition is catching-up optimal (AKMM `mangasarian_planner`). -/
theorem saddle_catchingUp_of_solution (P : CassPrimitives f U d m) {k c μ : ℝ → ℝ}
    (hsol : AKMM.ContinuousTime.ramseyPhaseSolution f U d m k c μ)
    (hk : ∀ t, 0 ≤ t → 0 < k t)
    (htvc : Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0)) :
    saddle_CatchingUp f U d m (k 0) c := by
  intro k' c' hk' hc' hcc' hkd' h0
  obtain ⟨hc, hcc, hkd, h9A1, h9A2⟩ := hsol
  exact (AKMM.ContinuousTime.mangasarian_planner (f' := deriv f) P.f_conc.concaveOn
    P.U_conc.concaveOn (fun y hy => (P.U_diff y hy).hasDerivAt)
    (fun y hy => (P.U_prime_pos y hy).le) hk (fun t ht => (P.f_diff _ (hk t ht)).hasDerivAt)
    hc hcc hkd h9A1 h9A2 htvc hk' hc' hcc' hkd' h0).1

/-- A path converging to `(k*, c*)` with `c* > 0` satisfies the transversality condition. -/
theorem saddle_tvc_of_tendsto (P : CassPrimitives f U d m) {k c : ℝ → ℝ}
    (hk : Tendsto k atTop (𝓝 (cassSteady P)))
    (hc : Tendsto c atTop (𝓝 (cassSteadyConsumption P))) :
    Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0) := by
  have hcs := cassSteadyConsumption_pos P
  have hU : Tendsto (fun T => deriv U (c T)) atTop (𝓝 (deriv U (cassSteadyConsumption P))) :=
    ((P.U_prime_cont.continuousAt (Ioi_mem_nhds hcs)).tendsto).comp hc
  have he : Tendsto (fun T : ℝ => Real.exp (-d * T)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr P.d_pos))
    simpa [Function.comp_def] using this
  have h := (he.mul hU).mul hk
  simpa using h


/-- **Uniqueness of the equilibrium path.** Two solutions of the first-order system from the
same stock with positive capital coincide when both satisfy the transversality condition (or
converge to the steady state, which implies it): both are catching-up optimal by Mangasarian
sufficiency, and two catching-up optima coincide (`saddle_eq_of_catchingUp`). -/
theorem saddle_unique (P : CassPrimitives f U d m) {k c μ k' c' μ' : ℝ → ℝ}
    (hsol : AKMM.ContinuousTime.ramseyPhaseSolution f U d m k c μ) (hk : ∀ t, 0 ≤ t → 0 < k t)
    (htvc : Tendsto (fun T => Real.exp (-d * T) * deriv U (c T) * k T) atTop (𝓝 0))
    (hsol' : AKMM.ContinuousTime.ramseyPhaseSolution f U d m k' c' μ')
    (hk' : ∀ t, 0 ≤ t → 0 < k' t) (h0 : k' 0 = k 0)
    (htv : Tendsto (fun T => Real.exp (-d * T) * deriv U (c' T) * k' T) atTop (𝓝 0) ∨
      (Tendsto k' atTop (𝓝 (cassSteady P)) ∧
        Tendsto c' atTop (𝓝 (cassSteadyConsumption P)))) :
    ∀ t, 0 ≤ t → k' t = k t ∧ c' t = c t := by
  have htvc' : Tendsto (fun T => Real.exp (-d * T) * deriv U (c' T) * k' T) atTop (𝓝 0) := by
    rcases htv with h | ⟨h1, h2⟩
    · exact h
    · exact saddle_tvc_of_tendsto P h1 h2
  exact saddle_eq_of_catchingUp P hk' hsol'.1 hsol'.2.1 hsol'.2.2.1 hk hsol.1 hsol.2.1
    hsol.2.2.1 h0 (saddle_catchingUp_of_solution P hsol' hk' htvc')
    (saddle_catchingUp_of_solution P hsol hk htvc)

/-- The elasticity of marginal utility `ε_u(c) = −u''(c) c / u'(c)` (Acemoglu (8.16)). -/
noncomputable def saddle_elasticity (u : ℝ → ℝ) (c : ℝ) : ℝ :=
  -(deriv (deriv u) c) * c / deriv u c

/-- Acemoglu, Proposition 8.4, MS p. 322, **with disinvestment allowed and for every
`k(0) > 0`**. Assumptions 1–3 and 4′ are the Cass assumptions `P` for `(d, m) = (ρ − n, n + δ)`
together with `u'(∞) = 0` (Assumption 3). There is a path with `k(0) = k₀` solving (8.24),
the costate form of (8.25) and its Euler form `ċ = c (f'(k) − δ − ρ)/ε_u(c)`, the
transversality condition, converging to `(k*, c*)` with `f'(k*) = ρ + δ` (8.21) and
`c* = f(k*) − (n + δ)k*` (8.22); if `k₀ < k*` then `k ↑ k*`, `c ↑ c*`, if `k₀ > k*` then
`k ↓ k*`, `c ↓ c*` (strictly). It is catching-up optimal against every feasible path (initial
consumption above output allowed), and it is the only solution of the system from `k₀` with
positive capital that satisfies the transversality condition or converges to the steady state.
-/
theorem proposition_8_4 {f u : ℝ → ℝ} {ρ n δ k0 : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0) :
    deriv f (cassSteady P) = ρ + δ ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + δ) * cassSteady P ∧
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 < t → HasDerivAt c
        (c t * ((deriv f (k t) - δ - ρ) / saddle_elasticity u (c t))) t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (c T) * k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      saddle_CatchingUp f u (ρ - n) (n + δ) k0 c ∧
      ∀ k' c' μ' : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) k' c' μ' →
        (∀ t, 0 ≤ t → 0 < k' t) → k' 0 = k0 →
        (Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (c' T) * k' T) atTop (𝓝 0) ∨
          (Tendsto k' atTop (𝓝 (cassSteady P)) ∧
            Tendsto c' atTop (𝓝 (cassSteadyConsumption P)))) →
        ∀ t, 0 ≤ t → k' t = k t ∧ c' t = c t := by
  have hks := cassSteady_spec P
  refine ⟨by rw [hks.2]; ring, rfl, ?_⟩
  obtain ⟨k, c, μ, h0, hsol, hk, htvc, hlim, hclim, hmono, hanti, -, heul, -⟩ :=
    saddle_exists P hu hk0
  have hopt := saddle_catchingUp_of_solution P hsol hk htvc
  rw [h0] at hopt
  refine ⟨k, c, μ, h0, hsol, hk, fun t ht => ?_, htvc, hlim, hclim, hmono, hanti, hopt, ?_⟩
  · have hct := hsol.1 t ht.le
    have hu1 := P.U_prime_pos _ hct
    have hu2 := P.U_second_neg _ hct
    convert heul t ht using 1
    simp only [saddle_elasticity]
    field_simp
    ring
  · intro k' c' μ' hsol' hk' h0' htv
    exact saddle_unique P hsol hk htvc hsol' hk' (h0'.trans h0.symm) htv

/-- Acemoglu, Assumption 3, MS p. 309, for CRRA utility `(c^{1−θ} − 1)/(1 − θ)` with
`θ > 0`, `θ ≠ 1`: `u'(c) = c^{−θ} → 0` as `c → ∞`. -/
theorem saddle_crra_uprime_tendsto {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    Tendsto (deriv (AKMM.ContinuousTime.crraUtility θ)) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop hθ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact ((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 hc).1.deriv).symm

/-- Non-vacuity of Proposition 8.4: Cobb–Douglas `f(k) = k^α` with CRRA utility, `ρ > n` and
`n + δ > 0`, satisfies its hypotheses. -/
theorem proposition_8_4_hypotheses_cobbDouglas_crra {α θ ρ n δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hρn : n < ρ) (hnδ : 0 < n + δ) :
    CassPrimitives (fun k : ℝ => k ^ α) (AKMM.ContinuousTime.crraUtility θ) (ρ - n) (n + δ) ∧
      Tendsto (deriv (AKMM.ContinuousTime.crraUtility θ)) atTop (𝓝 0) :=
  ⟨AKMM.ContinuousTime.ramseySaddle_primitives hα0 hα1 hθ hθ1 (sub_pos.mpr hρn) hnδ,
    saddle_crra_uprime_tendsto hθ hθ1⟩

/-- Acemoglu, §8.5, MS p. 323: the characteristic polynomial of the linearised system,
`det [[ρ − n − ξ, −1], [D, −ξ]] = ξ² − (ρ − n)ξ + D`, with `D = c* f''(k*)/ε_u(c*)`. -/
theorem saddle_linearization_det (r D ξ : ℝ) :
    Matrix.det !![r - ξ, -1; D, 0 - ξ] = ξ ^ 2 - r * ξ + D := by
  rw [Matrix.det_fin_two_of]
  ring

/-- Acemoglu, §8.5, MS p. 323: when `D = c* f''(k*)/ε_u(c*) < 0` the linearised system has two
real eigenvalues, `ξ₁ = (r − √(r² − 4D))/2 < 0 < ξ₂ = (r + √(r² − 4D))/2` (`r = ρ − n`), and these
are the only roots of the characteristic equation. -/
theorem saddle_linearization_eigenvalues {r D : ℝ} (hD : D < 0) :
    (r - Real.sqrt (r ^ 2 - 4 * D)) / 2 < 0 ∧ 0 < (r + Real.sqrt (r ^ 2 - 4 * D)) / 2 ∧
      ∀ ξ, Matrix.det !![r - ξ, -1; D, 0 - ξ] = 0 ↔
        ξ = (r - Real.sqrt (r ^ 2 - 4 * D)) / 2 ∨ ξ = (r + Real.sqrt (r ^ 2 - 4 * D)) / 2 := by
  have hpos : 0 ≤ r ^ 2 - 4 * D := by nlinarith [sq_nonneg r]
  set s := Real.sqrt (r ^ 2 - 4 * D) with hs
  have hs2 : s ^ 2 = r ^ 2 - 4 * D := Real.sq_sqrt hpos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hgt : |r| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
  have h1 : r < s := (le_abs_self r).trans_lt hgt
  have h2 : -r < s := (neg_le_abs r).trans_lt hgt
  refine ⟨by linarith, by linarith, fun ξ => ?_⟩
  rw [saddle_linearization_det]
  have hfac : ξ ^ 2 - r * ξ + D = (ξ - (r - s) / 2) * (ξ - (r + s) / 2) := by
    nlinarith [hs2]
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The determinant of the linearised Euler block is negative: `c* f''(k*)/ε_u(c*) < 0` when
`f''(k*) < 0`, `c* > 0`, `u' > 0` and `u'' < 0`. -/
theorem saddle_linearization_D_neg (P : CassPrimitives f U d m)
    (hf2 : deriv (deriv f) (cassSteady P) < 0) :
    cassSteadyConsumption P * deriv (deriv f) (cassSteady P) /
      saddle_elasticity U (cassSteadyConsumption P) < 0 := by
  have hc := cassSteadyConsumption_pos P
  have hu1 := P.U_prime_pos _ hc
  have hu2 := P.U_second_neg _ hc
  have he : 0 < saddle_elasticity U (cassSteadyConsumption P) := by
    unfold saddle_elasticity
    exact div_pos (mul_pos (neg_pos.mpr hu2) hc) hu1
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hf2) he

/-- The stable eigenvalue is minus EconomicGrowth's exact speed of convergence `β*`
(`cassSpeed`): `(d − √(d² − 4D))/2 = −β*` with `D = c* f''(k*)/ε_u(c*)`. -/
theorem saddle_stable_root_eq_speed (P : CassPrimitives f U d m) :
    (d - Real.sqrt (d ^ 2 - 4 * (cassSteadyConsumption P * deriv (deriv f) (cassSteady P) /
      saddle_elasticity U (cassSteadyConsumption P)))) / 2 = -cassSpeed P := by
  have hc := cassSteadyConsumption_pos P
  have hu1 := P.U_prime_pos _ hc
  have hu2 := P.U_second_neg _ hc
  have hD : cassSteadyConsumption P * deriv (deriv f) (cassSteady P) /
      saddle_elasticity U (cassSteadyConsumption P) = -cassCurvature P := by
    unfold saddle_elasticity cassCurvature
    field_simp
  rw [hD, cassSpeed]
  ring_nf


/-- `e^{at} → 0` for `a < 0`. -/
theorem saddle_exp_tendsto_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ => Real.exp (a * t)) atTop (𝓝 0) := by
  have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  simpa [Function.comp_def] using this

/-- Acemoglu, Exercise 8.11 (1)–(4), MS p. 339, for the linearised system in deviations
`x₁ = k − k*`, `x₂ = c − c*`: `ẋ₁ = r x₁ − x₂`, `ẋ₂ = D x₁` with `r = ρ − n > 0` irrelevant in
sign and `D < 0`. With the eigenvalues `ξ₁ < 0 < ξ₂`: (1) for all `η₁, η₂`,
`x₁ = η₁e^{ξ₁t} + η₂e^{ξ₂t}`, `x₂ = (r − ξ₁)η₁e^{ξ₁t} + (r − ξ₂)η₂e^{ξ₂t}` solves the system;
(2) `ξ₂ > 0`; (3) the deviation converges to `0` iff `η₂ = 0`; (4) then `η₁ = x₁(0)` and
`x₂(0) = (r − ξ₁) x₁(0)` (initial consumption on the stable arm). -/
theorem exercise_8_11 {r D : ℝ} (hD : D < 0) (η₁ η₂ : ℝ) :
    let ξ₁ := (r - Real.sqrt (r ^ 2 - 4 * D)) / 2
    let ξ₂ := (r + Real.sqrt (r ^ 2 - 4 * D)) / 2
    (∀ t, HasDerivAt (fun s => η₁ * Real.exp (ξ₁ * s) + η₂ * Real.exp (ξ₂ * s))
        (r * (η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t)) -
          ((r - ξ₁) * η₁ * Real.exp (ξ₁ * t) + (r - ξ₂) * η₂ * Real.exp (ξ₂ * t))) t ∧
      HasDerivAt (fun s => (r - ξ₁) * η₁ * Real.exp (ξ₁ * s) + (r - ξ₂) * η₂ * Real.exp (ξ₂ * s))
        (D * (η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t))) t) ∧
    ξ₁ < 0 ∧ 0 < ξ₂ ∧
    (Tendsto (fun t => η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t)) atTop (𝓝 0) ↔ η₂ = 0) ∧
    (η₂ = 0 → η₁ * Real.exp (ξ₁ * 0) + η₂ * Real.exp (ξ₂ * 0) = η₁ ∧
      (r - ξ₁) * η₁ * Real.exp (ξ₁ * 0) + (r - ξ₂) * η₂ * Real.exp (ξ₂ * 0) = (r - ξ₁) * η₁) := by
  intro ξ₁ ξ₂
  obtain ⟨h1, h2, hroot⟩ := saddle_linearization_eigenvalues (r := r) hD
  have hr1 : ξ₁ ^ 2 - r * ξ₁ + D = 0 := by
    rw [← saddle_linearization_det]; exact (hroot ξ₁).mpr (Or.inl rfl)
  have hr2 : ξ₂ ^ 2 - r * ξ₂ + D = 0 := by
    rw [← saddle_linearization_det]; exact (hroot ξ₂).mpr (Or.inr rfl)
  replace h1 : ξ₁ < 0 := h1
  replace h2 : 0 < ξ₂ := h2
  clear_value ξ₁ ξ₂
  have hE : ∀ (a t : ℝ), HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * t)) t :=
    fun a t => by
      have := ((hasDerivAt_id t).const_mul a).exp
      simpa [mul_comm] using this
  refine ⟨fun t => ⟨?_, ?_⟩, h1, h2, ⟨fun hlim => ?_, fun h => ?_⟩, fun h => ?_⟩
  · convert ((hE ξ₁ t).const_mul η₁).add ((hE ξ₂ t).const_mul η₂) using 1
    ring
  · convert (((hE ξ₁ t).const_mul ((r - ξ₁) * η₁)).add
      ((hE ξ₂ t).const_mul ((r - ξ₂) * η₂))) using 1
    linear_combination η₁ * Real.exp (ξ₁ * t) * hr1 + η₂ * Real.exp (ξ₂ * t) * hr2
  · have hdec := saddle_exp_tendsto_zero (neg_lt_zero.mpr h2)
    have hprod := hdec.mul hlim
    rw [zero_mul] at hprod
    have hother : Tendsto (fun t => Real.exp (-ξ₂ * t) *
        (η₁ * Real.exp (ξ₁ * t) + η₂ * Real.exp (ξ₂ * t))) atTop (𝓝 (η₁ * 0 + η₂)) := by
      have hlim2 : Tendsto (fun t => η₁ * Real.exp ((ξ₁ - ξ₂) * t) + η₂) atTop
          (𝓝 (η₁ * 0 + η₂)) :=
        ((saddle_exp_tendsto_zero (sub_neg.mpr (h1.trans h2))).const_mul η₁).add_const η₂
      refine hlim2.congr fun t => ?_
      have e1 : Real.exp ((ξ₁ - ξ₂) * t) = Real.exp (-ξ₂ * t) * Real.exp (ξ₁ * t) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-ξ₂ * t) * Real.exp (ξ₂ * t) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [e1]
      linear_combination (-η₂) * e2
    have := tendsto_nhds_unique hother hprod
    linarith
  · subst h
    simpa using (saddle_exp_tendsto_zero h1).const_mul η₁
  · rw [h]
    simp


/-- Acemoglu, Exercise 8.11 (5), MS p. 340, for the nonlinear model: along the equilibrium path
from any `k(0) ≠ k*` (Proposition 8.4; disinvestment allowed), `log|k(t) − k*|/t` and
`log|c(t) − c*|/t` tend to the stable eigenvalue `ξ₁ = ((ρ − n) − √((ρ − n)² − 4D))/2` of the
linearisation, `D = c* f''(k*)/ε_u(c*)`: the speed of adjustment is `|ξ₁|`. -/
theorem exercise_8_11_speed {f u : ℝ → ℝ} {ρ n δ k0 : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0)
    (hf2 : deriv (deriv f) (cassSteady P) < 0) (hne : k0 ≠ cassSteady P) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (c T) * k T) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.log |k t - cassSteady P| / t) atTop
        (𝓝 (((ρ - n) - Real.sqrt ((ρ - n) ^ 2 - 4 * (cassSteadyConsumption P *
          deriv (deriv f) (cassSteady P) / saddle_elasticity u (cassSteadyConsumption P)))) / 2)) ∧
      Tendsto (fun t => Real.log |c t - cassSteadyConsumption P| / t) atTop
        (𝓝 (((ρ - n) - Real.sqrt ((ρ - n) ^ 2 - 4 * (cassSteadyConsumption P *
          deriv (deriv f) (cassSteady P) / saddle_elasticity u (cassSteadyConsumption P)))) / 2))
    := by
  obtain ⟨k, c, μ, h0, hsol, hk, htvc, -, -, -, -, -, -, hrate⟩ := saddle_exists P hu hk0
  obtain ⟨-, h2, h3⟩ := hrate hf2 hne
  rw [saddle_stable_root_eq_speed P]
  exact ⟨k, c, μ, h0, hsol, hk, htvc, h2, h3⟩

end Acemoglu.NeoclassicalGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The steady state and its comparative statics (Acemoglu §8.4)

Acemoglu, *Introduction to Modern Economic Growth*, §8.4, MS pp. 318–320, and Exercises 8.4–8.8.
EconomicGrowth's Cass library is in `(d, m)` notation; Acemoglu's model is
`(d, m) = (ρ − n, n + δ)`, so `d + m = ρ + δ`.

* `proposition_8_2`: the unique positive `k*` with `f'(k*) = ρ + δ` (8.21), independent of
  utility, `c* = f(k*) − (n + δ)k* > 0` (8.22); the constant path is a solution of the
  first-order system and satisfies the transversality condition; and every constant solution
  with positive capital and consumption is this one.
* `proposition_8_3`: all eight comparative-statics signs for `f = a f̃`, as derivatives
  (`steady_k`, `steady_c`): `∂k*/∂a > 0`, `∂k*/∂ρ < 0`, `∂k*/∂n = 0`, `∂k*/∂δ < 0`,
  `∂c*/∂a > 0`, `∂c*/∂ρ < 0`, `∂c*/∂n = −k* < 0`, `∂c*/∂δ < 0`. `steady_k_eq_cassSteady` links
  `steady_k` to EconomicGrowth's `cassSteady`.
* `equation_8_23`: the steady-state gross saving rate is `(n + δ)k*/f(k*)`;
  `equation_8_23_printed_false`: the printed `δk*/f(k*)` is wrong when `n ≠ 0`.
* Exercises 8.4 (discounting at `ρ`: `f'(k*) = ρ + n + δ`, `k*` strictly decreasing in `n`),
  8.5 (= Proposition 8.3), 8.7 (the saving rate is strictly decreasing in `ρ`; a fall in
  saving never raises `c*`), 8.8 (`k* < k_gold`, and `k_gold` maximises steady consumption).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans

/-- The steady state `(k*, c*)` with costate `e^{−dt}u'(c*)` solves the first-order system and
satisfies the transversality condition. -/
theorem steady_solution_const {f u : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f u d m) :
    AKMM.ContinuousTime.ramseyPhaseSolution f u d m (fun _ => cassSteady P)
      (fun _ => cassSteadyConsumption P)
      (fun t => Real.exp (-d * t) * deriv u (cassSteadyConsumption P)) ∧
    Tendsto (fun T => Real.exp (-d * T) * deriv u (cassSteadyConsumption P) *
      cassSteady P) atTop (𝓝 0) := by
  have hks := cassSteady_spec P
  have hcs := cassSteadyConsumption_pos P
  refine ⟨⟨fun _ _ => hcs, continuousOn_const, fun t _ => ?_, fun _ _ => rfl, fun t _ => ?_⟩, ?_⟩
  · have h := hasDerivAt_const t (cassSteady P)
    convert h using 1
    simp only [cassSteadyConsumption]
    ring
  · have h := ((hasDerivAt_id t).const_mul (-d)).exp.mul_const (deriv u (cassSteadyConsumption P))
    convert h using 1
    · funext s; simp
    · rw [hks.2]; simp only [id]; ring
  · have h := (saddle_exp_tendsto_zero (neg_lt_zero.mpr P.d_pos)).mul_const
      (deriv u (cassSteadyConsumption P) * cassSteady P)
    rw [zero_mul] at h
    refine h.congr fun T => ?_
    ring

/-- A constant solution of the first-order system with positive capital and consumption is the
steady state: `f'(k̄) = d + m` and `c̄ = f(k̄) − mk̄`. -/
theorem steady_constant_solution {f u : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f u d m)
    {kbar cbar : ℝ} {μ : ℝ → ℝ} (hk : 0 < kbar) (hc : 0 < cbar)
    (hsol : AKMM.ContinuousTime.ramseyPhaseSolution f u d m (fun _ => kbar) (fun _ => cbar) μ) :
    kbar = cassSteady P ∧ cbar = cassSteadyConsumption P := by
  obtain ⟨-, -, hkd, h9A1, h9A2⟩ := hsol
  have hu := P.U_prime_pos cbar hc
  -- on `t > 0` the costate is `e^{−dt}u'(c̄)`; compare derivatives at `t = 1`
  have hev : μ =ᶠ[𝓝 1] fun t => Real.exp (-d * t) * deriv u cbar := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact h9A1 t ht.le
  have hexp : HasDerivAt (fun t => Real.exp (-d * t) * deriv u cbar)
      (Real.exp (-d * 1) * (-d) * deriv u cbar) 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).const_mul (-d)).exp.mul_const (deriv u cbar)
    simpa [mul_comm] using this
  have h1 := (hexp.congr_of_eventuallyEq hev).unique (h9A2 1 zero_le_one)
  rw [h9A1 1 zero_le_one] at h1
  have he := Real.exp_pos (-d * 1)
  have hfk : deriv f kbar = d + m := by
    have := mul_pos he hu
    nlinarith
  have hkeq : kbar = cassSteady P :=
    ((P.existsUnique_steady).unique ⟨hk, hfk⟩ (cassSteady_spec P))
  refine ⟨hkeq, ?_⟩
  have h0 := (hkd 0 le_rfl).unique (hasDerivAt_const 0 kbar)
  simp only [cassSteadyConsumption, ← hkeq]
  linarith

/-- Acemoglu, Proposition 8.2, MS p. 319. Under Assumptions 1–3 and 4′ (`P`: the Cass
assumptions with `(d, m) = (ρ − n, n + δ)`): (8.21) has a unique positive solution `k*`; it is
the steady state of every economy with the same technology and parameters whatever its utility
`v`; (8.22) gives `c* = f(k*) − (n + δ)k* > 0`; the constant path `(k*, c*)` with
`μ = e^{−(ρ−n)t}u'(c*)` solves (8.24)–(8.25) and satisfies the transversality condition; and a
constant solution with `k̄, c̄ > 0` is this steady state. -/
theorem proposition_8_2 {f u v : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ) ∧
    deriv f (cassSteady P) = ρ + δ ∧
    (∀ P' : CassPrimitives f v (ρ - n) (n + δ), cassSteady P' = cassSteady P) ∧
    0 < cassSteadyConsumption P ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + δ) * cassSteady P ∧
    AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) (fun _ => cassSteady P)
      (fun _ => cassSteadyConsumption P)
      (fun t => Real.exp (-(ρ - n) * t) * deriv u (cassSteadyConsumption P)) ∧
    Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (cassSteadyConsumption P) *
      cassSteady P) atTop (𝓝 0) ∧
    ∀ kbar cbar : ℝ, ∀ μ : ℝ → ℝ, 0 < kbar → 0 < cbar →
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) (fun _ => kbar)
        (fun _ => cbar) μ → kbar = cassSteady P ∧ cbar = cassSteadyConsumption P := by
  have hks := cassSteady_spec P
  have hrd : ρ - n + (n + δ) = ρ + δ := by ring
  obtain ⟨hsol, htvc⟩ := steady_solution_const P
  refine ⟨?_, by rw [hks.2, hrd], fun P' => cassSteady_eq P' hks.1 hks.2,
    cassSteadyConsumption_pos P, rfl, hsol, htvc,
    fun kbar cbar μ hk hc hs => steady_constant_solution P hk hc hs⟩
  have h := P.existsUnique_steady
  rwa [hrd] at h

variable {ft U : ℝ → ℝ} {d₀ m₀ : ℝ}

/-- Steady-state capital `k*(a, ρ, n, δ)` with technology `f = a f̃`: the unique `k > 0` with
`a f̃'(k) = ρ + δ`, i.e. `g((ρ + δ)/a)` for the inverse marginal product `g` of `f̃`. (`P` only
supplies the regularity of `f̃`; `n` does not enter.) -/
noncomputable def steady_k (P : CassPrimitives ft U d₀ m₀) (a ρ _n δ : ℝ) : ℝ :=
  marginalInverse P ((ρ + δ) / a)

/-- Steady-state consumption `c*(a, ρ, n, δ) = a f̃(k*) − (n + δ)k*` (8.22). -/
noncomputable def steady_c (P : CassPrimitives ft U d₀ m₀) (a ρ n δ : ℝ) : ℝ :=
  a * ft (steady_k P a ρ n δ) - (n + δ) * steady_k P a ρ n δ

/-- `steady_k` is EconomicGrowth's steady state of the economy `(a f̃, u, ρ − n, n + δ)`. -/
theorem steady_k_eq_cassSteady (P : CassPrimitives ft U d₀ m₀) {a ρ n δ : ℝ} (ha : 0 < a)
    {u : ℝ → ℝ} (Pa : CassPrimitives (fun k => a * ft k) u (ρ - n) (n + δ)) :
    steady_k P a ρ n δ = cassSteady Pa := by
  have hr : 0 < (ρ + δ) / a := by
    have := add_pos Pa.d_pos Pa.m_pos
    exact div_pos (by linarith) ha
  obtain ⟨hk, hkr⟩ := marginalInverse_spec P hr
  refine (cassSteady_eq Pa hk ?_).symm
  rw [deriv_const_mul a (P.f_diff _ hk), hkr]
  field_simp
  ring

/-- Acemoglu, Proposition 8.3, MS pp. 319–320 (Exercise 8.5). With `f = a f̃`, `a > 0`,
`ρ > n` (Assumption 4′), `ρ + δ > 0` and `f̃''(k*) < 0`, writing `D = (a f̃''(k*))⁻¹ < 0`:
`∂k*/∂a = −(ρ + δ)/(a² f̃''(k*)) > 0`, `∂k*/∂ρ = D < 0`, `∂k*/∂n = 0`, `∂k*/∂δ = D < 0`,
`∂c*/∂a = f̃(k*) + (ρ − n)∂k*/∂a > 0`, `∂c*/∂ρ = (ρ − n)D < 0`, `∂c*/∂n = −k* < 0`,
`∂c*/∂δ = (ρ − n)D − k* < 0`. -/
theorem proposition_8_3 (P : CassPrimitives ft U d₀ m₀) {a ρ n δ : ℝ} (ha : 0 < a)
    (hρn : n < ρ) (hρδ : 0 < ρ + δ)
    (hf2 : deriv (deriv ft) (steady_k P a ρ n δ) < 0) :
    let K := steady_k P a ρ n δ
    let D := (a * deriv (deriv ft) K)⁻¹
    let Ka := -(ρ + δ) / a ^ 2 * (deriv (deriv ft) K)⁻¹
    (HasDerivAt (fun x => steady_k P x ρ n δ) Ka a ∧ 0 < Ka) ∧
    (HasDerivAt (fun x => steady_k P a x n δ) D ρ ∧ D < 0) ∧
    HasDerivAt (fun x => steady_k P a ρ x δ) 0 n ∧
    (HasDerivAt (fun x => steady_k P a ρ n x) D δ ∧ D < 0) ∧
    (HasDerivAt (fun x => steady_c P x ρ n δ) (ft K + (ρ - n) * Ka) a ∧
      0 < ft K + (ρ - n) * Ka) ∧
    (HasDerivAt (fun x => steady_c P a x n δ) ((ρ - n) * D) ρ ∧ (ρ - n) * D < 0) ∧
    (HasDerivAt (fun x => steady_c P a ρ x δ) (-K) n ∧ -K < 0) ∧
    (HasDerivAt (fun x => steady_c P a ρ n x) ((ρ - n) * D - K) δ ∧ (ρ - n) * D - K < 0) := by
  intro K D Ka
  have hDdef : D = (a * deriv (deriv ft) K)⁻¹ := rfl
  have hKadef : Ka = -(ρ + δ) / a ^ 2 * (deriv (deriv ft) K)⁻¹ := rfl
  have hr : 0 < (ρ + δ) / a := div_pos hρδ ha
  obtain ⟨hK, hKr⟩ := marginalInverse_spec P hr
  have hKdef : K = marginalInverse P ((ρ + δ) / a) := rfl
  have hf2' : deriv (deriv ft) (marginalInverse P ((ρ + δ) / a)) < 0 := hf2
  have hg := marginalInverse_hasDerivAt P hr hf2'.ne
  rw [← hKdef] at hg hK hKr
  have hinvneg : (deriv (deriv ft) K)⁻¹ < 0 := inv_lt_zero.mpr hf2
  have hDneg : D < 0 := inv_lt_zero.mpr (mul_neg_of_pos_of_neg ha hf2)
  have hKa : 0 < Ka := by
    have : 0 < (ρ + δ) / a ^ 2 := div_pos hρδ (pow_pos ha 2)
    rw [hKadef, neg_div]
    nlinarith
  have hfK : HasDerivAt ft (deriv ft K) K := (P.f_diff K hK).hasDerivAt
  have hfpos : 0 < ft K := saddle_f_pos P hK
  -- the inner maps
  have hia : HasDerivAt (fun x => (ρ + δ) / x) (-(ρ + δ) / a ^ 2) a := by
    have := (hasDerivAt_inv ha.ne').const_mul (ρ + δ)
    convert this using 1 <;> [funext x; skip] <;> field_simp
  have hiρ : HasDerivAt (fun x => (x + δ) / a) (1 / a) ρ :=
    ((hasDerivAt_id ρ).add_const δ).div_const a
  have hiδ : HasDerivAt (fun x => (ρ + x) / a) (1 / a) δ :=
    ((hasDerivAt_id δ).const_add ρ).div_const a
  have hka : HasDerivAt (fun x => steady_k P x ρ n δ) Ka a := by
    have h : HasDerivAt (fun x => steady_k P x ρ n δ) _ a := hg.comp a hia
    exact h.congr_deriv (by rw [hKadef]; ring)
  have hkρ : HasDerivAt (fun x => steady_k P a x n δ) D ρ := by
    have h : HasDerivAt (fun x => steady_k P a x n δ) _ ρ := hg.comp ρ hiρ
    exact h.congr_deriv (by rw [hDdef, mul_inv]; ring)
  have hkδ : HasDerivAt (fun x => steady_k P a ρ n x) D δ := by
    have h : HasDerivAt (fun x => steady_k P a ρ n x) _ δ := hg.comp δ hiδ
    exact h.congr_deriv (by rw [hDdef, mul_inv]; ring)
  have hkn : HasDerivAt (fun x => steady_k P a ρ x δ) 0 n := hasDerivAt_const n _
  have hfr : a * deriv ft K = ρ + δ := by rw [hKr]; field_simp
  refine ⟨⟨hka, hKa⟩, ⟨hkρ, hDneg⟩, hkn, ⟨hkδ, hDneg⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, by linarith⟩,
    ⟨?_, ?_⟩⟩
  · have h := ((hasDerivAt_id a).mul (hfK.comp a hka)).sub (hka.const_mul (n + δ))
    convert h using 1
    · funext x; simp [steady_c]
    · have hKK : steady_k P a ρ n δ = K := rfl
      simp only [id, Function.comp_apply, hKK]
      linear_combination (-Ka) * hfr
  · have := mul_pos (sub_pos.mpr hρn) hKa
    linarith
  · have h := ((hfK.comp ρ hkρ).const_mul a).sub (hkρ.const_mul (n + δ))
    convert h using 1
    · funext x; simp [steady_c]
    · linear_combination (-D) * hfr
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hρn) hDneg
  · have h := ((hfK.comp n hkn).const_mul a).sub (((hasDerivAt_id n).add_const δ).mul hkn)
    convert h using 1
    · funext x; simp [steady_c]
    · simp only [id]
      ring
  · have h := ((hfK.comp δ hkδ).const_mul a).sub (((hasDerivAt_id δ).const_add n).mul hkδ)
    convert h using 1
    · funext x; simp [steady_c]
    · simp only [id]
      linear_combination (-D) * hfr
  · have := mul_neg_of_pos_of_neg (sub_pos.mpr hρn) hDneg
    linarith

/-- Acemoglu, Exercise 8.5, MS p. 338: prove Proposition 8.3 (`proposition_8_3`). -/
theorem exercise_8_5 (P : CassPrimitives ft U d₀ m₀) {a ρ n δ : ℝ} (ha : 0 < a)
    (hρn : n < ρ) (hρδ : 0 < ρ + δ) (hf2 : deriv (deriv ft) (steady_k P a ρ n δ) < 0) :
    HasDerivAt (fun x => steady_k P a ρ x δ) 0 n ∧
      HasDerivAt (fun x => steady_c P a ρ x δ) (-steady_k P a ρ n δ) n ∧
      -steady_k P a ρ n δ < 0 :=
  let h := proposition_8_3 P ha hρn hρδ hf2
  ⟨h.2.2.1, h.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.1.2⟩

/-- Acemoglu, (8.23), MS p. 320, corrected: the steady-state gross saving rate
`(f(k*) − c*)/f(k*)` equals `(n + δ)k*/f(k*)` and lies in `(0, 1)`. -/
theorem equation_8_23 {f u : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ)) :
    (f (cassSteady P) - cassSteadyConsumption P) / f (cassSteady P) =
      (n + δ) * cassSteady P / f (cassSteady P) ∧
    0 < (n + δ) * cassSteady P / f (cassSteady P) ∧
    (n + δ) * cassSteady P / f (cassSteady P) < 1 := by
  have hks := (cassSteady_spec P).1
  have hf := saddle_f_pos P hks
  have hcs := cassSteadyConsumption_pos P
  have hcs' : cassSteadyConsumption P = f (cassSteady P) - (n + δ) * cassSteady P := rfl
  refine ⟨by rw [hcs']; ring_nf, div_pos (mul_pos P.m_pos hks) hf, ?_⟩
  rw [div_lt_one hf]
  linarith

/-- Acemoglu, (8.23), MS p. 320, **as printed** (`s* = δk*/f(k*)`) is false with population
growth: for Cobb–Douglas `f(k) = k^{1/2}` with CRRA `θ = 2`, `ρ = 2`, `n = 1`, `δ = 1`, the
steady-state gross saving rate is `2k*/f(k*) ≠ k*/f(k*)`. -/
theorem equation_8_23_printed_false :
    ¬ ∀ (f u : ℝ → ℝ) (ρ n δ : ℝ) (P : CassPrimitives f u (ρ - n) (n + δ)),
      (f (cassSteady P) - cassSteadyConsumption P) / f (cassSteady P) =
        δ * cassSteady P / f (cassSteady P) := by
  intro h
  obtain ⟨P, -⟩ := proposition_8_4_hypotheses_cobbDouglas_crra (α := 1 / 2) (θ := 2)
    (ρ := 2) (n := 1) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := h _ _ _ _ _ P
  rw [(equation_8_23 P).1] at h1
  have hks := (cassSteady_spec P).1
  have hf := saddle_f_pos P hks
  rw [div_eq_div_iff hf.ne' hf.ne'] at h1
  nlinarith [mul_pos hks hf]

/-- Acemoglu, Exercise 8.4, MS p. 338: with discounting at `ρ` (not `ρ − n`) the economy is
Cass's with `(d, m) = (ρ, n + δ)`. The modified golden rule becomes `f'(k*) = ρ + n + δ`, so
`k*` is strictly decreasing in `n` (`∂k*/∂n = 1/f''(k*) < 0`); the transversality condition
becomes `e^{−ρt}u'(c)k → 0`; from every `k(0) > 0` the saddle path exists, is monotone and
converges (with `u'(∞) = 0`). -/
theorem exercise_8_4 {f u : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u ρ (n + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) :
    deriv f (cassSteady P) = ρ + n + δ ∧
    (∀ {n' : ℝ}, n < n' → ∀ P' : CassPrimitives f u ρ (n' + δ),
      cassSteady P' < cassSteady P) ∧
    (deriv (deriv f) (cassSteady P) < 0 →
      HasDerivAt (fun x => marginalInverse P (ρ + (x + δ))) (deriv (deriv f) (cassSteady P))⁻¹ n ∧
        (deriv (deriv f) (cassSteady P))⁻¹ < 0) ∧
    ∀ k0 : ℝ, 0 < k0 → ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u ρ (n + δ) k c μ ∧
      Tendsto (fun T => Real.exp (-ρ * T) * deriv u (c T) * k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      saddle_CatchingUp f u ρ (n + δ) k0 c := by
  refine ⟨by rw [(cassSteady_spec P).2]; ring, fun hnn P' =>
    steady_strictAnti_dilution' P P' (by linarith), fun hf2 => ?_, fun k0 hk0 => ?_⟩
  · refine ⟨?_, (steady_hasDerivAt_discount P hf2).2⟩
    have h := steady_hasDerivAt_dilution P hf2
    exact (h.comp n ((hasDerivAt_id' n).add_const δ)).congr_deriv (mul_one _)
  · obtain ⟨k, c, μ, h0, hsol, hk, htvc, hlim, hclim, -, -, -, -, -⟩ := saddle_exists P hu hk0
    have hopt := saddle_catchingUp_of_solution P hsol hk htvc
    rw [h0] at hopt
    exact ⟨k, c, μ, h0, hsol, htvc, hlim, hclim, hopt⟩

/-- Output per unit of capital `f(k)/k` is strictly decreasing (strict concavity, `f(0) = 0`). -/
theorem steady_output_capital_strictAnti {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {k₁ k₂ : ℝ} (h1 : 0 < k₁) (h12 : k₁ < k₂) : f k₂ / k₂ < f k₁ / k₁ := by
  have h2 : 0 < k₂ := h1.trans h12
  have hs := P.f_conc.2 (mem_Ici.mpr h2.le) (mem_Ici.mpr le_rfl) (ne_of_gt h2)
    (div_pos h1 h2) (by rw [sub_pos, div_lt_one h2]; exact h12) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, P.f_zero] at hs
  have e : k₁ / k₂ * k₂ = k₁ := by field_simp
  rw [e] at hs
  rw [div_lt_div_iff₀ h2 h1]
  have := mul_lt_mul_of_pos_right hs h2
  have e2 : k₁ / k₂ * f k₂ * k₂ = f k₂ * k₁ := by field_simp
  linarith

/-- Acemoglu, Exercise 8.7, MS pp. 338–339 (with the corrected saving rate (8.23)): (1) the
steady-state saving rate `(n + δ)k*/f(k*)` is strictly decreasing in `ρ`; (2) a lower saving rate
(higher `ρ`) never raises steady-state consumption: `c*` is strictly decreasing in `ρ`. -/
theorem exercise_8_7 {f u : ℝ → ℝ} {ρ₁ ρ₂ n δ : ℝ} (P₁ : CassPrimitives f u (ρ₁ - n) (n + δ))
    (P₂ : CassPrimitives f u (ρ₂ - n) (n + δ)) (hρ : ρ₁ < ρ₂) :
    (n + δ) * cassSteady P₂ / f (cassSteady P₂) < (n + δ) * cassSteady P₁ / f (cassSteady P₁) ∧
      cassSteadyConsumption P₂ < cassSteadyConsumption P₁ := by
  obtain ⟨hk, hc⟩ := steady_strictAnti_discount P₁ P₂ (by linarith)
  refine ⟨?_, hc⟩
  have hk2 := (cassSteady_spec P₂).1
  have hf1 := saddle_f_pos P₁ (cassSteady_spec P₁).1
  have hf2 := saddle_f_pos P₁ hk2
  have hdec := steady_output_capital_strictAnti P₁ hk2 hk
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ P₁.m_pos
  rw [div_lt_div_iff₀ hf2 hf1]
  rw [div_lt_div_iff₀ (cassSteady_spec P₁).1 hk2] at hdec
  linarith

/-- Acemoglu, Exercise 8.8, MS p. 339: the golden-rule stock `k_gold` (`f'(k_gold) = n + δ`)
exists, uniquely maximises steady-state consumption `f(k) − (n + δ)k`, and the modified golden
rule `k*` (`f'(k*) = ρ + δ`) lies strictly to its left, because `ρ > n` (discounting). -/
theorem exercise_8_8 {f u : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ)) :
    ∃ kgold : ℝ, 0 < kgold ∧ deriv f kgold = n + δ ∧ cassSteady P < kgold ∧
      ∀ k, 0 ≤ k → k ≠ kgold → f k - (n + δ) * k < f kgold - (n + δ) * kgold := by
  obtain ⟨kg, ⟨hkg, hkg'⟩, -⟩ := P.existsUnique_marginal P.m_pos
  have hks := cassSteady_spec P
  refine ⟨kg, hkg, hkg', stationary_capital_lt_golden_rule_of_strictConcave f _ kg (ρ - n)
    (n + δ) P.f_conc P.f_diff hks.1 hkg P.d_pos hks.2 hkg', fun k hk hne =>
    golden_rule_strictly_maximizes_consumption f kg k (n + δ) P.f_conc hkg hk hne
      (P.f_diff kg hkg) hkg'⟩

end Acemoglu.NeoclassicalGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Technological change, CRRA utility and detrending (Acemoglu §8.6–8.7)

Acemoglu, *Introduction to Modern Economic Growth*, §8.6–8.7, MS pp. 323–330, and
Exercises 8.6, 8.9, 8.13 (1), 8.14.

* `proposition_8_5`: along a path with `r(t) → r*` and consumption growth `ċ/c → g_c ≠ 0`, the
  Euler equation forces `ε_u(c(t)) → (r* − ρ)/g_c`.
* Example 8.1: CRRA has constant relative risk aversion `θ` (`example_8_1_crra`), the `ln`
  limit (`example_8_1_log_limit`), and constant relative risk aversion forces
  `u'(c) = u'(1)c^{−θ}` (`example_8_1_constant_rra`). (8.28)–(8.29), corrected: demands, budget
  exhaustion, optimality and the indirect utility `y^{1−θ}(Σ p_j^{1−σ})^θ/(1 − θ)`
  (`equation_8_28`); the printed formula is refuted (`equation_8_28_printed_false`).
* **Detrending lemma** (`detrend_*`): with CRRA utility and `A(t) = A(0)e^{gt}`, the objective
  (8.30) in normalised consumption `c = c̃/A` is `∫ e^{−dt}u(c)` plus constants, with
  `d = ρ − n − (1 − θ)g`; normalised capital obeys `k̇ = f(k) − c − (n + g + δ)k`; the normalised
  Euler equation is `ċ/c = (r − ρ − θg)/θ`. So the canonical model is Cass's with
  `(d, m) = (ρ − n − (1 − θ)g, n + g + δ)`, `d + m = ρ + δ + θg`; Assumption 4 is `d > 0`, and
  is equivalent to `r* > g + n` (`assumption_4_iff`); (8.32) at the BGP holds iff Assumption 4
  (`equation_8_32`).
* `proposition_8_6`, `proposition_8_7` (= Exercise 8.9): the BGP and the global saddle path of
  normalised capital and consumption (disinvestment allowed, every `k(0) > 0`).
* `example_8_2_x`, `example_8_2_z`: (8.35) and (8.36).
* `section_8_7_patience`: after a fall in `ρ`, normalised consumption falls on impact, then rises
  with capital to a higher steady state.
* Exercises 8.6, 8.13 (1), 8.14 and its missing hypotheses.

Correction (Props 8.6–8.7): with `θ > 1`, Assumption 4 allows `ρ ≤ n`; then the constant
`−1/(1 − θ)` in (8.30) makes the objective diverge (`detrend_objective_constant`), so
Assumption 4′ (`ρ > n`) is also needed, or the constant must be dropped
(`detrend_objective_diverges`, `assumption_4_without_4'`).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans AKMM.ContinuousTime

/-- Acemoglu, Proposition 8.5, MS p. 324 (the preference half): if the Euler equation
`ċ/c = (r − ρ)/ε(t)` holds along a path with `r(t) → r*` and `ċ/c → g_c ≠ 0`, then the
elasticity of marginal utility tends to the constant `(r* − ρ)/g_c`. -/
theorem proposition_8_5 {r gc ε : ℝ → ℝ} {rstar g ρ : ℝ} (hg : g ≠ 0)
    (heuler : ∀ t, gc t * ε t = r t - ρ) (hr : Tendsto r atTop (𝓝 rstar))
    (hgc : Tendsto gc atTop (𝓝 g)) : Tendsto ε atTop (𝓝 ((rstar - ρ) / g)) := by
  have h := (hr.sub_const ρ).div hgc hg
  refine h.congr' ?_
  filter_upwards [hgc.eventually_ne hg] with t ht
  simp only [Pi.div_apply]
  rw [← heuler t]
  field_simp

/-- Acemoglu, Example 8.1, MS pp. 324–325: CRRA utility `(c^{1−θ} − 1)/(1 − θ)` has
`u'(c) = c^{−θ}`, constant relative risk aversion `−u''(c)c/u'(c) = θ`, and its elasticity of
marginal utility (the inverse IES) is `θ`. -/
theorem example_8_1_crra {θ c : ℝ} (hθ : θ ≠ 1) (hc : 0 < c) :
    deriv (crraUtility θ) c = c ^ (-θ) ∧
      saddle_elasticity (crraUtility θ) c = θ := by
  have h1 := (continuousHamiltonian_crra_derivs hθ hc).1
  have hev : deriv (crraUtility θ) =ᶠ[𝓝 c] fun x => x ^ (-θ) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (continuousHamiltonian_crra_derivs hθ hx).1.deriv
  have h2 : deriv (deriv (crraUtility θ)) c = -θ * c ^ (-θ - 1) := by
    rw [hev.deriv_eq]
    exact (continuousHamiltonian_crra_derivs hθ hc).2.deriv
  refine ⟨h1.deriv, ?_⟩
  unfold saddle_elasticity
  rw [h1.deriv, h2, neg_mul, neg_div]
  exact continuousHamiltonian_crra_relative_risk_aversion hc

/-- Acemoglu, Example 8.1, MS p. 325: `ln c` is the limit of `(c^{1−θ} − 1)/(1 − θ)` as
`θ → 1`. -/
theorem example_8_1_log_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun θ => crraUtility θ c) (𝓝[≠] 1) (𝓝 (Real.log c)) := by
  have hd : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0 : ℝ) * Real.log c) 0 :=
    (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt
  rw [Real.rpow_zero, one_mul] at hd
  have hslope := hd.tendsto_slope_zero
  have hmap : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun θ : ℝ => 1 - θ) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact sub_ne_zero.mpr (Ne.symm hθ)
  refine (hslope.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  simp only [Function.comp, crraUtility, zero_add, Real.rpow_zero, smul_eq_mul]
  field_simp

/-- Acemoglu, Example 8.1, MS p. 325: integrating constant relative risk aversion. If
`−u''(c)c/u'(c) = θ` on `(0, ∞)` with `u' > 0`, then `u'(c) = u'(1)c^{−θ}`. -/
theorem example_8_1_constant_rra {u : ℝ → ℝ} {θ : ℝ}
    (hu2 : ∀ c, 0 < c → HasDerivAt (deriv u) (deriv (deriv u) c) c)
    (hpos : ∀ c, 0 < c → 0 < deriv u c)
    (hR : ∀ c, 0 < c → -(deriv (deriv u) c) * c / deriv u c = θ) :
    ∀ c, 0 < c → deriv u c = deriv u 1 * c ^ (-θ) := by
  -- `φ(c) = u'(c) c^θ` has zero derivative on `(0, ∞)`
  have hφ : ∀ c, 0 < c → HasDerivAt (fun x => deriv u x * x ^ θ) 0 c := by
    intro c hc
    have h := (hu2 c hc).mul (Real.hasDerivAt_rpow_const (p := θ) (Or.inl hc.ne'))
    convert h using 1
    have hR' := hR c hc
    have hu := hpos c hc
    rw [div_eq_iff hu.ne'] at hR'
    have hsplit : c ^ (θ - 1) * c = c ^ θ := by
      rw [Real.rpow_sub_one hc.ne']; field_simp
    have : deriv (deriv u) c * c ^ θ + deriv u c * (θ * c ^ (θ - 1)) =
        c ^ (θ - 1) * (deriv (deriv u) c * c + θ * deriv u c) := by
      rw [← hsplit]; ring
    rw [this]
    have h0 : deriv (deriv u) c * c + θ * deriv u c = 0 := by linarith
    rw [h0, mul_zero]
  have hconst : ∀ c, 0 < c → deriv u c * c ^ θ = deriv u 1 * 1 ^ θ := by
    intro c hc
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hφ x hx).deriv) hc (mem_Ioi.mpr one_pos)
  intro c hc
  have h := hconst c hc
  rw [Real.one_rpow, mul_one] at h
  rw [← h, mul_assoc, ← Real.rpow_add hc]
  simp

/-- **Detrending the objective (8.30).** With per-capita consumption `c̃ = e^{gt}c` (normalised
`c`, `A(0) = 1`), the integrand of (8.30) is `e^{−dt}u(c)` plus a term independent of the plan,
where `u` is CRRA and `d = ρ − n − (1 − θ)g`. -/
theorem detrend_integrand {θ ρ n g c t : ℝ} (hθ : θ ≠ 1) (hc : 0 < c) :
    Real.exp (-(ρ - n) * t) * crraUtility θ (Real.exp (g * t) * c) =
      Real.exp (-(ρ - n - (1 - θ) * g) * t) * crraUtility θ c +
        (Real.exp (-(ρ - n - (1 - θ) * g) * t) - Real.exp (-(ρ - n) * t)) / (1 - θ) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have hp : (Real.exp (g * t) * c) ^ (1 - θ) = Real.exp ((1 - θ) * g * t) * c ^ (1 - θ) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hc.le, ← Real.exp_mul]
    ring_nf
  have he : Real.exp (-(ρ - n - (1 - θ) * g) * t) =
      Real.exp (-(ρ - n) * t) * Real.exp ((1 - θ) * g * t) := by
    rw [← Real.exp_add]; ring_nf
  simp only [crraUtility]
  rw [hp, he]
  field_simp
  ring

/-- **Detrending capital.** If aggregate capital obeys `K̇ = AL f(K/(AL)) − C − δK` with
`A(t)L(t) = A₀e^{(g+n)t}` (constant returns), then `k = K/(AL)` and `c = C/(AL)` satisfy
`k̇ = f(k) − c − (n + g + δ)k`. -/
theorem detrend_capital {f K C : ℝ → ℝ} {A₀ g n δ t : ℝ} (hA : 0 < A₀)
    (hK : HasDerivAt K (A₀ * Real.exp ((g + n) * t) * f (K t / (A₀ * Real.exp ((g + n) * t))) -
      C t - δ * K t) t) :
    HasDerivAt (fun s => K s / (A₀ * Real.exp ((g + n) * s)))
      (f (K t / (A₀ * Real.exp ((g + n) * t))) - C t / (A₀ * Real.exp ((g + n) * t)) -
        (n + g + δ) * (K t / (A₀ * Real.exp ((g + n) * t)))) t := by
  have hE : HasDerivAt (fun s => A₀ * Real.exp ((g + n) * s))
      (A₀ * (Real.exp ((g + n) * t) * (g + n))) t := by
    have := ((hasDerivAt_id t).const_mul (g + n)).exp.const_mul A₀
    simpa [mul_comm] using this
  have hpos : A₀ * Real.exp ((g + n) * t) ≠ 0 := (mul_pos hA (Real.exp_pos _)).ne'
  convert hK.div hE hpos using 1
  field_simp
  ring

/-- **Detrending the Euler equation (8.31).** If per-capita consumption `c̃ = A₀e^{gt}c`
satisfies `dc̃/dt = c̃ (r − ρ)/θ`, then normalised consumption satisfies
`ċ = c (r − ρ − θg)/θ`. -/
theorem detrend_euler {c : ℝ → ℝ} {A₀ g θ ρ r t : ℝ} (hA : 0 < A₀) (hθ : θ ≠ 0)
    (h : HasDerivAt (fun s => A₀ * Real.exp (g * s) * c s)
      (A₀ * Real.exp (g * t) * c t * ((r - ρ) / θ)) t) :
    HasDerivAt c (c t * ((r - ρ - θ * g) / θ)) t := by
  have hE : HasDerivAt (fun s => A₀ * Real.exp (g * s))
      (A₀ * (Real.exp (g * t) * g)) t := by
    have := ((hasDerivAt_id t).const_mul g).exp.const_mul A₀
    simpa [mul_comm] using this
  have hpos : A₀ * Real.exp (g * t) ≠ 0 := (mul_pos hA (Real.exp_pos _)).ne'
  have hd := h.div hE hpos
  have hfun : ((fun s => A₀ * Real.exp (g * s) * c s) / fun s => A₀ * Real.exp (g * s)) = c := by
    funext s
    have : A₀ * Real.exp (g * s) ≠ 0 := (mul_pos hA (Real.exp_pos _)).ne'
    simp only [Pi.div_apply]
    field_simp
  rw [hfun] at hd
  convert hd using 1
  field_simp

/-- Acemoglu, Assumption 4, MS p. 327: `ρ − n > (1 − θ)g` is equivalent to `r* > g + n` with
`r* = ρ + θg` the BGP interest rate; it is `d > 0` for the detrended discount rate. -/
theorem assumption_4_iff {ρ n θ g : ℝ} :
    ρ - n > (1 - θ) * g ↔ ρ + θ * g > g + n := by
  constructor <;> intro h <;> linarith

/-- Acemoglu, MS p. 328: Assumption 4 strengthens Assumption 4′ when `θ < 1` (and `g ≥ 0`). -/
theorem assumption_4_strengthens {ρ n θ g : ℝ} (hθ : θ < 1) (hg : 0 ≤ g)
    (h4 : ρ - n > (1 - θ) * g) : ρ > n := by
  nlinarith

/-- Correction to Propositions 8.6–8.7: when `θ > 1` and `ρ ≤ n`, (8.30) diverges to `+∞`
for every per-capita consumption path with `c̃^{1−θ} ≤ 1/2` (e.g. every path with
`c̃ ≥ 2^{1/(θ−1)}`, which a growing path eventually is), because of the constant
`−1/(1 − θ)`: the integrand is at least `1/(2(θ − 1))`. -/
theorem detrend_objective_diverges {θ ρ n : ℝ} (hθ : 1 < θ) (hρn : ρ ≤ n) {c : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0))
    (hhalf : ∀ t, 0 ≤ t → c t ^ (1 - θ) ≤ 1 / 2) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * crraUtility θ (c t)) atTop
      atTop := by
  have hθ1 : 0 < θ - 1 := by linarith
  have hlow : ∀ t, 0 ≤ t →
      1 / (2 * (θ - 1)) ≤ Real.exp (-(ρ - n) * t) * crraUtility θ (c t) := by
    intro t ht
    have he : 1 ≤ Real.exp (-(ρ - n) * t) := Real.one_le_exp (by nlinarith)
    have e : crraUtility θ (c t) = (1 - c t ^ (1 - θ)) / (θ - 1) := by
      have h1 : 1 - θ ≠ 0 := by linarith
      simp only [crraUtility]
      field_simp
      ring
    have hu : 1 / (2 * (θ - 1)) ≤ crraUtility θ (c t) := by
      rw [e, div_le_div_iff₀ (by positivity) hθ1]
      nlinarith [hhalf t ht]
    have hu0 : 0 ≤ 1 / (2 * (θ - 1)) := by positivity
    nlinarith
  have hcont : ContinuousOn (fun t => Real.exp (-(ρ - n) * t) * crraUtility θ (c t)) (Ici 0) := by
    have hp : ContinuousOn (fun t => c t ^ (1 - θ)) (Ici 0) :=
      hcc.rpow_const fun t ht => Or.inl (hc t ht).ne'
    have : ContinuousOn (fun t => crraUtility θ (c t)) (Ici 0) := by
      simp only [crraUtility]
      exact (hp.sub continuousOn_const).div_const _
    exact (Continuous.continuousOn (by fun_prop)).mul this
  have hbound : ∀ T, 0 ≤ T → T * (1 / (2 * (θ - 1))) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * crraUtility θ (c t) := by
    intro T hT
    have h := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 1 / (2 * (θ - 1))))
      ((hcont.mono fun t ht => (mem_Icc.mp (by simpa [hT] using ht)).1).intervalIntegrable)
      fun t ht => hlow t ht.1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const (by positivity : (0 : ℝ) <
    1 / (2 * (θ - 1))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact hbound T hT

/-- The parameters of the correction: `θ = 2`, `g = 1`, `ρ = n = 0` satisfy Assumption 4
(`ρ − n > (1 − θ)g`) but not Assumption 4′ (`ρ > n`). -/
theorem assumption_4_without_4' :
    (0 : ℝ) - 0 > (1 - 2) * 1 ∧ ¬ ((0 : ℝ) > 0) := by norm_num

/-- CRRA: `−u'(c)/u''(c) = c/θ`. -/
theorem detrend_crra_ratio {θ c : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hc : 0 < c) :
    -(deriv (crraUtility θ) c) / deriv (deriv (crraUtility θ)) c = c / θ := by
  have hev : deriv (crraUtility θ) =ᶠ[𝓝 c] fun x => x ^ (-θ) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (continuousHamiltonian_crra_derivs hθ1 hx).1.deriv
  have h2 : deriv (deriv (crraUtility θ)) c = -θ * c ^ (-θ - 1) := by
    rw [hev.deriv_eq]
    exact (continuousHamiltonian_crra_derivs hθ1 hc).2.deriv
  rw [(continuousHamiltonian_crra_derivs hθ1 hc).1.deriv, h2]
  have hsplit : c ^ (-θ - 1) * c = c ^ (-θ) := by
    rw [Real.rpow_sub_one hc.ne']; field_simp
  have hp := Real.rpow_pos_of_pos hc (-θ - 1)
  rw [← hsplit]
  field_simp

/-- Acemoglu, Proposition 8.6, MS p. 328. The canonical model (labour-augmenting progress at
rate `g`, CRRA (8.30)), detrended to Cass's model with `(d, m) = (ρ − n − (1 − θ)g, n + g + δ)`;
`P` contains Assumption 4 (`d > 0`) and Assumptions 1–3. Then (8.33) `f'(k*) = ρ + δ + θg` has
a unique positive solution; (8.34) `c* = f(k*) − (n + g + δ)k* > 0`; the BGP (constant
normalised capital and consumption) solves the normalised system with the transversality
condition (8.32) and is the only constant solution; along it per-capita consumption
`A₀e^{gt}c*` and output per capita `A₀e^{gt}f(k*)` grow at the rate `g`. -/
theorem proposition_8_6 {f : ℝ → ℝ} {θ ρ n g δ A₀ : ℝ}
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + g + δ) * cassSteady P ∧
    0 < cassSteadyConsumption P ∧
    AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
      (n + g + δ) (fun _ => cassSteady P) (fun _ => cassSteadyConsumption P)
      (fun t => Real.exp (-(ρ - n - (1 - θ) * g) * t) *
        deriv (crraUtility θ) (cassSteadyConsumption P)) ∧
    Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
      deriv (crraUtility θ) (cassSteadyConsumption P) * cassSteady P) atTop (𝓝 0) ∧
    (∀ kbar cbar : ℝ, ∀ μ : ℝ → ℝ, 0 < kbar → 0 < cbar →
      AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
        (n + g + δ) (fun _ => kbar) (fun _ => cbar) μ →
        kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    (∀ t, HasDerivAt (fun s => A₀ * Real.exp (g * s) * cassSteadyConsumption P)
      (g * (A₀ * Real.exp (g * t) * cassSteadyConsumption P)) t) ∧
    (∀ t, HasDerivAt (fun s => A₀ * Real.exp (g * s) * f (cassSteady P))
      (g * (A₀ * Real.exp (g * t) * f (cassSteady P))) t) := by
  have hks := cassSteady_spec P
  have hrd : ρ - n - (1 - θ) * g + (n + g + δ) = ρ + δ + θ * g := by ring
  obtain ⟨hsol, htvc⟩ := steady_solution_const P
  have hgrow : ∀ (x t : ℝ), HasDerivAt (fun s => A₀ * Real.exp (g * s) * x)
      (g * (A₀ * Real.exp (g * t) * x)) t := fun x t => by
    have := (((hasDerivAt_id t).const_mul g).exp.const_mul A₀).mul_const x
    simp only [id] at this
    convert this using 1
    ring
  refine ⟨?_, by rw [hks.2, hrd], rfl, cassSteadyConsumption_pos P, hsol, htvc,
    fun kbar cbar μ hk hc hs => steady_constant_solution P hk hc hs, hgrow _, hgrow _⟩
  have h := P.existsUnique_steady
  rwa [hrd] at h

/-- Acemoglu, Proposition 8.7, MS p. 328 (Exercise 8.9), with disinvestment allowed and from
every `k(0) > 0`: there is a unique path of normalised capital and consumption solving
`k̇ = f(k) − c − (n + g + δ)k`, `ċ/c = (f'(k) − δ − ρ − θg)/θ` with the transversality
condition (8.32) (equivalently, converging to the BGP); it is catching-up optimal for the
detrended problem, and `k ↑ k*`, `c ↑ c*` if `k(0) < k*`, `k ↓ k*`, `c ↓ c*` if `k(0) > k*`
(the book prints "`c(t) ↓ k*`"). -/
theorem proposition_8_7 {f : ℝ → ℝ} {θ ρ n g δ k0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) (hk0 : 0 < k0) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
        (n + g + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 < t → HasDerivAt c (c t * ((deriv f (k t) - δ - ρ - θ * g) / θ)) t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) * deriv (crraUtility θ) (c T) *
        k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      saddle_CatchingUp f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) k0 c ∧
      ∀ k' c' μ' : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ)
        (ρ - n - (1 - θ) * g) (n + g + δ) k' c' μ' → (∀ t, 0 ≤ t → 0 < k' t) → k' 0 = k0 →
        (Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
            deriv (crraUtility θ) (c' T) * k' T) atTop (𝓝 0) ∨
          (Tendsto k' atTop (𝓝 (cassSteady P)) ∧
            Tendsto c' atTop (𝓝 (cassSteadyConsumption P)))) →
        ∀ t, 0 ≤ t → k' t = k t ∧ c' t = c t := by
  obtain ⟨k, c, μ, h0, hsol, hk, htvc, hlim, hclim, hmono, hanti, -, heul, -⟩ :=
    saddle_exists P (saddle_crra_uprime_tendsto hθ hθ1) hk0
  have hopt := saddle_catchingUp_of_solution P hsol hk htvc
  rw [h0] at hopt
  refine ⟨k, c, μ, h0, hsol, hk, fun t ht => ?_, htvc, hlim, hclim, hmono, hanti, hopt,
    fun k' c' μ' hsol' hk' h0' htv => saddle_unique P hsol hk htvc hsol' hk' (h0'.trans h0.symm)
      htv⟩
  have h := heul t ht
  rw [detrend_crra_ratio hθ hθ1 (hsol.1 t ht.le)] at h
  convert h using 1
  field_simp
  ring

/-- Acemoglu, Exercise 8.9, MS p. 339: Proposition 8.7 (`proposition_8_7`): from every
`k(0) > 0` the normalised capital stock converges monotonically to `k*`. -/
theorem exercise_8_9 {f : ℝ → ℝ} {θ ρ n g δ k0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) (hk0 : 0 < k0) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
        (n + g + δ) k c μ ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0)) := by
  obtain ⟨k, c, μ, h0, hsol, -, -, -, hlim, -, hmono, hanti, -⟩ := proposition_8_7 hθ hθ1 P hk0
  exact ⟨k, c, μ, h0, hsol, hlim, fun h => (hmono h).1, fun h => (hanti h).1⟩

/-- Acemoglu, Example 8.2, (8.35), MS p. 329: with `f(k) = k^α` and
`k̇ = k^α − (δ + g + n)k − c`, the variable `x = k^{α−1}` satisfies
`ẋ/x = −(1 − α)(x − δ − g − n − z)` with `z = c/k`. -/
theorem example_8_2_x {k c : ℝ → ℝ} {α δ g n t : ℝ} (hk : 0 < k t)
    (hkd : HasDerivAt k (k t ^ α - (δ + g + n) * k t - c t) t) :
    HasDerivAt (fun s => k s ^ (α - 1))
      (k t ^ (α - 1) * (-(1 - α) * (k t ^ (α - 1) - δ - g - n - c t / k t))) t := by
  have h := hkd.rpow_const (p := α - 1) (Or.inl hk.ne')
  convert h using 1
  have e1 : k t ^ α = k t ^ (α - 1) * k t := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  have e2 : k t ^ (α - 1 - 1) * k t = k t ^ (α - 1) := by
    rw [Real.rpow_sub_one hk.ne' (α - 1)]; field_simp
  rw [e1, ← e2]
  field_simp
  ring

/-- Acemoglu, Example 8.2, (8.36), MS p. 329: with the Euler equation
`ċ/c = (αk^{α−1} − δ − ρ − θg)/θ`, `z = c/k` satisfies
`ż/z = ((α − θ)x − (1 − θ)δ + θn)/θ − ρ/θ + z` (as printed: the survey's check confirms it). -/
theorem example_8_2_z {k c : ℝ → ℝ} {α δ g n ρ θ t : ℝ} (hk : 0 < k t) (hθ : θ ≠ 0)
    (hkd : HasDerivAt k (k t ^ α - (δ + g + n) * k t - c t) t)
    (hcd : HasDerivAt c (c t * ((α * k t ^ (α - 1) - δ - ρ - θ * g) / θ)) t) :
    HasDerivAt (fun s => c s / k s)
      (c t / k t * (((α - θ) * k t ^ (α - 1) - (1 - θ) * δ + θ * n) / θ - ρ / θ +
        c t / k t)) t := by
  have h := hcd.div hkd hk.ne'
  convert h using 1
  have e1 : k t ^ α = k t ^ (α - 1) * k t := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  rw [e1]
  field_simp
  ring

/-- Acemoglu, §8.7, MS pp. 329–330, Figure 8.2: an unanticipated permanent fall in the discount
rate from `ρ` to `ρ' < ρ`, starting at the old BGP `k*`. In the detrended model a fall in `ρ` is a
fall in `d` at fixed `m` (EconomicGrowth's `patience_rise`). The new equilibrium path (a solution
with the transversality condition, unique by `saddle_unique`) has: `k** > k*`; normalised
consumption jumps down below `c*` on impact, then rises strictly with capital to `c** > c*`. -/
theorem section_8_7_patience {f u : ℝ → ℝ} {θ ρ ρ' n g δ : ℝ}
    (P₁ : CassPrimitives f u (ρ - n - (1 - θ) * g) (n + g + δ))
    (P₂ : CassPrimitives f u (ρ' - n - (1 - θ) * g) (n + g + δ)) (hρ : ρ' < ρ) :
    cassSteady P₁ < cassSteady P₂ ∧ cassSteadyConsumption P₁ < cassSteadyConsumption P₂ ∧
    ∃ k c μ : ℝ → ℝ, k 0 = cassSteady P₁ ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ' - n - (1 - θ) * g) (n + g + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      Tendsto (fun T => Real.exp (-(ρ' - n - (1 - θ) * g) * T) * deriv u (c T) * k T) atTop
        (𝓝 0) ∧
      c 0 < cassSteadyConsumption P₁ ∧
      StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P₂)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P₂)) := by
  have hks1 := (cassSteady_spec P₁).1
  obtain ⟨hlt0, -⟩ := steady_strictAnti_discount P₂ P₁ (by linarith)
  obtain ⟨a, q, h0, hc, hint, -⟩ := ramseySaddle_path P₂ hks1 hlt0.le
  obtain ⟨-, -, -, h9A1, h9A2, htvc, -⟩ := ramseySaddle_of_interior P₂ hc hint
  obtain ⟨hlt, hmono, hcmono, himpact, hclt, hk, hcon⟩ :=
    patience_rise P₁ P₂ (by linarith) hc h0
  exact ⟨hlt, hclt, a.capital, a.consumption, fun s => discount (ρ' - n - (1 - θ) * g) s * q s,
    h0, ⟨a.consumption_pos, a.consumption_continuous, fun t ht => a.hasDerivAt_capital' ht,
      h9A1, h9A2⟩, hc.capital_pos, htvc, himpact, hmono, hcmono, hk, hcon⟩

/-- Acemoglu, Exercise 8.6, MS p. 338: without technological progress `k*` does not depend on
the curvature of utility (`f'(k*) = ρ + δ` for any `θ`), but with `g > 0` it does:
`f'(k*) = ρ + δ + θg`, so a higher `θ` (lower IES) gives strictly lower `k*`. -/
theorem exercise_8_6 {f : ℝ → ℝ} {θ₁ θ₂ ρ n g δ : ℝ}
    (P₁ : CassPrimitives f (crraUtility θ₁) (ρ - n - (1 - θ₁) * g) (n + g + δ))
    (P₂ : CassPrimitives f (crraUtility θ₂) (ρ - n - (1 - θ₂) * g) (n + g + δ)) :
    (g = 0 → cassSteady P₁ = cassSteady P₂) ∧
    (0 < g → θ₁ < θ₂ → cassSteady P₂ < cassSteady P₁) := by
  constructor
  · intro hg
    subst hg
    refine (cassSteady_eq P₂ (cassSteady_spec P₁).1 ?_).symm
    rw [(cassSteady_spec P₁).2]
    ring
  · intro hg hθ
    rw [cassSteady_eq_marginalInverse P₁ P₂, cassSteady_eq_marginalInverse P₁ P₁]
    exact marginalInverse_strictAnti P₁ (add_pos P₁.d_pos P₁.m_pos)
      (add_pos P₂.d_pos P₂.m_pos) (by nlinarith)

/-- Acemoglu, Exercise 8.13 (1), MS p. 340, the parts that are determinate: after a rise in the
growth rate `g < g'` (with `θ > 0`), the normalised steady-state capital falls,
`f'(k*) = ρ + δ + θg` rising; from the old BGP the new equilibrium path has normalised capital
and consumption falling strictly to the new BGP. (Whether consumption rises or falls on impact
is not determined by the book's assumptions; not formalised.) -/
theorem exercise_8_13 {f u : ℝ → ℝ} {θ ρ n g g' δ : ℝ} (hθ : 0 < θ) (hg : g < g')
    (P₁ : CassPrimitives f u (ρ - n - (1 - θ) * g) (n + g + δ))
    (P₂ : CassPrimitives f u (ρ - n - (1 - θ) * g') (n + g' + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) :
    cassSteady P₂ < cassSteady P₁ ∧
    ∃ k c μ : ℝ → ℝ, k 0 = cassSteady P₁ ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n - (1 - θ) * g') (n + g' + δ) k c μ ∧
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g') * T) * deriv u (c T) * k T) atTop
        (𝓝 0) ∧
      StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P₂)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P₂)) := by
  have hlt : cassSteady P₂ < cassSteady P₁ := by
    rw [cassSteady_eq_marginalInverse P₁ P₂, cassSteady_eq_marginalInverse P₁ P₁]
    exact marginalInverse_strictAnti P₁ (add_pos P₁.d_pos P₁.m_pos)
      (add_pos P₂.d_pos P₂.m_pos) (by nlinarith)
  obtain ⟨k, c, μ, h0, hsol, -, htvc, hlim, hclim, -, hanti, -⟩ :=
    saddle_exists P₂ hu (cassSteady_spec P₁).1
  obtain ⟨hka, hca⟩ := hanti hlt
  exact ⟨hlt, k, c, μ, h0, hsol, htvc, hka, hca, hlim, hclim⟩

/-- Acemoglu, Exercise 8.14, MS p. 340, corrected: `θ > 1` gives Assumption 4
(`ρ − n > (1 − θ)g`, hence the transversality condition at the BGP) when `g ≥ 0` and
`ρ > n`. -/
theorem exercise_8_14 {θ ρ n g : ℝ} (hθ : 1 < θ) (hg : 0 ≤ g) (hρn : n < ρ) :
    ρ - n > (1 - θ) * g := by
  nlinarith

/-- Acemoglu, Exercise 8.14 as printed ("`θ > 1` ensures that the transversality condition is
always satisfied") is false without `ρ > n`: `θ = 2`, `g = 0`, `ρ = n` violates Assumption 4. -/
theorem exercise_8_14_printed_false :
    ¬ ∀ θ ρ n g : ℝ, 1 < θ → ρ - n > (1 - θ) * g := by
  intro h
  have := h 2 0 0 0 (by norm_num)
  norm_num at this

/-- Exercise 8.14: nor without `g ≥ 0`: `θ = 2`, `g = −1`, `ρ − n = 1/2` violates
Assumption 4. -/
theorem exercise_8_14_needs_growth :
    ¬ ∀ θ ρ n g : ℝ, 1 < θ → n < ρ → ρ - n > (1 - θ) * g := by
  intro h
  have := h 2 (1 / 2) 0 (-1) (by norm_num) (by norm_num)
  norm_num at this

/-- The tangent-line inequality for `c^{1−θ}/(1 − θ)`: `φ(c) ≤ φ(x) + x^{−θ}(c − x)`. -/
theorem detrend_crra_tangent {θ c x : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hc : 0 < c) (hx : 0 < x) :
    c ^ (1 - θ) / (1 - θ) ≤ x ^ (1 - θ) / (1 - θ) + x ^ (-θ) * (c - x) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  have hu : crraUtility θ = fun y : ℝ => 1 / (1 - θ) * y ^ (1 - θ) + -(1 / (1 - θ)) := by
    funext y; simp only [crraUtility]; ring
  obtain ⟨-, -, -, -, -, -, -, -, hconc⟩ :=
    ramseySaddle_power_props (1 / (1 - θ)) (-(1 / (1 - θ))) (1 - θ)
      (by rw [one_div, inv_mul_cancel₀ h1]; exact one_pos) (by linarith)
  rw [← hu] at hconc
  have hs := RamseyCassKoopmans.concave_support hconc.concaveOn (mem_Ioi.mpr hx)
    (mem_Ioi.mpr hc) (continuousHamiltonian_crra_derivs hθ1 hx).1
  simp only [crraUtility] at hs
  have e : (c ^ (1 - θ) - 1) / (1 - θ) - (x ^ (1 - θ) - 1) / (1 - θ) =
      c ^ (1 - θ) / (1 - θ) - x ^ (1 - θ) / (1 - θ) := by ring
  linarith

/-- Acemoglu, (8.28)–(8.29), MS p. 325, corrected. With `θ > 0`, `θ ≠ 1`, `σ = 1/θ`, prices
`p > 0` and income `y > 0`, the demands `x_j = y p_j^{−σ}/Σᵢ pᵢ^{1−σ}` exhaust the budget, maximise
`Σ c_j^{1−θ}/(1 − θ)` over all positive bundles with `Σ p_j c_j ≤ y`, and the maximum (the
indirect utility) is `v(p, y) = y^{1−θ} (Σ p_j^{1−σ})^{θ}/(1 − θ)`. -/
theorem equation_8_28 {N : ℕ} {θ y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hy : 0 < y)
    (p : Fin N → ℝ) (hp : ∀ j, 0 < p j) (hN : 0 < N) :
    let S := ∑ j, p j ^ (1 - 1 / θ)
    let x : Fin N → ℝ := fun j => y * p j ^ (-(1 / θ)) / S
    (∑ j, p j * x j = y) ∧
    (∑ j, x j ^ (1 - θ) / (1 - θ) = y ^ (1 - θ) * S ^ θ / (1 - θ)) ∧
    ∀ c : Fin N → ℝ, (∀ j, 0 < c j) → ∑ j, p j * c j ≤ y →
      ∑ j, c j ^ (1 - θ) / (1 - θ) ≤ ∑ j, x j ^ (1 - θ) / (1 - θ) := by
  intro S x
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  have hS : 0 < S := Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (hp j) _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  have hx : ∀ j, 0 < x j := fun j =>
    div_pos (mul_pos hy (Real.rpow_pos_of_pos (hp j) _)) hS
  have hpx : ∀ j, p j * x j = y / S * p j ^ (1 - 1 / θ) := by
    intro j
    simp only [x]
    rw [Real.rpow_sub (hp j), Real.rpow_one, Real.rpow_neg (hp j).le]
    field_simp
  -- `x_j^{−θ} = (y/S)^{−θ} p_j`
  have hxθ : ∀ j, x j ^ (-θ) = (y / S) ^ (-θ) * p j := by
    intro j
    have e : x j = y / S * p j ^ (-(1 / θ)) := by simp only [x]; ring
    rw [e, Real.mul_rpow (div_pos hy hS).le (Real.rpow_pos_of_pos (hp j) _).le,
      ← Real.rpow_mul (hp j).le]
    congr 1
    rw [show -(1 / θ) * -θ = 1 by field_simp, Real.rpow_one]
  -- `x_j^{1−θ} = (y/S)^{1−θ} p_j^{1−σ}`
  have hx1θ : ∀ j, x j ^ (1 - θ) = (y / S) ^ (1 - θ) * p j ^ (1 - 1 / θ) := by
    intro j
    have e : x j = y / S * p j ^ (-(1 / θ)) := by simp only [x]; ring
    rw [e, Real.mul_rpow (div_pos hy hS).le (Real.rpow_pos_of_pos (hp j) _).le,
      ← Real.rpow_mul (hp j).le]
    congr 2
    field_simp
    ring
  have hSdef : S = ∑ j, p j ^ (1 - 1 / θ) := rfl
  clear_value x S
  refine ⟨?_, ?_, fun c hc hbud => ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => hpx j, ← Finset.mul_sum, ← hSdef]
    field_simp
  · rw [Finset.sum_congr rfl fun j _ => by rw [hx1θ j], ← Finset.sum_div, ← Finset.mul_sum,
      ← hSdef]
    congr 1
    rw [Real.div_rpow hy.le hS.le, Real.rpow_sub hS, Real.rpow_one]
    field_simp
  · have htan : ∀ j, c j ^ (1 - θ) / (1 - θ) ≤
        x j ^ (1 - θ) / (1 - θ) + (y / S) ^ (-θ) * (p j * c j - p j * x j) := by
      intro j
      have := detrend_crra_tangent hθ hθ1 (hc j) (hx j)
      rw [hxθ j] at this
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => htan j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j _ => hpx j, ← Finset.mul_sum, ← hSdef] at hsum
    have hlam : 0 ≤ (y / S) ^ (-θ) := (Real.rpow_pos_of_pos (div_pos hy hS) _).le
    have hb : ∑ j, p j * c j - y / S * S ≤ 0 := by
      have : y / S * S = y := by field_simp
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hlam hb
    linarith

/-- Acemoglu, MS p. 325, the indirect utility **as printed**,
`v = y^{(σ−1)/σ}/[Σ p_j^{1−σ}]^{1/σ}`, is false: it is always positive, while for `θ > 1`
every bundle has negative utility `Σ c_j^{1−θ}/(1 − θ) < 0`, so the maximum (`equation_8_28`)
is negative. (The price term belongs in the numerator and the factor `1/(1 − θ)` is missing.) -/
theorem equation_8_28_printed_false {N : ℕ} {θ y : ℝ} (hθ : 1 < θ) (hy : 0 < y)
    (p : Fin N → ℝ) (hp : ∀ j, 0 < p j) (hN : 0 < N) :
    let σ := 1 / θ
    let S := ∑ j, p j ^ (1 - σ)
    y ^ (1 - θ) * S ^ θ / (1 - θ) < 0 ∧ 0 < y ^ ((σ - 1) / σ) / S ^ (1 / σ) := by
  intro σ S
  have hS : 0 < S := Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (hp j) _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  exact ⟨div_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hy _)
    (Real.rpow_pos_of_pos hS _)) (by linarith),
    div_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hS _)⟩

/-- Acemoglu, (8.32) at the BGP, MS p. 327: with `f'(k*) = ρ + δ + θg` the transversality
condition reads `k* exp(−(ρ − (1 − θ)g − n)t) → 0`, which holds iff `ρ − n > (1 − θ)g`
(Assumption 4). -/
theorem equation_8_32 {ρ n θ g ks : ℝ} (hks : 0 < ks) :
    Tendsto (fun t => ks * Real.exp (-(ρ - (1 - θ) * g - n) * t)) atTop (𝓝 0) ↔
      ρ - n > (1 - θ) * g := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hge : ∀ t : ℝ, 0 ≤ t → ks ≤ ks * Real.exp (-(ρ - (1 - θ) * g - n) * t) := by
      intro t ht
      have : 1 ≤ Real.exp (-(ρ - (1 - θ) * g - n) * t) := Real.one_le_exp (by nlinarith)
      nlinarith
    have hlim : ks ≤ 0 := ge_of_tendsto h (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hge t ht)
    linarith
  · intro h
    have := (saddle_exp_tendsto_zero (a := -(ρ - (1 - θ) * g - n)) (by linarith)).const_mul ks
    simpa using this

end Acemoglu.NeoclassicalGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Policy: capital-income and investment taxes (Acemoglu §8.8–8.9)

Acemoglu, *Introduction to Modern Economic Growth*, §8.8–8.9, MS pp. 330–335, and
Exercises 8.18 and 8.23.

* `equation_8_37`: with the net return `r = (1 − τ)(f'(k) − δ)` the normalised Euler equation is
  `ċ/c = ((1 − τ)(f'(k) − δ) − ρ − θg)/θ`; it is stationary iff `f'(k) = δ + (ρ + θg)/(1 − τ)`
  (8.37); the steady state `k*(τ)` exists, is unique, and is strictly decreasing in `τ`
  (`equation_8_37_strictAnti`).
* §8.9: the steady-state capital stock with an investment tax (`section_8_9_capital`), the
  capital–output ratio `K/Y = (K/AH)^α`, (8.41) `Y(τ)/Y(τ') = ((1 + τ')/(1 + τ))^{(1−α)/α}`
  (`equation_8_41`), and the two numerical illustrations `8^{1/2} ∈ (2.8, 2.9)` ("≈ 3") and
  `8² = 64` (`section_8_9_numbers`).
* Exercise 8.18 (steady state with investment taxes financing a public good), Exercise 8.23
  (capital-income taxes are neutral in the Solow model, depress `k*` in the neoclassical one).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans AKMM.ContinuousTime

/-- Acemoglu, §8.8, MS p. 332: with the capital-income tax the household's net rate of return
is `r = (1 − τ)(f'(k) − δ)`, so the normalised Euler equation (from `detrend_euler`) is
`ċ/c = ((1 − τ)(f'(k) − δ) − ρ − θg)/θ`, and normalised consumption is stationary iff (8.37)
`f'(k) = δ + (ρ + θg)/(1 − τ)`. -/
theorem equation_8_37 {c : ℝ → ℝ} {A₀ g θ ρ τ δ fk t : ℝ} (hA : 0 < A₀) (hθ : θ ≠ 0)
    (hτ : τ < 1)
    (h : HasDerivAt (fun s => A₀ * Real.exp (g * s) * c s)
      (A₀ * Real.exp (g * t) * c t * (((1 - τ) * (fk - δ) - ρ) / θ)) t) :
    HasDerivAt c (c t * (((1 - τ) * (fk - δ) - ρ - θ * g) / θ)) t ∧
      ((1 - τ) * (fk - δ) - ρ - θ * g = 0 ↔ fk = δ + (ρ + θ * g) / (1 - τ)) := by
  refine ⟨detrend_euler hA hθ h, ?_⟩
  have h1 : 1 - τ ≠ 0 := by linarith
  constructor
  · intro h0
    field_simp
    linarith
  · intro h0
    rw [h0]
    field_simp
    ring

/-- Acemoglu, §8.8, MS p. 332: the after-tax steady state `k*(τ) = g(δ + (ρ + θg)/(1 − τ))`
(`g` the inverse marginal product) solves (8.37), and higher capital-income taxes give strictly
lower `k*`: for `τ₁ < τ₂ < 1` and `ρ + θg > 0`, `k*(τ₂) < k*(τ₁)`. -/
theorem equation_8_37_strictAnti {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {ρ θ g δ τ₁ τ₂ : ℝ} (hr : 0 < ρ + θ * g) (hδ : 0 ≤ δ) (h12 : τ₁ < τ₂) (h2 : τ₂ < 1) :
    deriv f (marginalInverse P (δ + (ρ + θ * g) / (1 - τ₁))) = δ + (ρ + θ * g) / (1 - τ₁) ∧
    deriv f (marginalInverse P (δ + (ρ + θ * g) / (1 - τ₂))) = δ + (ρ + θ * g) / (1 - τ₂) ∧
    marginalInverse P (δ + (ρ + θ * g) / (1 - τ₂)) <
      marginalInverse P (δ + (ρ + θ * g) / (1 - τ₁)) := by
  have hp1 : 0 < 1 - τ₁ := by linarith
  have hp2 : 0 < 1 - τ₂ := by linarith
  have hr1 : 0 < δ + (ρ + θ * g) / (1 - τ₁) := by positivity
  have hr2 : 0 < δ + (ρ + θ * g) / (1 - τ₂) := by positivity
  refine ⟨(marginalInverse_spec P hr1).2, (marginalInverse_spec P hr2).2,
    marginalInverse_strictAnti P hr1 hr2 ?_⟩
  have : (ρ + θ * g) / (1 - τ₁) < (ρ + θ * g) / (1 - τ₂) :=
    div_lt_div_of_pos_left hr hp2 (by linarith)
  linarith

/-- Acemoglu, §8.9, MS p. 333: with `Y = K^{1−α}(AH)^α` and the investment tax, the steady-state
Euler condition `(1 − α)(AH/K)^α/(1 + τ) = ρ + δ` holds iff
`K = (1 − α)^{1/α} AH / [(1 + τ)(ρ + δ)]^{1/α}`; and `K/Y = (K/AH)^α`. -/
theorem section_8_9_capital {α τ ρ δ AH K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < 1 + τ)
    (hρδ : 0 < ρ + δ) (hAH : 0 < AH) (hK : 0 < K) :
    ((1 - α) * (AH / K) ^ α / (1 + τ) = ρ + δ ↔
      K = (1 - α) ^ (1 / α) * AH / ((1 + τ) * (ρ + δ)) ^ (1 / α)) ∧
    K / (K ^ (1 - α) * AH ^ α) = (K / AH) ^ α := by
  have h1α : 0 < 1 - α := by linarith
  have hb : 0 < (1 + τ) * (ρ + δ) := mul_pos hτ hρδ
  have hq : 0 < AH / K := div_pos hAH hK
  constructor
  · constructor
    · intro h
      have h' : (AH / K) ^ α = (1 + τ) * (ρ + δ) / (1 - α) := by
        field_simp at h ⊢
        linarith
      have hroot : AH / K = ((1 + τ) * (ρ + δ) / (1 - α)) ^ (1 / α) := by
        rw [← h', ← Real.rpow_mul hq.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
      rw [Real.div_rpow hb.le h1α.le] at hroot
      have hpos1 := Real.rpow_pos_of_pos hb (1 / α)
      have hpos2 := Real.rpow_pos_of_pos h1α (1 / α)
      field_simp at hroot ⊢
      linarith
    · intro h
      have hpos1 := Real.rpow_pos_of_pos hb (1 / α)
      have hpos2 := Real.rpow_pos_of_pos h1α (1 / α)
      have hq' : AH / K = ((1 + τ) * (ρ + δ)) ^ (1 / α) / (1 - α) ^ (1 / α) := by
        rw [h]; field_simp
      rw [hq', Real.div_rpow hpos1.le hpos2.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul h1α.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, Real.rpow_one]
      field_simp
  · rw [Real.div_rpow hK.le hAH.le, Real.rpow_sub hK, Real.rpow_one]
    have := Real.rpow_pos_of_pos hK α
    have := Real.rpow_pos_of_pos hAH α
    field_simp

/-- Acemoglu, (8.41), MS p. 334: comparing two countries with the same `AH` and steady-state
capital stocks as in `section_8_9_capital`,
`Y(τ)/Y(τ') = ((1 + τ')/(1 + τ))^{(1−α)/α}`. -/
theorem equation_8_41 {α τ τ' ρ δ AH : ℝ} (hα1 : α < 1) (hτ : 0 < 1 + τ)
    (hτ' : 0 < 1 + τ') (hρδ : 0 < ρ + δ) (hAH : 0 < AH) :
    let K := fun x : ℝ => (1 - α) ^ (1 / α) * AH / ((1 + x) * (ρ + δ)) ^ (1 / α)
    K τ ^ (1 - α) * AH ^ α / (K τ' ^ (1 - α) * AH ^ α) =
      ((1 + τ') / (1 + τ)) ^ ((1 - α) / α) := by
  intro K
  have h1α : 0 < 1 - α := by linarith
  have hb : 0 < (1 + τ) * (ρ + δ) := mul_pos hτ hρδ
  have hb' : 0 < (1 + τ') * (ρ + δ) := mul_pos hτ' hρδ
  have hKτ : K τ / K τ' = ((1 + τ') / (1 + τ)) ^ (1 / α) := by
    simp only [K]
    have hp := Real.rpow_pos_of_pos h1α (1 / α)
    have hp1 := Real.rpow_pos_of_pos hb (1 / α)
    have hp2 := Real.rpow_pos_of_pos hb' (1 / α)
    rw [show (1 + τ') / (1 + τ) = ((1 + τ') * (ρ + δ)) / ((1 + τ) * (ρ + δ)) by
      field_simp, Real.div_rpow hb'.le hb.le]
    field_simp
  have hK1 : 0 < K τ := by
    simp only [K]; positivity
  have hK2 : 0 < K τ' := by
    simp only [K]; positivity
  have hAα := Real.rpow_pos_of_pos hAH α
  have e : K τ ^ (1 - α) * AH ^ α / (K τ' ^ (1 - α) * AH ^ α) = (K τ / K τ') ^ (1 - α) := by
    rw [Real.div_rpow hK1.le hK2.le]
    field_simp
  rw [e, hKτ, ← Real.rpow_mul (div_pos hτ' hτ).le]
  congr 1
  ring

/-- Acemoglu, §8.9, MS pp. 334–335: with relative investment prices differing eightfold,
`α = 2/3` gives an income ratio `8^{1/2} ∈ (2.8, 2.9)` (the book's "≈ 3") and `α = 1/3` gives
`8^2 = 64`. -/
theorem section_8_9_numbers :
    (2.8 : ℝ) < (8 : ℝ) ^ ((1 - 2 / 3 : ℝ) / (2 / 3)) ∧
      (8 : ℝ) ^ ((1 - 2 / 3 : ℝ) / (2 / 3)) < 2.9 ∧
      (8 : ℝ) ^ ((1 - 1 / 3 : ℝ) / (1 / 3)) = 64 := by
  have e1 : ((1 - 2 / 3 : ℝ) / (2 / 3)) = 1 / 2 := by norm_num
  have e2 : ((1 - 1 / 3 : ℝ) / (1 / 3)) = (2 : ℕ) := by norm_num
  rw [e1, e2, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Acemoglu, Exercise 8.23, MS p. 343: a capital-income tax whose proceeds are rebated leaves
the Solow model's law of motion `k̇ = s f(k) − (n + g + δ)k` unchanged, so its steady state does
not depend on `τ`; in the neoclassical model the steady state `k*(τ)` of (8.37) is strictly
decreasing in `τ` (`equation_8_37_strictAnti`). -/
theorem exercise_8_23 {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {s n g ρ θ δ τ : ℝ} (hr : 0 < ρ + θ * g) (hδ : 0 ≤ δ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ k, s * ((1 - τ) * (deriv f k * k) + τ * (deriv f k * k) + (f k - deriv f k * k)) -
      (n + g + δ) * k = s * f k - (n + g + δ) * k) ∧
    marginalInverse P (δ + (ρ + θ * g) / (1 - τ)) <
      marginalInverse P (δ + (ρ + θ * g) / (1 - 0)) := by
  refine ⟨fun k => by ring, (equation_8_37_strictAnti P hr hδ hτ0 hτ1).2.2⟩

/-- Acemoglu, Exercise 8.18 (3), MS p. 341: with `K̇ = (1 − τ)I − δK`, a unit of output invested
yields `1 − τ` units of capital, so the household's Euler equation is
`ċ/c = ((1 − τ)f'(k) − δ − ρ)/θ` and the steady state (`τ(t) → τ < 1`) has
`f'(k*) = (ρ + δ)/(1 − τ)`, investment `I* = δk*/(1 − τ)`, public good `G* = τδk*/(1 − τ)`
and consumption `c* = f(k*) − δk*/(1 − τ)`; `k*` is strictly decreasing in `τ`. -/
theorem exercise_8_18 {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {ρ δ τ τ' fk k : ℝ} (hρδ : 0 < ρ + δ) (hττ : τ < τ') (hτ' : τ' < 1) :
    ((1 - τ) * fk - δ - ρ = 0 ↔ fk = (ρ + δ) / (1 - τ)) ∧
    (0 = (1 - τ) * (δ * k / (1 - τ)) - δ * k) ∧
    τ * (δ * k / (1 - τ)) + (1 - τ) * (δ * k / (1 - τ)) = δ * k / (1 - τ) ∧
    marginalInverse P ((ρ + δ) / (1 - τ')) < marginalInverse P ((ρ + δ) / (1 - τ)) := by
  have h1 : 1 - τ ≠ 0 := by linarith
  have hp1 : 0 < 1 - τ := by linarith
  have hp2 : 0 < 1 - τ' := by linarith
  refine ⟨⟨fun h => by field_simp; linarith, fun h => by rw [h]; field_simp; ring⟩,
    by field_simp; ring, by field_simp; ring, ?_⟩
  exact marginalInverse_strictAnti P (div_pos hρδ hp1) (div_pos hρδ hp2)
    (div_lt_div_of_pos_left hρδ hp2 (by linarith))

end Acemoglu.NeoclassicalGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercises 8.10, 8.15–8.17, 8.21, 8.24–8.25 (Acemoglu, Chapter 8)

Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 339–344.

* Exercise 8.10 (capital-augmenting progress): with constant `A` the steady state does not depend
  on `θ` (`exercise_8_10_steady`); a balanced growth path forces the Cobb–Douglas form on the
  range it visits (`exercise_8_10_cobbDouglas`); in the Cobb–Douglas case the common growth rate
  is `γg/(1 − γ)` and the BGP interest rate `ρ + θγg/(1 − γ)` depends on `θ`
  (`exercise_8_10_growth`).
* Exercise 8.15 (Stone–Geary): `ε_u(c) = θc/(c − γ)`, strictly decreasing and tending to `θ`;
  no exact balanced growth path with positive consumption growth (`exercise_8_15`).
* Exercise 8.16: with Cobb–Douglas capital share `α`, steady-state income ratios are
  `((ρ₂ + δ + θg)/(ρ₁ + δ + θg))^{α/(1−α)}`; with `α = 1/3` a 10% difference in discount rates
  (`0.02` vs `0.022`) changes income by less than 5% (`exercise_8_16`).
* Exercise 8.17 (King–Plosser–Rebelo preferences, the sufficiency half): the marginal rate of
  substitution is proportional to `c` and the elasticity of marginal utility of consumption is
  `θ`, so balanced growth with constant hours is consistent (`exercise_8_17`).
* Exercise 8.21 (adjustment costs): the steady-state condition
  `F'(K*) = (ρ + δ)(1 + φ(δ) + δφ'(δ)) − δ²φ'(δ)` (`exercise_8_21`).
* Exercise 8.24 (discrete time, log, Cobb–Douglas, `δ = 1`): the policy `k' = αβk^α` satisfies
  the Euler equation, has the unique steady state `(αβ)^{1/(1−α)}`, converges to it monotonically
  from every `k₀ > 0`, and is optimal (catching-up, proved directly by concavity and
  telescoping; EconomicGrowth's discrete-time library excludes log utility).
* Exercise 8.25 (2)–(3): the detrended problem is EconomicGrowth's discrete-time Cass problem;
  the steady-state condition and global monotone convergence (`exercise_8_25`).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans AKMM.ContinuousTime

/-- Acemoglu, Exercise 8.10 (2), MS p. 339: with `A` constant the technology is `f(k) = F(Ak, 1)`
and the steady state `f'(k*) = ρ + δ` is the same for every CRRA curvature `θ`. -/
theorem exercise_8_10_steady {f : ℝ → ℝ} {θ₁ θ₂ ρ δ : ℝ}
    (P₁ : CassPrimitives f (crraUtility θ₁) ρ δ) (P₂ : CassPrimitives f (crraUtility θ₂) ρ δ) :
    cassSteady P₁ = cassSteady P₂ ∧ deriv f (cassSteady P₁) = ρ + δ :=
  ⟨(cassSteady_eq P₂ (cassSteady_spec P₁).1 (cassSteady_spec P₁).2).symm,
    (cassSteady_spec P₁).2⟩

/-- Acemoglu, Exercise 8.10 (3), MS p. 339: on a balanced growth path with `L = 1`,
`A = A₀e^{gt}`, `K = K₀e^{γt}`, `Y = F(AK, 1) = Y₀e^{γt}` (output and capital growing at the
common rate `γ`, `g + γ > 0`), the intensive production function `φ = F(·, 1)` is Cobb–Douglas,
`φ(x) = φ(a)(x/a)^{γ/(g+γ)}`, on the range `x ≥ a = A₀K₀` that the path visits. -/
theorem exercise_8_10_cobbDouglas {φ : ℝ → ℝ} {A₀ K₀ g γ : ℝ} (hA : 0 < A₀) (hK : 0 < K₀)
    (hgγ : 0 < g + γ)
    (hbgp : ∀ t, 0 ≤ t → φ (A₀ * Real.exp (g * t) * (K₀ * Real.exp (γ * t))) =
      φ (A₀ * K₀) * Real.exp (γ * t)) :
    ∀ x, A₀ * K₀ ≤ x → φ x = φ (A₀ * K₀) * (x / (A₀ * K₀)) ^ (γ / (g + γ)) := by
  intro x hx
  have ha : 0 < A₀ * K₀ := mul_pos hA hK
  have hr : 1 ≤ x / (A₀ * K₀) := by rw [le_div_iff₀ ha]; linarith
  set t := Real.log (x / (A₀ * K₀)) / (g + γ) with htdef
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hr) hgγ.le
  have hxe : A₀ * Real.exp (g * t) * (K₀ * Real.exp (γ * t)) = x := by
    have e : A₀ * Real.exp (g * t) * (K₀ * Real.exp (γ * t)) =
        A₀ * K₀ * Real.exp ((g + γ) * t) := by
      rw [show (g + γ) * t = g * t + γ * t by ring, Real.exp_add]; ring
    rw [e, htdef, mul_div_cancel₀ _ hgγ.ne', Real.exp_log (by linarith)]
    field_simp
  have h := hbgp t ht
  rw [hxe] at h
  rw [h, Real.rpow_def_of_pos (by linarith)]
  congr 2
  rw [htdef]
  ring

/-- Acemoglu, Exercise 8.10 (4), MS p. 339: with `Y = (AK)^γ L^{1−γ}`, `L` constant and
`A` growing at `g`, a BGP with `g_Y = g_K` has `g_K = γ(g + g_K)`, i.e. `g_K = γg/(1 − γ)`; the
Euler equation `g_C = (r − ρ)/θ` with `g_C = g_K` then fixes `r* = ρ + θγg/(1 − γ)`, which
depends on `θ`. -/
theorem exercise_8_10_growth {γ g gK θ ρ r : ℝ} (hγ : γ < 1) (hY : gK = γ * (g + gK))
    (heul : gK = (r - ρ) / θ) (hθ : θ ≠ 0) :
    gK = γ * g / (1 - γ) ∧ r = ρ + θ * (γ * g / (1 - γ)) := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have hg : gK = γ * g / (1 - γ) := by
    field_simp
    linarith
  refine ⟨hg, ?_⟩
  rw [← hg, heul]
  field_simp
  ring

/-- Stone–Geary marginal utility: for `u(c) = ((c − γ)^{1−θ} − 1)/(1 − θ)` and `c > γ`,
`u'(c) = (c − γ)^{−θ}` and `u''(c) = −θ(c − γ)^{−θ−1}`. -/
theorem exercise_8_15_derivs {θ γ c : ℝ} (hθ1 : θ ≠ 1) (hc : γ < c) :
    deriv (fun x => crraUtility θ (x - γ)) c = (c - γ) ^ (-θ) ∧
      deriv (deriv fun x => crraUtility θ (x - γ)) c = -θ * (c - γ) ^ (-θ - 1) := by
  have hd : ∀ x, γ < x → HasDerivAt (fun y => crraUtility θ (y - γ)) ((x - γ) ^ (-θ)) x :=
    fun x hx => by
      exact (continuousHamiltonian_crra_derivs hθ1 (sub_pos.mpr hx)).1.comp_sub_const x γ
  have hev : deriv (fun x => crraUtility θ (x - γ)) =ᶠ[𝓝 c] fun x => (x - γ) ^ (-θ) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (hd x hx).deriv
  refine ⟨(hd c hc).deriv, ?_⟩
  rw [hev.deriv_eq]
  exact (continuousHamiltonian_crra_derivs hθ1 (sub_pos.mpr hc)).2.comp_sub_const c γ |>.deriv

/-- Acemoglu, Exercise 8.15 (3), MS p. 340 (Stone–Geary, `γ > 0`, `θ > 0`): the elasticity of
marginal utility is `ε_u(c) = θc/(c − γ)`; it is strictly decreasing on `c > γ` and tends to `θ`
as `c → ∞`, so (Proposition 8.5) there is only an asymptotic BGP: no path with
`c(t) = c₀e^{gt}`, `g > 0`, `c₀ > γ` satisfies the Euler equation `ċ/c = (r − ρ)/ε_u(c)` with a
constant interest rate `r`. -/
theorem exercise_8_15 {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hγ : 0 < γ) :
    (∀ c, γ < c → saddle_elasticity (fun x => crraUtility θ (x - γ)) c = θ * c / (c - γ)) ∧
    StrictAntiOn (fun c => θ * c / (c - γ)) (Ioi γ) ∧
    Tendsto (fun c => θ * c / (c - γ)) atTop (𝓝 θ) ∧
    ∀ c₀ g r ρ : ℝ, γ < c₀ → 0 < g →
      ¬ ∀ t : ℝ, 0 ≤ t → g * saddle_elasticity (fun x => crraUtility θ (x - γ))
        (c₀ * Real.exp (g * t)) = r - ρ := by
  have hε : ∀ c, γ < c → saddle_elasticity (fun x => crraUtility θ (x - γ)) c =
      θ * c / (c - γ) := by
    intro c hc
    obtain ⟨h1, h2⟩ := exercise_8_15_derivs hθ1 hc
    unfold saddle_elasticity
    rw [h1, h2]
    have hcg : 0 < c - γ := sub_pos.mpr hc
    have hsplit : (c - γ) ^ (-θ - 1) * (c - γ) = (c - γ) ^ (-θ) := by
      rw [Real.rpow_sub_one hcg.ne']; field_simp
    have hp := Real.rpow_pos_of_pos hcg (-θ - 1)
    rw [← hsplit]
    field_simp
  have hanti : StrictAntiOn (fun c => θ * c / (c - γ)) (Ioi γ) := by
    intro a ha b hb hab
    have ha' : 0 < a - γ := sub_pos.mpr ha
    have hb' : 0 < b - γ := sub_pos.mpr hb
    simp only
    rw [div_lt_div_iff₀ hb' ha']
    nlinarith [mul_pos hθ (mul_pos hγ (sub_pos.mpr hab))]
  refine ⟨hε, hanti, ?_, fun c₀ g r ρ hc₀ hg h => ?_⟩
  · have h : Tendsto (fun c : ℝ => θ * (1 + γ / (c - γ))) atTop (𝓝 (θ * (1 + 0))) :=
      (((tendsto_const_nhds (x := γ)).div_atTop (tendsto_atTop_add_const_right _ (-γ)
        tendsto_id)).const_add 1).const_mul θ |>.congr' (by
          filter_upwards with c; simp [sub_eq_add_neg])
    rw [add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop γ] with c hc
    have : c - γ ≠ 0 := (sub_pos.mpr hc).ne'
    field_simp
    ring
  · have h0 := h 0 le_rfl
    have h1 := h 1 zero_le_one
    have hc1 : c₀ < c₀ * Real.exp (g * 1) := by
      have := Real.add_one_le_exp (g * 1)
      nlinarith
    have hγ1 : γ < c₀ * Real.exp (g * 1) := hc₀.trans hc1
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    rw [hε _ hc₀] at h0
    rw [hε _ hγ1] at h1
    have := hanti hc₀ hγ1 hc1
    simp only at this
    have := mul_lt_mul_of_pos_left this hg
    linarith

/-- Acemoglu, Exercise 8.16, MS p. 340: with `f(k) = k^α` the steady state solves
`αk^{α−1} = r_j` (`r_j = ρ_j + δ + θg`), so `y_j = k_j^α = (α/r_j)^{α/(1−α)}` and
`y₁/y₂ = (r₂/r₁)^{α/(1−α)}`. With capital share `α = 1/3`, `ρ₁ = 0.02`, `ρ₂ = 0.022` and any
`δ + θg ≥ 0`, the income ratio is below `1.05`. -/
theorem exercise_8_16 {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    (α * ((α / r) ^ (1 / (1 - α))) ^ (α - 1) = r) ∧
    ((α / r) ^ (1 / (1 - α))) ^ α = (α / r) ^ (α / (1 - α)) ∧
    ∀ x : ℝ, 0 ≤ x → ((0.022 + x) / (0.02 + x)) ^ ((1 / 3 : ℝ) / (1 - 1 / 3)) < 1.05 := by
  have h1α : 0 < 1 - α := by linarith
  have har : 0 < α / r := div_pos hα0 hr
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [← Real.rpow_mul har.le]
    have e : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [e, Real.rpow_neg_one]
    field_simp
  · rw [← Real.rpow_mul har.le]
    congr 1
    field_simp
  · have e : ((1 / 3 : ℝ) / (1 - 1 / 3)) = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- Acemoglu, Exercise 8.17 (5), MS p. 341, the sufficiency half: for King–Plosser–Rebelo
preferences `u(c, x) = A c^{1−θ}h(x)/(1 − θ)` (`x = 1 − l` leisure, `θ ≠ 1`) the marginal rate of
substitution `u_x/u_c = c h'(x)/((1 − θ)h(x))` is proportional to `c` (so it grows with the wage
along a BGP with constant hours), and the elasticity of marginal utility of consumption is `θ`.
(The necessity half, that balanced growth forces this form, is not formalised.) -/
theorem exercise_8_17 {A θ c h hx : ℝ} (hA : A ≠ 0) (hθ1 : θ ≠ 1) (hc : 0 < c) (hh : h ≠ 0) :
    let uc := A * c ^ (-θ) * h
    let ux := A * c ^ (1 - θ) * hx / (1 - θ)
    let ucc := A * (-θ * c ^ (-θ - 1)) * h
    ux / uc = c * (hx / ((1 - θ) * h)) ∧ -(ucc * c / uc) = θ := by
  intro uc ux ucc
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  have hp := Real.rpow_pos_of_pos hc (-θ)
  have e1 : c ^ (1 - θ) = c ^ (-θ) * c := by
    rw [show 1 - θ = -θ + 1 by ring, Real.rpow_add_one hc.ne']
  have e2 : c ^ (-θ - 1) * c = c ^ (-θ) := by
    rw [Real.rpow_sub_one hc.ne']; field_simp
  constructor
  · simp only [ux, uc]
    rw [e1]
    field_simp
  · simp only [ucc, uc]
    have : A * (-θ * c ^ (-θ - 1)) * h * c = -θ * (A * c ^ (-θ) * h) := by
      rw [← e2]; ring
    rw [this]
    field_simp

/-- Acemoglu, Exercise 8.21, MS p. 342, the steady state: with installation costs
`I(1 + φ(I/K))` and `K̇ = I − δK`, the steady state has `I/K = δ`, the shadow value of capital in
consumption units `q* = 1 + φ(δ) + δφ'(δ)` (marginal cost of investment), and the costate
equation `q̇ = (ρ + δ)q − F'(K) − (I/K)²φ'(I/K)` at rest gives
`F'(K*) = (ρ + δ)(1 + φ(δ) + δφ'(δ)) − δ²φ'(δ)`. Without costs (`φ = 0`) this is `ρ + δ`.
(The two-dimensional transitional dynamics are not formalised.) -/
theorem exercise_8_21 {ρ δ φδ φ'δ q FK : ℝ} (hq : q = 1 + φδ + δ * φ'δ)
    (hrest : (ρ + δ) * q - FK - δ ^ 2 * φ'δ = 0) :
    FK = (ρ + δ) * (1 + φδ + δ * φ'δ) - δ ^ 2 * φ'δ ∧
      (φδ = 0 → φ'δ = 0 → FK = ρ + δ) := by
  subst hq
  refine ⟨by linarith, fun h1 h2 => ?_⟩
  subst h1 h2
  linarith

/-- Telescoping: if `μ (t + 1) = λ t` then
`Σ_{t<T} (μ t e t − λ t e (t + 1)) = μ 0 e 0 − μ T e T`. -/
theorem exercise_8_24_telescope (μ lam e : ℕ → ℝ) (h : ∀ t, μ (t + 1) = lam t) (T : ℕ) :
    ∑ t ∈ Finset.range T, (μ t * e t - lam t * e (t + 1)) = μ 0 * e 0 - μ T * e T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, ← h T]
    ring

/-- Acemoglu, Exercise 8.24, MS p. 343: discrete time, `u = log`, `f(k) = k^α`, `δ = 1`. The
policy `k_{t+1} = αβk_t^α` (consumption `c_t = (1 − αβ)k_t^α`) satisfies the Euler equation
`1/c_t = β αk_{t+1}^{α−1}/c_{t+1}`; the unique positive steady state is `k* = (αβ)^{1/(1−α)}`;
`log k_t − log k* = α^t (log k₀ − log k*)`, so `k_t → k*`, increasing if `k₀ < k*` and
decreasing if `k₀ > k*`; and the policy is optimal: every feasible path from `k₀` (with
`k_{t+1} ≥ 0`, `c_t > 0`) has `Σ_{t<T} βᵗ log c'_t ≤ Σ_{t<T} βᵗ log c_t + αβ^T/(1 − αβ)`. -/
theorem exercise_8_24 {α β k0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hk0 : 0 < k0) :
    let k : ℕ → ℝ := fun t => (fun x => α * β * x ^ α)^[t] k0
    let c : ℕ → ℝ := fun t => k t ^ α - k (t + 1)
    let ks := (α * β) ^ (1 / (1 - α))
    (∀ t, 0 < k t ∧ c t = (1 - α * β) * k t ^ α ∧ 0 < c t) ∧
    (∀ t, 1 / c t = β * (α * k (t + 1) ^ (α - 1)) * (1 / c (t + 1))) ∧
    (∀ x, 0 < x → (x = α * β * x ^ α ↔ x = ks)) ∧
    (∀ t, Real.log (k t) - Real.log ks = α ^ t * (Real.log k0 - Real.log ks)) ∧
    Tendsto k atTop (𝓝 ks) ∧ (k0 < ks → StrictMono k) ∧ (ks < k0 → StrictAnti k) ∧
    ∀ k' : ℕ → ℝ, k' 0 = k0 → (∀ t, 0 ≤ k' t) → (∀ t, 0 < k' t ^ α - k' (t + 1)) →
      ∀ T, ∑ t ∈ Finset.range T, β ^ t * Real.log (k' t ^ α - k' (t + 1)) ≤
        ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) + α * β ^ T / (1 - α * β) := by
  intro k c ks
  have hab : 0 < α * β := mul_pos hα0 hβ0
  have hab1 : α * β < 1 := by nlinarith
  have hsucc : ∀ t, k (t + 1) = α * β * k t ^ α := fun t => by
    simp only [k, Function.iterate_succ_apply']
  have hkpos : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => simpa [k] using hk0
    | succ t ih => rw [hsucc]; exact mul_pos hab (Real.rpow_pos_of_pos ih _)
  have hc : ∀ t, c t = (1 - α * β) * k t ^ α := fun t => by
    simp only [c]; rw [hsucc]; ring
  have hcpos : ∀ t, 0 < c t := fun t => by
    rw [hc]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos (hkpos t) _)
  have hks : 0 < ks := Real.rpow_pos_of_pos hab _
  -- logs: `log k_{t+1} = log(αβ) + α log k_t`, `log k* = log(αβ) + α log k*`
  have hlogsucc : ∀ t, Real.log (k (t + 1)) = Real.log (α * β) + α * Real.log (k t) := by
    intro t
    rw [hsucc, Real.log_mul hab.ne' (Real.rpow_pos_of_pos (hkpos t) _).ne',
      Real.log_rpow (hkpos t)]
  have hlogks : Real.log ks = Real.log (α * β) + α * Real.log ks := by
    simp only [ks]
    rw [Real.log_rpow hab]
    have : 1 - α ≠ 0 := by linarith
    field_simp
    ring
  have hdev : ∀ t, Real.log (k t) - Real.log ks = α ^ t * (Real.log k0 - Real.log ks) := by
    intro t
    induction t with
    | zero => simp [k]
    | succ t ih =>
      rw [hlogsucc, pow_succ]
      linear_combination α * ih - hlogks
  have hEu : ∀ t, 1 / c t = β * (α * k (t + 1) ^ (α - 1)) * (1 / c (t + 1)) := by
    intro t
    rw [hc, hc, hsucc]
    have hp := Real.rpow_pos_of_pos (hkpos t) α
    have hq := Real.rpow_pos_of_pos (mul_pos hab hp) α
    have e : (α * β * k t ^ α) ^ (α - 1) = (α * β * k t ^ α) ^ α / (α * β * k t ^ α) := by
      rw [Real.rpow_sub_one (mul_pos hab hp).ne']
    rw [e]
    have : 1 - α * β ≠ 0 := by linarith
    field_simp
  refine ⟨fun t => ⟨hkpos t, hc t, hcpos t⟩, hEu, fun x hx => ?_, hdev, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hl := congrArg Real.log h
      rw [Real.log_mul hab.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hl
      have hlx : Real.log x = Real.log ks := by
        have : (1 - α) * Real.log x = (1 - α) * Real.log ks := by linarith
        exact mul_left_cancel₀ (by linarith) this
      exact Real.log_injOn_pos (mem_Ioi.mpr hx) (mem_Ioi.mpr hks) hlx
    · intro h
      subst h
      refine Real.log_injOn_pos (mem_Ioi.mpr hks)
        (mem_Ioi.mpr (mul_pos hab (Real.rpow_pos_of_pos hks _))) ?_
      rw [Real.log_mul hab.ne' (Real.rpow_pos_of_pos hks _).ne', Real.log_rpow hks]
      exact hlogks
  · have hpow : Tendsto (fun t : ℕ => α ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1
    have hlog : Tendsto (fun t => Real.log (k t)) atTop (𝓝 (Real.log ks)) := by
      have h := (hpow.mul_const (Real.log k0 - Real.log ks)).const_add (Real.log ks)
      rw [zero_mul, add_zero] at h
      refine h.congr fun t => ?_
      linarith [hdev t]
    have h := (Real.continuous_exp.tendsto _).comp hlog
    rw [Real.exp_log hks] at h
    refine h.congr fun t => ?_
    simp [Real.exp_log (hkpos t)]
  · intro hlt
    refine strictMono_nat_of_lt_succ fun t => ?_
    have hneg : Real.log k0 - Real.log ks < 0 := by
      linarith [Real.log_lt_log hk0 hlt]
    have h1 := hdev t
    have h2 := hdev (t + 1)
    have hp : α ^ (t + 1) < α ^ t := pow_lt_pow_right_of_lt_one₀ hα0 hα1 (Nat.lt_succ_self t)
    have : Real.log (k t) < Real.log (k (t + 1)) := by nlinarith
    exact (Real.log_lt_log_iff (hkpos t) (hkpos (t + 1))).mp this
  · intro hgt
    refine strictAnti_nat_of_succ_lt fun t => ?_
    have hpos : 0 < Real.log k0 - Real.log ks := by
      linarith [Real.log_lt_log hks hgt]
    have h1 := hdev t
    have h2 := hdev (t + 1)
    have hp : α ^ (t + 1) < α ^ t := pow_lt_pow_right_of_lt_one₀ hα0 hα1 (Nat.lt_succ_self t)
    have : Real.log (k (t + 1)) < Real.log (k t) := by nlinarith
    exact (Real.log_lt_log_iff (hkpos (t + 1)) (hkpos t)).mp this
  · intro k' h0' hk' hc' T
    set lam : ℕ → ℝ := fun t => β ^ t / c t with hlam
    set μ : ℕ → ℝ := fun t => lam t * (α * k t ^ (α - 1)) with hμ
    set e : ℕ → ℝ := fun t => k' t - k t with he
    have hEuler : ∀ t, μ (t + 1) = lam t := by
      intro t
      have h := hEu t
      simp only [μ, lam, div_eq_mul_one_div (β ^ _), pow_succ]
      rw [h]
      ring
    have hlam0 : ∀ t, 0 ≤ lam t := fun t => div_nonneg (pow_nonneg hβ0.le t) (hcpos t).le
    have hconc := Real.strictConcaveOn_rpow hα0 hα1
    have hstep : ∀ t, β ^ t * Real.log (k' t ^ α - k' (t + 1)) ≤
        β ^ t * Real.log (c t) + (μ t * e t - lam t * e (t + 1)) := by
      intro t
      have hct := hcpos t
      have hc't := hc' t
      -- `log y ≤ log x + (y − x)/x`
      have hlog : Real.log (k' t ^ α - k' (t + 1)) ≤
          Real.log (c t) + ((k' t ^ α - k' (t + 1)) - c t) / c t := by
        have h := Real.log_le_sub_one_of_pos (div_pos hc't hct)
        rw [Real.log_div hc't.ne' hct.ne'] at h
        have e2 : (k' t ^ α - k' (t + 1)) / c t - 1 = ((k' t ^ α - k' (t + 1)) - c t) / c t := by
          field_simp
        linarith
      -- concavity of `x^α`
      have hsup := RamseyCassKoopmans.concave_support hconc.concaveOn
        (mem_Ici.mpr (hkpos t).le) (mem_Ici.mpr (hk' t))
        (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hkpos t).ne'))
      have hdiff : (k' t ^ α - k' (t + 1)) - c t ≤
          α * k t ^ (α - 1) * e t - e (t + 1) := by
        simp only [c, e]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (hlam0 t)
      have hb := pow_pos hβ0 t
      have e3 : β ^ t * (((k' t ^ α - k' (t + 1)) - c t) / c t) =
          lam t * ((k' t ^ α - k' (t + 1)) - c t) := by
        simp only [lam]; ring
      have e4 : lam t * (α * k t ^ (α - 1) * e t - e (t + 1)) = μ t * e t - lam t * e (t + 1) := by
        simp only [μ]; ring
      nlinarith [mul_le_mul_of_nonneg_left hlog hb.le]
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hstep t
    rw [Finset.sum_add_distrib, exercise_8_24_telescope μ lam e hEuler T] at hsum
    have he0 : e 0 = 0 := by simp only [e, h0']; simp [k]
    have hμT : μ T * k T = α * β ^ T / (1 - α * β) := by
      simp only [μ, lam]
      rw [hc]
      have hp := Real.rpow_pos_of_pos (hkpos T) α
      have e5 : k T ^ (α - 1) * k T = k T ^ α := by
        rw [Real.rpow_sub_one (hkpos T).ne']; field_simp [(hkpos T).ne']
      have : 1 - α * β ≠ 0 := by linarith
      rw [mul_assoc, mul_assoc, e5]
      field_simp
    have hμ0 : 0 ≤ μ T := mul_nonneg (hlam0 T)
      (mul_nonneg hα0.le (Real.rpow_pos_of_pos (hkpos T) _).le)
    have hfin : -(μ T * e T) ≤ μ T * k T := by
      simp only [e]
      nlinarith [hk' T]
    rw [he0, mul_zero, zero_sub] at hsum
    linarith

/-- A positive multiple of a strictly concave function is strictly concave. -/
theorem exercise_8_25_scale {s : Set ℝ} {φ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : StrictConcaveOn ℝ s φ) : StrictConcaveOn ℝ s (fun x => a * φ x) := by
  refine ⟨h.1, fun x hx y hy hxy p q hp hq hpq => ?_⟩
  have := h.2 hx hy hxy hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  nlinarith

open RamseyCassKoopmans.DiscreteTime in
/-- Non-vacuity for Exercise 8.25: with `f(k) = k^α`, `u(c) = c^{1−θ}/(1 − θ)` (`0 < α, θ < 1`),
`g ≥ 0`, `0 < δ ≤ 1` and `β(1 + g)^{1−θ} < 1`, the detrended economy
`(f/(1 + g), u, β(1 + g)^{1−θ}, (g + δ)/(1 + g))` satisfies EconomicGrowth's discrete-time
assumptions. -/
theorem exercise_8_25_primitives {α θ β g δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hβ0 : 0 < β) (hg : 0 ≤ g) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβg : β * (1 + g) ^ (1 - θ) < 1) :
    Primitives (fun k => 1 / (1 + g) * k ^ α + 0) (fun c => 1 / (1 - θ) * c ^ (1 - θ) + 0)
      (β * (1 + g) ^ (1 - θ)) ((g + δ) / (1 + g)) := by
  have hg1 : 0 < 1 + g := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨fd, fpc, fpp, -, -, -, fi0, fit, -⟩ :=
    AKMM.ContinuousTime.ramseySaddle_power_props (1 / (1 + g)) 0 α (by positivity) hα1
  obtain ⟨ud, upc, upp, -, -, -, ui0, -, -⟩ :=
    AKMM.ContinuousTime.ramseySaddle_power_props (1 / (1 - θ)) 0 (1 - θ)
      (by rw [one_div, inv_mul_cancel₀ h1θ.ne']; exact one_pos) (by linarith)
  have hfc := exercise_8_25_scale (by positivity : (0 : ℝ) < 1 / (1 + g))
    (Real.strictConcaveOn_rpow hα0 hα1)
  have huc := exercise_8_25_scale (by positivity : (0 : ℝ) < 1 / (1 - θ))
    (Real.strictConcaveOn_rpow (p := 1 - θ) h1θ (by linarith))
  refine ⟨mul_pos hβ0 (Real.rpow_pos_of_pos hg1 _), hβg, div_pos (by linarith) hg1,
    (div_le_one hg1).mpr (by linarith), ?_, by simp [Real.zero_rpow hα0.ne'], ?_, fd, fpp, fpc,
    fi0, fit, ?_, ?_, ud, upp, upc, ui0⟩
  · exact ((continuous_const.mul (Real.continuous_rpow_const hα0.le)).add
      continuous_const).continuousOn
  · simpa using hfc
  · exact ((continuous_const.mul (Real.continuous_rpow_const h1θ.le)).add
      continuous_const).continuousOn
  · simpa using huc

open RamseyCassKoopmans.DiscreteTime in
/-- Acemoglu, Exercise 8.25 (2)–(3), MS p. 344. With `A(t+1) = (1 + g)A(t)`, `A(0) = 1`, no
population growth and CRRA `u`, normalised capital `k̂ = K/A` and consumption obey
`(1 + g)k̂_{t+1} = f(k̂_t) + (1 − δ)k̂_t − ĉ_t`, which is EconomicGrowth's discrete-time resource
constraint for `f̃ = f/(1 + g)`, `1 − δ̃ = (1 − δ)/(1 + g)` and consumption `ĉ/(1 + g)`; and
`βᵗ (A_t ĉ_t)^{1−θ} = (1 + g)^{1−θ} β̃ᵗ (ĉ_t/(1 + g))^{1−θ}` with `β̃ = β(1 + g)^{1−θ}`, so the
optimal plans coincide. (2) The steady state of the detrended problem is unique and satisfies
`β(1 + g)^{−θ}(f'(k*) + 1 − δ) = 1`. (3) From every `k̂₀ > 0` the optimal detrended capital
path converges to it, monotonically (strictly increasing below, strictly decreasing above). -/
theorem exercise_8_25 {f u : ℝ → ℝ} {θ β g δ : ℝ} (hg : 0 ≤ g)
    (P : Primitives (fun k => f k / (1 + g)) u (β * (1 + g) ^ (1 - θ)) ((g + δ) / (1 + g))) :
    (∀ k k' c : ℝ, (1 + g) * k' = f k + (1 - δ) * k - c ↔
      k' = f k / (1 + g) + (1 - (g + δ) / (1 + g)) * k - c / (1 + g)) ∧
    (∀ (t : ℕ) (c : ℝ), 0 < c → β ^ t * ((1 + g) ^ t * c) ^ (1 - θ) =
      (1 + g) ^ (1 - θ) * ((β * (1 + g) ^ (1 - θ)) ^ t * (c / (1 + g)) ^ (1 - θ))) ∧
    (0 < steady P ∧ β * (1 + g) ^ (-θ) * (deriv f (steady P) + 1 - δ) = 1) ∧
    ∀ x : ℝ, 0 < x → ∀ k : ℕ → ℝ, IsOptimal (fun k => f k / (1 + g)) u
      (β * (1 + g) ^ (1 - θ)) ((g + δ) / (1 + g)) x k →
      Tendsto k atTop (𝓝 (steady P)) ∧ (x < steady P → StrictMono k) ∧
        (steady P < x → StrictAnti k) := by
  have hg1 : 0 < 1 + g := by linarith
  refine ⟨fun k k' c => ?_, fun t c hc => ?_, ?_, fun x hx k hk =>
    ⟨hk.tendsto P hx, fun h => (hk.dynamics_below P hx h).1,
      fun h => (hk.dynamics_above P hx h).1⟩⟩
  · constructor <;> intro h
    · field_simp
      linarith
    · rw [h]; field_simp; ring
  · have hp := Real.rpow_pos_of_pos hg1 (1 - θ)
    rw [Real.mul_rpow (pow_pos hg1 t).le hc.le, Real.div_rpow hc.le hg1.le, mul_pow]
    have e : ((1 + g) ^ t) ^ (1 - θ) = ((1 + g) ^ (1 - θ)) ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg1.le,
        ← Real.rpow_mul hg1.le]
      ring_nf
    rw [e]
    field_simp
  · obtain ⟨hks, hkd⟩ := steady_spec P
    refine ⟨hks, ?_⟩
    have hfd : deriv (fun k => f k / (1 + g)) (steady P) = deriv f (steady P) / (1 + g) :=
      deriv_div_const (1 + g)
    rw [hfd] at hkd
    set s := steady P
    clear_value s
    have hp := Real.rpow_pos_of_pos hg1 (1 - θ)
    have hβ := P.β_pos
    have hsplit : (1 + g) ^ (1 - θ) = (1 + g) ^ (-θ) * (1 + g) := by
      rw [show 1 - θ = -θ + 1 by ring, Real.rpow_add_one hg1.ne']
    have hq := Real.rpow_pos_of_pos hg1 (-θ)
    rw [hsplit] at hkd
    field_simp at hkd
    have hβ' : 0 < β := by
      by_contra h
      push Not at h
      nlinarith
    calc β * (1 + g) ^ (-θ) * (deriv f s + 1 - δ) =
        β * (deriv f s * (1 + g) ^ (-θ)) + β * (1 + g) ^ (-θ) * (1 - δ) := by ring
      _ = β * (1 / β - (1 + g) ^ (-θ) * (1 + g - (g + δ))) + β * (1 + g) ^ (-θ) * (1 - δ) := by
        rw [hkd]
      _ = 1 := by field_simp; ring

open RamseyCassKoopmans.DiscreteTime in
/-- A concrete detrended economy for Exercise 8.25: `α = θ = 1/2`, `β = 1/2`, `g = δ = 1/10`
(`β(1 + g)^{1−θ} ≤ 0.55 < 1`). -/
theorem exercise_8_25_instance :
    Primitives (fun k => 1 / (1 + 1 / 10) * k ^ (1 / 2 : ℝ) + 0)
      (fun c => 1 / (1 - 1 / 2) * c ^ (1 - 1 / 2 : ℝ) + 0)
      (1 / 2 * (1 + 1 / 10) ^ (1 - 1 / 2 : ℝ)) ((1 / 10 + 1 / 10) / (1 + 1 / 10)) := by
  have h : (1 + 1 / 10 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ (1 + 1 / 10) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h
  exact exercise_8_25_primitives (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)

end Acemoglu.NeoclassicalGrowth

set_option linter.style.longLine false
#print axioms Acemoglu.NeoclassicalGrowth.household_discount
#print axioms Acemoglu.NeoclassicalGrowth.household_objective
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible.mk
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible.init
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible.cpos
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible.ccont
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible.budget
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFeasible.npg
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdOptimal
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdOptimal.le_of_tendsto
#print axioms Acemoglu.NeoclassicalGrowth.household_hasDerivAt_integral
#print axioms Acemoglu.NeoclassicalGrowth.household_discount_hasDerivAt
#print axioms Acemoglu.NeoclassicalGrowth.household_discount_pos
#print axioms Acemoglu.NeoclassicalGrowth.household_discount_zero
#print axioms Acemoglu.NeoclassicalGrowth.household_discount_continuous
#print axioms Acemoglu.NeoclassicalGrowth.household_linear_ode
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_17
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_18
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_7
#print axioms Acemoglu.NeoclassicalGrowth.household_exp_integral_split
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_2
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_9
#print axioms Acemoglu.NeoclassicalGrowth.household_budget_discounted
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_10_iff_lbc
#print axioms Acemoglu.NeoclassicalGrowth.household_hamiltonian
#print axioms Acemoglu.NeoclassicalGrowth.household_hamiltonian_hasDerivAt_c
#print axioms Acemoglu.NeoclassicalGrowth.household_hamiltonian_hasDerivAt_a
#print axioms Acemoglu.NeoclassicalGrowth.household_hamiltonian_concave
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_12
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_13
#print axioms Acemoglu.NeoclassicalGrowth.household_elasticity
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_14
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_16
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_20
#print axioms Acemoglu.NeoclassicalGrowth.household_costate_formula
#print axioms Acemoglu.NeoclassicalGrowth.household_tvc_iff_strict_npg
#print axioms Acemoglu.NeoclassicalGrowth.household_consumption_path
#print axioms Acemoglu.NeoclassicalGrowth.household_consumption_path_crra
#print axioms Acemoglu.NeoclassicalGrowth.household_npg_of_strict
#print axioms Acemoglu.NeoclassicalGrowth.household_sufficiency
#print axioms Acemoglu.NeoclassicalGrowth.household_integral_exp
#print axioms Acemoglu.NeoclassicalGrowth.household_integral_exp_neg_tendsto
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_19
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_19_constant_rate
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_19_printed_false
#print axioms Acemoglu.NeoclassicalGrowth.assumption_4'
#print axioms Acemoglu.NeoclassicalGrowth.assumption_3_printed
#print axioms Acemoglu.NeoclassicalGrowth.household_flatU
#print axioms Acemoglu.NeoclassicalGrowth.household_flatU'
#print axioms Acemoglu.NeoclassicalGrowth.household_flatU''
#print axioms Acemoglu.NeoclassicalGrowth.household_flatU_derivs
#print axioms Acemoglu.NeoclassicalGrowth.household_flatU'_pos
#print axioms Acemoglu.NeoclassicalGrowth.assumption_3_printed_false
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_5_8_6
#print axioms Acemoglu.NeoclassicalGrowth.household_aggregate_objective
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible.mk
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible.init
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible.cpos
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible.ccont
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible.budget
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateFeasible.npg
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdAggregateOptimal
#print axioms Acemoglu.NeoclassicalGrowth.household_aggregate_objective_eq
#print axioms Acemoglu.NeoclassicalGrowth.household_aggregate_discount
#print axioms Acemoglu.NeoclassicalGrowth.household_aggregate_feasible_iff
#print axioms Acemoglu.NeoclassicalGrowth.household_aggregate_eta
#print axioms Acemoglu.NeoclassicalGrowth.household_aggregate_optimal_iff
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1.mk
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1.kpos
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1.rental
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1.wage
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1.household
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_2
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_2.mk
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_2.kpos
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_2.rental
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_2.wage
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_2.household
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1_iff_definition_8_2
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible.mk
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible.init
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible.knonneg
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible.cpos
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible.ccont
#print axioms Acemoglu.NeoclassicalGrowth.PlannerFeasible.resource
#print axioms Acemoglu.NeoclassicalGrowth.PlannerOptimal
#print axioms Acemoglu.NeoclassicalGrowth.section_8_3_planner_hamiltonian
#print axioms Acemoglu.NeoclassicalGrowth.section_8_3_planner_concave
#print axioms Acemoglu.NeoclassicalGrowth.section_8_3_planner_euler
#print axioms Acemoglu.NeoclassicalGrowth.section_8_3_planner_tvc
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_1_decentralization
#print axioms Acemoglu.NeoclassicalGrowth.welfare_objective_mono
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_1_pareto
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_1
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_1_instance
#print axioms Acemoglu.NeoclassicalGrowth.definition_8_1_instance
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_1_1
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_1_1_unique
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_1_2
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFlowFeasible
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFlowFeasible.mk
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFlowFeasible.init
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFlowFeasible.cpos
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFlowFeasible.ccont
#print axioms Acemoglu.NeoclassicalGrowth.HouseholdFlowFeasible.budget
#print axioms Acemoglu.NeoclassicalGrowth.household_ponzi
#print axioms Acemoglu.NeoclassicalGrowth.household_ponzi_props
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_3
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_3_violates_npg
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_3_no_optimum
#print axioms Acemoglu.NeoclassicalGrowth.household_ricardian_feasible
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_19
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_19_tax_pv
#print axioms Acemoglu.NeoclassicalGrowth.household_discount_two_one
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_19_printed_pv_differs
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_20_capital
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_20_steady_state
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_20_printed_false
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_20
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g
#print axioms Acemoglu.NeoclassicalGrowth.saddle_h
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g_contDiff
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g_continuous
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g_eq_one
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g_eq_zero
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g_nonneg
#print axioms Acemoglu.NeoclassicalGrowth.saddle_g_antitone
#print axioms Acemoglu.NeoclassicalGrowth.saddle_h_hasDerivAt
#print axioms Acemoglu.NeoclassicalGrowth.saddle_h_deriv
#print axioms Acemoglu.NeoclassicalGrowth.saddle_h_eq
#print axioms Acemoglu.NeoclassicalGrowth.saddle_h_concave
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_hasDerivAt
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_deriv_eventually
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_primitives
#print axioms Acemoglu.NeoclassicalGrowth.saddle_capital_between
#print axioms Acemoglu.NeoclassicalGrowth.saddle_f_pos
#print axioms Acemoglu.NeoclassicalGrowth.saddle_f_mono
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_steady
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_eq
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_deriv_eq
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tilt_interior
#print axioms Acemoglu.NeoclassicalGrowth.saddle_exists
#print axioms Acemoglu.NeoclassicalGrowth.saddle_CatchingUp
#print axioms Acemoglu.NeoclassicalGrowth.saddle_U_strictMono
#print axioms Acemoglu.NeoclassicalGrowth.saddle_eq_of_catchingUp
#print axioms Acemoglu.NeoclassicalGrowth.saddle_catchingUp_of_solution
#print axioms Acemoglu.NeoclassicalGrowth.saddle_tvc_of_tendsto
#print axioms Acemoglu.NeoclassicalGrowth.saddle_unique
#print axioms Acemoglu.NeoclassicalGrowth.saddle_elasticity
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_4
#print axioms Acemoglu.NeoclassicalGrowth.saddle_crra_uprime_tendsto
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_4_hypotheses_cobbDouglas_crra
#print axioms Acemoglu.NeoclassicalGrowth.saddle_linearization_det
#print axioms Acemoglu.NeoclassicalGrowth.saddle_linearization_eigenvalues
#print axioms Acemoglu.NeoclassicalGrowth.saddle_linearization_D_neg
#print axioms Acemoglu.NeoclassicalGrowth.saddle_stable_root_eq_speed
#print axioms Acemoglu.NeoclassicalGrowth.saddle_exp_tendsto_zero
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_11
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_11_speed
#print axioms Acemoglu.NeoclassicalGrowth.steady_solution_const
#print axioms Acemoglu.NeoclassicalGrowth.steady_constant_solution
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_2
#print axioms Acemoglu.NeoclassicalGrowth.steady_k
#print axioms Acemoglu.NeoclassicalGrowth.steady_c
#print axioms Acemoglu.NeoclassicalGrowth.steady_k_eq_cassSteady
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_3
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_5
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_23
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_23_printed_false
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_4
#print axioms Acemoglu.NeoclassicalGrowth.steady_output_capital_strictAnti
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_7
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_8
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_5
#print axioms Acemoglu.NeoclassicalGrowth.example_8_1_crra
#print axioms Acemoglu.NeoclassicalGrowth.example_8_1_log_limit
#print axioms Acemoglu.NeoclassicalGrowth.example_8_1_constant_rra
#print axioms Acemoglu.NeoclassicalGrowth.detrend_integrand
#print axioms Acemoglu.NeoclassicalGrowth.detrend_capital
#print axioms Acemoglu.NeoclassicalGrowth.detrend_euler
#print axioms Acemoglu.NeoclassicalGrowth.assumption_4_iff
#print axioms Acemoglu.NeoclassicalGrowth.assumption_4_strengthens
#print axioms Acemoglu.NeoclassicalGrowth.detrend_objective_diverges
#print axioms Acemoglu.NeoclassicalGrowth.assumption_4_without_4'
#print axioms Acemoglu.NeoclassicalGrowth.detrend_crra_ratio
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_6
#print axioms Acemoglu.NeoclassicalGrowth.proposition_8_7
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_9
#print axioms Acemoglu.NeoclassicalGrowth.example_8_2_x
#print axioms Acemoglu.NeoclassicalGrowth.example_8_2_z
#print axioms Acemoglu.NeoclassicalGrowth.section_8_7_patience
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_6
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_13
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_14
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_14_printed_false
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_14_needs_growth
#print axioms Acemoglu.NeoclassicalGrowth.detrend_crra_tangent
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_28
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_28_printed_false
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_32
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_37
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_37_strictAnti
#print axioms Acemoglu.NeoclassicalGrowth.section_8_9_capital
#print axioms Acemoglu.NeoclassicalGrowth.equation_8_41
#print axioms Acemoglu.NeoclassicalGrowth.section_8_9_numbers
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_23
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_18
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_10_steady
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_10_cobbDouglas
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_10_growth
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_15_derivs
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_15
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_16
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_17
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_21
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_24_telescope
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_24
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_25_scale
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_25_primitives
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_25
#print axioms Acemoglu.NeoclassicalGrowth.exercise_8_25_instance
