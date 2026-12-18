/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AKMMContinuousTime.Mangasarian

/-! # Perpetual-youth demographics in continuous time (Acemoglu §9.8.1)

Acemoglu, *Introduction to Modern Economic Growth*, §9.8.1, MS pp. 368–369, and Exercise 9.23,
MS pp. 379–380. Each individual dies at the Poisson rate `ν > 0`; new individuals arrive at the
flow rate `n L(t)`, `n > ν`; `L(0) = 1`.

* `cohort_population`, `equation_9_39`: `L(t) = e^{(n−ν)t}` solves `L̇ = (n − ν)L`, `L(0) = 1`,
  and is the only solution (`equation_9_39_unique`).
* `exercise_9_23_2`: the survival probability `e^{−ν(t−τ)}` is the solution of `Ṡ = −νS`,
  `S(τ) = 1`; `cohort_expected_life`: expected (further) life `∫_0^∞ e^{−νs} ds = 1/ν`.
* `exercise_9_23_1`: the flow of births is `L̇ + νL = nL(τ) = n e^{(n−ν)τ}`; the printed size
  `e^{(n−ν)τ}` is wrong unless `n = 1` (`exercise_9_23_1_printed_false`).
* `cohort_size`, `exercise_9_23_3`: the corrected (9.40)
  `L(t | τ) = n e^{−ν(t−τ) + (n−ν)τ}` = births at `τ` times survival, and
  `equation_9_40`: `∫_{−∞}^t L(t | τ) dτ = L(t)`. The printed (9.40) (no factor `n`) integrates
  to `L(t)/n` (`equation_9_40_printed_integral`, `equation_9_40_printed_false`).
* `cohort_population_from_newborns`: with the book's initial condition (a unit mass of newborns at
  `t = 0`), `e^{−νt} + ∫_0^t n L(τ) e^{−ν(t−τ)} dτ = L(t)`.
* `exercise_9_23_4`: if the economy starts at `t = 0` with an age density `g`, a cohort born at
  `τ < 0` has mass `g(−τ) e^{−νt}` at `t`, which equals (9.40) iff `g(−τ) = n e^{nτ}`: (9.40)
  holds at a finite date only for the stationary age density `n e^{−n·age}`
  (`exercise_9_23_4_stationary`, which has total mass one); the book's own initial condition
  (all newborn) violates (9.40) for every `τ < 0` (`exercise_9_23_4_newborn`).
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section Demographics

/-- Acemoglu, (9.39), MS p. 368: population `L(t) = e^{(n−ν)t}`. -/
noncomputable def cohort_population (n ν t : ℝ) : ℝ := Real.exp ((n - ν) * t)

/-- Acemoglu, (9.40) corrected, MS p. 368: the mass at `t` of the cohort born at `τ`,
`L(t | τ) = n e^{−ν(t−τ) + (n−ν)τ}`. -/
noncomputable def cohort_size (n ν t τ : ℝ) : ℝ := n * Real.exp (-ν * (t - τ) + (n - ν) * τ)

/-- Acemoglu, (9.40) as printed, MS p. 368: `e^{−ν(t−τ) + (n−ν)τ}` (no factor `n`). -/
noncomputable def cohort_size_printed (n ν t τ : ℝ) : ℝ := Real.exp (-ν * (t - τ) + (n - ν) * τ)

/-- Survival probability from `τ` to `t` under the Poisson death rate `ν`. -/
noncomputable def cohort_survival (ν t τ : ℝ) : ℝ := Real.exp (-ν * (t - τ))

/-- Acemoglu, (9.39), MS p. 368: `L(t) = e^{(n−ν)t}` satisfies `L̇ = (n − ν)L` and `L(0) = 1`. -/
theorem equation_9_39 (n ν t : ℝ) :
    HasDerivAt (cohort_population n ν) ((n - ν) * cohort_population n ν t) t ∧
      cohort_population n ν 0 = 1 := by
  refine ⟨?_, by simp [cohort_population]⟩
  have h : HasDerivAt (fun x => Real.exp ((n - ν) * x)) (Real.exp ((n - ν) * t) * (n - ν)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (n - ν)).exp
  have e : cohort_population n ν = fun x => Real.exp ((n - ν) * x) := rfl
  rw [e]
  convert h using 1
  ring

/-- Acemoglu, (9.39), MS p. 368: the population path is the only solution of `L̇ = (n − ν)L`,
`L(0) = 1` (for `t ≥ 0`). -/
theorem equation_9_39_unique {n ν : ℝ} {L : ℝ → ℝ} (h0 : L 0 = 1)
    (hL : ∀ t, 0 ≤ t → HasDerivAt L ((n - ν) * L t) t) {t : ℝ} (ht : 0 ≤ t) :
    L t = cohort_population n ν t := by
  rw [SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt h0 hL ht, cohort_population, mul_one]

/-- Acemoglu, Exercise 9.23 (2), MS p. 380: the survival probability `S(t) = e^{−ν(t−τ)}` solves
`Ṡ = −νS` with `S(τ) = 1`, and any solution of this equation on `[τ, ∞)` equals it. -/
theorem exercise_9_23_2 (ν τ : ℝ) :
    (∀ t, HasDerivAt (fun s => cohort_survival ν s τ) (-ν * cohort_survival ν t τ) t) ∧
      cohort_survival ν τ τ = 1 ∧
      ∀ S : ℝ → ℝ, S τ = 1 → (∀ t, τ ≤ t → HasDerivAt S (-ν * S t) t) →
        ∀ t, τ ≤ t → S t = cohort_survival ν t τ := by
  refine ⟨fun t => ?_, by simp [cohort_survival], fun S h0 hS t ht => ?_⟩
  · have h : HasDerivAt (fun x => Real.exp (-ν * (x - τ))) (Real.exp (-ν * (t - τ)) * (-ν)) t := by
      simpa using (((hasDerivAt_id' t).sub_const τ).const_mul (-ν)).exp
    simp only [cohort_survival]
    convert h using 1
    ring
  · have hy : ∀ s, 0 ≤ s → HasDerivAt (fun x => S (x + τ)) (-ν * S (s + τ)) s := by
      intro s hs
      have := (hS (s + τ) (by linarith)).comp s ((hasDerivAt_id s).add_const τ)
      simpa [Function.comp_def] using this
    have h := SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt (y := fun x => S (x + τ))
      (by simpa using h0) hy (t := t - τ) (by linarith)
    simp only [sub_add_cancel, mul_one] at h
    rw [h, cohort_survival]

/-- Acemoglu, §9.8.1, MS p. 368: expected life `1/ν` (the integral of the survival function),
the same at birth and at every later age. -/
theorem cohort_expected_life {ν : ℝ} (hν : 0 < ν) (τ : ℝ) :
    ∫ t in Ioi τ, cohort_survival ν t τ = 1 / ν := by
  have h : ∀ t, cohort_survival ν t τ = Real.exp (ν * τ) * Real.exp (-ν * t) := by
    intro t
    rw [cohort_survival, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have : Real.exp (ν * τ) * Real.exp (-(ν * τ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  field_simp
  linarith

/-- Acemoglu, Exercise 9.23 (1) corrected, MS p. 379: the flow of births at `τ` is
`L̇(τ) + νL(τ) = n L(τ) = n e^{(n−ν)τ}` (population growth plus replacement of the dead). -/
theorem exercise_9_23_1 (n ν τ : ℝ) :
    (n - ν) * cohort_population n ν τ + ν * cohort_population n ν τ =
      n * Real.exp ((n - ν) * τ) := by
  rw [cohort_population]
  ring

/-- Acemoglu, Exercise 9.23 (1) as printed, MS p. 379: the birth flow is not `e^{(n−ν)τ}`
(take `n = 2`, `ν = 1`, `τ = 0`: births `2`, printed `1`). -/
theorem exercise_9_23_1_printed_false :
    ¬ ∀ n ν τ : ℝ, 0 < ν → ν < n →
      (n - ν) * cohort_population n ν τ + ν * cohort_population n ν τ =
        Real.exp ((n - ν) * τ) := by
  intro h
  have := h 2 1 0 one_pos one_lt_two
  rw [exercise_9_23_1] at this
  norm_num at this

/-- Acemoglu, Exercise 9.23 (3), MS p. 380: the corrected (9.40) is births at `τ` times the
survival probability from `τ` to `t`. -/
theorem exercise_9_23_3 (n ν t τ : ℝ) :
    cohort_size n ν t τ = n * cohort_population n ν τ * cohort_survival ν t τ := by
  rw [cohort_size, cohort_population, cohort_survival, mul_assoc, ← Real.exp_add]
  ring_nf

/-- The cohort density as an exponential in `τ`: `L(t | τ) = n e^{−νt} e^{nτ}`. -/
theorem cohort_size_eq (n ν t τ : ℝ) :
    cohort_size n ν t τ = n * Real.exp (-ν * t) * Real.exp (n * τ) := by
  rw [cohort_size, mul_assoc, ← Real.exp_add]
  ring_nf

/-- The cohort density is integrable over the cohorts alive at `t` (`n > 0`). -/
theorem cohort_size_integrableOn {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    IntegrableOn (fun τ => cohort_size n ν t τ) (Iic t) := by
  simp_rw [cohort_size_eq]
  exact (integrableOn_exp_mul_Iic hn t).const_mul _

/-- Acemoglu, (9.40) corrected, MS pp. 368–369: the cohorts alive at `t` add up to the
population, `∫_{−∞}^t L(t | τ) dτ = L(t)`. -/
theorem equation_9_40 {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    ∫ τ in Iic t, cohort_size n ν t τ = cohort_population n ν t := by
  simp_rw [cohort_size_eq]
  rw [integral_const_mul, integral_exp_mul_Iic hn, cohort_population]
  have : n * Real.exp (-ν * t) * (Real.exp (n * t) / n) = Real.exp (-ν * t) * Real.exp (n * t) := by
    field_simp
  rw [this, ← Real.exp_add]
  ring_nf

/-- Acemoglu, (9.40) as printed, MS p. 368: the printed cohort sizes integrate to `L(t)/n`. -/
theorem equation_9_40_printed_integral {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    ∫ τ in Iic t, cohort_size_printed n ν t τ = cohort_population n ν t / n := by
  have h : ∀ τ, cohort_size_printed n ν t τ = cohort_size n ν t τ / n := by
    intro τ
    rw [cohort_size, cohort_size_printed]
    field_simp
  simp_rw [h]
  rw [integral_div, equation_9_40 hn]

/-- Acemoglu, (9.40) as printed, MS p. 368, is false: the printed cohort sizes do not add up to
the population (`n = 2`, `ν = 1`, `t = 0`: `1/2 ≠ 1`). -/
theorem equation_9_40_printed_false :
    ¬ ∀ n ν t : ℝ, 0 < ν → ν < n →
      ∫ τ in Iic t, cohort_size_printed n ν t τ = cohort_population n ν t := by
  intro h
  have := h 2 1 0 one_pos one_lt_two
  rw [equation_9_40_printed_integral two_pos] at this
  simp [cohort_population] at this

/-- `∫_0^t e^{nτ} dτ = (e^{nt} − 1)/n` for `n ≠ 0`. -/
theorem cohort_integral_exp_mul {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.exp (n * τ) = (Real.exp (n * t) - 1) / n := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x => Real.exp (n * x) / n)
      (Real.exp (n * x)) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul n).exp.div_const n
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (n * x)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Acemoglu, §9.8.1, MS p. 368, the book's initial condition: a unit mass of newborns at `t = 0`
plus the births `n L(τ)` on `(0, t]`, each surviving with probability `e^{−ν(t−τ)}`, add up to
`L(t)`: `e^{−νt} + ∫_0^t n L(τ) e^{−ν(t−τ)} dτ = L(t)`. -/
theorem cohort_population_from_newborns {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    Real.exp (-ν * t) + ∫ τ in (0 : ℝ)..t, cohort_size n ν t τ = cohort_population n ν t := by
  simp_rw [cohort_size_eq]
  rw [intervalIntegral.integral_const_mul, cohort_integral_exp_mul hn.ne', cohort_population]
  have e : (n - ν) * t = -ν * t + n * t := by ring
  rw [e, Real.exp_add]
  field_simp
  ring

/-- Acemoglu, Exercise 9.23 (4), MS p. 380: if the economy starts at `t = 0` with age density
`g`, the cohort born at `τ < 0` (age `−τ` at `0`) has mass `g(−τ)e^{−νt}` at `t ≥ 0`; this equals
the (corrected) (9.40) iff `g(−τ) = n e^{nτ}`, whatever the finite date `t`. -/
theorem exercise_9_23_4 (n ν : ℝ) (g : ℝ → ℝ) {τ : ℝ} (t : ℝ) :
    g (-τ) * Real.exp (-ν * t) = cohort_size n ν t τ ↔ g (-τ) = n * Real.exp (n * τ) := by
  rw [cohort_size_eq]
  constructor
  · intro h
    have hp := Real.exp_pos (-ν * t)
    have : g (-τ) * Real.exp (-ν * t) = n * Real.exp (n * τ) * Real.exp (-ν * t) := by
      rw [h]; ring
    exact mul_right_cancel₀ hp.ne' this
  · intro h
    rw [h]
    ring

/-- Acemoglu, Exercise 9.23 (4), MS p. 380: the stationary age density `n e^{−n·age}` has total
mass `L(0) = 1`, and with it (9.40) holds at every date for every cohort `τ < 0`. -/
theorem exercise_9_23_4_stationary {n : ℝ} (hn : 0 < n) (ν : ℝ) :
    (∫ s in Ioi (0 : ℝ), n * Real.exp (-n * s)) = 1 ∧
      ∀ t τ : ℝ, n * Real.exp (-n * (-τ)) * Real.exp (-ν * t) = cohort_size n ν t τ := by
  refine ⟨?_, fun t τ => ?_⟩
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  · rw [cohort_size_eq]
    ring_nf

/-- Acemoglu, Exercise 9.23 (4) and §9.8.1, MS pp. 368, 380: with the book's own initial
condition (everybody newborn at `t = 0`) there is nobody born at `τ < 0`, whereas (9.40) gives
such cohorts positive mass at every `t`: (9.40) holds at no finite date. -/
theorem exercise_9_23_4_newborn {n : ℝ} (hn : 0 < n) (ν t τ : ℝ) :
    (0 : ℝ) * Real.exp (-ν * t) ≠ cohort_size n ν t τ := by
  rw [zero_mul, cohort_size]
  exact (mul_pos hn (Real.exp_pos _)).ne

end Demographics

end Acemoglu.OverlappingGenerations
