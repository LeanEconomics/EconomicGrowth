import Mathlib
import RamseyCassKoopmans.Concavity
import AcemogluNeoclassicalGrowth.SaddlePath
import AcemogluNeoclassicalGrowth.Household
import AcemogluSolow.SolowDynamics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import AcemogluDifferentialEquations.LinearODE
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The separation theorem (Acemoglu §10.1, Exercises 10.1–10.2)

Acemoglu, *Introduction to Modern Economic Growth*, §10.1, MS pp. 383–385.

* `separation_abstract`: the order argument behind the theorem. If raising every consumption
  level by `ε > 0` keeps a plan admissible, raises its cost by `εκ` (`κ > 0`) and strictly raises
  utility, then a plan solves the joint problem (utility subject to "cost ≤ earnings") iff its
  human-capital part maximises earnings and its consumption part is optimal given those earnings.
* **Theorem 10.1** (`theorem_10_1`), on a horizon `D ⊆ ℝ` of positive measure with
  `t ↦ e^{−rt}` integrable on `D`; the finite horizon `(0, T]` (`theorem_10_1_finite`) and the
  infinite horizon `(0, ∞)` with `r > 0` (`theorem_10_1_infinite`). Only strict monotonicity of
  `u` is used (as in the book). The book's cost of the shift, `(1 − e^{−rT})ε/r`, is
  `separation_shift_cost_finite`. Admissible consumption paths are those for which the
  integrals exist after any upward shift (`separation_Admissible`, instance
  `separation_admissible_const`).
* **Exercise 10.1** (discrete time): `exercise_10_1` (finite horizon) and
  `exercise_10_1_infinite` (infinite horizon, summable plans).
* **Exercise 10.2**: separation fails with a no-borrowing constraint
  (`exercise_10_2_borrowing`), with a borrowing rate above the saving rate
  (`exercise_10_2_wedge`), and with leisure in utility (`exercise_10_2_leisure`), all in
  two-period discrete-time examples (helper `separation_exp_sum_bound`).
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology

section Separation

/-- The joint problem: `(c, x)` maximises `V` over admissible consumption plans `c` and feasible
human-capital plans `x` subject to the lifetime budget `P c ≤ Y x`. -/
def separation_JointOptimal {X C : Type*} (Feas : X → Prop) (Adm : C → Prop) (Y : X → ℝ)
    (V P : C → ℝ) (c : C) (x : X) : Prop :=
  Adm c ∧ Feas x ∧ P c ≤ Y x ∧ ∀ c' x', Adm c' → Feas x' → P c' ≤ Y x' → V c' ≤ V c

/-- `x` maximises lifetime earnings `Y` over feasible plans. -/
def separation_EarningsOptimal {X : Type*} (Feas : X → Prop) (Y : X → ℝ) (x : X) : Prop :=
  Feas x ∧ ∀ x', Feas x' → Y x' ≤ Y x

/-- `c` maximises `V` over admissible plans subject to the budget `P c ≤ Ȳ`. -/
def separation_ConsumptionOptimal {C : Type*} (Adm : C → Prop) (V P : C → ℝ) (Ybar : ℝ)
    (c : C) : Prop :=
  Adm c ∧ P c ≤ Ybar ∧ ∀ c', Adm c' → P c' ≤ Ybar → V c' ≤ V c

/-- The abstract separation theorem (the argument of the proof of Acemoglu, Theorem 10.1,
MS p. 385): with a shift `c ↦ c + ε` that keeps admissibility, costs `εκ` with `κ > 0`, and
strictly raises utility, the joint problem separates. -/
theorem separation_abstract {X C : Type*} {Feas : X → Prop} {Adm : C → Prop} {Y : X → ℝ}
    {V P : C → ℝ} (shift : ℝ → C → C) {κ : ℝ} (hκ : 0 < κ)
    (hadm : ∀ c ε, Adm c → 0 < ε → Adm (shift ε c))
    (hP : ∀ c ε, Adm c → 0 < ε → P (shift ε c) = P c + ε * κ)
    (hV : ∀ c ε, Adm c → 0 < ε → V c < V (shift ε c)) (c : C) (x : X) :
    separation_JointOptimal Feas Adm Y V P c x ↔
      separation_EarningsOptimal Feas Y x ∧ separation_ConsumptionOptimal Adm V P (Y x) c := by
  constructor
  · rintro ⟨hc, hx, hb, hmax⟩
    refine ⟨⟨hx, fun x' hx' => ?_⟩, ⟨hc, hb, fun c' hc' hb' => hmax c' x hc' hx hb'⟩⟩
    by_contra hlt
    push Not at hlt
    set ε := (Y x' - Y x) / (2 * κ) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hεκ : ε * κ = (Y x' - Y x) / 2 := by
      rw [hε]
      field_simp
    have h1 := hmax (shift ε c) x' (hadm c ε hc hε0) hx' (by rw [hP c ε hc hε0]; linarith)
    exact absurd h1 (not_le.mpr (hV c ε hc hε0))
  · rintro ⟨⟨hx, hY⟩, ⟨hc, hb, hcmax⟩⟩
    exact ⟨hc, hx, hb, fun c' x' hc' hx' hb' => hcmax c' hc' (hb'.trans (hY x' hx'))⟩

/-- Feasible human-capital plans `(s, h)` on the horizon `D`: `h(0) = h₀`, the law of motion
(10.2) `ḣ = G(t, h, s)` on `D`, the restriction (10.3) `s(t) ∈ S(t)` with `s(t) ∈ [0, 1]`, and
integrable discounted earnings. -/
def separation_Feasible (G : ℝ → ℝ → ℝ → ℝ) (S : ℝ → Set ℝ) (h0 r : ℝ) (w ω : ℝ → ℝ)
    (D : Set ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  p.2 0 = h0 ∧ (∀ t ∈ D, HasDerivAt p.2 (G t (p.2 t) (p.1 t)) t) ∧
    (∀ t ∈ D, p.1 t ∈ S t ∧ p.1 t ∈ Icc 0 1) ∧
    IntegrableOn (fun t => Real.exp (-r * t) * (w t * (1 - p.1 t) * (p.2 t + ω t))) D

/-- Lifetime earnings (10.5): `∫_D e^{−rt} w(t)(1 − s(t))(h(t) + ω(t)) dt`. -/
noncomputable def separation_earnings (r : ℝ) (w ω : ℝ → ℝ) (D : Set ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  ∫ t in D, Real.exp (-r * t) * (w t * (1 - p.1 t) * (p.2 t + ω t))

/-- Lifetime utility (10.1): `∫_D e^{−(ρ+ν)t} u(c(t)) dt`. -/
noncomputable def separation_utility (ρ ν : ℝ) (u : ℝ → ℝ) (D : Set ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t in D, Real.exp (-(ρ + ν) * t) * u (c t)

/-- The present value of consumption, the left side of (10.4). -/
noncomputable def separation_cost (r : ℝ) (D : Set ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t in D, Real.exp (-r * t) * c t

/-- Admissible consumption paths: the discounted utility of `c + ε` is integrable for every
`ε ≥ 0`, and the discounted cost of `c` is integrable. -/
def separation_Admissible (ρ ν r : ℝ) (u : ℝ → ℝ) (D : Set ℝ) (c : ℝ → ℝ) : Prop :=
  (∀ ε, 0 ≤ ε → IntegrableOn (fun t => Real.exp (-(ρ + ν) * t) * u (c t + ε)) D) ∧
    IntegrableOn (fun t => Real.exp (-r * t) * c t) D

/-- Acemoglu, Theorem 10.1 (separation theorem), MS pp. 384–385, on a horizon `D` of positive
measure on which `e^{−rt}` is integrable. If `u` is strictly increasing, `(ĉ, ŝ, ĥ)` maximises
(10.1) subject to (10.2)–(10.4) iff `(ŝ, ĥ)` maximises lifetime earnings (10.5) subject to
(10.2)–(10.3) and `ĉ` maximises (10.1) subject to (10.4) given `(ŝ, ĥ)`. -/
theorem theorem_10_1 {ρ ν r h0 : ℝ} {u : ℝ → ℝ} (hu : StrictMono u) {G : ℝ → ℝ → ℝ → ℝ}
    {S : ℝ → Set ℝ} {w ω : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D) (hDpos : 0 < volume D)
    (hr : IntegrableOn (fun t => Real.exp (-r * t)) D) (c : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    separation_JointOptimal (separation_Feasible G S h0 r w ω D)
        (separation_Admissible ρ ν r u D) (separation_earnings r w ω D)
        (separation_utility ρ ν u D) (separation_cost r D) c p ↔
      separation_EarningsOptimal (separation_Feasible G S h0 r w ω D)
          (separation_earnings r w ω D) p ∧
        separation_ConsumptionOptimal (separation_Admissible ρ ν r u D)
          (separation_utility ρ ν u D) (separation_cost r D) (separation_earnings r w ω D p) c := by
  have hpos : ∀ g : ℝ → ℝ, (∀ t, 0 < g t) → IntegrableOn g D → 0 < ∫ t in D, g t := by
    intro g hg hgi
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (hg t).le) hgi]
    have : Function.support g = univ := by
      ext t
      simp [(hg t).ne']
    rw [this, univ_inter]
    exact hDpos
  refine separation_abstract (fun ε c t => c t + ε) (κ := ∫ t in D, Real.exp (-r * t))
    (hpos _ (fun t => Real.exp_pos _) hr) ?_ ?_ ?_ c p
  · intro c ε hc hε
    refine ⟨fun ε' hε' => ?_, ?_⟩
    · have := hc.1 (ε + ε') (by linarith)
      simpa [add_assoc] using this
    · have h2 : IntegrableOn (fun t => Real.exp (-r * t) * c t + ε * Real.exp (-r * t)) D :=
        hc.2.add (hr.const_mul ε)
      refine h2.congr_fun (fun t _ => ?_) hD
      ring
  · intro c ε hc _
    simp only [separation_cost]
    have h2 : (fun t => Real.exp (-r * t) * (c t + ε)) =
        fun t => Real.exp (-r * t) * c t + ε * Real.exp (-r * t) := by
      funext t
      ring
    rw [h2, integral_add hc.2 (hr.const_mul ε), integral_const_mul]
  · intro c ε hc hε
    simp only [separation_utility]
    have hi0 := hc.1 0 le_rfl
    have hiε := hc.1 ε hε.le
    simp only [add_zero] at hi0
    have hd := hpos (fun t => Real.exp (-(ρ + ν) * t) * u (c t + ε) -
      Real.exp (-(ρ + ν) * t) * u (c t)) (fun t => by
        have := hu (show c t < c t + ε by linarith)
        have he := Real.exp_pos (-(ρ + ν) * t)
        nlinarith) (hiε.sub hi0)
    rw [integral_sub hiε hi0] at hd
    linarith

/-- The book's computation of the cost of the shift on `(0, T]`:
`∫₀ᵀ e^{−rt} ε dt = (1 − e^{−rT}) ε / r` for `r ≠ 0`. -/
theorem separation_shift_cost_finite {r T ε : ℝ} (hr : r ≠ 0) (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, Real.exp (-r * t) * ε = (1 - Real.exp (-r * T)) / r * ε := by
  rw [← intervalIntegral.integral_of_le hT]
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => -(Real.exp (-r * t)) / r * ε)
      (Real.exp (-r * t) * ε) t := by
    intro t _
    have h1 : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    convert ((h1.neg).div_const r).mul_const ε using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => Real.exp (-r * t) * ε).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- Theorem 10.1 on a finite horizon `T > 0` (horizon `(0, T]`). -/
theorem theorem_10_1_finite {ρ ν r h0 T : ℝ} (hT : 0 < T) {u : ℝ → ℝ} (hu : StrictMono u)
    {G : ℝ → ℝ → ℝ → ℝ} {S : ℝ → Set ℝ} {w ω : ℝ → ℝ} (c : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    separation_JointOptimal (separation_Feasible G S h0 r w ω (Ioc 0 T))
        (separation_Admissible ρ ν r u (Ioc 0 T)) (separation_earnings r w ω (Ioc 0 T))
        (separation_utility ρ ν u (Ioc 0 T)) (separation_cost r (Ioc 0 T)) c p ↔
      separation_EarningsOptimal (separation_Feasible G S h0 r w ω (Ioc 0 T))
          (separation_earnings r w ω (Ioc 0 T)) p ∧
        separation_ConsumptionOptimal (separation_Admissible ρ ν r u (Ioc 0 T))
          (separation_utility ρ ν u (Ioc 0 T)) (separation_cost r (Ioc 0 T))
          (separation_earnings r w ω (Ioc 0 T) p) c := by
  refine theorem_10_1 hu measurableSet_Ioc (by simp [hT]) ?_ c p
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self

/-- Theorem 10.1 on the infinite horizon `(0, ∞)` with `r > 0`. -/
theorem theorem_10_1_infinite {ρ ν r h0 : ℝ} (hr : 0 < r) {u : ℝ → ℝ} (hu : StrictMono u)
    {G : ℝ → ℝ → ℝ → ℝ} {S : ℝ → Set ℝ} {w ω : ℝ → ℝ} (c : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    separation_JointOptimal (separation_Feasible G S h0 r w ω (Ioi 0))
        (separation_Admissible ρ ν r u (Ioi 0)) (separation_earnings r w ω (Ioi 0))
        (separation_utility ρ ν u (Ioi 0)) (separation_cost r (Ioi 0)) c p ↔
      separation_EarningsOptimal (separation_Feasible G S h0 r w ω (Ioi 0))
          (separation_earnings r w ω (Ioi 0)) p ∧
        separation_ConsumptionOptimal (separation_Admissible ρ ν r u (Ioi 0))
          (separation_utility ρ ν u (Ioi 0)) (separation_cost r (Ioi 0))
          (separation_earnings r w ω (Ioi 0) p) c :=
  theorem_10_1 hu measurableSet_Ioi (by simp) (integrableOn_exp_mul_Ioi (by linarith) 0) c p

/-- Non-vacuity: constant consumption is admissible on a finite horizon. -/
theorem separation_admissible_const {ρ ν r T c0 : ℝ} {u : ℝ → ℝ} :
    separation_Admissible ρ ν r u (Ioc 0 T) (fun _ => c0) :=
  ⟨fun _ _ => (Continuous.integrableOn_Icc ((by fun_prop : Continuous fun t : ℝ =>
    Real.exp (-(ρ + ν) * t)).mul continuous_const)).mono_set Ioc_subset_Icc_self,
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self⟩

/-! ### Exercise 10.1: discrete time -/

/-- Feasible discrete-time human-capital plans over periods `0, …, T`:
`h(0) = h₀`, `h(t+1) = G(t, h(t), s(t))`, `s(t) ∈ S(t) ∩ [0, 1]`. -/
def separation_FeasibleDisc (G : ℕ → ℝ → ℝ → ℝ) (S : ℕ → Set ℝ) (h0 : ℝ) (T : ℕ)
    (p : (ℕ → ℝ) × (ℕ → ℝ)) : Prop :=
  p.2 0 = h0 ∧ (∀ t < T, p.2 (t + 1) = G t (p.2 t) (p.1 t)) ∧
    ∀ t ≤ T, p.1 t ∈ S t ∧ p.1 t ∈ Icc 0 1

/-- Discrete-time lifetime earnings with prices `q(t)` (e.g. `q(t) = (1 + r)^{−t}`). -/
def separation_earningsDisc (q w ω : ℕ → ℝ) (T : ℕ) (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), q t * (w t * (1 - p.1 t) * (p.2 t + ω t))

/-- Acemoglu, Exercise 10.1, MS p. 414: the separation theorem in discrete time, finite horizon.
Utility `∑ βᵗ u(c(t))`, budget `∑ q(t) c(t) ≤ ∑ q(t) w(t)(1 − s(t))(h(t) + ω(t))` with
`β > 0`, prices `q > 0`, `u` strictly increasing. -/
theorem exercise_10_1 {β h0 : ℝ} (hβ : 0 < β) {q w ω : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    {u : ℝ → ℝ} (hu : StrictMono u) {G : ℕ → ℝ → ℝ → ℝ} {S : ℕ → Set ℝ} {T : ℕ}
    (c : ℕ → ℝ) (p : (ℕ → ℝ) × (ℕ → ℝ)) :
    separation_JointOptimal (separation_FeasibleDisc G S h0 T) (fun _ => True)
        (separation_earningsDisc q w ω T)
        (fun c => ∑ t ∈ Finset.range (T + 1), β ^ t * u (c t))
        (fun c => ∑ t ∈ Finset.range (T + 1), q t * c t) c p ↔
      separation_EarningsOptimal (separation_FeasibleDisc G S h0 T)
          (separation_earningsDisc q w ω T) p ∧
        separation_ConsumptionOptimal (fun _ => True)
          (fun c => ∑ t ∈ Finset.range (T + 1), β ^ t * u (c t))
          (fun c => ∑ t ∈ Finset.range (T + 1), q t * c t)
          (separation_earningsDisc q w ω T p) c := by
  refine separation_abstract (fun ε c t => c t + ε) (κ := ∑ t ∈ Finset.range (T + 1), q t)
    (Finset.sum_pos (fun t _ => hq t) Finset.nonempty_range_add_one) (fun _ _ _ _ => trivial)
    (fun c ε _ _ => ?_) (fun c ε _ hε => ?_) c p
  · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  · refine Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one (fun t _ => ?_)
    exact mul_lt_mul_of_pos_left (hu (by linarith)) (pow_pos hβ t)

/-- Feasible discrete-time human-capital plans over all periods `t ∈ ℕ`, with summable
discounted earnings. -/
def separation_FeasibleDiscInf (G : ℕ → ℝ → ℝ → ℝ) (S : ℕ → Set ℝ) (h0 : ℝ) (q w ω : ℕ → ℝ)
    (p : (ℕ → ℝ) × (ℕ → ℝ)) : Prop :=
  p.2 0 = h0 ∧ (∀ t, p.2 (t + 1) = G t (p.2 t) (p.1 t)) ∧ (∀ t, p.1 t ∈ S t ∧ p.1 t ∈ Icc 0 1) ∧
    Summable fun t => q t * (w t * (1 - p.1 t) * (p.2 t + ω t))

/-- Admissible infinite-horizon consumption plans: summable discounted utility after any upward
shift, and summable cost. -/
def separation_AdmissibleDiscInf (β : ℝ) (q : ℕ → ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ ε, 0 ≤ ε → Summable fun t => β ^ t * u (c t + ε)) ∧ Summable fun t => q t * c t

/-- Acemoglu, Exercise 10.1, MS p. 414, infinite horizon: the separation theorem in discrete
time with summable prices `q > 0`. -/
theorem exercise_10_1_infinite {β h0 : ℝ} (hβ : 0 < β) {q w ω : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hqs : Summable q) {u : ℝ → ℝ} (hu : StrictMono u) {G : ℕ → ℝ → ℝ → ℝ} {S : ℕ → Set ℝ}
    (c : ℕ → ℝ) (p : (ℕ → ℝ) × (ℕ → ℝ)) :
    separation_JointOptimal (separation_FeasibleDiscInf G S h0 q w ω)
        (separation_AdmissibleDiscInf β q u)
        (fun p => ∑' t, q t * (w t * (1 - p.1 t) * (p.2 t + ω t)))
        (fun c => ∑' t, β ^ t * u (c t)) (fun c => ∑' t, q t * c t) c p ↔
      separation_EarningsOptimal (separation_FeasibleDiscInf G S h0 q w ω)
          (fun p => ∑' t, q t * (w t * (1 - p.1 t) * (p.2 t + ω t))) p ∧
        separation_ConsumptionOptimal (separation_AdmissibleDiscInf β q u)
          (fun c => ∑' t, β ^ t * u (c t)) (fun c => ∑' t, q t * c t)
          (∑' t, q t * (w t * (1 - p.1 t) * (p.2 t + ω t))) c := by
  refine separation_abstract (fun ε c t => c t + ε) (κ := ∑' t, q t)
    (hqs.tsum_pos (fun t => (hq t).le) 0 (hq 0)) ?_ ?_ ?_ c p
  · intro c ε hc hε
    refine ⟨fun ε' hε' => ?_, ?_⟩
    · simpa [add_assoc] using hc.1 (ε + ε') (by linarith)
    · have := hc.2.add (hqs.mul_left ε)
      refine this.congr fun t => ?_
      ring
  · intro c ε hc _
    have h2 : (fun t => q t * (c t + ε)) = fun t => q t * c t + ε * q t := by
      funext t
      ring
    simp only
    rw [h2, hc.2.tsum_add (hqs.mul_left ε), tsum_mul_left]
  · intro c ε hc hε
    have h0 := hc.1 0 le_rfl
    simp only [add_zero] at h0
    exact h0.tsum_lt_tsum (i := 0) (fun t => mul_le_mul_of_nonneg_left
      (hu.monotone (by linarith)) (pow_pos hβ t).le)
      (mul_lt_mul_of_pos_left (hu (by linarith)) (pow_pos hβ 0)) (hc.1 ε hε.le)

/-! ### Exercise 10.2: separation fails with credit constraints or leisure -/

/-- `−e^{−c₀} − e^{−c₁} ≤ −2e^{−1}` whenever `c₀ + c₁ ≤ 2` (AM–GM). -/
theorem separation_exp_sum_bound {c0 c1 : ℝ} (h : c0 + c1 ≤ 2) :
    -Real.exp (-c0) - Real.exp (-c1) ≤ -Real.exp (-1) - Real.exp (-1) := by
  have ha := Real.exp_pos (-c0 / 2)
  have hb := Real.exp_pos (-c1 / 2)
  have hsq : 2 * (Real.exp (-c0 / 2) * Real.exp (-c1 / 2)) ≤
      Real.exp (-c0) + Real.exp (-c1) := by
    have e0 : Real.exp (-c0) = Real.exp (-c0 / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e1 : Real.exp (-c1) = Real.exp (-c1 / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [e0, e1]
    nlinarith [sq_nonneg (Real.exp (-c0 / 2) - Real.exp (-c1 / 2))]
  have hprod : Real.exp (-1) ≤ Real.exp (-c0 / 2) * Real.exp (-c1 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Acemoglu, Exercise 10.2 (1), MS p. 414, with no borrowing: a two-period example in which
the joint optimum does not maximise lifetime earnings. Plan `false` earns `(1, 1)`, plan
`true` earns `(0, 3)` (more in present value at `r = 0`); utility `−e^{−c₀} − e^{−c₁}`;
assets must stay nonnegative, so `c₀ ≤ W₀` and `c₀ + c₁ ≤ W₀ + W₁`. The plan `false` with
`c = (1, 1)` is optimal, every plan `true` is strictly worse, and yet `true` maximises earnings. -/
theorem exercise_10_2_borrowing :
    let W0 : Bool → ℝ := fun x => if x then 0 else 1
    let W1 : Bool → ℝ := fun x => if x then 3 else 1
    let V : ℝ → ℝ → ℝ := fun c0 c1 => -Real.exp (-c0) - Real.exp (-c1)
    (∀ x c0 c1, c0 ≤ W0 x → c0 + c1 ≤ W0 x + W1 x → V c0 c1 ≤ V 1 1) ∧
      (∀ c0 c1, c0 ≤ W0 true → c0 + c1 ≤ W0 true + W1 true → V c0 c1 < V 1 1) ∧
      W0 false + W1 false < W0 true + W1 true := by
  intro W0 W1 V
  have hB : ∀ c0 c1 : ℝ, c0 ≤ 0 → V c0 c1 < V 1 1 := by
    intro c0 c1 h0
    simp only [V]
    have h1 : 1 ≤ Real.exp (-c0) := Real.one_le_exp (by linarith)
    have h2 := Real.exp_pos (-c1)
    have h3 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    linarith
  refine ⟨fun x c0 c1 h0 h1 => ?_, fun c0 c1 h0 _ => hB c0 c1 h0, by simp [W0, W1]; norm_num⟩
  cases x with
  | true => exact (hB c0 c1 h0).le
  | false =>
    simp only [W0, W1, V] at h0 h1 ⊢
    norm_num at h0 h1
    exact separation_exp_sum_bound (by linarith)

/-- Acemoglu, Exercise 10.2 (1), second part, MS p. 414: saving at `r = 0` but borrowing at
`r' = 9 > r`. With the earnings and utility of `exercise_10_2_borrowing`, the period-1 budget is
`c₁ ≤ W₁ + min(a, (1 + r')a)` with assets `a = W₀ − c₀`. Plan `false` with `c = (1, 1)` is
feasible and every plan `true` is strictly worse, although `true` has higher lifetime earnings
(at the saving rate). -/
theorem exercise_10_2_wedge :
    let V : ℝ → ℝ → ℝ := fun c0 c1 => -Real.exp (-c0) - Real.exp (-c1)
    (1 : ℝ) ≤ 1 + min (1 - 1) (10 * (1 - 1)) ∧
      (∀ c0 c1 : ℝ, c1 ≤ 1 + min (1 - c0) (10 * (1 - c0)) → V c0 c1 ≤ V 1 1) ∧
      (∀ c0 c1 : ℝ, c1 ≤ 3 + min (0 - c0) (10 * (0 - c0)) → V c0 c1 < V 1 1) ∧
      (1 : ℝ) + 1 < 0 + 3 := by
  intro V
  refine ⟨by norm_num, fun c0 c1 h => ?_, fun c0 c1 h => ?_, by norm_num⟩
  · refine separation_exp_sum_bound ?_
    by_cases hc : c0 ≤ 1
    · linarith [min_le_left (1 - c0) (10 * (1 - c0))]
    · linarith [min_le_right (1 - c0) (10 * (1 - c0))]
  · simp only [V]
    by_cases hc : c0 ≤ 3 / 10
    · have h7 : (2 : ℝ) < Real.exp (7 / 10) := by
        rw [← Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.log_two_lt_d9
        norm_num at this ⊢
        linarith
      have hsplit : Real.exp (-(3 / 10)) = Real.exp (7 / 10) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (-(3 / 10)) ≤ Real.exp (-c0) := Real.exp_le_exp.mpr (by linarith)
      have hp := Real.exp_pos (-1)
      have := Real.exp_pos (-c1)
      nlinarith
    · push Not at hc
      have hmin : min (0 - c0) (10 * (0 - c0)) = 10 * (0 - c0) := min_eq_right (by linarith)
      rw [hmin] at h
      have h1 : 1 < Real.exp (-c1) := Real.one_lt_exp_iff.mpr (by linarith)
      have := Real.exp_pos (-c0)
      have he1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9
        norm_num at this ⊢
        linarith
      linarith

/-- Acemoglu, Exercise 10.2 (2), MS p. 414, with leisure: a two-period example in which the
joint optimum does not maximise lifetime earnings (10.5). Schooling `s₀ ∈ [0, 1]` in period 0
gives `h₁ = 1 + 2s₀` (with `h₀ = 1`); hours `l_t ∈ [s_t, 1]` (`s₁ = 0`), market work `l_t − s_t`;
`r = 0`; utility `c₀ + c₁ + 2(1 − l₀) + 2(1 − l₁)`. Every feasible plan has utility at most `4`,
`s₀ = 0, l = 0, c = 0` attains it, every optimal plan has `s₀ = 0`, whereas earnings (10.5),
with all non-schooling time worked, are `2 + s₀`, maximised only at `s₀ = 1`. -/
theorem exercise_10_2_leisure :
    let U : ℝ → ℝ → ℝ → ℝ → ℝ := fun c0 c1 l0 l1 => c0 + c1 + 2 * (1 - l0) + 2 * (1 - l1)
    let Feas : ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun s0 c0 c1 l0 l1 =>
      0 ≤ s0 ∧ s0 ≤ 1 ∧ s0 ≤ l0 ∧ l0 ≤ 1 ∧ 0 ≤ l1 ∧ l1 ≤ 1 ∧
        c0 + c1 ≤ (l0 - s0) * 1 + l1 * (1 + 2 * s0)
    (∀ s0 c0 c1 l0 l1, Feas s0 c0 c1 l0 l1 → U c0 c1 l0 l1 ≤ 4) ∧ Feas 0 0 0 0 0 ∧
      U 0 0 0 0 = 4 ∧ (∀ s0 c0 c1 l0 l1, Feas s0 c0 c1 l0 l1 → U c0 c1 l0 l1 = 4 → s0 = 0) ∧
      ∀ s0 : ℝ, 0 ≤ s0 → s0 ≤ 1 → (1 - s0) * 1 + 1 * (1 + 2 * s0) ≤ (1 - 1) * 1 + 1 * (1 + 2 * 1) ∧
        ((1 - s0) * 1 + 1 * (1 + 2 * s0) = (1 - 1) * 1 + 1 * (1 + 2 * 1) → s0 = 1) := by
  intro U Feas
  have hbd : ∀ s0 c0 c1 l0 l1, Feas s0 c0 c1 l0 l1 → U c0 c1 l0 l1 ≤ 4 - 2 * s0 ∨
      U c0 c1 l0 l1 ≤ 3 := by
    rintro s0 c0 c1 l0 l1 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [U]
    by_cases hs : 2 * s0 ≤ 1
    · left; nlinarith
    · right; nlinarith
  refine ⟨fun s0 c0 c1 l0 l1 h => ?_, ⟨le_rfl, by norm_num, le_rfl, by norm_num, le_rfl,
    by norm_num, by norm_num⟩, by simp [U]; norm_num, fun s0 c0 c1 l0 l1 h hU => ?_,
    fun s0 h0 h1 => ⟨by linarith, fun h => by linarith⟩⟩
  · rcases hbd s0 c0 c1 l0 l1 h with h' | h' <;> linarith [h.1]
  · rcases hbd s0 c0 c1 l0 l1 h with h' | h'
    · linarith [h.1]
    · linarith

end Separation

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Schooling investments and the Mincer equation (Acemoglu §10.2, Exercises 10.3–10.4)

Acemoglu, *Introduction to Modern Economic Growth*, §10.2, MS pp. 386–387.

* (10.6)–(10.7) solved: `schooling_exp_ode` (`ẏ = g y` on `[a, ∞)` gives `y(t) = y(a)e^{g(t−a)}`).
* **(10.8) ⇒ (10.9)**, Exercise 10.3: `equation_10_9` (closed forms substituted) and
  `exercise_10_3` (from the differential equations (10.6)–(10.7)).
* The printed claim "η concave ⇒ the objective in (10.9) is strictly concave" is false:
  `equation_10_9_concave_printed_false` (with `η(S) = S`, the objective `S e^{−S}` is convex
  for `S > 2`).
* Corrected (10.10): with `η > 0` strictly increasing, differentiable, `η'` antitone (concavity)
  and nonnegative, a point satisfying the first-order condition `η'(S*)/η(S*) = r + ν − g_w`
  is the unique maximiser of (10.9) (`equation_10_10`); the objective rises strictly before `S*`
  and falls strictly after (the objective is log-concave, not concave). At most one point
  satisfies (10.10) (`equation_10_10_unique`).
* Existence needs a crossing hypothesis (`equation_10_10_exists`); without it the printed
  existence claim fails (`equation_10_10_printed_false`, `η(S) = 1 + S/2`).
* Comparative statics: `S*` is strictly decreasing in `r` and `ν` and strictly increasing in
  `g_w` (`schooling_comparative_statics`); Exercise 10.4 (higher `r` ⇒ less schooling) is
  `exercise_10_4`.
* (10.11): "integrating (10.10)" is valid only if (10.10) holds at every `S`
  (`equation_10_11`); the pointwise condition at `S*` does not integrate
  (`equation_10_11_printed_false`). (10.12), the Mincer equation: `equation_10_12`.
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology

section Schooling

/-- Solutions of `ẏ = g y` on `[a, ∞)`: `y(t) = y(a) e^{g(t−a)}` (used for (10.6) and (10.7)). -/
theorem schooling_exp_ode {g a : ℝ} {y : ℝ → ℝ} (hy : ∀ t, a ≤ t → HasDerivAt y (g * y t) t)
    {t : ℝ} (ht : a ≤ t) : y t = y a * Real.exp (g * (t - a)) := by
  set F : ℝ → ℝ := fun x => y x * Real.exp (-(g * (x - a))) with hF
  have hFd : ∀ x, a ≤ x → HasDerivAt F 0 x := by
    intro x hx
    have he : HasDerivAt (fun x => Real.exp (-(g * (x - a))))
        (Real.exp (-(g * (x - a))) * (-(g * 1))) x :=
      ((((hasDerivAt_id x).sub_const a).const_mul g).neg).exp
    convert (hy x hx).mul he using 1
    ring
  have hc := constant_of_has_deriv_right_zero (f := F) (a := a) (b := t)
    (fun x hx => (hFd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hFd x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [hF, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  have h2 : y t = y t * Real.exp (-(g * (t - a))) * Real.exp (g * (t - a)) := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [h2, hc]

/-- The objective in (10.9): `η(S) w(0) e^{−(r+ν−g_w)S} / (r + ν − g_h − g_w)`. -/
noncomputable def schooling_value (η : ℝ → ℝ) (w0 r ν gw gh S : ℝ) : ℝ :=
  η S * w0 * Real.exp (-(r + ν - gw) * S) / (r + ν - gh - gw)

/-- Acemoglu, (10.9), MS p. 386: with `w(t) = w(0)e^{g_w t}` and `h(t) = η(S)e^{g_h(t−S)}` for
`t ≥ S` and `g_w + g_h < r + ν`, the value (10.8) of schooling `S` is (10.9). -/
theorem equation_10_9 {η : ℝ → ℝ} {w0 r ν gw gh S : ℝ} (hg : gw + gh < r + ν) :
    ∫ t in Ioi S, Real.exp (-(r + ν) * t) * (w0 * Real.exp (gw * t)) *
        (η S * Real.exp (gh * (t - S))) = schooling_value η w0 r ν gw gh S := by
  have hfun : (fun t => Real.exp (-(r + ν) * t) * (w0 * Real.exp (gw * t)) *
      (η S * Real.exp (gh * (t - S)))) =
      fun t => (η S * w0 * Real.exp (-(gh * S))) * Real.exp ((gw + gh - (r + ν)) * t) := by
    funext t
    have : Real.exp (-(r + ν) * t) * Real.exp (gw * t) * Real.exp (gh * (t - S)) =
        Real.exp (-(gh * S)) * Real.exp ((gw + gh - (r + ν)) * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    linear_combination (η S * w0) * this
  have hne : r + ν - gh - gw ≠ 0 := by linarith
  have hne' : gw + gh - (r + ν) ≠ 0 := by linarith
  have he : Real.exp (-(gh * S)) * Real.exp ((gw + gh - (r + ν)) * S) =
      Real.exp (-(r + ν - gw) * S) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by linarith), schooling_value, ← he]
  field_simp
  ring

/-- Acemoglu, Exercise 10.3, MS p. 414: (10.8) ⇒ (10.9) from the laws of motion (10.6)
`ḣ = g_h h` on `[S, ∞)` with `h(S) = η(S)`, and (10.7) `ẇ = g_w w` on `[0, ∞)`, for `S ≥ 0`. -/
theorem exercise_10_3 {η w h : ℝ → ℝ} {r ν gw gh S : ℝ} (hS : 0 ≤ S) (hg : gw + gh < r + ν)
    (hhS : h S = η S) (hh : ∀ t, S ≤ t → HasDerivAt h (gh * h t) t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (gw * w t) t) :
    ∫ t in Ioi S, Real.exp (-(r + ν) * t) * w t * h t = schooling_value η (w 0) r ν gw gh S := by
  rw [← equation_10_9 hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : S ≤ t := le_of_lt ht
  rw [schooling_exp_ode hw (hS.trans ht'), schooling_exp_ode hh ht', hhS, sub_zero]

/-- The printed claim of MS p. 386: for every increasing, continuously differentiable, concave
`η`, the objective (10.9) is strictly concave. -/
def equation_10_9_concave_printed : Prop :=
  ∀ (η η' : ℝ → ℝ) (w0 r ν gw gh : ℝ), 0 < w0 → 0 < ν → 0 ≤ gh → gw + gh < r + ν →
    (∀ S, HasDerivAt η (η' S) S) → Continuous η' → MonotoneOn η (Ici 0) →
    ConcaveOn ℝ (Ici 0) η → StrictConcaveOn ℝ (Ici 0) (schooling_value η w0 r ν gw gh)

/-- The printed claim is false: `η(S) = S`, `w(0) = 1`, `r = ν = 1/2`, `g_w = g_h = 0` gives the
objective `S e^{−S}`, and `3e^{−3} < (2e^{−2} + 4e^{−4})/2`. -/
theorem equation_10_9_concave_printed_false : ¬ equation_10_9_concave_printed := by
  intro h
  have hc := h (fun S => S) (fun _ => 1) 1 (1 / 2) (1 / 2) 0 0 one_pos (by norm_num) le_rfl
    (by norm_num) (fun S => hasDerivAt_id S) continuous_const (fun _ _ _ _ hxy => hxy)
    (concaveOn_id (convex_Ici 0))
  have h3 := hc.2 (show (2 : ℝ) ∈ Ici 0 by norm_num) (show (4 : ℝ) ∈ Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [schooling_value, smul_eq_mul] at h3
  norm_num at h3
  -- `3 e^{-3} ≤ e^{-2} + 2 e^{-4}` would follow; multiply by `e^4`.
  have e1 : Real.exp (-2) = Real.exp 1 ^ 2 * Real.exp (-4) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have e2 : Real.exp (-3) = Real.exp 1 * Real.exp (-4) := by
    rw [← Real.exp_add]; norm_num
  rw [e1, e2] at h3
  have he4 := Real.exp_pos (-4)
  have hlt := Real.exp_one_gt_d9
  nlinarith [mul_pos he4 (show (0 : ℝ) < (Real.exp 1 - 1) * (Real.exp 1 - 2) by
    apply mul_pos <;> linarith)]

/-- Acemoglu, (10.10), MS p. 386, corrected. Let `η > 0` be strictly increasing on `[0, ∞)` with
derivative `η'` that is antitone (concavity) and nonnegative, `w(0) > 0`, `0 ≤ g_h` and
`g_w + g_h < r + ν`. If `S* ≥ 0` satisfies `η'(S*)/η(S*) = r + ν − g_w`, then (10.9) is strictly
increasing on `[0, S*]` and strictly decreasing on `[S*, ∞)`, so `S*` is its unique maximiser on
`[0, ∞)`. (The objective is log-concave, not concave.) -/
theorem equation_10_10 {η η' : ℝ → ℝ} {w0 r ν gw gh Sst : ℝ} (hw0 : 0 < w0) (hgh : 0 ≤ gh)
    (hg : gw + gh < r + ν) (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S)
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hmono : StrictMonoOn η (Ici 0))
    (hanti : AntitoneOn η' (Ici 0)) (hS : 0 ≤ Sst) (hfoc : η' Sst / η Sst = r + ν - gw) :
    StrictMonoOn (schooling_value η w0 r ν gw gh) (Icc 0 Sst) ∧
      StrictAntiOn (schooling_value η w0 r ν gw gh) (Ici Sst) ∧
      ∀ S, 0 ≤ S → S ≠ Sst →
        schooling_value η w0 r ν gw gh S < schooling_value η w0 r ν gw gh Sst := by
  set c := r + ν - gw with hc
  set K := w0 / (r + ν - gh - gw) with hK
  have hK0 : 0 < K := div_pos hw0 (by linarith)
  have hfoc' : η' Sst = c * η Sst := by
    have := hpos Sst hS
    field_simp at hfoc
    linarith
  have hV : ∀ S, schooling_value η w0 r ν gw gh S = K * (η S * Real.exp (-c * S)) := by
    intro S
    simp only [schooling_value, hK, hc]
    ring
  have hd : ∀ S, 0 ≤ S → HasDerivAt (schooling_value η w0 r ν gw gh)
      (K * (Real.exp (-c * S) * (η' S - c * η S))) S := by
    intro S hS0
    have he : HasDerivAt (fun S => Real.exp (-c * S)) (Real.exp (-c * S) * (-c)) S := by
      simpa using ((hasDerivAt_id S).const_mul (-c)).exp
    have := ((hη S hS0).mul he).const_mul K
    rw [show schooling_value η w0 r ν gw gh = fun S => K * (η S * Real.exp (-c * S)) from
      funext hV]
    convert this using 1
    ring
  have hcont : ∀ D ⊆ Ici (0 : ℝ), ContinuousOn (schooling_value η w0 r ν gw gh) D :=
    fun D hD x hx => (hd x (hD hx)).continuousAt.continuousWithinAt
  have hinc : StrictMonoOn (schooling_value η w0 r ν gw gh) (Icc 0 Sst) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Sst)
      (hcont _ fun x hx => hx.1) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x hx.1.le).deriv]
    have h1 : η' Sst ≤ η' x := hanti (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hS) hx.2.le
    have h2 : η x < η Sst := hmono (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hS) hx.2
    have hc0 : 0 < c := by linarith
    have : 0 < η' x - c * η x := by nlinarith
    positivity
  have hdec : StrictAntiOn (schooling_value η w0 r ν gw gh) (Ici Sst) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici Sst)
      (hcont _ fun x hx => hS.trans hx) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := hS.trans (le_of_lt hx)
    rw [(hd x hx0).deriv]
    have h1 : η' x ≤ η' Sst := hanti (mem_Ici.mpr hS) (mem_Ici.mpr hx0) (le_of_lt hx)
    have h2 : η Sst < η x := hmono (mem_Ici.mpr hS) (mem_Ici.mpr hx0) hx
    have hc0 : 0 < c := by linarith
    have : η' x - c * η x < 0 := by nlinarith
    have he := Real.exp_pos (-c * x)
    have := mul_neg_of_pos_of_neg he this
    exact mul_neg_of_pos_of_neg hK0 this
  refine ⟨hinc, hdec, fun S hS0 hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hinc ⟨hS0, hlt.le⟩ ⟨hS, le_rfl⟩ hlt
  · exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- The ratio `η'/η` is antitone on `[0, ∞)` when `η > 0` is monotone and `η' ≥ 0` is antitone. -/
theorem schooling_ratio_antitone {η η' : ℝ → ℝ} (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) : AntitoneOn (fun S => η' S / η S) (Ici 0) := by
  intro a ha b hb hab
  simp only
  have h1 := hanti ha hb hab
  have h2 := hmono ha hb hab
  have ha0 := hpos a ha
  have hb0 := hpos b hb
  rw [div_le_div_iff₀ hb0 ha0]
  have := hnn b hb
  nlinarith [hnn a ha]

/-- At most one point satisfies the first-order condition (10.10). -/
theorem equation_10_10_unique {η η' : ℝ → ℝ} {c S1 S2 : ℝ} (hc : 0 < c)
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hmono : StrictMonoOn η (Ici 0))
    (hanti : AntitoneOn η' (Ici 0)) (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (hf1 : η' S1 / η S1 = c)
    (hf2 : η' S2 / η S2 = c) : S1 = S2 := by
  have e1 : η' S1 = c * η S1 := by
    have := hpos S1 h1; field_simp at hf1; linarith
  have e2 : η' S2 = c * η S2 := by
    have := hpos S2 h2; field_simp at hf2; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti (mem_Ici.mpr h1) (mem_Ici.mpr h2) hlt.le
    have := hmono (mem_Ici.mpr h1) (mem_Ici.mpr h2) hlt
    nlinarith
  · have := hanti (mem_Ici.mpr h2) (mem_Ici.mpr h1) hgt.le
    have := hmono (mem_Ici.mpr h2) (mem_Ici.mpr h1) hgt
    nlinarith

/-- Existence of `S*` under a crossing hypothesis (missing in the book): if `η'` is continuous,
`η'(0)/η(0) ≥ r + ν − g_w` and `η'(S̄)/η(S̄) ≤ r + ν − g_w` for some `S̄ ≥ 0`, then (10.10) has a
solution in `[0, S̄]`. -/
theorem equation_10_10_exists {η η' : ℝ → ℝ} {c Sbar : ℝ} (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S)
    (hη' : ContinuousOn η' (Ici 0)) (hpos : ∀ S, 0 ≤ S → 0 < η S) (hSbar : 0 ≤ Sbar)
    (h0 : c ≤ η' 0 / η 0) (h1 : η' Sbar / η Sbar ≤ c) :
    ∃ S ∈ Icc 0 Sbar, η' S / η S = c := by
  have hcont : ContinuousOn (fun S => η' S / η S) (Icc 0 Sbar) := by
    refine (hη'.mono fun x hx => hx.1).div (fun x hx => ?_) fun x hx => (hpos x hx.1).ne'
    exact (hη x hx.1).continuousAt.continuousWithinAt
  obtain ⟨S, hS, hSeq⟩ := intermediate_value_Icc' hSbar hcont ⟨h1, h0⟩
  exact ⟨S, hS, hSeq⟩

/-- The printed existence claim of MS p. 386: under the stated assumptions some `S* ≥ 0`
satisfies (10.10). -/
def equation_10_10_printed : Prop :=
  ∀ (η η' : ℝ → ℝ) (r ν gw gh : ℝ), 0 < ν → 0 ≤ gh → gw + gh < r + ν →
    (∀ S, HasDerivAt η (η' S) S) → Continuous η' → StrictMonoOn η (Ici 0) →
    ConcaveOn ℝ (Ici 0) η → (∀ S, 0 ≤ S → 0 < η S) → ∃ S, 0 ≤ S ∧ η' S / η S = r + ν - gw

/-- The printed existence claim fails: `η(S) = 1 + S/2` with `r = ν = 1/2`, `g_w = g_h = 0` has
`η'/η ≤ 1/2 < 1 = r + ν − g_w` on `[0, ∞)` (the optimum is the corner `S = 0`). -/
theorem equation_10_10_printed_false : ¬ equation_10_10_printed := by
  intro h
  have hd : ∀ S : ℝ, HasDerivAt (fun S : ℝ => 1 + S / 2) (1 / 2) S := fun S => by
    simpa using ((hasDerivAt_id S).div_const 2).const_add 1
  obtain ⟨S, hS, hfoc⟩ := h (fun S => 1 + S / 2) (fun _ => 1 / 2) (1 / 2) (1 / 2) 0 0
    (by norm_num) le_rfl (by norm_num) hd continuous_const
    (fun a _ b _ hab => by simp only; linarith)
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
    (fun S hS => by positivity)
  have : (0 : ℝ) < 1 + S / 2 := by positivity
  field_simp at hfoc
  linarith

/-- Comparative statics of (10.10): if `S₁` solves (10.10) at `c₁ = r₁ + ν₁ − g_{w1}` and `S₂` at
`c₂ > c₁`, then `S₂ < S₁`. -/
theorem schooling_Sstar_anti {η η' : ℝ → ℝ} {c1 c2 S1 S2 : ℝ}
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (hf1 : η' S1 / η S1 = c1)
    (hf2 : η' S2 / η S2 = c2) (hc : c1 < c2) : S2 < S1 := by
  by_contra hle
  push Not at hle
  have := schooling_ratio_antitone hpos hmono hanti hnn (mem_Ici.mpr h1) (mem_Ici.mpr h2) hle
  simp only [hf1, hf2] at this
  linarith

/-- Acemoglu, MS p. 386 (after (10.10)): higher `r` and higher `ν` reduce schooling, higher `g_w`
raises it. Each comparison is between solutions of (10.10). -/
theorem schooling_comparative_statics {η η' : ℝ → ℝ} (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) {S1 S2 r1 r2 ν1 ν2 g1 g2 : ℝ} (h1 : 0 ≤ S1) (h2 : 0 ≤ S2)
    (hf1 : η' S1 / η S1 = r1 + ν1 - g1) (hf2 : η' S2 / η S2 = r2 + ν2 - g2) :
    (ν1 = ν2 → g1 = g2 → r1 < r2 → S2 < S1) ∧ (r1 = r2 → g1 = g2 → ν1 < ν2 → S2 < S1) ∧
      (r1 = r2 → ν1 = ν2 → g1 < g2 → S1 < S2) := by
  refine ⟨fun hν hg hr => ?_, fun hr hg hν => ?_, fun hr hν hg => ?_⟩
  · exact schooling_Sstar_anti hpos hmono hanti hnn h1 h2 hf1 hf2 (by rw [hν, hg]; linarith)
  · exact schooling_Sstar_anti hpos hmono hanti hnn h1 h2 hf1 hf2 (by rw [hr, hg]; linarith)
  · exact schooling_Sstar_anti hpos hmono hanti hnn h2 h1 hf2 hf1 (by rw [hr, hν]; linarith)

/-- Acemoglu, Exercise 10.4 (first part), MS p. 414: individuals facing a higher discount rate
`r` choose less schooling (solutions of (10.10)). The regression question is not formalised. -/
theorem exercise_10_4 {η η' : ℝ → ℝ} (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) {S1 S2 r1 r2 ν gw : ℝ} (h1 : 0 ≤ S1) (h2 : 0 ≤ S2)
    (hf1 : η' S1 / η S1 = r1 + ν - gw) (hf2 : η' S2 / η S2 = r2 + ν - gw) (hr : r1 < r2) :
    S2 < S1 :=
  (schooling_comparative_statics hpos hmono hanti hnn h1 h2 hf1 hf2).1 rfl rfl hr

/-- Acemoglu, (10.11), MS p. 387, corrected: "integrating (10.10)" is valid when the condition
holds at every schooling level, `η'(S)/η(S) = c` on `[0, ∞)`; then `ln η(S) = ln η(0) + cS`. -/
theorem equation_10_11 {η η' : ℝ → ℝ} {c : ℝ} (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S)
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hfoc : ∀ S, 0 ≤ S → η' S / η S = c) {S : ℝ} (hS : 0 ≤ S) :
    Real.log (η S) = Real.log (η 0) + c * S := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => Real.log (η x) - c * x) 0 x := by
    intro x hx
    have := ((hη x hx).log (hpos x hx).ne').sub ((hasDerivAt_id x).const_mul c)
    convert this using 1
    all_goals first | (ext y; simp) | (rw [hfoc x hx]; ring)
  have := constant_of_has_deriv_right_zero (f := fun x => Real.log (η x) - c * x) (a := 0) (b := S)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) S ⟨hS, le_rfl⟩
  simp only [mul_zero, sub_zero] at this
  linarith

/-- The step "integrating both sides of (10.10) with respect to `S`" read as: whenever `S*`
satisfies (10.10), `ln η(S) = ln η(S*) + c(S − S*)` for all `S ≥ 0`. -/
def equation_10_11_printed : Prop :=
  ∀ (η η' : ℝ → ℝ) (c Sst : ℝ), 0 < c → (∀ S, HasDerivAt η (η' S) S) →
    StrictMonoOn η (Ici 0) → ConcaveOn ℝ (Ici 0) η → (∀ S, 0 ≤ S → 0 < η S) → 0 ≤ Sst →
    η' Sst / η Sst = c → ∀ S, 0 ≤ S → Real.log (η S) = Real.log (η Sst) + c * (S - Sst)

/-- The pointwise condition does not integrate: `η(S) = 1 + S`, `c = 1/2`, `S* = 1`, but
`ln η(0) = 0 ≠ ln 2 − 1/2`. -/
theorem equation_10_11_printed_false : ¬ equation_10_11_printed := by
  intro h
  have hd : ∀ S : ℝ, HasDerivAt (fun S : ℝ => 1 + S) 1 S := fun S => by
    simpa using (hasDerivAt_id S).const_add 1
  have := h (fun S => 1 + S) (fun _ => 1) (1 / 2) 1 (by norm_num) hd
    (fun a _ b _ hab => by simp only; linarith)
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
    (fun S hS => show (0 : ℝ) < 1 + S by linarith) zero_le_one (by norm_num) 0 le_rfl
  norm_num at this
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- Acemoglu, (10.12), MS p. 387: with earnings `W(S, t) = w(0) e^{g_w t} e^{g_h(t − S)} η(S)` and
(10.10) holding at every schooling level (`equation_10_11`), log earnings are linear in schooling
`S` (coefficient `r + ν − g_w`) and experience `t − S` (coefficient `g_h`), plus the time trend
`g_w t`. -/
theorem equation_10_12 {η η' : ℝ → ℝ} {w0 r ν gw gh : ℝ} (hw0 : 0 < w0)
    (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S) (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hfoc : ∀ S, 0 ≤ S → η' S / η S = r + ν - gw) {S t : ℝ} (hS : 0 ≤ S) :
    Real.log (w0 * Real.exp (gw * t) * Real.exp (gh * (t - S)) * η S) =
      (Real.log w0 + Real.log (η 0)) + (r + ν - gw) * S + gw * t + gh * (t - S) := by
  rw [Real.log_mul (by positivity) (hpos S hS).ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hw0.ne' (by positivity), Real.log_exp, Real.log_exp,
    equation_10_11 hη hpos hfoc hS]
  ring

end Schooling

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The simplified Ben-Porath model (Acemoglu §10.3)

Acemoglu, *Introduction to Modern Economic Growth*, §10.3, MS pp. 387–391. Notation:
`a = r + ν`, `δ = δ_h`, `x = s h`.

* The assumptions printed after (10.13) are inconsistent: a strictly increasing, strictly
  concave `C¹` function `φ` on `[0, ∞)` cannot have `φ'(x) → 0` as `x → h(0) > 0`
  (`equation_10_13_inada_printed_false`). What the analysis uses is `φ'(h(0)) < r + ν + δ_h`,
  i.e. `x* < h(0)` (the hypothesis `xs < h0` below); instance `benPorath_sqrt_instance`.
* First-order conditions: (10.14) `equation_10_14`, the intermediate costate display
  `benPorath_costate_display`, (10.15) `equation_10_15`.
* (10.16): `x* = φ'^{-1}(r + ν + δ_h)` exists and is unique (`equation_10_16`).
* (10.17): `h* = φ(x*)/δ_h`; `x*` and `h*` are strictly decreasing in `r + ν` and in `δ_h`
  (`equation_10_17`); `x* < h*` (`benPorath_xstar_lt_hstar`, from concavity and `φ(0) ≥ 0`).
* (10.18): `ẋ/x = (r + ν + δ_h − φ'(x))/ε_{φ'}(x)` along any path satisfying (10.14)–(10.15)
  (`equation_10_18`).
* The optimal path (Figure 10.2): `s(t)h(t) = x*` and `h(t) = h* + (h(0) − h*)e^{−δ_h t}`
  (`benPorath_path`), satisfying the first-order conditions with the constant costate
  `μ = 1/φ'(x*)` and the transversality condition, `s(t) ∈ (0, 1)`, `h → h*` monotonically, `s`
  decreasing when `h(0) < h*`, and **catching-up optimal** against every feasible plan
  (`benPorath_optimal`; the Mangasarian inequality `benPorath_mangasarian`, after the change of
  variables `x = sh`, which makes the Hamiltonian concave). Along `s h = x*` the path is the
  unique solution of (10.13) (`benPorath_path_unique`).
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology

section BenPorath

/-- The printed assumptions after (10.13), MS p. 388: `φ` strictly increasing, strictly concave,
continuously differentiable, `φ'(0+) = ∞` and `φ'(x) → 0` as `x → h(0)`, for some `h(0) > 0`. -/
def equation_10_13_inada_printed : Prop :=
  ∃ (φ φ' : ℝ → ℝ) (h0 : ℝ), 0 < h0 ∧ StrictMonoOn φ (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) φ ∧
    (∀ x, 0 < x → HasDerivAt φ (φ' x) x) ∧ ContinuousOn φ' (Ioi 0) ∧
    Tendsto φ' (𝓝[>] 0) atTop ∧ Tendsto φ' (𝓝[≠] h0) (𝓝 0)

/-- The printed assumptions are inconsistent: continuity gives `φ'(h(0)) = 0`, and strict
concavity then makes `φ` strictly smaller to the right of `h(0)`. -/
theorem equation_10_13_inada_printed_false : ¬ equation_10_13_inada_printed := by
  rintro ⟨φ, φ', h0, hh0, hmono, hconc, hd, hcont, -, hlim⟩
  have hc : Tendsto φ' (𝓝[≠] h0) (𝓝 (φ' h0)) :=
    ((hcont.continuousAt (Ioi_mem_nhds hh0)).tendsto).mono_left nhdsWithin_le_nhds
  have h0' : φ' h0 = 0 := tendsto_nhds_unique hc hlim
  have hsl := hconc.slope_lt_of_hasDerivAt (x := h0) (y := h0 + 1) (mem_Ici.mpr hh0.le)
    (mem_Ici.mpr (by linarith)) (by linarith) (hd h0 hh0)
  rw [h0', slope_def_field] at hsl
  have := hmono (mem_Ici.mpr hh0.le) (mem_Ici.mpr (by linarith)) (show h0 < h0 + 1 by linarith)
  have h1 : (h0 + 1 - h0) = 1 := by ring
  rw [h1, div_one] at hsl
  linarith

/-- Acemoglu, (10.14), MS p. 389: `H_s = −h + μ h φ'(sh) = 0` with `h > 0` gives `μ φ'(x) = 1`. -/
theorem equation_10_14 {h μ φx : ℝ} (hh : 0 < h) (hs : -h + μ * h * φx = 0) : μ * φx = 1 := by
  have h1 : h * (μ * φx - 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hh.ne'
  · linarith

/-- Acemoglu, MS p. 389 (display before (10.15)): the costate equation
`(1 − s) + μ(sφ'(x) − δ_h) = (r + ν)μ − μ̇` with `μ ≠ 0` gives
`μ̇/μ = r + ν + δ_h − sφ'(x) − (1 − s)/μ`. -/
theorem benPorath_costate_display {s μ μd φx a δ : ℝ} (hμ : μ ≠ 0)
    (hH : (1 - s) + μ * (s * φx - δ) = a * μ - μd) :
    μd / μ = a + δ - s * φx - (1 - s) / μ := by
  field_simp
  linarith

/-- Acemoglu, (10.15), MS p. 389: with (10.14), `μ̇/μ = r + ν + δ_h − φ'(x)`. -/
theorem equation_10_15 {s μ μd φx a δ : ℝ} (h1014 : μ * φx = 1)
    (hH : (1 - s) + μ * (s * φx - δ) = a * μ - μd) : μd / μ = a + δ - φx := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at h1014
  rw [benPorath_costate_display hμ hH]
  have : 1 / μ = φx := by
    field_simp
    linarith
  rw [div_eq_mul_one_div (1 - s), this]
  ring

/-- Acemoglu, (10.16), MS p. 389: if `φ'` is continuous and strictly decreasing on `(0, ∞)` with
`φ'(0+) = ∞` and `φ'(x̄) < r + ν + δ_h` for some `x̄ > 0`, there is a unique `x* > 0` with
`φ'(x*) = r + ν + δ_h`. -/
theorem equation_10_16 {φ' : ℝ → ℝ} {c : ℝ} (hcont : ContinuousOn φ' (Ioi 0))
    (hanti : StrictAntiOn φ' (Ioi 0)) (h0 : Tendsto φ' (𝓝[>] 0) atTop) {xb : ℝ} (hxb : 0 < xb)
    (hlt : φ' xb < c) : ∃! x, 0 < x ∧ φ' x = c := by
  obtain ⟨e, hce, he⟩ := ((h0.eventually (eventually_gt_atTop c)).and (Ioo_mem_nhdsGT hxb)).exists
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc' he.2.le (hcont.mono fun y hy => he.1.trans_le hy.1)
    ⟨hlt.le, hce.le⟩
  refine ⟨x, ⟨he.1.trans_le hx.1, hxc⟩, fun y hy => ?_⟩
  exact hanti.injOn hy.1 (he.1.trans_le hx.1) (hy.2.trans hxc.symm)

/-- Acemoglu, (10.17), MS p. 389: `h* = φ(x*)/δ_h`, and both `x*` and `h*` are strictly
decreasing in `r + ν` and in `δ_h`: if `a₁ ≤ a₂`, `δ₁ ≤ δ₂` and `a₁ + δ₁ < a₂ + δ₂` (with
`a = r + ν`), then `x*₂ < x*₁` and `h*₂ < h*₁`. -/
theorem equation_10_17 {φ φ' : ℝ → ℝ} (hmono : StrictMonoOn φ (Ioi 0))
    (hanti : StrictAntiOn φ' (Ioi 0)) (hnn : ∀ x, 0 < x → 0 ≤ φ x) {a1 a2 δ1 δ2 x1 x2 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hf1 : φ' x1 = a1 + δ1) (hf2 : φ' x2 = a2 + δ2)
    (hδ1 : 0 < δ1) (hδ : δ1 ≤ δ2) (hlt : a1 + δ1 < a2 + δ2) :
    x2 < x1 ∧ φ x2 / δ2 < φ x1 / δ1 := by
  have hx : x2 < x1 := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · have := hanti hx1 hx2 h
      linarith
    · rw [h] at hf1
      linarith
  refine ⟨hx, ?_⟩
  have h1 := hmono hx2 hx1 hx
  have h2 : φ x2 / δ2 ≤ φ x2 / δ1 := div_le_div_of_nonneg_left (hnn x2 hx2) hδ1 hδ
  have h3 : φ x2 / δ1 < φ x1 / δ1 := div_lt_div_of_pos_right h1 hδ1
  linarith

/-- Acemoglu, §10.3, MS p. 389: `x* < h*`. By concavity, `φ(x*) ≥ φ(0) + φ'(x*)x* ≥ (r+ν+δ_h)x*`,
which exceeds `δ_h x*`. -/
theorem benPorath_xstar_lt_hstar {φ : ℝ → ℝ} {a δ xs : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hφ0 : 0 ≤ φ 0) (hxs : 0 < xs)
    (hd : HasDerivAt φ (a + δ) xs) : xs < φ xs / δ := by
  have h := RamseyCassKoopmans.concave_support hconc (mem_Ici.mpr hxs.le) (mem_Ici.mpr le_rfl) hd
  rw [lt_div_iff₀ hδ]
  nlinarith

/-- Acemoglu, (10.18), MS p. 390: along a path with (10.14) `μ = 1/φ'(x)` and (10.15),
`ẋ/x = (r + ν + δ_h − φ'(x))/ε_{φ'}(x)`, with `ε_{φ'}(x) = −xφ''(x)/φ'(x) > 0`. -/
theorem equation_10_18 {x μ φ' : ℝ → ℝ} {t xd md p2 a δ : ℝ} (hμ : μ = fun τ => (φ' (x τ))⁻¹)
    (hx : HasDerivAt x xd t) (hφ2 : HasDerivAt φ' p2 (x t)) (hmd : HasDerivAt μ md t)
    (h1015 : md / μ t = a + δ - φ' (x t)) (hpos : 0 < φ' (x t)) (hxpos : 0 < x t)
    (hp2 : p2 < 0) :
    0 < -(x t * p2) / φ' (x t) ∧ xd / x t = (a + δ - φ' (x t)) / (-(x t * p2) / φ' (x t)) := by
  have hder : HasDerivAt μ (-(p2 * xd) / φ' (x t) ^ 2) t := by
    rw [hμ]
    exact (hφ2.comp t hx).inv hpos.ne'
  have hmd' := hmd.unique hder
  rw [hmd', hμ] at h1015
  simp only at h1015
  refine ⟨div_pos (by nlinarith) hpos, ?_⟩
  rw [← h1015]
  have hp2' : p2 ≠ 0 := hp2.ne
  field_simp

/-- The steady-state human capital `h* = φ(x*)/δ_h` of (10.17). -/
noncomputable def benPorath_hstar (φ : ℝ → ℝ) (δ xs : ℝ) : ℝ := φ xs / δ

/-- The candidate optimal path: `h(t) = h* + (h(0) − h*)e^{−δ_h t}`, the solution of
`ḣ = φ(x*) − δ_h h`. -/
noncomputable def benPorath_path (φ : ℝ → ℝ) (δ xs h0 t : ℝ) : ℝ :=
  benPorath_hstar φ δ xs + (h0 - benPorath_hstar φ δ xs) * Real.exp (-δ * t)

/-- The candidate schooling path `s(t) = x*/h(t)`. -/
noncomputable def benPorath_s (φ : ℝ → ℝ) (δ xs h0 t : ℝ) : ℝ := xs / benPorath_path φ δ xs h0 t

/-- The objective up to `T`: `∫₀ᵀ e^{−(r+ν)t}(1 − s(t))h(t) dt`. (The printed objective on
MS p. 388 has `exp(−(r + ν))`; the `t` is missing.) -/
noncomputable def benPorath_objective (a : ℝ) (s h : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-a * t) * ((1 - s t) * h t)

/-- Feasible plans: `h(0) = h₀`, (10.13) `ḣ = φ(sh) − δ_h h`, `s ∈ [0, 1]` continuous, `h ≥ 0`. -/
def benPorath_Feasible (φ : ℝ → ℝ) (δ h0 : ℝ) (s h : ℝ → ℝ) : Prop :=
  h 0 = h0 ∧ (∀ t, 0 ≤ t → HasDerivAt h (φ (s t * h t) - δ * h t) t) ∧
    (∀ t, 0 ≤ t → s t ∈ Icc 0 1) ∧ (∀ t, 0 ≤ t → 0 ≤ h t) ∧ ContinuousOn s (Ici 0)

theorem benPorath_path_zero (φ : ℝ → ℝ) (δ xs h0 : ℝ) : benPorath_path φ δ xs h0 0 = h0 := by
  simp [benPorath_path]

theorem benPorath_path_continuous (φ : ℝ → ℝ) (δ xs h0 : ℝ) :
    Continuous (benPorath_path φ δ xs h0) := by
  unfold benPorath_path
  fun_prop

theorem benPorath_path_hasDerivAt {φ : ℝ → ℝ} {δ xs h0 : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (benPorath_path φ δ xs h0) (φ xs - δ * benPorath_path φ δ xs h0 t) t := by
  have he : HasDerivAt (fun t => Real.exp (-δ * t)) (Real.exp (-δ * t) * (-δ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-δ)).exp
  have := (he.const_mul (h0 - benPorath_hstar φ δ xs)).const_add (benPorath_hstar φ δ xs)
  unfold benPorath_path
  convert this using 1
  simp only [benPorath_hstar]
  field_simp
  ring

/-- `x* < h(t)` along the candidate path when `x* < h(0)` and `x* < h*`. -/
theorem benPorath_xs_lt_path {φ : ℝ → ℝ} {δ xs h0 t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hh0 : xs < h0) (hs : xs < benPorath_hstar φ δ xs) : xs < benPorath_path φ δ xs h0 t := by
  have he1 : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-δ * t)
  unfold benPorath_path
  nlinarith

/-- Along `s h = x*` the solution of (10.13) from `h(0)` is the candidate path. -/
theorem benPorath_path_unique {φ : ℝ → ℝ} {δ xs h0 : ℝ} (hδ : δ ≠ 0) {h : ℝ → ℝ}
    (hh0 : h 0 = h0) (hd : ∀ t, 0 ≤ t → HasDerivAt h (φ xs - δ * h t) t) {t : ℝ} (ht : 0 ≤ t) :
    h t = benPorath_path φ δ xs h0 t := by
  set y : ℝ → ℝ := fun t => h t - benPorath_hstar φ δ xs with hy
  have hyd : ∀ t, 0 ≤ t → HasDerivAt y (-δ * y t) t := by
    intro t ht
    convert (hd t ht).sub_const (benPorath_hstar φ δ xs) using 1
    simp only [hy, benPorath_hstar]
    field_simp
    ring
  have := schooling_exp_ode hyd ht
  simp only [hy, hh0, sub_zero] at this
  unfold benPorath_path
  linarith

/-- The Mangasarian inequality for the Ben-Porath problem (after the change of variables
`x = sh`): for every feasible plan and `T ≥ 0`, the candidate's objective up to `T` exceeds the
plan's by at least `−e^{−(r+ν)T}(h(T) − h'(T))/φ'(x*)`. -/
theorem benPorath_mangasarian {φ : ℝ → ℝ} {a δ xs h0 : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hcont : ContinuousOn φ (Ici 0)) (hxs : 0 < xs)
    (hd : HasDerivAt φ (a + δ) xs) (hpath : ∀ t, 0 ≤ t → xs < benPorath_path φ δ xs h0 t)
    {s' h' : ℝ → ℝ} (hf : benPorath_Feasible φ δ h0 s' h') {T : ℝ} (hT : 0 ≤ T) :
    benPorath_objective a s' h' T ≤ benPorath_objective a (benPorath_s φ δ xs h0)
      (benPorath_path φ δ xs h0) T + Real.exp (-a * T) * (a + δ)⁻¹ *
        (benPorath_path φ δ xs h0 T - h' T) := by
  obtain ⟨h0', hh', hs', hnn', hsc'⟩ := hf
  set H := benPorath_path φ δ xs h0 with hH
  have hHpos : ∀ t, 0 ≤ t → 0 < H t := fun t ht => hxs.trans (hpath t ht)
  have had : 0 < a + δ := by linarith
  set B' : ℝ → ℝ := fun τ => Real.exp (-a * τ) * (-a) * (a + δ)⁻¹ * (H τ - h' τ) +
    Real.exp (-a * τ) * (a + δ)⁻¹ * ((φ xs - δ * H τ) - (φ (s' τ * h' τ) - δ * h' τ)) with hB'
  have hBd : ∀ τ ∈ uIcc 0 T, HasDerivAt (fun τ => Real.exp (-a * τ) * (a + δ)⁻¹ * (H τ - h' τ))
      (B' τ) τ := by
    intro τ hτ
    rw [uIcc_of_le hT] at hτ
    have he : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * τ) * (-a)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-a)).exp
    have := (he.mul_const (a + δ)⁻¹).mul
      ((benPorath_path_hasDerivAt (xs := xs) (h0 := h0) (φ := φ) hδ.ne' τ).sub (hh' τ hτ.1))
    convert this using 1
  have hh'c : ContinuousOn h' (Icc 0 T) :=
    fun τ hτ => (hh' τ hτ.1).continuousAt.continuousWithinAt
  have hs'c : ContinuousOn s' (Icc 0 T) := hsc'.mono Icc_subset_Ici_self
  have hφc : ContinuousOn (fun τ => φ (s' τ * h' τ)) (Icc 0 T) :=
    hcont.comp (hs'c.mul hh'c) fun τ hτ =>
      mem_Ici.mpr (mul_nonneg (hs' τ hτ.1).1 (hnn' τ hτ.1))
  have hHc : ContinuousOn H (Icc 0 T) := (benPorath_path_continuous φ δ xs h0).continuousOn
  have hB'c : ContinuousOn B' (Icc 0 T) := by
    simp only [hB']
    exact (((Continuous.continuousOn (by fun_prop)).mul (hHc.sub hh'c))).add
      ((Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_const.sub (continuousOn_const.mul hHc)).sub
          (hφc.sub (continuousOn_const.mul hh'c))))
  have hB'i : IntervalIntegrable B' volume 0 T := hB'c.intervalIntegrable_of_Icc hT
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hBd hB'i
  simp only [hH, benPorath_path_zero, h0', sub_self, mul_zero] at hFTC
  have hsH : ∀ t, 0 ≤ t → benPorath_s φ δ xs h0 t * H t = xs := fun t ht => by
    change xs / H t * H t = xs
    exact div_mul_cancel₀ _ (hHpos t ht).ne'
  have hcandc : ContinuousOn (fun τ => Real.exp (-a * τ) *
      ((1 - benPorath_s φ δ xs h0 τ) * H τ)) (Icc 0 T) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine (continuousOn_const.sub ?_).mul hHc
    exact continuousOn_const.div hHc fun τ hτ => (hHpos τ hτ.1).ne'
  have hcompc : ContinuousOn (fun τ => Real.exp (-a * τ) * ((1 - s' τ) * h' τ)) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul ((continuousOn_const.sub hs'c).mul hh'c)
  have hmono := intervalIntegral.integral_mono_on hT (hcompc.intervalIntegrable_of_Icc hT)
    ((hcandc.intervalIntegrable_of_Icc hT).add hB'i) (fun τ hτ => by
      have hx' : s' τ * h' τ ∈ Ici (0 : ℝ) :=
        mem_Ici.mpr (mul_nonneg (hs' τ hτ.1).1 (hnn' τ hτ.1))
      have htan := RamseyCassKoopmans.concave_support hconc (mem_Ici.mpr hxs.le) hx' hd
      have hsx := hsH τ hτ.1
      have he := Real.exp_pos (-a * τ)
      have hinv : (a + δ)⁻¹ * (a + δ) = 1 := inv_mul_cancel₀ had.ne'
      have hinv0 : 0 < (a + δ)⁻¹ := inv_pos.mpr had
      simp only [hB']
      have key : Real.exp (-a * τ) * ((1 - s' τ) * h' τ) -
          (Real.exp (-a * τ) * ((1 - benPorath_s φ δ xs h0 τ) * H τ) +
          (Real.exp (-a * τ) * (-a) * (a + δ)⁻¹ * (H τ - h' τ) +
          Real.exp (-a * τ) * (a + δ)⁻¹ * ((φ xs - δ * H τ) - (φ (s' τ * h' τ) - δ * h' τ)))) =
          Real.exp (-a * τ) * (a + δ)⁻¹ *
            ((φ (s' τ * h' τ) - φ xs) - (a + δ) * (s' τ * h' τ - xs)) := by
        have e1 : (1 - benPorath_s φ δ xs h0 τ) * H τ = H τ - xs := by
          rw [sub_mul, one_mul, hsx]
        rw [e1]
        linear_combination (Real.exp (-a * τ) * (H τ - h' τ) + Real.exp (-a * τ) *
          (s' τ * h' τ - xs)) * hinv
      have : Real.exp (-a * τ) * (a + δ)⁻¹ *
          ((φ (s' τ * h' τ) - φ xs) - (a + δ) * (s' τ * h' τ - xs)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos he hinv0).le (by linarith)
      linarith)
  rw [intervalIntegral.integral_add (hcandc.intervalIntegrable_of_Icc hT) hB'i, hFTC] at hmono
  simp only [benPorath_objective]
  linarith

/-- Acemoglu, §10.3, MS pp. 389–391 (Figures 10.1–10.2): the optimal Ben-Porath path. Let
`a = r + ν > 0`, `δ = δ_h > 0`, `φ` concave and continuous on `[0, ∞)` with `φ(0) ≥ 0`,
`x* > 0` with `φ'(x*) = r + ν + δ_h` (10.16), and `x* < h(0)` (the usable form of the book's
second Inada condition). Then the plan `s(t) = x*/h(t)`, `h(t) = h* + (h(0) − h*)e^{−δ_h t}`:
is feasible, has `s h = x*` and `s ∈ (0, 1)`; satisfies `H_s = 0` and the costate equation with
the constant costate `μ = 1/φ'(x*)` (`μ̇ = 0`) and the transversality condition; has `h → h*`,
with `h` strictly increasing and `s` strictly decreasing when `h(0) < h*` and `h` strictly
decreasing when `h(0) > h*`; and is catching-up optimal: for every feasible plan and `ε > 0`,
eventually its objective up to `T` is at most the candidate's plus `ε`. -/
theorem benPorath_optimal {φ : ℝ → ℝ} {a δ xs h0 : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hcont : ContinuousOn φ (Ici 0)) (hφ0 : 0 ≤ φ 0)
    (hxs : 0 < xs) (hd : HasDerivAt φ (a + δ) xs) (hxh0 : xs < h0) :
    benPorath_Feasible φ δ h0 (benPorath_s φ δ xs h0) (benPorath_path φ δ xs h0) ∧
    (∀ t, 0 ≤ t → benPorath_s φ δ xs h0 t * benPorath_path φ δ xs h0 t = xs ∧
      0 < benPorath_s φ δ xs h0 t ∧ benPorath_s φ δ xs h0 t < 1) ∧
    (∀ t, 0 ≤ t → -benPorath_path φ δ xs h0 t + (a + δ)⁻¹ * benPorath_path φ δ xs h0 t *
        (a + δ) = 0 ∧
      (1 - benPorath_s φ δ xs h0 t) + (a + δ)⁻¹ * (benPorath_s φ δ xs h0 t * (a + δ) - δ) =
        a * (a + δ)⁻¹ - 0) ∧
    Tendsto (fun t => Real.exp (-a * t) * (a + δ)⁻¹ * benPorath_path φ δ xs h0 t) atTop (𝓝 0) ∧
    Tendsto (benPorath_path φ δ xs h0) atTop (𝓝 (benPorath_hstar φ δ xs)) ∧
    (h0 < benPorath_hstar φ δ xs → StrictMonoOn (benPorath_path φ δ xs h0) (Ici 0) ∧
      StrictAntiOn (benPorath_s φ δ xs h0) (Ici 0)) ∧
    (benPorath_hstar φ δ xs < h0 → StrictAntiOn (benPorath_path φ δ xs h0) (Ici 0)) ∧
    ∀ s' h', benPorath_Feasible φ δ h0 s' h' → ∀ ε > 0, ∀ᶠ T in atTop,
      benPorath_objective a s' h' T ≤
        benPorath_objective a (benPorath_s φ δ xs h0) (benPorath_path φ δ xs h0) T + ε := by
  have hxh := benPorath_xstar_lt_hstar ha hδ hconc hφ0 hxs hd
  have hpath : ∀ t, 0 ≤ t → xs < benPorath_path φ δ xs h0 t :=
    fun t ht => benPorath_xs_lt_path hδ ht hxh0 hxh
  have hHpos : ∀ t, 0 ≤ t → 0 < benPorath_path φ δ xs h0 t := fun t ht => hxs.trans (hpath t ht)
  have hsH : ∀ t, 0 ≤ t → benPorath_s φ δ xs h0 t * benPorath_path φ δ xs h0 t = xs :=
    fun t ht => by
      simp only [benPorath_s]
      field_simp [(hHpos t ht).ne']
  have had : 0 < a + δ := by linarith
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    simpa [Function.comp_def] using this
  have hlim : Tendsto (benPorath_path φ δ xs h0) atTop (𝓝 (benPorath_hstar φ δ xs)) := by
    have := (hexp0.const_mul (h0 - benPorath_hstar φ δ xs)).const_add (benPorath_hstar φ δ xs)
    rw [mul_zero, add_zero] at this
    exact this
  have hexpa : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa [Function.comp_def] using this
  have htvc : Tendsto (fun t => Real.exp (-a * t) * (a + δ)⁻¹ * benPorath_path φ δ xs h0 t)
      atTop (𝓝 0) := by
    simpa using (hexpa.mul_const (a + δ)⁻¹).mul hlim
  have hanti_e : StrictAntiOn (fun t : ℝ => Real.exp (-δ * t)) (Ici 0) := fun x _ y _ hxy =>
    Real.exp_lt_exp.mpr (by nlinarith)
  have hinc : h0 < benPorath_hstar φ δ xs → StrictMonoOn (benPorath_path φ δ xs h0) (Ici 0) :=
    fun hlt x hx y hy hxy => by
      have := hanti_e hx hy hxy
      simp only [benPorath_path]
      nlinarith
  refine ⟨⟨benPorath_path_zero φ δ xs h0, fun t ht => ?_, fun t ht => ?_,
    fun t ht => (hHpos t ht).le, ?_⟩, fun t ht => ⟨hsH t ht, ?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
    htvc, hlim, fun hlt => ⟨hinc hlt, ?_⟩, fun hlt x hx y hy hxy => ?_, ?_⟩
  · rw [hsH t ht]
    exact benPorath_path_hasDerivAt hδ.ne' t
  · simp only [benPorath_s]
    exact ⟨(div_pos hxs (hHpos t ht)).le, (div_le_one (hHpos t ht)).mpr (hpath t ht).le⟩
  · exact continuousOn_const.div (benPorath_path_continuous φ δ xs h0).continuousOn
      fun t ht => (hHpos t ht).ne'
  · exact div_pos hxs (hHpos t ht)
  · exact (div_lt_one (hHpos t ht)).mpr (hpath t ht)
  · field_simp
    ring
  · simp only [benPorath_s]
    field_simp [(hHpos t ht).ne']
    ring
  · intro x hx y hy hxy
    simp only [benPorath_s]
    exact div_lt_div_of_pos_left hxs (hHpos x hx) (hinc hlt hx hy hxy)
  · have := hanti_e hx hy hxy
    simp only [benPorath_path]
    nlinarith
  · intro s' h' hf ε hε
    filter_upwards [htvc.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with T hT hT0
    have hm := benPorath_mangasarian ha hδ hconc hcont hxs hd hpath hf hT0
    have hnn := hf.2.2.2.1 T hT0
    have : Real.exp (-a * T) * (a + δ)⁻¹ * (benPorath_path φ δ xs h0 T - h' T) ≤
        Real.exp (-a * T) * (a + δ)⁻¹ * benPorath_path φ δ xs h0 T :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_pos (Real.exp_pos _) (inv_pos.mpr had)).le
    linarith

/-- Non-vacuity: `φ(x) = 2√x` satisfies the hypotheses of `benPorath_optimal` with
`x* = 1/(r + ν + δ_h)²` (as `φ'(x) = 1/√x`), for any `h(0) > x*`. -/
theorem benPorath_sqrt_instance {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ConcaveOn ℝ (Ici 0) (fun x => 2 * Real.sqrt x) ∧
      ContinuousOn (fun x => 2 * Real.sqrt x) (Ici 0) ∧ 0 ≤ 2 * Real.sqrt 0 ∧
      0 < 1 / (a + δ) ^ 2 ∧ HasDerivAt (fun x => 2 * Real.sqrt x) (a + δ) (1 / (a + δ) ^ 2) := by
  have had : 0 < a + δ := by linarith
  refine ⟨Real.strictConcaveOn_sqrt.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 2),
    (Continuous.continuousOn (by fun_prop)), by simp, by positivity, ?_⟩
  have h := (Real.hasDerivAt_sqrt (x := 1 / (a + δ) ^ 2) (by positivity)).const_mul 2
  convert h using 1
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq had.le, Real.sqrt_one]
  field_simp

end BenPorath

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Neoclassical growth with physical and human capital (Acemoglu §10.4)

Acemoglu, *Introduction to Modern Economic Growth*, §10.4, MS pp. 392–397, and Exercises 10.9,
10.10, 10.11, 10.15.

* **Exercise 10.9**: the current-value Hamiltonian (10.23) is jointly concave in
  `(k, h, i_k, i_h)` (`exercise_10_9`).
* `μ_k = μ_h` and **(10.24)** `f_k − f_h = δ_k − δ_h` from the first-order conditions
  (`equation_10_24`).
* **Exercise 10.10**: with `f_kh > 0`, `f_kk, f_hh ≤ 0` and a range hypothesis (for each `k > 0`
  some `h > 0` satisfies (10.24); the book omits it), (10.24) defines a unique `h = ξ(k)`, strictly
  increasing and strictly differentiable with `ξ' = (f_kh − f_kk)/(f_kh − f_hh) > 0`, by Mathlib's
  implicit function theorem (`exercise_10_10`); `ξ'` is continuous when the second partials are
  (`exercise_10_10_continuous`); instance `exercise_10_10_instance`.
* **Proposition 10.1** and **Exercise 10.11** (`proposition_10_1`): with `W = k + ξ(k)` the model
  reduces to the one-sector model with technology `F̂(W) = f(k, ξ(k)) − δ_h ξ(k) − δ_k k` (the
  reduced technology `physHuman_reduced` adds back `mW` to fit the Cass form; its Cass
  assumptions are a hypothesis, instance `proposition_10_1_instance`). Using Chapter 8's global
  saddle path **without** irreversibility (`Acemoglu.NeoclassicalGrowth.saddle_exists`): the path
  `h = ξ(k)` satisfies the book's two differential equations (the Euler equation in `f_k` and,
  Exercise 10.11, in `f_h`), the **corrected** transversality condition
  `k(t) exp(−∫₀ᵗ (f_k − δ_k)) → 0` (the book omits `δ_k`), converges to the steady state, and is
  catching-up optimal against every feasible two-sector path from `(k(0), h(0))`. It starts at
  `(k(0), h(0))` iff `h(0) = ξ(k(0))`; otherwise the stocks jump at `t = 0` (the book's
  "imbalance" remark). Envelope: `F̂'(W) = f_k − δ_k` (`physHuman_reduced_deriv`).
* **(10.25)**, **Exercise 10.15**: the income ratio under investment distortions,
  `Y(τ)/Y(τ') = ((1 + τ')/(1 + τ))^{(α_k+α_h)/(1−α_k−α_h)}` (`equation_10_25`), from the
  steady-state conditions `f_k = (1 + τ)(ρ + δ_k)`, `f_h = (1 + τ)(ρ + δ_h)`
  (`physHuman_distorted_steady`); the example `8² = 64` (`equation_10_25_example`).
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology RamseyCassKoopmans

section PhysicalHuman

/-- Acemoglu, Exercise 10.9, MS p. 415: the current-value Hamiltonian (10.23)
`u(f(k, h) − i_h − i_k) + μ_h(i_h − δ_h h) + μ_k(i_k − δ_k k)` is jointly concave in
`((k, h), (i_k, i_h))` on the convex set where `(k, h) ∈ K` and consumption is positive, when
`f` is concave on the convex set `K` and `u` is concave and nondecreasing on `(0, ∞)`. -/
theorem exercise_10_9 {f : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {K : Set (ℝ × ℝ)} (hf : ConcaveOn ℝ K f)
    (hu : ConcaveOn ℝ (Ioi 0) u) (humono : MonotoneOn u (Ioi 0)) (μk μh δk δh : ℝ) :
    ConcaveOn ℝ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ∈ K ∧ 0 < f p.1 - p.2.2 - p.2.1}
      (fun p => u (f p.1 - p.2.2 - p.2.1) + μh * (p.2.2 - δh * p.1.2) +
        μk * (p.2.1 - δk * p.1.1)) := by
  have key : ∀ p q : (ℝ × ℝ) × (ℝ × ℝ), p.1 ∈ K → q.1 ∈ K → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → (a • p + b • q).1 ∈ K ∧
        a * (f p.1 - p.2.2 - p.2.1) + b * (f q.1 - q.2.2 - q.2.1) ≤
          f (a • p + b • q).1 - (a • p + b • q).2.2 - (a • p + b • q).2.1 := by
    intro p q hp hq a b ha hb hab
    refine ⟨by simpa using hf.1 hp hq ha hb hab, ?_⟩
    have := hf.2 hp hq ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    nlinarith
  refine ⟨fun p hp q hq a b ha hb hab => ?_, fun p hp q hq a b ha hb hab => ?_⟩
  · obtain ⟨h1, h2⟩ := key p q hp.1 hq.1 a b ha hb hab
    refine ⟨h1, lt_of_lt_of_le ?_ h2⟩
    rcases ha.lt_or_eq with ha' | ha'
    · have := hp.2
      have := hq.2
      positivity
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq.2
  · obtain ⟨_, h2⟩ := key p q hp.1 hq.1 a b ha hb hab
    have hmix : 0 < a * (f p.1 - p.2.2 - p.2.1) + b * (f q.1 - q.2.2 - q.2.1) := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := hp.2
        have := hq.2
        positivity
      · subst ha'
        simp only [zero_add] at hab
        subst hab
        simpa using hq.2
    have hu1 := hu.2 (mem_Ioi.mpr hp.2) (mem_Ioi.mpr hq.2) ha hb hab
    have hu2 := humono (mem_Ioi.mpr hmix) (mem_Ioi.mpr (hmix.trans_le h2)) h2
    simp only [smul_eq_mul] at hu1 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hu2 ⊢
    nlinarith

/-- Acemoglu, (10.24), MS p. 394: the conditions `H_{i_k} = −u'(c) + μ_k = 0`,
`H_{i_h} = −u'(c) + μ_h = 0` (for all `t`) give `μ_k = μ_h`; with the costate equations
`f_k u' − μ_k δ_k = ρμ_k − μ̇_k`, `f_h u' − μ_h δ_h = ρμ_h − μ̇_h` and `u'(c) ≠ 0` they give
`f_k − f_h = δ_k − δ_h`. -/
theorem equation_10_24 {μk μh up : ℝ → ℝ} {t mk mh fk fh ρ δk δh : ℝ}
    (h1 : ∀ τ, -up τ + μk τ = 0) (h2 : ∀ τ, -up τ + μh τ = 0) (hk : HasDerivAt μk mk t)
    (hh : HasDerivAt μh mh t) (h3 : fk * up t - μk t * δk = ρ * μk t - mk)
    (h4 : fh * up t - μh t * δh = ρ * μh t - mh) (hpos : up t ≠ 0) :
    μk = μh ∧ fk - fh = δk - δh := by
  have he : μk = μh := funext fun τ => by linarith [h1 τ, h2 τ]
  have hm : mk = mh := by
    rw [he] at hk
    exact hk.unique hh
  refine ⟨he, ?_⟩
  have e1 : μk t = up t := by linarith [h1 t]
  have e2 : μh t = up t := by linarith [h2 t]
  rw [e1] at h3
  rw [e2] at h4
  have : up t * ((fk - fh) - (δk - δh)) = 0 := by linear_combination h3 - h4 - (hm : mk = mh)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hpos
  · linarith

/-- The derivative of `(k, h) ↦ a k + b h` as a continuous linear map. -/
theorem physHuman_clm_apply (a b : ℝ) (v : ℝ × ℝ) :
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) v =
      a * v.1 + b * v.2 := by
  simp

/-- Acemoglu, Exercise 10.10, MS p. 415. Let `f_k, f_h` have strict derivatives
`(f_kk, f_kh)` and `(f_kh, f_hh)` on the open quadrant, with `f_kh > 0`, `f_kk ≤ 0`, `f_hh ≤ 0`, and
suppose (range hypothesis, missing in the book) that for every `k > 0` some `h > 0` satisfies
(10.24). Then there is `ξ` with `h = ξ(k)` the unique positive solution of (10.24), `ξ` is strictly
increasing, and `ξ` has strict derivative `(f_kh − f_kk)/(f_kh − f_hh) > 0` (implicit function
theorem). -/
theorem exercise_10_10 {fk fh fkk fkh fhh : ℝ × ℝ → ℝ} {δk δh : ℝ}
    (hfk : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → HasStrictFDerivAt fk
      (fkk p • ContinuousLinearMap.fst ℝ ℝ ℝ + fkh p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hfh : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → HasStrictFDerivAt fh
      (fkh p • ContinuousLinearMap.fst ℝ ℝ ℝ + fhh p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hkh : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → 0 < fkh p)
    (hkk : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → fkk p ≤ 0)
    (hhh : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → fhh p ≤ 0)
    (hex : ∀ k, 0 < k → ∃ h, 0 < h ∧ fk (k, h) - fh (k, h) = δk - δh) :
    ∃ ξ : ℝ → ℝ, (∀ k, 0 < k → 0 < ξ k ∧ fk (k, ξ k) - fh (k, ξ k) = δk - δh) ∧
      (∀ k h, 0 < k → 0 < h → fk (k, h) - fh (k, h) = δk - δh → h = ξ k) ∧
      StrictMonoOn ξ (Ioi 0) ∧
      ∀ k, 0 < k → 0 < (fkh (k, ξ k) - fkk (k, ξ k)) / (fkh (k, ξ k) - fhh (k, ξ k)) ∧
        HasStrictDerivAt ξ ((fkh (k, ξ k) - fkk (k, ξ k)) / (fkh (k, ξ k) - fhh (k, ξ k))) k := by
  set G : ℝ × ℝ → ℝ := fun p => fk p - fh p with hG
  have hGd : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → HasStrictFDerivAt G
      ((fkk p - fkh p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fkh p - fhh p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p h1 h2
    convert (hfk p h1 h2).sub (hfh p h1 h2) using 1
    ext <;> simp
  -- monotonicity in each argument
  have hmono_h : ∀ k, 0 < k → StrictMonoOn (fun h => G (k, h)) (Ioi 0) := by
    intro k hk
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun h hh => ?_) fun h hh => ?_
    · have := ((hGd (k, h) hk hh).hasFDerivAt.comp_hasDerivAt h
        ((hasDerivAt_const h k).prodMk (hasDerivAt_id h)))
      exact this.continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hh
      have := ((hGd (k, h) hk hh).hasFDerivAt.comp_hasDerivAt h
        ((hasDerivAt_const h k).prodMk (hasDerivAt_id h)))
      rw [show (fun h => G (k, h)) = G ∘ Prod.mk k from rfl, this.deriv]
      simp only [physHuman_clm_apply, mul_zero, zero_add, mul_one]
      have := hkh (k, h) hk hh
      have := hhh (k, h) hk hh
      linarith
  have hanti_k : ∀ h, 0 < h → StrictAntiOn (fun k => G (k, h)) (Ioi 0) := by
    intro h hh
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun k hk => ?_) fun k hk => ?_
    · have := ((hGd (k, h) hk hh).hasFDerivAt.comp_hasDerivAt k
        ((hasDerivAt_id k).prodMk (hasDerivAt_const k h)))
      exact this.continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hk
      have := ((hGd (k, h) hk hh).hasFDerivAt.comp_hasDerivAt k
        ((hasDerivAt_id k).prodMk (hasDerivAt_const k h)))
      rw [show (fun k => G (k, h)) = G ∘ fun x => (id x, h) from rfl, this.deriv]
      simp only [physHuman_clm_apply, mul_zero, add_zero, mul_one]
      have := hkh (k, h) hk hh
      have := hkk (k, h) hk hh
      linarith
  classical
  set ξ : ℝ → ℝ := fun k => if hk : 0 < k then Classical.choose (hex k hk) else 0 with hξ
  have hξspec : ∀ k, 0 < k → 0 < ξ k ∧ G (k, ξ k) = δk - δh := by
    intro k hk
    simp only [hξ, hk, ↓reduceDIte]
    exact Classical.choose_spec (hex k hk)
  have huniq : ∀ k h, 0 < k → 0 < h → G (k, h) = δk - δh → h = ξ k := by
    intro k h hk hh hGe
    exact (hmono_h k hk).injOn hh (hξspec k hk).1 (hGe.trans (hξspec k hk).2.symm)
  have hξmono : StrictMonoOn ξ (Ioi 0) := by
    intro k1 hk1 k2 hk2 hlt
    by_contra hle
    push Not at hle
    have h1 := hanti_k (ξ k1) (hξspec k1 hk1).1 hk1 hk2 hlt
    have h2 := (hmono_h k2 hk2).monotoneOn (hξspec k2 hk2).1 (hξspec k1 hk1).1 hle
    simp only at h1 h2
    rw [(hξspec k1 hk1).2] at h1
    rw [(hξspec k2 hk2).2] at h2
    linarith
  refine ⟨ξ, hξspec, huniq, hξmono, fun k hk => ?_⟩
  obtain ⟨hξk, hGk⟩ := hξspec k hk
  set a := fkk (k, ξ k) - fkh (k, ξ k) with ha
  set b := fkh (k, ξ k) - fhh (k, ξ k) with hb
  have hb0 : 0 < b := by
    have := hkh (k, ξ k) hk hξk
    have := hhh (k, ξ k) hk hξk
    linarith
  have ha0 : a < 0 := by
    have := hkh (k, ξ k) hk hξk
    have := hkk (k, ξ k) hk hξk
    linarith
  refine ⟨by
    have : fkh (k, ξ k) - fkk (k, ξ k) = -a := by rw [ha]; ring
    rw [this]
    exact div_pos (by linarith) hb0, ?_⟩
  set L := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ with hL
  have hd : HasStrictFDerivAt G L (k, ξ k) := hGd (k, ξ k) hk hξk
  have h1 : (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) ∘L (b⁻¹ • ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [L]; field_simp
  have h2 : (b⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [L]; field_simp
  have hinv : (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse h1 h2
  have hψd := hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hψt := hd.tendsto_implicitFunctionOfProdDomain hinv
  have hψe := hd.eventually_apply_implicitFunctionOfProdDomain hinv
  set ψ := hd.implicitFunctionOfProdDomain hinv with hψ
  have heq : ψ =ᶠ[𝓝 k] ξ := by
    filter_upwards [hψe, hψt.eventually (Ioi_mem_nhds hξk), Ioi_mem_nhds hk] with x hx hxp hx0
    have : G (x, ψ x) = δk - δh := by rw [hx, hGk]
    exact huniq x (ψ x) hx0 hxp this
  have hval : (-(L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
      (L ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 = (fkh (k, ξ k) - fkk (k, ξ k)) / b := by
    rw [ContinuousLinearMap.inverse_eq h1 h2]
    simp [L, ha]
    field_simp
    ring
  have := (hψd.congr_of_eventuallyEq heq).hasStrictDerivAt
  rw [hval] at this
  exact this

/-- Exercise 10.10, "continuously differentiable": if the second partials are continuous on the
open quadrant, the derivative `ξ' = (f_kh − f_kk)/(f_kh − f_hh)` of `exercise_10_10` is continuous
on `(0, ∞)`. -/
theorem exercise_10_10_continuous {fkk fkh fhh : ℝ × ℝ → ℝ} {ξ : ℝ → ℝ}
    (hc : ∀ g ∈ ({fkk, fkh, fhh} : Set (ℝ × ℝ → ℝ)),
      ContinuousOn g {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hden : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → 0 < fkh p - fhh p)
    (hξpos : ∀ k, 0 < k → 0 < ξ k)
    (hξd : ∀ k, 0 < k → HasStrictDerivAt ξ
      ((fkh (k, ξ k) - fkk (k, ξ k)) / (fkh (k, ξ k) - fhh (k, ξ k))) k) :
    ContinuousOn (fun k => (fkh (k, ξ k) - fkk (k, ξ k)) / (fkh (k, ξ k) - fhh (k, ξ k)))
      (Ioi 0) := by
  have hmap : ContinuousOn (fun k => (k, ξ k)) (Ioi 0) :=
    continuousOn_id.prodMk fun k hk => (hξd k hk).hasDerivAt.continuousAt.continuousWithinAt
  have hmt : MapsTo (fun k => (k, ξ k)) (Ioi 0) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    fun k hk => ⟨hk, hξpos k hk⟩
  have c1 := (hc fkh (by simp)).comp hmap hmt
  have c2 := (hc fkk (by simp)).comp hmap hmt
  have c3 := (hc fhh (by simp)).comp hmap hmt
  exact (c1.sub c2).div (c1.sub c3) fun k hk => (hden (k, ξ k) hk (hξpos k hk)).ne'

/-- Non-vacuity of Exercise 10.10: `f(k, h) = kh/2 − (k² + h²)/2` (so `f_k = h/2 − k`,
`f_h = k/2 − h`, `f_kk = f_hh = −1`, `f_kh = 1/2`) with `δ_k = δ_h` satisfies its hypotheses;
here `ξ(k) = k`. -/
theorem exercise_10_10_instance (δ : ℝ) :
    (∀ p : ℝ × ℝ, HasStrictFDerivAt (fun p : ℝ × ℝ => p.2 / 2 - p.1)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p) ∧
    (∀ p : ℝ × ℝ, HasStrictFDerivAt (fun p : ℝ × ℝ => p.1 / 2 - p.2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p) ∧
    ∀ k : ℝ, 0 < k → ∃ h, 0 < h ∧ (h / 2 - k) - (k / 2 - h) = δ - δ := by
  refine ⟨fun p => ?_, fun p => ?_, fun k hk => ⟨k, hk, by ring⟩⟩
  · have := ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt (x := p)
    convert this using 1
    funext q
    simp
    ring
  · have := ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt (x := p)
    convert this using 1
    funext q
    simp
    ring

/-- The supporting-hyperplane inequality for a concave function on a convex set in `ℝ × ℝ`,
differentiable at `p`. -/
theorem physHuman_tangent {φ : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {L : ℝ × ℝ →L[ℝ] ℝ} {p q : ℝ × ℝ}
    (hφ : ConcaveOn ℝ S φ) (hp : p ∈ S) (hq : q ∈ S) (hd : HasFDerivAt φ L p) :
    φ q ≤ φ p + L (q - p) := by
  set ℓ : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap p q with hℓ
  have hψc : ConcaveOn ℝ (Icc 0 1) (φ ∘ ℓ) :=
    (hφ.comp_affineMap ℓ).subset (fun t ht => hφ.1.lineMap_mem hp hq ht) (convex_Icc 0 1)
  have hψd : HasDerivAt (φ ∘ ℓ) (L (q - p)) 0 := by
    have hl : HasDerivAt ℓ (q - p) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
    have hd' : HasFDerivAt φ L (ℓ (0 : ℝ)) := by
      rwa [hℓ, AffineMap.lineMap_apply_zero]
    exact hd'.comp_hasDerivAt (0 : ℝ) hl
  have := concave_support hψc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hψd
  simp only [Function.comp_apply, sub_zero, mul_one] at this
  rw [hℓ, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at this
  linarith

/-- The reduced one-sector technology in total capital `W = k + ξ(k)`:
`F̂(W) + mW = f(κ(W), ξ(κ(W))) − δ_h ξ(κ(W)) − δ_k κ(W) + mW`, with `κ` the inverse of
`k ↦ k + ξ(k)`. The shift by `mW` puts it in the Cass form `Ẇ = f̃(W) − mW − c`. -/
noncomputable def physHuman_reduced (f : ℝ × ℝ → ℝ) (ξ κ : ℝ → ℝ) (δk δh m W : ℝ) : ℝ :=
  f (κ W, ξ (κ W)) - δh * ξ (κ W) - δk * κ W + m * W

/-- The standing hypotheses of §10.4 used for Proposition 10.1: `f` concave on the closed
quadrant with gradient `(f_k, f_h)` on the open quadrant; `ξ > 0` solving (10.24); `κ` the
inverse of `k ↦ k + ξ(k)` on `(0, ∞)`. -/
structure PhysHumanPrimitives (f fk fh : ℝ × ℝ → ℝ) (ξ κ : ℝ → ℝ) (δk δh : ℝ) : Prop where
  conc : ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) f
  grad : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
    HasFDerivAt f (fk p • ContinuousLinearMap.fst ℝ ℝ ℝ + fh p • ContinuousLinearMap.snd ℝ ℝ ℝ) p
  xi_pos : ∀ k, 0 < k → 0 < ξ k
  balance : ∀ k, 0 < k → fk (k, ξ k) - fh (k, ξ k) = δk - δh
  kappa_pos : ∀ W, 0 < W → 0 < κ W
  kappa_inv : ∀ W, 0 < W → κ W + ξ (κ W) = W
  xi_mono : StrictMonoOn ξ (Ioi 0)

/-- Every split `(k, h)` of `W = k + h > 0` gives at most the reduced technology:
`f(k, h) − δ_k k − δ_h h ≤ F̂(W)`. -/
theorem physHuman_dominate {f fk fh : ℝ × ℝ → ℝ} {ξ κ : ℝ → ℝ} {δk δh m : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh) {k h : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hW : 0 < k + h) :
    f (k, h) - δk * k - δh * h ≤ physHuman_reduced f ξ κ δk δh m (k + h) - m * (k + h) := by
  set W := k + h with hWdef
  have hκ := H.kappa_pos W hW
  have hξ := H.xi_pos (κ W) hκ
  have ht := physHuman_tangent H.conc (p := (κ W, ξ (κ W))) (q := (k, h))
    ⟨mem_Ici.mpr hκ.le, mem_Ici.mpr hξ.le⟩ ⟨mem_Ici.mpr hk, mem_Ici.mpr hh⟩
    (H.grad (κ W, ξ (κ W)) hκ hξ)
  simp only [physHuman_clm_apply, Prod.fst_sub, Prod.snd_sub] at ht
  have hb := H.balance (κ W) hκ
  have hi := H.kappa_inv W hW
  simp only [physHuman_reduced]
  have e1 : fh (κ W, ξ (κ W)) * (h - ξ (κ W)) =
      -(fk (κ W, ξ (κ W)) * (k - κ W)) + (δk - δh) * (k - κ W) := by
    have hfh : fh (κ W, ξ (κ W)) = fk (κ W, ξ (κ W)) - (δk - δh) := by linarith
    have hhx : h - ξ (κ W) = -(k - κ W) := by linarith
    rw [hfh, hhx]
    ring
  have e2 : (δk - δh) * (k - κ W) = δk * k - δk * κ W - δh * k + δh * κ W := by ring
  have e3 : δh * ξ (κ W) = δh * k + δh * h - δh * κ W := by
    have : ξ (κ W) = k + h - κ W := by linarith
    rw [this]
    ring
  linarith

/-- The envelope property: `F̂ ≤` its tangent line with slope `f_k − δ_k` at `W > 0`. -/
theorem physHuman_reduced_le {f fk fh : ℝ × ℝ → ℝ} {ξ κ : ℝ → ℝ} {δk δh m : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh) {W W' : ℝ} (hW : 0 < W) (hW' : 0 < W') :
    physHuman_reduced f ξ κ δk δh m W' ≤ physHuman_reduced f ξ κ δk δh m W +
      (fk (κ W, ξ (κ W)) - δk + m) * (W' - W) := by
  have hκ := H.kappa_pos W hW
  have hξ := H.xi_pos (κ W) hκ
  have ht := physHuman_tangent H.conc (p := (κ W, ξ (κ W))) (q := (κ W', ξ (κ W')))
    ⟨mem_Ici.mpr hκ.le, mem_Ici.mpr hξ.le⟩
    ⟨mem_Ici.mpr (H.kappa_pos W' hW').le, mem_Ici.mpr (H.xi_pos _ (H.kappa_pos W' hW')).le⟩
    (H.grad (κ W, ξ (κ W)) hκ hξ)
  simp only [physHuman_clm_apply, Prod.fst_sub, Prod.snd_sub] at ht
  have hb := H.balance (κ W) hκ
  have hi := H.kappa_inv W hW
  have hi' := H.kappa_inv W' hW'
  simp only [physHuman_reduced]
  set A := fk (κ W, ξ (κ W))
  have e : fh (κ W, ξ (κ W)) = A - (δk - δh) := by linarith
  rw [e] at ht
  have e3 : (A - (δk - δh)) * (ξ (κ W') - ξ (κ W)) =
      A * (ξ (κ W') - ξ (κ W)) - (δk - δh) * (ξ (κ W') - ξ (κ W)) := by ring
  have hd : W' - W = (κ W' + ξ (κ W')) - (κ W + ξ (κ W)) := by rw [hi, hi']
  have e4 : A * (κ W' - κ W) + A * (ξ (κ W') - ξ (κ W)) = A * (W' - W) := by
    rw [hd]
    ring
  have e5 : (A - δk + m) * (W' - W) = A * (W' - W) - δk * (κ W' + ξ (κ W') - κ W - ξ (κ W)) +
      m * (κ W' + ξ (κ W') - κ W - ξ (κ W)) := by
    rw [hd]
    ring
  have e8 : m * W' - m * W = m * (κ W' + ξ (κ W') - κ W - ξ (κ W)) := by
    linear_combination m * hi - m * hi'
  have e6 : (δk - δh) * (ξ (κ W') - ξ (κ W)) =
      δk * ξ (κ W') - δk * ξ (κ W) - δh * ξ (κ W') + δh * ξ (κ W) := by ring
  have e7 : δk * (κ W' + ξ (κ W') - κ W - ξ (κ W)) =
      δk * κ W' + δk * ξ (κ W') - δk * κ W - δk * ξ (κ W) := by ring
  linarith

/-- The envelope theorem for the reduction: if `f̃ = F̂ + m·id` is differentiable at `W > 0`,
then `f̃'(W) = f_k(κ(W), ξ(κ(W))) − δ_k + m`, i.e. `F̂'(W) = f_k − δ_k`. -/
theorem physHuman_reduced_deriv {f fk fh : ℝ × ℝ → ℝ} {ξ κ : ℝ → ℝ} {δk δh m : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh) {W : ℝ} (hW : 0 < W)
    (hd : DifferentiableAt ℝ (physHuman_reduced f ξ κ δk δh m) W) :
    deriv (physHuman_reduced f ξ κ δk δh m) W = fk (κ W, ξ (κ W)) - δk + m := by
  set A := fk (κ W, ξ (κ W)) - δk + m
  have hmax : IsLocalMax (fun W' => physHuman_reduced f ξ κ δk δh m W' - A * W') W := by
    filter_upwards [Ioi_mem_nhds hW] with W' hW'
    have := physHuman_reduced_le (m := m) H hW hW'
    simp only [A] at this ⊢
    linarith
  have := hmax.hasDerivAt_eq_zero (hd.hasDerivAt.sub ((hasDerivAt_id W).const_mul A))
  linarith

/-- `κ` is strictly increasing on `(0, ∞)`, maps it onto `(0, ∞)`, and inverts `k ↦ k + ξ(k)`. -/
theorem physHuman_kappa {f fk fh : ℝ × ℝ → ℝ} {ξ κ : ℝ → ℝ} {δk δh : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh) :
    StrictMonoOn κ (Ioi 0) ∧ (∀ k, 0 < k → κ (k + ξ k) = k) ∧ κ '' Ioi 0 = Ioi 0 := by
  have hΦ : StrictMonoOn (fun k => k + ξ k) (Ioi 0) := fun a ha b hb hab => by
    have := H.xi_mono ha hb hab
    simp only
    linarith
  have hleft : ∀ k, 0 < k → κ (k + ξ k) = k := by
    intro k hk
    have hW : 0 < k + ξ k := by linarith [H.xi_pos k hk]
    exact hΦ.injOn (H.kappa_pos _ hW) hk (H.kappa_inv _ hW)
  refine ⟨fun a ha b hb hab => ?_, hleft, ?_⟩
  · by_contra hle
    push Not at hle
    have := hΦ.monotoneOn (H.kappa_pos b hb) (H.kappa_pos a ha) hle
    simp only [H.kappa_inv a ha, H.kappa_inv b hb] at this
    exact absurd hab (not_lt.mpr this)
  · ext k
    refine ⟨fun ⟨W, hW, hk⟩ => hk ▸ H.kappa_pos W hW, fun hk => ?_⟩
    exact ⟨k + ξ k, by have := H.xi_pos k hk; simp only [mem_Ioi] at hk ⊢; linarith,
      hleft k hk⟩

/-- `κ` is differentiable with `κ'(W) = 1/(1 + ξ'(κ(W)))` (inverse function rule). -/
theorem physHuman_kappa_hasDerivAt {f fk fh : ℝ × ℝ → ℝ} {ξ ξ' κ : ℝ → ℝ} {δk δh : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh) (hξd : ∀ k, 0 < k → HasDerivAt ξ (ξ' k) k)
    (hξ' : ∀ k, 0 < k → 0 ≤ ξ' k) {W : ℝ} (hW : 0 < W) :
    HasDerivAt κ (1 + ξ' (κ W))⁻¹ W := by
  obtain ⟨hmono, hleft, himg⟩ := physHuman_kappa H
  have hκ := H.kappa_pos W hW
  have hcont : ContinuousAt κ W := hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hW)
    (by rw [himg]; exact Ioi_mem_nhds hκ)
  refine HasDerivAt.of_local_left_inverse hcont ((hasDerivAt_id _).add (hξd _ hκ))
    (by linarith [hξ' _ hκ]) ?_
  filter_upwards [Ioi_mem_nhds hW] with y hy
  exact H.kappa_inv y hy

/-- Acemoglu, Proposition 10.1 and Exercise 10.11, MS pp. 394–395, 415 (corrected TVC).
Hypotheses: the §10.4 primitives `H` (concave `f`, (10.24) solved by `ξ`, `κ` inverting
`k ↦ k + ξ(k)`), `ξ` differentiable with `ξ' ≥ 0` (Exercise 10.10), and the Cass assumptions for
the reduced technology `f̃ = F̂ + m·id` (`m > 0` any constant, e.g. `δ_k`) with `u'(∞) = 0`.
From `k(0) > 0`, `h(0) ≥ 0` there are paths `W, c, μ` with `W(0) = k(0) + h(0)` solving the
one-sector first-order system for `f̃` such that, with `k = κ(W)` and `h = ξ(k)`:
`k + h = W`, `k > 0`; the Euler equation `ċ = c(f_k(k, ξ(k)) − δ_k − ρ)/ε_u(c)` and its form in
`f_h − δ_h` (Exercise 10.11); `k̇ = (f(k, ξ(k)) − δ_h ξ(k) − δ_k k − c)/(1 + ξ'(k))`; the
transversality conditions `k(t) exp(−∫₀ᵗ (f_k − δ_k)) → 0` and `h(t) exp(−∫₀ᵗ (f_k − δ_k)) → 0`;
convergence to the steady state; `k(0) = k₀ ∧ h(0) = h₀` iff `h₀ = ξ(k₀)`; and catching-up
optimality against every two-sector path `(k', h', c', i_k, i_h)` from `(k₀, h₀)` satisfying
(10.20)–(10.22) with continuous controls, `k' > 0`, `h' ≥ 0`, `c' > 0`. -/
theorem proposition_10_1 {f fk fh : ℝ × ℝ → ℝ} {ξ ξ' κ u : ℝ → ℝ} {δk δh ρ m k0 h0 : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh) (hξd : ∀ k, 0 < k → HasDerivAt ξ (ξ' k) k)
    (hξ' : ∀ k, 0 < k → 0 ≤ ξ' k) (P : CassPrimitives (physHuman_reduced f ξ κ δk δh m) u ρ m)
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0) (hh0 : 0 ≤ h0) :
    ∃ W c μ : ℝ → ℝ, W 0 = k0 + h0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution (physHuman_reduced f ξ κ δk δh m) u ρ m W c μ ∧
      (∀ t, 0 ≤ t → 0 < κ (W t) ∧ κ (W t) + ξ (κ (W t)) = W t) ∧
      (∀ t, 0 < t → HasDerivAt c (c t * ((fk (κ (W t), ξ (κ (W t))) - δk - ρ) /
        Acemoglu.NeoclassicalGrowth.saddle_elasticity u (c t))) t) ∧
      (∀ t, 0 < t → HasDerivAt c (c t * ((fh (κ (W t), ξ (κ (W t))) - δh - ρ) /
        Acemoglu.NeoclassicalGrowth.saddle_elasticity u (c t))) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun s => κ (W s))
        ((f (κ (W t), ξ (κ (W t))) - δh * ξ (κ (W t)) - δk * κ (W t) - c t) /
          (1 + ξ' (κ (W t)))) t) ∧
      Tendsto (fun t => κ (W t) *
        Real.exp (-∫ s in (0 : ℝ)..t, (fk (κ (W s), ξ (κ (W s))) - δk))) atTop (𝓝 0) ∧
      Tendsto (fun t => ξ (κ (W t)) *
        Real.exp (-∫ s in (0 : ℝ)..t, (fk (κ (W s), ξ (κ (W s))) - δk))) atTop (𝓝 0) ∧
      Tendsto W atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (h0 = ξ k0 ↔ κ (W 0) = k0 ∧ ξ (κ (W 0)) = h0) ∧
      ∀ k' h' c' ik ih : ℝ → ℝ, k' 0 = k0 → h' 0 = h0 →
        (∀ t, 0 ≤ t → HasDerivAt k' (ik t - δk * k' t) t) →
        (∀ t, 0 ≤ t → HasDerivAt h' (ih t - δh * h' t) t) →
        (∀ t, 0 ≤ t → c' t + ik t + ih t ≤ f (k' t, h' t)) →
        (∀ t, 0 ≤ t → 0 < k' t ∧ 0 ≤ h' t ∧ 0 < c' t) →
        ContinuousOn c' (Ici 0) → ContinuousOn ik (Ici 0) → ContinuousOn ih (Ici 0) →
        ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
          (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c t)) + ε := by
  set ft := physHuman_reduced f ξ κ δk δh m with hft
  have hW0 : 0 < k0 + h0 := by linarith
  obtain ⟨W, c, μ, h0W, hsol, hWpos, htvc, hlim, hclim, -, -, -, heul, -⟩ :=
    Acemoglu.NeoclassicalGrowth.saddle_exists P hu hW0
  obtain ⟨hcpos, hccont, hWd, hμdef, hμd⟩ := hsol
  have henv : ∀ t, 0 ≤ t → deriv ft (W t) = fk (κ (W t), ξ (κ (W t))) - δk + m :=
    fun t ht => physHuman_reduced_deriv H (hWpos t ht) (P.f_diff _ (hWpos t ht))
  have hopt := Acemoglu.NeoclassicalGrowth.saddle_catchingUp_of_solution P
    ⟨hcpos, hccont, hWd, hμdef, hμd⟩ hWpos htvc
  rw [h0W] at hopt
  -- the costate formula `μ(T) = μ(0) exp(−∫₀ᵀ (f_k − δ_k))`
  have hWc : ContinuousOn W (Ici 0) := fun t ht => (hWd t ht).continuousAt.continuousWithinAt
  set b : ℝ → ℝ := fun t => deriv ft (W (max t 0)) - m with hb
  have hbc : Continuous b := by
    have hm : Continuous fun t : ℝ => W (max t 0) :=
      hWc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    refine (P.f_prime_cont.comp_continuous hm fun t => hWpos _ (le_max_right t 0)).sub
      continuous_const
  have hμb : ∀ t, 0 ≤ t → HasDerivAt μ (-b t * μ t) t := by
    intro t ht
    convert hμd t ht using 1
    simp only [hb, max_eq_left ht]
    ring
  have hμform : ∀ T, 0 ≤ T → μ T = μ 0 *
      Real.exp (-∫ s in (0 : ℝ)..T, (fk (κ (W s), ξ (κ (W s))) - δk)) := by
    intro T hT
    rw [Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun s => -b s) hbc.neg hμb hT,
      intervalIntegral.integral_neg]
    congr 3
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    simp only [hb, max_eq_left hs.1, henv s hs.1]
    ring
  have hμ0 : 0 < μ 0 := by
    rw [hμdef 0 le_rfl]
    simpa using P.U_prime_pos _ (hcpos 0 le_rfl)
  have htvcW : Tendsto (fun t => W t *
      Real.exp (-∫ s in (0 : ℝ)..t, (fk (κ (W s), ξ (κ (W s))) - δk))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T => μ T * W T / μ 0) atTop (𝓝 0) := by
      have : Tendsto (fun T => μ T * W T) atTop (𝓝 0) := by
        refine htvc.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with T hT
        rw [hμdef T hT]
      simpa using this.div_const (μ 0)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [hμform T hT]
    field_simp
  have hsq : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ W t) → Tendsto (fun t => g t *
      Real.exp (-∫ s in (0 : ℝ)..t, (fk (κ (W s), ξ (κ (W s))) - δk))) atTop (𝓝 0) := by
    intro g hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htvcW ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (hg t ht).1 (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_le_mul_of_nonneg_right (hg t ht).2 (Real.exp_pos _).le
  have hkW : ∀ t, 0 ≤ t → 0 < κ (W t) ∧ κ (W t) + ξ (κ (W t)) = W t :=
    fun t ht => ⟨H.kappa_pos _ (hWpos t ht), H.kappa_inv _ (hWpos t ht)⟩
  refine ⟨W, c, μ, h0W, ⟨hcpos, hccont, hWd, hμdef, hμd⟩, hkW, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, hsq (fun t => κ (W t)) fun t ht => ?_,
    hsq (fun t => ξ (κ (W t))) fun t ht => ?_, hlim, hclim, ?_, ?_⟩
  · have hct := hcpos t ht.le
    have hu1 := P.U_prime_pos _ hct
    have hu2 := P.U_second_neg _ hct
    convert heul t ht using 1
    rw [henv t ht.le]
    simp only [Acemoglu.NeoclassicalGrowth.saddle_elasticity]
    field_simp
    ring
  · have hct := hcpos t ht.le
    have hu1 := P.U_prime_pos _ hct
    have hu2 := P.U_second_neg _ hct
    convert heul t ht using 1
    rw [henv t ht.le]
    have := H.balance _ (hkW t ht.le).1
    have e : fh (κ (W t), ξ (κ (W t))) - δh = fk (κ (W t), ξ (κ (W t))) - δk := by linarith
    rw [e]
    simp only [Acemoglu.NeoclassicalGrowth.saddle_elasticity]
    field_simp
    ring
  · have hκd := physHuman_kappa_hasDerivAt H hξd hξ' (hWpos t ht)
    refine (hκd.comp t (hWd t ht)).congr_deriv ?_
    have hi := H.kappa_inv _ (hWpos t ht)
    have hpos : 0 < 1 + ξ' (κ (W t)) := by linarith [hξ' _ (hkW t ht).1]
    have e : ft (W t) = f (κ (W t), ξ (κ (W t))) - δh * ξ (κ (W t)) - δk * κ (W t) +
      m * W t := rfl
    rw [e]
    field_simp
    ring
  · have := H.xi_pos _ (hkW t ht).1
    exact ⟨(hkW t ht).1.le, show κ (W t) ≤ W t by linarith [(hkW t ht).2]⟩
  · have := H.xi_pos _ (hkW t ht).1
    exact ⟨this.le, show ξ (κ (W t)) ≤ W t by linarith [(hkW t ht).2, (hkW t ht).1]⟩
  · rw [h0W]
    obtain ⟨-, hleft, -⟩ := physHuman_kappa H
    constructor
    · intro he
      rw [he, hleft k0 hk0]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact h2.symm
  · intro k' h' c' ik ih hk'0 hh'0 hk'd hh'd hres hpos hc'c hikc hihc ε hε
    set W' : ℝ → ℝ := fun t => k' t + h' t with hW'
    have hW'pos : ∀ t, 0 ≤ t → 0 < W' t := fun t ht => by
      simp only [hW']; linarith [(hpos t ht).1, (hpos t ht).2.1]
    set c'' : ℝ → ℝ := fun t => ft (W' t) - m * W' t -
      (ik t + ih t - δk * k' t - δh * h' t) with hc''
    have hc''ge : ∀ t, 0 ≤ t → c' t ≤ c'' t := by
      intro t ht
      have := physHuman_dominate (m := m) H (hpos t ht).1.le (hpos t ht).2.1 (hW'pos t ht)
      simp only [hc'', hW', hft]
      linarith [hres t ht]
    have hW'd : ∀ t, 0 ≤ t → HasDerivAt W' (ft (W' t) - m * W' t - c'' t) t := by
      intro t ht
      convert (hk'd t ht).add (hh'd t ht) using 1
      simp only [hc'']
      ring
    have hk'c : ContinuousOn k' (Ici 0) := fun t ht => (hk'd t ht).continuousAt.continuousWithinAt
    have hh'c : ContinuousOn h' (Ici 0) := fun t ht => (hh'd t ht).continuousAt.continuousWithinAt
    have hW'c : ContinuousOn W' (Ici 0) := hk'c.add hh'c
    have hftc : ContinuousOn ft (Ioi 0) := fun W hW =>
      (P.f_diff W hW).continuousAt.continuousWithinAt
    have hc''c : ContinuousOn c'' (Ici 0) := by
      refine ((hftc.comp hW'c fun t ht => hW'pos t ht).sub (continuousOn_const.mul hW'c)).sub
        (((hikc.add hihc).sub (continuousOn_const.mul hk'c)).sub (continuousOn_const.mul hh'c))
    have hmain := hopt W' c'' (fun t ht => (hW'pos t ht).le)
      (fun t ht => (hpos t ht).2.2.trans_le (hc''ge t ht)) hc''c hW'd (by simp [hW', hk'0, hh'0])
      ε hε
    filter_upwards [hmain, eventually_ge_atTop 0] with T hT hT0
    refine le_trans (intervalIntegral.integral_mono_on hT0 ?_ ?_ fun t ht => ?_) hT
    · refine ContinuousOn.intervalIntegrable_of_Icc hT0 ?_
      exact (Continuous.continuousOn (by fun_prop)).mul (P.U_cont.comp (hc'c.mono
        Icc_subset_Ici_self) fun t ht => (hpos t ht.1).2.2)
    · refine ContinuousOn.intervalIntegrable_of_Icc hT0 ?_
      exact (Continuous.continuousOn (by fun_prop)).mul (P.U_cont.comp (hc''c.mono
        Icc_subset_Ici_self) fun t ht => (hpos t ht.1).2.2.trans_le (hc''ge t ht.1))
    · have hle := (Acemoglu.NeoclassicalGrowth.saddle_U_strictMono P).monotoneOn
        (hpos t ht.1).2.2 ((hpos t ht.1).2.2.trans_le (hc''ge t ht.1)) (hc''ge t ht.1)
      exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Non-vacuity of Proposition 10.1: `f(k, h) = (√k + √h)/√2`, `δ_k = δ_h = δ > 0`, `ξ(k) = k`,
`κ(W) = W/2`, `m = δ`, CRRA utility with `θ > 0`, `θ ≠ 1`, `ρ > 0`. The reduced technology is
`f̃(W) = √W`. -/
theorem proposition_10_1_instance {δ ρ θ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hθ1 : θ ≠ 1) :
    PhysHumanPrimitives (fun p => (Real.sqrt p.1 + Real.sqrt p.2) / Real.sqrt 2)
      (fun p => 1 / (2 * Real.sqrt p.1) / Real.sqrt 2)
      (fun p => 1 / (2 * Real.sqrt p.2) / Real.sqrt 2) id (fun W => W / 2) δ δ ∧
    (∀ k, 0 < k → HasDerivAt (id : ℝ → ℝ) 1 k) ∧
    CassPrimitives (physHuman_reduced (fun p => (Real.sqrt p.1 + Real.sqrt p.2) / Real.sqrt 2)
      id (fun W => W / 2) δ δ δ) (AKMM.ContinuousTime.crraUtility θ) ρ δ ∧
    Tendsto (deriv (AKMM.ContinuousTime.crraUtility θ)) atTop (𝓝 0) := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hred : physHuman_reduced (fun p => (Real.sqrt p.1 + Real.sqrt p.2) / Real.sqrt 2)
      id (fun W => W / 2) δ δ δ = fun W => W ^ (1 / 2 : ℝ) := by
    funext W
    simp only [physHuman_reduced, id]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' W (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2]
    ring
  refine ⟨⟨?_, fun p h1 h2 => ?_, fun k hk => hk, fun k _ => by simp,
    fun W hW => show (0 : ℝ) < W / 2 by linarith, fun W _ => show W / 2 + W / 2 = W by ring,
    fun a _ b _ hab => hab⟩, fun k _ => hasDerivAt_id k, ?_,
    Acemoglu.NeoclassicalGrowth.saddle_crra_uprime_tendsto hθ hθ1⟩
  · have h1 : ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p : ℝ × ℝ => Real.sqrt p.1) := by
      have := Real.strictConcaveOn_sqrt.concaveOn.comp_linearMap
        (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ)
      exact this.subset (fun p hp => hp.1) ((convex_Ici 0).prod (convex_Ici 0))
    have h2 : ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p : ℝ × ℝ => Real.sqrt p.2) := by
      have := Real.strictConcaveOn_sqrt.concaveOn.comp_linearMap
        (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ)
      exact this.subset (fun p hp => hp.2) ((convex_Ici 0).prod (convex_Ici 0))
    have := (h1.add h2).smul (inv_pos.mpr hs2).le
    refine this.congr fun p _ => ?_
    simp only [Pi.add_apply, smul_eq_mul]
    field_simp
  · have d1 : HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt p.1)
        ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_sqrt h1.ne').comp_hasFDerivAt p (hasFDerivAt_fst (p := p))
    have d2 : HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt p.2)
        ((1 / (2 * Real.sqrt p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_sqrt h2.ne').comp_hasFDerivAt p (hasFDerivAt_snd (p := p))
    have := (d1.add d2).const_smul (Real.sqrt 2)⁻¹
    convert this using 1
    · funext q
      change _ = (Real.sqrt 2)⁻¹ * (Real.sqrt q.1 + Real.sqrt q.2)
      field_simp
    · ext <;> simp <;> field_simp
  · rw [hred]
    exact AKMM.ContinuousTime.ramseySaddle_primitives (by norm_num) (by norm_num) hθ hθ1 hρ hδ

/-- Acemoglu, §10.4, MS pp. 395–396 (analysis parallel to §8.9): with the distorted resource
constraint `c + (1 + τ)(i_k + i_h) ≤ f`, the conditions `(1 + τ)u'(c) = μ_k = μ_h` and the
steady-state costate equations `f_k u' − μδ_k = ρμ`, `f_h u' − μδ_h = ρμ` (`μ̇ = 0`) give
`f_k = (1 + τ)(ρ + δ_k)` and `f_h = (1 + τ)(ρ + δ_h)`. -/
theorem physHuman_distorted_steady {up μ fk fh τ ρ δk δh : ℝ} (hup : 0 < up)
    (hμ : (1 + τ) * up = μ) (hk : fk * up - μ * δk = ρ * μ) (hh : fh * up - μ * δh = ρ * μ) :
    fk = (1 + τ) * (ρ + δk) ∧ fh = (1 + τ) * (ρ + δh) := by
  subst hμ
  constructor
  · have : up * (fk - (1 + τ) * (ρ + δk)) = 0 := by linear_combination hk
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · have : up * (fh - (1 + τ) * (ρ + δh)) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith

/-- Acemoglu, (10.25) and Exercise 10.15, MS pp. 396, 415: with `y = k^{α_k} h^{α_h}`
(`α_k, α_h > 0`, `α_k + α_h < 1`) and the steady-state conditions
`α_k y/k = (1 + τ)(ρ + δ_k)`, `α_h y/h = (1 + τ)(ρ + δ_h)` in two economies with distortions
`τ, τ' > −1`, `y(τ)/y(τ') = ((1 + τ')/(1 + τ))^{(α_k+α_h)/(1−α_k−α_h)}`. -/
theorem equation_10_25 {αk αh ρ δk δh τ τ' y k h y' k' h' : ℝ} (hαk : 0 < αk) (hαh : 0 < αh)
    (hα : αk + αh < 1) (hρk : 0 < ρ + δk) (hρh : 0 < ρ + δh) (hτ : -1 < τ) (hτ' : -1 < τ')
    (hk : 0 < k) (hh : 0 < h) (hk' : 0 < k') (hh' : 0 < h')
    (hy : y = k ^ αk * h ^ αh) (hy' : y' = k' ^ αk * h' ^ αh)
    (hfk : αk * y / k = (1 + τ) * (ρ + δk)) (hfh : αh * y / h = (1 + τ) * (ρ + δh))
    (hfk' : αk * y' / k' = (1 + τ') * (ρ + δk)) (hfh' : αh * y' / h' = (1 + τ') * (ρ + δh)) :
    y / y' = ((1 + τ') / (1 + τ)) ^ ((αk + αh) / (1 - αk - αh)) := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy0' : 0 < y' := by rw [hy']; positivity
  have h1 : 0 < 1 + τ := by linarith
  have h1' : 0 < 1 + τ' := by linarith
  -- logs of the steady-state conditions
  have lk : Real.log αk + Real.log y - Real.log k = Real.log (1 + τ) + Real.log (ρ + δk) := by
    rw [← Real.log_mul hαk.ne' hy0.ne', ← Real.log_div (by positivity) hk.ne', hfk,
      Real.log_mul h1.ne' hρk.ne']
  have lh : Real.log αh + Real.log y - Real.log h = Real.log (1 + τ) + Real.log (ρ + δh) := by
    rw [← Real.log_mul hαh.ne' hy0.ne', ← Real.log_div (by positivity) hh.ne', hfh,
      Real.log_mul h1.ne' hρh.ne']
  have lk' : Real.log αk + Real.log y' - Real.log k' =
      Real.log (1 + τ') + Real.log (ρ + δk) := by
    rw [← Real.log_mul hαk.ne' hy0'.ne', ← Real.log_div (by positivity) hk'.ne', hfk',
      Real.log_mul h1'.ne' hρk.ne']
  have lh' : Real.log αh + Real.log y' - Real.log h' =
      Real.log (1 + τ') + Real.log (ρ + δh) := by
    rw [← Real.log_mul hαh.ne' hy0'.ne', ← Real.log_div (by positivity) hh'.ne', hfh',
      Real.log_mul h1'.ne' hρh.ne']
  have ly : Real.log y = αk * Real.log k + αh * Real.log h := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_rpow hk, Real.log_rpow hh]
  have ly' : Real.log y' = αk * Real.log k' + αh * Real.log h' := by
    rw [hy', Real.log_mul (by positivity) (by positivity), Real.log_rpow hk', Real.log_rpow hh']
  have hden : 0 < 1 - αk - αh := by linarith
  have key : Real.log y - Real.log y' =
      (αk + αh) / (1 - αk - αh) * (Real.log (1 + τ') - Real.log (1 + τ)) := by
    field_simp
    nlinarith [lk, lh, lk', lh', ly, ly']
  rw [Real.rpow_def_of_pos (div_pos h1' h1), Real.log_div h1'.ne' h1.ne', mul_comm, ← key,
    Real.exp_sub, Real.exp_log hy0, Real.exp_log hy0']

/-- Acemoglu, MS p. 396: with `α_k = α_h = 1/3` the exponent in (10.25) is `2`, so an eightfold
distortion ratio gives an income ratio of `8² = 64`. -/
theorem equation_10_25_example :
    (8 : ℝ) ^ ((1 / 3 + 1 / 3 : ℝ) / (1 - 1 / 3 - 1 / 3)) = 64 := by
  rw [show ((1 / 3 + 1 / 3 : ℝ) / (1 - 1 / 3 - 1 / 3)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

end PhysicalHuman

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercises 10.12–10.14 (Acemoglu §10.4)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 10.12–10.14, MS pp. 415–416.
(Exercise 10.15 is `equation_10_25` in `AcemogluHumanCapital.PhysicalHuman`.)

* **Exercise 10.12** (competitive equilibrium):
  * firm side: with prices `R_k = f_k`, `R_h = f_h`, `w = f − k f_k − h f_h` at the planner's
    allocation, per-worker profit `f(k', h') − R_k k' − R_h h' − w` is at most `0` for every
    `(k', h')` and `0` at the allocation (`physHumanEx_firm`);
  * no-arbitrage `R_k − δ_k = R_h − δ_h` with the firm conditions gives (10.24)
    (`physHumanEx_noArbitrage`), and the household budget `ȧ = r a + w − c` with `a = k + h`
    is then the resource constraint (`physHumanEx_budget_eq_resource`);
  * decentralisation (`exercise_10_12`): the planner's path of Proposition 10.1 with these
    prices and `r = f_k − δ_k` is household-optimal (Chapter 8's `household_sufficiency`) and
    satisfies the firm and no-arbitrage conditions, so the competitive equilibrium coincides
    with the optimum.
* **Exercise 10.13** (labour-augmenting progress `A = e^{gt}`): detrended laws of motion
  (`physHumanEx_detrend`), detrended CRRA Euler equation (`physHumanEx_detrend_euler`), the
  steady-state conditions `f_k = ρ + δ_k + θg`, `f_h = ρ + δ_h + θg` (`exercise_10_13_steady`)
  and growth of every aggregate stock at rate `g` on a balanced growth path
  (`exercise_10_13_bgp`; this answers part (4): human capital grows at rate `g`).
* **Exercise 10.14** (irreversible investment), the parts that need no maximum principle:
  with `i_k, i_h ≥ 0` the stocks fall at most at the depreciation rates
  (`exercise_10_14_lower_bound`), so an initial imbalance cannot be removed at once
  (`exercise_10_14_persistence`); and maximising the Hamiltonian over `i_k, i_h ≥ 0` with given
  total investment puts everything in the stock with the higher shadow price
  (`exercise_10_14_corner`).
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology RamseyCassKoopmans

section PhysicalHumanExercises

/-- Exercise 10.12 (firm side): with `R_k = f_k(p)`, `R_h = f_h(p)` and
`w = f(p) − k f_k(p) − h f_h(p)` at an interior point `p = (k, h)` of a concave `f`, profit
`f(k', h') − R_k k' − R_h h' − w` is nonpositive on the quadrant and zero at `p`. -/
theorem physHumanEx_firm {f fk fh : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) f) (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hd : HasFDerivAt f (fk p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fh p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    (∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → f q - fk p * q.1 - fh p * q.2 -
      (f p - p.1 * fk p - p.2 * fh p) ≤ 0) ∧
      f p - fk p * p.1 - fh p * p.2 - (f p - p.1 * fk p - p.2 * fh p) = 0 := by
  refine ⟨fun q hq1 hq2 => ?_, by ring⟩
  have := physHuman_tangent hf (p := p) (q := q) ⟨mem_Ici.mpr hp1.le, mem_Ici.mpr hp2.le⟩
    ⟨mem_Ici.mpr hq1, mem_Ici.mpr hq2⟩ hd
  simp only [physHuman_clm_apply, Prod.fst_sub, Prod.snd_sub] at this
  linarith

/-- Exercise 10.12: if households hold both assets, their net returns are equal,
`R_k − δ_k = R_h − δ_h`; with the firm conditions `R_k = f_k`, `R_h = f_h` this is (10.24). -/
theorem physHumanEx_noArbitrage {Rk Rh fk fh δk δh : ℝ} (hk : Rk = fk) (hh : Rh = fh)
    (harb : Rk - δk = Rh - δh) : fk - fh = δk - δh := by
  subst hk hh
  linarith

/-- Exercise 10.12: with `a = k + h`, `r = f_k − δ_k`, `w = f − k f_k − h f_h` and (10.24), the
household budget `r a + w − c` equals the resource constraint `f − δ_k k − δ_h h − c`. -/
theorem physHumanEx_budget_eq_resource {fv fk fh k h c δk δh : ℝ}
    (hbal : fk - fh = δk - δh) :
    (fk - δk) * (k + h) + (fv - k * fk - h * fh) - c = fv - δk * k - δh * h - c := by
  have : fh = fk - (δk - δh) := by linarith
  rw [this]
  ring

/-- Acemoglu, Exercise 10.12, MS p. 415 (decentralisation). Under the hypotheses of
Proposition 10.1 (without `ξ'`), from `k(0) > 0`, `h(0) ≥ 0` there is a path `W = k + h`,
`k = κ(W)`, `h = ξ(k)`, `c`, solving the planner's first-order system (and so optimal by
`proposition_10_1`), such that with the prices `R_k = f_k`, `R_h = f_h`,
`w = f − k f_k − h f_h` and the household interest rate `r = f_k − δ_k` (extended to `t < 0` by
its value at `0`): `(W, c)` is optimal for the household of Chapter 8 (Definition 8.2 with
`n = 0`, assets `a = W`) and satisfies the strict no-Ponzi condition; firms maximise profit at
each date; and the two assets earn the same net return (no arbitrage). -/
theorem exercise_10_12 {f fk fh : ℝ × ℝ → ℝ} {ξ κ u : ℝ → ℝ} {δk δh ρ m k0 h0 : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh)
    (P : CassPrimitives (physHuman_reduced f ξ κ δk δh m) u ρ m)
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0) (hh0 : 0 ≤ h0) :
    ∃ W c μ : ℝ → ℝ, W 0 = k0 + h0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution (physHuman_reduced f ξ κ δk δh m) u ρ m W c μ ∧
      (∀ t, 0 ≤ t → 0 < W t) ∧
      Acemoglu.NeoclassicalGrowth.HouseholdOptimal ρ 0 u
        (fun t => fk (κ (W (max t 0)), ξ (κ (W (max t 0)))) - δk)
        (fun t => f (κ (W t), ξ (κ (W t))) - κ (W t) * fk (κ (W t), ξ (κ (W t))) -
          ξ (κ (W t)) * fh (κ (W t), ξ (κ (W t)))) (k0 + h0) W c ∧
      (∀ t, 0 ≤ t → ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
        f q - fk (κ (W t), ξ (κ (W t))) * q.1 - fh (κ (W t), ξ (κ (W t))) * q.2 -
          (f (κ (W t), ξ (κ (W t))) - κ (W t) * fk (κ (W t), ξ (κ (W t))) -
            ξ (κ (W t)) * fh (κ (W t), ξ (κ (W t)))) ≤ 0) ∧
      ∀ t, 0 ≤ t → fk (κ (W t), ξ (κ (W t))) - δk = fh (κ (W t), ξ (κ (W t))) - δh := by
  set ft := physHuman_reduced f ξ κ δk δh m with hft
  have hW0 : 0 < k0 + h0 := by linarith
  obtain ⟨W, c, μ, h0W, hsol, hWpos, htvc, -, -, -, -, -, -, -⟩ :=
    Acemoglu.NeoclassicalGrowth.saddle_exists P hu hW0
  obtain ⟨hcpos, hccont, hWd, hμdef, hμd⟩ := hsol
  have henv : ∀ t, 0 ≤ t → deriv ft (W t) = fk (κ (W t), ξ (κ (W t))) - δk + m :=
    fun t ht => physHuman_reduced_deriv H (hWpos t ht) (P.f_diff _ (hWpos t ht))
  have hWc : ContinuousOn W (Ici 0) := fun t ht => (hWd t ht).continuousAt.continuousWithinAt
  set r : ℝ → ℝ := fun t => fk (κ (W (max t 0)), ξ (κ (W (max t 0)))) - δk with hr
  have hr' : r = fun t => deriv ft (W (max t 0)) - m := by
    funext t
    simp only [hr, henv _ (le_max_right t 0)]
    ring
  have hrc : Continuous r := by
    rw [hr']
    have hm : Continuous fun t : ℝ => W (max t 0) :=
      hWc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    exact (P.f_prime_cont.comp_continuous hm fun t => hWpos _ (le_max_right t 0)).sub
      continuous_const
  have hkW : ∀ t, 0 ≤ t → 0 < κ (W t) ∧ κ (W t) + ξ (κ (W t)) = W t :=
    fun t ht => ⟨H.kappa_pos _ (hWpos t ht), H.kappa_inv _ (hWpos t ht)⟩
  have hbal : ∀ t, 0 ≤ t → fk (κ (W t), ξ (κ (W t))) - fh (κ (W t), ξ (κ (W t))) = δk - δh :=
    fun t ht => H.balance _ (hkW t ht).1
  -- the household's current-value costate `q = u'(c) = e^{ρt} μ`
  set q : ℝ → ℝ := fun t => Real.exp (ρ * t) * μ t with hq
  have hqd : ∀ t, 0 ≤ t → HasDerivAt q (-(r t - ρ) * q t) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (ρ * s)) (Real.exp (ρ * t) * ρ) t := by
      simpa using ((hasDerivAt_id t).const_mul ρ).exp
    refine (hE.mul (hμd t ht)).congr_deriv ?_
    simp only [hq, hr, max_eq_left ht]
    rw [henv t ht]
    ring
  have hq813 : ∀ t, 0 ≤ t → q t = deriv u (c t) := by
    intro t ht
    simp only [hq, hμdef t ht, ← mul_assoc, ← Real.exp_add]
    simp
  have hqtvc : Tendsto (fun t => Real.exp (-(ρ - 0) * t) * q t * W t) atTop (𝓝 0) := by
    refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hq813 t ht]
    ring_nf
  have hbud : ∀ t, 0 ≤ t → HasDerivAt W ((r t - 0) * W t +
      (f (κ (W t), ξ (κ (W t))) - κ (W t) * fk (κ (W t), ξ (κ (W t))) -
        ξ (κ (W t)) * fh (κ (W t), ξ (κ (W t)))) - c t) t := by
    intro t ht
    refine (hWd t ht).congr_deriv ?_
    have hWt : W t = κ (W t) + ξ (κ (W t)) := (hkW t ht).2.symm
    have e : ft (W t) = f (κ (W t), ξ (κ (W t))) - δh * ξ (κ (W t)) - δk * κ (W t) +
      m * W t := rfl
    simp only [hr, max_eq_left ht, sub_zero]
    rw [e]
    linear_combination (δk - fk (κ (W t), ξ (κ (W t)))) * hWt - ξ (κ (W t)) * hbal t ht
  have hhh := Acemoglu.NeoclassicalGrowth.household_sufficiency (n := 0) hrc P.U_conc.concaveOn
    (fun y hy => (P.U_diff y hy).hasDerivAt) P.U_prime_pos h0W hcpos hccont hbud hq813 hqd hqtvc
  refine ⟨W, c, μ, h0W, ⟨hcpos, hccont, hWd, hμdef, hμd⟩, hWpos, hhh.2, fun t ht => ?_,
    fun t ht => by linarith [hbal t ht]⟩
  have hξ := H.xi_pos _ (hkW t ht).1
  exact (physHumanEx_firm H.conc (hkW t ht).1 hξ (H.grad _ (hkW t ht).1 hξ)).1

/-- Exercise 10.13: detrending. If `K̇ = I − δK` and `A(t) = e^{gt}`, then `k̂ = K/A` satisfies
`k̂̇ = I/A − (δ + g) k̂`. -/
theorem physHumanEx_detrend {K I : ℝ → ℝ} {δ g t : ℝ} (hK : HasDerivAt K (I t - δ * K t) t) :
    HasDerivAt (fun s => K s / Real.exp (g * s))
      (I t / Real.exp (g * t) - (δ + g) * (K t / Real.exp (g * t))) t := by
  have hE : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).exp
  refine (hK.div hE (Real.exp_pos _).ne').congr_deriv ?_
  have := Real.exp_pos (g * t)
  field_simp
  ring

/-- Exercise 10.13: with CRRA utility (`ε_u = θ`) the Euler equation `ċ = c(r − ρ)/θ` becomes, for
`ĉ = c e^{−gt}`, `ĉ̇ = ĉ (r − ρ − θg)/θ`. -/
theorem physHumanEx_detrend_euler {c : ℝ → ℝ} {r ρ θ g t : ℝ} (hθ : θ ≠ 0)
    (hc : HasDerivAt c (c t * ((r - ρ) / θ)) t) :
    HasDerivAt (fun s => c s * Real.exp (-g * s))
      (c t * Real.exp (-g * t) * ((r - ρ - θ * g) / θ)) t := by
  have hE : HasDerivAt (fun s => Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-g)).exp
  refine (hc.mul hE).congr_deriv ?_
  field_simp
  ring

/-- Acemoglu, Exercise 10.13 (3), MS p. 415: at a steady state of the detrended economy
(`ĉ̇ = 0` with `ĉ > 0`, so `r = f_k − δ_k = ρ + θg`) with (10.24),
`f_k = ρ + δ_k + θg` and `f_h = ρ + δ_h + θg`. -/
theorem exercise_10_13_steady {fk fh ρ δk δh θ g ch : ℝ} (hθ : θ ≠ 0) (hch : 0 < ch)
    (hss : ch * ((fk - δk - ρ - θ * g) / θ) = 0) (hbal : fk - fh = δk - δh) :
    fk = ρ + δk + θ * g ∧ fh = ρ + δh + θ * g := by
  rcases mul_eq_zero.mp hss with h | h
  · exact absurd h hch.ne'
  · rw [div_eq_zero_iff] at h
    rcases h with h | h
    · constructor <;> linarith
    · exact absurd h hθ

/-- Acemoglu, Exercise 10.13 (2) and (4), MS pp. 415–416: on a balanced growth path the
detrended stocks are constant, `K = k̂ L e^{gt}`, `H = ĥ L e^{gt}`, `C = ĉ L e^{gt}`, so every
aggregate (human capital included) grows at the rate `g` of technology: faster technological
progress means faster accumulation of human capital. -/
theorem exercise_10_13_bgp (xhat L g t : ℝ) :
    HasDerivAt (fun s => xhat * L * Real.exp (g * s)) (g * (xhat * L * Real.exp (g * t))) t := by
  have hE : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).exp
  refine (hE.const_mul (xhat * L)).congr_deriv ?_
  ring

/-- Acemoglu, Exercise 10.14, MS p. 416 (irreversibility): if `k̇ = i_k − δ_k k` with `i_k ≥ 0`
on `[0, ∞)`, then `k(t) ≥ k(0) e^{−δ_k t}`: a stock can fall at most at its depreciation rate.
(The same applies to `h`.) -/
theorem exercise_10_14_lower_bound {k ik : ℝ → ℝ} {δ : ℝ}
    (hk : ∀ t, 0 ≤ t → HasDerivAt k (ik t - δ * k t) t) (hik : ∀ t, 0 ≤ t → 0 ≤ ik t) {t : ℝ}
    (ht : 0 ≤ t) : k 0 * Real.exp (-δ * t) ≤ k t := by
  set F : ℝ → ℝ := fun s => k s * Real.exp (δ * s) with hF
  have hFd : ∀ s, 0 ≤ s → HasDerivAt F (ik s * Real.exp (δ * s)) s := by
    intro s hs
    have hE : HasDerivAt (fun s => Real.exp (δ * s)) (Real.exp (δ * s) * δ) s := by
      simpa using ((hasDerivAt_id s).const_mul δ).exp
    refine ((hk s hs).mul hE).congr_deriv ?_
    ring
  have hmono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hFd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact (hFd s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hFd s (le_of_lt hs)).deriv]
      exact mul_nonneg (hik s (le_of_lt hs)) (Real.exp_pos _).le
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [hF, mul_zero, Real.exp_zero, mul_one] at h
  have he : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-δ * t)
  calc k 0 * Real.exp (-δ * t) ≤ k t * Real.exp (δ * t) * Real.exp (-δ * t) :=
        mul_le_mul_of_nonneg_right h hpos.le
    _ = k t := by rw [mul_assoc, mul_comm (Real.exp (δ * t)), he, mul_one]

/-- Exercise 10.14: with irreversible investment an initial imbalance cannot be corrected at
once. If the balance function `G = f_k − f_h − (δ_k − δ_h)` is continuous and nonzero at
`(k(0), h(0))`, and the stocks are continuous, then the economy is out of balance on a whole
interval `[0, ε)`. (Without the constraint, Proposition 10.1's path restores balance at `0⁺` by
jumps.) -/
theorem exercise_10_14_persistence {G : ℝ × ℝ → ℝ} {k h : ℝ → ℝ}
    (hG : ContinuousAt G (k 0, h 0)) (hk : ContinuousAt k 0) (hh : ContinuousAt h 0)
    (hne : G (k 0, h 0) ≠ 0) : ∃ ε > 0, ∀ t ∈ Ico 0 ε, G (k t, h t) ≠ 0 := by
  have hc : ContinuousAt (fun t => G (k t, h t)) 0 :=
    ContinuousAt.comp (f := fun t => (k t, h t)) hG (hk.prodMk hh)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_ne hne)
  refine ⟨ε, hε, fun t ht => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2

/-- Exercise 10.14: the Hamiltonian (10.23) depends on the split of a given total investment
`I = i_k + i_h ≥ 0` only through `μ_k i_k + μ_h i_h`; with `μ_k < μ_h` it is maximised over
`i_k, i_h ≥ 0` exactly at `i_k = 0`: invest only in the stock with the higher shadow price. -/
theorem exercise_10_14_corner {μk μh I ik ih : ℝ} (hμ : μk < μh) (hik : 0 ≤ ik)
    (hI : ik + ih = I) : μk * ik + μh * ih ≤ μk * 0 + μh * I ∧
      (μk * ik + μh * ih = μk * 0 + μh * I → ik = 0) := by
  subst hI
  refine ⟨by nlinarith, fun h => ?_⟩
  nlinarith

end PhysicalHumanExercises

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Capital–skill complementarity in a warm-glow OLG economy (Acemoglu, §10.5)

Acemoglu, *Introduction to Modern Economic Growth*, §10.5 (MS pp. 397–400) and Exercises 10.7,
10.8, 10.16, 10.17.

* (10.29), Exercise 10.7: with constant returns, `F_KH = −(K/H) F_KK > 0`: `equation_10_29`,
  `exercise_10_7` (from Assumption 1 of Chapter 2, `Acemoglu.Solow.assumption_1`).
* (10.32)–(10.33), Exercise 10.16: `c = η m`, `b = (1 − η) m` maximise the normalised
  Cobb–Douglas warm glow, whose maximum is `m`: `warmGlowUtility`, `equation_10_32`,
  `equation_10_33`, `exercise_10_16`.
* (10.34): the first-order condition `a w = γ'(h/a)` characterises the unique optimal human
  capital: `equation_10_34` (sufficiency, strict), `equation_10_34_necessary`.
* (10.35): no income effects, every dynasty chooses the same `h`: `equation_10_35`; `h` is
  strictly increasing in `κ`: `equation_10_35_strictMono`.
* (10.31) with Euler: total income `w H + R K = f(κ) H`: `equation_10_31_income`.
* (10.36): the law of motion `κ(t+1) h(t+1) = (1 − η) f(κ(t)) h(t)`: `equation_10_36`.
* (10.37), Proposition 10.2: unique `κ* > 0` with `κ* = (1 − η) f(κ*)`, the unique positive
  steady state of (10.36): `equation_10_37`, `proposition_10_2`.
* Stability (MS p. 400, Exercise 10.17): every positive equilibrium path converges monotonically
  to `κ*` once the equilibrium map `κ(t) ↦ κ(t+1)` is continuous (no further condition on `f`
  or `γ` is needed): core `warmGlow_orbit` (via EconomicGrowth's
  `Solow1956.DiscreteTime.Map.attracting_orbit`), `proposition_10_2_convergence`,
  `exercise_10_17`; Cobb–Douglas, quadratic-cost instance `warmGlow_cobbDouglas_instance`
  (with `warmGlow_cobbDouglas_foc`).
* Exercise 10.8 (`δ < 1`): `exercise_10_8_income`, `exercise_10_8` (unique steady state,
  global convergence).
-/

namespace Acemoglu.HumanCapital

open Set Filter Topology Acemoglu.Solow Solow1956.Neoclassical

section Complementarity

/-- Under Assumption 1 (Chapter 2), the intensive form `f(k) = F(k, 1, A)` and its derivative are
differentiable on `(0, ∞)`. -/
theorem warmGlow_intensive_differentiable {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A : ℝ}
    (hA : 0 < A) {k : ℝ} (hk : 0 < k) :
    DifferentiableAt ℝ (fun k => F k 1 A) k ∧ DifferentiableAt ℝ (deriv fun k => F k 1 A) k := by
  have hc : ContDiffOn ℝ 2 (fun k => F k 1 A) (Ioi 0) := by
    refine (h1.smooth A hA).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
    intro x hx
    exact ⟨hx, show (0 : ℝ) < 1 by norm_num⟩
  have h2 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hc
  have h3 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp h2.2.2
  exact ⟨(h2.1 k hk).differentiableAt (Ioi_mem_nhds hk),
    (h3.1 k hk).differentiableAt (Ioi_mem_nhds hk)⟩

/-- With constant returns, `F_K(K, H) = f'(K/H)` where `f(k) = F(k, 1, A)`. -/
theorem warmGlow_FK_eq {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A : ℝ} (hA : 0 < A) {K H : ℝ}
    (hK : 0 < K) (hH : 0 < H) :
    deriv (fun K' => F K' H A) K = deriv (fun k => F k 1 A) (K / H) := by
  have heq : (fun K' => F K' H A) =ᶠ[𝓝 K] fun K' => H * F (K' / H) 1 A := by
    filter_upwards [Ioi_mem_nhds hK] with K' hK'
    exact production_intensive_form h1 (le_of_lt hK') hH hA
  rw [heq.deriv_eq]
  have hd := (warmGlow_intensive_differentiable h1 hA (div_pos hK hH)).1.hasDerivAt
  have : HasDerivAt (fun K' => H * F (K' / H) 1 A)
      (H * (deriv (fun k => F k 1 A) (K / H) * (1 / H))) K := by
    have hc := hd.comp K ((hasDerivAt_id' K).div_const H)
    exact hc.const_mul H
  rw [this.deriv]
  field_simp

/-- Acemoglu, (10.29), MS p. 398: with constant returns to scale, the cross partial
`F_KH = ∂F_K/∂H` exists and equals `−(K/H) F_KK`; under Assumption 1 it is strictly positive
(capital and skill are complements). -/
theorem equation_10_29 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A K H : ℝ} (hA : 0 < A)
    (hK : 0 < K) (hH : 0 < H) :
    HasDerivAt (fun H' => deriv (fun K' => F K' H' A) K)
      (-(K / H) * deriv (deriv fun K' => F K' H A) K) H ∧
      0 < -(K / H) * deriv (deriv fun K' => F K' H A) K := by
  have hd2 := (warmGlow_intensive_differentiable h1 hA (div_pos hK hH)).2.hasDerivAt
  -- `F_KK(K, H) = f''(K/H)/H`
  have hFKK : deriv (deriv fun K' => F K' H A) K =
      deriv (deriv fun k => F k 1 A) (K / H) / H := by
    have heq : (deriv fun K' => F K' H A) =ᶠ[𝓝 K]
        fun K' => deriv (fun k => F k 1 A) (K' / H) := by
      filter_upwards [Ioi_mem_nhds hK] with K' hK'
      exact warmGlow_FK_eq h1 hA hK' hH
    have hc : HasDerivAt (fun K' => deriv (fun k => F k 1 A) (K' / H))
        (deriv (deriv fun k => F k 1 A) (K / H) * (1 / H)) K := by
      have hc := hd2.comp K ((hasDerivAt_id' K).div_const H)
      exact hc
    rw [heq.deriv_eq, hc.deriv]
    ring
  refine ⟨?_, ?_⟩
  · have heq : (fun H' => deriv (fun K' => F K' H' A) K) =ᶠ[𝓝 H]
        fun H' => deriv (fun k => F k 1 A) (K / H') := by
      filter_upwards [Ioi_mem_nhds hH] with H' hH'
      exact warmGlow_FK_eq h1 hA hK hH'
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hinv : HasDerivAt (fun H' => K / H') (-(K / H ^ 2)) H := by
      have := (hasDerivAt_inv hH.ne').const_mul K
      convert this using 1
      · ext x
        simp [div_eq_mul_inv]
      · field_simp
    refine (hd2.comp H hinv).congr_deriv ?_
    rw [hFKK]
    field_simp
  · have := h1.FKK_neg K H A hK hH hA
    have hKH : 0 < K / H := div_pos hK hH
    nlinarith

/-- Acemoglu, Exercise 10.7, MS p. 415: under Assumption 1 the inequality (10.29) holds,
`∂²F/∂K∂H ≥ 0` (indeed `> 0`). -/
theorem exercise_10_7 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A K H : ℝ} (hA : 0 < A)
    (hK : 0 < K) (hH : 0 < H) :
    0 < deriv (fun H' => deriv (fun K' => F K' H' A) K) H := by
  obtain ⟨hd, hpos⟩ := equation_10_29 h1 hA hK hH
  rw [hd.deriv]
  exact hpos

end Complementarity

section WarmGlowPreferences

/-- The normalised Cobb–Douglas warm-glow utility `η^{−η}(1−η)^{−(1−η)} c^η b^{1−η}`
(Acemoglu, preferences before (10.26), MS p. 397). -/
noncomputable def warmGlowUtility (η c b : ℝ) : ℝ :=
  η ^ (-η) * (1 - η) ^ (-(1 - η)) * c ^ η * b ^ (1 - η)

/-- Acemoglu, (10.32), MS p. 399: on the budget set `c + b ≤ m`, `c, b ≥ 0`, the warm-glow
utility is at most `m` (weighted AM–GM). -/
theorem equation_10_32 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {m c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hm : c + b ≤ m) : warmGlowUtility η c b ≤ m := by
  have h1η : 0 < 1 - η := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hη.le h1η.le (div_nonneg hc hη.le)
    (div_nonneg hb h1η.le) (by ring)
  rw [Real.div_rpow hc hη.le, Real.div_rpow hb h1η.le] at hamgm
  have hA : 0 < η ^ η := Real.rpow_pos_of_pos hη η
  have hB : 0 < (1 - η) ^ (1 - η) := Real.rpow_pos_of_pos h1η _
  have hl : warmGlowUtility η c b = c ^ η / η ^ η * (b ^ (1 - η) / (1 - η) ^ (1 - η)) := by
    unfold warmGlowUtility
    rw [Real.rpow_neg hη.le, Real.rpow_neg h1η.le]
    field_simp
  rw [hl]
  calc _ ≤ η * (c / η) + (1 - η) * (b / (1 - η)) := hamgm
    _ = c + b := by field_simp
    _ ≤ m := hm

/-- Acemoglu, (10.32)–(10.33), MS p. 399: `c = η m`, `b = (1 − η) m` exhaust the budget and give
utility exactly `m`; so the indirect utility of income `m` is `m`. -/
theorem equation_10_33 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {m : ℝ} (hm : 0 ≤ m) :
    η * m + (1 - η) * m = m ∧ warmGlowUtility η (η * m) ((1 - η) * m) = m := by
  have h1η : 0 < 1 - η := by linarith
  refine ⟨by ring, ?_⟩
  unfold warmGlowUtility
  rw [Real.mul_rpow hη.le hm, Real.mul_rpow h1η.le hm]
  have e1 : η ^ (-η) * η ^ η = 1 := by
    rw [← Real.rpow_add hη]; simp
  have e2 : (1 - η) ^ (-(1 - η)) * (1 - η) ^ (1 - η) = 1 := by
    rw [← Real.rpow_add h1η]; simp
  have e3 : m ^ η * m ^ (1 - η) = m := by
    rcases hm.eq_or_lt with h | h
    · subst h
      rw [Real.zero_rpow hη.ne']
      simp
    · rw [← Real.rpow_add h]; simp
  calc _ = (η ^ (-η) * η ^ η) * ((1 - η) ^ (-(1 - η)) * (1 - η) ^ (1 - η)) *
        (m ^ η * m ^ (1 - η)) := by ring
    _ = m := by rw [e1, e2, e3]; ring

/-- Acemoglu, Exercise 10.16, MS p. 416: (10.32) and (10.33) together: `(η m, (1 − η) m)`
maximises the warm-glow utility on the budget set and the maximum is `m`. -/
theorem exercise_10_16 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ η * m ∧ 0 ≤ (1 - η) * m ∧ η * m + (1 - η) * m ≤ m ∧
      warmGlowUtility η (η * m) ((1 - η) * m) = m ∧
      ∀ c b, 0 ≤ c → 0 ≤ b → c + b ≤ m → warmGlowUtility η c b ≤ m := by
  have h1η : 0 < 1 - η := by linarith
  exact ⟨mul_nonneg hη.le hm, mul_nonneg h1η.le hm, (equation_10_33 hη hη1 hm).1.le,
    (equation_10_33 hη hη1 hm).2, fun c b hc hb h => equation_10_32 hη hη1 hc hb h⟩

/-- Strict tangent-line inequality for a strictly convex function. -/
theorem warmGlow_strict_tangent {γ : ℝ → ℝ} {S : Set ℝ} (hγ : StrictConvexOn ℝ S γ) {x y d : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : y ≠ x) (hd : HasDerivAt γ d x) :
    γ x + d * (y - x) < γ y := by
  rcases lt_or_gt_of_ne hxy with h | h
  · have := hγ.slope_lt_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at this
    nlinarith
  · have := hγ.lt_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at this
    nlinarith

/-- Acemoglu, (10.34), MS p. 399: if `γ` is strictly convex on `[0, ∞)` and `h* ≥ 0` satisfies
`a w = γ'(h*/a)`, then `h*` is the unique maximiser over `h ≥ 0` of the indirect utility
`w h + R b − γ(h/a)` (10.33). -/
theorem equation_10_34 {γ γ' : ℝ → ℝ} (hγ : StrictConvexOn ℝ (Ici 0) γ)
    (hγ' : ∀ e, 0 ≤ e → HasDerivAt γ (γ' e) e) {a w R b hs : ℝ} (ha : 0 < a) (hs0 : 0 ≤ hs)
    (hfoc : a * w = γ' (hs / a)) {h : ℝ} (h0 : 0 ≤ h) (hne : h ≠ hs) :
    w * h + R * b - γ (h / a) < w * hs + R * b - γ (hs / a) := by
  have hne' : h / a ≠ hs / a := fun e => hne (by field_simp at e; linarith)
  have := warmGlow_strict_tangent hγ (div_nonneg hs0 ha.le) (div_nonneg h0 ha.le) hne'
    (hγ' _ (div_nonneg hs0 ha.le))
  rw [← hfoc] at this
  have e : a * w * (h / a - hs / a) = w * h - w * hs := by field_simp
  linarith

/-- Acemoglu, (10.34), MS p. 399 (necessity): an interior maximiser `h* > 0` of
`w h + R b − γ(h/a)` over `h ≥ 0` satisfies `a w = γ'(h*/a)`. -/
theorem equation_10_34_necessary {γ γ' : ℝ → ℝ} {a w R b hs : ℝ} (ha : 0 < a) (hs0 : 0 < hs)
    (hd : HasDerivAt γ (γ' (hs / a)) (hs / a))
    (hmax : ∀ h, 0 ≤ h → w * h + R * b - γ (h / a) ≤ w * hs + R * b - γ (hs / a)) :
    a * w = γ' (hs / a) := by
  have hloc : IsLocalMax (fun h => w * h + R * b - γ (h / a)) hs := by
    filter_upwards [Ioi_mem_nhds hs0] with h hh
    exact hmax h (le_of_lt hh)
  have hD : HasDerivAt (fun h => w * h + R * b - γ (h / a)) (w - γ' (hs / a) / a) hs := by
    have h1 := ((hasDerivAt_id hs).const_mul w).add_const (R * b)
    have h2 := hd.comp hs ((hasDerivAt_id' hs).div_const a)
    refine (h1.sub h2).congr_deriv ?_
    simp only [mul_one]
    ring
  have := hloc.hasDerivAt_eq_zero hD
  field_simp at this
  linarith

/-- Acemoglu, (10.35), MS p. 399: there are no income effects. If `h₁` and `h₂` maximise
`w h + R b_i − γ(h/a)` over `h ≥ 0` for two inherited bequests `b₁, b₂`, then `h₁ = h₂`
(strict convexity of `γ`). -/
theorem equation_10_35 {γ : ℝ → ℝ} (hγ : StrictConvexOn ℝ (Ici 0) γ) {a w R b₁ b₂ h₁ h₂ : ℝ}
    (ha : 0 < a) (h₁0 : 0 ≤ h₁) (h₂0 : 0 ≤ h₂)
    (hmax₁ : ∀ h, 0 ≤ h → w * h + R * b₁ - γ (h / a) ≤ w * h₁ + R * b₁ - γ (h₁ / a))
    (hmax₂ : ∀ h, 0 ≤ h → w * h + R * b₂ - γ (h / a) ≤ w * h₂ + R * b₂ - γ (h₂ / a)) :
    h₁ = h₂ := by
  by_contra hne
  have hne' : h₁ / a ≠ h₂ / a := fun e => hne (by field_simp at e; linarith)
  have hmid := hγ.2 (div_nonneg h₁0 ha.le) (div_nonneg h₂0 ha.le) hne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm0 : 0 ≤ (h₁ + h₂) / 2 := by linarith
  have e : (1 / 2 : ℝ) • (h₁ / a) + (1 / 2 : ℝ) • (h₂ / a) = (h₁ + h₂) / 2 / a := by
    simp only [smul_eq_mul]
    field_simp
  rw [e] at hmid
  simp only [smul_eq_mul] at hmid
  have := hmax₁ _ hm0
  have := hmax₂ h₁ h₁0
  nlinarith

/-- Acemoglu, (10.35), MS p. 399: if `γ'` is strictly increasing on `[0, ∞)` and the wage per
unit of human capital `w(κ)` is strictly increasing, the solution `h(κ) ≥ 0` of
`a w(κ) = γ'(h(κ)/a)` is strictly increasing in `κ`. -/
theorem equation_10_35_strictMono {γ' w hk : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hγ' : StrictMonoOn γ' (Ici 0)) (hw : StrictMonoOn w (Ioi 0)) (hk0 : ∀ κ, 0 < κ → 0 ≤ hk κ)
    (hfoc : ∀ κ, 0 < κ → a * w κ = γ' (hk κ / a)) : StrictMonoOn hk (Ioi 0) := by
  intro x hx y hy hxy
  by_contra hle
  rw [not_lt] at hle
  have h1 : γ' (hk y / a) ≤ γ' (hk x / a) :=
    hγ'.monotoneOn (div_nonneg (hk0 y hy) ha.le) (div_nonneg (hk0 x hx) ha.le)
      (div_le_div_of_nonneg_right hle ha.le)
  rw [← hfoc x hx, ← hfoc y hy] at h1
  have := hw hx hy hxy
  nlinarith

end WarmGlowPreferences

section LawOfMotion

/-- Acemoglu, (10.31) and MS p. 400: with `R = f'(κ)`, `w = f(κ) − κ f'(κ)` and `K = κ H`,
total income is `w H + R K = f(κ) H = Y`. -/
theorem equation_10_31_income (f : ℝ → ℝ) (κ H : ℝ) :
    (f κ - κ * deriv f κ) * H + deriv f κ * (κ * H) = f κ * H := by ring

/-- Acemoglu, (10.36), MS p. 400: if `K(t+1) = (1 − η) f(κ(t)) h(t)` (bequests `(1 − η) m`,
aggregated) and `κ(t) = K(t)/h(t)` with `h(t) > 0`, then
`κ(t+1) h(t+1) = (1 − η) f(κ(t)) h(t)`; with `h(t) = h(κ(t))` (10.35) this is (10.36). -/
theorem equation_10_36 {f hk : ℝ → ℝ} {η : ℝ} {K h κ : ℕ → ℝ} (hpos : ∀ t, 0 < h t)
    (hκ : ∀ t, κ t = K t / h t) (hK : ∀ t, K (t + 1) = (1 - η) * f (κ t) * h t)
    (hh : ∀ t, h t = hk (κ t)) (t : ℕ) :
    κ (t + 1) * hk (κ (t + 1)) = (1 - η) * f (κ t) * hk (κ t) := by
  rw [← hh, ← hh, hκ (t + 1), div_mul_cancel₀ _ (hpos (t + 1)).ne', hK]

/-- `f` from Chapter 2 is strictly increasing on `[0, ∞)`. -/
theorem warmGlow_f_strictMono {f : ℝ → ℝ} (hf : IntensiveTechnology f) :
    StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuous fun x hx => by
    rw [interior_Ici] at hx
    exact hf.marginal_positive x hx

/-- Acemoglu, (10.37), MS p. 400: there is a unique `κ* > 0` with `κ* = (1 − η) f(κ*)`
(Chapter 2's `discreteSolow_existsUnique_steady` with `s = 1 − η`, `δ = 1`). -/
theorem equation_10_37 {f : ℝ → ℝ} (hf : IntensiveTechnology f) {η : ℝ} (hη1 : η < 1) :
    ∃! κs : ℝ, 0 < κs ∧ κs = (1 - η) * f κs := by
  obtain ⟨k, ⟨hk, hfix⟩, huniq⟩ :=
    discreteSolow_existsUnique_steady hf.toWeak (s := 1 - η) (δ := 1) (by linarith) one_pos
  refine ⟨k, ⟨hk, by linarith⟩, fun y ⟨hy, hyfix⟩ => huniq y ⟨hy, by linarith⟩⟩

/-- Acemoglu, Proposition 10.2, MS p. 400: with `h(κ) > 0` for `κ > 0`, the law of motion (10.36)
has a unique positive steady state, `κ*` of (10.37). -/
theorem proposition_10_2 {f hk : ℝ → ℝ} (hf : IntensiveTechnology f) {η : ℝ} (hη1 : η < 1)
    (hpos : ∀ κ, 0 < κ → 0 < hk κ) :
    ∃! κs : ℝ, 0 < κs ∧ κs * hk κs = (1 - η) * f κs * hk κs := by
  have hiff : ∀ κ, 0 < κ → (κ * hk κ = (1 - η) * f κ * hk κ ↔ κ = (1 - η) * f κ) :=
    fun κ hκ => ⟨fun e => mul_right_cancel₀ (hpos κ hκ).ne' e, fun e => by rw [← e]⟩
  obtain ⟨k, ⟨hk0, hfix⟩, huniq⟩ := equation_10_37 hf hη1
  exact ⟨k, ⟨hk0, (hiff k hk0).mpr hfix⟩,
    fun y ⟨hy, hyfix⟩ => huniq y ⟨hy, (hiff y hy).mp hyfix⟩⟩

/-- Global dynamics of `κ(t+1) h(κ(t+1)) = p(κ(t)) h(κ(t))` (the form of (10.36)): if `h` is
positive and nondecreasing, `p` strictly increasing with a unique positive fixed point `κ*`
crossing the diagonal from above, and the equilibrium map `g` (defined by
`g(y) h(g(y)) = p(y) h(y)`) is continuous, then every positive path is monotone and converges to
`κ*` (EconomicGrowth's `attracting_orbit`). -/
theorem warmGlow_orbit {p hk g : ℝ → ℝ} {κs : ℝ} {κ : ℕ → ℝ} (hp : StrictMonoOn p (Ioi 0))
    (hκs : 0 < κs) (hfix : p κs = κs) (hbelow : ∀ y, 0 < y → y < κs → y < p y)
    (habove : ∀ y, κs < y → p y < y) (hpos : ∀ y, 0 < y → 0 < hk y)
    (hmono : MonotoneOn hk (Ioi 0)) (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = p y * hk y)
    (hgc : ContinuousOn g (Ioi 0)) (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = p (κ t) * hk (κ t)) :
    (κ 0 < κs → StrictMono κ ∧ ∀ t, κ t < κs) ∧
      (κs < κ 0 → StrictAnti κ ∧ ∀ t, κs < κ t) ∧
      (κ 0 = κs → ∀ t, κ t = κs) ∧ Tendsto κ atTop (𝓝 κs) := by
  -- `Φ(x) = x h(x)` is strictly increasing on `(0, ∞)`
  have hΦ : StrictMonoOn (fun x => x * hk x) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have h1 := hmono hx hy hxy.le
    have h2 := hpos x hx'
    simp only
    nlinarith
  have hinj : ∀ x y, 0 < x → 0 < y → x * hk x = y * hk y → x = y := fun x y hx hy e =>
    hΦ.injOn hx hy e
  have hlt : ∀ x y, 0 < x → 0 < y → x * hk x < y * hk y → x < y := fun x y hx hy e =>
    (hΦ.lt_iff_lt hx hy).mp e
  have hgmono : StrictMonoOn g (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    obtain ⟨hgx, hex⟩ := hg x hx'
    obtain ⟨hgy, hey⟩ := hg y hy'
    have hpy : 0 < p y := by
      have := mul_pos hgy (hpos _ hgy)
      rw [hey] at this
      exact pos_of_mul_pos_left this (hpos y hy').le
    have := hp hx hy hxy
    have h1 := hmono hx hy hxy.le
    have h2 := hpos x hx'
    refine hlt _ _ hgx hgy ?_
    rw [hex, hey]
    nlinarith
  have hsucc : ∀ t, κ (t + 1) = g (κ t) := fun t =>
    hinj _ _ (hκpos (t + 1)) (hg _ (hκpos t)).1 (by rw [hκ t, (hg _ (hκpos t)).2])
  have hgfix : g κs = κs := hinj _ _ (hg κs hκs).1 hκs (by rw [(hg κs hκs).2, hfix])
  have hgb : ∀ y, 0 < y → y < κs → y < g y := by
    intro y hy hys
    refine hlt _ _ hy (hg y hy).1 ?_
    rw [(hg y hy).2]
    exact mul_lt_mul_of_pos_right (hbelow y hy hys) (hpos y hy)
  have hga : ∀ y, κs < y → g y < y := by
    intro y hy
    have hy0 : 0 < y := hκs.trans hy
    refine hlt _ _ (hg y hy0).1 hy0 ?_
    rw [(hg y hy0).2]
    exact mul_lt_mul_of_pos_right (habove y hy) (hpos y hy0)
  obtain ⟨-, h1, h2, h3, -, h4⟩ :=
    Solow1956.DiscreteTime.Map.attracting_orbit hgmono hgc hκs hgfix hgb hga (hκpos 0) hsucc
  exact ⟨h1, h2, h3, h4⟩

/-- Below and above the steady state of (10.37): `(1 − η) f(y) > y` for `0 < y < κ*` and
`(1 − η) f(y) < y` for `y > κ*`. -/
theorem warmGlow_diagonal {f : ℝ → ℝ} (hf : IntensiveTechnology f) {s κs : ℝ} (hs : 0 < s)
    (hκs : 0 < κs) (hfix : κs = s * f κs) :
    (∀ y, 0 < y → y < κs → y < s * f y) ∧ (∀ y, κs < y → s * f y < y) := by
  have hav := hf.toWeak.average_strictAnti
  have hfk : f κs / κs = 1 / s := by
    rw [div_eq_div_iff hκs.ne' hs.ne']
    linarith
  constructor
  · intro y hy hys
    have := hav (show y ∈ Ioi 0 from hy) (show κs ∈ Ioi 0 from hκs) hys
    simp only [hfk] at this
    rw [lt_div_iff₀ hy, div_mul_eq_mul_div, div_lt_iff₀ hs] at this
    linarith
  · intro y hy
    have hy0 : 0 < y := hκs.trans hy
    have := hav (show κs ∈ Ioi 0 from hκs) (show y ∈ Ioi 0 from hy0) hy
    simp only [hfk] at this
    rw [div_lt_iff₀ hy0, div_mul_eq_mul_div, lt_div_iff₀ hs] at this
    linarith

/-- Acemoglu, Proposition 10.2 and MS p. 400 ("typically stable"): if the human capital choice
`h(κ)` of (10.35) is positive and nondecreasing and the equilibrium map defined by (10.36) is
continuous, every positive equilibrium path converges monotonically to `κ*`. -/
theorem proposition_10_2_convergence {f hk g : ℝ → ℝ} (hf : IntensiveTechnology f) {η : ℝ}
    (hη1 : η < 1) {κs : ℝ} (hκs : 0 < κs) (hfix : κs = (1 - η) * f κs)
    (hpos : ∀ y, 0 < y → 0 < hk y) (hmono : MonotoneOn hk (Ioi 0))
    (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = (1 - η) * f y * hk y)
    (hgc : ContinuousOn g (Ioi 0)) {κ : ℕ → ℝ} (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = (1 - η) * f (κ t) * hk (κ t)) :
    (κ 0 < κs → StrictMono κ ∧ ∀ t, κ t < κs) ∧
      (κs < κ 0 → StrictAnti κ ∧ ∀ t, κs < κ t) ∧
      (κ 0 = κs → ∀ t, κ t = κs) ∧ Tendsto κ atTop (𝓝 κs) := by
  have hs : 0 < 1 - η := by linarith
  obtain ⟨hb, ha⟩ := warmGlow_diagonal hf hs hκs hfix
  have hp : StrictMonoOn (fun y => (1 - η) * f y) (Ioi 0) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left ((warmGlow_f_strictMono hf) (Ioi_subset_Ici_self hx)
      (Ioi_subset_Ici_self hy) hxy) hs
  exact warmGlow_orbit (p := fun y => (1 - η) * f y) hp hκs hfix.symm hb ha hpos hmono hg hgc
    hκpos hκ

/-- Acemoglu, Exercise 10.17, MS p. 416: conditions for stability of the steady state of §10.5.
It suffices that `γ'` be strictly increasing (as for strictly convex differentiable `γ`) and that
the equilibrium map be continuous: then `h(κ)` is strictly increasing by (10.35) and every
positive path converges monotonically to `κ*` (global, hence local, stability). -/
theorem exercise_10_17 {f γ' hk g : ℝ → ℝ} (hf : IntensiveTechnology f) {η a : ℝ}
    (hη1 : η < 1) (ha : 0 < a) (hγ' : StrictMonoOn γ' (Ici 0))
    (hfoc : ∀ κ, 0 < κ → a * Solow1956.DiscreteTime.wage f κ = γ' (hk κ / a))
    (hpos : ∀ y, 0 < y → 0 < hk y)
    (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = (1 - η) * f y * hk y)
    (hgc : ContinuousOn g (Ioi 0)) {κ : ℕ → ℝ} (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = (1 - η) * f (κ t) * hk (κ t)) :
    ∃ κs, 0 < κs ∧ κs = (1 - η) * f κs ∧ Tendsto κ atTop (𝓝 κs) := by
  have hmono : MonotoneOn hk (Ioi 0) :=
    (equation_10_35_strictMono ha hγ' hf.wage_strictMono (fun κ hκ => (hpos κ hκ).le)
      hfoc).monotoneOn
  obtain ⟨κs, ⟨hκs, hfix⟩, -⟩ := equation_10_37 hf hη1
  exact ⟨κs, hκs, hfix,
    (proposition_10_2_convergence hf hη1 hκs hfix hpos hmono hg hgc hκpos hκ).2.2.2⟩

/-- Cobb–Douglas `f(κ) = κ^α` with quadratic effort cost `γ(e) = e²/2` (`γ' = id`): the human
capital choice of (10.35) is `h(κ) = a² (1 − α) κ^α`, i.e. `a w(κ) = γ'(h(κ)/a)`. -/
theorem warmGlow_cobbDouglas_foc {α a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    a * Solow1956.DiscreteTime.wage (fun y => y ^ α) κ = id (a ^ 2 * (1 - α) * κ ^ α / a) := by
  unfold Solow1956.DiscreteTime.wage
  rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl hκ.ne')).deriv, Real.rpow_sub_one hκ.ne']
  simp only [id]
  field_simp

/-- Non-vacuity of `exercise_10_17` and `proposition_10_2_convergence`: for `f(κ) = κ^α`,
`γ(e) = e²/2`, the equilibrium map is `g(y) = ((1 − η) y^{2α})^{1/(1+α)}`; equilibrium paths exist
(iterate `g`), and every positive equilibrium path converges to the `κ*` of (10.37). -/
theorem warmGlow_cobbDouglas_instance {α η a : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη1 : η < 1) (ha : 0 < a) :
    (∃ κ : ℕ → ℝ, (∀ t, 0 < κ t) ∧ ∀ t, κ (t + 1) * (a ^ 2 * (1 - α) * κ (t + 1) ^ α) =
      (1 - η) * κ t ^ α * (a ^ 2 * (1 - α) * κ t ^ α)) ∧
    ∀ κ : ℕ → ℝ, (∀ t, 0 < κ t) → (∀ t, κ (t + 1) * (a ^ 2 * (1 - α) * κ (t + 1) ^ α) =
      (1 - η) * κ t ^ α * (a ^ 2 * (1 - α) * κ t ^ α)) →
      ∃ κs, 0 < κs ∧ κs = (1 - η) * κs ^ α ∧ Tendsto κ atTop (𝓝 κs) := by
  have hf : IntensiveTechnology (fun y : ℝ => y ^ α) := by
    obtain ⟨he, ht⟩ := example_2_1_intensive hα hα1 one_pos
    rw [he] at ht
    simp only [one_mul] at ht
    exact IntensiveTechnology.of_technology ht
  have hs : 0 < 1 - η := by linarith
  have hc : 0 < a ^ 2 * (1 - α) := mul_pos (pow_pos ha 2) (by linarith)
  set g : ℝ → ℝ := fun y => ((1 - η) * (y ^ α * y ^ α)) ^ (1 + α)⁻¹ with hgdef
  have hgpos : ∀ y, 0 < y → 0 < g y := fun y hy => by
    have := Real.rpow_pos_of_pos hy α
    positivity
  have hg : ∀ y, 0 < y → 0 < g y ∧ g y * (a ^ 2 * (1 - α) * g y ^ α) =
      (1 - η) * y ^ α * (a ^ 2 * (1 - α) * y ^ α) := by
    intro y hy
    refine ⟨hgpos y hy, ?_⟩
    have hgy := hgpos y hy
    have hz : 0 ≤ (1 - η) * (y ^ α * y ^ α) := by
      have := Real.rpow_pos_of_pos hy α
      positivity
    have e1 : g y * g y ^ α = g y ^ (1 + α) := by
      rw [Real.rpow_add hgy, Real.rpow_one]
    have e2 : g y ^ (1 + α) = (1 - η) * (y ^ α * y ^ α) :=
      Real.rpow_inv_rpow hz (by linarith)
    calc g y * (a ^ 2 * (1 - α) * g y ^ α) = a ^ 2 * (1 - α) * (g y * g y ^ α) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hgc : ContinuousOn g (Ioi 0) := by
    have hin : ContinuousOn (fun y : ℝ => y ^ α) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    refine ((continuousOn_const.mul (hin.mul hin)).rpow_const fun x _ => Or.inr ?_)
    positivity
  have hpos : ∀ y, 0 < y → 0 < a ^ 2 * (1 - α) * y ^ α := fun y hy =>
    mul_pos hc (Real.rpow_pos_of_pos hy α)
  have hpos' : ∀ t, 0 < g^[t] 1 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hgpos _ ih
  refine ⟨⟨fun t => g^[t] 1, hpos', fun t => ?_⟩, fun κ hκpos hκ => ?_⟩
  · simp only
    rw [Function.iterate_succ_apply']
    exact (hg _ (hpos' t)).2
  · exact exercise_10_17 (γ' := id) hf hη1 ha strictMonoOn_id
      (fun κ hκ => warmGlow_cobbDouglas_foc ha hκ) hpos hg hgc hκpos hκ

/-- Acemoglu, Exercise 10.8, MS p. 415: with depreciation `δ`, `R = f'(κ) + 1 − δ` and total
income is `w H + R K = (f(κ) + (1 − δ) κ) H`; the wage, hence the human capital choice (10.35),
is unchanged. -/
theorem exercise_10_8_income (f : ℝ → ℝ) (δ κ H : ℝ) :
    (f κ - κ * deriv f κ) * H + (deriv f κ + 1 - δ) * (κ * H) = (f κ + (1 - δ) * κ) * H := by
  ring

/-- Acemoglu, Exercise 10.8, MS p. 415: with `δ ∈ (0, 1]` the law of motion becomes
`κ(t+1) h(κ(t+1)) = (1 − η)(f(κ(t)) + (1 − δ) κ(t)) h(κ(t))`; there is still a unique positive
steady state and (under the hypotheses of `proposition_10_2_convergence`) every positive
equilibrium path converges to it monotonically. -/
theorem exercise_10_8 {f hk g : ℝ → ℝ} (hf : IntensiveTechnology f) {η δ : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hpos : ∀ y, 0 < y → 0 < hk y)
    (hmono : MonotoneOn hk (Ioi 0))
    (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = (1 - η) * (f y + (1 - δ) * y) * hk y)
    (hgc : ContinuousOn g (Ioi 0)) {κ : ℕ → ℝ} (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = (1 - η) * (f (κ t) + (1 - δ) * κ t) * hk (κ t)) :
    ∃ κs, 0 < κs ∧ κs = (1 - η) * (f κs + (1 - δ) * κs) ∧
      (∀ y, 0 < y → y = (1 - η) * (f y + (1 - δ) * y) → y = κs) ∧ Tendsto κ atTop (𝓝 κs) := by
  have hs : 0 < 1 - η := by linarith
  set d := 1 - (1 - η) * (1 - δ) with hd
  have hd0 : 0 < d := by
    have : (1 - η) * (1 - δ) < 1 := by nlinarith
    linarith
  have hiff : ∀ y, y = (1 - η) * (f y + (1 - δ) * y) ↔ (1 - η) * f y = d * y := fun y => by
    constructor <;> intro h <;> linarith
  obtain ⟨κs, ⟨hκs, hfix⟩, huniq⟩ := discreteSolow_existsUnique_steady hf.toWeak hs hd0
  have hfix' : κs = (1 - η) / d * f κs := by
    field_simp
    linarith
  obtain ⟨hb, ha⟩ := warmGlow_diagonal hf (div_pos hs hd0) hκs hfix'
  have hp : StrictMonoOn (fun y => (1 - η) * (f y + (1 - δ) * y)) (Ioi 0) := by
    intro x hx y hy hxy
    have := (warmGlow_f_strictMono hf) (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy
    have : (1 - δ) * x ≤ (1 - δ) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith)
    simp only
    nlinarith
  have hb' : ∀ y, 0 < y → y < κs → y < (1 - η) * (f y + (1 - δ) * y) := by
    intro y hy hys
    have := hb y hy hys
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd0] at this
    linarith
  have ha' : ∀ y, κs < y → (1 - η) * (f y + (1 - δ) * y) < y := by
    intro y hy
    have := ha y hy
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd0] at this
    linarith
  refine ⟨κs, hκs, (hiff κs).mpr hfix, fun y hy e => huniq y ⟨hy, (hiff y).mp e⟩, ?_⟩
  exact (warmGlow_orbit (p := fun y => (1 - η) * (f y + (1 - δ) * y)) hp hκs
    ((hiff κs).mpr hfix).symm hb' ha' hpos hmono hg hgc hκpos hκ).2.2.2

end LawOfMotion

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Physical and human capital with imperfect labour markets (Acemoglu, §10.6)

Acemoglu, *Introduction to Modern Economic Growth*, §10.6 (MS pp. 401–406) and Exercise 10.19.
The production function is written in intensive form, `F(k, h) = h f(k/h)` (`externalityF`),
with `f` a Chapter 2 `IntensiveTechnology`; then `F_k = f'(k/h)` and `F_h = w(k/h)`, with
`w = f − κ f'` (`externality_hasDerivAt_k`, `externality_hasDerivAt_h`). The distribution of
abilities `aᵢ` is a finite one (types `j : ι` with weights `π j > 0`); the book's continuum of
dynasties is replaced by finitely many types.

* Firm problem (10.38): `externality_firm_foc` (an interior optimum satisfies
  `(1 − λ) Σ π_j F_k(k, h_j) = R`), `externality_firm_unique` (all firms choose the same `k̂`).
* Worker first-order condition (10.40) `λ a F_h(k, h) = γ'(h/a)` (`externalityWorkerFOC`):
  `equation_10_40` (necessity), uniqueness `externality_foc_unique`, `ĥ` strictly increasing in
  `k` (`externality_foc_mono_k`), `k/ĥ(k)` strictly increasing (`externality_foc_ratio_mono`),
  `ĥ` increasing in ability `a` (`externality_foc_mono_a`) and in `λ`
  (`externality_foc_mono_lam`). Monotonicity is proved by an order argument, without the
  implicit function theorem (no differentiability of `γ'` needed).
* (10.39), Proposition 10.3 (corrected proof): `externalityRate`, `equation_10_39`
  (strictly decreasing), `proposition_10_3` (at most one `k̂ > 0`, uniqueness of `ĥ_i(k̂)`,
  `ĥ_i` increasing, a lower `R*` raises `k̂` and every `ĥ_i`), `proposition_10_3_no_activity`.
  The proof's claim that `ĥ_i` is concave is false: `proposition_10_3_concavity_printed_false`.
  Instances: `externality_cobbDouglas_foc` (Cobb–Douglas, quadratic cost), and existence of the
  positive-activity equilibrium in `proposition_10_5`.
* Proposition 10.4 (underinvestment): `proposition_10_4`.
* Proposition 10.5, Exercise 10.19 (one type, Cobb–Douglas, quadratic cost): output vanishes at
  `λ ∈ {0, 1}` and is maximised at some `λ* ∈ (0, 1)`: `externalityOutput`, `proposition_10_5`,
  `proposition_10_5_endpoints`, `exercise_10_19`.
* (10.41)–(10.42), Proposition 10.6 (two types): `equation_10_41`, `proposition_10_6`.
* Exercise 10.18 (closed economy, dynamic externality from a rise in `a₁`): `exercise_10_18`
  (with `externality_F_pos`).
-/

namespace Acemoglu.HumanCapital

open Set Filter Topology Acemoglu.Solow Solow1956.Neoclassical
open Solow1956.DiscreteTime (wage)

section Technology

/-- The firm–worker production function in intensive form, `F(k, h) = h f(k/h)`. -/
noncomputable def externalityF (f : ℝ → ℝ) (k h : ℝ) : ℝ := h * f (k / h)

/-- `F_k(k, h) = f'(k/h)`. -/
theorem externality_hasDerivAt_k {f : ℝ → ℝ} {k h : ℝ} (hh : 0 < h)
    (hd : DifferentiableAt ℝ f (k / h)) :
    HasDerivAt (fun k => externalityF f k h) (deriv f (k / h)) k := by
  have : HasDerivAt (fun k => h * f (k / h)) (h * (deriv f (k / h) * (1 / h))) k := by
    have hc := hd.hasDerivAt.comp k ((hasDerivAt_id' k).div_const h)
    exact hc.const_mul h
  unfold externalityF
  convert this using 1
  field_simp

/-- `F_h(k, h) = w(k/h) = f(k/h) − (k/h) f'(k/h)`. -/
theorem externality_hasDerivAt_h {f : ℝ → ℝ} {k h : ℝ} (hh : 0 < h)
    (hd : DifferentiableAt ℝ f (k / h)) :
    HasDerivAt (fun h => externalityF f k h) (wage f (k / h)) h := by
  have hinv : HasDerivAt (fun h => k / h) (-(k / h ^ 2)) h := by
    have := (hasDerivAt_inv hh.ne').const_mul k
    convert this using 1
    · ext x
      simp [div_eq_mul_inv]
    · field_simp
  have : HasDerivAt (fun h => h * f (k / h))
      (1 * f (k / h) + h * (deriv f (k / h) * -(k / h ^ 2))) h := by
    have hc := hd.hasDerivAt.comp h hinv
    exact (hasDerivAt_id' h).mul hc
  unfold externalityF wage
  convert this using 1
  field_simp
  ring

/-- `f'` is strictly decreasing on `(0, ∞)`. -/
theorem externality_deriv_strictAnti {f : ℝ → ℝ} (hf : IntensiveTechnology f) :
    StrictAntiOn (deriv f) (Ioi 0) :=
  (hf.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    fun x hx => hf.differentiable x hx

/-- `F(k, h)` is strictly increasing in `k ≥ 0` for `h > 0`. -/
theorem externality_F_strictMono_k {f : ℝ → ℝ} (hf : IntensiveTechnology f) {h : ℝ}
    (hh : 0 < h) : StrictMonoOn (fun k => externalityF f k h) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have := warmGlow_f_strictMono hf (show x / h ∈ Ici 0 from div_nonneg hx' hh.le)
    (show y / h ∈ Ici 0 from div_nonneg (hx'.trans hxy.le) hh.le)
    (div_lt_div_of_pos_right hxy hh)
  exact mul_lt_mul_of_pos_left this hh

/-- `F(k, h)` is strictly increasing in `h > 0` for `k > 0` (the average product `f(κ)/κ` is
strictly decreasing). -/
theorem externality_F_strictMono_h {f : ℝ → ℝ} (hf : IntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : StrictMonoOn (fun h => externalityF f k h) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hlt : k / y < k / x := div_lt_div_of_pos_left hk hx' hxy
  have := hf.toWeak.average_strictAnti (show k / y ∈ Ioi 0 from div_pos hk hy')
    (show k / x ∈ Ioi 0 from div_pos hk hx') hlt
  simp only at this
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_lt_div_iff₀ hk hk] at this
  unfold externalityF
  nlinarith

end Technology

section Workers

/-- The worker's first-order condition (10.40): `λ a F_h(k, h) = γ'(h/a)`, with
`F_h(k, h) = w(k/h)`. -/
def externalityWorkerFOC (f γ' : ℝ → ℝ) (lam a k h : ℝ) : Prop :=
  lam * a * wage f (k / h) = γ' (h / a)

/-- Acemoglu, (10.40), MS p. 402: an interior maximiser `h > 0` of the worker's objective
`λ F(k, h) + R b − γ(h/a)` satisfies `λ a F_h(k, h) = γ'(h/a)`. -/
theorem equation_10_40 {f γ γ' : ℝ → ℝ} {lam a k R b hs : ℝ} (ha : 0 < a) (hs0 : 0 < hs)
    (hdf : DifferentiableAt ℝ f (k / hs)) (hd : HasDerivAt γ (γ' (hs / a)) (hs / a))
    (hmax : ∀ h, 0 < h → lam * externalityF f k h + R * b - γ (h / a) ≤
      lam * externalityF f k hs + R * b - γ (hs / a)) :
    externalityWorkerFOC f γ' lam a k hs := by
  have hloc : IsLocalMax (fun h => lam * externalityF f k h + R * b - γ (h / a)) hs := by
    filter_upwards [Ioi_mem_nhds hs0] with h hh
    exact hmax h hh
  have hD : HasDerivAt (fun h => lam * externalityF f k h + R * b - γ (h / a))
      (lam * wage f (k / hs) - γ' (hs / a) / a) hs := by
    have h1 := ((externality_hasDerivAt_h hs0 hdf).const_mul lam).add_const (R * b)
    have h2 := hd.comp hs ((hasDerivAt_id' hs).div_const a)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have := hloc.hasDerivAt_eq_zero hD
  unfold externalityWorkerFOC
  field_simp at this
  linarith

/-- Uniqueness of `ĥ(k)`: for `k > 0`, at most one `h > 0` satisfies (10.40) (`w` strictly
increasing, `γ'` strictly increasing, `λ a > 0`). -/
theorem externality_foc_unique {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a k h₁ h₂ : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hk : 0 < k) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂) (e₁ : externalityWorkerFOC f γ' lam a k h₁)
    (e₂ : externalityWorkerFOC f γ' lam a k h₂) : h₁ = h₂ := by
  unfold externalityWorkerFOC at e₁ e₂
  have hw := hf.wage_strictMono
  have hla : 0 < lam * a := mul_pos hlam ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hγ' (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha)
      (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha) (div_lt_div_of_pos_right h ha)
    have h2 := hw (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0)
      (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0) (div_lt_div_of_pos_left hk h₁0 h)
    rw [← e₁, ← e₂] at h1
    nlinarith
  · have h1 := hγ' (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha)
      (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha) (div_lt_div_of_pos_right h ha)
    have h2 := hw (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0)
      (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0) (div_lt_div_of_pos_left hk h₂0 h)
    rw [← e₁, ← e₂] at h1
    nlinarith

/-- Acemoglu, MS p. 402 (by (10.29)): `ĥ(k)` is strictly increasing in `k`. -/
theorem externality_foc_mono_k {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a k₁ k₂ h₁ h₂ : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam a k₁ h₁) (e₂ : externalityWorkerFOC f γ' lam a k₂ h₂) :
    h₁ < h₂ := by
  unfold externalityWorkerFOC at e₁ e₂
  have hla : 0 < lam * a := mul_pos hlam ha
  by_contra hle
  rw [not_lt] at hle
  have h1 : γ' (h₂ / a) ≤ γ' (h₁ / a) :=
    hγ'.monotoneOn (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha)
      (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha) (div_le_div_of_nonneg_right hle ha.le)
  have hr : k₁ / h₁ < k₂ / h₂ :=
    (div_le_div_of_nonneg_left hk₁.le h₂0 hle).trans_lt (div_lt_div_of_pos_right hk h₂0)
  have h2 := hf.wage_strictMono (show k₁ / h₁ ∈ Ioi 0 from div_pos hk₁ h₁0)
    (show k₂ / h₂ ∈ Ioi 0 from div_pos (hk₁.trans hk) h₂0) hr
  rw [← e₁, ← e₂] at h1
  nlinarith

/-- The effective capital–skill ratio `k/ĥ(k)` is strictly increasing in `k` (this, not concavity
of `ĥ`, is what makes the left side of (10.39) decreasing). -/
theorem externality_foc_ratio_mono {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a k₁ k₂ h₁ h₂ : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam a k₁ h₁) (e₂ : externalityWorkerFOC f γ' lam a k₂ h₂) :
    k₁ / h₁ < k₂ / h₂ := by
  have hh := externality_foc_mono_k hf hγ' hlam ha hk₁ hk h₁0 h₂0 e₁ e₂
  unfold externalityWorkerFOC at e₁ e₂
  have hla : 0 < lam * a := mul_pos hlam ha
  have h1 := hγ' (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha)
    (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha) (div_lt_div_of_pos_right hh ha)
  rw [← e₁, ← e₂] at h1
  have h2 : wage f (k₁ / h₁) < wage f (k₂ / h₂) := lt_of_mul_lt_mul_left h1 hla.le
  by_contra hle
  rw [not_lt] at hle
  have := hf.toWeak.wage_monotoneOn (show k₂ / h₂ ∈ Ioi 0 from div_pos (hk₁.trans hk) h₂0)
    (show k₁ / h₁ ∈ Ioi 0 from div_pos hk₁ h₁0) hle
  linarith

/-- Acemoglu, MS p. 405 ("`ĥ₁(k) > ĥ₂(k)` since `a₁ > a₂`"): `ĥ(k)` is strictly increasing in
ability `a`. -/
theorem externality_foc_mono_a {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a₁ a₂ k h₁ h₂ : ℝ} (hlam : 0 < lam) (ha₂ : 0 < a₂)
    (ha : a₂ < a₁) (hk : 0 < k) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam a₁ k h₁) (e₂ : externalityWorkerFOC f γ' lam a₂ k h₂) :
    h₂ < h₁ := by
  unfold externalityWorkerFOC at e₁ e₂
  have ha₁ : 0 < a₁ := ha₂.trans ha
  by_contra hle
  rw [not_lt] at hle
  have hlt : h₁ / a₁ < h₂ / a₂ := by
    rw [div_lt_div_iff₀ ha₁ ha₂]
    nlinarith
  have h1 := hγ' (show h₁ / a₁ ∈ Ioi 0 from div_pos h₁0 ha₁)
    (show h₂ / a₂ ∈ Ioi 0 from div_pos h₂0 ha₂) hlt
  have h2 := hf.toWeak.wage_monotoneOn (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0)
    (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0) (div_le_div_of_nonneg_left hk.le h₁0 hle)
  have hw : 0 < wage f (k / h₂) := hf.toWeak.wage_pos (div_pos hk h₂0)
  rw [← e₁, ← e₂] at h1
  have : lam * a₂ * wage f (k / h₂) < lam * a₁ * wage f (k / h₂) := by
    have := mul_pos hlam hw
    nlinarith
  have : lam * a₁ * wage f (k / h₂) ≤ lam * a₁ * wage f (k / h₁) :=
    mul_le_mul_of_nonneg_left h2 (mul_pos hlam ha₁).le
  linarith

/-- Acemoglu, MS p. 404: `ĥ(k)` is strictly increasing in the worker's share `λ`; in particular
the planner's `h̄(k)` (the condition with `λ` replaced by `1`) exceeds `ĥ(k)` for `λ < 1`. -/
theorem externality_foc_mono_lam {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam₁ lam₂ a k h₁ h₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam : lam₁ < lam₂) (ha : 0 < a) (hk : 0 < k) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam₁ a k h₁) (e₂ : externalityWorkerFOC f γ' lam₂ a k h₂) :
    h₁ < h₂ := by
  unfold externalityWorkerFOC at e₁ e₂
  by_contra hle
  rw [not_lt] at hle
  have h1 : γ' (h₂ / a) ≤ γ' (h₁ / a) :=
    hγ'.monotoneOn (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha)
      (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha) (div_le_div_of_nonneg_right hle ha.le)
  have h2 := hf.toWeak.wage_monotoneOn (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0)
    (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0) (div_le_div_of_nonneg_left hk.le h₂0 hle)
  have hw : 0 < wage f (k / h₁) := hf.toWeak.wage_pos (div_pos hk h₁0)
  rw [← e₁, ← e₂] at h1
  have : lam₁ * a * wage f (k / h₁) < lam₂ * a * wage f (k / h₁) := by
    have := mul_pos ha hw
    nlinarith
  have : lam₂ * a * wage f (k / h₁) ≤ lam₂ * a * wage f (k / h₂) :=
    mul_le_mul_of_nonneg_left h2 (mul_pos (hlam₁.trans hlam) ha).le
  linarith

end Workers

section Firms

variable {ι : Type*} [Fintype ι]

/-- Acemoglu, (10.38), MS p. 402: an interior optimum `k > 0` of the firm's expected profit
`(1 − λ) Σ_j π_j F(k, h_j) − R k` satisfies `(1 − λ) Σ_j π_j F_k(k, h_j) = R`. -/
theorem externality_firm_foc {f : ℝ → ℝ} (hf : IntensiveTechnology f) {lam R ks : ℝ}
    {π hj : ι → ℝ} (hks : 0 < ks) (hh : ∀ j, 0 < hj j)
    (hmax : ∀ k, 0 < k → (1 - lam) * ∑ j, π j * externalityF f k (hj j) - R * k ≤
      (1 - lam) * ∑ j, π j * externalityF f ks (hj j) - R * ks) :
    (1 - lam) * ∑ j, π j * deriv f (ks / hj j) = R := by
  have hloc : IsLocalMax (fun k => (1 - lam) * ∑ j, π j * externalityF f k (hj j) - R * k) ks := by
    filter_upwards [Ioi_mem_nhds hks] with k hk
    exact hmax k hk
  have hD : HasDerivAt (fun k => (1 - lam) * ∑ j, π j * externalityF f k (hj j) - R * k)
      ((1 - lam) * ∑ j, π j * deriv f (ks / hj j) - R) ks := by
    have hs : HasDerivAt (fun k => ∑ j, π j * externalityF f k (hj j))
        (∑ j, π j * deriv f (ks / hj j)) ks := by
      have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j k => π j * externalityF f k (hj j))
        (A' := fun j => π j * deriv f (ks / hj j)) (x := ks) fun j _ =>
        (externality_hasDerivAt_k (hh j) (hf.differentiable _ (div_pos hks (hh j)))).const_mul
          (π j)
      exact this
    exact ((hs.const_mul (1 - lam)).sub ((hasDerivAt_id' ks).const_mul R)).congr_deriv
      (by ring)
  have := hloc.hasDerivAt_eq_zero hD
  linarith

/-- Acemoglu, MS p. 402: the left side of the firm's condition, `Σ_j π_j F_k(k, h_j)`, is strictly
decreasing in `k` for given `h_j > 0` (weights `π_j > 0`), so all firms choose the same `k̂`. -/
theorem externality_firm_unique [Nonempty ι] {f : ℝ → ℝ} (hf : IntensiveTechnology f)
    {c R k₁ k₂ : ℝ} {π hj : ι → ℝ} (hc : 0 < c) (hπ : ∀ j, 0 < π j) (hh : ∀ j, 0 < hj j)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (e₁ : c * ∑ j, π j * deriv f (k₁ / hj j) = R)
    (e₂ : c * ∑ j, π j * deriv f (k₂ / hj j) = R) : k₁ = k₂ := by
  have hanti : ∀ x y, 0 < x → x < y →
      c * ∑ j, π j * deriv f (y / hj j) < c * ∑ j, π j * deriv f (x / hj j) := by
    intro x y hx hxy
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => mul_lt_mul_of_pos_left ?_ (hπ j)) hc
    exact externality_deriv_strictAnti hf (show x / hj j ∈ Ioi 0 from div_pos hx (hh j))
      (show y / hj j ∈ Ioi 0 from div_pos (hx.trans hxy) (hh j))
      (div_lt_div_of_pos_right hxy (hh j))
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti _ _ hk₁ h
    linarith
  · have := hanti _ _ hk₂ h
    linarith

end Firms

section Equilibrium

variable {ι : Type*} [Fintype ι]

/-- The left side of (10.39) with a general coefficient `c` (`c = 1 − λ` in equilibrium, `c = 1`
for the planner): `k ↦ c Σ_j π_j F_k(k, ĥ_j(k)) = c Σ_j π_j f'(k/ĥ_j(k))`. -/
noncomputable def externalityRate (f : ℝ → ℝ) (c : ℝ) (π : ι → ℝ) (hh : ι → ℝ → ℝ) (k : ℝ) :
    ℝ :=
  c * ∑ j, π j * deriv f (k / hh j k)

/-- Acemoglu, (10.39), MS p. 403 (corrected argument): if every `ĥ_j` solves (10.40) at every
`k > 0`, the left side of (10.39) is strictly decreasing in `k`. The reason is that `k/ĥ_j(k)`
is strictly increasing (`externality_foc_ratio_mono`), not that `ĥ_j` is concave. -/
theorem equation_10_39 [Nonempty ι] {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam c : ℝ} {π a : ι → ℝ} {hh : ι → ℝ → ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hπ : ∀ j, 0 < π j) (ha : ∀ j, 0 < a j) (hpos : ∀ j k, 0 < k → 0 < hh j k)
    (hfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' lam (a j) k (hh j k)) :
    StrictAntiOn (externalityRate f c π hh) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun j _ => mul_lt_mul_of_pos_left ?_ (hπ j)) hc
  exact externality_deriv_strictAnti hf (show x / hh j x ∈ Ioi 0 from div_pos hx' (hpos j x hx'))
    (show y / hh j y ∈ Ioi 0 from div_pos hy' (hpos j y hy'))
    (externality_foc_ratio_mono hf hγ' hlam (ha j) hx' hxy (hpos j x hx') (hpos j y hy')
      (hfoc j x hx') (hfoc j y hy'))

/-- Acemoglu, Proposition 10.3, MS p. 403 (open economy, corrected proof): (i) at most one
`k̂ > 0` satisfies (10.39); (ii) given `k̂`, each `ĥ_i(k̂)` is the unique positive solution of
(10.40); (iii) `ĥ_i` is strictly increasing in `k`; (iv) a lower `R*` gives a strictly higher
`k̂` and strictly higher `ĥ_i(k̂)` for every type. Existence of `k̂` needs range conditions not
stated in the book (an instance: `proposition_10_5`). -/
theorem proposition_10_3 [Nonempty ι] {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam : ℝ} {π a : ι → ℝ} {hh : ι → ℝ → ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) (hπ : ∀ j, 0 < π j) (ha : ∀ j, 0 < a j)
    (hpos : ∀ j k, 0 < k → 0 < hh j k)
    (hfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' lam (a j) k (hh j k)) :
    (∀ R k₁ k₂, 0 < k₁ → 0 < k₂ → externalityRate f (1 - lam) π hh k₁ = R →
      externalityRate f (1 - lam) π hh k₂ = R → k₁ = k₂) ∧
    (∀ j k h, 0 < k → 0 < h → externalityWorkerFOC f γ' lam (a j) k h → h = hh j k) ∧
    (∀ j, StrictMonoOn (hh j) (Ioi 0)) ∧
    (∀ R₁ R₂ k₁ k₂, 0 < k₁ → 0 < k₂ → R₁ < R₂ → externalityRate f (1 - lam) π hh k₁ = R₁ →
      externalityRate f (1 - lam) π hh k₂ = R₂ → k₂ < k₁ ∧ ∀ j, hh j k₂ < hh j k₁) := by
  have hanti := equation_10_39 hf hγ' hlam (by linarith : (0 : ℝ) < 1 - lam) hπ ha hpos hfoc
  have hmono : ∀ j, StrictMonoOn (hh j) (Ioi 0) := fun j x hx y hy hxy =>
    externality_foc_mono_k hf hγ' hlam (ha j) hx hxy (hpos j x hx) (hpos j y hy)
      (hfoc j x hx) (hfoc j y hy)
  refine ⟨fun R k₁ k₂ hk₁ hk₂ e₁ e₂ => hanti.injOn hk₁ hk₂ (e₁.trans e₂.symm),
    fun j k h hk h0 e => externality_foc_unique hf hγ' hlam (ha j) hk h0 (hpos j k hk) e
      (hfoc j k hk), hmono, fun R₁ R₂ k₁ k₂ hk₁ hk₂ hR e₁ e₂ => ?_⟩
  have hlt : k₂ < k₁ := by
    by_contra hle
    rw [not_lt] at hle
    have := hanti.antitoneOn hk₁ hk₂ hle
    linarith
  exact ⟨hlt, fun j => hmono j hk₂ hk₁ hlt⟩

/-- Acemoglu, Proposition 10.3, MS p. 403 (no-activity equilibrium): if `F(0, h) = 0` and
`F(k, 0) = 0` and `γ` is nondecreasing on `[0, ∞)`, then `h = 0` is a best response to `k = 0`
and `k = 0` is a best response to `h_j = 0` for all `j` (with `R > 0`). -/
theorem proposition_10_3_no_activity {F : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {lam a R b : ℝ} {π : ι → ℝ}
    (hF0h : ∀ h, F 0 h = 0) (hFk0 : ∀ k, F k 0 = 0) (hγ : MonotoneOn γ (Ici 0)) (ha : 0 < a)
    (hR : 0 < R) :
    (∀ h, 0 ≤ h → lam * F 0 h + R * b - γ (h / a) ≤ lam * F 0 0 + R * b - γ (0 / a)) ∧
    (∀ k, 0 ≤ k → (1 - lam) * ∑ j, π j * F k 0 - R * k ≤
      (1 - lam) * ∑ j, π j * F 0 0 - R * 0) := by
  refine ⟨fun h hh => ?_, fun k hk => ?_⟩
  · have := hγ (show (0 : ℝ) / a ∈ Ici 0 by simp) (show h / a ∈ Ici 0 from div_nonneg hh ha.le)
      (by rw [zero_div]; exact div_nonneg hh ha.le)
    rw [hF0h, hF0h]
    linarith
  · simp only [hFk0, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hR.le hk

/-- Acemoglu, Proposition 10.4, MS p. 404 (underinvestment): let `h̄_j` solve the planner's
condition (10.40) with `λ` replaced by `1`, and `k̄` solve `Σ_j π_j F_k(k̄, h̄_j(k̄)) = R*`. Then
`h̄_j(k) > ĥ_j(k)` for all `k > 0`, `k̄ > k̂` and `h̄_j(k̄) > ĥ_j(k̂)`. -/
theorem proposition_10_4 [Nonempty ι] {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam R kh kb : ℝ} {π a : ι → ℝ} {hh hb : ι → ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hπ : ∀ j, 0 < π j) (ha : ∀ j, 0 < a j)
    (hpos : ∀ j k, 0 < k → 0 < hh j k)
    (hfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' lam (a j) k (hh j k))
    (hbpos : ∀ j k, 0 < k → 0 < hb j k)
    (hbfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' 1 (a j) k (hb j k))
    (hkh : 0 < kh) (hkb : 0 < kb) (eh : externalityRate f (1 - lam) π hh kh = R)
    (eb : externalityRate f 1 π hb kb = R) :
    (∀ j k, 0 < k → hh j k < hb j k) ∧ kh < kb ∧ ∀ j, hh j kh < hb j kb := by
  have hlt : ∀ j k, 0 < k → hh j k < hb j k := fun j k hk =>
    externality_foc_mono_lam hf hγ' hlam hlam1 (ha j) hk (hpos j k hk) (hbpos j k hk)
      (hfoc j k hk) (hbfoc j k hk)
  have hbanti := equation_10_39 hf hγ' one_pos one_pos hπ ha hbpos hbfoc
  -- the planner's rate exceeds the equilibrium rate at `k̂`
  have hgt : externalityRate f (1 - lam) π hh kh < externalityRate f 1 π hb kh := by
    unfold externalityRate
    have hS : 0 < ∑ j, π j * deriv f (kh / hh j kh) := by
      refine Finset.sum_pos (fun j _ => mul_pos (hπ j) ?_) Finset.univ_nonempty
      exact hf.marginal_positive _ (div_pos hkh (hpos j kh hkh))
    have hle : ∑ j, π j * deriv f (kh / hh j kh) < ∑ j, π j * deriv f (kh / hb j kh) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        mul_lt_mul_of_pos_left ?_ (hπ j)
      exact externality_deriv_strictAnti hf
        (show kh / hb j kh ∈ Ioi 0 from div_pos hkh (hbpos j kh hkh))
        (show kh / hh j kh ∈ Ioi 0 from div_pos hkh (hpos j kh hkh))
        (div_lt_div_of_pos_left hkh (hpos j kh hkh) (hlt j kh hkh))
    nlinarith
  have hk : kh < kb := by
    by_contra hle
    rw [not_lt] at hle
    have := hbanti.antitoneOn hkb hkh hle
    linarith
  refine ⟨hlt, hk, fun j => (hlt j kh hkh).trans ?_⟩
  exact externality_foc_mono_k hf hγ' one_pos (ha j) hkh hk (hbpos j kh hkh) (hbpos j kb hkb)
    (hbfoc j kh hkh) (hbfoc j kb hkb)

end Equilibrium

section Instances

/-- The Cobb–Douglas wage `w(u) = (1 − α) u^α` for `f(u) = u^α`. -/
theorem externality_cobbDouglas_wage {α u : ℝ} (hu : 0 < u) :
    wage (fun y => y ^ α) u = (1 - α) * u ^ α := by
  have := warmGlow_cobbDouglas_foc (α := α) one_pos hu
  simpa using this

/-- Non-vacuity of the hypotheses of `equation_10_39` and `proposition_10_3`: with `f(u) = u^α`
and `γ(e) = e²/2` (`γ' = id`), `ĥ(k) = (λ a² (1 − α) k^α)^{1/(1+α)}` solves (10.40) at every
`k > 0`. -/
theorem externality_cobbDouglas_foc {α lam a k : ℝ} (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (ha : 0 < a) (hk : 0 < k) :
    0 < (lam * a ^ 2 * (1 - α) * k ^ α) ^ (1 + α)⁻¹ ∧
      externalityWorkerFOC (fun y => y ^ α) id lam a k
        ((lam * a ^ 2 * (1 - α) * k ^ α) ^ (1 + α)⁻¹) := by
  have hkα := Real.rpow_pos_of_pos hk α
  have hc : 0 < lam * a ^ 2 * (1 - α) * k ^ α := by
    have : 0 < 1 - α := by linarith
    positivity
  set h := (lam * a ^ 2 * (1 - α) * k ^ α) ^ (1 + α)⁻¹ with hdef
  have hh : 0 < h := Real.rpow_pos_of_pos hc _
  refine ⟨hh, ?_⟩
  have e1 : h ^ (1 + α) = lam * a ^ 2 * (1 - α) * k ^ α :=
    Real.rpow_inv_rpow hc.le (by linarith)
  have e2 : h ^ (1 + α) = h * h ^ α := by rw [Real.rpow_add hh, Real.rpow_one]
  have hhα := Real.rpow_pos_of_pos hh α
  have key : h * h ^ α = lam * a ^ 2 * (1 - α) * k ^ α := by rw [← e2, e1]
  unfold externalityWorkerFOC
  rw [externality_cobbDouglas_wage (div_pos hk hh), Real.div_rpow hk.le hh.le]
  simp only [id]
  field_simp
  linarith [key]

/-- The marginal cost `γ'(e) = e/√(1+e²)` of `γ(e) = √(1+e²)` is strictly increasing on `(0, ∞)`. -/
theorem externality_sqrtCost_strictMono :
    StrictMonoOn (fun e : ℝ => e / Real.sqrt (1 + e ^ 2)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have ht2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + y ^ 2 by positivity)
  simp only
  rw [div_lt_div_iff₀ hs ht]
  by_contra hle
  rw [not_lt] at hle
  have hy' : 0 < y := hx'.trans hxy
  have h1 : 0 ≤ y * Real.sqrt (1 + x ^ 2) := by positivity
  have h2 := mul_le_mul hle hle h1 (by positivity)
  nlinarith [mul_pos hx' hy', mul_pos (sub_pos.mpr hxy) (add_pos hx' hy')]

/-- `γ(e) = √(1+e²)` has derivative `e/√(1+e²)`. -/
theorem externality_sqrtCost_hasDerivAt (e : ℝ) :
    HasDerivAt (fun e : ℝ => Real.sqrt (1 + e ^ 2)) (e / Real.sqrt (1 + e ^ 2)) e := by
  have hpos : (0 : ℝ) < 1 + e ^ 2 := by positivity
  have h : HasDerivAt (fun e : ℝ => Real.sqrt (1 + e ^ 2))
      (1 / (2 * Real.sqrt (1 + e ^ 2)) * ((2 : ℕ) * e ^ (2 - 1))) e := by
    have := (Real.hasDerivAt_sqrt hpos.ne').comp e ((hasDerivAt_pow 2 e).const_add 1)
    exact this
  refine h.congr_deriv ?_
  have : Real.sqrt (1 + e ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  push_cast
  field_simp

/-- `γ(e) = √(1+e²)` is strictly convex on `[0, ∞)`. -/
theorem externality_sqrtCost_strictConvex :
    StrictConvexOn ℝ (Ici 0) (fun e : ℝ => Real.sqrt (1 + e ^ 2)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) (by fun_prop) ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(externality_sqrtCost_hasDerivAt x).deriv, (externality_sqrtCost_hasDerivAt y).deriv]
  exact externality_sqrtCost_strictMono hx hy hxy

/-- In the counterexample (`f(u) = u^{1/2}`, `λ = 1/2`, `a = 1`, `γ' (e) = e/√(1+e²)`), the
condition (10.40) at `(k, h)` is equivalent to the polynomial identity `k (1 + h²) = 16 h³`. -/
theorem externality_sqrt_foc_iff {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2)) (1 / 2) 1
      k h → k * (1 + h ^ 2) = 16 * h ^ 3 := by
  intro e
  unfold externalityWorkerFOC at e
  rw [externality_cobbDouglas_wage (div_pos hk hh), div_one, ← Real.sqrt_eq_rpow] at e
  simp only at e
  have hq : 0 ≤ k / h := (div_pos hk hh).le
  have h1 : (0 : ℝ) ≤ 1 + h ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have e' : Real.sqrt (k / h) * Real.sqrt (1 + h ^ 2) = 4 * h := by
    field_simp at e
    linarith
  have h3 : k / h * (1 + h ^ 2) = 16 * h ^ 2 := by
    rw [← Real.sq_sqrt hq, ← Real.sq_sqrt h1]
    calc Real.sqrt (k / h) ^ 2 * Real.sqrt (1 + h ^ 2) ^ 2
        = (Real.sqrt (k / h) * Real.sqrt (1 + h ^ 2)) ^ 2 := by ring
      _ = 16 * h ^ 2 := by rw [e']; ring
  field_simp at h3
  linarith

/-- Acemoglu, proof of Proposition 10.3, MS p. 403, as printed: "since `γ` is strictly convex,
`ĥ_i(k)` is strictly concave" is false. With `F(k, h) = √(k h)` (Cobb–Douglas, Assumptions 1–2),
`λ = 1/2`, `a = 1` and the strictly convex `γ(e) = √(1+e²)`, the solutions of (10.40) at
`k = 128/5, 216/5, 1024/17` are `h = 2, 3, 4`, and no function through these three points is
concave. (The conclusion of the proposition survives: see `equation_10_39`.) -/
theorem proposition_10_3_concavity_printed_false :
    StrictConvexOn ℝ (Ici 0) (fun e : ℝ => Real.sqrt (1 + e ^ 2)) ∧
    (∀ e, HasDerivAt (fun e : ℝ => Real.sqrt (1 + e ^ 2)) (e / Real.sqrt (1 + e ^ 2)) e) ∧
    (∃ hh : ℝ → ℝ, ∀ k ∈ ({128 / 5, 216 / 5, 1024 / 17} : Set ℝ), 0 < hh k ∧
      externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2))
        (1 / 2) 1 k (hh k)) ∧
    ∀ hh : ℝ → ℝ, (∀ k ∈ ({128 / 5, 216 / 5, 1024 / 17} : Set ℝ), 0 < hh k ∧
      externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2))
        (1 / 2) 1 k (hh k)) → ¬ ConcaveOn ℝ (Ioi 0) hh := by
  -- the three solutions
  have sol : ∀ k h : ℝ, 0 < k → 0 < h → k * (1 + h ^ 2) = 16 * h ^ 3 →
      externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2))
        (1 / 2) 1 k h := by
    intro k h hk hh e
    unfold externalityWorkerFOC
    rw [externality_cobbDouglas_wage (div_pos hk hh), div_one, ← Real.sqrt_eq_rpow]
    have hk' : k = 16 * h ^ 3 / (1 + h ^ 2) := by
      field_simp
      linarith
    have hq : k / h = (4 * h / Real.sqrt (1 + h ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hk']
      field_simp
      ring
    rw [hq, Real.sqrt_sq (by positivity)]
    have hs : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
    ring
  refine ⟨externality_sqrtCost_strictConvex, externality_sqrtCost_hasDerivAt, ?_, ?_⟩
  · refine ⟨fun k => if k = 128 / 5 then 2 else if k = 216 / 5 then 3 else 4, ?_⟩
    intro k hk
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨by norm_num, by simpa using sol (128 / 5) 2 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, by simpa using sol (216 / 5) 3 (by norm_num) (by norm_num) (by norm_num)⟩
    · refine ⟨by norm_num, ?_⟩
      have := sol (1024 / 17) 4 (by norm_num) (by norm_num) (by norm_num)
      simpa [show (1024 / 17 : ℝ) ≠ 128 / 5 by norm_num, show (1024 / 17 : ℝ) ≠ 216 / 5 by norm_num]
        using this
  · intro hh hfoc hconc
    have p1 := hfoc (128 / 5) (by simp)
    have p2 := hfoc (216 / 5) (by simp)
    have p3 := hfoc (1024 / 17) (by simp)
    have q1 := externality_sqrt_foc_iff (by norm_num) p1.1 p1.2
    have q2 := externality_sqrt_foc_iff (by norm_num) p2.1 p2.2
    have q3 := externality_sqrt_foc_iff (by norm_num) p3.1 p3.2
    have hp1 := p1.1
    have hp2 := p2.1
    have hp3 := p3.1
    have v1 : hh (128 / 5) = 2 := by
      nlinarith [sq_nonneg (hh (128 / 5)), sq_nonneg (hh (128 / 5) - 2)]
    have v2 : hh (216 / 5) = 3 := by
      nlinarith [sq_nonneg (hh (216 / 5)), sq_nonneg (hh (216 / 5) - 3)]
    have v3 : hh (1024 / 17) = 4 := by
      nlinarith [sq_nonneg (hh (1024 / 17)), sq_nonneg (hh (1024 / 17) - 4)]
    have := hconc.2 (show (128 / 5 : ℝ) ∈ Ioi 0 by norm_num)
      (show (1024 / 17 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 181 / 368 by norm_num)
      (show (0 : ℝ) ≤ 187 / 368 by norm_num) (by norm_num)
    rw [show (181 / 368 : ℝ) • (128 / 5 : ℝ) + (187 / 368 : ℝ) • (1024 / 17 : ℝ) = 216 / 5 by
      norm_num, smul_eq_mul, smul_eq_mul, v1, v2, v3] at this
    norm_num at this

end Instances

section OutputAndBalance

/-- The equilibrium capital–skill ratio `u(λ) = ((1 − λ) α / R)^{1/(1−α)}` in the one-type
Cobb–Douglas economy (from the firm's condition `(1 − λ) α u^{α−1} = R`). -/
noncomputable def externalityRatio (α R lam : ℝ) : ℝ := ((1 - lam) * α / R) ^ (1 / (1 - α))

/-- Equilibrium output `Y(λ) = h f(u) = λ a² (1 − α) u(λ)^{2α}` in the one-type Cobb–Douglas
economy with `γ(e) = e²/2` (Proposition 10.5). -/
noncomputable def externalityOutput (α a R lam : ℝ) : ℝ :=
  lam * a ^ 2 * (1 - α) * (externalityRatio α R lam ^ α * externalityRatio α R lam ^ α)

/-- Acemoglu, Proposition 10.5 and Exercise 10.19, MS p. 404 (one type of worker, `f(u) = u^α`,
`γ(e) = e²/2`): (i) for every `λ ∈ (0, 1)` there is a positive-activity equilibrium and every
positive-activity equilibrium has output `Y(λ)`; (ii) `Y(0) = Y(1) = 0`; (iii) some
`λ* ∈ (0, 1)` maximises `Y` on `[0, 1]`. -/
theorem proposition_10_5 {α a R : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hR : 0 < R) :
    (∀ lam ∈ Ioo (0 : ℝ) 1,
      (∃ k h, 0 < k ∧ 0 < h ∧ externalityWorkerFOC (fun y => y ^ α) id lam a k h ∧
        (1 - lam) * deriv (fun y => y ^ α) (k / h) = R ∧
        externalityF (fun y => y ^ α) k h = externalityOutput α a R lam) ∧
      ∀ k h, 0 < k → 0 < h → externalityWorkerFOC (fun y => y ^ α) id lam a k h →
        (1 - lam) * deriv (fun y => y ^ α) (k / h) = R →
        externalityF (fun y => y ^ α) k h = externalityOutput α a R lam) ∧
    externalityOutput α a R 0 = 0 ∧ externalityOutput α a R 1 = 0 ∧
    ∃ lams ∈ Ioo (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
      externalityOutput α a R lam ≤ externalityOutput α a R lams := by
  have hf : IntensiveTechnology (fun y : ℝ => y ^ α) := by
    obtain ⟨he, ht⟩ := example_2_1_intensive hα hα1 one_pos
    rw [he] at ht
    simp only [one_mul] at ht
    exact IntensiveTechnology.of_technology ht
  have h1α : 0 < 1 - α := by linarith
  have hp : 0 < 1 / (1 - α) := by positivity
  have hdu : ∀ u, 0 < u → deriv (fun y : ℝ => y ^ α) u = α * u ^ (α - 1) := fun u hu =>
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hu.ne')).deriv
  -- the firm's condition holds at `u(λ)`
  have hfirm : ∀ lam, lam < 1 → 0 < externalityRatio α R lam ∧
      (1 - lam) * deriv (fun y : ℝ => y ^ α) (externalityRatio α R lam) = R := by
    intro lam hl
    have hc : 0 < (1 - lam) * α / R := by
      have : 0 < 1 - lam := by linarith
      positivity
    have hu : 0 < externalityRatio α R lam := Real.rpow_pos_of_pos hc _
    refine ⟨hu, ?_⟩
    rw [hdu _ hu, externalityRatio, ← Real.rpow_mul hc.le,
      show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
    have : 1 - lam ≠ 0 := by linarith
    field_simp
  have hr1 : externalityRatio α R 1 = 0 := by
    rw [externalityRatio, sub_self, zero_mul, zero_div, Real.zero_rpow hp.ne']
  have h1 : externalityOutput α a R 1 = 0 := by
    rw [externalityOutput, hr1, Real.zero_rpow hα.ne']
    ring
  refine ⟨fun lam ⟨hl0, hl1⟩ => ⟨?_, ?_⟩, ?_, h1, ?_⟩
  · obtain ⟨hu, hfoc⟩ := hfirm lam hl1
    set u := externalityRatio α R lam
    have huα := Real.rpow_pos_of_pos hu α
    set h := lam * a ^ 2 * (1 - α) * u ^ α with hhdef
    have hh : 0 < h := by positivity
    have hku : u * h / h = u := by field_simp
    refine ⟨u * h, h, mul_pos hu hh, hh, ?_, by rw [hku]; exact hfoc, ?_⟩
    · unfold externalityWorkerFOC
      rw [hku, externality_cobbDouglas_wage hu]
      simp only [id, hhdef]
      field_simp
    · unfold externalityF externalityOutput
      rw [hku, hhdef]
      ring
  · intro k h hk hh hw hfi
    obtain ⟨hu, hfoc⟩ := hfirm lam hl1
    have hl : 0 < 1 - lam := by linarith
    have hkh : k / h = externalityRatio α R lam := by
      refine (externality_deriv_strictAnti hf).injOn (show k / h ∈ Ioi 0 from div_pos hk hh)
        (show externalityRatio α R lam ∈ Ioi 0 from hu) ?_
      have := hfi.trans hfoc.symm
      exact mul_left_cancel₀ hl.ne' this
    unfold externalityWorkerFOC at hw
    rw [hkh, externality_cobbDouglas_wage hu] at hw
    simp only [id] at hw
    have hhv : h = lam * a ^ 2 * (1 - α) * externalityRatio α R lam ^ α := by
      field_simp at hw
      linarith
    unfold externalityF externalityOutput
    rw [hkh, hhv]
    ring
  · simp [externalityOutput]
  · have hcont : ContinuousOn (externalityOutput α a R) (Icc 0 1) := by
      have hb : ContinuousOn (fun lam : ℝ => (1 - lam) * α / R) (Icc 0 1) := by fun_prop
      have hu : ContinuousOn (externalityRatio α R) (Icc 0 1) :=
        hb.rpow_const fun _ _ => Or.inr hp.le
      have huα : ContinuousOn (fun lam => externalityRatio α R lam ^ α) (Icc 0 1) :=
        hu.rpow_const fun _ _ => Or.inr hα.le
      unfold externalityOutput
      have hl : ContinuousOn (fun lam : ℝ => lam * a ^ 2 * (1 - α)) (Icc 0 1) := by fun_prop
      exact (hl.mul (huα.mul huα)).congr fun x _ => rfl
    obtain ⟨lams, hlams, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      hcont
    have hhalf : 0 < externalityOutput α a R (1 / 2) := by
      have hu := (hfirm (1 / 2) (by norm_num)).1
      have := Real.rpow_pos_of_pos hu α
      unfold externalityOutput
      positivity
    have hge : externalityOutput α a R (1 / 2) ≤ externalityOutput α a R lams :=
      hmax (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    have h0 : externalityOutput α a R 0 = 0 := by simp [externalityOutput]
    refine ⟨lams, ⟨lt_of_le_of_ne hlams.1 ?_, lt_of_le_of_ne hlams.2 ?_⟩,
      fun lam hlam => hmax hlam⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith

/-- Acemoglu, Proposition 10.5, MS p. 404 (endpoints, any technology): with `γ' = id`, at
`λ = 0` no worker invests (`h > 0` violates (10.40)), and at `λ = 1` no firm invests (the firm's
condition `(1 − λ) F_k = R > 0` fails); only the no-activity equilibrium, with zero output,
remains. -/
theorem proposition_10_5_endpoints {f : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∀ k h, 0 < h → ¬ externalityWorkerFOC f id 0 a k h) ∧
      ∀ k h, ¬ (1 - 1) * deriv f (k / h) = R := by
  refine ⟨fun k h hh e => ?_, fun k h e => ?_⟩
  · unfold externalityWorkerFOC at e
    simp only [zero_mul, id] at e
    have := div_pos hh ha
    linarith
  · simp only [sub_self, zero_mul] at e
    linarith

/-- Acemoglu, Exercise 10.19, MS p. 416: Proposition 10.5 (see `proposition_10_5`). -/
theorem exercise_10_19 {α a R : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hR : 0 < R) :
    externalityOutput α a R 0 = 0 ∧ externalityOutput α a R 1 = 0 ∧
    ∃ lams ∈ Ioo (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
      externalityOutput α a R lam ≤ externalityOutput α a R lams :=
  (proposition_10_5 hα hα1 ha hR).2

/-- Acemoglu, (10.41), MS p. 406: with two types (fraction `χ` of ability `a₁`, `1 − χ` of
ability `a₂`) the left side of (10.39) is
`(1 − λ)[χ F_k(k̂, ĥ₁(k̂)) + (1 − χ) F_k(k̂, ĥ₂(k̂))]`. -/
theorem equation_10_41 (f : ℝ → ℝ) (c χ k : ℝ) (h₁ h₂ : ℝ → ℝ) :
    externalityRate f c ![χ, 1 - χ] ![h₁, h₂] k =
      c * (χ * deriv f (k / h₁ k) + (1 - χ) * deriv f (k / h₂ k)) := by
  simp [externalityRate, Fin.sum_univ_two]

/-- Acemoglu, Proposition 10.6 and (10.41)–(10.42), MS pp. 405–406: with two types
`a₂ < a₁`, (i) `ĥ₂(k) < ĥ₁(k)`; and if the fraction of high-ability workers rises from `χ` to
`χ'`, then (ii) `k̂` rises, and (iii) type-2 workers invest more and their earnings
`λ F(k̂, ĥ₂(k̂))` rise: a human capital externality through firms' capital choice. -/
theorem proposition_10_6 {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a₁ a₂ χ χ' R k k' : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hχ : 0 < χ)
    (hχχ : χ < χ') (hχ' : χ' < 1) (hp₁ : ∀ k, 0 < k → 0 < h₁ k) (hp₂ : ∀ k, 0 < k → 0 < h₂ k)
    (hf₁ : ∀ k, 0 < k → externalityWorkerFOC f γ' lam a₁ k (h₁ k))
    (hf₂ : ∀ k, 0 < k → externalityWorkerFOC f γ' lam a₂ k (h₂ k)) (hk : 0 < k) (hk' : 0 < k')
    (e : externalityRate f (1 - lam) ![χ, 1 - χ] ![h₁, h₂] k = R)
    (e' : externalityRate f (1 - lam) ![χ', 1 - χ'] ![h₁, h₂] k' = R) :
    (∀ x, 0 < x → h₂ x < h₁ x) ∧ k < k' ∧ h₂ k < h₂ k' ∧
      lam * externalityF f k (h₂ k) < lam * externalityF f k' (h₂ k') := by
  have hlt : ∀ x, 0 < x → h₂ x < h₁ x := fun x hx =>
    externality_foc_mono_a hf hγ' hlam ha₂ ha hx (hp₁ x hx) (hp₂ x hx) (hf₁ x hx) (hf₂ x hx)
  have ha₁ : 0 < a₁ := ha₂.trans ha
  have hanti := equation_10_39 (ι := Fin 2) hf hγ' hlam (by linarith : (0 : ℝ) < 1 - lam)
    (π := ![χ', 1 - χ']) (a := ![a₁, a₂]) (hh := ![h₁, h₂])
    (fun j => by fin_cases j <;> simp <;> linarith)
    (fun j => by fin_cases j <;> simp <;> linarith)
    (fun j x hx => by fin_cases j <;> simp [hp₁ x hx, hp₂ x hx])
    (fun j x hx => by fin_cases j <;> simp [hf₁ x hx, hf₂ x hx])
  -- at `k`, the rate under `χ'` exceeds the rate under `χ`
  have hgt : externalityRate f (1 - lam) ![χ, 1 - χ] ![h₁, h₂] k <
      externalityRate f (1 - lam) ![χ', 1 - χ'] ![h₁, h₂] k := by
    rw [equation_10_41, equation_10_41]
    have hd := externality_deriv_strictAnti hf (show k / h₁ k ∈ Ioi 0 from div_pos hk (hp₁ k hk))
      (show k / h₂ k ∈ Ioi 0 from div_pos hk (hp₂ k hk))
      (div_lt_div_of_pos_left hk (hp₂ k hk) (hlt k hk))
    have h1l : 0 < 1 - lam := by linarith
    have := mul_pos (mul_pos h1l (sub_pos.mpr hχχ)) (sub_pos.mpr hd)
    nlinarith
  have hkk : k < k' := by
    by_contra hle
    rw [not_lt] at hle
    have := hanti.antitoneOn hk' hk hle
    linarith
  have hh₂ : h₂ k < h₂ k' := externality_foc_mono_k hf hγ' hlam ha₂ hk hkk (hp₂ k hk)
    (hp₂ k' hk') (hf₂ k hk) (hf₂ k' hk')
  refine ⟨hlt, hkk, hh₂, mul_lt_mul_of_pos_left ?_ hlam⟩
  calc externalityF f k (h₂ k) < externalityF f k' (h₂ k) :=
        externality_F_strictMono_k hf (hp₂ k hk) (show k ∈ Ici 0 from hk.le)
          (show k' ∈ Ici 0 from hk'.le) hkk
    _ < externalityF f k' (h₂ k') :=
        externality_F_strictMono_h hf hk' (hp₂ k hk) (hp₂ k' hk') hh₂

/-- `F(k, h) > 0` for `k, h > 0`. -/
theorem externality_F_pos {f : ℝ → ℝ} (hf : IntensiveTechnology f) {k h : ℝ} (hk : 0 < k)
    (hh : 0 < h) : 0 < externalityF f k h := by
  have := warmGlow_f_strictMono hf (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ))
    (show k / h ∈ Ici 0 from (div_pos hk hh).le) (div_pos hk hh)
  exact mul_pos hh (lt_of_le_of_lt hf.zero_nonneg this)

/-- Acemoglu, Exercise 10.18, MS p. 416 (closed economy, two types): with this period's capital
`k̂ > 0` predetermined by bequests, a rise in the ability `a₁` of type 1 raises type-1 human
capital and current output `Y = χ F(k̂, h₁) + (1 − χ) F(k̂, h₂)`; next period's capital
`(1 − η) Y` (aggregate bequests) is then higher, and type-2 workers invest more next period: a
dynamic externality. (Only this claim of the exercise is formalised.) -/
theorem exercise_10_18 {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a₁ a₁' a₂ χ η k x x' : ℝ} {h₂ : ℝ → ℝ}
    (hlam : 0 < lam) (ha₁ : 0 < a₁) (ha : a₁ < a₁') (hχ : 0 < χ) (hχ1 : χ < 1) (hη1 : η < 1)
    (hk : 0 < k) (hx : 0 < x) (hx' : 0 < x') (ex : externalityWorkerFOC f γ' lam a₁ k x)
    (ex' : externalityWorkerFOC f γ' lam a₁' k x') (ha₂ : 0 < a₂)
    (hp₂ : ∀ k, 0 < k → 0 < h₂ k) (hf₂ : ∀ k, 0 < k → externalityWorkerFOC f γ' lam a₂ k (h₂ k)) :
    x < x' ∧
      χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k) <
        χ * externalityF f k x' + (1 - χ) * externalityF f k (h₂ k) ∧
      h₂ ((1 - η) * (χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k))) <
        h₂ ((1 - η) * (χ * externalityF f k x' + (1 - χ) * externalityF f k (h₂ k))) := by
  have hxx : x < x' := externality_foc_mono_a hf hγ' hlam ha₁ ha hk hx' hx ex' ex
  have hF : externalityF f k x < externalityF f k x' := externality_F_strictMono_h hf hk hx hx' hxx
  have hY : χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k) <
      χ * externalityF f k x' + (1 - χ) * externalityF f k (h₂ k) := by
    have := mul_lt_mul_of_pos_left hF hχ
    linarith
  have hY0 : 0 < χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k) := by
    have := externality_F_pos hf hk hx
    have := externality_F_pos hf hk (hp₂ k hk)
    have : 0 < 1 - χ := by linarith
    positivity
  have hs : 0 < 1 - η := by linarith
  refine ⟨hxx, hY, ?_⟩
  have hk1 := mul_pos hs hY0
  have hk2 := mul_pos hs (hY0.trans hY)
  exact externality_foc_mono_k hf hγ' hlam ha₂ hk1 (mul_lt_mul_of_pos_left hY hs)
    (hp₂ _ hk1) (hp₂ _ hk2) (hf₂ _ hk1) (hf₂ _ hk2)

end OutputAndBalance

end Acemoglu.HumanCapital

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Nelson–Phelps model of human capital (Acemoglu, §10.8)

Acemoglu, *Introduction to Modern Economic Growth*, §10.8 (MS pp. 408–411). Output is
`Y = A L` (10.43); the frontier grows at rate `g_F`, `A_F' = g_F A_F`; technology in use follows
`A' = g A + φ(h) A_F` with `g < g_F`.

* Frontier `A_F(t) = A_F(0) e^{g_F t}`: `nelsonPhelps_frontier`.
* Corrected solution (MS p. 410) `A(t) = (A(0) − C) e^{gt} + C e^{g_F t}`,
  `C = φ(h) A_F(0)/(g_F − g)`: `nelsonPhelps_solution_hasDerivAt` (it solves the equation),
  `nelsonPhelps_solution` (every solution has this form). The printed coefficient
  `A(0)/g − C` is false: `nelsonPhelps_solution_printed_false`.
* `A(t)/A_F(t) → φ(h)/(g_F − g)`: `nelsonPhelps_ratio_tendsto`.
* Higher `φ(h)` gives faster growth: `nelsonPhelps_growth_rate_strictMono` (the growth rate
  `A'(t)/A(t)` at each `t > 0` is strictly increasing in `φ`), `nelsonPhelps_level_strictMono`
  (the level `A(t)`, `t > 0`).
* The two polar cases of `φ`: `nelsonPhelps_phi_zero` (`φ(h) = 0`: `A` grows at rate `g`) and
  `nelsonPhelps_phi_full` (`φ(h) = g_F − g`: `A(t)/A_F(t) → 1`).
-/

namespace Acemoglu.HumanCapital

open Set Filter Topology Acemoglu.DifferentialEquations

section NelsonPhelps

/-- The corrected Nelson–Phelps solution `(A(0) − C) e^{gt} + C e^{g_F t}` with
`C = φ A_F(0)/(g_F − g)` (Acemoglu, MS p. 410). -/
noncomputable def nelsonPhelpsPath (g gF φ AF0 A0 t : ℝ) : ℝ :=
  (A0 - φ * AF0 / (gF - g)) * Real.exp (g * t) + φ * AF0 / (gF - g) * Real.exp (gF * t)

/-- Acemoglu, §10.8, MS p. 409: the frontier `A_F' = g_F A_F` is `A_F(t) = A_F(0) e^{g_F t}`
(Appendix B, `equation_B_6_unique`). -/
theorem nelsonPhelps_frontier {gF : ℝ} {AF : ℝ → ℝ} (hAF : ∀ t, HasDerivAt AF (gF * AF t) t)
    (t : ℝ) : AF t = AF 0 * Real.exp (gF * t) :=
  equation_B_6_unique gF AF hAF t

/-- Acemoglu, §10.8, MS p. 410 (corrected): the path `nelsonPhelpsPath` solves
`A' = g A + φ A_F(0) e^{g_F t}` and starts at `A(0)`. -/
theorem nelsonPhelps_solution_hasDerivAt {g gF : ℝ} (hg : g ≠ gF) (φ AF0 A0 t : ℝ) :
    HasDerivAt (nelsonPhelpsPath g gF φ AF0 A0)
      (g * nelsonPhelpsPath g gF φ AF0 A0 t + φ * AF0 * Real.exp (gF * t)) t ∧
      nelsonPhelpsPath g gF φ AF0 A0 0 = A0 := by
  have hne : gF - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  refine ⟨?_, by simp [nelsonPhelpsPath]⟩
  have h1 := equation_B_6 g (A0 - φ * AF0 / (gF - g)) t
  have h2 := equation_B_6 gF (φ * AF0 / (gF - g)) t
  refine (h1.add h2).congr_deriv ?_
  unfold nelsonPhelpsPath
  field_simp
  ring

/-- Acemoglu, §10.8, MS p. 410 (corrected): every solution of `A' = g A + φ A_F` with
`A_F' = g_F A_F`, `g ≠ g_F`, is `A(t) = (A(0) − C) e^{gt} + C e^{g_F t}`,
`C = φ A_F(0)/(g_F − g)`. -/
theorem nelsonPhelps_solution {g gF φ : ℝ} (hg : g ≠ gF) {A AF : ℝ → ℝ}
    (hAF : ∀ t, HasDerivAt AF (gF * AF t) t) (hA : ∀ t, HasDerivAt A (g * A t + φ * AF t) t)
    (t : ℝ) : A t = nelsonPhelpsPath g gF φ (AF 0) (A 0) t := by
  set P := nelsonPhelpsPath g gF φ (AF 0) (A 0)
  have hD : ∀ s, HasDerivAt (fun s => A s - P s) (g * (A s - P s)) s := by
    intro s
    refine ((hA s).sub (nelsonPhelps_solution_hasDerivAt hg φ (AF 0) (A 0) s).1).congr_deriv ?_
    rw [nelsonPhelps_frontier hAF s]
    ring
  have h := equation_B_6_unique g _ hD t
  have hP0 : P 0 = A 0 := (nelsonPhelps_solution_hasDerivAt hg φ (AF 0) (A 0) 0).2
  simp only [hP0, sub_self, zero_mul] at h
  linarith

/-- Acemoglu, §10.8, MS p. 410, as printed: the coefficient of `e^{gt}` is printed
`A(0)/g − φ A_F(0)/(g_F − g)`. This path does not start at `A(0)`: with `g = 1/100`,
`g_F = 2/100`, `A(0) = 1/2` it starts at `50`, so the printed formula is not the solution. -/
theorem nelsonPhelps_solution_printed_false :
    ¬ ∀ g gF φ AF0 A0 : ℝ, g < gF →
      (A0 / g - φ * AF0 / (gF - g)) * Real.exp (g * 0) +
        φ * AF0 / (gF - g) * Real.exp (gF * 0) = A0 := by
  intro h
  have := h (1 / 100) (2 / 100) 0 1 (1 / 2) (by norm_num)
  norm_num at this

/-- Acemoglu, §10.8, MS p. 410: with `g < g_F`, `A(t)/A_F(t) → φ(h)/(g_F − g)`. -/
theorem nelsonPhelps_ratio_tendsto {g gF φ : ℝ} (hg : g < gF) {A AF : ℝ → ℝ}
    (hAF : ∀ t, HasDerivAt AF (gF * AF t) t) (hAF0 : 0 < AF 0)
    (hA : ∀ t, HasDerivAt A (g * A t + φ * AF t) t) :
    Tendsto (fun t => A t / AF t) atTop (𝓝 (φ / (gF - g))) := by
  have hne : gF - g ≠ 0 := (sub_pos.mpr hg).ne'
  have heq : ∀ t, A t / AF t =
      (A 0 - φ * AF 0 / (gF - g)) / AF 0 * Real.exp ((g - gF) * t) + φ / (gF - g) := by
    intro t
    rw [nelsonPhelps_solution hg.ne hAF hA t, nelsonPhelps_frontier hAF t, nelsonPhelpsPath,
      show (g - gF) * t = g * t - gF * t by ring, Real.exp_sub]
    field_simp
  simp only [heq]
  have he : Tendsto (fun t => Real.exp ((g - gF) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hg))
  have := (he.const_mul ((A 0 - φ * AF 0 / (gF - g)) / AF 0)).add_const (φ / (gF - g))
  simpa using this

/-- Acemoglu, §10.8, MS p. 410 ("the growth rate of `A(t)` is faster when `φ(h)` is higher"):
for `t > 0`, `A(0) > 0`, `A_F(0) > 0`, `g < g_F`, the growth rate `A'(t)/A(t) =
g + φ A_F(0) e^{g_F t}/A(t)` of the solution is strictly increasing in `φ ≥ 0`. -/
theorem nelsonPhelps_growth_rate_strictMono {g gF AF0 A0 t : ℝ} (hg : g < gF) (hAF0 : 0 < AF0)
    (hA0 : 0 < A0) (ht : 0 < t) :
    StrictMonoOn (fun φ => g + φ * AF0 * Real.exp (gF * t) / nelsonPhelpsPath g gF φ AF0 A0 t)
      (Ici 0) := by
  have hd : 0 < gF - g := sub_pos.mpr hg
  have hD : 0 < (Real.exp (gF * t) - Real.exp (g * t)) / (gF - g) :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hd
  have hpath : ∀ φ, nelsonPhelpsPath g gF φ AF0 A0 t =
      A0 * Real.exp (g * t) + φ * AF0 * ((Real.exp (gF * t) - Real.exp (g * t)) / (gF - g)) := by
    intro φ
    unfold nelsonPhelpsPath
    field_simp
    ring
  intro φ₁ h₁ φ₂ h₂ hlt
  have h₁' : (0 : ℝ) ≤ φ₁ := h₁
  simp only [hpath]
  set D := (Real.exp (gF * t) - Real.exp (g * t)) / (gF - g)
  have he := Real.exp_pos (g * t)
  have hF := Real.exp_pos (gF * t)
  have hp1 : 0 < A0 * Real.exp (g * t) + φ₁ * AF0 * D := by positivity
  have hp2 : 0 < A0 * Real.exp (g * t) + φ₂ * AF0 * D := by
    have : 0 ≤ φ₂ := h₁'.trans hlt.le
    positivity
  rw [add_lt_add_iff_left, div_lt_div_iff₀ hp1 hp2]
  have : 0 < (φ₂ - φ₁) * AF0 * Real.exp (gF * t) * (A0 * Real.exp (g * t)) := by
    have := sub_pos.mpr hlt
    positivity
  nlinarith

/-- Acemoglu, §10.8, MS p. 410: for `t > 0` and `g < g_F`, the level `A(t)` is strictly
increasing in `φ`. -/
theorem nelsonPhelps_level_strictMono {g gF AF0 A0 t : ℝ} (hg : g < gF) (hAF0 : 0 < AF0)
    (ht : 0 < t) : StrictMono (fun φ => nelsonPhelpsPath g gF φ AF0 A0 t) := by
  have hd : 0 < gF - g := sub_pos.mpr hg
  have hD : 0 < (Real.exp (gF * t) - Real.exp (g * t)) / (gF - g) :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hd
  intro φ₁ φ₂ hlt
  have hpath : ∀ φ, nelsonPhelpsPath g gF φ AF0 A0 t =
      A0 * Real.exp (g * t) + φ * AF0 * ((Real.exp (gF * t) - Real.exp (g * t)) / (gF - g)) := by
    intro φ
    unfold nelsonPhelpsPath
    field_simp
    ring
  simp only [hpath, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hAF0) hD

/-- Acemoglu, §10.8, MS p. 409: with no human capital, `φ(0) = 0`, technology grows at rate
`g`: `A(t) = A(0) e^{gt}`. -/
theorem nelsonPhelps_phi_zero (g gF AF0 A0 t : ℝ) :
    nelsonPhelpsPath g gF 0 AF0 A0 t = A0 * Real.exp (g * t) := by
  simp [nelsonPhelpsPath]

/-- Acemoglu, §10.8, MS pp. 409–410: for `h ≥ h̄`, `φ(h) = g_F − g`, and then
`A(t)/A_F(t) → 1`. -/
theorem nelsonPhelps_phi_full {g gF : ℝ} (hg : g < gF) {A AF : ℝ → ℝ}
    (hAF : ∀ t, HasDerivAt AF (gF * AF t) t) (hAF0 : 0 < AF 0)
    (hA : ∀ t, HasDerivAt A (g * A t + (gF - g) * AF t) t) :
    Tendsto (fun t => A t / AF t) atTop (𝓝 1) := by
  have := nelsonPhelps_ratio_tendsto hg hAF hAF0 hA
  rwa [div_self (sub_pos.mpr hg).ne'] at this

end NelsonPhelps

end Acemoglu.HumanCapital

set_option linter.style.longLine false
#print axioms Acemoglu.HumanCapital.separation_JointOptimal
#print axioms Acemoglu.HumanCapital.separation_EarningsOptimal
#print axioms Acemoglu.HumanCapital.separation_ConsumptionOptimal
#print axioms Acemoglu.HumanCapital.separation_abstract
#print axioms Acemoglu.HumanCapital.separation_Feasible
#print axioms Acemoglu.HumanCapital.separation_earnings
#print axioms Acemoglu.HumanCapital.separation_utility
#print axioms Acemoglu.HumanCapital.separation_cost
#print axioms Acemoglu.HumanCapital.separation_Admissible
#print axioms Acemoglu.HumanCapital.theorem_10_1
#print axioms Acemoglu.HumanCapital.separation_shift_cost_finite
#print axioms Acemoglu.HumanCapital.theorem_10_1_finite
#print axioms Acemoglu.HumanCapital.theorem_10_1_infinite
#print axioms Acemoglu.HumanCapital.separation_admissible_const
#print axioms Acemoglu.HumanCapital.separation_FeasibleDisc
#print axioms Acemoglu.HumanCapital.separation_earningsDisc
#print axioms Acemoglu.HumanCapital.exercise_10_1
#print axioms Acemoglu.HumanCapital.separation_FeasibleDiscInf
#print axioms Acemoglu.HumanCapital.separation_AdmissibleDiscInf
#print axioms Acemoglu.HumanCapital.exercise_10_1_infinite
#print axioms Acemoglu.HumanCapital.separation_exp_sum_bound
#print axioms Acemoglu.HumanCapital.exercise_10_2_borrowing
#print axioms Acemoglu.HumanCapital.exercise_10_2_wedge
#print axioms Acemoglu.HumanCapital.exercise_10_2_leisure
#print axioms Acemoglu.HumanCapital.schooling_exp_ode
#print axioms Acemoglu.HumanCapital.schooling_value
#print axioms Acemoglu.HumanCapital.equation_10_9
#print axioms Acemoglu.HumanCapital.exercise_10_3
#print axioms Acemoglu.HumanCapital.equation_10_9_concave_printed
#print axioms Acemoglu.HumanCapital.equation_10_9_concave_printed_false
#print axioms Acemoglu.HumanCapital.equation_10_10
#print axioms Acemoglu.HumanCapital.schooling_ratio_antitone
#print axioms Acemoglu.HumanCapital.equation_10_10_unique
#print axioms Acemoglu.HumanCapital.equation_10_10_exists
#print axioms Acemoglu.HumanCapital.equation_10_10_printed
#print axioms Acemoglu.HumanCapital.equation_10_10_printed_false
#print axioms Acemoglu.HumanCapital.schooling_Sstar_anti
#print axioms Acemoglu.HumanCapital.schooling_comparative_statics
#print axioms Acemoglu.HumanCapital.exercise_10_4
#print axioms Acemoglu.HumanCapital.equation_10_11
#print axioms Acemoglu.HumanCapital.equation_10_11_printed
#print axioms Acemoglu.HumanCapital.equation_10_11_printed_false
#print axioms Acemoglu.HumanCapital.equation_10_12
#print axioms Acemoglu.HumanCapital.equation_10_13_inada_printed
#print axioms Acemoglu.HumanCapital.equation_10_13_inada_printed_false
#print axioms Acemoglu.HumanCapital.equation_10_14
#print axioms Acemoglu.HumanCapital.benPorath_costate_display
#print axioms Acemoglu.HumanCapital.equation_10_15
#print axioms Acemoglu.HumanCapital.equation_10_16
#print axioms Acemoglu.HumanCapital.equation_10_17
#print axioms Acemoglu.HumanCapital.benPorath_xstar_lt_hstar
#print axioms Acemoglu.HumanCapital.equation_10_18
#print axioms Acemoglu.HumanCapital.benPorath_hstar
#print axioms Acemoglu.HumanCapital.benPorath_path
#print axioms Acemoglu.HumanCapital.benPorath_s
#print axioms Acemoglu.HumanCapital.benPorath_objective
#print axioms Acemoglu.HumanCapital.benPorath_Feasible
#print axioms Acemoglu.HumanCapital.benPorath_path_zero
#print axioms Acemoglu.HumanCapital.benPorath_path_continuous
#print axioms Acemoglu.HumanCapital.benPorath_path_hasDerivAt
#print axioms Acemoglu.HumanCapital.benPorath_xs_lt_path
#print axioms Acemoglu.HumanCapital.benPorath_path_unique
#print axioms Acemoglu.HumanCapital.benPorath_mangasarian
#print axioms Acemoglu.HumanCapital.benPorath_optimal
#print axioms Acemoglu.HumanCapital.benPorath_sqrt_instance
#print axioms Acemoglu.HumanCapital.exercise_10_9
#print axioms Acemoglu.HumanCapital.equation_10_24
#print axioms Acemoglu.HumanCapital.physHuman_clm_apply
#print axioms Acemoglu.HumanCapital.exercise_10_10
#print axioms Acemoglu.HumanCapital.exercise_10_10_continuous
#print axioms Acemoglu.HumanCapital.exercise_10_10_instance
#print axioms Acemoglu.HumanCapital.physHuman_tangent
#print axioms Acemoglu.HumanCapital.physHuman_reduced
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.mk
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.conc
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.grad
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.xi_pos
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.balance
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.kappa_pos
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.kappa_inv
#print axioms Acemoglu.HumanCapital.PhysHumanPrimitives.xi_mono
#print axioms Acemoglu.HumanCapital.physHuman_dominate
#print axioms Acemoglu.HumanCapital.physHuman_reduced_le
#print axioms Acemoglu.HumanCapital.physHuman_reduced_deriv
#print axioms Acemoglu.HumanCapital.physHuman_kappa
#print axioms Acemoglu.HumanCapital.physHuman_kappa_hasDerivAt
#print axioms Acemoglu.HumanCapital.proposition_10_1
#print axioms Acemoglu.HumanCapital.proposition_10_1_instance
#print axioms Acemoglu.HumanCapital.physHuman_distorted_steady
#print axioms Acemoglu.HumanCapital.equation_10_25
#print axioms Acemoglu.HumanCapital.equation_10_25_example
#print axioms Acemoglu.HumanCapital.physHumanEx_firm
#print axioms Acemoglu.HumanCapital.physHumanEx_noArbitrage
#print axioms Acemoglu.HumanCapital.physHumanEx_budget_eq_resource
#print axioms Acemoglu.HumanCapital.exercise_10_12
#print axioms Acemoglu.HumanCapital.physHumanEx_detrend
#print axioms Acemoglu.HumanCapital.physHumanEx_detrend_euler
#print axioms Acemoglu.HumanCapital.exercise_10_13_steady
#print axioms Acemoglu.HumanCapital.exercise_10_13_bgp
#print axioms Acemoglu.HumanCapital.exercise_10_14_lower_bound
#print axioms Acemoglu.HumanCapital.exercise_10_14_persistence
#print axioms Acemoglu.HumanCapital.exercise_10_14_corner
#print axioms Acemoglu.HumanCapital.warmGlow_intensive_differentiable
#print axioms Acemoglu.HumanCapital.warmGlow_FK_eq
#print axioms Acemoglu.HumanCapital.equation_10_29
#print axioms Acemoglu.HumanCapital.exercise_10_7
#print axioms Acemoglu.HumanCapital.warmGlowUtility
#print axioms Acemoglu.HumanCapital.equation_10_32
#print axioms Acemoglu.HumanCapital.equation_10_33
#print axioms Acemoglu.HumanCapital.exercise_10_16
#print axioms Acemoglu.HumanCapital.warmGlow_strict_tangent
#print axioms Acemoglu.HumanCapital.equation_10_34
#print axioms Acemoglu.HumanCapital.equation_10_34_necessary
#print axioms Acemoglu.HumanCapital.equation_10_35
#print axioms Acemoglu.HumanCapital.equation_10_35_strictMono
#print axioms Acemoglu.HumanCapital.equation_10_31_income
#print axioms Acemoglu.HumanCapital.equation_10_36
#print axioms Acemoglu.HumanCapital.warmGlow_f_strictMono
#print axioms Acemoglu.HumanCapital.equation_10_37
#print axioms Acemoglu.HumanCapital.proposition_10_2
#print axioms Acemoglu.HumanCapital.warmGlow_orbit
#print axioms Acemoglu.HumanCapital.warmGlow_diagonal
#print axioms Acemoglu.HumanCapital.proposition_10_2_convergence
#print axioms Acemoglu.HumanCapital.exercise_10_17
#print axioms Acemoglu.HumanCapital.warmGlow_cobbDouglas_foc
#print axioms Acemoglu.HumanCapital.warmGlow_cobbDouglas_instance
#print axioms Acemoglu.HumanCapital.exercise_10_8_income
#print axioms Acemoglu.HumanCapital.exercise_10_8
#print axioms Acemoglu.HumanCapital.externalityF
#print axioms Acemoglu.HumanCapital.externality_hasDerivAt_k
#print axioms Acemoglu.HumanCapital.externality_hasDerivAt_h
#print axioms Acemoglu.HumanCapital.externality_deriv_strictAnti
#print axioms Acemoglu.HumanCapital.externality_F_strictMono_k
#print axioms Acemoglu.HumanCapital.externality_F_strictMono_h
#print axioms Acemoglu.HumanCapital.externalityWorkerFOC
#print axioms Acemoglu.HumanCapital.equation_10_40
#print axioms Acemoglu.HumanCapital.externality_foc_unique
#print axioms Acemoglu.HumanCapital.externality_foc_mono_k
#print axioms Acemoglu.HumanCapital.externality_foc_ratio_mono
#print axioms Acemoglu.HumanCapital.externality_foc_mono_a
#print axioms Acemoglu.HumanCapital.externality_foc_mono_lam
#print axioms Acemoglu.HumanCapital.externality_firm_foc
#print axioms Acemoglu.HumanCapital.externality_firm_unique
#print axioms Acemoglu.HumanCapital.externalityRate
#print axioms Acemoglu.HumanCapital.equation_10_39
#print axioms Acemoglu.HumanCapital.proposition_10_3
#print axioms Acemoglu.HumanCapital.proposition_10_3_no_activity
#print axioms Acemoglu.HumanCapital.proposition_10_4
#print axioms Acemoglu.HumanCapital.externality_cobbDouglas_wage
#print axioms Acemoglu.HumanCapital.externality_cobbDouglas_foc
#print axioms Acemoglu.HumanCapital.externality_sqrtCost_strictMono
#print axioms Acemoglu.HumanCapital.externality_sqrtCost_hasDerivAt
#print axioms Acemoglu.HumanCapital.externality_sqrtCost_strictConvex
#print axioms Acemoglu.HumanCapital.externality_sqrt_foc_iff
#print axioms Acemoglu.HumanCapital.proposition_10_3_concavity_printed_false
#print axioms Acemoglu.HumanCapital.externalityRatio
#print axioms Acemoglu.HumanCapital.externalityOutput
#print axioms Acemoglu.HumanCapital.proposition_10_5
#print axioms Acemoglu.HumanCapital.proposition_10_5_endpoints
#print axioms Acemoglu.HumanCapital.exercise_10_19
#print axioms Acemoglu.HumanCapital.equation_10_41
#print axioms Acemoglu.HumanCapital.proposition_10_6
#print axioms Acemoglu.HumanCapital.externality_F_pos
#print axioms Acemoglu.HumanCapital.exercise_10_18
#print axioms Acemoglu.HumanCapital.nelsonPhelpsPath
#print axioms Acemoglu.HumanCapital.nelsonPhelps_frontier
#print axioms Acemoglu.HumanCapital.nelsonPhelps_solution_hasDerivAt
#print axioms Acemoglu.HumanCapital.nelsonPhelps_solution
#print axioms Acemoglu.HumanCapital.nelsonPhelps_solution_printed_false
#print axioms Acemoglu.HumanCapital.nelsonPhelps_ratio_tendsto
#print axioms Acemoglu.HumanCapital.nelsonPhelps_growth_rate_strictMono
#print axioms Acemoglu.HumanCapital.nelsonPhelps_level_strictMono
#print axioms Acemoglu.HumanCapital.nelsonPhelps_phi_zero
#print axioms Acemoglu.HumanCapital.nelsonPhelps_phi_full
