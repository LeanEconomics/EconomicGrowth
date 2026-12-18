/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
