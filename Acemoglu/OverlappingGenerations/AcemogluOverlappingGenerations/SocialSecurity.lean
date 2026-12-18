/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import OverlappingGenerations.OPEfficiency
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Social security in the overlapping-generations model (Acemoglu §9.5)

Acemoglu, *Introduction to Modern Economic Growth*, §9.5, MS pp. 358–360, and Exercises 9.10,
9.11, 9.13, 9.14. Baseline economy with `δ = 1`: `w(k) = f(k) − kf′(k)`, `R(t) = f′(k(t))`, a
general per-period utility `u`.

**Fully funded social security** (household budget `c₁ + s + d ≤ w`, `c₂ ≤ R(s + d)`, capital
market `(1+n)k(t+1) = s(t) + d(t)`).
* The household's problem with contribution `d` and private saving `s` is the problem without
  social security with saving `s + d`, for every `u` (`socsec_funded_optimal_iff`).
* Proposition 9.7(2): without the constraint `s ≥ 0`, the competitive equilibria with any
  contributions `d` are exactly those without social security (`proposition_9_7_2`,
  `proposition_9_7_2_allocations`).
* With `s ≥ 0` imposed and `u` concave, a constrained optimum with `s > 0` is an unconstrained
  optimum (`socsec_optimal_of_nonneg_pos`); Proposition 9.7(1) (`proposition_9_7_1`).
  Exercise 9.10 (`exercise_9_10`).
* With `s ≥ 0`, total saving is `max(s(w,R), d)` (`socsec_nonneg_max_optimal`). Exercise 9.11,
  under the added hypothesis that saving does not fall with the interest rate (`s_R ≥ 0`, as for
  CRRA with `θ ≤ 1`, in particular log utility): no funded program Pareto-improves on the
  equilibrium without social security (`exercise_9_11`, from `socsec_funded_path_eq`).

**Unfunded (pay-as-you-go) social security** (budget `c₁ + s + d(t) ≤ w`,
`c₂ ≤ Rs + (1+n)d(t+1)`, capital market `(1+n)k(t+1) = s(t)`).
* Euler equation plus concavity is sufficient for the household
  (`socsec_unfunded_optimal_of_euler`);
  optimal plans exhaust both budgets (`socsec_unfunded_binding`).
* Proposition 9.8 (and Exercise 9.13): if the competitive steady state is dynamically
  inefficient (`f′(k*) < 1+n`), there is an unfunded scheme `d` and a competitive equilibrium from
  `k(0) = k*` in which the initial old and every generation are strictly better off
  (`proposition_9_8`, `exercise_9_13`). The transition is constructed explicitly: capital moves to
  the golden rule `k_gold` at once, each generation consumes the bundle `(ĉ₁, ĉ₂)` on the
  golden-rule resource line that satisfies the Euler equation at `R = 1 + n` (it exists by the
  intermediate value theorem, `socsec_euler_split`), and `d` is read off the young's budget.
  Introducing the scheme at any date `T` is the same problem from `k(T) = k*`.
* Exercise 9.8(4): in the canonical economy (log utility, `f(k) = k^α`) with `α < β/(1+2β)`
  the hypotheses of Proposition 9.8 hold at the steady state (9.20), so an unfunded scheme
  Pareto-improves, with every payment `d(t) > 0` (`exercise_9_8_4`); this is also a
  non-vacuity instance for Proposition 9.8.
* Exercise 9.14: if the steady state is dynamically efficient (`f′(k*) > 1+n`), any unfunded
  scheme with `d(0) > 0` helps the current old and hurts some generation (`exercise_9_14`), from
  Miao's `op_pareto_optimal_of_lt_golden`.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology

section Funded

/-- The household's budget set under fully funded social security (Acemoglu, MS p. 358):
`c₁ + s + d ≤ w`, `c₂ ≤ R(s + d)`, positive consumption. -/
def SocsecFundedFeasible (w R d c1 c2 s : ℝ) : Prop :=
  c1 + s + d ≤ w ∧ c2 ≤ R * (s + d) ∧ 0 < c1 ∧ 0 < c2

/-- An optimal plan under fully funded social security (no sign constraint on `s`). -/
def SocsecFundedOptimal (u : ℝ → ℝ) (β w R d c1 c2 s : ℝ) : Prop :=
  SocsecFundedFeasible w R d c1 c2 s ∧ ∀ c1' c2' s', SocsecFundedFeasible w R d c1' c2' s' →
    u c1' + β * u c2' ≤ u c1 + β * u c2

/-- An optimal plan under fully funded social security with the constraint `s ≥ 0`. -/
def SocsecFundedOptimalNonneg (u : ℝ → ℝ) (β w R d c1 c2 s : ℝ) : Prop :=
  SocsecFundedFeasible w R d c1 c2 s ∧ 0 ≤ s ∧ ∀ c1' c2' s', SocsecFundedFeasible w R d c1' c2' s' →
    0 ≤ s' → u c1' + β * u c2' ≤ u c1 + β * u c2

/-- A competitive equilibrium with fully funded social security `d` (Acemoglu, Definition 9.1
with §9.5.1): factor prices `w = f(k) − kf′(k)`, `R = f′(k)`, optimal household plans, the
capital market `(1+n)k(t+1) = s(t) + d(t)`, and the initial old consume `R(0)(1+n)k(0)`.
With `d = 0` this is the equilibrium without social security. -/
def SocsecFundedEqm (u f fp : ℝ → ℝ) (β n : ℝ) (d k c1 c2 s : ℕ → ℝ) : Prop :=
  c2 0 = fp (k 0) * ((1 + n) * k 0) ∧ ∀ t,
    SocsecFundedOptimal u β (f (k t) - k t * fp (k t)) (fp (k (t + 1))) (d t) (c1 t) (c2 (t + 1))
      (s t) ∧ (1 + n) * k (t + 1) = s t + d t

/-- The same equilibrium with the constraint `s(t) ≥ 0`. -/
def SocsecFundedEqmNonneg (u f fp : ℝ → ℝ) (β n : ℝ) (d k c1 c2 s : ℕ → ℝ) : Prop :=
  c2 0 = fp (k 0) * ((1 + n) * k 0) ∧ ∀ t,
    SocsecFundedOptimalNonneg u β (f (k t) - k t * fp (k t)) (fp (k (t + 1))) (d t) (c1 t)
      (c2 (t + 1)) (s t) ∧ (1 + n) * k (t + 1) = s t + d t

/-- The funded budget set with contribution `d` and saving `s` is the budget set without
social security and saving `s + d`. -/
theorem socsec_funded_feasible_iff {w R d c1 c2 s : ℝ} :
    SocsecFundedFeasible w R d c1 c2 s ↔ SocsecFundedFeasible w R 0 c1 c2 (s + d) := by
  unfold SocsecFundedFeasible
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by rw [add_zero]; exact h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by rw [add_zero] at h2; exact h2, h3, h4⟩

/-- Acemoglu, §9.5.1, MS p. 359 (general `u`): `(c₁, c₂, s)` is optimal with contribution `d`
iff `(c₁, c₂, s + d)` is optimal without social security. -/
theorem socsec_funded_optimal_iff {u : ℝ → ℝ} {β w R d c1 c2 s : ℝ} :
    SocsecFundedOptimal u β w R d c1 c2 s ↔ SocsecFundedOptimal u β w R 0 c1 c2 (s + d) := by
  unfold SocsecFundedOptimal
  constructor
  · rintro ⟨hf, hmax⟩
    refine ⟨socsec_funded_feasible_iff.1 hf, fun c1' c2' s' hf' => hmax c1' c2' (s' - d) ?_⟩
    rw [socsec_funded_feasible_iff, sub_add_cancel]
    exact hf'
  · rintro ⟨hf, hmax⟩
    exact ⟨socsec_funded_feasible_iff.2 hf, fun c1' c2' s' hf' =>
      hmax c1' c2' (s' + d) (socsec_funded_feasible_iff.1 hf')⟩

/-- Acemoglu, Proposition 9.7(2), MS p. 359: without the constraint `s ≥ 0`, for any
contributions `d`, `(k, c₁, c₂, s)` is a competitive equilibrium with funded social security iff
`(k, c₁, c₂, s + d)` is a competitive equilibrium without social security. -/
theorem proposition_9_7_2 {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 s : ℕ → ℝ} :
    SocsecFundedEqm u f fp β n d k c1 c2 s ↔
      SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 (fun t => s t + d t) := by
  unfold SocsecFundedEqm
  refine and_congr Iff.rfl (forall_congr' fun t => ?_)
  rw [socsec_funded_optimal_iff, add_zero]

/-- Proposition 9.7(2) as an equality of the sets of equilibrium allocations `(k, c₁, c₂)`. -/
theorem proposition_9_7_2_allocations {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 : ℕ → ℝ} :
    (∃ s, SocsecFundedEqm u f fp β n d k c1 c2 s) ↔
      ∃ σ, SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 σ := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, proposition_9_7_2.1 hs⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun t => σ t - d t, proposition_9_7_2.2 ?_⟩
    simpa using hσ

/-- With `u` concave on `(0, ∞)`, a plan that is optimal under `s ≥ 0` and has `s > 0` is optimal
without the constraint (Acemoglu, MS p. 359): otherwise a move towards a better plan with `s′ < 0`
would stay in `s ≥ 0` and improve. -/
theorem socsec_optimal_of_nonneg_pos {u : ℝ → ℝ} {β w R d c1 c2 s : ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) (hopt : SocsecFundedOptimalNonneg u β w R d c1 c2 s)
    (hs : 0 < s) : SocsecFundedOptimal u β w R d c1 c2 s := by
  obtain ⟨hf, -, hmax⟩ := hopt
  refine ⟨hf, fun c1' c2' s' hf' => ?_⟩
  rcases le_or_gt 0 s' with hs' | hs'
  · exact hmax c1' c2' s' hf' hs'
  · obtain ⟨h1, h2, h3, h4⟩ := hf
    obtain ⟨h1', h2', h3', h4'⟩ := hf'
    set l := s / (s - s') with hl
    have hss : 0 < s - s' := by linarith
    have hl0 : 0 < l := div_pos hs hss
    have hl1 : l < 1 := by rw [hl, div_lt_one hss]; linarith
    have hm0 : 0 < 1 - l := by linarith
    have hfl : SocsecFundedFeasible w R d ((1 - l) * c1 + l * c1') ((1 - l) * c2 + l * c2')
        ((1 - l) * s + l * s') := by
      refine ⟨by nlinarith, by nlinarith, by positivity, by positivity⟩
    have hsl : (1 - l) * s + l * s' = 0 := by
      rw [hl]; field_simp; ring
    have hle := hmax _ _ _ hfl (by rw [hsl])
    have hc1 := hu.2 (Set.mem_Ioi.2 h3) (Set.mem_Ioi.2 h3') hm0.le hl0.le (by ring)
    have hc2 := hu.2 (Set.mem_Ioi.2 h4) (Set.mem_Ioi.2 h4') hm0.le hl0.le (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    have hc2' := mul_le_mul_of_nonneg_left hc2 hβ
    have : l * (u c1' + β * u c2') ≤ l * (u c1 + β * u c2) := by nlinarith
    exact le_of_mul_le_mul_left this hl0

/-- An unconstrained optimum with `s ≥ 0` is a constrained optimum. -/
theorem socsec_nonneg_of_optimal {u : ℝ → ℝ} {β w R d c1 c2 s : ℝ}
    (hopt : SocsecFundedOptimal u β w R d c1 c2 s) (hs : 0 ≤ s) :
    SocsecFundedOptimalNonneg u β w R d c1 c2 s :=
  ⟨hopt.1, hs, fun c1' c2' s' hf' _ => hopt.2 c1' c2' s' hf'⟩

/-- Acemoglu, Proposition 9.7(1), MS p. 359: with `s(t) ≥ 0` imposed and `u` concave, if the
privately optimal savings under the funded system are positive at every date, the equilibrium is
an equilibrium without social security (with saving `s + d`); conversely an equilibrium without
social security whose saving exceeds `d(t)` at every date is an equilibrium of the funded system
with `s(t) ≥ 0` imposed. -/
theorem proposition_9_7_1 {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) :
    (∀ s, SocsecFundedEqmNonneg u f fp β n d k c1 c2 s → (∀ t, 0 < s t) →
      SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 (fun t => s t + d t)) ∧
    (∀ σ, SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 σ → (∀ t, d t ≤ σ t) →
      SocsecFundedEqmNonneg u f fp β n d k c1 c2 (fun t => σ t - d t)) := by
  refine ⟨fun s hs hpos => ?_, fun σ hσ hge => ?_⟩
  · refine proposition_9_7_2.1 ⟨hs.1, fun t => ⟨?_, (hs.2 t).2⟩⟩
    exact socsec_optimal_of_nonneg_pos hβ hu (hs.2 t).1 (hpos t)
  · have h := (proposition_9_7_2 (u := u) (f := f) (fp := fp) (β := β) (n := n) (d := d) (k := k)
      (c1 := c1) (c2 := c2) (s := fun t => σ t - d t)).2 (by simpa using hσ)
    exact ⟨h.1, fun t => ⟨socsec_nonneg_of_optimal (h.2 t).1 (by linarith [hge t]),
      (h.2 t).2⟩⟩

/-- Acemoglu, Exercise 9.10, MS p. 378: Proposition 9.7, both parts. -/
theorem exercise_9_10 {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) :
    ((∃ s, SocsecFundedEqm u f fp β n d k c1 c2 s) ↔
      ∃ σ, SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 σ) ∧
    (∀ s, SocsecFundedEqmNonneg u f fp β n d k c1 c2 s → (∀ t, 0 < s t) →
      SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 (fun t => s t + d t)) :=
  ⟨proposition_9_7_2_allocations, (proposition_9_7_1 hβ hu).1⟩

/-- With `s ≥ 0` imposed, total saving `σ = s + d` is optimal at `max(s(w,R), d)`, where
`s(w,R)` is the unconstrained optimum (9.6): concavity of `σ ↦ u(w − σ) + βu(Rσ)`. -/
theorem socsec_nonneg_max_optimal {u : ℝ → ℝ} {β w R d σu : ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u)
    (hmax : ∀ σ, 0 < w - σ → 0 < R * σ → u (w - σ) + β * u (R * σ) ≤ u (w - σu) + β * u (R * σu))
    (hu1 : 0 < w - σu) (hu2 : 0 < R * σu) {σ : ℝ} (hd : d ≤ σ) (h1 : 0 < w - σ) (h2 : 0 < R * σ) :
    u (w - σ) + β * u (R * σ) ≤ u (w - max σu d) + β * u (R * max σu d) := by
  rcases le_total d σu with hdu | hdu
  · rw [max_eq_left hdu]; exact hmax σ h1 h2
  · rw [max_eq_right hdu]
    rcases eq_or_lt_of_le hd with he | hlt
    · rw [he]
    · have hgap : 0 < σ - σu := by linarith
      set l := (d - σu) / (σ - σu) with hl
      have hl0 : 0 ≤ l := div_nonneg (by linarith) hgap.le
      have hl1 : l ≤ 1 := by rw [hl, div_le_one hgap]; linarith
      have hdl : d = (1 - l) * σu + l * σ := by rw [hl]; field_simp; ring
      have hm0 : 0 ≤ 1 - l := by linarith
      have hc1 := hu.2 (Set.mem_Ioi.2 hu1) (Set.mem_Ioi.2 h1) hm0 hl0 (by ring)
      have hc2 := hu.2 (Set.mem_Ioi.2 hu2) (Set.mem_Ioi.2 h2) hm0 hl0 (by ring)
      simp only [smul_eq_mul] at hc1 hc2
      have e1 : (1 - l) * (w - σu) + l * (w - σ) = w - d := by rw [hdl]; ring
      have e2 : (1 - l) * (R * σu) + l * (R * σ) = R * d := by rw [hdl]; ring
      rw [e1] at hc1
      rw [e2] at hc2
      have hc2' := mul_le_mul_of_nonneg_left hc2 hβ
      have hm := hmax σ h1 h2
      nlinarith

/-- The key step of Exercise 9.11: two equilibrium capital paths from the same `k(0)`, one
without social security (`(1+n)k(t+1) = s(w(t), R(t+1))`) and one with funded social security
and `s ≥ 0` (`(1+n)k′(t+1) = max(s(w′(t), R′(t+1)), d(t))`). If saving is nondecreasing in `R`,
`f′` is strictly decreasing and no generation is worse off under `k′`, the paths coincide. -/
theorem socsec_funded_path_eq {u f fp : ℝ → ℝ} {sv : ℝ → ℝ → ℝ} {β n : ℝ} {d k k' : ℕ → ℝ}
    (hn : 0 < 1 + n) (hβ : 0 < β) (hu : StrictMonoOn u (Set.Ioi 0))
    (hfp : ∀ x, 0 < x → 0 < fp x) (hanti : StrictAntiOn fp (Set.Ioi 0))
    (hmax : ∀ w R σ, 0 < w - σ → 0 < R * σ →
      u (w - σ) + β * u (R * σ) ≤ u (w - sv w R) + β * u (R * sv w R))
    (hmono : ∀ w R R', R ≤ R' → sv w R ≤ sv w R')
    (hk : ∀ t, 0 < k t) (hk' : ∀ t, 0 < k' t)
    (hlaw : ∀ t, (1 + n) * k (t + 1) = sv (f (k t) - k t * fp (k t)) (fp (k (t + 1))))
    (hlaw' : ∀ t, (1 + n) * k' (t + 1) =
      max (sv (f (k' t) - k' t * fp (k' t)) (fp (k' (t + 1)))) (d t))
    (hc' : ∀ t, 0 < f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) (h0 : k' 0 = k 0)
    (hweak : ∀ t, u (f (k t) - k t * fp (k t) - (1 + n) * k (t + 1)) +
        β * u (fp (k (t + 1)) * ((1 + n) * k (t + 1))) ≤
      u (f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) +
        β * u (fp (k' (t + 1)) * ((1 + n) * k' (t + 1)))) :
    k' = k := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih =>
    set w := f (k t) - k t * fp (k t) with hw
    have hw' : f (k' t) - k' t * fp (k' t) = w := by rw [ih]
    rcases lt_trichotomy (k' (t + 1)) (k (t + 1)) with hlt | heq | hgt
    · -- less capital: the interest rate is higher, so saving cannot be lower
      have hR : fp (k (t + 1)) < fp (k' (t + 1)) := hanti (hk' _) (hk _) hlt
      have h1 := hlaw' t
      rw [hw'] at h1
      have h2 := hmono w _ _ hR.le
      have h3 := hlaw t
      rw [← hw] at h3
      have h4 := le_max_left (sv w (fp (k' (t + 1)))) (d t)
      nlinarith
    · exact heq
    · -- more capital: generation `t` saves more at a lower return and is strictly worse off
      exfalso
      have hR : fp (k' (t + 1)) < fp (k (t + 1)) := hanti (hk _) (hk' _) hgt
      have hσ : 0 < (1 + n) * k' (t + 1) := mul_pos hn (hk' _)
      have hc := hc' t
      rw [hw'] at hc
      have hRσ : 0 < fp (k (t + 1)) * ((1 + n) * k' (t + 1)) := mul_pos (hfp _ (hk _)) hσ
      have hR'σ : 0 < fp (k' (t + 1)) * ((1 + n) * k' (t + 1)) := mul_pos (hfp _ (hk' _)) hσ
      have hlt := hu hR'σ hRσ (mul_lt_mul_of_pos_right hR hσ)
      have hm := hmax w (fp (k (t + 1))) ((1 + n) * k' (t + 1)) hc hRσ
      have h3 := hlaw t
      rw [← hw] at h3
      rw [← h3] at hm
      have hwk := hweak t
      rw [hw'] at hwk
      nlinarith

/-- Acemoglu, Exercise 9.11, MS p. 378, under the added hypothesis `s_R ≥ 0` (saving
nondecreasing in the interest rate; for CRRA `θ ≤ 1`, e.g. log utility): no fully funded social
security program with `s ≥ 0` imposed Pareto-improves on the equilibrium without social
security. The initial old consume `R(0)(1+n)k(0)` in both; no generation can be weakly better
off in all and strictly better off in one. -/
theorem exercise_9_11 {u f fp : ℝ → ℝ} {sv : ℝ → ℝ → ℝ} {β n : ℝ} {d k k' : ℕ → ℝ}
    (hn : 0 < 1 + n) (hβ : 0 < β) (hu : StrictMonoOn u (Set.Ioi 0))
    (hfp : ∀ x, 0 < x → 0 < fp x) (hanti : StrictAntiOn fp (Set.Ioi 0))
    (hmax : ∀ w R σ, 0 < w - σ → 0 < R * σ →
      u (w - σ) + β * u (R * σ) ≤ u (w - sv w R) + β * u (R * sv w R))
    (hmono : ∀ w R R', R ≤ R' → sv w R ≤ sv w R')
    (hk : ∀ t, 0 < k t) (hk' : ∀ t, 0 < k' t)
    (hlaw : ∀ t, (1 + n) * k (t + 1) = sv (f (k t) - k t * fp (k t)) (fp (k (t + 1))))
    (hlaw' : ∀ t, (1 + n) * k' (t + 1) =
      max (sv (f (k' t) - k' t * fp (k' t)) (fp (k' (t + 1)))) (d t))
    (hc' : ∀ t, 0 < f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) (h0 : k' 0 = k 0) :
    ¬ ((∀ t, u (f (k t) - k t * fp (k t) - (1 + n) * k (t + 1)) +
          β * u (fp (k (t + 1)) * ((1 + n) * k (t + 1))) ≤
        u (f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) +
          β * u (fp (k' (t + 1)) * ((1 + n) * k' (t + 1)))) ∧
      ∃ t, u (f (k t) - k t * fp (k t) - (1 + n) * k (t + 1)) +
          β * u (fp (k (t + 1)) * ((1 + n) * k (t + 1))) <
        u (f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) +
          β * u (fp (k' (t + 1)) * ((1 + n) * k' (t + 1)))) := by
  rintro ⟨hweak, t, hstrict⟩
  have he := socsec_funded_path_eq hn hβ hu hfp hanti hmax hmono hk hk' hlaw hlaw' hc' h0 hweak
  rw [he] at hstrict
  exact lt_irrefl _ hstrict

end Funded

section Unfunded

/-- The household's budget set under unfunded social security (Acemoglu, MS p. 359):
`c₁ + s + d ≤ w`, `c₂ ≤ Rs + (1+n)d′`, positive consumption. -/
def SocsecUnfundedFeasible (n w R d d' c1 c2 s : ℝ) : Prop :=
  c1 + s + d ≤ w ∧ c2 ≤ R * s + (1 + n) * d' ∧ 0 < c1 ∧ 0 < c2

/-- An optimal plan under unfunded social security. -/
def SocsecUnfundedOptimal (u : ℝ → ℝ) (β n w R d d' c1 c2 s : ℝ) : Prop :=
  SocsecUnfundedFeasible n w R d d' c1 c2 s ∧ ∀ c1' c2' s',
    SocsecUnfundedFeasible n w R d d' c1' c2' s' → u c1' + β * u c2' ≤ u c1 + β * u c2

/-- A competitive equilibrium from date `0` with unfunded social security `d` (Acemoglu, §9.5.2):
`k ≥ 0`, the initial old receive `R(0)(1+n)k(0) + (1+n)d(0)`, every generation's plan is optimal
at `w(t) = f(k(t)) − k(t)f′(k(t))`, `R(t+1) = f′(k(t+1))`, and `(1+n)k(t+1) = s(t)`. -/
def SocsecUnfundedEqm (u f fp : ℝ → ℝ) (β n : ℝ) (d k c1 c2 s : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ k t) ∧ c2 0 = fp (k 0) * ((1 + n) * k 0) + (1 + n) * d 0 ∧ ∀ t,
    SocsecUnfundedOptimal u β n (f (k t) - k t * fp (k t)) (fp (k (t + 1))) (d t) (d (t + 1))
      (c1 t) (c2 (t + 1)) (s t) ∧ (1 + n) * k (t + 1) = s t

/-- With `u` concave, the Euler equation `u′(c₁) = βRu′(c₂)` and exhausted budgets give an
optimal plan under unfunded social security. -/
theorem socsec_unfunded_optimal_of_euler {u up : ℝ → ℝ} {β n w R d d' c1 c2 s : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (hu : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu1 : HasDerivAt u (up c1) c1) (hu2 : HasDerivAt u (up c2) c2) (hup : 0 ≤ up c1)
    (heul : up c1 = β * R * up c2) (hc1 : 0 < c1) (hc2 : 0 < c2) (hb1 : c1 + s + d = w)
    (hb2 : c2 = R * s + (1 + n) * d') : SocsecUnfundedOptimal u β n w R d d' c1 c2 s := by
  refine ⟨⟨hb1.le, hb2.le, hc1, hc2⟩, fun x1 x2 σ ⟨h1, h2, h3, h4⟩ => ?_⟩
  have t1 := Miao.OverlappingGenerations.op_concave_tangent hu (Set.mem_Ioi.2 hc1)
    (Set.mem_Ioi.2 h3) hu1
  have t2 := Miao.OverlappingGenerations.op_concave_tangent hu (Set.mem_Ioi.2 hc2)
    (Set.mem_Ioi.2 h4) hu2
  have t2' := mul_le_mul_of_nonneg_left t2 hβ
  have hbud : R * (x1 - c1) + (x2 - c2) ≤ 0 := by nlinarith
  have hA : R * (up c1 * (x1 - c1) + β * (up c2 * (x2 - c2))) =
      up c1 * (R * (x1 - c1) + (x2 - c2)) := by
    rw [heul]; ring
  have hA' : up c1 * (R * (x1 - c1) + (x2 - c2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hup hbud
  have hle : up c1 * (x1 - c1) + β * (up c2 * (x2 - c2)) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hR hc
    linarith
  linarith

/-- With `u` strictly increasing and `β > 0`, an optimal plan exhausts both budgets. -/
theorem socsec_unfunded_binding {u : ℝ → ℝ} {β n w R d d' c1 c2 s : ℝ} (hβ : 0 < β)
    (hu : StrictMonoOn u (Set.Ioi 0)) (hopt : SocsecUnfundedOptimal u β n w R d d' c1 c2 s) :
    c1 + s + d = w ∧ c2 = R * s + (1 + n) * d' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hmax⟩ := hopt
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : c1 + s + d < w := lt_of_le_of_ne h1 hne
    have hf : SocsecUnfundedFeasible n w R d d' (w - s - d) c2 s :=
      ⟨by linarith, h2, by linarith, h4⟩
    have := hmax _ _ _ hf
    have := hu (Set.mem_Ioi.2 h3) (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < w - s - d))
      (by linarith : c1 < w - s - d)
    linarith
  · by_contra hne
    have hlt : c2 < R * s + (1 + n) * d' := lt_of_le_of_ne h2 hne
    have hf : SocsecUnfundedFeasible n w R d d' c1 (R * s + (1 + n) * d') s :=
      ⟨h1, le_rfl, h3, by linarith⟩
    have := hmax _ _ _ hf
    have := hu (Set.mem_Ioi.2 h4) (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < R * s + (1 + n) * d'))
      hlt
    nlinarith

/-- The Euler bundle on a resource line: for `C > 0`, `a > 0`, `q > 0` and `u′` continuous,
strictly decreasing with `u′(0+) = ∞`, some `x ∈ (0, C)` has `u′(x) = q u′(a(C − x))`. (In
Proposition 9.8: `C` is golden-rule consumption, `a = 1 + n`, `q = β(1+n)`.) -/
theorem socsec_euler_split {up : ℝ → ℝ} {C a q : ℝ} (hC : 0 < C) (ha : 0 < a) (hq : 0 < q)
    (hupc : ContinuousOn up (Set.Ioi 0)) (hupa : StrictAntiOn up (Set.Ioi 0))
    (hinada : Tendsto up (𝓝[>] 0) atTop) :
    ∃ x, 0 < x ∧ x < C ∧ up x = q * up (a * (C - x)) := by
  obtain ⟨ε1, hε1, hl1⟩ := Miao.OverlappingGenerations.op_inada_small hinada
    (q * up (a * C / 2))
  obtain ⟨ε2, hε2, hl2⟩ := Miao.OverlappingGenerations.op_inada_small hinada (up (C / 2) / q)
  set x0 := min ε1 C / 2 with hx0
  have hm1 : 0 < min ε1 C := lt_min hε1 hC
  have hx0p : 0 < x0 := by positivity
  have hx0e : x0 < ε1 := by have := min_le_left ε1 C; linarith
  have hx0C : x0 ≤ C / 2 := by have := min_le_right ε1 C; linarith
  set y := min ε2 (a * C) / 2 with hy
  have hm2 : 0 < min ε2 (a * C) := lt_min hε2 (mul_pos ha hC)
  have hyp : 0 < y := by positivity
  have hye : y < ε2 := by have := min_le_left ε2 (a * C); linarith
  have hyC : y ≤ a * C / 2 := by have := min_le_right ε2 (a * C); linarith
  set x1 := C - y / a with hx1
  have hx1C : C / 2 ≤ x1 := by
    rw [hx1]
    have : y / a ≤ C / 2 := by rw [div_le_iff₀ ha]; linarith
    linarith
  have hx1lt : x1 < C := by rw [hx1]; have := div_pos hyp ha; linarith
  have hax1 : a * (C - x1) = y := by rw [hx1]; field_simp; ring
  set φ : ℝ → ℝ := fun x => up x - q * up (a * (C - x)) with hφ
  have hφ0 : 0 < φ x0 := by
    have h1 := hl1 x0 hx0p hx0e
    have hmono : up (a * (C - x0)) ≤ up (a * C / 2) := by
      apply hupa.antitoneOn (Set.mem_Ioi.2 (by positivity))
        (Set.mem_Ioi.2 (mul_pos ha (by linarith)))
      nlinarith
    have := mul_le_mul_of_nonneg_left hmono hq.le
    simp only [hφ]
    linarith
  have hφ1 : φ x1 < 0 := by
    have h2 := hl2 y hyp hye
    have hmono : up x1 ≤ up (C / 2) :=
      hupa.antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) hx1C
    rw [div_lt_iff₀ hq] at h2
    simp only [hφ]
    rw [hax1]
    linarith
  have hcont : ContinuousOn φ (Set.Icc x0 x1) := by
    apply ContinuousOn.sub
    · exact hupc.mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hx0p hx.1)
    · apply ContinuousOn.mul continuousOn_const
      refine hupc.comp (by fun_prop) fun x hx => Set.mem_Ioi.2 ?_
      have : y ≤ a * (C - x) := by rw [← hax1]; nlinarith [hx.2]
      linarith
  obtain ⟨x, hx, hφx⟩ := intermediate_value_Icc' (by linarith) hcont
    ⟨hφ1.le, hφ0.le⟩
  refine ⟨x, lt_of_lt_of_le hx0p hx.1, lt_of_le_of_lt hx.2 hx1lt, ?_⟩
  simp only [hφ] at hφx
  linarith

/-- Acemoglu, Proposition 9.8, MS p. 360: suppose the competitive steady state `k*` without
social security (`c₁* = w(k*) − (1+n)k*`, `c₂* = R*(1+n)k*`, Euler equation at `R* = f′(k*)`)
is dynamically inefficient, `f′(k*) < 1 + n`. Then there is an unfunded social security scheme
`d` (with `d(0) > 0`) and a competitive equilibrium from `k(0) = k*` in which the initial old
and every generation are strictly better off. The transition: `k(t) = k_gold` for `t ≥ 1`;
every generation consumes the same bundle `(c₁(0), c₂(1))`, on the golden-rule resource line and
satisfying the Euler equation at `R = 1 + n`; the later payments are
`d(t+1) = c₂(1)/(1+n) − (1+n)k_gold` (their sign is not determined for general `u`). -/
theorem proposition_9_8 {u up f fp : ℝ → ℝ} {β n kstar kG c1s c2s : ℝ} (hn : 0 < 1 + n)
    (hβ : 0 < β) (huc : ConcaveOn ℝ (Set.Ioi 0) u) (hum : StrictMonoOn u (Set.Ioi 0))
    (hud : ∀ c, 0 < c → HasDerivAt u (up c) c) (hupc : ContinuousOn up (Set.Ioi 0))
    (hupa : StrictAntiOn up (Set.Ioi 0)) (hupp : ∀ c, 0 < c → 0 < up c)
    (hinada : Tendsto up (𝓝[>] 0) atTop) (hfc : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hfd : ∀ k, 0 < k → HasDerivAt f (fp k) k) (hfm : StrictMonoOn f (Set.Ici 0))
    (hks : 0 < kstar) (hkG : 0 < kG) (hG : fp kG = 1 + n) (hdi : fp kstar < 1 + n)
    (hc1 : c1s = f kstar - kstar * fp kstar - (1 + n) * kstar)
    (hc2 : c2s = fp kstar * ((1 + n) * kstar)) (hc1p : 0 < c1s) (hc2p : 0 < c2s)
    (heul : up c1s = β * fp kstar * up c2s) :
    ∃ d k c1 c2 s : ℕ → ℝ, SocsecUnfundedEqm u f fp β n d k c1 c2 s ∧ k 0 = kstar ∧
      0 < d 0 ∧ c2s < c2 0 ∧ u c2s < u (c2 0) ∧
        (∀ t, u c1s + β * u c2s < u (c1 t) + β * u (c2 (t + 1))) ∧
        (∀ t, k (t + 1) = kG ∧ c1 t = c1 0 ∧ c2 (t + 1) = c2 1 ∧
          d (t + 1) = c2 1 / (1 + n) - (1 + n) * kG) ∧
        up (c1 0) = β * (1 + n) * up (c2 1) ∧ c1 0 + c2 1 / (1 + n) = f kG - (1 + n) * kG := by
  -- the golden rule lies below `k*`
  have hkGks : kG < kstar := by
    rcases lt_trichotomy kG kstar with h | h | h
    · exact h
    · rw [h] at hG; linarith
    · have t1 := Miao.OverlappingGenerations.op_strictConcave_tangent hfc
        (Set.mem_Ici.2 hks.le) (Set.mem_Ici.2 hkG.le) h.ne' (hfd kstar hks)
      have t2 := Miao.OverlappingGenerations.op_strictConcave_tangent hfc
        (Set.mem_Ici.2 hkG.le) (Set.mem_Ici.2 hks.le) h.ne (hfd kG hkG)
      rw [hG] at t2
      nlinarith
  -- golden-rule consumption exceeds steady-state consumption
  set C := f kG - (1 + n) * kG with hC
  have hcstar : c1s + c2s / (1 + n) = f kstar - (1 + n) * kstar := by
    rw [hc1, hc2]; field_simp; ring
  have htan := Miao.OverlappingGenerations.op_strictConcave_tangent hfc
    (Set.mem_Ici.2 hkG.le) (Set.mem_Ici.2 hks.le) hkGks.ne' (hfd kG hkG)
  rw [hG] at htan
  have hgain : f kstar - (1 + n) * kstar < C := by rw [hC]; linarith
  have hcpos : 0 < c1s + c2s / (1 + n) := by positivity
  have hCpos : 0 < C := by linarith
  -- the Euler bundle on the golden-rule resource line
  obtain ⟨x, hx0, hxC, hxe⟩ := socsec_euler_split hCpos hn (mul_pos hβ hn) hupc hupa hinada
  set c2h := (1 + n) * (C - x) with hc2h
  have hc2hp : 0 < c2h := mul_pos hn (by linarith)
  -- (A) the old consume weakly more than `c₂*`
  have hA : c2s ≤ c2h := by
    by_contra hlt
    push Not at hlt
    have hx1 : c1s < x := by
      have : x + c2h / (1 + n) = C := by rw [hc2h]; field_simp; ring
      have : c2h / (1 + n) < c2s / (1 + n) := div_lt_div_of_pos_right hlt hn
      linarith
    have h1 := hupa (Set.mem_Ioi.2 hc1p) (Set.mem_Ioi.2 hx0) hx1
    have h2 := hupa (Set.mem_Ioi.2 hc2hp) (Set.mem_Ioi.2 hc2p) hlt
    have hp := hupp c2s hc2p
    have : β * fp kstar * up c2s < β * (1 + n) * up c2h := by
      have e1 : β * fp kstar * up c2s < β * (1 + n) * up c2s :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdi hβ) hp
      have e2 : β * (1 + n) * up c2s < β * (1 + n) * up c2h :=
        mul_lt_mul_of_pos_left h2 (mul_pos hβ hn)
      linarith
    rw [← heul] at this
    rw [hxe] at h1
    linarith
  -- (B) the young's gain is below `(1+n)(k* − k_gold)`
  have hB : x - c1s < (1 + n) * (kstar - kG) := by
    have hfk : f kG < f kstar := hfm (Set.mem_Ici.2 hkG.le) (Set.mem_Ici.2 hks.le) hkGks
    have e : x = C - c2h / (1 + n) := by rw [hc2h]; field_simp; ring
    have : c2s / (1 + n) ≤ c2h / (1 + n) := div_le_div_of_nonneg_right hA hn.le
    rw [hC] at e
    linarith
  -- (C) every generation gains
  have hgen : u c1s + β * u c2s < u x + β * u c2h := by
    have t1 := Miao.OverlappingGenerations.op_concave_tangent huc (Set.mem_Ioi.2 hx0)
      (Set.mem_Ioi.2 hc1p) (hud x hx0)
    have t2 := Miao.OverlappingGenerations.op_concave_tangent huc (Set.mem_Ioi.2 hc2hp)
      (Set.mem_Ioi.2 hc2p) (hud c2h hc2hp)
    have t2' := mul_le_mul_of_nonneg_left t2 hβ.le
    have hlin : (c1s - x) + (c2s - c2h) / (1 + n) < 0 := by
      have : x + c2h / (1 + n) = C := by rw [hc2h]; field_simp; ring
      have e : (c1s - x) + (c2s - c2h) / (1 + n) = (c1s + c2s / (1 + n)) - (x + c2h / (1 + n)) := by
        ring
      rw [e]; linarith
    have hbeta : β * up c2h = up x / (1 + n) := by rw [hxe]; field_simp
    have hup := hupp x hx0
    have hsum : up x * (c1s - x) + β * (up c2h * (c2s - c2h)) =
        up x * ((c1s - x) + (c2s - c2h) / (1 + n)) := by
      have : β * (up c2h * (c2s - c2h)) = (β * up c2h) * (c2s - c2h) := by ring
      rw [this, hbeta]; ring
    have := mul_neg_of_pos_of_neg hup hlin
    linarith
  -- the initial old gain
  have hold : c2s < (1 + n) * (f kstar - (1 + n) * kG - x) := by
    rw [hc2]
    have : (1 + n) * (f kstar - (1 + n) * kG - x) - fp kstar * ((1 + n) * kstar) =
        (1 + n) * (c1s + (1 + n) * (kstar - kG) - x) := by rw [hc1]; ring
    nlinarith
  -- the equilibrium
  set wS := f kstar - kstar * fp kstar with hwS
  set wG := f kG - kG * fp kG with hwG
  refine ⟨fun t => if t = 0 then wS - (1 + n) * kG - x else wG - (1 + n) * kG - x,
    fun t => if t = 0 then kstar else kG, fun _ => x,
    fun t => if t = 0 then (1 + n) * (f kstar - (1 + n) * kG - x) else c2h,
    fun _ => (1 + n) * kG, ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩, rfl, ?_, hold,
    hum (Set.mem_Ioi.2 hc2p) (Set.mem_Ioi.2 (lt_trans hc2p hold)) hold, fun t => ?_,
    fun t => ⟨by simp, rfl, by simp, ?_⟩, by simpa using hxe, ?_⟩
  · intro t; dsimp only; split_ifs <;> linarith
  · simp only [↓reduceIte, hwS]; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hG]
    refine socsec_unfunded_optimal_of_euler hβ.le hn huc (hud x hx0) (hud c2h hc2hp)
      (hupp x hx0).le hxe hx0 hc2hp ?_ ?_
    · split_ifs <;> ring
    · rw [hc2h, hwG, hG, hC]; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
  · simp only [↓reduceIte]; linarith
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact hgen
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hwG, hG, hc2h, hC]; field_simp; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hc2h, hC]; field_simp; ring

/-- Acemoglu, Exercise 9.13, MS p. 378: Proposition 9.8. -/
theorem exercise_9_13 {u up f fp : ℝ → ℝ} {β n kstar kG c1s c2s : ℝ} (hn : 0 < 1 + n)
    (hβ : 0 < β) (huc : ConcaveOn ℝ (Set.Ioi 0) u) (hum : StrictMonoOn u (Set.Ioi 0))
    (hud : ∀ c, 0 < c → HasDerivAt u (up c) c) (hupc : ContinuousOn up (Set.Ioi 0))
    (hupa : StrictAntiOn up (Set.Ioi 0)) (hupp : ∀ c, 0 < c → 0 < up c)
    (hinada : Tendsto up (𝓝[>] 0) atTop) (hfc : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hfd : ∀ k, 0 < k → HasDerivAt f (fp k) k) (hfm : StrictMonoOn f (Set.Ici 0))
    (hks : 0 < kstar) (hkG : 0 < kG) (hG : fp kG = 1 + n) (hdi : fp kstar < 1 + n)
    (hc1 : c1s = f kstar - kstar * fp kstar - (1 + n) * kstar)
    (hc2 : c2s = fp kstar * ((1 + n) * kstar)) (hc1p : 0 < c1s) (hc2p : 0 < c2s)
    (heul : up c1s = β * fp kstar * up c2s) :
    ∃ d k c1 c2 s : ℕ → ℝ, SocsecUnfundedEqm u f fp β n d k c1 c2 s ∧ k 0 = kstar ∧
      0 < d 0 ∧ c2s < c2 0 ∧ u c2s < u (c2 0) ∧
        (∀ t, u c1s + β * u c2s < u (c1 t) + β * u (c2 (t + 1))) ∧
        (∀ t, k (t + 1) = kG ∧ c1 t = c1 0 ∧ c2 (t + 1) = c2 1 ∧
          d (t + 1) = c2 1 / (1 + n) - (1 + n) * kG) ∧
        up (c1 0) = β * (1 + n) * up (c2 1) ∧ c1 0 + c2 1 / (1 + n) = f kG - (1 + n) * kG :=
  proposition_9_8 hn hβ huc hum hud hupc hupa hupp hinada hfc hfd hfm hks hkG hG hdi hc1 hc2
    hc1p hc2p heul

/-- Acemoglu, Exercise 9.8(4), MS p. 378: in the canonical model (`u = log`, `f(k) = k^α`), at
the steady state `k* = [β(1−α)/((1+n)(1+β))]^{1/(1−α)}` (9.20), which is dynamically
inefficient when `α < β/(1+2β)` (Exercise 9.8(2)), an unfunded social security scheme gives a
competitive equilibrium in which the initial old and every generation are strictly better off;
here every payment `d(t)` is positive. -/
theorem exercise_9_8_4 {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hn : 0 < 1 + n)
    (hineff : α < β / (1 + 2 * β)) :
    let kstar := (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 / (1 - α))
    let c1s := kstar ^ α - kstar * (α * kstar ^ (α - 1)) - (1 + n) * kstar
    let c2s := α * kstar ^ (α - 1) * ((1 + n) * kstar)
    (1 + n) * (1 + β) * kstar = β * (1 - α) * kstar ^ α ∧
    ∃ d k c1 c2 s : ℕ → ℝ, SocsecUnfundedEqm Real.log (fun x => x ^ α)
      (fun x => α * x ^ (α - 1)) β n d k c1 c2 s ∧ k 0 = kstar ∧ 0 < d 0 ∧ c2s < c2 0 ∧
      Real.log c2s < Real.log (c2 0) ∧
      (∀ t, Real.log c1s + β * Real.log c2s < Real.log (c1 t) + β * Real.log (c2 (t + 1))) ∧
      ∀ t, 0 < d t := by
  intro kstar c1s c2s
  have h1α : 0 < 1 - α := by linarith
  set cc := β * (1 - α) / ((1 + n) * (1 + β)) with hcc
  have hccp : 0 < cc := by positivity
  have hK : 0 < kstar := Real.rpow_pos_of_pos hccp _
  have hexp : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
  have hP : kstar ^ (α - 1) = cc⁻¹ := by
    change (cc ^ (1 / (1 - α))) ^ (α - 1) = cc⁻¹
    rw [← Real.rpow_mul hccp.le, hexp, Real.rpow_neg_one]
  have hKa : kstar ^ α = kstar * cc⁻¹ := by
    have h := Real.rpow_sub_one hK.ne' α
    rw [hP, eq_div_iff hK.ne'] at h
    linarith
  have hss : (1 + n) * (1 + β) * kstar = β * (1 - α) * kstar ^ α := by
    rw [hKa, hcc]; field_simp
  have hc1v : c1s = (1 + n) * kstar / β := by
    change kstar ^ α - kstar * (α * kstar ^ (α - 1)) - (1 + n) * kstar = _
    rw [hKa, hP, hcc]; field_simp; ring
  have hc1p : 0 < c1s := by rw [hc1v]; positivity
  have hc2p : 0 < c2s := by
    change 0 < α * kstar ^ (α - 1) * ((1 + n) * kstar)
    rw [hP]; positivity
  set kG := (α / (1 + n)) ^ (1 / (1 - α)) with hkG
  have hαn : 0 < α / (1 + n) := div_pos hα0 hn
  have hkGp : 0 < kG := Real.rpow_pos_of_pos hαn _
  have hG : α * kG ^ (α - 1) = 1 + n := by
    rw [hkG, ← Real.rpow_mul hαn.le, hexp, Real.rpow_neg_one]; field_simp
  have hdi : α * kstar ^ (α - 1) < 1 + n := by
    rw [hP, hcc, inv_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hineff
    nlinarith
  have heul : c1s⁻¹ = β * (α * kstar ^ (α - 1)) * c2s⁻¹ := by
    change c1s⁻¹ = β * (α * kstar ^ (α - 1)) * (α * kstar ^ (α - 1) * ((1 + n) * kstar))⁻¹
    rw [hc1v, hP]; field_simp
  refine ⟨hss, ?_⟩
  obtain ⟨d, k, c1, c2, s, heqm, hk0, hd0, h1, h2, hgen, hstr, heu, hline⟩ :=
    proposition_9_8 (u := Real.log) (up := fun c => c⁻¹) (f := fun x => x ^ α)
    (fp := fun x => α * x ^ (α - 1)) hn hβ strictConcaveOn_log_Ioi.concaveOn
    Real.strictMonoOn_log (fun c hc => Real.hasDerivAt_log hc.ne')
    (continuousOn_inv₀.mono fun x hx => ne_of_gt hx)
    (fun a ha b hb hab => (inv_lt_inv₀ hb ha).2 hab) (fun c hc => inv_pos.2 hc)
    tendsto_inv_nhdsGT_zero (Real.strictConcaveOn_rpow hα0 hα1)
    (fun k hk => Real.hasDerivAt_rpow_const (Or.inl hk.ne'))
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hα0) hK hkGp hG hdi rfl rfl hc1p hc2p heul
  refine ⟨d, k, c1, c2, s, heqm, hk0, hd0, h1, h2, hgen, fun t => ?_⟩
  rcases t with _ | t
  · exact hd0
  rw [(hstr t).2.2.2]
  have hX : 0 < c1 0 := ((heqm.2.2 0).1.1.2.2.1)
  have hY : 0 < c2 1 := ((heqm.2.2 0).1.1.2.2.2)
  have hYX : c2 1 = β * (1 + n) * c1 0 := by
    field_simp at heu; linarith
  have hkGa : kG ^ α = kG * (1 + n) / α := by
    have h := Real.rpow_sub_one hkGp.ne' α
    rw [eq_div_iff hkGp.ne'] at h
    field_simp
    nlinarith
  rw [hkGa, hYX] at hline
  rw [hYX]
  have hdiv : β * (1 + n) * c1 0 / (1 + n) = β * c1 0 := by field_simp
  rw [hdiv]
  have hab : α * (1 + β) < β * (1 - α) := by
    rw [lt_div_iff₀ (by positivity)] at hineff; linarith
  have hlin : c1 0 * (1 + β) = kG * (1 + n) * (1 - α) / α := by
    field_simp at hline ⊢; linarith
  have hkn : 0 < kG * (1 + n) := mul_pos hkGp hn
  have key : (1 + β) * (β * c1 0 - (1 + n) * kG) =
      kG * (1 + n) * (β * (1 - α) - α * (1 + β)) / α := by
    have : (1 + β) * (β * c1 0) = β * (c1 0 * (1 + β)) := by ring
    rw [mul_sub, this, hlin]; field_simp
  have hpos : 0 < kG * (1 + n) * (β * (1 - α) - α * (1 + β)) / α := by
    apply div_pos _ hα0; exact mul_pos hkn (by linarith)
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos (by linarith)

/-- Acemoglu, Exercise 9.14, MS pp. 378–379: if the competitive steady state is dynamically
efficient (`f′(k*) > 1 + n`), then in any competitive equilibrium from `k(0) = k*` with an
unfunded scheme paying `d(0) > 0` the current old are strictly better off and some generation is
strictly worse off. From Miao's `op_pareto_optimal_of_lt_golden` (with `f_Miao(k) = f(k) − k`). -/
theorem exercise_9_14 {u up f fp : ℝ → ℝ} {β n kstar c1s c2s : ℝ} (hn : 0 < 1 + n) (hβ : 0 < β)
    (huc : ConcaveOn ℝ (Set.Ioi 0) u) (hum : StrictMonoOn u (Set.Ioi 0))
    (hu1 : HasDerivAt u (up c1s) c1s) (hu2 : HasDerivAt u (up c2s) c2s) (hup : 0 < up c2s)
    (hfc : ConcaveOn ℝ (Set.Ici 0) f) (hks : 0 < kstar) (hfd : HasDerivAt f (fp kstar) kstar)
    (heff : 1 + n < fp kstar) (hc1 : 0 < c1s) (hc2 : 0 < c2s)
    (hss : f kstar = (1 + n) * kstar + c1s + c2s / (1 + n))
    (hc2s : c2s = fp kstar * ((1 + n) * kstar)) (heul : up c1s = β * fp kstar * up c2s)
    {d k c1 c2 s : ℕ → ℝ} (heqm : SocsecUnfundedEqm u f fp β n d k c1 c2 s) (hk0 : k 0 = kstar)
    (hd0 : 0 < d 0) :
    u c2s < u (c2 0) ∧ ∃ t, u (c1 t) + β * u (c2 (t + 1)) < u c1s + β * u c2s := by
  obtain ⟨hk, hold, hgen⟩ := heqm
  have hc20 : c2s < c2 0 := by rw [hold, hk0, hc2s]; nlinarith
  have hold' : u c2s < u (c2 0) := hum (Set.mem_Ioi.2 hc2) (Set.mem_Ioi.2 (by linarith)) hc20
  refine ⟨hold', ?_⟩
  by_contra hall
  push Not at hall
  -- the equilibrium allocation is feasible in Miao's notation
  have hbind := fun t => socsec_unfunded_binding hβ hum (hgen t).1
  have hc2t : ∀ t, c2 t = fp (k t) * ((1 + n) * k t) + (1 + n) * d t := by
    intro t
    rcases t with _ | t
    · exact hold
    · rw [(hbind t).2, ← (hgen t).2]
  have hfeas : Miao.OverlappingGenerations.OPFeasible (fun x => f x - x) (1 + n) k c1 c2 := by
    intro t
    have hpos := (hgen t).1.1
    refine ⟨hk t, hpos.2.2.1, ?_, ?_⟩
    · rcases t with _ | t
      · linarith
      · exact (hgen t).1.1.2.2.2
    · have h1 := (hbind t).1
      have h2 := hc2t t
      have h3 := (hgen t).2
      have e : c2 t / (1 + n) = fp (k t) * k t + d t := by rw [h2]; field_simp
      rw [e]
      linarith
  have hfcM : ConcaveOn ℝ (Set.Ici 0) (fun x => f x - x) := by
    have h := hfc.add (convexOn_id (convex_Ici (0 : ℝ))).neg
    convert h using 1
    funext x
    simp [sub_eq_add_neg]
  have hno := Miao.OverlappingGenerations.op_pareto_optimal_of_lt_golden (u := u) (up := up)
    (f := fun x => f x - x) (β := β) (gn := 1 + n) (kstar := kstar) (cy := c1s) (co := c2s)
    (fps := fp kstar - 1) hn hβ huc hum hu1 hu2 hup (by rw [heul]; ring) hfcM hks
    (hfd.sub (hasDerivAt_id kstar)) (by linarith) hc1 hc2 (by linarith)
  exact hno ⟨k, c1, c2, hfeas, hk0, hold'.le, hall, Or.inl hold'⟩

end Unfunded

end Acemoglu.OverlappingGenerations
