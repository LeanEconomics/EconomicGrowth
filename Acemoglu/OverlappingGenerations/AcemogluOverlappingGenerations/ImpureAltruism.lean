/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import DiscreteTime.GeneralSolow
import Solow1956.Growth.GeneralSolowExamples
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Overlapping generations with impure altruism (Acemoglu §9.6)

Acemoglu, *Introduction to Modern Economic Growth*, §9.6, MS pp. 360–364, and Exercises 9.16,
9.18, 9.20. Dynasties `i` form a probability space `(I, μ)` (the book's `[0, 1]`); `B t i` is the
bequest received by the adult of dynasty `i` at date `t` (the book's `bᵢ(t−1)`), so that
`k(t) = ∫ B t dμ` (9.26). Technology satisfies the Solow library's `Technology` (Assumptions 1–2),
with `w(k) = f(k) − kf′(k)` (9.24) and `R(k) = f′(k)` (9.25).

* The individual's problem `max a log c + b log b′` s.t. `c + b′ ≤ y` has the unique solution
  `c = ay/(a+b)`, `b′ = by/(a+b)` (`altruism_optimal_iff`); with `(a, b) = (1, β)` this is (9.27),
  `bᵢ = βyᵢ/(1+β)` (`equation_9_27`).
* Definition 9.2 (`AltruismEqm`); every equilibrium follows the linear bequest rule
  (`altruism_rule_of_eqm`); aggregating gives (9.28) `k(t+1) = βf(k(t))/(1+β)`
  (`equation_9_28`).
* Proposition 9.9: there is a unique equilibrium from any nonnegative initial distribution with
  positive mean (`proposition_9_9_exists_unique`); (9.29) has a unique positive solution `k*` and
  `k(t)` converges monotonically to it (`equation_9_29`, `proposition_9_9_aggregate`, from the
  discrete Solow theorem `Solow1956.DiscreteTime.general_solow` with `δ = 1`, `γ = 1`);
  `R* < (1+β)/β` (`proposition_9_9_R_lt`); (9.30) `b* = βw*/(1 + β(1 − R*))` is the fixed point
  of the steady-state bequest map and equals `k*` (`equation_9_30`); and every dynasty's bequest
  converges to `b*`, so wealth converges to full equality (`proposition_9_9_bequest`,
  `proposition_9_9`). The convergence of the non-autonomous linear recursion
  `x(t+1) = a(t) + ρ(t)x(t)` is `altruism_linear_tendsto`.
* Exercise 9.16: with utility `c^η b^{1−η}` the bequest is `(1−η)y` (`exercise_9_16_optimal`), so
  the economy is the same with saving share `1 − η` (`exercise_9_16`).
* Exercise 9.18 (`f(k) = Ak^α`): the gap between two dynasties is multiplied by `sR(k(t))`, and
  from a low enough `k(0)` it widens (`exercise_9_18_gap`, `exercise_9_18`).
* Exercise 9.20: with `f(k) = k^α` and `α < β/(1+β)` the steady state exceeds the golden rule
  `f′(k_gold) = 1` (`exercise_9_20_general`, instance `exercise_9_20`).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology MeasureTheory Solow1956.Neoclassical

section Individual

/-- The individual's problem (9.22)–(9.23) with weights `a` on `log c` and `b` on `log b′`:
`(c, x)` is feasible (`c, x > 0`, `c + x ≤ y`) and maximises `a log c + b log x`. -/
def AltruismOptimal (a b y c x : ℝ) : Prop :=
  0 < c ∧ 0 < x ∧ c + x ≤ y ∧ ∀ c' x', 0 < c' → 0 < x' → c' + x' ≤ y →
    a * Real.log c' + b * Real.log x' ≤ a * Real.log c + b * Real.log x

/-- `log z ≤ log z₀ + z/z₀ − 1`, with equality only at `z = z₀`. -/
theorem altruism_log_le {z z0 : ℝ} (hz : 0 < z) (hz0 : 0 < z0) :
    Real.log z ≤ Real.log z0 + z / z0 - 1 ∧ (z ≠ z0 → Real.log z < Real.log z0 + z / z0 - 1) := by
  have hq : 0 < z / z0 := div_pos hz hz0
  have e : Real.log (z / z0) = Real.log z - Real.log z0 := Real.log_div hz.ne' hz0.ne'
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hq], fun hne => ?_⟩
  have hne' : z / z0 ≠ 1 := by
    intro h
    exact hne (by field_simp at h; linarith)
  linarith [Real.log_lt_sub_one_of_pos hq hne']

/-- Any feasible plan is weakly worse than `(ay/(a+b), by/(a+b))`, strictly unless equal. -/
theorem altruism_value_le {a b y c' x' : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (hc' : 0 < c') (hx' : 0 < x') (hbud : c' + x' ≤ y) :
    a * Real.log c' + b * Real.log x' ≤
        a * Real.log (a * y / (a + b)) + b * Real.log (b * y / (a + b)) ∧
      ((c' ≠ a * y / (a + b) ∨ x' ≠ b * y / (a + b)) →
        a * Real.log c' + b * Real.log x' <
          a * Real.log (a * y / (a + b)) + b * Real.log (b * y / (a + b))) := by
  have hc0 : 0 < a * y / (a + b) := by positivity
  have hx0 : 0 < b * y / (a + b) := by positivity
  obtain ⟨h1, h1s⟩ := altruism_log_le hc' hc0
  obtain ⟨h2, h2s⟩ := altruism_log_le hx' hx0
  have hab : 0 < a + b := by linarith
  have key : a * (c' / (a * y / (a + b)) - 1) + b * (x' / (b * y / (a + b)) - 1) =
      (a + b) * ((c' + x') / y - 1) := by
    field_simp
    ring
  have hle : (a + b) * ((c' + x') / y - 1) ≤ 0 := by
    have : (c' + x') / y ≤ 1 := by rw [div_le_one hy]; exact hbud
    nlinarith
  refine ⟨by nlinarith, fun hne => ?_⟩
  rcases hne with hne | hne
  · have := h1s hne; nlinarith
  · have := h2s hne; nlinarith

/-- The individual's problem has the unique solution `c = ay/(a+b)`, `b′ = by/(a+b)`. -/
theorem altruism_optimal_iff {a b y c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    AltruismOptimal a b y c x ↔ c = a * y / (a + b) ∧ x = b * y / (a + b) := by
  have hab : 0 < a + b := by linarith
  constructor
  · rintro ⟨hc, hx, hbud, hmax⟩
    by_contra hne
    rw [not_and_or] at hne
    have hs := (altruism_value_le ha hb hy hc hx hbud).2 hne
    have := hmax (a * y / (a + b)) (b * y / (a + b)) (by positivity) (by positivity)
      (by rw [← add_div, ← add_mul, mul_div_right_comm, div_self hab.ne', one_mul])
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by positivity, by positivity, ?_, fun c' x' hc' hx' hbud =>
      (altruism_value_le ha hb hy hc' hx' hbud).1⟩
    rw [← add_div, ← add_mul, mul_div_right_comm, div_self hab.ne', one_mul]

/-- Acemoglu, (9.27), MS p. 362: with `log c + β log b`, the bequest is `b = βy/(1+β)` (and
consumption `y/(1+β)`), the unique solution of (9.22)–(9.23). -/
theorem equation_9_27 {β y c x : ℝ} (hβ : 0 < β) (hy : 0 < y) :
    AltruismOptimal 1 β y c x ↔ c = y / (1 + β) ∧ x = β / (1 + β) * y := by
  rw [altruism_optimal_iff one_pos hβ hy, one_mul, div_mul_eq_mul_div]

/-- The optimal choice under the Cobb–Douglas warm glow `c^η b^{1−η}` (Exercise 9.16). -/
def AltruismCDOptimal (η y c x : ℝ) : Prop :=
  0 < c ∧ 0 < x ∧ c + x ≤ y ∧ ∀ c' x', 0 < c' → 0 < x' → c' + x' ≤ y →
    c' ^ η * x' ^ (1 - η) ≤ c ^ η * x ^ (1 - η)

/-- Acemoglu, Exercise 9.16, MS p. 379: with utility `c^η b^{1−η}`, `η ∈ (0, 1)`, the unique
optimum is `c = ηy`, bequest `b = (1−η)y` (maximising `c^η b^{1−η}` is maximising
`η log c + (1−η) log b`). -/
theorem exercise_9_16_optimal {η y c x : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hy : 0 < y) :
    AltruismCDOptimal η y c x ↔ c = η * y ∧ x = (1 - η) * y := by
  have hb : 0 < 1 - η := by linarith
  have key : ∀ c x : ℝ, 0 < c → 0 < x →
      c ^ η * x ^ (1 - η) = Real.exp (η * Real.log c + (1 - η) * Real.log x) := by
    intro c x hc hx
    rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hx, ← Real.exp_add]
    ring_nf
  have hiff : AltruismCDOptimal η y c x ↔ AltruismOptimal η (1 - η) y c x := by
    unfold AltruismCDOptimal AltruismOptimal
    constructor
    · rintro ⟨hc, hx, hbud, hmax⟩
      refine ⟨hc, hx, hbud, fun c' x' hc' hx' hb' => ?_⟩
      have := hmax c' x' hc' hx' hb'
      rwa [key c' x' hc' hx', key c x hc hx, Real.exp_le_exp] at this
    · rintro ⟨hc, hx, hbud, hmax⟩
      refine ⟨hc, hx, hbud, fun c' x' hc' hx' hb' => ?_⟩
      rw [key c' x' hc' hx', key c x hc hx, Real.exp_le_exp]
      exact hmax c' x' hc' hx' hb'
  rw [hiff, altruism_optimal_iff hη0 hb hy]
  simp

end Individual

section Equilibrium

variable {I : Type*} [MeasurableSpace I]

/-- Acemoglu, Definition 9.2, MS p. 362: an equilibrium with warm-glow preferences
`a log c + b log b′` (the book: `a = 1`, `b = β`): bequest distributions `B t` (integrable),
`k(t) = ∫ B t dμ` (9.26), and every adult's `(c, B(t+1))` solves (9.22)–(9.23) at income
`w(k(t)) + R(k(t))B t i`, with `w(k) = f(k) − kf′(k)`, `R(k) = f′(k)`. -/
def AltruismEqm (μ : Measure I) (a b : ℝ) (f fp : ℝ → ℝ) (B c : ℕ → I → ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, Integrable (B t) μ ∧ k t = ∫ i, B t i ∂μ ∧ ∀ i,
    AltruismOptimal a b (f (k t) - k t * fp (k t) + fp (k t) * B t i) (c t i) (B (t + 1) i)

/-- Bequest dynamics under a linear rule `B(t+1) = s(w(k(t)) + R(k(t))B(t))`, with `k = ∫ B`. -/
def AltruismRule (μ : Measure I) (s : ℝ) (f fp : ℝ → ℝ) (B : ℕ → I → ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, Integrable (B t) μ ∧ k t = ∫ i, B t i ∂μ ∧ ∀ i,
    B (t + 1) i = s * (f (k t) - k t * fp (k t) + fp (k t) * B t i)

/-- In an equilibrium, bequests follow the linear rule with share `b/(a+b)` (`β/(1+β)` in the
book). -/
theorem altruism_rule_of_eqm {μ : Measure I} {a b : ℝ} {f fp : ℝ → ℝ} {B c : ℕ → I → ℝ}
    {k : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b) (h : AltruismEqm μ a b f fp B c k) :
    AltruismRule μ (b / (a + b)) f fp B k := by
  intro t
  refine ⟨(h t).1, (h t).2.1, fun i => ?_⟩
  have hopt := (h t).2.2 i
  have hy : 0 < f (k t) - k t * fp (k t) + fp (k t) * B t i := by
    obtain ⟨hc, hx, hbud, -⟩ := hopt
    linarith
  rw [((altruism_optimal_iff ha hb hy).1 hopt).2]
  ring

/-- Acemoglu, (9.28), MS p. 363: aggregating the bequest rule over dynasties,
`k(t+1) = s f(k(t))` (with `s = β/(1+β)`), using `w(k) + R(k)k = f(k)`. The aggregate dynamics do
not depend on the distribution. -/
theorem equation_9_28 {μ : Measure I} [IsProbabilityMeasure μ] {s : ℝ} {f fp : ℝ → ℝ}
    {B : ℕ → I → ℝ} {k : ℕ → ℝ} (h : AltruismRule μ s f fp B k) (t : ℕ) :
    k (t + 1) = s * f (k t) := by
  obtain ⟨hint, hk, hB⟩ := h t
  rw [(h (t + 1)).2.1]
  have e : (fun i => B (t + 1) i) = fun i => s * (f (k t) - k t * fp (k t) + fp (k t) * B t i) :=
    funext hB
  rw [e, integral_const_mul, integral_add (integrable_const _) (hint.const_mul _),
    integral_const_mul, integral_const, ← hk]
  simp only [probReal_univ, one_smul]
  ring

/-- The bequest distributions generated by the linear rule from `B₀`. -/
noncomputable def altruismPath (μ : Measure I) (s : ℝ) (f fp : ℝ → ℝ) (B0 : I → ℝ) : ℕ → I → ℝ
  | 0 => B0
  | t + 1 => fun i => s * (f (∫ j, altruismPath μ s f fp B0 t j ∂μ) -
      (∫ j, altruismPath μ s f fp B0 t j ∂μ) * fp (∫ j, altruismPath μ s f fp B0 t j ∂μ) +
      fp (∫ j, altruismPath μ s f fp B0 t j ∂μ) * altruismPath μ s f fp B0 t i)

/-- The generated path follows the rule. -/
theorem altruism_path_rule {μ : Measure I} [IsFiniteMeasure μ] {s : ℝ} {f fp : ℝ → ℝ}
    {B0 : I → ℝ} (hB0 : Integrable B0 μ) :
    AltruismRule μ s f fp (altruismPath μ s f fp B0)
      (fun t => ∫ i, altruismPath μ s f fp B0 t i ∂μ) := by
  have hint : ∀ t, Integrable (altruismPath μ s f fp B0 t) μ := by
    intro t
    induction t with
    | zero => exact hB0
    | succ t ih => exact ((integrable_const _).add (ih.const_mul _)).const_mul s
  exact fun t => ⟨hint t, rfl, fun i => rfl⟩

/-- Under the rule, two bequest paths with the same start coincide. -/
theorem altruism_rule_unique {μ : Measure I} {s : ℝ} {f fp : ℝ → ℝ} {B B' : ℕ → I → ℝ}
    {k k' : ℕ → ℝ} (h : AltruismRule μ s f fp B k) (h' : AltruismRule μ s f fp B' k')
    (h0 : B 0 = B' 0) : B = B' ∧ k = k' := by
  have hB : ∀ t, B t = B' t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      funext i
      rw [(h t).2.2 i, (h' t).2.2 i, (h t).2.1, (h' t).2.1, ih]
  refine ⟨funext hB, funext fun t => ?_⟩
  rw [(h t).2.1, (h' t).2.1, hB t]

/-- Along the rule from a nonnegative `B₀` with positive mean, with `w > 0`, `R > 0` on
`k > 0`, bequests stay nonnegative and capital positive. -/
theorem altruism_rule_pos {μ : Measure I} [IsProbabilityMeasure μ] {s : ℝ} {f fp : ℝ → ℝ}
    {B : ℕ → I → ℝ} {k : ℕ → ℝ} (hs : 0 < s) (hw : ∀ x, 0 < x → 0 < f x - x * fp x)
    (hR : ∀ x, 0 < x → 0 < fp x) (h : AltruismRule μ s f fp B k) (hB0 : ∀ i, 0 ≤ B 0 i)
    (hk0 : 0 < k 0) : ∀ t, 0 < k t ∧ ∀ i, 0 ≤ B t i := by
  intro t
  induction t with
  | zero => exact ⟨hk0, hB0⟩
  | succ t ih =>
    obtain ⟨hk, hBt⟩ := ih
    refine ⟨?_, fun i => ?_⟩
    · rw [equation_9_28 h t]
      have : 0 < f (k t) := by
        have := hw (k t) hk
        have := mul_pos hk (hR (k t) hk)
        linarith
      positivity
    · rw [(h t).2.2 i]
      have := hw (k t) hk
      have := mul_nonneg (hR (k t) hk).le (hBt i)
      positivity

/-- Acemoglu, Proposition 9.9 (existence and uniqueness), MS p. 364: from any integrable,
nonnegative initial distribution `B₀` with positive mean there is exactly one equilibrium
(Definition 9.2, `a = 1`, `b = β`). -/
theorem proposition_9_9_exists_unique {μ : Measure I} [IsProbabilityMeasure μ] {β : ℝ}
    {f : ℝ → ℝ} (hf : Technology f) (hβ : 0 < β) {B0 : I → ℝ} (hB0 : Integrable B0 μ)
    (hB0n : ∀ i, 0 ≤ B0 i) (hk0 : 0 < ∫ i, B0 i ∂μ) :
    ∃ B c : ℕ → I → ℝ, ∃ k : ℕ → ℝ, AltruismEqm μ 1 β f (deriv f) B c k ∧ B 0 = B0 ∧
      ∀ B' c' : ℕ → I → ℝ, ∀ k' : ℕ → ℝ, AltruismEqm μ 1 β f (deriv f) B' c' k' → B' 0 = B0 →
        B' = B ∧ c' = c ∧ k' = k := by
  have hw : ∀ x, 0 < x → 0 < f x - x * deriv f x := fun x hx => by
    have := hf.output_gap hx; linarith
  have hR : ∀ x, 0 < x → 0 < deriv f x := hf.marginal_positive
  set s := β / (1 + β) with hs
  have hspos : 0 < s := by positivity
  set B := altruismPath μ s f (deriv f) B0 with hBdef
  set k : ℕ → ℝ := fun t => ∫ i, B t i ∂μ with hkdef
  have hrule : AltruismRule μ s f (deriv f) B k := altruism_path_rule hB0
  have hpos := altruism_rule_pos hspos hw hR hrule hB0n hk0
  set c : ℕ → I → ℝ := fun t i => (f (k t) - k t * deriv f (k t) + deriv f (k t) * B t i) /
    (1 + β) with hcdef
  have hy : ∀ t i, 0 < f (k t) - k t * deriv f (k t) + deriv f (k t) * B t i := fun t i => by
    have := hw (k t) (hpos t).1
    have := mul_nonneg (hR (k t) (hpos t).1).le ((hpos t).2 i)
    linarith
  have heqm : AltruismEqm μ 1 β f (deriv f) B c k := by
    intro t
    refine ⟨(hrule t).1, rfl, fun i => ?_⟩
    rw [equation_9_27 hβ (hy t i), (hrule t).2.2 i]
    exact ⟨rfl, rfl⟩
  refine ⟨B, c, k, heqm, rfl, fun B' c' k' heqm' h0 => ?_⟩
  have hrule' := altruism_rule_of_eqm one_pos hβ heqm'
  have hsimp : β / (1 + β) = s := rfl
  rw [hsimp] at hrule'
  obtain ⟨hBB, hkk⟩ := altruism_rule_unique hrule' hrule (by rw [h0]; rfl)
  refine ⟨hBB, funext fun t => funext fun i => ?_, hkk⟩
  have hopt := (heqm' t).2.2 i
  rw [hBB, hkk] at hopt
  rw [((equation_9_27 hβ (hy t i)).1 hopt).1]

end Equilibrium

section Dynamics

/-- The discrete Solow map with `δ = 1` and `γ = 1` is `k ↦ s f(k)`. -/
theorem altruism_next_eq {f : ℝ → ℝ} {s k : ℝ} :
    Solow1956.DiscreteTime.next f s 1 1 k = s * f k := by
  simp [Solow1956.DiscreteTime.next]

/-- The parameters `(s, δ, γ) = (s, 1, 1)` are admissible for the discrete Solow theorem. -/
theorem altruism_params {s : ℝ} (hs : 0 < s) : Solow1956.DiscreteTime.Params s 1 1 :=
  ⟨hs, le_rfl, one_pos, by norm_num⟩

/-- Acemoglu, (9.29), MS p. 363: `k* = s f(k*)` has a unique positive solution. -/
theorem equation_9_29 {f : ℝ → ℝ} (hf : Technology f) {s : ℝ} (hs : 0 < s) :
    ∃ ks, 0 < ks ∧ ks = s * f ks ∧ ∀ k, 0 < k → k = s * f k → k = ks := by
  obtain ⟨ks, hks, hfix, huniq, -⟩ :=
    Solow1956.DiscreteTime.general_solow hf (altruism_params hs) one_pos
  refine ⟨ks, hks, by rw [altruism_next_eq] at hfix; exact hfix.symm, fun k hk he => ?_⟩
  exact huniq k hk (by rw [altruism_next_eq]; exact he.symm)

/-- Acemoglu, Proposition 9.9 (aggregate dynamics), MS p. 364: along `k(t+1) = s f(k(t))` from
`k(0) > 0`, `k(t)` is positive, monotone towards `k*` and converges to it. -/
theorem proposition_9_9_aggregate {f : ℝ → ℝ} (hf : Technology f) {s ks : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hfix : ks = s * f ks) {k : ℕ → ℝ} (hk0 : 0 < k 0)
    (hk : ∀ t, k (t + 1) = s * f (k t)) :
    (∀ t, 0 < k t) ∧ (k 0 < ks → StrictMono k ∧ ∀ t, k t < ks) ∧
      (ks < k 0 → StrictAnti k ∧ ∀ t, ks < k t) ∧ Tendsto k atTop (𝓝 ks) := by
  obtain ⟨ks', hks', hfix', huniq, l, hl0, hl, hlow, hhigh, -, -, hlim, hall⟩ :=
    Solow1956.DiscreteTime.general_solow hf (altruism_params hs) hk0
  have he : ks = ks' := huniq ks hks (by rw [altruism_next_eq]; exact hfix.symm)
  have hkl : k = l := hall k rfl (fun t => by rw [altruism_next_eq]; exact hk t)
  subst he
  subst hkl
  exact ⟨fun t => (hl t).1, hlow, hhigh, hlim⟩

/-- Acemoglu, MS p. 364: at the steady state `R* = f′(k*) < f(k*)/k* = 1/s`; with
`s = β/(1+β)`, `R* < (1+β)/β`. -/
theorem proposition_9_9_R_lt {f : ℝ → ℝ} (hf : Technology f) {β ks : ℝ} (hβ : 0 < β)
    (hks : 0 < ks) (hfix : ks = β / (1 + β) * f ks) : deriv f ks < (1 + β) / β := by
  have hgap := hf.output_gap hks
  have e : f ks = (1 + β) / β * ks := by
    conv_rhs => rw [hfix]
    field_simp
  rw [e] at hgap
  exact lt_of_mul_lt_mul_right hgap hks.le

/-- Acemoglu, (9.30), MS p. 363: when `R* < (1+β)/β`, `b* = βw*/(1 + β(1 − R*))` is the fixed
point of the steady-state bequest map `b ↦ β(w* + R*b)/(1+β)`; at the steady state
`w* + R*k* = f(k*)`, `b* = k*`. -/
theorem equation_9_30 {f : ℝ → ℝ} {β ks R : ℝ} (hβ : 0 < β) (hR : R < (1 + β) / β)
    (hfix : ks = β / (1 + β) * f ks) :
    0 < 1 + β * (1 - R) ∧
      β * (f ks - ks * R) / (1 + β * (1 - R)) =
        β / (1 + β) * (f ks - ks * R + R * (β * (f ks - ks * R) / (1 + β * (1 - R)))) ∧
      β * (f ks - ks * R) / (1 + β * (1 - R)) = ks := by
  have hd : 0 < 1 + β * (1 - R) := by
    rw [lt_div_iff₀ hβ] at hR; nlinarith
  refine ⟨hd, ?_, ?_⟩
  · field_simp
    ring
  · rw [div_eq_iff hd.ne']
    have e : f ks = (1 + β) / β * ks := by
      conv_rhs => rw [hfix]
      field_simp
    rw [e]
    field_simp
    ring

/-- Convergence of the non-autonomous linear recursion `x(t+1) = a(t) + ρ(t)x(t)` with
`a(t) → A`, `ρ(t) → P < 1`, `ρ(t) ≥ 0`: `x(t) → A/(1 − P)`. -/
theorem altruism_linear_tendsto {a ρ x : ℕ → ℝ} {A P : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hρ : Tendsto ρ atTop (𝓝 P)) (hρ0 : ∀ t, 0 ≤ ρ t) (hP : P < 1)
    (hx : ∀ t, x (t + 1) = a t + ρ t * x t) : Tendsto x atTop (𝓝 (A / (1 - P))) := by
  set xs := A / (1 - P) with hxs
  have h1P : (1 - P) ≠ 0 := (sub_pos.2 hP).ne'
  have hxsA : A = (1 - P) * xs := by rw [hxs]; field_simp
  set q := (1 + P) / 2 with hq
  have hPq : P < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hP0 : 0 ≤ P := ge_of_tendsto' hρ hρ0
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hε : Tendsto (fun t => a t - A + (ρ t - P) * xs) atTop (𝓝 0) := by
    have := (ha.sub_const A).add ((hρ.sub_const P).mul_const xs)
    simpa using this
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hη : 0 < δ * (1 - q) / 2 := by
    have : 0 < 1 - q := by linarith
    positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((hρ.eventually (eventually_le_nhds hPq)).and
    ((Metric.tendsto_nhds.1 hε) _ hη))
  set e0 := |x N1 - xs| with he0
  -- the error bound after `N1`
  have hbound : ∀ m, |x (N1 + m) - xs| ≤ q ^ m * e0 + δ / 2 := by
    intro m
    induction m with
    | zero => simp [he0]; linarith
    | succ m ih =>
      obtain ⟨hρq, hεη⟩ := hN1 (N1 + m) (by omega)
      rw [Real.dist_eq, sub_zero] at hεη
      have e : x (N1 + (m + 1)) - xs =
          (a (N1 + m) - A + (ρ (N1 + m) - P) * xs) + ρ (N1 + m) * (x (N1 + m) - xs) := by
        rw [show N1 + (m + 1) = N1 + m + 1 by ring, hx, hxsA]; ring
      rw [e]
      have h1 := abs_add_le (a (N1 + m) - A + (ρ (N1 + m) - P) * xs)
        (ρ (N1 + m) * (x (N1 + m) - xs))
      rw [abs_mul, abs_of_nonneg (hρ0 _)] at h1
      have h2 : ρ (N1 + m) * |x (N1 + m) - xs| ≤ q * (q ^ m * e0 + δ / 2) :=
        mul_le_mul hρq ih (abs_nonneg _) hq0
      rw [pow_succ]
      nlinarith
  have hpow : Tendsto (fun m => q ^ m * e0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const e0
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hpow.eventually (eventually_lt_nhds (half_pos hδ)))
  refine ⟨N1 + M, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = N1 + m := ⟨t - N1, by omega⟩
  rw [Real.dist_eq]
  have := hbound m
  have := hM m (by omega)
  linarith

/-- Acemoglu, Proposition 9.9 (convergence to equality), MS pp. 363–364: if `k(t) → k*` and
`sR* < 1`, every dynasty's bequest `B(t+1) = s(w(k(t)) + R(k(t))B(t))` converges to
`b* = sw*/(1 − sR*)`; with `s = β/(1+β)` this is `βw*/(1 + β(1 − R*))`. -/
theorem proposition_9_9_bequest {f : ℝ → ℝ} (hf : Technology f) {s ks : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hsR : s * deriv f ks < 1) {k : ℕ → ℝ} (hkpos : ∀ t, 0 < k t)
    (hk : Tendsto k atTop (𝓝 ks)) {b : ℕ → ℝ}
    (hb : ∀ t, b (t + 1) = s * (f (k t) - k t * deriv f (k t) + deriv f (k t) * b t)) :
    Tendsto b atTop (𝓝 (s * (f ks - ks * deriv f ks) / (1 - s * deriv f ks))) := by
  have hcR : ContinuousAt (deriv f) ks :=
    hf.derivative_continuous.continuousAt (Ioi_mem_nhds hks)
  have hcf : ContinuousAt f ks := (hf.differentiable ks hks).continuousAt
  have hR : Tendsto (fun t => deriv f (k t)) atTop (𝓝 (deriv f ks)) := hcR.tendsto.comp hk
  have hfk : Tendsto (fun t => f (k t)) atTop (𝓝 (f ks)) := hcf.tendsto.comp hk
  have hwk : Tendsto (fun t => s * (f (k t) - k t * deriv f (k t))) atTop
      (𝓝 (s * (f ks - ks * deriv f ks))) := (hfk.sub (hk.mul hR)).const_mul s
  have hρ : Tendsto (fun t => s * deriv f (k t)) atTop (𝓝 (s * deriv f ks)) := hR.const_mul s
  exact altruism_linear_tendsto hwk hρ
    (fun t => (mul_pos hs (hf.marginal_positive _ (hkpos t))).le) hsR
    (fun t => by rw [hb t]; ring)

/-- Acemoglu, Proposition 9.9, MS p. 364 (warm glow `log c + β log b`): from any integrable
nonnegative initial distribution with positive mean there is a unique equilibrium; in it
`k(t+1) = βf(k(t))/(1+β)` (9.28), `k(t)` converges monotonically to the unique `k*` of (9.29),
`R* < (1+β)/β`, and every dynasty's bequest converges to `b* = βw*/(1 + β(1 − R*))` (9.30). -/
theorem proposition_9_9 {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsProbabilityMeasure μ]
    {β : ℝ} {f : ℝ → ℝ} (hf : Technology f) (hβ : 0 < β) {B0 : I → ℝ} (hB0 : Integrable B0 μ)
    (hB0n : ∀ i, 0 ≤ B0 i) (hk0 : 0 < ∫ i, B0 i ∂μ) :
    ∃ B c : ℕ → I → ℝ, ∃ k : ℕ → ℝ, ∃ ks : ℝ,
      AltruismEqm μ 1 β f (deriv f) B c k ∧ B 0 = B0 ∧
      (∀ B' c' : ℕ → I → ℝ, ∀ k' : ℕ → ℝ, AltruismEqm μ 1 β f (deriv f) B' c' k' → B' 0 = B0 →
        B' = B ∧ c' = c ∧ k' = k) ∧
      (∀ t, k (t + 1) = β / (1 + β) * f (k t)) ∧
      0 < ks ∧ ks = β / (1 + β) * f ks ∧ (∀ x, 0 < x → x = β / (1 + β) * f x → x = ks) ∧
      (k 0 < ks → StrictMono k) ∧ (ks < k 0 → StrictAnti k) ∧ Tendsto k atTop (𝓝 ks) ∧
      deriv f ks < (1 + β) / β ∧
      ∀ i, Tendsto (fun t => B t i) atTop
        (𝓝 (β * (f ks - ks * deriv f ks) / (1 + β * (1 - deriv f ks)))) := by
  obtain ⟨B, c, k, heqm, hB0', huniq⟩ := proposition_9_9_exists_unique hf hβ hB0 hB0n hk0
  have hs : 0 < β / (1 + β) := by positivity
  have hrule := altruism_rule_of_eqm one_pos hβ heqm
  have h928 := equation_9_28 hrule
  obtain ⟨ks, hks, hfix, hu⟩ := equation_9_29 hf hs
  have hk00 : 0 < k 0 := by rw [(heqm 0).2.1, hB0']; exact hk0
  obtain ⟨hkpos, hlow, hhigh, hlim⟩ := proposition_9_9_aggregate hf hs hks hfix hk00 h928
  have hRlt := proposition_9_9_R_lt hf hβ hks hfix
  have hsR : β / (1 + β) * deriv f ks < 1 := by
    rw [lt_div_iff₀ hβ] at hRlt
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  refine ⟨B, c, k, ks, heqm, hB0', huniq, h928, hks, hfix, hu, fun h => (hlow h).1,
    fun h => (hhigh h).1, hlim, hRlt, fun i => ?_⟩
  have hb := proposition_9_9_bequest hf hs hks hsR hkpos hlim (b := fun t => B t i)
    (fun t => (hrule t).2.2 i)
  have e : β / (1 + β) * (f ks - ks * deriv f ks) / (1 - β / (1 + β) * deriv f ks) =
      β * (f ks - ks * deriv f ks) / (1 + β * (1 - deriv f ks)) := by
    have hd : 0 < 1 + β * (1 - deriv f ks) := (equation_9_30 hβ hRlt hfix).1
    have h1 : 1 - β / (1 + β) * deriv f ks = (1 + β * (1 - deriv f ks)) / (1 + β) := by
      field_simp; ring
    rw [h1]
    field_simp
  rwa [e] at hb

/-- Acemoglu, Exercise 9.16, MS p. 379: with `c^η b^{1−η}` the equilibrium bequest rule has share
`1 − η`, so `k(t+1) = (1−η)f(k(t))` and the conclusions of Proposition 9.9 hold with
`β/(1+β)` replaced by `1 − η`: a unique positive steady state `k* = (1−η)f(k*)`, monotone
convergence, and convergence of every dynasty to `b* = (1−η)w*/(1 − (1−η)R*)`. -/
theorem exercise_9_16 {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsProbabilityMeasure μ]
    {η : ℝ} {f : ℝ → ℝ} (hf : Technology f) (hη0 : 0 < η) (hη1 : η < 1) {B c : ℕ → I → ℝ}
    {k : ℕ → ℝ} (heqm : AltruismEqm μ η (1 - η) f (deriv f) B c k) (hk0 : 0 < k 0) :
    (∀ t, k (t + 1) = (1 - η) * f (k t)) ∧
      ∃ ks, 0 < ks ∧ ks = (1 - η) * f ks ∧ Tendsto k atTop (𝓝 ks) ∧
        ∀ i, Tendsto (fun t => B t i) atTop
          (𝓝 ((1 - η) * (f ks - ks * deriv f ks) / (1 - (1 - η) * deriv f ks))) := by
  have hs : 0 < 1 - η := by linarith
  have hrule := altruism_rule_of_eqm hη0 hs heqm
  have e : (1 - η) / (η + (1 - η)) = 1 - η := by rw [show η + (1 - η) = 1 by ring, div_one]
  rw [e] at hrule
  have h928 := equation_9_28 hrule
  obtain ⟨ks, hks, hfix, -⟩ := equation_9_29 hf hs
  obtain ⟨hkpos, -, -, hlim⟩ := proposition_9_9_aggregate hf hs hks hfix hk0 h928
  have hsR : (1 - η) * deriv f ks < 1 := by
    have h1 := mul_lt_mul_of_pos_left (hf.output_gap hks) hs
    rw [← hfix] at h1
    have h2 : ((1 - η) * deriv f ks) * ks < 1 * ks := by linarith
    exact lt_of_mul_lt_mul_right h2 hks.le
  exact ⟨h928, ks, hks, hfix, hlim, fun i =>
    proposition_9_9_bequest hf hs hks hsR hkpos hlim (fun t => (hrule t).2.2 i)⟩

end Dynamics

section Exercises

/-- Acemoglu, Exercise 9.18, MS p. 379: under the bequest rule the gap between two dynasties
evolves as `B(t+1)i − B(t+1)j = sR(k(t))(B(t)i − B(t)j)`; with `f(k) = Ak^α`,
`R(k) = αAk^{α−1}`. -/
theorem exercise_9_18_gap {I : Type*} [MeasurableSpace I] {μ : Measure I} {s : ℝ}
    {f fp : ℝ → ℝ} {B : ℕ → I → ℝ} {k : ℕ → ℝ} (h : AltruismRule μ s f fp B k) (t : ℕ)
    (i j : I) : B (t + 1) i - B (t + 1) j = s * fp (k t) * (B t i - B t j) := by
  rw [(h t).2.2 i, (h t).2.2 j]
  ring

/-- Acemoglu, Exercise 9.18, MS p. 379: with `f(k) = Ak^α` there is an initial capital stock from
which wealth inequality between any two unequal dynasties increases in the first period
(`sR(k(0)) > 1`); it can only be temporary, by Proposition 9.9. -/
theorem exercise_9_18 {I : Type*} [MeasurableSpace I] {μ : Measure I} {s A α : ℝ} (hs : 0 < s)
    (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ k0, 0 < k0 ∧ ∀ (B : ℕ → I → ℝ) (k : ℕ → ℝ),
      AltruismRule μ s (fun x => A * x ^ α) (fun x => α * A * x ^ (α - 1)) B k → k 0 = k0 →
        ∀ i j, B 0 i ≠ B 0 j → |B 0 i - B 0 j| < |B 1 i - B 1 j| := by
  set c := s * α * A / 2 with hc
  have hcpos : 0 < c := by positivity
  set k0 := c ^ (1 / (1 - α)) with hk0
  have hk0pos : 0 < k0 := Real.rpow_pos_of_pos hcpos _
  have hpow : k0 ^ (α - 1) = c⁻¹ := by
    rw [hk0, ← Real.rpow_mul hcpos.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by
      have : (1 - α) ≠ 0 := by linarith
      field_simp; ring
    rw [this, Real.rpow_neg_one]
  have hfac : 1 < s * (α * A * k0 ^ (α - 1)) := by
    rw [hpow, hc]
    field_simp
    norm_num
  refine ⟨k0, hk0pos, fun B k h hk i j hne => ?_⟩
  have key : B 1 i - B 1 j = (s * (α * A * k0 ^ (α - 1))) * (B 0 i - B 0 j) := by
    rw [exercise_9_18_gap h 0 i j, hk, mul_assoc]
  rw [key, abs_mul]
  have hpos : 0 < |B 0 i - B 0 j| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [abs_of_pos (by linarith : (0 : ℝ) < s * (α * A * k0 ^ (α - 1)))]
  nlinarith

/-- Acemoglu, Exercise 9.20, MS p. 379: in the warm-glow economy (`n = 0`, `δ = 1`, golden rule
`f′(k_gold) = 1`) with `f(k) = k^α` and saving share `s = β/(1+β) > α`, the steady state
`k* = s(k*)^α` has `f′(k*) = α/s < 1`, so `k* > k_gold = α^{1/(1−α)}`: overaccumulation. -/
theorem exercise_9_20_general {α s ks : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : α < s)
    (hks : 0 < ks) (hfix : ks = s * ks ^ α) :
    α * ks ^ (α - 1) = α / s ∧ α / s < 1 ∧ α * (α ^ (1 / (1 - α))) ^ (α - 1) = 1 ∧
      α ^ (1 / (1 - α)) < ks := by
  have hs0 : 0 < s := lt_trans hα0 hs
  have hR : α * ks ^ (α - 1) = α / s := by
    rw [Real.rpow_sub_one hks.ne']
    have e : ks ^ α = ks / s := by rw [eq_div_iff hs0.ne']; linarith
    rw [e]
    field_simp
  have hlt : α / s < 1 := by rw [div_lt_one hs0]; exact hs
  have hG : α * (α ^ (1 / (1 - α))) ^ (α - 1) = 1 := by
    rw [← Real.rpow_mul hα0.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by
      have : (1 - α) ≠ 0 := by linarith
      field_simp; ring
    rw [this, Real.rpow_neg_one]
    field_simp
  refine ⟨hR, hlt, hG, ?_⟩
  have hkG : 0 < α ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hα0 _
  have h : ks ^ (α - 1) < (α ^ (1 / (1 - α))) ^ (α - 1) := by
    have h1 : α * ks ^ (α - 1) < α * (α ^ (1 / (1 - α))) ^ (α - 1) := by
      rw [hR, hG]; exact hlt
    exact lt_of_mul_lt_mul_left h1 hα0.le
  exact (Real.rpow_lt_rpow_iff_of_neg hks hkG (by linarith)).1 h

/-- Acemoglu, Exercise 9.20, MS p. 379, an instance: with `f(k) = k^{1/3}` and `β = 1`
(`s = 1/2`) the warm-glow steady state exceeds the golden rule. -/
theorem exercise_9_20 :
    ∃ ks : ℝ, 0 < ks ∧ ks = 1 / (1 + 1) * ks ^ (1 / 3 : ℝ) ∧
      (1 / 3 : ℝ) ^ (1 / (1 - 1 / 3 : ℝ)) < ks := by
  have hf := technology_rpow (α := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨ks, hks, hfix, -⟩ := equation_9_29 hf (s := 1 / (1 + 1)) (by norm_num)
  refine ⟨ks, hks, hfix, ?_⟩
  exact (exercise_9_20_general (by norm_num) (by norm_num) (by norm_num) hks hfix).2.2.2

end Exercises

end Acemoglu.OverlappingGenerations
