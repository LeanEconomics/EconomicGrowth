/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # The infinite-horizon problem: admissibility, value, principle of optimality, HJB

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.1 and §7.3.3, MS pp. 273–283.

The problem (7.28)–(7.30) is to maximise `∫_{t₀}^∞ f(t, x, y)` subject to `ẋ = g(t, x, y)`,
`x(t₀) = x₀` and `lim x(t) ≥ x₁`. In Lean:

* `InfHorizonAdmissible f g t₀ x₀ x₁ x y`: `x(t₀) = x₀`; `x` is continuous on `[t₀, ∞)` and has
  derivative `g(t, x(t), y(t))` at every `t > t₀` outside a countable set (this covers the book's
  piecewise continuous controls, whose kinks are finitely many); `lim x ≥ x₁` in the liminf form
  `infHorizon_LimGe`; `f` and `g` along the path are integrable on bounded intervals; and the
  improper integral `∫_{t₀}^T f` converges as `T → ∞` (the book assumes every admissible pair has
  a finite value, MS p. 274). `infHorizonPayoff` is its limit.
* `InfHorizonOptimal`: admissible with the largest payoff; `infHorizonValue` is the value
  function (7.31), the supremum of the payoffs; `infHorizonValue_eq_of_optimal` is (7.32) at an
  optimum.
* Gluing and tails: `InfHorizonAdmissible.tail`, `InfHorizonAdmissible.glue`.
* Lemma 7.1 (principle of optimality, (7.33)): `lemma_7_1` (the tail of an optimal pair is
  optimal and `V(t₀, x₀) = ∫_{t₀}^{t₁} f + V(t₁, x̂(t₁))`), `lemma_7_1_tail_optimal`;
  `infHorizonValue_along_tendsto_zero`: `V(t, x̂(t)) → 0` along an optimal path.
* Theorem 7.10 (HJB along the optimal path, (7.37)): `theorem_7_10`, whenever `V` is
  differentiable at `(t, x̂(t))`, `ŷ` continuous at `t` and `x̂` differentiable at `t`.
* §7.3.3 (the sketch of Theorem 7.9 under a twice differentiable value function):
  `section_7_3_3_needle` (the limit step: the needle inequality for small `Δt` gives
  `f + V_t + V_x g ≤ 0`), `section_7_3_3_maximum_principle` (with (7.42) this gives the maximum
  principle (7.43)–(7.44)), `section_7_3_3_hy_zero` ((7.34)) and `section_7_3_3_costate`
  ((7.35), from the HJB inequality holding at all states near `x̂(t)`, which is what the book's
  "differentiating (7.42) with respect to x" needs). Instance: `section_7_3_3_instance`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section InfiniteHorizon

/-- Acemoglu, (7.30), MS p. 273: the terminal constraint `lim_{t → ∞} x(t) ≥ x₁`, in the liminf
form (the limit need not exist): for every `ε > 0`, eventually `x(t) ≥ x₁ − ε`. -/
def infHorizon_LimGe (x : ℝ → ℝ) (x1 : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, x1 - ε ≤ x t

/-- Acemoglu, (7.28)–(7.30), MS pp. 273–274: an admissible pair from `(t₀, x₀)`. -/
structure InfHorizonAdmissible (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop where
  init : x t0 = x0
  cont : ContinuousOn x (Ici t0)
  deriv : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt x (g t (x t) (y t)) t
  limGe : infHorizon_LimGe x x1
  intf : ∀ T, IntervalIntegrable (fun t => f t (x t) (y t)) volume t0 T
  intg : ∀ T, IntervalIntegrable (fun t => g t (x t) (y t)) volume t0 T
  conv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W)

/-- Acemoglu, (7.28), MS p. 273: the payoff `∫_{t₀}^∞ f(t, x(t), y(t)) dt` (an improper
integral, the limit of `∫_{t₀}^T` as `T → ∞`). -/
noncomputable def infHorizonPayoff (f : ℝ → ℝ → ℝ → ℝ) (t0 : ℝ) (x y : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun T => ∫ t in t0..T, f t (x t) (y t))

/-- Acemoglu, MS p. 274: an optimal pair (it reaches the maximal value). -/
def InfHorizonOptimal (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  InfHorizonAdmissible f g t0 x0 x1 x y ∧
    ∀ x' y', InfHorizonAdmissible f g t0 x0 x1 x' y' →
      infHorizonPayoff f t0 x' y' ≤ infHorizonPayoff f t0 x y

/-- Acemoglu, (7.31), MS p. 274: the value function `V(t₀, x₀)`, the supremum of the payoffs of
the admissible pairs from `(t₀, x₀)`. -/
noncomputable def infHorizonValue (f g : ℝ → ℝ → ℝ → ℝ) (x1 t0 x0 : ℝ) : ℝ :=
  sSup {W | ∃ x y, InfHorizonAdmissible f g t0 x0 x1 x y ∧ infHorizonPayoff f t0 x y = W}

variable {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}

/-- The truncated payoffs converge to the payoff. -/
theorem InfHorizonAdmissible.tendsto_payoff (h : InfHorizonAdmissible f g t0 x0 x1 x y) :
    Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 (infHorizonPayoff f t0 x y)) := by
  obtain ⟨W, hW⟩ := h.conv
  rw [infHorizonPayoff, hW.limUnder_eq]
  exact hW

/-- The payoff is the limit of any convergent sequence of truncations. -/
theorem infHorizonPayoff_eq_of_tendsto {W : ℝ}
    (hW : Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W)) :
    infHorizonPayoff f t0 x y = W := hW.limUnder_eq

/-- Acemoglu, (7.32), MS p. 274: at an optimal pair, the value is the payoff. -/
theorem infHorizonValue_eq_of_optimal (h : InfHorizonOptimal f g t0 x0 x1 x y) :
    infHorizonValue f g x1 t0 x0 = infHorizonPayoff f t0 x y := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, y, h.1, rfl⟩, ?_⟩
  rintro W ⟨x', y', h', rfl⟩
  exact h.2 x' y' h'

/-- Acemoglu, (7.32), MS p. 274: the value bounds every admissible payoff when an optimum
exists. -/
theorem infHorizonValue_ge (h : InfHorizonOptimal f g t0 x0 x1 x y) {x' y' : ℝ → ℝ}
    (h' : InfHorizonAdmissible f g t0 x0 x1 x' y') :
    infHorizonPayoff f t0 x' y' ≤ infHorizonValue f g x1 t0 x0 := by
  rw [infHorizonValue_eq_of_optimal h]
  exact h.2 x' y' h'

/-- Strong measurability near a point, from integrability on every bounded interval. -/
theorem infHorizon_stronglyMeasurableAtFilter {φ : ℝ → ℝ}
    (hφ : ∀ T, IntervalIntegrable φ volume t0 T) (t : ℝ) :
    StronglyMeasurableAtFilter φ (𝓝 t) volume := by
  have hI : IntervalIntegrable φ volume (t - 1) (t + 1) := (hφ (t - 1)).symm.trans (hφ (t + 1))
  refine ⟨Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (hI.1.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable

/-- The tail `(x, y)` restricted to `[t₁, ∞)` of an admissible pair from `(t₀, x₀)` is admissible
from `(t₁, x(t₁))`, and its payoff is the payoff minus `∫_{t₀}^{t₁} f`. -/
theorem InfHorizonAdmissible.tail (h : InfHorizonAdmissible f g t0 x0 x1 x y) {t1 : ℝ}
    (ht : t0 ≤ t1) :
    InfHorizonAdmissible f g t1 (x t1) x1 x y ∧
      infHorizonPayoff f t1 x y =
        infHorizonPayoff f t0 x y - ∫ t in t0..t1, f t (x t) (y t) := by
  have hint : ∀ T, IntervalIntegrable (fun t => f t (x t) (y t)) volume t1 T :=
    fun T => (h.intf t1).symm.trans (h.intf T)
  have heq : ∀ T, ∫ t in t1..T, f t (x t) (y t) =
      (∫ t in t0..T, f t (x t) (y t)) - ∫ t in t0..t1, f t (x t) (y t) := fun T =>
    (intervalIntegral.integral_interval_sub_left (h.intf T) (h.intf t1)).symm
  have hlim : Tendsto (fun T => ∫ t in t1..T, f t (x t) (y t)) atTop
      (𝓝 (infHorizonPayoff f t0 x y - ∫ t in t0..t1, f t (x t) (y t))) := by
    simp_rw [heq]
    exact h.tendsto_payoff.sub_const _
  obtain ⟨S, hS, hd⟩ := h.deriv
  refine ⟨⟨rfl, h.cont.mono (Ici_subset_Ici.2 ht), ⟨S, hS, fun t htt hts => hd t
    (lt_of_le_of_lt ht htt) hts⟩, h.limGe, hint, fun T => (h.intg t1).symm.trans (h.intg T),
    ⟨_, hlim⟩⟩, infHorizonPayoff_eq_of_tendsto hlim⟩

/-- Integrability of a glued path: `φ` along `x̂` up to `t₁`, along `x̃` afterwards. -/
theorem infHorizon_glue_intervalIntegrable (φ : ℝ → ℝ → ℝ → ℝ) {t1 : ℝ} (ht : t0 ≤ t1)
    {xh yh xt yt : ℝ → ℝ}
    (hh : ∀ T, IntervalIntegrable (fun t => φ t (xh t) (yh t)) volume t0 T)
    (htl : ∀ T, IntervalIntegrable (fun t => φ t (xt t) (yt t)) volume t1 T) (T : ℝ) :
    IntervalIntegrable (fun t => φ t (if t ≤ t1 then xh t else xt t)
      (if t ≤ t1 then yh t else yt t)) volume t0 T := by
  have h1 : IntervalIntegrable (fun t => φ t (if t ≤ t1 then xh t else xt t)
      (if t ≤ t1 then yh t else yt t)) volume t0 t1 := by
    refine IntervalIntegrable.congr (fun t htt => ?_) (hh t1)
    rw [uIoc_of_le ht] at htt
    simp [htt.2]
  have h2 : IntervalIntegrable (fun t => φ t (if t ≤ t1 then xh t else xt t)
      (if t ≤ t1 then yh t else yt t)) volume t1 T := by
    rcases le_total t1 T with hT | hT
    · refine IntervalIntegrable.congr (fun t htt => ?_) (htl T)
      rw [uIoc_of_le hT] at htt
      simp [not_le.2 htt.1]
    · refine IntervalIntegrable.congr (fun t htt => ?_) ((hh t1).symm.trans (hh T))
      rw [uIoc_of_ge hT] at htt
      simp [htt.2]
  exact h1.trans h2

/-- Gluing: follow an admissible `(x̂, ŷ)` from `(t₀, x₀)` up to `t₁ ≥ t₀`, then an admissible
`(x̃, ỹ)` from `(t₁, x̂(t₁))`. The result is admissible from `(t₀, x₀)` with payoff
`∫_{t₀}^{t₁} f(x̂, ŷ) + payoff(x̃, ỹ)`. -/
theorem InfHorizonAdmissible.glue {xh yh xt yt : ℝ → ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) {t1 : ℝ} (ht : t0 ≤ t1)
    (htl : InfHorizonAdmissible f g t1 (xh t1) x1 xt yt) :
    InfHorizonAdmissible f g t0 x0 x1 (fun t => if t ≤ t1 then xh t else xt t)
        (fun t => if t ≤ t1 then yh t else yt t) ∧
      infHorizonPayoff f t0 (fun t => if t ≤ t1 then xh t else xt t)
          (fun t => if t ≤ t1 then yh t else yt t) =
        (∫ t in t0..t1, f t (xh t) (yh t)) + infHorizonPayoff f t1 xt yt := by
  set X : ℝ → ℝ := fun t => if t ≤ t1 then xh t else xt t with hX
  set Y : ℝ → ℝ := fun t => if t ≤ t1 then yh t else yt t with hY
  have hint := infHorizon_glue_intervalIntegrable f ht hh.intf htl.intf
  have hconv : ∀ T, t1 ≤ T → ∫ t in t0..T, f t (X t) (Y t) =
      (∫ t in t0..t1, f t (xh t) (yh t)) + ∫ t in t1..T, f t (xt t) (yt t) := by
    intro T hT
    have hiT : IntervalIntegrable (fun t => f t (X t) (Y t)) volume t1 T :=
      (hint t1).symm.trans (hint T)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint t1) hiT]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t htt => ?_)
      rw [uIoc_of_le ht] at htt
      simp [htt.2]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t htt => ?_)
      rw [uIoc_of_le hT] at htt
      simp [not_le.2 htt.1]
  have hlim : Tendsto (fun T => ∫ t in t0..T, f t (X t) (Y t)) atTop
      (𝓝 ((∫ t in t0..t1, f t (xh t) (yh t)) + infHorizonPayoff f t1 xt yt)) := by
    refine Tendsto.congr' ?_ (htl.tendsto_payoff.const_add _)
    filter_upwards [eventually_ge_atTop t1] with T hT
    exact (hconv T hT).symm
  obtain ⟨Sh, hSh, hdh⟩ := hh.deriv
  obtain ⟨St, hSt, hdt⟩ := htl.deriv
  have hcont : ContinuousOn X (Ici t0) := by
    refine ContinuousOn.if (fun t ht' => ?_) ?_ ?_
    · have hfr : frontier {a : ℝ | a ≤ t1} = {t1} := frontier_Iic
      rw [hfr] at ht'
      rw [ht'.2]
      exact htl.init.symm
    · have hcl : closure {a : ℝ | a ≤ t1} = Iic t1 := closure_Iic t1
      rw [hcl]
      exact hh.cont.mono inter_subset_left
    · have hcl : closure {a : ℝ | ¬a ≤ t1} = Ici t1 := by
        simp only [not_le]
        exact closure_Ioi t1
      rw [hcl]
      exact htl.cont.mono inter_subset_right
  refine ⟨⟨by simp [hX, ht, hh.init], hcont, ⟨Sh ∪ St ∪ {t1}, (hSh.union hSt).union
      (countable_singleton t1), fun t htt hts => ?_⟩, ?_, hint,
      infHorizon_glue_intervalIntegrable g ht hh.intg htl.intg, ⟨_, hlim⟩⟩,
      infHorizonPayoff_eq_of_tendsto hlim⟩
  · simp only [mem_union, mem_singleton_iff, not_or] at hts
    rcases lt_or_gt_of_ne hts.2 with hlt | hgt
    · have hev : X =ᶠ[𝓝 t] xh :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by
          simp [hX, le_of_lt (mem_Iio.1 hs)]
      have hd := (hdh t htt hts.1.1).congr_of_eventuallyEq hev
      simpa [hX, hY, le_of_lt hlt] using hd
    · have hev : X =ᶠ[𝓝 t] xt :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => by
          simp [hX, not_le.2 (mem_Ioi.1 hs)]
      have hd := (hdt t hgt hts.1.2).congr_of_eventuallyEq hev
      simpa [hX, hY, not_le.2 hgt] using hd
  · intro ε hε
    filter_upwards [htl.limGe ε hε, eventually_gt_atTop t1] with t h1 h2
    simpa [hX, not_le.2 h2] using h1

/-- Acemoglu, Lemma 7.1 (principle of optimality), MS p. 275: the tail from `t₁ ≥ t₀` of an
optimal pair is optimal from `(t₁, x̂(t₁))`. -/
theorem lemma_7_1_tail_optimal (h : InfHorizonOptimal f g t0 x0 x1 x y) {t1 : ℝ}
    (ht : t0 ≤ t1) : InfHorizonOptimal f g t1 (x t1) x1 x y := by
  obtain ⟨htail, hpay⟩ := h.1.tail ht
  refine ⟨htail, fun x' y' h' => ?_⟩
  obtain ⟨hg, hgpay⟩ := h.1.glue ht h'
  have := h.2 _ _ hg
  rw [hgpay] at this
  rw [hpay]
  linarith

/-- Acemoglu, Lemma 7.1 (principle of optimality), (7.33), MS p. 275:
`V(t₀, x₀) = ∫_{t₀}^{t₁} f(t, x̂, ŷ) dt + V(t₁, x̂(t₁))` for all `t₁ ≥ t₀`. -/
theorem lemma_7_1 (h : InfHorizonOptimal f g t0 x0 x1 x y) {t1 : ℝ} (ht : t0 ≤ t1) :
    infHorizonValue f g x1 t0 x0 =
      (∫ t in t0..t1, f t (x t) (y t)) + infHorizonValue f g x1 t1 (x t1) := by
  rw [infHorizonValue_eq_of_optimal h, infHorizonValue_eq_of_optimal (lemma_7_1_tail_optimal h ht),
    (h.1.tail ht).2]
  ring

/-- Along an optimal path, `V(t, x̂(t)) → 0` as `t → ∞` (the tails of a convergent integral). -/
theorem infHorizonValue_along_tendsto_zero (h : InfHorizonOptimal f g t0 x0 x1 x y) :
    Tendsto (fun t => infHorizonValue f g x1 t (x t)) atTop (𝓝 0) := by
  have hev : ∀ᶠ t in atTop, infHorizonValue f g x1 t (x t) =
      infHorizonPayoff f t0 x y - ∫ s in t0..t, f s (x s) (y s) := by
    filter_upwards [eventually_ge_atTop t0] with t ht
    linarith [lemma_7_1 h ht, infHorizonValue_eq_of_optimal h]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have := h.1.tendsto_payoff.const_sub (infHorizonPayoff f t0 x y)
  simpa using this

/-- Acemoglu, Theorem 7.10 (Hamilton–Jacobi–Bellman equation along the optimal path), (7.37),
MS p. 277. Let `(x̂, ŷ)` be optimal from `(t₀, x₀)` and `t > t₀` a date at which `x̂` has
derivative `g(t, x̂(t), ŷ(t))`, the payoff flow is continuous, and `V` is (Fréchet) differentiable
at `(t, x̂(t))` with derivative `L`. Then
`f(t, x̂, ŷ) + V_t + V_x · g(t, x̂, ŷ) = 0` with `V_t = L(1, 0)`, `V_x = L(0, 1)`. -/
theorem theorem_7_10 (h : InfHorizonOptimal f g t0 x0 x1 x y) {t : ℝ} (ht : t0 < t)
    (hx : HasDerivAt x (g t (x t) (y t)) t)
    (hfc : ContinuousAt (fun s => f s (x s) (y s)) t) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => infHorizonValue f g x1 p.1 p.2) L (t, x t)) :
    f t (x t) (y t) + L (1, 0) + L (0, 1) * g t (x t) (y t) = 0 := by
  have hpath : HasDerivAt (fun s => (s, x s)) ((1 : ℝ), g t (x t) (y t)) t :=
    (hasDerivAt_id t).prodMk hx
  have hVs : HasDerivAt (fun s => infHorizonValue f g x1 s (x s))
      (L ((1 : ℝ), g t (x t) (y t))) t := by
    have := hV.comp_hasDerivAt t hpath
    exact this
  have hI : HasDerivAt (fun s => ∫ r in t0..s, f r (x r) (y r)) (f t (x t) (y t)) t :=
    intervalIntegral.integral_hasDerivAt_right (h.1.intf t)
      (infHorizon_stronglyMeasurableAtFilter h.1.intf t) hfc
  have hsum := hI.add hVs
  have hconst : (fun s => (∫ r in t0..s, f r (x r) (y r)) +
      infHorizonValue f g x1 s (x s)) =ᶠ[𝓝 t] fun _ => infHorizonValue f g x1 t0 x0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
      (lemma_7_1 h (le_of_lt (mem_Ioi.1 hs))).symm
  have h0 := (hasDerivAt_const t (infHorizonValue f g x1 t0 x0)).congr_of_eventuallyEq hconst
  have huniq := hsum.unique h0
  have hL : L ((1 : ℝ), g t (x t) (y t)) = L (1, 0) + L (0, 1) * g t (x t) (y t) := by
    have : ((1 : ℝ), g t (x t) (y t)) = (1, 0) + g t (x t) (y t) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hL] at huniq
  linarith

/-- Acemoglu, §7.3.3, sketch proof of Theorem 7.9, MS pp. 281–282, the limit step. Suppose the
needle path `ξ` (control `δ` from date `t` and state `ξ(t)`) satisfies the dynamic-programming
inequality `∫_t^{t+Δ} f(s, ξ, δ) ds + V(t + Δ, ξ(t + Δ)) ≤ V(t, ξ(t))` for all small `Δ > 0`, `ξ`
has derivative `g(t, ξ(t), δ)` at `t`, the needle flow is continuous at `t` and integrable near
it, and `V` is differentiable at `(t, ξ(t))` with derivative `L`. Then
`f(t, ξ(t), δ) + V_t + V_x g(t, ξ(t), δ) ≤ 0`. -/
theorem section_7_3_3_needle {V : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t δ ε : ℝ} (hε : 0 < ε)
    (hξ : HasDerivAt ξ (g t (ξ t) δ) t)
    (hfc : ContinuousAt (fun s => f s (ξ s) δ) t)
    (hfi : ∀ T, IntervalIntegrable (fun s => f s (ξ s) δ) volume t T)
    {L : ℝ × ℝ →L[ℝ] ℝ} (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (t, ξ t))
    (hdp : ∀ Δ, 0 < Δ → Δ < ε →
      (∫ s in t..t + Δ, f s (ξ s) δ) + V (t + Δ) (ξ (t + Δ)) ≤ V t (ξ t)) :
    f t (ξ t) δ + L (1, 0) + L (0, 1) * g t (ξ t) δ ≤ 0 := by
  set ψ : ℝ → ℝ := fun s => (∫ r in t..s, f r (ξ r) δ) + V s (ξ s) - V t (ξ t) with hψ
  have hpath : HasDerivAt (fun s => (s, ξ s)) ((1 : ℝ), g t (ξ t) δ) t :=
    (hasDerivAt_id t).prodMk hξ
  have hVs : HasDerivAt (fun s => V s (ξ s)) (L ((1 : ℝ), g t (ξ t) δ)) t := by
    have := hV.comp_hasDerivAt t hpath
    exact this
  have hI : HasDerivAt (fun s => ∫ r in t..s, f r (ξ r) δ) (f t (ξ t) δ) t :=
    intervalIntegral.integral_hasDerivAt_right (hfi t)
      (infHorizon_stronglyMeasurableAtFilter hfi t) hfc
  have hψd : HasDerivAt ψ (f t (ξ t) δ + L ((1 : ℝ), g t (ξ t) δ)) t :=
    (hI.add hVs).sub_const _
  have hψt : ψ t = 0 := by simp [hψ]
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).1
    hψd.hasDerivWithinAt
  have hle : f t (ξ t) δ + L ((1 : ℝ), g t (ξ t) δ) ≤ 0 := by
    refine le_of_tendsto hslope ?_
    have hmem : Ioo t (t + ε) ∈ 𝓝[Ioi t] t := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with s hs
    rw [slope_def_field, hψt, sub_zero]
    have hΔ := hdp (s - t) (by linarith [hs.1]) (by linarith [hs.2])
    simp only [add_sub_cancel] at hΔ
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hs.1])
    simp only [hψ]
    linarith
  have hL : L ((1 : ℝ), g t (ξ t) δ) = L (1, 0) + L (0, 1) * g t (ξ t) δ := by
    have : ((1 : ℝ), g t (ξ t) δ) = (1, 0) + g t (ξ t) δ • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hL] at hle
  linarith

/-- Acemoglu, §7.3.3, (7.42)–(7.44), MS p. 282: with the HJB inequality `f + V_t + V_x g ≤ 0` at
every control `δ` (from `section_7_3_3_needle`) and the HJB equality (7.42) at `ŷ(t)`, the
costate `λ(t) = V_x(t, x̂(t))` (7.44) makes `ŷ(t)` maximise the Hamiltonian (7.43). -/
theorem section_7_3_3_maximum_principle {t xh yh Vt Vx : ℝ}
    (hineq : ∀ δ, f t xh δ + Vt + Vx * g t xh δ ≤ 0)
    (heq : f t xh yh + Vt + Vx * g t xh yh = 0) (δ : ℝ) :
    f t xh δ + Vx * g t xh δ ≤ f t xh yh + Vx * g t xh yh := by
  linarith [hineq δ]

/-- Acemoglu, §7.3.3, MS p. 282, (7.34): an interior maximiser of the Hamiltonian in `y` has
`H_y = 0`. -/
theorem section_7_3_3_hy_zero {t xh yh lam Hy : ℝ}
    (hmax : ∀ δ, f t xh δ + lam * g t xh δ ≤ f t xh yh + lam * g t xh yh)
    (hHy : HasDerivAt (fun δ => f t xh δ + lam * g t xh δ) Hy yh) : Hy = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hHy

/-- Acemoglu, §7.3.3, MS pp. 282–283, (7.35), under the book's assumption that `V` is twice
differentiable. `Vt`, `Vx : ℝ → ℝ → ℝ` are the first partial derivatives of `V`. Suppose the HJB
inequality `f(t, x, ŷ(t)) + V_t(t, x) + V_x(t, x) g(t, x, ŷ(t)) ≤ 0` holds at every state `x`
(the needle inequality from every state, `section_7_3_3_needle`) with equality at `x̂(t)` (7.42).
Let `f`, `g`, `V_t(t, ·)` have `x`-derivatives `fx`, `gx`, `Vtx` at `x̂(t)`, and `V_x` be
differentiable at `(t, x̂(t))` with `∂_x V_x = Vxx` and `∂_t V_x = Vtx` (symmetry of the mixed
partials of a `C²` function). Then `λ(s) = V_x(s, x̂(s))` satisfies `λ̇ = −(f_x + λ g_x)`. (The
book differentiates (7.42) along the path; the step needs the inequality at nearby states.) -/
theorem section_7_3_3_costate {Vt Vx : ℝ → ℝ → ℝ} {t : ℝ} {xh yh : ℝ → ℝ}
    {fx gx Vtx Vxx : ℝ}
    (hineq : ∀ z, f t z (yh t) + Vt t z + Vx t z * g t z (yh t) ≤ 0)
    (heq : f t (xh t) (yh t) + Vt t (xh t) + Vx t (xh t) * g t (xh t) (yh t) = 0)
    (hf : HasDerivAt (fun z => f t z (yh t)) fx (xh t))
    (hg : HasDerivAt (fun z => g t z (yh t)) gx (xh t))
    (hVt : HasDerivAt (fun z => Vt t z) Vtx (xh t))
    {L : ℝ × ℝ →L[ℝ] ℝ} (hVx : HasFDerivAt (fun p : ℝ × ℝ => Vx p.1 p.2) L (t, xh t))
    (hVxx : L (0, 1) = Vxx) (hsymm : L (1, 0) = Vtx)
    (hx : HasDerivAt xh (g t (xh t) (yh t)) t) :
    HasDerivAt (fun s => Vx s (xh s)) (-(fx + Vx t (xh t) * gx)) t := by
  have hVxz : HasDerivAt (fun z => Vx t z) Vxx (xh t) := by
    have hp : HasDerivAt (fun z => (t, z)) ((0 : ℝ), (1 : ℝ)) (xh t) :=
      (hasDerivAt_const (xh t) t).prodMk (hasDerivAt_id (xh t))
    have := hVx.comp_hasDerivAt (xh t) hp
    rw [hVxx] at this
    exact this
  have hΦ : HasDerivAt (fun z => f t z (yh t) + Vt t z + Vx t z * g t z (yh t))
      (fx + Vtx + (Vxx * g t (xh t) (yh t) + Vx t (xh t) * gx)) (xh t) :=
    (hf.add hVt).add (hVxz.mul hg)
  have hzero := IsLocalMax.hasDerivAt_eq_zero (a := xh t)
    (Eventually.of_forall fun z => by rw [heq]; exact hineq z) hΦ
  have hpath : HasDerivAt (fun s => (s, xh s)) ((1 : ℝ), g t (xh t) (yh t)) t :=
    (hasDerivAt_id t).prodMk hx
  have hd := hVx.comp_hasDerivAt t hpath
  have hL : L ((1 : ℝ), g t (xh t) (yh t)) = Vtx + Vxx * g t (xh t) (yh t) := by
    have : ((1 : ℝ), g t (xh t) (yh t)) = (1, 0) + g t (xh t) (yh t) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [this, map_add, map_smul, smul_eq_mul, hsymm, hVxx, mul_comm]
  rw [hL] at hd
  have hval : -(fx + Vx t (xh t) * gx) = Vtx + Vxx * g t (xh t) (yh t) := by linarith
  rw [hval]
  exact hd

/-- §7.3.3 non-vacuity instance: for `f = −y²`, `g = y` with value function `V ≡ 0`, the
hypotheses of `section_7_3_3_costate` hold at `x̂ = ŷ = 0` (and give `λ̇ = 0`). -/
theorem section_7_3_3_instance (t : ℝ) :
    HasDerivAt (fun s => (fun _ _ => (0 : ℝ)) s ((fun _ => (0 : ℝ)) s)) (-(0 + 0 * 0)) t :=
  section_7_3_3_costate (f := fun _ _ v => -v ^ 2) (g := fun _ _ v => v)
    (Vt := fun _ _ => 0) (Vx := fun _ _ => 0) (xh := fun _ => 0) (yh := fun _ => 0)
    (L := 0) (fun z => by simp) (by simp) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (by simpa using hasFDerivAt_const (0 : ℝ) (t, (0 : ℝ))) rfl rfl
    (by simpa using hasDerivAt_const t (0 : ℝ))

end InfiniteHorizon

end Acemoglu.OptimalControl
