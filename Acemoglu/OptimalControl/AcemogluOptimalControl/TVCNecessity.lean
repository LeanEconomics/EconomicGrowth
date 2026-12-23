/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.DiscountedExamples

/-! # Necessity of the transversality condition under concavity (corrected Theorems 7.13, 7.14)

Acemoglu, *Introduction to Modern Economic Growth*, Theorems 7.13 and 7.14, (7.45), (7.56)–(7.58),
MS pp. 284–287. The printed strong transversality condition (7.56) `e^{−ρt}μ(t)x̂(t) → 0` is false
when the terminal constraint `lim x ≥ x₁` binds at `x₁ ≠ 0` (`theorem_7_14_printed_false`). This
module proves the corrected condition `e^{−ρt}μ(t)(x̂(t) − x₁) → 0` in general, by the scaling
argument of Kamihigashi (2001, *Econometrica* 69, "Necessity of transversality conditions for
infinite horizon problems"), without any maximum principle.

**The costate.** `λ(T)` is a supergradient of the value function `V(T, ·)` at `x̂(T)`
(`InfHorizonValueSupergradient`, a junk-free form: every admissible pair from `(T, z)` has payoff
at most `V(T, x̂(T)) + λ(T)(z − x̂(T))`). This is the book's own costate, (7.44) `λ = V_x`, used in
the proofs of Theorems 7.13–7.14; when `V(T, ·)` is concave and differentiable the derivative is
such a supergradient. For discounted problems the current-value costate `μ(t)` is a supergradient
of `V(0, ·)` at `x̂(t)` (`DiscountedValueSupergradient`), and then `e^{−ρt}μ(t)` is one of
`V(t, ·)` (`discountedValueSupergradient_shift`).

**The scaling hypothesis.** For some `ε ∈ (0, 1]` the path scaled towards the terminal bound,
`x̃ = x₁ + (1 − ε)(x̂ − x₁)`, is admissible with some control `ỹ`, and its payoff flow is at least
the concave combination `(1 − ε)f(x̂, ŷ) + εf₀` for a flow `f₀` with a convergent integral.
For a jointly concave `F` and an affine `G` with a rest point `(x₁, y₀)`, this holds with
`ỹ = (1 − ε)ŷ + εy₀` and `f₀ = e^{−ρt}F(x₁, y₀)` (`theorem_7_14_corrected_concave`).

**The argument.** Glue nothing: the tail of `x̃` from `T` starts at `x̂(T) − ε(x̂(T) − x₁)`. The
supergradient inequality bounds its payoff by `V(T, x̂(T)) − ελ(T)(x̂(T) − x₁)`, the scaling
bounds it below by `(1 − ε)V(T, x̂(T)) + ε∫_T^∞ f₀`, hence
`λ(T)(x̂(T) − x₁) ≤ V(T, x̂(T)) − ∫_T^∞ f₀ → 0` (`tvcNecessity_bound`). Discounting is not needed:
only the finiteness of the value (the tails of convergent integrals vanish).

Results:
* `tvcNecessity_bound`, `theorem_7_13_corrected_limsup` (`limsup λ(t)(x̂(t) − x₁) ≤ 0`) and
  `theorem_7_13_corrected` (`λ(t)(x̂(t) − x₁) → 0` when it is eventually nonnegative), for the
  general problem (7.28)–(7.30) of Theorem 7.13; `infHorizon_scaled_admissible` builds the scaled
  pair from `g(t, x̃, ỹ) = (1 − ε)g(t, x̂, ŷ)`.
* Discounted problems (Theorem 7.14): `theorem_7_14_corrected_limsup`, `theorem_7_14_corrected`
  (`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`), `theorem_7_14_corrected_concave` (jointly concave `F`, affine
  `G`), `theorem_7_14_corrected_growth` (the neoclassical growth problem `F = u(c)`,
  `G = φ(k) − c` with `u`, `φ` concave and `u` nondecreasing: TVC necessity for the Ramsey–Cass–
  Koopmans problem of Chapter 8).
* The recorded instance follows from the general theorem:
  `theorem_7_14_corrected_tvc_instance_general` re-derives
  `theorem_7_14_corrected_tvc_instance` (the exhaustion problem, `μ = 2eᵗ`), with the supergradient
  property proved from the value function (`exhaust_value_supergradient`,
  `exhaust_shift_state`, `exhaust_payoff_le`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section TVCNecessity

/-- The costate as a supergradient of the value function: `lam` is a supergradient of
`V(T, ·)` at `z`, in the junk-free form that every admissible pair from `(T, z')` has payoff at
most `V(T, z) + lam (z' − z)` (Acemoglu (7.44): `λ(t) = V_x(t, x̂(t))`). -/
def InfHorizonValueSupergradient (f g : ℝ → ℝ → ℝ → ℝ) (x1 T z lam : ℝ) : Prop :=
  ∀ z' x y, InfHorizonAdmissible f g T z' x1 x y →
    infHorizonPayoff f T x y ≤ infHorizonValue f g x1 T z + lam * (z' - z)

variable {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- The tail payoff along an optimal path tends to `0`. -/
theorem tvcNecessity_tail_payoff_tendsto (h : InfHorizonOptimal f g t0 x0 x1 xh yh) :
    Tendsto (fun T => infHorizonPayoff f T xh yh) atTop (𝓝 0) := by
  refine (infHorizonValue_along_tendsto_zero h).congr' ?_
  filter_upwards [eventually_ge_atTop t0] with T hT
  exact infHorizonValue_eq_of_optimal (lemma_7_1_tail_optimal h hT)

/-- Tails of a convergent improper integral: `W − ∫_{t₀}^T f₀ → 0`. -/
theorem tvcNecessity_tail_tendsto {f0 : ℝ → ℝ} {W : ℝ}
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W)) :
    Tendsto (fun T => W - ∫ t in t0..T, f0 t) atTop (𝓝 0) := by
  simpa using hW.const_sub W

/-- The scaled tail does at least as well as the concave combination: for `T ≥ t₀`, the payoff
from `T` of the scaled pair is at least `(1 − ε)` times that of `(x̂, ŷ)` plus `ε(W − ∫_{t₀}^T f₀)`
(`W = ∫_{t₀}^∞ f₀`). -/
theorem tvcNecessity_scaled_payoff_ge {xs ys f0 : ℝ → ℝ} {ε xs0 W T : ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W)) (hT : t0 ≤ T) :
    (1 - ε) * infHorizonPayoff f T xh yh + ε * (W - ∫ t in t0..T, f0 t) ≤
      infHorizonPayoff f T xs ys := by
  have h1 := (hh.tail hT).1.tendsto_payoff
  have h2 := (hsc.tail hT).1.tendsto_payoff
  have h3 : Tendsto (fun S => ∫ t in T..S, f0 t) atTop (𝓝 (W - ∫ t in t0..T, f0 t)) := by
    refine (hW.sub_const (∫ t in t0..T, f0 t)).congr fun S => ?_
    exact intervalIntegral.integral_interval_sub_left (hf0 S) (hf0 T)
  refine le_of_tendsto_of_tendsto ((h1.const_mul (1 - ε)).add (h3.const_mul ε)) h2 ?_
  filter_upwards [eventually_ge_atTop T] with S hS
  have i1 : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume T S :=
    (hh.intf T).symm.trans (hh.intf S)
  have i2 : IntervalIntegrable (fun t => f t (xs t) (ys t)) volume T S :=
    (hsc.intf T).symm.trans (hsc.intf S)
  have i3 : IntervalIntegrable f0 volume T S := (hf0 T).symm.trans (hf0 S)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul _) (i3.const_mul _)]
  exact intervalIntegral.integral_mono_on hS ((i1.const_mul _).add (i3.const_mul _)) i2
    fun t ht => hf t (hT.trans ht.1)

/-- Transversality bound (the core of corrected Theorems 7.13 and 7.14). Let `(x̂, ŷ)` be
optimal, `λ(T)` a supergradient of `V(T, ·)` at `x̂(T)` for large `T`, and the scaled pair
`x̃ = x₁ + (1 − ε)(x̂ − x₁)` (`ε > 0`) admissible with payoff flow at least
`(1 − ε)f(x̂, ŷ) + εf₀`, where `∫_{t₀}^∞ f₀ = W`. Then eventually
`λ(T)(x̂(T) − x₁) ≤ V(T, x̂(T)) − (W − ∫_{t₀}^T f₀)`, and the bound tends to `0`. -/
theorem tvcNecessity_bound {xs ys f0 lam : ℝ → ℝ} {ε xs0 W : ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 xh yh) (hε : 0 < ε)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hxs : ∀ t, t0 ≤ t → xs t = x1 + (1 - ε) * (xh t - x1))
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W))
    (hsup : ∀ᶠ T in atTop, InfHorizonValueSupergradient f g x1 T (xh T) (lam T)) :
    (∀ᶠ T in atTop, lam T * (xh T - x1) ≤
      infHorizonPayoff f T xh yh - (W - ∫ t in t0..T, f0 t)) ∧
    Tendsto (fun T => infHorizonPayoff f T xh yh - (W - ∫ t in t0..T, f0 t)) atTop (𝓝 0) := by
  have hlim := (tvcNecessity_tail_payoff_tendsto h).sub (tvcNecessity_tail_tendsto hW)
  rw [sub_zero] at hlim
  refine ⟨?_, hlim⟩
  filter_upwards [hsup, eventually_ge_atTop t0] with T hT hT0
  have hge := tvcNecessity_scaled_payoff_ge h.1 hsc hf hf0 hW hT0
  have hle := hT (xs T) xs ys (hsc.tail hT0).1
  rw [infHorizonValue_eq_of_optimal (lemma_7_1_tail_optimal h hT0), hxs T hT0] at hle
  have key : ε * (lam T * (xh T - x1)) ≤
      ε * (infHorizonPayoff f T xh yh - (W - ∫ t in t0..T, f0 t)) := by
    nlinarith
  exact le_of_mul_le_mul_left key hε

/-- Acemoglu, Theorem 7.13, MS p. 284, corrected (the transversality condition in `λx` form,
upper half). Under the hypotheses of `tvcNecessity_bound`,
`limsup_{t → ∞} λ(t)(x̂(t) − x₁) ≤ 0`. -/
theorem theorem_7_13_corrected_limsup {xs ys f0 lam : ℝ → ℝ} {ε xs0 W : ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 xh yh) (hε : 0 < ε)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hxs : ∀ t, t0 ≤ t → xs t = x1 + (1 - ε) * (xh t - x1))
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W))
    (hsup : ∀ᶠ T in atTop, InfHorizonValueSupergradient f g x1 T (xh T) (lam T)) :
    ∀ δ > 0, ∀ᶠ T in atTop, lam T * (xh T - x1) ≤ δ := by
  intro δ hδ
  obtain ⟨hb, hlim⟩ := tvcNecessity_bound h hε hsc hxs hf hf0 hW hsup
  filter_upwards [hb, hlim.eventually (gt_mem_nhds hδ)] with T h1 h2
  linarith

/-- Acemoglu, Theorem 7.13, MS p. 284, corrected: necessity of the transversality condition
`lim λ(t)(x̂(t) − x₁) = 0` for the general infinite-horizon problem (7.28)–(7.30) under the
concave scaling hypothesis, with `λ(t)` a supergradient of `V(t, ·)` at `x̂(t)`, when
`λ(t)(x̂(t) − x₁)` is eventually nonnegative (e.g. `λ ≥ 0` and `x̂ ≥ x₁`). (The printed (7.45),
`lim H = 0`, is false: `theorem_7_13_printed_false`.) -/
theorem theorem_7_13_corrected {xs ys f0 lam : ℝ → ℝ} {ε xs0 W : ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 xh yh) (hε : 0 < ε)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hxs : ∀ t, t0 ≤ t → xs t = x1 + (1 - ε) * (xh t - x1))
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W))
    (hsup : ∀ᶠ T in atTop, InfHorizonValueSupergradient f g x1 T (xh T) (lam T))
    (hnn : ∀ᶠ T in atTop, 0 ≤ lam T * (xh T - x1)) :
    Tendsto (fun T => lam T * (xh T - x1)) atTop (𝓝 0) := by
  obtain ⟨hb, hlim⟩ := tvcNecessity_bound h hε hsc hxs hf hf0 hW hsup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnn hb

/-- The scaled pair is admissible: if `(x̂, ŷ)` is admissible, `0 ≤ ε ≤ 1`, the control `ỹ`
satisfies `g(t, x̃, ỹ) = (1 − ε)g(t, x̂, ŷ)` with `x̃ = x₁ + (1 − ε)(x̂ − x₁)`, and its payoff flow
is locally integrable with a convergent integral, then `(x̃, ỹ)` is admissible from
`x₁ + (1 − ε)(x₀ − x₁)`. -/
theorem infHorizon_scaled_admissible {ys : ℝ → ℝ} {ε : ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hg : ∀ t, g t (x1 + (1 - ε) * (xh t - x1)) (ys t) = (1 - ε) * g t (xh t) (yh t))
    (hint : ∀ T, IntervalIntegrable (fun t => f t (x1 + (1 - ε) * (xh t - x1)) (ys t))
      volume t0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t (x1 + (1 - ε) * (xh t - x1)) (ys t))
      atTop (𝓝 W)) :
    InfHorizonAdmissible f g t0 (x1 + (1 - ε) * (x0 - x1)) x1
      (fun t => x1 + (1 - ε) * (xh t - x1)) ys := by
  obtain ⟨S, hS, hd⟩ := hh.deriv
  refine ⟨by simp [hh.init], ?_, ⟨S, hS, fun t ht hts => ?_⟩, fun δ hδ => ?_, hint, ?_, hconv⟩
  · exact (continuousOn_const.mul (hh.cont.sub continuousOn_const)).const_add _ |>.congr
      fun t _ => rfl
  · rw [hg t]
    exact (((hd t ht hts).sub_const x1).const_mul (1 - ε)).const_add x1
  · filter_upwards [hh.limGe δ hδ] with t ht
    have h1 : 0 ≤ 1 - ε := by linarith
    have h2 := mul_le_mul_of_nonneg_left (show -δ ≤ xh t - x1 by linarith) h1
    nlinarith
  · intro T
    simp_rw [hg]
    exact (hh.intg T).const_mul _

/-- Acemoglu, (7.44) in current value, MS p. 280: `μ` is a supergradient of the current-value
value function `V(0, ·)` of the discounted problem at `z`. -/
def DiscountedValueSupergradient (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (x1 z μ : ℝ) : Prop :=
  InfHorizonValueSupergradient (discountedF ρ F) (autonomousG G) x1 0 z μ

variable {ρ : ℝ} {F G : ℝ → ℝ → ℝ}

/-- If `μ` is a supergradient of `V(0, ·)` at `z`, then `e^{−ρT}μ` is a supergradient of
`V(T, ·) = e^{−ρT}V(0, ·)` at `z` (present value). -/
theorem discountedValueSupergradient_shift {z μ : ℝ}
    (hs : DiscountedValueSupergradient ρ F G x1 z μ) (T : ℝ) :
    InfHorizonValueSupergradient (discountedF ρ F) (autonomousG G) x1 T z
      (Real.exp (-ρ * T) * μ) := by
  intro z' x y hxy
  obtain ⟨h1, h2⟩ := discounted_shift hxy T
  rw [sub_self] at h1 h2
  have hle := hs z' _ _ h1
  rw [h2] at hle
  rw [discounted_value_shift (ρ := ρ) (F := F) (G := G) (x1 := x1) T z]
  have he : Real.exp (-ρ * T) * Real.exp (ρ * T) = 1 := by
    rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-ρ * T)).le
  calc infHorizonPayoff (discountedF ρ F) T x y
      = Real.exp (-ρ * T) * (Real.exp (ρ * T) * infHorizonPayoff (discountedF ρ F) T x y) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ _ := hm
    _ = _ := by ring

/-- `∫_0^T e^{−ρt}C dt → C/ρ` for `ρ > 0`. -/
theorem tvcNecessity_discount_const_tendsto (hρ : 0 < ρ) (C : ℝ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * C) atTop (𝓝 (C / ρ)) := by
  have hd : ∀ T, ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -(C / ρ) * Real.exp (-ρ * s))
      (Real.exp (-ρ * t) * C) t := by
    intro T t _
    have h1 := (((hasDerivAt_id' t).const_mul (-ρ)).exp).const_mul (-(C / ρ))
    convert h1 using 1
    field_simp
  have he : Tendsto (fun T : ℝ => Real.exp (-ρ * T)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => -(ρ * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hρ tendsto_id)
    exact (Real.tendsto_exp_atBot.comp h2).congr fun T => by simp [neg_mul]
  have hval : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * C =
      C / ρ - C / ρ * Real.exp (-ρ * T) := by
    intro T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hd T)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  simp_rw [hval]
  simpa using (he.const_mul (C / ρ)).const_sub (C / ρ)

/-- Acemoglu, Theorem 7.14, (7.56), MS p. 286, corrected (upper half): for the discounted
problem, with `μ(t)` a supergradient of `V(0, ·)` at `x̂(t)` and the scaling hypothesis
(`G(x̃, ỹ) = (1 − ε)G(x̂, ŷ)` and `F(x̃, ỹ) ≥ (1 − ε)F(x̂, ŷ) + εF₀` with
`x̃ = x₁ + (1 − ε)(x̂ − x₁)`, `∫e^{−ρt}F₀` convergent, the scaled payoff finite),
`limsup e^{−ρt}μ(t)(x̂(t) − x₁) ≤ 0`. -/
theorem theorem_7_14_corrected_limsup {ys F0 μ : ℝ → ℝ} {ε W0 : ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hG : ∀ t, G (x1 + (1 - ε) * (xh t - x1)) (ys t) = (1 - ε) * G (xh t) (yh t))
    (hF : ∀ t, 0 ≤ t →
      (1 - ε) * F (xh t) (yh t) + ε * F0 t ≤ F (x1 + (1 - ε) * (xh t - x1)) (ys t))
    (hint : ∀ T, IntervalIntegrable
      (fun t => Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) atTop (𝓝 W))
    (hF0 : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) * F0 t) volume 0 T)
    (hW0 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * F0 t) atTop (𝓝 W0))
    (hsup : ∀ᶠ t in atTop, DiscountedValueSupergradient ρ F G x1 (xh t) (μ t)) :
    ∀ δ > 0, ∀ᶠ t in atTop, Real.exp (-ρ * t) * μ t * (xh t - x1) ≤ δ := by
  have hsc := infHorizon_scaled_admissible (f := discountedF ρ F) (g := autonomousG G) h.1
    hε.le hε1 hG hint hconv
  refine theorem_7_13_corrected_limsup (f0 := fun t => Real.exp (-ρ * t) * F0 t) h hε hsc
    (fun _ _ => rfl) (fun t ht => ?_) hF0 hW0
    (hsup.mono fun t ht => discountedValueSupergradient_shift ht t)
  simp only [discountedF]
  nlinarith [mul_le_mul_of_nonneg_left (hF t ht) (Real.exp_pos (-ρ * t)).le]

/-- Acemoglu, Theorem 7.14, (7.56), MS p. 286, corrected: necessity of the transversality
condition `lim_{t → ∞} e^{−ρt}μ(t)(x̂(t) − x₁) = 0` for the discounted problem under the scaling
hypothesis of `theorem_7_14_corrected_limsup`, when `μ(t)(x̂(t) − x₁) ≥ 0` eventually. The
printed `lim e^{−ρt}μ(t)x̂(t) = 0` is false when `x₁ ≠ 0` binds (`theorem_7_14_printed_false`);
for `x₁ = 0` this is the printed (7.56). -/
theorem theorem_7_14_corrected {ys F0 μ : ℝ → ℝ} {ε W0 : ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hG : ∀ t, G (x1 + (1 - ε) * (xh t - x1)) (ys t) = (1 - ε) * G (xh t) (yh t))
    (hF : ∀ t, 0 ≤ t →
      (1 - ε) * F (xh t) (yh t) + ε * F0 t ≤ F (x1 + (1 - ε) * (xh t - x1)) (ys t))
    (hint : ∀ T, IntervalIntegrable
      (fun t => Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) atTop (𝓝 W))
    (hF0 : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) * F0 t) volume 0 T)
    (hW0 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * F0 t) atTop (𝓝 W0))
    (hsup : ∀ᶠ t in atTop, DiscountedValueSupergradient ρ F G x1 (xh t) (μ t))
    (hnn : ∀ᶠ t in atTop, 0 ≤ μ t * (xh t - x1)) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  have hsc := infHorizon_scaled_admissible (f := discountedF ρ F) (g := autonomousG G) h.1
    hε.le hε1 hG hint hconv
  refine theorem_7_13_corrected (f0 := fun t => Real.exp (-ρ * t) * F0 t) h hε hsc
    (fun _ _ => rfl) (fun t ht => ?_) hF0 hW0
    (hsup.mono fun t ht => discountedValueSupergradient_shift ht t)
    (hnn.mono fun t ht => ?_)
  · simp only [discountedF]
    nlinarith [mul_le_mul_of_nonneg_left (hF t ht) (Real.exp_pos (-ρ * t)).le]
  · rw [mul_assoc]
    exact mul_nonneg (Real.exp_pos _).le ht

/-- Acemoglu, Theorem 7.14, (7.56), MS p. 286, corrected, concave case (Kamihigashi 2001): `F`
jointly concave, `G` affine with a rest point `G(x₁, y₀) = 0`, `ρ > 0`, `μ(t)` a supergradient
of `V(0, ·)` at `x̂(t)`, `μ(t)(x̂(t) − x₁) ≥ 0` eventually, and the scaled pair
`(x₁ + (1 − ε)(x̂ − x₁), (1 − ε)ŷ + εy₀)` has a finite payoff: then
`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`. -/
theorem theorem_7_14_corrected_concave {μ : ℝ → ℝ} {ε a b c y0 : ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) (hρ : 0 < ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hFc : ConcaveOn ℝ univ (fun p : ℝ × ℝ => F p.1 p.2))
    (hGa : ∀ z v, G z v = a * z + b * v + c) (hG0 : G x1 y0 = 0)
    (hint : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) *
      F (x1 + (1 - ε) * (xh t - x1)) ((1 - ε) * yh t + ε * y0)) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
      F (x1 + (1 - ε) * (xh t - x1)) ((1 - ε) * yh t + ε * y0)) atTop (𝓝 W))
    (hsup : ∀ᶠ t in atTop, DiscountedValueSupergradient ρ F G x1 (xh t) (μ t))
    (hnn : ∀ᶠ t in atTop, 0 ≤ μ t * (xh t - x1)) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  refine theorem_7_14_corrected (ys := fun t => (1 - ε) * yh t + ε * y0)
    (F0 := fun _ => F x1 y0) h hε hε1 (fun t => ?_) (fun t _ => ?_) hint hconv
    (fun _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (tvcNecessity_discount_const_tendsto hρ (F x1 y0)) hsup hnn
  · rw [hGa] at hG0
    rw [hGa, hGa]
    linear_combination ε * hG0
  · have := hFc.2 (mem_univ (xh t, yh t)) (mem_univ (x1, y0))
      (show (0 : ℝ) ≤ 1 - ε by linarith) hε.le (show 1 - ε + ε = 1 by ring)
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this
    convert this using 2
    ring

/-- Acemoglu, Theorem 7.14, (7.56), corrected, for the neoclassical growth problem (§7.7 and
Chapter 8, Ramsey–Cass–Koopmans): `F(k, c) = u(c)`, `G(k, c) = φ(k) − c` with `u` concave and
nondecreasing on `[0, ∞)`, `φ` concave on `[x₁, ∞)` with `φ(x₁) ≥ 0`, an optimal path with
`k̂ ≥ x₁` and `ĉ ≥ 0`, a nonnegative current-value costate `μ(t)` that is a supergradient of
`V(0, ·)` at `k̂(t)`, and a finite payoff for the scaled path
`k̃ = x₁ + (1 − ε)(k̂ − x₁)`, `c̃ = φ(k̃) − (1 − ε)(φ(k̂) − ĉ)`: then
`e^{−ρt}μ(t)(k̂(t) − x₁) → 0` (with `x₁ = 0`: the standard condition `e^{−ρt}μk → 0`). -/
theorem theorem_7_14_corrected_growth {u φ μ : ℝ → ℝ} {ε : ℝ}
    (h : InfHorizonOptimal (discountedF ρ fun _ c => u c) (autonomousG fun k c => φ k - c) 0
      x0 x1 xh yh)
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : ConcaveOn ℝ (Ici 0) u) (hum : MonotoneOn u (Ici 0))
    (hφ : ConcaveOn ℝ (Ici x1) φ) (hφ0 : 0 ≤ φ x1)
    (hk : ∀ t, 0 ≤ t → x1 ≤ xh t) (hc : ∀ t, 0 ≤ t → 0 ≤ yh t)
    (hint : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) *
      u (φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t))) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
      u (φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t))) atTop (𝓝 W))
    (hsup : ∀ᶠ t in atTop,
      DiscountedValueSupergradient ρ (fun _ c => u c) (fun k c => φ k - c) x1 (xh t) (μ t))
    (hμ : ∀ᶠ t in atTop, 0 ≤ μ t) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  refine theorem_7_14_corrected
    (ys := fun t => φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t))
    (F0 := fun _ => u 0) h hε hε1 (fun t => by ring) (fun t ht => ?_) hint hconv
    (fun _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (tvcNecessity_discount_const_tendsto hρ (u 0)) hsup ?_
  · have h1e : 0 ≤ 1 - ε := by linarith
    have hφc := hφ.2 (mem_Ici.2 (hk t ht)) (mem_Ici.2 (le_refl x1)) h1e hε.le
      (show 1 - ε + ε = 1 by ring)
    simp only [smul_eq_mul] at hφc
    have hxe : (1 - ε) * xh t + ε * x1 = x1 + (1 - ε) * (xh t - x1) := by ring
    rw [hxe] at hφc
    have hc0 : 0 ≤ (1 - ε) * yh t := mul_nonneg h1e (hc t ht)
    have huc := hu.2 (mem_Ici.2 (hc t ht)) (mem_Ici.2 (le_refl (0 : ℝ))) h1e hε.le
      (show 1 - ε + ε = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at huc
    have hmono := hum (mem_Ici.2 hc0) (mem_Ici.2 (by nlinarith))
      (show (1 - ε) * yh t ≤ φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t) by
        nlinarith)
    linarith
  · filter_upwards [hμ, eventually_ge_atTop 0] with t h1 h2
    exact mul_nonneg h1 (by linarith [hk t h2])

/-- In the exhaustion problem the payoff does not depend on the state, so raising an admissible
state path by `c ≥ 0` gives an admissible pair from `z + c` with the same payoff. -/
theorem exhaust_shift_state {a z c : ℝ} {x y : ℝ → ℝ}
    (hxy : InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 z a x y)
    (hc : 0 ≤ c) :
    InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 (z + c) a
        (fun t => x t + c) y ∧
      infHorizonPayoff (discountedF 1 exhaustF) 0 (fun t => x t + c) y =
        infHorizonPayoff (discountedF 1 exhaustF) 0 x y := by
  obtain ⟨S, hS, hd⟩ := hxy.deriv
  refine ⟨⟨by simp [hxy.init], hxy.cont.add continuousOn_const,
    ⟨S, hS, fun t ht hts => (hd t ht hts).add_const c⟩, fun δ hδ => ?_, hxy.intf, hxy.intg,
    hxy.conv⟩, rfl⟩
  filter_upwards [hxy.limGe δ hδ] with t ht
  linarith

/-- In the exhaustion problem with target `a`, an admissible pair from `(0, z)` forces `a < z`,
and its payoff is at most `V(0, z) = log(z − a) − 1`. -/
theorem exhaust_payoff_le {a z : ℝ} {x y : ℝ → ℝ}
    (hxy : InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 z a x y) :
    a < z ∧ infHorizonPayoff (discountedF 1 exhaustF) 0 x y ≤ Real.log (z - a) - 1 := by
  have key : ∀ c, 0 ≤ c → a < z + c →
      infHorizonPayoff (discountedF 1 exhaustF) 0 x y ≤ Real.log (z + c - a) - 1 := by
    intro c hc hzc
    obtain ⟨h1, h2⟩ := exhaust_shift_state hxy hc
    have := (exhaust_optimal hzc).2 _ _ h1
    rwa [h2, (exhaust_admissible hzc le_rfl).2] at this
  have hz : a < z := by
    by_contra hcon
    replace hcon := not_lt.1 hcon
    set P := infHorizonPayoff (discountedF 1 exhaustF) 0 x y
    have hP := key (a - z + Real.exp P) (by linarith [Real.exp_pos P])
      (by linarith [Real.exp_pos P])
    rw [show z + (a - z + Real.exp P) - a = Real.exp P by ring, Real.log_exp] at hP
    linarith
  refine ⟨hz, ?_⟩
  simpa using key 0 le_rfl (by linarith)

/-- In the exhaustion problem `x₀ = 1`, `x₁ = 1/2`, the current-value costate `μ(t) = 2eᵗ` is a
supergradient of `V(0, z) = log(z − 1/2) − 1` at `x̂(t) = 1/2 + e^{−t}/2`. -/
theorem exhaust_value_supergradient (t : ℝ) :
    DiscountedValueSupergradient 1 exhaustF exhaustG (1 / 2) (exhaustX 1 (1 / 2) t)
      (2 * Real.exp t) := by
  intro z' x y hxy
  obtain ⟨hz, hP⟩ := exhaust_payoff_le hxy
  have hw : exhaustX 1 (1 / 2) t - 1 / 2 = Real.exp (-t) / 2 := by
    unfold exhaustX; ring
  have hwpos : 0 < Real.exp (-t) / 2 := by positivity
  have hxt : 1 / 2 < exhaustX 1 (1 / 2) t := by linarith
  rw [exhaust_value hxt, hw]
  have hzpos : 0 < z' - 1 / 2 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hzpos hwpos)
  rw [Real.log_div hzpos.ne' hwpos.ne'] at hlog
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hdiv : (z' - 1 / 2) / (Real.exp (-t) / 2) = 2 * Real.exp t * (z' - 1 / 2) := by
    rw [Real.exp_neg]
    field_simp
  rw [hdiv] at hlog
  have hx : exhaustX 1 (1 / 2) t = 1 / 2 + Real.exp (-t) / 2 := by linarith
  rw [hx]
  simp only [neg_zero, Real.exp_zero, one_mul]
  nlinarith

/-- The recorded instance of the corrected Theorem 7.14 (`theorem_7_14_corrected_tvc_instance`)
follows from the general theorem `theorem_7_14_corrected`: in the exhaustion problem with
`x₀ = 1`, `x₁ = 1/2`, `μ(t) = 2eᵗ` is a supergradient of `V(0, ·)` along the path, and the path
scaled by `ε = 1/2` towards `x₁` is the exhaustion path from `3/4`. -/
theorem theorem_7_14_corrected_tvc_instance_general :
    Tendsto (fun t => Real.exp (-1 * t) * (2 * Real.exp t) * (exhaustX 1 (1 / 2) t - 1 / 2))
      atTop (𝓝 0) := by
  have hA := (exhaust_admissible (x0 := 3 / 4) (a := 1 / 2) (x1 := 1 / 2) (by norm_num)
    le_rfl).1
  have hL : (fun t => Real.exp (-1 * t) *
      (2 * exhaustY (3 / 4) (1 / 2) t - exhaustY 1 (1 / 2) t)) = fun t => Real.exp (-1 * t) *
      ((2 * Real.log (3 / 4 - 1 / 2) - Real.log (1 - 1 / 2)) - t) := by
    funext t
    simp only [exhaustY]
    ring
  refine theorem_7_14_corrected (ρ := 1) (ε := 1 / 2) (ys := exhaustY (3 / 4) (1 / 2))
    (F0 := fun t => 2 * exhaustY (3 / 4) (1 / 2) t - exhaustY 1 (1 / 2) t)
    (μ := fun t => 2 * Real.exp t)
    (W0 := (2 * Real.log (3 / 4 - 1 / 2) - Real.log (1 - 1 / 2)) - 1)
    (exhaust_optimal (by norm_num)) (by norm_num) (by norm_num)
    (fun t => ?_) (fun t _ => ?_) hA.intf hA.conv
    (fun _ => Continuous.intervalIntegrable (by unfold exhaustY; fun_prop) _ _) ?_
    (Eventually.of_forall exhaust_value_supergradient) (Eventually.of_forall fun t => ?_)
  · simp only [exhaustG, exhaustY]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    ring
  · simp only [exhaustF]
    linarith
  · rw [hL]
    exact discounted_integral_lin_tendsto _
  · have hw : exhaustX 1 (1 / 2) t - 1 / 2 = Real.exp (-t) / 2 := by
      unfold exhaustX; ring
    rw [hw]
    positivity

end TVCNecessity

end Acemoglu.OptimalControl
