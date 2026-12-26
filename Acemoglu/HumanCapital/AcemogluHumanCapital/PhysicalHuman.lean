/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.SaddlePath
import AcemogluNeoclassicalGrowth.Household
import RamseyCassKoopmans.Concavity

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
