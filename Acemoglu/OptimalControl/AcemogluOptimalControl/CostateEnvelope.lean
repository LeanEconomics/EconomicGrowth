/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.TVCNecessity

/-! # Costate envelope, step 1: concave reduced form and first variation

Acemoglu, *Introduction to Modern Economic Growth*, (7.44), MS p. 282, uses `λ(t) = V_x(t, x̂(t))`.
The `CostateEnvelope*` modules prove this for the costate of the maximum principle.

This module sets up the problem in (state, velocity) variables.

* `CostateEnvelopeReduced`: the problem has a concave reduced form. `ω(t, z, p)` is a best control
  giving velocity `p` at state `z`, and `f(t, z, ω(t, z, p))` is concave in `(z, p)` on an open set.
* `CostateEnvelopeExtremal`: the costate conditions in reduced form, partial derivatives
  `(−λ', −λ)`.
* `costateEnvelope_first_variation`: the payoff on `[a, b]` along `x̂ + s(c + et)` is differentiable
  at `s = 0` with derivative `λ(a)η(a) − λ(b)η(b)`, `η(t) = c + et`. Domination comes from concavity
  (`costateEnvelope_slope_bound`), feasibility from compactness (`costateEnvelope_tube`).
* `costateEnvelope_tangent`: the reduced payoff lies below its tangent plane.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeDefs

variable (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ)

/-- The concave reduced form of a control problem with payoff flow `f`, law of motion `g` and
constraint sets `K t` on (state, control). `D t` is the set of feasible (state, velocity) pairs and
`ω t z p` a best control among those giving velocity `p` at state `z`. The reduced payoff
`(z, p) ↦ f(t, z, ω(t, z, p))` is concave on `D t`, and jointly continuous on the open total
set. -/
structure CostateEnvelopeReduced (D : ℝ → Set (ℝ × ℝ)) (ω : ℝ → ℝ → ℝ → ℝ) : Prop where
  concave : ∀ t, ConcaveOn ℝ (D t) (fun q : ℝ × ℝ => f t q.1 (ω t q.1 q.2))
  maps : ∀ t z v, (z, v) ∈ K t → (z, g t z v) ∈ D t
  dominates : ∀ t z v, (z, v) ∈ K t → f t z v ≤ f t z (ω t z (g t z v))
  realises : ∀ t z p, (z, p) ∈ D t → g t z (ω t z p) = p
  control_mem : ∀ t z p, (z, p) ∈ D t → (z, ω t z p) ∈ K t
  open_dom : IsOpen {q : ℝ × ℝ × ℝ | (q.2.1, q.2.2) ∈ D q.1}
  cont : ContinuousOn (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 (ω q.1 q.2.1 q.2.2))
    {q : ℝ × ℝ × ℝ | (q.2.1, q.2.2) ∈ D q.1}

variable (ω : ℝ → ℝ → ℝ → ℝ)

/-- The costate conditions in reduced form on a time interval `I`: `λ` has derivative `λ'`, and the
reduced payoff has derivative `(−λ', −λ)` in (state, velocity) along `(x̂, ŷ)`. By
`costateEnvelope_reduced_hasFDerivAt` this is what `f_y + λg_y = 0`, `λ' = −(f_x + λg_x)` and
`g_y ≠ 0` give. -/
structure CostateEnvelopeExtremal (xh yh lam lam' : ℝ → ℝ) (I : Set ℝ) : Prop where
  contv : ContinuousOn (fun t => g t (xh t) (yh t)) I
  cont : ContinuousOn lam I
  cont' : ContinuousOn lam' I
  deriv : ∀ t ∈ interior I, HasDerivAt lam (lam' t) t
  fderiv : ∀ t ∈ I, HasFDerivAt (fun q : ℝ × ℝ => f t q.1 (ω t q.1 q.2))
    ((-lam' t) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-lam t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (xh t, g t (xh t) (yh t))

end CostateEnvelopeDefs

section CostateEnvelopePerturbation

variable {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
  {ω : ℝ → ℝ → ℝ → ℝ} {xh yh lam lam' : ℝ → ℝ} {a b : ℝ}

/-- The costate conditions restrict to smaller intervals. -/
theorem CostateEnvelopeExtremal.mono {I J : Set ℝ}
    (h : CostateEnvelopeExtremal f g ω xh yh lam lam' I) (hJ : J ⊆ I) :
    CostateEnvelopeExtremal f g ω xh yh lam lam' J :=
  ⟨h.contv.mono hJ, h.cont.mono hJ, h.cont'.mono hJ,
    fun t ht => h.deriv t (interior_mono hJ ht), fun t ht => h.fderiv t (hJ ht)⟩

/-- Tube lemma: small perturbations `(X + sη, P + sζ)` of a continuous curve in the open set of
feasible (state, velocity) pairs stay feasible on `[a, b]`, uniformly in time. -/
theorem costateEnvelope_tube (hR : CostateEnvelopeReduced K f g D ω) {X P η ζ : ℝ → ℝ}
    (hX : ContinuousOn X (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hη : ContinuousOn η (Icc a b)) (hζ : ContinuousOn ζ (Icc a b))
    (hmem : ∀ t ∈ Icc a b, (X t, P t) ∈ D t) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, (X t + s * η t, P t + s * ζ t) ∈ D t := by
  have hX' := continuousOn_iff_continuous_domRestrict.1 hX
  have hP' := continuousOn_iff_continuous_domRestrict.1 hP
  have hη' := continuousOn_iff_continuous_domRestrict.1 hη
  have hζ' := continuousOn_iff_continuous_domRestrict.1 hζ
  have hΦ : Continuous fun z : ℝ × Icc a b => ((z.2 : ℝ),
      X z.2 + z.1 * η z.2, P z.2 + z.1 * ζ z.2) :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (((hX'.comp continuous_snd).add (continuous_fst.mul (hη'.comp continuous_snd))).prodMk
        ((hP'.comp continuous_snd).add (continuous_fst.mul (hζ'.comp continuous_snd))))
  have h := (isCompact_univ (X := Icc a b)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun s t => (X t + s * η t, P t + s * ζ t) ∈ D t) (fun t _ => by
      refine hΦ.continuousAt.eventually (hR.open_dom.mem_nhds ?_)
      simpa using hmem t t.2)
  filter_upwards [h] with s hs t ht
  exact hs ⟨t, ht⟩ (mem_univ _)

/-- Along a continuous curve of feasible (state, velocity) pairs the reduced payoff is
continuous in time. -/
theorem costateEnvelope_flow_continuousOn (hR : CostateEnvelopeReduced K f g D ω)
    {X P : ℝ → ℝ} {I : Set ℝ} (hX : ContinuousOn X I) (hP : ContinuousOn P I)
    (hmem : ∀ t ∈ I, (X t, P t) ∈ D t) :
    ContinuousOn (fun t => f t (X t) (ω t (X t) (P t))) I :=
  hR.cont.comp (f := fun t => (t, X t, P t)) (continuousOn_id.prodMk (hX.prodMk hP)) hmem

/-- Slopes from `0` of a concave function on `[−r, r]` lie between the slopes at `r` and `−r`. -/
theorem costateEnvelope_slope_bound {h : ℝ → ℝ} {r s : ℝ} (hr : 0 < r)
    (hh : ConcaveOn ℝ (Icc (-r) r) h) (hs : s ∈ Icc (-r) r) (hs0 : s ≠ 0) :
    |s⁻¹ * (h s - h 0)| ≤ |r⁻¹ * (h r - h 0)| + |(-r)⁻¹ * (h (-r) - h 0)| := by
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hanti := hh.slope_anti h0
  have e : ∀ u, slope h 0 u = u⁻¹ * (h u - h 0) := fun u => by
    simp [slope]
  have h1 := hanti (a := s) (b := r) ⟨hs, by simpa using hs0⟩
    ⟨⟨by linarith, le_rfl⟩, by simpa using hr.ne'⟩ hs.2
  have h2 := hanti (a := -r) (b := s) ⟨⟨le_rfl, by linarith⟩, by simpa using hr.ne'⟩
    ⟨hs, by simpa using hs0⟩ hs.1
  rw [e, e] at h1 h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (r⁻¹ * (h r - h 0)), abs_nonneg ((-r)⁻¹ * (h (-r) - h 0))]
  · linarith [le_abs_self ((-r)⁻¹ * (h (-r) - h 0)), abs_nonneg (r⁻¹ * (h r - h 0))]

/-- Differentiation under the integral: the payoff on `[a, b]` of the perturbed curve
`(X + sη, P + sζ)` is differentiable in `s` at `0`, and the derivative is the integral of the
directional derivative of the reduced payoff. Domination comes from concavity alone. -/
theorem costateEnvelope_perturb_hasDerivAt (hR : CostateEnvelopeReduced K f g D ω)
    (hab : a ≤ b) {X P η ζ m : ℝ → ℝ}
    (hX : ContinuousOn X (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hη : ContinuousOn η (Icc a b)) (hζ : ContinuousOn ζ (Icc a b))
    (hmem : ∀ t ∈ Icc a b, (X t, P t) ∈ D t)
    (hm : ∀ t ∈ Icc a b, HasDerivAt
      (fun s => f t (X t + s * η t) (ω t (X t + s * η t) (P t + s * ζ t))) (m t) 0) :
    HasDerivAt (fun s => ∫ t in a..b, f t (X t + s * η t)
      (ω t (X t + s * η t) (P t + s * ζ t))) (∫ t in a..b, m t) 0 := by
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.1
    (costateEnvelope_tube hR hX hP hη hζ hmem)
  set r := r0 / 2 with hr
  have hrpos : 0 < r := by positivity
  have htube : ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc a b, (X t + s * η t, P t + s * ζ t) ∈ D t := by
    intro s hs
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  set L : ℝ → ℝ → ℝ := fun s t => f t (X t + s * η t) (ω t (X t + s * η t) (P t + s * ζ t))
    with hL
  have hLc : ∀ s ∈ Icc (-r) r, ContinuousOn (L s) (Icc a b) := fun s hs =>
    costateEnvelope_flow_continuousOn hR (hX.add (continuousOn_const.mul hη))
      (hP.add (continuousOn_const.mul hζ)) (htube s hs)
  have hLi : ∀ s ∈ Icc (-r) r, IntervalIntegrable (L s) volume a b := fun s hs =>
    (hLc s hs).intervalIntegrable_of_Icc hab
  have hrm : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hnm : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hrpos.le⟩
  have hconc : ∀ t ∈ Icc a b, ConcaveOn ℝ (Icc (-r) r) (fun s => L s t) := by
    intro t ht
    refine ⟨convex_Icc _ _, fun s hs u hu α β hα hβ hαβ => ?_⟩
    have := (hR.concave t).2 (htube s hs t ht) (htube u hu t ht) hα hβ hαβ
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this ⊢
    have e1 : α * (X t + s * η t) + β * (X t + u * η t) = X t + (α * s + β * u) * η t := by
      linear_combination (X t) * hαβ
    have e2 : α * (P t + s * ζ t) + β * (P t + u * ζ t) = P t + (α * s + β * u) * ζ t := by
      linear_combination (P t) * hαβ
    rw [e1, e2] at this
    exact this
  have hsmall : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∈ Icc (-r) r ∧ s ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Icc_mem_nhds (by linarith : -r < 0) hrpos)).and self_mem_nhdsWithin
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hT : Tendsto (fun s => ∫ t in a..b, s⁻¹ * (L s t - L 0 t)) (𝓝[≠] 0)
      (𝓝 (∫ t in a..b, m t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => |r⁻¹ * (L r t - L 0 t)| + |(-r)⁻¹ * (L (-r) t - L 0 t)|) ?_ ?_ ?_ ?_
    · filter_upwards [hsmall] with s hs
      rw [uIoc_of_le hab]
      exact (((hLi s hs.1).sub (hLi 0 h0m)).const_mul s⁻¹).1.aestronglyMeasurable
    · filter_upwards [hsmall] with s hs
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hab] at ht
      exact costateEnvelope_slope_bound hrpos (hconc t (Ioc_subset_Icc_self ht)) hs.1 hs.2
    · exact (((hLi r hrm).sub (hLi 0 h0m)).const_mul _).abs.add
        (((hLi _ hnm).sub (hLi 0 h0m)).const_mul _).abs
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hab] at ht
      have := hasDerivAt_iff_tendsto_slope_zero.1 (hm t (Ioc_subset_Icc_self ht))
      simpa [hL] using this
  refine hT.congr' ?_
  filter_upwards [hsmall] with s hs
  rw [zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hLi s hs.1) (hLi 0 h0m), smul_eq_mul]

/-- First variation along affine state perturbations: with the costate conditions on `[a, b]`,
the payoff on `[a, b]` of `x̂ + s(c + et)` (velocity `ẋ + se`) has derivative
`λ(a)η(a) − λ(b)η(b)` at `s = 0`, `η(t) = c + et`. -/
theorem costateEnvelope_first_variation (hR : CostateEnvelopeReduced K f g D ω) (hab : a ≤ b)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Icc a b))
    (hx : ContinuousOn xh (Icc a b)) (hK : ∀ t ∈ Icc a b, (xh t, yh t) ∈ K t) (c e : ℝ) :
    HasDerivAt (fun s => ∫ t in a..b, f t (xh t + s * (c + e * t))
      (ω t (xh t + s * (c + e * t)) (g t (xh t) (yh t) + s * e)))
      (lam a * (c + e * a) - lam b * (c + e * b)) 0 := by
  have hηc : ContinuousOn (fun t => c + e * t) (Icc a b) := by fun_prop
  have h := costateEnvelope_perturb_hasDerivAt hR hab hx hE.contv hηc
    (continuousOn_const (c := e)) (fun t ht => hR.maps t _ _ (hK t ht))
    (m := fun t => -(lam' t * (c + e * t) + lam t * e)) (fun t ht => ?_)
  · convert h using 1
    have hi : ContinuousOn (fun t => -(lam' t * (c + e * t) + lam t * e)) (Icc a b) :=
      ((hE.cont'.mul hηc).add (hE.cont.mul continuousOn_const)).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => -(lam t * (c + e * t))) hab (hE.cont.mul hηc).neg (fun t ht => ?_)
      (hi.intervalIntegrable_of_Icc hab)]
    · ring
    · have h1 := hE.deriv t (by rwa [interior_Icc])
      have h2 : HasDerivAt (fun t => c + e * t) e t := by
        simpa using ((hasDerivAt_id t).const_mul e).const_add c
      exact (h1.mul h2).neg
  · have hd : HasDerivAt (fun s : ℝ => (xh t + s * (c + e * t), g t (xh t) (yh t) + s * e))
        (c + e * t, e) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c + e * t)).const_add (xh t)
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add (g t (xh t) (yh t))
    have h0 : HasFDerivAt (fun q : ℝ × ℝ => f t q.1 (ω t q.1 q.2))
        ((-lam' t) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-lam t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((fun s : ℝ => (xh t + s * (c + e * t), g t (xh t) (yh t) + s * e)) 0) := by
      simpa using hE.fderiv t ht
    refine (h0.comp_hasDerivAt (0 : ℝ) hd).congr_deriv ?_
    simp
    ring

/-- The reduced payoff lies below its tangent plane at the extremal: for feasible `(z, p)`,
`f(t, z, ω(t, z, p)) ≤ f(t, x̂, ω̂) − λ'(z − x̂) − λ(p − ẋ)`. -/
theorem costateEnvelope_tangent (hR : CostateEnvelopeReduced K f g D ω) {I : Set ℝ}
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' I) {t : ℝ} (ht : t ∈ I)
    (hK : (xh t, yh t) ∈ K t) {z p : ℝ} (hz : (z, p) ∈ D t) :
    f t z (ω t z p) ≤ f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) -
      lam' t * (z - xh t) - lam t * (p - g t (xh t) (yh t)) := by
  set q0 : ℝ × ℝ := (xh t, g t (xh t) (yh t)) with hq0
  have hq0D : q0 ∈ D t := hR.maps t _ _ hK
  have hconv : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun s => f t (xh t + s * (z - xh t))
        (ω t (xh t + s * (z - xh t)) (g t (xh t) (yh t) + s * (p - g t (xh t) (yh t))))) := by
    have hmemD : ∀ s ∈ Icc (0 : ℝ) 1, (xh t + s * (z - xh t),
        g t (xh t) (yh t) + s * (p - g t (xh t) (yh t))) ∈ D t := by
      intro s hs
      have := (hR.concave t).1 hq0D hz (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
      simp only [hq0, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this
      convert this using 2 <;> ring
    refine ⟨convex_Icc _ _, fun s hs u hu α β hα hβ hαβ => ?_⟩
    have := (hR.concave t).2 (hmemD s hs) (hmemD u hu) hα hβ hαβ
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this ⊢
    convert this using 2
    · linear_combination (-(xh t)) * hαβ
    · congr 1
      · linear_combination (-(xh t)) * hαβ
      · linear_combination (-(g t (xh t) (yh t))) * hαβ
  have hd : HasDerivAt (fun s : ℝ => (xh t + s * (z - xh t),
      g t (xh t) (yh t) + s * (p - g t (xh t) (yh t))))
      (z - xh t, p - g t (xh t) (yh t)) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z - xh t)).const_add (xh t)
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p - g t (xh t) (yh t))).const_add
        (g t (xh t) (yh t))
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => f t q.1 (ω t q.1 q.2))
      ((-lam' t) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-lam t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun s : ℝ => (xh t + s * (z - xh t),
        g t (xh t) (yh t) + s * (p - g t (xh t) (yh t)))) 0) := by
    simpa using hE.fderiv t ht
  have hD := (h0.comp_hasDerivAt (0 : ℝ) hd)
  have hslope := hconv.slope_le_of_hasDerivAt (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_lt_one hD
  simp [slope] at hslope
  linarith

end CostateEnvelopePerturbation

end Acemoglu.OptimalControl
