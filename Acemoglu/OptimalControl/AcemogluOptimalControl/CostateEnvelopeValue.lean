/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelope

/-! # Costate envelope, step 2: value function with constraints, gluing and mixing

* The infinite-horizon problem of `InfiniteHorizon` with constraints `(x(t), y(t)) ∈ K(t)`:
  `CostateEnvelopeAdmissible`, `CostateEnvelopeOptimal`, `costateEnvelopeValue` (the supremum over
  the admissible pairs), `CostateEnvelopeSupergradient`. With `K = univ` these are the existing
  notions (`CostateEnvelopeClasses`).
* `CostateEnvelopeFiniteValue`: no feasible pair has payoff `+∞`.
* `costateEnvelope_glue`, `costateEnvelope_patch`, `costateEnvelope_segment`: building admissible
  pairs from pieces.
* `costateEnvelope_mixture`: `x̂ + ε(x − x̂)` is feasible with payoff flow at least the mixture.
* `costateEnvelope_dichotomy`: its payoff converges or is `+∞`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeValueDefs

/-- An admissible pair (`InfHorizonAdmissible`) that also satisfies the constraints
`(x(t), y(t)) ∈ K(t)` for `t ≥ t₀`. With `K = univ` this is `InfHorizonAdmissible`. -/
def CostateEnvelopeAdmissible (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ)
    (x y : ℝ → ℝ) : Prop :=
  InfHorizonAdmissible f g t0 x0 x1 x y ∧ ∀ t, t0 ≤ t → (x t, y t) ∈ K t

/-- An optimal pair of the problem with constraints `K`. -/
def CostateEnvelopeOptimal (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ)
    (x y : ℝ → ℝ) : Prop :=
  CostateEnvelopeAdmissible K f g t0 x0 x1 x y ∧
    ∀ x' y', CostateEnvelopeAdmissible K f g t0 x0 x1 x' y' →
      infHorizonPayoff f t0 x' y' ≤ infHorizonPayoff f t0 x y

/-- The value function of the problem with constraints `K`: the supremum of the payoffs of the
admissible pairs from `(t₀, x₀)`. -/
noncomputable def costateEnvelopeValue (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ)
    (x1 t0 x0 : ℝ) : ℝ :=
  sSup {W | ∃ x y, CostateEnvelopeAdmissible K f g t0 x0 x1 x y ∧ infHorizonPayoff f t0 x y = W}

/-- `lam` is a supergradient of `V(T, ·)` at `z`, in the junk-free form of
`InfHorizonValueSupergradient`: every admissible pair from `(T, z')` has payoff at most
`V(T, z) + lam (z' − z)`. -/
def CostateEnvelopeSupergradient (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ)
    (x1 T z lam : ℝ) : Prop :=
  ∀ z' x y, CostateEnvelopeAdmissible K f g T z' x1 x y →
    infHorizonPayoff f T x y ≤ costateEnvelopeValue K f g x1 T z + lam * (z' - z)

variable (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ)

/-- A feasible pair on `[a, b]`. -/
structure CostateEnvelopeSegment (a b : ℝ) (x y : ℝ → ℝ) : Prop where
  cont : ContinuousOn x (Icc a b)
  deriv : ∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt x (g t (x t) (y t)) t
  mem : ∀ t ∈ Icc a b, (x t, y t) ∈ K t
  intf : IntervalIntegrable (fun t => f t (x t) (y t)) volume a b
  intg : IntervalIntegrable (fun t => g t (x t) (y t)) volume a b

/-- A feasible pair on `[a, ∞)`: all the requirements of admissibility except convergence of the
payoff. -/
structure CostateEnvelopeFlow (a x1 : ℝ) (x y : ℝ → ℝ) : Prop where
  cont : ContinuousOn x (Ici a)
  deriv : ∃ S : Set ℝ, S.Countable ∧ ∀ t, a < t → t ∉ S → HasDerivAt x (g t (x t) (y t)) t
  mem : ∀ t, a ≤ t → (x t, y t) ∈ K t
  limGe : infHorizon_LimGe x x1
  intf : ∀ T, a ≤ T → IntervalIntegrable (fun t => f t (x t) (y t)) volume a T
  intg : ∀ T, a ≤ T → IntervalIntegrable (fun t => g t (x t) (y t)) volume a T

/-- The problem from `(t₀, x₀)` has a finite value: no feasible pair has payoff `+∞`. (The payoff
of a pair whose truncated payoffs diverge to `+∞` is not a real number, so `InfHorizonAdmissible`
excludes such pairs from the maximisation; in the extended reals they would make the value
`+∞`.) -/
def CostateEnvelopeFiniteValue (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) :
    Prop :=
  ∀ x y, x t0 = x0 → CostateEnvelopeFlow K f g t0 x1 x y →
    ¬ Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop atTop

end CostateEnvelopeValueDefs

section CostateEnvelopeGlue

variable {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
  {ω : ℝ → ℝ → ℝ → ℝ} {xh yh lam lam' : ℝ → ℝ} {a b t0 x0 x1 : ℝ}

/-- The flow part of an admissible pair, from any later date. -/
theorem CostateEnvelopeAdmissible.flow {x y : ℝ → ℝ}
    (h : CostateEnvelopeAdmissible K f g t0 x0 x1 x y) {T : ℝ} (hT : t0 ≤ T) :
    CostateEnvelopeFlow K f g T x1 x y := by
  obtain ⟨S, hS, hd⟩ := h.1.deriv
  exact ⟨h.1.cont.mono (Ici_subset_Ici.2 hT), ⟨S, hS, fun t ht => hd t (hT.trans_lt ht)⟩,
    fun t ht => h.2 t (hT.trans ht), h.1.limGe, fun S _ => (h.1.intf T).symm.trans (h.1.intf S),
    fun S _ => (h.1.intg T).symm.trans (h.1.intg S)⟩

/-- Tails of admissible pairs are admissible. -/
theorem CostateEnvelopeAdmissible.tail {x y : ℝ → ℝ}
    (h : CostateEnvelopeAdmissible K f g t0 x0 x1 x y) {T : ℝ} (hT : t0 ≤ T) :
    CostateEnvelopeAdmissible K f g T (x T) x1 x y :=
  ⟨(h.1.tail hT).1, fun t ht => h.2 t (hT.trans ht)⟩

/-- A feasible flow from `T ≥ t₀` with a convergent payoff is an admissible pair after changing
it before `T` to a reference admissible pair (only integrability before `T` is at stake). -/
theorem costateEnvelope_patch {x y : ℝ → ℝ} {T W : ℝ}
    (hh : CostateEnvelopeAdmissible K f g t0 x0 x1 xh yh)
    (h : CostateEnvelopeFlow K f g T x1 x y)
    (hW : Tendsto (fun S => ∫ t in T..S, f t (x t) (y t)) atTop (𝓝 W)) :
    ∃ x' y', CostateEnvelopeAdmissible K f g T (x T) x1 x' y' ∧ infHorizonPayoff f T x' y' = W := by
  set X : ℝ → ℝ := fun t => if t < T then xh t else x t with hX
  set Y : ℝ → ℝ := fun t => if t < T then yh t else y t with hY
  have hXe : ∀ t, T ≤ t → X t = x t := fun t ht => by simp [hX, not_lt.2 ht]
  have hYe : ∀ t, T ≤ t → Y t = y t := fun t ht => by simp [hY, not_lt.2 ht]
  have hint : ∀ φ : ℝ → ℝ → ℝ → ℝ,
      (∀ S, IntervalIntegrable (fun t => φ t (xh t) (yh t)) volume t0 S) →
      (∀ S, T ≤ S → IntervalIntegrable (fun t => φ t (x t) (y t)) volume T S) →
      ∀ S, IntervalIntegrable (fun t => φ t (X t) (Y t)) volume T S := by
    intro φ h1 h2 S
    rcases le_total T S with hS | hS
    · refine (h2 S hS).congr fun t ht => ?_
      rw [uIoc_of_le hS] at ht
      simp only [hXe t ht.1.le, hYe t ht.1.le]
    · have h3 : IntervalIntegrable (fun t => φ t (xh t) (yh t)) volume S T :=
        (h1 S).symm.trans (h1 T)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hS] at h3
      refine IntervalIntegrable.symm ?_
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hS]
      refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioo
      simp [hX, hY, ht.2]
  have hlim : Tendsto (fun S => ∫ t in T..S, f t (X t) (Y t)) atTop (𝓝 W) := by
    refine hW.congr' ?_
    filter_upwards [eventually_ge_atTop T] with S hS
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hS] at ht
    simp only [hXe t ht.1, hYe t ht.1]
  obtain ⟨S, hS, hd⟩ := h.deriv
  refine ⟨X, Y, ⟨⟨hXe T le_rfl, h.cont.congr fun t ht => hXe t ht,
    ⟨S, hS, fun t ht hts => ?_⟩, fun δ hδ => ?_, hint f hh.1.intf h.intf,
    hint g hh.1.intg h.intg, W, hlim⟩, fun t ht => ?_⟩, infHorizonPayoff_eq_of_tendsto hlim⟩
  · rw [hXe t ht.le, hYe t ht.le]
    refine (hd t ht hts).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact hXe u hu.le
  · filter_upwards [h.limGe δ hδ, eventually_ge_atTop T] with t h1 h2
    rwa [hXe t h2]
  · rw [hXe t ht, hYe t ht]
    exact h.mem t ht

/-- Gluing a feasible segment on `[a, b]` to a feasible flow from `b`. -/
theorem costateEnvelope_glue {x y x' y' : ℝ → ℝ} (hab : a ≤ b)
    (h : CostateEnvelopeSegment K f g a b x y) (h' : CostateEnvelopeFlow K f g b x1 x' y')
    (hb : x b = x' b) :
    CostateEnvelopeFlow K f g a x1 (fun t => if t ≤ b then x t else x' t)
        (fun t => if t ≤ b then y t else y' t) ∧
      ∀ S, b ≤ S → ∫ t in a..S, f t (if t ≤ b then x t else x' t) (if t ≤ b then y t else y' t) =
        (∫ t in a..b, f t (x t) (y t)) + ∫ t in b..S, f t (x' t) (y' t) := by
  set X : ℝ → ℝ := fun t => if t ≤ b then x t else x' t with hX
  set Y : ℝ → ℝ := fun t => if t ≤ b then y t else y' t with hY
  have hX1 : ∀ t, t ≤ b → X t = x t := fun t ht => by simp [hX, ht]
  have hY1 : ∀ t, t ≤ b → Y t = y t := fun t ht => by simp [hY, ht]
  have hX2 : ∀ t, b < t → X t = x' t := fun t ht => by simp [hX, not_le.2 ht]
  have hY2 : ∀ t, b < t → Y t = y' t := fun t ht => by simp [hY, not_le.2 ht]
  have hi1 : ∀ φ : ℝ → ℝ → ℝ → ℝ, IntervalIntegrable (fun t => φ t (x t) (y t)) volume a b →
      IntervalIntegrable (fun t => φ t (X t) (Y t)) volume a b := fun φ hφ =>
    hφ.congr fun t ht => by
      rw [uIoc_of_le hab] at ht
      simp only [hX1 t ht.2, hY1 t ht.2]
  have hi2 : ∀ φ : ℝ → ℝ → ℝ → ℝ, ∀ S, b ≤ S →
      IntervalIntegrable (fun t => φ t (x' t) (y' t)) volume b S →
      IntervalIntegrable (fun t => φ t (X t) (Y t)) volume b S := fun φ S hS hφ =>
    hφ.congr fun t ht => by
      rw [uIoc_of_le hS] at ht
      simp only [hX2 t ht.1, hY2 t ht.1]
  have hi : ∀ φ : ℝ → ℝ → ℝ → ℝ, IntervalIntegrable (fun t => φ t (x t) (y t)) volume a b →
      (∀ S, b ≤ S → IntervalIntegrable (fun t => φ t (x' t) (y' t)) volume b S) →
      ∀ S, a ≤ S → IntervalIntegrable (fun t => φ t (X t) (Y t)) volume a S := by
    intro φ h1 h2 S hS
    rcases le_total b S with hbS | hbS
    · exact (hi1 φ h1).trans (hi2 φ S hbS (h2 S hbS))
    · refine (hi1 φ h1).mono_set ?_
      rw [uIcc_of_le hS, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hbS
  refine ⟨⟨?_, ?_, fun t ht => ?_, fun δ hδ => ?_, hi f h.intf h'.intf, hi g h.intg h'.intg⟩,
    fun S hS => ?_⟩
  · have hu : Ici a = Icc a b ∪ Ici b := (Icc_union_Ici_eq_Ici hab).symm
    rw [hu]
    refine ContinuousOn.union_of_isClosed (h.cont.congr fun t ht => hX1 t ht.2)
      (h'.cont.congr fun t ht => ?_) isClosed_Icc isClosed_Ici
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with h1 | h1
    · rw [← h1, hX1 b le_rfl, hb]
    · exact hX2 t h1
  · obtain ⟨S1, hS1, hd1⟩ := h.deriv
    obtain ⟨S2, hS2, hd2⟩ := h'.deriv
    refine ⟨insert b (S1 ∪ S2), (hS1.union hS2).insert b, fun t ht hts => ?_⟩
    simp only [mem_insert_iff, mem_union, not_or] at hts
    rcases lt_or_gt_of_ne hts.1 with h1 | h1
    · rw [hX1 t h1.le, hY1 t h1.le]
      refine (hd1 t ⟨ht, h1⟩ hts.2.1).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h1] with u hu
      exact hX1 u hu.le
    · rw [hX2 t h1, hY2 t h1]
      refine (hd2 t h1 hts.2.2).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h1] with u hu
      exact hX2 u hu
  · rcases le_or_gt t b with h1 | h1
    · rw [hX1 t h1, hY1 t h1]
      exact h.mem t ⟨ht, h1⟩
    · rw [hX2 t h1, hY2 t h1]
      exact h'.mem t h1.le
  · filter_upwards [h'.limGe δ hδ, eventually_gt_atTop b] with t h1 h2
    rwa [hX2 t h2]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi1 f h.intf)
      (hi2 f S hS (h'.intf S hS))]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hab] at ht
      simp only [hX1 t ht.2, hY1 t ht.2]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hS] at ht
      simp only [hX2 t ht.1, hY2 t ht.1]

/-- The restriction of a feasible flow to `[T, S]` is a feasible segment. -/
theorem CostateEnvelopeFlow.segment {T S : ℝ} {x y : ℝ → ℝ}
    (h : CostateEnvelopeFlow K f g T x1 x y) (hS : T ≤ S) :
    CostateEnvelopeSegment K f g T S x y := by
  obtain ⟨A, hA, hd⟩ := h.deriv
  exact ⟨h.cont.mono Icc_subset_Ici_self, ⟨A, hA, fun t ht => hd t ht.1⟩,
    fun t ht => h.mem t ht.1, h.intf S hS, h.intg S hS⟩

/-- For small `s` the affine perturbation `x̂ + s(c + et)` is a feasible segment on `[a, b]`, with
the control `ω(t, x̂ + s(c + et), ẋ + se)`. -/
theorem costateEnvelope_segment (hR : CostateEnvelopeReduced K f g D ω) (hab : a ≤ b)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Icc a b))
    (hh : CostateEnvelopeSegment K f g a b xh yh) (c e : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), CostateEnvelopeSegment K f g a b (fun t => xh t + s * (c + e * t))
      (fun t => ω t (xh t + s * (c + e * t)) (g t (xh t) (yh t) + s * e)) := by
  have hηc : ContinuousOn (fun t => c + e * t) (Icc a b) := by fun_prop
  filter_upwards [costateEnvelope_tube hR hh.cont hE.contv hηc (continuousOn_const (c := e))
    fun t ht => hR.maps t _ _ (hh.mem t ht)] with s hs
  have hXc := hh.cont.add ((continuousOn_const (c := s)).mul hηc)
  have hPc := hE.contv.add (continuousOn_const (c := s * e))
  obtain ⟨S, hS, hd⟩ := hh.deriv
  refine ⟨hXc, ⟨S, hS, fun t ht hts => ?_⟩, fun t ht => hR.control_mem t _ _ (hs t ht),
    (costateEnvelope_flow_continuousOn hR hXc hPc hs).intervalIntegrable_of_Icc hab,
    ContinuousOn.intervalIntegrable_of_Icc hab (hPc.congr fun t ht => ?_)⟩
  · rw [hR.realises t _ _ (hs t (Ioo_subset_Icc_self ht))]
    have h2 : HasDerivAt (fun t => s * (c + e * t)) (s * e) t := by
      simpa using (((hasDerivAt_id t).const_mul e).const_add c).const_mul s
    exact (hd t ht hts).add h2
  · exact hR.realises t _ _ (hs t ht)

/-- Mixing a feasible flow with the extremal: for `ε ∈ [0, 1]` the state `x̂ + ε(x − x̂)`, with the
best control giving the mixed velocity, is a feasible flow, and its payoff flow is at least the
mixture of the payoff flows. Local integrability of the mixed payoff flow comes from the mixture
below and the tangent plane at the extremal above. -/
theorem costateEnvelope_mixture (hR : CostateEnvelopeReduced K f g D ω) {T : ℝ}
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici T))
    (hh : CostateEnvelopeFlow K f g T x1 xh yh) {x y : ℝ → ℝ}
    (h : CostateEnvelopeFlow K f g T x1 x y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CostateEnvelopeFlow K f g T x1 (fun t => xh t + ε * (x t - xh t))
        (fun t => ω t (xh t + ε * (x t - xh t))
          (g t (xh t) (yh t) + ε * (g t (x t) (y t) - g t (xh t) (yh t)))) ∧
      ∀ t, T ≤ t → f t (xh t) (yh t) + ε * (f t (x t) (y t) - f t (xh t) (yh t)) ≤
        f t (xh t + ε * (x t - xh t)) (ω t (xh t + ε * (x t - xh t))
          (g t (xh t) (yh t) + ε * (g t (x t) (y t) - g t (xh t) (yh t)))) := by
  set X : ℝ → ℝ := fun t => xh t + ε * (x t - xh t) with hX
  set P : ℝ → ℝ := fun t => g t (xh t) (yh t) + ε * (g t (x t) (y t) - g t (xh t) (yh t))
    with hP
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hmem : ∀ t, T ≤ t → (X t, P t) ∈ D t := by
    intro t ht
    have := (hR.concave t).1 (hR.maps t _ _ (hh.mem t ht)) (hR.maps t _ _ (h.mem t ht)) h1ε hε0
      (by ring)
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this
    convert this using 2 <;> simp only [hX, hP] <;> ring
  have hlow : ∀ t, T ≤ t → f t (xh t) (yh t) + ε * (f t (x t) (y t) - f t (xh t) (yh t)) ≤
      f t (X t) (ω t (X t) (P t)) := by
    intro t ht
    have h1 := (hR.concave t).2 (hR.maps t _ _ (hh.mem t ht)) (hR.maps t _ _ (h.mem t ht)) h1ε hε0
      (by ring)
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at h1
    have e1 : (1 - ε) * xh t + ε * x t = X t := by simp only [hX]; ring
    have e2 : (1 - ε) * g t (xh t) (yh t) + ε * g t (x t) (y t) = P t := by
      simp only [hP]; ring
    rw [e1, e2] at h1
    have h2 := mul_le_mul_of_nonneg_left (hR.dominates t _ _ (hh.mem t ht)) h1ε
    have h3 := mul_le_mul_of_nonneg_left (hR.dominates t _ _ (h.mem t ht)) hε0
    linarith
  have hXc : ContinuousOn X (Ici T) :=
    hh.cont.add (continuousOn_const.mul (h.cont.sub hh.cont))
  have hPi : ∀ S, T ≤ S → IntervalIntegrable P volume T S := fun S hS =>
    (hh.intg S hS).add (((h.intg S hS).sub (hh.intg S hS)).const_mul ε)
  have hhat : ContinuousOn (fun t => f t (xh t) (ω t (xh t) (g t (xh t) (yh t)))) (Ici T) :=
    costateEnvelope_flow_continuousOn hR hh.cont hE.contv
      fun t ht => hR.maps t _ _ (hh.mem t ht)
  have hsub : ∀ S, Icc T S ⊆ Ici T := fun S => Icc_subset_Ici_self
  have hfi : ∀ S, T ≤ S →
      IntervalIntegrable (fun t => f t (X t) (ω t (X t) (P t))) volume T S := by
    intro S hS
    have hlo : IntervalIntegrable
        (fun t => f t (xh t) (yh t) + ε * (f t (x t) (y t) - f t (xh t) (yh t))) volume T S :=
      (hh.intf S hS).add (((h.intf S hS).sub (hh.intf S hS)).const_mul ε)
    have hup : IntervalIntegrable (fun t => f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) -
        lam' t * (X t - xh t) - lam t * (P t - g t (xh t) (yh t))) volume T S := by
      refine (((hhat.mono (hsub S)).sub ((hE.cont'.mono (hsub S)).mul
        ((hXc.sub hh.cont).mono (hsub S)))).intervalIntegrable_of_Icc hS).sub ?_
      refine ((hPi S hS).sub (hh.intg S hS)).continuousOn_mul ?_
      rw [uIcc_of_le hS]
      exact hE.cont.mono (hsub S)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS] at hlo hup ⊢
    refine Integrable.mono' (hlo.abs.add hup.abs) ?_ ?_
    · classical
      have hms : MeasurableSet {q : ℝ × ℝ × ℝ | (q.2.1, q.2.2) ∈ D q.1} :=
        hR.open_dom.measurableSet
      have hpw := hR.cont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hms
      have hXm : AEMeasurable X (volume.restrict (Ioc T S)) :=
        (hXc.mono (Ioc_subset_Icc_self.trans (hsub S))).aemeasurable measurableSet_Ioc
      have hPm : AEMeasurable P (volume.restrict (Ioc T S)) :=
        (hPi S hS).1.aestronglyMeasurable.aemeasurable
      have hc := hpw.comp_aemeasurable (aemeasurable_id.prodMk (hXm.prodMk hPm))
      refine (hc.congr ?_).aestronglyMeasurable
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      exact piecewise_eq_of_mem _ _ _ (hmem t ht.1.le)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      have h1 := hlow t ht.1.le
      have h2 := costateEnvelope_tangent hR hE (mem_Ici.2 ht.1.le) (hh.mem t ht.1.le)
        (hmem t ht.1.le)
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      constructor
      · linarith [neg_abs_le (f t (xh t) (yh t) + ε * (f t (x t) (y t) - f t (xh t) (yh t))),
          abs_nonneg (f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) -
            lam' t * (X t - xh t) - lam t * (P t - g t (xh t) (yh t)))]
      · linarith [abs_nonneg (f t (xh t) (yh t) + ε * (f t (x t) (y t) - f t (xh t) (yh t))),
          le_abs_self (f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) -
            lam' t * (X t - xh t) - lam t * (P t - g t (xh t) (yh t)))]
  obtain ⟨S1, hS1, hd1⟩ := hh.deriv
  obtain ⟨S2, hS2, hd2⟩ := h.deriv
  refine ⟨⟨hXc, ⟨S1 ∪ S2, hS1.union hS2, fun t ht hts => ?_⟩,
    fun t ht => hR.control_mem t _ _ (hmem t ht), fun δ hδ => ?_, hfi, fun S hS => ?_⟩, hlow⟩
  · simp only [mem_union, not_or] at hts
    rw [hR.realises t _ _ (hmem t ht.le)]
    exact (hd1 t ht hts.1).add (((hd2 t ht hts.2).sub (hd1 t ht hts.1)).const_mul ε)
  · filter_upwards [hh.limGe δ hδ, h.limGe δ hδ] with t h1 h2
    have h3 := mul_le_mul_of_nonneg_left h1 h1ε
    have h4 := mul_le_mul_of_nonneg_left h2 hε0
    simp only [hX]
    linarith
  · refine (hPi S hS).congr fun t ht => ?_
    rw [uIoc_of_le hS] at ht
    exact (hR.realises t _ _ (hmem t ht.1.le)).symm

/-- Dichotomy: if `φ ≥ ψ` and `∫ψ` converges to `W`, then `∫φ` converges to some `W' ≥ W` or
diverges to `+∞`. -/
theorem costateEnvelope_dichotomy {φ ψ : ℝ → ℝ} {W : ℝ}
    (hφ : ∀ S, b ≤ S → IntervalIntegrable φ volume b S)
    (hψ : ∀ S, b ≤ S → IntervalIntegrable ψ volume b S)
    (hle : ∀ t, b ≤ t → ψ t ≤ φ t) (hW : Tendsto (fun S => ∫ t in b..S, ψ t) atTop (𝓝 W)) :
    Tendsto (fun S => ∫ t in b..S, φ t) atTop atTop ∨
      ∃ W', W ≤ W' ∧ Tendsto (fun S => ∫ t in b..S, φ t) atTop (𝓝 W') := by
  set R : ℝ → ℝ := fun S => ∫ t in b..max b S, (φ t - ψ t) with hRdef
  have hi : ∀ S, b ≤ S → IntervalIntegrable (fun t => φ t - ψ t) volume b S := fun S hS =>
    (hφ S hS).sub (hψ S hS)
  have hmono : Monotone R := by
    intro S S' hSS
    refine intervalIntegral.integral_mono_interval le_rfl (le_max_left _ _)
      (max_le_max le_rfl hSS) ?_ (hi _ (le_max_left _ _))
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht => sub_nonneg.2 (hle t ht.1.le)
  have heq : ∀ᶠ S in atTop, R S + ∫ t in b..S, ψ t = ∫ t in b..S, φ t := by
    filter_upwards [eventually_ge_atTop b] with S hS
    simp only [hRdef, max_eq_right hS]
    rw [← intervalIntegral.integral_add (hi S hS) (hψ S hS)]
    simp
  have hR0 : ∀ S, 0 ≤ R S := fun S => intervalIntegral.integral_nonneg (le_max_left _ _)
    fun t ht => sub_nonneg.2 (hle t ht.1)
  rcases tendsto_atTop_of_monotone hmono with h | ⟨l, hl⟩
  · exact Or.inl ((h.atTop_add hW).congr' heq)
  · refine Or.inr ⟨l + W, ?_, (hl.add hW).congr' heq⟩
    linarith [ge_of_tendsto' hl hR0]

end CostateEnvelopeGlue

end Acemoglu.OptimalControl
