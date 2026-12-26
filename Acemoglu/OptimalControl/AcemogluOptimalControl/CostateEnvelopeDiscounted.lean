/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelopeClasses

/-! # Costate envelope: discounted problems and the growth problem

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.14, MS pp. 285–287; §7.7, MS p. 291.

* `theorem_7_14_envelope`: `F` concave, `G` affine: the current-value costate of (7.52)–(7.53) is
  `V_x(0, x̂(t))` and a supergradient (`DiscountedValueSupergradient`).
* `theorem_7_14_envelope_tvc`: `e^{−ρt}μ(t)(x̂(t) − x₁) → 0` with no supergradient or scaled-path
  hypothesis.
* `costateEnvelope_growth`, `costateEnvelope_growth_tvc`: the same for `u(c)`, `k̇ = φ(k) − c`,
  `c > 0`, `φ` concave (not affine).
* `costateEnvelope_discounted_finiteValue`: the value is finite when `F` is bounded above.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeDiscounted

variable {K0 : Set (ℝ × ℝ)} {ρ : ℝ} {F G : ℝ → ℝ → ℝ} {x0 x1 : ℝ} {xh yh μ : ℝ → ℝ}

/-- Time shift of admissible pairs of a discounted autonomous problem with constant
constraints. -/
theorem costateEnvelope_discounted_shift {t0 : ℝ} {x y : ℝ → ℝ}
    (h : CostateEnvelopeAdmissible (fun _ => K0) (discountedF ρ F) (autonomousG G) t0 x0 x1 x y)
    (c : ℝ) :
    CostateEnvelopeAdmissible (fun _ => K0) (discountedF ρ F) (autonomousG G) (t0 - c) x0 x1
        (fun t => x (t + c)) (fun t => y (t + c)) ∧
      infHorizonPayoff (discountedF ρ F) (t0 - c) (fun t => x (t + c)) (fun t => y (t + c)) =
        Real.exp (ρ * c) * infHorizonPayoff (discountedF ρ F) t0 x y := by
  obtain ⟨h1, h2⟩ := discounted_shift h.1 c
  exact ⟨⟨h1, fun t ht => h.2 (t + c) (by linarith)⟩, h2⟩

/-- `V(t, z) = e^{−ρt}V(0, z)` for a discounted autonomous problem with constant constraints. -/
theorem costateEnvelope_discounted_value (t z : ℝ) :
    costateEnvelopeValue (fun _ => K0) (discountedF ρ F) (autonomousG G) x1 t z =
      Real.exp (-ρ * t) *
        costateEnvelopeValue (fun _ => K0) (discountedF ρ F) (autonomousG G) x1 0 z := by
  unfold costateEnvelopeValue
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (Real.exp_pos _).le]
  congr 1
  ext W
  simp only [Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨h1, h2⟩ := costateEnvelope_discounted_shift hxy t
    rw [sub_self] at h1 h2
    refine ⟨_, ⟨_, _, h1, h2⟩, ?_⟩
    rw [← mul_assoc, ← Real.exp_add]
    simp
  · rintro ⟨W', ⟨x, y, hxy, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := costateEnvelope_discounted_shift hxy (-t)
    rw [zero_sub, neg_neg] at h1 h2
    exact ⟨_, _, h1, by rw [h2]; ring_nf⟩

/-- From present to current value: if `V(t, ·)` has derivative `e^{−ρt}μ` at `z`, then
`V(0, ·)` has derivative `μ` there. -/
theorem costateEnvelope_discounted_hasDerivAt {t z m : ℝ}
    (h : HasDerivAt (fun z => costateEnvelopeValue (fun _ => K0) (discountedF ρ F)
      (autonomousG G) x1 t z) (Real.exp (-ρ * t) * m) z) :
    HasDerivAt (fun z => costateEnvelopeValue (fun _ => K0) (discountedF ρ F)
      (autonomousG G) x1 0 z) m z := by
  have he : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by rw [← Real.exp_add]; simp
  have h1 := h.const_mul (Real.exp (ρ * t))
  rw [← mul_assoc, he, one_mul] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only
  rw [costateEnvelope_discounted_value t w, ← mul_assoc, he, one_mul]

/-- From present to current value: if `e^{−ρt}μ` is a supergradient of `V(t, ·)` at `z`, then `μ`
is a supergradient of `V(0, ·)` there. -/
theorem costateEnvelope_discounted_supergradient {t z m : ℝ}
    (h : CostateEnvelopeSupergradient (fun _ => K0) (discountedF ρ F) (autonomousG G) x1 t z
      (Real.exp (-ρ * t) * m)) :
    CostateEnvelopeSupergradient (fun _ => K0) (discountedF ρ F) (autonomousG G) x1 0 z m := by
  intro z' x y hxy
  obtain ⟨h1, h2⟩ := costateEnvelope_discounted_shift hxy (-t)
  rw [zero_sub, neg_neg] at h1 h2
  have := h z' _ _ h1
  rw [h2, costateEnvelope_discounted_value t z, show ρ * -t = -ρ * t by ring] at this
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-ρ * t))
  linarith

/-- A discounted problem with `ρ > 0` and `F` bounded above on the constraint set has a finite
value. -/
theorem costateEnvelope_discounted_finiteValue (hρ : 0 < ρ) {M : ℝ}
    (hM : ∀ z v, (z, v) ∈ K0 → F z v ≤ M) :
    CostateEnvelopeFiniteValue (fun _ => K0) (discountedF ρ F) (autonomousG G) 0 x0 x1 := by
  refine costateEnvelope_finiteValue_of_le (ψ := fun t => Real.exp (-ρ * t) * max M 0)
    (C := max M 0 / ρ) (fun t _ z v hzv => ?_)
    (fun T _ => Continuous.intervalIntegrable (by fun_prop) _ _) fun T hT => ?_
  · exact mul_le_mul_of_nonneg_left ((hM z v hzv).trans (le_max_left _ _)) (Real.exp_pos _).le
  · refine ge_of_tendsto (tvcNecessity_discount_const_tendsto hρ (max M 0)) ?_
    filter_upwards [eventually_ge_atTop T] with S hS
    refine intervalIntegral.integral_mono_interval le_rfl hT hS
      (Eventually.of_forall fun t => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

/-- The present-value costate `λ = e^{−ρt}μ` solves `λ̇ = −(e^{−ρt}F_x + λG_x)` when
`μ̇ = ρμ − (F_x + μG_x)` (7.53). -/
theorem costateEnvelope_present_costate {t Fx Gx : ℝ}
    (h : HasDerivAt μ (ρ * μ t - (Fx + μ t * Gx)) t) :
    HasDerivAt (fun t => Real.exp (-ρ * t) * μ t)
      (-(Real.exp (-ρ * t) * Fx + Real.exp (-ρ * t) * μ t * Gx)) t := by
  refine ((((hasDerivAt_id t).const_mul (-ρ)).exp).mul h).congr_deriv ?_
  simp only [id]
  ring

/-- A rest pair `(m, y₀)` with `G(m, y₀) = 0`, `m ≥ x₁`, is admissible from `(0, m)` for `ρ > 0`. -/
theorem costateEnvelope_rest_admissible (hρ : 0 < ρ) {m y0 : ℝ} (hG : G m y0 = 0) (hm : x1 ≤ m)
    (hK : (m, y0) ∈ K0) :
    CostateEnvelopeAdmissible (fun _ => K0) (discountedF ρ F) (autonomousG G) 0 m x1
      (fun _ => m) (fun _ => y0) := by
  refine ⟨InfHorizonAdmissible.of_continuous rfl continuousOn_const (fun t _ => ?_) ?_ ?_
    (fun δ hδ => Eventually.of_forall fun _ => by linarith)
    ⟨_, tvcNecessity_discount_const_tendsto hρ (F m y0)⟩, fun _ _ => hK⟩
  · simpa only [autonomousG, hG] using hasDerivAt_const t m
  · simp only [discountedF]
    fun_prop
  · simp only [autonomousG]
    fun_prop

/-- **Theorem 7.14 corrected, for the costate of the maximum principle** (Acemoglu, MS
pp. 285–287). `F` is `C¹` and jointly concave, `G(x, y) = ax + by + c` with `b ≠ 0`, `(x̂, ŷ)` is
optimal for the discounted problem with `ŷ` continuous, `μ` satisfies `F_y + μb = 0` (7.52) and
`μ̇ = ρμ − (F_x + μa)` (7.53), and the value is finite. Then for every `t ≥ 0`, `μ(t)` is a
supergradient of `V(0, ·)` at `x̂(t)` and `V_x(0, x̂(t)) = μ(t)`; and
`limsup e^{−ρt}μ(t)(x̂(t) − x(t)) ≤ 0` along every admissible pair. -/
theorem theorem_7_14_envelope {Fx Fy : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hF : variational_C1 (fun _ => F) (fun _ => Fx) (fun _ => Fy))
    (hFc : ConcaveOn ℝ univ (fun q : ℝ × ℝ => F q.1 q.2)) (hb : b ≠ 0)
    (hopt : InfHorizonOptimal (discountedF ρ F) (autonomousG fun z v => a * z + b * v + c) 0
      x0 x1 xh yh) (hy : ContinuousOn yh (Ici 0))
    (hfin : CostateEnvelopeFiniteValue (fun _ => univ) (discountedF ρ F)
      (autonomousG fun z v => a * z + b * v + c) 0 x0 x1)
    (hfoc : ∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * b = 0)
    (hadj : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * a)) t) :
    (∀ t, 0 ≤ t → DiscountedValueSupergradient ρ F (fun z v => a * z + b * v + c) x1 (xh t)
        (μ t)) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun z => infHorizonValue (discountedF ρ F)
        (autonomousG fun z v => a * z + b * v + c) x1 0 z) (μ t) (xh t)) ∧
      ∀ T z x y, InfHorizonAdmissible (discountedF ρ F)
        (autonomousG fun z v => a * z + b * v + c) T z x1 x y →
        ∀ δ > 0, ∀ᶠ t in atTop, Real.exp (-ρ * t) * μ t * (xh t - x t) ≤ δ := by
  have hC1 : variational_C1 (discountedF ρ F) (fun t z v => Real.exp (-ρ * t) * Fx z v)
      (fun t z v => Real.exp (-ρ * t) * Fy z v) := by
    have he : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-ρ * p.1) := by fun_prop
    exact ⟨fun t z v => (hF.1 0 z v).const_mul _, fun t z v => (hF.2.1 0 z v).const_mul _,
      he.mul hF.2.2.1, he.mul hF.2.2.2.1, he.mul hF.2.2.2.2⟩
  have hconc : ∀ t, ConcaveOn ℝ univ (fun q : ℝ × ℝ => discountedF ρ F t q.1 q.2) := fun t => by
    simpa only [discountedF, smul_eq_mul] using hFc.smul (Real.exp_pos (-ρ * t)).le
  obtain ⟨h1, h2, h3⟩ := costateEnvelope_maxPrinciple (f := discountedF ρ F)
    (a := fun _ => a) (b := fun _ => b) (c := fun _ => c) (lam := fun t => Real.exp (-ρ * t) * μ t)
    hC1 hconc continuous_const continuous_const continuous_const (fun _ => hb) hopt hy hfin
    (fun t ht => by linear_combination Real.exp (-ρ * t) * hfoc t ht)
    (fun t ht => costateEnvelope_present_costate (hadj t ht))
  refine ⟨fun t ht => ?_, fun t ht => ?_, h3⟩
  · exact costateEnvelope_supergradient_univ.1 (costateEnvelope_discounted_supergradient
      (costateEnvelope_supergradient_univ.2 (h1 t ht)))
  · have := h2 t ht
    simp only [← costateEnvelope_value_univ] at this ⊢
    exact costateEnvelope_discounted_hasDerivAt this

/-- **The strong transversality condition for the costate of the maximum principle** (corrected
(7.56), MS p. 286): under the hypotheses of `theorem_7_14_envelope`, if `ρ > 0`, `G` has a rest
point `(x₁, y₀)` at the terminal bound, and `μ ≥ 0`, `x̂ ≥ x₁` eventually, then
`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`. There is no supergradient hypothesis, and no hypothesis on scaled
paths. -/
theorem theorem_7_14_envelope_tvc {Fx Fy : ℝ → ℝ → ℝ} {a b c y0 : ℝ}
    (hF : variational_C1 (fun _ => F) (fun _ => Fx) (fun _ => Fy))
    (hFc : ConcaveOn ℝ univ (fun q : ℝ × ℝ => F q.1 q.2)) (hb : b ≠ 0) (hρ : 0 < ρ)
    (hopt : InfHorizonOptimal (discountedF ρ F) (autonomousG fun z v => a * z + b * v + c) 0
      x0 x1 xh yh) (hy : ContinuousOn yh (Ici 0))
    (hfin : CostateEnvelopeFiniteValue (fun _ => univ) (discountedF ρ F)
      (autonomousG fun z v => a * z + b * v + c) 0 x0 x1)
    (hfoc : ∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * b = 0)
    (hadj : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * a)) t)
    (hrest : a * x1 + b * y0 + c = 0) (hμ : ∀ᶠ t in atTop, 0 ≤ μ t)
    (hx : ∀ᶠ t in atTop, x1 ≤ xh t) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  have hadm := costateEnvelope_rest_admissible (K0 := univ) (F := F)
    (G := fun z v => a * z + b * v + c) hρ hrest le_rfl (mem_univ (x1, y0))
  have h := (theorem_7_14_envelope hF hFc hb hopt hy hfin hfoc hadj).2.2 _ _ _ _ hadm.1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [h (δ / 2) (by positivity), hμ, hx] with t h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le h2) (by linarith))]
  linarith

end CostateEnvelopeDiscounted

section CostateEnvelopeGrowth

variable {ρ x0 x1 : ℝ} {u φ kh ch : ℝ → ℝ} {I : Set ℝ}

/-- **The neoclassical growth problem has a concave reduced form**: `F = u(c)`, `G = φ(k) − c`,
constraints `k ∈ I` (open, convex) and `c > 0`, with `φ` concave on `I`, `u` concave and
nondecreasing on `(0, ∞)`. The law of motion is not affine in the state. -/
theorem costateEnvelope_growth_reduced (hIo : IsOpen I) (hφ : ConcaveOn ℝ I φ)
    (hu : ConcaveOn ℝ (Ioi 0) u) (hum : MonotoneOn u (Ioi 0)) :
    CostateEnvelopeReduced (fun _ => I ×ˢ Ioi 0) (discountedF ρ fun _ c => u c)
      (autonomousG fun k c => φ k - c) (fun _ => {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 < φ q.1})
      (fun _ z p => φ z - p) where
  concave := fun t => by
    have hstep : ∀ q ∈ {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 < φ q.1},
        ∀ r ∈ {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 < φ q.1}, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
        α * q.1 + β * r.1 ∈ I ∧ 0 < α * (φ q.1 - q.2) + β * (φ r.1 - r.2) ∧
        α * (φ q.1 - q.2) + β * (φ r.1 - r.2) ≤
          φ (α * q.1 + β * r.1) - (α * q.2 + β * r.2) := by
      intro q hq r hr α β hα hβ hαβ
      have h1 := hφ.2 hq.1 hr.1 hα hβ hαβ
      simp only [smul_eq_mul] at h1
      refine ⟨hφ.1 hq.1 hr.1 hα hβ hαβ, ?_, by linarith⟩
      exact (convex_Ioi (0 : ℝ)) (mem_Ioi.2 (sub_pos.2 hq.2)) (mem_Ioi.2 (sub_pos.2 hr.2))
        hα hβ hαβ
    refine ⟨fun q hq r hr α β hα hβ hαβ => ?_, fun q hq r hr α β hα hβ hαβ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hstep q hq r hr α β hα hβ hαβ
      refine ⟨h1, ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith
    · obtain ⟨h1, h2, h3⟩ := hstep q hq r hr α β hα hβ hαβ
      have h4 := hu.2 (mem_Ioi.2 (sub_pos.2 hq.2)) (mem_Ioi.2 (sub_pos.2 hr.2)) hα hβ hαβ
      have h5 := hum (mem_Ioi.2 h2) (mem_Ioi.2 (h2.trans_le h3)) h3
      simp only [discountedF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h4 ⊢
      have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) (Real.exp_pos (-ρ * t)).le
      linarith
  maps := fun t z v hz => ⟨hz.1, by
    have : 0 < v := hz.2
    simp only [autonomousG]
    linarith⟩
  dominates := fun t z v _ => by simp [discountedF, autonomousG]
  realises := fun t z p _ => by simp [autonomousG]
  control_mem := fun t z p hz => ⟨hz.1, sub_pos.2 hz.2⟩
  open_dom := by
    have hφc : ContinuousOn φ I := hφ.continuousOn hIo
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, z, p⟩ ⟨hz, hp⟩
    have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2 - φ q.2.1) (t, z, p) := by
      refine (continuous_snd.comp continuous_snd).continuousAt.sub ?_
      exact ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ => q.2.1) (g := φ)
        (hφc.continuousAt (hIo.mem_nhds hz)) (continuous_fst.comp continuous_snd).continuousAt
    have h2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (t, z, p), q.2.1 ∈ I :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually (hIo.mem_nhds hz)
    filter_upwards [h2, h1.eventually (gt_mem_nhds (sub_neg.2 hp))] with q h3 h4
    exact ⟨h3, sub_neg.1 h4⟩
  cont := by
    have hφc : ContinuousOn φ I := hφ.continuousOn hIo
    have huc : ContinuousOn u (Ioi 0) := hu.continuousOn isOpen_Ioi
    simp only [discountedF]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine huc.comp ?_ fun q hq => mem_Ioi.2 (sub_pos.2 hq.2)
    exact (hφc.comp (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop) fun q hq => hq.1).sub
      (by fun_prop)

/-- Costate conditions of the growth problem: `μ = u'(ĉ)` (7.52), `μ̇ = ρμ − μφ'(k̂)` (7.53). -/
theorem costateEnvelope_growth_extremal (hIo : IsOpen I) (hφ : ConcaveOn ℝ I φ)
    (hu : ConcaveOn ℝ (Ioi 0) u) (hum : MonotoneOn u (Ioi 0)) {u' φ' μ : ℝ → ℝ}
    (hk : ContinuousOn kh (Ici 0)) (hc : ContinuousOn ch (Ici 0))
    (hkI : ∀ t, 0 ≤ t → kh t ∈ I) (hcp : ∀ t, 0 ≤ t → 0 < ch t)
    (hφd : ∀ k ∈ I, HasDerivAt φ (φ' k) k) (hφ'c : ContinuousOn φ' I)
    (hud : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hμ : ∀ t, 0 ≤ t → μ t = u' (ch t))
    (hadj : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - μ t * φ' (kh t)) t) :
    CostateEnvelopeExtremal (discountedF ρ fun _ c => u c) (autonomousG fun k c => φ k - c)
      (fun _ z p => φ z - p) kh ch (fun t => Real.exp (-ρ * t) * μ t)
      (fun t => -(0 + Real.exp (-ρ * t) * μ t * φ' (kh t))) (Ici 0) := by
  have hφc : ContinuousOn φ I := hφ.continuousOn hIo
  have hR := costateEnvelope_growth_reduced (ρ := ρ) hIo hφ hu hum
  have hμc : ContinuousOn μ (Ici 0) := fun t ht => (hadj t ht).continuousAt.continuousWithinAt
  refine costateEnvelope_extremal_of_foc hR (fx := fun _ => 0)
    (fy := fun t => Real.exp (-ρ * t) * u' (ch t)) (gx := fun t => φ' (kh t)) (gy := fun _ => -1)
    (fun t ht => ⟨hkI t ht, hcp t ht⟩) (fun t ht => ?_) (fun t ht => ?_) (fun _ _ => by norm_num)
    (fun t _ => by simp [autonomousG]) (fun t ht => ?_) ((hφc.comp hk hkI).sub hc)
    continuousOn_const (hφ'c.comp hk hkI) (ContinuousOn.mul (by fun_prop) hμc)
    (fun t ht => by rw [hμ t ht]; ring) (fun t ht => ?_)
  · have h1 := ((hud (ch t) (hcp t ht)).const_mul (Real.exp (-ρ * t))).comp_hasFDerivAt
      (kh t, ch t) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    simpa [discountedF, Function.comp_def] using h1
  · have h1 := ((hφd (kh t) (hkI t ht)).comp_hasFDerivAt
      (kh t, ch t) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine HasFDerivAt.congr_fderiv h1 ?_
    ext <;> simp
  · have h1 : ContinuousAt (fun q : ℝ × ℝ => φ q.1)
        (kh t, autonomousG (fun k c => φ k - c) t (kh t) (ch t)) :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => q.1) (g := φ)
        (hφc.continuousAt (hIo.mem_nhds (hkI t ht))) continuousAt_fst
    exact h1.sub continuousAt_snd
  · have := hadj t (interior_subset ht)
    have h1 := costateEnvelope_present_costate (Fx := 0) (Gx := φ' (kh t))
      (this.congr_deriv (by ring))
    rwa [mul_zero] at h1

/-- **Envelope theorem and transversality condition for the growth problem** (§7.7, MS p. 291;
Ramsey–Cass–Koopmans): `max ∫e^{−ρt}u(c)`, `k̇ = φ(k) − c`, `k ∈ I`, `c > 0`, `lim k ≥ x₁`. Along
an optimal pair with `ĉ` continuous and a costate `μ = u'(ĉ)`, `μ̇ = ρμ − μφ'(k̂)`, with a finite
value: `V'(k̂(t)) = u'(ĉ(t))` for every `t ≥ 0`, and `limsup e^{−ρt}μ(k̂ − k) ≤ 0` along every
admissible path. -/
theorem costateEnvelope_growth (hIo : IsOpen I) (hφ : ConcaveOn ℝ I φ)
    (hu : ConcaveOn ℝ (Ioi 0) u) (hum : MonotoneOn u (Ioi 0)) {u' φ' μ : ℝ → ℝ}
    (hopt : CostateEnvelopeOptimal (fun _ => I ×ˢ Ioi 0) (discountedF ρ fun _ c => u c)
      (autonomousG fun k c => φ k - c) 0 x0 x1 kh ch)
    (hc : ContinuousOn ch (Ici 0))
    (hfin : CostateEnvelopeFiniteValue (fun _ => I ×ˢ Ioi 0) (discountedF ρ fun _ c => u c)
      (autonomousG fun k c => φ k - c) 0 x0 x1)
    (hφd : ∀ k ∈ I, HasDerivAt φ (φ' k) k) (hφ'c : ContinuousOn φ' I)
    (hud : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hμ : ∀ t, 0 ≤ t → μ t = u' (ch t))
    (hadj : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - μ t * φ' (kh t)) t) :
    (∀ t, 0 ≤ t → HasDerivAt (fun z => costateEnvelopeValue (fun _ => I ×ˢ Ioi 0)
        (discountedF ρ fun _ c => u c) (autonomousG fun k c => φ k - c) x1 0 z)
        (u' (ch t)) (kh t)) ∧
      ∀ T z k c, CostateEnvelopeAdmissible (fun _ => I ×ˢ Ioi 0) (discountedF ρ fun _ c => u c)
        (autonomousG fun k c => φ k - c) T z x1 k c →
        ∀ δ > 0, ∀ᶠ t in atTop, Real.exp (-ρ * t) * μ t * (kh t - k t) ≤ δ := by
  have hR := costateEnvelope_growth_reduced (ρ := ρ) hIo hφ hu hum
  have hE := costateEnvelope_growth_extremal (ρ := ρ) hIo hφ hu hum hopt.1.1.cont hc
    (fun t ht => (hopt.1.2 t ht).1) (fun t ht => (hopt.1.2 t ht).2) hφd hφ'c hud hμ hadj
  refine ⟨fun t ht => ?_, fun T z k c hkc => costateEnvelope_tvc hR hE hopt hfin hkc⟩
  have := costateEnvelope_hasDerivAt hR hE hopt hfin ht
  rw [hμ t ht] at this
  exact costateEnvelope_discounted_hasDerivAt this

/-- **`e^{−ρt}μ(t)(k̂(t) − x₁) → 0` for the growth problem**, with `μ = u'(ĉ)`: enough that some
rest point `m ∈ I`, `m ≥ x₁`, with positive consumption `φ(m) > 0` eventually lies a fixed
fraction `θ` closer to `x₁` than `k̂` (for example `k̂` bounded away from `x₁ = 0` and `φ > 0` near
`0`). -/
theorem costateEnvelope_growth_tvc (hIo : IsOpen I) (hφ : ConcaveOn ℝ I φ)
    (hu : ConcaveOn ℝ (Ioi 0) u) (hum : MonotoneOn u (Ioi 0)) {u' φ' μ : ℝ → ℝ} (hρ : 0 < ρ)
    (hopt : CostateEnvelopeOptimal (fun _ => I ×ˢ Ioi 0) (discountedF ρ fun _ c => u c)
      (autonomousG fun k c => φ k - c) 0 x0 x1 kh ch)
    (hc : ContinuousOn ch (Ici 0))
    (hfin : CostateEnvelopeFiniteValue (fun _ => I ×ˢ Ioi 0) (discountedF ρ fun _ c => u c)
      (autonomousG fun k c => φ k - c) 0 x0 x1)
    (hφd : ∀ k ∈ I, HasDerivAt φ (φ' k) k) (hφ'c : ContinuousOn φ' I)
    (hud : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hμ : ∀ t, 0 ≤ t → μ t = u' (ch t))
    (hadj : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - μ t * φ' (kh t)) t) {m θ : ℝ} (hθ : 0 < θ)
    (hmI : m ∈ I) (hm1 : x1 ≤ m) (hφm : 0 < φ m)
    (hgap : ∀ᶠ t in atTop, m - x1 ≤ (1 - θ) * (kh t - x1)) (hk1 : ∀ᶠ t in atTop, x1 ≤ kh t) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (kh t - x1)) atTop (𝓝 0) := by
  have hR := costateEnvelope_growth_reduced (ρ := ρ) hIo hφ hu hum
  have hE := costateEnvelope_growth_extremal (ρ := ρ) hIo hφ hu hum hopt.1.1.cont hc
    (fun t ht => (hopt.1.2 t ht).1) (fun t ht => (hopt.1.2 t ht).2) hφd hφ'c hud hμ hadj
  refine costateEnvelope_tvc_tendsto hR hE hopt hfin hθ (costateEnvelope_rest_admissible
    (K0 := I ×ˢ Ioi 0) (F := fun _ c => u c) (G := fun k c => φ k - c) hρ (m := m) (y0 := φ m)
    (sub_self _) hm1 ⟨hmI, hφm⟩) hgap ?_ hk1
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hcp : 0 < ch t := (hopt.1.2 t ht).2
  refine mul_nonneg (Real.exp_pos _).le ?_
  rw [hμ t ht, ← (hud _ hcp).hasDerivWithinAt.derivWithin
    (isOpen_Ioi.uniqueDiffWithinAt (mem_Ioi.2 hcp))]
  exact hum.derivWithin_nonneg

end CostateEnvelopeGrowth

end Acemoglu.OptimalControl
