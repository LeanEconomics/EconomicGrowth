/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelopeDiscounted
import AcemogluOptimalControl.QTheory

/-! # The q-theory of investment: `V'(k) = q` (7.67)

Acemoglu, *Introduction to Modern Economic Growth*, §7.8, MS pp. 292–297. The firm's problem is set
up as an optimisation: `max ∫e^{−rt}[f(k) − i − φ(i)]dt`, `k̇ = i − δk`, `k > 0` (`qTheoryPayoff`,
`qTheoryLaw`, `qTheoryDomain`, `qTheoryValue`).

* `equation_7_67`: along an optimal path satisfying (7.61)–(7.64), with a finite value,
  `V'(k(t)) = q(t) = 1 + φ'(i(t))`.
* `equation_7_67_convergent`: a convergent solution of (7.61), (7.64) with `q ≥ 0` eventually is
  optimal, the value is finite, and `V'(k(t)) = q(t)`; optimality is proved, not assumed.
* `equation_7_67_instance`: an explicit path that is not at rest.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeQTheory

/-- The firm's payoff `f(k) − i − φ(i)` in (7.61), MS p. 292. -/
def qTheoryPayoff (f φ : ℝ → ℝ) : ℝ → ℝ → ℝ := fun k i => f k - i - φ i

/-- Capital accumulation `k̇ = i − δk` in (7.61), MS p. 292. -/
def qTheoryLaw (δ : ℝ) : ℝ → ℝ → ℝ := fun k i => i - δ * k

/-- The constraint `k > 0` of the firm's problem (`i` is unrestricted). -/
def qTheoryDomain : ℝ → Set (ℝ × ℝ) := fun _ => Ioi 0 ×ˢ univ

/-- The firm's value function `V(k)` of §7.8, MS p. 297: the supremum of `∫_0^∞ e^{−rt}[f(k) − i −
φ(i)]dt` over the paths from `k(0) = k` with `k̇ = i − δk`, `k > 0`. -/
noncomputable def qTheoryValue (r δ : ℝ) (f φ : ℝ → ℝ) (k0 : ℝ) : ℝ :=
  costateEnvelopeValue qTheoryDomain (discountedF r (qTheoryPayoff f φ))
    (autonomousG (qTheoryLaw δ)) 0 0 k0

variable {r δ : ℝ} {f f' f'' φ φ' φ'' k i : ℝ → ℝ}

/-- Changing the pair off the time interval does not affect the costate conditions. -/
theorem CostateEnvelopeExtremal.congr {F G ω : ℝ → ℝ → ℝ → ℝ} {xh yh x y lam lam' : ℝ → ℝ}
    {I : Set ℝ} (h : CostateEnvelopeExtremal F G ω xh yh lam lam' I)
    (hx : ∀ t ∈ I, x t = xh t) (hy : ∀ t ∈ I, y t = yh t) :
    CostateEnvelopeExtremal F G ω x y lam lam' I :=
  ⟨h.contv.congr fun t ht => by simp only [hx t ht, hy t ht], h.cont, h.cont', h.deriv,
    fun t ht => by rw [hx t ht, hy t ht]; exact h.fderiv t ht⟩

/-- The firm's problem has a concave reduced form: `f'' < 0` on `(0, ∞)`, `φ'' > 0`. -/
theorem qTheory_reduced (P : QTheoryPath r δ f' f'' φ' φ'' k i)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x) :
    CostateEnvelopeReduced qTheoryDomain (discountedF r (qTheoryPayoff f φ))
      (fun _ z v => -δ * z + 1 * v + 0) qTheoryDomain (fun _ z p => (p - -δ * z - 0) / 1) := by
  have hfc : ConcaveOn ℝ (Ioi 0) f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ioi 0)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [interior_Ioi]; exact fun x hx => (hf x hx).hasDerivWithinAt
    · rw [interior_Ioi]; exact fun x hx => (P.hf' x hx).hasDerivWithinAt
    · rw [interior_Ioi]; exact fun x hx => (P.hf'' x hx).le
  have hφc : ConvexOn ℝ univ φ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := φ') (f'' := φ'') convex_univ
      (fun x _ => (hφ x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ x).hasDerivWithinAt) (fun x _ => (P.hφ' x).hasDerivWithinAt)
      (fun x _ => (P.hφ'' x).le)
  have hfcont : ContinuousOn f (Ioi 0) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hφcont : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  refine costateEnvelope_affine_reduced (a := fun _ => -δ) (b := fun _ => 1) (c := fun _ => 0)
    isOpen_Ioi (fun t => ?_) ?_ continuous_const continuous_const continuous_const
    fun _ => one_ne_zero
  · refine ⟨(convex_Ioi 0).prod convex_univ, fun p hp q hq α β hα hβ hαβ => ?_⟩
    have h1 := hfc.2 hp.1 hq.1 hα hβ hαβ
    have h2 := hφc.2 (mem_univ p.2) (mem_univ q.2) hα hβ hαβ
    simp only [discountedF, qTheoryPayoff, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] at h1 h2 ⊢
    have h3 : α * (f p.1 - p.2 - φ p.2) + β * (f q.1 - q.2 - φ q.2) ≤
        f (α * p.1 + β * q.1) - (α * p.2 + β * q.2) - φ (α * p.2 + β * q.2) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-r * t)).le
    linarith
  · simp only [discountedF, qTheoryPayoff]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ((hfcont.comp (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop) fun q hq => hq).sub
      (by fun_prop)).sub ?_
    exact (hφcont.comp (continuous_snd.comp continuous_snd)).continuousOn

/-- Along a path of the q-theory dynamics (7.61), (7.64), the present-value shadow price
`λ = e^{−rt}q`, `q = 1 + φ'(i)` (7.62), satisfies the costate conditions. -/
theorem qTheory_extremal (P : QTheoryPath r δ f' f'' φ' φ'' k i)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x) :
    CostateEnvelopeExtremal (discountedF r (qTheoryPayoff f φ)) (fun _ z v => -δ * z + 1 * v + 0)
      (fun _ z p => (p - -δ * z - 0) / 1) k i (fun t => Real.exp (-r * t) * (1 + φ' (i t)))
      (fun t => -(Real.exp (-r * t) * f' (k t) + Real.exp (-r * t) * (1 + φ' (i t)) * -δ))
      (Ici 0) := by
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (P.hk t ht).continuousAt.continuousWithinAt
  have hic : ContinuousOn i (Ici 0) := fun t ht => (P.hi t ht).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Ioi 0) := fun x hx => (P.hf' x hx).continuousAt.continuousWithinAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.2 fun x => (P.hφ' x).continuousAt
  have hec : Continuous fun t : ℝ => Real.exp (-r * t) := by fun_prop
  refine costateEnvelope_affine_extremal (a := fun _ => -δ) (b := fun _ => 1) (c := fun _ => 0)
    (I := Ioi 0) (fx := fun t => Real.exp (-r * t) * f' (k t))
    (fy := fun t => Real.exp (-r * t) * (-1 - φ' (i t))) (qTheory_reduced P hf hφ)
    continuous_const continuous_const continuous_const (fun _ => one_ne_zero) hkc hic
    (fun t ht => P.hkpos t ht) (fun t ht => ?_)
    (hec.continuousOn.mul (hf'c.comp hkc fun t ht => P.hkpos t ht))
    (hec.continuousOn.mul (continuousOn_const.add (hφ'c.comp_continuousOn hic)))
    (fun t _ => by ring) (fun t ht => ?_)
  · have h1 := (hf (k t) (P.hkpos t ht)).comp_hasFDerivAt (k t, i t)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 := (hφ (i t)).comp_hasFDerivAt (k t, i t)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h3 := ((h1.sub (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub h2).const_mul
      (Real.exp (-r * t))
    refine HasFDerivAt.congr_fderiv h3 ?_
    ext <;> simp
  · have ht0 : 0 ≤ t := interior_subset ht
    have h1 := ((P.hφ' (i t)).comp t (P.hi t ht0)).const_add 1
    refine costateEnvelope_present_costate (μ := fun t => 1 + φ' (i t)) (h1.congr_deriv ?_)
    have := (P.hφ'' (i t)).ne'
    field_simp
    ring

/-- The law of motion of the firm in affine form. -/
theorem qTheory_law_eq (δ : ℝ) :
    autonomousG (qTheoryLaw δ) = fun _ z v => -δ * z + 1 * v + 0 := by
  funext t z v
  simp only [autonomousG, qTheoryLaw]
  ring

/-- **Acemoglu, (7.67), MS p. 297: `V'(k(t)) = q(t)`.** For the firm's problem of §7.8 (`f'' < 0`,
`φ'' > 0`, `k > 0`), along an optimal path satisfying the necessary conditions (7.61)–(7.64), with
a finite value, the firm's value function is differentiable at `k(t)` and its derivative is
`q(t) = 1 + φ'(i(t))` (7.62), for every `t ≥ 0`. -/
theorem equation_7_67 (P : QTheoryPath r δ f' f'' φ' φ'' k i)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hopt : CostateEnvelopeOptimal qTheoryDomain (discountedF r (qTheoryPayoff f φ))
      (autonomousG (qTheoryLaw δ)) 0 (k 0) 0 k i)
    (hfin : CostateEnvelopeFiniteValue qTheoryDomain (discountedF r (qTheoryPayoff f φ))
      (autonomousG (qTheoryLaw δ)) 0 (k 0) 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (qTheoryValue r δ f φ) (1 + φ' (i t)) (k t) := by
  have hopt' := hopt
  rw [qTheory_law_eq] at hopt' hfin
  have h := costateEnvelope_hasDerivAt (qTheory_reduced P hf hφ) (qTheory_extremal P hf hφ)
    hopt' hfin ht
  rw [← qTheory_law_eq] at h
  exact costateEnvelope_discounted_hasDerivAt h

/-- **The firm's problem of §7.8 solved, and (7.67) with no optimality or finiteness
hypothesis** (MS pp. 292–297). Let `(k, i)` solve (7.61), (7.64) and converge, `k → k*`, `i → i*`,
with `q = 1 + φ'(i) ≥ 0` eventually and `r > 0`. Then (after an irrelevant change at dates `t < 0`)
`(k, i)` is optimal among all paths with `k > 0`, the value is finite, and `V'(k(t)) = q(t)` for
every `t ≥ 0`. -/
theorem equation_7_67_convergent (P : QTheoryPath r δ f' f'' φ' φ'' k i)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hr : 0 < r)
    {ks is : ℝ} (hks : 0 < ks) (hklim : Tendsto k atTop (𝓝 ks)) (hilim : Tendsto i atTop (𝓝 is))
    (hq : ∀ᶠ t in atTop, 0 ≤ 1 + φ' (i t)) :
    (∃ k' i' : ℝ → ℝ, (∀ t, 0 ≤ t → k' t = k t ∧ i' t = i t) ∧
      CostateEnvelopeOptimal qTheoryDomain (discountedF r (qTheoryPayoff f φ))
        (autonomousG (qTheoryLaw δ)) 0 (k 0) 0 k' i') ∧
      CostateEnvelopeFiniteValue qTheoryDomain (discountedF r (qTheoryPayoff f φ))
        (autonomousG (qTheoryLaw δ)) 0 (k 0) 0 ∧
      ∀ t, 0 ≤ t → HasDerivAt (qTheoryValue r δ f φ) (1 + φ' (i t)) (k t) := by
  have hR := qTheory_reduced P hf hφ
  set k' : ℝ → ℝ := fun t => k (max t 0) with hk'
  set i' : ℝ → ℝ := fun t => i (max t 0) with hi'
  have hke : ∀ t, 0 ≤ t → k' t = k t := fun t ht => by simp only [hk', max_eq_left ht]
  have hie : ∀ t, 0 ≤ t → i' t = i t := fun t ht => by simp only [hi', max_eq_left ht]
  have hE := (qTheory_extremal P hf hφ).congr (x := k') (y := i') hke hie
  have hkc : Continuous k' := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := k) (f := fun t => max t 0)
      (P.hk _ (le_max_right _ _)).continuousAt (by fun_prop)
  have hic : Continuous i' := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := i) (f := fun t => max t 0)
      (P.hi _ (le_max_right _ _)).continuousAt (by fun_prop)
  have hkpos : ∀ t, 0 < k' t := fun t => P.hkpos _ (le_max_right _ _)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.2 fun x => (P.hφ' x).continuousAt
  have hfk : Continuous fun t => f (k' t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := f) (f := k') (hf _ (hkpos t)).continuousAt hkc.continuousAt
  have hflow : Continuous fun t => discountedF r (qTheoryPayoff f φ) t (k' t) (i' t) := by
    simp only [discountedF, qTheoryPayoff]
    exact Continuous.mul (by fun_prop) ((hfk.sub hic).sub (hφc.comp hic))
  have hklim' : Tendsto k' atTop (𝓝 ks) := hklim.congr' (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hke t ht).symm)
  have hilim' : Tendsto i' atTop (𝓝 is) := hilim.congr' (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hie t ht).symm)
  have hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF r (qTheoryPayoff f φ) t (k' t) (i' t)) atTop (𝓝 W) := by
    have hlim : Tendsto (fun t => qTheoryPayoff f φ (k' t) (i' t)) atTop
        (𝓝 (f ks - is - φ is)) :=
      (((hf ks hks).continuousAt.tendsto.comp hklim').sub hilim').sub
        ((hφc.tendsto is).comp hilim')
    have hO : (fun t => discountedF r (qTheoryPayoff f φ) t (k' t) (i' t)) =O[atTop]
        fun t => Real.exp (-r * t) := by
      have := (Asymptotics.isBigO_refl (fun t : ℝ => Real.exp (-r * t)) atTop).mul
        (hlim.isBigO_one ℝ)
      simpa only [discountedF, mul_one] using this
    exact ⟨_, intervalIntegral_tendsto_integral_Ioi 0
      (integrable_of_isBigO_exp_neg hr hflow.continuousOn hO) tendsto_id⟩
  have hadm : CostateEnvelopeAdmissible qTheoryDomain (discountedF r (qTheoryPayoff f φ))
      (fun _ z v => -δ * z + 1 * v + 0) 0 (k 0) 0 k' i' := by
    refine ⟨InfHorizonAdmissible.of_continuous (hke 0 le_rfl) hkc.continuousOn (fun t ht => ?_)
      hflow (by fun_prop) (fun ε hε => Eventually.of_forall fun t => by linarith [hkpos t]) hconv,
      fun t _ => ⟨hkpos t, mem_univ _⟩⟩
    have h1 := P.hk t ht.le
    rw [hke t ht.le, hie t ht.le]
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [lt_mem_nhds ht] with s hs
    exact hke s hs.le
  have hbest : ∀ t, 0 ≤ t → discountedF r (qTheoryPayoff f φ) t (k' t)
      (((-δ * k' t + 1 * i' t + 0) - -δ * k' t - 0) / 1) =
        discountedF r (qTheoryPayoff f φ) t (k' t) (i' t) := fun t _ => by
    congr 1
    ring
  have hexp : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hlam : Tendsto (fun t => Real.exp (-r * t) * (1 + φ' (i t)) * k' t) atTop (𝓝 0) := by
    have := (hexp.mul (((hφ'c.tendsto is).comp hilim).const_add 1)).mul hklim'
    simpa using this
  have hbound : ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < x t) → ∀ ε > 0, ∀ᶠ t in atTop,
      Real.exp (-r * t) * (1 + φ' (i t)) * (k' t - x t) ≤ ε := by
    intro x hx ε hε
    filter_upwards [hlam.eventually (gt_mem_nhds hε), hq, eventually_ge_atTop 0] with t h1 h2 h3
    have := mul_nonneg (mul_nonneg (Real.exp_pos (-r * t)).le h2) (hx t h3).le
    linarith
  have hfin := costateEnvelope_finiteValue hR hE hadm hbest fun x y _ hfl =>
    ⟨1, (hbound x (fun t ht => (hfl.mem t ht).1) 1 one_pos).frequently⟩
  have hopt := costateEnvelope_sufficient hR hE hadm hbest fun x y hxy ε hε =>
    (hbound x (fun t ht => (hxy.2 t ht).1) ε hε).frequently
  refine ⟨⟨k', i', fun t ht => ⟨hke t ht, hie t ht⟩, ?_⟩, ?_, fun t ht => ?_⟩
  · rw [qTheory_law_eq]; exact hopt
  · rw [qTheory_law_eq]; exact hfin
  · have h := costateEnvelope_hasDerivAt hR hE hopt hfin ht
    rw [← qTheory_law_eq, hke t ht] at h
    exact costateEnvelope_discounted_hasDerivAt h

/-- Instance of `equation_7_67_convergent` with a path that is not at rest: `f(k) = 6k − k²`,
`φ(i) = i²/2`, `r = δ = 1`, and the convergent path of `exercise_7_24_4_instance` from
`k(0) < k* = 1`. Along it `V'(k(t)) = 1 + i(t)`. -/
theorem equation_7_67_instance :
    ∃ k i : ℝ → ℝ, QTheoryPath 1 1 (fun x => 6 - 2 * x) (fun _ => -2) id (fun _ => 1) k i ∧
      k 0 < 1 ∧ Tendsto k atTop (𝓝 1) ∧
      ∀ t, 0 ≤ t → HasDerivAt
        (qTheoryValue 1 1 (fun x => 6 * x - x ^ 2) (fun x => x ^ 2 / 2)) (1 + i t) (k t) := by
  obtain ⟨k, i, P, -, hk, hi, hk0⟩ := exercise_7_24_4_instance
  refine ⟨k, i, P, hk0, hk, (equation_7_67_convergent P (fun x _ => ?_) (fun x => ?_) one_pos
    one_pos hk hi ?_).2.2⟩
  · refine (((hasDerivAt_id x).const_mul 6).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
    norm_num
  · refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
    simp
  · filter_upwards [hi.eventually (lt_mem_nhds (show (0 : ℝ) < 1 * 1 by norm_num))] with t ht
    simp only [id]
    linarith

end CostateEnvelopeQTheory

end Acemoglu.OptimalControl
