/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelopeTheorem
import AcemogluOptimalControl.HalkinMaxPrinciple

/-! # Costate envelope from the maximum principle's conditions

* `costateEnvelope_reduced_hasFDerivAt`, `costateEnvelope_extremal_of_foc`: `f_y + λg_y = 0` (7.34),
  `λ̇ = −(f_x + λg_x)` (7.35) and `g_y ≠ 0` give the reduced costate conditions.
* `costateEnvelope_affine_reduced`, `costateEnvelope_affine_extremal`: `f` jointly concave,
  `g = a(t)x + b(t)y + c(t)`, `b ≠ 0`.
* `costateEnvelope_maxPrinciple`: for the unconstrained problem of `InfiniteHorizon`, a costate
  satisfying (7.34)–(7.35) along an optimal pair is `V_x`, a supergradient, and satisfies the
  transversality condition.
* `theorem_7_9_envelope`: such a costate exists (from `theorem_7_9_general`; the problem is normal).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeFOC

variable {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
  {ω : ℝ → ℝ → ℝ → ℝ} {xh yh lam : ℝ → ℝ}

/-- Envelope step for the static problem: if `f(t, ·)`, `g(t, ·)` are differentiable at `(x, y)`
with partials `f_x, f_y, g_x, g_y`, `g_y ≠ 0`, `f_y + λg_y = 0`, and `ω` is a continuous local
inverse of `g(t, z, ·)`, then the reduced payoff `(z, p) ↦ f(t, z, ω(t, z, p))` has partials
`(f_x + λg_x, −λ)` at `(x, g(t, x, y))`. -/
theorem costateEnvelope_reduced_hasFDerivAt {F G : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {x y fx fy gx gy l : ℝ}
    (hf : HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hg : HasFDerivAt (fun q : ℝ × ℝ => G q.1 q.2)
      (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gy • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hgy : gy ≠ 0) (hfoc : fy + l * gy = 0) (hw : w x (G x y) = y)
    (hwc : ContinuousAt (fun q : ℝ × ℝ => w q.1 q.2) (x, G x y))
    (hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, G x y), G q.1 (w q.1 q.2) = q.2) :
    HasFDerivAt (fun q : ℝ × ℝ => F q.1 (w q.1 q.2))
      ((fx + l * gx) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-l) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, G x y) := by
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gy • ContinuousLinearMap.snd ℝ ℝ ℝ) with hA
  set B : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-(gx / gy)) • ContinuousLinearMap.fst ℝ ℝ ℝ + gy⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hB
  have hBA : Function.LeftInverse B A := fun q => by
    ext <;> simp [hA, hB]
    field_simp
    ring
  have hAB : Function.RightInverse B A := fun q => by
    ext <;> simp [hA, hB]
    field_simp
    ring
  have hΦ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, G q.1 q.2))
      ((ContinuousLinearEquiv.equivOfInverse A B hBA hAB : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) ((fun q : ℝ × ℝ => (q.1, w q.1 q.2)) (x, G x y)) := by
    simp only [hw]
    exact hasFDerivAt_fst.prodMk hg
  have hΨ := HasFDerivAt.of_local_left_inverse (f := fun q : ℝ × ℝ => (q.1, G q.1 q.2))
    (g := fun q : ℝ × ℝ => (q.1, w q.1 q.2)) (a := (x, G x y))
    (continuousAt_fst.prodMk hwc) hΦ (by
      filter_upwards [hinv] with q hq
      exact Prod.ext rfl hq)
  have hf' : HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun q : ℝ × ℝ => (q.1, w q.1 q.2)) (x, G x y)) := by
    simpa only [hw] using hf
  refine (hf'.comp (x, G x y) hΨ).congr_fderiv ?_
  have hfy : fy = -(l * gy) := by linarith
  have hBs : (((ContinuousLinearEquiv.equivOfInverse A B hBA hAB).symm :
      (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) = B := rfl
  rw [hBs, hfy]
  ext
  · simp [hB]
    field_simp
  · simp [hB]
    field_simp

/-- **The maximum principle's costate conditions give the reduced costate conditions.** Along
`(x̂, ŷ)`, with `f(t, ·)`, `g(t, ·)` differentiable there, `g_y ≠ 0`, `f_y + λg_y = 0` (7.34) and
`λ̇ = −(f_x + λg_x)` (7.35), and `ω(t, ·)` continuous with `ω(t, x̂, ẋ) = ŷ`. -/
theorem costateEnvelope_extremal_of_foc (hR : CostateEnvelopeReduced K f g D ω) {I : Set ℝ}
    {fx fy gx gy : ℝ → ℝ} (hK : ∀ t ∈ I, (xh t, yh t) ∈ K t)
    (hf : ∀ t ∈ I, HasFDerivAt (fun q : ℝ × ℝ => f t q.1 q.2)
      (fx t • ContinuousLinearMap.fst ℝ ℝ ℝ + fy t • ContinuousLinearMap.snd ℝ ℝ ℝ) (xh t, yh t))
    (hg : ∀ t ∈ I, HasFDerivAt (fun q : ℝ × ℝ => g t q.1 q.2)
      (gx t • ContinuousLinearMap.fst ℝ ℝ ℝ + gy t • ContinuousLinearMap.snd ℝ ℝ ℝ) (xh t, yh t))
    (hgy : ∀ t ∈ I, gy t ≠ 0) (hω : ∀ t ∈ I, ω t (xh t) (g t (xh t) (yh t)) = yh t)
    (hωc : ∀ t ∈ I, ContinuousAt (fun q : ℝ × ℝ => ω t q.1 q.2) (xh t, g t (xh t) (yh t)))
    (hgc : ContinuousOn (fun t => g t (xh t) (yh t)) I)
    (hfxc : ContinuousOn fx I) (hgxc : ContinuousOn gx I) (hlc : ContinuousOn lam I)
    (hfoc : ∀ t ∈ I, fy t + lam t * gy t = 0)
    (hadj : ∀ t ∈ interior I, HasDerivAt lam (-(fx t + lam t * gx t)) t) :
    CostateEnvelopeExtremal f g ω xh yh lam (fun t => -(fx t + lam t * gx t)) I := by
  refine ⟨hgc, hlc, (hfxc.add (hlc.mul hgxc)).neg, hadj, fun t ht => ?_⟩
  have hD : {q : ℝ × ℝ | q ∈ D t} ∈ 𝓝 (xh t, g t (xh t) (yh t)) := by
    refine IsOpen.mem_nhds ?_ (hR.maps t _ _ (hK t ht))
    exact hR.open_dom.preimage (Continuous.prodMk_right t)
  have := costateEnvelope_reduced_hasFDerivAt (F := f t) (G := g t) (w := ω t) (hf t ht)
    (hg t ht) (hgy t ht) (hfoc t ht) (hω t ht) (hωc t ht) (by
      filter_upwards [hD] with q hq
      exact hR.realises t q.1 q.2 hq)
  simpa only [neg_neg] using this

end CostateEnvelopeFOC

section CostateEnvelopeAffine

/-- **Affine technology.** If `f(t, ·, ·)` is concave on `I × ℝ` (`I` an open convex set of
states), `f` is jointly continuous there and `g = a(t)x + b(t)y + c(t)` with `a, b, c` continuous
and `b ≠ 0`, the problem with constraint `x ∈ I` has a concave reduced form. -/
theorem costateEnvelope_affine_reduced {f : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hfc : ∀ t, ConcaveOn ℝ (I ×ˢ univ) (fun q : ℝ × ℝ => f t q.1 q.2))
    (hf : ContinuousOn (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) {q | q.2.1 ∈ I})
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hb0 : ∀ t, b t ≠ 0) :
    CostateEnvelopeReduced (fun _ => I ×ˢ univ) f (fun t z v => a t * z + b t * v + c t)
      (fun _ => I ×ˢ univ) (fun t z p => (p - a t * z - c t) / b t) where
  concave := fun t => by
    refine ⟨(hfc t).1, fun q hq r hr α β hα hβ hαβ => ?_⟩
    have := (hfc t).2 (x := (q.1, (q.2 - a t * q.1 - c t) / b t))
      (y := (r.1, (r.2 - a t * r.1 - c t) / b t)) ⟨hq.1, mem_univ _⟩ ⟨hr.1, mem_univ _⟩ hα hβ hαβ
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] at this ⊢
    convert this using 2
    have := hb0 t
    field_simp
    linear_combination (c t) * hαβ
  maps := fun t z v hz => ⟨hz.1, mem_univ _⟩
  dominates := fun t z v _ => le_of_eq (by
    congr 1
    have := hb0 t
    field_simp
    ring)
  realises := fun t z p _ => by
    have := hb0 t
    field_simp
    ring
  control_mem := fun t z p hz => ⟨hz.1, mem_univ _⟩
  open_dom := by
    simp only [mem_prod, mem_univ, and_true]
    exact hIo.preimage (continuous_fst.comp continuous_snd)
  cont := by
    refine hf.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, (q.2.2 - a q.1 * q.2.1 - c q.1) / b q.1))
      (Continuous.continuousOn ?_) fun q hq => hq.1
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (Continuous.div (by fun_prop) (by fun_prop) fun q => hb0 q.1))

/-- Costate conditions for affine technology from the maximum principle: `f_y + λb = 0` and
`λ̇ = −(f_x + λa)`. -/
theorem costateEnvelope_affine_extremal {f : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ → ℝ} {I J : Set ℝ}
    {xh yh lam fx fy : ℝ → ℝ}
    (hR : CostateEnvelopeReduced (fun _ => I ×ˢ univ) f (fun t z v => a t * z + b t * v + c t)
      (fun _ => I ×ˢ univ) (fun t z p => (p - a t * z - c t) / b t))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hb0 : ∀ t, b t ≠ 0)
    (hx : ContinuousOn xh J) (hy : ContinuousOn yh J) (hI : ∀ t ∈ J, xh t ∈ I)
    (hf : ∀ t ∈ J, HasFDerivAt (fun q : ℝ × ℝ => f t q.1 q.2)
      (fx t • ContinuousLinearMap.fst ℝ ℝ ℝ + fy t • ContinuousLinearMap.snd ℝ ℝ ℝ) (xh t, yh t))
    (hfx : ContinuousOn fx J) (hlc : ContinuousOn lam J)
    (hfoc : ∀ t ∈ J, fy t + lam t * b t = 0)
    (hadj : ∀ t ∈ interior J, HasDerivAt lam (-(fx t + lam t * a t)) t) :
    CostateEnvelopeExtremal f (fun t z v => a t * z + b t * v + c t)
      (fun t z p => (p - a t * z - c t) / b t) xh yh lam (fun t => -(fx t + lam t * a t)) J := by
  refine costateEnvelope_extremal_of_foc hR (gy := b) (fun t ht => ⟨hI t ht, mem_univ _⟩) hf
    (fun t _ => ?_) (fun t _ => hb0 t) (fun t _ => ?_) (fun t _ => ?_) ?_ hfx ha.continuousOn hlc
    hfoc hadj
  · exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := (xh t, yh t))).const_mul (a t)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (xh t, yh t))).const_mul (b t))).add_const (c t)
  · have := hb0 t
    field_simp
    ring
  · exact Continuous.continuousAt (by fun_prop)
  · exact ((ha.continuousOn.mul hx).add (hb.continuousOn.mul hy)).add hc.continuousOn

end CostateEnvelopeAffine

section CostateEnvelopeUnconstrained

variable {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}

/-- With no constraints, admissibility is `InfHorizonAdmissible`. -/
theorem costateEnvelope_admissible_univ :
    CostateEnvelopeAdmissible (fun _ => univ) f g t0 x0 x1 x y ↔
      InfHorizonAdmissible f g t0 x0 x1 x y :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => mem_univ _⟩⟩

/-- With no constraints, optimality is `InfHorizonOptimal`. -/
theorem costateEnvelope_optimal_univ :
    CostateEnvelopeOptimal (fun _ => univ) f g t0 x0 x1 x y ↔
      InfHorizonOptimal f g t0 x0 x1 x y := by
  simp only [CostateEnvelopeOptimal, InfHorizonOptimal, costateEnvelope_admissible_univ]

/-- With no constraints, the value function is `infHorizonValue`. -/
theorem costateEnvelope_value_univ :
    costateEnvelopeValue (fun _ => univ) f g x1 t0 x0 = infHorizonValue f g x1 t0 x0 := by
  simp only [costateEnvelopeValue, infHorizonValue, costateEnvelope_admissible_univ]

/-- With no constraints, the supergradient property is `InfHorizonValueSupergradient`. -/
theorem costateEnvelope_supergradient_univ {z l : ℝ} :
    CostateEnvelopeSupergradient (fun _ => univ) f g x1 t0 z l ↔
      InfHorizonValueSupergradient f g x1 t0 z l := by
  simp only [CostateEnvelopeSupergradient, InfHorizonValueSupergradient,
    costateEnvelope_admissible_univ, costateEnvelope_value_univ]

/-- **The costate of the maximum principle is the derivative of the value function** (Acemoglu
(7.44), and corrected Theorems 7.9 and 7.13, MS pp. 276–284). `f` is `C¹` and jointly concave in
(state, control), the law of motion is affine, `g = a(t)x + b(t)y + c(t)` with `b ≠ 0`, `(x̂, ŷ)`
is optimal with `ŷ` continuous, `λ` satisfies `f_y + λb = 0` (7.34) and `λ̇ = −(f_x + λa)` (7.35),
and the value is finite. Then for every `T ≥ t₀`, `λ(T)` is a supergradient of `V(T, ·)` at
`x̂(T)` and `V_x(T, x̂(T)) = λ(T)`; and `limsup λ(t)(x̂(t) − x(t)) ≤ 0` along every admissible
pair `(x, y)`. -/
theorem costateEnvelope_maxPrinciple {fx fy : ℝ → ℝ → ℝ → ℝ} {a b c xh yh lam : ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hfc : ∀ t, ConcaveOn ℝ univ (fun q : ℝ × ℝ => f t q.1 q.2))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hb0 : ∀ t, b t ≠ 0)
    (hopt : InfHorizonOptimal f (fun t z v => a t * z + b t * v + c t) t0 x0 x1 xh yh)
    (hy : ContinuousOn yh (Ici t0))
    (hfin : CostateEnvelopeFiniteValue (fun _ => univ) f
      (fun t z v => a t * z + b t * v + c t) t0 x0 x1)
    (hfoc : ∀ t, t0 ≤ t → fy t (xh t) (yh t) + lam t * b t = 0)
    (hadj : ∀ t, t0 ≤ t → HasDerivAt lam (-(fx t (xh t) (yh t) + lam t * a t)) t) :
    (∀ T, t0 ≤ T → InfHorizonValueSupergradient f (fun t z v => a t * z + b t * v + c t) x1 T
        (xh T) (lam T)) ∧
      (∀ T, t0 ≤ T → HasDerivAt (fun z => infHorizonValue f
        (fun t z v => a t * z + b t * v + c t) x1 T z) (lam T) (xh T)) ∧
      ∀ T z x y, InfHorizonAdmissible f (fun t z v => a t * z + b t * v + c t) T z x1 x y →
        ∀ δ > 0, ∀ᶠ t in atTop, lam t * (xh t - x t) ≤ δ := by
  have hR := costateEnvelope_affine_reduced (f := f) (I := univ) isOpen_univ
    (by simpa using hfc) (by simpa using hf.2.2.1) ha hb hc hb0
  have hx := hopt.1.cont
  have hE := costateEnvelope_affine_extremal (J := Ici t0) hR ha hb hc hb0 hx hy
    (fun _ _ => mem_univ _) (fun t _ => variational_hasFDerivAt hf t (xh t) (yh t))
    (hf.2.2.2.1.comp_continuousOn (continuousOn_id.prodMk (hx.prodMk hy)))
    (fun t ht => (hadj t ht).continuousAt.continuousWithinAt) hfoc
    fun t ht => hadj t (interior_subset ht)
  simp only [univ_prod_univ] at hR
  have hopt' := costateEnvelope_optimal_univ.2 hopt
  refine ⟨fun T hT => costateEnvelope_supergradient_univ.1
    (costateEnvelope_supergradient hR hE hopt' hfin hT), fun T hT => ?_,
    fun T z x y hxy => costateEnvelope_tvc hR hE hopt' hfin
      (costateEnvelope_admissible_univ.2 hxy)⟩
  simpa only [costateEnvelope_value_univ] using costateEnvelope_hasDerivAt hR hE hopt' hfin hT

/-- **Theorem 7.9 corrected, with the envelope and transversality conditions** (concave
problem, affine law of motion with `b ≠ 0`, finite value, continuous optimal control). There is a
costate `λ` satisfying the maximum condition, (7.34) and (7.35) with `λ₀ = 1` (the problem is
normal), `λ(T) = V_x(T, x̂(T))` for all `T ≥ t₀`, and `limsup λ(t)(x̂(t) − x(t)) ≤ 0` along every
admissible pair. Nothing is assumed about the costate or about `V`. -/
theorem theorem_7_9_envelope {fx fy : ℝ → ℝ → ℝ → ℝ} {a b c xh yh : ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hfc : ∀ t, ConcaveOn ℝ univ (fun q : ℝ × ℝ => f t q.1 q.2))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hb0 : ∀ t, b t ≠ 0)
    (hopt : InfHorizonOptimal f (fun t z v => a t * z + b t * v + c t) t0 x0 x1 xh yh)
    (hy : Continuous yh)
    (hfin : CostateEnvelopeFiniteValue (fun _ => univ) f
      (fun t z v => a t * z + b t * v + c t) t0 x0 x1) :
    ∃ lam : ℝ → ℝ,
      (∀ t, t0 ≤ t → ∀ v, f t (xh t) v + lam t * (a t * xh t + b t * v + c t) ≤
        f t (xh t) (yh t) + lam t * (a t * xh t + b t * yh t + c t)) ∧
      (∀ t, t0 ≤ t → fy t (xh t) (yh t) + lam t * b t = 0) ∧
      (∀ t, t0 ≤ t → HasDerivAt lam (-(fx t (xh t) (yh t) + lam t * a t)) t) ∧
      (∀ T, t0 ≤ T → InfHorizonValueSupergradient f (fun t z v => a t * z + b t * v + c t) x1 T
        (xh T) (lam T)) ∧
      (∀ T, t0 ≤ T → HasDerivAt (fun z => infHorizonValue f
        (fun t z v => a t * z + b t * v + c t) x1 T z) (lam T) (xh T)) ∧
      ∀ T z x y, InfHorizonAdmissible f (fun t z v => a t * z + b t * v + c t) T z x1 x y →
        ∀ δ > 0, ∀ᶠ t in atTop, lam t * (xh t - x t) ≤ δ := by
  have hg : variational_C1 (fun t z v => a t * z + b t * v + c t) (fun t _ _ => a t)
      (fun t _ _ => b t) := by
    refine ⟨fun t z v => ?_, fun t z v => ?_, by fun_prop, by fun_prop, by fun_prop⟩
    · simpa using (((hasDerivAt_id z).const_mul (a t)).add_const (b t * v)).add_const (c t)
    · simpa using (((hasDerivAt_id v).const_mul (b t)).const_add (a t * z)).add_const (c t)
  obtain ⟨l0, l, h0, hnt, hmax, hfoc, hadj⟩ := theorem_7_9_general hf hg hopt hy
  have hl0 : l0 ≠ 0 := by
    intro h
    have h1 := hfoc t0 le_rfl
    rw [h, zero_mul, zero_add] at h1
    rcases hnt with h2 | h2
    · exact h2 h
    · exact (mul_ne_zero h2 (hb0 t0)) h1
  have hpos : 0 < l0 := lt_of_le_of_ne h0 (Ne.symm hl0)
  have hfoc' : ∀ t, t0 ≤ t → fy t (xh t) (yh t) + l t / l0 * b t = 0 := fun t ht => by
    have := hfoc t ht
    field_simp
    linarith
  have hadj' : ∀ t, t0 ≤ t →
      HasDerivAt (fun t => l t / l0) (-(fx t (xh t) (yh t) + l t / l0 * a t)) t := fun t ht => by
    refine ((hadj t ht).div_const l0).congr_deriv ?_
    field_simp
  refine ⟨fun t => l t / l0, fun t ht v => ?_, hfoc', hadj',
    costateEnvelope_maxPrinciple hf hfc ha hb hc hb0 hopt hy.continuousOn hfin hfoc' hadj'⟩
  have h1 := hmax t ht v
  have e : ∀ w, f t (xh t) w + l t / l0 * (a t * xh t + b t * w + c t) =
      (l0 * f t (xh t) w + l t * (a t * xh t + b t * w + c t)) / l0 := fun w => by
    field_simp
  rw [e, e]
  exact div_le_div_of_nonneg_right h1 h0

end CostateEnvelopeUnconstrained

end Acemoglu.OptimalControl
