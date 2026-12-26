/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelopeClasses

/-! # Costate envelope for finite horizons

`costateEnvelope_finiteHorizon`: on `[t₀, t₁]` with terminal set `E` (free, fixed or inequality
endpoint), a feasible pair with the costate conditions and `λ(t₁)(e − x̂(t₁)) ≥ 0` on `E` is
optimal, and `V_x(T, x̂(T)) = λ(T)` for `T ∈ [t₀, t₁)`.
The terminal condition is given here, so the upper
bound is Mangasarian's inequality; the lower support is as in the infinite-horizon case.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeFiniteHorizon

/-- An admissible pair on `[T, t₁]` from state `z`, with constraints `K` and terminal state in `E`
(`E = univ`: free endpoint; `E = {x₁}`: fixed endpoint; `E = [x₁, ∞)`: `x(t₁) ≥ x₁`). -/
def CostateEnvelopeFHAdmissible (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ) (E : Set ℝ)
    (t1 T z : ℝ) (x y : ℝ → ℝ) : Prop :=
  x T = z ∧ CostateEnvelopeSegment K f g T t1 x y ∧ x t1 ∈ E

/-- The finite-horizon value function: the supremum of `∫_T^{t₁} f` over the admissible pairs from
`(T, z)`. -/
noncomputable def costateEnvelopeFHValue (K : ℝ → Set (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ → ℝ) (E : Set ℝ)
    (t1 T z : ℝ) : ℝ :=
  sSup {W | ∃ x y, CostateEnvelopeFHAdmissible K f g E t1 T z x y ∧
    ∫ t in T..t1, f t (x t) (y t) = W}

variable {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
  {ω : ℝ → ℝ → ℝ → ℝ} {xh yh lam lam' : ℝ → ℝ} {E : Set ℝ} {t0 t1 : ℝ}

/-- Feasible segments restrict to later starting dates. -/
theorem CostateEnvelopeSegment.tail {x y : ℝ → ℝ} (h : CostateEnvelopeSegment K f g t0 t1 x y)
    {T : ℝ} (h0 : t0 ≤ T) (h1 : T ≤ t1) : CostateEnvelopeSegment K f g T t1 x y := by
  obtain ⟨S, hS, hd⟩ := h.deriv
  have hsub : uIcc T t1 ⊆ uIcc t0 t1 := by
    rw [uIcc_of_le h1, uIcc_of_le (h0.trans h1)]
    exact Icc_subset_Icc h0 le_rfl
  exact ⟨h.cont.mono (Icc_subset_Icc h0 le_rfl),
    ⟨S, hS, fun t ht => hd t ⟨h0.trans_lt ht.1, ht.2⟩⟩,
    fun t ht => h.mem t ⟨h0.trans ht.1, ht.2⟩, h.intf.mono_set hsub, h.intg.mono_set hsub⟩

/-- **Finite-horizon envelope theorem** (Acemoglu §7.1–7.2, with (7.44) for a finite horizon).
For a concave reduced problem on `[t₀, t₁]` with terminal set `E`, let the feasible pair `(x̂, ŷ)`
satisfy the costate conditions and the terminal condition `λ(t₁)(e − x̂(t₁)) ≥ 0` for `e ∈ E`
(free endpoint: `λ(t₁) = 0`; fixed endpoint: automatic). Then for every `T ∈ [t₀, t₁)` the tail is
optimal, `λ(T)` is a supergradient of `V(T, ·)` at `x̂(T)`, and `V_x(T, x̂(T)) = λ(T)`. -/
theorem costateEnvelope_finiteHorizon (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Icc t0 t1))
    (hh : CostateEnvelopeSegment K f g t0 t1 xh yh) (hh1 : xh t1 ∈ E)
    (hbest : ∀ t ∈ Icc t0 t1, f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) = f t (xh t) (yh t))
    (hterm : ∀ e ∈ E, 0 ≤ lam t1 * (e - xh t1)) {T : ℝ} (h0 : t0 ≤ T) (h1 : T < t1) :
    costateEnvelopeFHValue K f g E t1 T (xh T) = ∫ t in T..t1, f t (xh t) (yh t) ∧
      (∀ z x y, CostateEnvelopeFHAdmissible K f g E t1 T z x y → ∫ t in T..t1, f t (x t) (y t) ≤
        costateEnvelopeFHValue K f g E t1 T (xh T) + lam T * (z - xh T)) ∧
      HasDerivAt (fun z => costateEnvelopeFHValue K f g E t1 T z) (lam T) (xh T) := by
  have hsub : Icc T t1 ⊆ Icc t0 t1 := Icc_subset_Icc h0 le_rfl
  have hET := hE.mono hsub
  have hhT := hh.tail h0 h1.le
  have hub : ∀ z x y, CostateEnvelopeFHAdmissible K f g E t1 T z x y →
      ∫ t in T..t1, f t (x t) (y t) ≤
        (∫ t in T..t1, f t (xh t) (yh t)) + lam T * (z - xh T) := by
    rintro z x y ⟨hz, hs, he⟩
    have := costateEnvelope_payoff_bound hR h1.le hET hhT (fun t ht => hbest t (hsub ht)) hs
    rw [hz] at this
    linarith [hterm _ he]
  have hval : costateEnvelopeFHValue K f g E t1 T (xh T) = ∫ t in T..t1, f t (xh t) (yh t) := by
    refine IsGreatest.csSup_eq ⟨⟨xh, yh, ⟨rfl, hhT, hh1⟩, rfl⟩, ?_⟩
    rintro W ⟨x, y, hxy, rfl⟩
    simpa using hub _ x y hxy
  refine ⟨hval, fun z x y hxy => by rw [hval]; exact hub z x y hxy, ?_⟩
  set d := t1 - T with hd
  have hdpos : 0 < d := sub_pos.2 h1
  have hvar := costateEnvelope_first_variation hR h1.le hET hhT.cont hhT.mem (t1 / d) (-(1 / d))
  have hv1 : t1 / d + -(1 / d) * T = 1 := by
    field_simp
    rw [hd]
    ring
  have hv2 : t1 / d + -(1 / d) * t1 = 0 := by
    field_simp
    ring
  rw [hv1, hv2, mul_one, mul_zero, sub_zero] at hvar
  have hseg := costateEnvelope_segment hR h1.le hET hhT (t1 / d) (-(1 / d))
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hvar ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) hvar
  filter_upwards [hseg] with s hs
  have hadm : CostateEnvelopeFHAdmissible K f g E t1 T (xh T + s) _ _ :=
    ⟨by simp only [hv1, mul_one], hs, by simp only [hv2, mul_zero, add_zero]; exact hh1⟩
  have hbase : ∫ t in T..t1, f t (xh t + 0 * (t1 / d + -(1 / d) * t))
      (ω t (xh t + 0 * (t1 / d + -(1 / d) * t)) (g t (xh t) (yh t) + 0 * -(1 / d))) =
        ∫ t in T..t1, f t (xh t) (yh t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h1.le] at ht
    simpa using hbest t (hsub ht)
  have hbdd : BddAbove {W | ∃ x y, CostateEnvelopeFHAdmissible K f g E t1 T (xh T + s) x y ∧
      ∫ t in T..t1, f t (x t) (y t) = W} :=
    ⟨_, fun W ⟨x, y, h, hW⟩ => hW ▸ hub _ x y h⟩
  have hge := le_csSup hbdd ⟨_, _, hadm, rfl⟩
  have hle : costateEnvelopeFHValue K f g E t1 T (xh T + s) ≤
      (∫ t in T..t1, f t (xh t) (yh t)) + lam T * (xh T + s - xh T) :=
    csSup_le ⟨_, _, _, hadm, rfl⟩ fun W ⟨x, y, h, hW⟩ => hW ▸ hub _ x y h
  have e1 : lam T * (xh T + s - xh T) = s * lam T := by ring
  rw [e1] at hle
  change _ ≤ costateEnvelopeFHValue K f g E t1 T (xh T + s) at hge
  rw [zero_add, hbase, hval, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  exact abs_le_abs_of_nonpos (by linarith) (by linarith)

end CostateEnvelopeFiniteHorizon

end Acemoglu.OptimalControl
