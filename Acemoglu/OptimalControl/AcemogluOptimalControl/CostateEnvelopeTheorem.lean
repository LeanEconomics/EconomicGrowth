/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelopeValue

/-! # The costate is the derivative of the value function

Acemoglu, *Introduction to Modern Economic Growth*, (7.44), MS p. 282; Theorem 7.13, MS p. 284.
Hypotheses: a concave reduced form (`CostateEnvelopeReduced`), an optimal pair satisfying the
costate conditions (`CostateEnvelopeExtremal`), a finite value (`CostateEnvelopeFiniteValue`).

* `costateEnvelope_supergradient`: `V(T, z) ≤ V(T, x̂(T)) + λ(T)(z − x̂(T))` for `T ≥ t₀`.
* `costateEnvelope_lower_support`, `costateEnvelope_hasDerivAt`: `V_x(T, x̂(T)) = λ(T)`
  (Benveniste–Scheinkman).
* `costateEnvelope_tvc`: `limsup λ(t)(x̂(t) − x(t)) ≤ 0` along every admissible pair;
  `costateEnvelope_tvc_tendsto`: `λ(t)(x̂(t) − x₁) → 0`.
* `costateEnvelope_sufficient`, `costateEnvelope_optimal_iff_tvc`: the costate conditions with this
  transversality condition are necessary and sufficient.
* `costateEnvelope_finiteValue`, `costateEnvelope_finiteValue_of_le`: conditions for a finite value.

**The argument is not circular.** No transversality condition and no property of `V` is assumed.
To compare a competitor from `(T, z)`, steer the optimal state from `x̂(t₀)` to
`x̂(T) + ε(z − x̂(T))` during `[t₀, T]`, then follow the mixture of the optimal tail (weight
`1 − ε`) and the competitor (weight `ε`). The first variation on `[t₀, T]` is
`−λ(T)(z − x̂(T))`; by concavity the tail gains at least `ε` times the payoff difference;
optimality and `ε → 0` give the inequality (`costateEnvelope_core_later`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeTheorem

variable {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
  {ω : ℝ → ℝ → ℝ → ℝ} {xh yh lam lam' : ℝ → ℝ} {a b t0 x0 x1 : ℝ}

/-- Principle of optimality with constraints `K`: tails of optimal pairs are optimal. -/
theorem costateEnvelope_tail_optimal (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh) {T : ℝ}
    (hT : t0 ≤ T) : CostateEnvelopeOptimal K f g T (xh T) x1 xh yh := by
  refine ⟨h.1.tail hT, fun x y hxy => ?_⟩
  obtain ⟨hg, hgpay⟩ := h.1.1.glue hT hxy.1
  have := h.2 _ _ ⟨hg, fun t ht => ?_⟩
  · rw [hgpay] at this
    rw [(h.1.1.tail hT).2]
    linarith
  · by_cases htT : t ≤ T
    · simpa [htT] using h.1.2 t ht
    · simpa [htT] using hxy.2 t (not_le.1 htT).le

/-- When an optimum exists the value is its payoff. -/
theorem costateEnvelopeValue_eq (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh) :
    costateEnvelopeValue K f g x1 t0 x0 = infHorizonPayoff f t0 xh yh :=
  IsGreatest.csSup_eq ⟨⟨xh, yh, h.1, rfl⟩, fun _ ⟨x, y, hxy, hW⟩ => hW ▸ h.2 x y hxy⟩

/-- An optimal pair is not beaten by a segment on `[t₀, T]` followed by a flow whose payoff
dominates a convergent integral, when the problem has a finite value. -/
theorem costateEnvelope_splice (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T W : ℝ} (hT : t0 ≤ T)
    {x y x' y' ψ : ℝ → ℝ} (hs : CostateEnvelopeSegment K f g t0 T x y) (hx0 : x t0 = x0)
    (hf : CostateEnvelopeFlow K f g T x1 x' y') (hm : x T = x' T)
    (hψ : ∀ S, T ≤ S → IntervalIntegrable ψ volume T S)
    (hle : ∀ t, T ≤ t → ψ t ≤ f t (x' t) (y' t))
    (hW : Tendsto (fun S => ∫ t in T..S, ψ t) atTop (𝓝 W)) :
    (∫ t in t0..T, f t (x t) (y t)) + W ≤ infHorizonPayoff f t0 xh yh := by
  obtain ⟨hfl, hint⟩ := costateEnvelope_glue hT hs hf hm
  have hinit : (if t0 ≤ T then x t0 else x' t0) = x0 := by simp [hT, hx0]
  have hev : ∀ᶠ S in atTop, (∫ t in t0..T, f t (x t) (y t)) + ∫ t in T..S, f t (x' t) (y' t) =
      ∫ t in t0..S, f t (if t ≤ T then x t else x' t) (if t ≤ T then y t else y' t) := by
    filter_upwards [eventually_ge_atTop T] with S hS
    exact (hint S hS).symm
  rcases costateEnvelope_dichotomy hf.intf hψ hle hW with hinf | ⟨W', hWW, hlim⟩
  · exact absurd ((tendsto_atTop_add_const_left _ _ hinf).congr' hev) (hfin _ _ hinit hfl)
  · obtain ⟨X, Y, hXY, hpay⟩ := costateEnvelope_patch h.1 hfl ((hlim.const_add _).congr' hev)
    rw [hinit] at hXY
    have := h.2 X Y hXY
    rw [hpay] at this
    linarith

/-- Core inequality, later dates. At `T > t₀`, any admissible pair from `(T, z)` has payoff at
most that of the optimal tail plus `λ(T)(z − x̂(T))`. Proof: for small `ε > 0` steer the optimal
state from `x̂(t₀)` to `x̂(T) + ε(z − x̂(T))` on `[t₀, T]`, then follow the mixture of the optimal
tail with weight `1 − ε` and the competitor with weight `ε`. The optimum beats this, the first
variation on `[t₀, T]` is `−λ(T)(z − x̂(T))`, and the tail gains at least `ε` times the payoff
difference. No transversality condition is used. -/
theorem costateEnvelope_core_later (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T z : ℝ} (hT : t0 < T) {x y : ℝ → ℝ}
    (hxy : CostateEnvelopeAdmissible K f g T z x1 x y) :
    infHorizonPayoff f T x y ≤ infHorizonPayoff f T xh yh + lam T * (z - xh T) := by
  set P := infHorizonPayoff f T x y with hP
  set V := infHorizonPayoff f T xh yh with hV
  set d := z - xh T with hd
  set e := d / (T - t0) with he
  have hTt : T - t0 ≠ 0 := (sub_pos.2 hT).ne'
  have heT : e * (T - t0) = d := div_mul_cancel₀ _ hTt
  have hE1 : CostateEnvelopeExtremal f g ω xh yh lam lam' (Icc t0 T) :=
    hE.mono Icc_subset_Ici_self
  have hE2 : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici T) :=
    hE.mono (Ici_subset_Ici.2 hT.le)
  have hfl0 := h.1.flow le_rfl
  have hflT := h.1.flow hT.le
  have hflx := hxy.flow le_rfl
  have hvar := costateEnvelope_first_variation hR hT.le hE1 (hfl0.cont.mono Icc_subset_Ici_self)
    (fun t ht => h.1.2 t ht.1) (-(e * t0)) e
  have hval : lam t0 * (-(e * t0) + e * t0) - lam T * (-(e * t0) + e * T) = -(lam T * d) := by
    rw [← heT]; ring
  rw [hval] at hvar
  have hslope := hvar.tendsto_slope_zero_right
  have hseg := costateEnvelope_segment hR hT.le hE1 (hfl0.segment hT.le) (-(e * t0)) e
  have hψlim : ∀ ε : ℝ, Tendsto (fun S => ∫ t in T..S, (f t (xh t) (yh t) +
      ε * (f t (x t) (y t) - f t (xh t) (yh t)))) atTop (𝓝 (V + ε * (P - V))) := by
    intro ε
    have h1 := (h.1.tail hT.le).1.tendsto_payoff
    have h2 := hxy.1.tendsto_payoff
    refine (h1.add ((h2.sub h1).const_mul ε)).congr' ?_
    filter_upwards [eventually_ge_atTop T] with S hS
    rw [intervalIntegral.integral_add (hflT.intf S hS)
      (((hflx.intf S hS).sub (hflT.intf S hS)).const_mul ε), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hflx.intf S hS) (hflT.intf S hS)]
  have hbase : (∫ t in t0..T, f t (xh t) (yh t)) ≤
      ∫ t in t0..T, f t (xh t + 0 * (-(e * t0) + e * t))
      (ω t (xh t + 0 * (-(e * t0) + e * t)) (g t (xh t) (yh t) + 0 * e)) := by
    refine intervalIntegral.integral_mono_on hT.le (hfl0.intf T hT.le)
      hseg.self_of_nhds.intf fun t ht => ?_
    simpa using hR.dominates t _ _ (h.1.2 t ht.1)
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ • ((∫ t in t0..T,
      f t (xh t + (0 + ε) * (-(e * t0) + e * t)) (ω t (xh t + (0 + ε) * (-(e * t0) + e * t))
        (g t (xh t) (yh t) + (0 + ε) * e))) - ∫ t in t0..T,
      f t (xh t + 0 * (-(e * t0) + e * t)) (ω t (xh t + 0 * (-(e * t0) + e * t))
        (g t (xh t) (yh t) + 0 * e))) ≤ V - P := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hseg, self_mem_nhdsWithin,
      Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hs hε hε1
    obtain ⟨hmix, hmixle⟩ := costateEnvelope_mixture hR hE2 hflT hflx hε1.1.le hε1.2
    have hsp := costateEnvelope_splice h hfin hT.le hs (by simp [h.1.1.init]) hmix
      (by simp only [hxy.1.init]; linear_combination ε * heT)
      (fun S hS => (hflT.intf S hS).add
        (((hflx.intf S hS).sub (hflT.intf S hS)).const_mul ε)) hmixle (hψlim ε)
    have htail : V = infHorizonPayoff f t0 xh yh - ∫ t in t0..T, f t (xh t) (yh t) :=
      (h.1.1.tail hT.le).2
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hε1.1]
    linarith
  have := le_of_tendsto hslope key
  linarith

/-- Core inequality at every date `T ≥ t₀` (the initial date by a limit from the right). -/
theorem costateEnvelope_core (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T z : ℝ} (hT : t0 ≤ T) {x y : ℝ → ℝ}
    (hxy : CostateEnvelopeAdmissible K f g T z x1 x y) :
    infHorizonPayoff f T x y ≤ infHorizonPayoff f T xh yh + lam T * (z - xh T) := by
  rcases eq_or_lt_of_le hT with rfl | hT
  · have hprim : ∀ u v : ℝ → ℝ, InfHorizonAdmissible f g t0 (u t0) x1 u v →
        Tendsto (fun S => infHorizonPayoff f S u v) (𝓝[>] t0) (𝓝 (infHorizonPayoff f t0 u v)) := by
      intro u v huv
      have hc : ContinuousWithinAt (fun S => ∫ t in t0..S, f t (u t) (v t)) (Icc t0 (t0 + 1))
          t0 := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (f := fun t => f t (u t) (v t)) (a := t0) (b := t0 + 1) (by
            rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
            exact (huv.intf (t0 + 1)).1)
        rw [uIcc_of_le (by linarith)] at this
        exact this t0 ⟨le_rfl, by linarith⟩
      have hc' : Tendsto (fun S => ∫ t in t0..S, f t (u t) (v t)) (𝓝[>] t0) (𝓝 0) := by
        have := hc.tendsto
        rw [intervalIntegral.integral_same] at this
        refine this.mono_left ?_
        rw [← nhdsWithin_Ioc_eq_nhdsGT (by linarith : t0 < t0 + 1)]
        exact nhdsWithin_mono _ Ioc_subset_Icc_self
      have h2 := hc'.const_sub (infHorizonPayoff f t0 u v)
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with S hS
      exact ((huv.tail (le_of_lt hS)).2).symm
    have hinit := hxy.1.init
    have hl1 := hprim x y (by rw [hinit]; exact hxy.1)
    have hl2 := hprim xh yh (by rw [h.1.1.init]; exact h.1.1)
    have hcont : ∀ u : ℝ → ℝ, ContinuousOn u (Ici t0) → Tendsto u (𝓝[>] t0) (𝓝 (u t0)) :=
      fun u hu => (hu t0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hl3 := hl2.add ((hcont lam hE.cont).mul
      ((hcont x hxy.1.cont).sub (hcont xh h.1.1.cont)))
    rw [hinit] at hl3
    refine le_of_tendsto_of_tendsto hl1 hl3 ?_
    filter_upwards [self_mem_nhdsWithin] with S hS
    exact costateEnvelope_core_later hR hE h hfin hS (hxy.tail (le_of_lt hS))
  · exact costateEnvelope_core_later hR hE h hfin hT hxy

/-- **The costate is a supergradient of the value function** (Acemoglu (7.44), MS p. 282, without
assuming that `V` is differentiable or concave). For a concave reduced problem with a finite
value, along an optimal pair satisfying the costate conditions,
`V(T, z) ≤ V(T, x̂(T)) + λ(T)(z − x̂(T))` for all `T ≥ t₀`. -/
theorem costateEnvelope_supergradient (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T : ℝ} (hT : t0 ≤ T) :
    CostateEnvelopeSupergradient K f g x1 T (xh T) (lam T) := by
  intro z x y hxy
  rw [costateEnvelopeValue_eq (costateEnvelope_tail_optimal h hT)]
  exact costateEnvelope_core hR hE h hfin hT hxy

/-- A supergradient bounds the value function itself at every state from which some pair is
admissible, and the payoffs from there are bounded above. -/
theorem costateEnvelope_value_le {T z lam0 : ℝ}
    (hs : CostateEnvelopeSupergradient K f g x1 T z lam0) {z' : ℝ}
    (hne : ∃ x y, CostateEnvelopeAdmissible K f g T z' x1 x y) :
    BddAbove {W | ∃ x y, CostateEnvelopeAdmissible K f g T z' x1 x y ∧
        infHorizonPayoff f T x y = W} ∧
      costateEnvelopeValue K f g x1 T z' ≤ costateEnvelopeValue K f g x1 T z + lam0 * (z' - z) := by
  obtain ⟨x, y, hxy⟩ := hne
  exact ⟨⟨_, fun W ⟨x, y, h, hW⟩ => hW ▸ hs z' x y h⟩,
    csSup_le ⟨_, x, y, hxy, rfl⟩ fun W ⟨x, y, h, hW⟩ => hW ▸ hs z' x y h⟩

/-- **Differentiable lower support (Benveniste–Scheinkman).** From states `x̂(T) + s` with `s`
small, follow `x̂ + s(T + 1 − t)` on `[T, T + 1]` and the optimal pair afterwards. This is
admissible, and its payoff `W(s)` is differentiable at `0` with `W(0) = V(T, x̂(T))` and
`W'(0) = λ(T)`. -/
theorem costateEnvelope_lower_support (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh) {T : ℝ} (hT : t0 ≤ T) :
    ∃ W : ℝ → ℝ, W 0 = costateEnvelopeValue K f g x1 T (xh T) ∧ HasDerivAt W (lam T) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∃ x y, CostateEnvelopeAdmissible K f g T (xh T + s) x1 x y ∧
        infHorizonPayoff f T x y = W s := by
  have hT1 : T ≤ T + 1 := by linarith
  have hE1 : CostateEnvelopeExtremal f g ω xh yh lam lam' (Icc T (T + 1)) :=
    hE.mono fun t ht => hT.trans ht.1
  have hopt := costateEnvelope_tail_optimal h hT
  have hfl := hopt.1.flow le_rfl
  have hfl1 := hopt.1.flow hT1
  have hvar := costateEnvelope_first_variation hR hT1 hE1 (hfl.cont.mono Icc_subset_Ici_self)
    (fun t ht => hopt.1.2 t ht.1) (T + 1) (-1)
  have hval : lam T * (T + 1 + -1 * T) - lam (T + 1) * (T + 1 + -1 * (T + 1)) = lam T := by ring
  rw [hval] at hvar
  set Φ : ℝ → ℝ := fun s => ∫ t in T..T + 1, f t (xh t + s * (T + 1 + -1 * t))
    (ω t (xh t + s * (T + 1 + -1 * t)) (g t (xh t) (yh t) + s * -1)) with hΦ
  have hseg := costateEnvelope_segment hR hT1 hE1 (hfl.segment hT1) (T + 1) (-1)
  have hadm : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ x y, CostateEnvelopeAdmissible K f g T (xh T + s) x1 x y ∧
      infHorizonPayoff f T x y = Φ s + infHorizonPayoff f (T + 1) xh yh := by
    filter_upwards [hseg] with s hs
    obtain ⟨hgl, hint⟩ := costateEnvelope_glue hT1 hs hfl1 (by ring)
    have hlim := (hopt.1.1.tail hT1).1.tendsto_payoff.const_add (Φ s)
    obtain ⟨X, Y, hXY, hpay⟩ := costateEnvelope_patch hopt.1 hgl (hlim.congr' (by
      filter_upwards [eventually_ge_atTop (T + 1)] with S hS
      exact (hint S hS).symm))
    have hi : (if T ≤ T + 1 then xh T + s * (T + 1 + -1 * T) else xh T) = xh T + s := by
      rw [ite_eq_left hT1]; ring
    rw [hi] at hXY
    exact ⟨X, Y, hXY, hpay⟩
  refine ⟨fun s => Φ s + infHorizonPayoff f (T + 1) xh yh, ?_, hvar.add_const _, hadm⟩
  rw [costateEnvelopeValue_eq hopt]
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hXY, hpay⟩ := hadm.self_of_nhds
    rw [add_zero] at hXY
    exact hpay.symm.le.trans (hopt.2 X Y hXY)
  · have h1 : (∫ t in T..T + 1, f t (xh t) (yh t)) ≤ Φ 0 := by
      refine intervalIntegral.integral_mono_on hT1 (hfl.intf _ hT1) hseg.self_of_nhds.intf
        fun t ht => ?_
      simpa using hR.dominates t _ _ (hopt.1.2 t ht.1)
    have := (hopt.1.1.tail hT1).2
    linarith

/-- **Envelope theorem** (Acemoglu (7.44), MS p. 282; Benveniste–Scheinkman). Under the
hypotheses of `costateEnvelope_supergradient`, `V(T, ·)` is differentiable at `x̂(T)` with
derivative `λ(T)`, for every `T ≥ t₀`: it lies below the line of slope `λ(T)` and above the
differentiable lower support of `costateEnvelope_lower_support`. -/
theorem costateEnvelope_hasDerivAt (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T : ℝ} (hT : t0 ≤ T) :
    HasDerivAt (fun z => costateEnvelopeValue K f g x1 T z) (lam T) (xh T) := by
  have hs := costateEnvelope_supergradient hR hE h hfin hT
  obtain ⟨W, hW0, hWd, hWa⟩ := costateEnvelope_lower_support hR hE h hT
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hWo := hasDerivAt_iff_isLittleO_nhds_zero.1 hWd
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) hWo
  filter_upwards [hWa] with s ⟨x, y, hxy, hpay⟩
  obtain ⟨hbdd, hle⟩ := costateEnvelope_value_le hs ⟨x, y, hxy⟩
  have hge : W s ≤ costateEnvelopeValue K f g x1 T (xh T + s) :=
    le_csSup hbdd ⟨x, y, hxy, hpay⟩
  rw [zero_add, hW0, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have e1 : lam T * (xh T + s - xh T) = s * lam T := by ring
  rw [e1] at hle
  exact abs_le_abs_of_nonpos (by linarith) (by linarith)

/-- **Transversality condition for the actual costate**, general form (corrected Theorem 7.13,
MS p. 284). Along an optimal pair with the costate conditions, for every admissible pair `(x, y)`
from any date and state, `limsup λ(t)(x̂(t) − x(t)) ≤ 0`. No supergradient hypothesis and no
scaling hypothesis. -/
theorem costateEnvelope_tvc (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T z : ℝ} {x y : ℝ → ℝ}
    (hxy : CostateEnvelopeAdmissible K f g T z x1 x y) :
    ∀ δ > 0, ∀ᶠ t in atTop, lam t * (xh t - x t) ≤ δ := by
  intro δ hδ
  have hz : ∀ (u v : ℝ → ℝ) (c w : ℝ), InfHorizonAdmissible f g c w x1 u v →
      Tendsto (fun S => infHorizonPayoff f S u v) atTop (𝓝 0) := by
    intro u v c w huv
    have h1 := huv.tendsto_payoff.const_sub (infHorizonPayoff f c u v)
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop c] with S hS
    exact (huv.tail hS).2.symm
  have hlim := (hz _ _ _ _ h.1.1).sub (hz _ _ _ _ hxy.1)
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop t0,
    eventually_ge_atTop T] with t h1 h2 h3
  have := costateEnvelope_core hR hE h hfin h2 (hxy.tail h3)
  linarith

/-- Transversality condition `λ(t)(x̂(t) − x₁) → 0` for the actual costate: it holds when
`λ(x̂ − x₁) ≥ 0` eventually, `λ ≥ 0` eventually, and some admissible pair eventually lies a fixed
fraction `θ > 0` closer to `x₁` (for example the rest path `x ≡ x₁` with `θ = 1`, or a scaled path
`x = x₁ + (1 − θ)(x̂ − x₁)`). -/
theorem costateEnvelope_tvc_tendsto (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (h : CostateEnvelopeOptimal K f g t0 x0 x1 xh yh)
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) {T z θ : ℝ} {x y : ℝ → ℝ} (hθ : 0 < θ)
    (hxy : CostateEnvelopeAdmissible K f g T z x1 x y)
    (hx : ∀ᶠ t in atTop, x t - x1 ≤ (1 - θ) * (xh t - x1))
    (hlam : ∀ᶠ t in atTop, 0 ≤ lam t) (hnn : ∀ᶠ t in atTop, x1 ≤ xh t) :
    Tendsto (fun t => lam t * (xh t - x1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [costateEnvelope_tvc hR hE h hfin hxy (θ * δ / 2) (by positivity), hx, hlam,
    hnn] with t h1 h2 h3 h4
  have h5 : 0 ≤ lam t * (xh t - x1) := mul_nonneg h3 (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h5]
  have h6 : lam t * (θ * (xh t - x1)) ≤ lam t * (xh t - x t) :=
    mul_le_mul_of_nonneg_left (by linarith) h3
  have h7 : θ * (lam t * (xh t - x1)) ≤ θ * (δ / 2) := by linarith
  linarith [le_of_mul_le_mul_left h7 hθ]

/-- Mangasarian's inequality on `[a, b]`: when `ŷ` is a best control for its velocity, a feasible
segment satisfies `∫f(x, y) ≤ ∫f(x̂, ŷ) + λ(a)(x(a) − x̂(a)) − λ(b)(x(b) − x̂(b))`. -/
theorem costateEnvelope_payoff_bound (hR : CostateEnvelopeReduced K f g D ω) (hab : a ≤ b)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Icc a b))
    (hh : CostateEnvelopeSegment K f g a b xh yh)
    (hbest : ∀ t ∈ Icc a b, f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) = f t (xh t) (yh t))
    {x y : ℝ → ℝ} (h : CostateEnvelopeSegment K f g a b x y) :
    ∫ t in a..b, f t (x t) (y t) ≤ (∫ t in a..b, f t (xh t) (yh t)) +
      lam a * (x a - xh a) - lam b * (x b - xh b) := by
  obtain ⟨S1, hS1, hd1⟩ := hh.deriv
  obtain ⟨S2, hS2, hd2⟩ := h.deriv
  set m : ℝ → ℝ := fun t => lam' t * (x t - xh t) +
    lam t * (g t (x t) (y t) - g t (xh t) (yh t)) with hm
  have hmi : IntervalIntegrable m volume a b := by
    refine ((hE.cont'.mul (h.cont.sub hh.cont)).intervalIntegrable_of_Icc hab).add ?_
    refine (h.intg.sub hh.intg).continuousOn_mul ?_
    rw [uIcc_of_le hab]
    exact hE.cont
  have hI := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => lam t * (x t - xh t)) m hab (hS1.union hS2) (hE.cont.mul (h.cont.sub hh.cont))
    (fun t ht => by
      have hts := ht.2
      simp only [mem_union, not_or] at hts
      exact (hE.deriv t (by rw [interior_Icc]; exact ht.1)).mul
        ((hd2 t ht.1 hts.2).sub (hd1 t ht.1 hts.1))) hmi
  have hle : ∫ t in a..b, f t (x t) (y t) ≤ ∫ t in a..b, (f t (xh t) (yh t) - m t) := by
    refine intervalIntegral.integral_mono_on hab h.intf (hh.intf.sub hmi) fun t ht => ?_
    have h1 := hR.dominates t _ _ (h.mem t ht)
    have h2 := costateEnvelope_tangent hR hE ht (hh.mem t ht) (hR.maps t _ _ (h.mem t ht))
    rw [hbest t ht] at h2
    simp only [hm]
    linarith
  rw [intervalIntegral.integral_sub hh.intf hmi, hI] at hle
  linarith

/-- The value is finite as soon as, along every feasible flow from `(t₀, x₀)`, `λ(x̂ − x)` stays
bounded above at arbitrarily late dates. This is much weaker than a transversality condition. -/
theorem costateEnvelope_finiteValue (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (hh : CostateEnvelopeAdmissible K f g t0 x0 x1 xh yh)
    (hbest : ∀ t, t0 ≤ t → f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) = f t (xh t) (yh t))
    (hbd : ∀ x y, x t0 = x0 → CostateEnvelopeFlow K f g t0 x1 x y →
      ∃ C, ∃ᶠ t in atTop, lam t * (xh t - x t) ≤ C) :
    CostateEnvelopeFiniteValue K f g t0 x0 x1 := by
  intro x y hx0 hfl hinf
  obtain ⟨C, hC⟩ := hbd x y hx0 hfl
  have hup := hh.1.tendsto_payoff.eventually
    (gt_mem_nhds (lt_add_one (infHorizonPayoff f t0 xh yh)))
  obtain ⟨S, h1, h2, h3, h4⟩ := (hC.and_eventually (hup.and ((eventually_ge_atTop t0).and
    (hinf.eventually (eventually_gt_atTop (infHorizonPayoff f t0 xh yh + 1 + C)))))).exists
  have := costateEnvelope_payoff_bound hR h3 (hE.mono Icc_subset_Ici_self)
    ((hh.flow le_rfl).segment h3) (fun t ht => hbest t ht.1) (hfl.segment h3)
  rw [hx0, hh.1.init] at this
  linarith

/-- The value is finite when the payoff flow is bounded above on `K` by a locally integrable
function whose integrals over `[t₀, T]` are bounded above. -/
theorem costateEnvelope_finiteValue_of_le {ψ : ℝ → ℝ} {C : ℝ}
    (hle : ∀ t, t0 ≤ t → ∀ z v, (z, v) ∈ K t → f t z v ≤ ψ t)
    (hψ : ∀ T, t0 ≤ T → IntervalIntegrable ψ volume t0 T)
    (hC : ∀ T, t0 ≤ T → ∫ t in t0..T, ψ t ≤ C) : CostateEnvelopeFiniteValue K f g t0 x0 x1 := by
  intro x y _ hfl hinf
  obtain ⟨T, h1, h2⟩ := ((hinf.eventually (eventually_gt_atTop C)).and
    (eventually_ge_atTop t0)).exists
  have := intervalIntegral.integral_mono_on h2 (hfl.intf T h2) (hψ T h2)
    fun t ht => hle t ht.1 _ _ (hfl.mem t ht.1)
  linarith [hC T h2]

/-- Sufficiency (Mangasarian) with constraints `K`: the costate conditions and
`liminf λ(t)(x̂(t) − x(t)) ≤ 0` along every competitor give optimality. -/
theorem costateEnvelope_sufficient (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (hh : CostateEnvelopeAdmissible K f g t0 x0 x1 xh yh)
    (hbest : ∀ t, t0 ≤ t → f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) = f t (xh t) (yh t))
    (htvc : ∀ x y, CostateEnvelopeAdmissible K f g t0 x0 x1 x y →
      ∀ δ > 0, ∃ᶠ t in atTop, lam t * (xh t - x t) ≤ δ) :
    CostateEnvelopeOptimal K f g t0 x0 x1 xh yh := by
  refine ⟨hh, fun x y hxy => le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hl := (hh.1.tendsto_payoff.add_const (δ / 2)).sub hxy.1.tendsto_payoff
  by_contra hcon
  rw [not_le] at hcon
  have hneg : infHorizonPayoff f t0 xh yh + δ / 2 - infHorizonPayoff f t0 x y < 0 := by linarith
  obtain ⟨S, h1, h2, h3⟩ := ((htvc x y hxy (δ / 2) (by positivity)).and_eventually
    ((hl.eventually (gt_mem_nhds hneg)).and (eventually_ge_atTop t0))).exists
  have := costateEnvelope_payoff_bound hR h3 (hE.mono Icc_subset_Ici_self)
    ((hh.flow le_rfl).segment h3) (fun t ht => hbest t ht.1) ((hxy.flow le_rfl).segment h3)
  rw [hxy.1.init, hh.1.init] at this
  linarith

/-- **Necessary and sufficient conditions.** For a concave reduced problem with a finite value, an
admissible pair satisfying the costate conditions is optimal if and only if
`limsup λ(t)(x̂(t) − x(t)) ≤ 0` along every admissible competitor. -/
theorem costateEnvelope_optimal_iff_tvc (hR : CostateEnvelopeReduced K f g D ω)
    (hE : CostateEnvelopeExtremal f g ω xh yh lam lam' (Ici t0))
    (hh : CostateEnvelopeAdmissible K f g t0 x0 x1 xh yh)
    (hbest : ∀ t, t0 ≤ t → f t (xh t) (ω t (xh t) (g t (xh t) (yh t))) = f t (xh t) (yh t))
    (hfin : CostateEnvelopeFiniteValue K f g t0 x0 x1) :
    CostateEnvelopeOptimal K f g t0 x0 x1 xh yh ↔
      ∀ x y, CostateEnvelopeAdmissible K f g t0 x0 x1 x y →
        ∀ δ > 0, ∀ᶠ t in atTop, lam t * (xh t - x t) ≤ δ :=
  ⟨fun h _ _ hxy => costateEnvelope_tvc hR hE h hfin hxy, fun h =>
    costateEnvelope_sufficient hR hE hh hbest fun x y hxy δ hδ => (h x y hxy δ hδ).frequently⟩

end CostateEnvelopeTheorem

end Acemoglu.OptimalControl
