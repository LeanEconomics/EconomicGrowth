/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.VectorMaxPrinciple
import AcemogluOptimalControl.FritzJohn
import AcemogluOptimalControl.MaximumPrinciple

/-! # Theorems 7.2, 7.3 and 7.6 for piecewise-continuous controls

Acemoglu, *Introduction to Modern Economic Growth*, §7.1–§7.2 (MS pp. 262–273). Consequences of
`piecewise_maxPrinciple`, with the book's class of controls.

* `PiecewiseMaxPrinciple.at_continuity`: the maximum condition at continuity points of `ŷ`.
* `PiecewiseMaxPrinciple.hamiltonian_jump`, `PiecewiseMaxPrinciple.hamiltonian_tendsto`: for a
  constant control set the maximised Hamiltonian is continuous across the jumps of `ŷ`.
* `PiecewiseMaxPrinciple.stationary_right`, `PiecewiseMaxPrinciple.stationary_left`,
  `PiecewiseMaxPrinciple.stationary`: `D_y H = 0` when `ŷ` is uniformly interior.
* `theorem_7_6_piecewise` (vector states, fixed endpoint), `theorem_7_6_piecewise_free` (free
  endpoint, `λ₀ = 1`, `λ(t₁) = 0`), `theorem_7_6_piecewise_mixed` (some components of the
  terminal state fixed, the others free).
* `theorem_7_2_piecewise`, `theorem_7_3_piecewise`: the scalar forms with partial derivatives
  (`PiecewiseMaxPrincipleReal`, `PiecewiseStationaryReal`).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section PiecewiseNecessity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {fx : ℝ → E → F → E →L[ℝ] ℝ}
  {gx : ℝ → E → F → E →L[ℝ] E} {Y : ℝ → Set F} {T : ℝ} {xh : ℝ → E} {yh : ℝ → F} {lam0 : ℝ}
  {lam : ℝ → E}

/-- The maximum condition ((7.13), (7.15)) at a continuity point of `ŷ`. -/
theorem PiecewiseMaxPrinciple.at_continuity
    (h : PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hy : ContinuousAt yh t) {v : F} (hv : ∀ᶠ s in 𝓝[>] t, v ∈ Y s) :
    lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v) ≤
      lam0 * f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)) :=
  h.max_right t ⟨ht.1.le, ht.2⟩ _ (hy.tendsto.mono_left nhdsWithin_le_nhds) v hv

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian `λ₀ f + ⟪λ, g⟫` along a continuous costate and state is jointly continuous in
the approach to a limit of the control. -/
theorem piecewise_hamiltonian_limit (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hlam : ContinuousOn lam (Icc 0 T))
    (hx : ContinuousOn xh (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) {l : Filter ℝ}
    (hl : l ≤ 𝓝[Icc 0 T] t) {u : ℝ → F} {r : F} (hu : Tendsto u l (𝓝 r)) :
    Tendsto (fun s => lam0 * f s (xh s) (u s) + inner ℝ (lam s) (g s (xh s) (u s))) l
      (𝓝 (lam0 * f t (xh t) r + inner ℝ (lam t) (g t (xh t) r))) := by
  have hc : Continuous fun q : E × ℝ × E × F =>
      lam0 * f q.2.1 q.2.2.1 q.2.2.2 + inner ℝ q.1 (g q.2.1 q.2.2.1 q.2.2.2) := by
    have h1 := hf.comp (continuous_snd (X := E) (Y := ℝ × E × F))
    have h2 := hg.comp (continuous_snd (X := E) (Y := ℝ × E × F))
    exact (continuous_const.mul h1).add (continuous_fst.inner h2)
  have h1 : Tendsto lam l (𝓝 (lam t)) := (hlam t ht).mono_left hl
  have h2 : Tendsto xh l (𝓝 (xh t)) := (hx t ht).mono_left hl
  have h3 : Tendsto (fun s : ℝ => s) l (𝓝 t) := hl.trans nhdsWithin_le_nhds
  exact (hc.tendsto (lam t, t, xh t, r)).comp (h1.prodMk_nhds (h3.prodMk_nhds
    (h2.prodMk_nhds hu)))

/-- **No jump of the maximised Hamiltonian** (Weierstrass–Erdmann corner condition): for a
constant control set `Y`, `H(t, x̂, ŷ(t⁻), λ) = H(t, x̂, ŷ(t⁺), λ)`, and this common value is the
supremum of `H(t, x̂(t), ·, λ(t))` over `Y`. -/
theorem PiecewiseMaxPrinciple.hamiltonian_jump {Y : Set F}
    (h : PiecewiseMaxPrinciple f g fx gx (fun _ => Y) T xh yh lam0 lam)
    (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hY : ∀ t ∈ Icc 0 T, yh t ∈ Y)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {l r : F} (hl : Tendsto yh (𝓝[<] t) (𝓝 l))
    (hr : Tendsto yh (𝓝[>] t) (𝓝 r)) :
    lam0 * f t (xh t) l + inner ℝ (lam t) (g t (xh t) l) =
        lam0 * f t (xh t) r + inner ℝ (lam t) (g t (xh t) r) ∧
      IsLUB ((fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) '' Y)
        (lam0 * f t (xh t) r + inner ℝ (lam t) (g t (xh t) r)) := by
  set H : F → ℝ := fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v) with hH
  have hHc : Continuous H := by
    have h1 := hf.comp (by fun_prop : Continuous fun v : F => (t, xh t, v))
    have h2 := hg.comp (by fun_prop : Continuous fun v : F => (t, xh t, v))
    exact (continuous_const.mul h1).add (continuous_const.inner h2)
  have hmr : ∀ v ∈ Y, H v ≤ H r := fun v hv =>
    h.max_right t ⟨ht.1.le, ht.2⟩ r hr v (Eventually.of_forall fun _ => hv)
  have hml : ∀ v ∈ Y, H v ≤ H l := fun v hv =>
    h.max_left t ⟨ht.1, ht.2.le⟩ l hl v (Eventually.of_forall fun _ => hv)
  have hyr : ∀ᶠ s in 𝓝[>] t, yh s ∈ Y := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs using hY s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩
  have hyl : ∀ᶠ s in 𝓝[<] t, yh s ∈ Y := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs using hY s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
  have hlr : H l ≤ H r :=
    le_of_tendsto ((hHc.tendsto l).comp hl) (hyl.mono fun s hs => hmr _ hs)
  have hrl : H r ≤ H l :=
    le_of_tendsto ((hHc.tendsto r).comp hr) (hyr.mono fun s hs => hml _ hs)
  refine ⟨le_antisymm hlr hrl, ?_, fun b hb => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hmr v hv
  · exact le_of_tendsto ((hHc.tendsto r).comp hr)
      (hyr.mono fun s hs => hb (mem_image_of_mem _ hs))

/-- The Hamiltonian along the optimal pair, `s ↦ H(s, x̂(s), ŷ(s), λ(s))`, has a (two-sided)
limit at every `t ∈ (0, T)`, also at the jumps of `ŷ`: the supremum of `H(t, x̂(t), ·, λ(t))`
over the constant control set. -/
theorem PiecewiseMaxPrinciple.hamiltonian_tendsto {Y : Set F}
    (h : PiecewiseMaxPrinciple f g fx gx (fun _ => Y) T xh yh lam0 lam)
    (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hx : ContinuousOn xh (Icc 0 T))
    (hyh : PiecewiseCont yh 0 T) (hY : ∀ t ∈ Icc 0 T, yh t ∈ Y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ m, IsLUB ((fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) '' Y) m ∧
      Tendsto (fun s => lam0 * f s (xh s) (yh s) + inner ℝ (lam s) (g s (xh s) (yh s)))
        (𝓝[≠] t) (𝓝 m) := by
  obtain ⟨r, hr⟩ := hyh.2.1 t ⟨ht.1.le, ht.2⟩
  obtain ⟨l, hl⟩ := hyh.2.2 t ⟨ht.1, ht.2.le⟩
  obtain ⟨heq, hlub⟩ := h.hamiltonian_jump hf hg hY ht hl hr
  refine ⟨_, hlub, ?_⟩
  have hn : 𝓝 t ≤ 𝓝[Icc 0 T] t :=
    nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2) |>.symm.le
  have h1 := piecewise_hamiltonian_limit (lam0 := lam0) hf hg h.cont hx
    (Ioo_subset_Icc_self ht) (nhdsWithin_le_nhds.trans hn) hr
  have h2 := piecewise_hamiltonian_limit (lam0 := lam0) hf hg h.cont hx
    (Ioo_subset_Icc_self ht) (nhdsWithin_le_nhds.trans hn) hl
  rw [heq] at h2
  rw [← Iio_union_Ioi, nhdsWithin_union]
  exact h2.sup h1

variable [NormedSpace ℝ F]

/-- Stationarity `D_y H = 0` ((7.13), (7.25)) at the right limit of a uniformly interior `ŷ`. -/
theorem PiecewiseMaxPrinciple.stationary_right
    (h : PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam) {ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) {t : ℝ} (ht : t ∈ Ico 0 T) {r : F}
    (hr : Tendsto yh (𝓝[>] t) (𝓝 r)) {fy : F →L[ℝ] ℝ} {gy : F →L[ℝ] E}
    (hfy : HasFDerivAt (fun v => f t (xh t) v) fy r)
    (hgy : HasFDerivAt (fun v => g t (xh t) v) gy r) (w : F) :
    lam0 * fy w + inner ℝ (lam t) (gy w) = 0 := by
  have hmax : IsLocalMax (fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) r := by
    filter_upwards [Metric.ball_mem_nhds r (half_pos hρ)] with v hv
    refine h.max_right t ht r hr v ?_
    filter_upwards [hr.eventually (Metric.ball_mem_nhds r (half_pos hρ)), Ioo_mem_nhdsGT ht.2]
      with s hs hsT
    refine hint s ⟨ht.1.trans hsT.1.le, hsT.2.le⟩ ?_
    have h1 : dist v r < ρ / 2 := hv
    have h2 : dist (yh s) r < ρ / 2 := hs
    rw [Metric.mem_ball]
    linarith [dist_triangle v r (yh s), dist_comm r (yh s)]
  have hd := (hfy.const_mul lam0).add ((hasFDerivAt_const (lam t) r).inner ℝ hgy)
  have := congrArg (fun L : F →L[ℝ] ℝ => L w) (hmax.hasFDerivAt_eq_zero hd)
  simpa using this

/-- Stationarity at the left limit of a uniformly interior `ŷ`. -/
theorem PiecewiseMaxPrinciple.stationary_left
    (h : PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam) {ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) {t : ℝ} (ht : t ∈ Ioc 0 T) {l : F}
    (hl : Tendsto yh (𝓝[<] t) (𝓝 l)) {fy : F →L[ℝ] ℝ} {gy : F →L[ℝ] E}
    (hfy : HasFDerivAt (fun v => f t (xh t) v) fy l)
    (hgy : HasFDerivAt (fun v => g t (xh t) v) gy l) (w : F) :
    lam0 * fy w + inner ℝ (lam t) (gy w) = 0 := by
  have hmax : IsLocalMax (fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) l := by
    filter_upwards [Metric.ball_mem_nhds l (half_pos hρ)] with v hv
    refine h.max_left t ht l hl v ?_
    filter_upwards [hl.eventually (Metric.ball_mem_nhds l (half_pos hρ)), Ioo_mem_nhdsLT ht.1]
      with s hs hsT
    refine hint s ⟨hsT.1.le, hsT.2.le.trans ht.2⟩ ?_
    have h1 : dist v l < ρ / 2 := hv
    have h2 : dist (yh s) l < ρ / 2 := hs
    rw [Metric.mem_ball]
    linarith [dist_triangle v l (yh s), dist_comm l (yh s)]
  have hd := (hfy.const_mul lam0).add ((hasFDerivAt_const (lam t) l).inner ℝ hgy)
  have := congrArg (fun L : F →L[ℝ] ℝ => L w) (hmax.hasFDerivAt_eq_zero hd)
  simpa using this

/-- Stationarity at a continuity point of a uniformly interior `ŷ`. -/
theorem PiecewiseMaxPrinciple.stationary
    (h : PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam) {ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hy : ContinuousAt yh t) {fy : F →L[ℝ] ℝ} {gy : F →L[ℝ] E}
    (hfy : HasFDerivAt (fun v => f t (xh t) v) fy (yh t))
    (hgy : HasFDerivAt (fun v => g t (xh t) v) gy (yh t)) (w : F) :
    lam0 * fy w + inner ℝ (lam t) (gy w) = 0 :=
  h.stationary_right hρ hint ⟨ht.1.le, ht.2⟩ (hy.tendsto.mono_left nhdsWithin_le_nhds) hfy hgy w

omit [FiniteDimensional ℝ E] in
/-- With a free endpoint the problem is normal: transversality for `C = 0` gives `λ(T) = 0`. -/
theorem piecewise_free_normal (h01 : lam0 = 0 ∨ lam0 = 1) (hnt : lam0 ≠ 0 ∨ lam T ≠ 0)
    (htr : ∀ u, inner ℝ (lam T) u = 0) : lam0 = 1 ∧ lam T = 0 := by
  have h0 : lam T = 0 := inner_self_eq_zero.1 (htr (lam T))
  rcases hnt with h | h
  · exact ⟨h01.resolve_left h, h0⟩
  · exact absurd h0 h

end PiecewiseNecessity

section PiecewiseTheorem76

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Df : ℝ → E × F → E × F →L[ℝ] ℝ}
  {Dg : ℝ → E × F → E × F →L[ℝ] E} {Y : ℝ → Set F} {x0 : E} {T : ℝ} {xh : ℝ → E} {yh : ℝ → F}

/-- Stationarity of the Hamiltonian in the control at both one-sided limits of `ŷ` (at a
continuity point both are `D_y H(t, x̂, ŷ(t), λ) = 0`), for data with derivatives `Df, Dg` in
`(x, y)`. -/
def PiecewiseStationary (Df : ℝ → E × F → E × F →L[ℝ] ℝ) (Dg : ℝ → E × F → E × F →L[ℝ] E)
    (T : ℝ) (xh : ℝ → E) (yh : ℝ → F) (lam0 : ℝ) (lam : ℝ → E) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) → ∀ w,
    lam0 * Df t (xh t, r) (0, w) + inner ℝ (lam t) (Dg t (xh t, r) (0, w)) = 0) ∧
  ∀ t ∈ Ioc 0 T, ∀ l, Tendsto yh (𝓝[<] t) (𝓝 l) → ∀ w,
    lam0 * Df t (xh t, l) (0, w) + inner ℝ (lam t) (Dg t (xh t, l) (0, w)) = 0

/-- **Theorem 7.6 for piecewise-continuous controls, general terminal condition** (Acemoglu, MS
p. 272, corrected with `λ₀`): `f, g` of class `C¹` in `(x, y)`; `(x̂, ŷ)` optimal among admissible
pairs with piecewise-continuous controls and `C x(T) = C x̂(T)`. Then there are `λ₀ ∈ {0, 1}` and a
costate `λ`, not both zero at `T`, with `λ(T) ⊥ ker C`, the maximum condition and `λ̇ = −D_x H`
(`PiecewiseMaxPrinciple`), and `D_y H = 0` if `ŷ` is uniformly interior. -/
theorem theorem_7_6_piecewise_general {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    (hf : fritzJohn_C1 f Df) (hg : fritzJohn_C1 g Dg) (hT : 0 ≤ T) (C : E →L[ℝ] E1)
    (had : PiecewiseAdmissible g Y x0 T xh yh)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y → C (x T) = C (xh T) →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ u, C u = 0 → inner ℝ (lam T) u = 0) ∧
      PiecewiseMaxPrinciple f g
        (fun t x y => (Df t (x, y)).comp (ContinuousLinearMap.inl ℝ E F))
        (fun t x y => (Dg t (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) Y T xh yh lam0 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationary Df Dg T xh yh lam0 lam) := by
  have hcf : Continuous fun L : E × F →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inl ℝ E F) := by
    fun_prop
  have hcg : Continuous fun L : E × F →L[ℝ] E => L.comp (ContinuousLinearMap.inl ℝ E F) := by
    fun_prop
  have hfx : ∀ t x y, HasFDerivAt (fun x => f t x y)
      ((Df t (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x := fun t x y =>
    HasFDerivAt.comp (g := fun q : E × F => f t q.1 q.2) (f := fun x => (x, y)) x
      (hf.1 t (x, y)) (hasFDerivAt_prodMk_left x y)
  have hgx : ∀ t x y, HasFDerivAt (fun x => g t x y)
      ((Dg t (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x := fun t x y =>
    HasFDerivAt.comp (g := fun q : E × F => g t q.1 q.2) (f := fun x => (x, y)) x
      (hg.1 t (x, y)) (hasFDerivAt_prodMk_left x y)
  obtain ⟨lam0, lam, h01, hnt, htr, hP⟩ := piecewise_maxPrinciple hf.2.1 hg.2.1 hfx hgx
    (hcf.comp hf.2.2) (hcg.comp hg.2.2) hT C had hopt
  refine ⟨lam0, lam, h01, hnt, htr, hP, ?_⟩
  rintro ⟨ρ, hρ, hint⟩
  have hfy : ∀ t v, HasFDerivAt (fun v => f t (xh t) v)
      ((Df t (xh t, v)).comp (ContinuousLinearMap.inr ℝ E F)) v := fun t v =>
    HasFDerivAt.comp (g := fun q : E × F => f t q.1 q.2) (f := fun v => (xh t, v)) v
      (hf.1 t (xh t, v)) (hasFDerivAt_prodMk_right (xh t) v)
  have hgy : ∀ t v, HasFDerivAt (fun v => g t (xh t) v)
      ((Dg t (xh t, v)).comp (ContinuousLinearMap.inr ℝ E F)) v := fun t v =>
    HasFDerivAt.comp (g := fun q : E × F => g t q.1 q.2) (f := fun v => (xh t, v)) v
      (hg.1 t (xh t, v)) (hasFDerivAt_prodMk_right (xh t) v)
  exact ⟨fun t ht r hr w => hP.stationary_right hρ hint ht hr (hfy t r) (hgy t r) w,
    fun t ht l hl w => hP.stationary_left hρ hint ht hl (hfy t l) (hgy t l) w⟩

/-- **Theorem 7.6 for piecewise-continuous controls** (Acemoglu, MS p. 272; fixed terminal state
`x(t₁) = x₁`, vector states): `λ₀ ∈ {0, 1}`, `(λ₀, λ(t₁)) ≠ 0`, the maximum condition,
`λ̇ = −D_x H` off the jumps, and `D_y H = 0` for a uniformly interior `ŷ`. -/
theorem theorem_7_6_piecewise (hf : fritzJohn_C1 f Df) (hg : fritzJohn_C1 g Dg) (hT : 0 ≤ T)
    {x1 : E} (had : PiecewiseAdmissible g Y x0 T xh yh) (hx1 : xh T = x1)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y → x T = x1 →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      PiecewiseMaxPrinciple f g
        (fun t x y => (Df t (x, y)).comp (ContinuousLinearMap.inl ℝ E F))
        (fun t x y => (Dg t (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) Y T xh yh lam0 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationary Df Dg T xh yh lam0 lam) := by
  obtain ⟨lam0, lam, h01, hnt, -, hP, hs⟩ := theorem_7_6_piecewise_general hf hg hT
    (ContinuousLinearMap.id ℝ E) had fun x y hxy hC => hopt x y hxy (by simpa [hx1] using hC)
  exact ⟨lam0, lam, h01, hnt, hP, hs⟩

/-- **Free terminal state**, vector form of Theorem 7.3 for piecewise-continuous controls: the
problem is normal, `λ₀ = 1` and `λ(t₁) = 0`. -/
theorem theorem_7_6_piecewise_free (hf : fritzJohn_C1 f Df) (hg : fritzJohn_C1 g Dg) (hT : 0 ≤ T)
    (had : PiecewiseAdmissible g Y x0 T xh yh)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ lam : ℝ → E, lam T = 0 ∧ PiecewiseMaxPrinciple f g
        (fun t x y => (Df t (x, y)).comp (ContinuousLinearMap.inl ℝ E F))
        (fun t x y => (Dg t (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) Y T xh yh 1 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationary Df Dg T xh yh 1 lam) := by
  obtain ⟨lam0, lam, h01, hnt, htr, hP, hs⟩ := theorem_7_6_piecewise_general hf hg hT
    (0 : E →L[ℝ] ℝ) had fun x y hxy _ => hopt x y hxy
  obtain ⟨rfl, h0⟩ := piecewise_free_normal h01 hnt fun u => htr u rfl
  exact ⟨lam, h0, hP, hs⟩

/-- **Mixed terminal condition**: the components of `x(t₁)` in a subspace `K` are fixed, those in
`Kᗮ` are free. Then `λ(t₁) ∈ K`: the costates of the free components vanish at `t₁`. -/
theorem theorem_7_6_piecewise_mixed (hf : fritzJohn_C1 f Df) (hg : fritzJohn_C1 g Dg)
    (hT : 0 ≤ T) (K : Submodule ℝ E) (had : PiecewiseAdmissible g Y x0 T xh yh)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y → x T - xh T ∈ Kᗮ →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧ lam T ∈ K ∧
      PiecewiseMaxPrinciple f g
        (fun t x y => (Df t (x, y)).comp (ContinuousLinearMap.inl ℝ E F))
        (fun t x y => (Dg t (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) Y T xh yh lam0 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationary Df Dg T xh yh lam0 lam) := by
  obtain ⟨lam0, lam, h01, hnt, htr, hP, hs⟩ := theorem_7_6_piecewise_general hf hg hT
    K.orthogonalProjectionOnto had fun x y hxy hC => hopt x y hxy (by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, hC, sub_self])
  refine ⟨lam0, lam, h01, hnt, ?_, hP, hs⟩
  rw [← K.orthogonal_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact htr u (Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hu)

end PiecewiseTheorem76

section PiecewiseScalar

variable {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {Y : ℝ → Set ℝ} {x0 T : ℝ} {xh yh : ℝ → ℝ}

section PiecewiseMaxPrincipleRealDef

variable (f g fx gx : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (T : ℝ)
  (xh yh : ℝ → ℝ) (lam0 : ℝ) (lam : ℝ → ℝ)

/-- The scalar necessary conditions in partial-derivative form for a piecewise-continuous `ŷ`,
`H = λ₀ f + λ g`: continuous costate, `λ̇ = −(λ₀ f_x + λ g_x)` ((7.10), (7.14)) at the continuity
points of `ŷ`, and at every one-sided limit `y* = ŷ(t⁺), ŷ(t⁻)` the maximum condition (7.15). -/
structure PiecewiseMaxPrincipleReal : Prop where
  cont : ContinuousOn lam (Icc 0 T)
  adj : ∀ t ∈ Ioo 0 T, ContinuousAt yh t →
    HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t
  max_right : ∀ t ∈ Ico 0 T, ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) → ∀ v, (∀ᶠ s in 𝓝[>] t, v ∈ Y s) →
    lam0 * f t (xh t) v + lam t * g t (xh t) v ≤ lam0 * f t (xh t) r + lam t * g t (xh t) r
  max_left : ∀ t ∈ Ioc 0 T, ∀ l, Tendsto yh (𝓝[<] t) (𝓝 l) → ∀ v, (∀ᶠ s in 𝓝[<] t, v ∈ Y s) →
    lam0 * f t (xh t) v + lam t * g t (xh t) v ≤ lam0 * f t (xh t) l + lam t * g t (xh t) l

end PiecewiseMaxPrincipleRealDef

/-- The scalar form of the general maximum principle. -/
theorem PiecewiseMaxPrinciple.real {lam0 : ℝ} {lam : ℝ → ℝ}
    (h : PiecewiseMaxPrinciple f g (fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (fx t x y))
      (fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (gx t x y)) Y T xh yh lam0 lam) :
    PiecewiseMaxPrincipleReal f g fx gx Y T xh yh lam0 lam := by
  refine ⟨h.cont, fun t ht hy => (h.adj t ht hy).congr_deriv ?_, fun t ht r hr v hv => ?_,
    fun t ht r hr v hv => ?_⟩
  · refine ext_inner_right ℝ fun w => ?_
    rw [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.adjoint_inner_left]
    simp only [finiteHorizon_inner_real, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  · simpa only [finiteHorizon_inner_real] using h.max_right t ht r hr v hv
  · simpa only [finiteHorizon_inner_real] using h.max_left t ht r hr v hv

/-- The scalar stationarity conditions `λ₀ f_y + λ g_y = 0` ((7.9), (7.13)) at both one-sided
limits of `ŷ`. -/
def PiecewiseStationaryReal (fy gy : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (xh yh : ℝ → ℝ) (lam0 : ℝ)
    (lam : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) →
    lam0 * fy t (xh t) r + lam t * gy t (xh t) r = 0) ∧
  ∀ t ∈ Ioc 0 T, ∀ l, Tendsto yh (𝓝[<] t) (𝓝 l) →
    lam0 * fy t (xh t) l + lam t * gy t (xh t) l = 0

/-- The scalar problem with terminal condition `c x(T) = c x̂(T)` (`c = 1` fixed, `c = 0` free). -/
theorem piecewise_real_general (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hT : 0 ≤ T) (c : ℝ) (had : PiecewiseAdmissible g Y x0 T xh yh)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y → c * x T = c * xh T →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ u, c * u = 0 → inner ℝ (lam T) u = 0) ∧
      PiecewiseMaxPrincipleReal f g fx gx Y T xh yh lam0 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationaryReal fy gy T xh yh lam0 lam) := by
  have hts : Continuous fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a := by
    have h : (fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a) =
        fun a : ℝ => a • ContinuousLinearMap.id ℝ ℝ := by
      funext a; ext; simp
    rw [h]
    fun_prop
  obtain ⟨lam0, lam, h01, hnt, htr, hP⟩ := piecewise_maxPrinciple (f := f) (g := g)
    (fx := fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (fx t x y))
    (gx := fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (gx t x y)) hf.2.2.1 hg.2.2.1
    (fun t x y => (hf.1 t x y).hasFDerivAt) (fun t x y => (hg.1 t x y).hasFDerivAt)
    (hts.comp hf.2.2.2.1) (hts.comp hg.2.2.2.1) hT (c • ContinuousLinearMap.id ℝ ℝ) had
    fun x y hxy hC => hopt x y hxy (by simpa using hC)
  refine ⟨lam0, lam, h01, hnt, fun u hu => htr u (by simpa using hu), hP.real, ?_⟩
  rintro ⟨ρ, hρ, hint⟩
  refine ⟨fun t ht r hr => ?_, fun t ht l hl => ?_⟩
  · have := hP.stationary_right hρ hint ht hr (hf.2.1 t (xh t) r).hasFDerivAt
      (hg.2.1 t (xh t) r).hasFDerivAt 1
    simpa [finiteHorizon_inner_real, mul_comm] using this
  · have := hP.stationary_left hρ hint ht hl (hf.2.1 t (xh t) l).hasFDerivAt
      (hg.2.1 t (xh t) l).hasFDerivAt 1
    simpa [finiteHorizon_inner_real, mul_comm] using this

/-- **Theorem 7.2 for piecewise-continuous controls** (Acemoglu, MS p. 265, corrected with
`λ₀`): fixed terminal state, `ŷ` optimal among piecewise-continuous competitors. -/
theorem theorem_7_2_piecewise (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hT : 0 ≤ T) {x1 : ℝ} (had : PiecewiseAdmissible g Y x0 T xh yh) (hx1 : xh T = x1)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y → x T = x1 →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      PiecewiseMaxPrincipleReal f g fx gx Y T xh yh lam0 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationaryReal fy gy T xh yh lam0 lam) := by
  obtain ⟨lam0, lam, h01, hnt, -, hP, hs⟩ := piecewise_real_general hf hg hT 1 had
    fun x y hxy hC => hopt x y hxy (by simpa [hx1] using hC)
  exact ⟨lam0, lam, h01, hnt, hP, hs⟩

/-- **Theorem 7.3 for piecewise-continuous controls** (Acemoglu, the Maximum Principle, MS
p. 268): free terminal state, any control sets `Y(t)`; `λ₀ = 1`, `λ(t₁) = 0`, the maximum
condition over the values that stay feasible near `t` (all of `Y` if it is constant), (7.14) off
the jumps, and (7.13) if `ŷ` is uniformly interior. -/
theorem theorem_7_3_piecewise (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hT : 0 ≤ T) (had : PiecewiseAdmissible g Y x0 T xh yh)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ lam : ℝ → ℝ, lam T = 0 ∧ PiecewiseMaxPrincipleReal f g fx gx Y T xh yh 1 lam ∧
      ((∃ ρ > 0, ∀ t ∈ Icc 0 T, Metric.ball (yh t) ρ ⊆ Y t) →
        PiecewiseStationaryReal fy gy T xh yh 1 lam) := by
  obtain ⟨lam0, lam, h01, hnt, htr, hP, hs⟩ := piecewise_real_general hf hg hT 0 had
    fun x y hxy _ => hopt x y hxy
  obtain ⟨rfl, h0⟩ := piecewise_free_normal h01 hnt fun u => htr u (zero_mul u)
  exact ⟨lam, h0, hP, hs⟩

end PiecewiseScalar

end Acemoglu.OptimalControl
