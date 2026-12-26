/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.NecessaryConditions
import EulerTransversality.GrowthModel

/-! # Sufficiency: Mangasarian and Arrow (Acemoglu, §7.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.2 (MS pp. 268–273). General
(inner-product state space `E`, normed control space `F`) machinery behind Theorems 7.4, 7.5,
7.7, 7.8 and Exercises 7.2, 7.7, 7.8, with the boundary term `⟪λ(t₁), x(t₁) − x̂(t₁)⟫` kept, so
that free (`λ(t₁) = 0`) and fixed (`x(t₁) = x̂(t₁)`) terminal states are both covered.

* `finiteHorizon_sufficiency_core`: the integration by parts (7.17)–(7.20) of the proof of
  Theorem 7.5, as a one-sided FTC (only the competitor's payoff needs to be integrable).
* `finiteHorizon_concave_le`, `finiteHorizon_strictConcave_lt`: tangent-plane inequalities for
  (strictly) concave differentiable functions (via
  `DPExtensions.EulerTransversality.concave_tangent`).
* `finiteHorizon_envelope`, `finiteHorizon_envelope_strict`, `finiteHorizon_envelope_hasFDerivAt`:
  the envelope step of Arrow's theorem (first line of (7.18)) and Exercise 7.2: a concave `M`
  touching a differentiable `h ≤ M` at `x̂` is differentiable there with `M' = h'`.
* `finiteHorizon_mangasarian`, `finiteHorizon_mangasarian_unique`: Mangasarian with boundary
  term, and uniqueness of the pair under strict concavity (competitors with continuous controls).
* `finiteHorizon_arrow`, `finiteHorizon_arrow_unique`: Arrow with boundary term, under the
  maximum condition, and uniqueness of the state path under strict concavity of `M`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integration-by-parts core of the sufficiency proofs (the proof of Theorem 7.5,
(7.17)–(7.20), MS pp. 270–271), with the boundary term kept. If on `(0, t₁)`
`f + ⟪λ, ẋ⟫ ≤ f̂ + ⟪λ, ẋ̂⟫ − ⟪λ̇, x − x̂⟫` and `x(0) = x̂(0)`, then
`∫ f ≤ ∫ f̂ − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. Only the competitor's payoff needs to be integrable. -/
theorem finiteHorizon_sufficiency_core {t1 : ℝ} (ht1 : 0 ≤ t1) {x xh lam lam' gc gh : ℝ → E}
    {fc fh : ℝ → ℝ}
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hx : ∀ t ∈ Icc 0 t1, HasDerivWithinAt x (gc t) (Icc 0 t1) t)
    (hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt xh (gh t) (Icc 0 t1) t) (h0 : x 0 = xh 0)
    (hfc : IntervalIntegrable fc volume 0 t1) (hfh : IntervalIntegrable fh volume 0 t1)
    (hineq : ∀ t ∈ Ioo 0 t1, fc t + inner ℝ (lam t) (gc t) ≤
      fh t + inner ℝ (lam t) (gh t) - inner ℝ (lam' t) (x t - xh t)) :
    ∫ t in (0 : ℝ)..t1, fc t ≤
      (∫ t in (0 : ℝ)..t1, fh t) - inner ℝ (lam t1) (x t1 - xh t1) := by
  have hcont : ContinuousOn (fun t => inner ℝ (lam t) (x t - xh t)) (Icc 0 t1) :=
    ContinuousOn.inner (fun t ht => (hlam t ht).continuousWithinAt)
      (fun t ht => ((hx t ht).sub (hxh t ht)).continuousWithinAt)
  have hderiv : ∀ t ∈ Ioo 0 t1, HasDerivWithinAt (fun t => inner ℝ (lam t) (x t - xh t))
      (inner ℝ (lam t) (gc t - gh t) + inner ℝ (lam' t) (x t - xh t)) (Ioi t) t := by
    intro t ht
    have hn : Icc 0 t1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 := ((hlam t (Ioo_subset_Icc_self ht)).hasDerivAt hn)
    have h2 := (((hx t (Ioo_subset_Icc_self ht)).sub (hxh t (Ioo_subset_Icc_self ht))).hasDerivAt
      hn)
    exact (h1.inner ℝ h2).hasDerivWithinAt
  have hint : IntegrableOn (fun t => fh t - fc t) (Icc 0 t1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).1 (hfh.sub hfc)
  have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht1 hcont hderiv hint
    (fun t ht => by
      have := hineq t ht
      rw [inner_sub_right]
      linarith)
  rw [intervalIntegral.integral_sub hfh hfc, h0, sub_self, inner_zero_right, sub_zero] at this
  linarith

/-- A concave function lies below its tangent plane (normed-space version of
`DPExtensions.EulerTransversality.concave_tangent`, which it uses on the segment `[p, q]`): if
`Φ` is concave on `S ∋ p, q` and differentiable at `p`, then `Φ q ≤ Φ p + Φ'(p)(q − p)`. -/
theorem finiteHorizon_concave_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {Φ : V → ℝ} {L : V →L[ℝ] ℝ} {p q : V} (hconc : ConcaveOn ℝ S Φ) (hp : p ∈ S)
    (hq : q ∈ S) (hd : HasFDerivAt Φ L p) : Φ q ≤ Φ p + L (q - p) := by
  set ℓ : ℝ →ᵃ[ℝ] V := AffineMap.lineMap p q
  have hc := hconc.comp_affineMap ℓ
  have hd0 : HasFDerivAt Φ L (ℓ 0) := by
    simp only [ℓ, AffineMap.lineMap_apply_zero]
    exact hd
  have hd' : HasDerivAt (Φ ∘ ℓ) (L (q - p)) 0 :=
    hd0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have h0 : (0 : ℝ) ∈ ⇑ℓ ⁻¹' S := by simpa [ℓ] using hp
  have h1 : (1 : ℝ) ∈ ⇑ℓ ⁻¹' S := by simpa [ℓ] using hq
  have := DPExtensions.EulerTransversality.concave_tangent hc h0 h1 hd'
  simpa [ℓ] using this

/-- Strict version of `finiteHorizon_concave_le`: for a strictly concave `Φ` and `q ≠ p`,
`Φ q < Φ p + Φ'(p)(q − p)`. -/
theorem finiteHorizon_strictConcave_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {Φ : V → ℝ} {L : V →L[ℝ] ℝ} {p q : V} (hconc : StrictConcaveOn ℝ S Φ)
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hd : HasFDerivAt Φ L p) :
    Φ q < Φ p + L (q - p) := by
  have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ S :=
    hconc.1 hp hq (by norm_num) (by norm_num) (by norm_num)
  have hs := hconc.2 hp hq hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hle := finiteHorizon_concave_le hconc.concaveOn hp hm hd
  have hmp : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q - p = (1 / 2 : ℝ) • (q - p) := by module
  rw [hmp, L.map_smul, smul_eq_mul] at hle
  simp only [smul_eq_mul] at hs
  linarith

/-- The envelope step of Arrow's theorem (the first line of (7.18), MS p. 270, corrected): if
`M` is concave, `M ≥ h` and `M(x̂) = h(x̂)` (the control attains the maximum at `x̂`), and `h`
is differentiable at `x̂`, then `h'(x̂)` is a supergradient of `M` at `x̂`:
`M x ≤ M x̂ + h'(x̂)(x − x̂)`. -/
theorem finiteHorizon_envelope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M h : V → ℝ} {L : V →L[ℝ] ℝ} {xh : V} (hconc : ConcaveOn ℝ univ M)
    (hge : ∀ x, h x ≤ M x) (heq : M xh = h xh) (hd : HasFDerivAt h L xh) (x : V) :
    M x ≤ M xh + L (x - xh) := by
  set d := x - xh with hddef
  have hφ : HasDerivAt (fun s : ℝ => h (xh - s • d)) (L (-d)) 0 := by
    have hl : HasDerivAt (fun s : ℝ => xh - s • d) (-d) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_sub xh
    have hd0 : HasFDerivAt h L (xh - (0 : ℝ) • d) := by simpa using hd
    exact hd0.comp_hasDerivAt (0 : ℝ) hl
  have hlim := hφ.tendsto_slope_zero_right
  have hlim' : Tendsto (fun s : ℝ => -(s⁻¹ • (h (xh - (0 + s) • d) - h (xh - (0 : ℝ) • d))))
      (𝓝[>] 0) (𝓝 (L d)) := by
    have := hlim.neg
    simpa [L.map_neg] using this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      M x - M xh ≤ -(s⁻¹ • (h (xh - (0 + s) • d) - h (xh - (0 : ℝ) • d))) := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs : 0 < s := hs
    set z := xh - s • d
    have hx : x = xh + d := by simp [d]
    have hcomb : (1 / (1 + s)) • z + (s / (1 + s)) • x = xh := by
      rw [hx]
      simp only [z, smul_sub, smul_add, smul_smul]
      have h1 : 1 / (1 + s) * s = s / (1 + s) := by ring
      rw [h1]
      have h2 : (1 / (1 + s)) • xh + (s / (1 + s)) • xh = xh := by
        rw [← add_smul]
        have : 1 / (1 + s) + s / (1 + s) = 1 := by field_simp
        rw [this, one_smul]
      calc (1 / (1 + s)) • xh - (s / (1 + s)) • d + ((s / (1 + s)) • xh + (s / (1 + s)) • d)
          = (1 / (1 + s)) • xh + (s / (1 + s)) • xh := by abel
        _ = xh := h2
    have hc := hconc.2 (mem_univ z) (mem_univ x) (by positivity : (0 : ℝ) ≤ 1 / (1 + s))
      (by positivity : (0 : ℝ) ≤ s / (1 + s)) (by field_simp)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hz := hge z
    simp only [zero_add, zero_smul, sub_zero, smul_eq_mul]
    rw [← heq]
    have key : s * (M x - M xh) ≤ M xh - h z := by
      have h3 : 1 / (1 + s) * M z + s / (1 + s) * M x ≤ M xh := hc
      have h4 : M z + s * M x ≤ (1 + s) * M xh := by
        have h5 : (1 + s) * (1 / (1 + s) * M z + s / (1 + s) * M x) = M z + s * M x := by
          field_simp
        nlinarith
      nlinarith
    rw [show -(s⁻¹ * (h z - M xh)) = (M xh - h z) / s by field_simp; ring]
    rw [le_div_iff₀ hs]
    linarith
  have := ge_of_tendsto hlim' hev
  linarith

/-- Strict envelope step: if moreover `M` is strictly concave, the supergradient inequality is
strict for `x ≠ x̂`. -/
theorem finiteHorizon_envelope_strict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M h : V → ℝ} {L : V →L[ℝ] ℝ} {xh : V} (hconc : StrictConcaveOn ℝ univ M)
    (hge : ∀ x, h x ≤ M x) (heq : M xh = h xh) (hd : HasFDerivAt h L xh) {x : V}
    (hne : xh ≠ x) : M x < M xh + L (x - xh) := by
  have hs := hconc.2 (mem_univ xh) (mem_univ x) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle := finiteHorizon_envelope hconc.concaveOn hge heq hd
    ((1 / 2 : ℝ) • xh + (1 / 2 : ℝ) • x)
  have hmp : (1 / 2 : ℝ) • xh + (1 / 2 : ℝ) • x - xh = (1 / 2 : ℝ) • (x - xh) := by module
  rw [hmp, L.map_smul, smul_eq_mul] at hle
  simp only [smul_eq_mul] at hs
  linarith

/-- Acemoglu, Exercise 7.2, MS p. 301, corrected: if `M` is concave, `M ≥ H(·, ŷ)` with
equality at `x̂` (the maximum condition) and `H(·, ŷ)` is differentiable at `x̂`, then `M` is
differentiable at `x̂` with the same derivative (the envelope theorem; with (7.14) this gives
`λ̇ = −M_x`). -/
theorem finiteHorizon_envelope_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M h : V → ℝ} {L : V →L[ℝ] ℝ} {xh : V} (hconc : ConcaveOn ℝ univ M)
    (hge : ∀ x, h x ≤ M x) (heq : M xh = h xh) (hd : HasFDerivAt h L xh) :
    HasFDerivAt M L xh := by
  have hd0 := hd
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun k => ?_)) hd
  have hup := finiteHorizon_envelope hconc hge heq hd0 (xh + k)
  have hlo := hge (xh + k)
  rw [add_sub_cancel_left] at hup
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : M (xh + k) - M xh - L k ≤ 0),
    abs_of_nonpos (by linarith : h (xh + k) - h xh - L k ≤ 0)]
  linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Mangasarian sufficiency with boundary term** (general state space `E` with inner product,
control space `F`): under (7.25)–(7.27) (`D_y H = 0`, `λ̇ = −D_x H`, admissibility) and joint
concavity of `H(t, ·, ·, λ(t)) = f + ⟪λ, g⟫` on `E × Y(t)`, every admissible competitor with
integrable payoff satisfies `W(x, y) ≤ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. -/
theorem finiteHorizon_mangasarian {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hHy : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤
      finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) := by
  refine finiteHorizon_sufficiency_core ht1 hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) hf hfh
    fun t ht => ?_
  have htI := Ioo_subset_Icc_self ht
  have hle := finiteHorizon_concave_le (hconc t htI) (p := (xh t, yh t)) (q := (x t, y t))
    ⟨mem_univ _, hadm.2.2 t htI⟩ ⟨mem_univ _, hxy.2.2 t htI⟩ (hH t htI)
  have hsplit : (x t, y t) - (xh t, yh t) = (x t - xh t, 0) + (0, y t - yh t) := by
    ext <;> simp
  rw [hsplit, map_add, hHx t htI, hHy t htI] at hle
  simp only at hle
  linarith

/-- **Mangasarian, strict concavity: uniqueness.** If moreover `H(t, ·, ·, λ(t))` is strictly
concave, `f`, `g` are continuous and `λ̇` is continuous, then any admissible competitor with a
continuous control that does at least as well, `W(x, y) ≥ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`,
coincides with `(x̂, ŷ)` on `[0, t₁]`. -/
theorem finiteHorizon_mangasarian_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hHy : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) ≤
      finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t := by
  set S := Icc (0 : ℝ) t1
  have hxc : ContinuousOn x S := fun t ht => (hxy.2.1 t ht).continuousWithinAt
  have hxhc : ContinuousOn xh S := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam S := fun t ht => (hlam t ht).continuousWithinAt
  have hf1 : ContinuousOn (fun t => f t (x t) (y t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hf0 : ContinuousOn (fun t => f t (xh t) (yh t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  have hg1 : ContinuousOn (fun t => g t (x t) (y t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hg0 : ContinuousOn (fun t => g t (xh t) (yh t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  set H : ℝ → E → F → ℝ := fun t u v => f t u v + inner ℝ (lam t) (g t u v)
  set gap : ℝ → ℝ := fun t => H t (xh t) (yh t) - inner ℝ (lam' t) (x t - xh t) - H t (x t) (y t)
  have hgapc : ContinuousOn gap S := by
    have h1 : ContinuousOn (fun t => H t (xh t) (yh t)) S :=
      hf0.add (hlc.inner hg0)
    have h2 : ContinuousOn (fun t => H t (x t) (y t)) S :=
      hf1.add (hlc.inner hg1)
    exact (h1.sub (hlam'c.inner (hxc.sub hxhc))).sub h2
  have hgap : ∀ t ∈ S, 0 ≤ gap t ∧ ((x t, y t) ≠ (xh t, yh t) → 0 < gap t) := by
    intro t ht
    have hsplit : (x t, y t) - (xh t, yh t) = (x t - xh t, 0) + (0, y t - yh t) := by
      ext <;> simp
    have hle := finiteHorizon_concave_le (hconc t ht).concaveOn (p := (xh t, yh t))
      (q := (x t, y t)) ⟨mem_univ _, hadm.2.2 t ht⟩ ⟨mem_univ _, hxy.2.2 t ht⟩ (hH t ht)
    rw [hsplit, map_add, hHx t ht, hHy t ht] at hle
    simp only at hle
    refine ⟨by simp only [gap, H]; linarith, fun hne => ?_⟩
    have hlt := finiteHorizon_strictConcave_lt (hconc t ht) (p := (xh t, yh t))
      (q := (x t, y t)) ⟨mem_univ _, hadm.2.2 t ht⟩ ⟨mem_univ _, hxy.2.2 t ht⟩ (Ne.symm hne)
      (hH t ht)
    rw [hsplit, map_add, hHx t ht, hHy t ht] at hlt
    simp only at hlt
    simp only [gap, H]
    linarith
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  have hfI := hI hf1
  have hcore := finiteHorizon_sufficiency_core (fc := fun t => f t (x t) (y t) + gap t)
    ht1.le hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) (hfI.add (hI hgapc))
    (hI hf0) (fun t _ => by simp only [gap, H]; linarith)
  rw [intervalIntegral.integral_add hfI (hI hgapc)] at hcore
  intro t₀ ht₀
  by_contra hne
  have hne' : (x t₀, y t₀) ≠ (xh t₀, yh t₀) := fun h => hne (Prod.mk.inj h)
  have hpos := variational_integral_pos ht1 hgapc (fun t ht => (hgap t ht).1) ht₀
    ((hgap t₀ ht₀).2 hne')
  simp only [finiteHorizon_W] at hge
  linarith

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **Arrow sufficiency with boundary term** (general state space `E`, control space `F`;
Theorems 7.5, 7.8 corrected). `M(t, ·)` is any upper bound of `H(t, ·, y, λ(t))` over
`y ∈ Y(t)` (e.g. the maximized Hamiltonian (7.16)) that is concave and is attained by `ŷ(t)`
at `x̂(t)` (the maximum condition, which the book wrongly derives from (7.13)); with
`λ̇ = −H_x(t, x̂, ŷ, λ)`, every admissible competitor with integrable payoff satisfies
`W(x, y) ≤ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. -/
theorem finiteHorizon_arrow {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {M : ℝ → E → ℝ} {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hMge : ∀ t ∈ Icc 0 t1, ∀ u, ∀ v ∈ Y t, f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hMmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤
      finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) := by
  refine finiteHorizon_sufficiency_core ht1 hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) hf hfh
    fun t ht => ?_
  have htI := Ioo_subset_Icc_self ht
  have henv := finiteHorizon_envelope (hMconc t htI)
    (fun u => hMge t htI u (yh t) (hadm.2.2 t htI)) (hMmax t htI) (hH t htI) (x t)
  rw [hHx t htI, hMmax t htI] at henv
  have := hMge t htI (x t) (y t) (hxy.2.2 t htI)
  linarith

omit [NormedSpace ℝ F] in
/-- **Arrow, strict concavity: the state path is unique** (Theorems 7.5, 7.8, corrected: the
book also claims uniqueness of the control, which fails, `theorem_7_5_printed_false`). If
`M(t, ·)` is strictly concave, `f`, `g` continuous and `λ̇` continuous, every admissible
competitor with a continuous control that does at least as well has `x = x̂` on `[0, t₁]`. -/
theorem finiteHorizon_arrow_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {M : ℝ → E → ℝ} {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hMge : ∀ t ∈ Icc 0 t1, ∀ u, ∀ v ∈ Y t, f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hMmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) ≤
      finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t := by
  set S := Icc (0 : ℝ) t1
  have hxc : ContinuousOn x S := fun t ht => (hxy.2.1 t ht).continuousWithinAt
  have hxhc : ContinuousOn xh S := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam S := fun t ht => (hlam t ht).continuousWithinAt
  have hf1 : ContinuousOn (fun t => f t (x t) (y t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hf0 : ContinuousOn (fun t => f t (xh t) (yh t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  have hg1 : ContinuousOn (fun t => g t (x t) (y t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hg0 : ContinuousOn (fun t => g t (xh t) (yh t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  set H : ℝ → E → F → ℝ := fun t u v => f t u v + inner ℝ (lam t) (g t u v)
  set gap : ℝ → ℝ := fun t => H t (xh t) (yh t) - inner ℝ (lam' t) (x t - xh t) - H t (x t) (y t)
  have hgapc : ContinuousOn gap S :=
    ((hf0.add (hlc.inner hg0)).sub (hlam'c.inner (hxc.sub hxhc))).sub (hf1.add (hlc.inner hg1))
  have hgap : ∀ t ∈ S, 0 ≤ gap t ∧ (x t ≠ xh t → 0 < gap t) := by
    intro t ht
    have hge' := hMge t ht (x t) (y t) (hxy.2.2 t ht)
    have henv := finiteHorizon_envelope (hMconc t ht).concaveOn
      (fun u => hMge t ht u (yh t) (hadm.2.2 t ht)) (hMmax t ht) (hH t ht) (x t)
    rw [hHx t ht, hMmax t ht] at henv
    refine ⟨by simp only [gap, H]; linarith, fun hne => ?_⟩
    have hlt := finiteHorizon_envelope_strict (hMconc t ht)
      (fun u => hMge t ht u (yh t) (hadm.2.2 t ht)) (hMmax t ht) (hH t ht) (Ne.symm hne)
    rw [hHx t ht, hMmax t ht] at hlt
    simp only [gap, H]
    linarith
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  have hcore := finiteHorizon_sufficiency_core (fc := fun t => f t (x t) (y t) + gap t)
    ht1.le hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) ((hI hf1).add (hI hgapc))
    (hI hf0) (fun t _ => by simp only [gap, H]; linarith)
  rw [intervalIntegral.integral_add (hI hf1) (hI hgapc)] at hcore
  intro t₀ ht₀
  by_contra hne
  have hpos := variational_integral_pos ht1 hgapc (fun t ht => (hgap t ht).1) ht₀
    ((hgap t₀ ht₀).2 hne)
  simp only [finiteHorizon_W] at hge
  linarith

end Sufficiency

end Acemoglu.OptimalControl
