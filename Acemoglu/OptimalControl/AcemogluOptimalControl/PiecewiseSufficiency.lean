/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.PiecewiseNecessity
import AcemogluOptimalControl.Sufficiency

/-! # Mangasarian and Arrow with kinked states

Acemoglu, *Introduction to Modern Economic Growth*, Theorems 7.4, 7.5, 7.7, 7.8 (MS pp. 268–273)
in the book's class: the candidate and the competitors have piecewise-continuous controls, so
states and costates may have kinks. First-order conditions are assumed off a finite set only, and
the condition on the control is the variational inequality `D_y H (v − ŷ) ≤ 0` for `v ∈ Y(t)`
(which is `D_y H = 0` in the interior), so corner and bang-bang candidates are covered.

* `piecewise_sufficiency_identity`: the integration by parts (7.17)–(7.20) with kinks.
* `piecewise_mangasarian`, `piecewise_mangasarian_unique`: Mangasarian with the boundary term
  `⟪λ(t₁), x(t₁) − x̂(t₁)⟫`, and uniqueness (state everywhere, control off a finite set).
* `piecewise_arrow`: Arrow, with the maximised Hamiltonian.
* `theorem_7_7_piecewise`, `theorem_7_8_piecewise` (fixed endpoint), `theorem_7_4_piecewise`,
  `theorem_7_5_piecewise` (free endpoint, `λ(t₁) = 0`), for vector states and controls.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section PiecewiseSufficiency

/-- A piecewise-continuous function that is `≤ 0` off a finite set has integral `≤ 0`. -/
theorem piecewise_integral_nonpos {r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hr : PiecewiseCont r a b)
    {S : Finset ℝ} (h : ∀ t ∈ Ioo a b, t ∉ S → r t ≤ 0) : ∫ t in a..b, r t ≤ 0 := by
  have h0 : ∫ t in a..b, (0 : ℝ) = 0 := by simp
  rw [← h0]
  refine intervalIntegral.integral_mono_ae_restrict hab (hr.intervalIntegrable hab) (by simp) ?_
  have hae : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∉ (insert a (insert b S) : Finset ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (Finset.measure_zero _ _))
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htI
  simp only [Finset.mem_insert, not_or] at ht
  exact h t ⟨lt_of_le_of_ne htI.1 (Ne.symm ht.1), lt_of_le_of_ne htI.2 ht.2.1⟩ ht.2.2

/-- If moreover the integral is `≥ 0`, the function vanishes at its continuity points. -/
theorem piecewise_eq_zero_of_integral {r : ℝ → ℝ} {a b : ℝ} (hr : PiecewiseCont r a b)
    {S : Finset ℝ} (h : ∀ t ∈ Ioo a b, t ∉ S → r t ≤ 0) (hI : 0 ≤ ∫ t in a..b, r t) {t : ℝ}
    (ht : t ∈ Ioo a b) (hc : ContinuousAt r t) : r t = 0 := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hR : ∀ s ∈ Ioo a b, ∫ u in a..s, r u = 0 := by
    intro s hs
    have h1 := piecewise_integral_nonpos hs.1.le (hr.mono le_rfl hs.2.le) (S := S)
      fun u hu => h u ⟨hu.1, hu.2.trans hs.2⟩
    have h2 := piecewise_integral_nonpos hs.2.le (hr.mono hs.1.le le_rfl) (S := S)
      fun u hu => h u ⟨hs.1.trans hu.1, hu.2⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      ((hr.mono le_rfl hs.2.le).intervalIntegrable hs.1.le)
      ((hr.mono hs.1.le le_rfl).intervalIntegrable hs.2.le)
    linarith
  have hd := piecewise_hasDerivAt_integral hr ht hc
  have h0 : HasDerivAt (fun s => ∫ u in a..s, r u) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hR s hs
  exact hd.unique h0

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F} {x0 : E}
  {T : ℝ} {xh x lam lam' : ℝ → E} {yh y : ℝ → F}

/-- **Integration by parts with kinks** ((7.17)–(7.20), MS pp. 270–271): with
`r = f + ⟪λ, g⟫ − (f̂ + ⟪λ, ĝ⟫) + ⟪λ̇, x − x̂⟫` along the two pairs,
`W(x, y) − W(x̂, ŷ) + ⟪λ(t₁), x(t₁) − x̂(t₁)⟫ = ∫ r`, and `r` is piecewise continuous. -/
theorem piecewise_sufficiency_identity (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hxy : PiecewiseAdmissible g Y x0 T x y)
    (hlam : ContinuousOn lam (Icc 0 T)) (hlam' : PiecewiseCont lam' 0 T)
    (hd : ∃ S : Finset ℝ, ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t) :
    PiecewiseCont (fun t => (f t (x t) (y t) + inner ℝ (lam t) (g t (x t) (y t))) -
        (f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t))) +
        inner ℝ (lam' t) (x t - xh t)) 0 T ∧
      ∫ t in (0 : ℝ)..T, ((f t (x t) (y t) + inner ℝ (lam t) (g t (x t) (y t))) -
        (f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t))) +
        inner ℝ (lam' t) (x t - xh t)) =
      finiteHorizon_W f T x y - finiteHorizon_W f T xh yh + inner ℝ (lam T) (x T - xh T) := by
  classical
  have f1 := piecewiseCont_field hf hxy.cont hxy.ctrl
  have f2 := piecewiseCont_field hf hh.cont hh.ctrl
  have g1 := piecewiseCont_field hg hxy.cont hxy.ctrl
  have g2 := piecewiseCont_field hg hh.cont hh.ctrl
  have hl := piecewiseCont_of_continuousOn hlam
  have hdx := piecewiseCont_of_continuousOn (hxy.cont.sub hh.cont)
  have hq : PiecewiseCont (fun t => inner ℝ (lam t) (g t (x t) (y t) - g t (xh t) (yh t)) +
      inner ℝ (lam' t) (x t - xh t)) 0 T :=
    ((hl.prod (g1.prod g2)).prod (hlam'.prod hdx)).comp
      (h := fun p : (E × E × E) × E × E => inner ℝ p.1.1 (p.1.2.1 - p.1.2.2) +
        inner ℝ p.2.1 p.2.2) (by fun_prop)
  obtain ⟨S0, h0⟩ := hd
  obtain ⟨S1, h1⟩ := hxy.deriv
  obtain ⟨S2, h2⟩ := hh.deriv
  have hI := piecewise_integral_eq_sub (x := fun t => inner ℝ (lam t) (x t - xh t)) hq
    (hlam.inner (hxy.cont.sub hh.cont)) (S := S0 ∪ (S1 ∪ S2)) (fun t ht hts => by
      simp only [Finset.notMem_union] at hts
      exact (h0 t ht hts.1).inner ℝ ((h1 t ht hts.2.1).sub (h2 t ht hts.2.2)))
    (t := T) ⟨hT, le_rfl⟩
  rw [hxy.init, hh.init, sub_self, inner_zero_right, sub_zero] at hI
  have heq : (fun t => (f t (x t) (y t) + inner ℝ (lam t) (g t (x t) (y t))) -
        (f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t))) +
        inner ℝ (lam' t) (x t - xh t)) = fun t => (f t (x t) (y t) - f t (xh t) (yh t)) +
      (inner ℝ (lam t) (g t (x t) (y t) - g t (xh t) (yh t)) +
      inner ℝ (lam' t) (x t - xh t)) := by
    funext t
    have e := inner_sub_right (𝕜 := ℝ) (lam t) (g t (x t) (y t)) (g t (xh t) (yh t))
    rw [e]
    ring
  rw [heq]
  refine ⟨(f1.prod (f2.prod hq)).comp (h := fun p : ℝ × ℝ × ℝ => (p.1 - p.2.1) + p.2.2)
    (by fun_prop), ?_⟩
  rw [intervalIntegral.integral_add ((f1.intervalIntegrable hT).sub (f2.intervalIntegrable hT))
    (hq.intervalIntegrable hT), hI, intervalIntegral.integral_sub (f1.intervalIntegrable hT)
    (f2.intervalIntegrable hT)]
  rfl

variable [NormedSpace ℝ F] {L : ℝ → E × F →L[ℝ] ℝ}

/-- The pointwise step of Mangasarian's theorem with the variational inequality in `y`. -/
theorem piecewise_mangasarian_pointwise {t : ℝ}
    (hH : HasFDerivAt (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t)
      (xh t, yh t)) (hy : ∀ v ∈ Y t, L t (0, v - yh t) ≤ 0)
    (hx : ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2))) (hyh : yh t ∈ Y t) {u : E}
    {v : F} (hv : v ∈ Y t) :
    (f t u v + inner ℝ (lam t) (g t u v)) -
        (f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t))) +
        inner ℝ (lam' t) (u - xh t) ≤ 0 := by
  have h := finiteHorizon_concave_le hconc (p := (xh t, yh t)) (q := (u, v))
    ⟨mem_univ _, hyh⟩ ⟨mem_univ _, hv⟩ hH
  have hs : ((u, v) : E × F) - (xh t, yh t) = (u - xh t, 0) + (0, v - yh t) := by simp
  rw [hs, map_add, hx] at h
  have := hy v hv
  simp only at h
  linarith

/-- **Mangasarian with kinked states**, general terminal condition: under the first-order
conditions off a finite set and joint concavity of `H(t, ·, ·, λ(t))` on `E × Y(t)`, every
admissible pair with piecewise-continuous control satisfies
`W(x, y) ≤ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. -/
theorem piecewise_mangasarian (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t)
    (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hLy : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ v ∈ Y t, L t (0, v - yh t) ≤ 0)
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Ioo 0 T, ConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    (hxy : PiecewiseAdmissible g Y x0 T x y) :
    finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh - inner ℝ (lam T) (x T - xh T) := by
  obtain ⟨hr, hI⟩ := piecewise_sufficiency_identity hf hg hT hh hxy hlam hlam' ⟨S, hd⟩
  have := piecewise_integral_nonpos hT hr (S := S) fun t ht hts =>
    piecewise_mangasarian_pointwise (hH t ht hts) (hLy t ht hts) (hLx t ht hts) (hconc t ht)
      (hh.mem t (Ioo_subset_Icc_self ht)) (hxy.mem t (Ioo_subset_Icc_self ht))
  linarith

/-- **Uniqueness in Mangasarian's theorem with kinks**: if `H(t, ·, ·, λ(t))` is strictly concave
and `W(x, y) ≥ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`, then `x = x̂` on `[0, t₁]` and `y = ŷ` off a
finite set. (The values of a control at finitely many times are irrelevant, so this is the
strongest possible form of the book's uniqueness.) -/
theorem piecewise_mangasarian_unique (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 < T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t)
    (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hLy : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ v ∈ Y t, L t (0, v - yh t) ≤ 0)
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Ioo 0 T, StrictConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    (hxy : PiecewiseAdmissible g Y x0 T x y)
    (hge : finiteHorizon_W f T xh yh - inner ℝ (lam T) (x T - xh T) ≤ finiteHorizon_W f T x y) :
    (∀ t ∈ Icc 0 T, x t = xh t) ∧
      ∃ S' : Finset ℝ, ∀ t ∈ Ioo 0 T, t ∉ S' → y t = yh t := by
  classical
  obtain ⟨hr, hI⟩ := piecewise_sufficiency_identity hf hg hT.le hh hxy hlam hlam' ⟨S, hd⟩
  obtain ⟨S1, hS1⟩ := hr.1
  have key : ∀ t ∈ Ioo 0 T, t ∉ S ∪ S1 → x t = xh t ∧ y t = yh t := by
    intro t ht hts
    rw [Finset.notMem_union] at hts
    have htI := Ioo_subset_Icc_self ht
    have h0 := piecewise_eq_zero_of_integral hr (S := S) (fun s hs hsS =>
      piecewise_mangasarian_pointwise (hH s hs hsS) (hLy s hs hsS) (hLx s hs hsS)
        (hconc s hs).concaveOn (hh.mem s (Ioo_subset_Icc_self hs))
        (hxy.mem s (Ioo_subset_Icc_self hs))) (by rw [hI]; linarith) ht (hS1 t ht hts.2)
    by_contra hne
    have hne' : ((xh t, yh t) : E × F) ≠ (x t, y t) := fun h => hne
      ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    have h := finiteHorizon_strictConcave_lt (hconc t ht) (p := (xh t, yh t)) (q := (x t, y t))
      ⟨mem_univ _, hh.mem t htI⟩ ⟨mem_univ _, hxy.mem t htI⟩ hne' (hH t ht hts.1)
    have hs : ((x t, y t) : E × F) - (xh t, yh t) = (x t - xh t, 0) + (0, y t - yh t) := by simp
    rw [hs, map_add, hLx t ht hts.1] at h
    have := hLy t ht hts.1 _ (hxy.mem t htI)
    simp only at h
    linarith
  refine ⟨?_, S ∪ S1, fun t ht hts => (key t ht hts).2⟩
  have hden : Dense (((S ∪ S1 : Finset ℝ) : Set ℝ)ᶜ) :=
    (Finset.finite_toSet _).countable.dense_compl ℝ
  have hdense : Icc 0 T ⊆ closure (Ioo 0 T ∩ ((S ∪ S1 : Finset ℝ) : Set ℝ)ᶜ) := by
    rw [← closure_Ioo hT.ne]
    exact closure_minimal (hden.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  have hsub : Ioo 0 T ∩ ((S ∪ S1 : Finset ℝ) : Set ℝ)ᶜ ⊆ Icc 0 T :=
    inter_subset_left.trans Ioo_subset_Icc_self
  exact fun t ht => Set.EqOn.of_subset_closure (fun s hs => (key s hs.1 (by simpa using hs.2)).1)
    hxy.cont hh.cont hsub hdense ht

/-- **Theorem 7.7 with kinked states** (Acemoglu, Mangasarian's Sufficient Conditions, vector
form, fixed terminal state, MS pp. 272–273). -/
theorem theorem_7_7_piecewise (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t)
    (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hLy : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ v ∈ Y t, L t (0, v - yh t) ≤ 0)
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Ioo 0 T, ConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    (hxy : PiecewiseAdmissible g Y x0 T x y) (hxT : x T = xh T) :
    finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  have := piecewise_mangasarian hf hg hT hh hlam hlam' hd hH hLy hLx hconc hxy
  rwa [hxT, sub_self, inner_zero_right, sub_zero] at this

/-- **Theorem 7.4 with kinked states** (Mangasarian, free terminal state, `λ(t₁) = 0`, MS
p. 269), for vector states. -/
theorem theorem_7_4_piecewise (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t) (hlamT : lam T = 0)
    (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hLy : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ v ∈ Y t, L t (0, v - yh t) ≤ 0)
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Ioo 0 T, ConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    (hxy : PiecewiseAdmissible g Y x0 T x y) :
    finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  have := piecewise_mangasarian hf hg hT hh hlam hlam' hd hH hLy hLx hconc hxy
  rwa [hlamT, inner_zero_left, sub_zero] at this

omit [NormedSpace ℝ F] in
/-- **Arrow with kinked states**, general terminal condition (the corrected Theorems 7.5, 7.8):
off a finite set, `M(t, ·)` is concave, bounds `H(t, ·, v, λ(t))` for `v ∈ Y(t)`, equals
`H(t, x̂, ŷ, λ)` at `x̂(t)`, and `λ̇ = −D_x H`. -/
theorem piecewise_arrow (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t) {M : ℝ → E → ℝ}
    {Lx : ℝ → E →L[ℝ] ℝ} (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u, ∀ v ∈ Y t,
      f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hmax : ∀ t ∈ Ioo 0 T, t ∉ S →
      M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Ioo 0 T, t ∉ S → ConcaveOn ℝ univ (M t))
    (hxy : PiecewiseAdmissible g Y x0 T x y) :
    finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh - inner ℝ (lam T) (x T - xh T) := by
  obtain ⟨hr, hI⟩ := piecewise_sufficiency_identity hf hg hT hh hxy hlam hlam' ⟨S, hd⟩
  have := piecewise_integral_nonpos hT hr (S := S) fun t ht hts => by
    have h1 := finiteHorizon_envelope (hMconc t ht hts)
      (fun u => hM t ht hts u _ (hh.mem t (Ioo_subset_Icc_self ht))) (hmax t ht hts)
      (hH t ht hts) (x t)
    have h2 := hM t ht hts (x t) _ (hxy.mem t (Ioo_subset_Icc_self ht))
    rw [hLx t ht hts, hmax t ht hts] at h1
    linarith
  linarith

omit [NormedSpace ℝ F] in
/-- **Theorem 7.8 with kinked states** (Acemoglu, Arrow's Sufficient Conditions, corrected with
the maximum condition; fixed terminal state, vector states, MS p. 273). -/
theorem theorem_7_8_piecewise (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t) {M : ℝ → E → ℝ}
    {Lx : ℝ → E →L[ℝ] ℝ} (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u, ∀ v ∈ Y t,
      f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hmax : ∀ t ∈ Ioo 0 T, t ∉ S →
      M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Ioo 0 T, t ∉ S → ConcaveOn ℝ univ (M t))
    (hxy : PiecewiseAdmissible g Y x0 T x y) (hxT : x T = xh T) :
    finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  have := piecewise_arrow hf hg hT hh hlam hlam' hd hH hLx hM hmax hMconc hxy
  rwa [hxT, sub_self, inner_zero_right, sub_zero] at this

omit [NormedSpace ℝ F] in
/-- **Theorem 7.5 with kinked states** (Arrow, corrected with the maximum condition; free terminal
state, `λ(t₁) = 0`, MS p. 270), for vector states. -/
theorem theorem_7_5_piecewise (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) (hT : 0 ≤ T)
    (hh : PiecewiseAdmissible g Y x0 T xh yh) (hlam : ContinuousOn lam (Icc 0 T))
    (hlam' : PiecewiseCont lam' 0 T) {S : Finset ℝ}
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt lam (lam' t) t) (hlamT : lam T = 0)
    {M : ℝ → E → ℝ} {Lx : ℝ → E →L[ℝ] ℝ} (hH : ∀ t ∈ Ioo 0 T, t ∉ S → HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hLx : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ u, ∀ v ∈ Y t,
      f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hmax : ∀ t ∈ Ioo 0 T, t ∉ S →
      M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Ioo 0 T, t ∉ S → ConcaveOn ℝ univ (M t))
    (hxy : PiecewiseAdmissible g Y x0 T x y) :
    finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  have := piecewise_arrow hf hg hT hh hlam hlam' hd hH hLx hM hmax hMconc hxy
  rwa [hlamT, inner_zero_left, sub_zero] at this

end PiecewiseSufficiency

end Acemoglu.OptimalControl
