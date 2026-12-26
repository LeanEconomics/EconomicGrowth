/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluHumanCapital.Schooling
import RamseyCassKoopmans.Concavity

/-!
# The simplified Ben-Porath model (Acemoglu §10.3)

Acemoglu, *Introduction to Modern Economic Growth*, §10.3, MS pp. 387–391. Notation:
`a = r + ν`, `δ = δ_h`, `x = s h`.

* The assumptions printed after (10.13) are inconsistent: a strictly increasing, strictly
  concave `C¹` function `φ` on `[0, ∞)` cannot have `φ'(x) → 0` as `x → h(0) > 0`
  (`equation_10_13_inada_printed_false`). What the analysis uses is `φ'(h(0)) < r + ν + δ_h`,
  i.e. `x* < h(0)` (the hypothesis `xs < h0` below); instance `benPorath_sqrt_instance`.
* First-order conditions: (10.14) `equation_10_14`, the intermediate costate display
  `benPorath_costate_display`, (10.15) `equation_10_15`.
* (10.16): `x* = φ'^{-1}(r + ν + δ_h)` exists and is unique (`equation_10_16`).
* (10.17): `h* = φ(x*)/δ_h`; `x*` and `h*` are strictly decreasing in `r + ν` and in `δ_h`
  (`equation_10_17`); `x* < h*` (`benPorath_xstar_lt_hstar`, from concavity and `φ(0) ≥ 0`).
* (10.18): `ẋ/x = (r + ν + δ_h − φ'(x))/ε_{φ'}(x)` along any path satisfying (10.14)–(10.15)
  (`equation_10_18`).
* The optimal path (Figure 10.2): `s(t)h(t) = x*` and `h(t) = h* + (h(0) − h*)e^{−δ_h t}`
  (`benPorath_path`), satisfying the first-order conditions with the constant costate
  `μ = 1/φ'(x*)` and the transversality condition, `s(t) ∈ (0, 1)`, `h → h*` monotonically, `s`
  decreasing when `h(0) < h*`, and **catching-up optimal** against every feasible plan
  (`benPorath_optimal`; the Mangasarian inequality `benPorath_mangasarian`, after the change of
  variables `x = sh`, which makes the Hamiltonian concave). Along `s h = x*` the path is the
  unique solution of (10.13) (`benPorath_path_unique`).
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology

section BenPorath

/-- The printed assumptions after (10.13), MS p. 388: `φ` strictly increasing, strictly concave,
continuously differentiable, `φ'(0+) = ∞` and `φ'(x) → 0` as `x → h(0)`, for some `h(0) > 0`. -/
def equation_10_13_inada_printed : Prop :=
  ∃ (φ φ' : ℝ → ℝ) (h0 : ℝ), 0 < h0 ∧ StrictMonoOn φ (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) φ ∧
    (∀ x, 0 < x → HasDerivAt φ (φ' x) x) ∧ ContinuousOn φ' (Ioi 0) ∧
    Tendsto φ' (𝓝[>] 0) atTop ∧ Tendsto φ' (𝓝[≠] h0) (𝓝 0)

/-- The printed assumptions are inconsistent: continuity gives `φ'(h(0)) = 0`, and strict
concavity then makes `φ` strictly smaller to the right of `h(0)`. -/
theorem equation_10_13_inada_printed_false : ¬ equation_10_13_inada_printed := by
  rintro ⟨φ, φ', h0, hh0, hmono, hconc, hd, hcont, -, hlim⟩
  have hc : Tendsto φ' (𝓝[≠] h0) (𝓝 (φ' h0)) :=
    ((hcont.continuousAt (Ioi_mem_nhds hh0)).tendsto).mono_left nhdsWithin_le_nhds
  have h0' : φ' h0 = 0 := tendsto_nhds_unique hc hlim
  have hsl := hconc.slope_lt_of_hasDerivAt (x := h0) (y := h0 + 1) (mem_Ici.mpr hh0.le)
    (mem_Ici.mpr (by linarith)) (by linarith) (hd h0 hh0)
  rw [h0', slope_def_field] at hsl
  have := hmono (mem_Ici.mpr hh0.le) (mem_Ici.mpr (by linarith)) (show h0 < h0 + 1 by linarith)
  have h1 : (h0 + 1 - h0) = 1 := by ring
  rw [h1, div_one] at hsl
  linarith

/-- Acemoglu, (10.14), MS p. 389: `H_s = −h + μ h φ'(sh) = 0` with `h > 0` gives `μ φ'(x) = 1`. -/
theorem equation_10_14 {h μ φx : ℝ} (hh : 0 < h) (hs : -h + μ * h * φx = 0) : μ * φx = 1 := by
  have h1 : h * (μ * φx - 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hh.ne'
  · linarith

/-- Acemoglu, MS p. 389 (display before (10.15)): the costate equation
`(1 − s) + μ(sφ'(x) − δ_h) = (r + ν)μ − μ̇` with `μ ≠ 0` gives
`μ̇/μ = r + ν + δ_h − sφ'(x) − (1 − s)/μ`. -/
theorem benPorath_costate_display {s μ μd φx a δ : ℝ} (hμ : μ ≠ 0)
    (hH : (1 - s) + μ * (s * φx - δ) = a * μ - μd) :
    μd / μ = a + δ - s * φx - (1 - s) / μ := by
  field_simp
  linarith

/-- Acemoglu, (10.15), MS p. 389: with (10.14), `μ̇/μ = r + ν + δ_h − φ'(x)`. -/
theorem equation_10_15 {s μ μd φx a δ : ℝ} (h1014 : μ * φx = 1)
    (hH : (1 - s) + μ * (s * φx - δ) = a * μ - μd) : μd / μ = a + δ - φx := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at h1014
  rw [benPorath_costate_display hμ hH]
  have : 1 / μ = φx := by
    field_simp
    linarith
  rw [div_eq_mul_one_div (1 - s), this]
  ring

/-- Acemoglu, (10.16), MS p. 389: if `φ'` is continuous and strictly decreasing on `(0, ∞)` with
`φ'(0+) = ∞` and `φ'(x̄) < r + ν + δ_h` for some `x̄ > 0`, there is a unique `x* > 0` with
`φ'(x*) = r + ν + δ_h`. -/
theorem equation_10_16 {φ' : ℝ → ℝ} {c : ℝ} (hcont : ContinuousOn φ' (Ioi 0))
    (hanti : StrictAntiOn φ' (Ioi 0)) (h0 : Tendsto φ' (𝓝[>] 0) atTop) {xb : ℝ} (hxb : 0 < xb)
    (hlt : φ' xb < c) : ∃! x, 0 < x ∧ φ' x = c := by
  obtain ⟨e, hce, he⟩ := ((h0.eventually (eventually_gt_atTop c)).and (Ioo_mem_nhdsGT hxb)).exists
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc' he.2.le (hcont.mono fun y hy => he.1.trans_le hy.1)
    ⟨hlt.le, hce.le⟩
  refine ⟨x, ⟨he.1.trans_le hx.1, hxc⟩, fun y hy => ?_⟩
  exact hanti.injOn hy.1 (he.1.trans_le hx.1) (hy.2.trans hxc.symm)

/-- Acemoglu, (10.17), MS p. 389: `h* = φ(x*)/δ_h`, and both `x*` and `h*` are strictly
decreasing in `r + ν` and in `δ_h`: if `a₁ ≤ a₂`, `δ₁ ≤ δ₂` and `a₁ + δ₁ < a₂ + δ₂` (with
`a = r + ν`), then `x*₂ < x*₁` and `h*₂ < h*₁`. -/
theorem equation_10_17 {φ φ' : ℝ → ℝ} (hmono : StrictMonoOn φ (Ioi 0))
    (hanti : StrictAntiOn φ' (Ioi 0)) (hnn : ∀ x, 0 < x → 0 ≤ φ x) {a1 a2 δ1 δ2 x1 x2 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hf1 : φ' x1 = a1 + δ1) (hf2 : φ' x2 = a2 + δ2)
    (hδ1 : 0 < δ1) (hδ : δ1 ≤ δ2) (hlt : a1 + δ1 < a2 + δ2) :
    x2 < x1 ∧ φ x2 / δ2 < φ x1 / δ1 := by
  have hx : x2 < x1 := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · have := hanti hx1 hx2 h
      linarith
    · rw [h] at hf1
      linarith
  refine ⟨hx, ?_⟩
  have h1 := hmono hx2 hx1 hx
  have h2 : φ x2 / δ2 ≤ φ x2 / δ1 := div_le_div_of_nonneg_left (hnn x2 hx2) hδ1 hδ
  have h3 : φ x2 / δ1 < φ x1 / δ1 := div_lt_div_of_pos_right h1 hδ1
  linarith

/-- Acemoglu, §10.3, MS p. 389: `x* < h*`. By concavity, `φ(x*) ≥ φ(0) + φ'(x*)x* ≥ (r+ν+δ_h)x*`,
which exceeds `δ_h x*`. -/
theorem benPorath_xstar_lt_hstar {φ : ℝ → ℝ} {a δ xs : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hφ0 : 0 ≤ φ 0) (hxs : 0 < xs)
    (hd : HasDerivAt φ (a + δ) xs) : xs < φ xs / δ := by
  have h := RamseyCassKoopmans.concave_support hconc (mem_Ici.mpr hxs.le) (mem_Ici.mpr le_rfl) hd
  rw [lt_div_iff₀ hδ]
  nlinarith

/-- Acemoglu, (10.18), MS p. 390: along a path with (10.14) `μ = 1/φ'(x)` and (10.15),
`ẋ/x = (r + ν + δ_h − φ'(x))/ε_{φ'}(x)`, with `ε_{φ'}(x) = −xφ''(x)/φ'(x) > 0`. -/
theorem equation_10_18 {x μ φ' : ℝ → ℝ} {t xd md p2 a δ : ℝ} (hμ : μ = fun τ => (φ' (x τ))⁻¹)
    (hx : HasDerivAt x xd t) (hφ2 : HasDerivAt φ' p2 (x t)) (hmd : HasDerivAt μ md t)
    (h1015 : md / μ t = a + δ - φ' (x t)) (hpos : 0 < φ' (x t)) (hxpos : 0 < x t)
    (hp2 : p2 < 0) :
    0 < -(x t * p2) / φ' (x t) ∧ xd / x t = (a + δ - φ' (x t)) / (-(x t * p2) / φ' (x t)) := by
  have hder : HasDerivAt μ (-(p2 * xd) / φ' (x t) ^ 2) t := by
    rw [hμ]
    exact (hφ2.comp t hx).inv hpos.ne'
  have hmd' := hmd.unique hder
  rw [hmd', hμ] at h1015
  simp only at h1015
  refine ⟨div_pos (by nlinarith) hpos, ?_⟩
  rw [← h1015]
  have hp2' : p2 ≠ 0 := hp2.ne
  field_simp

/-- The steady-state human capital `h* = φ(x*)/δ_h` of (10.17). -/
noncomputable def benPorath_hstar (φ : ℝ → ℝ) (δ xs : ℝ) : ℝ := φ xs / δ

/-- The candidate optimal path: `h(t) = h* + (h(0) − h*)e^{−δ_h t}`, the solution of
`ḣ = φ(x*) − δ_h h`. -/
noncomputable def benPorath_path (φ : ℝ → ℝ) (δ xs h0 t : ℝ) : ℝ :=
  benPorath_hstar φ δ xs + (h0 - benPorath_hstar φ δ xs) * Real.exp (-δ * t)

/-- The candidate schooling path `s(t) = x*/h(t)`. -/
noncomputable def benPorath_s (φ : ℝ → ℝ) (δ xs h0 t : ℝ) : ℝ := xs / benPorath_path φ δ xs h0 t

/-- The objective up to `T`: `∫₀ᵀ e^{−(r+ν)t}(1 − s(t))h(t) dt`. (The printed objective on
MS p. 388 has `exp(−(r + ν))`; the `t` is missing.) -/
noncomputable def benPorath_objective (a : ℝ) (s h : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-a * t) * ((1 - s t) * h t)

/-- Feasible plans: `h(0) = h₀`, (10.13) `ḣ = φ(sh) − δ_h h`, `s ∈ [0, 1]` continuous, `h ≥ 0`. -/
def benPorath_Feasible (φ : ℝ → ℝ) (δ h0 : ℝ) (s h : ℝ → ℝ) : Prop :=
  h 0 = h0 ∧ (∀ t, 0 ≤ t → HasDerivAt h (φ (s t * h t) - δ * h t) t) ∧
    (∀ t, 0 ≤ t → s t ∈ Icc 0 1) ∧ (∀ t, 0 ≤ t → 0 ≤ h t) ∧ ContinuousOn s (Ici 0)

theorem benPorath_path_zero (φ : ℝ → ℝ) (δ xs h0 : ℝ) : benPorath_path φ δ xs h0 0 = h0 := by
  simp [benPorath_path]

theorem benPorath_path_continuous (φ : ℝ → ℝ) (δ xs h0 : ℝ) :
    Continuous (benPorath_path φ δ xs h0) := by
  unfold benPorath_path
  fun_prop

theorem benPorath_path_hasDerivAt {φ : ℝ → ℝ} {δ xs h0 : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (benPorath_path φ δ xs h0) (φ xs - δ * benPorath_path φ δ xs h0 t) t := by
  have he : HasDerivAt (fun t => Real.exp (-δ * t)) (Real.exp (-δ * t) * (-δ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-δ)).exp
  have := (he.const_mul (h0 - benPorath_hstar φ δ xs)).const_add (benPorath_hstar φ δ xs)
  unfold benPorath_path
  convert this using 1
  simp only [benPorath_hstar]
  field_simp
  ring

/-- `x* < h(t)` along the candidate path when `x* < h(0)` and `x* < h*`. -/
theorem benPorath_xs_lt_path {φ : ℝ → ℝ} {δ xs h0 t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hh0 : xs < h0) (hs : xs < benPorath_hstar φ δ xs) : xs < benPorath_path φ δ xs h0 t := by
  have he1 : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-δ * t)
  unfold benPorath_path
  nlinarith

/-- Along `s h = x*` the solution of (10.13) from `h(0)` is the candidate path. -/
theorem benPorath_path_unique {φ : ℝ → ℝ} {δ xs h0 : ℝ} (hδ : δ ≠ 0) {h : ℝ → ℝ}
    (hh0 : h 0 = h0) (hd : ∀ t, 0 ≤ t → HasDerivAt h (φ xs - δ * h t) t) {t : ℝ} (ht : 0 ≤ t) :
    h t = benPorath_path φ δ xs h0 t := by
  set y : ℝ → ℝ := fun t => h t - benPorath_hstar φ δ xs with hy
  have hyd : ∀ t, 0 ≤ t → HasDerivAt y (-δ * y t) t := by
    intro t ht
    convert (hd t ht).sub_const (benPorath_hstar φ δ xs) using 1
    simp only [hy, benPorath_hstar]
    field_simp
    ring
  have := schooling_exp_ode hyd ht
  simp only [hy, hh0, sub_zero] at this
  unfold benPorath_path
  linarith

/-- The Mangasarian inequality for the Ben-Porath problem (after the change of variables
`x = sh`): for every feasible plan and `T ≥ 0`, the candidate's objective up to `T` exceeds the
plan's by at least `−e^{−(r+ν)T}(h(T) − h'(T))/φ'(x*)`. -/
theorem benPorath_mangasarian {φ : ℝ → ℝ} {a δ xs h0 : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hcont : ContinuousOn φ (Ici 0)) (hxs : 0 < xs)
    (hd : HasDerivAt φ (a + δ) xs) (hpath : ∀ t, 0 ≤ t → xs < benPorath_path φ δ xs h0 t)
    {s' h' : ℝ → ℝ} (hf : benPorath_Feasible φ δ h0 s' h') {T : ℝ} (hT : 0 ≤ T) :
    benPorath_objective a s' h' T ≤ benPorath_objective a (benPorath_s φ δ xs h0)
      (benPorath_path φ δ xs h0) T + Real.exp (-a * T) * (a + δ)⁻¹ *
        (benPorath_path φ δ xs h0 T - h' T) := by
  obtain ⟨h0', hh', hs', hnn', hsc'⟩ := hf
  set H := benPorath_path φ δ xs h0 with hH
  have hHpos : ∀ t, 0 ≤ t → 0 < H t := fun t ht => hxs.trans (hpath t ht)
  have had : 0 < a + δ := by linarith
  set B' : ℝ → ℝ := fun τ => Real.exp (-a * τ) * (-a) * (a + δ)⁻¹ * (H τ - h' τ) +
    Real.exp (-a * τ) * (a + δ)⁻¹ * ((φ xs - δ * H τ) - (φ (s' τ * h' τ) - δ * h' τ)) with hB'
  have hBd : ∀ τ ∈ uIcc 0 T, HasDerivAt (fun τ => Real.exp (-a * τ) * (a + δ)⁻¹ * (H τ - h' τ))
      (B' τ) τ := by
    intro τ hτ
    rw [uIcc_of_le hT] at hτ
    have he : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * τ) * (-a)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-a)).exp
    have := (he.mul_const (a + δ)⁻¹).mul
      ((benPorath_path_hasDerivAt (xs := xs) (h0 := h0) (φ := φ) hδ.ne' τ).sub (hh' τ hτ.1))
    convert this using 1
  have hh'c : ContinuousOn h' (Icc 0 T) :=
    fun τ hτ => (hh' τ hτ.1).continuousAt.continuousWithinAt
  have hs'c : ContinuousOn s' (Icc 0 T) := hsc'.mono Icc_subset_Ici_self
  have hφc : ContinuousOn (fun τ => φ (s' τ * h' τ)) (Icc 0 T) :=
    hcont.comp (hs'c.mul hh'c) fun τ hτ =>
      mem_Ici.mpr (mul_nonneg (hs' τ hτ.1).1 (hnn' τ hτ.1))
  have hHc : ContinuousOn H (Icc 0 T) := (benPorath_path_continuous φ δ xs h0).continuousOn
  have hB'c : ContinuousOn B' (Icc 0 T) := by
    simp only [hB']
    exact (((Continuous.continuousOn (by fun_prop)).mul (hHc.sub hh'c))).add
      ((Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_const.sub (continuousOn_const.mul hHc)).sub
          (hφc.sub (continuousOn_const.mul hh'c))))
  have hB'i : IntervalIntegrable B' volume 0 T := hB'c.intervalIntegrable_of_Icc hT
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hBd hB'i
  simp only [hH, benPorath_path_zero, h0', sub_self, mul_zero] at hFTC
  have hsH : ∀ t, 0 ≤ t → benPorath_s φ δ xs h0 t * H t = xs := fun t ht => by
    change xs / H t * H t = xs
    exact div_mul_cancel₀ _ (hHpos t ht).ne'
  have hcandc : ContinuousOn (fun τ => Real.exp (-a * τ) *
      ((1 - benPorath_s φ δ xs h0 τ) * H τ)) (Icc 0 T) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine (continuousOn_const.sub ?_).mul hHc
    exact continuousOn_const.div hHc fun τ hτ => (hHpos τ hτ.1).ne'
  have hcompc : ContinuousOn (fun τ => Real.exp (-a * τ) * ((1 - s' τ) * h' τ)) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul ((continuousOn_const.sub hs'c).mul hh'c)
  have hmono := intervalIntegral.integral_mono_on hT (hcompc.intervalIntegrable_of_Icc hT)
    ((hcandc.intervalIntegrable_of_Icc hT).add hB'i) (fun τ hτ => by
      have hx' : s' τ * h' τ ∈ Ici (0 : ℝ) :=
        mem_Ici.mpr (mul_nonneg (hs' τ hτ.1).1 (hnn' τ hτ.1))
      have htan := RamseyCassKoopmans.concave_support hconc (mem_Ici.mpr hxs.le) hx' hd
      have hsx := hsH τ hτ.1
      have he := Real.exp_pos (-a * τ)
      have hinv : (a + δ)⁻¹ * (a + δ) = 1 := inv_mul_cancel₀ had.ne'
      have hinv0 : 0 < (a + δ)⁻¹ := inv_pos.mpr had
      simp only [hB']
      have key : Real.exp (-a * τ) * ((1 - s' τ) * h' τ) -
          (Real.exp (-a * τ) * ((1 - benPorath_s φ δ xs h0 τ) * H τ) +
          (Real.exp (-a * τ) * (-a) * (a + δ)⁻¹ * (H τ - h' τ) +
          Real.exp (-a * τ) * (a + δ)⁻¹ * ((φ xs - δ * H τ) - (φ (s' τ * h' τ) - δ * h' τ)))) =
          Real.exp (-a * τ) * (a + δ)⁻¹ *
            ((φ (s' τ * h' τ) - φ xs) - (a + δ) * (s' τ * h' τ - xs)) := by
        have e1 : (1 - benPorath_s φ δ xs h0 τ) * H τ = H τ - xs := by
          rw [sub_mul, one_mul, hsx]
        rw [e1]
        linear_combination (Real.exp (-a * τ) * (H τ - h' τ) + Real.exp (-a * τ) *
          (s' τ * h' τ - xs)) * hinv
      have : Real.exp (-a * τ) * (a + δ)⁻¹ *
          ((φ (s' τ * h' τ) - φ xs) - (a + δ) * (s' τ * h' τ - xs)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos he hinv0).le (by linarith)
      linarith)
  rw [intervalIntegral.integral_add (hcandc.intervalIntegrable_of_Icc hT) hB'i, hFTC] at hmono
  simp only [benPorath_objective]
  linarith

/-- Acemoglu, §10.3, MS pp. 389–391 (Figures 10.1–10.2): the optimal Ben-Porath path. Let
`a = r + ν > 0`, `δ = δ_h > 0`, `φ` concave and continuous on `[0, ∞)` with `φ(0) ≥ 0`,
`x* > 0` with `φ'(x*) = r + ν + δ_h` (10.16), and `x* < h(0)` (the usable form of the book's
second Inada condition). Then the plan `s(t) = x*/h(t)`, `h(t) = h* + (h(0) − h*)e^{−δ_h t}`:
is feasible, has `s h = x*` and `s ∈ (0, 1)`; satisfies `H_s = 0` and the costate equation with
the constant costate `μ = 1/φ'(x*)` (`μ̇ = 0`) and the transversality condition; has `h → h*`,
with `h` strictly increasing and `s` strictly decreasing when `h(0) < h*` and `h` strictly
decreasing when `h(0) > h*`; and is catching-up optimal: for every feasible plan and `ε > 0`,
eventually its objective up to `T` is at most the candidate's plus `ε`. -/
theorem benPorath_optimal {φ : ℝ → ℝ} {a δ xs h0 : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hcont : ContinuousOn φ (Ici 0)) (hφ0 : 0 ≤ φ 0)
    (hxs : 0 < xs) (hd : HasDerivAt φ (a + δ) xs) (hxh0 : xs < h0) :
    benPorath_Feasible φ δ h0 (benPorath_s φ δ xs h0) (benPorath_path φ δ xs h0) ∧
    (∀ t, 0 ≤ t → benPorath_s φ δ xs h0 t * benPorath_path φ δ xs h0 t = xs ∧
      0 < benPorath_s φ δ xs h0 t ∧ benPorath_s φ δ xs h0 t < 1) ∧
    (∀ t, 0 ≤ t → -benPorath_path φ δ xs h0 t + (a + δ)⁻¹ * benPorath_path φ δ xs h0 t *
        (a + δ) = 0 ∧
      (1 - benPorath_s φ δ xs h0 t) + (a + δ)⁻¹ * (benPorath_s φ δ xs h0 t * (a + δ) - δ) =
        a * (a + δ)⁻¹ - 0) ∧
    Tendsto (fun t => Real.exp (-a * t) * (a + δ)⁻¹ * benPorath_path φ δ xs h0 t) atTop (𝓝 0) ∧
    Tendsto (benPorath_path φ δ xs h0) atTop (𝓝 (benPorath_hstar φ δ xs)) ∧
    (h0 < benPorath_hstar φ δ xs → StrictMonoOn (benPorath_path φ δ xs h0) (Ici 0) ∧
      StrictAntiOn (benPorath_s φ δ xs h0) (Ici 0)) ∧
    (benPorath_hstar φ δ xs < h0 → StrictAntiOn (benPorath_path φ δ xs h0) (Ici 0)) ∧
    ∀ s' h', benPorath_Feasible φ δ h0 s' h' → ∀ ε > 0, ∀ᶠ T in atTop,
      benPorath_objective a s' h' T ≤
        benPorath_objective a (benPorath_s φ δ xs h0) (benPorath_path φ δ xs h0) T + ε := by
  have hxh := benPorath_xstar_lt_hstar ha hδ hconc hφ0 hxs hd
  have hpath : ∀ t, 0 ≤ t → xs < benPorath_path φ δ xs h0 t :=
    fun t ht => benPorath_xs_lt_path hδ ht hxh0 hxh
  have hHpos : ∀ t, 0 ≤ t → 0 < benPorath_path φ δ xs h0 t := fun t ht => hxs.trans (hpath t ht)
  have hsH : ∀ t, 0 ≤ t → benPorath_s φ δ xs h0 t * benPorath_path φ δ xs h0 t = xs :=
    fun t ht => by
      simp only [benPorath_s]
      field_simp [(hHpos t ht).ne']
  have had : 0 < a + δ := by linarith
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    simpa [Function.comp_def] using this
  have hlim : Tendsto (benPorath_path φ δ xs h0) atTop (𝓝 (benPorath_hstar φ δ xs)) := by
    have := (hexp0.const_mul (h0 - benPorath_hstar φ δ xs)).const_add (benPorath_hstar φ δ xs)
    rw [mul_zero, add_zero] at this
    exact this
  have hexpa : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa [Function.comp_def] using this
  have htvc : Tendsto (fun t => Real.exp (-a * t) * (a + δ)⁻¹ * benPorath_path φ δ xs h0 t)
      atTop (𝓝 0) := by
    simpa using (hexpa.mul_const (a + δ)⁻¹).mul hlim
  have hanti_e : StrictAntiOn (fun t : ℝ => Real.exp (-δ * t)) (Ici 0) := fun x _ y _ hxy =>
    Real.exp_lt_exp.mpr (by nlinarith)
  have hinc : h0 < benPorath_hstar φ δ xs → StrictMonoOn (benPorath_path φ δ xs h0) (Ici 0) :=
    fun hlt x hx y hy hxy => by
      have := hanti_e hx hy hxy
      simp only [benPorath_path]
      nlinarith
  refine ⟨⟨benPorath_path_zero φ δ xs h0, fun t ht => ?_, fun t ht => ?_,
    fun t ht => (hHpos t ht).le, ?_⟩, fun t ht => ⟨hsH t ht, ?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
    htvc, hlim, fun hlt => ⟨hinc hlt, ?_⟩, fun hlt x hx y hy hxy => ?_, ?_⟩
  · rw [hsH t ht]
    exact benPorath_path_hasDerivAt hδ.ne' t
  · simp only [benPorath_s]
    exact ⟨(div_pos hxs (hHpos t ht)).le, (div_le_one (hHpos t ht)).mpr (hpath t ht).le⟩
  · exact continuousOn_const.div (benPorath_path_continuous φ δ xs h0).continuousOn
      fun t ht => (hHpos t ht).ne'
  · exact div_pos hxs (hHpos t ht)
  · exact (div_lt_one (hHpos t ht)).mpr (hpath t ht)
  · field_simp
    ring
  · simp only [benPorath_s]
    field_simp [(hHpos t ht).ne']
    ring
  · intro x hx y hy hxy
    simp only [benPorath_s]
    exact div_lt_div_of_pos_left hxs (hHpos x hx) (hinc hlt hx hy hxy)
  · have := hanti_e hx hy hxy
    simp only [benPorath_path]
    nlinarith
  · intro s' h' hf ε hε
    filter_upwards [htvc.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with T hT hT0
    have hm := benPorath_mangasarian ha hδ hconc hcont hxs hd hpath hf hT0
    have hnn := hf.2.2.2.1 T hT0
    have : Real.exp (-a * T) * (a + δ)⁻¹ * (benPorath_path φ δ xs h0 T - h' T) ≤
        Real.exp (-a * T) * (a + δ)⁻¹ * benPorath_path φ δ xs h0 T :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_pos (Real.exp_pos _) (inv_pos.mpr had)).le
    linarith

/-- Non-vacuity: `φ(x) = 2√x` satisfies the hypotheses of `benPorath_optimal` with
`x* = 1/(r + ν + δ_h)²` (as `φ'(x) = 1/√x`), for any `h(0) > x*`. -/
theorem benPorath_sqrt_instance {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ConcaveOn ℝ (Ici 0) (fun x => 2 * Real.sqrt x) ∧
      ContinuousOn (fun x => 2 * Real.sqrt x) (Ici 0) ∧ 0 ≤ 2 * Real.sqrt 0 ∧
      0 < 1 / (a + δ) ^ 2 ∧ HasDerivAt (fun x => 2 * Real.sqrt x) (a + δ) (1 / (a + δ) ^ 2) := by
  have had : 0 < a + δ := by linarith
  refine ⟨Real.strictConcaveOn_sqrt.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 2),
    (Continuous.continuousOn (by fun_prop)), by simp, by positivity, ?_⟩
  have h := (Real.hasDerivAt_sqrt (x := 1 / (a + δ) ^ 2) (by positivity)).const_mul 2
  convert h using 1
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq had.le, Real.sqrt_one]
  field_simp

end BenPorath

end Acemoglu.HumanCapital
