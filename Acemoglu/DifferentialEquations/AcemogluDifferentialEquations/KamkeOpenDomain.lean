/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.PeanoGlobal

/-! # Kamke's theorem on an open state set (Acemoglu, Theorem B.13 on `X × D`)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.7, MS pp. 1174–1175. The book
states Theorem B.13 (continuous dependence on `g` and on the initial value) for `g` on `X × D`
with a state set `X`. `theorem_B_13_kamke` proves it, under uniqueness of the unperturbed
solution, for `X` the whole space. Here `X` is open, `g` is continuous on `X × D` only and the
unperturbed solution `x` on `[a, b] ⊆ D` lies in `X`.

* Hypothesis `KamkeUniquenessOn g X x₀ t₀ a b x`: every solution **in `X`** on a subinterval of
  `[a, b]` containing `t₀` agrees there with `x`; for `X` the whole space it is
  `KamkeUniqueness` (`kamkeUniquenessOn_univ_iff`). It holds for `g` Lipschitz on `X × [a, b]`
  (`kamkeUniquenessOn_of_lipschitz`).
* `kamkeOpen_norm_sub_lt`: if the tube of radius `ρ` about `x` lies in `X`, there is `δ > 0` such
  that every solution of a perturbed problem, on any interval `J ∋ t₀` inside `[a, b]`, stays
  strictly inside the tube. The perturbed field need only be `δ`-close to `g` on the tube; it may
  be discontinuous, and the solution is not assumed to stay in `X`.
* `kamkeOpen_exists`: if the perturbed field is also continuous on the tube, the perturbed problem
  has a solution on all of `[a, b]` (Peano for the field retracted onto the tube).
* `kamkeOpen_continuous_dependence`: both together, for every `ε > 0`.
* Book forms: `theorem_B_13_kamke_open` (scalar), `theorem_B_13_kamke_open_system` (`ℝⁿ`).
* Instance: `theorem_B_13_kamke_open_singular`, `ẋ = (√x⁻ − √x⁺) / (1 − x²)` on `X = (−1, 1)`,
  `x(0) = 0`: not Lipschitz on `X × D`, and without a continuous extension to `ℝ`.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section KamkeOpenDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kamke's uniqueness hypothesis relative to a state set `X`: on every subinterval
`[c, d] ⊆ [a, b]` containing `t₀`, every solution of `ẋ = g(x, t)`, `x(t₀) = x₀` that stays in
`X` agrees with `x`. -/
def KamkeUniquenessOn (g : E → ℝ → E) (X : Set E) (x₀ : E) (t₀ a b : ℝ) (x : ℝ → E) : Prop :=
  ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
    IsIVPSolutionOn g X x₀ t₀ (Icc c d) y → EqOn y x (Icc c d)

/-- For the whole space, `KamkeUniquenessOn` is `KamkeUniqueness`. -/
theorem kamkeUniquenessOn_univ_iff {g : E → ℝ → E} {x₀ : E} {t₀ a b : ℝ} {x : ℝ → E} :
    KamkeUniquenessOn g univ x₀ t₀ a b x ↔ KamkeUniqueness g x₀ t₀ a b x := Iff.rfl

/-- A field that is `K`-Lipschitz in `x` on `X × [a, b]` satisfies Kamke's uniqueness hypothesis
relative to `X`. -/
theorem kamkeUniquenessOn_of_lipschitz {g : E → ℝ → E} {X : Set E} {a b t₀ : ℝ} {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => g x t) X) {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x) : KamkeUniquenessOn g X x₀ t₀ a b x :=
  fun _ _ hcd hsub _ hy =>
    existUniq_eqOn hcd (fun t ht => hlip t (hsub ht)) hy (peanoGlobal_restrict hx hsub)

omit [NormedSpace ℝ E] in
/-- A continuous curve in an open set `X` on a compact interval has a tube of positive radius inside
`X`. -/
theorem kamkeOpen_exists_tube {X : Set E} (hX : IsOpen X) {x : ℝ → E} {a b : ℝ}
    (hxc : ContinuousOn x (Icc a b)) (hxX : ∀ t ∈ Icc a b, x t ∈ X) :
    ∃ ρ > 0, ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X := by
  obtain ⟨ρ, hρ, hρX⟩ := (isCompact_Icc.image_of_continuousOn hxc).exists_cthickening_subset_open
    hX (image_subset_iff.2 hxX)
  exact ⟨ρ, hρ, fun t ht =>
    (closedBall_subset_cthickening (mem_image_of_mem x ht) ρ).trans hρX⟩

/-- Kamke's theorem on a tube, compact intervals: see `kamkeOpen_norm_sub_lt`. -/
theorem kamkeOpen_norm_sub_lt_Icc [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ ρ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniquenessOn g X x₀ t₀ a b x) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) :
    ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ x' : ℝ → E,
      IsIVPSolutionOn g' univ x₀' t₀ (Icc c d) x' → ∀ t ∈ Icc c d, ‖x' t - x t‖ < ρ := by
  by_contra hcon
  push Not at hcon
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set δs : ℕ → ℝ := fun n => min ρ 1 / ((n : ℝ) + 2) with hδsdef
  have hm1 : 0 < min ρ 1 := lt_min hρ one_pos
  have hδpos : ∀ n, 0 < δs n := fun n => div_pos hm1 (by positivity)
  have hδle : ∀ n, δs n ≤ min ρ 1 / 2 := fun n =>
    div_le_div_of_nonneg_left hm1.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hδρ : ∀ n, δs n < ρ := fun n => by
    have := hδle n
    have := min_le_left ρ 1
    linarith
  have hδ1 : ∀ n, δs n ≤ 1 := fun n => by
    have := hδle n
    have := min_le_right ρ 1
    linarith
  have hδlim : Tendsto δs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hδsdef, div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul (min ρ 1)
  choose g' x₀' hg' hx₀' c d hcd hsubcd x' hx' t' ht' hρt using
    fun n => hcon (δs n) (hδpos n)
  -- bounds on the unperturbed solution and on `g` in a compact tube
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  set K : Set E := (fun p : ℝ × E => x p.1 + p.2) '' (Icc a b ×ˢ closedBall 0 ρ) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
    ((hxc.comp continuousOn_fst fun p hp => hp.1).add continuousOn_snd)
  have hKmem : ∀ t ∈ Icc a b, ∀ y, ‖y - x t‖ ≤ ρ → y ∈ K := fun t ht y hy =>
    ⟨(t, y - x t), ⟨ht, by rwa [mem_closedBall_zero_iff]⟩, add_sub_cancel _ _⟩
  have hKX : K ⊆ X := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    refine htube t ht ?_
    rw [mem_closedBall_zero_iff] at hv
    simpa [mem_closedBall, dist_eq_norm] using hv
  have hgK : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc a b) :=
    hg.mono (prod_mono hKX subset_rfl)
  obtain ⟨M0, hM0⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hgK
  set M : ℝ := max M0 0 + 1 with hMdef
  have hM : 0 ≤ M := by
    have := le_max_right M0 0
    linarith
  have hx'c : ∀ n, ContinuousOn (x' n) (Icc (c n) (d n)) := fun n t ht =>
    ((hx' n).2 t ht).1.continuousWithinAt
  -- first exit times
  have hexit : ∀ n, ∃ e ∈ uIcc t₀ (t' n), ρ ≤ ‖x' n e - x e‖ ∧
      ∀ r ∈ uIcc t₀ e, ‖x' n r - x r‖ ≤ ρ := fun n =>
    kamke_exists_exit (h := fun r => ‖x' n r - x r‖) (hcd n) (ht' n)
      ((hx'c n).sub (hxc.mono (hsubcd n))).norm
      (by
        rw [(hx' n).1, hx.1]
        exact (hx₀' n).trans (hδρ n)) (hρt n)
  choose e he hρe hle using hexit
  have hsegcd : ∀ n, uIcc t₀ (e n) ⊆ Icc (c n) (d n) := fun n =>
    uIcc_subset_Icc (hcd n) (uIcc_subset_Icc (hcd n) (ht' n) (he n))
  have heab : ∀ n, e n ∈ Icc a b := fun n => hsubcd n (hsegcd n right_mem_uIcc)
  have hseg : ∀ n, uIcc t₀ (e n) ⊆ Icc a b := fun n => uIcc_subset_Icc ht₀ (heab n)
  have hsegK : ∀ n, ∀ r ∈ uIcc t₀ (e n), x' n r ∈ K := fun n r hr =>
    hKmem r (hseg n hr) _ (hle n r hr)
  have hclose : ∀ n, ∀ r ∈ uIcc t₀ (e n), ‖g' n (x' n r) r - g (x' n r) r‖ ≤ δs n :=
    fun n r hr => (hg' n r (hseg n hr) _
      (by rw [mem_closedBall, dist_eq_norm]; exact hle n r hr)).le
  have hsegd : ∀ n, ∀ r ∈ uIcc t₀ (e n), ‖g' n (x' n r) r‖ ≤ M := fun n r hr => by
    have h1 := hM0 (x' n r, r) ⟨hsegK n r hr, hseg n hr⟩
    have h2 := hclose n r hr
    have h3 := norm_sub_norm_le (g' n (x' n r) r) (g (x' n r) r)
    have h4 := le_max_left M0 0
    have h5 := hδ1 n
    simp only at h1
    linarith
  have hseglip : ∀ n, ∀ t ∈ uIcc t₀ (e n), ∀ s ∈ uIcc t₀ (e n),
      ‖x' n t - x' n s‖ ≤ M * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_uIcc t₀ (e n))
      (fun r hr => ((hx' n).2 r (hsegcd n hr)).1.mono (hsegcd n)) (hsegd n)
  -- clamped curves
  set z : ℕ → ℝ → E := fun n t => x' n (kamkeClamp t₀ (e n) t) with hzdef
  have hzK : ∀ n t, z n t ∈ K := fun n t => hsegK n _ (kamkeClamp_mem _ _ _)
  have hzlip : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖z n t - z n s‖ ≤ M * |t - s| :=
    fun n t _ s _ => (hseglip n _ (kamkeClamp_mem _ _ _) _ (kamkeClamp_mem _ _ _)).trans
      (mul_le_mul_of_nonneg_left (kamkeClamp_abs_sub_le _ _ _ _) hM)
  have hzapp : ∀ n, ∀ t ∈ Icc a b, ‖z n t - x₀' n -
      ∫ r in t₀..kamkeClamp t₀ (e n) t, g (z n r) r‖ ≤ δs n * (b - a) := by
    intro n t _
    set τ := kamkeClamp t₀ (e n) t
    have hτ : τ ∈ uIcc t₀ (e n) := kamkeClamp_mem _ _ _
    have hτab : τ ∈ Icc a b := hseg n hτ
    have hmm : Icc (min t₀ (e n)) (max t₀ (e n)) = uIcc t₀ (e n) := Icc_min_max
    have happ := odeCompact_norm_sub_integral_le (hmm ▸ left_mem_uIcc)
      (hgK.mono (prod_mono subset_rfl (hmm ▸ hseg n)))
      (fun r hr => hsegK n r (hmm ▸ hr))
      (fun r hr => ((hx' n).2 r (hsegcd n (hmm ▸ hr))).1.mono (hmm ▸ hsegcd n))
      (fun r hr => hclose n r (hmm ▸ hr)) τ (hmm ▸ hτ)
    rw [(hx' n).1] at happ
    have hcongr : ∫ r in t₀..τ, g (z n r) r = ∫ r in t₀..τ, g (x' n r) r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ∈ uIcc t₀ (e n) := uIcc_subset_uIcc left_mem_uIcc hτ hr
      simp only [hzdef, kamkeClamp_of_mem hr']
    have hzτ : z n t = x' n τ := rfl
    rw [hzτ, hcongr]
    refine happ.trans (mul_le_mul_of_nonneg_left ?_ (hδpos n).le)
    exact abs_sub_le_iff.2 ⟨by linarith [hτab.2, ht₀.1], by linarith [hτab.1, ht₀.2]⟩
  -- compactness
  obtain ⟨eL, heL, ψ, hψ, heψ⟩ := isCompact_Icc.tendsto_subseq heab
  obtain ⟨φ, hφ, w, hwK, hwlip, hconv⟩ := odeCompact_exists_tendstoUniformlyOn hK hM
    (u := fun n => z (ψ n)) (fun n => hzlip (ψ n)) (fun n t _ => hzK (ψ n) t)
  set m : ℕ → ℕ := fun n => ψ (φ n) with hmdef
  have hm : StrictMono m := hψ.comp hφ
  have hem : Tendsto (fun n => e (m n)) atTop (𝓝 eL) := heψ.comp hφ.tendsto_atTop
  have hconv' : TendstoUniformlyOn (fun n => z (m n)) w atTop (Icc a b) := hconv
  have hwc : ContinuousOn w (Icc a b) := odeCompact_continuousOn_of_le hM hwlip
  have hzc : ∀ n, ContinuousOn (z n) (Icc a b) := fun n =>
    odeCompact_continuousOn_of_le hM (hzlip n)
  have hx₀lim : Tendsto (fun n => x₀' (m n)) atTop (𝓝 x₀) := by
    have h1 : Tendsto x₀' atTop (𝓝 x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hx₀' n).le) hδlim
    exact h1.comp hm.tendsto_atTop
  have hδm : Tendsto (fun n => δs (m n) * (b - a)) atTop (𝓝 0) := by
    simpa using (hδlim.comp hm.tendsto_atTop).mul_const (b - a)
  -- the limit solves the integral equation up to the clamped time
  have hweq : ∀ t ∈ Icc a b, w t = x₀ + ∫ r in t₀..kamkeClamp t₀ eL t, g (w r) r := by
    intro t ht
    have hs : Tendsto (fun n => kamkeClamp t₀ (e (m n)) t) atTop (𝓝 (kamkeClamp t₀ eL t)) :=
      ((kamkeClamp_continuous t₀ t).tendsto eL).comp hem
    have hI := odeCompact_tendsto_integral hK hgK ht₀ (fun n => hzc (m n)) hwc
      (fun n t _ => hzK (m n) t) hwK hconv' (fun n => hseg (m n) (kamkeClamp_mem _ _ _)) hs
    have hA := ((hconv'.tendsto_at ht).sub hx₀lim).sub hI
    have hle' := le_of_tendsto_of_tendsto' hA.norm hδm fun n => hzapp (m n) t ht
    have h0 := norm_le_zero_iff.1 hle'
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  -- `w` solves the unperturbed problem on the segment between `t₀` and `eL`
  have hsegL : Icc (min t₀ eL) (max t₀ eL) ⊆ Icc a b := by
    rw [Icc_min_max]
    exact uIcc_subset_Icc ht₀ heL
  have ht₀seg : t₀ ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact left_mem_uIcc
  have heLseg : eL ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact right_mem_uIcc
  have hwsol : IsIVPSolutionOn g X x₀ t₀ (Icc (min t₀ eL) (max t₀ eL)) w := by
    refine odeCompact_isIVPSolutionOn ht₀seg (hgK.mono (prod_mono subset_rfl hsegL))
      (hwc.mono hsegL) (fun t ht => hwK t (hsegL ht)) hKX fun t ht => ?_
    have := hweq t (hsegL ht)
    rwa [kamkeClamp_of_mem (by rwa [← Icc_min_max])] at this
  have hweqx := huniq _ _ ht₀seg hsegL w hwsol heLseg
  -- but `w` is at distance at least `ρ` from `x` at `eL`
  have hwithin : Tendsto (fun n => e (m n)) atTop (𝓝[Icc a b] eL) :=
    tendsto_nhdsWithin_iff.2 ⟨hem, Eventually.of_forall fun n => heab (m n)⟩
  have hz1 : Tendsto (fun n => z (m n) (e (m n))) atTop (𝓝 (w eL)) :=
    hconv'.tendsto_comp (hwc eL heL) hwithin
  have hx1 : Tendsto (fun n => x (e (m n))) atTop (𝓝 (x eL)) :=
    (hxc eL heL).tendsto.comp hwithin
  have hge : ∀ n, ρ ≤ ‖z (m n) (e (m n)) - x (e (m n))‖ := fun n => by
    simp only [hzdef, kamkeClamp_of_mem (right_mem_uIcc : e (m n) ∈ uIcc t₀ (e (m n)))]
    exact hρe (m n)
  have hlim := ge_of_tendsto' (hz1.sub hx1).norm hge
  rw [hweqx, sub_self, norm_zero] at hlim
  linarith

/-- **Kamke's theorem on an open set, tube form** (finite-dimensional `E`): let `g` be continuous
on `X × [a, b]`, `x` a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]` in `X`, unique in the
sense of `KamkeUniquenessOn`, and let the tube `{(y, t) | ‖y − x(t)‖ ≤ ρ}` lie in `X`. There is
`δ > 0` such that if `‖g̃ − g‖ < δ` on the tube and `‖x̃₀ − x₀‖ < δ`, every solution of the
perturbed problem on any interval `J ∋ t₀` inside `[a, b]` (open, half-open or closed, so every
solution up to its exit) stays strictly inside the tube, hence in `X`. -/
theorem kamkeOpen_norm_sub_lt [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ ρ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniquenessOn g X x₀ t₀ a b x) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) :
    ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ J : Set ℝ, J.OrdConnected → t₀ ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → E,
      IsIVPSolutionOn g' univ x₀' t₀ J x' → ∀ t ∈ J, ‖x' t - x t‖ < ρ := by
  obtain ⟨δ, hδ, h⟩ := kamkeOpen_norm_sub_lt_Icc ht₀ hg hx huniq hρ htube
  refine ⟨δ, hδ, fun g' x₀' hg' hx₀' J hJ ht₀J hJab x' hx' t ht => ?_⟩
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ J := by
    rw [Icc_min_max]
    exact hJ.uIcc_subset ht₀J ht
  exact h g' x₀' hg' hx₀' _ _ (by rw [Icc_min_max]; exact left_mem_uIcc) (hsub.trans hJab) x'
    (peanoGlobal_restrict hx' hsub) t (by rw [Icc_min_max]; exact right_mem_uIcc)

/-- Existence for a field given on a tube: if `f` is continuous on the tube
`{(y, t) | t ∈ [a, b], ‖y − x(t)‖ ≤ ρ}` about a continuous curve `x`, the field
`(y, t) ↦ f(x(t) + r(y − x(t)), t)`, `r` the radial retraction onto the ball of radius `ρ`,
agrees with `f` on the tube and has a solution on all of `[a, b]` through every point. -/
theorem kamkeOpen_exists_retracted [FiniteDimensional ℝ E] {f : E → ℝ → E} {x : ℝ → E}
    {a b t₀ ρ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ) (hxc : ContinuousOn x (Icc a b))
    (hf : ContinuousOn (fun p : E × ℝ => f p.1 p.2)
      {p | p.2 ∈ Icc a b ∧ p.1 ∈ closedBall (x p.2) ρ}) (x₀ : E) :
    ∃ F : E → ℝ → E, (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, F y t = f y t) ∧
      ∃ z : ℝ → E, IsIVPSolutionOn F univ x₀ t₀ (Icc a b) z := by
  set T : Set (E × ℝ) := {p | p.2 ∈ Icc a b ∧ p.1 ∈ closedBall (x p.2) ρ} with hTdef
  -- the tube is the continuous image of a compact set
  have hTc : IsCompact T := by
    have himg : T = (fun p : ℝ × E => (x p.1 + p.2, p.1)) '' (Icc a b ×ˢ closedBall 0 ρ) := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨ht, hy⟩
        refine ⟨(t, y - x t), ⟨ht, ?_⟩, by simp⟩
        rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
      · rintro ⟨⟨s, v⟩, ⟨hs, hv⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [mem_closedBall_zero_iff] at hv
        exact ⟨hs, by simpa [mem_closedBall, dist_eq_norm] using hv⟩
    rw [himg]
    exact (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
      (((hxc.comp continuousOn_fst fun p hp => hp.1).add continuousOn_snd).prodMk continuousOn_fst)
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn hf
  have hmem : ∀ y, ∀ t ∈ Icc a b, (x t + peanoRetract 0 ρ (y - x t), t) ∈ T := fun y t ht => by
    have := peanoRetract_mem (0 : E) hρ (y - x t)
    rw [mem_closedBall_zero_iff] at this
    exact ⟨ht, by simpa [mem_closedBall, dist_eq_norm] using this⟩
  have hx2 : ContinuousOn (fun p : E × ℝ => x p.2) (univ ×ˢ Icc a b) :=
    hxc.comp continuousOn_snd fun p hp => hp.2
  refine ⟨fun y t => f (x t + peanoRetract 0 ρ (y - x t)) t, fun t ht y hy => ?_, ?_⟩
  · have : y - x t ∈ closedBall (0 : E) ρ := by
      rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
    simp only [peanoRetract_of_mem _ hρ this, add_sub_cancel]
  · refine peano_global_of_bounded x₀ ht₀ ?_ (M := M) fun y t ht => hM _ (hmem y t ht)
    exact hf.comp ((hx2.add ((peanoRetract_continuous (0 : E) hρ).comp_continuousOn
      (continuousOn_fst.sub hx2))).prodMk continuousOn_snd) fun p hp => hmem p.1 p.2 hp.2

/-- **Kamke's theorem on an open set** (finite-dimensional `E`): let `X` be open, `g` continuous
on `X × [a, b]`, and `x` a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]` in `X`, unique in
the sense of `KamkeUniquenessOn`. For every `ε > 0` there are a radius `ρ ∈ (0, ε]` with the
compact tube of radius `ρ` about `x` inside `X`, and `δ > 0`, such that if `‖g̃ − g‖ < δ` on the
tube and `‖x̃₀ − x₀‖ < δ`, then
(i) if `g̃` is continuous on the tube, the perturbed problem has a solution on all of `[a, b]`;
(ii) every solution of the perturbed problem on any interval `J ∋ t₀` inside `[a, b]` stays in
`X` and within `ε` of `x`. -/
theorem kamkeOpen_continuous_dependence [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ : ℝ} (hX : IsOpen X) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniquenessOn g X x₀ t₀ a b x) :
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ (∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) ∧
      ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      (ContinuousOn (fun p : E × ℝ => g' p.1 p.2)
          {p | p.2 ∈ Icc a b ∧ p.1 ∈ closedBall (x p.2) ρ} →
        ∃ x' : ℝ → E, IsIVPSolutionOn g' X x₀' t₀ (Icc a b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → t₀ ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → E,
        IsIVPSolutionOn g' univ x₀' t₀ J x' → ∀ t ∈ J, x' t ∈ X ∧ ‖x' t - x t‖ < ε := by
  intro ε hε
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  obtain ⟨ρ₀, hρ₀, hρ₀X⟩ := kamkeOpen_exists_tube hX hxc fun t ht => (hx.2 t ht).2
  have hρ : 0 < min ρ₀ ε := lt_min hρ₀ hε
  have htube : ∀ t ∈ Icc a b, closedBall (x t) (min ρ₀ ε) ⊆ X := fun t ht =>
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hρ₀X t ht)
  obtain ⟨δ, hδ, h⟩ := kamkeOpen_norm_sub_lt ht₀ hg hx huniq hρ htube
  refine ⟨min ρ₀ ε, hρ, min_le_right _ _, htube, δ, hδ, fun g' x₀' hg' hx₀' =>
    ⟨fun hcont => ?_, fun J hJ ht₀J hJab x' hx' t ht => ?_⟩⟩
  · obtain ⟨F, hF, z, hz⟩ := kamkeOpen_exists_retracted ht₀ hρ hxc hcont x₀'
    have hzx := h F x₀' (fun t ht y hy => by rw [hF t ht y hy]; exact hg' t ht y hy) hx₀'
      (Icc a b) ordConnected_Icc ht₀ subset_rfl z hz
    have hzb : ∀ t ∈ Icc a b, z t ∈ closedBall (x t) (min ρ₀ ε) := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      exact (hzx t ht).le
    refine ⟨z, hz.1, fun t ht => ⟨?_, htube t ht (hzb t ht)⟩⟩
    rw [← hF t ht _ (hzb t ht)]
    exact (hz.2 t ht).1
  · have hlt := h g' x₀' hg' hx₀' J hJ ht₀J hJab x' hx' t ht
    refine ⟨htube t (hJab ht) ?_, hlt.trans_le (min_le_right _ _)⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hlt.le

end KamkeOpenDomain

section KamkeOpenBook

/-- Acemoglu, Theorem B.13 (Continuity of Solutions), MS pp. 1174–1175, on an open state set
`X ⊆ ℝ`, with uniqueness of the unperturbed solution (Kamke): `g` continuous on `X × D`, `x` a
solution of `ẋ = g(x, t)`, `x(0) = x₀` on `[a, b] ⊆ D`, `0 ∈ [a, b]`, with values in `X`, unique in
the sense of `KamkeUniquenessOn`. For every `ε > 0` there are `ρ ∈ (0, ε]`, with
`[x(t) − ρ, x(t) + ρ] ⊆ X` for `t ∈ [a, b]`, and `δ > 0`, such that for every `g̃` continuous on
`X × D` with `|g̃(y, t) − g(y, t)| < δ` for `t ∈ [a, b]`, `|y − x(t)| ≤ ρ`, and every
`|x̃₀ − x₀| < δ`: the perturbed problem has a solution on `[a, b]` in `X`, and every solution of
it on an interval `J ∋ 0` inside `[a, b]` stays in `X` and within `ε` of `x`. -/
theorem theorem_B_13_kamke_open (g : ℝ → ℝ → ℝ) {X D : Set ℝ} {a b : ℝ} (hX : IsOpen X)
    (hD : Icc a b ⊆ D) (h0 : (0 : ℝ) ∈ Icc a b)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ D)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g X x₀ 0 (Icc a b) x) (huniq : KamkeUniquenessOn g X x₀ 0 a b x) :
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ (∀ t ∈ Icc a b, Icc (x t - ρ) (x t + ρ) ⊆ X) ∧
      ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2) (X ×ˢ D) →
      (∀ t ∈ Icc a b, ∀ y, |y - x t| ≤ ρ → |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
      (∃ x' : ℝ → ℝ, IsIVPSolutionOn g' X x₀' 0 (Icc a b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → ℝ,
        IsIVPSolutionOn g' univ x₀' 0 J x' → ∀ t ∈ J, x' t ∈ X ∧ |x' t - x t| < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, hρε, htube, δ, hδ, h⟩ := kamkeOpen_continuous_dependence hX h0
    (hg.mono (prod_mono subset_rfl hD)) hx huniq ε hε
  refine ⟨ρ, hρ, hρε, fun t ht => Real.closedBall_eq_Icc ▸ htube t ht, δ, hδ,
    fun g' x₀' hg'c hg' hx₀' => ?_⟩
  obtain ⟨h1, h2⟩ := h g' x₀' (fun t ht y hy => hg' t ht y hy) hx₀'
  exact ⟨h1 (hg'c.mono fun p hp => ⟨htube p.2 hp.1 hp.2, hD hp.1⟩), h2⟩

/-- Acemoglu, Theorem B.13, MS pp. 1174–1175, for systems ("can also be extended to systems") on
an open state set `X ⊆ ℝⁿ`, with uniqueness of the unperturbed solution (Kamke); as
`theorem_B_13_kamke_open`. -/
theorem theorem_B_13_kamke_open_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    {X : Set (Fin n → ℝ)} {D : Set ℝ} {a b : ℝ} (hX : IsOpen X) (hD : Icc a b ⊆ D)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hG : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ D))
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsIVPSolutionOn G X x₀ 0 (Icc a b) x)
    (huniq : KamkeUniquenessOn G X x₀ 0 a b x) :
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ (∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ X) ∧
      ∃ δ > 0, ∀ (G' : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀' : Fin n → ℝ),
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G' p.1 p.2) (X ×ˢ D) →
      (∀ t ∈ Icc a b, ∀ y, ‖y - x t‖ ≤ ρ → ‖G' y t - G y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      (∃ x' : ℝ → Fin n → ℝ, IsIVPSolutionOn G' X x₀' 0 (Icc a b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → J ⊆ Icc a b → ∀ x' : ℝ → Fin n → ℝ,
        IsIVPSolutionOn G' univ x₀' 0 J x' → ∀ t ∈ J, x' t ∈ X ∧ ‖x' t - x t‖ < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, hρε, htube, δ, hδ, h⟩ := kamkeOpen_continuous_dependence hX h0
    (hG.mono (prod_mono subset_rfl hD)) hx huniq ε hε
  refine ⟨ρ, hρ, hρε, htube, δ, hδ, fun G' x₀' hG'c hG' hx₀' => ?_⟩
  obtain ⟨h1, h2⟩ := h G' x₀'
    (fun t ht y hy => hG' t ht y (by rwa [mem_closedBall, dist_eq_norm] at hy)) hx₀'
  exact ⟨h1 (hG'c.mono fun p hp => ⟨htube p.2 hp.1 hp.2, hD hp.1⟩), h2⟩

/-- The field of the instance: `(√x⁻ − √x⁺) / (1 − x²)` (Lean's `√` is `0` on negatives), i.e.
`−sign(x) √|x| / (1 − x²)`, on `X = (−1, 1)`. -/
noncomputable def kamkeOpenField (x : ℝ) : ℝ := (Real.sqrt (-x) - Real.sqrt x) / (1 - x ^ 2)

/-- The field `kamkeOpenField` is continuous on `(−1, 1)`. -/
theorem kamkeOpenField_continuousOn : ContinuousOn kamkeOpenField (Ioo (-1) 1) := by
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
  nlinarith [hx.1, hx.2]

/-- `x · kamkeOpenField x ≤ 0` on `(−1, 1)`: the field points towards `0`. -/
theorem kamkeOpenField_mul_nonpos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x * kamkeOpenField x ≤ 0 := by
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [kamkeOpenField, mul_div_assoc']
  refine div_nonpos_of_nonpos_of_nonneg ?_ hd.le
  rcases le_total 0 x with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]
    nlinarith [Real.sqrt_nonneg x]
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    nlinarith [Real.sqrt_nonneg (-x)]

/-- No continuous function on `ℝ` agrees with `kamkeOpenField` on `(−1, 1)`: it is unbounded
near `1`. So the whole-space theorem `theorem_B_13_kamke` does not apply to any extension. -/
theorem kamkeOpenField_no_extension :
    ¬ ∃ G : ℝ → ℝ, Continuous G ∧ EqOn G kamkeOpenField (Ioo (-1) 1) := by
  rintro ⟨G, hG, hGe⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  set η : ℝ := 1 / (4 * (C + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηC : η * (4 * (C + 1)) = 1 := by
    rw [hηdef]
    field_simp
  have hη1 : η ≤ 1 / 4 := by nlinarith
  have h1 := hC (1 - η) ⟨by linarith, by linarith⟩
  have hs : 1 / 2 ≤ Real.sqrt (1 - η) := Real.le_sqrt_of_sq_le (by linarith)
  have hd : 0 < 1 - (1 - η) ^ 2 := by nlinarith
  rw [hGe ⟨by linarith, by linarith⟩, kamkeOpenField,
    Real.sqrt_eq_zero_of_nonpos (by linarith : -(1 - η) ≤ 0), zero_sub, neg_div, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hd.le), div_le_iff₀ hd] at h1
  nlinarith [mul_nonneg hC0 (sq_nonneg η)]

/-- `kamkeOpenField` does not satisfy the Lipschitz condition of Definition B.1 on any
neighbourhood of `0`, so in particular not on `(−1, 1)` nor on any tube about the solution
`0`. -/
theorem kamkeOpenField_not_lipschitz {X D : Set ℝ} (hX : X ∈ 𝓝 (0 : ℝ)) (hD : D.Nonempty) :
    ¬ definition_B_1 (fun x _ => kamkeOpenField x) X D := by
  rintro ⟨L, hL⟩
  obtain ⟨t, ht⟩ := hD
  obtain ⟨r, hr, hrX⟩ := Metric.mem_nhds_iff.1 hX
  set K : ℝ := max L 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  -- the point `s²` with `s < 1 / K` small
  set s : ℝ := min (1 / 2) (min (r / 2) (1 / (2 * K))) with hsdef
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s * (2 * K) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hsq : s ^ 2 ≤ s := by nlinarith
  have hsX : s ^ 2 ∈ X := hrX (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have h := hL (s ^ 2) hsX 0 (mem_of_mem_nhds hX) t ht
  have hd : 0 < 1 - (s ^ 2) ^ 2 := by nlinarith
  have hval : |kamkeOpenField (s ^ 2) - kamkeOpenField 0| = s / (1 - (s ^ 2) ^ 2) := by
    simp only [kamkeOpenField, neg_zero, Real.sqrt_zero, sub_zero, zero_div,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 (sq_nonneg s)), Real.sqrt_sq hs.le, zero_sub,
      neg_div, abs_neg]
    exact abs_of_nonneg (by positivity)
  rw [hval, sub_zero, abs_of_pos (by positivity : 0 < s ^ 2)] at h
  have h1 : s ≤ s / (1 - (s ^ 2) ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (s ^ 2)]
  have h2 : L * s ^ 2 ≤ K * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)
  nlinarith

/-- `x ≡ 0` solves `ẋ = kamkeOpenField x`, `x(0) = 0`, and it is unique on `[0, b]` in the sense
of Kamke relative to `X = (−1, 1)`: along a solution `x²` is nonincreasing. -/
theorem kamkeUniquenessOn_kamkeOpenField (b : ℝ) :
    IsIVPSolutionOn (fun x _ => kamkeOpenField x) (Ioo (-1) 1) 0 0 (Icc 0 b) (fun _ => 0) ∧
    KamkeUniquenessOn (fun x _ => kamkeOpenField x) (Ioo (-1) 1) 0 0 0 b (fun _ => 0) := by
  refine ⟨⟨rfl, fun t _ => ⟨?_, by norm_num⟩⟩, fun c d hcd hsub y hy t ht => ?_⟩
  · have : kamkeOpenField 0 = 0 := by simp [kamkeOpenField]
    simpa only [this] using hasDerivWithinAt_const t (Icc 0 b) (0 : ℝ)
  · have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
    subst hc
    have hle := peanoGlobal_upper_barrier (z := fun s => y s ^ 2)
      (v := fun s => 2 * (y s * kamkeOpenField (y s))) (u := 0)
      (fun s hs => by
        have := (hy.2 s hs).1.fun_pow 2
        convert this using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
      (by simp [hy.1])
      (fun s hs _ => by linarith [kamkeOpenField_mul_nonpos (hy.2 s hs).2]) t ht
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hle (sq_nonneg _))

/-- Acemoglu, Theorem B.13 on `X × D` with uniqueness (Kamke), MS pp. 1174–1175, applied where
neither the Lipschitz form nor the whole-space form does: `g(x) = −sign(x) √|x| / (1 − x²)` on
`X = (−1, 1)`, `D = [0, b]`, `x(0) = 0`. `g` is not Lipschitz on `X × D` and has no continuous
extension to `ℝ`, yet every field `g̃` continuous on `X × D` and `δ`-close to `g` for `|y| ≤ ρ`,
with `|x̃₀| < δ`, has a solution on all of `[0, b]`, and all its solutions stay within `ε` of
`0` in `X`. -/
theorem theorem_B_13_kamke_open_singular {b : ℝ} (hb : 0 ≤ b) :
    ¬ definition_B_1 (fun x _ => kamkeOpenField x) (Ioo (-1) 1) (Icc 0 b) ∧
    (¬ ∃ G : ℝ → ℝ, Continuous G ∧ EqOn G kamkeOpenField (Ioo (-1) 1)) ∧
    ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧ ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2) (Ioo (-1) 1 ×ˢ Icc 0 b) →
      (∀ t ∈ Icc 0 b, ∀ y, |y| ≤ ρ → |g' y t - kamkeOpenField y| < δ) → |x₀'| < δ →
      (∃ x' : ℝ → ℝ, IsIVPSolutionOn g' (Ioo (-1) 1) x₀' 0 (Icc 0 b) x') ∧
      ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → J ⊆ Icc 0 b → ∀ x' : ℝ → ℝ,
        IsIVPSolutionOn g' univ x₀' 0 J x' → ∀ t ∈ J, x' t ∈ Ioo (-1) 1 ∧ |x' t| < ε := by
  refine ⟨kamkeOpenField_not_lipschitz (Ioo_mem_nhds (by norm_num) one_pos)
    ⟨0, le_rfl, hb⟩, kamkeOpenField_no_extension, fun ε hε => ?_⟩
  obtain ⟨hsol, huniq⟩ := kamkeUniquenessOn_kamkeOpenField b
  obtain ⟨ρ, hρ, hρε, -, δ, hδ, h⟩ := theorem_B_13_kamke_open (fun x _ => kamkeOpenField x)
    isOpen_Ioo subset_rfl ⟨le_rfl, hb⟩
    (kamkeOpenField_continuousOn.comp continuousOn_fst fun p hp => hp.1) hsol huniq ε hε
  exact ⟨ρ, hρ, hρε, δ, hδ, by simpa only [sub_zero] using h⟩

end KamkeOpenBook

end Acemoglu.DifferentialEquations
