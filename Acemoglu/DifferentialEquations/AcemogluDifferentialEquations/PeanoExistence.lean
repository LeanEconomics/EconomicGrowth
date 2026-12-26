/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.ODECompactness
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Peano's existence theorem (Acemoglu, Theorem B.12)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.6, MS p. 1174. Peano's
theorem: if `g` is continuous on `X × [a, b]` with `X` open, a solution of `ẋ = g(x, t)` passes
through every `(x₀, t₀) ∈ X × [a, b]` (on `[a, b] ∩ [t₀ − δ, t₀ + δ]` for some `δ > 0`).

Proof (any finite-dimensional real normed state space `E`): extend `g` from a closed ball
`B̄(x₀, ρ) × [a, b]` to a continuous field on `E × ℝ` (radial retraction `peanoRetract` and clamping
of time), approximate it uniformly on the compact rectangle by smooth fields (Mathlib's
`Continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le`, `peano_smooth_approx`), which are
Lipschitz there; Picard–Lindelöf gives solutions on a common window of length `ρ / L`
(`peano_picard_window`); they are uniformly Lipschitz with values in the ball, so Arzelà–Ascoli
gives a uniformly convergent subsequence, whose limit solves the integral equation
(`ODECompactness`).

* General theorem: `peano_exists_closedBall` (solution staying in the ball), `peano_existence`
  (`X` a neighbourhood of `x₀`), `peano_existence_of_isOpen` (`X` open, every point).
* Theorem B.12 (scalar, book form): `theorem_B_12 : theorem_B_12_conclusion g X a b` for open `X`
  and continuous `g` (the conclusion is the Prop of `ExistenceUniqueness`).
* Theorem B.12 for systems ("can also be extended to systems"): `theorem_B_12_system_conclusion`
  (`ℝⁿ = Fin n → ℝ`), proved by `theorem_B_12_system`.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section PeanoExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of `E` onto the closed ball `B̄(x₀, ρ)`:
`x ↦ x₀ + (ρ / max ρ ‖x − x₀‖) • (x − x₀)`. -/
noncomputable def peanoRetract (x₀ : E) (ρ : ℝ) (x : E) : E :=
  x₀ + (ρ / max ρ ‖x - x₀‖) • (x - x₀)

/-- The radial retraction is continuous (for `ρ > 0`). -/
theorem peanoRetract_continuous (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (peanoRetract x₀ ρ) := by
  unfold peanoRetract
  refine continuous_const.add (Continuous.smul ?_ (continuous_id.sub continuous_const))
  exact continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
    fun x => (hρ.trans_le (le_max_left _ _)).ne'

/-- The radial retraction takes values in the closed ball. -/
theorem peanoRetract_mem (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    peanoRetract x₀ ρ x ∈ closedBall x₀ ρ := by
  have hm : 0 < max ρ ‖x - x₀‖ := hρ.trans_le (le_max_left _ _)
  rw [mem_closedBall, dist_eq_norm, peanoRetract, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

/-- The radial retraction fixes the closed ball. -/
theorem peanoRetract_of_mem (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {x : E} (hx : x ∈ closedBall x₀ ρ) :
    peanoRetract x₀ ρ x = x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [peanoRetract, max_eq_left hx, div_self hρ.ne', one_smul, add_sub_cancel]

/-- Smooth approximation on a compact set: a continuous map `G` from a finite-dimensional space
is within `ε` of a `C¹` map on any compact set `C` (from Mathlib's convolution approximation). -/
theorem peano_smooth_approx [CompleteSpace E] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : V → E} (hG : Continuous G) {C : Set V}
    (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : V → E, ContDiff ℝ 1 H ∧ ∀ p ∈ C, ‖H p - G p‖ ≤ ε := by
  have huc : UniformContinuousOn G (cthickening 1 C) :=
    hC.cthickening.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨H, hH, hHG⟩ := hG.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  refine ⟨H, hH.of_le (by exact_mod_cast le_top), fun p hp => ?_⟩
  rw [← dist_eq_norm]
  refine hHG p ε fun q hq => ?_
  rw [mem_ball, lt_min_iff] at hq
  exact (hGδ q (mem_cthickening_of_dist_le q p 1 C hp hq.1.le) p
    (self_subset_cthickening C hp) hq.2).le

/-- Picard–Lindelöf with an explicit window: if `h` is continuous on `B̄(x₀, ρ) × [a, b]`,
`K`-Lipschitz in `x` there and bounded by `L > 0`, a solution through `(x₀, t₀)` exists on
`[max a (t₀ − ρ/L), min b (t₀ + ρ/L)]` and stays in the ball. -/
theorem peano_picard_window [CompleteSpace E] (h : E → ℝ → E) {a b t₀ ρ L : ℝ} {x₀ : E}
    {K : ℝ≥0} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ) (hL : 0 < L)
    (hcont : ContinuousOn (fun p : E × ℝ => h p.1 p.2) (closedBall x₀ ρ ×ˢ Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => h x t) (closedBall x₀ ρ))
    (hbd : ∀ x ∈ closedBall x₀ ρ, ∀ t ∈ Icc a b, ‖h x t‖ ≤ L) :
    ∃ x : ℝ → E, IsIVPSolutionOn h (closedBall x₀ ρ) x₀ t₀
      (Icc (max a (t₀ - ρ / L)) (min b (t₀ + ρ / L))) x := by
  set δ : ℝ := ρ / L with hδdef
  have hδ : 0 < δ := div_pos hρ hL
  have hLδ : L * δ = ρ := by
    rw [hδdef]
    field_simp
  set lo := max a (t₀ - δ)
  set hi := min b (t₀ + δ)
  have ht₀' : t₀ ∈ Icc lo hi := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hball : closedBall x₀ (ρ.toNNReal : ℝ) = closedBall x₀ ρ := by
    rw [Real.coe_toNNReal _ hρ.le]
  have hf : IsPicardLindelof (fun t x => h x t) (⟨t₀, ht₀'⟩ : Icc lo hi) x₀
      ρ.toNNReal 0 L.toNNReal K := by
    refine ⟨fun t ht => by rw [hball]; exact hlip t (hsub ht), fun x hx => ?_,
      fun t ht x hx => ?_, ?_⟩
    · rw [hball] at hx
      have hmaps : MapsTo (fun t => (x, t)) (Icc lo hi) (closedBall x₀ ρ ×ˢ Icc a b) :=
        fun t ht => ⟨hx, hsub ht⟩
      exact hcont.comp (continuousOn_const.prodMk continuousOn_id) hmaps
    · rw [Real.coe_toNNReal _ hL.le]
      rw [hball] at hx
      exact hbd x hx t (hsub ht)
    · change (L.toNNReal : ℝ) * max (hi - t₀) (t₀ - lo) ≤ (ρ.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hL.le, Real.coe_toNNReal _ hρ.le, NNReal.coe_zero, sub_zero]
      have : max (hi - t₀) (t₀ - lo) ≤ δ :=
        max_le (by linarith [min_le_right b (t₀ + δ)]) (by linarith [le_max_right a (t₀ - δ)])
      rw [← hLδ]
      exact mul_le_mul_of_nonneg_left this hL.le
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf
    (mem_closedBall_self le_rfl : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ))
  refine ⟨α.compProj, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · change α.compProj ((⟨t₀, ht₀'⟩ : Icc lo hi) : ℝ) = x₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc ht₀' hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · have := α.compProj_mem_closedBall hf.mul_max_le (t := t)
    rwa [hball] at this

/-- Peano's theorem, local form (finite-dimensional `E`): if `g` is continuous on
`B̄(x₀, ρ) × [a, b]` (`ρ > 0`, `t₀ ∈ [a, b]`), there are `δ > 0` and a solution of
`ẋ = g(x, t)`, `x(t₀) = x₀` on `[max a (t₀ − δ), min b (t₀ + δ)]` staying in the ball. -/
theorem peano_exists_closedBall [FiniteDimensional ℝ E] {g : E → ℝ → E} {a b t₀ ρ : ℝ}
    {x₀ : E} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (closedBall x₀ ρ ×ˢ Icc a b)) :
    ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g (closedBall x₀ ρ) x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set C := closedBall x₀ ρ ×ˢ Icc a b with hCdef
  have hC : IsCompact C := (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  have hCconv : Convex ℝ C := (convex_closedBall x₀ ρ).prod (convex_Icc a b)
  obtain ⟨M0, hM0⟩ := hC.exists_bound_of_continuousOn hg
  set L : ℝ := max M0 0 + 1 with hLdef
  have hL : 0 < L := by
    have := le_max_right M0 0
    linarith
  -- a continuous extension of `g` to `E × ℝ`
  set G : E × ℝ → E := fun p => g (peanoRetract x₀ ρ p.1) (max a (min b p.2)) with hGdef
  have hGc : Continuous G := hg.comp_continuous
    (((peanoRetract_continuous x₀ hρ).comp continuous_fst).prodMk
      (continuous_const.max (continuous_const.min continuous_snd)))
    fun p => ⟨peanoRetract_mem x₀ hρ p.1, le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGeq : ∀ p ∈ C, G p = g p.1 p.2 := fun p hp => by
    simp only [hGdef, peanoRetract_of_mem x₀ hρ hp.1, min_eq_right hp.2.2, max_eq_right hp.2.1]
  -- smooth approximations
  have happrox : ∀ n : ℕ, ∃ H : E × ℝ → E, ContDiff ℝ 1 H ∧
      ∀ p ∈ C, ‖H p - G p‖ ≤ 1 / ((n : ℝ) + 1) := fun n =>
    peano_smooth_approx hGc hC (by positivity)
  choose H hHc hHG using happrox
  have hHbd : ∀ n, ∀ x ∈ closedBall x₀ ρ, ∀ t ∈ Icc a b, ‖H n (x, t)‖ ≤ L := by
    intro n x hx t ht
    have h1 := hHG n (x, t) ⟨hx, ht⟩
    have h2 := hM0 (x, t) ⟨hx, ht⟩
    rw [hGeq (x, t) ⟨hx, ht⟩] at h1
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h4 := norm_sub_norm_le (H n (x, t)) (g x t)
    have h5 := le_max_left M0 0
    simp only at h2
    linarith
  have hHlip : ∀ n, ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith K (fun x => H n (x, t)) (closedBall x₀ ρ) := by
    intro n
    obtain ⟨K, hK⟩ := (hHc n).contDiffOn.exists_lipschitzOnWith one_ne_zero hCconv hC
    exact ⟨K * 1, fun t ht =>
      hK.comp (LipschitzWith.prodMk_right t).lipschitzOnWith fun x hx => ⟨hx, ht⟩⟩
  choose K hK using hHlip
  have hsol : ∀ n, ∃ x : ℝ → E, IsIVPSolutionOn (fun x t => H n (x, t)) (closedBall x₀ ρ) x₀ t₀
      (Icc (max a (t₀ - ρ / L)) (min b (t₀ + ρ / L))) x := fun n =>
    peano_picard_window _ ht₀ hρ hL (hHc n).continuous.continuousOn (hK n) (hHbd n)
  choose x hx using hsol
  set lo := max a (t₀ - ρ / L)
  set hi := min b (t₀ + ρ / L)
  have hδ : 0 < ρ / L := div_pos hρ hL
  have ht₀' : t₀ ∈ Icc lo hi := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hmemx : ∀ n, ∀ t ∈ Icc lo hi, x n t ∈ closedBall x₀ ρ := fun n t ht => ((hx n).2 t ht).2
  have hlipx : ∀ n, ∀ t ∈ Icc lo hi, ∀ s ∈ Icc lo hi, ‖x n t - x n s‖ ≤ L * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_Icc lo hi) (fun t ht => ((hx n).2 t ht).1)
      (fun t ht => hHbd n _ (hmemx n t ht) t (hsub ht))
  have hxcont : ∀ n, ContinuousOn (x n) (Icc lo hi) := fun n t ht =>
    ((hx n).2 t ht).1.continuousWithinAt
  obtain ⟨φ, hφ, y, hymem, hylip, hconv⟩ :=
    odeCompact_exists_tendstoUniformlyOn (isCompact_closedBall x₀ ρ) hL.le hlipx hmemx
  have hycont : ContinuousOn y (Icc lo hi) := odeCompact_continuousOn_of_le hL.le hylip
  have hgI : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (closedBall x₀ ρ ×ˢ Icc lo hi) :=
    hg.mono (prod_mono subset_rfl hsub)
  have happ : ∀ n, ∀ t ∈ Icc lo hi,
      ‖x n t - x₀ - ∫ r in t₀..t, g (x n r) r‖ ≤ 1 / ((n : ℝ) + 1) * |t - t₀| := by
    intro n t ht
    have hη : ∀ t ∈ Icc lo hi, ‖H n (x n t, t) - g (x n t) t‖ ≤ 1 / ((n : ℝ) + 1) :=
      fun t ht => by
        have := hHG n (x n t, t) ⟨hmemx n t ht, hsub ht⟩
        rwa [hGeq _ ⟨hmemx n t ht, hsub ht⟩] at this
    have := odeCompact_norm_sub_integral_le ht₀' hgI (hmemx n) (fun t ht => ((hx n).2 t ht).1)
      hη t ht
    rwa [(hx n).1] at this
  have hyeq : ∀ t ∈ Icc lo hi, y t = x₀ + ∫ r in t₀..t, g (y r) r := by
    intro t ht
    have hI := odeCompact_tendsto_integral (isCompact_closedBall x₀ ρ) hgI ht₀'
      (u := fun n => x (φ n)) (fun n => hxcont (φ n)) hycont (fun n => hmemx (φ n)) hymem hconv
      (s := fun _ => t) (fun _ => ht) tendsto_const_nhds
    have hA := ((hconv.tendsto_at ht).sub (tendsto_const_nhds (x := x₀))).sub hI
    have hb : Tendsto (fun n => 1 / ((φ n : ℝ) + 1) * |t - t₀|) atTop (𝓝 0) := by
      simpa using
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul_const |t - t₀|)
    have hle := le_of_tendsto_of_tendsto' hA.norm hb fun n => happ (φ n) t ht
    have h0 : y t - x₀ - ∫ r in t₀..t, g (y r) r = 0 := norm_le_zero_iff.1 hle
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  exact ⟨ρ / L, hδ, y, odeCompact_isIVPSolutionOn ht₀' hgI hycont hymem subset_rfl hyeq⟩

/-- Peano's theorem (finite-dimensional `E`): if `X` is a neighbourhood of `x₀` and `g` is
continuous on `X × [a, b]`, a solution of `ẋ = g(x, t)` through `(x₀, t₀)`, `t₀ ∈ [a, b]`,
exists on `[max a (t₀ − δ), min b (t₀ + δ)]` for some `δ > 0` and stays in `X`. -/
theorem peano_existence [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E} {a b t₀ : ℝ}
    {x₀ : E} (hX : X ∈ 𝓝 x₀) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b)) :
    ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x := by
  obtain ⟨ρ, hρ, hρX⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hX
  obtain ⟨δ, hδ, x, hx⟩ := peano_exists_closedBall ht₀ hρ (hg.mono (prod_mono hρX subset_rfl))
  exact ⟨δ, hδ, x, existUniq_isIVPSolutionOn_mono hx hρX⟩

/-- Peano's theorem for an open state set `X` (finite-dimensional `E`): through every
`(x₀, t₀) ∈ X × [a, b]` passes a local solution staying in `X`. -/
theorem peano_existence_of_isOpen [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b : ℝ} (hX : IsOpen X) (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b)) :
    ∀ x₀ ∈ X, ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x :=
  fun _ hx₀ _ ht₀ => peano_existence (hX.mem_nhds hx₀) ht₀ hg

end PeanoExistence

section PeanoBook

/-- Acemoglu, Theorem B.12 (Peano's Theorem), MS p. 1174, scalar case, corrected to an open
state set `X` (as printed, for arbitrary `X`, it is false: `theorem_B_12_printed_false`): if
`g` is continuous on `X × [a, b]`, a solution of `ẋ = g(x, t)` passes through every
`(x₀, t₀) ∈ X × [a, b]`. -/
theorem theorem_B_12 (g : ℝ → ℝ → ℝ) {X : Set ℝ} (a b : ℝ) (hX : IsOpen X)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b)) :
    theorem_B_12_conclusion g X a b :=
  peano_existence_of_isOpen hX hg

/-- The conclusion of Acemoglu, Theorem B.12, MS p. 1174, for systems ("can also be extended to
systems"): through every `(x₀, t₀) ∈ X × [a, b]`, `X ⊆ ℝⁿ`, passes a solution of
`ẋ = G(x, t)` on `[a, b] ∩ [t₀ − δ, t₀ + δ]` for some `δ > 0`, staying in `X`. -/
def theorem_B_12_system_conclusion {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (a b : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∃ x : ℝ → Fin n → ℝ,
    IsIVPSolutionOn G X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x

/-- Acemoglu, Theorem B.12 (Peano), MS p. 1174, for systems in `ℝⁿ`, for an open state set
`X`: continuity of `G` on `X × [a, b]` gives a solution through every point. -/
theorem theorem_B_12_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    {X : Set (Fin n → ℝ)} (a b : ℝ) (hX : IsOpen X)
    (hG : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ Icc a b)) :
    theorem_B_12_system_conclusion G X a b :=
  peano_existence_of_isOpen hX hG

/-- Acemoglu, Theorem B.12, MS p. 1174: the scalar conclusion is the `n = 1` system conclusion
after identifying `ℝ` with `Fin 1 → ℝ`; directly, the systems conclusion with `X = ℝⁿ` holds
for every continuous field (no Lipschitz condition), e.g. `G(x, t) = 2√|x₀|` componentwise. -/
theorem theorem_B_12_system_univ {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (a b : ℝ)
    (hG : Continuous fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) :
    theorem_B_12_system_conclusion G univ a b :=
  theorem_B_12_system G a b isOpen_univ hG.continuousOn

end PeanoBook

end Acemoglu.DifferentialEquations
