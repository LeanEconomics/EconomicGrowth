/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.ExistenceUniqueness

/-! # Differentiable dependence on initial conditions

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, system (B.20), MS p. 1170:
`ẋ = G(x)` with `G` continuously differentiable. The book never states or proves that the flow
depends differentiably on the initial condition (§B.7 has only continuity, Theorem B.13), but it
uses this without proof behind Theorem B.7 (Grobman–Hartman), Theorem 7.19 (stable manifold) and
Theorem 7.2 (maximum principle). This module proves it, for a finite-dimensional real normed
state space `E` and a compact time interval `[0, T]`.

* The flow: `odeFlow G T ξ`, the solution on `[0, T]` from `ξ` when one exists
  (`odeFlow_spec`); it is unique (`flowDiff_unique`, `odeFlow_eqOn`).
* Part (i), persistence: if the solution from `ξ₀` exists on `[0, T]`, every `ξ` in a ball about
  `ξ₀` has one, with `‖φ(t, ξ) − φ(t, ξ₀)‖ ≤ C‖ξ − ξ₀‖` (`flow_exists_nhds`); the set of such
  initial values is open (`flow_domain_isOpen`).
* The variational equation `Ẏ = DG(φ(t, ξ)) Y`, `Y(0) = I` (field `variationalField`): solved
  by `variationalFlow G T ξ` (`variational_equation`), uniquely (`variationalFlow_eqOn`).
* Part (ii): `ξ ↦ φ(t, ξ)` is Fréchet differentiable with derivative `Y(t)`
  (`flow_hasFDerivAt`, `flow_fderiv_eq`), uniformly in `t ∈ [0, T]`
  (`flow_hasFDerivAt_uniform`).
* Part (iii): strict differentiability at `ξ₀` (`flow_hasStrictFDerivAt`, from the uniform
  two-point estimate `flow_strict_estimate`), continuity of the derivative uniformly in time
  (`variationalFlow_uniform_continuous`, `flow_fderiv_continuousOn`), and `C¹`
  (`flow_contDiffAt_one`, `flow_contDiffOn_one`).
* Book form for `G : ℝⁿ → ℝⁿ`: `equation_B_20_flow_differentiable`.
* Non-vacuity: `G(x) = c x` has the solution `e^{ct} ξ` on every `[0, T]`
  (`flow_linear_solution`), and the theorem gives `D_ξ φ(t, ξ₀) = e^{ct} I`
  (`flow_linear_fderiv`).

Method. Existence near `φ(·, ξ₀)`: truncate the field with the `2`-Lipschitz radial retraction
onto a ball about `φ(t, ξ₀)` (`flowDiffRetract`, valid in any normed space), solve the bounded
globally Lipschitz problem with Mathlib's Picard–Lindelöf (`flowDiff_exists_bounded`), and show
by Grönwall that the truncation is never active (`flowDiff_exists_tube`). `DG` is bounded and
uniformly continuous on the compact unit tube about `φ(·, ξ₀)` (`flowDiff_tube`), so the mean
value inequality gives Lipschitz and linearisation bounds on each ball (`flowDiff_lip_ball`,
`flowDiff_remainder_ball`). The remainder `r(t) = φ(t, ξ) − φ(t, ξ') − Y(t)(ξ − ξ')` has
`r(0) = 0` and `‖ṙ‖ ≤ M‖r‖ + ε‖ξ − ξ'‖ e^{MT}`, and Grönwall (`flowDiff_gronwall`) closes.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section FlowDiffMachinery

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial retraction of `V` onto the closed ball of radius `ρ` about `0`:
`u ↦ (ρ / max ρ ‖u‖) • u`. -/
noncomputable def flowDiffRetract (ρ : ℝ) (u : V) : V := (ρ / max ρ ‖u‖) • u

/-- The radial retraction fixes the closed ball of radius `ρ`. -/
theorem flowDiffRetract_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) {u : V} (hu : ‖u‖ ≤ ρ) :
    flowDiffRetract ρ u = u := by
  unfold flowDiffRetract
  rw [max_eq_left hu, div_self hρ.ne', one_smul]

/-- The radial retraction lands in the closed ball of radius `ρ` and does not increase norms. -/
theorem flowDiffRetract_norm_le {ρ : ℝ} (hρ : 0 < ρ) (u : V) :
    ‖flowDiffRetract ρ u‖ ≤ ρ ∧ ‖flowDiffRetract ρ u‖ ≤ ‖u‖ := by
  unfold flowDiffRetract
  have hm : 0 < max ρ ‖u‖ := lt_max_of_lt_left hρ
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div,
    div_le_iff₀ hm, div_le_iff₀ hm]
  exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le,
    by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)⟩

/-- One case of the Lipschitz bound for the radial retraction. -/
theorem flowDiffRetract_dist_aux {ρ : ℝ} (hρ : 0 < ρ) {u v : V}
    (h : max ρ ‖v‖ ≤ max ρ ‖u‖) :
    ‖flowDiffRetract ρ u - flowDiffRetract ρ v‖ ≤ 2 * ‖u - v‖ := by
  unfold flowDiffRetract
  set mu := max ρ ‖u‖ with hmu_def
  set mv := max ρ ‖v‖ with hmv_def
  have hmv : 0 < mv := lt_max_of_lt_left hρ
  have hmu : 0 < mu := hmv.trans_le h
  have hvle : ‖v‖ ≤ mv := le_max_right _ _
  have hρu : ρ ≤ mu := le_max_left _ _
  have hdiff : mu - mv ≤ ‖u - v‖ := by
    have h1 := abs_max_sub_max_le_abs ‖u‖ ‖v‖ ρ
    have h2 := abs_norm_sub_norm_le u v
    rw [max_comm ‖u‖ ρ, max_comm ‖v‖ ρ] at h1
    linarith [le_abs_self (mu - mv)]
  have heq : (ρ / mu) • u - (ρ / mv) • v = (ρ / mu) • (u - v) + (ρ / mu - ρ / mv) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hmu.le), Real.norm_eq_abs]
  have hs1 : ρ / mu ≤ 1 := (div_le_one hmu).2 hρu
  have hle : ρ / mu ≤ ρ / mv := div_le_div_of_nonneg_left hρ.le hmv h
  have hs2 : |ρ / mu - ρ / mv| * ‖v‖ ≤ ‖u - v‖ := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h3 : (ρ / mv - ρ / mu) * ‖v‖ ≤ (ρ / mv - ρ / mu) * mv :=
      mul_le_mul_of_nonneg_left hvle (by linarith)
    have h4 : (ρ / mv - ρ / mu) * mv = ρ * (mu - mv) / mu := by
      field_simp
    have h5 : ρ * (mu - mv) / mu ≤ mu - mv := by
      rw [div_le_iff₀ hmu]
      nlinarith
    linarith
  have h6 : ρ / mu * ‖u - v‖ ≤ ‖u - v‖ := by
    have := mul_le_mul_of_nonneg_right hs1 (norm_nonneg (u - v))
    linarith
  linarith

/-- The radial retraction is `2`-Lipschitz (in any normed space). -/
theorem flowDiffRetract_lipschitzWith {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith 2 (flowDiffRetract (V := V) ρ) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_total (max ρ ‖v‖) (max ρ ‖u‖) with h | h
  · exact flowDiffRetract_dist_aux hρ h
  · rw [norm_sub_rev, norm_sub_rev u]
    exact flowDiffRetract_dist_aux hρ h

/-- Global existence on `[0, T]` for a field that is bounded, globally Lipschitz in the state and
continuous in time (Mathlib's Picard–Lindelöf with a single step). -/
theorem flowDiff_exists_bounded [CompleteSpace V] (g : V → ℝ → V) {T B : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hcont : ∀ y, ContinuousOn (g y) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (fun y => g y t))
    (hbd : ∀ t ∈ Icc 0 T, ∀ y, ‖g y t‖ ≤ B) (v₀ : V) :
    ∃ v : ℝ → V, IsIVPSolutionOn g univ v₀ 0 (Icc 0 T) v := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hA : 0 ≤ B * T := mul_nonneg hB hT
  have hf : IsPicardLindelof (fun t y => g y t) (⟨0, h0⟩ : Icc 0 T) v₀
      (B * T).toNNReal 0 B.toNNReal K := by
    refine ⟨fun t ht => (hlip t ht).lipschitzOnWith, fun y _ => hcont y,
      fun t ht y _ => ?_, ?_⟩
    · rw [Real.coe_toNNReal _ hB]; exact hbd t ht y
    · change (B.toNNReal : ℝ) * max (T - 0) (0 - 0) ≤ ((B * T).toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hB, Real.coe_toNNReal _ hA, NNReal.coe_zero]
      simp only [sub_zero, sub_self, max_eq_left hT, le_refl]
  obtain ⟨α, hα0, hαd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => ⟨hαd t ht, mem_univ _⟩⟩

/-- Grönwall on `[0, T]` with derivatives within `[0, T]`: if `‖ẇ‖ ≤ K‖w‖ + ε` and
`‖w(0)‖ ≤ δ`, then `‖w(t)‖ ≤ gronwallBound δ K ε t`. -/
theorem flowDiff_gronwall {w w' : ℝ → V} {T K ε δ : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (w' t) (Icc 0 T) t) (h0 : ‖w 0‖ ≤ δ)
    (hb : ∀ t ∈ Icc 0 T, ‖w' t‖ ≤ K * ‖w t‖ + ε) :
    ∀ t ∈ Icc 0 T, ‖w t‖ ≤ gronwallBound δ K ε t := by
  have hc : ContinuousOn w (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    h0 (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  simpa using this

/-- The Grönwall bound splits into the homogeneous part and a part linear in `ε`, and is
monotone in time. -/
theorem flowDiff_gronwallBound_le {δ K ε t T : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (ht : t ≤ T) :
    gronwallBound δ K ε t ≤ δ * Real.exp (K * T) + ε * gronwallBound 0 K 1 T := by
  have hsplit : gronwallBound δ K ε T = δ * Real.exp (K * T) + ε * gronwallBound 0 K 1 T := by
    rcases eq_or_ne K 0 with h | h
    · subst h
      simp [gronwallBound_K0]
    · simp only [gronwallBound_of_K_ne_0 h]
      ring
  exact (gronwallBound_mono hδ hε hK ht).trans hsplit.le

/-- The normalised Grönwall constant `gronwallBound 0 K 1 T` is nonnegative. -/
theorem flowDiff_gronwallBound_nonneg {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ gronwallBound 0 K 1 T := by
  have := gronwallBound_mono le_rfl zero_le_one hK hT
  rwa [gronwallBound_x0] at this

/-- The derivative of `t ↦ Y(t) h` for a curve `Y` of continuous linear maps. -/
theorem flowDiff_hasDerivWithinAt_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Y : ℝ → V →L[ℝ] W} {Y' : V →L[ℝ] W} {s : Set ℝ} {t : ℝ} (hY : HasDerivWithinAt Y Y' s t)
    (h : V) : HasDerivWithinAt (fun t => Y t h) (Y' h) s t := by
  simpa using hY.clm_apply (hasDerivWithinAt_const t s h)

/-- Existence in a tube: let `u` solve `v̇ = g(v, t)` on `[0, T]`, let `g(·, t)` be
`K`-Lipschitz on the closed ball of radius `ρ` about `u(t)`, and let `g` be jointly continuous.
Every initial value `v₀` with `‖v₀ − u(0)‖ e^{2KT} < ρ` has a solution on `[0, T]`, within
`‖v₀ − u(0)‖ e^{2KT}` of `u`. Proof: truncate the field by the radial retraction around `u(t)`
(a bounded, globally `2K`-Lipschitz field), solve, and use Grönwall to see the truncation is
never active. -/
theorem flowDiff_exists_tube [CompleteSpace V] {g : V → ℝ → V} {T K ρ : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hg : ContinuousOn (fun p : ℝ × V => g p.2 p.1) (Icc 0 T ×ˢ univ))
    {u : ℝ → V} (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (g (u t) t) (Icc 0 T) t)
    (hlip : ∀ t ∈ Icc 0 T, ∀ y ∈ closedBall (u t) ρ, ∀ y' ∈ closedBall (u t) ρ,
      ‖g y t - g y' t‖ ≤ K * ‖y - y'‖)
    {v₀ : V} (hv₀ : ‖v₀ - u 0‖ * Real.exp (2 * K * T) < ρ) :
    ∃ v : ℝ → V, IsIVPSolutionOn g univ v₀ 0 (Icc 0 T) v ∧
      ∀ t ∈ Icc 0 T, ‖v t - u t‖ ≤ ‖v₀ - u 0‖ * Real.exp (2 * K * T) := by
  set P : V → V := flowDiffRetract ρ with hPdef
  set H : V → ℝ → V := fun y t => g (u t + P (y - u t)) t with hHdef
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have hPL : LipschitzWith 2 P := flowDiffRetract_lipschitzWith hρ
  have hP0 : P 0 = 0 := by simp [hPdef, flowDiffRetract]
  have hPmem : ∀ t y, u t + P (y - u t) ∈ closedBall (u t) ρ := by
    intro t y
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (flowDiffRetract_norm_le hρ _).1
  have hHu : ∀ t, H (u t) t = g (u t) t := by
    intro t
    simp only [hHdef, sub_self, hP0, add_zero]
  have hcont : ∀ y, ContinuousOn (H y) (Icc 0 T) := by
    intro y
    have h1 : ContinuousOn (fun t => (t, u t + P (y - u t))) (Icc 0 T) :=
      continuousOn_id.prodMk
        (huc.add (hPL.continuous.comp_continuousOn (continuousOn_const.sub huc)))
    exact hg.comp h1 (fun t ht => ⟨ht, mem_univ _⟩)
  have h2K : (0 : ℝ) ≤ 2 * K := by positivity
  have hdistH : ∀ t ∈ Icc 0 T, ∀ y y', ‖H y t - H y' t‖ ≤ 2 * K * ‖y - y'‖ := by
    intro t ht y y'
    have h1 := hlip t ht _ (hPmem t y) _ (hPmem t y')
    have h2 := hPL.dist_le_mul (y - u t) (y' - u t)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h2
    push_cast at h2
    have h3 : u t + P (y - u t) - (u t + P (y' - u t)) = P (y - u t) - P (y' - u t) := by abel
    rw [h3] at h1
    calc ‖H y t - H y' t‖ ≤ K * ‖P (y - u t) - P (y' - u t)‖ := h1
      _ ≤ K * (2 * ‖y - y'‖) := mul_le_mul_of_nonneg_left h2 hK
      _ = 2 * K * ‖y - y'‖ := by ring
  have hlipH : ∀ t ∈ Icc 0 T, LipschitzWith (2 * K).toNNReal (fun y => H y t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h2K]
    exact hdistH t ht y y'
  have hgu : ContinuousOn (fun t => g (u t) t) (Icc 0 T) :=
    hg.comp (continuousOn_id.prodMk huc) (fun t ht => ⟨ht, mem_univ _⟩)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hgu
  have hbd : ∀ t ∈ Icc 0 T, ∀ y, ‖H y t‖ ≤ max B₀ 0 + K * ρ := by
    intro t ht y
    have h1 := hlip t ht _ (hPmem t y) _ (mem_closedBall_self hρ.le)
    rw [add_sub_cancel_left] at h1
    have h2 := (flowDiffRetract_norm_le hρ (y - u t)).1
    have h3 := norm_sub_norm_le (H y t) (g (u t) t)
    have h4 : K * ‖P (y - u t)‖ ≤ K * ρ := mul_le_mul_of_nonneg_left h2 hK
    have h5 := (hB₀ t ht).trans (le_max_left B₀ 0)
    have h6 : ‖H y t - g (u t) t‖ ≤ K * ‖P (y - u t)‖ := h1
    linarith
  obtain ⟨v, hv0, hvd⟩ := flowDiff_exists_bounded H hT (by positivity) hcont hlipH hbd v₀
  have hw := flowDiff_gronwall (w := fun t => v t - u t) (w' := fun t => H (v t) t - g (u t) t)
    (K := 2 * K) (ε := 0) (δ := ‖v₀ - u 0‖)
    (fun t ht => (hvd t ht).1.sub (hu t ht)) (by simp [hv0])
    (fun t ht => by
      rw [← hHu t, add_zero]
      exact hdistH t ht (v t) (u t))
  have hbound : ∀ t ∈ Icc 0 T, ‖v t - u t‖ ≤ ‖v₀ - u 0‖ * Real.exp (2 * K * T) := by
    intro t ht
    have h1 := hw t ht
    rw [gronwallBound_ε0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h2K)
  refine ⟨v, ⟨hv0, fun t ht => ⟨?_, mem_univ _⟩⟩, hbound⟩
  have hfix : P (v t - u t) = v t - u t :=
    flowDiffRetract_of_norm_le hρ ((hbound t ht).trans hv₀.le)
  have h1 := (hvd t ht).1
  simp only [hHdef, hfix, add_sub_cancel] at h1
  exact h1

/-- Mean value bound: if `‖DG‖ ≤ M` on a closed ball, `G` is `M`-Lipschitz there. -/
theorem flowDiff_lip_ball {G : V → V} (hG : ContDiff ℝ 1 G) {c : V} {r M : ℝ}
    (hb : ∀ z ∈ closedBall c r, ‖fderiv ℝ G z‖ ≤ M) :
    ∀ z ∈ closedBall c r, ∀ z' ∈ closedBall c r, ‖G z - G z'‖ ≤ M * ‖z - z'‖ := by
  intro z hz z' hz'
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℝ G)
    (fun x _ => ((hG.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt) hb hz' hz

/-- Linearisation error on a ball: if `‖DG(z) − DG(c)‖ ≤ ε` on a closed ball about `c`, then
`‖G z − G z' − DG(c)(z − z')‖ ≤ ε‖z − z'‖` for `z, z'` in the ball. -/
theorem flowDiff_remainder_ball {G : V → V} (hG : ContDiff ℝ 1 G) {c : V} {r ε : ℝ}
    (hb : ∀ z ∈ closedBall c r, ‖fderiv ℝ G z - fderiv ℝ G c‖ ≤ ε) :
    ∀ z ∈ closedBall c r, ∀ z' ∈ closedBall c r,
      ‖G z - G z' - fderiv ℝ G c (z - z')‖ ≤ ε * ‖z - z'‖ := by
  intro z hz z' hz'
  have h := (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => G x - fderiv ℝ G c x) (f' := fun x => fderiv ℝ G x - fderiv ℝ G c)
    (fun x _ => (((hG.differentiable one_ne_zero) x).hasFDerivAt.sub
      (fderiv ℝ G c).hasFDerivAt).hasFDerivWithinAt) hb hz' hz
  have heq : G z - fderiv ℝ G c z - (G z' - fderiv ℝ G c z') =
      G z - G z' - fderiv ℝ G c (z - z') := by
    rw [map_sub]; abel
  rwa [heq] at h

end FlowDiffMachinery

section FlowDiffTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A tube around a continuous curve `x` on `[0, T]`: `DG` is bounded on the closed unit balls
about `x(t)`, and uniformly continuous there: for every `ε > 0` some radius `ρ ≤ 1` keeps
`‖DG(z) − DG(x(t))‖ ≤ ε` on the ball of radius `ρ` about every `x(t)`. -/
theorem flowDiff_tube {G : E → E} (hG : ContDiff ℝ 1 G) {x : ℝ → E} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (x t) 1, ‖fderiv ℝ G z‖ ≤ M) ∧
      ∀ ε > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (x t) ρ,
        ‖fderiv ℝ G z - fderiv ℝ G (x t)‖ ≤ ε := by
  set S := cthickening 1 (x '' Icc 0 T) with hSdef
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hx).cthickening
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hmem : ∀ t ∈ Icc 0 T, ∀ r ≤ 1, ∀ z ∈ closedBall (x t) r, z ∈ S := fun t ht r hr z hz =>
    mem_cthickening_of_dist_le z (x t) 1 _ (mem_image_of_mem x ht) ((mem_closedBall.1 hz).trans hr)
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hDG.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht z hz =>
      (hC z (hmem t ht 1 le_rfl z hz)).trans (le_max_left _ _)⟩
  · obtain ⟨δ, hδ, hδc⟩ := uniformContinuousOn_iff_le.1
      (hS.uniformContinuousOn_of_continuous hDG.continuousOn) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t ht z hz => ?_⟩
    have h1 := hδc z (hmem t ht _ (min_le_right _ _) z hz) (x t)
      (hmem t ht 1 le_rfl _ (mem_closedBall_self zero_le_one))
      ((mem_closedBall.1 hz).trans (min_le_left _ _))
    rwa [dist_eq_norm] at h1

/-- Uniqueness for `ẋ = G(x)` with `G` of class `C¹` on `[0, T]` (finite-dimensional state
space): both solutions stay in a large closed ball, on which `G` is Lipschitz. -/
theorem flowDiff_unique {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} {ξ : E} {x y : ℝ → E}
    (hx : IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x)
    (hy : IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) y) : EqOn x y (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  have hcx : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  have hcy : ContinuousOn y (Icc 0 T) := fun t ht => (hy.2 t ht).1.continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hcx
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcy
  set R := max Rx Ry
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hDG.continuousOn
  have hlip : LipschitzOnWith (max C 0).toNNReal G (closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact flowDiff_lip_ball hG (fun w hw => (hC w hw).trans (le_max_left _ _)) z hz z' hz'
  have hinx : ∀ t ∈ Icc 0 T, x t ∈ closedBall (0 : E) R := fun t ht => by
    rw [mem_closedBall, dist_zero_right]; exact (hRx t ht).trans (le_max_left _ _)
  have hiny : ∀ t ∈ Icc 0 T, y t ∈ closedBall (0 : E) R := fun t ht => by
    rw [mem_closedBall, dist_zero_right]; exact (hRy t ht).trans (le_max_right _ _)
  exact existUniq_eqOn (g := fun z _ => G z) ⟨le_rfl, hT⟩ (fun _ _ => hlip)
    ⟨hx.1, fun t ht => ⟨(hx.2 t ht).1, hinx t ht⟩⟩ ⟨hy.1, fun t ht => ⟨(hy.2 t ht).1, hiny t ht⟩⟩

/-- Existence and uniqueness for a linear equation `Ẏ = A(t) ∘ Y` in `E →L[ℝ] E`, with `A`
continuous on `[0, T]` and `Y(0) = Y₀` arbitrary. -/
theorem flowDiff_linear_exists {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (Y₀ : E →L[ℝ] E) :
    ∃ Y : ℝ → E →L[ℝ] E,
      IsIVPSolutionOn (fun Y t => (A t).comp Y) univ Y₀ 0 (Icc 0 T) Y := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hg : ContinuousOn (fun p : ℝ × (E →L[ℝ] E) => (A p.1).comp p.2) (Icc 0 T ×ˢ univ) :=
    (hA.comp continuousOn_fst (fun p hp => hp.1)).clm_comp continuousOn_snd
  obtain ⟨Y, hY, -⟩ := flowDiff_exists_tube (g := fun Y t => (A t).comp Y) (u := fun _ => 0)
    (K := K) (ρ := ‖Y₀‖ * Real.exp (2 * K * T) + 1) (v₀ := Y₀) hT hK (by positivity) hg
    (fun t _ => by simpa using hasDerivWithinAt_const (𝕜 := ℝ) t (Icc 0 T) (0 : E →L[ℝ] E))
    (fun t ht y _ y' _ => by
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hK₀ t ht).trans (le_max_left _ _)) (norm_nonneg _)))
    (by simp)
  exact ⟨Y, hY⟩

end FlowDiffTube

section FlowDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The flow `φ(·, ξ)` of the autonomous system `ẋ = G(x)` (Acemoglu's (B.20)) on `[0, T]`:
the solution from `x(0) = ξ` when one exists on `[0, T]` (it is then unique for `C¹` fields,
`odeFlow_eqOn`), and the constant `ξ` otherwise. -/
noncomputable def odeFlow (G : E → E) (T : ℝ) (ξ : E) : ℝ → E := by
  classical
  exact if h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x then
    h.choose else fun _ => ξ

omit [FiniteDimensional ℝ E] in
/-- When a solution from `ξ` exists on `[0, T]`, `odeFlow G T ξ` is one. -/
theorem odeFlow_spec {G : E → E} {T : ℝ} {ξ : E}
    (h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) :
    IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) (odeFlow G T ξ) := by
  unfold odeFlow
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Every solution from `ξ` on `[0, T]` is the flow (uniqueness for `C¹` fields). -/
theorem odeFlow_eqOn {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} {ξ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) :
    EqOn (odeFlow G T ξ) x (Icc 0 T) :=
  flowDiff_unique hG (odeFlow_spec ⟨x, hx⟩) hx

/-- The variational equation along a curve `x`: the linear field `Y ↦ DG(x(t)) ∘ Y` on
`E →L[ℝ] E`. -/
noncomputable def variationalField (G : E → E) (x : ℝ → E) :
    (E →L[ℝ] E) → ℝ → (E →L[ℝ] E) :=
  fun Y t => (fderiv ℝ G (x t)).comp Y

/-- The solution `Y(t)` of the variational equation `Ẏ = DG(φ(t, ξ)) Y`, `Y(0) = I` on
`[0, T]` (the identity if none exists; one always exists when the flow does,
`variational_equation`). -/
noncomputable def variationalFlow (G : E → E) (T : ℝ) (ξ : E) : ℝ → E →L[ℝ] E := by
  classical
  exact if h : ∃ Y : ℝ → E →L[ℝ] E, IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ
      (ContinuousLinearMap.id ℝ E) 0 (Icc 0 T) Y then h.choose
    else fun _ => ContinuousLinearMap.id ℝ E

/-- The variational equation (supporting result for Theorems B.7, 7.19 and 7.2): along a
solution `φ(·, ξ)` of `ẋ = G(x)` on `[0, T]`, the linear equation `Ẏ = DG(φ(t, ξ)) Y`,
`Y(0) = I`, has a solution on `[0, T]`, namely `variationalFlow G T ξ`. -/
theorem variational_equation {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ : E}
    (h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) :
    IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ (ContinuousLinearMap.id ℝ E) 0
      (Icc 0 T) (variationalFlow G T ξ) := by
  have hx := odeFlow_spec h
  have hcx : ContinuousOn (odeFlow G T ξ) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  have hex : ∃ Y : ℝ → E →L[ℝ] E, IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ
      (ContinuousLinearMap.id ℝ E) 0 (Icc 0 T) Y := flowDiff_linear_exists hT
    ((hG.continuous_fderiv one_ne_zero).comp_continuousOn hcx) (ContinuousLinearMap.id ℝ E)
  unfold variationalFlow
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Uniqueness for the variational equation: every solution of `Ẏ = DG(φ(t, ξ)) Y`, `Y(0) = I`
on `[0, T]` is `variationalFlow G T ξ`. -/
theorem variationalFlow_eqOn {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ : E}
    (h : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x)
    {Y : ℝ → E →L[ℝ] E} (hY : IsIVPSolutionOn (variationalField G (odeFlow G T ξ)) univ
      (ContinuousLinearMap.id ℝ E) 0 (Icc 0 T) Y) :
    EqOn (variationalFlow G T ξ) Y (Icc 0 T) := by
  have hx := odeFlow_spec h
  have hcx : ContinuousOn (odeFlow G T ξ) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hG.continuous_fderiv one_ne_zero).comp_continuousOn hcx)
  have hlip : ∀ t ∈ Icc 0 T, LipschitzOnWith (max K₀ 0).toNNReal
      (fun Y => variationalField G (odeFlow G T ξ) Y t) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    simp only [variationalField]
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hK₀ t ht).trans (le_max_left _ _)) (norm_nonneg _))
  exact existUniq_eqOn ⟨le_rfl, hT⟩ hlip (variational_equation hG hT h) hY

/-- Core estimates near a solution: with `M` a bound for `‖DG‖` on the unit tube around
`φ(·, ξ₀)`, every `ξ` with `‖ξ − ξ₀‖ e^{2MT} < 1` has a solution on `[0, T]`, and it stays
within `‖ξ − ξ₀‖ e^{2MT}` of `φ(·, ξ₀)`. -/
theorem flowDiff_core {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (odeFlow G T ξ₀ t) 1, ‖fderiv ℝ G z‖ ≤ M) ∧
      ∀ ξ, ‖ξ - ξ₀‖ * Real.exp (2 * M * T) < 1 →
        (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
        ∀ t ∈ Icc 0 T,
          ‖odeFlow G T ξ t - odeFlow G T ξ₀ t‖ ≤ ‖ξ - ξ₀‖ * Real.exp (2 * M * T) := by
  have hx := odeFlow_spec h₀
  have hcx : ContinuousOn (odeFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨⟨M, hM, hMb⟩, -⟩ := flowDiff_tube hG hcx
  refine ⟨M, hM, hMb, fun ξ hξ => ?_⟩
  obtain ⟨v, hv, hvb⟩ := flowDiff_exists_tube (g := fun z _ => G z) (u := odeFlow G T ξ₀)
    (K := M) (ρ := 1) (v₀ := ξ) hT hM one_pos (hG.continuous.comp continuous_snd).continuousOn
    (fun t ht => (hx.2 t ht).1)
    (fun t ht y hy y' hy' => flowDiff_lip_ball hG (hMb t ht) y hy y' hy')
    (by rw [hx.1]; exact hξ)
  refine ⟨⟨v, hv⟩, fun t ht => ?_⟩
  have h1 := hvb t ht
  rw [hx.1] at h1
  rwa [odeFlow_eqOn hG hv ht]

omit [FiniteDimensional ℝ E] in
/-- Two solutions in the unit tube around `φ(·, ξ₀)` (where `‖DG‖ ≤ M`) separate at most like
`‖ξ − ξ'‖ e^{MT}` (Grönwall). -/
theorem flowDiff_lipschitz_near {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} {ξ₀ : E} {M : ℝ}
    (hMb : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (odeFlow G T ξ₀ t) 1, ‖fderiv ℝ G z‖ ≤ M)
    (hM : 0 ≤ M) {ξ ξ' : E}
    (hξ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x)
    (hξ' : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ' 0 (Icc 0 T) x)
    (hm : ∀ t ∈ Icc 0 T, odeFlow G T ξ t ∈ closedBall (odeFlow G T ξ₀ t) 1)
    (hm' : ∀ t ∈ Icc 0 T, odeFlow G T ξ' t ∈ closedBall (odeFlow G T ξ₀ t) 1) :
    ∀ t ∈ Icc 0 T, ‖odeFlow G T ξ t - odeFlow G T ξ' t‖ ≤ ‖ξ - ξ'‖ * Real.exp (M * T) := by
  have h1 := odeFlow_spec hξ
  have h2 := odeFlow_spec hξ'
  have hw := flowDiff_gronwall (T := T) (w := fun s => odeFlow G T ξ s - odeFlow G T ξ' s)
    (w' := fun s => G (odeFlow G T ξ s) - G (odeFlow G T ξ' s)) (K := M) (ε := 0)
    (δ := ‖ξ - ξ'‖) (fun s hs => (h1.2 s hs).1.sub (h2.2 s hs).1) (by simp [h1.1, h2.1])
    (fun s hs => by
      rw [add_zero]
      exact flowDiff_lip_ball hG (hMb s hs) _ (hm s hs) _ (hm' s hs))
  intro t ht
  have h3 := hw t ht
  rw [gronwallBound_ε0] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ht.2 hM)) (norm_nonneg _))

/-- Part (i): solutions persist near `ξ₀`. If `ẋ = G(x)` (`G` of class `C¹`) has a solution
from `ξ₀` on `[0, T]`, there are `δ > 0` and `C` such that every `ξ` with `‖ξ − ξ₀‖ < δ` has
a (unique, `odeFlow_eqOn`) solution `φ(·, ξ)` on `[0, T]` with
`‖φ(t, ξ) − φ(t, ξ₀)‖ ≤ C‖ξ − ξ₀‖`. Supporting result for Theorems B.7, 7.19 and 7.2. -/
theorem flow_exists_nhds {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∃ δ > 0, ∃ C : ℝ, ∀ ξ ∈ ball ξ₀ δ,
      (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
      ∀ t ∈ Icc 0 T, ‖odeFlow G T ξ t - odeFlow G T ξ₀ t‖ ≤ C * ‖ξ - ξ₀‖ := by
  obtain ⟨M, -, -, hnear⟩ := flowDiff_core hG hT h₀
  have he : 0 < Real.exp (2 * M * T) := Real.exp_pos _
  refine ⟨1 / Real.exp (2 * M * T), by positivity, Real.exp (2 * M * T), fun ξ hξ => ?_⟩
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ he] at hξ
  obtain ⟨h1, h2⟩ := hnear ξ hξ
  exact ⟨h1, fun t ht => (h2 t ht).trans_eq (mul_comm _ _)⟩

/-- The set of initial values with a solution on `[0, T]` is open. -/
theorem flow_domain_isOpen {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) :
    IsOpen {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} := by
  rw [Metric.isOpen_iff]
  intro ξ₀ h₀
  obtain ⟨δ, hδ, _C, hδb⟩ := flow_exists_nhds hG hT h₀
  exact ⟨δ, hδ, fun ξ hξ => (hδb ξ hξ).1⟩

omit [FiniteDimensional ℝ E] in
/-- Membership of nearby solutions in a thin tube: for `ρ ≤ 1`, every `ξ` with
`‖ξ − ξ₀‖ < ρ e^{−2MT}` has a solution, which stays in the closed `ρ`-tube about `φ(·, ξ₀)`. -/
theorem flowDiff_near_tube {G : E → E} {T : ℝ} {ξ₀ : E} {M ρ : ℝ}
    (hρ1 : ρ ≤ 1)
    (hnear : ∀ ξ, ‖ξ - ξ₀‖ * Real.exp (2 * M * T) < 1 →
      (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
      ∀ t ∈ Icc 0 T,
        ‖odeFlow G T ξ t - odeFlow G T ξ₀ t‖ ≤ ‖ξ - ξ₀‖ * Real.exp (2 * M * T))
    {ξ : E} (hξ : ξ ∈ ball ξ₀ (ρ / Real.exp (2 * M * T))) :
    (∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
      ∀ t ∈ Icc 0 T, odeFlow G T ξ t ∈ closedBall (odeFlow G T ξ₀ t) ρ := by
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (Real.exp_pos _)] at hξ
  obtain ⟨h1, h2⟩ := hnear ξ (hξ.trans_le hρ1)
  exact ⟨h1, fun t ht => by rw [mem_closedBall, dist_eq_norm]; exact (h2 t ht).trans hξ.le⟩

/-- Uniform strict linearisation of the flow (the analytic core of parts (ii)–(iii)): if a
solution from `ξ₀` exists on `[0, T]`, then for every `ε > 0` there is `η > 0` such that for
all `ξ, ξ'` within `η` of `ξ₀` and all `t ∈ [0, T]`,
`‖φ(t, ξ) − φ(t, ξ') − Y(t)(ξ − ξ')‖ ≤ ε‖ξ − ξ'‖`, where `Y` solves the variational equation
along `φ(·, ξ₀)`. Proof: the remainder `r(t)` satisfies `r(0) = 0` and
`‖ṙ‖ ≤ ‖DG(φ(t, ξ₀))‖ ‖r‖ + ε'‖φ(t, ξ) − φ(t, ξ')‖` on a thin tube where `DG` varies by at
most `ε'` (uniform continuity on a compact tube), and Grönwall. -/
theorem flow_strict_estimate {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∀ ε > 0, ∃ η > 0, ∀ ξ ∈ ball ξ₀ η, ∀ ξ' ∈ ball ξ₀ η, ∀ t ∈ Icc 0 T,
      ‖odeFlow G T ξ t - odeFlow G T ξ' t - variationalFlow G T ξ₀ t (ξ - ξ')‖ ≤
        ε * ‖ξ - ξ'‖ := by
  intro ε hε
  obtain ⟨M, hM, hMb, hnear⟩ := flowDiff_core hG hT h₀
  have hx := odeFlow_spec h₀
  have hcx : ContinuousOn (odeFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨-, huc⟩ := flowDiff_tube hG hcx
  have hY := variational_equation hG hT h₀
  set C := Real.exp (M * T) with hCdef
  have hC : 0 < C := Real.exp_pos _
  set Γ := gronwallBound 0 M 1 T with hΓdef
  have hΓ : 0 ≤ Γ := flowDiff_gronwallBound_nonneg hM hT
  set ε' := ε / (C * Γ + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  have hkey : ε' * (C * Γ) ≤ ε := by
    have h1 : ε' * (C * Γ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  obtain ⟨ρ, hρ, hρ1, hρb⟩ := huc ε' hε'
  refine ⟨ρ / Real.exp (2 * M * T), div_pos hρ (Real.exp_pos _),
    fun ξ hξ ξ' hξ' t ht => ?_⟩
  obtain ⟨hs1, hm1⟩ := flowDiff_near_tube hρ1 hnear hξ
  obtain ⟨hs2, hm2⟩ := flowDiff_near_tube hρ1 hnear hξ'
  have hφ1 := odeFlow_spec hs1
  have hφ2 := odeFlow_spec hs2
  have hlipn := flowDiff_lipschitz_near hG hMb hM hs1 hs2
    (fun s hs => closedBall_subset_closedBall hρ1 (hm1 s hs))
    (fun s hs => closedBall_subset_closedBall hρ1 (hm2 s hs))
  have hA : ∀ s ∈ Icc 0 T, ‖fderiv ℝ G (odeFlow G T ξ₀ s)‖ ≤ M := fun s hs =>
    hMb s hs _ (mem_closedBall_self zero_le_one)
  have hr := flowDiff_gronwall (T := T)
    (w := fun s => odeFlow G T ξ s - odeFlow G T ξ' s - variationalFlow G T ξ₀ s (ξ - ξ'))
    (w' := fun s => G (odeFlow G T ξ s) - G (odeFlow G T ξ' s) -
      fderiv ℝ G (odeFlow G T ξ₀ s) (variationalFlow G T ξ₀ s (ξ - ξ')))
    (K := M) (ε := ε' * C * ‖ξ - ξ'‖) (δ := 0)
    (fun s hs => ((hφ1.2 s hs).1.sub (hφ2.2 s hs).1).sub
      (flowDiff_hasDerivWithinAt_apply (hY.2 s hs).1 (ξ - ξ')))
    (by simp [hφ1.1, hφ2.1, hY.1])
    (fun s hs => by
      set a := odeFlow G T ξ s
      set b := odeFlow G T ξ' s
      set A := fderiv ℝ G (odeFlow G T ξ₀ s)
      set r := a - b - variationalFlow G T ξ₀ s (ξ - ξ')
      have hdec : G a - G b - A (variationalFlow G T ξ₀ s (ξ - ξ')) =
          (G a - G b - A (a - b)) + A r := by
        simp only [r, map_sub]; abel
      rw [hdec]
      have h1 := flowDiff_remainder_ball hG (hρb s hs) a (hm1 s hs) b (hm2 s hs)
      have h2 : ‖A r‖ ≤ M * ‖r‖ :=
        (A.le_opNorm r).trans (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))
      have h3 : ε' * ‖a - b‖ ≤ ε' * C * ‖ξ - ξ'‖ := by
        have := mul_le_mul_of_nonneg_left (hlipn s hs) hε'.le
        linarith
      linarith [norm_add_le (G a - G b - A (a - b)) (A r)])
  have h4 := (hr t ht).trans (flowDiff_gronwallBound_le le_rfl (by positivity) hM ht.2)
  have h5 : ε' * C * ‖ξ - ξ'‖ * Γ ≤ ε * ‖ξ - ξ'‖ := by
    have := mul_le_mul_of_nonneg_right hkey (norm_nonneg (ξ - ξ'))
    linarith
  simp only [zero_mul, zero_add] at h4
  exact h4.trans h5

/-- Part (iii), strict differentiability: if a solution from `ξ₀` exists on `[0, T]`
(`G` of class `C¹`), then for every `t ∈ [0, T]` the time-`t` map `ξ ↦ φ(t, ξ)` is strictly
differentiable at `ξ₀`, with derivative `Y(t) = D_ξ φ(t, ξ₀)`, the solution of the
variational equation `Ẏ = DG(φ(t, ξ₀)) Y`, `Y(0) = I`. Supporting result for Theorems B.7,
7.19 and 7.2. -/
theorem flow_hasStrictFDerivAt {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {ξ₀ : E} (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasStrictFDerivAt (fun ξ => odeFlow G T ξ t) (variationalFlow G T ξ₀ t) ξ₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨η, hη, hest⟩ := flow_strict_estimate hG hT h₀ c hc
  filter_upwards [prod_mem_nhds (ball_mem_nhds ξ₀ hη) (ball_mem_nhds ξ₀ hη)] with p hp
  exact hest p.1 hp.1 p.2 hp.2 t ht

/-- Part (ii): the time-`t` map `ξ ↦ φ(t, ξ)` is Fréchet differentiable at every initial value
`ξ₀` with a solution on `[0, T]` (an open set, `flow_domain_isOpen`, containing a ball about
any such point, `flow_exists_nhds`), with derivative the variational solution `Y(t)`. -/
theorem flow_hasFDerivAt {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (fun ξ => odeFlow G T ξ t) (variationalFlow G T ξ₀ t) ξ₀ :=
  (flow_hasStrictFDerivAt hG hT h₀ ht).hasFDerivAt

/-- The derivative of the time-`t` map is the variational solution: `D_ξ φ(t, ξ₀) = Y(t)`. -/
theorem flow_fderiv_eq {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderiv ℝ (fun ξ => odeFlow G T ξ t) ξ₀ = variationalFlow G T ξ₀ t :=
  (flow_hasFDerivAt hG hT h₀ ht).fderiv

/-- Part (ii), uniformly in time: for every `ε > 0` there is `η > 0` with
`‖φ(t, ξ) − φ(t, ξ₀) − Y(t)(ξ − ξ₀)‖ ≤ ε‖ξ − ξ₀‖` for all `‖ξ − ξ₀‖ < η` and all
`t ∈ [0, T]`. -/
theorem flow_hasFDerivAt_uniform {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {ξ₀ : E} (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∀ ε > 0, ∃ η > 0, ∀ ξ ∈ ball ξ₀ η, ∀ t ∈ Icc 0 T,
      ‖odeFlow G T ξ t - odeFlow G T ξ₀ t - variationalFlow G T ξ₀ t (ξ - ξ₀)‖ ≤
        ε * ‖ξ - ξ₀‖ := by
  intro ε hε
  obtain ⟨η, hη, hest⟩ := flow_strict_estimate hG hT h₀ ε hε
  exact ⟨η, hη, fun ξ hξ t ht => hest ξ hξ ξ₀ (mem_ball_self hη) t ht⟩

/-- The derivative depends continuously on the initial value, uniformly in time: for every
`ε > 0` there is `η > 0` with `‖Y_ξ(t) − Y_{ξ₀}(t)‖ ≤ ε` for `‖ξ − ξ₀‖ < η`, `t ∈ [0, T]`
(Grönwall for `Y_ξ − Y_{ξ₀}`, using the uniform continuity of `DG` on a compact tube). -/
theorem variationalFlow_uniform_continuous {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ}
    (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    ∀ ε > 0, ∃ η > 0, ∀ ξ ∈ ball ξ₀ η, ∀ t ∈ Icc 0 T,
      ‖variationalFlow G T ξ t - variationalFlow G T ξ₀ t‖ ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, hMb, hnear⟩ := flowDiff_core hG hT h₀
  have hx := odeFlow_spec h₀
  have hcx : ContinuousOn (odeFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hx.2 t ht).1.continuousWithinAt
  obtain ⟨-, huc⟩ := flowDiff_tube hG hcx
  have hY := variational_equation hG hT h₀
  have hcY : ContinuousOn (variationalFlow G T ξ₀) (Icc 0 T) := fun t ht =>
    (hY.2 t ht).1.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcY
  set B := max B₀ 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  set Γ := gronwallBound 0 M 1 T with hΓdef
  have hΓ : 0 ≤ Γ := flowDiff_gronwallBound_nonneg hM hT
  set ε' := ε / (B * Γ + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  have hkey : ε' * (B * Γ) ≤ ε := by
    have h1 : ε' * (B * Γ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  obtain ⟨ρ, hρ, hρ1, hρb⟩ := huc ε' hε'
  refine ⟨ρ / Real.exp (2 * M * T), div_pos hρ (Real.exp_pos _), fun ξ hξ t ht => ?_⟩
  obtain ⟨hs, hm⟩ := flowDiff_near_tube hρ1 hnear hξ
  have hYξ := variational_equation hG hT hs
  have hD := flowDiff_gronwall (T := T)
    (w := fun s => variationalFlow G T ξ s - variationalFlow G T ξ₀ s)
    (w' := fun s => (fderiv ℝ G (odeFlow G T ξ s)).comp (variationalFlow G T ξ s) -
      (fderiv ℝ G (odeFlow G T ξ₀ s)).comp (variationalFlow G T ξ₀ s))
    (K := M) (ε := ε' * B) (δ := 0)
    (fun s hs => (hYξ.2 s hs).1.sub (hY.2 s hs).1)
    (by simp [hYξ.1, hY.1])
    (fun s hs => by
      set A₁ := fderiv ℝ G (odeFlow G T ξ s)
      set A₀ := fderiv ℝ G (odeFlow G T ξ₀ s)
      set Y₁ := variationalFlow G T ξ s
      set Y₀ := variationalFlow G T ξ₀ s
      have hdec : A₁.comp Y₁ - A₀.comp Y₀ = A₁.comp (Y₁ - Y₀) + (A₁ - A₀).comp Y₀ := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      rw [hdec]
      have h1 : ‖A₁‖ ≤ M := hMb s hs _ (closedBall_subset_closedBall hρ1 (hm s hs))
      have h2 : ‖A₁ - A₀‖ ≤ ε' := hρb s hs _ (hm s hs)
      have h3 : ‖Y₀‖ ≤ B := (hB₀ s hs).trans (le_max_left _ _)
      have h4 : ‖A₁.comp (Y₁ - Y₀)‖ ≤ M * ‖Y₁ - Y₀‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have h5 : ‖(A₁ - A₀).comp Y₀‖ ≤ ε' * B :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul h2 h3 (norm_nonneg _) hε'.le)
      linarith [norm_add_le (A₁.comp (Y₁ - Y₀)) ((A₁ - A₀).comp Y₀)])
  have h6 := (hD t ht).trans (flowDiff_gronwallBound_le le_rfl (by positivity) hM ht.2)
  simp only [zero_mul, zero_add] at h6
  linarith

/-- The derivative `ξ ↦ D_ξ φ(t, ξ) = Y_ξ(t)` is continuous on the (open) set of initial values
with a solution on `[0, T]`. -/
theorem flow_fderiv_continuousOn {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun ξ => fderiv ℝ (fun ζ => odeFlow G T ζ t) ξ)
      {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} := by
  have hcont : ContinuousOn (fun ξ => variationalFlow G T ξ t)
      {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} := by
    intro ξ₁ hξ₁
    refine (Metric.continuousAt_iff.2 fun ε hε => ?_).continuousWithinAt
    obtain ⟨η, hη, hc⟩ := variationalFlow_uniform_continuous hG hT hξ₁ (ε / 2) (half_pos hε)
    exact ⟨η, hη, fun {ξ} hξ => by
      rw [dist_eq_norm]; exact (hc ξ hξ t ht).trans_lt (half_lt_self hε)⟩
  exact hcont.congr fun ξ hξ => flow_fderiv_eq hG hT hξ ht

/-- Part (iii): the time-`t` map `ξ ↦ φ(t, ξ)` is of class `C¹` near every initial value with
a solution on `[0, T]`. -/
theorem flow_contDiffAt_one {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : E}
    (h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffAt ℝ 1 (fun ξ => odeFlow G T ξ t) ξ₀ := by
  rw [contDiffAt_one_iff]
  refine ⟨fun ξ => fderiv ℝ (fun ζ => odeFlow G T ζ t) ξ,
    {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x},
    (flow_domain_isOpen hG hT).mem_nhds h₀, flow_fderiv_continuousOn hG hT ht,
    fun ξ hξ => (flow_hasFDerivAt hG hT hξ ht).differentiableAt.hasFDerivAt⟩

/-- Part (iii) on the whole domain: the time-`t` map is `C¹` on the open set of initial values
with a solution on `[0, T]`. -/
theorem flow_contDiffOn_one {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ 1 (fun ξ => odeFlow G T ξ t)
      {ξ : E | ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x} :=
  fun _ hξ => (flow_contDiffAt_one hG hT hξ ht).contDiffWithinAt

end FlowDifferentiability

section FlowDifferentiabilityInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Non-vacuity: for the linear field `G(x) = c x`, `t ↦ e^{ct} ξ` solves `ẋ = G(x)`,
`x(0) = ξ` on every `[0, T]`. -/
theorem flow_linear_solution (c T : ℝ) (ξ : E) :
    IsIVPSolutionOn (fun z _ => c • z) univ ξ 0 (Icc 0 T) (fun t => Real.exp (c * t) • ξ) := by
  refine ⟨by simp, fun t _ => ⟨?_, mem_univ _⟩⟩
  have h := ((hasDerivAt_id t).const_mul c).exp.smul_const ξ
  simp only [id_eq, mul_one] at h
  convert h.hasDerivWithinAt using 1
  change c • (Real.exp (c * t) • ξ) = (Real.exp (c * t) * c) • ξ
  rw [smul_smul, mul_comm]

/-- Non-vacuity check of the derivative: for `G(x) = c x` the flow derivative is
`D_ξ φ(t, ξ₀) = e^{ct} I` (the variational solution), as the explicit flow `e^{ct} ξ` says. -/
theorem flow_linear_fderiv [FiniteDimensional ℝ E] (c : ℝ) {T : ℝ} (hT : 0 ≤ T) (ξ₀ : E)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderiv ℝ (fun ξ => odeFlow (fun z : E => c • z) T ξ t) ξ₀ =
      Real.exp (c * t) • ContinuousLinearMap.id ℝ E := by
  have hG : ContDiff ℝ 1 (fun z : E => c • z) := contDiff_id.const_smul c
  have h₀ : ∃ x : ℝ → E, IsIVPSolutionOn (fun z _ => c • z) univ ξ₀ 0 (Icc 0 T) x :=
    ⟨_, flow_linear_solution c T ξ₀⟩
  rw [flow_fderiv_eq hG hT h₀ ht]
  refine variationalFlow_eqOn hG hT h₀
    (Y := fun s => Real.exp (c * s) • ContinuousLinearMap.id ℝ E)
    ⟨by simp, fun s _ => ⟨?_, mem_univ _⟩⟩ ht
  have hd : fderiv ℝ (fun z : E => c • z) (odeFlow (fun z : E => c • z) T ξ₀ s) =
      c • ContinuousLinearMap.id ℝ E := ((hasFDerivAt_id _).const_smul c).fderiv
  simp only [variationalField, hd]
  have h := ((hasDerivAt_id s).const_mul c).exp.smul_const (ContinuousLinearMap.id ℝ E)
  simp only [id_eq, mul_one] at h
  convert h.hasDerivWithinAt using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, mul_comm]

end FlowDifferentiabilityInstances

section FlowDifferentiabilityBook

/-- Acemoglu, system (B.20), MS p. 1170, `ẋ = G(x)` with `G : ℝⁿ → ℝⁿ` continuously
differentiable (the book's standing hypothesis in §B.4). Differentiable dependence on the
initial condition, a supporting result for Theorem B.7 (Grobman–Hartman), Theorem 7.19 (stable
manifold) and Theorem 7.2 (maximum principle), which the book uses without proof: if the
solution from `ξ₀` exists on `[0, T]`, nearby initial values have solutions on `[0, T]`, and for
each `t ∈ [0, T]` the time-`t` map is strictly differentiable at `ξ₀` with derivative the
solution of the variational equation, and `C¹` near `ξ₀`. -/
theorem equation_B_20_flow_differentiable {n : ℕ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 ≤ T) {ξ₀ : Fin n → ℝ}
    (h₀ : ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn (fun z _ => G z) univ ξ₀ 0 (Icc 0 T) x) :
    (∃ δ > 0, ∀ ξ ∈ ball ξ₀ δ,
      ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn (fun z _ => G z) univ ξ 0 (Icc 0 T) x) ∧
    ∀ t ∈ Icc 0 T,
      HasStrictFDerivAt (fun ξ => odeFlow G T ξ t) (variationalFlow G T ξ₀ t) ξ₀ ∧
      ContDiffAt ℝ 1 (fun ξ => odeFlow G T ξ t) ξ₀ := by
  obtain ⟨δ, hδ, _C, hδb⟩ := flow_exists_nhds hG hT h₀
  exact ⟨⟨δ, hδ, fun ξ hξ => (hδb ξ hξ).1⟩, fun t ht =>
    ⟨flow_hasStrictFDerivAt hG hT h₀ ht, flow_contDiffAt_one hG hT h₀ ht⟩⟩

end FlowDifferentiabilityBook

end Acemoglu.DifferentialEquations
