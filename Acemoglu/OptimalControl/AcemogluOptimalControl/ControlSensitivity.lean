/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluOptimalControl.FirstVariation

/-! # Sensitivity of a controlled ODE to its control (tool for Theorems 7.2, 7.6)

Analytic machinery behind the fixed-endpoint necessary conditions of Acemoglu, *Introduction to
Modern Economic Growth*, §7.1–§7.2 (MS pp. 264–272). For a state equation `ż = G(t, z, u)` on
`[0, T]` with `G` continuously differentiable in `(z, u)` (derivative jointly continuous in
`(t, z, u)`), a reference solution `(ẑ, û)` with `û` continuous, and a finite-dimensional family
of control perturbations `u_ε(t) = û(t) + V(t) ε` (`V` continuous, `ε ∈ P`):

* `sensitivity_uniform_near`: a continuous map is uniformly continuous near a compact set.
* `sensitivity_tube`: uniform strict linearisation of `G` in a tube around the reference path.
* `sensitivity_retract_coef`, `sensitivity_retract`: the radial retraction onto a closed ball is
  `2`-Lipschitz in any normed space.
* `sensitivity_exists`: existence on `[0, T]` of a solution of `ẇ = H(t, w)`, `w(0) = 0`, for a
  field Lipschitz on a ball whose Grönwall bound stays in the ball (Picard–Lindelöf applied to
  the field truncated by the radial retraction).
* `sensitivity_linear_exists`: the linearised (variational) equation
  `Ξ̇ = D G(t, ẑ, û) ∘ (Ξ, V)`, `Ξ(0) = 0`, in the operator space `P →L Z`.
* `sensitivity_hasStrictFDerivAt`: the perturbed state `z_ε` exists on `[0, T]` for small `ε`,
  `z_0 = ẑ`, and `ε ↦ z_ε(T)` is strictly differentiable at `0` with derivative `Ξ(T)`.
* `sensitivity_linear_backward`: a linear equation `ż = B(t) z + c(t)` with a terminal value.
* `sensitivity_globalize`: a function `C¹` on `[a, b]` (one-sided derivatives at the ends) agrees
  on `[a, b]` with a function `C¹` on all of `ℝ`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology Metric Acemoglu.DifferentialEquations
open scoped NNReal

section ControlSensitivity

variable {Z U P : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A map continuous at every point of a compact set `K` is uniformly continuous near `K`:
`h b` is close to `h a` whenever `a ∈ K` and `b` is close to `a`. -/
theorem sensitivity_uniform_near {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : Set α} (hK : IsCompact K) {h : α → β} (hc : ∀ a ∈ K, ContinuousAt h a) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ K, ∀ b, dist a b < δ → dist (h a) (h b) < ε := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt h hc (Metric.dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun a ha b hab => hsub hab ha⟩

/-- Uniform strict linearisation in a tube: if `G(t, ·)` has derivative `DG(t, ·)`, jointly
continuous in `(t, p)`, then along a path `P̂` continuous on a compact `S`, for every `ω > 0`
there is `δ > 0` with `‖G(t,p) − G(t,q) − DG(t, P̂ t)(p − q)‖ ≤ ω ‖p − q‖` for `p, q` within
`δ` of `P̂ t`. -/
theorem sensitivity_tube {G : ℝ → Z × U → Z} {DG : ℝ → Z × U → (Z × U →L[ℝ] Z)}
    (hG : ∀ t p, HasFDerivAt (G t) (DG t p) p)
    (hDG : Continuous fun q : ℝ × (Z × U) => DG q.1 q.2) {S : Set ℝ} (hS : IsCompact S)
    {Ph : ℝ → Z × U} (hP : ContinuousOn Ph S) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ t ∈ S, ∀ p q : Z × U, ‖p - Ph t‖ ≤ δ → ‖q - Ph t‖ ≤ δ →
      ‖G t p - G t q - DG t (Ph t) (p - q)‖ ≤ ω * ‖p - q‖ := by
  have hK : IsCompact ((fun t => (t, Ph t)) '' S) :=
    hS.image_of_continuousOn (continuousOn_id.prodMk hP)
  obtain ⟨δ, hδ, hu⟩ := sensitivity_uniform_near hK
    (h := fun q : ℝ × (Z × U) => DG q.1 q.2) (fun _ _ => hDG.continuousAt) hω
  refine ⟨δ / 2, half_pos hδ, fun t ht p q hp hq => ?_⟩
  have hball : ∀ z ∈ closedBall (Ph t) (δ / 2), ‖DG t z - DG t (Ph t)‖ ≤ ω := by
    intro z hz
    rw [mem_closedBall] at hz
    have hd : dist (t, Ph t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, dist_comm]
      exact max_lt hδ (by linarith)
    have := hu (t, Ph t) ⟨t, ht, rfl⟩ (t, z) hd
    rw [dist_eq_norm] at this
    rw [norm_sub_rev]
    exact this.le
  exact (convex_closedBall (Ph t) (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := G t) (fun z _ => (hG t z).hasFDerivWithinAt) hball
    (by rw [mem_closedBall, dist_eq_norm]; exact hq)
    (by rw [mem_closedBall, dist_eq_norm]; exact hp)

/-- The coefficient `c(a) = min 1 (ρ / a)` of the radial retraction satisfies
`|c(A) − c(B)| B ≤ |A − B|` for `A, B ≥ 0`. -/
theorem sensitivity_retract_coef {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |min 1 (ρ / A) - min 1 (ρ / B)| * B ≤ |A - B| := by
  rcases hA.eq_or_lt with rfl | hA'
  · have h1 : 0 ≤ min 1 (ρ / B) := le_min zero_le_one (div_nonneg hρ.le hB)
    have h2 : min 1 (ρ / B) ≤ 1 := min_le_left _ _
    rw [div_zero, min_eq_right zero_le_one, zero_sub, abs_neg, abs_of_nonneg h1, zero_sub,
      abs_neg, abs_of_nonneg hB]
    nlinarith
  rcases hB.eq_or_lt with rfl | hB'
  · simp
  rcases le_or_gt A ρ with hAρ | hAρ <;> rcases le_or_gt B ρ with hBρ | hBρ
  · rw [min_eq_left ((one_le_div hA').2 hAρ), min_eq_left ((one_le_div hB').2 hBρ)]
    simp
  · rw [min_eq_left ((one_le_div hA').2 hAρ), min_eq_right ((div_le_one hB').2 hBρ.le)]
    have h : ρ / B * B = ρ := div_mul_cancel₀ ρ hB'.ne'
    have h1 : ρ / B ≤ 1 := (div_le_one hB').2 hBρ.le
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), sub_mul, one_mul, h]
    linarith
  · rw [min_eq_right ((div_le_one hA').2 hAρ.le), min_eq_left ((one_le_div hB').2 hBρ)]
    have h1 : ρ / A ≤ 1 := (div_le_one hA').2 hAρ.le
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    have h2 : ρ / A * A = ρ := div_mul_cancel₀ ρ hA'.ne'
    have h3 : 0 ≤ (1 - ρ / A) := by linarith
    nlinarith
  · rw [min_eq_right ((div_le_one hA').2 hAρ.le), min_eq_right ((div_le_one hB').2 hBρ.le)]
    have h : (ρ / A - ρ / B) * B = ρ / A * (B - A) := by field_simp
    have h' : |ρ / A - ρ / B| * B = |(ρ / A - ρ / B) * B| := by rw [abs_mul, abs_of_pos hB']
    rw [h', h, abs_mul, abs_of_pos (div_pos hρ hA'), abs_sub_comm]
    have h1 : ρ / A ≤ 1 := (div_le_one hA').2 hAρ.le
    nlinarith [abs_nonneg (A - B)]

/-- The radial retraction `w ↦ min 1 (ρ / ‖w‖) • w` onto the closed ball of radius `ρ > 0`: it is
`2`-Lipschitz, lands in the ball, does not increase norms and fixes the ball. -/
theorem sensitivity_retract {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R : Z → Z, (∀ w w', ‖R w - R w'‖ ≤ 2 * ‖w - w'‖) ∧ (∀ w, ‖R w‖ ≤ ρ) ∧
      (∀ w, ‖R w‖ ≤ ‖w‖) ∧ ∀ w, ‖w‖ ≤ ρ → R w = w := by
  have hc0 : ∀ w : Z, 0 ≤ min 1 (ρ / ‖w‖) := fun w =>
    le_min zero_le_one (div_nonneg hρ.le (norm_nonneg w))
  have hc1 : ∀ w : Z, min 1 (ρ / ‖w‖) ≤ 1 := fun w => min_le_left _ _
  have hn : ∀ w : Z, ‖min 1 (ρ / ‖w‖) • w‖ = min 1 (ρ / ‖w‖) * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 w)]
  refine ⟨fun w => min 1 (ρ / ‖w‖) • w, fun w w' => ?_, fun w => ?_, fun w => ?_, fun w hw => ?_⟩
  · have heq : min 1 (ρ / ‖w‖) • w - min 1 (ρ / ‖w'‖) • w' =
        min 1 (ρ / ‖w‖) • (w - w') + (min 1 (ρ / ‖w‖) - min 1 (ρ / ‖w'‖)) • w' := by
      rw [smul_sub, sub_smul]; abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc0 w)]
    have h1 := sensitivity_retract_coef hρ (norm_nonneg w) (norm_nonneg w')
    have h2 := abs_norm_sub_norm_le w w'
    have h3 : min 1 (ρ / ‖w‖) * ‖w - w'‖ ≤ ‖w - w'‖ := by
      nlinarith [hc1 w, norm_nonneg (w - w')]
    linarith
  · rw [hn]
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; simp [hρ.le]
    · calc min 1 (ρ / ‖w‖) * ‖w‖ ≤ ρ / ‖w‖ * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
        _ = ρ := div_mul_cancel₀ ρ h.ne'
  · rw [hn]
    nlinarith [hc1 w, norm_nonneg w]
  · rcases (norm_nonneg w).eq_or_lt with h | h
    · change min 1 (ρ / ‖w‖) • w = w
      rw [norm_eq_zero.1 h.symm, smul_zero]
    · change min 1 (ρ / ‖w‖) • w = w
      rw [min_eq_left ((one_le_div h).2 hw), one_smul]

/-- Existence on `[0, T]` for `ẇ = H(t, w)`, `w(0) = 0`, when `H(t, ·)` is `K`-Lipschitz on the
closed ball of radius `ρ`, continuous in `t`, `‖H(t, 0)‖ ≤ β`, and the Grönwall bound
`gronwallBound 0 K β T` is `< ρ`; the solution obeys the Grönwall bound (so it stays in the
ball). Proof: Picard–Lindelöf for the field truncated by the radial retraction. -/
theorem sensitivity_exists [CompleteSpace Z] {H : ℝ → Z → Z} {T ρ K β : ℝ} (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hc : ∀ w, ‖w‖ ≤ ρ → ContinuousOn (fun t => H t w) (Icc 0 T))
    (hl : ∀ t ∈ Icc 0 T, ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖H t w - H t w'‖ ≤ K * ‖w - w'‖)
    (h0 : ∀ t ∈ Icc 0 T, ‖H t 0‖ ≤ β) (hsmall : gronwallBound 0 K β T < ρ) :
    ∃ w : ℝ → Z, w 0 = 0 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt w (H t (w t)) (Icc 0 T) t ∧ ‖w t‖ ≤ gronwallBound 0 K β t := by
  obtain ⟨R, hRl, hRρ, hRn, hRfix⟩ := sensitivity_retract (Z := Z) hρ
  have hFl : ∀ t ∈ Icc 0 T, ∀ w w', ‖H t (R w) - H t (R w')‖ ≤ 2 * K * ‖w - w'‖ :=
    fun t ht w w' => (hl t ht _ _ (hRρ w) (hRρ w')).trans
      (by nlinarith [hRl w w', norm_nonneg (R w - R w')])
  have hFb : ∀ t ∈ Icc 0 T, ∀ w, ‖H t (R w)‖ ≤ K * ‖R w‖ + β := by
    intro t ht w
    have h1 := hl t ht (R w) 0 (hRρ w) (by simpa using hρ.le)
    rw [sub_zero] at h1
    have h2 := norm_sub_norm_le (H t (R w)) (H t 0)
    linarith [h0 t ht]
  set L : ℝ≥0 := ⟨K * ρ + β, by positivity⟩ with hL
  set a : ℝ≥0 := ⟨(K * ρ + β) * T, by positivity⟩ with ha
  have hPL : IsPicardLindelof (fun t w => H t (R w)) (tmin := 0) (tmax := T)
      ⟨0, le_rfl, hT⟩ 0 a 0 L ⟨2 * K, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun w _ => hc (R w) (hRρ w), fun t ht w _ => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun w _ w' _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact hFl t ht w w'
    · refine (hFb t ht w).trans ?_
      change K * ‖R w‖ + β ≤ K * ρ + β
      nlinarith [hRρ w]
    · change (K * ρ + β) * max (T - 0) (0 - 0) ≤ (K * ρ + β) * T - 0
      rw [max_eq_left (by linarith), sub_zero, sub_zero]
  obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0) (α := α)
    (v := fun t => H t (R (α t))) hαd hα0 (K := K) (M := β) fun t ht => by
      rw [sub_zero]
      exact (hFb t ht (α t)).trans (by nlinarith [hRn (α t)])
  have hin : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ gronwallBound 0 K β t := fun t ht => by
    simpa using hbd t ht
  refine ⟨α, hα0, fun t ht => ⟨?_, hin t ht⟩⟩
  have hle : ‖α t‖ ≤ ρ := ((hin t ht).trans (gronwallBound_mono le_rfl hβ hK ht.2)).trans
    hsmall.le
  have := hαd t ht
  rwa [hRfix (α t) hle] at this

/-- The linearised (variational) equation in operator form: for `A(t) : Z × U →L Z` and
`V(t) : P →L U` continuous on `[0, T]` there is `Ξ : ℝ → (P →L Z)` with `Ξ(0) = 0` and
`Ξ̇ = A(t) ∘ (Ξ, V(t))` on `[0, T]` (Acemoglu's linearised state, (7.4), for a whole family of
variations at once). -/
theorem sensitivity_linear_exists [CompleteSpace Z] {A : ℝ → Z × U →L[ℝ] Z}
    {V : ℝ → P →L[ℝ] U} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hV : ContinuousOn V (Icc 0 T)) :
    ∃ Ξ : ℝ → P →L[ℝ] Z, Ξ 0 = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Ξ ((A t).comp ((Ξ t).prod (V t))) (Icc 0 T) t := by
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨BV, hBV⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  set K := max KA 0
  have hK : 0 ≤ K := le_max_right _ _
  set B := max BV 0
  have hB : 0 ≤ B := le_max_right _ _
  have hAb : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K := fun t ht => (hKA t ht).trans (le_max_left _ _)
  have hVb : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ B := fun t ht => (hBV t ht).trans (le_max_left _ _)
  have hprod : ∀ (X : P →L[ℝ] Z) (Y : P →L[ℝ] U), ‖X.prod Y‖ = max ‖X‖ ‖Y‖ := fun X Y =>
    ContinuousLinearMap.opNorm_prod X Y
  have hg0 : 0 ≤ gronwallBound 0 K (K * B) T := by
    have := gronwallBound_mono le_rfl (by positivity : 0 ≤ K * B) hK hT
    rwa [gronwallBound_x0] at this
  obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := P →L[ℝ] Z)
    (H := fun t X => (A t).comp (X.prod (V t))) (ρ := gronwallBound 0 K (K * B) T + 1)
    (K := K) (β := K * B) hT (by linarith) hK (by positivity)
    (fun X _ => hA.clm_comp
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
        (continuousOn_const.prodMk hV)))
    (fun t ht X X' _ _ => by
      have heq : (A t).comp (X.prod (V t)) - (A t).comp (X'.prod (V t)) =
          (A t).comp ((X - X').prod 0) := by
        ext e
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, zero_apply]
        rw [← (A t).map_sub, Prod.mk_sub_mk, sub_self]
      rw [heq]
      refine ((A t).opNorm_comp_le _).trans ?_
      rw [hprod, norm_zero, max_eq_left (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hAb t ht) (norm_nonneg _))
    (fun t ht => by
      refine ((A t).opNorm_comp_le _).trans ?_
      rw [hprod, norm_zero, max_eq_right (norm_nonneg _)]
      exact mul_le_mul (hAb t ht) (hVb t ht) (norm_nonneg _) hK)
    (by linarith)
  exact ⟨w, hw0, fun t ht => (hw t ht).1⟩

/-- **Sensitivity of the state to the control** (strict differentiability of the endpoint map).
Let `ż = G(t, z, u)` with `G(t, ·)` differentiable, `G` and its derivative `DG` jointly
continuous, `(ẑ, û)` a solution on `[0, T]` with `û` continuous, and `u_ε(t) = û(t) + V(t) ε`
(`V` continuous, `ε ∈ P`). Then there are states `z_ε` (`sol ε`) with `z_ε(0) = ẑ(0)` solving
the perturbed equation on `[0, T]` for all small `ε`, `z_0 = ẑ` on `[0, T]`, and
`ε ↦ z_ε(T)` is strictly differentiable at `0` with derivative `Ξ(T)`, where `Ξ` solves the
linearised equation `Ξ̇ = DG(t, ẑ, û) ∘ (Ξ, V)`, `Ξ(0) = 0`. -/
theorem sensitivity_hasStrictFDerivAt [CompleteSpace Z] {G : ℝ → Z × U → Z}
    {DG : ℝ → Z × U → (Z × U →L[ℝ] Z)} (hG : ∀ t p, HasFDerivAt (G t) (DG t p) p)
    (hGc : Continuous fun q : ℝ × (Z × U) => G q.1 q.2)
    (hDG : Continuous fun q : ℝ × (Z × U) => DG q.1 q.2) {T : ℝ} (hT : 0 ≤ T)
    {zh : ℝ → Z} {uh : ℝ → U}
    (hzh : ∀ t ∈ Icc 0 T, HasDerivWithinAt zh (G t (zh t, uh t)) (Icc 0 T) t)
    (huh : ContinuousOn uh (Icc 0 T)) {V : ℝ → P →L[ℝ] U} (hV : ContinuousOn V (Icc 0 T)) :
    ∃ (sol : P → ℝ → Z) (Ξ : ℝ → P →L[ℝ] Z), Ξ 0 = 0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Ξ ((DG t (zh t, uh t)).comp ((Ξ t).prod (V t)))
        (Icc 0 T) t) ∧
      (∀ᶠ ε in 𝓝 0, sol ε 0 = zh 0 ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (sol ε) (G t (sol ε t, uh t + V t ε)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, sol 0 t = zh t) ∧ HasStrictFDerivAt (fun ε => sol ε T) (Ξ T) 0 := by
  classical
  set S := Icc (0 : ℝ) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hzc : ContinuousOn zh S := fun t ht => (hzh t ht).continuousWithinAt
  have hPc : ContinuousOn (fun t => (zh t, uh t)) S := hzc.prodMk huh
  have hAc : ContinuousOn (fun t => DG t (zh t, uh t)) S :=
    hDG.comp_continuousOn (continuousOn_id.prodMk hPc)
  obtain ⟨K1, hK1⟩ := hS.exists_bound_of_continuousOn hAc
  obtain ⟨B1, hB1⟩ := hS.exists_bound_of_continuousOn hV
  set K := max K1 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hKb : ∀ t ∈ S, ‖DG t (zh t, uh t)‖ ≤ K := fun t ht =>
    (hK1 t ht).trans (le_max_left _ _)
  set Bv := max B1 0 with hBvdef
  have hBv : 0 ≤ Bv := le_max_right _ _
  have hVb : ∀ t ∈ S, ‖V t‖ ≤ Bv := fun t ht => (hB1 t ht).trans (le_max_left _ _)
  have hVe : ∀ t ∈ S, ∀ ε : P, ‖V t ε‖ ≤ Bv * ‖ε‖ := fun t ht ε =>
    ((V t).le_opNorm ε).trans (mul_le_mul_of_nonneg_right (hVb t ht) (norm_nonneg ε))
  have hAe : ∀ t ∈ S, ∀ p : Z × U, ‖DG t (zh t, uh t) p‖ ≤ K * ‖p‖ := fun t ht p =>
    ((DG t (zh t, uh t)).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (hKb t ht) (norm_nonneg p))
  obtain ⟨δ₀, hδ₀, htube⟩ := sensitivity_tube hG hDG hS hPc one_pos
  set M := K + 1 with hMdef
  have hM : 0 ≤ M := by positivity
  have hlip : ∀ t ∈ S, ∀ p q : Z × U, ‖p - (zh t, uh t)‖ ≤ δ₀ → ‖q - (zh t, uh t)‖ ≤ δ₀ →
      ‖G t p - G t q‖ ≤ M * ‖p - q‖ := by
    intro t ht p q hp hq
    have h1 := htube t ht p q hp hq
    have h2 := hAe t ht (p - q)
    have h3 := norm_sub_norm_le (G t p - G t q) (DG t (zh t, uh t) (p - q))
    rw [hMdef]
    linarith
  have hpn : ∀ (a : Z) (b : U), ‖(a, b)‖ = max ‖a‖ ‖b‖ := fun a b => rfl
  set Γ := gronwallBound 0 M 1 T with hΓdef
  have hΓt : ∀ t ∈ S, gronwallBound 0 M 1 t ≤ Γ := fun t ht =>
    gronwallBound_mono le_rfl zero_le_one hM ht.2
  have hΓ : 0 ≤ Γ := by
    have := hΓt 0 ⟨le_rfl, hT⟩
    rwa [gronwallBound_x0] at this
  set C₁ := M * Bv * Γ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set r₀ := δ₀ / (2 * (C₁ + Bv + 1)) with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  have hr₀C : ∀ ε : P, ‖ε‖ < r₀ → (C₁ + Bv) * ‖ε‖ < δ₀ / 2 := by
    intro ε hε
    rw [hr₀def, lt_div_iff₀ (by positivity)] at hε
    nlinarith [norm_nonneg ε]
  have hVsmall : ∀ ε : P, ‖ε‖ < r₀ → ∀ t ∈ S, ‖V t ε‖ ≤ δ₀ / 2 := fun ε hε t ht =>
    (hVe t ht ε).trans (by nlinarith [hr₀C ε hε, norm_nonneg ε])
  -- solutions of the perturbed equation in the tube
  set Good : P → (ℝ → Z) → Prop := fun ε w => w 0 = zh 0 ∧
    (∀ t ∈ S, HasDerivWithinAt w (G t (w t, uh t + V t ε)) S t) ∧
    ∀ t ∈ S, ‖w t - zh t‖ ≤ δ₀ / 2 with hGood
  have hex : ∀ ε : P, ‖ε‖ < r₀ → ∃ w, Good ε w := by
    intro ε hε
    have hCε := hr₀C ε hε
    have hmem : ∀ t ∈ S, ∀ w : Z, ‖w‖ ≤ δ₀ / 2 →
        ‖(zh t + w, uh t + V t ε) - (zh t, uh t)‖ ≤ δ₀ := by
      intro t ht w hw
      rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, hpn]
      exact max_le (by linarith) (by linarith [hVsmall ε hε t ht])
    have hgb : gronwallBound 0 M (M * (Bv * ‖ε‖)) T < δ₀ / 2 := by
      rw [variational_gronwallBound_linear]
      have : M * (Bv * ‖ε‖) * Γ = C₁ * ‖ε‖ := by rw [hC₁]; ring
      rw [← hΓdef, this]
      nlinarith [norm_nonneg ε]
    obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := Z)
      (H := fun t w => G t (zh t + w, uh t + V t ε) - G t (zh t, uh t)) (ρ := δ₀ / 2) (K := M)
      (β := M * (Bv * ‖ε‖)) hT (half_pos hδ₀) hM (by positivity)
      (fun w _ => (hGc.comp_continuousOn (continuousOn_id.prodMk
        ((hzc.add continuousOn_const).prodMk (huh.add (hV.clm_apply continuousOn_const))))).sub
        (hGc.comp_continuousOn (continuousOn_id.prodMk hPc)))
      (fun t ht w w' hw hw' => by
        rw [sub_sub_sub_cancel_right]
        refine (hlip t ht _ _ (hmem t ht w hw) (hmem t ht w' hw')).trans (le_of_eq ?_)
        rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, sub_self, hpn, norm_zero,
          max_eq_left (norm_nonneg _)])
      (fun t ht => by
        refine (hlip t ht _ _ (hmem t ht 0 (by rw [norm_zero]; exact (half_pos hδ₀).le))
          (by rw [sub_self, norm_zero]; exact hδ₀.le)).trans ?_
        rw [Prod.mk_sub_mk, add_zero, sub_self, add_sub_cancel_left, hpn, norm_zero,
          max_eq_right (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hVe t ht ε) hM)
      hgb
    refine ⟨fun t => zh t + w t, by simp [hw0], fun t ht => ?_, fun t ht => ?_⟩
    · have := (hzh t ht).add (hw t ht).1
      rwa [add_sub_cancel] at this
    · rw [add_sub_cancel_left]
      exact ((hw t ht).2.trans (gronwallBound_mono le_rfl (by positivity) hM ht.2)).trans
        hgb.le
  set sol : P → ℝ → Z := fun ε => if h : ∃ w, Good ε w then h.choose else zh with hsol
  have hsolG : ∀ ε : P, ‖ε‖ < r₀ → Good ε (sol ε) := by
    intro ε hε
    have h := hex ε hε
    simp only [hsol, h, ↓reduceDIte]
    exact h.choose_spec
  clear_value sol
  -- two solutions in the tube are Lipschitz in the parameter
  have hdiff : ∀ ε ε' : P, ‖ε‖ < r₀ → ‖ε'‖ < r₀ → ∀ w w', Good ε w → Good ε' w' →
      ∀ t ∈ S, ‖w t - w' t‖ ≤ C₁ * ‖ε - ε'‖ := by
    intro ε ε' hε hε' w w' hw hw' t ht
    have hmem : ∀ (e : P) (v : ℝ → Z), ‖e‖ < r₀ → Good e v → ∀ t ∈ S,
        ‖(v t, uh t + V t e) - (zh t, uh t)‖ ≤ δ₀ := by
      intro e v he hv t ht
      rw [Prod.mk_sub_mk, add_sub_cancel_left, hpn]
      exact max_le ((hv.2.2 t ht).trans (by linarith)) ((hVsmall e he t ht).trans (by linarith))
    have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0)
      (α := fun t => w t - w' t)
      (v := fun t => G t (w t, uh t + V t ε) - G t (w' t, uh t + V t ε'))
      (K := M) (M := M * (Bv * ‖ε - ε'‖))
      (fun t ht => (hw.2.1 t ht).sub (hw'.2.1 t ht)) (by simp [hw.1, hw'.1])
      (fun t ht => by
        rw [sub_zero]
        refine (hlip t ht _ _ (hmem ε w hε hw t ht) (hmem ε' w' hε' hw' t ht)).trans ?_
        rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← map_sub, hpn]
        have h1 := hVe t ht (ε - ε')
        have hmax : max ‖w t - w' t‖ ‖V t (ε - ε')‖ ≤ ‖w t - w' t‖ + Bv * ‖ε - ε'‖ :=
          max_le (by nlinarith [norm_nonneg (ε - ε')]) (by linarith [norm_nonneg (w t - w' t)])
        nlinarith)
    have h := hbd t ht
    rw [sub_zero, sub_zero, variational_gronwallBound_linear] at h
    refine h.trans ?_
    have h2 := hΓt t ht
    have h3 : 0 ≤ M * (Bv * ‖ε - ε'‖) := by positivity
    calc M * (Bv * ‖ε - ε'‖) * gronwallBound 0 M 1 t ≤ M * (Bv * ‖ε - ε'‖) * Γ :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = C₁ * ‖ε - ε'‖ := by rw [hC₁]; ring
  have hzG : Good 0 zh := ⟨rfl, fun t ht => by simpa using hzh t ht, fun t _ => by
    rw [sub_self, norm_zero]; exact (half_pos hδ₀).le⟩
  have h0r : ‖(0 : P)‖ < r₀ := by simpa using hr₀
  have hsol0 : ∀ t ∈ S, sol 0 t = zh t := fun t ht => by
    have h := hdiff 0 0 h0r h0r (sol 0) zh (hsolG 0 h0r) hzG t ht
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  obtain ⟨Ξ, hΞ0, hΞ⟩ := sensitivity_linear_exists (P := P) hT hAc hV
  refine ⟨sol, Ξ, hΞ0, hΞ, ?_, hsol0, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : P) hr₀] with ε hε
    rw [mem_ball_zero_iff] at hε
    exact ⟨(hsolG ε hε).1, (hsolG ε hε).2.1⟩
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set ΓK := gronwallBound 0 K 1 T with hΓKdef
  have hΓK : 0 ≤ ΓK := by
    have := gronwallBound_mono le_rfl zero_le_one hK hT
    rwa [gronwallBound_x0] at this
  set C₂ := C₁ + Bv with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set ω := c / (C₂ * ΓK + 1) with hωdef
  have hω : 0 < ω := by positivity
  have hωc : ω * C₂ * ΓK ≤ c := by
    have : ω * (C₂ * ΓK + 1) = c := div_mul_cancel₀ c (by positivity)
    nlinarith
  obtain ⟨δω, hδω, htω⟩ := sensitivity_tube hG hDG hS hPc hω
  set r := min r₀ (δω / (C₂ + 1)) with hrdef
  have hr : 0 < r := lt_min hr₀ (by positivity)
  filter_upwards [Metric.ball_mem_nhds ((0 : P), (0 : P)) hr] with p hp
  obtain ⟨ε, ε'⟩ := p
  simp only [mem_ball, Prod.dist_eq, dist_zero_right] at hp
  have hε : ‖ε‖ < r := (le_max_left _ _).trans_lt hp
  have hε' : ‖ε'‖ < r := (le_max_right _ _).trans_lt hp
  have hεr₀ : ‖ε‖ < r₀ := hε.trans_le (min_le_left _ _)
  have hεr₀' : ‖ε'‖ < r₀ := hε'.trans_le (min_le_left _ _)
  have hsmallω : ∀ e : P, ‖e‖ < r → C₂ * ‖e‖ ≤ δω := by
    intro e he
    have h1 : ‖e‖ < δω / (C₂ + 1) := he.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg e]
  have hGε := hsolG ε hεr₀
  have hGε' := hsolG ε' hεr₀'
  have hmemω : ∀ e : P, ‖e‖ < r → ∀ t ∈ S,
      ‖(sol e t, uh t + V t e) - (zh t, uh t)‖ ≤ δω := by
    intro e he t ht
    have hc1 := hdiff e 0 (he.trans_le (min_le_left _ _)) h0r (sol e) zh
      (hsolG e (he.trans_le (min_le_left _ _))) hzG t ht
    rw [sub_zero] at hc1
    rw [Prod.mk_sub_mk, add_sub_cancel_left, hpn]
    have h2 := hVe t ht e
    have h3 := hsmallω e he
    have h4 : 0 ≤ Bv * ‖e‖ := by positivity
    have h5 : 0 ≤ C₁ * ‖e‖ := by positivity
    have h6 : C₂ * ‖e‖ = C₁ * ‖e‖ + Bv * ‖e‖ := by rw [hC₂]; ring
    exact max_le (by linarith) (by linarith)
  have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0)
    (α := fun t => sol ε t - sol ε' t - Ξ t (ε - ε'))
    (v := fun t => G t (sol ε t, uh t + V t ε) - G t (sol ε' t, uh t + V t ε') -
      (DG t (zh t, uh t)).comp ((Ξ t).prod (V t)) (ε - ε'))
    (K := K) (M := ω * (C₂ * ‖ε - ε'‖))
    (fun t ht => ((hGε.2.1 t ht).sub (hGε'.2.1 t ht)).sub (by
      simpa using (hΞ t ht).clm_apply (hasDerivWithinAt_const t S (ε - ε'))))
    (by simp [hGε.1, hGε'.1, hΞ0])
    (fun t ht => by
      rw [sub_zero]
      set pε : Z × U := (sol ε t, uh t + V t ε) with hpε
      set pε' : Z × U := (sol ε' t, uh t + V t ε') with hpε'
      set D := sol ε t - sol ε' t - Ξ t (ε - ε') with hD
      have hq : pε - pε' - (D, 0) = ((Ξ t).prod (V t)) (ε - ε') := by
        refine Prod.ext ?_ ?_
        · simp only [hpε, hpε', hD, Prod.fst_sub, ContinuousLinearMap.prod_apply, map_sub]
          abel
        · simp only [hpε, hpε', Prod.snd_sub, ContinuousLinearMap.prod_apply, map_sub, sub_zero]
          abel
      have hsplit : G t pε - G t pε' - (DG t (zh t, uh t)).comp ((Ξ t).prod (V t)) (ε - ε') =
          (G t pε - G t pε' - DG t (zh t, uh t) (pε - pε')) + DG t (zh t, uh t) (D, 0) := by
        rw [ContinuousLinearMap.comp_apply, ← hq, map_sub]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h1 := htω t ht pε pε' (hmemω ε hε t ht) (hmemω ε' hε' t ht)
      have h2 := hAe t ht (D, 0)
      rw [hpn, norm_zero, max_eq_left (norm_nonneg _)] at h2
      have hpp : ‖pε - pε'‖ ≤ C₂ * ‖ε - ε'‖ := by
        rw [hpε, hpε', Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← map_sub, hpn]
        have h3 := hdiff ε ε' hεr₀ hεr₀' (sol ε) (sol ε') hGε hGε' t ht
        have h4 := hVe t ht (ε - ε')
        have h5 : 0 ≤ Bv * ‖ε - ε'‖ := by positivity
        have h6 : 0 ≤ C₁ * ‖ε - ε'‖ := by positivity
        have h7 : C₂ * ‖ε - ε'‖ = C₁ * ‖ε - ε'‖ + Bv * ‖ε - ε'‖ := by rw [hC₂]; ring
        exact max_le (by linarith) (by linarith)
      have h5 : ω * ‖pε - pε'‖ ≤ ω * (C₂ * ‖ε - ε'‖) := mul_le_mul_of_nonneg_left hpp hω.le
      linarith)
  have h := hbd T ⟨hT, le_rfl⟩
  rw [sub_zero, sub_zero, variational_gronwallBound_linear, ← hΓKdef] at h
  change ‖sol ε T - sol ε' T - Ξ T (ε - ε')‖ ≤ c * ‖ε - ε'‖
  refine h.trans ?_
  have : ω * (C₂ * ‖ε - ε'‖) * ΓK = (ω * C₂ * ΓK) * ‖ε - ε'‖ := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hωc (norm_nonneg _)

/-- A function with one-sided derivatives on `[a, b]` and continuous derivative there agrees on
`[a, b]` with a function that is `C¹` on all of `ℝ` (the derivative extended constantly outside
`[a, b]`, then integrated). -/
theorem sensitivity_globalize [CompleteSpace Z] {a b : ℝ} (hab : a ≤ b) {l l' : ℝ → Z}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt l (l' t) (Icc a b) t)
    (hc : ContinuousOn l' (Icc a b)) :
    ∃ L L' : ℝ → Z, Continuous L' ∧ (∀ t, HasDerivAt L (L' t) t) ∧
      ∀ t ∈ Icc a b, L t = l t ∧ L' t = l' t := by
  set c : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ) with hcdef
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ t, c t ∈ Icc a b := fun t => (projIcc a b hab t).2
  have hL'c : Continuous (fun t => l' (c t)) := hc.comp_continuous hcc hcm
  have hct : ∀ s ∈ Icc a b, c s = s := fun s hs => by simp [hcdef, projIcc_of_mem hab hs]
  refine ⟨fun t => l a + ∫ s in a..t, l' (c s), fun t => l' (c t), hL'c,
    fun t => (hL'c.integral_hasStrictDerivAt a t).hasDerivAt.const_add (l a),
    fun t ht => ⟨?_, by simp only; rw [hct t ht]⟩⟩
  have hlc : ContinuousOn l (Icc a t) := fun s hs =>
    ((hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hlc
    (fun s hs => ((hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have hcongr : ∫ s in a..t, l' (c s) = ∫ s in a..t, l' s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      rw [hct s ⟨hs.1, hs.2.trans ht.2⟩]
  simp only
  rw [hcongr, hftc]
  abel

/-- A backward linear equation: for `B(t) : Z →L Z` and `c(t)` continuous on `[0, T]` and any
terminal value `z_T`, there is `z` with `z(T) = z_T` and `ż = B(t) z + c(t)` on `[0, T]` (by
time reversal and `sensitivity_exists`). -/
theorem sensitivity_linear_backward [CompleteSpace Z] {B : ℝ → Z →L[ℝ] Z} {c : ℝ → Z} {T : ℝ}
    (hT : 0 ≤ T) (hB : ContinuousOn B (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T)) (zT : Z) :
    ∃ z : ℝ → Z, z T = zT ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt z (B t (z t) + c t) (Icc 0 T) t := by
  have hmaps : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev : ContinuousOn (fun s : ℝ => T - s) (Icc 0 T) := continuousOn_const.sub continuousOn_id
  obtain ⟨KB, hKB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set K := max KB 0
  have hK : 0 ≤ K := le_max_right _ _
  set C := max Cc 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBb : ∀ s ∈ Icc 0 T, ‖B (T - s)‖ ≤ K := fun s hs =>
    (hKB _ (hmaps hs)).trans (le_max_left _ _)
  have hcb : ∀ s ∈ Icc 0 T, ‖c (T - s)‖ ≤ C := fun s hs =>
    (hCc _ (hmaps hs)).trans (le_max_left _ _)
  have hg0 : 0 ≤ gronwallBound 0 K (K * ‖zT‖ + C) T := by
    have := gronwallBound_mono le_rfl (by positivity : 0 ≤ K * ‖zT‖ + C) hK hT
    rwa [gronwallBound_x0] at this
  obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := Z)
    (H := fun s w => -(B (T - s) (zT + w) + c (T - s)))
    (ρ := gronwallBound 0 K (K * ‖zT‖ + C) T + 1) (K := K) (β := K * ‖zT‖ + C) hT
    (by linarith) hK (by positivity)
    (fun w _ => (((hB.comp hrev hmaps).clm_apply continuousOn_const).add
      (hc.comp hrev hmaps)).neg)
    (fun s hs w w' _ _ => by
      have heq : -(B (T - s) (zT + w) + c (T - s)) - -(B (T - s) (zT + w') + c (T - s)) =
          -(B (T - s) (w - w')) := by rw [map_sub, map_add, map_add]; abel
      rw [heq, norm_neg]
      exact ((B (T - s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBb s hs) (norm_nonneg _)))
    (fun s hs => by
      rw [add_zero, norm_neg]
      refine (norm_add_le _ _).trans ?_
      have := ((B (T - s)).le_opNorm zT).trans
        (mul_le_mul_of_nonneg_right (hBb s hs) (norm_nonneg zT))
      linarith [hcb s hs])
    (by linarith)
  refine ⟨fun t => zT + w (T - t), by simp [hw0], fun t ht => ?_⟩
  have hh : HasDerivWithinAt (fun t : ℝ => T - t) (-1) (Icc 0 T) t := by
    simpa using ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
  have hcomp := ((hw (T - t) (hmaps ht)).1.scomp t hh hmaps).const_add zT
  refine hcomp.congr_deriv ?_
  rw [sub_sub_cancel, neg_smul, one_smul, neg_neg]

end ControlSensitivity

end Acemoglu.OptimalControl
