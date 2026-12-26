/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.LyapunovPerron

/-! # The stable manifold theorem for hyperbolic flows (Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295: proof of
`StableManifoldStatement n` for every `n` (the statement of `LinearSaddle`, unchanged).

Write `G(x* + u) = Au + N(u)` with `A = DG(x*)`. Continuity of `DG` makes `N` Lipschitz with a
small constant `ℓ` on a small closed ball (mean value inequality); composing with the
coordinatewise clamp onto the ball (`existUniq_retract_pi`) makes it globally `ℓ`-Lipschitz. The
exponential dichotomy of `A` (`exponential_dichotomy`) and the Lyapunov–Perron fixed point
(`lyapunovPerron_stable`) give, for every `e` in the stable subspace `E`, a solution from
`x* + e + h(e)` that converges to `x*` and stays in the ball (where the clamp is inactive) when
`e` is small. Uniqueness of solutions on `[0, ∞)` follows from Grönwall on compact intervals,
since `G` is `C¹` and hence Lipschitz on every ball (`stableManifold_unique_of_C1`).

* `stableManifold_unique_of_C1`: uniqueness forward in time for `C¹` fields.
* `theorem_7_19`: `StableManifoldStatement n` (no hypothesis left).
* `theorem_7_19_conclusion`: the conclusion for given `G, DG, x*`; `stableManifoldStatement_holds`.
* `theorem_7_19_saddle2`: the planar saddle case (`det DG(x*) < 0`, `m = 1`), with the instance
  `theorem_7_19_saddle2_instance`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations
open scoped NNReal

section StableManifoldFlows

variable {n : ℕ}

/-- Forward uniqueness for a `C¹` field on `ℝⁿ`: two solutions of `ẋ = G(x)` on `[0, ∞)` with the
same initial value agree on `[0, ∞)` (on `[0, t]` both stay in a ball, where `G` is Lipschitz). -/
theorem stableManifold_unique_of_C1 {G : (Fin n → ℝ) → Fin n → ℝ}
    {DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDGc : Continuous DG) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t)
    (h0 : y 0 = x 0) {t : ℝ} (ht : 0 ≤ t) : y t = x t := by
  have hxc : ContinuousOn x (Icc 0 t) := fun s hs => (hx s hs.1).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 t) := fun s hs => (hy s hs.1).continuousAt.continuousWithinAt
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set R := max C1 C2
  set X : Set (Fin n → ℝ) := Metric.closedBall 0 R
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn
    hDGc.continuousOn
  set M' := max M 0
  have hlip : LipschitzOnWith (Real.toNNReal M') G X :=
    (convex_closedBall (0 : Fin n → ℝ) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z _ => (hG z).hasFDerivWithinAt) (fun z hz => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hM z hz).trans (le_max_left _ _))
  have hmemx : ∀ s ∈ Icc 0 t, x s ∈ X := fun s hs =>
    mem_closedBall_zero_iff.2 ((hC1 s hs).trans (le_max_left _ _))
  have hmemy : ∀ s ∈ Icc 0 t, y s ∈ X := fun s hs =>
    mem_closedBall_zero_iff.2 ((hC2 s hs).trans (le_max_right _ _))
  have hX : IsIVPSolutionOn (fun z (_ : ℝ) => G z) X (x 0) 0 (Icc 0 t) x :=
    ⟨rfl, fun s hs => ⟨(hx s hs.1).hasDerivWithinAt, hmemx s hs⟩⟩
  have hY : IsIVPSolutionOn (fun z (_ : ℝ) => G z) X (x 0) 0 (Icc 0 t) y :=
    ⟨h0, fun s hs => ⟨(hy s hs.1).hasDerivWithinAt, hmemy s hs⟩⟩
  exact (existUniq_eqOn ⟨le_rfl, ht⟩ (fun _ _ => hlip) hX hY ⟨ht, le_rfl⟩).symm

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for flows), for given data:
if `G` is `C¹` on `ℝⁿ`, `G(x*) = 0` and `DG(x*)` is hyperbolic with `m` eigenvalues of negative
real part, then `StableManifoldConclusion G x* m` holds. `E` is the stable subspace of `DG(x*)`,
`F` the unstable one, `h` the Lyapunov–Perron graph map, `B` a small open ball around `x*`. -/
theorem theorem_7_19_conclusion (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) :
    StableManifoldConclusion G xs
      (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) := by
  set A := LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hAdef
  set L := matrixCLM A
  have hL : L = DG xs := by
    ext1 v
    change A *ᵥ v = DG xs v
    rw [hAdef, LinearMap.toMatrix'_mulVec]
    rfl
  obtain ⟨Ps, Pu, K, α, hK, hα, hsum, hPsE, hPuF, hPsId, hPuId, hcomm, hs, hu⟩ :=
    exponential_dichotomy A hA
  have hPs2 : ∀ v, Ps (Ps v) = Ps v := fun v => hPsId _ (hPsE v)
  have hPu2 : ∀ v, Pu (Pu v) = Pu v := fun v => hPuId _ (hPuF v)
  have hPsPu : ∀ v, Ps (Pu v) = 0 := fun v => by
    have := hsum (Pu v)
    rw [hPu2] at this
    simpa using this
  -- the small Lipschitz constant
  set ℓr : ℝ := α / (6 * K)
  have hℓr : 0 < ℓr := by positivity
  set ℓ : ℝ≥0 := Real.toNNReal ℓr
  have hℓc : (ℓ : ℝ) = ℓr := Real.coe_toNNReal _ hℓr.le
  have hℓ : 3 * K * ℓ / α ≤ 1 / 2 := by
    rw [hℓc]
    simp only [ℓr]
    field_simp
    norm_num
  -- the nonlinearity and its small Lipschitz constant on a ball
  set N : (Fin n → ℝ) → Fin n → ℝ := fun u => G (xs + u) - L u
  have hNd : ∀ u, HasFDerivAt N (DG (xs + u) - L) u := by
    intro u
    have h1 := (hG (xs + u)).comp u ((hasFDerivAt_id u).const_add xs)
    exact (h1.sub L.hasFDerivAt).congr_fderiv (by simp)
  obtain ⟨δ0, hδ0, hδ0b⟩ := Metric.continuousAt_iff.1 (hDGc.continuousAt (x := xs)) ℓr hℓr
  set r := δ0 / 2
  have hr : 0 < r := by positivity
  have hNlip : ∀ a ∈ Metric.closedBall (0 : Fin n → ℝ) r, ∀ b ∈ Metric.closedBall 0 r,
      ‖N b - N a‖ ≤ ℓr * ‖b - a‖ := by
    intro a ha b hb
    refine (convex_closedBall (0 : Fin n → ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hNd z).hasFDerivWithinAt) (fun z hz => ?_) ha hb
    have hz' : dist (xs + z) xs < δ0 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have := mem_closedBall_zero_iff.1 hz
      have hrd : r = δ0 / 2 := rfl
      linarith
    rw [hL, ← dist_eq_norm]
    exact (hδ0b hz').le
  obtain ⟨ρ, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin n → ℝ) r hr.le
  set Nt : (Fin n → ℝ) → Fin n → ℝ := fun u => N (ρ u)
  have hNt : LipschitzWith ℓ Nt := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, hℓc]
    have h1 := hNlip (ρ b) (hρmem b) (ρ a) (hρmem a)
    have h2 := hρ.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hℓr.le)
  have hNt0 : Nt 0 = 0 := by
    simp only [Nt, N]
    rw [hρid 0 (Metric.mem_closedBall_self hr.le), add_zero, hxs, map_zero, sub_zero]
  obtain ⟨h, hcont, h0, hPuh, hsol⟩ := lyapunovPerron_stable L Ps Pu hK hα hsum hPs2 hPu2 hcomm
    hs hu hNt hNt0 hℓ
  -- the neighbourhood
  set δ := r / (2 * K * (‖Ps‖ + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨Metric.ball xs δ, saddleStableSpace A, saddleStableSpace (-A), h, Metric.isOpen_ball,
    Metric.mem_ball_self hδ, by rw [saddle_finrank_real, saddle_finrank_complex],
    (dichotomy_isCompl A hA).disjoint, hcont, h0, fun e => hPuh e ▸ hPuF (h e),
    fun e heE hB => ?_⟩
  have he : Ps e = e := hPsId e heE
  have hsmall : 2 * K * ‖e‖ ≤ r := by
    have h1 : Ps (e + h e) = e := by rw [map_add, he, ← hPuh e, hPsPu, add_zero]
    have h2 : ‖e + h e‖ < δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left] at hB
      exact hB
    have h3 : ‖e‖ ≤ ‖Ps‖ * δ := by
      calc ‖e‖ = ‖Ps (e + h e)‖ := by rw [h1]
        _ ≤ ‖Ps‖ * ‖e + h e‖ := Ps.le_opNorm _
        _ ≤ ‖Ps‖ * δ := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
    have h4 : 2 * K * (‖Ps‖ * δ) ≤ r := by
      have hP := norm_nonneg Ps
      have : 2 * K * ((‖Ps‖ + 1) * δ) = r := by
        simp only [δ]
        field_simp
      nlinarith
    nlinarith
  obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol e he
  have hGu : ∀ t, 0 ≤ t → L (u t) + Nt (u t) = G (xs + u t) := by
    intro t ht
    have hmem : u t ∈ Metric.closedBall (0 : Fin n → ℝ) r :=
      mem_closedBall_zero_iff.2 ((hub t ht).trans hsmall)
    simp only [Nt, N]
    rw [hρid _ hmem]
    abel
  have hx : ∀ t, 0 ≤ t → HasDerivAt (fun t => xs + u t) (G (xs + u t)) t := fun t ht => by
    rw [← hGu t ht]
    exact (hud t ht).const_add xs
  refine ⟨fun t => xs + u t, by beta_reduce; rw [hu0, add_assoc], hx, ?_, ?_⟩
  · simpa using hulim.const_add xs
  · intro y hy0 hy t ht
    refine stableManifold_unique_of_C1 hG hDGc hx hy ?_ ht
    rw [hy0, hu0, add_assoc]

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for hyperbolic `C¹` flows on
`ℝⁿ`), proved in general: `StableManifoldStatement n` holds for every `n`. -/
theorem theorem_7_19 : StableManifoldStatement n :=
  fun G DG xs hG hDGc hxs hA => theorem_7_19_conclusion G DG xs hG hDGc hxs hA

/-- `StableManifoldStatement` (programme decision 6) holds: alias of `theorem_7_19`. -/
theorem stableManifoldStatement_holds (n : ℕ) : StableManifoldStatement n :=
  theorem_7_19

/-- Acemoglu, Theorem 7.19, MS p. 295, planar saddle case (as used in §7.8 and Exercise 7.24): for
`C¹` `G : ℝ² → ℝ²` with `G(x*) = 0` and `det DG(x*) < 0`, a one-dimensional stable manifold
through `x*` exists (`StableManifoldConclusion G x* 1`). -/
theorem theorem_7_19_saddle2 (G : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (DG : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (xs : Fin 2 → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hdet : (LinearMap.toMatrix' (DG xs : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det < 0) :
    StableManifoldConclusion G xs 1 := by
  have h := theorem_7_19_conclusion G DG xs hG hDGc hxs (saddle2_hyperbolic _ hdet)
  rwa [saddle2_stableEigenCount _ hdet] at h

/-- Non-vacuity of `theorem_7_19_saddle2`: its hypotheses hold for the nonlinear system
`stableManifoldExampleG` (`ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²`) at `x* = 0`, so the general theorem
reproves `theorem_7_19_example` (without the explicit parabola). -/
theorem theorem_7_19_saddle2_instance : StableManifoldConclusion stableManifoldExampleG 0 1 := by
  obtain ⟨hd, hc, h0, -, -⟩ := theorem_7_19_example_instance
  refine theorem_7_19_saddle2 _ _ 0 hd hc h0 ?_
  have e : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
    simp [stableManifoldExampleDG]
  rw [e, saddle_toMatrix'_matrixCLM, Matrix.det_fin_two]
  norm_num

end StableManifoldFlows

end Acemoglu.OptimalControl
