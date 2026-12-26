/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.StableManifoldFlows

/-! # The local stable manifold with confinement and a small Lipschitz constant

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, in the form needed
for applications to systems that are only defined (or only `C¹`) near the rest point, such as the
detrended Acemoglu–Guerrieri system (20.80) of Exercise 20.16.

`StableManifoldConclusion` (Ch 7, `AcemogluOptimalControl.LinearSaddle`) says that the solution
from a point of the manifold converges, but not that it stays near `x*`. For a field `G` that agrees
with the system of interest only on a ball around `x*`, that is not enough: the solution could
leave the ball before converging, and then it is not a solution of the original system. The proof
of `theorem_7_19_conclusion` gives more, and this module re-runs it (from the Ch 7 lemmas
`exponential_dichotomy`, `lp_core_diff`, `lp_J_dist`, …) to record it:

* `stableManifoldLocal_lp`: the Lyapunov–Perron theorem (`lyapunovPerron_stable`) with the
  Lipschitz constant `(Kℓ/α)(2K)‖P_s‖` of the graph map `h` stated.
* `stableManifoldLocal`: for `C¹` `G` with `G(x*) = 0` and hyperbolic `A = DG(x*)`, for every
  confinement radius `r₀ > 0` and every Lipschitz bound `c₀ > 0` there are `δ > 0` and `h` with
  values in the unstable subspace of `A`, `h 0 = 0`, `‖h v − h w‖ ≤ c₀‖v − w‖`, such that from
  every `x* + e + h(e)` (`e` in the stable subspace, `‖e + h e‖ < δ`) the unique solution converges
  to `x*` **and stays in the closed ball of radius `r₀` around `x*`**.
* `stableManifoldLocal_finrank`: the stable subspace has dimension `stableEigenCount A`.
-/

namespace Acemoglu.StructuralChange

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations Acemoglu.OptimalControl
open scoped NNReal BoundedContinuousFunction

section StableManifoldLocal

variable {n : ℕ}

/-- The Lyapunov–Perron theorem (`lyapunovPerron_stable`, Ch 7) with the Lipschitz constant of
the graph map recorded: `‖h v − h v'‖ ≤ (Kℓ/α)(2K)‖P_s‖ ‖v − v'‖`. The proof is that of
`lyapunovPerron_stable`. -/
theorem stableManifoldLocal_lp (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ (∀ v, Pu (h v) = h v) ∧
      (∀ v v', ‖h v - h v'‖ ≤ K * ℓ / α * (2 * K) * ‖Ps‖ * ‖v - v'‖) ∧
      ∀ e, Ps e = e → ∃ u : ℝ → Fin n → ℝ, u 0 = e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * K * ‖e‖ := by
  have hNc : Continuous Nt := hN.continuous
  have hcoreC : ∀ e w, Continuous (lpCore L Pu Nt α e w) := fun e w =>
    continuous_iff_continuousAt.2 fun t => (lp_core_hasDerivAt L Pu hNc e w t).continuousAt
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hΦex : ∀ (e : Fin n → ℝ) (w : ℝ →ᵇ (Fin n → ℝ)), ∃ Φ : ℝ →ᵇ (Fin n → ℝ), ∀ t,
      Φ t = Real.exp (α / 2 * max t 0) • lpCore L Pu Nt α (Ps e) w (max t 0) := by
    intro e w
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (((by fun_prop : Continuous fun t : ℝ => Real.exp (α / 2 * t)).comp hmax).smul
        ((hcoreC _ w).comp hmax)) (K * ‖Ps e‖ + 3 * K * ℓ * ‖w‖ / α) (fun t => ?_),
      fun t => rfl⟩
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := 0)
      (by rw [sub_zero, hPs2]) w 0 (le_max_right t 0)
    rw [lp_core_zero L Pu hN0, smul_zero, sub_zero, sub_zero, dist_zero_right] at h
    exact h
  choose Φ hΦ using hΦex
  have hcon : ∀ e, ContractingWith (1 / 2) (Φ e) := by
    intro e
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [hΦ, hΦ, dist_eq_norm]
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e)
      (by rw [sub_self, map_zero]) w v (le_max_right t 0)
    rw [sub_self, norm_zero, mul_zero, zero_add] at h
    refine h.trans ?_
    have e1 : 3 * K * ℓ * dist w v / α = (3 * K * ℓ / α) * dist w v := by ring
    rw [e1]
    push_cast
    exact mul_le_mul_of_nonneg_right hℓ dist_nonneg
  have hfix : ∀ e, ∃ w, Function.IsFixedPt (Φ e) w := fun e =>
    ⟨_, (hcon e).fixedPoint_isFixedPt⟩
  choose W hW using hfix
  have hWd : ∀ e e', dist (W e) (W e') ≤ 2 * K * ‖Ps e - Ps e'‖ := by
    intro e e'
    have h := (hcon e).dist_fixedPoint_fixedPoint_of_dist_le' (Φ e') (hW e) (hW e')
      (C := K * ‖Ps e - Ps e'‖) (fun z => by
        rw [BoundedContinuousFunction.dist_le (by positivity)]
        intro t
        rw [hΦ, hΦ, dist_eq_norm]
        have := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e')
          (by rw [map_sub, hPs2, hPs2]) z z (le_max_right t 0)
        rwa [dist_self, mul_zero, zero_div, add_zero] at this)
    refine h.trans (le_of_eq ?_)
    norm_num
    ring
  have hΦ0 : Function.IsFixedPt (Φ 0) 0 := by
    change Φ 0 0 = 0
    ext t
    rw [hΦ, map_zero, lp_core_zero L Pu hN0, smul_zero]
    rfl
  have hW0 : W 0 = 0 := (hcon 0).fixedPoint_unique' (hW 0) hΦ0
  set h : (Fin n → ℝ) → Fin n → ℝ := fun v => -lpJ L Pu Nt α (W v) with hhdef
  have hlip : ∀ v v', dist (h v) (h v') ≤ (K * ℓ / α * (2 * K) * ‖Ps‖) * dist v v' := by
    intro v v'
    have h1 : dist (h v) (h v') = ‖lpJ L Pu Nt α (W v) - lpJ L Pu Nt α (W v')‖ := by
      rw [dist_eq_norm, hhdef]
      simp only
      rw [neg_sub_neg, norm_sub_rev]
    have h2 := lp_J_dist L Pu hK hα hu hN hN0 (W v) (W v')
    have h3 := hWd v v'
    have h4 : ‖Ps v - Ps v'‖ ≤ ‖Ps‖ * dist v v' := by
      rw [← map_sub, dist_eq_norm]
      exact Ps.le_opNorm _
    rw [h1]
    refine h2.trans ?_
    have hKl : 0 ≤ K * ℓ / α := by positivity
    calc K * ℓ * dist (W v) (W v') / α = (K * ℓ / α) * dist (W v) (W v') := by ring
      _ ≤ (K * ℓ / α) * (2 * K * ‖Ps v - Ps v'‖) := mul_le_mul_of_nonneg_left h3 hKl
      _ ≤ (K * ℓ / α) * (2 * K * (‖Ps‖ * dist v v')) := by gcongr
      _ = _ := by ring
  refine ⟨h, by simp [hhdef, hW0, lp_J_zero L Pu hN0], fun v => by
    rw [hhdef]
    simp only [map_neg]
    rw [lp_J_Pu L Pu hK hα hPu2 hcomm hu hN hN0], fun v v' => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hlip v v', fun e he => ?_⟩
  set u := lpCore L Pu Nt α e (W e) with hudef
  have hfixt : ∀ t, 0 ≤ t → W e t = Real.exp (α / 2 * t) • u t := by
    intro t ht
    have h1 := congrArg (fun f : ℝ →ᵇ (Fin n → ℝ) => f t) (hW e)
    rw [← h1, hΦ, max_eq_left ht, he]
  have hinv : ∀ t, 0 ≤ t → u t = Real.exp (-(α / 2) * t) • W e t := by
    intro t ht
    rw [hfixt t ht, smul_smul, ← Real.exp_add]
    have : -(α / 2) * t + α / 2 * t = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hGu : ∀ s, 0 ≤ s → lpG Nt α (W e) s = Nt (u s) := by
    intro s hs
    rw [lpG, hinv s hs]
  have hWe : ‖W e‖ ≤ 2 * K * ‖e‖ := by
    have := hWd e 0
    rwa [hW0, dist_zero_right, map_zero, sub_zero, he] at this
  have hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ Real.exp (-(α / 2) * t) * ‖W e‖ := by
    intro t ht
    rw [hinv t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ t)
      (Real.exp_pos _).le
  refine ⟨u, ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [hudef, lpCore, zero_smul, NormedSpace.exp_zero, intervalIntegral.integral_same,
      add_zero, hhdef]
    rw [sub_eq_add_neg]
    rfl
  · have := lp_core_hasDerivAt L Pu hNc (α := α) e (W e) t
    rwa [hGu t ht] at this
  · refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hbd t ht) ?_
    have h1 : Tendsto (fun t : ℝ => -(α / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖W e‖
  · refine (hbd t ht).trans ?_
    have he1 : Real.exp (-(α / 2) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-(α / 2) * t) * ‖W e‖ ≤ 1 * ‖W e‖ :=
          mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
      _ ≤ 2 * K * ‖e‖ := by rw [one_mul]; exact hWe

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for hyperbolic `C¹` flows),
with confinement and a prescribed Lipschitz bound. For `C¹` `G` on `ℝⁿ` with `G(x*) = 0` and
hyperbolic `A = DG(x*)`, and for every `r₀ > 0`, `c₀ > 0`, there are `δ > 0` and a map `h` into
the unstable subspace of `A` with `h 0 = 0` and Lipschitz constant `c₀`, such that from every
`x* + e + h(e)` with `e` in the stable subspace and `‖e + h(e)‖ < δ` the system `ẋ = G(x)` has a
solution on `[0, ∞)` that converges to `x*`, stays within `r₀` of `x*`, and is the only solution
from that point. -/
theorem stableManifoldLocal (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) :
    ∃ (δ : ℝ) (h : (Fin n → ℝ) → Fin n → ℝ), 0 < δ ∧ h 0 = 0 ∧
      (∀ v, h v ∈ saddleStableSpace
        (-LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) ∧
      (∀ v w, ‖h v - h w‖ ≤ c₀ * ‖v - w‖) ∧
      ∀ e ∈ saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))),
        ‖e + h e‖ < δ → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
          (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
          (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ r₀) ∧
          ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e →
            (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) → ∀ t, 0 ≤ t → y t = x t := by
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
  set P := ‖Ps‖
  have hP : 0 ≤ P := norm_nonneg _
  set ℓr : ℝ := α * c₀ / (6 * K * (1 + c₀) * (1 + K * P))
  have hKP : 0 ≤ K * P := mul_nonneg hK.le hP
  have hℓr : 0 < ℓr := by positivity
  set ℓ : ℝ≥0 := Real.toNNReal ℓr
  have hℓc : (ℓ : ℝ) = ℓr := Real.coe_toNNReal _ hℓr.le
  have hℓ : 3 * K * ℓ / α ≤ 1 / 2 := by
    rw [hℓc]
    have e1 : 3 * K * ℓr / α = c₀ / (2 * ((1 + c₀) * (1 + K * P))) := by
      simp only [ℓr]
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hKP]
  have hℓlip : K * ℓ / α * (2 * K) * ‖Ps‖ ≤ c₀ := by
    rw [hℓc]
    have e1 : K * ℓr / α * (2 * K) * P = c₀ * (K * P) / (3 * ((1 + c₀) * (1 + K * P))) := by
      simp only [ℓr]
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hKP, mul_nonneg (mul_nonneg hc₀.le hc₀.le) hKP]
  -- the nonlinearity and its small Lipschitz constant on a ball
  set N : (Fin n → ℝ) → Fin n → ℝ := fun u => G (xs + u) - L u
  have hNd : ∀ u, HasFDerivAt N (DG (xs + u) - L) u := by
    intro u
    have h1 := (hG (xs + u)).comp u ((hasFDerivAt_id u).const_add xs)
    exact (h1.sub L.hasFDerivAt).congr_fderiv (by simp)
  obtain ⟨δ0, hδ0, hδ0b⟩ := Metric.continuousAt_iff.1 (hDGc.continuousAt (x := xs)) ℓr hℓr
  set r := min (δ0 / 2) r₀
  have hr : 0 < r := lt_min (by positivity) hr₀
  have hNlip : ∀ a ∈ Metric.closedBall (0 : Fin n → ℝ) r, ∀ b ∈ Metric.closedBall 0 r,
      ‖N b - N a‖ ≤ ℓr * ‖b - a‖ := by
    intro a ha b hb
    refine (convex_closedBall (0 : Fin n → ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hNd z).hasFDerivWithinAt) (fun z hz => ?_) ha hb
    have hz' : dist (xs + z) xs < δ0 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have := mem_closedBall_zero_iff.1 hz
      have hrd : r ≤ δ0 / 2 := min_le_left _ _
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
  obtain ⟨h, h0, hPuh, hhlip, hsol⟩ := stableManifoldLocal_lp L Ps Pu hK hα hsum hPs2 hPu2
    hcomm hs hu hNt hNt0 hℓ
  -- the neighbourhood
  set δ := r / (2 * K * (‖Ps‖ + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, h, hδ, h0, fun e => hPuh e ▸ hPuF (h e), fun v w =>
    (hhlip v w).trans (mul_le_mul_of_nonneg_right hℓlip (norm_nonneg _)), fun e heE hB => ?_⟩
  have he : Ps e = e := hPsId e heE
  have hsmall : 2 * K * ‖e‖ ≤ r := by
    have h1 : Ps (e + h e) = e := by rw [map_add, he, ← hPuh e, hPsPu, add_zero]
    have h3 : ‖e‖ ≤ ‖Ps‖ * δ := by
      calc ‖e‖ = ‖Ps (e + h e)‖ := by rw [h1]
        _ ≤ ‖Ps‖ * ‖e + h e‖ := Ps.le_opNorm _
        _ ≤ ‖Ps‖ * δ := mul_le_mul_of_nonneg_left hB.le (norm_nonneg _)
    have h4 : 2 * K * (‖Ps‖ * δ) ≤ r := by
      have hPn := norm_nonneg Ps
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
  refine ⟨fun t => xs + u t, by beta_reduce; rw [hu0, add_assoc], hx, ?_, fun t ht => ?_, ?_⟩
  · simpa using hulim.const_add xs
  · rw [add_sub_cancel_left]
    exact ((hub t ht).trans hsmall).trans (min_le_right _ _)
  · intro y hy0 hy t ht
    refine stableManifold_unique_of_C1 hG hDGc hx hy ?_ ht
    rw [hy0, hu0, add_assoc]

/-- The stable subspace in `stableManifoldLocal` has dimension `stableEigenCount A`. -/
theorem stableManifoldLocal_finrank (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℝ (saddleStableSpace A) = stableEigenCount A := by
  rw [saddle_finrank_real, saddle_finrank_complex]

/-- In `stableManifoldLocal` the stable and unstable subspaces are disjoint. -/
theorem stableManifoldLocal_disjoint (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A) :
    Disjoint (saddleStableSpace A) (saddleStableSpace (-A)) :=
  (dichotomy_isCompl A hA).disjoint

end StableManifoldLocal

end Acemoglu.StructuralChange
