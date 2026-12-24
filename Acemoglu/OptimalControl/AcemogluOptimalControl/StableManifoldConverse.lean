/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.StableManifoldFlows
import AcemogluOptimalControl.LyapunovPerronConverse

/-! # The stable manifold theorem with its converse (Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295. `theorem_7_19` builds
a graph `M = {x* + e + h(e) : e ∈ E}` over the stable subspace whose points near `x*` start
solutions converging to `x*`. This module adds the converse: near `x*` there are no others.

* `stableManifold_confined`: the local theorem in the form used downstream. `G` is only assumed
  strictly differentiable at `x*` (e.g. `C¹` near `x*`), with hyperbolic derivative. For every
  confinement radius `r₀` and Lipschitz bound `c₀` there are `0 < δ ≤ r ≤ r₀` and `h` (Lipschitz
  constant `c₀`, tangent to `0` at `0`) such that points of `M` within `δ` start solutions that
  converge and stay within `r`; **every solution that stays within `r` lies on `M` for all `t ≥ 0`
  and converges**; and two solutions that stay within `r` and whose initial values differ by an
  unstable vector are equal.
* `IsLocalStableManifold G x* m B C E F h`: the conclusion of `StableManifoldConclusion` for
  these `B, E, F, h`, together with confinement to an open `C ⊇ B`, tangency of `M` to `E` at
  `x*`, and the converse for solutions staying in `C`.
* `theorem_7_19_converse`: it holds for `C¹` hyperbolic `G`, with `C` inside any given
  neighbourhood of `x*`. `theorem_7_19_converse_unbundled`: the plain statement with one
  neighbourhood `B`. `theorem_7_19_converse_saddle2`: the planar saddle.
* `IsLocalStableManifold.stays_iff`, `.stays_iff_converges`, `.stays_iff_forall`,
  `.mem_iff_exists`: for a solution starting in `B`: staying in `C` iff starting on `M` iff staying
  in `C` and converging iff staying in `C` and on `M` for ever.
  `.eventually_mem`: every solution converging to `x*` is eventually on `M`. ("Converges" alone does
  not put `y(0)` on the local graph: a solution may leave `C` and come back, as on a homoclinic
  orbit.)
* `theorem_7_19_converse_saddle2_instance`: non-vacuity, a nonlinear planar saddle. (The jump
  variable form and an explicit example are in `StableManifoldJump`.)
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations
open scoped NNReal

section StableManifoldConfined

variable {n : ℕ}

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for flows), with confinement,
a prescribed Lipschitz constant, tangency and the converse. Let `G(x*) = 0` and let `G` be strictly
differentiable at `x*` (it need not be `C¹`, or meaningful, away from `x*`) with hyperbolic
derivative `L`; `E`, `F` are the stable and unstable subspaces of `L`. For `r₀, c₀ > 0` there are
`0 < δ ≤ r ≤ r₀` and `h` with values in `F`, `h 0 = 0`, Lipschitz constant `c₀` and `Dh(0) = 0`,
such that
* from `x* + e + h(e)`, `e ∈ E`, `‖e + h(e)‖ < δ`, there is a solution on `[0, ∞)` converging to
  `x*` and staying within `r` of `x*`;
* every solution on `[0, ∞)` that stays within `r` of `x*` converges to `x*` and is on the graph
  `{x* + e + h(e) : e ∈ E}` at every `t ≥ 0`;
* two solutions on `[0, ∞)` that stay within `r` of `x*` and have `y(0) - z(0) ∈ F` are equal. -/
theorem stableManifold_confined (G : (Fin n → ℝ) → Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ) (hG : HasStrictFDerivAt G L xs)
    (hxs : G xs = 0) (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) :
    ∃ (r δ : ℝ) (h : (Fin n → ℝ) → Fin n → ℝ), 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ δ ≤ r ∧ h 0 = 0 ∧
      (∀ v, h v ∈ saddleStableSpace
        (-LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) ∧
      (∀ v w, ‖h v - h w‖ ≤ c₀ * ‖v - w‖) ∧
      HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 ∧
      (∀ e ∈ saddleStableSpace (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))),
        ‖e + h e‖ < δ → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
          (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
          ∀ t, 0 ≤ t → ‖x t - xs‖ < r) ∧
      (∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → Tendsto y atTop (𝓝 xs) ∧ ∀ t, 0 ≤ t →
          ∃ e ∈ saddleStableSpace (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))),
            y t = xs + e + h e) ∧
      ∀ y z : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt z (G (z t)) t) → (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) →
        (∀ t, 0 ≤ t → ‖z t - xs‖ ≤ r) → y 0 - z 0 ∈ saddleStableSpace
          (-LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) →
        ∀ t, 0 ≤ t → y t = z t := by
  set A := LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hAdef
  have hL : matrixCLM A = L := by
    ext1 v
    change A *ᵥ v = L v
    rw [hAdef, LinearMap.toMatrix'_mulVec]
    rfl
  obtain ⟨Ps, Pu, K, α, hK, hα, hsum, hPsE, hPuF, hPsId, hPuId, hcomm, hs, hu⟩ :=
    exponential_dichotomy A hA
  rw [hL] at hcomm hs hu
  have hPs2 : ∀ v, Ps (Ps v) = Ps v := fun v => hPsId _ (hPsE v)
  have hPu2 : ∀ v, Pu (Pu v) = Pu v := fun v => hPuId _ (hPuF v)
  have hPsF : ∀ v ∈ saddleStableSpace (-A), Ps v = 0 := fun v hv => by
    have := hsum v
    rw [hPuId v hv] at this
    simpa using this
  have hPsPu : ∀ v, Ps (Pu v) = 0 := fun v => hPsF _ (hPuF v)
  have hPuS : ∀ v, Pu (Ps v) = 0 := fun v => by
    have := hsum (Ps v)
    rw [hPs2] at this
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
  -- the nonlinearity, with an arbitrarily small Lipschitz constant near `0`
  set N : (Fin n → ℝ) → Fin n → ℝ := fun u => G (xs + u) - L u with hNdef
  have hN0 : N 0 = 0 := by simp only [N, add_zero, hxs, map_zero, sub_zero]
  have hNd : HasStrictFDerivAt N (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    have h0 : HasStrictFDerivAt G L (xs + (0 : Fin n → ℝ)) := by rwa [add_zero]
    have h1 := h0.comp (0 : Fin n → ℝ) ((hasStrictFDerivAt_id (0 : Fin n → ℝ)).const_add xs)
    exact (h1.sub L.hasStrictFDerivAt).congr_fderiv (by simp)
  have hNsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ a ∈ Metric.closedBall (0 : Fin n → ℝ) ρ,
      ∀ b ∈ Metric.closedBall (0 : Fin n → ℝ) ρ, ‖N a - N b‖ ≤ ε * ‖a - b‖ := by
    intro ε hε
    obtain ⟨s, hs0, hsL⟩ := hNd.exists_lipschitzOnWith_of_nnnorm_lt (Real.toNNReal ε)
      (by simpa using hε)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs0
    refine ⟨ρ, hρ, fun a ha b hb => ?_⟩
    have := hsL.dist_le_mul a (hρs ha) b (hρs hb)
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hε.le] at this
  obtain ⟨r1, hr1, hN1⟩ := hNsmall ℓr hℓr
  set r := min r1 r₀
  have hr : 0 < r := lt_min hr1 hr₀
  have hrr1 : Metric.closedBall (0 : Fin n → ℝ) r ⊆ Metric.closedBall 0 r1 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨ρ, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin n → ℝ) r hr.le
  set Nt : (Fin n → ℝ) → Fin n → ℝ := fun u => N (ρ u)
  have hNt : LipschitzWith ℓ Nt := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, hℓc]
    have h1 := hN1 (ρ a) (hrr1 (hρmem a)) (ρ b) (hrr1 (hρmem b))
    have h2 := hρ.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hℓr.le)
  have hNtN : ∀ u, ‖u‖ ≤ r → Nt u = N u := fun u hu' => by
    simp only [Nt]
    rw [hρid u (mem_closedBall_zero_iff.2 hu')]
  have hNt0 : Nt 0 = 0 := by rw [hNtN 0 (by rw [norm_zero]; exact hr.le), hN0]
  have hGN : ∀ u, ‖u‖ ≤ r → L u + Nt u = G (xs + u) := fun u hu' => by
    rw [hNtN u hu']
    simp only [N]
    abel
  obtain ⟨h, h0, hPuh, hhP, hhlip, hsol, hconv⟩ := lyapunovPerron_converse L Ps Pu hK hα hsum
    hPs2 hPu2 hcomm hs hu hNt hNt0 hℓ
  have hPsh : ∀ v, Ps (h v) = 0 := fun v => by rw [← hPuh, hPsPu]
  -- solutions confined to the ball are bounded solutions of the clamped system
  have hshift : ∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
      (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → ∀ t, 0 ≤ t →
        HasDerivAt (fun t => y t - xs) (L (y t - xs) + Nt (y t - xs)) t := by
    intro y hy hyb t ht
    rw [hGN _ (hyb t ht), add_sub_cancel]
    exact (hy t ht).sub_const xs
  set δ := min r (r / (4 * K * (‖Ps‖ + 1)))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨r, δ, h, hr, min_le_right _ _, hδ, min_le_left _ _, h0, fun e => hPuh e ▸ hPuF (h e),
    fun v w => (hhlip v w).trans (mul_le_mul_of_nonneg_right hℓlip (norm_nonneg _)), ?_,
    fun e heE hB => ?_, fun y hy hyb => ?_, fun y z hy hz hyb hzb hyz t ht => ?_⟩
  · -- tangency
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
    set ε := c * α / (2 * K ^ 2 * (P + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨r2, hr2, hN2⟩ := hNsmall ε hε
    set r3 := min r2 r
    have hr3 : 0 < r3 := lt_min hr2 hr
    refine Metric.eventually_nhds_iff.2 ⟨r3 / (2 * K * (P + 1)), by positivity, fun v hv => ?_⟩
    rw [dist_zero_right, lt_div_iff₀ (by positivity)] at hv
    have hPv : ‖Ps v‖ ≤ (P + 1) * ‖v‖ :=
      (Ps.le_opNorm v).trans (by nlinarith [norm_nonneg v])
    have hPv2 : 2 * K * ‖Ps v‖ ≤ r3 := by
      calc 2 * K * ‖Ps v‖ ≤ 2 * K * ((P + 1) * ‖v‖) := by gcongr
        _ = ‖v‖ * (2 * K * (P + 1)) := by ring
        _ ≤ r3 := hv.le
    obtain ⟨u, hu0, hud, -, hub⟩ := hsol (Ps v) (hPs2 v)
    have hD : ∀ t, 0 ≤ t → ‖Nt (u t)‖ ≤ ε * (2 * K * ‖Ps v‖) := fun t ht => by
      have h1 := (hub t ht).trans hPv2
      rw [hNtN _ (h1.trans (min_le_right _ _))]
      have h2 := hN2 (u t) (mem_closedBall_zero_iff.2 (h1.trans (min_le_left _ _))) 0
        (Metric.mem_closedBall_self hr2.le)
      rw [hN0, sub_zero, sub_zero] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hub t ht) hε.le)
    have h1 := (lpConverse_step L Ps Pu hK hα hsum hPs2 hcomm hs hu hud hD hub le_rfl).2
    rw [hu0, map_add, hPuS, hPuh, zero_add, hhP] at h1
    simp only [h0, sub_zero, _root_.zero_apply]
    refine h1.trans ?_
    calc K * (ε * (2 * K * ‖Ps v‖)) / α ≤ K * (ε * (2 * K * ((P + 1) * ‖v‖))) / α := by gcongr
      _ = c * ‖v‖ := by
        rw [hεdef]
        field_simp
  · -- the solutions on the graph
    have he : Ps e = e := hPsId e heE
    have hsmall : 2 * K * ‖e‖ < r := by
      have h1 : Ps (e + h e) = e := by rw [map_add, he, hPsh, add_zero]
      have h3 : ‖e‖ ≤ P * δ := by
        calc ‖e‖ = ‖Ps (e + h e)‖ := by rw [h1]
          _ ≤ P * ‖e + h e‖ := Ps.le_opNorm _
          _ ≤ P * δ := mul_le_mul_of_nonneg_left hB.le hP
      have h4 : (P + 1) * δ ≤ r / (4 * K) := by
        calc (P + 1) * δ ≤ (P + 1) * (r / (4 * K * (P + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = r / (4 * K) := by field_simp
      have h5 : ‖e‖ ≤ r / (4 * K) := by nlinarith
      calc 2 * K * ‖e‖ ≤ 2 * K * (r / (4 * K)) := by gcongr
        _ = r / 2 := by field_simp; norm_num
        _ < r := by linarith
    obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol e he
    refine ⟨fun t => xs + u t, by beta_reduce; rw [hu0, add_assoc], fun t ht => ?_, ?_,
      fun t ht => ?_⟩
    · rw [← hGN _ ((hub t ht).trans hsmall.le)]
      exact (hud t ht).const_add xs
    · simpa using hulim.const_add xs
    · rw [add_sub_cancel_left]
      exact (hub t ht).trans_lt hsmall
  · -- the converse
    obtain ⟨h1, h2⟩ := hconv _ r (hshift y hy hyb) hyb
    refine ⟨by simpa using h1.add_const xs, fun t ht => ⟨_, hPsE (y t - xs), ?_⟩⟩
    have := h2 t ht
    rw [add_assoc, ← this, add_sub_cancel]
  · -- uniqueness along the unstable directions
    have h1 := (lpConverse_diff L Ps Pu hK hα hsum hPs2 hcomm hs hu hNt hℓ (hshift y hy hyb)
      (hshift z hz hzb) hyb hzb ht).1
    simp only [sub_sub_sub_cancel_right] at h1
    rw [hPsF _ hyz, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end StableManifoldConfined

section LocalStableManifold

variable {n : ℕ}
variable (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (m : ℕ) (B C : Set (Fin n → ℝ))
variable (E F : Submodule ℝ (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ)

/-- Acemoglu, Theorem 7.19, MS p. 295, strengthened conclusion for given data. The fields up to
`forward` are those of `StableManifoldConclusion` for `B, E, F, h`: the points of
`M = {x* + e + h(e) : e ∈ E}` in the open neighbourhood `B` of `x*` start a solution converging to
`x*`, the only solution from that point. In addition: `M` is tangent to `E` at `x*`; solutions
starting on `M ∩ B` stay in the open set `C ⊇ B`; and (`converse`) **every** solution on `[0, ∞)`
that stays in `C` is on `M` at all times and converges to `x*`. -/
structure IsLocalStableManifold : Prop where
  isOpen_left : IsOpen B
  mem_left : xs ∈ B
  finrank_eq : finrank ℝ E = m
  disjoint : Disjoint E F
  continuous_graph : Continuous h
  graph_zero : h 0 = 0
  graph_mem : ∀ e, h e ∈ F
  forward : ∀ e ∈ E, xs + e + h e ∈ B → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
      ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t
  isOpen_right : IsOpen C
  subset : B ⊆ C
  tangent : HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0
  confined : ∀ e ∈ E, xs + e + h e ∈ B → ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e →
      (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) → ∀ t, 0 ≤ t → y t ∈ C
  converse : ∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
      (∀ t, 0 ≤ t → y t ∈ C) →
      Tendsto y atTop (𝓝 xs) ∧ ∀ t, 0 ≤ t → ∃ e ∈ E, y t = xs + e + h e

variable {G xs m B C E F h}

/-- The strengthened conclusion contains the original one, with the same `B, E, F, h`. -/
theorem IsLocalStableManifold.conclusion (H : IsLocalStableManifold G xs m B C E F h) :
    StableManifoldConclusion G xs m :=
  ⟨B, E, F, h, H.isOpen_left, H.mem_left, H.finrank_eq, H.disjoint, H.continuous_graph,
    H.graph_zero, H.graph_mem, H.forward⟩

/-- A solution starting in `B` stays in `C` for all `t ≥ 0` iff it starts on the manifold. -/
theorem IsLocalStableManifold.stays_iff (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) (hB : y 0 ∈ B) :
    (∀ t, 0 ≤ t → y t ∈ C) ↔ ∃ e ∈ E, y 0 = xs + e + h e := by
  refine ⟨fun hC => (H.converse y hy hC).2 0 le_rfl, ?_⟩
  rintro ⟨e, he, h0⟩
  exact H.confined e he (h0 ▸ hB) y h0 hy

/-- A solution stays in `C` for all `t ≥ 0` iff it stays in `C` and converges to `x*`. -/
theorem IsLocalStableManifold.stays_iff_converges (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) :
    (∀ t, 0 ≤ t → y t ∈ C) ↔ (∀ t, 0 ≤ t → y t ∈ C) ∧ Tendsto y atTop (𝓝 xs) :=
  ⟨fun hC => ⟨hC, (H.converse y hy hC).1⟩, fun hC => hC.1⟩

/-- A solution stays in `C` for all `t ≥ 0` iff it stays in `C` and on the manifold. -/
theorem IsLocalStableManifold.stays_iff_forall (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) :
    (∀ t, 0 ≤ t → y t ∈ C) ↔ ∀ t, 0 ≤ t → y t ∈ C ∧ ∃ e ∈ E, y t = xs + e + h e :=
  ⟨fun hC t ht => ⟨hC t ht, (H.converse y hy hC).2 t ht⟩, fun hC t ht => (hC t ht).1⟩

/-- Characterisation of the local stable manifold by initial values: a point `z ∈ B` is on the
manifold iff some solution on `[0, ∞)` from `z` stays in `C` and converges to `x*`. -/
theorem IsLocalStableManifold.mem_iff_exists (H : IsLocalStableManifold G xs m B C E F h)
    {z : Fin n → ℝ} (hz : z ∈ B) :
    (∃ e ∈ E, z = xs + e + h e) ↔ ∃ y : ℝ → Fin n → ℝ, y 0 = z ∧
      (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) ∧ (∀ t, 0 ≤ t → y t ∈ C) ∧
        Tendsto y atTop (𝓝 xs) := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨x, hx0, hx, hxl, -⟩ := H.forward e he hz
    exact ⟨x, hx0, hx, H.confined e he hz x hx0 hx, hxl⟩
  · rintro ⟨y, rfl, hy, hC, -⟩
    exact (H.converse y hy hC).2 0 le_rfl

/-- Every solution on `[0, ∞)` that converges to `x*` is on the manifold from some date on. -/
theorem IsLocalStableManifold.eventually_mem (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t)
    (hlim : Tendsto y atTop (𝓝 xs)) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∃ e ∈ E, y t = xs + e + h e := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hlim.eventually (H.isOpen_right.mem_nhds (H.subset H.mem_left)))
  refine ⟨max T 0, le_max_right _ _, fun t ht => ?_⟩
  have h0 : 0 ≤ max T 0 := le_max_right _ _
  have h1 := (H.converse (fun s => y (s + max T 0))
    (fun s hs => (hy (s + max T 0) (by linarith)).comp_add_const s _)
    (fun s hs => hT _ (by linarith [le_max_left T 0]))).2 (t - max T 0) (by linarith)
  simpa only [sub_add_cancel] using h1

end LocalStableManifold

section StableManifoldTheoremConverse

variable {n : ℕ}

/-- Acemoglu, Theorem 7.19, MS p. 295, with its converse. For `C¹` `G` on `ℝⁿ` with `G(x*) = 0` and
hyperbolic `DG(x*)`, and for every neighbourhood `V` of `x*`, there are `B ⊆ C ⊆ V` and `h` such
that `IsLocalStableManifold` holds with `E` the stable and `F` the unstable subspace of `DG(x*)`:
the points of the graph in `B` start solutions that converge to `x*`, and every solution that stays
in `C` is on the graph. -/
theorem theorem_7_19_converse (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 xs) :
    ∃ (B C : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ), C ⊆ V ∧
      IsLocalStableManifold G xs
        (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) B C
        (saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
        (saddleStableSpace (-LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) h := by
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.1 hV
  have hstrict : HasStrictFDerivAt G (DG xs) xs :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hG)
      hDGc.continuousAt
  obtain ⟨r, δ, h, hr, hrr₀, hδ, hδr, h0, hF, hlip, htan, hfwd, hconv, -⟩ :=
    stableManifold_confined G (DG xs) xs hstrict hxs hA hr₀ one_pos
  have hball : ∀ (v : Fin n → ℝ) (ρ : ℝ), v ∈ Metric.ball xs ρ ↔ ‖v - xs‖ < ρ := fun v ρ => by
    rw [Metric.mem_ball, dist_eq_norm]
  have hB : ∀ e, xs + e + h e ∈ Metric.ball xs δ → ‖e + h e‖ < δ := fun e he => by
    rw [hball, add_assoc, add_sub_cancel_left] at he
    exact he
  refine ⟨Metric.ball xs δ, Metric.ball xs r, h, (Metric.ball_subset_ball hrr₀).trans hr₀V,
    { isOpen_left := Metric.isOpen_ball
      mem_left := Metric.mem_ball_self hδ
      finrank_eq := by rw [saddle_finrank_real, saddle_finrank_complex]
      disjoint := (dichotomy_isCompl _ hA).disjoint
      continuous_graph := (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
        rw [dist_eq_norm, dist_eq_norm]; exact hlip v w).continuous
      graph_zero := h0
      graph_mem := hF
      forward := fun e he hBe => ?_
      isOpen_right := Metric.isOpen_ball
      subset := Metric.ball_subset_ball hδr
      tangent := htan
      confined := fun e he hBe y hy0 hy t ht => ?_
      converse := fun y hy hC =>
        hconv y hy fun t ht => ((hball _ _).1 (hC t ht)).le }⟩
  · obtain ⟨x, hx0, hx, hxl, -⟩ := hfwd e he (hB e hBe)
    exact ⟨x, hx0, hx, hxl, fun y hy0 hy t ht =>
      stableManifold_unique_of_C1 hG hDGc hx hy (hy0.trans hx0.symm) ht⟩
  · obtain ⟨x, hx0, hx, -, hxb⟩ := hfwd e he (hB e hBe)
    rw [stableManifold_unique_of_C1 hG hDGc hx hy (hy0.trans hx0.symm) ht, hball]
    exact hxb t ht

/-- Acemoglu, Theorem 7.19, MS p. 295, with its converse, in the form of
`StableManifoldConclusion` with one neighbourhood `B`: the same `B, E, F, h` satisfy the original
conclusion; every solution on `[0, ∞)` that stays in `B` is on the graph for all `t ≥ 0` and
converges to `x*`; and every solution converging to `x*` is eventually on the graph. -/
theorem theorem_7_19_converse_unbundled (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) :
    ∃ (B : Set (Fin n → ℝ)) (E F : Submodule ℝ (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ),
      IsOpen B ∧ xs ∈ B ∧ finrank ℝ E = stableEigenCount
        (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ∧
      Disjoint E F ∧ Continuous h ∧ h 0 = 0 ∧ (∀ e, h e ∈ F) ∧
      (∀ e ∈ E, xs + e + h e ∈ B → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
        ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
          ∀ t, 0 ≤ t → y t = x t) ∧
      (∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        (∀ t, 0 ≤ t → y t ∈ B) →
        Tendsto y atTop (𝓝 xs) ∧ ∀ t, 0 ≤ t → ∃ e ∈ E, y t = xs + e + h e) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        Tendsto y atTop (𝓝 xs) → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∃ e ∈ E, y t = xs + e + h e := by
  obtain ⟨B, C, h, -, H⟩ := theorem_7_19_converse G DG xs hG hDGc hxs hA univ_mem
  exact ⟨B, _, _, h, H.isOpen_left, H.mem_left, H.finrank_eq, H.disjoint, H.continuous_graph,
    H.graph_zero, H.graph_mem, H.forward,
    fun y hy hB => H.converse y hy fun t ht => H.subset (hB t ht),
    fun y hy hlim => H.eventually_mem hy hlim⟩

/-- Acemoglu, Theorem 7.19, MS p. 295, with its converse, planar saddle case: for `C¹`
`G : ℝ² → ℝ²` with `G(x*) = 0` and `det DG(x*) < 0` there is a one-dimensional local stable
manifold (`IsLocalStableManifold` with `m = 1`) inside any neighbourhood of `x*`. -/
theorem theorem_7_19_converse_saddle2 (G : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (DG : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (xs : Fin 2 → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hdet : (LinearMap.toMatrix' (DG xs : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det < 0)
    {V : Set (Fin 2 → ℝ)} (hV : V ∈ 𝓝 xs) :
    ∃ (B C : Set (Fin 2 → ℝ)) (E F : Submodule ℝ (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Fin 2 → ℝ),
      C ⊆ V ∧ IsLocalStableManifold G xs 1 B C E F h := by
  obtain ⟨B, C, h, hCV, H⟩ := theorem_7_19_converse G DG xs hG hDGc hxs
    (saddle2_hyperbolic _ hdet) hV
  rw [saddle2_stableEigenCount _ hdet] at H
  exact ⟨B, C, _, _, h, hCV, H⟩

/-- Non-vacuity: the nonlinear planar saddle `stableManifoldExampleG` (`ẋ₀ = -x₀`,
`ẋ₁ = x₁ + x₀²`) has a local stable manifold in the strengthened sense at `0`. -/
theorem theorem_7_19_converse_saddle2_instance :
    ∃ (B C : Set (Fin 2 → ℝ)) (E F : Submodule ℝ (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsLocalStableManifold stableManifoldExampleG 0 1 B C E F h := by
  obtain ⟨hd, hc, h0, -, -⟩ := theorem_7_19_example_instance
  obtain ⟨B, C, E, F, h, -, H⟩ := theorem_7_19_converse_saddle2 _ _ 0 hd hc h0 (by
    have e : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
      simp [stableManifoldExampleDG]
    rw [e, saddle_toMatrix'_matrixCLM, Matrix.det_fin_two]
    norm_num) univ_mem
  exact ⟨B, C, E, F, h, H⟩

end StableManifoldTheoremConverse

end Acemoglu.OptimalControl
