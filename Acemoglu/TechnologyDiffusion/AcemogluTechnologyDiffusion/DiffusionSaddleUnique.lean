/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.DiffusionSaddleLocal
import AcemogluOptimalControl.StableManifoldForced

/-! # Uniqueness of the local saddle path of the diffusion Ramsey system (Proposition 18.3)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710. The local
saddle path of `diffusionSaddleStatement_local` is the only path of the country's non-autonomous
normalised system with the given `k(T)` that stays near `(k*, c*)`, whatever its `c(T)`
(`diffusionSaddleStatement_local_unique`). From `stableManifold_jump_planar_forced` (Ch 7: the
converse of the stable manifold theorem for a planar saddle with exponentially vanishing forcing).
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set
open Acemoglu.OptimalControl RamseyCassKoopmans AKMM.ContinuousTime

section DiffusionSaddleUnique

/-- `dslSmallLip F` says that `(q, x, y) ↦ F q x y` has strict derivative `0` at the origin. -/
theorem dslSmallLip_hasStrictFDerivAt {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) :
    HasStrictFDerivAt (fun v : Fin 3 → ℝ => F (v 0) (v 1) (v 2))
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  obtain ⟨R, hR, H⟩ := hF c hc
  have h1 : Metric.closedBall (0 : Fin 3 → ℝ) R ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) R ∈
      𝓝 ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hR) (Metric.closedBall_mem_nhds _ hR)
  filter_upwards [h1] with p hp
  have ha : ∀ i, |p.1 i| ≤ R := fun i =>
    (norm_le_pi_norm p.1 i).trans (mem_closedBall_zero_iff.1 hp.1)
  have hb : ∀ i, |p.2 i| ≤ R := fun i =>
    (norm_le_pi_norm p.2 i).trans (mem_closedBall_zero_iff.1 hp.2)
  have hd : ∀ i, |p.1 i - p.2 i| ≤ ‖p.1 - p.2‖ := fun i => norm_le_pi_norm (p.1 - p.2) i
  rw [_root_.zero_apply, sub_zero, Real.norm_eq_abs]
  exact (H _ _ _ _ _ _ (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2)).trans
    (mul_le_mul_of_nonneg_left (max_le (max_le (hd 0) (hd 1)) (hd 2)) hc.le)

/-- Acemoglu, Proposition 18.3, MS pp. 709–710, saddle path, local part, with uniqueness among all
nearby paths: under the hypotheses of `diffusionSaddleStatement_local` there are `T₀` and
`η, r > 0` such that from every date `T ≥ T₀` and every `k(T)` with `|k(T) - k*| ≤ η` there is a
path of the non-autonomous normalised system on `[T, ∞)` that converges to `(k*, c*)` and stays
within `r` of it, and every path on `[T, ∞)` with the same `k(T)` that stays within `r` of
`(k*, c*)`, whatever its `c(T)`, equals it. -/
theorem diffusionSaddleStatement_local_unique {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hlam : lam < g) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hf2 : deriv (deriv f) (cassSteady P) < 0) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    ∃ T₀ η r : ℝ, 0 < η ∧ 0 < r ∧ ∀ T, T₀ ≤ T → ∀ kT, |kT - cassSteady P| ≤ η →
      ∃ k c : ℝ → ℝ, k T = kT ∧
        (∀ t, T ≤ t → 0 < k t ∧ 0 < c t ∧
          HasDerivAt k (f (k t) - c t - (n + diffusionTechGrowth σ lam (a t) + δ) * k t) t ∧
          HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - diffusionTechGrowth σ lam (a t))) t ∧
          |k t - cassSteady P| < r ∧ |c t - cassSteadyConsumption P| < r) ∧
        Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
        ∀ k' c' : ℝ → ℝ, k' T = kT →
          (∀ t, T ≤ t →
            HasDerivAt k' (f (k' t) - c' t - (n + diffusionTechGrowth σ lam (a t) + δ) * k' t) t ∧
            HasDerivAt c' (c' t * ((deriv f (k' t) - δ - ρ) / θ -
              diffusionTechGrowth σ lam (a t))) t ∧
            |k' t - cassSteady P| ≤ r ∧ |c' t - cassSteadyConsumption P| ≤ r) →
          ∀ t, T ≤ t → k' t = k t ∧ c' t = c t := by
  set β := σ + g - lam with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set as := diffusionGapStar σ g lam
  have has : 0 < as := diffusionGapStar_pos hσ hβ
  set D := a 0 - as
  set ks := cassSteady P
  set cs := cassSteadyConsumption P
  have hks : 0 < ks := (cassSteady_spec P).1
  have hks' : deriv f ks = ρ - n - (1 - θ) * g + (n + g + δ) := (cassSteady_spec P).2
  have hcs : 0 < cs := cassSteadyConsumption_pos P
  have hcsd : cs = f ks - (n + g + δ) * ks := rfl
  have hb : cs * deriv (deriv f) ks / θ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcs hf2) hθ
  set F : (Fin 3 → ℝ) → Fin 2 → ℝ := fun v =>
    ![dslF1 f ks σ as D (v 0) (v 1) (v 2), dslF2 f θ ks cs σ as D (v 0) (v 1) (v 2)]
  have hF : HasStrictFDerivAt F (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (dslSmallLip_hasStrictFDerivAt
        (dslF1_smallLip hks has P.f_diff P.f_prime_cont)).congr_fderiv (by ext; simp)
    · exact (dslSmallLip_hasStrictFDerivAt
        (dslF2_smallLip hks has P.f_second P.f_second_cont)).congr_fderiv (by ext; simp)
  have hF0 : F 0 = 0 := by
    funext i
    fin_cases i <;> simp [F, dslF1, dslF2, dslPhi]
  obtain ⟨r, η, hr, hrκ, hη, H⟩ := stableManifold_jump_planar_forced (β := β / 2) (by positivity)
    !![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0]
    (by rw [Matrix.det_fin_two]; simpa using hb) (by simp) F hF0 hF
    (r₀ := min ks cs / 2) (by positivity)
  refine ⟨-(2 / β) * Real.log (η / 2), η / 2, r, by positivity, hr, fun T hT kT hkT => ?_⟩
  set q0 := Real.exp (-(β / 2) * T)
  have hq0 : |q0| < η := by
    rw [abs_of_pos (Real.exp_pos _)]
    calc q0 ≤ Real.exp (-(β / 2) * (-(2 / β) * Real.log (η / 2))) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = η / 2 := by
          rw [show -(β / 2) * (-(2 / β) * Real.log (η / 2)) = Real.log (η / 2) by field_simp,
            Real.exp_log (by positivity)]
      _ < η := by linarith
  obtain ⟨x, y, hx0, hsol, hxl, hyl, huniq⟩ := H q0 (kT - ks) hq0 (by linarith)
  -- the technology growth rate as a function of the forcing state
  have hgj : ∀ t, diffusionTechGrowth σ lam (a t) =
      g + dslPhi σ as D (q0 * Real.exp (-(β / 2) * (t - T))) := by
    intro t
    have e : (q0 * Real.exp (-(β / 2) * (t - T))) ^ 2 = Real.exp (-β * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hat : a t = as + D * (q0 * Real.exp (-(β / 2) * (t - T))) ^ 2 := by
      rw [e, diffusion_gap_closed_form hβ ha t]
      unfold diffusionGapPath
      rw [hβdef]
    have k : diffusionTechGrowth σ lam (a t) - diffusionTechGrowth σ lam as =
        σ * ((a t)⁻¹ - as⁻¹) := by
      unfold diffusionTechGrowth; simp only [one_div]; ring
    have hgs : diffusionTechGrowth σ lam as = g := diffusionTechGrowth_star hσ
    rw [hat] at k ⊢
    unfold dslPhi
    linarith
  -- the right sides in levels and in deviations agree
  have e1 : ∀ t X Y : ℝ,
      f (ks + X) - (cs + Y) - (n + diffusionTechGrowth σ lam (a t) + δ) * (ks + X) =
      (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 0 0 * X +
        (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 0 1 * Y +
        F ![q0 * Real.exp (-(β / 2) * (t - T)), X, Y] 0 := by
    intro t X Y
    rw [hgj t]
    simp only [F, dslF1, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul]
    rw [hks', hcsd]
    ring
  have e2 : ∀ t X Y : ℝ,
      (cs + Y) * ((deriv f (ks + X) - δ - ρ) / θ - diffusionTechGrowth σ lam (a t)) =
      (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 1 0 * X +
        (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 1 1 * Y +
        F ![q0 * Real.exp (-(β / 2) * (t - T)), X, Y] 1 := by
    intro t X Y
    rw [hgj t]
    simp only [F, dslF2, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul,
      add_zero, Matrix.cons_val]
    rw [hks']
    field_simp
    ring
  refine ⟨fun t => ks + x (t - T), fun t => cs + y (t - T), by simp only [sub_self, hx0]; ring,
    fun t ht => ?_, ?_, ?_, fun k' c' hk' hkc t ht => ?_⟩
  · obtain ⟨hxd, hyd, hxb, hyb⟩ := hsol (t - T) (by linarith)
    have hmin1 : min ks cs ≤ ks := min_le_left _ _
    have hmin2 : min ks cs ≤ cs := min_le_right _ _
    have hxb' := abs_lt.1 hxb
    have hyb' := abs_lt.1 hyb
    refine ⟨by linarith, by linarith, ?_, ?_, by simpa using hxb, by simpa using hyb⟩
    · exact ((hxd.comp_sub_const t T).const_add ks).congr_deriv (e1 t _ _).symm
    · exact ((hyd.comp_sub_const t T).const_add cs).congr_deriv (e2 t _ _).symm
  · have := (hxl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add ks
    simpa [sub_eq_add_neg] using this
  · have := (hyl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add cs
    simpa [sub_eq_add_neg] using this
  · have h := huniq (fun s => k' (s + T) - ks) (fun s => c' (s + T) - cs)
      (by simp only [zero_add, hk']) (fun s hs => by
        obtain ⟨h1, h2, h3, h4⟩ := hkc (s + T) (by linarith)
        have e3 := e1 (s + T) (k' (s + T) - ks) (c' (s + T) - cs)
        have e4 := e2 (s + T) (k' (s + T) - ks) (c' (s + T) - cs)
        rw [add_sub_cancel, add_sub_cancel, add_sub_cancel_right] at e3 e4
        exact ⟨((h1.comp_add_const s T).sub_const ks).congr_deriv e3,
          ((h2.comp_add_const s T).sub_const cs).congr_deriv e4, h3, h4⟩)
      (t - T) (by linarith)
    simp only [sub_add_cancel] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end DiffusionSaddleUnique

end Acemoglu.TechnologyDiffusion
