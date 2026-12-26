/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.StableManifoldConverse

/-! # Uniqueness of the jump variable near a saddle point

Acemoglu, *Introduction to Modern Economic Growth*, §7.8 and Theorem 7.19, MS p. 295. In the
applications some coordinates are predetermined and the others jump. If the jump directions `J` are
a complement of the stable subspace `E`, then for predetermined values near those of `x*` there is
exactly one solution near `x*`. By the converse of the stable manifold theorem
(`stableManifold_confined`) the uniqueness is among **all** solutions on `[0, ∞)` that stay near
`x*`, not only among those starting on the constructed manifold. `G` is only assumed strictly
differentiable at `x*`, so the theorems apply directly to systems that are defined or smooth only
near `x*`.

* `stableManifold_graph`: the graph of a map `h` with small Lipschitz constant over `E` meets each
  translate `q + J` exactly once.
* `stableManifold_jump`: the general statement, `J` a complement of `E`.
* `stableManifold_jump_coord`: one jump coordinate `i` in `ℝⁿ`, `n - 1` stable eigenvalues,
  `eᵢ ∉ E`.
* `stableManifold_jump_planar`: `ℝ²`, `det A < 0`, `A₀₁ ≠ 0`: state `x₀`, jump variable `x₁`;
  instance `stableManifold_jump_planar_instance`.
* `theorem_7_19_converse_example`: for `ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²` a solution starting near `0`
  stays near `0` iff it starts on the parabola `x₁ = -x₀²/3`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations
open scoped NNReal

section StableManifoldJump

variable {n : ℕ}

/-- Let `ℝⁿ = E ⊕ J`. There is `c ≥ 1` such that for every `h` with `h 0 = 0` and Lipschitz constant
`1/(2c)` and every `q` there is exactly one `e ∈ E` with `e + h(e) ∈ q + J`, and
`‖e + h(e)‖ ≤ 4c‖q‖`. (With `P` the projection onto `E` along `J`, `e` is the fixed point of the
contraction `e ↦ P q - P h(e)`.) -/
theorem stableManifold_graph {E J : Submodule ℝ (Fin n → ℝ)} (hc : IsCompl E J) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 →
      (∀ v w, ‖h v - h w‖ ≤ 1 / (2 * c) * ‖v - w‖) → ∀ q : Fin n → ℝ,
      ∃ e ∈ E, ‖e + h e‖ ≤ 4 * c * ‖q‖ ∧ e + h e - q ∈ J ∧
        ∀ e' ∈ E, e' + h e' - q ∈ J → e' = e := by
  set P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (E.projection J hc)
  have hP : ∀ v, P v = E.projection J hc v := fun _ => rfl
  set c := ‖P‖ + 1
  have hc1 : 1 ≤ c := by simp only [c]; linarith [norm_nonneg P]
  have hc0 : 0 < c := by linarith
  refine ⟨c, hc1, fun h h0 hlip q => ?_⟩
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun e => P q - P (h e)
  have hPn : ‖P‖ * (1 / (2 * c)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    simp only [c]
    linarith
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : T v - T w = P (h w - h v) := by
      simp only [T, map_sub]
      abel
    rw [e1]
    calc ‖P (h w - h v)‖ ≤ ‖P‖ * ‖h w - h v‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (1 / (2 * c) * ‖w - v‖) := mul_le_mul_of_nonneg_left (hlip w v) (norm_nonneg _)
      _ = ‖P‖ * (1 / (2 * c)) * ‖v - w‖ := by rw [norm_sub_rev w v]; ring
      _ ≤ 1 / 2 * ‖v - w‖ := mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖v - w‖ := by norm_num
  set e := ContractingWith.fixedPoint T hT
  have hfix : T e = e := hT.fixedPoint_isFixedPt
  have heE : e ∈ E := by
    rw [← hfix]
    simp only [T, ← map_sub, hP]
    exact Submodule.projection_apply_mem hc _
  -- on `E`, fixed points are the solutions
  have hchar : ∀ e' ∈ E, (T e' = e' ↔ e' + h e' - q ∈ J) := by
    intro e' he'
    have hPe' : P e' = e' := Submodule.projection_apply_of_mem_left hc he'
    rw [← Submodule.projection_apply_eq_zero_iff hc, ← hP, map_sub, map_add, hPe']
    simp only [T]
    constructor
    · intro H
      linear_combination -H
    · intro H
      linear_combination -H
  have hT0 : T 0 = P q := by simp [T, h0]
  have he_le : ‖e‖ ≤ 2 * ‖P q‖ := by
    have h1 := hT.2.dist_le_mul e 0
    rw [hfix, hT0, dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : ‖e‖ ≤ ‖e - P q‖ + ‖P q‖ := by
      calc ‖e‖ = ‖(e - P q) + P q‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    push_cast at h1
    linarith
  have hhe : ‖h e‖ ≤ ‖e‖ := by
    have h1 := hlip e 0
    rw [h0, sub_zero, sub_zero] at h1
    refine h1.trans ?_
    have h2 : 1 / (2 * c) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc 1 / (2 * c) * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖e‖ := one_mul _
  refine ⟨e, heE, ?_, (hchar e heE).1 hfix, fun e' he' H =>
    hT.fixedPoint_unique' ((hchar e' he').2 H) hfix⟩
  calc ‖e + h e‖ ≤ ‖e‖ + ‖h e‖ := norm_add_le _ _
    _ ≤ 2 * (2 * ‖P q‖) := by linarith
    _ ≤ 2 * (2 * (‖P‖ * ‖q‖)) := by gcongr; exact P.le_opNorm q
    _ ≤ 4 * c * ‖q‖ := by
      have := norm_nonneg q
      simp only [c]
      nlinarith

/-- Acemoglu, Theorem 7.19, MS p. 295 (saddle path with jump variables). Let `G(x*) = 0`, `G`
strictly differentiable at `x*` with hyperbolic derivative `L`, and let the subspace `J` of jump
directions be a complement of the stable subspace of `L`. For every `r₀ > 0` there are `0 < r ≤ r₀`
and `δ > 0` such that for every `z` within `δ` of `x*` there is a solution `x` of `ẋ = G(x)` on
`[0, ∞)` with `x(0) ∈ z + J` that converges to `x*` and stays within `r` of it, and **every**
solution on `[0, ∞)` with initial value in `z + J` that stays within `r` of `x*` equals `x`. -/
theorem stableManifold_jump (G : (Fin n → ℝ) → Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ) (hG : HasStrictFDerivAt G L xs)
    (hxs : G xs = 0) (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {J : Submodule ℝ (Fin n → ℝ)} (hJ : IsCompl (saddleStableSpace
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) J)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ ∀ z : Fin n → ℝ, ‖z - xs‖ < δ →
      ∃ x : ℝ → Fin n → ℝ, x 0 - z ∈ J ∧ (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧
        Tendsto x atTop (𝓝 xs) ∧ (∀ t, 0 ≤ t → ‖x t - xs‖ < r) ∧
        ∀ y : ℝ → Fin n → ℝ, y 0 - z ∈ J → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
          (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → ∀ t, 0 ≤ t → y t = x t := by
  obtain ⟨c, hc1, hgraph⟩ := stableManifold_graph hJ
  have hc0 : 0 < c := by linarith
  obtain ⟨r, δ, h, hr, hrr₀, hδ, -, h0, -, hlip, -, hfwd, hconv, huniq⟩ :=
    stableManifold_confined G L xs hG hxs hA hr₀ (c₀ := 1 / (2 * c)) (by positivity)
  refine ⟨r, δ / (4 * c), hr, hrr₀, by positivity, fun z hz => ?_⟩
  obtain ⟨e, heE, hbd, hmem, he⟩ := hgraph h h0 hlip (z - xs)
  have hsm : ‖e + h e‖ < δ := by
    calc ‖e + h e‖ ≤ 4 * c * ‖z - xs‖ := hbd
      _ < 4 * c * (δ / (4 * c)) := by gcongr
      _ = δ := by field_simp
  obtain ⟨x, hx0, hx, hxl, hxb⟩ := hfwd e heE hsm
  refine ⟨x, ?_, hx, hxl, hxb, fun y hy0 hy hyb t ht => ?_⟩
  · rw [hx0]
    convert hmem using 1
    abel
  · obtain ⟨e', he'E, hye⟩ := (hconv y hy hyb).2 0 le_rfl
    have h1 : e' = e := he e' he'E (by
      rw [hye] at hy0
      convert hy0 using 1
      abel)
    refine huniq y x hy hx hyb (fun t ht => (hxb t ht).le) ?_ t ht
    rw [hye, h1, hx0, sub_self]
    exact Submodule.zero_mem _

/-- Acemoglu, Theorem 7.19, MS p. 295, with one jump coordinate `i`: `n - 1` stable eigenvalues and
the `i`-th unit vector not in the stable subspace. For predetermined coordinates `(zⱼ)_{j ≠ i}` near
those of `x*` there is a solution with these initial values that converges to `x*` and stays near
it, and it is the only solution on `[0, ∞)` with these initial values that stays near `x*`,
whatever its initial `i`-th coordinate. -/
theorem stableManifold_jump_coord (G : (Fin n → ℝ) → Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ) (hG : HasStrictFDerivAt G L xs)
    (hxs : G xs = 0) (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) (i : Fin n)
    (hm : stableEigenCount (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) + 1 = n)
    (hi : (Pi.single i 1 : Fin n → ℝ) ∉ saddleStableSpace
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ ∀ z : Fin n → ℝ, (∀ j, j ≠ i → |z j - xs j| < δ) →
      ∃ x : ℝ → Fin n → ℝ, (∀ j, j ≠ i → x 0 j = z j) ∧
        (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧
        Tendsto x atTop (𝓝 xs) ∧ (∀ t, 0 ≤ t → ‖x t - xs‖ < r) ∧
        ∀ y : ℝ → Fin n → ℝ, (∀ j, j ≠ i → y 0 j = z j) →
          (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
          (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → ∀ t, 0 ≤ t → y t = x t := by
  set ei : Fin n → ℝ := Pi.single i 1
  have hei : ei ≠ 0 := by
    intro h
    have := congrFun h i
    simp [ei] at this
  have hJ : IsCompl (saddleStableSpace
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) (ℝ ∙ ei) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
      (Submodule.disjoint_span_singleton_of_notMem hi)
    rw [Module.finrank_fin_fun, saddle_finrank_real, saddle_finrank_complex,
      finrank_span_singleton hei, hm]
  have hspan : ∀ v : Fin n → ℝ, v ∈ (ℝ ∙ ei) ↔ ∀ j, j ≠ i → v j = 0 := by
    intro v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩ j hj
      simp [ei, hj]
    · intro H
      refine ⟨v i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [ei]
      · simp [ei, hj, H j hj]
  obtain ⟨r, δ, hr, hrr₀, hδ, H⟩ := stableManifold_jump G L xs hG hxs hA hJ hr₀
  refine ⟨r, δ, hr, hrr₀, hδ, fun z hz => ?_⟩
  -- the `i`-th coordinate of `z` plays no role: replace it by that of `x*`
  set z' : Fin n → ℝ := Function.update z i (xs i)
  have hz' : ∀ j, j ≠ i → z' j = z j := fun j hj => Function.update_of_ne hj _ _
  obtain ⟨x, hx0, hx, hxl, hxb, hxu⟩ := H z' ((pi_norm_lt_iff hδ).2 fun j => by
    by_cases hj : j = i
    · subst hj; simpa [z'] using hδ
    · rw [Pi.sub_apply, hz' j hj, Real.norm_eq_abs]; exact hz j hj)
  have hco : ∀ w : Fin n → ℝ, w - z' ∈ (ℝ ∙ ei) ↔ ∀ j, j ≠ i → w j = z j := fun w => by
    rw [hspan]
    refine forall₂_congr fun j hj => ?_
    rw [Pi.sub_apply, hz' j hj, sub_eq_zero]
  exact ⟨x, (hco _).1 hx0, hx, hxl, hxb, fun y hy0 => hxu y ((hco _).2 hy0)⟩

/-- For a real `2 × 2` matrix with `det A < 0` and `A₀₁ ≠ 0` the second unit vector is not in the
stable subspace (which is an eigenline). -/
theorem stableManifold_planar_not_mem (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det < 0)
    (h01 : A 0 1 ≠ 0) : (Pi.single 1 1 : Fin 2 → ℝ) ∉ saddleStableSpace A := by
  intro hmem
  have he : (Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  have hfin : finrank ℝ (saddleStableSpace A) = 1 := by
    rw [saddle_finrank_real, saddle_finrank_complex, saddle2_stableEigenCount A hdet]
  have hle : (ℝ ∙ (Pi.single 1 1 : Fin 2 → ℝ)) ≤ saddleStableSpace A :=
    (Submodule.span_singleton_le_iff_mem _ _).2 hmem
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton he, hfin])
  have h1 := saddle_mulVec_mem A hmem
  rw [← heq] at h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrFun ha 0
  simp at h2
  exact h01 h2.symm

/-- Acemoglu, Theorem 7.19, MS p. 295 and §7.8, planar saddle with state `x₀` and jump variable
`x₁`: `G(x*) = 0`, `G` strictly differentiable at `x*` with Jacobian `A`, `det A < 0`, `A₀₁ ≠ 0`.
For every `k₀` near `x*₀` there is a `c₀` and a solution from `(k₀, c₀)` that converges to `x*` and
stays near it, and every solution on `[0, ∞)` with `y₀(0) = k₀` that stays near `x*` equals it (so
its initial jump value is `c₀`). -/
theorem stableManifold_jump_planar (G : (Fin 2 → ℝ) → Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (xs : Fin 2 → ℝ) (hG : HasStrictFDerivAt G (matrixCLM A) xs) (hxs : G xs = 0)
    (hdet : A.det < 0) (h01 : A 0 1 ≠ 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ ∀ k₀ : ℝ, |k₀ - xs 0| < δ →
      ∃ (c₀ : ℝ) (x : ℝ → Fin 2 → ℝ), x 0 = ![k₀, c₀] ∧
        (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧
        Tendsto x atTop (𝓝 xs) ∧ (∀ t, 0 ≤ t → ‖x t - xs‖ < r) ∧
        ∀ y : ℝ → Fin 2 → ℝ, y 0 0 = k₀ → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
          (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → y 0 1 = c₀ ∧ ∀ t, 0 ≤ t → y t = x t := by
  have hM := saddle_toMatrix'_matrixCLM A
  obtain ⟨r, δ, hr, hrr₀, hδ, H⟩ := stableManifold_jump_coord G (matrixCLM A) xs hG hxs
    (by rw [hM]; exact saddle2_hyperbolic A hdet) 1
    (by rw [hM, saddle2_stableEigenCount A hdet])
    (by rw [hM]; exact stableManifold_planar_not_mem A hdet h01) hr₀
  refine ⟨r, δ, hr, hrr₀, hδ, fun k₀ hk => ?_⟩
  have hj : ∀ w : Fin 2 → ℝ, (∀ j, j ≠ 1 → w j = ![k₀, 0] j) ↔ w 0 = k₀ := by
    intro w
    simp [Fin.forall_fin_two]
  obtain ⟨x, hx0, hx, hxl, hxb, hxu⟩ := H ![k₀, 0] (by simpa [Fin.forall_fin_two] using hk)
  refine ⟨x 0 1, x, ?_, hx, hxl, hxb, fun y hy0 hy hyb => ?_⟩
  · funext j
    fin_cases j
    · simpa using (hj _).1 hx0
    · simp
  · have h1 := hxu y ((hj _).2 hy0) hy hyb
    exact ⟨by rw [h1 0 le_rfl], h1⟩

/-- Non-vacuity of `stableManifold_jump_planar`: its hypotheses hold for the linear saddle
`ẋ₀ = -x₁`, `ẋ₁ = -x₀` at `x* = 0`. -/
theorem stableManifold_jump_planar_instance :
    HasStrictFDerivAt (fun x => matrixCLM !![0, -1; -1, 0] x) (matrixCLM !![0, -1; -1, 0])
        (0 : Fin 2 → ℝ) ∧
      matrixCLM !![0, -1; -1, 0] (0 : Fin 2 → ℝ) = 0 ∧
      (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 ∧
      (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0 :=
  ⟨(matrixCLM _).hasStrictFDerivAt, map_zero _, by rw [Matrix.det_fin_two]; norm_num, by simp⟩

/-- Acemoglu, Theorem 7.19, MS p. 295, converse in an explicit nonlinear example: for `ẋ₀ = -x₀`,
`ẋ₁ = x₁ + x₀²` (`stableManifoldExampleG`) there is `r > 0` such that a solution on `[0, ∞)` with
`‖y(0)‖ ≤ r` stays in the closed `r`-ball iff `y(0)` is on the parabola `x₁ = -x₀²/3`; and then
it is on the parabola for ever. -/
theorem theorem_7_19_converse_example : ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → Fin 2 → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt y (stableManifoldExampleG (y t)) t) → ‖y 0‖ ≤ r →
      ((∀ t, 0 ≤ t → ‖y t‖ ≤ r) ↔ y 0 1 = -(y 0 0) ^ 2 / 3) ∧
      ((∀ t, 0 ≤ t → ‖y t‖ ≤ r) → ∀ t, 0 ≤ t → y t 1 = -(y t 0) ^ 2 / 3) := by
  obtain ⟨hd, hc, h0, -, -⟩ := theorem_7_19_example_instance
  have hM : LinearMap.toMatrix' (stableManifoldExampleDG 0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      !![-1, 0; 0, 1] := by
    have e : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
      simp [stableManifoldExampleDG]
    rw [e, saddle_toMatrix'_matrixCLM]
  obtain ⟨r, -, -, hr, hr1, -, -, -, -, -, -, -, -, huniq⟩ := stableManifold_confined
    stableManifoldExampleG (stableManifoldExampleDG 0) 0
    (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hd) hc.continuousAt)
    h0 (by
      rw [hM]
      exact saddle2_hyperbolic _ (by rw [Matrix.det_fin_two]; norm_num)) one_pos one_pos
  rw [hM] at huniq
  simp only [sub_zero] at huniq
  -- the explicit solutions on the parabola
  set x : ℝ → ℝ → Fin 2 → ℝ := fun a t => ![a * Real.exp (-t), -(a ^ 2 / 3) * Real.exp (-t) ^ 2]
  have hx : ∀ a t, HasDerivAt (x a) (stableManifoldExampleG (x a t)) t := by
    intro a t
    have hE : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [x, stableManifoldExampleG] using hE.const_mul a
    · refine ((hE.pow 2).const_mul (-(a ^ 2 / 3))).congr_deriv ?_
      simp [x, stableManifoldExampleG]
      ring
  have hxb : ∀ a, |a| ≤ r → ∀ t, 0 ≤ t → ‖x a t‖ ≤ r := by
    intro a ha t ht
    have he0 := Real.exp_pos (-t)
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have ha0 := abs_nonneg a
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
    fin_cases i
    · simp only [x, Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      nlinarith
    · simp only [x, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_pow, Real.abs_exp]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 / 3)]
      have h1 : a ^ 2 / 3 ≤ r := by
        rw [← sq_abs]
        nlinarith
      have h2 : Real.exp (-t) ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
      calc a ^ 2 / 3 * Real.exp (-t) ^ 2 ≤ a ^ 2 / 3 * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ r := by linarith
  have hpar : ∀ a t, x a t 1 = -(x a t 0) ^ 2 / 3 := fun a t => by
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  refine ⟨r, hr, fun y hy hy0 => ?_⟩
  have hya : |y 0 0| ≤ r := (norm_le_pi_norm (y 0) 0).trans hy0
  have key : (∀ t, 0 ≤ t → ‖y t‖ ≤ r) → ∀ t, 0 ≤ t → y t = x (y 0 0) t := fun hyb =>
    huniq y (x (y 0 0)) hy (fun t _ => hx _ t) hyb (hxb _ hya) (by
      have e1 : y 0 - x (y 0 0) 0 = Pi.single 1 (y 0 1 + (y 0 0) ^ 2 / 3) := by
        funext i
        fin_cases i <;> simp [x]
      rw [e1]
      refine saddle_eigenvector_mem _ (l := -1) (by norm_num) ?_
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  refine ⟨⟨fun hyb => ?_, fun h1 t ht => ?_⟩, fun hyb t ht => ?_⟩
  · rw [key hyb 0 le_rfl]
    exact hpar _ _
  · rw [stableManifold_unique_of_C1 hd hc (fun t _ => hx (y 0 0) t) hy (by
      funext i
      fin_cases i
      · simp [x]
      · simp only [x, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, neg_zero,
          Real.exp_zero, one_pow, mul_one]
        rw [h1]
        ring) ht]
    exact hxb _ hya t ht
  · rw [key hyb t ht]
    exact hpar _ _

end StableManifoldJump

end Acemoglu.OptimalControl
