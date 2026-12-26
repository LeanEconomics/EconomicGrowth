/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.PiecewiseInfiniteHorizon
import AcemogluOptimalControl.PiecewiseSufficiency

/-! # Optimal controls that jump

Instances for the piecewise-continuous versions of Acemoglu's Theorems 7.2, 7.6, 7.7 and 7.9
(*Introduction to Modern Economic Growth*, MS pp. 265–276) whose optimal control is discontinuous.

* Bang-bang problem, state in any finite-dimensional space `E`, `‖e‖ = 1`:
  `max ∫₀² ⟪e, x⟫ dt`, `ẋ = y`, `‖y‖ ≤ 1`, `x(0) = x(2) = 0`. The optimum is `ŷ = e` on `[0, 1]`,
  `ŷ = −e` on `(1, 2]` (`bangBang_optimal`, by Theorem 7.7 with kinks and `λ(t) = (1 − t)e`);
  every optimal control jumps from `e` to `−e` at `t = 1` (`bangBang_jump`), so no continuous
  control is optimal (`bangBang_no_continuous`). `bangBang_maxPrinciple` applies the vector
  maximum principle and `bangBang_scalar` Theorem 7.2.
* Infinite horizon, `y ∈ ℝ` unrestricted: `f = −(y² − 1)² − (x − |t − 1|)²`, `ẋ = y`, `x(0) = 1`,
  `lim x ≥ 0`. The optimal control jumps from `−1` to `1` at `t = 1` (`jumpInf_optimal`), and
  `jumpInf_maxPrinciple` applies Theorem 7.9.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section BangBang

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bang-bang control: `e` up to time `1`, `−e` afterwards. -/
noncomputable def bangBangY (e : E) (t : ℝ) : E := if t ≤ 1 then e else -e

/-- The state of the bang-bang control: `min(t, 2 − t) e`. -/
noncomputable def bangBangX (e : E) (t : ℝ) : E := min t (2 - t) • e

/-- The bang-bang pair is admissible for `ẋ = y`, `‖y‖ ≤ 1`, `x(0) = 0` on `[0, 2]`. -/
theorem bangBang_admissible {e : E} (he : ‖e‖ = 1) :
    PiecewiseAdmissible (fun _ _ y => y) (fun _ => Metric.closedBall (0 : E) 1) 0 2
      (bangBangX e) (bangBangY e) := by
  refine ⟨?_, fun t _ => ?_, by simp [bangBangX], ?_, {1}, fun t _ hts => ?_⟩
  · exact PiecewiseCont.glue (piecewiseCont_of_continuousOn (b := 1) continuousOn_const)
      (piecewiseCont_of_continuousOn continuousOn_const)
  · rw [mem_closedBall_zero_iff, bangBangY]
    split_ifs <;> simp [he]
  · have : Continuous (bangBangX e) := by unfold bangBangX; fun_prop
    exact this.continuousOn
  · have ht1 : t ≠ 1 := by simpa using hts
    rcases lt_or_gt_of_ne ht1 with h | h
    · rw [bangBangY, ite_eq_left h.le]
      have hd : HasDerivAt (fun s : ℝ => s • e) ((1 : ℝ) • e) t := (hasDerivAt_id t).smul_const e
      rw [one_smul] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      have hs : s < 1 := hs
      rw [bangBangX, min_eq_left (by linarith)]
    · rw [bangBangY, ite_eq_right (not_le.2 h)]
      have hd : HasDerivAt (fun s : ℝ => (2 - s) • e) ((-1 : ℝ) • e) t :=
        ((hasDerivAt_id t).const_sub 2).smul_const e
      rw [neg_one_smul] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      have hs : 1 < s := hs
      rw [bangBangX, min_eq_right (by linarith)]

/-- The Hamiltonian gap of the bang-bang problem, `λ(t) = (1 − t) e`:
`(1 − t)⟪e, v − ŷ(t)⟫ ≤ 0` for `‖v‖ ≤ 1`. -/
theorem bangBang_gap {e : E} (he : ‖e‖ = 1) (t : ℝ) {v : E} (hv : ‖v‖ ≤ 1) :
    (1 - t) * inner ℝ e (v - bangBangY e t) ≤ 0 := by
  have h0 : |inner ℝ e v| ≤ 1 := (abs_real_inner_le_norm e v).trans (by rwa [he, one_mul])
  have h1 := abs_le.1 h0
  have h2 : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [bangBangY, inner_sub_right]
  split_ifs with h
  · rw [h2]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h1.2])
  · rw [inner_neg_right, h2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [h1.1])

/-- **The bang-bang pair is optimal** among all piecewise-continuous competitors with
`x(2) = 0`, by Theorem 7.7 with kinked states. -/
theorem bangBang_optimal {e : E} (he : ‖e‖ = 1) {x y : ℝ → E}
    (hxy : PiecewiseAdmissible (fun _ _ y => y) (fun _ => Metric.closedBall (0 : E) 1) 0 2 x y)
    (hx2 : x 2 = 0) :
    finiteHorizon_W (fun _ x _ => inner ℝ e x) 2 x y ≤
      finiteHorizon_W (fun _ x _ => inner ℝ e x) 2 (bangBangX e) (bangBangY e) := by
  set L : ℝ → E × E →L[ℝ] ℝ := fun t => (innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E) +
    (innerSL ℝ ((1 - t) • e)).comp (ContinuousLinearMap.snd ℝ E E) with hL
  have hfun : ∀ t, (fun p : E × E => inner ℝ e p.1 + inner ℝ ((1 - t) • e) p.2) = L t :=
    fun t => by funext p; simp [hL, inner_smul_left]
  refine theorem_7_7_piecewise (f := fun _ x _ => inner ℝ e x) (g := fun _ _ y => y)
    (lam := fun t => (1 - t) • e) (lam' := fun _ => -e) (L := L) (S := ∅) (by fun_prop)
    (by fun_prop) (by norm_num) (bangBang_admissible he) (by fun_prop)
    (piecewiseCont_of_continuousOn continuousOn_const) (fun t _ _ => ?_) (fun t _ _ => ?_)
    (fun t _ _ v hv => ?_) (fun t _ _ u => by simp [hL]) (fun t _ => ?_) hxy
    (by rw [hx2]; simp [bangBangX])
  · have h := ((hasDerivAt_id t).const_sub 1).smul_const e
    rwa [neg_one_smul] at h
  · rw [hfun t]
    exact (L t).hasFDerivAt
  · have := bangBang_gap he t (mem_closedBall_zero_iff.1 hv)
    simpa [hL, inner_smul_left] using this
  · rw [hfun t]
    exact (L t).toLinearMap.concaveOn (convex_univ.prod (convex_closedBall _ _))

/-- **Every optimal control jumps** from `e` to `−e` at `t = 1`. -/
theorem bangBang_jump {e : E} (he : ‖e‖ = 1) {x y : ℝ → E}
    (hxy : PiecewiseAdmissible (fun _ _ y => y) (fun _ => Metric.closedBall (0 : E) 1) 0 2 x y)
    (hx2 : x 2 = 0) (hopt : finiteHorizon_W (fun _ x _ => inner ℝ e x) 2 (bangBangX e)
      (bangBangY e) ≤ finiteHorizon_W (fun _ x _ => inner ℝ e x) 2 x y) :
    Tendsto y (𝓝[<] 1) (𝓝 e) ∧ Tendsto y (𝓝[>] 1) (𝓝 (-e)) := by
  classical
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  obtain ⟨hr, hI⟩ := piecewise_sufficiency_identity (f := fun _ x _ => inner ℝ e x)
    (g := fun _ _ y => y) (lam := fun t => (1 - t) • e) (lam' := fun _ => -e) (by fun_prop)
    (by fun_prop) (by norm_num) (bangBang_admissible he) hxy (by fun_prop)
    (piecewiseCont_of_continuousOn continuousOn_const) ⟨∅, fun t _ _ => by
      have h := ((hasDerivAt_id t).const_sub 1).smul_const e
      rwa [neg_one_smul] at h⟩
  have hx2' : bangBangX e 2 = 0 := by simp [bangBangX]
  rw [hx2, hx2', sub_self, inner_zero_right, add_zero] at hI
  have hgap : ∀ t, (inner ℝ e (x t) + inner ℝ ((1 - t) • e) (y t)) -
      (inner ℝ e (bangBangX e t) + inner ℝ ((1 - t) • e) (bangBangY e t)) +
      inner ℝ (-e) (x t - bangBangX e t) = (1 - t) * inner ℝ e (y t - bangBangY e t) := by
    intro t
    simp only [inner_smul_left, inner_neg_left, inner_sub_right, RCLike.conj_to_real]
    ring
  simp only [hgap] at hr hI
  obtain ⟨S, hS⟩ := hr.1
  have key : ∀ t ∈ Ioo (0 : ℝ) 2, t ∉ S → t ≠ 1 → y t = bangBangY e t := by
    intro t ht hts ht1
    have hy1 : ∀ s ∈ Ioo (0 : ℝ) 2, ‖y s‖ ≤ 1 := fun s hs =>
      mem_closedBall_zero_iff.1 (hxy.mem s (Ioo_subset_Icc_self hs))
    have h0 := piecewise_eq_zero_of_integral hr (S := ∅)
      (fun s hs _ => bangBang_gap he s (hy1 s hs)) (by rw [hI]; linarith) ht (hS t ht hts)
    have h1 := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm ht1))
    have hsq : ‖y t - bangBangY e t‖ ^ 2 ≤ 0 := by
      have hy2 : ‖y t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hy1 t ht)
      rw [norm_sub_sq_real]
      rw [inner_sub_right] at h1
      unfold bangBangY at h1 ⊢
      split_ifs at h1 ⊢ with h
      · rw [hee] at h1
        rw [real_inner_comm, he]; linarith
      · rw [inner_neg_right, hee] at h1
        rw [inner_neg_right, real_inner_comm, norm_neg, he]; linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hSc : ∀ᶠ t in 𝓝[≠] (1 : ℝ), t ∈ Ioo (0 : ℝ) 2 ∧ t ∉ S ∧ t ≠ 1 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (1 : ℝ), t ∈ Ioo (0 : ℝ) 2 :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds one_pos one_lt_two)
    have h2 : ∀ᶠ t in 𝓝[≠] (1 : ℝ), t ∉ S := by
      have h : ((S.erase 1 : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 (1 : ℝ) :=
        (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht ht1 htS
      exact ht (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨ht1, htS⟩))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t a b c using ⟨a, b, c⟩
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hSc.filter_mono (nhdsWithin_mono _ fun t (ht : t < 1) => ht.ne),
      self_mem_nhdsWithin] with t ht ht1
    have ht1 : t < 1 := ht1
    rw [key t ht.1 ht.2.1 ht.2.2, bangBangY, ite_eq_left ht1.le]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hSc.filter_mono (nhdsWithin_mono _ fun t (ht : 1 < t) => ht.ne'),
      self_mem_nhdsWithin] with t ht ht1
    have ht1 : 1 < t := ht1
    rw [key t ht.1 ht.2.1 ht.2.2, bangBangY, ite_eq_right (not_le.2 ht1)]

/-- **No continuous control is optimal** in the bang-bang problem: every admissible pair with a
continuous control does strictly worse, so theorems about continuous optimal controls do not
apply to it. -/
theorem bangBang_no_continuous {e : E} (he : ‖e‖ = 1) {x y : ℝ → E}
    (hxy : PiecewiseAdmissible (fun _ _ y => y) (fun _ => Metric.closedBall (0 : E) 1) 0 2 x y)
    (hx2 : x 2 = 0) (hy : ContinuousOn y (Icc 0 2)) :
    finiteHorizon_W (fun _ x _ => inner ℝ e x) 2 x y <
      finiteHorizon_W (fun _ x _ => inner ℝ e x) 2 (bangBangX e) (bangBangY e) := by
  by_contra hcon
  obtain ⟨hl, hr⟩ := bangBang_jump he hxy hx2 (not_lt.1 hcon)
  have hc : Tendsto y (𝓝 1) (𝓝 (y 1)) := hy.continuousAt (Icc_mem_nhds one_pos one_lt_two)
  have h1 := tendsto_nhds_unique hl (hc.mono_left nhdsWithin_le_nhds)
  have h2 := tendsto_nhds_unique hr (hc.mono_left nhdsWithin_le_nhds)
  have h3 : inner ℝ e e = -inner ℝ e e := by
    conv_lhs => rw [h1.trans h2.symm, inner_neg_left]
    rw [← h1.trans h2.symm]
  rw [real_inner_self_eq_norm_sq, he] at h3
  norm_num at h3

/-- The vector maximum principle (Theorem 7.6 corrected, piecewise-continuous controls) applied
to the bang-bang problem: its hypotheses hold with an optimal control that jumps. -/
theorem bangBang_maxPrinciple [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam 2 ≠ 0) ∧
      PiecewiseMaxPrinciple (fun _ x _ => inner ℝ e x) (fun _ _ y => y) (fun _ _ _ => innerSL ℝ e)
        (fun _ _ _ => 0) (fun _ => Metric.closedBall (0 : E) 1) 2 (bangBangX e) (bangBangY e)
        lam0 lam := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨lam0, lam, h01, hnt, -, hP⟩ := piecewise_maxPrinciple
    (f := fun _ x _ => inner ℝ e x) (g := fun _ _ y => y)
    (fx := fun _ _ _ => innerSL ℝ e) (gx := fun _ _ _ => 0) (by fun_prop) (by fun_prop)
    (fun _ x _ => (innerSL ℝ e).hasFDerivAt) (fun _ x y => hasFDerivAt_const y x)
    continuous_const continuous_const (by norm_num) (ContinuousLinearMap.id ℝ E)
    (bangBang_admissible he) fun x y hxy hC => bangBang_optimal he hxy (by
      have hC : x 2 = bangBangX e 2 := hC
      rw [hC]; simp [bangBangX])
  exact ⟨lam0, lam, h01, hnt, hP⟩

/-- Theorem 7.2 for piecewise-continuous controls applied to the scalar bang-bang problem
`max ∫₀² x dt`, `ẋ = y ∈ [−1, 1]`, `x(0) = x(2) = 0`. -/
theorem bangBang_scalar :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam 2 ≠ 0) ∧
      PiecewiseMaxPrincipleReal (fun _ x _ => x) (fun _ _ y => y) (fun _ _ _ => 1)
        (fun _ _ _ => 0) (fun _ => Icc (-1) 1) 2 (bangBangX 1) (bangBangY 1) lam0 lam := by
  have hball : Metric.closedBall (0 : ℝ) 1 = Icc (-1) 1 := by rw [Real.closedBall_eq_Icc]; simp
  have had := bangBang_admissible (E := ℝ) (e := 1) (by simp)
  rw [hball] at had
  obtain ⟨lam0, lam, h01, hnt, hP, -⟩ := theorem_7_2_piecewise (f := fun _ x _ => x)
    (g := fun _ _ y => y) (fx := fun _ _ _ => 1) (fy := fun _ _ _ => 0) (gx := fun _ _ _ => 0)
    (gy := fun _ _ _ => 1) (x1 := 0)
    ⟨fun _ x _ => hasDerivAt_id x, fun _ x y => hasDerivAt_const y x, by fun_prop, by fun_prop,
      by fun_prop⟩
    ⟨fun _ x y => hasDerivAt_const x y, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
      by fun_prop⟩ (by norm_num) had (by simp [bangBangX]) fun x y hxy hx => by
      rw [← hball] at hxy
      simpa [finiteHorizon_inner_real] using bangBang_optimal (e := (1 : ℝ)) (by simp) hxy hx
  exact ⟨lam0, lam, h01, hnt, hP⟩

end BangBang

section JumpInfinite

/-- The control `−1` before `t = 1` and `1` from then on. -/
noncomputable def jumpInfY (t : ℝ) : ℝ := if t ≤ 1 then -1 else 1

/-- The payoff `−(y² − 1)² − (x − |t − 1|)²`. -/
noncomputable def jumpInfF (t x y : ℝ) : ℝ := -(y ^ 2 - 1) ^ 2 - (x - |t - 1|) ^ 2

/-- `x = |t − 1|` with a control that jumps from `−1` to `1` is optimal on `[0, ∞)`, among all
controls `y(t) ∈ ℝ` with integrable payoff. -/
theorem jumpInf_optimal :
    InfHorizonOptimal jumpInfF (fun _ _ y => y) 0 1 0 (fun t => |t - 1|) jumpInfY := by
  have h0 : ∀ t : ℝ, jumpInfF t |t - 1| (jumpInfY t) = 0 := fun t => by
    unfold jumpInfF jumpInfY
    split_ifs <;> norm_num
  have hlim0 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, jumpInfF t |t - 1| (jumpInfY t)) atTop
      (𝓝 0) := by simp [h0]
  have hmono : AntitoneOn (fun t => -jumpInfY t) univ := by
    intro a _ b _ hab
    simp only [jumpInfY]
    split_ifs <;> linarith
  refine ⟨⟨by norm_num, by fun_prop, ⟨{1}, countable_singleton 1, fun t _ hts => ?_⟩,
    fun ε hε => Eventually.of_forall fun t => ?_, fun T => ?_, fun T => ?_, 0, hlim0⟩,
    fun x y hxy => ?_⟩
  · have ht1 : t ≠ 1 := hts
    unfold jumpInfY
    rcases lt_or_gt_of_ne ht1 with h | h
    · rw [ite_eq_left h.le]
      refine (((hasDerivAt_id t).const_sub 1)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      have hs : s < 1 := hs
      rw [abs_of_neg (by linarith)]; simp
    · rw [ite_eq_right (not_le.2 h)]
      refine (((hasDerivAt_id t).sub_const 1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      have hs : 1 < s := hs
      rw [abs_of_pos (by linarith)]; simp
  · have := abs_nonneg (t - 1)
    linarith
  · simp [h0]
  · have h := (hmono.mono (subset_univ _)).intervalIntegrable (μ := volume) (a := 0) (b := T)
    simpa only [Pi.neg_def, neg_neg] using h.neg
  · obtain ⟨W, hW⟩ := hxy.conv
    rw [infHorizonPayoff_eq_of_tendsto hW, infHorizonPayoff_eq_of_tendsto hlim0]
    refine le_of_tendsto hW ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hT fun t _ => ?_
    unfold jumpInfF
    nlinarith [sq_nonneg (y t ^ 2 - 1), sq_nonneg (x t - |t - 1|)]

/-- Theorem 7.9 for piecewise-continuous controls applied to an optimal control that jumps. -/
theorem jumpInf_maxPrinciple :
    ¬ ContinuousAt jumpInfY 1 ∧ ∃ (lam0 : ℝ) (lam : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧
      (lam0 ≠ 0 ∨ lam 0 ≠ 0) ∧ ContinuousOn lam (Ici 0) ∧
      ∀ t r, (0 ≤ t ∧ Tendsto jumpInfY (𝓝[>] t) (𝓝 r)) ∨
        (0 < t ∧ Tendsto jumpInfY (𝓝[<] t) (𝓝 r)) →
        ∀ v, lam0 * jumpInfF t |t - 1| v + lam t * v ≤
          lam0 * jumpInfF t |t - 1| r + lam t * r := by
  refine ⟨fun hc => ?_, ?_⟩
  · have h1 : Tendsto jumpInfY (𝓝[>] 1) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [jumpInfY, ite_eq_right (not_le.2 ht)]
    have h2 := tendsto_nhds_unique h1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [jumpInfY] at h2
  have hpc : ∀ T, PiecewiseCont jumpInfY 0 T := fun T =>
    (PiecewiseCont.glue (c := 1) (b := max 1 T)
      (piecewiseCont_of_continuousOn (b := 1) continuousOn_const)
      (piecewiseCont_of_continuousOn continuousOn_const)).mono le_rfl (le_max_right _ _)
  obtain ⟨lam0, lam, h01, hnt, hc, -, hm⟩ := theorem_7_9_piecewise_real (f := jumpInfF)
    (g := fun _ _ y => y) (fx := fun t x _ => -(2 * (x - |t - 1|)))
    (fy := fun _ _ y => -(2 * (y ^ 2 - 1) * (2 * y))) (gx := fun _ _ _ => 0)
    (gy := fun _ _ _ => 1)
    ⟨fun t x y => by
      have h := (((hasDerivAt_id x).sub_const |t - 1|).pow 2).const_sub (-(y ^ 2 - 1) ^ 2)
      simpa [jumpInfF] using h, fun t x y => by
      have h := (((((hasDerivAt_id y).pow 2).sub_const 1).pow 2).neg).sub_const
        ((x - |t - 1|) ^ 2)
      simpa [jumpInfF] using h, by unfold jumpInfF; fun_prop, by fun_prop, by fun_prop⟩
    ⟨fun _ x y => hasDerivAt_const x y, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
      by fun_prop⟩ jumpInf_optimal hpc
  exact ⟨lam0, lam, h01, hnt, hc, fun t r h => (hm t r h).1⟩

end JumpInfinite

end Acemoglu.OptimalControl
