/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.MaximumCondition

/-! # Finitely many continuous needles: state estimate, first-order expansion, continuity

Acemoglu, *Introduction to Modern Economic Growth*, §7.2 (MS pp. 266–270). The analytic
estimates behind the fixed-endpoint maximum principle (`FixedEndpointMaxPrinciple`), for the
scalar problem with control set `ℝ`.

`n` continuous needles (`needleRamp`) at positions `σ i` with values `v i` and lengths `ε i`
give the control `needleMultiControl yh σ v ε = ŷ + ∑ᵢ rᵢ (vᵢ − ŷ)`. When the windows
`(σ i, σ i + ε̄)` are pairwise disjoint and `ε i ≤ ε̄`, at most one needle is active at each time
(`needleMulti_active`), so every function of the control splits into a sum over the needles
(`needleMulti_sum`).
* `needleMulti_state_of_integral`, `needleMulti_state`: the state driven by the needle control
  exists on `[0, t₁]` and `|x − x̂| ≤ K ∑ εᵢ`.
* `needleMulti_gronwall`: two states with controls `δ`-close in sup norm are `C δ`-close.
* `needleMulti_expansion`: first-order expansion of a payoff along a costate `λ` with
  `λ(t₁) = 0`: `W(x, y) − W(x̂, ŷ) = ∑ εᵢ [H(σᵢ, x̂, vᵢ, λ) − H(σᵢ, x̂, ŷ, λ)] + o(∑ εᵢ)`.
* `needleMulti_W_g`: `∫ g(x, y) = x(t₁) − x₀`, so the endpoint is a payoff of the same form.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section MultiNeedle

/-- `n` continuous needles added to `ŷ`: at positions `σ i`, values `v i`, lengths `ε i`. -/
noncomputable def needleMultiControl {n : ℕ} (yh : ℝ → ℝ) (σ v ε : Fin n → ℝ) (t : ℝ) : ℝ :=
  yh t + ∑ i, needleRamp (σ i) (ε i) t * (v i - yh t)

/-- A needle is active only inside its window. -/
theorem needleRamp_ne_zero_mem {s ε t : ℝ} (h : needleRamp s ε t ≠ 0) : t ∈ Ioo s (s + ε) := by
  by_contra hn
  exact h (needleRamp_eq_zero hn)

/-- Needles in pairwise disjoint windows: at most one is active at each time. -/
theorem needleMulti_active {n : ℕ} {σ ε : Fin n → ℝ} {εb : ℝ}
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb))
    (hε : ∀ i, ε i ≤ εb) (t : ℝ) (i j : Fin n) (hij : i ≠ j)
    (hi : needleRamp (σ i) (ε i) t ≠ 0) : needleRamp (σ j) (ε j) t = 0 := by
  have h1 := needleRamp_ne_zero_mem hi
  refine needleRamp_eq_zero fun h2 => hdisj i j hij t ⟨h1.1, h1.2.trans_le (by linarith [hε i])⟩
    ⟨h2.1, h2.2.trans_le (by linarith [hε j])⟩

/-- If at most one `r i` is nonzero, `Ψ(a + ∑ rᵢ wᵢ) − Ψ(a) = ∑ [Ψ(a + rᵢ wᵢ) − Ψ(a)]`. -/
theorem needleMulti_sum {n : ℕ} (Ψ : ℝ → ℝ) (a : ℝ) (r w : Fin n → ℝ)
    (h1 : ∀ i j, i ≠ j → r i ≠ 0 → r j = 0) :
    Ψ (a + ∑ i, r i * w i) - Ψ a = ∑ i, (Ψ (a + r i * w i) - Ψ a) := by
  by_cases h : ∃ i, r i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hs : ∑ j, r j * w j = r i * w i := Finset.sum_eq_single i
      (fun j _ hj => by rw [h1 i j (Ne.symm hj) hi, zero_mul]) (by simp)
    have hs2 : ∑ j, (Ψ (a + r j * w j) - Ψ a) = Ψ (a + r i * w i) - Ψ a := Finset.sum_eq_single i
      (fun j _ hj => by rw [h1 i j (Ne.symm hj) hi]; simp) (by simp)
    rw [hs, hs2]
  · push Not at h
    simp [h]

/-- If at most one `r i` is nonzero, `|rᵢ| ≤ 1` and `|wᵢ| ≤ B`, then `|∑ rᵢ wᵢ| ≤ B`. -/
theorem needleMulti_abs_sum_le {n : ℕ} {r w : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ i j, i ≠ j → r i ≠ 0 → r j = 0) (hr : ∀ i, |r i| ≤ 1) (hw : ∀ i, |w i| ≤ B) :
    |∑ i, r i * w i| ≤ B := by
  by_cases h : ∃ i, r i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hs : ∑ j, r j * w j = r i * w i := Finset.sum_eq_single i
      (fun j _ hj => by rw [h1 i j (Ne.symm hj) hi, zero_mul]) (by simp)
    rw [hs, abs_mul]
    nlinarith [abs_nonneg (r i), abs_nonneg (w i), hr i, hw i]
  · push Not at h
    simp [h, hB]

/-- The needle control is continuous where `ŷ` is. -/
theorem needleMultiControl_continuousOn {n : ℕ} {yh : ℝ → ℝ} {S : Set ℝ}
    (hyh : ContinuousOn yh S) (σ v ε : Fin n → ℝ) :
    ContinuousOn (needleMultiControl yh σ v ε) S := by
  unfold needleMultiControl
  exact hyh.add (continuousOn_finsetSum _ fun i _ =>
    (needleRamp_continuous _ _).continuousOn.mul (continuousOn_const.sub hyh))

/-- A positive lower bound for finitely many positive numbers. -/
theorem needleMulti_exists_pos_le {n : ℕ} (δ : Fin n → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ m > 0, ∀ i, m ≤ δ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun i => i.elim0⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ δ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨δ i0, hδ i0, fun i => hi0 i (Finset.mem_univ i)⟩

/-- `∑ εᵢ ≤ n ε₁` when every `εᵢ ≤ ε₁`. -/
theorem needleMulti_sum_le {n : ℕ} {ε : Fin n → ℝ} {ε₁ : ℝ} (h : ∀ i, ε i ≤ ε₁) :
    ∑ i, ε i ≤ n * ε₁ := by
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simpa using this

/-- Two-sided estimate of a needle integral: if `k` is continuous on `[0, t₁]`, vanishes outside
`(s, s + ε)`, is within `ω` of `c` on `[s + ε², s + ε − ε²]` and bounded by `C` on `[s, s + ε]`,
then `|∫_0^{t₁} k − c ε| ≤ ω ε + 2 (|c| + C) ε²`. -/
theorem needle_integral_approx {k : ℝ → ℝ} {t1 s ε c ω C : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hε2 : 2 * ε ^ 2 ≤ ε) (hse : s + ε ≤ t1) (hk : ContinuousOn k (Icc 0 t1))
    (hk0 : ∀ t ∈ Icc 0 t1, t ∉ Ioo s (s + ε) → k t = 0)
    (hkc : ∀ t ∈ Icc (s + ε ^ 2) (s + ε - ε ^ 2), |k t - c| ≤ ω)
    (hkC : ∀ t ∈ Icc s (s + ε), |k t| ≤ C) (hω : 0 ≤ ω) :
    |(∫ t in (0 : ℝ)..t1, k t) - c * ε| ≤ ω * ε + 2 * (|c| + C) * ε ^ 2 := by
  have h1 := needle_integral_ge (c := c - ω) (C := C) hs hε hε2 hse hk hk0
    (fun t ht => by have := hkc t ht; rw [abs_le] at this; linarith [this.1])
    (fun t ht => by have := hkC t ht; rw [abs_le] at this; linarith [this.1])
  have h2 := needle_integral_ge (k := fun t => -k t) (c := -c - ω) (C := C) hs hε hε2 hse hk.neg
    (fun t ht hn => by simp [hk0 t ht hn])
    (fun t ht => by have := hkc t ht; rw [abs_le] at this; linarith [this.2])
    (fun t ht => by have := hkC t ht; rw [abs_le] at this; linarith [this.2])
  rw [intervalIntegral.integral_neg] at h2
  have hq : 0 ≤ ε ^ 2 := sq_nonneg ε
  have e1 : c * ε ^ 2 ≤ |c| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) hq
  have e2 : -|c| * ε ^ 2 ≤ c * ε ^ 2 := mul_le_mul_of_nonneg_right (neg_abs_le c) hq
  have e3 : 0 ≤ ω * ε ^ 2 := mul_nonneg hω hq
  rw [abs_le]
  constructor <;> nlinarith

/-- Lipschitz bound in the control from a bound on `G_y` in a tube of radii `(1, B)` around
`(x̂, ŷ)` (mean value theorem on the segment). -/
theorem needleMulti_lip_y {G Gy : ℝ → ℝ → ℝ → ℝ}
    (hGy : ∀ t x y, HasDerivAt (fun y => G t x y) (Gy t x y) y) {S : Set ℝ} {xh yh : ℝ → ℝ}
    {B L : ℝ}
    (hL : ∀ t ∈ S, ∀ a b, |a - xh t| ≤ 1 → |b - yh t| ≤ B → |Gy t a b| ≤ L) :
    ∀ t ∈ S, ∀ a b b', |a - xh t| ≤ 1 → |b - yh t| ≤ B → |b' - yh t| ≤ B →
      |G t a b - G t a b'| ≤ L * |b - b'| := by
  intro t ht a b b' ha hb hb'
  have hd : ∀ z ∈ uIcc b' b, HasDerivWithinAt (fun z => G t a z) (Gy t a z) (uIcc b' b) z :=
    fun z _ => (hGy t a z).hasDerivWithinAt
  have hbd : ∀ z ∈ uIcc b' b, ‖Gy t a z‖ ≤ L := fun z hz => by
    have hz' := uIcc_subset_Icc (show b' ∈ Icc (yh t - B) (yh t + B) from by
      rw [abs_le] at hb'; constructor <;> linarith [hb'.1, hb'.2])
      (show b ∈ Icc (yh t - B) (yh t + B) from by
      rw [abs_le] at hb; constructor <;> linarith [hb.1, hb.2]) hz
    rw [Real.norm_eq_abs]
    exact hL t ht a z ha (by rw [abs_le]; constructor <;> linarith [hz'.1, hz'.2])
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_uIcc _ _)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- Along an admissible pair with continuous control, `∫_0^{t₁} g(x, y) = x(t₁) − x₀`. -/
theorem needleMulti_W_g {g : ℝ → ℝ → ℝ → ℝ}
    (hgc : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set ℝ} {x0 t1 : ℝ}
    (ht1 : 0 ≤ t1) {x y : ℝ → ℝ} (h : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1)) : finiteHorizon_W g t1 x y = x t1 - x0 := by
  obtain ⟨hx0, hxd, -⟩ := h
  have hxc : ContinuousOn x (Icc 0 t1) := fun t ht => (hxd t ht).continuousWithinAt
  rw [finiteHorizon_W, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht1 hxc
    (fun t ht => ((hxd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    ((variational_continuousOn_comp hgc hxc hy).intervalIntegrable_of_Icc ht1), hx0]

/-- **`L¹` sensitivity of the state** in terms of the forcing integral. Let `x̂` solve
`ẋ = g(t, x, ŷ)` on `[0, t₁]` with `ŷ` continuous, and fix `B`. There are `K` and `D₀ > 0` such
that for every continuous control `y` with `|y − ŷ| ≤ B` and
`∫_0^{t₁} |g(t, x̂, y) − g(t, x̂, ŷ)| ≤ D ≤ D₀`, the state driven by `y` from `x̂(0)` exists on
`[0, t₁]` and `|x − x̂| ≤ K D` (the argument of `needle_state`). -/
theorem needleMulti_state_of_integral {g gx gy : ℝ → ℝ → ℝ → ℝ} (hg : variational_C1 g gx gy)
    {t1 x0 : ℝ} (ht1 : 0 ≤ t1) {xh yh : ℝ → ℝ} (hx0 : xh 0 = x0)
    (hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt xh (g t (xh t) (yh t)) (Icc 0 t1) t)
    (hyh : ContinuousOn yh (Icc 0 t1)) (B : ℝ) :
    ∃ K D₀ : ℝ, 0 ≤ K ∧ 0 < D₀ ∧ ∀ (D : ℝ) (y : ℝ → ℝ), D ≤ D₀ →
      ContinuousOn y (Icc 0 t1) → (∀ t ∈ Icc 0 t1, |y t - yh t| ≤ B) →
      ∫ t in (0 : ℝ)..t1, |g t (xh t) (y t) - g t (xh t) (yh t)| ≤ D →
      ∃ x : ℝ → ℝ, x 0 = x0 ∧
        (∀ t ∈ Icc 0 t1, HasDerivWithinAt x (g t (x t) (y t)) (Icc 0 t1) t) ∧
        ∀ t ∈ Icc 0 t1, |x t - xh t| ≤ K * D := by
  obtain ⟨hgx, -, hgc, hgxc, -⟩ := hg
  set S := Icc (0 : ℝ) t1 with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hxc : ContinuousOn xh S := fun t ht => (hxh t ht).continuousWithinAt
  obtain ⟨Lx, hLx0, hLx⟩ := variational_bound_near hgxc hS hxc hyh 1 B
  have hlip := needle_lip_x hgx hLx
  set Γ := gronwallBound 0 Lx 1 t1 with hΓdef
  have hΓt : ∀ t ∈ S, gronwallBound 0 Lx 1 t ≤ Γ := fun t ht =>
    gronwallBound_mono le_rfl zero_le_one hLx0 ht.2
  have hΓ : 0 ≤ Γ := by
    have := hΓt 0 ⟨le_rfl, ht1⟩
    rwa [gronwallBound_x0] at this
  set K := 1 + Lx * Γ with hKdef
  have hK : 0 ≤ K := by positivity
  set D₀ := 1 / (4 * (K + 1)) with hD₀def
  refine ⟨K, D₀, hK, by positivity, fun D y hDD₀ hyc hyB hint => ?_⟩
  set k : ℝ → ℝ := fun t => g t (xh t) (y t) - g t (xh t) (yh t) with hkdef
  have hkc : ContinuousOn k S :=
    (variational_continuousOn_comp hgc hxc hyc).sub (variational_continuousOn_comp hgc hxc hyh)
  have hD : 0 ≤ D :=
    (intervalIntegral.integral_nonneg ht1 fun t _ => abs_nonneg (k t)).trans hint
  have hLΓ : 0 ≤ Lx * Γ := mul_nonneg hLx0 hΓ
  have hKD : K * D ≤ 1 / 4 := by
    have h2 : K * D₀ ≤ 1 / 4 := by
      rw [hD₀def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hDD₀ hK]
  have hDK : D ≤ K * D := by
    have := mul_nonneg hLΓ hD
    have e : K * D = D + Lx * Γ * D := by rw [hKdef]; ring
    linarith
  set cl : ℝ → ℝ := fun t => (projIcc 0 t1 ht1 t : ℝ) with hcldef
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclm : ∀ t, cl t ∈ S := fun t => (projIcc 0 t1 ht1 t).2
  have hclt : ∀ t ∈ S, cl t = t := fun t ht => by simp [hcldef, projIcc_of_mem ht1 ht]
  have hktc : Continuous fun t => k (cl t) := hkc.comp_continuous hclc hclm
  set I : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, k (cl τ) with hIdef
  have hId : ∀ t ∈ S, HasDerivWithinAt I (k t) S t := fun t ht => by
    have := (hktc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := S)
    rwa [hclt t ht] at this
  have hIc : ContinuousOn I S := fun t ht => (hId t ht).continuousWithinAt
  have hIb : ∀ t ∈ S, |I t| ≤ D := by
    intro t ht
    have hcongr : I t = ∫ τ in (0 : ℝ)..t, k τ := intervalIntegral.integral_congr fun τ hτ => by
      rw [uIcc_of_le ht.1] at hτ
      simp only [hclt τ ⟨hτ.1, hτ.2.trans ht.2⟩]
    rw [hcongr]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans (le_trans ?_ hint)
    refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
      (hkc.abs.intervalIntegrable_of_Icc ht1)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t _ => abs_nonneg _
  have hIq : ∀ t ∈ S, |I t| ≤ 1 / 4 := fun t ht => (hIb t ht).trans (hDK.trans hKD)
  have hgb : gronwallBound 0 Lx (Lx * D) t1 < 1 / 2 := by
    rw [variational_gronwallBound_linear, ← hΓdef]
    have : Lx * D * Γ ≤ K * D := by
      have e : K * D = D + Lx * Γ * D := by rw [hKdef]; ring
      nlinarith
    linarith
  obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := ℝ)
    (H := fun t w => g t (xh t + I t + w) (y t) - g t (xh t) (y t)) (ρ := 1 / 2) (K := Lx)
    (β := Lx * D) ht1 (by norm_num) hLx0 (by positivity)
    (fun w _ => (variational_continuousOn_comp hgc ((hxc.add hIc).add continuousOn_const)
      hyc).sub (variational_continuousOn_comp hgc hxc hyc))
    (fun t ht w w' hw hw' => by
      simp only [Real.norm_eq_abs] at hw hw' ⊢
      rw [sub_sub_sub_cancel_right]
      have h1 := hIq t ht
      have ha : |xh t + I t + w - xh t| ≤ 1 := by
        rw [add_assoc, add_sub_cancel_left]
        exact (abs_add_le _ _).trans (by linarith)
      have ha' : |xh t + I t + w' - xh t| ≤ 1 := by
        rw [add_assoc, add_sub_cancel_left]
        exact (abs_add_le _ _).trans (by linarith)
      refine (hlip t ht _ _ _ ha ha' (hyB t ht)).trans (le_of_eq ?_)
      congr 2
      ring)
    (fun t ht => by
      rw [Real.norm_eq_abs, add_zero]
      have h1 := hIq t ht
      refine (hlip t ht _ _ _ (by rw [add_sub_cancel_left]; linarith) (by simp)
        (hyB t ht)).trans ?_
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (hIb t ht) hLx0)
    hgb
  refine ⟨fun t => xh t + I t + w t, by simp [hx0, hIdef, hw0], fun t ht => ?_, fun t ht => ?_⟩
  · have := ((hxh t ht).add (hId t ht)).add (hw t ht).1
    refine this.congr_deriv ?_
    simp only [hkdef]
    ring
  · have h1 := (hw t ht).2
    rw [Real.norm_eq_abs] at h1
    have h2 : gronwallBound 0 Lx (Lx * D) t ≤ Lx * D * Γ := by
      rw [variational_gronwallBound_linear]
      exact mul_le_mul_of_nonneg_left (hΓt t ht) (by positivity)
    have h4 := hIb t ht
    have e : K * D = D + Lx * D * Γ := by rw [hKdef]; ring
    calc |xh t + I t + w t - xh t| = |I t + w t| := by ring_nf
      _ ≤ |I t| + |w t| := abs_add_le _ _
      _ ≤ K * D := by linarith

/-- **Grönwall comparison of two controls**: there is `C` such that two states from the same
initial value, both within `1` of `x̂` and driven by controls within `B` of `ŷ` that are
`δ`-close in sup norm on `[0, t₁]`, are `C δ`-close there. -/
theorem needleMulti_gronwall {g gx gy : ℝ → ℝ → ℝ → ℝ} (hg : variational_C1 g gx gy)
    {t1 : ℝ} (ht1 : 0 ≤ t1) {xh yh : ℝ → ℝ} (hxc : ContinuousOn xh (Icc 0 t1))
    (hyh : ContinuousOn yh (Icc 0 t1)) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y x' y' : ℝ → ℝ) (δ : ℝ), x 0 = x' 0 →
      (∀ t ∈ Icc 0 t1, HasDerivWithinAt x (g t (x t) (y t)) (Icc 0 t1) t) →
      (∀ t ∈ Icc 0 t1, HasDerivWithinAt x' (g t (x' t) (y' t)) (Icc 0 t1) t) →
      (∀ t ∈ Icc 0 t1, |x t - xh t| ≤ 1 ∧ |x' t - xh t| ≤ 1 ∧ |y t - yh t| ≤ B ∧
        |y' t - yh t| ≤ B ∧ |y t - y' t| ≤ δ) →
      ∀ t ∈ Icc 0 t1, |x t - x' t| ≤ C * δ := by
  obtain ⟨hgx, hgy, -, hgxc, hgyc⟩ := hg
  set S := Icc (0 : ℝ) t1 with hSdef
  have hS : IsCompact S := isCompact_Icc
  obtain ⟨Lx, hLx0, hLx⟩ := variational_bound_near hgxc hS hxc hyh 1 B
  obtain ⟨Ly, hLy0, hLy⟩ := variational_bound_near hgyc hS hxc hyh 1 B
  have hlipx := needle_lip_x hgx hLx
  have hlipy := needleMulti_lip_y hgy hLy
  set Γ := gronwallBound 0 Lx 1 t1 with hΓdef
  have hΓt : ∀ t ∈ S, gronwallBound 0 Lx 1 t ≤ Γ := fun t ht =>
    gronwallBound_mono le_rfl zero_le_one hLx0 ht.2
  have hΓ : 0 ≤ Γ := by
    have := hΓt 0 ⟨le_rfl, ht1⟩
    rwa [gronwallBound_x0] at this
  refine ⟨Ly * Γ, by positivity, fun x y x' y' δ h0 hx hx' hb t ht => ?_⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hb 0 ⟨le_rfl, ht1⟩).2.2.2.2
  have key := existUniq_norm_sub_le_right (c := 0) (b := t1) (x₀ := (0 : ℝ))
    (α := fun t => x t - x' t) (v := fun t => g t (x t) (y t) - g t (x' t) (y' t)) (K := Lx)
    (M := Ly * δ) (fun t ht => (hx t ht).sub (hx' t ht)) (by simp [h0]) (fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hb t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero]
      have e1 := hlipx t ht (x t) (x' t) (y t) h1 h2 h3
      have e2 := hlipy t ht (x' t) (y t) (y' t) h2 h3 h4
      have e3 := mul_le_mul_of_nonneg_left h5 hLy0
      calc |g t (x t) (y t) - g t (x' t) (y' t)|
          ≤ |g t (x t) (y t) - g t (x' t) (y t)| + |g t (x' t) (y t) - g t (x' t) (y' t)| :=
            abs_sub_le _ _ _
        _ ≤ Lx * |x t - x' t| + Ly * δ := by linarith)
    t ht
  simp only [Real.norm_eq_abs, sub_zero] at key
  rw [variational_gronwallBound_linear] at key
  calc |x t - x' t| ≤ Ly * δ * gronwallBound 0 Lx 1 t := key
    _ ≤ Ly * δ * Γ := mul_le_mul_of_nonneg_left (hΓt t ht) (by positivity)
    _ = Ly * Γ * δ := by ring

/-- With disjoint windows, a function of the needle control splits over the needles. -/
theorem needleMulti_split {n : ℕ} {σ v ε : Fin n → ℝ} {εb : ℝ}
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb))
    (hε : ∀ i, ε i ≤ εb) (yh : ℝ → ℝ) (Ψ : ℝ → ℝ) (t : ℝ) :
    Ψ (needleMultiControl yh σ v ε t) - Ψ (yh t) =
      ∑ i, (Ψ (yh t + needleRamp (σ i) (ε i) t * (v i - yh t)) - Ψ (yh t)) :=
  needleMulti_sum Ψ (yh t) (fun i => needleRamp (σ i) (ε i) t) (fun i => v i - yh t)
    (fun i j hij hi => needleMulti_active hdisj hε t i j hij hi)

/-- A uniform bound `B` on `|vᵢ − ŷ|` and on the deviation `|y − ŷ|` of every needle control
with lengths `≤ ε̄`. -/
theorem needleMulti_bound {yh : ℝ → ℝ} {t1 : ℝ} (hyh : ContinuousOn yh (Icc 0 t1)) {n : ℕ}
    (σ v : Fin n → ℝ) {εb : ℝ}
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb)) :
    ∃ B, 0 ≤ B ∧ (∀ i, ∀ t ∈ Icc 0 t1, |v i - yh t| ≤ B) ∧
      ∀ ε : Fin n → ℝ, (∀ i, ε i ≤ εb) →
        ∀ t ∈ Icc 0 t1, |needleMultiControl yh σ v ε t - yh t| ≤ B := by
  obtain ⟨Yb0, hYb0⟩ := isCompact_Icc.exists_bound_of_continuousOn hyh
  have hB : 0 ≤ ∑ i, |v i| + max Yb0 0 := by positivity
  have hvB : ∀ i, ∀ t ∈ Icc 0 t1, |v i - yh t| ≤ ∑ i, |v i| + max Yb0 0 := fun i t ht => by
    have h1 := (hYb0 t ht).trans (le_max_left Yb0 0)
    rw [Real.norm_eq_abs] at h1
    have h2 : |v i| ≤ ∑ j, |v j| := Finset.single_le_sum (f := fun j => |v j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    calc |v i - yh t| ≤ |v i| + |yh t| := abs_sub _ _
      _ ≤ _ := by linarith
  refine ⟨_, hB, hvB, fun ε hε t ht => ?_⟩
  have e : needleMultiControl yh σ v ε t - yh t =
      ∑ i, needleRamp (σ i) (ε i) t * (v i - yh t) := by
    unfold needleMultiControl
    ring
  rw [e]
  exact needleMulti_abs_sum_le hB (fun i j hij hi => needleMulti_active hdisj hε t i j hij hi)
    (fun i => by
      rw [abs_of_nonneg (needleRamp_mem _ _ _).1]
      exact (needleRamp_mem _ _ _).2)
    (fun i => hvB i t ht)

/-- A single needle stays within `B` of `ŷ`. -/
theorem needleMulti_single_dev {yh : ℝ → ℝ} {S : Set ℝ} {s ε v B : ℝ}
    (hv : ∀ t ∈ S, |v - yh t| ≤ B) :
    ∀ t ∈ S, |yh t + needleRamp s ε t * (v - yh t) - yh t| ≤ B := by
  intro t ht
  have hr := needleRamp_mem s ε t
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hv t ht)

/-- **State estimate for finitely many needles**: there are `K` and `ε₂ ∈ (0, ε̄]` such that for
lengths `0 ≤ εᵢ ≤ ε₂` the state driven by the needle control exists on `[0, t₁]` and
`|x − x̂| ≤ K ∑ εᵢ`. -/
theorem needleMulti_state {g gx gy : ℝ → ℝ → ℝ → ℝ} (hg : variational_C1 g gx gy)
    {t1 x0 : ℝ} (ht1 : 0 ≤ t1) {xh yh : ℝ → ℝ} (hx0 : xh 0 = x0)
    (hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt xh (g t (xh t) (yh t)) (Icc 0 t1) t)
    (hyh : ContinuousOn yh (Icc 0 t1)) {n : ℕ} (σ v : Fin n → ℝ) {εb : ℝ} (hεb : 0 < εb)
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i + εb ≤ t1)
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb)) :
    ∃ K ε₂ : ℝ, 0 ≤ K ∧ 0 < ε₂ ∧ ε₂ ≤ εb ∧ ∀ ε : Fin n → ℝ, (∀ i, 0 ≤ ε i ∧ ε i ≤ ε₂) →
      ∃ x : ℝ → ℝ, finiteHorizon_Admissible g (fun _ => univ) x0 t1 x
        (needleMultiControl yh σ v ε) ∧ ∀ t ∈ Icc 0 t1, |x t - xh t| ≤ K * ∑ i, ε i := by
  set S := Icc (0 : ℝ) t1 with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hxc : ContinuousOn xh S := fun t ht => (hxh t ht).continuousWithinAt
  have hgc := hg.2.2.1
  obtain ⟨B, hB, hvB, hyB⟩ := needleMulti_bound hyh σ v hdisj
  obtain ⟨Gb, hGb0, hGb⟩ := variational_bound_near hgc hS hxc hyh 1 B
  obtain ⟨K0, D₀, hK0, hD₀, hst⟩ := needleMulti_state_of_integral hg ht1 hx0 hxh hyh B
  set N : ℝ := ((n : ℕ) : ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg n
  set ε₂ := min εb (D₀ / (2 * Gb * N + 1)) with hε₂def
  have hε₂ : 0 < ε₂ := lt_min hεb (by positivity)
  refine ⟨K0 * (2 * Gb), ε₂, by positivity, hε₂, min_le_left _ _, fun ε hε => ?_⟩
  have hεb' : ∀ i, ε i ≤ εb := fun i => (hε i).2.trans (min_le_left _ _)
  have hyc : ContinuousOn (needleMultiControl yh σ v ε) S :=
    needleMultiControl_continuousOn hyh σ v ε
  set k : Fin n → ℝ → ℝ := fun i t =>
    g t (xh t) (yh t + needleRamp (σ i) (ε i) t * (v i - yh t)) - g t (xh t) (yh t) with hkdef
  have hkc : ∀ i, ContinuousOn (k i) S := fun i =>
    (variational_continuousOn_comp hgc hxc (hyh.add ((needleRamp_continuous _ _).continuousOn.mul
      (continuousOn_const.sub hyh)))).sub (variational_continuousOn_comp hgc hxc hyh)
  have hkint : ∀ i, ∫ t in (0 : ℝ)..t1, |k i t| ≤ 2 * Gb * ε i := fun i =>
    needle_integral_abs_le (hσ i).1 (hε i).1 (by linarith [hσ i, hεb' i]) (hkc i)
      (fun t _ hn => by simp [hkdef, needleRamp_eq_zero hn])
      (fun t ht => by
        have htS : t ∈ S := ⟨(hσ i).1.trans ht.1, ht.2.trans (by linarith [hσ i, hεb' i])⟩
        have h1 := hGb t htS (xh t) _ (by simp)
          (needleMulti_single_dev (s := σ i) (ε := ε i) (hvB i) t htS)
        have h2 := hGb t htS (xh t) (yh t) (by simp) (by simpa using hB)
        calc |k i t| ≤ |g t (xh t) (yh t + needleRamp (σ i) (ε i) t * (v i - yh t))| +
              |g t (xh t) (yh t)| := abs_sub _ _
          _ ≤ 2 * Gb := by linarith)
      le_rfl ht1 le_rfl
  have hint : ∫ t in (0 : ℝ)..t1,
      |g t (xh t) (needleMultiControl yh σ v ε t) - g t (xh t) (yh t)| ≤ 2 * Gb * ∑ i, ε i := by
    calc ∫ t in (0 : ℝ)..t1,
          |g t (xh t) (needleMultiControl yh σ v ε t) - g t (xh t) (yh t)|
        ≤ ∫ t in (0 : ℝ)..t1, ∑ i, |k i t| :=
          intervalIntegral.integral_mono_on ht1
            (((variational_continuousOn_comp hgc hxc hyc).sub
              (variational_continuousOn_comp hgc hxc hyh)).abs.intervalIntegrable_of_Icc ht1)
            ((continuousOn_finsetSum _ fun i _ => (hkc i).abs).intervalIntegrable_of_Icc ht1)
            fun t _ => by
              rw [needleMulti_split hdisj hεb' yh (fun b => g t (xh t) b) t]
              exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∫ t in (0 : ℝ)..t1, |k i t| :=
          intervalIntegral.integral_finsetSum fun i _ =>
            (hkc i).abs.intervalIntegrable_of_Icc ht1
      _ ≤ ∑ i, 2 * Gb * ε i := Finset.sum_le_sum fun i _ => hkint i
      _ = 2 * Gb * ∑ i, ε i := by rw [Finset.mul_sum]
  have hD : 2 * Gb * ∑ i, ε i ≤ D₀ := by
    have h1 : ∑ i, ε i ≤ N * ε₂ := needleMulti_sum_le fun i => (hε i).2
    have h2 : ε₂ ≤ D₀ / (2 * Gb * N + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Gb)]
  obtain ⟨x, hx0', hxd', hxK⟩ := hst _ _ hD hyc (hyB ε hεb') hint
  refine ⟨x, ⟨hx0', hxd', fun _ _ => mem_univ _⟩, fun t ht => ?_⟩
  have := hxK t ht
  calc |x t - xh t| ≤ K0 * (2 * Gb * ∑ i, ε i) := this
    _ = K0 * (2 * Gb) * ∑ i, ε i := by ring

/-- The main needle terms: if each `kᵢ` is continuous on `[0, t₁]`, vanishes outside its
needle, is within `ω` of `cᵢ` on the plateau and bounded by `C` on the needle, and
`2 (|cᵢ| + C) εᵢ ≤ ω`, then `|∑ ∫ kᵢ − ∑ cᵢ εᵢ| ≤ 2 ω ∑ εᵢ`. -/
theorem needleMulti_main_bound {n : ℕ} {k : Fin n → ℝ → ℝ} {σ ε c : Fin n → ℝ} {t1 ω C : ℝ}
    (hω : 0 ≤ ω) (hσ : ∀ i, 0 ≤ σ i ∧ σ i + ε i ≤ t1) (hε : ∀ i, 0 ≤ ε i ∧ 2 * ε i ^ 2 ≤ ε i)
    (hkc : ∀ i, ContinuousOn (k i) (Icc 0 t1))
    (hk0 : ∀ i, ∀ t ∈ Icc 0 t1, t ∉ Ioo (σ i) (σ i + ε i) → k i t = 0)
    (hkp : ∀ i, 0 < ε i → ∀ t ∈ Icc (σ i + ε i ^ 2) (σ i + ε i - ε i ^ 2), |k i t - c i| ≤ ω)
    (hkC : ∀ i, ∀ t ∈ Icc (σ i) (σ i + ε i), |k i t| ≤ C)
    (hq : ∀ i, 2 * (|c i| + C) * ε i ≤ ω) :
    |(∑ i, ∫ t in (0 : ℝ)..t1, k i t) - ∑ i, c i * ε i| ≤ 2 * ω * ∑ i, ε i := by
  have hi : ∀ i, |(∫ t in (0 : ℝ)..t1, k i t) - c i * ε i| ≤ 2 * ω * ε i := by
    intro i
    obtain ⟨h0, h2⟩ := hε i
    rcases h0.eq_or_lt with h00 | hpos
    · have hz : ∫ t in (0 : ℝ)..t1, k i t = 0 := by
        have ht1 : 0 ≤ t1 := (hσ i).1.trans (by linarith [(hσ i).2])
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
        · simp
        rw [uIcc_of_le ht1] at ht
        exact hk0 i t ht (by rw [← h00, add_zero, Ioo_self]; exact notMem_empty t)
      rw [hz, ← h00]
      simp
    have h := needle_integral_approx (hσ i).1 h0 h2 (hσ i).2 (hkc i) (hk0 i) (hkp i hpos)
      (hkC i) hω
    have h3 : 2 * (|c i| + C) * ε i ^ 2 ≤ ω * ε i := by
      have := mul_le_mul_of_nonneg_right (hq i) h0
      calc 2 * (|c i| + C) * ε i ^ 2 = 2 * (|c i| + C) * ε i * ε i := by ring
        _ ≤ ω * ε i := this
    calc _ ≤ ω * ε i + 2 * (|c i| + C) * ε i ^ 2 := h
      _ ≤ 2 * ω * ε i := by linarith
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

/-- The remainder: if `R = ∑ mᵢ + ℓ` with `mᵢ` continuous, vanishing outside the needle `i` and
bounded by `M` on it, and `|ℓ| ≤ L` on `[0, t₁]`, then `|∫ R| ≤ M ∑ εᵢ + t₁ L`. -/
theorem needleMulti_remainder_bound {n : ℕ} {m : Fin n → ℝ → ℝ} {σ ε : Fin n → ℝ}
    {R ℓ : ℝ → ℝ} {t1 M L : ℝ} (ht1 : 0 ≤ t1) (hσ : ∀ i, 0 ≤ σ i ∧ σ i + ε i ≤ t1)
    (hε : ∀ i, 0 ≤ ε i) (hmc : ∀ i, ContinuousOn (m i) (Icc 0 t1))
    (hm0 : ∀ i, ∀ t ∈ Icc 0 t1, t ∉ Ioo (σ i) (σ i + ε i) → m i t = 0)
    (hmM : ∀ i, ∀ t ∈ Icc (σ i) (σ i + ε i), |m i t| ≤ M)
    (hℓc : ContinuousOn ℓ (Icc 0 t1)) (hℓL : ∀ t ∈ Icc 0 t1, |ℓ t| ≤ L)
    (hR : ∀ t, R t = ∑ i, m i t + ℓ t) :
    |∫ t in (0 : ℝ)..t1, R t| ≤ M * ∑ i, ε i + t1 * L := by
  have hRc : ContinuousOn R (Icc 0 t1) := (continuousOn_congr fun t _ => hR t).2
    ((continuousOn_finsetSum _ fun i _ => hmc i).add hℓc)
  have hsc : ContinuousOn (fun t => ∑ i, |m i t|) (Icc 0 t1) :=
    continuousOn_finsetSum _ fun i _ => (hmc i).abs
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := R) (μ := volume) ht1
  have h2 : ∫ t in (0 : ℝ)..t1, |R t| ≤ ∫ t in (0 : ℝ)..t1, (∑ i, |m i t| + L) :=
    intervalIntegral.integral_mono_on ht1 (hRc.abs.intervalIntegrable_of_Icc ht1)
      ((hsc.add continuousOn_const).intervalIntegrable_of_Icc ht1) fun t ht => by
        rw [hR t]
        exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (hℓL t ht))
  rw [intervalIntegral.integral_add (hsc.intervalIntegrable_of_Icc ht1) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun i _ => (hmc i).abs.intervalIntegrable_of_Icc ht1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have h3 : ∑ i, ∫ t in (0 : ℝ)..t1, |m i t| ≤ M * ∑ i, ε i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => needle_integral_abs_le (hσ i).1 (hε i) (hσ i).2 (hmc i)
      (hm0 i) (hmM i) le_rfl ht1 le_rfl
  linarith

/-- **First-order expansion for finitely many needles.** Let `λ` be a `C¹` costate with
`λ(t₁) = 0` and `λ̇ = −(f_x + λ g_x)` along `(x̂, ŷ)`, and let the needle windows
`(σᵢ, σᵢ + ε̄) ⊆ [0, t₁]` be pairwise disjoint. For every `K ≥ 0` and `η > 0` there is `ε₁ > 0`
such that for lengths `0 ≤ εᵢ ≤ ε₁` and any state `x` of the needle control `y` with
`|x − x̂| ≤ K ∑ εᵢ`,
`|W(x, y) − W(x̂, ŷ) − ∑ εᵢ [H(σᵢ, x̂, vᵢ, λ) − H(σᵢ, x̂, ŷ, λ)]| ≤ η ∑ εᵢ`. -/
theorem needleMulti_expansion {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {x0 t1 : ℝ} (ht1 : 0 ≤ t1) {xh yh : ℝ → ℝ}
    (hh : finiteHorizon_Admissible g (fun _ => univ) x0 t1 xh yh)
    (hyh : ContinuousOn yh (Icc 0 t1)) {lam lam' : ℝ → ℝ}
    (hlam : ∀ t, HasDerivAt lam (lam' t) t) (hlam' : Continuous lam') (hT : lam t1 = 0)
    (h710 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    {n : ℕ} (σ v : Fin n → ℝ) {εb : ℝ} (hεb : 0 < εb) (hσ : ∀ i, 0 ≤ σ i ∧ σ i + εb ≤ t1)
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb))
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ ε₁ > 0, ∀ (ε : Fin n → ℝ) (x : ℝ → ℝ), (∀ i, 0 ≤ ε i ∧ ε i ≤ ε₁) →
      finiteHorizon_Admissible g (fun _ => univ) x0 t1 x (needleMultiControl yh σ v ε) →
      (∀ t ∈ Icc 0 t1, |x t - xh t| ≤ K * ∑ i, ε i) →
      |finiteHorizon_W f t1 x (needleMultiControl yh σ v ε) - finiteHorizon_W f t1 xh yh -
        ∑ i, ε i * (finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (lam (σ i)) -
          finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (lam (σ i)))| ≤ η * ∑ i, ε i := by
  set S := Icc (0 : ℝ) t1 with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hh' := hh
  obtain ⟨-, hxd, -⟩ := hh'
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hlam t).continuousAt
  have hf' := hf
  have hg' := hg
  obtain ⟨hfx, -, hfc, hfxc, -⟩ := hf'
  obtain ⟨hgx, -, hgc, hgxc, -⟩ := hg'
  obtain ⟨B, hB, hvB, hyB⟩ := needleMulti_bound hyh σ v hdisj
  obtain ⟨Λb0, hΛb0⟩ := hS.exists_bound_of_continuousOn hlc.continuousOn
  set Λb := max Λb0 0 with hΛbdef
  have hΛb : 0 ≤ Λb := le_max_right _ _
  have hlb : ∀ t ∈ S, |lam t| ≤ Λb := fun t ht => by
    have := hΛb0 t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨Fb, hFb0, hFb⟩ := variational_bound_near hfc hS hxc hyh 1 B
  obtain ⟨Gb, hGb0, hGb⟩ := variational_bound_near hgc hS hxc hyh 1 B
  obtain ⟨Lf, hLf0, hLf⟩ := variational_bound_near hfxc hS hxc hyh 1 B
  obtain ⟨Lg, hLg0, hLg⟩ := variational_bound_near hgxc hS hxc hyh 1 B
  have hlipf := needle_lip_x hfx hLf
  have hlipg := needle_lip_x hgx hLg
  set C := 2 * (Fb + Λb * Gb) with hCdef
  have hC : 0 ≤ C := by positivity
  set A := 2 * (Lf + Λb * Lg) with hAdef
  have hA : 0 ≤ A := by positivity
  -- the gains `Δᵢ(t) = H(t, x̂, vᵢ, λ) − H(t, x̂, ŷ, λ)`
  set Δ : Fin n → ℝ → ℝ := fun i t => finiteHorizon_H f g t (xh t) (v i) (lam t) -
    finiteHorizon_H f g t (xh t) (yh t) (lam t) with hΔdef
  have hΔc : ∀ i, ContinuousOn (Δ i) S := fun i =>
    ((variational_continuousOn_comp hfc hxc continuousOn_const).add
      (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc continuousOn_const))).sub
    ((variational_continuousOn_comp hfc hxc hyh).add
      (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyh)))
  have hσS : ∀ i, σ i ∈ S := fun i => ⟨(hσ i).1, by linarith [hσ i]⟩
  have hΔnear : ∀ i, ∃ δ > 0, ∀ t ∈ S, |t - σ i| ≤ δ → |Δ i t - Δ i (σ i)| ≤ η / 6 := by
    intro i
    obtain ⟨δ, hδ, hδΔ⟩ := Metric.continuousWithinAt_iff.1 (hΔc i (σ i) (hσS i)) (η / 6)
      (by positivity)
    refine ⟨δ / 2, by positivity, fun t ht htd => ?_⟩
    have := hδΔ ht (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  choose δΔ hδΔ hΔδ using hΔnear
  obtain ⟨δm, hδm, hδmle⟩ := needleMulti_exists_pos_le δΔ hδΔ
  set Mc := ∑ i, |Δ i (σ i)| with hMcdef
  have hMc : ∀ i, |Δ i (σ i)| ≤ Mc := fun i => Finset.single_le_sum
    (f := fun j => |Δ j (σ j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hMc0 : 0 ≤ Mc := Finset.sum_nonneg fun j _ => abs_nonneg _
  -- the linearisation constant
  set ω := η / (3 * ((1 + Λb) * K * t1 + 1)) with hωdef
  have hω : 0 < ω := by positivity
  have hωK : ω * (1 + Λb) * K * t1 ≤ η / 3 := by
    have h1 : ω * (3 * ((1 + Λb) * K * t1 + 1)) = η := div_mul_cancel₀ η (by positivity)
    nlinarith only [h1, hω]
  obtain ⟨δf, hδf, hlinf⟩ := variational_linearise hf hS hxc hyh hω
  obtain ⟨δg, hδg, hling⟩ := variational_linearise hg hS hxc hyh hω
  set N : ℝ := ((n : ℕ) : ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg n
  set P := (K + 1) * (N + 1) with hPdef
  have hP : 0 < P := by positivity
  set ε₁ := min (min (min εb (1 / 2)) (min δm (η / (12 * (Mc + C) + 1))))
    (min (min 1 (min δf δg) / P) (η / (3 * (A + 1) * P))) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min (lt_min (lt_min hεb (by norm_num)) (lt_min hδm (by positivity)))
    (lt_min (div_pos (lt_min one_pos (lt_min hδf hδg)) hP) (by positivity))
  refine ⟨ε₁, hε₁, fun ε x hε hxy hxK => ?_⟩
  have hεi : ∀ i, 0 ≤ ε i ∧ ε i ≤ εb ∧ ε i ≤ 1 / 2 ∧ ε i ≤ δm ∧
      ε i ≤ η / (12 * (Mc + C) + 1) := fun i => by
    have h := (hε i).2
    refine ⟨(hε i).1, ?_, ?_, ?_, ?_⟩
    · exact h.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    · exact h.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    · exact h.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact h.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsum : 0 ≤ ∑ i, ε i := Finset.sum_nonneg fun i _ => (hε i).1
  have hsumN : ∑ i, ε i ≤ N * ε₁ := needleMulti_sum_le fun i => (hε i).2
  have hKsum : K * ∑ i, ε i ≤ P * ε₁ := by
    have h1 := mul_le_mul_of_nonneg_left hsumN hK
    have h2 : K * (N * ε₁) ≤ P * ε₁ := by rw [hPdef]; nlinarith only [hε₁.le, hN, hK]
    linarith
  have hPε : P * ε₁ ≤ min 1 (min δf δg) := by
    have h2 : ε₁ ≤ min 1 (min δf δg) / P := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hP] at h2
    linarith
  have hPη : A * (K * ∑ i, ε i) ≤ η / 3 := by
    have h2 : ε₁ ≤ η / (3 * (A + 1) * P) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left hKsum hA
    nlinarith only [h2, h3, hε₁.le, hP.le]
  have hd1 : ∀ t ∈ S, |x t - xh t| ≤ 1 := fun t ht =>
    (hxK t ht).trans (hKsum.trans (hPε.trans (min_le_left _ _)))
  have hdf : ∀ t ∈ S, |x t - xh t| ≤ δf := fun t ht =>
    (hxK t ht).trans (hKsum.trans (hPε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hdg : ∀ t ∈ S, |x t - xh t| ≤ δg := fun t ht =>
    (hxK t ht).trans (hKsum.trans (hPε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hεb' : ∀ i, ε i ≤ εb := fun i => (hεi i).2.1
  have hσε : ∀ i, 0 ≤ σ i ∧ σ i + ε i ≤ t1 := fun i =>
    ⟨(hσ i).1, by linarith [(hσ i).2, hεb' i]⟩
  have hyc : ContinuousOn (needleMultiControl yh σ v ε) S :=
    needleMultiControl_continuousOn hyh σ v ε
  rw [needle_payoff hf hg ht1 hh hyh hxy hyc hlam hlam' hT h710]
  set y := needleMultiControl yh σ v ε with hydef
  have hyi_c : ∀ i, ContinuousOn (fun t => yh t + needleRamp (σ i) (ε i) t * (v i - yh t)) S :=
    fun i => hyh.add ((needleRamp_continuous _ _).continuousOn.mul (continuousOn_const.sub hyh))
  -- the main term, needle by needle
  set k : Fin n → ℝ → ℝ := fun i t =>
    finiteHorizon_H f g t (xh t) (yh t + needleRamp (σ i) (ε i) t * (v i - yh t)) (lam t) -
      finiteHorizon_H f g t (xh t) (yh t) (lam t) with hkdef
  have hkc : ∀ i, ContinuousOn (k i) S := fun i =>
    ((variational_continuousOn_comp hfc hxc (hyi_c i)).add
      (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc (hyi_c i)))).sub
    ((variational_continuousOn_comp hfc hxc hyh).add
      (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyh)))
  have hmain : ∫ t in (0 : ℝ)..t1, (finiteHorizon_H f g t (xh t) (y t) (lam t) -
      finiteHorizon_H f g t (xh t) (yh t) (lam t)) = ∑ i, ∫ t in (0 : ℝ)..t1, k i t := by
    rw [← intervalIntegral.integral_finsetSum fun i _ => (hkc i).intervalIntegrable_of_Icc ht1]
    exact intervalIntegral.integral_congr fun t _ =>
      needleMulti_split hdisj hεb' yh (fun b => finiteHorizon_H f g t (xh t) b (lam t)) t
  have hHb : ∀ t ∈ S, ∀ b, |b - yh t| ≤ B → |finiteHorizon_H f g t (xh t) b (lam t)| ≤ C / 2 := by
    intro t ht b hb
    have h1 := hFb t ht (xh t) b (by simp) hb
    have h2 := hGb t ht (xh t) b (by simp) hb
    have h3 : |lam t * g t (xh t) b| ≤ Λb * Gb := by
      rw [abs_mul]; exact mul_le_mul (hlb t ht) h2 (abs_nonneg _) hΛb
    unfold finiteHorizon_H
    rw [hCdef]
    linarith [abs_add_le (f t (xh t) b) (lam t * g t (xh t) b)]
  have hmainb := needleMulti_main_bound (k := k) (c := fun i => Δ i (σ i)) (ω := η / 6) (C := C)
    (by positivity) hσε
    (fun i => ⟨(hεi i).1, by nlinarith only [(hεi i).1, (hεi i).2.2.1]⟩) hkc
    (fun i t _ hn => by simp [hkdef, needleRamp_eq_zero hn])
    (fun i hpos t ht => by
      have hq := sq_nonneg (ε i)
      have htS : t ∈ S := ⟨by linarith [(hσ i).1, ht.1], by linarith [ht.2, (hσε i).2]⟩
      have hr := needleRamp_eq_one hpos ht
      have hkt : k i t = Δ i t := by simp [hkdef, hΔdef, hr]
      rw [hkt]
      refine hΔδ i t htS ?_
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, hδmle i, (hεi i).2.2.2.1])
    (fun i t ht => by
      have htS : t ∈ S := ⟨(hσ i).1.trans ht.1, ht.2.trans (hσε i).2⟩
      have h1 := hHb t htS _ (needleMulti_single_dev (s := σ i) (ε := ε i) (hvB i) t htS)
      have h2 := hHb t htS (yh t) (by simpa using hB)
      calc |k i t| ≤ _ + _ := abs_sub _ _
        _ ≤ C := by linarith)
    (fun i => by
      have hηc := (hεi i).2.2.2.2
      rw [le_div_iff₀ (by positivity)] at hηc
      have h0 := (hεi i).1
      have h1 := hMc i
      have h2 : |Δ i (σ i)| * ε i ≤ Mc * ε i := mul_le_mul_of_nonneg_right h1 h0
      nlinarith only [hηc, h2, h0, hC])
  -- the remainder
  have hxc' : ContinuousOn x S := fun t ht => (hxy.2.1 t ht).continuousWithinAt
  set Φ : ℝ → ℝ → ℝ := fun t b =>
    (f t (x t) b - f t (xh t) b) + lam t * (g t (x t) b - g t (xh t) b) with hΦdef
  set m : Fin n → ℝ → ℝ := fun i t =>
    Φ t (yh t + needleRamp (σ i) (ε i) t * (v i - yh t)) - Φ t (yh t) with hmdef
  set ℓ : ℝ → ℝ := fun t =>
    (f t (x t) (yh t) - f t (xh t) (yh t) - fx t (xh t) (yh t) * (x t - xh t)) +
      lam t * (g t (x t) (yh t) - g t (xh t) (yh t) - gx t (xh t) (yh t) * (x t - xh t))
    with hℓdef
  set R : ℝ → ℝ := fun t => (f t (x t) (y t) - f t (xh t) (y t) -
      fx t (xh t) (yh t) * (x t - xh t)) +
    lam t * (g t (x t) (y t) - g t (xh t) (y t) - gx t (xh t) (yh t) * (x t - xh t)) with hRdef
  have hRsplit : ∀ t, R t = ∑ i, m i t + ℓ t := fun t => by
    have h : Φ t (y t) - Φ t (yh t) = ∑ i, m i t := needleMulti_split hdisj hεb' yh (Φ t) t
    rw [← h]
    simp only [hRdef, hΦdef, hℓdef]
    ring
  have hΦb : ∀ t ∈ S, ∀ b, |b - yh t| ≤ B → |Φ t b| ≤ A / 2 * |x t - xh t| := by
    intro t ht b hb
    have h1 := hlipf t ht (x t) (xh t) b (hd1 t ht) (by simp) hb
    have h2 := hlipg t ht (x t) (xh t) b (hd1 t ht) (by simp) hb
    have h3 : |lam t * (g t (x t) b - g t (xh t) b)| ≤ Λb * (Lg * |x t - xh t|) := by
      rw [abs_mul]; exact mul_le_mul (hlb t ht) h2 (abs_nonneg _) hΛb
    have e : A / 2 * |x t - xh t| = Lf * |x t - xh t| + Λb * (Lg * |x t - xh t|) := by
      rw [hAdef]; ring
    have := abs_add_le (f t (x t) b - f t (xh t) b) (lam t * (g t (x t) b - g t (xh t) b))
    simp only [hΦdef]
    linarith
  have hmc : ∀ i, ContinuousOn (m i) S := fun i =>
    ((((variational_continuousOn_comp hfc hxc' (hyi_c i)).sub
      (variational_continuousOn_comp hfc hxc (hyi_c i))).add (hlc.continuousOn.mul
      ((variational_continuousOn_comp hgc hxc' (hyi_c i)).sub
        (variational_continuousOn_comp hgc hxc (hyi_c i)))))).sub
    ((((variational_continuousOn_comp hfc hxc' hyh).sub
      (variational_continuousOn_comp hfc hxc hyh)).add (hlc.continuousOn.mul
      ((variational_continuousOn_comp hgc hxc' hyh).sub
        (variational_continuousOn_comp hgc hxc hyh)))))
  have hℓc : ContinuousOn ℓ S :=
    (((variational_continuousOn_comp hfc hxc' hyh).sub (variational_continuousOn_comp hfc hxc
      hyh)).sub ((variational_continuousOn_comp hfxc hxc hyh).mul (hxc'.sub hxc))).add
    (hlc.continuousOn.mul (((variational_continuousOn_comp hgc hxc' hyh).sub
      (variational_continuousOn_comp hgc hxc hyh)).sub
      ((variational_continuousOn_comp hgxc hxc hyh).mul (hxc'.sub hxc))))
  have hRint := needleMulti_remainder_bound (m := m) (R := R) (ℓ := ℓ)
    (M := A * (K * ∑ j, ε j)) (L := ω * (1 + Λb) * (K * ∑ j, ε j)) ht1 hσε
    (fun i => (hεi i).1) hmc (fun i t _ hn => by simp [hmdef, needleRamp_eq_zero hn])
    (fun i t ht => by
      have htS : t ∈ S := ⟨(hσ i).1.trans ht.1, ht.2.trans (hσε i).2⟩
      have h1 := hΦb t htS _ (needleMulti_single_dev (s := σ i) (ε := ε i) (hvB i) t htS)
      have h2 := hΦb t htS (yh t) (by simpa using hB)
      have h4 : A / 2 * |x t - xh t| ≤ A / 2 * (K * ∑ j, ε j) :=
        mul_le_mul_of_nonneg_left (hxK t htS) (by positivity)
      calc |m i t| ≤ _ + _ := abs_sub _ _
        _ ≤ A * (K * ∑ j, ε j) := by linarith)
    hℓc
    (fun t ht => by
      have h1 := hlinf t ht (x t) (yh t) (hdf t ht) (by simp [hδf.le])
      have h2 := hling t ht (x t) (yh t) (hdg t ht) (by simp [hδg.le])
      simp only [sub_self, mul_zero, sub_zero, abs_zero, add_zero] at h1 h2
      have e3 : |lam t * (g t (x t) (yh t) - g t (xh t) (yh t) - gx t (xh t) (yh t) *
          (x t - xh t))| ≤ Λb * (ω * |x t - xh t|) := by
        rw [abs_mul]; exact mul_le_mul (hlb t ht) h2 (abs_nonneg _) hΛb
      calc |ℓ t| ≤ ω * |x t - xh t| + Λb * (ω * |x t - xh t|) :=
            (abs_add_le _ _).trans (add_le_add h1 e3)
        _ = ω * (1 + Λb) * |x t - xh t| := by ring
        _ ≤ ω * (1 + Λb) * (K * ∑ j, ε j) :=
            mul_le_mul_of_nonneg_left (hxK t ht) (by positivity))
    hRsplit
  have h4 : A * (K * ∑ j, ε j) * ∑ i, ε i ≤ η / 3 * ∑ i, ε i :=
    mul_le_mul_of_nonneg_right hPη hsum
  have h5 : t1 * (ω * (1 + Λb) * (K * ∑ j, ε j)) ≤ η / 3 * ∑ i, ε i := by
    have e : t1 * (ω * (1 + Λb) * (K * ∑ j, ε j)) = ω * (1 + Λb) * K * t1 * ∑ i, ε i := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hωK hsum
  have e2 : ∑ i, ε i * (finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (lam (σ i)) -
      finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (lam (σ i))) = ∑ i, Δ i (σ i) * ε i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hmain, e2]
  have e3 : (∑ i, ∫ t in (0 : ℝ)..t1, k i t) + (∫ t in (0 : ℝ)..t1, R t) -
      ∑ i, Δ i (σ i) * ε i = ((∑ i, ∫ t in (0 : ℝ)..t1, k i t) - ∑ i, Δ i (σ i) * ε i) +
        ∫ t in (0 : ℝ)..t1, R t := by ring
  rw [e3]
  calc _ ≤ |(∑ i, ∫ t in (0 : ℝ)..t1, k i t) - ∑ i, Δ i (σ i) * ε i| +
        |∫ t in (0 : ℝ)..t1, R t| := abs_add_le _ _
    _ ≤ 2 * (η / 6) * ∑ i, ε i + (A * (K * ∑ j, ε j) * ∑ i, ε i +
        t1 * (ω * (1 + Λb) * (K * ∑ j, ε j))) := add_le_add hmainb hRint
    _ ≤ η * ∑ i, ε i := by linarith

end MultiNeedle

end Acemoglu.OptimalControl
