/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.ControlSensitivity
import AcemogluOptimalControl.MaximumPrinciple

/-! # The maximum condition by continuous needle variations: Theorem 7.3 proved

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.3 (Maximum Principle, MS p. 268),
in the corrected form `theorem_7_3_statement` (constant convex control set `Y`, optimal
uniformly interior continuous control, competitors with continuous controls).

The costate is that of Theorem 7.1 (`theorem_7_1`). The maximum condition
`H(t, x̂, v, λ) ≤ H(t, x̂, ŷ, λ)` for `v ∈ Y` is proved with *continuous* needles: on
`[s, s + ε]` the control `ŷ` is moved to `v` along the segment (which stays in `Y` by
convexity), with linear ramps of width `ε²` (`needleRamp`).
* `needleRamp` and its properties (`needleRamp_continuous`, `needleRamp_mem`,
  `needleRamp_eq_zero`, `needleRamp_eq_one`).
* `needle_integral_abs_le`, `needle_integral_ge`: integrals of functions supported in a needle.
* `needle_state`: the `L¹` sensitivity estimate. If `y` differs from `ŷ` only on an interval of
  length `ε`, with bounded values, the state exists on `[0, t₁]` and `‖x − x̂‖∞ ≤ K ε`.
* `needle_payoff`: `W(x, y) − W(x̂, ŷ) = ∫ [H(x̂, y) − H(x̂, ŷ)] + ∫ R` (integration by parts
  against the costate), where `R` is second order.
* `theorem_7_3_statement_holds`: Theorem 7.3 corrected.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section MaximumCondition

/-- The continuous needle profile on `[s, s + ε]`: `0` outside `(s, s + ε)`, `1` on
`[s + ε², s + ε − ε²]`, linear ramps of width `ε²` in between. -/
noncomputable def needleRamp (s ε t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - s) / ε ^ 2) ((s + ε - t) / ε ^ 2)))

/-- The needle profile is continuous in `t`. -/
theorem needleRamp_continuous (s ε : ℝ) : Continuous (needleRamp s ε) := by
  unfold needleRamp
  fun_prop

/-- The needle profile takes values in `[0, 1]`. -/
theorem needleRamp_mem (s ε t : ℝ) : needleRamp s ε t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The needle profile vanishes outside `(s, s + ε)`. -/
theorem needleRamp_eq_zero {s ε t : ℝ} (ht : t ∉ Ioo s (s + ε)) : needleRamp s ε t = 0 := by
  unfold needleRamp
  refine max_eq_left (min_le_of_right_le ?_)
  rcases not_and_or.1 ht with h | h
  · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h])
      (sq_nonneg ε))
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h])
      (sq_nonneg ε))

/-- The needle profile equals `1` on `[s + ε², s + ε − ε²]`. -/
theorem needleRamp_eq_one {s ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc (s + ε ^ 2) (s + ε - ε ^ 2)) :
    needleRamp s ε t = 1 := by
  unfold needleRamp
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [min_eq_left (le_min ((one_le_div hε2).2 (by linarith [ht.1]))
    ((one_le_div hε2).2 (by linarith [ht.2])))]
  exact max_eq_right zero_le_one

/-- A function continuous on `[0, t₁]` and vanishing outside the needle `(s, s + ε)`, bounded by
`M` on it, has `∫_a^b |k| ≤ M ε` on every `[a, b] ⊆ [0, t₁]`. -/
theorem needle_integral_abs_le {k : ℝ → ℝ} {t1 s ε M : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hse : s + ε ≤ t1) (hk : ContinuousOn k (Icc 0 t1))
    (hk0 : ∀ t ∈ Icc 0 t1, t ∉ Ioo s (s + ε) → k t = 0) (hkM : ∀ t ∈ Icc s (s + ε), |k t| ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t1) :
    ∫ t in a..b, |k t| ≤ M * ε := by
  have ht1 : 0 ≤ t1 := by linarith
  have hka : ContinuousOn (fun t => |k t|) (Icc 0 t1) := hk.abs
  have hI : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ t1 →
      IntervalIntegrable (fun t => |k t|) volume c d := fun hc hcd hd =>
    (hka.mono (Icc_subset_Icc hc hd)).intervalIntegrable_of_Icc hcd
  have h1 : ∫ t in a..b, |k t| ≤ ∫ t in (0 : ℝ)..t1, |k t| := by
    refine intervalIntegral.integral_mono_interval ha hab hb ?_ (hI le_rfl ht1 le_rfl)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t _ => abs_nonneg _
  have hz : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ t1 → (Icc c d ∩ Ioo s (s + ε) = ∅) →
      ∫ t in c..d, |k t| = 0 := by
    intro c d hc hcd hd hdisj
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hcd] at ht
    have : t ∉ Ioo s (s + ε) := fun h' => (Set.eq_empty_iff_forall_notMem.1 hdisj) t ⟨ht, h'⟩
    simp [hk0 t ⟨hc.trans ht.1, ht.2.trans hd⟩ this]
  have hsplit : ∫ t in (0 : ℝ)..t1, |k t| = (∫ t in (0 : ℝ)..s, |k t|) +
      (∫ t in s..(s + ε), |k t|) + ∫ t in (s + ε)..t1, |k t| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI le_rfl hs (by linarith))
      (hI hs (by linarith) hse), intervalIntegral.integral_add_adjacent_intervals
      (hI le_rfl (by linarith) hse) (hI (by linarith) hse le_rfl)]
  have h0 := hz le_rfl hs (by linarith) (by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false, iff_false]
    intro ⟨⟨_, h1⟩, h2, _⟩; linarith)
  have h3 := hz (by linarith) hse le_rfl (by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false, iff_false]
    intro ⟨⟨h1, _⟩, _, h2⟩; linarith)
  have h2 : ∫ t in s..(s + ε), |k t| ≤ ∫ t in s..(s + ε), M := by
    refine intervalIntegral.integral_mono_on (by linarith) (hI hs (by linarith) hse)
      intervalIntegrable_const fun t ht => hkM t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h2
  linarith

/-- Lower bound for the main needle term: if `k` is continuous on `[0, t₁]`, vanishes outside
`(s, s + ε)`, is `≥ c` on `[s + ε², s + ε − ε²]` and `≥ −C` on `[s, s + ε]` (with `2ε² ≤ ε`),
then `∫_0^{t₁} k ≥ c (ε − 2ε²) − 2 C ε²`. -/
theorem needle_integral_ge {k : ℝ → ℝ} {t1 s ε c C : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hε2 : 2 * ε ^ 2 ≤ ε) (hse : s + ε ≤ t1) (hk : ContinuousOn k (Icc 0 t1))
    (hk0 : ∀ t ∈ Icc 0 t1, t ∉ Ioo s (s + ε) → k t = 0)
    (hkc : ∀ t ∈ Icc (s + ε ^ 2) (s + ε - ε ^ 2), c ≤ k t)
    (hkC : ∀ t ∈ Icc s (s + ε), -C ≤ k t) :
    c * (ε - 2 * ε ^ 2) - 2 * C * ε ^ 2 ≤ ∫ t in (0 : ℝ)..t1, k t := by
  have hq : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hI : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t1 → IntervalIntegrable k volume a b :=
    fun ha hab hb => (hk.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  set p1 := s + ε ^ 2
  set p2 := s + ε - ε ^ 2
  have hp1 : s ≤ p1 := by simp only [p1]; linarith
  have hp12 : p1 ≤ p2 := by simp only [p1, p2]; linarith
  have hp2 : p2 ≤ s + ε := by simp only [p2]; linarith
  have hsplit : ∫ t in (0 : ℝ)..t1, k t = (∫ t in (0 : ℝ)..s, k t) + (∫ t in s..p1, k t) +
      (∫ t in p1..p2, k t) + (∫ t in p2..(s + ε), k t) + ∫ t in (s + ε)..t1, k t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI le_rfl hs (by linarith))
        (hI hs hp1 (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals (hI le_rfl (by linarith) (by linarith))
        (hI (by linarith) hp12 (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals (hI le_rfl (by linarith) (by linarith))
        (hI (by linarith) hp2 hse),
      intervalIntegral.integral_add_adjacent_intervals (hI le_rfl (by linarith) hse)
        (hI (by linarith) hse le_rfl)]
  have hz1 : ∫ t in (0 : ℝ)..s, k t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hs] at ht
    exact hk0 t ⟨ht.1, ht.2.trans (by linarith)⟩ fun h => by linarith [h.1, ht.2]
  have hz2 : ∫ t in (s + ε)..t1, k t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hse] at ht
    exact hk0 t ⟨by linarith [ht.1], ht.2⟩ fun h => by linarith [h.2, ht.1]
  have hr1 : ∫ t in s..p1, (-C) ≤ ∫ t in s..p1, k t :=
    intervalIntegral.integral_mono_on hp1 intervalIntegrable_const (hI hs hp1 (by linarith))
      fun t ht => hkC t ⟨ht.1, ht.2.trans (by linarith)⟩
  have hm : ∫ t in p1..p2, c ≤ ∫ t in p1..p2, k t :=
    intervalIntegral.integral_mono_on hp12 intervalIntegrable_const
      (hI (by linarith) hp12 (by linarith)) fun t ht => hkc t ht
  have hr2 : ∫ t in p2..(s + ε), (-C) ≤ ∫ t in p2..(s + ε), k t :=
    intervalIntegral.integral_mono_on hp2 intervalIntegrable_const (hI (by linarith) hp2 hse)
      fun t ht => hkC t ⟨by linarith [ht.1], ht.2⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hr1 hm hr2
  rw [hsplit, hz1, hz2]
  have e1 : p1 - s = ε ^ 2 := by simp only [p1]; ring
  have e2 : p2 - p1 = ε - 2 * ε ^ 2 := by simp only [p1, p2]; ring
  have e3 : s + ε - p2 = ε ^ 2 := by simp only [p2]; ring
  rw [e1] at hr1
  rw [e2] at hm
  rw [e3] at hr2
  nlinarith

/-- Lipschitz bound in the state from a bound on `G_x` in a tube around `(x̂, ŷ)` (mean value
theorem on the segment). -/
theorem needle_lip_x {G Gx : ℝ → ℝ → ℝ → ℝ}
    (hGx : ∀ t x y, HasDerivAt (fun x => G t x y) (Gx t x y) x) {S : Set ℝ} {xh yh : ℝ → ℝ}
    {B L : ℝ}
    (hL : ∀ t ∈ S, ∀ a b, |a - xh t| ≤ 1 → |b - yh t| ≤ B → |Gx t a b| ≤ L) :
    ∀ t ∈ S, ∀ a a' b, |a - xh t| ≤ 1 → |a' - xh t| ≤ 1 → |b - yh t| ≤ B →
      |G t a b - G t a' b| ≤ L * |a - a'| := by
  intro t ht a a' b ha ha' hb
  have hd : ∀ z ∈ uIcc a' a, HasDerivWithinAt (fun z => G t z b) (Gx t z b) (uIcc a' a) z :=
    fun z _ => (hGx t z b).hasDerivWithinAt
  have hbd : ∀ z ∈ uIcc a' a, ‖Gx t z b‖ ≤ L := fun z hz => by
    have hz' := uIcc_subset_Icc (show a' ∈ Icc (xh t - 1) (xh t + 1) from by
      rw [abs_le] at ha'; constructor <;> linarith [ha'.1, ha'.2])
      (show a ∈ Icc (xh t - 1) (xh t + 1) from by
      rw [abs_le] at ha; constructor <;> linarith [ha.1, ha.2]) hz
    rw [Real.norm_eq_abs]
    exact hL t ht z b (by rw [abs_le]; constructor <;> linarith [hz'.1, hz'.2]) hb
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_uIcc _ _)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- **`L¹` sensitivity of the state** (the estimate behind needle variations). Let `x̂` solve
`ẋ = g(t, x, ŷ)` on `[0, t₁]` with `ŷ` continuous, and fix a bound `B`. There are `K` and
`ε₀ > 0` such that for every continuous control `y` with `|y − ŷ| ≤ B` that differs from `ŷ`
only on an interval `(s, s + ε) ⊆ [0, t₁]` with `ε ≤ ε₀`, the state `x` driven by `y` from
`x̂(0)` exists on `[0, t₁]` and `|x − x̂| ≤ K ε` there. (Proof: Grönwall for
`x − x̂ − ∫_0^t [g(x̂, y) − g(x̂, ŷ)]`, whose forcing is `O(ε)` uniformly.) -/
theorem needle_state {g gx gy : ℝ → ℝ → ℝ → ℝ} (hg : variational_C1 g gx gy) {t1 x0 : ℝ}
    (ht1 : 0 ≤ t1) {xh yh : ℝ → ℝ} (hx0 : xh 0 = x0)
    (hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt xh (g t (xh t) (yh t)) (Icc 0 t1) t)
    (hyh : ContinuousOn yh (Icc 0 t1)) (B : ℝ) :
    ∃ K ε₀ : ℝ, 0 ≤ K ∧ 0 < ε₀ ∧ ∀ (s ε : ℝ) (y : ℝ → ℝ), 0 ≤ s → 0 ≤ ε → ε ≤ ε₀ →
      s + ε ≤ t1 → ContinuousOn y (Icc 0 t1) → (∀ t ∈ Icc 0 t1, |y t - yh t| ≤ B) →
      (∀ t ∈ Icc 0 t1, t ∉ Ioo s (s + ε) → y t = yh t) →
      ∃ x : ℝ → ℝ, x 0 = x0 ∧
        (∀ t ∈ Icc 0 t1, HasDerivWithinAt x (g t (x t) (y t)) (Icc 0 t1) t) ∧
        ∀ t ∈ Icc 0 t1, |x t - xh t| ≤ K * ε := by
  obtain ⟨hgx, -, hgc, hgxc, -⟩ := hg
  set S := Icc (0 : ℝ) t1 with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hxc : ContinuousOn xh S := fun t ht => (hxh t ht).continuousWithinAt
  obtain ⟨Lx, hLx0, hLx⟩ := variational_bound_near hgxc hS hxc hyh 1 B
  obtain ⟨Gb, hGb0, hGb⟩ := variational_bound_near hgc hS hxc hyh 1 B
  have hlip := needle_lip_x hgx hLx
  set Γ := gronwallBound 0 Lx 1 t1 with hΓdef
  have hΓt : ∀ t ∈ S, gronwallBound 0 Lx 1 t ≤ Γ := fun t ht =>
    gronwallBound_mono le_rfl zero_le_one hLx0 ht.2
  have hΓ : 0 ≤ Γ := by
    have := hΓt 0 ⟨le_rfl, ht1⟩
    rwa [gronwallBound_x0] at this
  set K := 2 * Gb + Lx * (2 * Gb) * Γ with hKdef
  have hK : 0 ≤ K := by positivity
  set ε₀ := 1 / (4 * (K + 1)) with hε₀def
  refine ⟨K, ε₀, hK, by positivity, fun s ε y hs hε hεε₀ hse hyc hyB hyeq => ?_⟩
  have hKε : K * ε ≤ 1 / 4 := by
    have : K * ε ≤ K * ε₀ := mul_le_mul_of_nonneg_left hεε₀ hK
    have h2 : K * ε₀ ≤ 1 / 4 := by
      rw [hε₀def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hyy : ∀ t ∈ S, |y t - yh t| ≤ B := hyB
  -- the forcing `k = g(x̂, y) − g(x̂, ŷ)` and its primitive
  set k : ℝ → ℝ := fun t => g t (xh t) (y t) - g t (xh t) (yh t) with hkdef
  have hkc : ContinuousOn k S :=
    (variational_continuousOn_comp hgc hxc hyc).sub (variational_continuousOn_comp hgc hxc hyh)
  have hk0 : ∀ t ∈ S, t ∉ Ioo s (s + ε) → k t = 0 := fun t ht hn => by
    simp [hkdef, hyeq t ht hn]
  have hkM : ∀ t ∈ Icc s (s + ε), |k t| ≤ 2 * Gb := by
    intro t ht
    have htS : t ∈ S := ⟨hs.trans ht.1, ht.2.trans hse⟩
    have h1 := hGb t htS (xh t) (y t) (by simp) (hyy t htS)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hyy t htS)
    have h2 := hGb t htS (xh t) (yh t) (by simp) (by simpa using hB0)
    calc |k t| ≤ |g t (xh t) (y t)| + |g t (xh t) (yh t)| := abs_sub _ _
      _ ≤ 2 * Gb := by linarith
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
  have hIb : ∀ t ∈ S, |I t| ≤ 2 * Gb * ε := by
    intro t ht
    have hcongr : I t = ∫ τ in (0 : ℝ)..t, k τ := intervalIntegral.integral_congr fun τ hτ => by
      rw [uIcc_of_le ht.1] at hτ
      simp only [hclt τ ⟨hτ.1, hτ.2.trans ht.2⟩]
    rw [hcongr]
    exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (needle_integral_abs_le hs hε hse hkc hk0 hkM le_rfl ht.1 ht.2)
  have hK2 : 2 * Gb ≤ K := by
    rw [hKdef]
    have := mul_nonneg (mul_nonneg hLx0 (mul_nonneg zero_le_two hGb0)) hΓ
    linarith
  have hIq : ∀ t ∈ S, |I t| ≤ 1 / 4 := fun t ht => (hIb t ht).trans (by
    have : 2 * Gb * ε ≤ K * ε := mul_le_mul_of_nonneg_right hK2 hε
    linarith)
  -- the remaining unknown `w = x − x̂ − I`
  have hgb : gronwallBound 0 Lx (Lx * (2 * Gb * ε)) t1 < 1 / 2 := by
    rw [variational_gronwallBound_linear, ← hΓdef]
    have : Lx * (2 * Gb * ε) * Γ ≤ K * ε := by
      rw [hKdef]
      nlinarith [mul_nonneg (mul_nonneg hLx0 hGb0) hΓ]
    linarith
  obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := ℝ)
    (H := fun t w => g t (xh t + I t + w) (y t) - g t (xh t) (y t)) (ρ := 1 / 2) (K := Lx)
    (β := Lx * (2 * Gb * ε)) ht1 (by norm_num) hLx0 (by positivity)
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
      refine (hlip t ht _ _ _ ha ha' (hyy t ht)).trans (le_of_eq ?_)
      congr 2
      ring)
    (fun t ht => by
      rw [Real.norm_eq_abs, add_zero]
      have h1 := hIq t ht
      refine (hlip t ht _ _ _ (by rw [add_sub_cancel_left]; linarith) (by simp)
        (hyy t ht)).trans ?_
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
    have h2 : gronwallBound 0 Lx (Lx * (2 * Gb * ε)) t ≤ Lx * (2 * Gb) * Γ * ε := by
      rw [variational_gronwallBound_linear]
      have := hΓt t ht
      have h3 : 0 ≤ Lx * (2 * Gb * ε) := by positivity
      calc Lx * (2 * Gb * ε) * gronwallBound 0 Lx 1 t ≤ Lx * (2 * Gb * ε) * Γ :=
            mul_le_mul_of_nonneg_left this h3
        _ = Lx * (2 * Gb) * Γ * ε := by ring
    have h4 := hIb t ht
    calc |xh t + I t + w t - xh t| = |I t + w t| := by ring_nf
      _ ≤ |I t| + |w t| := abs_add_le _ _
      _ ≤ K * ε := by rw [hKdef]; nlinarith

/-- The payoff change along the costate (integration by parts, (7.7)): for two admissible pairs
from `x₀` with continuous controls and a `C¹` costate with `λ(t₁) = 0` and
`λ̇ = −(f_x + λ g_x)` along `(x̂, ŷ)`,
`W(x, y) − W(x̂, ŷ) = ∫ [H(x̂, y) − H(x̂, ŷ)] + ∫ R` with the second-order remainder
`R = [f(x, y) − f(x̂, y) − f_x (x − x̂)] + λ [g(x, y) − g(x̂, y) − g_x (x − x̂)]`. -/
theorem needle_payoff {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh x y : ℝ → ℝ} (hh : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyh : ContinuousOn yh (Icc 0 t1)) (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1)) {lam lam' : ℝ → ℝ} (hlam : ∀ t, HasDerivAt lam (lam' t) t)
    (hlam' : Continuous lam') (hT : lam t1 = 0)
    (h710 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) :
    finiteHorizon_W f t1 x y - finiteHorizon_W f t1 xh yh =
      (∫ t in (0 : ℝ)..t1, (finiteHorizon_H f g t (xh t) (y t) (lam t) -
        finiteHorizon_H f g t (xh t) (yh t) (lam t))) +
      ∫ t in (0 : ℝ)..t1, ((f t (x t) (y t) - f t (xh t) (y t) -
        fx t (xh t) (yh t) * (x t - xh t)) +
        lam t * (g t (x t) (y t) - g t (xh t) (y t) - gx t (xh t) (yh t) * (x t - xh t))) := by
  obtain ⟨-, -, hfc, hfxc, -⟩ := hf
  obtain ⟨-, -, hgc, hgxc, -⟩ := hg
  have h1 := equation_7_7 hfc hgc ht1 hxy hy hlam hlam'
  have h2 := equation_7_7 hfc hgc ht1 hh hyh hlam hlam'
  have hxc : ContinuousOn x (Icc 0 t1) := fun t ht => (hxy.2.1 t ht).continuousWithinAt
  have hxhc : ContinuousOn xh (Icc 0 t1) := fun t ht => (hh.2.1 t ht).continuousWithinAt
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hlam t).continuousAt
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 t1) → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1
  have hF := variational_continuousOn_comp hfc hxc hy
  have hG := variational_continuousOn_comp hgc hxc hy
  have hF0 := variational_continuousOn_comp hfc hxhc hyh
  have hG0 := variational_continuousOn_comp hgc hxhc hyh
  have hF1 := variational_continuousOn_comp hfc hxhc hy
  have hG1 := variational_continuousOn_comp hgc hxhc hy
  have hFx := variational_continuousOn_comp hfxc hxhc hyh
  have hGx := variational_continuousOn_comp hgxc hxhc hyh
  have hl := hlc.continuousOn (s := Icc 0 t1)
  have hl' := hlam'.continuousOn (s := Icc 0 t1)
  have hadd := (intervalIntegral.integral_add (hI ((hF1.add (hl.mul hG1)).sub
      (hF0.add (hl.mul hG0))))
    (hI (((hF.sub hF1).sub (hFx.mul (hxc.sub hxhc))).add
      (hl.mul ((hG.sub hG1).sub (hGx.mul (hxc.sub hxhc))))))).symm
  have hsub : (∫ t in (0 : ℝ)..t1, (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t)) -
      (∫ t in (0 : ℝ)..t1, (f t (xh t) (yh t) + lam t * g t (xh t) (yh t) + lam' t * xh t)) =
      ∫ t in (0 : ℝ)..t1, ((f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t) -
        (f t (xh t) (yh t) + lam t * g t (xh t) (yh t) + lam' t * xh t)) :=
    (intervalIntegral.integral_sub (hI ((hF.add (hl.mul hG)).add (hl'.mul hxc)))
      (hI ((hF0.add (hl.mul hG0)).add (hl'.mul hxhc)))).symm
  have hcongr : ∫ t in (0 : ℝ)..t1, ((f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t) -
        (f t (xh t) (yh t) + lam t * g t (xh t) (yh t) + lam' t * xh t)) =
      ∫ t in (0 : ℝ)..t1, ((finiteHorizon_H f g t (xh t) (y t) (lam t) -
        finiteHorizon_H f g t (xh t) (yh t) (lam t)) +
        ((f t (x t) (y t) - f t (xh t) (y t) - fx t (xh t) (yh t) * (x t - xh t)) +
        lam t * (g t (x t) (y t) - g t (xh t) (y t) - gx t (xh t) (yh t) * (x t - xh t)))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ht1] at ht
    simp only [finiteHorizon_H, h710 t ht]
    ring
  simp only [finiteHorizon_H] at hadd hcongr ⊢
  rw [hT] at h1 h2
  linear_combination h1 - h2 + hsub + hcongr - hadd

/-- **Theorem 7.3 corrected** (Acemoglu, Maximum Principle, MS p. 268): for a constant convex
control set `Y` and an optimal, uniformly interior, continuous control of the free-endpoint
problem, the costate of Theorem 7.1 satisfies (7.13), (7.14), `λ(t₁) = 0` and the maximum
condition `H(t, x̂, v, λ) ≤ H(t, x̂, ŷ, λ)` for all `t ∈ [0, t₁]` and `v ∈ Y`. Proof: if
`H(s₀, x̂, v, λ) > H(s₀, x̂, ŷ, λ)`, the continuous needle `ŷ + needleRamp s ε (v − ŷ)` on an
interval `[s, s + ε]` near `s₀` raises the payoff by at least `c ε / 2 − O(ε²)`
(`needle_state`, `needle_payoff`, `needle_integral_ge`), contradicting optimality. -/
theorem theorem_7_3_statement_holds : theorem_7_3_statement := by
  intro f g fx fy gx gy Yc x0 t1 xh yh hf hg ht1 hconv had hyc hint hopt
  obtain ⟨lam, lam', hlc', hld, h79, h710, hT0⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  refine ⟨lam, lam', hlc', hld, h79, h710, hT0, fun s0 hs0 v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  set S := Icc (0 : ℝ) t1 with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hT : 0 ≤ t1 := ht1.le
  have had' := had
  obtain ⟨hx0, hxd, hyY⟩ := had'
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hld t).continuousAt
  have hf' := hf
  have hg' := hg
  obtain ⟨hfx, -, hfc, hfxc, -⟩ := hf'
  obtain ⟨hgx, -, hgc, hgxc, -⟩ := hg'
  -- the gain `Δ(t) = H(t, x̂, v, λ) − H(t, x̂, ŷ, λ)`, positive near `s₀`
  set Δ : ℝ → ℝ := fun t => finiteHorizon_H f g t (xh t) v (lam t) -
    finiteHorizon_H f g t (xh t) (yh t) (lam t) with hΔdef
  have hΔc : ContinuousOn Δ S :=
    ((variational_continuousOn_comp hfc hxc continuousOn_const).add
      (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc continuousOn_const))).sub
    ((variational_continuousOn_comp hfc hxc hyc).add
      (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc)))
  set c := Δ s0 / 2 with hcdef
  have hc : 0 < c := by
    have : 0 < Δ s0 := by simp only [hΔdef]; linarith
    positivity
  obtain ⟨δc, hδc, hδcΔ⟩ := Metric.continuousWithinAt_iff.1 (hΔc s0 hs0) c hc
  obtain ⟨s, η, hs, hη, hsη, hΔs⟩ : ∃ s η : ℝ, 0 ≤ s ∧ 0 < η ∧ s + η ≤ t1 ∧
      ∀ t ∈ Icc s (s + η), c ≤ Δ t := by
    set η := min (δc / 2) (t1 / 2) with hηdef
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ δc / 2 := min_le_left _ _
    have hη2 : η ≤ t1 / 2 := min_le_right _ _
    have hnear : ∀ t ∈ S, |t - s0| ≤ η → c ≤ Δ t := by
      intro t ht htd
      have h := hδcΔ ht (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.1]
    by_cases hcase : s0 + η ≤ t1
    · refine ⟨s0, η, hs0.1, hη, hcase, fun t ht => hnear t ⟨by linarith [hs0.1, ht.1],
        by linarith [ht.2]⟩ (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])⟩
    · push Not at hcase
      refine ⟨s0 - η, η, by linarith, hη, by linarith [hs0.2], fun t ht => hnear t
        ⟨by linarith [ht.1], by linarith [ht.2, hs0.2]⟩
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])⟩
  -- bounds
  obtain ⟨Yb0, hYb0⟩ := hS.exists_bound_of_continuousOn hyc
  set B := |v| + max Yb0 0 with hBdef
  have hB : 0 ≤ B := by positivity
  have hvB : ∀ t ∈ S, |v - yh t| ≤ B := fun t ht => by
    have h1 := (hYb0 t ht).trans (le_max_left Yb0 0)
    rw [Real.norm_eq_abs] at h1
    calc |v - yh t| ≤ |v| + |yh t| := abs_sub _ _
      _ ≤ B := by rw [hBdef]; linarith
  obtain ⟨Λb0, hΛb0⟩ := hS.exists_bound_of_continuousOn hlc.continuousOn
  set Λb := max Λb0 0 with hΛbdef
  have hΛb : 0 ≤ Λb := le_max_right _ _
  have hlb : ∀ t ∈ S, |lam t| ≤ Λb := fun t ht => by
    have := hΛb0 t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨K, ε₀, hK, hε₀, hstate⟩ := needle_state hg hT hx0 hxd hyc B
  obtain ⟨Fb, hFb0, hFb⟩ := variational_bound_near hfc hS hxc hyc 1 B
  obtain ⟨Gb, hGb0, hGb⟩ := variational_bound_near hgc hS hxc hyc 1 B
  obtain ⟨Lf, hLf0, hLf⟩ := variational_bound_near hfxc hS hxc hyc 1 B
  obtain ⟨Lg, hLg0, hLg⟩ := variational_bound_near hgxc hS hxc hyc 1 B
  have hlipf := needle_lip_x hfx hLf
  have hlipg := needle_lip_x hgx hLg
  set C := 2 * (Fb + Λb * Gb) with hCdef
  have hC : 0 ≤ C := by positivity
  set A := 2 * (Lf + Λb * Lg) with hAdef
  have hA : 0 ≤ A := by positivity
  set ω := c / (2 * ((1 + Λb) * K * t1 + 1)) with hωdef
  have hω : 0 < ω := by positivity
  have hωK : ω * (1 + Λb) * K * t1 ≤ c / 2 := by
    have h1 : ω * (2 * ((1 + Λb) * K * t1 + 1)) = c := div_mul_cancel₀ c (by positivity)
    linarith
  obtain ⟨δf, hδf, hlinf⟩ := variational_linearise hf hS hxc hyc hω
  obtain ⟨δg, hδg, hling⟩ := variational_linearise hg hS hxc hyc hω
  set ε := min (min (min η ε₀) (min (1 / 2) (1 / (K + 1))))
    (min (c / (2 * (2 * c + 2 * C + A * K) + 1)) (min δf δg / (K + 1))) with hεdef
  have hε : 0 < ε := lt_min (lt_min (lt_min hη hε₀) (lt_min (by norm_num) (by positivity)))
    (lt_min (by positivity) (div_pos (lt_min hδf hδg) (by positivity)))
  have hε1 : ε ≤ min (min η ε₀) (min (1 / 2) (1 / (K + 1))) := min_le_left _ _
  have hε2' : ε ≤ min (c / (2 * (2 * c + 2 * C + A * K) + 1)) (min δf δg / (K + 1)) :=
    min_le_right _ _
  have hεη : ε ≤ η := hε1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₀ : ε ≤ ε₀ := hε1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε12 : ε ≤ 1 / 2 := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεK : K * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (K + 1) := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hεδ : K * ε ≤ min δf δg := by
    have h1 : ε ≤ min δf δg / (K + 1) := hε2'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hεc : (2 * c + 2 * C + A * K) * ε < c / 2 := by
    have h1 : ε ≤ c / (2 * (2 * c + 2 * C + A * K) + 1) := hε2'.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  clear_value ε ω C A B Λb c Δ
  have hse : s + ε ≤ t1 := by linarith
  have hε2 : 2 * ε ^ 2 ≤ ε := by
    have h := mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)
    linarith [show 2 * ε ^ 2 = ε - ε * (1 - 2 * ε) by ring]
  -- the needle control
  set y : ℝ → ℝ := fun t => yh t + needleRamp s ε t * (v - yh t) with hydef
  have hyc' : ContinuousOn y S :=
    hyc.add ((needleRamp_continuous s ε).continuousOn.mul (continuousOn_const.sub hyc))
  have hyB : ∀ t ∈ S, |y t - yh t| ≤ B := fun t ht => by
    obtain ⟨h0, h1⟩ := needleRamp_mem s ε t
    rw [hydef]
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hvB t ht)
  have hyeq : ∀ t ∈ S, t ∉ Ioo s (s + ε) → y t = yh t := fun t _ hn => by
    simp [hydef, needleRamp_eq_zero hn]
  have hyY' : ∀ t ∈ S, y t ∈ Yc := fun t ht => by
    obtain ⟨h0, h1⟩ := needleRamp_mem s ε t
    have := hconv (hyY t ht) hv (by linarith : 0 ≤ 1 - needleRamp s ε t) h0 (by ring)
    convert this using 1
    simp only [hydef, smul_eq_mul]
    ring
  clear_value y
  obtain ⟨x, hx0', hxd', hxK⟩ := hstate s ε y hs hε.le hεε₀ hse hyc' hyB hyeq
  have hadm : finiteHorizon_Admissible g (fun _ => Yc) x0 t1 x y := ⟨hx0', hxd', hyY'⟩
  have hle := hopt x y hadm hyc'
  rw [← sub_nonpos, needle_payoff hf hg hT had hyc hadm hyc' hld hlc' hT0 h710] at hle
  -- the main term
  have hk1 : c * (ε - 2 * ε ^ 2) - 2 * C * ε ^ 2 ≤ ∫ t in (0 : ℝ)..t1,
      (finiteHorizon_H f g t (xh t) (y t) (lam t) -
        finiteHorizon_H f g t (xh t) (yh t) (lam t)) := by
    refine needle_integral_ge hs hε.le hε2 hse ?_ (fun t ht hn => by rw [hyeq t ht hn]; ring)
      (fun t ht => ?_) (fun t ht => ?_)
    · exact ((variational_continuousOn_comp hfc hxc hyc').add
        (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc'))).sub
        ((variational_continuousOn_comp hfc hxc hyc).add
        (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc)))
    · have hr := needleRamp_eq_one hε ht
      have htη : t ∈ Icc s (s + η) := ⟨by linarith [ht.1, sq_nonneg ε],
        by linarith [ht.2, sq_nonneg ε]⟩
      have := hΔs t htη
      simp only [hΔdef] at this
      simp only [hydef, hr, one_mul, add_sub_cancel]
      exact this
    · have htS : t ∈ S := ⟨hs.trans ht.1, ht.2.trans hse⟩
      have hb1 := hFb t htS (xh t) (y t) (by simp) (hyB t htS)
      have hb2 := hFb t htS (xh t) (yh t) (by simp) (by simpa using hB)
      have hb3 := hGb t htS (xh t) (y t) (by simp) (hyB t htS)
      have hb4 := hGb t htS (xh t) (yh t) (by simp) (by simpa using hB)
      have hl := hlb t htS
      have e1 : |lam t * g t (xh t) (y t)| ≤ Λb * Gb := by
        rw [abs_mul]; exact mul_le_mul hl hb3 (abs_nonneg _) hΛb
      have e2 : |lam t * g t (xh t) (yh t)| ≤ Λb * Gb := by
        rw [abs_mul]; exact mul_le_mul hl hb4 (abs_nonneg _) hΛb
      have e3 := neg_abs_le (f t (xh t) (y t))
      have e4 := le_abs_self (f t (xh t) (yh t))
      have e5 := neg_abs_le (lam t * g t (xh t) (y t))
      have e6 := le_abs_self (lam t * g t (xh t) (yh t))
      simp only [finiteHorizon_H]
      rw [hCdef]
      linarith
  -- the remainder
  set R : ℝ → ℝ := fun t => (f t (x t) (y t) - f t (xh t) (y t) -
      fx t (xh t) (yh t) * (x t - xh t)) +
    lam t * (g t (x t) (y t) - g t (xh t) (y t) - gx t (xh t) (yh t) * (x t - xh t)) with hRdef
  have hxc' : ContinuousOn x S := fun t ht => (hxd' t ht).continuousWithinAt
  have hRc : ContinuousOn R S :=
    (((variational_continuousOn_comp hfc hxc' hyc').sub (variational_continuousOn_comp hfc hxc
      hyc')).sub ((variational_continuousOn_comp hfxc hxc hyc).mul (hxc'.sub hxc))).add
    (hlc.continuousOn.mul (((variational_continuousOn_comp hgc hxc' hyc').sub
      (variational_continuousOn_comp hgc hxc hyc')).sub
      ((variational_continuousOn_comp hgxc hxc hyc).mul (hxc'.sub hxc))))
  have hRA : ∀ t ∈ S, |R t| ≤ A * (K * ε) := by
    intro t ht
    have hd := hxK t ht
    have hd1 : |x t - xh t| ≤ 1 := hd.trans hεK
    have h1 := hlipf t ht (x t) (xh t) (y t) hd1 (by simp) (hyB t ht)
    have h2 := hlipg t ht (x t) (xh t) (y t) hd1 (by simp) (hyB t ht)
    have h3 := hLf t ht (xh t) (yh t) (by simp) (by simpa using hB)
    have h4 := hLg t ht (xh t) (yh t) (by simp) (by simpa using hB)
    have hl := hlb t ht
    have e1 : |f t (x t) (y t) - f t (xh t) (y t) - fx t (xh t) (yh t) * (x t - xh t)| ≤
        2 * Lf * |x t - xh t| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (x t - xh t))]
    have e2 : |g t (x t) (y t) - g t (xh t) (y t) - gx t (xh t) (yh t) * (x t - xh t)| ≤
        2 * Lg * |x t - xh t| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg (x t - xh t))]
    have e3 : |lam t * (g t (x t) (y t) - g t (xh t) (y t) - gx t (xh t) (yh t) *
        (x t - xh t))| ≤ Λb * (2 * Lg * |x t - xh t|) := by
      rw [abs_mul]; exact mul_le_mul hl e2 (abs_nonneg _) hΛb
    calc |R t| ≤ 2 * Lf * |x t - xh t| + Λb * (2 * Lg * |x t - xh t|) :=
          (abs_add_le _ _).trans (add_le_add e1 e3)
      _ = A * |x t - xh t| := by rw [hAdef]; ring
      _ ≤ A * (K * ε) := mul_le_mul_of_nonneg_left hd hA
  set ω' := ω * (1 + Λb) * (K * ε) with hω'def
  have hω' : 0 ≤ ω' := by positivity
  have hRoff : ∀ t ∈ S, t ∉ Ioo s (s + ε) → |R t| ≤ ω' := by
    intro t ht hn
    have hd := hxK t ht
    have hy0 := hyeq t ht hn
    have hdf : |x t - xh t| ≤ δf := hd.trans (hεδ.trans (min_le_left _ _))
    have hdg : |x t - xh t| ≤ δg := hd.trans (hεδ.trans (min_le_right _ _))
    have h1 := hlinf t ht (x t) (yh t) hdf (by simp [hδf.le])
    have h2 := hling t ht (x t) (yh t) hdg (by simp [hδg.le])
    simp only [sub_self, mul_zero, sub_zero, abs_zero, add_zero] at h1 h2
    have hl := hlb t ht
    have e3 : |lam t * (g t (x t) (yh t) - g t (xh t) (yh t) - gx t (xh t) (yh t) *
        (x t - xh t))| ≤ Λb * (ω * |x t - xh t|) := by
      rw [abs_mul]; exact mul_le_mul hl h2 (abs_nonneg _) hΛb
    simp only [hRdef, hy0]
    calc _ ≤ ω * |x t - xh t| + Λb * (ω * |x t - xh t|) := (abs_add_le _ _).trans
          (add_le_add h1 e3)
      _ = ω * (1 + Λb) * |x t - xh t| := by ring
      _ ≤ ω' := mul_le_mul_of_nonneg_left hd (by positivity)
  set k₂ : ℝ → ℝ := fun t => max 0 (|R t| - ω') with hk₂def
  have hk₂c : ContinuousOn k₂ S :=
    ContinuousOn.sup continuousOn_const (hRc.abs.sub continuousOn_const)
  have hk₂int : ∫ t in (0 : ℝ)..t1, |k₂ t| ≤ A * (K * ε) * ε :=
    needle_integral_abs_le hs hε.le hse hk₂c
      (fun t ht hn => by simp only [hk₂def]; exact max_eq_left (by linarith [hRoff t ht hn]))
      (fun t ht => by
        have htS : t ∈ S := ⟨hs.trans ht.1, ht.2.trans hse⟩
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by positivity) (by linarith [hRA t htS]))
      le_rfl hT le_rfl
  have hRint : -(ω' * t1 + A * (K * ε) * ε) ≤ ∫ t in (0 : ℝ)..t1, R t := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := R) (μ := volume) hT
    have h2 : ∫ t in (0 : ℝ)..t1, |R t| ≤ ∫ t in (0 : ℝ)..t1, (ω' + |k₂ t|) :=
      intervalIntegral.integral_mono_on hT (hRc.abs.intervalIntegrable_of_Icc hT)
        ((continuousOn_const.add hk₂c.abs).intervalIntegrable_of_Icc hT) fun t _ => by
          have := le_max_right 0 (|R t| - ω')
          have h0 := le_abs_self (max 0 (|R t| - ω'))
          simp only [hk₂def]
          linarith
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hk₂c.abs.intervalIntegrable_of_Icc hT), intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at h2
    have h3 := neg_abs_le (∫ t in (0 : ℝ)..t1, R t)
    linarith
  -- the contradiction: the payoff rises by at least `c ε / 2 − O(ε²) > 0`
  have hωt : ω' * t1 ≤ c / 2 * ε := by
    have : ω' * t1 = ω * (1 + Λb) * K * t1 * ε := by rw [hω'def]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hωK hε.le
  have hfin : 0 < c * (ε - 2 * ε ^ 2) - 2 * C * ε ^ 2 - (ω' * t1 + A * (K * ε) * ε) := by
    have h5 := mul_lt_mul_of_pos_right hεc hε
    have e : c * (ε - 2 * ε ^ 2) - 2 * C * ε ^ 2 - A * (K * ε) * ε =
        c * ε - (2 * c + 2 * C + A * K) * ε * ε := by ring
    linarith
  linarith

end MaximumCondition

end Acemoglu.OptimalControl
