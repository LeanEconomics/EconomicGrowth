/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.ExistenceUniqueness
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Compactness tools for ODEs (Arzelà–Ascoli and passing to the limit)

Shared machinery for Peano's theorem (Acemoglu, Theorem B.12) and Kamke's continuous dependence
theorem (Theorem B.13 with uniqueness), Appendix B, MS p. 1174. Everything is stated for a state
space `E` that is a real normed space, on a compact time interval `[c, d]`.

* `odeCompact_exists_tendstoUniformlyOn`: Arzelà–Ascoli for sequences: uniformly Lipschitz curves
  with values in a compact set have a uniformly convergent subsequence (from Mathlib's
  `BoundedContinuousFunction.arzela_ascoli`); the limit keeps the bound and the values.
* `odeCompact_tendsto_integral`: if `uₙ → v` uniformly on `[c, d]` inside a compact `K` where `g`
  is continuous, and `sₙ → s`, then `∫_{t₀}^{sₙ} g(uₙ(r), r) dr → ∫_{t₀}^{s} g(v(r), r) dr`.
* `odeCompact_isIVPSolutionOn`: a continuous solution of the integral equation
  `v(t) = x₀ + ∫_{t₀}^t g(v(r), r) dr` solves the initial value problem (FTC).
* `odeCompact_norm_sub_integral_le`: an approximate solution (derivative within `η` of
  `g(u(t), t)`) satisfies the integral equation up to `η |t − t₀|` (mean value inequality).
* `odeCompact_norm_sub_le_of_deriv`: a derivative bound gives a Lipschitz bound, and
  `odeCompact_continuousOn_of_le`: a Lipschitz bound gives continuity.
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

section ODECompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mean value inequality in the form used below: a derivative bounded by `C` on a convex set
of times gives `‖u(t) − u(r)‖ ≤ C |t − r|`. -/
theorem odeCompact_norm_sub_le_of_deriv {u v : ℝ → E} {s : Set ℝ} {C : ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivWithinAt u (v t) s t) (hC : ∀ t ∈ s, ‖v t‖ ≤ C) :
    ∀ t ∈ s, ∀ r ∈ s, ‖u t - u r‖ ≤ C * |t - r| := fun t ht r hr => by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hC hs hr ht

omit [NormedSpace ℝ E] in
/-- A bound `‖u(t) − u(r)‖ ≤ L |t − r|` on a set of times (with `L ≥ 0`) gives continuity. -/
theorem odeCompact_continuousOn_of_le {u : ℝ → E} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ s, ∀ r ∈ s, ‖u t - u r‖ ≤ L * |t - r|) : ContinuousOn u s :=
  (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun t ht r hr => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact h t ht r hr).continuousOn

omit [NormedSpace ℝ E] in
/-- Arzelà–Ascoli for sequences of curves on `[c, d]`: if every `uₙ` satisfies
`‖uₙ(t) − uₙ(s)‖ ≤ L |t − s|` and takes values in a compact set `K`, a subsequence converges
uniformly on `[c, d]` to a curve with the same bound and values in `K`. -/
theorem odeCompact_exists_tendstoUniformlyOn {u : ℕ → ℝ → E} {c d L : ℝ} {K : Set E}
    (hK : IsCompact K) (hL : 0 ≤ L)
    (hlip : ∀ n, ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ‖u n t - u n s‖ ≤ L * |t - s|)
    (hmem : ∀ n, ∀ t ∈ Icc c d, u n t ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ → E, (∀ t ∈ Icc c d, v t ∈ K) ∧
      (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ‖v t - v s‖ ≤ L * |t - s|) ∧
      TendstoUniformlyOn (fun n => u (φ n)) v atTop (Icc c d) := by
  have hdist : ∀ n, ∀ t s : Icc c d, dist (u n t) (u n s) ≤ L * dist t s := by
    intro n t s
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    exact hlip n t t.2 s s.2
  have hcont : ∀ n, Continuous (fun t : Icc c d => u n t) := fun n =>
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun t s =>
      (hdist n t s).trans_eq (by rw [Real.coe_toNNReal _ hL])).continuous
  set F : ℕ → (Icc c d →ᵇ E) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => u n (t : ℝ), hcont n⟩ with hFdef
  have hFapp : ∀ n t, F n t = u n t := fun _ _ => rfl
  have hin : ∀ (f : Icc c d →ᵇ E) (t : Icc c d), f ∈ range F → f t ∈ K := by
    rintro f t ⟨n, rfl⟩
    exact hmem n t t.2
  have hequi : Equicontinuous ((↑) : range F → Icc c d → E) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => L * r) ?_ _ ?_
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L
    · rintro t s ⟨f, n, rfl⟩
      exact hdist n t s
  have hcpt := BoundedContinuousFunction.arzela_ascoli K hK (range F) hin hequi
  obtain ⟨f, -, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (x := F) fun n => subset_closure (mem_range_self n)
  set v : ℝ → E := fun t => if h : t ∈ Icc c d then f ⟨t, h⟩ else 0 with hvdef
  have hunif : TendstoUniformlyOn (fun n => u (φ n)) v atTop (Icc c d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn t ht
    have h1 : v t = f ⟨t, ht⟩ := by simp only [hvdef, ht, ↓reduceDIte]
    rw [h1, ← hFapp (φ n) ⟨t, ht⟩, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hn
  refine ⟨φ, hφ, v, fun t ht => ?_, fun t ht s hs => ?_, hunif⟩
  · exact hK.isClosed.mem_of_tendsto (hunif.tendsto_at ht)
      (Eventually.of_forall fun n => hmem (φ n) t ht)
  · exact le_of_tendsto ((hunif.tendsto_at ht).sub (hunif.tendsto_at hs)).norm
      (Eventually.of_forall fun n => hlip (φ n) t ht s hs)

/-- Passing to the limit in the integral: if `uₙ → v` uniformly on `[c, d]`, with values in a
compact `K` on which `g` is continuous (jointly in `(x, t)`), and `sₙ → s'` in `[c, d]`, then
`∫_{t₀}^{sₙ} g(uₙ(r), r) dr → ∫_{t₀}^{s'} g(v(r), r) dr`. -/
theorem odeCompact_tendsto_integral [CompleteSpace E] {g : E → ℝ → E} {K : Set E}
    {c d t₀ : ℝ} (hK : IsCompact K)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc c d)) (ht₀ : t₀ ∈ Icc c d)
    {u : ℕ → ℝ → E} {v : ℝ → E} (hu : ∀ n, ContinuousOn (u n) (Icc c d))
    (hv : ContinuousOn v (Icc c d))
    (humem : ∀ n, ∀ t ∈ Icc c d, u n t ∈ K) (hvmem : ∀ t ∈ Icc c d, v t ∈ K)
    (hconv : TendstoUniformlyOn u v atTop (Icc c d)) {s : ℕ → ℝ} {s' : ℝ}
    (hs : ∀ n, s n ∈ Icc c d) (hs' : Tendsto s atTop (𝓝 s')) :
    Tendsto (fun n => ∫ r in t₀..s n, g (u n r) r) atTop (𝓝 (∫ r in t₀..s', g (v r) r)) := by
  have hs'mem : s' ∈ Icc c d :=
    isClosed_Icc.mem_of_tendsto hs' (Eventually.of_forall hs)
  have hcpt : IsCompact (K ×ˢ Icc c d) := hK.prod isCompact_Icc
  obtain ⟨M0, hM0⟩ := hcpt.exists_bound_of_continuousOn hg
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hcu : ∀ n, ContinuousOn (fun r => g (u n r) r) (Icc c d) := fun n =>
    hg.comp ((hu n).prodMk continuousOn_id) fun r hr => ⟨humem n r hr, hr⟩
  have hcv : ContinuousOn (fun r => g (v r) r) (Icc c d) :=
    hg.comp (hv.prodMk continuousOn_id) fun r hr => ⟨hvmem r hr, hr⟩
  have hint : ∀ {f : ℝ → E} {p q : ℝ}, ContinuousOn f (Icc c d) → p ∈ Icc c d → q ∈ Icc c d →
      IntervalIntegrable f MeasureTheory.volume p q := fun hf hp hq =>
    (hf.mono (uIcc_subset_Icc hp hq)).intervalIntegrable
  have huc := hcpt.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (d - c + 1)) with hηdef
  have hcd : c ≤ d := ht₀.1.trans ht₀.2
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  have hev1 := Metric.tendstoUniformlyOn_iff.1 hconv δ hδ
  have hev2 := Metric.tendsto_nhds.1 hs' (ε / (2 * (M + 1))) (by positivity)
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hsplit : (∫ r in t₀..s n, g (u n r) r) - ∫ r in t₀..s', g (v r) r =
      (∫ r in t₀..s n, (g (u n r) r - g (v r) r)) + ∫ r in s'..s n, g (v r) r := by
    rw [intervalIntegral.integral_sub (hint (hcu n) ht₀ (hs n)) (hint hcv ht₀ (hs n)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint hcv ht₀ hs'mem)
        (hint hcv hs'mem (hs n))]
    abel
  have hb1 : ‖∫ r in t₀..s n, (g (u n r) r - g (v r) r)‖ ≤ η * |s n - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr' : r ∈ Icc c d := uIcc_subset_Icc ht₀ (hs n) (uIoc_subset_uIcc hr)
    have hd : dist ((u n r, r) : E × ℝ) (v r, r) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact hn1 r hr'
    have := hδuc _ ⟨humem n r hr', hr'⟩ _ ⟨hvmem r hr', hr'⟩ hd
    rw [dist_eq_norm] at this
    exact this.le
  have hb2 : ‖∫ r in s'..s n, g (v r) r‖ ≤ M * |s n - s'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr' : r ∈ Icc c d := uIcc_subset_Icc hs'mem (hs n) (uIoc_subset_uIcc hr)
    exact (hM0 (v r, r) ⟨hvmem r hr', hr'⟩).trans (le_max_left _ _)
  have hst : |s n - t₀| ≤ d - c := abs_sub_le_iff.2
    ⟨by linarith [(hs n).2, ht₀.1], by linarith [(hs n).1, ht₀.2]⟩
  have hss : |s n - s'| < ε / (2 * (M + 1)) := by rwa [← Real.dist_eq]
  rw [dist_eq_norm, hsplit]
  have h3 : η * |s n - t₀| ≤ η * (d - c + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  have h4 : η * (d - c + 1) = ε / 2 := by
    have : d - c + 1 ≠ 0 := by linarith
    rw [hηdef]
    field_simp
  have h5 : M * |s n - s'| ≤ (M + 1) * |s n - s'| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h6 : (M + 1) * |s n - s'| < (M + 1) * (ε / (2 * (M + 1))) :=
    mul_lt_mul_of_pos_left hss (by linarith)
  have h7 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
    field_simp
  calc ‖(∫ r in t₀..s n, (g (u n r) r - g (v r) r)) + ∫ r in s'..s n, g (v r) r‖
      ≤ ‖∫ r in t₀..s n, (g (u n r) r - g (v r) r)‖ + ‖∫ r in s'..s n, g (v r) r‖ :=
        norm_add_le _ _
    _ < ε := by linarith

/-- The integral equation gives the initial value problem: a curve `v`, continuous on `[c, d]`
with values in `K ⊆ X`, with `v(t) = x₀ + ∫_{t₀}^t g(v(r), r) dr` on `[c, d]` and `g`
continuous on `K × [c, d]`, solves `ẋ = g(x, t)`, `x(t₀) = x₀` on `[c, d]` within `X`. -/
theorem odeCompact_isIVPSolutionOn [CompleteSpace E] {g : E → ℝ → E} {X K : Set E}
    {c d t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc c d)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc c d))
    {v : ℝ → E} (hv : ContinuousOn v (Icc c d)) (hmem : ∀ t ∈ Icc c d, v t ∈ K) (hKX : K ⊆ X)
    (heq : ∀ t ∈ Icc c d, v t = x₀ + ∫ r in t₀..t, g (v r) r) :
    IsIVPSolutionOn g X x₀ t₀ (Icc c d) v := by
  refine ⟨by simpa using heq t₀ ht₀, fun t ht => ⟨?_, hKX (hmem t ht)⟩⟩
  have hf : ContinuousOn (Function.uncurry fun (t : ℝ) (x : E) => g x t) (Icc c d ×ˢ K) :=
    hg.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact (ODE.hasDerivWithinAt_picard_Icc ht₀ hf hv hmem x₀ ht).congr_of_mem
    (fun r hr => heq r hr) ht

/-- An approximate solution satisfies the integral equation approximately: if `u` has
derivative `v(t)` within `[c, d]` with `‖v(t) − g(u(t), t)‖ ≤ η`, and `g` is continuous on
`K × [c, d]` with `u` in `K`, then `‖u(t) − u(t₀) − ∫_{t₀}^t g(u(r), r) dr‖ ≤ η |t − t₀|`. -/
theorem odeCompact_norm_sub_integral_le [CompleteSpace E] {g : E → ℝ → E} {K : Set E}
    {c d t₀ η : ℝ} (ht₀ : t₀ ∈ Icc c d)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc c d)) {u v : ℝ → E}
    (hmem : ∀ t ∈ Icc c d, u t ∈ K)
    (hd : ∀ t ∈ Icc c d, HasDerivWithinAt u (v t) (Icc c d) t)
    (hη : ∀ t ∈ Icc c d, ‖v t - g (u t) t‖ ≤ η) :
    ∀ t ∈ Icc c d, ‖u t - u t₀ - ∫ r in t₀..t, g (u r) r‖ ≤ η * |t - t₀| := by
  intro t ht
  have hf : ContinuousOn (Function.uncurry fun (t : ℝ) (x : E) => g x t) (Icc c d ×ˢ K) :=
    hg.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  have hu : ContinuousOn u (Icc c d) := fun r hr => (hd r hr).continuousWithinAt
  have hφ : ∀ r ∈ Icc c d, HasDerivWithinAt
      (fun r => u r - ODE.picard (fun t x => g x t) t₀ 0 u r) (v r - g (u r) r) (Icc c d) r :=
    fun r hr => (hd r hr).sub (ODE.hasDerivWithinAt_picard_Icc ht₀ hf hu hmem 0 hr)
  have := odeCompact_norm_sub_le_of_deriv (convex_Icc c d) hφ hη t ht t₀ ht₀
  have e : (u t - ODE.picard (fun t x => g x t) t₀ 0 u t) -
      (u t₀ - ODE.picard (fun t x => g x t) t₀ 0 u t₀) = u t - u t₀ - ∫ r in t₀..t, g (u r) r := by
    simp only [ODE.picard_apply, intervalIntegral.integral_same, zero_add, sub_zero]
    abel
  rwa [e] at this

end ODECompactness

end Acemoglu.DifferentialEquations
