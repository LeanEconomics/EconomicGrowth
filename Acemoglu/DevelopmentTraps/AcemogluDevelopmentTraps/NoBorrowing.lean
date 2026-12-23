/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import DiscreteTime.GeneralSolow
import Solow1956.Growth.GeneralSolowExamples
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Human capital with a nonconvexity and no borrowing (Acemoglu §21.6.1, Exercises 21.9–21.10)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, subsection 21.6.1 (MS pp. 894–898)
and Exercises 21.9, 21.10 (MS p. 918).

A dynasty with human capital `h` earns `A h`, spends `e = δ A h` on its child's education (warm-glow
log preferences, (21.53)), and the child obtains `e^γ` if `e ≥ 1` and the floor `h̄` otherwise
((21.52)). Under (21.54) `δ A > 1 > δ A h̄`:

* `equation_21_53`: the log warm-glow problem `max (1-δ) log c + δ log e`, `c + e ≤ w` is solved by
  `e = δ w` (helper `noBorrowing_log_saving_optimal`, reused for §21.6.2).
* `section_21_6_1_low_basin`: `h(0) < (δA)⁻¹` gives `h(t) = h̄` for every `t ≥ 1`.
* `section_21_6_1_high_basin`: `h(0) ≥ (δA)⁻¹` gives monotone convergence to
  `h* = (δA)^{γ/(1-γ)} > 1`, by Solow–Swan `DiscreteTime.general_solow` applied to the concave
  branch `h ↦ (δA)^γ h^γ` (`noBorrowing_concave_branch`, `noBorrowing_hstar_fixed`,
  `noBorrowing_one_lt_hstar`).
* `section_21_6_1_steady_states`: `h̄` and `h*` are the only positive fixed points.
* `section_21_6_1_longRun_tendsto`: every dynasty converges to `noBorrowing_longRun h(0)`.
* `section_21_6_1_inequality_ambiguous`: in the two-class example a regressive transfer can raise
  long-run average human capital (the "no general inequality–growth result" remark, MS p. 898).
* `exercise_21_9`: without the nonconvexity, `h' = (δAh)^γ` has a unique positive steady state
  attracting every positive initial condition.
* `exercise_21_10_poor`, `exercise_21_10_rich`: for a uniform initial distribution on
  `[h(0) - ψ, h(0) + ψ]`, a larger `ψ` raises long-run average human capital when `h(0)` is below
  the threshold and lowers it when `h(0)` is above (stated for a general threshold `θ` and two
  limit levels, so §21.6.2 reuses it); `noBorrowing_uniformShare_eq` computes the share above the
  threshold from Lebesgue measure.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology MeasureTheory
open Solow1956

section NoBorrowing

/-- Acemoglu, §21.6.1 and §21.6.2, MS pp. 895, 899 (log warm-glow saving): with
`0 < δ < 1` and income `w > 0`, every feasible `(c, e)` with `c + e ≤ w` gives utility
`(1-δ) log c + δ log e` at most the value at `c = (1-δ) w`, `e = δ w`. -/
theorem noBorrowing_log_saving_optimal {δ w c e : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c) (he : 0 < e) (hb : c + e ≤ w) :
    (1 - δ) * Real.log c + δ * Real.log e ≤
      (1 - δ) * Real.log ((1 - δ) * w) + δ * Real.log (δ * w) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hw : 0 < w := by linarith
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - δ) (w₂ := δ)
    (p₁ := c / (1 - δ)) (p₂ := e / δ) h1δ.le hδ0.le (by positivity) (by positivity) (by ring)
  have hsum : (1 - δ) * (c / (1 - δ)) + δ * (e / δ) = c + e := by field_simp
  rw [hsum] at key
  have hpos : 0 < (c / (1 - δ)) ^ (1 - δ) * (e / δ) ^ δ := by positivity
  have hlog := Real.log_le_log hpos (key.trans hb)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div hc.ne' h1δ.ne', Real.log_div he.ne' hδ0.ne']
    at hlog
  rw [Real.log_mul h1δ.ne' hw.ne', Real.log_mul hδ0.ne' hw.ne']
  nlinarith

/-- Acemoglu, (21.53), MS p. 895: the educational spending `e = δ w` (with `c = (1-δ) w`) is
optimal for the warm-glow log preferences; it is feasible and attains the upper bound of
`noBorrowing_log_saving_optimal`. -/
theorem equation_21_53 {δ w : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) * w + δ * w ≤ w ∧ ∀ c e : ℝ, 0 < c → 0 < e → c + e ≤ w →
      (1 - δ) * Real.log c + δ * Real.log e ≤
        (1 - δ) * Real.log ((1 - δ) * w) + δ * Real.log (δ * w) := by
  refine ⟨by nlinarith, fun c e hc he hb => noBorrowing_log_saving_optimal hδ0 hδ1 hc he hb⟩

/-- Acemoglu, (21.52)–(21.53), MS p. 895: next-generation human capital
`h' = (δ A h)^γ` if `δ A h ≥ 1`, and `h̄` otherwise. -/
noncomputable def noBorrowing_next (γ hbar δ A h : ℝ) : ℝ :=
  if 1 ≤ δ * A * h then (δ * A * h) ^ γ else hbar

/-- Acemoglu, §21.6.1, MS p. 896: the high steady state `h* = (δA)^{γ/(1-γ)}`. -/
noncomputable def noBorrowing_hstar (γ δ A : ℝ) : ℝ := (δ * A) ^ (γ / (1 - γ))

/-- The concave branch `h ↦ (δAh)^γ` is the discrete Solow map with `f(k) = k^γ`,
saving `(δA)^γ`, full depreciation and no growth. -/
theorem noBorrowing_concave_branch {γ δ A h : ℝ} (hdA : 0 < δ * A) (hh : 0 ≤ h) :
    (δ * A * h) ^ γ = DiscreteTime.next (fun k : ℝ => k ^ γ) ((δ * A) ^ γ) 1 1 h := by
  rw [DiscreteTime.next_acemoglu, Real.mul_rpow hdA.le hh]
  ring

/-- The Solow parameters of the concave branch. -/
theorem noBorrowing_params {γ δ A : ℝ} (hdA : 0 < δ * A) :
    DiscreteTime.Params ((δ * A) ^ γ) 1 1 :=
  ⟨Real.rpow_pos_of_pos hdA γ, le_rfl, one_pos, by norm_num⟩

theorem noBorrowing_hstar_pos {γ δ A : ℝ} (hdA : 0 < δ * A) : 0 < noBorrowing_hstar γ δ A :=
  Real.rpow_pos_of_pos hdA _

/-- Acemoglu, §21.6.1, MS p. 896: `h* = (δ A h*)^γ`. -/
theorem noBorrowing_hstar_fixed {γ δ A : ℝ} (hγ1 : γ < 1) (hdA : 0 < δ * A) :
    (δ * A * noBorrowing_hstar γ δ A) ^ γ = noBorrowing_hstar γ δ A := by
  unfold noBorrowing_hstar
  have h1γ : (1 - γ) ≠ 0 := by linarith
  rw [Real.mul_rpow hdA.le (Real.rpow_pos_of_pos hdA _).le, ← Real.rpow_mul hdA.le,
    ← Real.rpow_add hdA]
  congr 1
  field_simp
  ring

/-- Acemoglu, §21.6.1, MS p. 896: `h* > 1` when `δ A > 1`. -/
theorem noBorrowing_one_lt_hstar {γ δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hdA : 1 < δ * A) :
    1 < noBorrowing_hstar γ δ A :=
  Real.one_lt_rpow hdA (div_pos hγ0 (by linarith))

/-- The positive fixed points of the concave branch are exactly `h*`. -/
theorem noBorrowing_concave_fixed_unique {γ δ A h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 0 < δ * A) (hh : 0 < h) (hfix : (δ * A * h) ^ γ = h) :
    h = noBorrowing_hstar γ δ A := by
  have hT := Neoclassical.technology_rpow hγ0 hγ1
  obtain ⟨ks, _, _, huniq, _⟩ := DiscreteTime.general_solow hT (noBorrowing_params (γ := γ) hdA)
    (k₀ := 1) one_pos
  have h1 := huniq h hh (by rw [← noBorrowing_concave_branch hdA hh.le]; exact hfix)
  have h2 := huniq _ (noBorrowing_hstar_pos (γ := γ) hdA)
    (by rw [← noBorrowing_concave_branch hdA (noBorrowing_hstar_pos hdA).le]
        exact noBorrowing_hstar_fixed hγ1 hdA)
  rw [h1, h2]

/-- Acemoglu, §21.6.1, MS p. 896: a dynasty starting below `(δA)⁻¹` has `h(t) = h̄` from `t = 1`
on (requires `δ A h̄ < 1` from (21.54)). -/
theorem section_21_6_1_low_basin {γ hbar δ A : ℝ} (hdA : 0 < δ * A) (hbar1 : δ * A * hbar < 1)
    {h : ℕ → ℝ} (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t))
    (h0 : h 0 < (δ * A)⁻¹) : ∀ t, 1 ≤ t → h t = hbar := by
  have hstep : ∀ t, h t < (δ * A)⁻¹ → h (t + 1) = hbar := by
    intro t ht
    rw [hsucc, noBorrowing_next, ite_eq_right]
    rw [not_le]
    calc δ * A * h t < δ * A * (δ * A)⁻¹ := mul_lt_mul_of_pos_left ht hdA
      _ = 1 := mul_inv_cancel₀ hdA.ne'
  have hbar_lt : hbar < (δ * A)⁻¹ := by
    rw [← mul_lt_mul_iff_of_pos_left hdA, mul_inv_cancel₀ hdA.ne']
    exact hbar1
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact hstep 0 h0
    · exact hstep n (by rw [ih hn]; exact hbar_lt)

/-- Paths starting at or above `(δA)⁻¹` stay there and follow the concave branch. -/
theorem noBorrowing_high_invariant {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hdA : 1 < δ * A)
    {h : ℕ → ℝ} (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t))
    (h0 : (δ * A)⁻¹ ≤ h 0) :
    ∀ t, (δ * A)⁻¹ ≤ h t ∧ h (t + 1) = (δ * A * h t) ^ γ := by
  have hdA0 : 0 < δ * A := by linarith
  have hinv1 : (δ * A)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdA
  have hone : ∀ y, (δ * A)⁻¹ ≤ y → 1 ≤ δ * A * y := by
    intro y hy
    calc (1 : ℝ) = δ * A * (δ * A)⁻¹ := (mul_inv_cancel₀ hdA0.ne').symm
      _ ≤ δ * A * y := mul_le_mul_of_nonneg_left hy hdA0.le
  have hstep : ∀ t, (δ * A)⁻¹ ≤ h t → h (t + 1) = (δ * A * h t) ^ γ := by
    intro t ht
    rw [hsucc, noBorrowing_next, ite_eq_left (hone _ ht)]
  have hall : ∀ t, (δ * A)⁻¹ ≤ h t := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih =>
      rw [hstep n ih]
      exact hinv1.le.trans (Real.one_le_rpow (hone _ ih) hγ0.le)
  exact fun t => ⟨hall t, hstep t (hall t)⟩

/-- Acemoglu, §21.6.1, MS p. 896: a dynasty starting at or above `(δA)⁻¹` converges to
`h* = (δA)^{γ/(1-γ)}`, increasing if it starts below `h*` and decreasing if above. (The book
writes the strict `h(0) > (δA)⁻¹`; at equality `e = 1` and the same conclusion holds.) -/
theorem section_21_6_1_high_basin {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) {h : ℕ → ℝ}
    (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t)) (h0 : (δ * A)⁻¹ ≤ h 0) :
    Tendsto h atTop (𝓝 (noBorrowing_hstar γ δ A)) ∧
      (h 0 < noBorrowing_hstar γ δ A → StrictMono h) ∧
      (noBorrowing_hstar γ δ A < h 0 → StrictAnti h) := by
  have hdA0 : 0 < δ * A := by linarith
  have hinv := noBorrowing_high_invariant hγ0 hdA hsucc h0
  have hpos0 : 0 < h 0 := (inv_pos.mpr hdA0).trans_le h0
  have hT := Neoclassical.technology_rpow hγ0 hγ1
  obtain ⟨ks, hks, hfix, huniq, k, hk0, _, hlow, hhigh, _, _, hlim, hpath⟩ :=
    DiscreteTime.general_solow hT (noBorrowing_params (γ := γ) hdA0) hpos0
  have heq : h = k := hpath h rfl (fun t => by
    rw [(hinv t).2, noBorrowing_concave_branch hdA0
      ((inv_pos.mpr hdA0).le.trans (hinv t).1)])
  have hks_eq : ks = noBorrowing_hstar γ δ A :=
    noBorrowing_concave_fixed_unique hγ0 hγ1 hdA0 hks
      (by rw [noBorrowing_concave_branch hdA0 hks.le]; exact hfix)
  subst heq
  rw [← hks_eq]
  exact ⟨hlim, fun hl => (hlow (by rw [hk0] at *; exact hl)).1,
    fun hl => (hhigh (by rw [hk0] at *; exact hl)).1⟩

/-- Acemoglu, §21.6.1, MS p. 896 (Figure 21.8): under (21.54), `h̄` and `h*` are steady states and
they are the only positive ones. -/
theorem section_21_6_1_steady_states {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) (hbar1 : δ * A * hbar < 1) :
    noBorrowing_next γ hbar δ A hbar = hbar ∧
      noBorrowing_next γ hbar δ A (noBorrowing_hstar γ δ A) = noBorrowing_hstar γ δ A ∧
      ∀ h, 0 < h → noBorrowing_next γ hbar δ A h = h → h = hbar ∨ h = noBorrowing_hstar γ δ A := by
  have hdA0 : 0 < δ * A := by linarith
  have hs1 := noBorrowing_one_lt_hstar hγ0 hγ1 hdA
  refine ⟨by rw [noBorrowing_next, ite_eq_right (not_le.mpr hbar1)], ?_, ?_⟩
  · rw [noBorrowing_next, ite_eq_left (by nlinarith), noBorrowing_hstar_fixed hγ1 hdA0]
  · intro h hh hfix
    unfold noBorrowing_next at hfix
    split_ifs at hfix with hc
    · exact Or.inr (noBorrowing_concave_fixed_unique hγ0 hγ1 hdA0 hh hfix)
    · exact Or.inl hfix.symm

/-- The long-run human capital of a dynasty: `h*` from `h(0) ≥ (δA)⁻¹`, `h̄` otherwise. -/
noncomputable def noBorrowing_longRun (γ hbar δ A h0 : ℝ) : ℝ :=
  if (δ * A)⁻¹ ≤ h0 then noBorrowing_hstar γ δ A else hbar

/-- Acemoglu, §21.6.1, MS p. 896: every dynasty converges to `noBorrowing_longRun h(0)`. -/
theorem section_21_6_1_longRun_tendsto {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) (hbar1 : δ * A * hbar < 1) {h : ℕ → ℝ}
    (hsucc : ∀ t, h (t + 1) = noBorrowing_next γ hbar δ A (h t)) :
    Tendsto h atTop (𝓝 (noBorrowing_longRun γ hbar δ A (h 0))) := by
  unfold noBorrowing_longRun
  split_ifs with hc
  · exact (section_21_6_1_high_basin hγ0 hγ1 hdA hsucc hc).1
  · have hlow := section_21_6_1_low_basin (by linarith) hbar1 hsucc (not_le.mp hc)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht => (hlow t ht).symm⟩)

/-- Acemoglu, §21.6.1, MS p. 898: no general result linking inequality and accumulation. Two
classes of masses `λ` and `1-λ` below the threshold both end at `h̄`; a transfer from class 1 to
class 2 that keeps the mean but lifts class 2 to the threshold raises long-run average human
capital from `h̄` to `λ h̄ + (1-λ) h*`. -/
theorem section_21_6_1_inequality_ambiguous {γ hbar δ A lam h1 h2 τ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hdA : 1 < δ * A) (hbar1 : δ * A * hbar < 1) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (h12 : h1 < h2) (h2θ : h2 < (δ * A)⁻¹)
    (hτ : (δ * A)⁻¹ ≤ h2 + τ / (1 - lam)) (hτ0 : 0 < τ) (hτ1 : τ / lam ≤ h1) :
    lam * noBorrowing_longRun γ hbar δ A h1 + (1 - lam) * noBorrowing_longRun γ hbar δ A h2
        = hbar ∧
      lam * (h1 - τ / lam) + (1 - lam) * (h2 + τ / (1 - lam)) = lam * h1 + (1 - lam) * h2 ∧
      h2 + τ / (1 - lam) - (h1 - τ / lam) > h2 - h1 ∧
      lam * noBorrowing_longRun γ hbar δ A (h1 - τ / lam) +
          (1 - lam) * noBorrowing_longRun γ hbar δ A (h2 + τ / (1 - lam)) =
        lam * hbar + (1 - lam) * noBorrowing_hstar γ δ A ∧
      hbar < lam * hbar + (1 - lam) * noBorrowing_hstar γ δ A ∧ 0 ≤ h1 - τ / lam := by
  have hdA0 : 0 < δ * A := by linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hbarθ : hbar < (δ * A)⁻¹ := by
    rw [← mul_lt_mul_iff_of_pos_left hdA0, mul_inv_cancel₀ hdA0.ne']; exact hbar1
  have hs := noBorrowing_one_lt_hstar hγ0 hγ1 hdA
  have hθ1 : (δ * A)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdA
  have hτl : 0 < τ / lam := div_pos hτ0 hlam0
  have hτr : 0 < τ / (1 - lam) := div_pos hτ0 h1lam
  unfold noBorrowing_longRun
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_left hτ]
  refine ⟨by ring, by field_simp; ring, by linarith, rfl, by nlinarith, by linarith⟩

/-- Acemoglu, Exercise 21.9, MS p. 918: without the nonconvexity, `h' = (δAh)^γ` (`δ A > 0`,
`0 < γ < 1`) has the unique positive steady state `h* = (δA)^{γ/(1-γ)}`, and every dynasty with
`h(0) > 0` converges to it monotonically. -/
theorem exercise_21_9 {γ δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hdA : 0 < δ * A) :
    (δ * A * noBorrowing_hstar γ δ A) ^ γ = noBorrowing_hstar γ δ A ∧
      (∀ h, 0 < h → (δ * A * h) ^ γ = h → h = noBorrowing_hstar γ δ A) ∧
      ∀ h : ℕ → ℝ, 0 < h 0 → (∀ t, h (t + 1) = (δ * A * h t) ^ γ) →
        Tendsto h atTop (𝓝 (noBorrowing_hstar γ δ A)) ∧
          (h 0 < noBorrowing_hstar γ δ A → StrictMono h) ∧
          (noBorrowing_hstar γ δ A < h 0 → StrictAnti h) := by
  refine ⟨noBorrowing_hstar_fixed hγ1 hdA,
    fun h hh hf => noBorrowing_concave_fixed_unique hγ0 hγ1 hdA hh hf, fun h h0 hsucc => ?_⟩
  have hT := Neoclassical.technology_rpow hγ0 hγ1
  obtain ⟨ks, hks, hfix, _, k, hk0, hkpos, hlow, hhigh, _, _, hlim, hpath⟩ :=
    DiscreteTime.general_solow hT (noBorrowing_params (γ := γ) hdA) h0
  have hpos : ∀ t, 0 < h t := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih => rw [hsucc]; exact Real.rpow_pos_of_pos (mul_pos hdA ih) _
  have heq : h = k := hpath h rfl (fun t => by
    rw [hsucc, noBorrowing_concave_branch hdA (hpos t).le])
  have hks_eq : ks = noBorrowing_hstar γ δ A :=
    noBorrowing_concave_fixed_unique hγ0 hγ1 hdA hks
      (by rw [noBorrowing_concave_branch hdA hks.le]; exact hfix)
  subst heq
  rw [← hks_eq]
  exact ⟨hlim, fun hl => (hlow (by rw [hk0] at *; exact hl)).1,
    fun hl => (hhigh (by rw [hk0] at *; exact hl)).1⟩

/-- Acemoglu, Exercise 21.9, MS p. 918, "role of the nonconvexity": with the nonconvexity there
are two positive steady states (`section_21_6_1_steady_states`), without it only one. -/
theorem exercise_21_9_nonconvexity {γ hbar δ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdA : 1 < δ * A) (hbar0 : 0 < hbar) (hbar1 : δ * A * hbar < 1) :
    hbar ≠ noBorrowing_hstar γ δ A ∧ noBorrowing_next γ hbar δ A hbar = hbar ∧
      (δ * A * hbar) ^ γ ≠ hbar := by
  have hdA0 : 0 < δ * A := by linarith
  have hs := noBorrowing_one_lt_hstar hγ0 hγ1 hdA
  have hb1 : hbar < 1 := by nlinarith
  refine ⟨by intro h; linarith, (section_21_6_1_steady_states hγ0 hγ1 hdA hbar1).1, ?_⟩
  intro hf
  have := noBorrowing_concave_fixed_unique hγ0 hγ1 hdA0 hbar0 hf
  linarith

/-- The share of a uniform distribution on `[h₀ - ψ, h₀ + ψ]` lying above `θ`. -/
noncomputable def noBorrowing_uniformShare (h0 ψ θ : ℝ) : ℝ :=
  (volume (Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ)).toReal / (2 * ψ)

/-- When the support straddles the threshold, the share above `θ` is `(h₀ + ψ - θ)/(2ψ)`. -/
theorem noBorrowing_uniformShare_eq {h0 ψ θ : ℝ} (hlo : h0 - ψ ≤ θ) (hhi : θ ≤ h0 + ψ) :
    noBorrowing_uniformShare h0 ψ θ = (h0 + ψ - θ) / (2 * ψ) := by
  unfold noBorrowing_uniformShare
  have hset : Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ = Ioc θ (h0 + ψ) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- Long-run average human capital when a share `p` of dynasties ends at the high level `H` and
the rest at the low level `L`. -/
def noBorrowing_longRunMean (L H p : ℝ) : ℝ := L + (H - L) * p

/-- Acemoglu, Exercise 21.10(1), MS p. 918, poor economy: if the mean `h₀` is below the
threshold `θ` (`θ = (δA)⁻¹` in §21.6.1), then on the range where the uniform support straddles
the threshold, greater dispersion `ψ` strictly raises long-run average human capital. -/
theorem exercise_21_10_poor {L H h0 θ ψ ψ' : ℝ} (hLH : L < H) (hpoor : h0 < θ)
    (hψ : θ - h0 ≤ ψ) (hψψ : ψ < ψ') :
    noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ θ) <
      noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ' θ) := by
  have hψ0 : 0 < ψ := by linarith
  rw [noBorrowing_uniformShare_eq (by linarith) (by linarith),
    noBorrowing_uniformShare_eq (by linarith) (by linarith)]
  unfold noBorrowing_longRunMean
  have hd : (h0 + ψ - θ) / (2 * ψ) < (h0 + ψ' - θ) / (2 * ψ') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-- Acemoglu, Exercise 21.10(1), MS p. 918, rich economy: if the mean `h₀` is above the
threshold, greater dispersion strictly lowers long-run average human capital once the support
reaches below the threshold. -/
theorem exercise_21_10_rich {L H h0 θ ψ ψ' : ℝ} (hLH : L < H) (hrich : θ < h0)
    (hψ : h0 - θ ≤ ψ) (hψψ : ψ < ψ') :
    noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ' θ) <
      noBorrowing_longRunMean L H (noBorrowing_uniformShare h0 ψ θ) := by
  have hψ0 : 0 < ψ := by linarith
  rw [noBorrowing_uniformShare_eq (by linarith) (by linarith),
    noBorrowing_uniformShare_eq (by linarith) (by linarith)]
  unfold noBorrowing_longRunMean
  have hd : (h0 + ψ' - θ) / (2 * ψ') < (h0 + ψ - θ) / (2 * ψ) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-- Acemoglu, Exercise 21.10(1), MS p. 918, with small dispersion: if the support stays on one
side of the threshold, the share above it is `0` or `1` and `ψ` has no effect. -/
theorem exercise_21_10_small_dispersion {h0 ψ θ : ℝ} (hψ : 0 < ψ) :
    (h0 + ψ ≤ θ → noBorrowing_uniformShare h0 ψ θ = 0) ∧
      (θ < h0 - ψ → noBorrowing_uniformShare h0 ψ θ = 1) := by
  unfold noBorrowing_uniformShare
  constructor
  · intro h
    have : Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, h3⟩; linarith
    rw [this, measure_empty, ENNReal.toReal_zero, zero_div]
  · intro h
    have : Icc (h0 - ψ) (h0 + ψ) ∩ Ioi θ = Icc (h0 - ψ) (h0 + ψ) := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, and_iff_left_iff_imp]
      rintro ⟨h1, _⟩; linarith
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    field_simp
    ring

end NoBorrowing

end Acemoglu.DevelopmentTraps
