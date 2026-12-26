/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.InfiniteHorizon
import RamseyCassKoopmans.Concavity

/-! # Infinite-horizon sufficiency: Mangasarian and Arrow (Acemoglu, Theorems 7.11–7.12)

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.1, MS p. 278, and Exercise 7.11.

The proof is the book's suggested one (as for Theorem 7.5): with `D(t) = λ(t)(x̃(t) − x̂(t))` and
the concavity remainder `δ(t) = H(t, x̃, ỹ) − H(t, x̂, ŷ) − H_x(t)(x̃ − x̂)` (here `H = f + λg`),
`f̃ − f̂ = δ − Ḋ`, so `∫_{t₀}^T f̃ = ∫_{t₀}^T f̂ + λ(T)(x̂(T) − x̃(T)) + ∫_{t₀}^T δ`
(`infHorizon_payoff_identity`, the fundamental theorem of calculus with countably many exceptional
dates). Concavity makes `δ ≤ 0`, and the transversality hypothesis disposes of the boundary term.

* `infHorizon_payoff_le_of_remainder`: the payoff comparison, with the transversality condition
  in its weakest (liminf) form: for every `ε > 0`, `λ(T)(x̂(T) − x̃(T)) ≤ ε` for arbitrarily
  large `T`. The book's `lim λ(x̂ − x̃) ≤ 0` implies it.
* Theorem 7.11 (Mangasarian; Exercise 7.11): `theorem_7_11`, `theorem_7_11_optimal` (`H(t, ·, ·)`
  jointly concave and differentiable at `(x̂, ŷ)`, `H_y = 0`, `λ̇ = −H_x` off a countable set).
* Theorem 7.12 (Arrow): `theorem_7_12`, `theorem_7_12_optimal`, with
  `M(t, x) = sup_y H(t, x, y)` (`infHorizonArrowM`) concave in `x` and `ŷ` maximising `H`.
* Uniqueness, corrected. Under mere concavity the printed "unique global maximum" is false:
  `theorem_7_11_printed_false`, `theorem_7_12_printed_false` (`f = g = 0`: every control is
  optimal). What is true: strict joint concavity of `H` makes the optimal state path unique and
  the optimal control unique almost everywhere (`theorem_7_11_unique`); strict concavity of `M`
  makes the optimal state path unique (`theorem_7_12_unique_state`) but not the control
  (`theorem_7_12_strict_control_not_unique`: `f = −x²`, `g = 0`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section InfHorizonSufficiency

variable {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ}

/-- The concavity remainder `δ(t) = H(t, x̃, ỹ) − H(t, x̂, ŷ) − H_x(t)(x̃ − x̂)`,
with `H = f + λg`. -/
def infHorizonRemainder (f g : ℝ → ℝ → ℝ → ℝ) (lam Hx xh yh x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t (x t) (y t) + lam t * g t (x t) (y t) - (f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) -
    Hx t * (x t - xh t)

/-- Admissibility of a smooth explicit pair: `x` differentiable with derivative `g` after `t₀`,
continuous flows, the terminal constraint and convergence of the payoff. -/
theorem InfHorizonAdmissible.of_continuous {x y : ℝ → ℝ} (hinit : x t0 = x0)
    (hxc : ContinuousOn x (Ici t0)) (hx : ∀ t, t0 < t → HasDerivAt x (g t (x t) (y t)) t)
    (hf : Continuous fun t => f t (x t) (y t)) (hg : Continuous fun t => g t (x t) (y t))
    (hlim : infHorizon_LimGe x x1)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W)) :
    InfHorizonAdmissible f g t0 x0 x1 x y :=
  ⟨hinit, hxc, ⟨∅, countable_empty, fun t ht _ => hx t ht⟩, hlim,
    fun _ => hf.intervalIntegrable _ _, fun _ => hg.intervalIntegrable _ _, hconv⟩

/-- The payoff identity behind Theorems 7.11–7.12 (and 7.4–7.5): for `T ≥ t₀`,
`∫_{t₀}^T f̃ = ∫_{t₀}^T f̂ + λ(T)(x̂(T) − x̃(T)) + ∫_{t₀}^T δ`. -/
theorem infHorizon_payoff_identity {xh yh x y lam Hx : ℝ → ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (hlamc : ContinuousOn lam (Ici t0))
    (hlam : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume t0 T) {T : ℝ} (hT : t0 ≤ T) :
    ∫ t in t0..T, f t (x t) (y t) = (∫ t in t0..T, f t (xh t) (yh t)) + lam T * (xh T - x T) +
      ∫ t in t0..T, infHorizonRemainder f g lam Hx xh yh x y t := by
  obtain ⟨Sh, hSh, hdh⟩ := hh.deriv
  obtain ⟨Sc, hSc, hdc⟩ := hc.deriv
  obtain ⟨Sl, hSl, hdl⟩ := hlam
  set D : ℝ → ℝ := fun t => lam t * (x t - xh t) with hD
  set D' : ℝ → ℝ := fun t => -Hx t * (x t - xh t) +
    lam t * (g t (x t) (y t) - g t (xh t) (yh t)) with hD'
  have hsub : uIcc t0 T ⊆ Ici t0 := by
    rw [uIcc_of_le hT]
    exact Icc_subset_Ici_self
  have hdiffc : ContinuousOn (fun t => x t - xh t) (uIcc t0 T) :=
    (hc.cont.sub hh.cont).mono hsub
  have hDc : ContinuousOn D (uIcc t0 T) := (hlamc.mono hsub).mul hdiffc
  have hD'i : IntervalIntegrable D' volume t0 T := by
    refine ((hHx T).neg.mul_continuousOn hdiffc).add ?_
    exact ((hc.intg T).sub (hh.intg T)).continuousOn_mul (hlamc.mono hsub)
  have hDd : ∀ t ∈ Ioo (min t0 T) (max t0 T) \ (Sh ∪ Sc ∪ Sl), HasDerivAt D (D' t) t := by
    intro t ht
    rw [min_eq_left hT, max_eq_right hT] at ht
    simp only [Set.mem_sdiff, mem_union, not_or, mem_Ioo] at ht
    have h1 := hdl t ht.1.1 ht.2.2
    have h2 := (hdc t ht.1.1 ht.2.1.2).sub (hdh t ht.1.1 ht.2.1.1)
    convert h1.mul h2 using 1
  have hFTC := integral_eq_of_hasDerivAt_off_countable D D' ((hSh.union hSc).union hSl)
    hDc hDd hD'i
  have hfh := hh.intf T
  have hfc := hc.intf T
  have hδ : IntervalIntegrable (infHorizonRemainder f g lam Hx xh yh x y) volume t0 T := by
    have : infHorizonRemainder f g lam Hx xh yh x y =
        fun t => f t (x t) (y t) - f t (xh t) (yh t) + D' t := by
      funext t
      simp only [infHorizonRemainder, hD']
      ring
    rw [this]
    exact (hfc.sub hfh).add hD'i
  have hpt : (fun t => f t (x t) (y t)) =
      fun t => f t (xh t) (yh t) + infHorizonRemainder f g lam Hx xh yh x y t - D' t := by
    funext t
    simp only [infHorizonRemainder, hD']
    ring
  rw [hpt, intervalIntegral.integral_sub (hfh.add hδ) hD'i,
    intervalIntegral.integral_add hfh hδ, hFTC]
  simp only [hD, hh.init, hc.init, sub_self, mul_zero]
  ring

/-- Acemoglu, Theorems 7.11–7.12 (core of the proofs): if the remainder integrals are eventually
at most `c` and the transversality condition holds in the liminf form, the competitor's payoff
is at most the candidate's plus `c`. -/
theorem infHorizon_payoff_le_of_remainder {xh yh x y lam Hx : ℝ → ℝ} {c : ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (hlamc : ContinuousOn lam (Ici t0))
    (hlam : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume t0 T)
    (hδ : ∀ᶠ T in atTop, ∫ t in t0..T, infHorizonRemainder f g lam Hx xh yh x y t ≤ c)
    (htvc : ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) :
    infHorizonPayoff f t0 x y ≤ infHorizonPayoff f t0 xh yh + c := by
  by_contra hne'
  have hne := not_le.1 hne'
  set d := infHorizonPayoff f t0 x y - infHorizonPayoff f t0 xh yh - c with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hconv := hc.tendsto_payoff.sub hh.tendsto_payoff
  have hev : ∀ᶠ T in atTop, infHorizonPayoff f t0 x y - infHorizonPayoff f t0 xh yh - d / 2 <
      (∫ t in t0..T, f t (x t) (y t)) - ∫ t in t0..T, f t (xh t) (yh t) :=
    hconv.eventually (lt_mem_nhds (by linarith))
  have hfreq := (htvc (d / 4) (by linarith)).and_eventually
    (hev.and (hδ.and (eventually_ge_atTop t0)))
  obtain ⟨T, hT4, hT1, hT2, hT3⟩ := hfreq.exists
  have hid := infHorizon_payoff_identity hh hc hlamc hlam hHx hT3
  linarith

/-- Concave functions on `ℝ × ℝ` lie below their tangent planes. -/
theorem infHorizon_concave_gradient {φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p q : ℝ × ℝ}
    (hφ : ConcaveOn ℝ univ φ) (hd : HasFDerivAt φ L p) : φ q ≤ φ p + L (q - p) := by
  set ℓ : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap p q with hℓ
  have hψc : ConcaveOn ℝ univ (φ ∘ ℓ) := by
    simpa using hφ.comp_affineMap ℓ
  have hψd : HasDerivAt (φ ∘ ℓ) (L (q - p)) 0 := by
    have hl : HasDerivAt ℓ (q - p) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
    have hd' : HasFDerivAt φ L (ℓ (0 : ℝ)) := by
      rwa [AffineMap.lineMap_apply_zero]
    exact hd'.comp_hasDerivAt (0 : ℝ) hl
  have := RamseyCassKoopmans.concave_support hψc (mem_univ 0) (mem_univ 1) hψd
  simp only [Function.comp_apply, sub_zero, mul_one] at this
  rw [hℓ, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at this
  linarith

/-- Strictly concave functions on `ℝ × ℝ` lie strictly below their tangent planes away from the
point of tangency. -/
theorem infHorizon_strictConcave_gradient {φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p q : ℝ × ℝ}
    (hφ : StrictConcaveOn ℝ univ φ) (hd : HasFDerivAt φ L p) (hne : q ≠ p) :
    φ q < φ p + L (q - p) := by
  set m : ℝ × ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q with hm
  have hstrict := hφ.2 (mem_univ p) (mem_univ q) hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hweak := infHorizon_concave_gradient (q := m) hφ.concaveOn hd
  have hmp : m - p = (1 / 2 : ℝ) • (q - p) := by
    rw [hm]
    ext <;> simp <;> ring
  rw [hmp, map_smul, smul_eq_mul] at hweak
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Arrow's supergradient: if `M` is concave, `M ≥ h`, `M(x̂) = h(x̂)` and `h` has derivative `p`
at `x̂`, then `M(z) ≤ M(x̂) + p(z − x̂)` for all `z`. -/
theorem infHorizon_arrow_supergradient {M h : ℝ → ℝ} {xh p : ℝ} (hM : ConcaveOn ℝ univ M)
    (hle : ∀ z, h z ≤ M z) (heq : M xh = h xh) (hd : HasDerivAt h p xh) (z : ℝ) :
    M z ≤ M xh + p * (z - xh) := by
  have hslope : ∀ w, (h w - h xh) / (w - xh) = (h xh - h w) / (xh - w) := fun w => by
    rw [← neg_sub (h xh), ← neg_sub xh, neg_div_neg_eq]
  rcases lt_trichotomy z xh with hlt | heq' | hgt
  · have hlim : Tendsto (fun w => (h w - h xh) / (w - xh)) (𝓝[>] xh) (𝓝 p) :=
      ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi xh) (lt_irrefl xh)).1
        hd.hasDerivWithinAt).congr fun w => slope_def_field h xh w
    have hsl : p ≤ (M xh - M z) / (xh - z) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : xh < w := hw
      have h3 := hM.slope_anti_adjacent (mem_univ z) (mem_univ w) hlt hw'
      have hhw : (h w - h xh) / (w - xh) ≤ (M w - M xh) / (w - xh) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [hle w]
      linarith
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < xh - z)).1 hsl
    linarith
  · subst heq'
    simp
  · have hlim : Tendsto (fun w => (h w - h xh) / (w - xh)) (𝓝[<] xh) (𝓝 p) :=
      ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio xh) (lt_irrefl xh)).1
        hd.hasDerivWithinAt).congr fun w => slope_def_field h xh w
    have hsl : (M z - M xh) / (z - xh) ≤ p := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w < xh := hw
      have h3 := hM.slope_anti_adjacent (mem_univ w) (mem_univ z) hw' hgt
      have hhw : (M xh - M w) / (xh - w) ≤ (h xh - h w) / (xh - w) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [hle w]
      rw [hslope w]
      linarith
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < z - xh)).1 hsl
    linarith


/-- The concavity remainder is integrable on `[t₀, T]`. -/
theorem infHorizonRemainder_intervalIntegrable {xh yh x y lam Hx : ℝ → ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (hlamc : ContinuousOn lam (Ici t0)) (hHx : ∀ T, IntervalIntegrable Hx volume t0 T)
    {T : ℝ} (hT : t0 ≤ T) :
    IntervalIntegrable (infHorizonRemainder f g lam Hx xh yh x y) volume t0 T := by
  have hsub : uIcc t0 T ⊆ Ici t0 := by
    rw [uIcc_of_le hT]
    exact Icc_subset_Ici_self
  have h1 : IntervalIntegrable (fun t => lam t * (g t (x t) (y t) - g t (xh t) (yh t)))
      volume t0 T := ((hc.intg T).sub (hh.intg T)).continuousOn_mul (hlamc.mono hsub)
  have h2 : IntervalIntegrable (fun t => Hx t * (x t - xh t)) volume t0 T :=
    (hHx T).mul_continuousOn ((hc.cont.sub hh.cont).mono hsub)
  have : infHorizonRemainder f g lam Hx xh yh x y = fun t => f t (x t) (y t) -
      f t (xh t) (yh t) + lam t * (g t (x t) (y t) - g t (xh t) (yh t)) -
      Hx t * (x t - xh t) := by
    funext t
    simp only [infHorizonRemainder]
    ring
  rw [this]
  exact (((hc.intf T).sub (hh.intf T)).add h1).sub h2

/-- An integrand that is nonpositive after `a` outside a countable set has nonpositive integral
on `[a, b]`. -/
theorem infHorizon_integral_nonpos {δ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {S : Set ℝ}
    (hS : S.Countable) (h : ∀ t, a < t → t ∉ S → δ t ≤ 0) : ∫ t in a..b, δ t ≤ 0 := by
  rw [intervalIntegral.integral_of_le hab]
  have : 0 ≤ ∫ t in Ioc a b, -δ t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (hS.ae_notMem volume)] with t ht hts
    simp only [Pi.zero_apply]
    linarith [h t ht.1 hts]
  rw [integral_neg] at this
  linarith

/-- Strictness: if the remainder is nonpositive after `t₀` outside a countable set and negative
on a set of positive measure, its integrals are eventually at most some `c < 0`. -/
theorem infHorizon_integral_neg_of_pos_measure {δ : ℝ → ℝ}
    (hint : ∀ T, t0 ≤ T → IntervalIntegrable δ volume t0 T) {S : Set ℝ} (hS : S.Countable)
    (hle : ∀ t, t0 < t → t ∉ S → δ t ≤ 0) (hpos : 0 < volume {t | t0 < t ∧ δ t < 0}) :
    ∃ c < 0, ∀ᶠ T in atTop, ∫ t in t0..T, δ t ≤ c := by
  set N := {t | t0 < t ∧ δ t < 0} with hN
  have hn : ∃ n : ℕ, 0 < volume (N ∩ Ioc t0 (t0 + n)) := by
    by_contra hcon
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hcon
    have hsub : N ⊆ ⋃ n : ℕ, N ∩ Ioc t0 (t0 + n) := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_nat_ge (t - t0)
      exact mem_iUnion.2 ⟨n, ht, ht.1, by linarith⟩
    have := measure_mono_null hsub (measure_iUnion_null hcon)
    rw [this] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨n, hn⟩ := hn
  set T1 : ℝ := t0 + n with hT1
  have hT1le : t0 ≤ T1 := by simp [hT1]
  have hI : IntervalIntegrable δ volume t0 T1 := hint T1 hT1le
  have hneg : ∫ t in t0..T1, δ t < 0 := by
    rw [intervalIntegral.integral_of_le hT1le]
    have hpos' : 0 < ∫ t in Ioc t0 T1, -δ t := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · rw [Measure.restrict_apply' measurableSet_Ioc]
        refine lt_of_lt_of_le hn (measure_mono fun t ht => ⟨?_, ht.2⟩)
        simp only [Function.mem_support, ne_eq, neg_eq_zero]
        exact ne_of_lt ht.1.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (hS.ae_notMem volume)] with t ht hts
        simp only [Pi.zero_apply]
        linarith [hle t ht.1 hts]
      · exact hI.1.neg
    rw [integral_neg] at hpos'
    linarith
  refine ⟨_, hneg, ?_⟩
  filter_upwards [eventually_ge_atTop T1] with T hT
  rw [← intervalIntegral.integral_add_adjacent_intervals hI
    ((hint T1 hT1le).symm.trans (hint T (hT1le.trans hT)))]
  have := infHorizon_integral_nonpos hT hS fun t ht hts => hle t (by linarith) hts
  linarith

/-- A continuous-linear map on `ℝ × ℝ` in coordinates. -/
theorem infHorizon_clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Two continuous paths from the same initial value that differ only on a null set of dates
coincide. -/
theorem infHorizon_eq_of_null {x xh : ℝ → ℝ} (hx : ContinuousOn x (Ici t0))
    (hxh : ContinuousOn xh (Ici t0)) (h0 : x t0 = xh t0)
    (hnull : volume {t | t0 < t ∧ x t ≠ xh t} = 0) (t : ℝ) (ht : t0 ≤ t) : x t = xh t := by
  rcases eq_or_lt_of_le ht with heq | hlt
  · rw [← heq]
    exact h0
  by_contra hne
  have hcx : ContinuousAt x t := hx.continuousAt (Ici_mem_nhds hlt)
  have hcxh : ContinuousAt xh t := hxh.continuousAt (Ici_mem_nhds hlt)
  have hev : ∀ᶠ s in 𝓝 t, x s - xh s ≠ 0 := (hcx.sub hcxh).eventually_ne (sub_ne_zero.2 hne)
  have hmem : {s | t0 < s ∧ x s ≠ xh s} ∈ 𝓝 t := by
    filter_upwards [hev, Ioi_mem_nhds hlt] with s hs1 hs2
    exact ⟨hs2, sub_ne_zero.1 hs1⟩
  have := Measure.measure_pos_of_mem_nhds (μ := volume) hmem
  rw [hnull] at this
  exact lt_irrefl 0 this

/-- Acemoglu, Theorem 7.11 (Mangasarian's sufficient conditions for infinite horizon), MS p. 278,
and Exercise 7.11. Let `(x̂, ŷ)` be admissible from `(t₀, x₀)` and `λ` a costate, continuous on
`[t₀, ∞)`, such that for `t > t₀` the Hamiltonian `H(t, x, y) = f + λ(t) g` is jointly concave in
`(x, y)` and differentiable at `(x̂(t), ŷ(t))` with derivative `L(t)`, `H_y = L(t)(0, 1) = 0`
(7.34), and `λ̇ = −H_x = −L(t)(1, 0)` (7.35) off a countable set. Then every admissible competitor
with `liminf λ(T)(x̂(T) − x̃(T)) ≤ 0` has a payoff at most the candidate's. -/
theorem theorem_7_11 {xh yh lam : ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hconc : ∀ t, t0 < t →
      ConcaveOn ℝ univ (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2))
    (hdiff : ∀ t, t0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2) (L t) (xh t, yh t))
    (h734 : ∀ t, t0 < t → L t (0, 1) = 0) (hlamc : ContinuousOn lam (Ici t0))
    (h735 : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-(L t (1, 0))) t)
    (hHx : ∀ T, IntervalIntegrable (fun t => L t (1, 0)) volume t0 T)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (htvc : ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) :
    infHorizonPayoff f t0 x y ≤ infHorizonPayoff f t0 xh yh := by
  have hle : ∀ t, t0 < t → infHorizonRemainder f g lam (fun t => L t (1, 0)) xh yh x y t ≤ 0 := by
    intro t ht
    have hg := infHorizon_concave_gradient (q := (x t, y t)) (hconc t ht) (hdiff t ht)
    simp only [Prod.mk_sub_mk] at hg
    rw [infHorizon_clm_apply_pair, h734 t ht] at hg
    simp only [infHorizonRemainder]
    linarith
  have := infHorizon_payoff_le_of_remainder (c := 0) hh hc hlamc h735 hHx ?_ htvc
  · linarith
  filter_upwards [eventually_ge_atTop t0] with T hT
  exact infHorizon_integral_nonpos hT countable_empty fun t ht _ => hle t ht

/-- Acemoglu, Theorem 7.11, MS p. 278: when the transversality condition holds against every
admissible competitor, the candidate is optimal. -/
theorem theorem_7_11_optimal {xh yh lam : ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hconc : ∀ t, t0 < t →
      ConcaveOn ℝ univ (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2))
    (hdiff : ∀ t, t0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2) (L t) (xh t, yh t))
    (h734 : ∀ t, t0 < t → L t (0, 1) = 0) (hlamc : ContinuousOn lam (Ici t0))
    (h735 : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-(L t (1, 0))) t)
    (hHx : ∀ T, IntervalIntegrable (fun t => L t (1, 0)) volume t0 T)
    (htvc : ∀ x y, InfHorizonAdmissible f g t0 x0 x1 x y →
      ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) :
    InfHorizonOptimal f g t0 x0 x1 xh yh :=
  ⟨hh, fun x y hc => theorem_7_11 hh hconc hdiff h734 hlamc h735 hHx hc (htvc x y hc)⟩

/-- Acemoglu, Theorem 7.11, corrected uniqueness: if `H(t, ·, ·)` is strictly jointly concave,
any admissible pair satisfying the transversality condition and doing at least as well as the
candidate has the same state path on `[t₀, ∞)` and the same control at almost every date. -/
theorem theorem_7_11_unique {xh yh lam : ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hconc : ∀ t, t0 < t →
      StrictConcaveOn ℝ univ (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2))
    (hdiff : ∀ t, t0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2) (L t) (xh t, yh t))
    (h734 : ∀ t, t0 < t → L t (0, 1) = 0) (hlamc : ContinuousOn lam (Ici t0))
    (h735 : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-(L t (1, 0))) t)
    (hHx : ∀ T, IntervalIntegrable (fun t => L t (1, 0)) volume t0 T)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (htvc : ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε)
    (hge : infHorizonPayoff f t0 xh yh ≤ infHorizonPayoff f t0 x y) :
    (∀ t, t0 ≤ t → x t = xh t) ∧ ∀ᵐ t ∂(volume.restrict (Ioi t0)), y t = yh t := by
  set δ := infHorizonRemainder f g lam (fun t => L t (1, 0)) xh yh x y with hδ
  have hlt : ∀ t, t0 < t → (x t, y t) ≠ (xh t, yh t) → δ t < 0 := by
    intro t ht hne
    have hg := infHorizon_strictConcave_gradient (hconc t ht) (hdiff t ht) hne
    simp only [Prod.mk_sub_mk] at hg
    rw [infHorizon_clm_apply_pair, h734 t ht] at hg
    simp only [hδ, infHorizonRemainder]
    linarith
  have hle : ∀ t, t0 < t → t ∉ (∅ : Set ℝ) → δ t ≤ 0 := by
    intro t ht _
    by_cases hne : (x t, y t) = (xh t, yh t)
    · simp only [hδ, infHorizonRemainder, Prod.mk.injEq] at hne ⊢
      rw [hne.1, hne.2]
      ring_nf
      exact le_refl _
    · exact le_of_lt (hlt t ht hne)
  have hnull : volume {t | t0 < t ∧ δ t < 0} = 0 := by
    by_contra hpos
    obtain ⟨c, hc0, hcev⟩ := infHorizon_integral_neg_of_pos_measure
      (fun T hT => infHorizonRemainder_intervalIntegrable hh hc hlamc hHx hT) countable_empty hle
      (pos_iff_ne_zero.2 hpos)
    have := infHorizon_payoff_le_of_remainder hh hc hlamc h735 hHx hcev htvc
    linarith
  have hsub1 : {t | t0 < t ∧ (x t, y t) ≠ (xh t, yh t)} ⊆ {t | t0 < t ∧ δ t < 0} :=
    fun t ht => ⟨ht.1, hlt t ht.1 ht.2⟩
  have hN : volume {t | t0 < t ∧ (x t, y t) ≠ (xh t, yh t)} = 0 := measure_mono_null hsub1 hnull
  have hsub2 : {t | t0 < t ∧ x t ≠ xh t} ⊆ {t | t0 < t ∧ (x t, y t) ≠ (xh t, yh t)} :=
    fun t ht => ⟨ht.1, fun h => ht.2 (by simp only [Prod.mk.injEq] at h; exact h.1)⟩
  have hxeq := infHorizon_eq_of_null hc.cont hh.cont (by rw [hc.init, hh.init])
    (measure_mono_null hsub2 hN)
  refine ⟨hxeq, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hae : ∀ᵐ t ∂volume, t ∉ {t | t0 < t ∧ (x t, y t) ≠ (xh t, yh t)} :=
    measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [hae] with t ht hti
  simp only [not_and, not_not] at ht
  exact (Prod.mk.injEq _ _ _ _ ▸ ht hti).2

/-- Acemoglu, MS p. 278: Arrow's maximised Hamiltonian `M(t, x) = sup_y [f + λ(t) g](t, x, y)`. -/
noncomputable def infHorizonArrowM (f g : ℝ → ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (t z : ℝ) : ℝ :=
  sSup (range fun y => f t z y + lam t * g t z y)

/-- Arrow's pointwise inequality: `δ(t) ≤ 0`, and `< 0` where the states differ when `M(t, ·)` is
strictly concave. -/
theorem infHorizon_arrow_remainder {xh yh x y lam Hx : ℝ → ℝ} {t : ℝ}
    (hbdd : ∀ z, BddAbove (range fun w => f t z w + lam t * g t z w))
    (hmax : ∀ w, f t (xh t) w + lam t * g t (xh t) w ≤
      f t (xh t) (yh t) + lam t * g t (xh t) (yh t))
    (hM : ConcaveOn ℝ univ (infHorizonArrowM f g lam t))
    (hHx : HasDerivAt (fun z => f t z (yh t) + lam t * g t z (yh t)) (Hx t) (xh t)) :
    infHorizonRemainder f g lam Hx xh yh x y t ≤ 0 ∧
      (StrictConcaveOn ℝ univ (infHorizonArrowM f g lam t) → x t ≠ xh t →
        infHorizonRemainder f g lam Hx xh yh x y t < 0) := by
  have hle : ∀ z w, f t z w + lam t * g t z w ≤ infHorizonArrowM f g lam t z :=
    fun z w => le_csSup (hbdd z) ⟨w, rfl⟩
  have heq : infHorizonArrowM f g lam t (xh t) =
      f t (xh t) (yh t) + lam t * g t (xh t) (yh t) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨yh t, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hmax w
  have hsup := infHorizon_arrow_supergradient hM (fun z => hle z (yh t)) heq hHx (x t)
  refine ⟨?_, fun hstrict hne => ?_⟩
  · simp only [infHorizonRemainder]
    linarith [hle (x t) (y t)]
  · set m := (1 / 2 : ℝ) * xh t + (1 / 2 : ℝ) * x t with hm
    have h1 := hstrict.2 (mem_univ (xh t)) (mem_univ (x t)) hne.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    have h2 := infHorizon_arrow_supergradient hM (fun z => hle z (yh t)) heq hHx m
    rw [← hm] at h1
    simp only [infHorizonRemainder]
    have : m - xh t = (1 / 2) * (x t - xh t) := by rw [hm]; ring
    rw [this] at h2
    linarith [hle (x t) (y t)]

/-- Acemoglu, Theorem 7.12 (Arrow's sufficient conditions for infinite horizon), MS p. 278. Let
`ŷ(t)` maximise `H(t, x̂(t), ·, λ(t))` (the maximum principle), let `M(t, ·)` (finite) be concave,
`H(t, ·, ŷ(t))` have derivative `H_x(t)` at `x̂(t)` and `λ̇ = −H_x` off a countable set. Then every
admissible competitor with `liminf λ(T)(x̂(T) − x̃(T)) ≤ 0` does no better. -/
theorem theorem_7_12 {xh yh lam Hx : ℝ → ℝ} (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hbdd : ∀ t, t0 < t → ∀ z, BddAbove (range fun w => f t z w + lam t * g t z w))
    (hmax : ∀ t, t0 < t → ∀ w, f t (xh t) w + lam t * g t (xh t) w ≤
      f t (xh t) (yh t) + lam t * g t (xh t) (yh t))
    (hM : ∀ t, t0 < t → ConcaveOn ℝ univ (infHorizonArrowM f g lam t))
    (hHxd : ∀ t, t0 < t →
      HasDerivAt (fun z => f t z (yh t) + lam t * g t z (yh t)) (Hx t) (xh t))
    (hlamc : ContinuousOn lam (Ici t0))
    (h735 : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume t0 T)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (htvc : ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) :
    infHorizonPayoff f t0 x y ≤ infHorizonPayoff f t0 xh yh := by
  have := infHorizon_payoff_le_of_remainder (c := 0) hh hc hlamc h735 hHx ?_ htvc
  · linarith
  filter_upwards [eventually_ge_atTop t0] with T hT
  exact infHorizon_integral_nonpos hT countable_empty fun t ht _ =>
    (infHorizon_arrow_remainder (hbdd t ht) (hmax t ht) (hM t ht) (hHxd t ht)).1

/-- Acemoglu, Theorem 7.12, MS p. 278: optimality when the transversality condition holds against
every admissible competitor. -/
theorem theorem_7_12_optimal {xh yh lam Hx : ℝ → ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hbdd : ∀ t, t0 < t → ∀ z, BddAbove (range fun w => f t z w + lam t * g t z w))
    (hmax : ∀ t, t0 < t → ∀ w, f t (xh t) w + lam t * g t (xh t) w ≤
      f t (xh t) (yh t) + lam t * g t (xh t) (yh t))
    (hM : ∀ t, t0 < t → ConcaveOn ℝ univ (infHorizonArrowM f g lam t))
    (hHxd : ∀ t, t0 < t →
      HasDerivAt (fun z => f t z (yh t) + lam t * g t z (yh t)) (Hx t) (xh t))
    (hlamc : ContinuousOn lam (Ici t0))
    (h735 : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume t0 T)
    (htvc : ∀ x y, InfHorizonAdmissible f g t0 x0 x1 x y →
      ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) :
    InfHorizonOptimal f g t0 x0 x1 xh yh :=
  ⟨hh, fun x y hc => theorem_7_12 hh hbdd hmax hM hHxd hlamc h735 hHx hc (htvc x y hc)⟩

/-- Acemoglu, Theorem 7.12, corrected uniqueness: if `M(t, ·)` is strictly concave, any admissible
pair satisfying the transversality condition and doing at least as well has the same state path
on `[t₀, ∞)`. (The control need not be unique: `theorem_7_12_strict_control_not_unique`.) -/
theorem theorem_7_12_unique_state {xh yh lam Hx : ℝ → ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hbdd : ∀ t, t0 < t → ∀ z, BddAbove (range fun w => f t z w + lam t * g t z w))
    (hmax : ∀ t, t0 < t → ∀ w, f t (xh t) w + lam t * g t (xh t) w ≤
      f t (xh t) (yh t) + lam t * g t (xh t) (yh t))
    (hM : ∀ t, t0 < t → StrictConcaveOn ℝ univ (infHorizonArrowM f g lam t))
    (hHxd : ∀ t, t0 < t →
      HasDerivAt (fun z => f t z (yh t) + lam t * g t z (yh t)) (Hx t) (xh t))
    (hlamc : ContinuousOn lam (Ici t0))
    (h735 : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt lam (-Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume t0 T)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible f g t0 x0 x1 x y)
    (htvc : ∀ ε > 0, ∃ᶠ T in atTop, lam T * (xh T - x T) ≤ ε)
    (hge : infHorizonPayoff f t0 xh yh ≤ infHorizonPayoff f t0 x y) :
    ∀ t, t0 ≤ t → x t = xh t := by
  have hrem := fun t (ht : t0 < t) => infHorizon_arrow_remainder (x := x) (y := y)
    (hbdd t ht) (hmax t ht) (hM t ht).concaveOn (hHxd t ht)
  have hnull : volume {t | t0 < t ∧ infHorizonRemainder f g lam Hx xh yh x y t < 0} = 0 := by
    by_contra hpos
    obtain ⟨c, hc0, hcev⟩ := infHorizon_integral_neg_of_pos_measure
      (fun T hT => infHorizonRemainder_intervalIntegrable hh hc hlamc hHx hT) countable_empty
      (fun t ht _ => (hrem t ht).1) (pos_iff_ne_zero.2 hpos)
    have := infHorizon_payoff_le_of_remainder hh hc hlamc h735 hHx hcev htvc
    linarith
  have hsub : {t | t0 < t ∧ x t ≠ xh t} ⊆
      {t | t0 < t ∧ infHorizonRemainder f g lam Hx xh yh x y t < 0} :=
    fun t ht => ⟨ht.1, (hrem t ht.1).2 (hM t ht.1) ht.2⟩
  exact infHorizon_eq_of_null hc.cont hh.cont (by rw [hc.init, hh.init])
    (measure_mono_null hsub hnull)

/-- With `f = 0` every admissible pair has payoff `0`. -/
theorem infHorizonPayoff_zero_flow {t0 : ℝ} (x y : ℝ → ℝ) :
    infHorizonPayoff (fun _ _ _ => (0 : ℝ)) t0 x y = 0 :=
  infHorizonPayoff_eq_of_tendsto (by simp)

/-- With `g = 0` the state of an admissible pair is constant. -/
theorem infHorizon_state_const_of_g_zero {f : ℝ → ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonAdmissible f (fun _ _ _ => 0) t0 x0 x1 x y) (t : ℝ) (ht : t0 ≤ t) :
    x t = x0 := by
  obtain ⟨S, hS, hd⟩ := h.deriv
  have hsub : uIcc t0 t ⊆ Ici t0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have := integral_eq_of_hasDerivAt_off_countable x (fun _ => (0 : ℝ)) hS (h.cont.mono hsub)
    (fun s hs => by
      rw [min_eq_left ht, max_eq_right ht] at hs
      exact hd s hs.1.1 hs.2) (by simp)
  simp only [intervalIntegral.integral_zero] at this
  linarith [h.init]

/-- The constant pair `(c, y)` is admissible when `g = 0`, the flow is continuous and its payoff
converges. -/
theorem infHorizon_admissible_g_zero {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hf : Continuous fun t => f t x0 (y t))
    (hconv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t x0 (y t)) atTop (𝓝 W)) (hx1 : x1 ≤ x0) :
    InfHorizonAdmissible f (fun _ _ _ => 0) t0 x0 x1 (fun _ => x0) y :=
  InfHorizonAdmissible.of_continuous rfl continuousOn_const
    (fun _ _ => by simpa using hasDerivAt_const _ x0) hf continuous_const
    (fun ε hε => Eventually.of_forall fun _ => by linarith) hconv

/-- Acemoglu, Theorem 7.11 as printed, MS p. 278: the conditions make `(x̂, ŷ)` the **unique**
global maximum (stated with the transversality condition `lim λ(x̂ − x̃) ≤ 0` against every
admissible competitor, and with `f`, `g` continuously differentiable). -/
def printedTheorem_7_11 : Prop :=
  ∀ (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) (xh yh lam : ℝ → ℝ) (L : ℝ → ℝ × ℝ →L[ℝ] ℝ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
    InfHorizonAdmissible f g t0 x0 x1 xh yh →
    (∀ t, t0 < t → ConcaveOn ℝ univ (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2)) →
    (∀ t, t0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2) (L t) (xh t, yh t)) →
    (∀ t, t0 < t → L t (0, 1) = 0) →
    (∀ t, t0 ≤ t → HasDerivAt lam (-(L t (1, 0))) t) →
    (∀ x y, InfHorizonAdmissible f g t0 x0 x1 x y →
      ∀ ε > 0, ∀ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) →
    InfHorizonOptimal f g t0 x0 x1 xh yh ∧
      ∀ x y, InfHorizonOptimal f g t0 x0 x1 x y → ∀ t, t0 ≤ t → x t = xh t ∧ y t = yh t

/-- The zero problem `f = g = 0`: every admissible pair is optimal. -/
theorem infHorizon_zero_problem_optimal (y : ℝ → ℝ) :
    InfHorizonOptimal (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 0) 0 0 0 (fun _ => 0) y :=
  ⟨infHorizon_admissible_g_zero (by fun_prop) ⟨0, by simp⟩ le_rfl, fun x' y' _ => by
    rw [infHorizonPayoff_zero_flow, infHorizonPayoff_zero_flow]⟩

/-- Acemoglu, Theorem 7.11, MS p. 278: the printed uniqueness claim is false. With `f = g = 0`,
`λ = 0`, every hypothesis holds at `(x̂, ŷ) = (0, 0)`, but `(0, 1)` is optimal too. -/
theorem theorem_7_11_printed_false : ¬ printedTheorem_7_11 := by
  intro h
  have := (h (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) contDiff_const contDiff_const (infHorizon_zero_problem_optimal _).1
    (fun _ _ => by simpa using concaveOn_const (𝕜 := ℝ) (0 : ℝ) convex_univ)
    (fun _ _ => by simpa using hasFDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ)))
    (fun _ _ => rfl) (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun _ _ _ ε hε => Eventually.of_forall fun _ => by simp; linarith)).2 (fun _ => 0)
    (fun _ => 1) (infHorizon_zero_problem_optimal _) 0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.12 as printed, MS p. 278: conditions (7.34)–(7.36), concavity of
`M(t, ·)` and `lim λ(x̂ − x̃) ≤ 0` make `(x̂, ŷ)` the **unique** global maximum. -/
def printedTheorem_7_12 : Prop :=
  ∀ (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) (xh yh lam : ℝ → ℝ) (L : ℝ → ℝ × ℝ →L[ℝ] ℝ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
    InfHorizonAdmissible f g t0 x0 x1 xh yh →
    (∀ t, t0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + lam t * g t p.1 p.2) (L t) (xh t, yh t)) →
    (∀ t, t0 < t → L t (0, 1) = 0) →
    (∀ t, t0 ≤ t → HasDerivAt lam (-(L t (1, 0))) t) →
    (∀ t, t0 < t → ConcaveOn ℝ univ (infHorizonArrowM f g lam t)) →
    (∀ x y, InfHorizonAdmissible f g t0 x0 x1 x y →
      ∀ ε > 0, ∀ᶠ T in atTop, lam T * (xh T - x T) ≤ ε) →
    InfHorizonOptimal f g t0 x0 x1 xh yh ∧
      ∀ x y, InfHorizonOptimal f g t0 x0 x1 x y → ∀ t, t0 ≤ t → x t = xh t ∧ y t = yh t

/-- Acemoglu, Theorem 7.12, MS p. 278: the printed uniqueness claim is false (`f = g = 0`). -/
theorem theorem_7_12_printed_false : ¬ printedTheorem_7_12 := by
  intro h
  have hM : ∀ t z, infHorizonArrowM (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 0) (fun _ => 0) t z = 0 :=
    fun t z => by simp [infHorizonArrowM]
  have := (h (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) contDiff_const contDiff_const (infHorizon_zero_problem_optimal _).1
    (fun _ _ => by simpa using hasFDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ)))
    (fun _ _ => rfl) (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t _ => by
      have : infHorizonArrowM (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 0) (fun _ => 0) t =
          fun _ => 0 := funext (hM t)
      rw [this]
      exact concaveOn_const _ convex_univ)
    (fun _ _ _ ε hε => Eventually.of_forall fun _ => by simp; linarith)).2 (fun _ => 0)
    (fun _ => 1) (infHorizon_zero_problem_optimal _) 0 le_rfl
  norm_num at this

/-- Acemoglu, Theorems 7.5, 7.8, 7.12, 7.16 (survey error 6): strict concavity of `M` in `x` does
not make the optimal control unique. For `f = −x²`, `g = 0`, `x₀ = 0`, `M(t, x) = −x²` is
strictly concave, and both `y ≡ 0` and `y ≡ 1` are optimal. -/
theorem theorem_7_12_strict_control_not_unique :
    (∀ t, StrictConcaveOn ℝ univ (infHorizonArrowM (fun _ z _ => -z ^ 2) (fun _ _ _ => 0)
      (fun _ => 0) t)) ∧
    InfHorizonOptimal (fun _ z _ => -z ^ 2) (fun _ _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => 0) ∧
    InfHorizonOptimal (fun _ z _ => -z ^ 2) (fun _ _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => 1) := by
  have hM : ∀ t, infHorizonArrowM (fun _ z _ => -z ^ 2) (fun _ _ _ => 0) (fun _ => 0) t =
      fun z => -z ^ 2 := fun t => funext fun z => by simp [infHorizonArrowM]
  have hpay : ∀ x y, InfHorizonAdmissible (fun _ z _ => -z ^ 2) (fun _ _ _ => 0) 0 0 0 x y →
      infHorizonPayoff (fun _ z _ => -z ^ 2) 0 x y = 0 := by
    intro x y hxy
    refine infHorizonPayoff_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [uIcc_of_le hT] at ht
      simp [infHorizon_state_const_of_g_zero hxy t ht.1])]
    simp
  have hadm : ∀ c : ℝ, InfHorizonAdmissible (fun _ z _ => -z ^ 2) (fun _ _ _ => 0) 0 0 0
      (fun _ => 0) (fun _ => c) :=
    fun c => infHorizon_admissible_g_zero (by fun_prop) ⟨0, by simp⟩ le_rfl
  refine ⟨fun t => ?_, ⟨hadm 0, fun x y h => by rw [hpay x y h, hpay _ _ (hadm 0)]⟩,
    ⟨hadm 1, fun x y h => by rw [hpay x y h, hpay _ _ (hadm 1)]⟩⟩
  rw [hM t]
  have := StrictConvexOn.neg (Even.strictConvexOn_pow (n := 2) (by decide) (by norm_num))
  exact this

end InfHorizonSufficiency

end Acemoglu.OptimalControl
