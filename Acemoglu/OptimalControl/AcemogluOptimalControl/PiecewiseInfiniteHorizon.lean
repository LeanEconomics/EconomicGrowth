/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.PiecewiseNecessity
import AcemogluOptimalControl.InfiniteHorizon

/-! # Halkin's maximum principle: vector states and piecewise-continuous controls

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.9 (MS p. 276), corrected with the
abnormal multiplier (Halkin 1974), in the book's class of locally piecewise-continuous controls and
for a state in a finite-dimensional space.

* `PiecewiseInfAdmissible`, `PiecewiseInfOptimal`: the infinite-horizon problem (7.28)–(7.30) from
  `(t₀, x₀)`, with terminal constraints `lim inf ⟪Bᵢ, x(t)⟫ ≥ bᵢ` for any family `(Bᵢ, bᵢ)` (the
  book's `lim x ≥ x₁` is `E = ℝ`, `B = 1`; no constraint is the empty family).
* `caratheodory_exists_global`, `caratheodory_unique`: linear costate equations on `[0, ∞)`.
* `piecewiseInf_restrict`: the restriction of an optimal pair to `[0, T]` is optimal for the
  fixed-endpoint problem.
* `PiecewiseInfMaxPrinciple`, `theorem_7_9_piecewise_zero`, `theorem_7_9_piecewise`: the theorem
  from `t₀ = 0` and from any `t₀`: `λ₀ ∈ {0, 1}`, `(λ₀, λ(t₀)) ≠ 0`, `λ̇ = −D_x H` off the jumps,
  and the maximum condition at every one-sided limit of `ŷ`.
* `theorem_7_9_piecewise_real`: the scalar form, from `InfHorizonOptimal` (optimality among all
  controls with integrable payoff) and a locally piecewise-continuous optimal control.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section CaratheodoryGlobal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniqueness for `w(t) = z₀ + ∫₀ᵗ H(s, w)` with `H` Lipschitz in the state. -/
theorem caratheodory_unique {H : ℝ → V → V} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hl : ∀ t ∈ Icc 0 T, ∀ w w', ‖H t w - H t w'‖ ≤ K * ‖w - w'‖)
    (hint : ∀ w : ℝ → V, ContinuousOn w (Icc 0 T) →
      PiecewiseCont (fun t => H t (w t)) 0 T) {z0 : V} {w w' : ℝ → V}
    (hw : ContinuousOn w (Icc 0 T)) (hw' : ContinuousOn w' (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, w t = z0 + ∫ s in (0 : ℝ)..t, H s (w s))
    (h' : ∀ t ∈ Icc 0 T, w' t = z0 + ∫ s in (0 : ℝ)..t, H s (w' s)) :
    ∀ t ∈ Icc 0 T, w t = w' t := by
  have hd : ContinuousOn (fun t => ‖w t - w' t‖) (Icc 0 T) := (hw.sub hw').norm
  have hg := integral_gronwall (a := 0) hT hd (fun _ _ => norm_nonneg _) le_rfl hK
    fun t ht => by
      have h1 := ((hint w hw).mono le_rfl ht.2).intervalIntegrable ht.1
      have h2 := ((hint w' hw').mono le_rfl ht.2).intervalIntegrable ht.1
      rw [h t ht, h' t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h2,
        zero_add, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => hl s ⟨hs.1.le, hs.2.trans ht.2⟩ _ _) ?_
      exact (((piecewiseCont_of_continuousOn hd).mono le_rfl ht.2).intervalIntegrable
        ht.1).const_mul K
  intro t ht
  have := hg t ht
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Existence on `[0, ∞)` for a right-hand side that is Lipschitz in the state on every bounded
interval and piecewise continuous in time. -/
theorem caratheodory_exists_global [CompleteSpace V] {H : ℝ → V → V}
    (hl : ∀ T, 0 ≤ T → ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ w w', ‖H t w - H t w'‖ ≤ K * ‖w - w'‖)
    (hint : ∀ T, 0 ≤ T → ∀ w : ℝ → V, ContinuousOn w (Icc 0 T) →
      PiecewiseCont (fun t => H t (w t)) 0 T) (z0 : V) :
    ∃ w : ℝ → V, ContinuousOn w (Ici 0) ∧
      ∀ t, 0 ≤ t → w t = z0 + ∫ s in (0 : ℝ)..t, H s (w s) := by
  have hex : ∀ n : ℕ, ∃ w : ℝ → V, Continuous w ∧
      ∀ t ∈ Icc 0 (n : ℝ), w t = z0 + ∫ s in (0 : ℝ)..t, H s (w s) := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨K, hK, hlK⟩ := hl n hn
    exact caratheodory_exists hn hK hlK
      (fun w hw => (hint n hn w hw.continuousOn).intervalIntegrable hn) z0
  choose W hWc hW using hex
  have huniq : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc 0 (n : ℝ), W n t = W m t := by
    intro n m hnm
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨K, hK, hlK⟩ := hl n hn
    refine caratheodory_unique hn hK hlK (hint n hn) (hWc n).continuousOn (hWc m).continuousOn
      (hW n) fun t ht => hW m t ⟨ht.1, ht.2.trans (Nat.cast_le.2 hnm)⟩
  have hglob : ∀ n : ℕ, ∀ t ∈ Icc 0 (n : ℝ), W ⌈t⌉₊ t = W n t := fun n t ht =>
    huniq _ _ (Nat.ceil_le.2 ht.2) t ⟨ht.1, Nat.le_ceil t⟩
  refine ⟨fun t => W ⌈t⌉₊ t, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    have h1 : ContinuousWithinAt (W n) (Ici 0) t := (hWc n).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (hglob n t ⟨ht, hn.le⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)]
      with s hs hs' using hglob n s ⟨hs, le_of_lt hs'⟩
  · have ht' : t ∈ Icc 0 ((⌈t⌉₊ : ℕ) : ℝ) := ⟨ht, Nat.le_ceil t⟩
    refine (hW _ t ht').trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    change H s (W ⌈t⌉₊ s) = H s (W ⌈s⌉₊ s)
    rw [hglob ⌈t⌉₊ s ⟨hs.1, hs.2.trans ht'.2⟩]

/-- The costate equation `λ̇ = −(λ₀ α(t) + A(t) λ)` on `[0, ∞)`, `α` and `A` locally piecewise
continuous: its solutions are `λ(t) = X(t)(λ₀, λ(0))` for one operator-valued `X`. -/
theorem piecewise_costate_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α : ℝ → E} {A : ℝ → E →L[ℝ] E} (hα : ∀ T, PiecewiseCont α 0 T)
    (hA : ∀ T, PiecewiseCont A 0 T) :
    ∃ X : ℝ → (ℝ × E →L[ℝ] E), ContinuousOn X (Ici 0) ∧ X 0 = ContinuousLinearMap.snd ℝ ℝ E ∧
      (∀ q t, 0 < t → ContinuousAt α t → ContinuousAt A t →
        HasDerivAt (fun t => X t q) (-(q.1 • α t + A t (X t q))) t) ∧
      ∀ T, 0 ≤ T → ∀ (lam0 : ℝ) (lam : ℝ → E), ContinuousOn lam (Icc 0 T) →
        (∃ S : Finset ℝ, ∀ t ∈ Ioo 0 T, t ∉ S →
          HasDerivAt lam (-(lam0 • α t + A t (lam t))) t) →
        ∀ t ∈ Icc 0 T, lam t = X t (lam0, lam 0) := by
  set Hop : ℝ → (ℝ × E →L[ℝ] E) → (ℝ × E →L[ℝ] E) := fun s X =>
    -((ContinuousLinearMap.fst ℝ ℝ E).smulRight (α s) + (A s).comp X) with hHop
  have hsm : Continuous fun v : E => (ContinuousLinearMap.fst ℝ ℝ E).smulRight v :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E) (ContinuousLinearMap.fst ℝ ℝ E)).continuous
  have hopc : Continuous fun p : E × (E →L[ℝ] E) × (ℝ × E →L[ℝ] E) =>
      -((ContinuousLinearMap.fst ℝ ℝ E).smulRight p.1 + p.2.1.comp p.2.2) :=
    ((hsm.comp continuous_fst).add (by fun_prop)).neg
  have hHpc : ∀ T, 0 ≤ T → ∀ w : ℝ → (ℝ × E →L[ℝ] E), ContinuousOn w (Icc 0 T) →
      PiecewiseCont (fun t => Hop t (w t)) 0 T := fun T _ w hw =>
    ((hα T).prod ((hA T).prod (piecewiseCont_of_continuousOn hw))).comp hopc
  obtain ⟨X, hXc, hX⟩ := caratheodory_exists_global (H := Hop) (fun T _ => by
      obtain ⟨K, hK, hKb⟩ := (hA T).bounded
      refine ⟨K, hK, fun t ht w w' => ?_⟩
      have : Hop t w - Hop t w' = -((A t).comp (w - w')) := by
        simp only [hHop, ContinuousLinearMap.comp_sub]; abel
      rw [this, norm_neg]
      exact ((A t).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hKb t ht) (norm_nonneg _)))
    hHpc (ContinuousLinearMap.snd ℝ ℝ E)
  have hHoppc : ∀ T, 0 ≤ T → PiecewiseCont (fun t => Hop t (X t)) 0 T := fun T hT =>
    hHpc T hT X (hXc.mono Icc_subset_Ici_self)
  have hopq : ∀ s X' (q : ℝ × E), Hop s X' q = -(q.1 • α s + A s (X' q)) := fun s X' q => by
    simp [hHop]
  have hXq : ∀ q : ℝ × E, ∀ t, 0 ≤ t →
      X t q = q.2 + ∫ s in (0 : ℝ)..t, -(q.1 • α s + A s (X s q)) := by
    intro q t ht
    have h1 := ContinuousLinearMap.intervalIntegral_apply
      ((hHoppc t ht).intervalIntegrable ht) q
    rw [hX t ht, add_apply, h1]
    simp only [hopq]
    rfl
  refine ⟨X, hXc, by simpa using hX 0 le_rfl, fun q t ht hαt hAt => ?_,
    fun T hT lam0 lam hlam hS => ?_⟩
  · have hXct : ContinuousAt X t := hXc.continuousAt (Ici_mem_nhds ht)
    have hpc : PiecewiseCont (fun s => -(q.1 • α s + A s (X s q))) 0 (t + 1) := by
      have := (hHoppc (t + 1) (by linarith)).comp (h := fun L : ℝ × E →L[ℝ] E => L q)
        (by fun_prop)
      simpa only [hopq] using this
    have hd := (piecewise_hasDerivAt_integral hpc ⟨ht, by linarith⟩
      (by fun_prop)).const_add q.2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using hXq q s (le_of_lt hs)
  · obtain ⟨K, hK, hKb⟩ := (hA T).bounded
    have hpc : ∀ w : ℝ → E, ContinuousOn w (Icc 0 T) →
        PiecewiseCont (fun t => -(lam0 • α t + A t (w t))) 0 T := fun w hw =>
      ((hα T).prod ((hA T).prod (piecewiseCont_of_continuousOn hw))).comp
        (h := fun p : E × (E →L[ℝ] E) × E => -(lam0 • p.1 + p.2.1 p.2.2)) (by fun_prop)
    refine caratheodory_unique (H := fun t l => -(lam0 • α t + A t l)) hT hK
      (fun t ht w w' => ?_) hpc (z0 := lam 0) hlam
      ((hXc.mono Icc_subset_Ici_self).clm_apply continuousOn_const) (fun t ht => ?_)
      fun t ht => hXq (lam0, lam 0) t ht.1
    · have : -(lam0 • α t + A t w) - -(lam0 • α t + A t w') = -(A t (w - w')) := by
        rw [map_sub]; abel
      rw [this, norm_neg]
      exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hKb t ht) (norm_nonneg _))
    · obtain ⟨S, hS⟩ := hS
      rw [piecewise_integral_eq_sub (hpc lam hlam) hlam (S := S) hS ht]
      abel

end CaratheodoryGlobal

section PiecewiseInfiniteHorizon

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]

section PiecewiseInfAdmissibleDef

variable (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E) (Y : ℝ → Set F)
  (B : ι → E) (b : ι → ℝ) (t0 : ℝ) (x0 : E) (x : ℝ → E) (y : ℝ → F)

/-- Acemoglu, (7.28)–(7.30), MS pp. 273–274, vector states: an admissible pair from `(t₀, x₀)`
whose control is piecewise continuous on every bounded interval. Terminal constraints:
`lim inf ⟪Bᵢ, x(t)⟫ ≥ bᵢ`. The payoff converges. -/
structure PiecewiseInfAdmissible : Prop where
  ctrl : ∀ T, PiecewiseCont y t0 T
  mem : ∀ t, t0 ≤ t → y t ∈ Y t
  init : x t0 = x0
  cont : ContinuousOn x (Ici t0)
  deriv : ∀ T, ∃ S : Finset ℝ, ∀ t ∈ Ioo t0 T, t ∉ S → HasDerivAt x (g t (x t) (y t)) t
  limGe : ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, b i - ε ≤ inner ℝ (B i) (x t)
  conv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W)

end PiecewiseInfAdmissibleDef

/-- An optimal pair: admissible, and its payoff `lim ∫_{t₀}^T f` is at least that of every
admissible pair with a locally piecewise-continuous control. -/
def PiecewiseInfOptimal (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E) (Y : ℝ → Set F) (B : ι → E)
    (b : ι → ℝ) (t0 : ℝ) (x0 : E) (xh : ℝ → E) (yh : ℝ → F) : Prop :=
  PiecewiseInfAdmissible f g Y B b t0 x0 xh yh ∧
    ∀ x y W Wh, PiecewiseInfAdmissible f g Y B b t0 x0 x y →
      Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W) →
      Tendsto (fun T => ∫ t in t0..T, f t (xh t) (yh t)) atTop (𝓝 Wh) → W ≤ Wh

variable {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F} {B : ι → E} {b : ι → ℝ}
  {x0 : E} {xh : ℝ → E} {yh : ℝ → F}

/-- **Restriction to a finite horizon**: an optimal pair of the infinite-horizon problem is
optimal on `[0, T]` for the fixed endpoint `x(T) = x̂(T)`. -/
theorem piecewiseInf_restrict (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hopt : PiecewiseInfOptimal f g Y B b 0 x0 xh yh) {T : ℝ} (hT : 0 ≤ T) :
    PiecewiseAdmissible g Y x0 T xh yh ∧ ∀ x y, PiecewiseAdmissible g Y x0 T x y →
      x T = xh T → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  classical
  obtain ⟨hh, hmax⟩ := hopt
  refine ⟨⟨hh.ctrl T, fun t ht => hh.mem t ht.1, hh.init, hh.cont.mono Icc_subset_Ici_self,
    hh.deriv T⟩, fun x y hxy hxT => ?_⟩
  set X : ℝ → E := fun t => if t ≤ T then x t else xh t with hX
  set Yc : ℝ → F := fun t => if t ≤ T then y t else yh t with hYc
  have hXl : ∀ t ≤ T, X t = x t := fun t ht => ite_eq_left ht
  have hYl : ∀ t ≤ T, Yc t = y t := fun t ht => ite_eq_left ht
  have hXg : ∀ t, T < t → X t = xh t := fun t ht => ite_eq_right (not_le.2 ht)
  have hYg : ∀ t, T < t → Yc t = yh t := fun t ht => ite_eq_right (not_le.2 ht)
  have hXg' : ∀ t, T ≤ t → X t = xh t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hXl T le_rfl, hxT]
    · exact hXg t h
  have hXc : ContinuousOn X (Ici 0) := by
    have hIci : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := (Icc_union_Ici_eq_Ici hT).symm
    rw [hIci]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact hxy.cont.congr fun t ht => hXl t ht.2
    · exact (hh.cont.mono (Ici_subset_Ici.2 hT)).congr fun t ht => hXg' t ht
  have hYpc : ∀ T', PiecewiseCont Yc 0 T' := by
    intro T'
    have h1 : PiecewiseCont Yc 0 (max T T') :=
      hxy.ctrl.glue ((hh.ctrl (max T T')).mono hT le_rfl)
    exact h1.mono le_rfl (le_max_right _ _)
  have hint : ∀ {x : ℝ → E} {y : ℝ → F}, ContinuousOn x (Ici 0) → (∀ T, PiecewiseCont y 0 T) →
      ∀ T', 0 ≤ T' → IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 T' :=
    fun hx hy T' hT' => (piecewiseCont_field hf (hx.mono Icc_subset_Ici_self)
      (hy T')).intervalIntegrable hT'
  -- the payoffs differ by a constant after `T`
  have hdiff : ∀ T', T ≤ T' → ∫ t in (0 : ℝ)..T', f t (X t) (Yc t) =
      (∫ t in (0 : ℝ)..T', f t (xh t) (yh t)) +
        (finiteHorizon_W f T x y - finiteHorizon_W f T xh yh) := by
    intro T' hT'
    have h0 := hT.trans hT'
    have hi1 := hint hXc hYpc T hT
    have hi2 := hi1.symm.trans (hint hXc hYpc T' h0)
    have hj1 := hint hh.cont hh.ctrl T hT
    have hj2 := hj1.symm.trans (hint hh.cont hh.ctrl T' h0)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      ← intervalIntegral.integral_add_adjacent_intervals hj1 hj2]
    have e1 : ∫ t in (0 : ℝ)..T, f t (X t) (Yc t) = finiteHorizon_W f T x y :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hT] at ht
        rw [hXl t ht.2, hYl t ht.2]
    have e2 : ∫ t in T..T', f t (X t) (Yc t) = ∫ t in T..T', f t (xh t) (yh t) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hT'] at ht
      rw [hXg t ht.1, hYg t ht.1]
    rw [e1, e2, finiteHorizon_W, finiteHorizon_W]
    ring
  obtain ⟨Wh, hWh⟩ := hh.conv
  have hWlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T, f t (X t) (Yc t)) atTop
      (𝓝 (Wh + (finiteHorizon_W f T x y - finiteHorizon_W f T xh yh))) := by
    refine (hWh.add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop T] with T' hT' using (hdiff T' hT').symm
  have hadm : PiecewiseInfAdmissible f g Y B b 0 x0 X Yc := by
    refine ⟨hYpc, fun t ht => ?_, by rw [hXl 0 hT, hxy.init], hXc, fun T' => ?_, fun i ε hε => ?_,
      _, hWlim⟩
    · rcases le_or_gt t T with h | h
      · rw [hYl t h]; exact hxy.mem t ⟨ht, h⟩
      · rw [hYg t h]; exact hh.mem t ht
    · obtain ⟨S1, hS1⟩ := hxy.deriv
      obtain ⟨S2, hS2⟩ := hh.deriv T'
      refine ⟨insert T (S1 ∪ S2), fun t ht hts => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hts
      rcases lt_or_gt_of_ne hts.1 with h | h
      · rw [hXl t h.le, hYl t h.le]
        refine (hS1 t ⟨ht.1, h⟩ hts.2.1).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h] with s hs using hXl s (le_of_lt hs)
      · rw [hXg t h, hYg t h]
        refine (hS2 t ht hts.2.2).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h] with s hs using hXg s hs
    · filter_upwards [hh.limGe i ε hε, eventually_gt_atTop T] with t h1 h2
      rw [hXg t h2]
      exact h1
  have := hmax X Yc _ Wh hadm hWlim hWh
  linarith

variable [FiniteDimensional ℝ E] {fx : ℝ → E → F → E →L[ℝ] ℝ} {gx : ℝ → E → F → E →L[ℝ] E}

section PiecewiseInfMaxPrincipleDef

variable (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E)
  (fx : ℝ → E → F → E →L[ℝ] ℝ) (gx : ℝ → E → F → E →L[ℝ] E) (Y : ℝ → Set F) (t0 : ℝ)
  (xh : ℝ → E) (yh : ℝ → F) (lam0 : ℝ) (lam : ℝ → E)

/-- The conditions of Theorem 7.9 on `[t₀, ∞)` for a locally piecewise-continuous `ŷ`, with
`H = λ₀ f + ⟪λ, g⟫`: continuous costate, (7.35) `λ̇ = −D_x H` at the continuity points of `ŷ`, and
the maximum condition at every one-sided limit of `ŷ`. -/
structure PiecewiseInfMaxPrinciple : Prop where
  cont : ContinuousOn lam (Ici t0)
  adj : ∀ t, t0 < t → ContinuousAt yh t → HasDerivAt lam
    (-(lam0 • (InnerProductSpace.toDual ℝ E).symm (fx t (xh t) (yh t)) +
      (gx t (xh t) (yh t)).adjoint (lam t))) t
  max_right : ∀ t, t0 ≤ t → ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) → ∀ v, (∀ᶠ s in 𝓝[>] t, v ∈ Y s) →
    lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v) ≤
      lam0 * f t (xh t) r + inner ℝ (lam t) (g t (xh t) r)
  max_left : ∀ t, t0 < t → ∀ l, Tendsto yh (𝓝[<] t) (𝓝 l) → ∀ v, (∀ᶠ s in 𝓝[<] t, v ∈ Y s) →
    lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v) ≤
      lam0 * f t (xh t) l + inner ℝ (lam t) (g t (xh t) l)

end PiecewiseInfMaxPrincipleDef

/-- **Theorem 7.9 for vector states and piecewise-continuous controls** (Halkin; Acemoglu, MS
p. 276, corrected), from `t₀ = 0`. -/
theorem theorem_7_9_piecewise_zero [ProperSpace F]
    (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)
    (hfx : ∀ t x y, HasFDerivAt (fun x => f t x y) (fx t x y) x)
    (hgx : ∀ t x y, HasFDerivAt (fun x => g t x y) (gx t x y) x)
    (hfxc : Continuous fun p : ℝ × E × F => fx p.1 p.2.1 p.2.2)
    (hgxc : Continuous fun p : ℝ × E × F => gx p.1 p.2.1 p.2.2)
    (hopt : PiecewiseInfOptimal f g Y B b 0 x0 xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam 0 ≠ 0) ∧
      PiecewiseInfMaxPrinciple f g fx gx Y 0 xh yh lam0 lam := by
  classical
  have hh := hopt.1
  have hxT : ∀ T, ContinuousOn xh (Icc 0 T) := fun T => hh.cont.mono Icc_subset_Ici_self
  set α : ℝ → E := fun t => (InnerProductSpace.toDual ℝ E).symm (fx t (xh t) (yh t)) with hα
  set A : ℝ → E →L[ℝ] E := fun t => (gx t (xh t) (yh t)).adjoint with hA
  have hαpc : ∀ T, PiecewiseCont α 0 T := fun T =>
    (piecewiseCont_field hfxc (hxT T) (hh.ctrl T)).comp
      (InnerProductSpace.toDual ℝ E).symm.continuous
  have hApc : ∀ T, PiecewiseCont A 0 T := fun T =>
    (piecewiseCont_field hgxc (hxT T) (hh.ctrl T)).comp ContinuousLinearMap.adjoint.continuous
  have hcts : ∀ t, ContinuousAt xh t → ContinuousAt yh t → ContinuousAt α t ∧ ContinuousAt A t :=
    fun t h1 h2 => ⟨(InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      (hfxc.continuousAt.comp (continuousAt_id.prodMk (h1.prodMk h2))),
      ContinuousLinearMap.adjoint.continuous.continuousAt.comp
      (hgxc.continuousAt.comp (continuousAt_id.prodMk (h1.prodMk h2)))⟩
  obtain ⟨X, hXc, hX0, hXd, hXrep⟩ := piecewise_costate_operator hαpc hApc
  have hrep : ∀ T, 0 ≤ T → ∀ lam0 lam, PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam →
      ∀ t ∈ Icc 0 T, lam t = X t (lam0, lam 0) := by
    intro T hT lam0 lam hP
    obtain ⟨S, hS⟩ := (hh.ctrl T).1
    exact hXrep T hT lam0 lam hP.cont ⟨S, fun s hs hsS => hP.adj s hs (hS s hs hsS)⟩
  -- the maximum conditions, closed in `q = (λ₀, λ(0))`
  set Mx : ℝ → F → F → ℝ × E → Prop := fun t r v q =>
    q.1 * f t (xh t) v + inner ℝ (X t q) (g t (xh t) v) ≤
      q.1 * f t (xh t) r + inner ℝ (X t q) (g t (xh t) r) with hMx
  have hMxc : ∀ t r v, IsClosed {q | Mx t r v q} := fun t r v => by
    simp only [hMx]
    exact isClosed_le (by fun_prop) (by fun_prop)
  set Good : ℝ → ℝ × E → Prop := fun T q =>
    (∀ t ∈ Ico 0 T, ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) → ∀ v, (∀ᶠ s in 𝓝[>] t, v ∈ Y s) →
      Mx t r v q) ∧
    ∀ t ∈ Ioc 0 T, ∀ r, Tendsto yh (𝓝[<] t) (𝓝 r) → ∀ v, (∀ᶠ s in 𝓝[<] t, v ∈ Y s) →
      Mx t r v q with hGood
  have hGc : ∀ T, IsClosed {q | Good T q} := fun T => by
    simp only [hGood, ofPred_and, ofPred_forall]
    refine IsClosed.inter ?_ ?_ <;>
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun r =>
      isClosed_iInter fun _ => isClosed_iInter fun v => isClosed_iInter fun _ => hMxc t r v
  set Kn : ℕ → Set (ℝ × E) := fun n => Metric.sphere 0 1 ∩ {q | 0 ≤ q.1} ∩ {q | Good (n + 1) q}
    with hKn
  have hKcl : ∀ n, IsClosed (Kn n) := fun n =>
    (Metric.isClosed_sphere.inter (isClosed_le continuous_const continuous_fst)).inter (hGc _)
  have hKmono : ∀ n, Kn (n + 1) ⊆ Kn n := by
    rintro n q ⟨hq, h1, h2⟩
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact ⟨hq, fun t ht => h1 t ⟨ht.1, ht.2.trans_le hle⟩,
      fun t ht => h2 t ⟨ht.1, ht.2.trans hle⟩⟩
  have hKne : ∀ n, (Kn n).Nonempty := by
    intro n
    have hT : (0 : ℝ) ≤ n + 1 := by positivity
    obtain ⟨hadm, hoptT⟩ := piecewiseInf_restrict hf hopt hT
    obtain ⟨lam0, lam, h01, hnt, -, hP⟩ := piecewise_maxPrinciple hf hg hfx hgx hfxc hgxc hT
      (ContinuousLinearMap.id ℝ E) hadm fun x y hxy hC => hoptT x y hxy hC
    have hr := hrep _ hT lam0 lam hP
    have hl0 : 0 ≤ lam0 := by rcases h01 with h | h <;> simp [h]
    have hq0 : (lam0, lam 0) ≠ 0 := by
      intro h0
      have h1 : lam0 = 0 := congrArg Prod.fst h0
      rcases hnt with h | h
      · exact h h1
      · exact h (by rw [hr _ ⟨hT, le_rfl⟩, h0, map_zero])
    have hN : 0 < ‖(lam0, lam 0)‖ := norm_pos_iff.2 hq0
    have hP' := hP.const_smul (inv_nonneg.2 hN.le)
    have hXs : ∀ t ∈ Icc (0 : ℝ) (n + 1), X t (‖(lam0, lam 0)‖⁻¹ • (lam0, lam 0)) =
        ‖(lam0, lam 0)‖⁻¹ • lam t := fun t ht => by rw [map_smul, hr t ht]
    refine ⟨‖(lam0, lam 0)‖⁻¹ • (lam0, lam 0), ⟨?_, ?_⟩, fun t ht r hr' v hv => ?_,
      fun t ht r hr' v hv => ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    · change 0 ≤ ‖(lam0, lam 0)‖⁻¹ * lam0
      positivity
    · simp only [hMx]
      rw [hXs t (Ico_subset_Icc_self ht)]
      exact hP'.max_right t ht r hr' v hv
    · simp only [hMx]
      rw [hXs t (Ioc_subset_Icc_self ht)]
      exact hP'.max_left t ht r hr' v hv
  have hK0 : IsCompact (Kn 0) :=
    (isCompact_sphere (0 : ℝ × E) 1).of_isClosed_subset (hKcl 0) fun q hq => hq.1.1
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kn hKmono
    hKne hK0 hKcl
  rw [mem_iInter] at hq
  have hq1 : 0 ≤ q.1 := (hq 0).1.2
  have hqn : q ≠ 0 := by
    intro h0
    have := (hq 0).1.1
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  -- the scale of the final multiplier
  obtain ⟨c, hc, hc01⟩ : ∃ c > 0, c * q.1 = 0 ∨ c * q.1 = 1 := by
    rcases hq1.eq_or_lt with h | h
    · exact ⟨1, one_pos, Or.inl (by rw [← h, mul_zero])⟩
    · exact ⟨q.1⁻¹, inv_pos.2 h, Or.inr (inv_mul_cancel₀ h.ne')⟩
  have hscale : ∀ t r v, Mx t r v q → c * q.1 * f t (xh t) v +
      inner ℝ (X t (c • q)) (g t (xh t) v) ≤
      c * q.1 * f t (xh t) r + inner ℝ (X t (c • q)) (g t (xh t) r) := by
    intro t r v h
    have := mul_le_mul_of_nonneg_left h hc.le
    rw [map_smul, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    linarith
  refine ⟨c * q.1, fun t => X t (c • q), hc01, ?_, ?_, fun t ht hy => ?_, fun t ht r hr v hv => ?_,
    fun t ht r hr v hv => ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hqn
    have h2 : c • q.2 = 0 := by simpa [hX0] using hcon.2
    exact Prod.ext ((mul_eq_zero.1 hcon.1).resolve_left hc.ne')
      ((smul_eq_zero.1 h2).resolve_left hc.ne')
  · exact hXc.clm_apply continuousOn_const
  · obtain ⟨hαc, hAc⟩ := hcts t (hh.cont.continuousAt (Ici_mem_nhds ht)) hy
    exact hXd (c • q) t ht hαc hAc
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hscale t r v ((hq n).2.1 t ⟨ht, by linarith⟩ r hr v hv)
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hscale t r v ((hq n).2.2 t ⟨ht, by linarith⟩ r hr v hv)

/-- Time shift of a piecewise-continuous function. -/
theorem PiecewiseCont.shift {W : Type*} [TopologicalSpace W] {y : ℝ → W} {a b c : ℝ}
    (hy : PiecewiseCont y (a + c) (b + c)) : PiecewiseCont (fun t => y (t + c)) a b := by
  classical
  obtain ⟨⟨S, hS⟩, hr, hl⟩ := hy
  have hsh : ∀ t, Tendsto (fun s : ℝ => s + c) (𝓝 t) (𝓝 (t + c)) := fun t =>
    (continuous_id.add continuous_const).tendsto t
  refine ⟨⟨S.image fun s => s - c, fun t ht hts => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · refine ContinuousAt.comp (f := fun s : ℝ => s + c) (hS (t + c) ⟨by linarith [ht.1],
      by linarith [ht.2]⟩ fun h => hts (Finset.mem_image.2 ⟨_, h, by ring⟩)) (hsh t)
  · obtain ⟨r, h⟩ := hr (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨r, h.comp (tendsto_nhdsWithin_iff.2 ⟨(hsh t).mono_left nhdsWithin_le_nhds, ?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : t < s := hs
    exact mem_Ioi.2 (by linarith)
  · obtain ⟨r, h⟩ := hl (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨r, h.comp (tendsto_nhdsWithin_iff.2 ⟨(hsh t).mono_left nhdsWithin_le_nhds, ?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s < t := hs
    exact mem_Iio.2 (by linarith)

omit [FiniteDimensional ℝ E] in
/-- Time shifts preserve admissibility and payoffs of the infinite-horizon problem. -/
theorem piecewiseInf_shift {f' : ℝ → E → F → ℝ} {g' : ℝ → E → F → E} {Y' : ℝ → Set F}
    {t1 t2 c : ℝ} (hc : t1 = t2 + c) (hf' : ∀ t, f' t = f (t + c)) (hg' : ∀ t, g' t = g (t + c))
    (hY' : ∀ t, Y' t = Y (t + c)) {x : ℝ → E} {y : ℝ → F}
    (h : PiecewiseInfAdmissible f g Y B b t1 x0 x y) :
    PiecewiseInfAdmissible f' g' Y' B b t2 x0 (fun t => x (t + c)) (fun t => y (t + c)) ∧
      ∀ W, Tendsto (fun T => ∫ t in t1..T, f t (x t) (y t)) atTop (𝓝 W) →
        Tendsto (fun T => ∫ t in t2..T, f' t (x (t + c)) (y (t + c))) atTop (𝓝 W) := by
  classical
  subst hc
  have hlim : Tendsto (fun T : ℝ => T + c) atTop atTop := tendsto_atTop_add_const_right _ c
    tendsto_id
  have hpay : ∀ W, Tendsto (fun T => ∫ t in (t2 + c)..T, f t (x t) (y t)) atTop (𝓝 W) →
      Tendsto (fun T => ∫ t in t2..T, f' t (x (t + c)) (y (t + c))) atTop (𝓝 W) := by
    intro W hW
    refine (hW.comp hlim).congr fun T => ?_
    simp only [hf']
    exact (intervalIntegral.integral_comp_add_right (fun t => f t (x t) (y t)) c).symm
  refine ⟨⟨fun T => (h.ctrl (T + c)).shift, fun t ht => ?_, h.init, ?_, fun T => ?_,
    fun i ε hε => hlim.eventually (h.limGe i ε hε), ?_⟩, hpay⟩
  · rw [hY']
    exact h.mem _ (by linarith)
  · refine h.cont.comp (by fun_prop) fun t ht => ?_
    have ht : t2 ≤ t := ht
    exact mem_Ici.2 (by linarith)
  · obtain ⟨S, hS⟩ := h.deriv (T + c)
    refine ⟨S.image fun s => s - c, fun t ht hts => ?_⟩
    rw [hg']
    exact (hS (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩ fun h =>
      hts (Finset.mem_image.2 ⟨_, h, by ring⟩)).comp_add_const t c
  · obtain ⟨W, hW⟩ := h.conv
    exact ⟨W, hpay W hW⟩

/-- **Theorem 7.9 for vector states and piecewise-continuous controls** (Halkin; Acemoglu, MS
p. 276, corrected with `λ₀`). Let `f, g, f_x, g_x` be jointly continuous and `(x̂, ŷ)` optimal for
the infinite-horizon problem from `(t₀, x₀)` (state in a finite-dimensional space `E`, controls
`y(t) ∈ Y(t)` piecewise continuous on bounded intervals, terminal constraints
`lim inf ⟪Bᵢ, x⟫ ≥ bᵢ`). Then there are `λ₀ ∈ {0, 1}` and a costate `λ` with
`(λ₀, λ(t₀)) ≠ 0` satisfying `PiecewiseInfMaxPrinciple`. No transversality condition at infinity
is claimed (none holds in general). -/
theorem theorem_7_9_piecewise [ProperSpace F] {t0 : ℝ}
    (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)
    (hfx : ∀ t x y, HasFDerivAt (fun x => f t x y) (fx t x y) x)
    (hgx : ∀ t x y, HasFDerivAt (fun x => g t x y) (gx t x y) x)
    (hfxc : Continuous fun p : ℝ × E × F => fx p.1 p.2.1 p.2.2)
    (hgxc : Continuous fun p : ℝ × E × F => gx p.1 p.2.1 p.2.2)
    (hopt : PiecewiseInfOptimal f g Y B b t0 x0 xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam t0 ≠ 0) ∧
      PiecewiseInfMaxPrinciple f g fx gx Y t0 xh yh lam0 lam := by
  have hsh : Continuous fun p : ℝ × E × F => (p.1 + t0, p.2.1, p.2.2) := by fun_prop
  obtain ⟨hadm', hpay'⟩ := piecewiseInf_shift (f' := fun t => f (t + t0))
    (g' := fun t => g (t + t0)) (Y' := fun t => Y (t + t0)) (zero_add t0).symm (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hopt.1
  have hopt' : PiecewiseInfOptimal (fun t => f (t + t0)) (fun t => g (t + t0))
      (fun t => Y (t + t0)) B b 0 x0 (fun t => xh (t + t0)) (fun t => yh (t + t0)) := by
    refine ⟨hadm', fun x y W Wh hxy hW hWh => ?_⟩
    obtain ⟨hadm, hpay⟩ := piecewiseInf_shift (f' := f) (g' := g) (Y' := Y) (t2 := t0)
      (c := -t0) (by ring) (fun t => by simp) (fun t => by simp) (fun t => by simp) hxy
    obtain ⟨Wh', hWh'⟩ := hopt.1.conv
    rw [tendsto_nhds_unique hWh (hpay' Wh' hWh')]
    exact hopt.2 _ _ W Wh' hadm (hpay W hW) hWh'
  obtain ⟨lam0, lam, h01, hnt, hP⟩ := theorem_7_9_piecewise_zero
    (f := fun t => f (t + t0)) (g := fun t => g (t + t0)) (fx := fun t => fx (t + t0))
    (gx := fun t => gx (t + t0)) (hf.comp hsh) (hg.comp hsh)
    (fun t => hfx (t + t0))
    (fun t => hgx (t + t0)) (hfxc.comp hsh) (hgxc.comp hsh) hopt'
  have hr : ∀ t, Tendsto (fun s : ℝ => s + t0) (𝓝[>] (t - t0)) (𝓝[>] t) := fun t => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s + t0) (𝓝 (t - t0)) (𝓝 (t - t0 + t0)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [sub_add_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : t - t0 < s := hs
      exact mem_Ioi.2 (by linarith)
  have hl : ∀ t, Tendsto (fun s : ℝ => s + t0) (𝓝[<] (t - t0)) (𝓝[<] t) := fun t => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s + t0) (𝓝 (t - t0)) (𝓝 (t - t0 + t0)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [sub_add_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : s < t - t0 := hs
      exact mem_Iio.2 (by linarith)
  refine ⟨lam0, fun t => lam (t - t0), h01, by simpa using hnt, ?_, fun t ht hy => ?_,
    fun t ht r hr' v hv => ?_, fun t ht l hl' v hv => ?_⟩
  · refine hP.cont.comp (by fun_prop) fun t ht => ?_
    have ht : t0 ≤ t := ht
    exact mem_Ici.2 (by linarith)
  · have h1 : ContinuousAt (fun s => yh (s + t0)) (t - t0) :=
      ContinuousAt.comp (f := fun s : ℝ => s + t0) (by simpa using hy) (by fun_prop)
    have h := (hP.adj (t - t0) (by linarith) h1).comp_sub_const t t0
    simp only [sub_add_cancel] at h
    exact h
  · have h := hP.max_right (t - t0) (by linarith) r (hr'.comp (hr t)) v ((hr t).eventually hv)
    simp only [sub_add_cancel] at h
    exact h
  · have h := hP.max_left (t - t0) (by linarith) l (hl'.comp (hl t)) v ((hl t).eventually hv)
    simp only [sub_add_cancel] at h
    exact h

end PiecewiseInfiniteHorizon

section PiecewiseInfiniteHorizonReal

variable {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- Optimality in the sense of the earlier modules (`InfHorizonOptimal`: among all controls with
integrable payoff) implies optimality among locally piecewise-continuous controls, when `ŷ`
itself is locally piecewise continuous. -/
theorem piecewiseInfOptimal_of_infHorizonOptimal
    (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
    (hopt : InfHorizonOptimal f g t0 x0 x1 xh yh) (hy : ∀ T, PiecewiseCont yh t0 T) :
    PiecewiseInfOptimal f g (fun _ => univ) (fun _ : Unit => (1 : ℝ)) (fun _ => x1) t0 x0
      xh yh := by
  obtain ⟨hh, hmax⟩ := hopt
  have hin : ∀ u : ℝ, inner ℝ (1 : ℝ) u = u := fun u => by simp
  refine ⟨⟨hy, fun _ _ => mem_univ _, hh.init, hh.cont, fun T => ?_,
    fun _ ε hε => (hh.limGe ε hε).mono fun t ht => by rwa [hin], hh.conv⟩,
    fun x y W Wh hxy hW hWh => ?_⟩
  · obtain ⟨S, hS⟩ := (hy T).1
    refine ⟨S, fun t ht hts => ?_⟩
    have hq := piecewiseCont_field hg (hh.cont.mono fun r (hr : r ∈ Icc t0 T) => hr.1) (hy T)
    obtain ⟨S', hS', hd⟩ := hh.deriv
    have heq : ∀ s ∈ Ioo t0 T, xh s = xh t0 + ∫ r in t0..s, g r (xh r) (yh r) := by
      intro s hs
      rw [integral_eq_of_hasDerivAt_off_countable_of_le xh _ hs.1.le hS'
        (hh.cont.mono Icc_subset_Ici_self) (fun r hr => hd r hr.1.1 hr.2) (hh.intg s)]
      ring
    have hc : ContinuousAt (fun t => g t (xh t) (yh t)) t :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
        (f := fun t => (t, xh t, yh t)) hg.continuousAt (continuousAt_id.prodMk
          ((hh.cont.continuousAt (Ici_mem_nhds ht.1)).prodMk (hS t ht hts)))
    refine ((piecewise_hasDerivAt_integral hq ht hc).const_add (xh t0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using heq s hs
  · -- freeze the competitor before `t₀`, where it is irrelevant
    set X : ℝ → ℝ := fun t => x (max t t0) with hX
    set Yc : ℝ → ℝ := fun t => y (max t t0) with hYc
    have hXe : ∀ t, t0 ≤ t → X t = x t := fun t ht => by simp only [hX, max_eq_left ht]
    have hYe : ∀ t, t0 ≤ t → Yc t = y t := fun t ht => by simp only [hYc, max_eq_left ht]
    have hint : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
        ∀ T, IntervalIntegrable (fun t => φ t (X t) (Yc t)) volume t0 T := by
      intro φ hφ T
      rcases le_total t0 T with hT | hT
      · refine ((piecewiseCont_field hφ (hxy.cont.mono Icc_subset_Ici_self)
          (hxy.ctrl T)).intervalIntegrable hT).congr fun t ht => ?_
        rw [uIoc_of_le hT] at ht
        rw [hXe t ht.1.le, hYe t ht.1.le]
      · have hc : Continuous fun t : ℝ => φ t (x t0) (y t0) :=
          hφ.comp (f := fun t : ℝ => (t, x t0, y t0)) (by fun_prop)
        refine (hc.intervalIntegrable t0 T).congr fun t ht => ?_
        rw [uIoc_of_ge hT] at ht
        simp only [hX, hYc, max_eq_right ht.2]
    have hpay : ∀ T, t0 ≤ T → ∫ t in t0..T, f t (X t) (Yc t) = ∫ t in t0..T, f t (x t) (y t) :=
      fun T hT => intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hT] at ht
        rw [hXe t ht.1, hYe t ht.1]
    have hW' : Tendsto (fun T => ∫ t in t0..T, f t (X t) (Yc t)) atTop (𝓝 W) := by
      refine hW.congr' ?_
      filter_upwards [eventually_ge_atTop t0] with T hT using (hpay T hT).symm
    have hadm : InfHorizonAdmissible f g t0 x0 x1 X Yc := by
      choose S hS using fun n : ℕ => hxy.deriv n
      refine ⟨by rw [hXe t0 le_rfl, hxy.init], hxy.cont.congr fun t ht => hXe t ht,
        ⟨⋃ n, (S n : Set ℝ), countable_iUnion fun n => (S n).countable_toSet,
          fun t ht hts => ?_⟩, fun ε hε => ?_, hint f hf, hint g hg, W, hW'⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt t
        rw [hXe t ht.le, hYe t ht.le]
        refine (hS n t ⟨ht, hn⟩ fun h => hts (mem_iUnion.2 ⟨n, h⟩)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht] with s hs using hXe s (le_of_lt hs)
      · filter_upwards [hxy.limGe () ε hε, eventually_ge_atTop t0] with t h1 h2
        rw [hXe t h2]
        rwa [hin] at h1
    have h1 := hmax X Yc hadm
    rwa [infHorizonPayoff_eq_of_tendsto hW', infHorizonPayoff_eq_of_tendsto hWh] at h1

/-- **Theorem 7.9 corrected, for a locally piecewise-continuous optimal control** (Acemoglu, MS
p. 276, the book's class of controls), scalar, from any `t₀`: `λ₀ ∈ {0, 1}`,
`(λ₀, λ(t₀)) ≠ 0`, continuous costate with (7.35) at the continuity points of `ŷ`, and, at every
one-sided limit of `ŷ`, the maximum condition over all `v ∈ ℝ` and (7.34)
`λ₀ f_y + λ g_y = 0`. -/
theorem theorem_7_9_piecewise_real (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g t0 x0 x1 xh yh) (hy : ∀ T, PiecewiseCont yh t0 T) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam t0 ≠ 0) ∧
      ContinuousOn lam (Ici t0) ∧
      (∀ t, t0 < t → ContinuousAt yh t →
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      ∀ t r, (t0 ≤ t ∧ Tendsto yh (𝓝[>] t) (𝓝 r)) ∨ (t0 < t ∧ Tendsto yh (𝓝[<] t) (𝓝 r)) →
        (∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
          lam0 * f t (xh t) r + lam t * g t (xh t) r) ∧
        lam0 * fy t (xh t) r + lam t * gy t (xh t) r = 0 := by
  have hts : Continuous fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a := by
    have h : (fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a) =
        fun a : ℝ => a • ContinuousLinearMap.id ℝ ℝ := by
      funext a; ext; simp
    rw [h]
    fun_prop
  obtain ⟨lam0, lam, h01, hnt, hP⟩ := theorem_7_9_piecewise (f := f) (g := g)
    (fx := fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (fx t x y))
    (gx := fun t x y => ContinuousLinearMap.toSpanSingleton ℝ (gx t x y)) hf.2.2.1 hg.2.2.1
    (fun t x y => (hf.1 t x y).hasFDerivAt) (fun t x y => (hg.1 t x y).hasFDerivAt)
    (hts.comp hf.2.2.2.1) (hts.comp hg.2.2.2.1)
    (piecewiseInfOptimal_of_infHorizonOptimal hf.2.2.1 hg.2.2.1 hopt hy)
  refine ⟨lam0, lam, h01, hnt, hP.cont, fun t ht hyt => (hP.adj t ht hyt).congr_deriv ?_,
    fun t r h => ?_⟩
  · refine ext_inner_right ℝ fun w => ?_
    rw [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.adjoint_inner_left]
    simp only [finiteHorizon_inner_real, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  · have hmax : ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
        lam0 * f t (xh t) r + lam t * g t (xh t) r := fun v => by
      rcases h with ⟨ht, hr⟩ | ⟨ht, hr⟩
      · simpa only [finiteHorizon_inner_real] using
          hP.max_right t ht r hr v (Eventually.of_forall fun _ => mem_univ _)
      · simpa only [finiteHorizon_inner_real] using
          hP.max_left t ht r hr v (Eventually.of_forall fun _ => mem_univ _)
    refine ⟨hmax, ?_⟩
    have hloc : IsLocalMax (fun v => lam0 * f t (xh t) v + lam t * g t (xh t) v) r :=
      Eventually.of_forall hmax
    exact hloc.hasDerivAt_eq_zero (((hf.2.1 t (xh t) r).const_mul lam0).add
      ((hg.2.1 t (xh t) r).const_mul (lam t)))

end PiecewiseInfiniteHorizonReal

end Acemoglu.OptimalControl
