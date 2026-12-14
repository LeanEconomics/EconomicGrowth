/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations

/-! # First-variation machinery for §7.1 (Acemoglu, Chapter 7)

Analytic tools behind the variational argument of Acemoglu, *Introduction to Modern Economic
Growth*, §7.1 (MS pp. 260–264), for the scalar problem
`max ∫_0^{t₁} f(t, x, y) dt`, `ẋ = g(t, x, y)`, `x(0) = x₀`.

* `variational_C1`: the book's "continuously differentiable" (partials in `x` and `y`, jointly
  continuous in `(t, x, y)`); instance `variational_C1_poly`.
* `variational_uniform_near`, `variational_bound_near`: uniform continuity and bounds of a
  continuous function in a tube around a continuous path on a compact time set.
* `variational_linearise`: first-order expansion of a `C¹` function, uniform along a path.
* `variational_hasFDerivAt`: a `C¹` function is Fréchet differentiable in `(x, y)`.
* `variational_integral_pos`, `variational_eq_zero_of_integral_sq`: a continuous `h ≥ 0`
  positive somewhere has positive integral; a continuous function with `∫ h² = 0` vanishes.
* `variational_first_variation`: for the perturbed control `ŷ + εη` the perturbed state exists
  on `[0, t₁]` (global existence for a clamped field, from Appendix B's
  `existUniq_exists_global`) and `W(ε) = W(0) + ε ∫ (f_x ξ + f_y η) + o(ε)`, where `ξ` solves
  the linearised state equation `ξ̇ = g_x ξ + g_y η`, `ξ(0) = 0` (two Grönwall estimates).
* `variational_costate`, `variational_linearised_state`: the costate of (7.10) with `λ(t₁) = 0`
  and the linearised state, from the variation-of-constants formula (B.11) of Appendix B.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section FirstVariation

/-- `f` is continuously differentiable in the book's sense (§7.1, MS p. 260): it has partial
derivatives `fx` in `x` and `fy` in `y`, and `f`, `fx`, `fy` are jointly continuous in
`(t, x, y)`. -/
def variational_C1 (f fx fy : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y, HasDerivAt (fun x => f t x y) (fx t x y) x) ∧
    (∀ t x y, HasDerivAt (fun y => f t x y) (fy t x y) y) ∧
    Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : ℝ × ℝ × ℝ => fy p.1 p.2.1 p.2.2)

/-- Non-vacuity of `variational_C1`: `f(t, x, y) = a x + b y + c y²`. -/
theorem variational_C1_poly (a b c : ℝ) :
    variational_C1 (fun _ x y => a * x + b * y + c * y ^ 2) (fun _ _ _ => a)
      (fun _ _ y => b + 2 * c * y) := by
  refine ⟨fun t x y => ?_, fun t x y => ?_, by fun_prop, by fun_prop, by fun_prop⟩
  · simpa using ((hasDerivAt_id x).const_mul a).add_const (b * y + c * y ^ 2)
  · have h := (((hasDerivAt_id y).const_mul b).add ((hasDerivAt_pow 2 y).const_mul c)).const_add
      (a * x)
    convert h using 1
    · ext y; simp; ring
    · simp; ring

/-- Composition of a jointly continuous `G(t, x, y)` with paths continuous on `S`. -/
theorem variational_continuousOn_comp {G : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)) {S : Set ℝ} {a b : ℝ → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun t => G t (a t) (b t)) S :=
  hG.comp_continuousOn (continuousOn_id.prodMk (ha.prodMk hb))

/-- A function continuous on a compact time set `S`, composed with a tube around paths `x̂, ŷ`
of radii `r₁, r₂`, is bounded. -/
theorem variational_bound_near {G : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)) {S : Set ℝ} (hS : IsCompact S)
    {xh yh : ℝ → ℝ} (hx : ContinuousOn xh S) (hy : ContinuousOn yh S) (r₁ r₂ : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ S, ∀ a b, |a - xh t| ≤ r₁ → |b - yh t| ≤ r₂ → |G t a b| ≤ M := by
  set K : Set (ℝ × ℝ × ℝ) := S ×ˢ (Metric.closedBall 0 r₁ ×ˢ Metric.closedBall 0 r₂)
  have hK : IsCompact K := hS.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 (xh p.1 + p.2.1) (yh p.1 + p.2.2)) K := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => xh p.1) K :=
      hx.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => yh p.1) K :=
      hy.comp continuousOn_fst fun p hp => hp.1
    exact hG.comp_continuousOn (continuousOn_fst.prodMk
      ((h1.add (continuous_fst.comp continuous_snd).continuousOn).prodMk
        (h2.add (continuous_snd.comp continuous_snd).continuousOn)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun t ht a b ha hb => ?_⟩
  have hmem : (t, a - xh t, b - yh t) ∈ K :=
    ⟨ht, by simpa [Real.dist_eq] using ha, by simpa [Real.dist_eq] using hb⟩
  have := hC _ hmem
  simp only [add_sub_cancel, Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- Uniform continuity in a tube: for `G` jointly continuous and paths `x̂, ŷ` continuous on a
compact `S`, `G(t, a, b)` is uniformly close to `G(t, x̂(t), ŷ(t))` when `(a, b)` is close to
`(x̂(t), ŷ(t))`. -/
theorem variational_uniform_near {G : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)) {S : Set ℝ} (hS : IsCompact S)
    {xh yh : ℝ → ℝ} (hx : ContinuousOn xh S) (hy : ContinuousOn yh S) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ t ∈ S, ∀ a b, |a - xh t| ≤ δ → |b - yh t| ≤ δ →
      |G t a b - G t (xh t) (yh t)| ≤ ω := by
  set K : Set (ℝ × ℝ × ℝ) := S ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
  have hK : IsCompact K := hS.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 (xh p.1 + p.2.1) (yh p.1 + p.2.2)) K := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => xh p.1) K :=
      hx.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => yh p.1) K :=
      hy.comp continuousOn_fst fun p hp => hp.1
    exact hG.comp_continuousOn (continuousOn_fst.prodMk
      ((h1.add (continuous_fst.comp continuous_snd).continuousOn).prodMk
        (h2.add (continuous_snd.comp continuous_snd).continuousOn)))
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc) ω hω
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun t ht a b ha hb => ?_⟩
  have ha1 : |a - xh t| ≤ 1 := ha.trans (min_le_right _ _)
  have hb1 : |b - yh t| ≤ 1 := hb.trans (min_le_right _ _)
  have hmem : (t, a - xh t, b - yh t) ∈ K :=
    ⟨ht, by simpa [Real.dist_eq] using ha1, by simpa [Real.dist_eq] using hb1⟩
  have hmem0 : (t, (0 : ℝ), (0 : ℝ)) ∈ K := ⟨ht, by simp, by simp⟩
  have hd : dist (t, a - xh t, b - yh t) (t, (0 : ℝ), (0 : ℝ)) < δ := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    refine max_lt (by linarith) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (ha.trans (min_le_left _ _)) (by linarith)
    · exact lt_of_le_of_lt (hb.trans (min_le_left _ _)) (by linarith)
  have := hδK _ hmem _ hmem0 hd
  simp only [add_sub_cancel, add_zero, Real.dist_eq] at this
  exact this.le

/-- First-order expansion of a `C¹` function, uniform along a path: for every `ω > 0` there is
`δ > 0` with `|g(t,a,b) − g(t,x̂,ŷ) − g_x(t,x̂,ŷ)(a − x̂) − g_y(t,x̂,ŷ)(b − ŷ)| ≤
ω (|a − x̂| + |b − ŷ|)` whenever `|a − x̂(t)|, |b − ŷ(t)| ≤ δ`, `t ∈ S`. -/
theorem variational_linearise {g gx gy : ℝ → ℝ → ℝ → ℝ} (hg : variational_C1 g gx gy)
    {S : Set ℝ} (hS : IsCompact S) {xh yh : ℝ → ℝ} (hx : ContinuousOn xh S)
    (hy : ContinuousOn yh S) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ t ∈ S, ∀ a b, |a - xh t| ≤ δ → |b - yh t| ≤ δ →
      |g t a b - g t (xh t) (yh t) - gx t (xh t) (yh t) * (a - xh t) -
        gy t (xh t) (yh t) * (b - yh t)| ≤ ω * (|a - xh t| + |b - yh t|) := by
  obtain ⟨hgx, hgy, -, hcx, hcy⟩ := hg
  obtain ⟨δ₁, hδ₁, h₁⟩ := variational_uniform_near hcx hS hx hy hω
  obtain ⟨δ₂, hδ₂, h₂⟩ := variational_uniform_near hcy hS hx hy hω
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht a b ha hb => ?_⟩
  set gx0 := gx t (xh t) (yh t)
  set gy0 := gy t (xh t) (yh t)
  -- step in `x`, at the new `b`
  have hA : |(g t a b - gx0 * a) - (g t (xh t) b - gx0 * xh t)| ≤ ω * |a - xh t| := by
    have hd : ∀ s ∈ uIcc (xh t) a, HasDerivWithinAt (fun s => g t s b - gx0 * s)
        (gx t s b - gx0) (uIcc (xh t) a) s := fun s _ =>
      ((hgx t s b).sub ((hasDerivAt_id s).const_mul gx0)).hasDerivWithinAt.congr_deriv
        (by simp)
    have hbd : ∀ s ∈ uIcc (xh t) a, ‖gx t s b - gx0‖ ≤ ω := fun s hs => by
      have hs' : |s - xh t| ≤ δ₁ := (abs_sub_left_of_mem_uIcc hs).trans
        (ha.trans (min_le_left _ _))
      exact h₁ t ht s b hs' (hb.trans (min_le_left _ _))
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using this
  -- step in `y`, at `x̂`
  have hB : |(g t (xh t) b - gy0 * b) - (g t (xh t) (yh t) - gy0 * yh t)| ≤
      ω * |b - yh t| := by
    have hd : ∀ s ∈ uIcc (yh t) b, HasDerivWithinAt (fun s => g t (xh t) s - gy0 * s)
        (gy t (xh t) s - gy0) (uIcc (yh t) b) s := fun s _ =>
      ((hgy t (xh t) s).sub ((hasDerivAt_id s).const_mul gy0)).hasDerivWithinAt.congr_deriv
        (by simp)
    have hbd : ∀ s ∈ uIcc (yh t) b, ‖gy t (xh t) s - gy0‖ ≤ ω := fun s hs => by
      have hs' : |s - yh t| ≤ δ₂ := (abs_sub_left_of_mem_uIcc hs).trans
        (hb.trans (min_le_right _ _))
      exact h₂ t ht (xh t) s (by simp [hδ₂.le]) hs'
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using this
  have heq : g t a b - g t (xh t) (yh t) - gx0 * (a - xh t) - gy0 * (b - yh t) =
      ((g t a b - gx0 * a) - (g t (xh t) b - gx0 * xh t)) +
        ((g t (xh t) b - gy0 * b) - (g t (xh t) (yh t) - gy0 * yh t)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- A `C¹` function (in the sense of `variational_C1`) is Fréchet differentiable in `(x, y)`,
with derivative `(u, v) ↦ g_x u + g_y v`. -/
theorem variational_hasFDerivAt {g gx gy : ℝ → ℝ → ℝ → ℝ} (hg : variational_C1 g gx gy)
    (t a b : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => g t p.1 p.2)
      (gx t a b • ContinuousLinearMap.fst ℝ ℝ ℝ + gy t a b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (a, b) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  obtain ⟨δ, hδ, hlin⟩ := variational_linearise hg (isCompact_singleton (x := t))
    (xh := fun _ => a) (yh := fun _ => b) continuousOn_const continuousOn_const
    (half_pos hc)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hh
  have h1 : |h.1| ≤ δ := by rw [← Real.norm_eq_abs]; exact (le_max_left _ _).trans hh
  have h2 : |h.2| ≤ δ := by rw [← Real.norm_eq_abs]; exact (le_max_right _ _).trans hh
  have := hlin t rfl (a + h.1) (b + h.2) (by simpa using h1) (by simpa using h2)
  simp only [add_sub_cancel_left] at this
  have hn1 : |h.1| ≤ ‖h‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
  have hn2 : |h.2| ≤ ‖h‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_right _ _
  simp only [Prod.fst_add, Prod.snd_add, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
  calc |g t (a + h.1) (b + h.2) - g t a b - (gx t a b * h.1 + gy t a b * h.2)|
      = |g t (a + h.1) (b + h.2) - g t a b - gx t a b * h.1 - gy t a b * h.2| := by
        ring_nf
    _ ≤ c / 2 * (|h.1| + |h.2|) := this
    _ ≤ c * ‖h‖ := by nlinarith

/-- A continuous function `h ≥ 0` on `[0, T]` (`T > 0`) that is positive at one point has
positive integral. -/
theorem variational_integral_pos {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn h (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ h t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (hpos : 0 < h t₀) : 0 < ∫ t in (0 : ℝ)..T, h t := by
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousWithinAt_iff.1 (hc t₀ ht₀) _ (half_pos hpos)
  set c := max 0 (t₀ - δ / 2)
  set d := min T (t₀ + δ / 2)
  have hcd : c < d := max_lt (lt_min hT (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2])
    (by linarith))
  have hsub : Icc c d ⊆ Icc 0 T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hint : IntervalIntegrable h volume c d :=
    (hc.mono (by rw [uIcc_of_le hcd.le]; exact hsub)).intervalIntegrable
  have hpos' : 0 < ∫ t in c..d, h t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun t ht => ?_) hcd
    have htS : t ∈ Icc 0 T := hsub (Ioo_subset_Icc_self ht)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [ht.1, le_max_right 0 (t₀ - δ / 2)]
      · linarith [ht.2, min_le_right T (t₀ + δ / 2)]
    have := hδh htS hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have hle : ∫ t in c..d, h t ≤ ∫ t in (0 : ℝ)..T, h t := by
    refine intervalIntegral.integral_mono_interval (le_max_left _ _) hcd.le (min_le_left _ _)
      ?_ (hc.intervalIntegrable_of_Icc hT.le)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht => hnn t (Ioc_subset_Icc_self ht)
  linarith

/-- A continuous function on `[0, T]` (`T > 0`) with `∫_0^T h² = 0` vanishes on `[0, T]`. -/
theorem variational_eq_zero_of_integral_sq {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn h (Icc 0 T)) (hI : ∫ t in (0 : ℝ)..T, h t * h t = 0) :
    ∀ t ∈ Icc 0 T, h t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have := variational_integral_pos (h := fun t => h t * h t) hT (hc.mul hc)
    (fun t _ => mul_self_nonneg (h t)) ht₀ (mul_self_pos.2 hne)
  linarith

/-- The Grönwall bound with zero initial gap is linear in the forcing term. -/
theorem variational_gronwallBound_linear (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- A linear equation `ẋ = a(t) x + b(t)` with continuous coefficients has a solution with any
prescribed value `c` at any time `T` (from the variation-of-constants formula (B.11)). -/
theorem variational_linear_solution {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (T c : ℝ) : ∃ x : ℝ → ℝ, (∀ t, HasDerivAt x (a t * x t + b t) t) ∧ x T = c := by
  set E : ℝ → ℝ := fun t => Real.exp (∫ s in (0 : ℝ)..t, a s)
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, b s * (Real.exp (∫ v in (0 : ℝ)..s, a v))⁻¹
  obtain ⟨hsol, -⟩ := equation_B_11 ha hb (c / E T - I T)
  refine ⟨fun t => (c / E T - I T + I t) * E t, hsol, ?_⟩
  have hE : E T ≠ 0 := (Real.exp_pos _).ne'
  simp only
  field_simp
  ring

/-- The clamp of `a` onto `[c − 1, c + 1]`. -/
theorem variational_clamp_mem (c a : ℝ) : max (c - 1) (min a (c + 1)) ∈ Icc (c - 1) (c + 1) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The clamp fixes the points of `[c − 1, c + 1]`. -/
theorem variational_clamp_eq {c a : ℝ} (h : |a - c| ≤ 1) : max (c - 1) (min a (c + 1)) = a := by
  rw [abs_le] at h
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The clamp is `1`-Lipschitz. -/
theorem variational_clamp_lip (c a a' : ℝ) :
    |max (c - 1) (min a (c + 1)) - max (c - 1) (min a' (c + 1))| ≤ |a - a'| := by
  calc |max (c - 1) (min a (c + 1)) - max (c - 1) (min a' (c + 1))|
      = |max (min a (c + 1)) (c - 1) - max (min a' (c + 1)) (c - 1)| := by
        rw [max_comm, max_comm (c - 1)]
    _ ≤ |min a (c + 1) - min a' (c + 1)| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |a - a'| |(c + 1) - (c + 1)| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - a'| := by simp

/-- **First variation** (Acemoglu, §7.1, (7.4)–(7.8), MS pp. 262–263). Let `f, g` be `C¹`,
let `(x̂, ŷ)` solve `ẋ = g(t, x, y)`, `x(0) = x₀` on `[0, T]` with `ŷ` continuous, let `η` be
continuous and let `ξ` solve the linearised equation `ξ̇ = g_x ξ + g_y η`, `ξ(0) = 0`. Then for
small `ε` the state `x(·, ε)` driven by `ŷ + εη` exists on `[0, T]` (the book takes this for
granted in (7.4)), and `W(ε) − W(0) − ε ∫_0^T (f_x ξ + f_y η) = o(ε)`, i.e. `W'(0)` is the
book's expression after the substitution of (7.10). -/
theorem variational_first_variation {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {T x0 : ℝ} (hT : 0 ≤ T)
    {xh yh η ξ : ℝ → ℝ} (hx0 : xh 0 = x0)
    (hxh : ∀ t ∈ Icc 0 T, HasDerivWithinAt xh (g t (xh t) (yh t)) (Icc 0 T) t)
    (hyh : ContinuousOn yh (Icc 0 T)) (hη : ContinuousOn η (Icc 0 T)) (hξ0 : ξ 0 = 0)
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ
      (gx t (xh t) (yh t) * ξ t + gy t (xh t) (yh t) * η t) (Icc 0 T) t) :
    ∃ K₀, 0 ≤ K₀ ∧ ∀ ω > 0, ∃ δ > 0, ∀ ε : ℝ, |ε| ≤ δ → ∃ x : ℝ → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (g t (x t) (yh t + ε * η t)) (Icc 0 T) t) ∧
      |(∫ t in (0 : ℝ)..T, f t (x t) (yh t + ε * η t)) -
          (∫ t in (0 : ℝ)..T, f t (xh t) (yh t)) -
          ε * ∫ t in (0 : ℝ)..T, (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t)| ≤
        ω * K₀ * |ε| := by
  have hg' := hg
  have hf' := hf
  obtain ⟨hgx, hgy, hgc, hgxc, hgyc⟩ := hg
  obtain ⟨-, -, hfc, hfxc, hfyc⟩ := hf
  set S := Icc (0 : ℝ) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hxc : ContinuousOn xh S := fun t ht => (hxh t ht).continuousWithinAt
  have hξc : ContinuousOn ξ S := fun t ht => (hξ t ht).continuousWithinAt
  obtain ⟨B0, hB0⟩ := hS.exists_bound_of_continuousOn hη
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hηB : ∀ t ∈ S, |η t| ≤ B := fun t ht => (hB0 t ht).trans (le_max_left _ _)
  obtain ⟨Lx, hLx0, hLx⟩ := variational_bound_near hgxc hS hxc hyh 1 B
  obtain ⟨Ly, hLy0, hLy⟩ := variational_bound_near hgyc hS hxc hyh 1 B
  obtain ⟨Mx, hMx0, hMx⟩ := variational_bound_near hfxc hS hxc hyh 1 B
  set G1 := gronwallBound 0 Lx 1 T
  have hGmono : ∀ t ∈ S, gronwallBound 0 Lx 1 t ≤ G1 := fun t ht =>
    gronwallBound_mono le_rfl zero_le_one hLx0 ht.2
  have hG1 : 0 ≤ G1 := by
    have := hGmono 0 ⟨le_rfl, hT⟩
    rwa [gronwallBound_x0] at this
  set C1 := Ly * B * G1
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨T * (C1 + B) * (1 + Mx * G1), by positivity, fun ω hω => ?_⟩
  obtain ⟨δg, hδg, hlg⟩ := variational_linearise hg' hS hxc hyh hω
  obtain ⟨δf, hδf, hlf⟩ := variational_linearise hf' hS hxc hyh hω
  set m := min 1 (min δg δf)
  have hm : 0 < m := lt_min one_pos (lt_min hδg hδf)
  refine ⟨m / (C1 + B + 1), by positivity, fun ε hε => ?_⟩
  have hεC : (C1 + B) * |ε| ≤ m := by
    have h1 : (C1 + B + 1) * |ε| ≤ m := by
      rw [le_div_iff₀ (by positivity)] at hε
      linarith
    nlinarith [abs_nonneg ε]
  have hε1 : |ε| ≤ 1 := by
    have : m / (C1 + B + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [min_le_left 1 (min δg δf)]
    linarith
  have hεm1 : (C1 + B) * |ε| ≤ 1 := hεC.trans (min_le_left _ _)
  have hεmg : (C1 + B) * |ε| ≤ δg := hεC.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεmf : (C1 + B) * |ε| ≤ δf := hεC.trans ((min_le_right _ _).trans (min_le_right _ _))
  set yε : ℝ → ℝ := fun t => yh t + ε * η t with hyεdef
  have hyεc : ContinuousOn yε S := hyh.add (continuousOn_const.mul hη)
  have hyε : ∀ t ∈ S, |yε t - yh t| ≤ B * |ε| := fun t ht => by
    simp only [yε, add_sub_cancel_left, abs_mul]
    nlinarith [hηB t ht, abs_nonneg ε, abs_nonneg (η t)]
  have hyεB : ∀ t ∈ S, |yε t - yh t| ≤ B := fun t ht =>
    (hyε t ht).trans (by nlinarith [abs_nonneg ε])
  -- Lipschitz in `x` in the tube
  have hlipx : ∀ t ∈ S, ∀ a a' b, a ∈ Icc (xh t - 1) (xh t + 1) →
      a' ∈ Icc (xh t - 1) (xh t + 1) → |b - yh t| ≤ B → |g t a b - g t a' b| ≤ Lx * |a - a'| := by
    intro t ht a a' b ha ha' hb
    have hd : ∀ s ∈ uIcc a' a, HasDerivWithinAt (fun s => g t s b) (gx t s b) (uIcc a' a) s :=
      fun s _ => (hgx t s b).hasDerivWithinAt
    have hbd : ∀ s ∈ uIcc a' a, ‖gx t s b‖ ≤ Lx := fun s hs => by
      have hs' := uIcc_subset_Icc ha' ha hs
      rw [Real.norm_eq_abs]
      exact hLx t ht s b (by rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2]) hb
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using this
  -- Lipschitz in `y` at `x̂`
  have hlipy : ∀ t ∈ S, ∀ b, |b - yh t| ≤ B →
      |g t (xh t) b - g t (xh t) (yh t)| ≤ Ly * |b - yh t| := by
    intro t ht b hb
    have hd : ∀ s ∈ uIcc (yh t) b, HasDerivWithinAt (fun s => g t (xh t) s) (gy t (xh t) s)
        (uIcc (yh t) b) s := fun s _ => (hgy t (xh t) s).hasDerivWithinAt
    have hbd : ∀ s ∈ uIcc (yh t) b, ‖gy t (xh t) s‖ ≤ Ly := fun s hs => by
      rw [Real.norm_eq_abs]
      exact hLy t ht (xh t) s (by simp) ((abs_sub_left_of_mem_uIcc hs).trans hb)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using this
  -- the clamped field and its global solution
  set cl : ℝ → ℝ → ℝ := fun t a => max (xh t - 1) (min a (xh t + 1)) with hcldef
  have hclc : ∀ a, ContinuousOn (fun t => cl t a) S := fun a =>
    continuous_max.comp_continuousOn ((hxc.sub continuousOn_const).prodMk
      (continuous_min.comp_continuousOn (continuousOn_const.prodMk
        (hxc.add continuousOn_const))))
  set F : ℝ → ℝ → ℝ := fun a t => g t (cl t a) (yε t) with hFdef
  have hFc : ∀ a, ContinuousOn (F a) S := fun a =>
    variational_continuousOn_comp hgc (hclc a) hyεc
  have hFl : ∀ t ∈ S, LipschitzWith Lx.toNNReal (fun a => F a t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun a a' => ?_
    rw [Real.coe_toNNReal _ hLx0, Real.dist_eq, Real.dist_eq]
    exact (hlipx t ht _ _ _ (variational_clamp_mem _ _) (variational_clamp_mem _ _)
      (hyεB t ht)).trans (mul_le_mul_of_nonneg_left (variational_clamp_lip _ _ _) hLx0)
  obtain ⟨x, hx0', hxd⟩ := existUniq_exists_global F x0 ⟨le_rfl, hT⟩ hFc hFl
    (fun R hR => existUniq_retract_real x0 R hR)
  have hxdS : ∀ t ∈ S, HasDerivWithinAt x (F (x t) t) S t := fun t ht => (hxd t ht).1
  have hclxh : ∀ t, cl t (xh t) = xh t := fun t => variational_clamp_eq (by simp)
  -- a-priori bound `|x − x̂| ≤ C1 |ε|`
  have hd : ∀ t ∈ S, |x t - xh t| ≤ C1 * |ε| := by
    have hbd : ∀ t ∈ S, ‖F (x t) t - g t (xh t) (yh t)‖ ≤
        Lx * ‖(x t - xh t) - 0‖ + Ly * B * |ε| := by
      intro t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero]
      have h1 : |g t (cl t (x t)) (yε t) - g t (cl t (xh t)) (yε t)| ≤ Lx * |x t - xh t| :=
        (hlipx t ht _ _ _ (variational_clamp_mem _ _) (variational_clamp_mem _ _)
          (hyεB t ht)).trans (mul_le_mul_of_nonneg_left (variational_clamp_lip _ _ _) hLx0)
      have h2 := hlipy t ht (yε t) (hyεB t ht)
      have h3 : Ly * |yε t - yh t| ≤ Ly * (B * |ε|) := mul_le_mul_of_nonneg_left (hyε t ht) hLy0
      rw [hclxh] at h1
      have heq : F (x t) t - g t (xh t) (yh t) =
          (g t (cl t (x t)) (yε t) - g t (xh t) (yε t)) +
            (g t (xh t) (yε t) - g t (xh t) (yh t)) := by simp only [F]; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      nlinarith
    have hgr := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0)
      (α := fun t => x t - xh t) (fun t ht => (hxdS t ht).sub (hxh t ht))
      (by simp [hx0', hx0]) hbd
    intro t ht
    have := hgr t ht
    rw [sub_zero, sub_zero, Real.norm_eq_abs, variational_gronwallBound_linear] at this
    refine this.trans ?_
    have : Ly * B * |ε| * gronwallBound 0 Lx 1 t ≤ Ly * B * |ε| * G1 :=
      mul_le_mul_of_nonneg_left (hGmono t ht) (by positivity)
    simp only [C1]
    nlinarith
  have hd1 : ∀ t ∈ S, |x t - xh t| ≤ 1 := fun t ht =>
    (hd t ht).trans (by nlinarith [abs_nonneg ε])
  have hxeq : ∀ t ∈ S, F (x t) t = g t (x t) (yε t) := fun t ht => by
    simp only [F, cl]
    rw [variational_clamp_eq (hd1 t ht)]
  have hxd' : ∀ t ∈ S, HasDerivWithinAt x (g t (x t) (yε t)) S t := fun t ht =>
    (hxeq t ht) ▸ hxdS t ht
  have hxcε : ContinuousOn x S := fun t ht => (hxd' t ht).continuousWithinAt
  -- linearisation bounds along the path
  have hdg : ∀ t ∈ S, |x t - xh t| ≤ δg := fun t ht =>
    (hd t ht).trans (by nlinarith [abs_nonneg ε])
  have hdf : ∀ t ∈ S, |x t - xh t| ≤ δf := fun t ht =>
    (hd t ht).trans (by nlinarith [abs_nonneg ε])
  have hyg : ∀ t ∈ S, |yε t - yh t| ≤ δg := fun t ht =>
    (hyε t ht).trans (by nlinarith [abs_nonneg ε])
  have hyf : ∀ t ∈ S, |yε t - yh t| ≤ δf := fun t ht =>
    (hyε t ht).trans (by nlinarith [abs_nonneg ε])
  have hsum : ∀ t ∈ S, |x t - xh t| + |yε t - yh t| ≤ (C1 + B) * |ε| := fun t ht => by
    nlinarith [hd t ht, hyε t ht]
  -- remainder `r = x − x̂ − εξ`
  have hr : ∀ t ∈ S, |x t - xh t - ε * ξ t| ≤ ω * (C1 + B) * |ε| * G1 := by
    have hbd : ∀ t ∈ S, ‖(g t (x t) (yε t) - g t (xh t) (yh t) -
        ε * (gx t (xh t) (yh t) * ξ t + gy t (xh t) (yh t) * η t))‖ ≤
        Lx * ‖(x t - xh t - ε * ξ t) - 0‖ + ω * (C1 + B) * |ε| := by
      intro t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero]
      have hE := hlg t ht (x t) (yε t) (hdg t ht) (hyg t ht)
      have hgx0 : |gx t (xh t) (yh t)| ≤ Lx := hLx t ht _ _ (by simp) (by simp [hB])
      have heq : g t (x t) (yε t) - g t (xh t) (yh t) -
          ε * (gx t (xh t) (yh t) * ξ t + gy t (xh t) (yh t) * η t) =
          (g t (x t) (yε t) - g t (xh t) (yh t) - gx t (xh t) (yh t) * (x t - xh t) -
            gy t (xh t) (yh t) * (yε t - yh t)) +
          gx t (xh t) (yh t) * (x t - xh t - ε * ξ t) := by simp only [yε]; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h1 : ω * (|x t - xh t| + |yε t - yh t|) ≤ ω * ((C1 + B) * |ε|) :=
        mul_le_mul_of_nonneg_left (hsum t ht) hω.le
      have h2 : |gx t (xh t) (yh t)| * |x t - xh t - ε * ξ t| ≤
          Lx * |x t - xh t - ε * ξ t| :=
        mul_le_mul_of_nonneg_right hgx0 (abs_nonneg _)
      nlinarith
    have hgr := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0)
      (α := fun t => x t - xh t - ε * ξ t)
      (fun t ht => ((hxd' t ht).sub (hxh t ht)).sub ((hξ t ht).const_mul ε))
      (by simp [hx0', hx0, hξ0]) hbd
    intro t ht
    have := hgr t ht
    rw [sub_zero, sub_zero, Real.norm_eq_abs, variational_gronwallBound_linear] at this
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hGmono t ht) (by positivity)
  -- the objective
  have hint : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 T :=
    fun hφ => hφ.intervalIntegrable_of_Icc hT
  have h1i := hint (variational_continuousOn_comp hfc hxcε hyεc)
  have h0i := hint (variational_continuousOn_comp hfc hxc hyh)
  have hLi : IntervalIntegrable
      (fun t => fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t) volume 0 T :=
    hint (((variational_continuousOn_comp hfxc hxc hyh).mul hξc).add
    ((variational_continuousOn_comp hfyc hxc hyh).mul hη))
  have hsplit : (∫ t in (0 : ℝ)..T, f t (x t) (yε t)) - (∫ t in (0 : ℝ)..T, f t (xh t) (yh t)) -
      ε * ∫ t in (0 : ℝ)..T, (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t) =
      ∫ t in (0 : ℝ)..T, (f t (x t) (yε t) - f t (xh t) (yh t) -
        ε * (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t)) := by
    rw [intervalIntegral.integral_sub (h1i.sub h0i) (hLi.const_mul ε),
      intervalIntegral.integral_sub h1i h0i, intervalIntegral.integral_const_mul]
  refine ⟨x, hx0', hxd', ?_⟩
  rw [hsplit]
  have hbound : ∀ t ∈ uIoc 0 T, ‖f t (x t) (yε t) - f t (xh t) (yh t) -
      ε * (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t)‖ ≤
      ω * (C1 + B) * |ε| + Mx * (ω * (C1 + B) * |ε| * G1) := by
    intro t ht
    have htS : t ∈ S := by
      rw [uIoc_of_le hT] at ht
      exact Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    have hE := hlf t htS (x t) (yε t) (hdf t htS) (hyf t htS)
    have hfx0 : |fx t (xh t) (yh t)| ≤ Mx := hMx t htS _ _ (by simp) (by simp [hB])
    have heq : f t (x t) (yε t) - f t (xh t) (yh t) -
        ε * (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t) =
        (f t (x t) (yε t) - f t (xh t) (yh t) - fx t (xh t) (yh t) * (x t - xh t) -
          fy t (xh t) (yh t) * (yε t - yh t)) +
        fx t (xh t) (yh t) * (x t - xh t - ε * ξ t) := by simp only [yε]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : ω * (|x t - xh t| + |yε t - yh t|) ≤ ω * ((C1 + B) * |ε|) :=
      mul_le_mul_of_nonneg_left (hsum t htS) hω.le
    have h2 : |fx t (xh t) (yh t)| * |x t - xh t - ε * ξ t| ≤
        Mx * (ω * (C1 + B) * |ε| * G1) :=
      mul_le_mul hfx0 (hr t htS) (abs_nonneg _) hMx0
    nlinarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- First-order condition for a one-parameter family: if `W(ε) ≤ W(0)` for small `|ε|` and
`W(ε) = W(0) + ε D + o(ε)` (in the form: for every `ω > 0`, `|W ε − W 0 − ε D| ≤ ω K |ε|` for
small `ε`), then `D = 0` ((7.8), MS p. 263). -/
theorem variational_derivative_zero {W : ℝ → ℝ} {D K : ℝ}
    (hle : ∃ e > 0, ∀ ε, |ε| ≤ e → W ε ≤ W 0)
    (hexp : ∀ ω > 0, ∃ δ > 0, ∀ ε, |ε| ≤ δ → |W ε - W 0 - ε * D| ≤ ω * K * |ε|) : D = 0 := by
  obtain ⟨e, he, hWe⟩ := hle
  have hDle : ∀ ω > 0, |D| ≤ ω * K := by
    intro ω hω
    obtain ⟨δ, hδ, hW⟩ := hexp ω hω
    set m := min e δ
    have hm : 0 < m := lt_min he hδ
    have hside : ∀ ε : ℝ, |ε| = m → ε * D ≤ ω * K * m := by
      intro ε hε
      have h1 := hWe ε (hε ▸ min_le_left _ _)
      have h2 := hW ε (hε ▸ min_le_right _ _)
      rw [hε] at h2
      linarith [(abs_le.1 h2).1]
    have h1 := hside m (abs_of_pos hm)
    have h2 := hside (-m) (by rw [abs_neg, abs_of_pos hm])
    rw [abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |D| := abs_pos.2 hne
  have hK : 0 ≤ K := by
    have := hDle 1 one_pos
    linarith [abs_nonneg D]
  have := hDle (|D| / (K + 1)) (by positivity)
  have h3 : |D| / (K + 1) * K < |D| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end FirstVariation

end Acemoglu.OptimalControl
