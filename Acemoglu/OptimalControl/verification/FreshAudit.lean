import AcemogluDifferentialEquations
import EulerTransversality.GrowthModel
import Mathlib
import RamseyCassKoopmans.Concavity
import RamseyCassKoopmans.Stationary
import RamseyCassKoopmans
import AcemogluSolow
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Variational necessary conditions (Acemoglu, §7.1)

Acemoglu, *Introduction to Modern Economic Growth*, §7.1 (MS pp. 260–267).

* (7.1)–(7.3): `finiteHorizon_W`, `finiteHorizon_Admissible` (free terminal state), the
  fixed-endpoint class `finiteHorizon_AdmissibleFixed` ((7.11)).
* (7.6)–(7.7) and the integration by parts after (7.7): `equation_7_6`, `equation_7_7`.
* Theorem 7.1 (free endpoint, interior continuous control): `theorem_7_1`, proved in full by the
  first variation (`variational_first_variation`), a costate solving (7.10) with `λ(t₁) = 0`,
  integration by parts and the choice `η = f_y + λ g_y`. The book's interiority hypothesis is
  pointwise; the variation needs a uniform margin `ball (ŷ(t)) r ⊆ Y(t)`, and with a merely
  pointwise interior the theorem is false: `theorem_7_1_printed_false`.
* Counterexample machinery: `variational_oddDyadic_unique`, `variational_dyadicBound`,
  `variational_thomaeY` (open convex control sets containing `0` whose bound has `liminf 0`
  everywhere), `variational_thomaeY_nonpos`; the printed statement `theorem_7_1_printed`.
* Exercise 7.1 (in `Examples`): `exercise_7_1`, `exercise_7_1_printed_false`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section NecessaryConditions

/-- Acemoglu, (7.1), MS p. 260: the objective `W(x, y) = ∫_0^{t₁} f(t, x(t), y(t)) dt`. -/
noncomputable def finiteHorizon_W {E F : Type*} (f : ℝ → E → F → ℝ) (t1 : ℝ) (x : ℝ → E)
    (y : ℝ → F) : ℝ :=
  ∫ t in (0 : ℝ)..t1, f t (x t) (y t)

/-- Acemoglu, (7.2)–(7.3), MS p. 260 (and (7.22)–(7.23), MS p. 272, for vector states and
controls): an admissible pair with free terminal state: `x(0) = x₀`, `ẋ = g(t, x, y)` on
`[0, t₁]` (one-sided at the endpoints) and `y(t) ∈ Y(t)`. -/
def finiteHorizon_Admissible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 : E) (t1 : ℝ) (x : ℝ → E) (y : ℝ → F) : Prop :=
  x 0 = x0 ∧ (∀ t ∈ Icc 0 t1, HasDerivWithinAt x (g t (x t) (y t)) (Icc 0 t1) t) ∧
    ∀ t ∈ Icc 0 t1, y t ∈ Y t

/-- Acemoglu, (7.11), MS p. 264: an admissible pair with fixed terminal state `x(t₁) = x₁`. -/
def finiteHorizon_AdmissibleFixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 x1 : E) (t1 : ℝ) (x : ℝ → E) (y : ℝ → F) : Prop :=
  finiteHorizon_Admissible g Y x0 t1 x y ∧ x t1 = x1

/-- Acemoglu, (7.6), MS p. 262: along an admissible pair, `∫ λ (g − ẋ) = 0` for every `λ`. -/
theorem equation_7_6 {g : ℝ → ℝ → ℝ → ℝ} {t1 : ℝ} {x y : ℝ → ℝ} (ht1 : 0 ≤ t1)
    (lam xdot : ℝ → ℝ) (hxdot : ∀ t ∈ Icc 0 t1, xdot t = g t (x t) (y t)) :
    ∫ t in (0 : ℝ)..t1, lam t * (g t (x t) (y t) - xdot t) = 0 := by
  refine (intervalIntegral.integral_congr fun t htt => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le ht1] at htt
  simp [hxdot t htt]

/-- Acemoglu, (7.7) and the integration by parts after it, MS p. 263: for an admissible pair with
continuous control and any `C¹` function `λ`,
`W = ∫_0^{t₁} [f + λ g + λ̇ x] dt − λ(t₁) x(t₁) + λ(0) x₀`. -/
theorem equation_7_7 {f g : ℝ → ℝ → ℝ → ℝ}
    (hfc : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set ℝ} {x0 t1 : ℝ}
    (ht1 : 0 ≤ t1) {x y : ℝ → ℝ} (h : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1)) {lam lam' : ℝ → ℝ} (hlam : ∀ t, HasDerivAt lam (lam' t) t)
    (hlam' : Continuous lam') :
    finiteHorizon_W f t1 x y =
      (∫ t in (0 : ℝ)..t1, (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t)) -
        lam t1 * x t1 + lam 0 * x0 := by
  obtain ⟨hx0, hxd, -⟩ := h
  have hxc : ContinuousOn x (Icc 0 t1) := fun t ht => (hxd t ht).continuousWithinAt
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hlam t).continuousAt
  have hF := variational_continuousOn_comp hfc hxc hy
  have hG := variational_continuousOn_comp hgc hxc hy
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 t1) → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1
  have hD : ∫ t in (0 : ℝ)..t1, (lam t * g t (x t) (y t) + lam' t * x t) =
      lam t1 * x t1 - lam 0 * x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht1
      (hlc.continuousOn.mul hxc) (fun t ht => ?_)
      (hI ((hlc.continuousOn.mul hG).add (hlam'.continuousOn.mul hxc)))
    have hxa : HasDerivAt x (g t (x t) (y t)) t :=
      (hxd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ((hlam t).mul hxa).hasDerivWithinAt.congr_deriv (by ring)
  have hsplit : ∫ t in (0 : ℝ)..t1,
      (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t) =
      finiteHorizon_W f t1 x y + ∫ t in (0 : ℝ)..t1, (lam t * g t (x t) (y t) + lam' t * x t) := by
    have hJ : IntervalIntegrable (fun t => lam t * g t (x t) (y t) + lam' t * x t) volume 0 t1 :=
      hI ((hlc.continuousOn.mul hG).add (hlam'.continuousOn.mul hxc))
    have hF' : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1 := hI hF
    rw [finiteHorizon_W, ← intervalIntegral.integral_add hF' hJ]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hsplit, hD, hx0]
  ring

/-- **Theorem 7.1** (Acemoglu, Necessary Conditions, MS p. 264). Let `f, g` be continuously
differentiable and let `(x̂, ŷ)` be an admissible pair (free terminal state) with `ŷ`
continuous and uniformly interior (`ball (ŷ(t)) r ⊆ Y(t)` for some `r > 0`; the book's pointwise
interiority does not suffice, `theorem_7_1_printed_false`) that maximizes `W` among admissible
pairs with continuous controls. Then there is a continuously differentiable costate `λ` with
(7.9) `f_y + λ g_y = 0`, (7.10) `λ̇ = −(f_x + λ g_x)` on `[0, t₁]`, and `λ(t₁) = 0`. -/
theorem theorem_7_1 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 := by
  obtain ⟨hx0, hxd, -⟩ := had
  obtain ⟨r, hr, hball⟩ := hint
  have hf' := hf
  have hg' := hg
  obtain ⟨-, -, -, hfxc, hfyc⟩ := hf
  obtain ⟨-, -, -, hgxc, hgyc⟩ := hg
  set S := Icc (0 : ℝ) t1 with hSdef
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  set p : ℝ → ℝ := fun t => (projIcc 0 t1 ht1.le t : ℝ) with hpdef
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpS : ∀ t, p t ∈ S := fun t => (projIcc 0 t1 ht1.le t).2
  have hpeq : ∀ t ∈ S, p t = t := fun t ht => by simp [p, projIcc_of_mem ht1.le ht]
  have hext : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → Continuous (fun t => φ (p t)) :=
    fun hφ => hφ.comp_continuous hpc hpS
  have hextG : ∀ {G : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) →
      Continuous (fun t => G (p t) (xh (p t)) (yh (p t))) := fun hG =>
    hG.comp (hpc.prodMk ((hext hxc).prodMk (hext hyc)))
  -- the costate: `λ̇ = −g_x λ − f_x`, `λ(t₁) = 0`
  set a : ℝ → ℝ := fun t => -gx (p t) (xh (p t)) (yh (p t))
  set b : ℝ → ℝ := fun t => -fx (p t) (xh (p t)) (yh (p t))
  have ha : Continuous a := (hextG hgxc).neg
  have hb : Continuous b := (hextG hfxc).neg
  obtain ⟨lam, hlam, hlamT⟩ := variational_linear_solution ha hb t1 0
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hlam t).continuousAt
  have hlamS : ∀ t ∈ S, a t * lam t + b t =
      -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)) := fun t ht => by
    simp only [a, b, hpeq t ht]; ring
  -- the direction `η = f_y + λ g_y`
  set η : ℝ → ℝ := fun t => fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) with hηdef
  have hηc : ContinuousOn η S := (variational_continuousOn_comp hfyc hxc hyc).add
    (hlc.continuousOn.mul (variational_continuousOn_comp hgyc hxc hyc))
  -- the linearised state `ξ̇ = g_x ξ + g_y η`, `ξ(0) = 0`
  set a2 : ℝ → ℝ := fun t => gx (p t) (xh (p t)) (yh (p t))
  set b2 : ℝ → ℝ := fun t => gy (p t) (xh (p t)) (yh (p t)) * η (p t)
  have ha2 : Continuous a2 := hextG hgxc
  have hb2 : Continuous b2 := (hextG hgyc).mul (hext hηc)
  obtain ⟨ξ, hξ, hξ0⟩ := variational_linear_solution ha2 hb2 0 0
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  have hξS : ∀ t ∈ S, HasDerivWithinAt ξ
      (gx t (xh t) (yh t) * ξ t + gy t (xh t) (yh t) * η t) S t := fun t ht =>
    (hξ t).hasDerivWithinAt.congr_deriv (by simp only [a2, b2, hpeq t ht])
  obtain ⟨K₀, hK₀, hvar⟩ := variational_first_variation hf' hg' ht1.le hx0 hxd hyc hηc hξ0 hξS
  -- `W'(0) = ∫ η²` by integration by parts
  set D := ∫ t in (0 : ℝ)..t1, (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t)
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  have hDsq : D = ∫ t in (0 : ℝ)..t1, η t * η t := by
    have hP : ∫ t in (0 : ℝ)..t1, ((a t * lam t + b t) * ξ t + lam t * (a2 t * ξ t + b2 t)) =
        lam t1 * ξ t1 - lam 0 * ξ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hlam t).mul (hξ t))
        (((ha.mul hlc).add hb).mul hξc |>.add (hlc.mul ((ha2.mul hξc).add hb2))
          |>.intervalIntegrable _ _)
    rw [hlamT, hξ0, zero_mul, mul_zero, sub_zero] at hP
    have hcongr : ∫ t in (0 : ℝ)..t1,
        (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t) =
        ∫ t in (0 : ℝ)..t1, (η t * η t -
          ((a t * lam t + b t) * ξ t + lam t * (a2 t * ξ t + b2 t))) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht1.le] at ht
      simp only [a, b, a2, b2, hpeq t ht, η]
      ring
    have hηη : IntervalIntegrable (fun t => η t * η t) volume 0 t1 := hI (hηc.mul hηc)
    have hcongr' : D = _ := hcongr
    have hPi : IntervalIntegrable
        (fun t => (a t * lam t + b t) * ξ t + lam t * (a2 t * ξ t + b2 t)) volume 0 t1 :=
      (((ha.mul hlc).add hb).mul hξc |>.add (hlc.mul ((ha2.mul hξc).add hb2)))
        |>.intervalIntegrable _ _
    rw [hcongr', intervalIntegral.integral_sub hηη hPi, hP, sub_zero]
  -- optimality forces `W'(0) = 0`
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hηc
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hηB : ∀ t ∈ S, |η t| ≤ B := fun t ht => (hB0 t ht).trans (le_max_left _ _)
  have hDle : ∀ ω > 0, |D| ≤ ω * K₀ := by
    intro ω hω
    obtain ⟨δ, hδ, hW⟩ := hvar ω hω
    set e := min δ (r / (2 * (B + 1)))
    have he : 0 < e := lt_min hδ (by positivity)
    have hside : ∀ ε : ℝ, |ε| = e → ε * D ≤ ω * K₀ * e := by
      intro ε hε
      obtain ⟨x, hx0', hxd', hWε⟩ := hW ε (hε ▸ min_le_left _ _)
      have hadm : finiteHorizon_Admissible g Y x0 t1 x (fun t => yh t + ε * η t) := by
        refine ⟨hx0', hxd', fun t ht => hball t ht ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hε]
        have h1 : e * |η t| ≤ e * B := mul_le_mul_of_nonneg_left (hηB t ht) he.le
        have h2 : e * B < r := by
          have : e ≤ r / (2 * (B + 1)) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith
        linarith
      have hopt' := hopt _ _ hadm (hyc.add (continuousOn_const.mul hηc))
      simp only [finiteHorizon_W] at hopt'
      rw [hε] at hWε
      have := (abs_le.1 hWε).1
      linarith
    have h1 := hside e (abs_of_pos he)
    have h2 := hside (-e) (by rw [abs_neg, abs_of_pos he])
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hD0 : D = 0 := by
    by_contra hne
    have hpos : 0 < |D| := abs_pos.2 hne
    have := hDle (|D| / (K₀ + 1)) (by positivity)
    have h3 : |D| / (K₀ + 1) * K₀ < |D| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hη0 := variational_eq_zero_of_integral_sq ht1 hηc (hDsq ▸ hD0)
  refine ⟨lam, fun t => a t * lam t + b t, (ha.mul hlc).add hb, hlam, hη0, hlamS, hlamT⟩

/-- Odd dyadic representations are unique: `(2k+1)/2ⁿ = (2j+1)/2ᵐ` forces `n = m`. -/
theorem variational_oddDyadic_unique {n m : ℕ} {k j : ℤ}
    (h : ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n = ((2 * j + 1 : ℤ) : ℝ) / 2 ^ m) : n = m := by
  have key : ∀ {n m : ℕ} {k j : ℤ}, n < m →
      ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n ≠ ((2 * j + 1 : ℤ) : ℝ) / 2 ^ m := by
    intro n m k j hnm heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    have hz : ((2 * k + 1) * 2 ^ (n + d + 1) : ℤ) = (2 * j + 1) * 2 ^ n := by exact_mod_cast heq
    have hz' : (2 * ((2 * k + 1) * 2 ^ d) : ℤ) * 2 ^ n = (2 * j + 1) * 2 ^ n := by
      rw [← hz]; ring
    have h2 := mul_right_cancel₀ (by positivity : (2 : ℤ) ^ n ≠ 0) hz'
    generalize (2 * k + 1) * 2 ^ d = z at h2
    omega
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd h (key hlt)
  · exact heq
  · exact absurd h.symm (key hgt)

/-- The bound of `variational_thomaeY`: `(1/2)ⁿ` at an odd dyadic `(2k+1)/2ⁿ`, `1` elsewhere. -/
noncomputable def variational_dyadicBound (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, ∃ k : ℤ, t = ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n then (1 / 2) ^ Nat.find h
    else 1

/-- The control sets of `theorem_7_1_printed_false`: `Y(t) = (−∞, b(t))` with
`b = variational_dyadicBound > 0`; each is open and convex and contains `0`, but `b` has
`liminf 0` at every point. -/
def variational_thomaeY (t : ℝ) : Set ℝ := Iio (variational_dyadicBound t)

theorem variational_dyadicBound_pos (t : ℝ) : 0 < variational_dyadicBound t := by
  unfold variational_dyadicBound
  split_ifs <;> positivity

theorem variational_dyadicBound_odd (n : ℕ) (k : ℤ) :
    variational_dyadicBound (((2 * k + 1 : ℤ) : ℝ) / 2 ^ n) = (1 / 2) ^ n := by
  have h : ∃ n' : ℕ, ∃ k' : ℤ, ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n = ((2 * k' + 1 : ℤ) : ℝ) / 2 ^ n' :=
    ⟨n, k, rfl⟩
  classical
  unfold variational_dyadicBound
  split_ifs with h'
  · obtain ⟨j, hj⟩ := Nat.find_spec h'
    exact congrArg _ (variational_oddDyadic_unique hj).symm
  · exact absurd h h'

/-- Every point of `[0, 1]` is within `2⁻ⁿ` of an odd dyadic point of level `n ≥ 1` in
`[0, 1]`. -/
theorem variational_oddDyadic_near {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    ∃ k : ℤ, ((2 * k + 1 : ℤ) : ℝ) / 2 ^ (N + 1) ∈ Icc (0 : ℝ) 1 ∧
      |((2 * k + 1 : ℤ) : ℝ) / 2 ^ (N + 1) - t₀| ≤ 1 / 2 ^ (N + 1) := by
  set P : ℝ := 2 ^ (N + 1)
  have hP : 0 < P := by positivity
  have hP2 : (2 : ℝ) ≤ P := by
    simp only [P, pow_succ]
    nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := N)]
  set u := t₀ * P
  have hu0 : 0 ≤ u := mul_nonneg ht₀.1 hP.le
  have hu1 : u ≤ P := by nlinarith [ht₀.2]
  have hkey : ∀ q : ℤ, |(q : ℝ) - u| ≤ 1 → 0 ≤ (q : ℝ) → (q : ℝ) ≤ P →
      (q : ℝ) / P ∈ Icc (0 : ℝ) 1 ∧ |(q : ℝ) / P - t₀| ≤ 1 / P := by
    intro q hq h0 h1
    refine ⟨⟨div_nonneg h0 hP.le, (div_le_one hP).2 h1⟩, ?_⟩
    have : (q : ℝ) / P - t₀ = ((q : ℝ) - u) / P := by simp only [u]; field_simp
    rw [this, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right hq hP.le
  by_cases hu : u ≤ P - 1
  · refine ⟨⌊u / 2⌋, ?_⟩
    have hf1 := Int.floor_le (u / 2)
    have hf2 := Int.lt_floor_add_one (u / 2)
    have hf0 : (0 : ℝ) ≤ ⌊u / 2⌋ := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
    refine hkey (2 * ⌊u / 2⌋ + 1) ?_ (by push_cast; linarith) (by push_cast; linarith)
    push_cast
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, (M : ℝ) = 2 ^ N := ⟨2 ^ N, by push_cast; ring⟩
    refine ⟨M - 1, ?_⟩
    have hPM : P = 2 * M := by rw [hM]; simp only [P]; ring
    refine hkey (2 * (M - 1) + 1) ?_ (by push_cast; linarith) (by push_cast; linarith)
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- A continuous control with `y(t) ∈ variational_thomaeY t` on `[0, 1]` is `≤ 0` there. -/
theorem variational_thomaeY_nonpos {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 1))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ variational_thomaeY t) : ∀ t ∈ Icc (0 : ℝ) 1, y t ≤ 0 := by
  intro t₀ ht₀
  by_contra hpos'
  have hpos := not_le.1 hpos'
  obtain ⟨δ, hδ, hδy⟩ := Metric.continuousWithinAt_iff.1 (hy t₀ ht₀) _ (half_pos hpos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hδ (half_pos hpos))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hkI, hkd⟩ := variational_oddDyadic_near ht₀ N
  set t := ((2 * k + 1 : ℤ) : ℝ) / 2 ^ (N + 1)
  have hN' : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  have hpow : (1 : ℝ) / 2 ^ (N + 1) = (1 / 2) ^ (N + 1) := by rw [one_div_pow]
  have hdist : dist t t₀ < δ := by
    rw [Real.dist_eq]
    calc |t - t₀| ≤ 1 / 2 ^ (N + 1) := hkd
      _ < δ := by rw [hpow]; exact lt_of_le_of_lt hN' (hN.trans_le (min_le_left _ _))
  have h1 := hδy hkI hdist
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := hY t hkI
  simp only [variational_thomaeY, mem_Iio, t, variational_dyadicBound_odd] at h2
  have h3 : (1 / 2 : ℝ) ^ (N + 1) < y t₀ / 2 := lt_of_le_of_lt hN' (hN.trans_le (min_le_right _ _))
  linarith [h1.1]

/-- Theorem 7.1 as printed (MS p. 264): `Y(t)` nonempty and convex, `ŷ` continuous with
`ŷ(t) ∈ Int Y(t)` for each `t` (pointwise), optimal among admissible pairs with continuous
controls ⇒ there is a `C¹` costate with (7.9), (7.10), `λ(t₁) = 0`. -/
def theorem_7_1_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 → (∀ t, Convex ℝ (Y t)) →
    finiteHorizon_Admissible g Y x0 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∀ t ∈ Icc 0 t1, yh t ∈ interior (Y t)) →
    (∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0

/-- **Theorem 7.1 with pointwise interiority is false** (the variation step "we can always find
`ε_η`", MS p. 262, needs a margin uniform in `t`): `f = y`, `g = 0`, `x₀ = 0`, `t₁ = 1`,
`Y(t) = (−∞, b(t))` with `b((2k+1)/2ⁿ) = 2⁻ⁿ` and `b = 1` elsewhere. Every `Y(t)` is open and
convex and contains `ŷ(t) = 0`, but every continuous admissible control is `≤ 0`
(`variational_thomaeY_nonpos`), so `ŷ = 0` is optimal, while `f_y + λ g_y = 1 ≠ 0`. -/
theorem theorem_7_1_printed_false : ¬ theorem_7_1_printed := by
  intro h
  have hf : variational_C1 (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 1) :=
    ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
      by fun_prop⟩
  have hg : variational_C1 (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 0) (fun _ _ _ => 0) :=
    ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _, by fun_prop,
      by fun_prop, by fun_prop⟩
  obtain ⟨lam, -, -, -, h79, -, -⟩ := h (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 0) variational_thomaeY 0 1 (fun _ => 0)
    (fun _ => 0) hf hg one_pos (fun _ => convex_Iio _)
    ⟨rfl, fun _ _ => hasDerivWithinAt_const _ _ _, fun t _ => variational_dyadicBound_pos t⟩
    continuousOn_const (fun t _ => by
      rw [variational_thomaeY, interior_Iio]; exact variational_dyadicBound_pos t)
    (fun x y hxy hy => by
      have h0 := variational_thomaeY_nonpos hy hxy.2.2
      have := intervalIntegral.integral_mono_on zero_le_one
        (hy.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (intervalIntegrable_const (c := (0 : ℝ)))
        fun t ht => h0 t ht
      simpa [finiteHorizon_W] using this)
  have := h79 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

end NecessaryConditions

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Sufficiency: Mangasarian and Arrow (Acemoglu, §7.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.2 (MS pp. 268–273). General
(inner-product state space `E`, normed control space `F`) machinery behind Theorems 7.4, 7.5,
7.7, 7.8 and Exercises 7.2, 7.7, 7.8, with the boundary term `⟪λ(t₁), x(t₁) − x̂(t₁)⟫` kept, so
that free (`λ(t₁) = 0`) and fixed (`x(t₁) = x̂(t₁)`) terminal states are both covered.

* `finiteHorizon_sufficiency_core`: the integration by parts (7.17)–(7.20) of the proof of
  Theorem 7.5, as a one-sided FTC (only the competitor's payoff needs to be integrable).
* `finiteHorizon_concave_le`, `finiteHorizon_strictConcave_lt`: tangent-plane inequalities for
  (strictly) concave differentiable functions (via
  `DPExtensions.EulerTransversality.concave_tangent`).
* `finiteHorizon_envelope`, `finiteHorizon_envelope_strict`, `finiteHorizon_envelope_hasFDerivAt`:
  the envelope step of Arrow's theorem (first line of (7.18)) and Exercise 7.2: a concave `M`
  touching a differentiable `h ≤ M` at `x̂` is differentiable there with `M' = h'`.
* `finiteHorizon_mangasarian`, `finiteHorizon_mangasarian_unique`: Mangasarian with boundary
  term, and uniqueness of the pair under strict concavity (competitors with continuous controls).
* `finiteHorizon_arrow`, `finiteHorizon_arrow_unique`: Arrow with boundary term, under the
  maximum condition, and uniqueness of the state path under strict concavity of `M`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integration-by-parts core of the sufficiency proofs (the proof of Theorem 7.5,
(7.17)–(7.20), MS pp. 270–271), with the boundary term kept. If on `(0, t₁)`
`f + ⟪λ, ẋ⟫ ≤ f̂ + ⟪λ, ẋ̂⟫ − ⟪λ̇, x − x̂⟫` and `x(0) = x̂(0)`, then
`∫ f ≤ ∫ f̂ − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. Only the competitor's payoff needs to be integrable. -/
theorem finiteHorizon_sufficiency_core {t1 : ℝ} (ht1 : 0 ≤ t1) {x xh lam lam' gc gh : ℝ → E}
    {fc fh : ℝ → ℝ}
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hx : ∀ t ∈ Icc 0 t1, HasDerivWithinAt x (gc t) (Icc 0 t1) t)
    (hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt xh (gh t) (Icc 0 t1) t) (h0 : x 0 = xh 0)
    (hfc : IntervalIntegrable fc volume 0 t1) (hfh : IntervalIntegrable fh volume 0 t1)
    (hineq : ∀ t ∈ Ioo 0 t1, fc t + inner ℝ (lam t) (gc t) ≤
      fh t + inner ℝ (lam t) (gh t) - inner ℝ (lam' t) (x t - xh t)) :
    ∫ t in (0 : ℝ)..t1, fc t ≤
      (∫ t in (0 : ℝ)..t1, fh t) - inner ℝ (lam t1) (x t1 - xh t1) := by
  have hcont : ContinuousOn (fun t => inner ℝ (lam t) (x t - xh t)) (Icc 0 t1) :=
    ContinuousOn.inner (fun t ht => (hlam t ht).continuousWithinAt)
      (fun t ht => ((hx t ht).sub (hxh t ht)).continuousWithinAt)
  have hderiv : ∀ t ∈ Ioo 0 t1, HasDerivWithinAt (fun t => inner ℝ (lam t) (x t - xh t))
      (inner ℝ (lam t) (gc t - gh t) + inner ℝ (lam' t) (x t - xh t)) (Ioi t) t := by
    intro t ht
    have hn : Icc 0 t1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 := ((hlam t (Ioo_subset_Icc_self ht)).hasDerivAt hn)
    have h2 := (((hx t (Ioo_subset_Icc_self ht)).sub (hxh t (Ioo_subset_Icc_self ht))).hasDerivAt
      hn)
    exact (h1.inner ℝ h2).hasDerivWithinAt
  have hint : IntegrableOn (fun t => fh t - fc t) (Icc 0 t1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).1 (hfh.sub hfc)
  have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht1 hcont hderiv hint
    (fun t ht => by
      have := hineq t ht
      rw [inner_sub_right]
      linarith)
  rw [intervalIntegral.integral_sub hfh hfc, h0, sub_self, inner_zero_right, sub_zero] at this
  linarith

/-- A concave function lies below its tangent plane (normed-space version of
`DPExtensions.EulerTransversality.concave_tangent`, which it uses on the segment `[p, q]`): if
`Φ` is concave on `S ∋ p, q` and differentiable at `p`, then `Φ q ≤ Φ p + Φ'(p)(q − p)`. -/
theorem finiteHorizon_concave_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {Φ : V → ℝ} {L : V →L[ℝ] ℝ} {p q : V} (hconc : ConcaveOn ℝ S Φ) (hp : p ∈ S)
    (hq : q ∈ S) (hd : HasFDerivAt Φ L p) : Φ q ≤ Φ p + L (q - p) := by
  set ℓ : ℝ →ᵃ[ℝ] V := AffineMap.lineMap p q
  have hc := hconc.comp_affineMap ℓ
  have hd0 : HasFDerivAt Φ L (ℓ 0) := by
    simp only [ℓ, AffineMap.lineMap_apply_zero]
    exact hd
  have hd' : HasDerivAt (Φ ∘ ℓ) (L (q - p)) 0 :=
    hd0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have h0 : (0 : ℝ) ∈ ⇑ℓ ⁻¹' S := by simpa [ℓ] using hp
  have h1 : (1 : ℝ) ∈ ⇑ℓ ⁻¹' S := by simpa [ℓ] using hq
  have := DPExtensions.EulerTransversality.concave_tangent hc h0 h1 hd'
  simpa [ℓ] using this

/-- Strict version of `finiteHorizon_concave_le`: for a strictly concave `Φ` and `q ≠ p`,
`Φ q < Φ p + Φ'(p)(q − p)`. -/
theorem finiteHorizon_strictConcave_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {Φ : V → ℝ} {L : V →L[ℝ] ℝ} {p q : V} (hconc : StrictConcaveOn ℝ S Φ)
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hd : HasFDerivAt Φ L p) :
    Φ q < Φ p + L (q - p) := by
  have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ S :=
    hconc.1 hp hq (by norm_num) (by norm_num) (by norm_num)
  have hs := hconc.2 hp hq hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hle := finiteHorizon_concave_le hconc.concaveOn hp hm hd
  have hmp : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q - p = (1 / 2 : ℝ) • (q - p) := by module
  rw [hmp, L.map_smul, smul_eq_mul] at hle
  simp only [smul_eq_mul] at hs
  linarith

/-- The envelope step of Arrow's theorem (the first line of (7.18), MS p. 270, corrected): if
`M` is concave, `M ≥ h` and `M(x̂) = h(x̂)` (the control attains the maximum at `x̂`), and `h`
is differentiable at `x̂`, then `h'(x̂)` is a supergradient of `M` at `x̂`:
`M x ≤ M x̂ + h'(x̂)(x − x̂)`. -/
theorem finiteHorizon_envelope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M h : V → ℝ} {L : V →L[ℝ] ℝ} {xh : V} (hconc : ConcaveOn ℝ univ M)
    (hge : ∀ x, h x ≤ M x) (heq : M xh = h xh) (hd : HasFDerivAt h L xh) (x : V) :
    M x ≤ M xh + L (x - xh) := by
  set d := x - xh with hddef
  have hφ : HasDerivAt (fun s : ℝ => h (xh - s • d)) (L (-d)) 0 := by
    have hl : HasDerivAt (fun s : ℝ => xh - s • d) (-d) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_sub xh
    have hd0 : HasFDerivAt h L (xh - (0 : ℝ) • d) := by simpa using hd
    exact hd0.comp_hasDerivAt (0 : ℝ) hl
  have hlim := hφ.tendsto_slope_zero_right
  have hlim' : Tendsto (fun s : ℝ => -(s⁻¹ • (h (xh - (0 + s) • d) - h (xh - (0 : ℝ) • d))))
      (𝓝[>] 0) (𝓝 (L d)) := by
    have := hlim.neg
    simpa [L.map_neg] using this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      M x - M xh ≤ -(s⁻¹ • (h (xh - (0 + s) • d) - h (xh - (0 : ℝ) • d))) := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs : 0 < s := hs
    set z := xh - s • d
    have hx : x = xh + d := by simp [d]
    have hcomb : (1 / (1 + s)) • z + (s / (1 + s)) • x = xh := by
      rw [hx]
      simp only [z, smul_sub, smul_add, smul_smul]
      have h1 : 1 / (1 + s) * s = s / (1 + s) := by ring
      rw [h1]
      have h2 : (1 / (1 + s)) • xh + (s / (1 + s)) • xh = xh := by
        rw [← add_smul]
        have : 1 / (1 + s) + s / (1 + s) = 1 := by field_simp
        rw [this, one_smul]
      calc (1 / (1 + s)) • xh - (s / (1 + s)) • d + ((s / (1 + s)) • xh + (s / (1 + s)) • d)
          = (1 / (1 + s)) • xh + (s / (1 + s)) • xh := by abel
        _ = xh := h2
    have hc := hconc.2 (mem_univ z) (mem_univ x) (by positivity : (0 : ℝ) ≤ 1 / (1 + s))
      (by positivity : (0 : ℝ) ≤ s / (1 + s)) (by field_simp)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hz := hge z
    simp only [zero_add, zero_smul, sub_zero, smul_eq_mul]
    rw [← heq]
    have key : s * (M x - M xh) ≤ M xh - h z := by
      have h3 : 1 / (1 + s) * M z + s / (1 + s) * M x ≤ M xh := hc
      have h4 : M z + s * M x ≤ (1 + s) * M xh := by
        have h5 : (1 + s) * (1 / (1 + s) * M z + s / (1 + s) * M x) = M z + s * M x := by
          field_simp
        nlinarith
      nlinarith
    rw [show -(s⁻¹ * (h z - M xh)) = (M xh - h z) / s by field_simp; ring]
    rw [le_div_iff₀ hs]
    linarith
  have := ge_of_tendsto hlim' hev
  linarith

/-- Strict envelope step: if moreover `M` is strictly concave, the supergradient inequality is
strict for `x ≠ x̂`. -/
theorem finiteHorizon_envelope_strict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M h : V → ℝ} {L : V →L[ℝ] ℝ} {xh : V} (hconc : StrictConcaveOn ℝ univ M)
    (hge : ∀ x, h x ≤ M x) (heq : M xh = h xh) (hd : HasFDerivAt h L xh) {x : V}
    (hne : xh ≠ x) : M x < M xh + L (x - xh) := by
  have hs := hconc.2 (mem_univ xh) (mem_univ x) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle := finiteHorizon_envelope hconc.concaveOn hge heq hd
    ((1 / 2 : ℝ) • xh + (1 / 2 : ℝ) • x)
  have hmp : (1 / 2 : ℝ) • xh + (1 / 2 : ℝ) • x - xh = (1 / 2 : ℝ) • (x - xh) := by module
  rw [hmp, L.map_smul, smul_eq_mul] at hle
  simp only [smul_eq_mul] at hs
  linarith

/-- Acemoglu, Exercise 7.2, MS p. 301, corrected: if `M` is concave, `M ≥ H(·, ŷ)` with
equality at `x̂` (the maximum condition) and `H(·, ŷ)` is differentiable at `x̂`, then `M` is
differentiable at `x̂` with the same derivative (the envelope theorem; with (7.14) this gives
`λ̇ = −M_x`). -/
theorem finiteHorizon_envelope_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M h : V → ℝ} {L : V →L[ℝ] ℝ} {xh : V} (hconc : ConcaveOn ℝ univ M)
    (hge : ∀ x, h x ≤ M x) (heq : M xh = h xh) (hd : HasFDerivAt h L xh) :
    HasFDerivAt M L xh := by
  have hd0 := hd
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun k => ?_)) hd
  have hup := finiteHorizon_envelope hconc hge heq hd0 (xh + k)
  have hlo := hge (xh + k)
  rw [add_sub_cancel_left] at hup
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : M (xh + k) - M xh - L k ≤ 0),
    abs_of_nonpos (by linarith : h (xh + k) - h xh - L k ≤ 0)]
  linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Mangasarian sufficiency with boundary term** (general state space `E` with inner product,
control space `F`): under (7.25)–(7.27) (`D_y H = 0`, `λ̇ = −D_x H`, admissibility) and joint
concavity of `H(t, ·, ·, λ(t)) = f + ⟪λ, g⟫` on `E × Y(t)`, every admissible competitor with
integrable payoff satisfies `W(x, y) ≤ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. -/
theorem finiteHorizon_mangasarian {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hHy : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤
      finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) := by
  refine finiteHorizon_sufficiency_core ht1 hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) hf hfh
    fun t ht => ?_
  have htI := Ioo_subset_Icc_self ht
  have hle := finiteHorizon_concave_le (hconc t htI) (p := (xh t, yh t)) (q := (x t, y t))
    ⟨mem_univ _, hadm.2.2 t htI⟩ ⟨mem_univ _, hxy.2.2 t htI⟩ (hH t htI)
  have hsplit : (x t, y t) - (xh t, yh t) = (x t - xh t, 0) + (0, y t - yh t) := by
    ext <;> simp
  rw [hsplit, map_add, hHx t htI, hHy t htI] at hle
  simp only at hle
  linarith

/-- **Mangasarian, strict concavity: uniqueness.** If moreover `H(t, ·, ·, λ(t))` is strictly
concave, `f`, `g` are continuous and `λ̇` is continuous, then any admissible competitor with a
continuous control that does at least as well, `W(x, y) ≥ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`,
coincides with `(x̂, ŷ)` on `[0, t₁]`. -/
theorem finiteHorizon_mangasarian_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (hHy : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) ≤
      finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t := by
  set S := Icc (0 : ℝ) t1
  have hxc : ContinuousOn x S := fun t ht => (hxy.2.1 t ht).continuousWithinAt
  have hxhc : ContinuousOn xh S := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam S := fun t ht => (hlam t ht).continuousWithinAt
  have hf1 : ContinuousOn (fun t => f t (x t) (y t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hf0 : ContinuousOn (fun t => f t (xh t) (yh t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  have hg1 : ContinuousOn (fun t => g t (x t) (y t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hg0 : ContinuousOn (fun t => g t (xh t) (yh t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  set H : ℝ → E → F → ℝ := fun t u v => f t u v + inner ℝ (lam t) (g t u v)
  set gap : ℝ → ℝ := fun t => H t (xh t) (yh t) - inner ℝ (lam' t) (x t - xh t) - H t (x t) (y t)
  have hgapc : ContinuousOn gap S := by
    have h1 : ContinuousOn (fun t => H t (xh t) (yh t)) S :=
      hf0.add (hlc.inner hg0)
    have h2 : ContinuousOn (fun t => H t (x t) (y t)) S :=
      hf1.add (hlc.inner hg1)
    exact (h1.sub (hlam'c.inner (hxc.sub hxhc))).sub h2
  have hgap : ∀ t ∈ S, 0 ≤ gap t ∧ ((x t, y t) ≠ (xh t, yh t) → 0 < gap t) := by
    intro t ht
    have hsplit : (x t, y t) - (xh t, yh t) = (x t - xh t, 0) + (0, y t - yh t) := by
      ext <;> simp
    have hle := finiteHorizon_concave_le (hconc t ht).concaveOn (p := (xh t, yh t))
      (q := (x t, y t)) ⟨mem_univ _, hadm.2.2 t ht⟩ ⟨mem_univ _, hxy.2.2 t ht⟩ (hH t ht)
    rw [hsplit, map_add, hHx t ht, hHy t ht] at hle
    simp only at hle
    refine ⟨by simp only [gap, H]; linarith, fun hne => ?_⟩
    have hlt := finiteHorizon_strictConcave_lt (hconc t ht) (p := (xh t, yh t))
      (q := (x t, y t)) ⟨mem_univ _, hadm.2.2 t ht⟩ ⟨mem_univ _, hxy.2.2 t ht⟩ (Ne.symm hne)
      (hH t ht)
    rw [hsplit, map_add, hHx t ht, hHy t ht] at hlt
    simp only at hlt
    simp only [gap, H]
    linarith
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  have hfI := hI hf1
  have hcore := finiteHorizon_sufficiency_core (fc := fun t => f t (x t) (y t) + gap t)
    ht1.le hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) (hfI.add (hI hgapc))
    (hI hf0) (fun t _ => by simp only [gap, H]; linarith)
  rw [intervalIntegral.integral_add hfI (hI hgapc)] at hcore
  intro t₀ ht₀
  by_contra hne
  have hne' : (x t₀, y t₀) ≠ (xh t₀, yh t₀) := fun h => hne (Prod.mk.inj h)
  have hpos := variational_integral_pos ht1 hgapc (fun t ht => (hgap t ht).1) ht₀
    ((hgap t₀ ht₀).2 hne')
  simp only [finiteHorizon_W] at hge
  linarith

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **Arrow sufficiency with boundary term** (general state space `E`, control space `F`;
Theorems 7.5, 7.8 corrected). `M(t, ·)` is any upper bound of `H(t, ·, y, λ(t))` over
`y ∈ Y(t)` (e.g. the maximized Hamiltonian (7.16)) that is concave and is attained by `ŷ(t)`
at `x̂(t)` (the maximum condition, which the book wrongly derives from (7.13)); with
`λ̇ = −H_x(t, x̂, ŷ, λ)`, every admissible competitor with integrable payoff satisfies
`W(x, y) ≤ W(x̂, ŷ) − ⟪λ(t₁), x(t₁) − x̂(t₁)⟫`. -/
theorem finiteHorizon_arrow {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {M : ℝ → E → ℝ} {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hMge : ∀ t ∈ Icc 0 t1, ∀ u, ∀ v ∈ Y t, f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hMmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤
      finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) := by
  refine finiteHorizon_sufficiency_core ht1 hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) hf hfh
    fun t ht => ?_
  have htI := Ioo_subset_Icc_self ht
  have henv := finiteHorizon_envelope (hMconc t htI)
    (fun u => hMge t htI u (yh t) (hadm.2.2 t htI)) (hMmax t htI) (hH t htI) (x t)
  rw [hHx t htI, hMmax t htI] at henv
  have := hMge t htI (x t) (y t) (hxy.2.2 t htI)
  linarith

omit [NormedSpace ℝ F] in
/-- **Arrow, strict concavity: the state path is unique** (Theorems 7.5, 7.8, corrected: the
book also claims uniqueness of the control, which fails, `theorem_7_5_printed_false`). If
`M(t, ·)` is strictly concave, `f`, `g` continuous and `λ̇` continuous, every admissible
competitor with a continuous control that does at least as well has `x = x̂` on `[0, t₁]`. -/
theorem finiteHorizon_arrow_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F}
    {x0 : E} {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {M : ℝ → E → ℝ} {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (hHx : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hMge : ∀ t ∈ Icc 0 t1, ∀ u, ∀ v ∈ Y t, f t u v + inner ℝ (lam t) (g t u v) ≤ M t u)
    (hMmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh - inner ℝ (lam t1) (x t1 - xh t1) ≤
      finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t := by
  set S := Icc (0 : ℝ) t1
  have hxc : ContinuousOn x S := fun t ht => (hxy.2.1 t ht).continuousWithinAt
  have hxhc : ContinuousOn xh S := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam S := fun t ht => (hlam t ht).continuousWithinAt
  have hf1 : ContinuousOn (fun t => f t (x t) (y t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hf0 : ContinuousOn (fun t => f t (xh t) (yh t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  have hg1 : ContinuousOn (fun t => g t (x t) (y t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxc.prodMk hyc))
  have hg0 : ContinuousOn (fun t => g t (xh t) (yh t)) S :=
    hgc.comp_continuousOn (continuousOn_id.prodMk (hxhc.prodMk hyhc))
  set H : ℝ → E → F → ℝ := fun t u v => f t u v + inner ℝ (lam t) (g t u v)
  set gap : ℝ → ℝ := fun t => H t (xh t) (yh t) - inner ℝ (lam' t) (x t - xh t) - H t (x t) (y t)
  have hgapc : ContinuousOn gap S :=
    ((hf0.add (hlc.inner hg0)).sub (hlam'c.inner (hxc.sub hxhc))).sub (hf1.add (hlc.inner hg1))
  have hgap : ∀ t ∈ S, 0 ≤ gap t ∧ (x t ≠ xh t → 0 < gap t) := by
    intro t ht
    have hge' := hMge t ht (x t) (y t) (hxy.2.2 t ht)
    have henv := finiteHorizon_envelope (hMconc t ht).concaveOn
      (fun u => hMge t ht u (yh t) (hadm.2.2 t ht)) (hMmax t ht) (hH t ht) (x t)
    rw [hHx t ht, hMmax t ht] at henv
    refine ⟨by simp only [gap, H]; linarith, fun hne => ?_⟩
    have hlt := finiteHorizon_envelope_strict (hMconc t ht)
      (fun u => hMge t ht u (yh t) (hadm.2.2 t ht)) (hMmax t ht) (hH t ht) (Ne.symm hne)
    rw [hHx t ht, hMmax t ht] at hlt
    simp only [gap, H]
    linarith
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  have hcore := finiteHorizon_sufficiency_core (fc := fun t => f t (x t) (y t) + gap t)
    ht1.le hlam hxy.2.1 hadm.2.1 (hxy.1.trans hadm.1.symm) ((hI hf1).add (hI hgapc))
    (hI hf0) (fun t _ => by simp only [gap, H]; linarith)
  rw [intervalIntegral.integral_add (hI hf1) (hI hgapc)] at hcore
  intro t₀ ht₀
  by_contra hne
  have hpos := variational_integral_pos ht1 hgapc (fun t ht => (hgap t ht).1) ht₀
    ((hgap t₀ ht₀).2 hne)
  simp only [finiteHorizon_W] at hge
  linarith

end Sufficiency

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Hamiltonian, the Maximum Principle and Mangasarian–Arrow (Acemoglu, §7.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.2.1 (MS pp. 268–271).

* (7.12) `finiteHorizon_H`; its derivatives `finiteHorizon_H_hasFDerivAt`,
  `finiteHorizon_H_hasFDerivAt_x`; `finiteHorizon_integrable`.
* Theorem 7.3 (Maximum Principle): `theorem_7_3` ((7.13)–(7.15), `λ(t₁) = 0` from Theorem 7.1,
  and the maximum condition when `H` is concave in `y`); the general maximum condition for a
  constant convex `Y` is the deferred `theorem_7_3_statement` (decision 6). As printed, for all
  `t` and all `y ∈ Y(t)`, it is false: `theorem_7_3_printed`, `theorem_7_3_printed_false`
  (control set jumping at one date, `finiteHorizon_jumpY`, `finiteHorizon_jumpY_bound`).
* MS p. 269: an interior maximum of (7.16) satisfies (7.13): `finiteHorizon_max_implies_7_13`.
* Theorem 7.4 (Mangasarian): `theorem_7_4`, `theorem_7_4_unique`; Exercise 7.7: `exercise_7_7`.
* Theorem 7.5 (Arrow), corrected with the maximum condition: `theorem_7_5`, and uniqueness of
  the state path `theorem_7_5_unique`. As printed both parts are false:
  `theorem_7_5_printed_false` ((7.13) does not give `M(x̂) = H(x̂, ŷ)`),
  `theorem_7_5_printed_unique_false` (controls are not unique).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section MaximumPrinciple

/-- The real inner product is multiplication. -/
theorem finiteHorizon_inner_real (a b : ℝ) : inner ℝ a b = a * b := by
  simp [mul_comm]

/-- Acemoglu, (7.12), MS p. 268: the Hamiltonian `H(t, x, y, λ) = f(t, x, y) + λ g(t, x, y)`. -/
def finiteHorizon_H (f g : ℝ → ℝ → ℝ → ℝ) (t x y lam : ℝ) : ℝ := f t x y + lam * g t x y

/-- The derivative of the Hamiltonian in `(x, y)` for `C¹` data: `(u, v) ↦ H_x u + H_y v`. -/
theorem finiteHorizon_H_hasFDerivAt {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) (t a b lam : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => f t p.1 p.2 + inner ℝ lam (g t p.1 p.2))
      ((fx t a b + lam * gx t a b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fy t a b + lam * gy t a b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have h := (variational_hasFDerivAt hf t a b).add
    ((variational_hasFDerivAt hg t a b).const_mul lam)
  simp only [finiteHorizon_inner_real]
  convert h using 1
  ext <;> simp

/-- The derivative of the Hamiltonian in `x` at a fixed control, as a continuous linear map. -/
theorem finiteHorizon_H_hasFDerivAt_x {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) (t a b lam : ℝ) :
    HasFDerivAt (fun u : ℝ => f t u b + inner ℝ lam (g t u b))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fx t a b + lam * gx t a b)) a := by
  have h := ((hf.1 t a b).add ((hg.1 t a b).const_mul lam)).hasFDerivAt
  simp only [finiteHorizon_inner_real]
  exact h

/-- The payoff along an admissible pair with continuous control is integrable. -/
theorem finiteHorizon_integrable {f g : ℝ → ℝ → ℝ → ℝ}
    (hfc : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) {Y : ℝ → Set ℝ} {x0 t1 : ℝ}
    (ht1 : 0 ≤ t1) {x y : ℝ → ℝ} (h : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1)) :
    IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1 :=
  (variational_continuousOn_comp hfc (fun t ht => (h.2.1 t ht).continuousWithinAt) hy)
    |>.intervalIntegrable_of_Icc ht1

/-- **Theorem 7.4** (Acemoglu, Mangasarian's Sufficient Conditions, MS p. 269). If `(x̂, ŷ)`
is admissible and, with a `C¹` costate `λ`, satisfies (7.13) `H_y = 0`, (7.14)
`λ̇ = −H_x`, (7.15) (admissibility) and `λ(t₁) = 0`, and `H(t, ·, ·, λ(t))` is jointly
concave on `ℝ × Y(t)`, then `(x̂, ŷ)` maximizes (7.1) among all admissible pairs (any controls
with integrable payoff). Interiority of `ŷ` is not needed. -/
theorem theorem_7_4 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_mangasarian (E := ℝ) (F := ℝ) ht1 hadm
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt hf hg t (xh t) (yh t) (lam t))
    (fun t ht v => by simp [h713 t ht]) (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht => (hconc t ht).congr fun p _ => by
      simp only [finiteHorizon_H, finiteHorizon_inner_real]) hxy hfi
  rw [hT, inner_zero_left, sub_zero] at key
  exact key

/-- **Theorem 7.4, uniqueness** (Acemoglu, MS p. 269): if `H(t, ·, ·, λ(t))` is strictly
concave, any admissible pair with a continuous control attaining the maximum coincides with
`(x̂, ŷ)` on `[0, t₁]`. -/
theorem theorem_7_4_unique {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hconc : ∀ t ∈ Icc 0 t1,
      StrictConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t := by
  have hxhc : ContinuousOn xh (Icc 0 t1) := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam (Icc 0 t1) := fun t ht => (hlam t ht).continuousWithinAt
  have hlam'c : ContinuousOn lam' (Icc 0 t1) := by
    refine ContinuousOn.congr (f := fun t => -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
      ?_ h714
    exact ((variational_continuousOn_comp hf.2.2.2.1 hxhc hyc).add
      (hlc.mul (variational_continuousOn_comp hg.2.2.2.1 hxhc hyc))).neg
  refine finiteHorizon_mangasarian_unique (E := ℝ) (F := ℝ) hf.2.2.1 hg.2.2.1 ht1 hadm hyc hlam
    hlam'c (fun t _ => finiteHorizon_H_hasFDerivAt hf hg t (xh t) (yh t) (lam t))
    (fun t ht v => by simp [h713 t ht]) (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht => (hconc t ht).congr fun p _ => by
      simp only [finiteHorizon_H, finiteHorizon_inner_real]) hxy hy ?_
  rw [hT, inner_zero_left, sub_zero]
  exact hge

/-- Acemoglu, Exercise 7.7, MS p. 302: prove Theorem 7.4 (it is `theorem_7_4`). -/
theorem exercise_7_7 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh :=
  theorem_7_4 hf hg ht1 hadm hyc hlam h713 h714 hT hconc hxy hfi

/-- Acemoglu, MS p. 269 (after (7.16)): the necessary condition for an interior maximum in
(7.16) is (7.13): if `ŷ(t)` maximizes `H(t, x̂(t), ·, λ(t))` over `Y(t)` and is interior, then
`H_y = 0`. -/
theorem finiteHorizon_max_implies_7_13 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {Yt : Set ℝ} {t a b lam : ℝ}
    (hint : Yt ∈ 𝓝 b) (hmax : ∀ v ∈ Yt, finiteHorizon_H f g t a v lam ≤
      finiteHorizon_H f g t a b lam) :
    fy t a b + lam * gy t a b = 0 := by
  have hd : HasDerivAt (fun v => finiteHorizon_H f g t a v lam) (fy t a b + lam * gy t a b) b :=
    (hf.2.1 t a b).add ((hg.2.1 t a b).const_mul lam)
  exact (show IsLocalMax (fun v => finiteHorizon_H f g t a v lam) b from
    Filter.mem_of_superset hint fun v hv => hmax v hv).hasDerivAt_eq_zero hd

/-- **Theorem 7.5** (Acemoglu, Arrow's Sufficient Conditions, MS p. 270), corrected. Let `M` be
the maximized Hamiltonian (7.16) (`M(t, x)` the least upper bound of `H(t, x, y, λ(t))` over
`y ∈ Y(t)`), concave in `x`. If `(x̂, ŷ)` is admissible, `ŷ(t)` attains the maximum at `x̂(t)`
(`M(t, x̂, λ) = H(t, x̂, ŷ, λ)`; the book derives this from (7.13), which is false:
`theorem_7_5_printed_false_max`), (7.14) holds and `λ(t₁) = 0`, then `(x̂, ŷ)` maximizes (7.1)
among all admissible pairs with integrable payoff. -/
theorem theorem_7_5 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} {M : ℝ → ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_arrow (E := ℝ) (F := ℝ) ht1 hadm
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht u v hv => by
      have := (hM t ht u).1 (mem_image_of_mem _ hv)
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this)
    (fun t ht => by rw [finiteHorizon_inner_real]; simpa only [finiteHorizon_H] using hmax t ht)
    hMconc hxy hfi
  rw [hT, inner_zero_left, sub_zero] at key
  exact key

/-- **Theorem 7.5, uniqueness** (corrected): if `M(t, ·)` is strictly concave, every admissible
pair with a continuous control attaining the maximum has the same state path `x = x̂`. The
control need not be unique (`theorem_7_5_printed_false`). -/
theorem theorem_7_5_unique {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1)
    {xh yh lam lam' : ℝ → ℝ} {M : ℝ → ℝ → ℝ} (hadm : finiteHorizon_Admissible g Y x0 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hT : lam t1 = 0)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t := by
  have hxhc : ContinuousOn xh (Icc 0 t1) := fun t ht => (hadm.2.1 t ht).continuousWithinAt
  have hlc : ContinuousOn lam (Icc 0 t1) := fun t ht => (hlam t ht).continuousWithinAt
  have hlam'c : ContinuousOn lam' (Icc 0 t1) := by
    refine ContinuousOn.congr (f := fun t => -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
      ?_ h714
    exact ((variational_continuousOn_comp hf.2.2.2.1 hxhc hyc).add
      (hlc.mul (variational_continuousOn_comp hg.2.2.2.1 hxhc hyc))).neg
  refine finiteHorizon_arrow_unique (E := ℝ) (F := ℝ) hf.2.2.1 hg.2.2.1 ht1 hadm hyc hlam hlam'c
    (fun t _ => finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht u v hv => by
      have := (hM t ht u).1 (mem_image_of_mem _ hv)
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this)
    (fun t ht => by rw [finiteHorizon_inner_real]; simpa only [finiteHorizon_H] using hmax t ht)
    hMconc hxy hy ?_
  rw [hT, inner_zero_left, sub_zero]
  exact hge

/-- Theorem 7.5 as printed (MS p. 270): (7.13)–(7.15), `λ(t₁) = 0` and concavity of the
maximized Hamiltonian `M` in `x` imply that `(x̂, ŷ)` is a global maximum. -/
def theorem_7_5_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh lam lam' : ℝ → ℝ)
    (M : ℝ → ℝ → ℝ), variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    (∀ t, Convex ℝ (Y t)) → finiteHorizon_Admissible g Y x0 t1 xh yh →
    ContinuousOn yh (Icc 0 t1) → (∀ t ∈ Icc 0 t1, yh t ∈ interior (Y t)) →
    (∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t) →
    (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) →
    (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) →
    lam t1 = 0 →
    (∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u)) →
    (∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t)) →
    ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh

/-- `f(t, x, y) = y²` is `C¹`. -/
theorem finiteHorizon_C1_sq : variational_C1 (fun _ _ y => y ^ 2) (fun _ _ _ => 0)
    (fun _ _ y => 2 * y) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => by simpa using hasDerivAt_pow 2 y,
    by fun_prop, by fun_prop, by fun_prop⟩

/-- The zero function is `C¹`. -/
theorem finiteHorizon_C1_zero : variational_C1 (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _,
    by fun_prop, by fun_prop, by fun_prop⟩

/-- A constant state and any control are admissible when `g = 0`. -/
theorem finiteHorizon_admissible_zero {Y : ℝ → Set ℝ} {c t1 : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t ∈ Icc 0 t1, y t ∈ Y t) :
    finiteHorizon_Admissible (fun _ _ _ => (0 : ℝ)) Y c t1 (fun _ => c) y :=
  ⟨rfl, fun _ _ => hasDerivWithinAt_const _ _ _, hy⟩

/-- **Theorem 7.5 as printed is false** (missing maximum condition): `f = y²`, `g = 0`,
`Y(t) = [−1, 1]`, `t₁ = 1`, `x₀ = 0`. The interior control `ŷ = 0` with `λ = 0` satisfies
(7.13)–(7.15) and `λ(1) = 0`, and the maximized Hamiltonian `M = 1` is concave, but `y = 1`
gives `W = 1 > 0`. The condition `H_y = 0` only makes `ŷ` a critical point of `H`, here its
minimum. -/
theorem theorem_7_5_printed_false : ¬ theorem_7_5_printed := by
  intro h
  have := h (fun _ _ y => y ^ 2) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ y => 2 * y)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => Icc (-1) 1) 0 1 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ => 1) finiteHorizon_C1_sq finiteHorizon_C1_zero one_pos
    (fun _ => convex_Icc _ _)
    (finiteHorizon_admissible_zero fun _ _ => ⟨by norm_num, by norm_num⟩) continuousOn_const
    (fun _ _ => by rw [interior_Icc]; norm_num) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun _ _ => by ring) (fun _ _ => by ring) rfl
    (fun _ _ u => by
      refine ⟨?_, fun b hb => hb ⟨1, ⟨by norm_num, le_rfl⟩, by simp [finiteHorizon_H]⟩⟩
      rintro _ ⟨v, hv, rfl⟩
      simp only [finiteHorizon_H, mul_zero, add_zero]
      nlinarith [hv.1, hv.2])
    (fun _ _ => concaveOn_const _ convex_univ) (fun _ => 0) (fun _ => 1)
    (finiteHorizon_admissible_zero fun _ _ => ⟨by norm_num, le_rfl⟩) continuousOn_const
  norm_num [finiteHorizon_W] at this

/-- The uniqueness clause of Theorem 7.5 as printed (MS p. 270): if moreover `M` is strictly
concave in `x`, the pair `(x̂, ŷ)` is the unique maximum. -/
def theorem_7_5_printed_unique : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh lam lam' : ℝ → ℝ)
    (M : ℝ → ℝ → ℝ), variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    (∀ t, Convex ℝ (Y t)) → finiteHorizon_Admissible g Y x0 t1 xh yh →
    ContinuousOn yh (Icc 0 t1) → (∀ t ∈ Icc 0 t1, yh t ∈ interior (Y t)) →
    (∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t) →
    (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) →
    (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) →
    lam t1 = 0 →
    (∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u)) →
    (∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t)) →
    ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y →
      ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t

/-- **The uniqueness clause of Theorem 7.5 is false** (only the state path is unique,
`theorem_7_5_unique`): `f = −x²`, `g = 0`, `Y = ℝ`, `x₀ = 0`. Then `M(t, x) = −x²` is strictly
concave and `ŷ = 0` satisfies all the conditions (including the maximum condition), but every
control is optimal, e.g. `y = 1`. -/
theorem theorem_7_5_printed_unique_false : ¬ theorem_7_5_printed_unique := by
  intro h
  have hC1 : variational_C1 (fun _ x _ => -x ^ 2) (fun _ x _ => -(2 * x)) (fun _ _ _ => 0) :=
    ⟨fun _ x _ => by
        have h := (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
        convert h using 1
        · funext y; ring
        · simp,
      fun _ _ _ => hasDerivAt_const _ _,
      by fun_prop, by fun_prop, by fun_prop⟩
  have hsc : StrictConcaveOn ℝ univ (fun u : ℝ => -u ^ 2) :=
    (Even.strictConvexOn_pow even_two two_ne_zero).neg
  have := h (fun _ x _ => -x ^ 2) (fun _ _ _ => 0) (fun _ x _ => -(2 * x)) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => univ) 0 1 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ u => -u ^ 2) hC1 finiteHorizon_C1_zero one_pos
    (fun _ => convex_univ) (finiteHorizon_admissible_zero fun _ _ => mem_univ _)
    continuousOn_const (fun _ _ => by simp) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun _ _ => by ring) (fun _ _ => by ring) rfl
    (fun t _ u => by
      have : (fun v => finiteHorizon_H (fun _ x _ => -x ^ 2) (fun _ _ _ => 0) t u v 0) '' univ =
          {-u ^ 2} := by
        ext z; simp [finiteHorizon_H]
      rw [this]
      exact isLUB_singleton)
    (fun _ _ => hsc) (fun _ => 0) (fun _ => 1)
    (finiteHorizon_admissible_zero fun _ _ => mem_univ _) continuousOn_const
    (by simp [finiteHorizon_W]) 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-- **Theorem 7.3** (Acemoglu, Maximum Principle, MS p. 268), proved when the Hamiltonian is
concave in the control: under the hypotheses of Theorem 7.1 there is a `C¹` costate with
(7.13) `H_y = 0`, (7.14) `λ̇ = −H_x`, (7.15) (admissibility, a hypothesis) and `λ(t₁) = 0`; if
moreover `H(t, x̂(t), ·, λ)` is concave on `Y(t)` (e.g. `f` concave and `g` affine in `y`), the
maximum condition `H(t, x̂, ŷ, λ) ≥ H(t, x̂, y, λ)` holds for all `y ∈ Y(t)`. The book cites
Theorem 7.2, but `λ(t₁) = 0` comes from the free-endpoint Theorem 7.1; for non-concave `H` the
maximum condition needs needle variations (`theorem_7_3_statement`, deferred) and must be
restricted (`theorem_7_3_printed_false`). -/
theorem theorem_7_3 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh)
    (hconcY : ∀ t ∈ Icc 0 t1, ∀ lam,
      ConcaveOn ℝ (Y t) (fun v => finiteHorizon_H f g t (xh t) v lam)) :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧
      ∀ t ∈ Icc 0 t1, ∀ v ∈ Y t,
        finiteHorizon_H f g t (xh t) v (lam t) ≤ finiteHorizon_H f g t (xh t) (yh t) (lam t) := by
  obtain ⟨lam, lam', hc, hd, h713, h714, hT⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  refine ⟨lam, lam', hc, hd, h713, h714, hT, fun t ht v hv => ?_⟩
  have hD : HasDerivAt (fun v => finiteHorizon_H f g t (xh t) v (lam t))
      (fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t)) (yh t) :=
    (hf.2.1 t (xh t) (yh t)).add ((hg.2.1 t (xh t) (yh t)).const_mul (lam t))
  have := DPExtensions.EulerTransversality.concave_tangent (hconcY t ht (lam t))
    (had.2.2 t ht) hv hD
  rw [h713 t ht, zero_mul, add_zero] at this
  exact this

/-- Theorem 7.3 as printed (MS p. 268), with the uniform interiority that Theorem 7.1 needs:
an optimal interior continuous control admits a `C¹` costate with (7.13), (7.14), `λ(t₁) = 0`
and the maximum condition at every `t ∈ [0, t₁]` and every `y ∈ Y(t)`. -/
def theorem_7_3_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 → (∀ t, Convex ℝ (Y t)) →
    finiteHorizon_Admissible g Y x0 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧
      ∀ t ∈ Icc 0 t1, ∀ v ∈ Y t,
        finiteHorizon_H f g t (xh t) v (lam t) ≤ finiteHorizon_H f g t (xh t) (yh t) (lam t)

/-- The control set of `theorem_7_3_printed_false`: all of `ℝ` at `t = 1/2`, `(−1/2, 1/2)`
otherwise. -/
def finiteHorizon_jumpY (t : ℝ) : Set ℝ := if t = 1 / 2 then univ else Metric.ball 0 (1 / 2)

/-- A continuous control with values in `finiteHorizon_jumpY` on `[0, 1]` stays in
`[−1/2, 1/2]`. -/
theorem finiteHorizon_jumpY_bound {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 1))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ finiteHorizon_jumpY t) :
    ∀ t ∈ Icc (0 : ℝ) 1, |y t| ≤ 1 / 2 := by
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 → |y t| < 1 / 2 := fun t ht hne => by
    have := hY t ht
    simp only [finiteHorizon_jumpY, hne, ite_false, Metric.mem_ball, Real.dist_eq,
      sub_zero] at this
    exact this
  intro t ht
  by_cases hne : t = 1 / 2
  · subst hne
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 / 2 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
    have hc := ((hy (1 / 2) ht).mono_of_mem_nhdsWithin hmem).tendsto.abs
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact (hoff s ⟨hs.1.le, by linarith [hs.2]⟩ hs.2.ne).le
  · exact (hoff t ht hne).le

/-- **Theorem 7.3 as printed is false**: the maximum condition cannot hold at every `t` when
`Y(t)` jumps. With `f = y⁴ − y²`, `g = 0`, `x₀ = 0`, `t₁ = 1` and `Y(t) = (−1/2, 1/2)` except
`Y(1/2) = ℝ` (convex, and `ball 0 (1/2) ⊆ Y(t)` for all `t`), `ŷ = 0` is optimal among
continuous controls (they stay in `[−1/2, 1/2]`, where `f ≤ 0`), but at `t = 1/2` the
Hamiltonian is larger at `y = 2` (`H = 12 > 0`) whatever `λ` is. -/
theorem theorem_7_3_printed_false : ¬ theorem_7_3_printed := by
  intro h
  have hC1 : variational_C1 (fun _ _ y => y ^ 4 - y ^ 2) (fun _ _ _ => 0)
      (fun _ _ y => 4 * y ^ 3 - 2 * y) := by
    refine ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => ?_, by fun_prop, by fun_prop,
      by fun_prop⟩
    have := (hasDerivAt_pow 4 y).sub (hasDerivAt_pow 2 y)
    convert this using 1
    simp
  have hopt : ∀ x y, finiteHorizon_Admissible (fun _ _ _ => (0 : ℝ)) finiteHorizon_jumpY 0 1 x y →
      ContinuousOn y (Icc 0 1) → finiteHorizon_W (fun _ _ y => y ^ 4 - y ^ 2) 1 x y ≤
        finiteHorizon_W (fun _ _ y => y ^ 4 - y ^ 2) 1 (fun _ => 0) (fun _ => 0) := by
    intro x y hxy hy
    have hb := finiteHorizon_jumpY_bound hy hxy.2.2
    have hint : IntervalIntegrable (fun t => y t ^ 4 - y t ^ 2) volume 0 1 :=
      ((hy.pow 4).sub (hy.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have := intervalIntegral.integral_mono_on zero_le_one hint
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
        have h1 := hb t ht
        have h2 : y t ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg (y t), sq_abs (y t)]
        nlinarith [sq_nonneg (y t)]
    simpa [finiteHorizon_W] using this
  obtain ⟨lam, -, -, -, -, -, -, hmax⟩ := h (fun _ _ y => y ^ 4 - y ^ 2) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ y => 4 * y ^ 3 - 2 * y) (fun _ _ _ => 0) (fun _ _ _ => 0)
    finiteHorizon_jumpY 0 1 (fun _ => 0) (fun _ => 0) hC1 finiteHorizon_C1_zero one_pos
    (fun t => by unfold finiteHorizon_jumpY; split_ifs; exacts [convex_univ, convex_ball _ _])
    (finiteHorizon_admissible_zero fun t _ => by
      unfold finiteHorizon_jumpY; split_ifs <;> simp)
    continuousOn_const ⟨1 / 2, by norm_num, fun t _ => by
      unfold finiteHorizon_jumpY; split_ifs <;> simp⟩ hopt
  have := hmax (1 / 2) ⟨by norm_num, by norm_num⟩ 2 (by simp [finiteHorizon_jumpY])
  norm_num [finiteHorizon_H] at this

/-- Theorem 7.3, corrected statement (deferred, programme decision 6): for a constant convex
control set `Y` and an optimal, uniformly interior, continuous control, the costate of
Theorem 7.1 also satisfies the maximum condition. The general proof needs needle (or spike)
variations; it is proved here when the Hamiltonian is concave in the control
(`theorem_7_3`). -/
def theorem_7_3_statement : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Yc : Set ℝ) (x0 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 → Convex ℝ Yc →
    finiteHorizon_Admissible g (fun _ => Yc) x0 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Yc) →
    (∀ x y, finiteHorizon_Admissible g (fun _ => Yc) x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧
      ∀ t ∈ Icc 0 t1, ∀ v ∈ Yc,
        finiteHorizon_H f g t (xh t) v (lam t) ≤ finiteHorizon_H f g t (xh t) (yh t) (lam t)

end MaximumPrinciple

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Fixed terminal state: Theorem 7.2, the Euler–Lagrange equation (Acemoglu, §7.1)

Acemoglu, *Introduction to Modern Economic Growth*, §7.1 (MS pp. 264–265), Exercises 7.3–7.5,
7.8.

* Theorem 7.2 (fixed endpoint): printed `theorem_7_2_printed` is false
  (`theorem_7_2_printed_false`: `f = y`, `ẋ = y²`, `x(0) = x(1) = 0`, only `y = 0` is
  feasible, `theorem_7_2_only_zero`). Corrected conclusion with the multiplier `λ₀ ∈ {0, 1}`:
  `theorem_7_2_conclusion`; the general statement `theorem_7_2_statement` is deferred
  (decision 6) and proved in the abnormal counterexample (`theorem_7_2_abnormal`) and in the
  normal calculus-of-variations case `g = y` (`theorem_7_2_euler_lagrange`).
* Exercise 7.5: `exercise_7_5` (no nontrivial feasible variations in the counterexample).
* Exercise 7.3 (Euler–Lagrange): `eulerLagrange_first_variation`, the du Bois-Reymond form
  `eulerLagrange_integrated`, and `exercise_7_3`.
* Mangasarian with fixed endpoint `theorem_7_4_fixed`; Exercise 7.8 (Arrow with fixed endpoint,
  maximum condition assumed): `exercise_7_8`.
* Exercise 7.4 (shortest path): `shortestPath_C1`, `shortestPath_tangent`,
  `shortestPath_injective`, sufficiency `exercise_7_4_line_optimal`, necessity `exercise_7_4`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section FixedEndpoint

/-- Theorem 7.2 as printed (MS p. 265): for the fixed-endpoint problem (7.11), an optimal
uniformly interior continuous control admits a `C¹` costate with (7.9) and (7.10). -/
def theorem_7_2_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 x1 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))

/-- The conclusion of Theorem 7.2 corrected (Pontryagin's form, cf. footnote 3, MS p. 268):
there are `λ₀ ∈ {0, 1}` and a `C¹` costate `λ`, not both zero, with `λ₀ f_y + λ g_y = 0` and
`λ̇ = −(λ₀ f_x + λ g_x)` on `[0, t₁]`. The problem is *normal* when `λ₀ = 1` can be taken. -/
def theorem_7_2_conclusion (fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (t1 : ℝ) (xh yh : ℝ → ℝ) :
    Prop :=
  ∃ (lam0 : ℝ) (lam lam' : ℝ → ℝ), (lam0 = 0 ∨ lam0 = 1) ∧
    (lam0 = 1 ∨ ∃ t ∈ Icc 0 t1, lam t ≠ 0) ∧ Continuous lam' ∧
    (∀ t, HasDerivAt lam (lam' t) t) ∧
    (∀ t ∈ Icc 0 t1, lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
    (∀ t ∈ Icc 0 t1, lam' t = -(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))

/-- Theorem 7.2 corrected (deferred, programme decision 6): every optimal uniformly interior
continuous control of the fixed-endpoint problem satisfies `theorem_7_2_conclusion`. Proved
here in the abnormal counterexample (`theorem_7_2_abnormal`) and in the normal
calculus-of-variations case `g = y` (`theorem_7_2_euler_lagrange`). -/
def theorem_7_2_statement : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 x1 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    theorem_7_2_conclusion fx fy gx gy t1 xh yh

/-- In the problem `ẋ = y²`, `x(0) = x(1) = 0`, every admissible pair with a continuous control
has `y = 0` on `[0, 1]`: `∫ y² = x(1) − x(0) = 0`. -/
theorem theorem_7_2_only_zero {x y : ℝ → ℝ}
    (h : finiteHorizon_AdmissibleFixed (fun _ _ y => y ^ 2) (fun _ => univ) 0 0 1 x y)
    (hy : ContinuousOn y (Icc 0 1)) : ∀ t ∈ Icc (0 : ℝ) 1, y t = 0 := by
  obtain ⟨⟨hx0, hxd, -⟩, hx1⟩ := h
  have hxc : ContinuousOn x (Icc 0 1) := fun t ht => (hxd t ht).continuousWithinAt
  have hI : ∫ t in (0 : ℝ)..1, y t * y t = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hxc
      (fun t ht => ((hxd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
      ((hy.pow 2).intervalIntegrable_of_Icc zero_le_one)
    rw [hx0, hx1, sub_zero] at this
    simpa [sq] using this
  exact variational_eq_zero_of_integral_sq one_pos hy hI

/-- **Theorem 7.2 as printed is false** (missing normality, MS p. 265; Exercise 7.5's "what if
there are no feasible variations"): `f = y`, `ẋ = y²`, `x(0) = x(1) = 0`, `Y = ℝ`. The only
admissible continuous control is `ŷ = 0` (`theorem_7_2_only_zero`), so it is optimal and
interior, but `f_y + λ g_y = 1 + 2λ·0 = 1 ≠ 0` for every `λ`. -/
theorem theorem_7_2_printed_false : ¬ theorem_7_2_printed := by
  intro h
  have hf : variational_C1 (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 1) :=
    ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
      by fun_prop⟩
  obtain ⟨lam, -, -, -, h79, -⟩ := h (fun _ _ y => y) (fun _ _ y => y ^ 2) (fun _ _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ y => 2 * y) (fun _ => univ) 0 0 1 (fun _ => 0)
    (fun _ => 0) hf finiteHorizon_C1_sq one_pos
    ⟨⟨rfl, fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ),
      fun _ _ => mem_univ _⟩, rfl⟩
    continuousOn_const ⟨1, one_pos, fun _ _ => subset_univ _⟩
    (fun x y hxy hy => by
      have h0 := theorem_7_2_only_zero hxy hy
      have : finiteHorizon_W (fun _ _ y => y) 1 x y = 0 := by
        unfold finiteHorizon_W
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht; exact h0 t ht]
        simp
      rw [this]
      simp [finiteHorizon_W])
  have := h79 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-- The corrected conclusion holds in the counterexample with the **abnormal** multiplier
`λ₀ = 0`, `λ = 1` (Exercise 7.5, the case with no feasible variations). -/
theorem theorem_7_2_abnormal :
    theorem_7_2_conclusion (fun _ _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 0)
      (fun _ _ y => 2 * y) 1 (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun _ => 1, fun _ => 0, Or.inl rfl, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, one_ne_zero⟩,
    continuous_const, fun _ => hasDerivAt_const _ _, fun _ _ => by ring, fun _ _ => by ring⟩

/-- Acemoglu, Exercise 7.5, MS p. 302: in the counterexample there are no nontrivial feasible
variations: every admissible continuous control equals `ŷ = 0` on `[0, 1]`, so no `y(t, ε)`
with `∂y/∂ε ≠ 0` keeps `x(1, ε) = 0` (and the conclusion holds only with `λ₀ = 0`,
`theorem_7_2_abnormal`). -/
theorem exercise_7_5 {η : ℝ → ℝ} (hη : ∃ t ∈ Icc (0 : ℝ) 1, η t ≠ 0)
    (hηc : ContinuousOn η (Icc 0 1)) {ε : ℝ} (hε : ε ≠ 0) (x : ℝ → ℝ) :
    ¬ finiteHorizon_AdmissibleFixed (fun _ _ y => y ^ 2) (fun _ => univ) 0 0 1 x
      (fun t => 0 + ε * η t) := by
  intro h
  obtain ⟨t, ht, hne⟩ := hη
  have := theorem_7_2_only_zero h (continuousOn_const.add (continuousOn_const.mul hηc)) t ht
  simp only [zero_add, mul_eq_zero] at this
  tauto

/-- First variation for the calculus-of-variations problem (`ẋ = y`, fixed endpoints): for an
optimal `C¹` path `x̂` (with `ŷ = x̂'` continuous) and every `C¹` `ξ` with `ξ(0) = ξ(t₁) = 0`,
`∫_0^{t₁} (F_x ξ + F_ẋ ξ̇) dt = 0`. -/
theorem eulerLagrange_first_variation {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh)
    {ξ ξ' : ℝ → ℝ} (hξ : ∀ t, HasDerivAt ξ (ξ' t) t) (hξ'c : Continuous ξ') (hξ0 : ξ 0 = 0)
    (hξ1 : ξ t1 = 0) :
    ∫ t in (0 : ℝ)..t1, (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) = 0 := by
  obtain ⟨⟨hx0, hxd, -⟩, hx1⟩ := had
  set S := Icc (0 : ℝ) t1
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hξc.continuousOn (s := S)
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ'c.continuousOn (s := S)
  set B := max B1 0 + max B2 0
  have hB : 0 ≤ B := by positivity
  have hb1 : ∀ t ∈ S, |ξ t| ≤ B := fun t ht =>
    (hB1 t ht).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
  have hb2 : ∀ t ∈ S, |ξ' t| ≤ B := fun t ht =>
    (hB2 t ht).trans ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _)))
  set W : ℝ → ℝ := fun ε => ∫ t in (0 : ℝ)..t1, F t (xh t + ε * ξ t) (yh t + ε * ξ' t)
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  refine variational_derivative_zero (W := W) (K := 2 * B * t1) ⟨1, one_pos, fun ε _ => ?_⟩
    fun ω hω => ?_
  · have h0 : W 0 = finiteHorizon_W F t1 xh yh := by simp [W, finiteHorizon_W]
    rw [h0]
    refine hopt _ _ ⟨⟨by simp [hx0, hξ0], fun t ht => ?_, fun _ _ => mem_univ _⟩, ?_⟩
      (hyc.add (continuousOn_const.mul hξ'c.continuousOn))
    · exact (hxd t ht).add ((hξ t).hasDerivWithinAt.const_mul ε)
    · simp [hx1, hξ1]
  · obtain ⟨δ, hδ, hlin⟩ := variational_linearise hF isCompact_Icc hxc hyc hω
    refine ⟨δ / (B + 1), by positivity, fun ε hε => ?_⟩
    have hεB : |ε| * B ≤ δ := by
      rw [le_div_iff₀ (by positivity)] at hε
      nlinarith [abs_nonneg ε]
    have h1i : IntervalIntegrable (fun t => F t (xh t + ε * ξ t) (yh t + ε * ξ' t)) volume 0 t1 :=
      hI (variational_continuousOn_comp hF.2.2.1 (hxc.add (continuousOn_const.mul hξc.continuousOn))
        (hyc.add (continuousOn_const.mul hξ'c.continuousOn)))
    have h0i : IntervalIntegrable (fun t => F t (xh t) (yh t)) volume 0 t1 :=
      hI (variational_continuousOn_comp hF.2.2.1 hxc hyc)
    have hLi : IntervalIntegrable
        (fun t => Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) volume 0 t1 :=
      hI (((variational_continuousOn_comp hF.2.2.2.1 hxc hyc).mul hξc.continuousOn).add
        ((variational_continuousOn_comp hF.2.2.2.2 hxc hyc).mul hξ'c.continuousOn))
    have hsplit : W ε - W 0 - ε * ∫ t in (0 : ℝ)..t1,
        (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) =
        ∫ t in (0 : ℝ)..t1, (F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
          ε * (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t)) := by
      simp only [W, zero_mul, add_zero]
      rw [intervalIntegral.integral_sub (h1i.sub h0i) (hLi.const_mul ε),
        intervalIntegral.integral_sub h1i h0i, intervalIntegral.integral_const_mul]
    rw [hsplit]
    have hbound : ∀ t ∈ uIoc 0 t1, ‖F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
        ε * (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t)‖ ≤ ω * (2 * B * |ε|) := by
      intro t ht
      rw [uIoc_of_le ht1.le] at ht
      have htS : t ∈ S := Ioc_subset_Icc_self ht
      have ha : |xh t + ε * ξ t - xh t| ≤ |ε| * B := by
        rw [add_sub_cancel_left, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb1 t htS) (abs_nonneg ε)
      have hb : |yh t + ε * ξ' t - yh t| ≤ |ε| * B := by
        rw [add_sub_cancel_left, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb2 t htS) (abs_nonneg ε)
      have := hlin t htS _ _ (ha.trans hεB) (hb.trans hεB)
      rw [Real.norm_eq_abs]
      have heq : F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
          ε * (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * ξ' t) =
          F t (xh t + ε * ξ t) (yh t + ε * ξ' t) - F t (xh t) (yh t) -
            Fx t (xh t) (yh t) * (xh t + ε * ξ t - xh t) -
            Fy t (xh t) (yh t) * (yh t + ε * ξ' t - yh t) := by ring
      rw [heq]
      refine this.trans ?_
      nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht1] at this
    refine this.trans (le_of_eq ?_)
    ring

/-- **Du Bois-Reymond form of the Euler–Lagrange equation.** For an optimal `C¹` path of the
fixed-endpoint calculus-of-variations problem, `F_ẋ(t, x̂, x̂') = c + ∫_0^t F_x(s, x̂, x̂') ds` on
`[0, t₁]` for a constant `c`. -/
theorem eulerLagrange_integrated {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh) :
    ∃ (c : ℝ) (a : ℝ → ℝ), Continuous a ∧ (∀ t ∈ Icc 0 t1, a t = Fx t (xh t) (yh t)) ∧
      ∀ t ∈ Icc 0 t1, Fy t (xh t) (yh t) = c + ∫ s in (0 : ℝ)..t, a s := by
  have hxc : ContinuousOn xh (Icc 0 t1) := fun t ht => (had.1.2.1 t ht).continuousWithinAt
  set p : ℝ → ℝ := fun t => (projIcc 0 t1 ht1.le t : ℝ)
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpS : ∀ t, p t ∈ Icc 0 t1 := fun t => (projIcc 0 t1 ht1.le t).2
  have hpeq : ∀ t ∈ Icc 0 t1, p t = t := fun t ht => by simp [p, projIcc_of_mem ht1.le ht]
  have hextG : ∀ {G : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) →
      Continuous (fun t => G (p t) (xh (p t)) (yh (p t))) := fun hG =>
    hG.comp (hpc.prodMk ((hxc.comp_continuous hpc hpS).prodMk (hyc.comp_continuous hpc hpS)))
  set a : ℝ → ℝ := fun t => Fx (p t) (xh (p t)) (yh (p t))
  set b : ℝ → ℝ := fun t => Fy (p t) (xh (p t)) (yh (p t))
  have ha : Continuous a := hextG hF.2.2.2.1
  have hb : Continuous b := hextG hF.2.2.2.2
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s
  have hA : ∀ t, HasDerivAt A (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter volume _) ha.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  set B : ℝ → ℝ := fun t => b t - A t
  have hBc : Continuous B := hb.sub hAc
  set c : ℝ := (∫ t in (0 : ℝ)..t1, B t) / t1
  set ξ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (B s - c)
  have hξ : ∀ t, HasDerivAt ξ (B t - c) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hBc.sub continuous_const).intervalIntegrable _ _)
      ((hBc.sub continuous_const).stronglyMeasurableAtFilter volume _)
      (hBc.sub continuous_const).continuousAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  have hξ0 : ξ 0 = 0 := by simp [ξ]
  have hξ1 : ξ t1 = 0 := by
    simp only [ξ]
    rw [intervalIntegral.integral_sub (hBc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp only [c]
    field_simp
    ring
  have hfv := eulerLagrange_first_variation hF ht1 had hyc hopt hξ (hBc.sub continuous_const)
    hξ0 hξ1
  -- integration by parts: `∫ a ξ = −∫ A ξ'`
  have hibp : ∫ t in (0 : ℝ)..t1, (a t * ξ t + A t * (B t - c)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hA t).mul (hξ t))
      (((ha.mul hξc).add (hAc.mul (hBc.sub continuous_const))).intervalIntegrable _ _)]
    simp [hξ0, hξ1]
  have hsq : ∫ t in (0 : ℝ)..t1, (B t - c) * (B t - c) = 0 := by
    have hc0 : ∫ t in (0 : ℝ)..t1, c * (B t - c) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have : ∫ t in (0 : ℝ)..t1, (B t - c) = ξ t1 := rfl
      rw [this, hξ1, mul_zero]
    have hcongr : ∫ t in (0 : ℝ)..t1, (B t - c) * (B t - c) =
        (∫ t in (0 : ℝ)..t1, (Fx t (xh t) (yh t) * ξ t + Fy t (xh t) (yh t) * (B t - c))) -
          (∫ t in (0 : ℝ)..t1, (a t * ξ t + A t * (B t - c))) -
          ∫ t in (0 : ℝ)..t1, c * (B t - c) := by
      have hi1 : IntervalIntegrable (fun t => Fx t (xh t) (yh t) * ξ t +
          Fy t (xh t) (yh t) * (B t - c)) volume 0 t1 := by
        refine (ContinuousOn.intervalIntegrable_of_Icc ht1.le ?_)
        exact ((variational_continuousOn_comp hF.2.2.2.1 hxc hyc).mul hξc.continuousOn).add
          ((variational_continuousOn_comp hF.2.2.2.2 hxc hyc).mul
            (hBc.sub continuous_const).continuousOn)
      have hi2 : IntervalIntegrable (fun t => a t * ξ t + A t * (B t - c)) volume 0 t1 :=
        ((ha.mul hξc).add (hAc.mul (hBc.sub continuous_const))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun t => c * (B t - c)) volume 0 t1 :=
        (continuous_const.mul (hBc.sub continuous_const)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht1.le] at ht
      simp only [a, b, B, hpeq t ht]
      ring
    rw [hcongr, hfv, hibp, hc0]
    ring
  have h0 := variational_eq_zero_of_integral_sq ht1 (hBc.sub continuous_const).continuousOn hsq
  refine ⟨c, a, ha, fun t ht => by simp only [a, hpeq t ht], fun t ht => ?_⟩
  have h1 : b t - A t - c = 0 := h0 t ht
  have hbt : b t = Fy t (xh t) (yh t) := by simp only [b, hpeq t ht]
  have : Fy t (xh t) (yh t) = c + A t := by linarith
  exact this

/-- Acemoglu, **Exercise 7.3**, MS p. 301 (the Euler–Lagrange equation from the fixed-endpoint
problem with `y = ẋ`): if `x̂` is a `C¹` path maximizing `∫_0^{t₁} F(t, x, ẋ) dt` among `C¹`
paths with `x(0) = x₀`, `x(t₁) = x₁`, then `∂F/∂ẋ` is differentiable along `x̂` and
`∂F/∂x − d/dt (∂F/∂ẋ) = 0`. (Printed with `∂²F/∂ẋ∂t` for the total derivative
`d/dt (∂F/∂ẋ)`, and with the constraint "`x(t) = 0`".) -/
theorem exercise_7_3 {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh) :
    ∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun s => Fy s (xh s) (yh s)) (Fx t (xh t) (yh t))
      (Icc 0 t1) t := by
  obtain ⟨c, a, ha, hae, hEL⟩ := eulerLagrange_integrated hF ht1 had hyc hopt
  intro t ht
  have hd : HasDerivAt (fun s => c + ∫ u in (0 : ℝ)..s, a u) (a t) t :=
    (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter volume _) ha.continuousAt).const_add c
  rw [← hae t ht]
  exact hd.hasDerivWithinAt.congr (fun s hs => hEL s hs) (hEL t ht)

/-- **Theorem 7.2, normal case `g = y`** (calculus of variations): the corrected conclusion
holds with `λ₀ = 1` and `λ = −F_ẋ` along the optimum. -/
theorem theorem_7_2_euler_lagrange {F Fx Fy : ℝ → ℝ → ℝ → ℝ} (hF : variational_C1 F Fx Fy)
    {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W F t1 x y ≤ finiteHorizon_W F t1 xh yh) :
    theorem_7_2_conclusion Fx Fy (fun _ _ _ => 0) (fun _ _ _ => 1) t1 xh yh := by
  obtain ⟨c, a, ha, hae, hEL⟩ := eulerLagrange_integrated hF ht1 had hyc hopt
  have hd : ∀ t, HasDerivAt (fun s => -(c + ∫ u in (0 : ℝ)..s, a u)) (-a t) t := fun t =>
    ((intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter volume _) ha.continuousAt).const_add c).neg
  refine ⟨1, fun s => -(c + ∫ u in (0 : ℝ)..s, a u), fun t => -a t, Or.inr rfl, Or.inl rfl,
    ha.neg, hd, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [hEL t ht]; ring
  · simp only [hae t ht]; ring

/-- **Mangasarian, fixed terminal state** (scalar, the fixed-endpoint version of Theorem 7.4
used with Theorem 7.2; MS p. 269): (7.13)–(7.15) and joint concavity of `H` give optimality
among admissible pairs with `x(t₁) = x̂(t₁)`, with no condition on `λ(t₁)`. -/
theorem theorem_7_4_fixed {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 x1 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h713 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : ℝ × ℝ => finiteHorizon_H f g t p.1 p.2 (lam t)))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_mangasarian (E := ℝ) (F := ℝ) ht1 hadm.1
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm.1 hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt hf hg t (xh t) (yh t) (lam t))
    (fun t ht v => by simp [h713 t ht]) (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht => (hconc t ht).congr fun p _ => by
      simp only [finiteHorizon_H, finiteHorizon_inner_real]) hxy.1 hfi
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

/-- Acemoglu, **Exercise 7.8**, MS p. 302: Arrow's theorem for the fixed-endpoint problem
(7.11): instead of `λ(t₁) = 0` the proof uses `x(t₁) = x̂(t₁) = x₁`. As in `theorem_7_5`, the
maximum condition `M(t, x̂, λ) = H(t, x̂, ŷ, λ)` is assumed (it does not follow from (7.13)). -/
theorem exercise_7_8 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 x1 t1 : ℝ} (ht1 : 0 ≤ t1)
    {xh yh lam lam' : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x y : ℝ → ℝ} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hfi : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_arrow (E := ℝ) (F := ℝ) ht1 hadm.1
    (finiteHorizon_integrable hf.2.2.1 ht1 hadm.1 hyc) hlam
    (fun t _ => finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    (fun t ht u => by simp [h714 t ht]; ring)
    (fun t ht u v hv => by
      have := (hM t ht u).1 (mem_image_of_mem _ hv)
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this)
    (fun t ht => by rw [finiteHorizon_inner_real]; simpa only [finiteHorizon_H] using hmax t ht)
    hMconc hxy.1 hfi
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

/-- The tangent-line inequality for `√(1 + y²)` (Cauchy–Schwarz for `(1, m)·(1, y)`):
`√(1 + m²) + m (y − m)/√(1 + m²) ≤ √(1 + y²)`. -/
theorem shortestPath_tangent (m y : ℝ) :
    √(1 + m ^ 2) + m / √(1 + m ^ 2) * (y - m) ≤ √(1 + y ^ 2) := by
  have hs : 0 < √(1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hss : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : 1 + m * y ≤ √(1 + m ^ 2) * √(1 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (m - y)]
  have : √(1 + m ^ 2) + m / √(1 + m ^ 2) * (y - m) = (1 + m * y) / √(1 + m ^ 2) := by
    field_simp
    nlinarith [hss]
  rw [this, div_le_iff₀ hs]
  linarith

/-- `s ↦ s / √(1 + s²)` is injective. -/
theorem shortestPath_injective {a b : ℝ} (h : a / √(1 + a ^ 2) = b / √(1 + b ^ 2)) : a = b := by
  have ha : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  have haa : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hbb : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  have hsq : a ^ 2 = b ^ 2 := by
    have := congrArg (· ^ 2) h
    simp only [mul_pow, haa, hbb] at this
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hab | hab
  · exact hab
  · subst hab
    have : √(1 + (-b) ^ 2) = √(1 + b ^ 2) := by rw [neg_sq]
    rw [this] at h
    nlinarith [mul_pos ha hb]

/-- The arc-length integrand `F(t, x, ẋ) = −√(1 + ẋ²)` of Exercise 7.4 is `C¹`, with
`F_ẋ = −ẋ/√(1 + ẋ²)`. -/
theorem shortestPath_C1 : variational_C1 (fun _ _ y => -√(1 + y ^ 2)) (fun _ _ _ => 0)
    (fun _ _ y => -(y / √(1 + y ^ 2))) := by
  refine ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => ?_, by fun_prop, by fun_prop, ?_⟩
  · have hpos : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h := (((hasDerivAt_pow 2 y).const_add 1).sqrt (by positivity)).neg
    convert h using 1
    field_simp
    ring
  · refine (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_).neg
    exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- Acemoglu, **Exercise 7.4**, MS pp. 301–302, sufficiency: the straight line
`x(t) = x₀ + m t`, `m = (x₁ − x₀)/t₁`, maximizes `−∫_0^{t₁} √(1 + ẋ²) dt` (minimizes arc
length) among all admissible paths with `x(0) = x₀`, `x(t₁) = x₁` (Mangasarian with the
constant costate `λ = m/√(1 + m²)`). -/
theorem exercise_7_4_line_optimal {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {x y : ℝ → ℝ}
    (hxy : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y)
    (hi : IntervalIntegrable (fun t => -√(1 + y t ^ 2)) volume 0 t1) :
    finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 x y ≤
      finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 (fun t => x0 + (x1 - x0) / t1 * t)
        (fun _ => (x1 - x0) / t1) := by
  set m := (x1 - x0) / t1
  have hxh : ∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun t => x0 + m * t) m (Icc 0 t1) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).const_mul m).const_add x0 |>.hasDerivWithinAt
  have hcore := finiteHorizon_sufficiency_core (E := ℝ) (lam := fun _ => m / √(1 + m ^ 2))
    (lam' := fun _ => 0) (fc := fun t => -√(1 + y t ^ 2)) (fh := fun _ => -√(1 + m ^ 2))
    ht1.le (fun t _ => hasDerivWithinAt_const _ _ _) hxy.1.2.1 hxh
    (by rw [hxy.1.1]; simp) hi intervalIntegrable_const (fun t _ => by
      simp only [finiteHorizon_inner_real, zero_mul, sub_zero]
      have := shortestPath_tangent m (y t)
      linarith)
  have hend : x t1 - (x0 + m * t1) = 0 := by
    rw [hxy.2]; simp only [m]; field_simp; ring
  rw [hend, inner_zero_right, sub_zero] at hcore
  simpa [finiteHorizon_W] using hcore

/-- Acemoglu, **Exercise 7.4**, necessity: a `C¹` path minimizing arc length between
`(0, x₀)` and `(t₁, x₁)` satisfies the Euler–Lagrange equation
`d/dt [ẋ (1 + ẋ²)^{−1/2}] = 0` (printed as `d/dt [ẋ (1 + ẋ²)] = 0`), hence has constant slope
(`ẍ = 0`): it is the straight line. -/
theorem exercise_7_4 {x0 x1 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 xh yh)
    (hyc : ContinuousOn yh (Icc 0 t1))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) x0 x1 t1 x y →
      ContinuousOn y (Icc 0 t1) → finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 x y ≤
        finiteHorizon_W (fun _ _ y => -√(1 + y ^ 2)) t1 xh yh) :
    (∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun s => yh s / √(1 + yh s ^ 2)) 0 (Icc 0 t1) t) ∧
    ∀ t ∈ Icc 0 t1, yh t = (x1 - x0) / t1 ∧ xh t = x0 + (x1 - x0) / t1 * t := by
  have hEL := exercise_7_3 shortestPath_C1 ht1 had hyc hopt
  have hEL' : ∀ t ∈ Icc 0 t1,
      HasDerivWithinAt (fun s => yh s / √(1 + yh s ^ 2)) 0 (Icc 0 t1) t := fun t ht => by
    have h := (hEL t ht).neg
    rw [neg_zero] at h
    exact h.congr (fun s _ => by simp) (by simp)
  refine ⟨hEL', ?_⟩
  set φ := fun s => yh s / √(1 + yh s ^ 2)
  have hφc : ContinuousOn φ (Icc 0 t1) := fun t ht => (hEL' t ht).continuousWithinAt
  have hright : ∀ {u : ℝ → ℝ} {u' : ℝ → ℝ},
      (∀ t ∈ Icc 0 t1, HasDerivWithinAt u (u' t) (Icc 0 t1) t) →
      ∀ t ∈ Ico 0 t1, HasDerivWithinAt u (u' t) (Ici t) t := fun hu t ht =>
    (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hconst := constant_of_has_deriv_right_zero hφc (hright (u' := fun _ => 0) hEL')
  have hy : ∀ t ∈ Icc 0 t1, yh t = yh 0 := fun t ht => shortestPath_injective (hconst t ht)
  -- the state is affine
  set k := yh 0
  have hd : ∀ t ∈ Icc 0 t1, HasDerivWithinAt (fun s => xh s - (x0 + k * s)) 0 (Icc 0 t1) t := by
    intro t ht
    have h1 := had.1.2.1 t ht
    have h2 : HasDerivWithinAt (fun s => x0 + k * s) k (Icc 0 t1) t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add x0 |>.hasDerivWithinAt
    have := h1.sub h2
    simp only at this
    rwa [hy t ht, sub_self] at this
  have hxc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousWithinAt) (hright (u' := fun _ => 0) hd)
  have hx : ∀ t ∈ Icc 0 t1, xh t = x0 + k * t := fun t ht => by
    have := hxc t ht
    simp only [had.1.1, mul_zero, add_zero, sub_self] at this
    linarith
  have hk : k = (x1 - x0) / t1 := by
    have := hx t1 ⟨ht1.le, le_rfl⟩
    rw [had.2] at this
    field_simp
    linarith
  exact fun t ht => ⟨(hy t ht).trans hk, (hx t ht).trans (by rw [hk])⟩

end FixedEndpoint

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Vector states and controls (Acemoglu, §7.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.2.2 (MS pp. 271–273), Exercise 7.10.
States live in a finite-dimensional real inner product space `E` (the book's `ℝ^K`), controls in
`F` (the book's `ℝ^N`); `λ(t) ∈ E` and `λ g` is the inner product.

* Theorem 7.6: as printed false, `theorem_7_6_printed`, `theorem_7_6_printed_false`; corrected
  conclusion `theorem_7_6_conclusion` with `λ₀`; the general `theorem_7_6_statement` (which is
  also Exercise 7.10) is deferred (decision 6); abnormal instance `theorem_7_6_abnormal`.
* Theorem 7.7 (Mangasarian, vector, fixed endpoint): `theorem_7_7`, `theorem_7_7_unique`.
* Theorem 7.8 (Arrow, vector, fixed endpoint, with the maximum condition): `theorem_7_8`,
  `theorem_7_8_unique` (state path only).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section Vector

/-- Theorem 7.6 as printed (MS p. 272): for (7.21)–(7.23) with `C¹` data and an optimal
uniformly interior continuous control, there is a `C¹` costate with (7.25)
`D_y H = 0` and (7.26) `λ̇ = −D_x H`. -/
def theorem_7_6_printed : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 x1 : E) (t1 : ℝ)
    (xh : ℝ → E) (yh : ℝ → F),
    ContDiff ℝ 1 (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → E, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1,
        fderiv ℝ (fun v => f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, ∀ u : E,
        fderiv ℝ (fun w => f t w (yh t) + inner ℝ (lam t) (g t w (yh t))) (xh t) u =
          -inner ℝ (lam' t) u)

/-- **Theorem 7.6 as printed is false** (missing normality; also Exercise 7.10): the scalar
counterexample of `theorem_7_2_printed_false` (`K = N = 1`): `f = y`, `ẋ = y²`,
`x(0) = x(1) = 0`; `D_y H = (1 + 2λ·0) = 1 ≠ 0`. -/
theorem theorem_7_6_printed_false : ¬ theorem_7_6_printed := by
  intro h
  obtain ⟨lam, -, -, -, h725, -⟩ := h ℝ ℝ (fun _ _ y => y) (fun _ _ y => y ^ 2)
    (fun _ => univ) 0 0 1 (fun _ => 0) (fun _ => 0) (by fun_prop) (by fun_prop) one_pos
    ⟨⟨rfl, fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ),
      fun _ _ => mem_univ _⟩, rfl⟩
    continuousOn_const ⟨1, one_pos, fun _ _ => subset_univ _⟩
    (fun x y hxy hy => by
      have h0 := theorem_7_2_only_zero hxy hy
      have : finiteHorizon_W (fun _ _ y => y) 1 x y = 0 := by
        unfold finiteHorizon_W
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht; exact h0 t ht]
        simp
      rw [this]
      simp [finiteHorizon_W])
  have h0 := h725 0 ⟨le_rfl, zero_le_one⟩
  have hd : HasDerivAt (fun v : ℝ => v + inner ℝ (lam 0) (v ^ 2)) 1 0 := by
    have := (hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (lam 0))
    simp only [finiteHorizon_inner_real]
    convert this using 1
    · funext v; simp
    · simp
  rw [hd.hasFDerivAt.fderiv] at h0
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h0
  simp at this

/-- The conclusion of Theorem 7.6 corrected (Pontryagin's form): `λ₀ ∈ {0, 1}` and a `C¹`
costate `λ`, not both zero, with `D_y (λ₀ f + ⟪λ, g⟫) = 0` and
`⟪λ̇, u⟫ = −D_x (λ₀ f + ⟪λ, g⟫) u`. -/
def theorem_7_6_conclusion {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E)
    (t1 : ℝ) (xh : ℝ → E) (yh : ℝ → F) : Prop :=
  ∃ (lam0 : ℝ) (lam lam' : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧
    (lam0 = 1 ∨ ∃ t ∈ Icc 0 t1, lam t ≠ 0) ∧ Continuous lam' ∧
    (∀ t, HasDerivAt lam (lam' t) t) ∧
    (∀ t ∈ Icc 0 t1,
      fderiv ℝ (fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v)) (yh t) = 0) ∧
    (∀ t ∈ Icc 0 t1, ∀ u : E,
      fderiv ℝ (fun w => lam0 * f t w (yh t) + inner ℝ (lam t) (g t w (yh t))) (xh t) u =
        -inner ℝ (lam' t) u)

/-- Theorem 7.6 corrected (deferred, programme decision 6; Exercise 7.10 asks for its proof):
every optimal uniformly interior continuous control of (7.21)–(7.23) satisfies
`theorem_7_6_conclusion`. The general proof needs a controllability (or needle-variation)
argument; the scalar normal case `g = y` is `theorem_7_2_euler_lagrange` and the abnormal
counterexample satisfies it (`theorem_7_6_abnormal`). -/
def theorem_7_6_statement : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 x1 : E) (t1 : ℝ)
    (xh : ℝ → E) (yh : ℝ → F),
    ContDiff ℝ 1 (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) → 0 < t1 →
    finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t) →
    (∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    theorem_7_6_conclusion f g t1 xh yh

/-- The corrected conclusion holds in the counterexample of `theorem_7_6_printed_false` with
`λ₀ = 0`, `λ = 1`. -/
theorem theorem_7_6_abnormal :
    theorem_7_6_conclusion (fun _ _ y => y) (fun _ _ y => y ^ 2) 1 (fun _ => (0 : ℝ))
      (fun _ => (0 : ℝ)) := by
  refine ⟨0, fun _ => 1, fun _ => 0, Or.inl rfl, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, one_ne_zero⟩,
    continuous_const, fun _ => hasDerivAt_const _ _, fun t _ => ?_, fun t _ u => ?_⟩
  · have hd : HasDerivAt (fun v : ℝ => 0 * v + inner ℝ (1 : ℝ) (v ^ 2)) 0 0 := by
      have := (hasDerivAt_pow 2 (0 : ℝ))
      simp only [finiteHorizon_inner_real, zero_mul, one_mul, zero_add]
      simpa using this
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  · simp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Theorem 7.7** (Acemoglu, Mangasarian's Sufficient Conditions, vector form, MS pp. 272–273):
for (7.21)–(7.23) (fixed terminal state `x(t₁) = x₁`), if `(x̂, ŷ)` and a `C¹` costate satisfy
(7.25) `D_y H = 0`, (7.26) `λ̇ = −D_x H` (with `L t` the derivative of
`H(t, ·, ·, λ(t)) = f + ⟪λ, g⟫` at `(x̂, ŷ)`), (7.27), and `H(t, ·, ·, λ(t))` is jointly
concave on `E × Y(t)`, then `(x̂, ŷ)` maximizes (7.21) among admissible pairs with integrable
payoff. -/
theorem theorem_7_7 {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (h725 : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1,
      ConcaveOn ℝ (univ ×ˢ Y t) (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_mangasarian ht1 hadm.1 hfh hlam hH h725 h726 hconc hxy.1 hf
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

/-- **Theorem 7.7, uniqueness** (MS p. 273): with strict joint concavity, continuous `f`, `g`
and `λ̇`, every admissible pair with a continuous control attaining the maximum coincides with
`(x̂, ŷ)` on `[0, t₁]`. -/
theorem theorem_7_7_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E}
    {L : ℝ → (E × F) →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)) (L t) (xh t, yh t))
    (h725 : ∀ t ∈ Icc 0 t1, ∀ v : F, L t (0, v) = 0)
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, L t (u, 0) = -inner ℝ (lam' t) u)
    (hconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ (univ ×ˢ Y t)
      (fun p : E × F => f t p.1 p.2 + inner ℝ (lam t) (g t p.1 p.2)))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t ∧ y t = yh t := by
  refine finiteHorizon_mangasarian_unique hfc hgc ht1 hadm.1 hyhc hlam hlam'c hH h725 h726 hconc
    hxy.1 hyc ?_
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero]
  exact hge

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **Theorem 7.8** (Acemoglu, Arrow's Sufficient Conditions, vector form, MS p. 273),
corrected: with `M(t, ·)` the maximized Hamiltonian (least upper bound over `Y(t)`), concave,
attained by `ŷ(t)` at `x̂(t)` (the maximum condition), and (7.26)–(7.27), `(x̂, ŷ)` maximizes
(7.21) among admissible pairs with integrable payoff. -/
theorem theorem_7_8 {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 ≤ t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E} {M : ℝ → E → ℝ}
    {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hfh : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume 0 t1)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u,
      IsLUB ((fun v => f t u v + inner ℝ (lam t) (g t u v)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1) :
    finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  have key := finiteHorizon_arrow ht1 hadm.1 hfh hlam hH h726
    (fun t ht u v hv => (hM t ht u).1 (mem_image_of_mem _ hv)) hmax hMconc hxy.1 hf
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero] at key
  exact key

omit [NormedSpace ℝ F] in
/-- **Theorem 7.8, uniqueness** (corrected): with `M(t, ·)` strictly concave, every admissible
pair with a continuous control attaining the maximum has the same state path. The book's
uniqueness of the pair fails (`theorem_7_5_printed_unique_false` is also a counterexample with
fixed endpoint: both pairs end at `x(1) = 0`). -/
theorem theorem_7_8_unique {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    (hfc : Continuous (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set F} {x0 x1 : E}
    {t1 : ℝ} (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F} {lam lam' : ℝ → E} {M : ℝ → E → ℝ}
    {Lx : ℝ → E →L[ℝ] ℝ} (hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh)
    (hyhc : ContinuousOn yh (Icc 0 t1))
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (hlam'c : ContinuousOn lam' (Icc 0 t1))
    (hH : ∀ t ∈ Icc 0 t1, HasFDerivAt
      (fun u : E => f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (Lx t) (xh t))
    (h726 : ∀ t ∈ Icc 0 t1, ∀ u : E, Lx t u = -inner ℝ (lam' t) u)
    (hM : ∀ t ∈ Icc 0 t1, ∀ u,
      IsLUB ((fun v => f t u v + inner ℝ (lam t) (g t u v)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = f t (xh t) (yh t) + inner ℝ (lam t) (g t (xh t) (yh t)))
    (hMconc : ∀ t ∈ Icc 0 t1, StrictConcaveOn ℝ univ (M t))
    {x : ℝ → E} {y : ℝ → F} (hxy : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y)
    (hyc : ContinuousOn y (Icc 0 t1))
    (hge : finiteHorizon_W f t1 xh yh ≤ finiteHorizon_W f t1 x y) :
    ∀ t ∈ Icc 0 t1, x t = xh t := by
  refine finiteHorizon_arrow_unique hfc hgc ht1 hadm.1 hyhc hlam hlam'c hH h726
    (fun t ht u v hv => (hM t ht u).1 (mem_image_of_mem _ hv)) hmax hMconc hxy.1 hyc ?_
  rw [hxy.2, hadm.2, sub_self, inner_zero_right, sub_zero]
  exact hge

end Vector

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Worked instances, Example 7.1 and Exercises 7.1, 7.2, 7.6, 7.9 (Acemoglu, §§7.1–7.2)

Acemoglu, *Introduction to Modern Economic Growth*, §§7.1–7.2 (MS pp. 265–271) and
Exercises 7.1, 7.2, 7.6, 7.9 (MS pp. 301–302).

* Non-vacuity: `theorem_7_4_instance` (Mangasarian on `max ∫ (x − y²/2)`, `ẋ = y`) and
  `theorem_7_1_instance` (its hypotheses meet Theorem 7.1), with `examples_C1_quad`,
  `examples_C1_y`, `examples_quad_deriv`, `examples_quad_concave`.
* Exercise 7.9: corrected `exercise_7_9` (`λ > 0` on `[0, t₁)`), `exercise_7_9_free` (for the
  optimum of Theorem 7.1); as printed false, `exercise_7_9_printed_false_free`,
  `exercise_7_9_printed_false_fixed`.
* Exercise 7.1: `exercise_7_1_printed`, `exercise_7_1_printed_false`, corrected `exercise_7_1`.
* Exercise 7.2: corrected `exercise_7_2` (under Arrow's hypotheses); as printed false,
  `exercise_7_2_printed_false` (maximized Hamiltonian with a kink at `x̂`).
* Example 7.1: `example_7_1_C1`, `example_7_1_C1_budget`, `example_7_1_costate`,
  `example_7_1_euler` (corrected Euler rule), `example_7_1_profile`, `example_7_1_continued`,
  `example_7_1_optimal` (sufficiency).
* Exercise 7.6: `exercise_7_6_integral_exp`, `exercise_7_6_budget`, `exercise_7_6_log_rule`,
  `exercise_7_6` (closed form for `c(0)`), `exercise_7_6_const_wage`, `exercise_7_6_assets`,
  `exercise_7_6_wage_profile`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory

section Examples

/-- `f(t, x, y) = x − y²/2` is `C¹`. -/
theorem examples_C1_quad : variational_C1 (fun _ x y => x - y ^ 2 / 2) (fun _ _ _ => 1)
    (fun _ _ y => -y) := by
  refine ⟨fun _ x y => ?_, fun _ x y => ?_, by fun_prop, by fun_prop, by fun_prop⟩
  · simpa using (hasDerivAt_id x).sub_const (y ^ 2 / 2)
  · have := ((hasDerivAt_pow 2 y).div_const 2).const_sub x
    convert this using 1
    simp

/-- `g(t, x, y) = y` is `C¹`. -/
theorem examples_C1_y : variational_C1 (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 1) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
    by fun_prop⟩

/-- `t ↦ t − t²/2` has derivative `1 − t`. -/
theorem examples_quad_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
  have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - 2 * t / 2) t := by
    have := (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    simpa using this
  convert h using 1
  ring

/-- The Hamiltonian `x − y²/2 + λ y` of the quadratic examples is jointly concave. -/
theorem examples_quad_concave (t lam : ℝ) :
    ConcaveOn ℝ (univ ×ˢ univ) (fun p : ℝ × ℝ =>
      finiteHorizon_H (fun _ x y => x - y ^ 2 / 2) (fun _ _ y => y) t p.1 p.2 lam) := by
  refine ⟨convex_univ.prod convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  simp only [finiteHorizon_H, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2))]

/-- Non-vacuity of Theorem 7.1 (and Theorem 7.4): for `max ∫_0^1 (x − y²/2) dt`, `ẋ = y`,
`x(0) = 0` (free terminal state, `Y = ℝ`), the pair `x̂ = t − t²/2`, `ŷ = 1 − t` is optimal
(Mangasarian, `λ = 1 − t`). -/
theorem theorem_7_4_instance {x y : ℝ → ℝ}
    (hxy : finiteHorizon_Admissible (fun _ _ y => y) (fun _ => univ) 0 1 x y)
    (hfi : IntervalIntegrable (fun t => x t - y t ^ 2 / 2) volume 0 1) :
    finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 x y ≤
      finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 (fun t => t - t ^ 2 / 2) (fun t => 1 - t) :=
  theorem_7_4 examples_C1_quad examples_C1_y zero_le_one (lam := fun t => 1 - t)
    (lam' := fun _ => -1)
    ⟨by simp, fun t _ => (examples_quad_deriv t).hasDerivWithinAt, fun _ _ => mem_univ _⟩
    (by fun_prop) (fun t _ => by
      simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt)
    (fun _ _ => by ring) (fun _ _ => by ring) (by ring) (fun t _ => examples_quad_concave t _)
    hxy hfi

/-- **Theorem 7.1, instance**: the hypotheses of `theorem_7_1` are met by the optimum of
`theorem_7_4_instance`, and its costate is `λ = 1 − t`. -/
theorem theorem_7_1_instance :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -(1 - t) + lam t * 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(1 + lam t * 0)) ∧ lam 1 = 0 := by
  have had : finiteHorizon_Admissible (fun _ _ y => y) (fun _ => univ) 0 1
      (fun t => t - t ^ 2 / 2) (fun t => 1 - t) :=
    ⟨by simp, fun t _ => (examples_quad_deriv t).hasDerivWithinAt, fun _ _ => mem_univ _⟩
  exact theorem_7_1 examples_C1_quad examples_C1_y one_pos had (by fun_prop)
    ⟨1, one_pos, fun _ _ => subset_univ _⟩ fun x y hxy hy =>
      theorem_7_4_instance hxy (finiteHorizon_integrable (f := fun _ x y => x - y ^ 2 / 2)
        (by fun_prop) zero_le_one hxy hy)

/-- Acemoglu, **Exercise 7.9**, MS p. 302, corrected: if `λ̇ = −(b + λ a)` on `[0, t₁]` with `a`
continuous (`a = g_x`, `b = f_x` along the path), `b > 0` and `λ(t₁) = 0`, then `λ > 0` on
`[0, t₁)` (not at `t₁`). Proof: `λ e^{∫a}` is strictly decreasing and vanishes at `t₁`. -/
theorem exercise_7_9 {t1 : ℝ} (ht1 : 0 < t1) {a b lam lam' : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t1)) (hb : ∀ t ∈ Icc 0 t1, 0 < b t)
    (hlam : ∀ t ∈ Icc 0 t1, HasDerivWithinAt lam (lam' t) (Icc 0 t1) t)
    (heq : ∀ t ∈ Icc 0 t1, lam' t = -(b t + lam t * a t)) (hT : lam t1 = 0) :
    ∀ t ∈ Ico 0 t1, 0 < lam t := by
  set p : ℝ → ℝ := fun t => (projIcc 0 t1 ht1.le t : ℝ)
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpeq : ∀ t ∈ Icc 0 t1, p t = t := fun t ht => by simp [p, projIcc_of_mem ht1.le ht]
  set ae : ℝ → ℝ := fun t => a (p t)
  have hae : Continuous ae := ha.comp_continuous hpc fun t => (projIcc 0 t1 ht1.le t).2
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ae s
  have hA : ∀ t, HasDerivAt A (ae t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hae.intervalIntegrable _ _)
      (hae.stronglyMeasurableAtFilter volume _) hae.continuousAt
  set μ : ℝ → ℝ := fun t => lam t * Real.exp (A t)
  have hμc : ContinuousOn μ (Icc 0 t1) := fun t ht =>
    ((hlam t ht).continuousWithinAt).mul (hA t).exp.continuousAt.continuousWithinAt
  have hμd : ∀ t ∈ Ioo 0 t1, HasDerivAt μ (-(b t * Real.exp (A t))) t := by
    intro t ht
    have hl := (hlam t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert hl.mul (hA t).exp using 1
    rw [heq t (Ioo_subset_Icc_self ht)]
    simp only [ae, hpeq t (Ioo_subset_Icc_self ht)]
    ring
  have hanti : StrictAntiOn μ (Icc 0 t1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t1) hμc fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hμd t ht).deriv]
    have := hb t (Ioo_subset_Icc_self ht)
    have := Real.exp_pos (A t)
    nlinarith
  intro t ht
  have hlt := hanti ⟨ht.1, ht.2.le⟩ ⟨ht1.le, le_rfl⟩ ht.2
  simp only [μ, hT, zero_mul] at hlt
  exact pos_of_mul_pos_left hlt (Real.exp_pos _).le

/-- **Exercise 7.9 for the optimum of Theorem 7.1**: if `f_x > 0` along an optimal interior
continuous solution of the free-endpoint problem, its costate is positive on `[0, t₁)`. -/
theorem exercise_7_9_free {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh)
    (hfx : ∀ t ∈ Icc 0 t1, 0 < fx t (xh t) (yh t)) :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 ∧ ∀ t ∈ Ico 0 t1, 0 < lam t := by
  obtain ⟨lam, lam', hc, hd, h79, h710, hT⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  have hxc : ContinuousOn xh (Icc 0 t1) := fun t ht => (had.2.1 t ht).continuousWithinAt
  exact ⟨lam, lam', hc, hd, h79, h710, hT, exercise_7_9 ht1
    (variational_continuousOn_comp hg.2.2.2.1 hxc hyc) hfx (fun t _ => (hd t).hasDerivWithinAt)
    h710 hT⟩

/-- **Exercise 7.9 as printed is false for the free-endpoint problem (7.1)**: the claim
`λ(t) > 0` on all of `[0, t₁]` contradicts `λ(t₁) = 0`. In the instance of
`theorem_7_4_instance` (`f_x = 1 > 0`), (7.9) forces `λ = ŷ = 1 − t`, which vanishes at
`t = 1`. -/
theorem exercise_7_9_printed_false_free (lam : ℝ → ℝ)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, -(1 - t) + lam t * 1 = 0) : ¬ ∀ t ∈ Icc (0 : ℝ) 1, 0 < lam t := by
  intro h
  have h1 := h79 1 ⟨zero_le_one, le_rfl⟩
  have h2 := h 1 ⟨zero_le_one, le_rfl⟩
  linarith

/-- **Exercise 7.9 as printed is false for the fixed-endpoint problem (7.11)**: for
`max ∫_0^1 (x − y²/2)`, `ẋ = y`, `x(0) = 0`, `x(1) = −2` (`f_x = 1 > 0`), the pair
`x̂ = −3t/2 − t²/2`, `ŷ = −3/2 − t` is optimal, and every costate satisfying (7.9) is
`λ = ŷ < 0`. -/
theorem exercise_7_9_printed_false_fixed :
    (∀ x y, finiteHorizon_AdmissibleFixed (fun _ _ y => y) (fun _ => univ) 0 (-2) 1 x y →
      IntervalIntegrable (fun t => x t - y t ^ 2 / 2) volume 0 1 →
      finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 x y ≤
        finiteHorizon_W (fun _ x y => x - y ^ 2 / 2) 1 (fun t => -(3 / 2) * t - t ^ 2 / 2)
          (fun t => -(3 / 2) - t)) ∧
    ∀ lam : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, -(-(3 / 2) - t) + lam t * 1 = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, lam t < 0 := by
  have hxh : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(3 / 2) * s - s ^ 2 / 2) (-(3 / 2) - t) t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul (-(3 / 2) : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const 2)
    convert this using 1
    simp
  refine ⟨fun x y hxy hfi => ?_, fun lam h79 t ht => ?_⟩
  · refine theorem_7_4_fixed examples_C1_quad examples_C1_y zero_le_one
      (lam := fun t => -(3 / 2) - t) (lam' := fun _ => -1)
      ⟨⟨by simp, fun t _ => (hxh t).hasDerivWithinAt, fun _ _ => mem_univ _⟩, by norm_num⟩
      (by fun_prop) (fun t _ => ?_) (fun _ _ => by ring) (fun _ _ => by ring)
      (fun t _ => examples_quad_concave t _) hxy hfi
    simpa using ((hasDerivAt_id t).const_sub (-(3 / 2) : ℝ)).hasDerivWithinAt
  · have := h79 t ht
    linarith [ht.1]

/-- Exercise 7.1 as printed (MS p. 301): if some `C¹` function `λ` violates the costate equation
(7.10) on an interval `(t', t'')`, the pair `(x̂, ŷ)` is not optimal. -/
def exercise_7_1_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh lam lam' : ℝ → ℝ)
    (t' t'' : ℝ), variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 →
    finiteHorizon_Admissible g Y x0 t1 xh yh → 0 ≤ t' → t' < t'' → t'' ≤ t1 →
    (∀ t, HasDerivAt lam (lam' t) t) →
    (∀ t ∈ Ioo t' t'', lam' t ≠ -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) →
    ¬ ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh

/-- **Exercise 7.1 as printed is false**: `λ` is arbitrary. With `f = g = 0` every pair is
optimal, yet `λ(t) = t` violates (7.10) (`λ̇ = 1 ≠ 0`) everywhere. -/
theorem exercise_7_1_printed_false : ¬ exercise_7_1_printed := by
  intro h
  refine h (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ => univ) 0 1 (fun _ => 0) (fun _ => 0) (fun t => t) (fun _ => 1) 0 1
    finiteHorizon_C1_zero finiteHorizon_C1_zero one_pos
    (finiteHorizon_admissible_zero fun _ _ => mem_univ _) le_rfl one_pos le_rfl
    (fun t => hasDerivAt_id t) (fun _ _ => by norm_num) fun x y _ _ => ?_
  simp [finiteHorizon_W]

/-- Acemoglu, **Exercise 7.1**, corrected: let `(x̂, ŷ)` be as in Theorem 7.1 with `g_y ≠ 0`
along it, and let `λ` be a `C¹` function satisfying (7.9). If `λ` violates (7.10) at some point
of an open interval `(t', t'') ⊆ [0, t₁]`, then `(x̂, ŷ)` is not optimal ((7.9) determines
`λ = −f_y/g_y`, and Theorem 7.1 provides a solution of (7.9) that satisfies (7.10)). -/
theorem exercise_7_1 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hgy : ∀ t ∈ Icc 0 t1, gy t (xh t) (yh t) ≠ 0) {lam lam' : ℝ → ℝ}
    (h79 : ∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0)
    {t' t'' : ℝ} (ht' : 0 ≤ t') (ht'' : t'' ≤ t1)
    (hd : ∀ t ∈ Ioo t' t'', HasDerivAt lam (lam' t) t)
    (hne : ∃ t ∈ Ioo t' t'', lam' t ≠ -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) :
    ¬ ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh := by
  intro hopt
  obtain ⟨μ, μ', -, hμd, hμ9, hμ10, -⟩ := theorem_7_1 hf hg ht1 had hyc hint hopt
  have hsub : Ioo t' t'' ⊆ Icc 0 t1 := fun t ht => ⟨ht'.trans ht.1.le, ht.2.le.trans ht''⟩
  have heq : ∀ t ∈ Icc 0 t1, lam t = μ t := fun t ht => by
    have h1 := h79 t ht
    have h2 := hμ9 t ht
    have : (lam t - μ t) * gy t (xh t) (yh t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (hgy t ht)
  obtain ⟨t, ht, hlt⟩ := hne
  have hev : lam =ᶠ[𝓝 t] μ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => heq s (hsub hs)
  have hder : lam' t = μ' t := (hd t ht).unique ((hμd t).congr_of_eventuallyEq hev)
  apply hlt
  rw [hder, hμ10 t (hsub ht), heq t (hsub ht)]

/-- Acemoglu, **Exercise 7.2**, MS p. 301, corrected (needs the hypotheses of Arrow's theorem
`theorem_7_5`: `M` concave and attained by `ŷ` at `x̂`): the maximized Hamiltonian is
differentiable in `x` at `x̂(t)` with `M_x = H_x(t, x̂, ŷ, λ)`, hence (7.14) reads
`λ̇ = −M_x(t, x̂, λ)`. -/
theorem exercise_7_2 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {t1 : ℝ} {xh yh lam lam' : ℝ → ℝ}
    {M : ℝ → ℝ → ℝ} (hyY : ∀ t ∈ Icc 0 t1, yh t ∈ Y t)
    (h714 : ∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)))
    (hM : ∀ t ∈ Icc 0 t1, ∀ u, IsLUB ((fun v => finiteHorizon_H f g t u v (lam t)) '' Y t) (M t u))
    (hmax : ∀ t ∈ Icc 0 t1, M t (xh t) = finiteHorizon_H f g t (xh t) (yh t) (lam t))
    (hMconc : ∀ t ∈ Icc 0 t1, ConcaveOn ℝ univ (M t)) :
    ∀ t ∈ Icc 0 t1, HasDerivAt (M t) (fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)) (xh t) ∧
      lam' t = -deriv (M t) (xh t) := by
  intro t ht
  have hd : HasFDerivAt (M t)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) (xh t) := by
    refine finiteHorizon_envelope_hasFDerivAt (hMconc t ht) (h := fun u =>
      f t u (yh t) + inner ℝ (lam t) (g t u (yh t))) (fun u => ?_) ?_
      (finiteHorizon_H_hasFDerivAt_x hf hg t (xh t) (yh t) (lam t))
    · have := (hM t ht u).1 (mem_image_of_mem _ (hyY t ht))
      rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using this
    · rw [finiteHorizon_inner_real]
      simpa only [finiteHorizon_H] using hmax t ht
  have hD := hd.hasDerivAt
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul] at hD
  exact ⟨hD, by rw [hD.deriv, h714 t ht]⟩

/-- Example 7.1 data are `C¹`: `f(t, a, c) = e^{−ρt} u(c)` for `C¹` utility `u`. -/
theorem example_7_1_C1 {u u' : ℝ → ℝ} (hu : ∀ c, HasDerivAt u (u' c) c) (hu' : Continuous u')
    (ρ : ℝ) : variational_C1 (fun t _ c => Real.exp (-ρ * t) * u c) (fun _ _ _ => 0)
      (fun t _ c => Real.exp (-ρ * t) * u' c) := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun c => (hu c).continuousAt
  exact ⟨fun _ _ _ => hasDerivAt_const _ _, fun t _ c => (hu c).const_mul _,
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).comp continuous_fst |>.mul
      (huc.comp (continuous_snd.comp continuous_snd)), continuous_const,
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).comp continuous_fst |>.mul
      (hu'.comp (continuous_snd.comp continuous_snd))⟩

/-- Example 7.1's budget `ȧ = r(a + w − c)` is `C¹`. -/
theorem example_7_1_C1_budget (r w : ℝ) : variational_C1 (fun _ a c => r * (a + w - c))
    (fun _ _ _ => r) (fun _ _ _ => -r) := by
  refine ⟨fun _ a c => ?_, fun _ a c => ?_, by fun_prop, by fun_prop, by fun_prop⟩
  · simpa using (((hasDerivAt_id a).add_const w).sub_const c).const_mul r
  · simpa using ((hasDerivAt_id c).const_sub (a + w)).const_mul r

/-- Acemoglu, Example 7.1, MS p. 266: the costate equation `λ̇ = −rλ` (printed `λ̇ = −r`)
integrates to `λ(t) = λ(0) e^{−rt}` on `[0, 1]`. -/
theorem example_7_1_costate {r : ℝ} {lam lam' : ℝ → ℝ}
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t)
    (h710 : ∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) :
    ∀ t ∈ Icc (0 : ℝ) 1, lam t = lam 0 * Real.exp (-r * t) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => lam s * Real.exp (r * s)) 0 (Icc 0 1) t := by
    intro t ht
    have he : HasDerivWithinAt (fun s => Real.exp (r * s)) (Real.exp (r * t) * r) (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul r).exp.hasDerivWithinAt
    convert (hlam t ht).mul he using 1
    rw [h710 t ht]
    ring
  have hc := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
  intro t ht
  have := hc t ht
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  have hE : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc lam t = lam t * Real.exp (r * t) * Real.exp (-r * t) := by rw [mul_assoc, hE, mul_one]
    _ = lam 0 * Real.exp (-r * t) := by rw [this]

/-- Acemoglu, Example 7.1, MS p. 266, corrected: (7.9) `e^{−ρt} u'(ĉ) = rλ` and
`λ = λ(0)e^{−rt}` give the consumption Euler rule `u'(ĉ(t)) = rλ(0) e^{(ρ−r)t}` (printed as
`u'(ĉ) = βrλ` with `β = exp(−ρt)`, which should be `exp(+ρt)`, and with `R` for `r`). -/
theorem example_7_1_euler {ρ r : ℝ} {u' ch lam lam' : ℝ → ℝ}
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0)
    (h710 : ∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u' (ch t) = r * lam 0 * Real.exp ((ρ - r) * t) := by
  intro t ht
  have h1 := h79 t ht
  rw [example_7_1_costate hlam h710 t ht] at h1
  have hE : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hE2 : Real.exp ((ρ - r) * t) = Real.exp (ρ * t) * Real.exp (-r * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hE2]
  have : u' (ch t) = Real.exp (ρ * t) * (Real.exp (-ρ * t) * u' (ch t)) := by
    rw [← mul_assoc, hE, one_mul]
  rw [this]
  have h2 : Real.exp (-ρ * t) * u' (ch t) = r * (lam 0 * Real.exp (-r * t)) := by linarith
  rw [h2]
  ring

/-- Acemoglu, Example 7.1, MS pp. 266–267: the shape of the consumption profile. With `u'`
positive and strictly decreasing (strictly concave `u`): consumption is constant
if `ρ = r`, strictly decreasing if `ρ > r` and strictly increasing if `ρ < r`. -/
theorem example_7_1_profile {ρ r : ℝ} {u' ch lam lam' : ℝ → ℝ}
    (hpos : ∀ c, 0 < u' c) (hanti : StrictAnti u')
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0)
    (h710 : ∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) :
    (ρ = r → ∀ t ∈ Icc (0 : ℝ) 1, ch t = ch 0) ∧ (r < ρ → StrictAntiOn ch (Icc 0 1)) ∧
      (ρ < r → StrictMonoOn ch (Icc 0 1)) := by
  have he := example_7_1_euler hlam h79 h710
  have hk : 0 < r * lam 0 := by
    have := he 0 ⟨le_rfl, zero_le_one⟩
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    rw [← this]; exact hpos _
  refine ⟨fun hρ t ht => ?_, fun hρ s hs t ht hst => ?_, fun hρ s hs t ht hst => ?_⟩
  · have h1 := he t ht
    have h0 := he 0 ⟨le_rfl, zero_le_one⟩
    rw [hρ, sub_self, zero_mul, Real.exp_zero] at h1 h0
    exact hanti.injective (h1.trans h0.symm)
  · have hlt : u' (ch s) < u' (ch t) := by
      rw [he s hs, he t ht]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hk
    exact hanti.lt_iff_gt.1 hlt
  · have hlt : u' (ch t) < u' (ch s) := by
      rw [he s hs, he t ht]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hk
    exact hanti.lt_iff_gt.1 hlt

/-- Acemoglu, Example 7.1 (continued), MS p. 267: with a free terminal asset level, the
necessary conditions of Theorem 7.1 cannot hold: `λ(1) = 0` and `λ = λ(0)e^{−rt}` force
`λ = 0`, contradicting `e^{−ρt} u'(ĉ) = rλ` with `u' > 0`. -/
theorem example_7_1_continued {ρ r : ℝ} {u' ch : ℝ → ℝ} (hpos : ∀ c, 0 < u' c) :
    ¬ ∃ lam lam' : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (lam' t) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, lam' t = -(0 + lam t * r)) ∧ lam 1 = 0 := by
  rintro ⟨lam, lam', hlam, h79, h710, hT⟩
  have hc := example_7_1_costate hlam h710
  have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
  rw [hT] at h1
  have h0 : lam 0 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  have := h79 0 ⟨le_rfl, zero_le_one⟩
  rw [h0] at this
  simp only [mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero] at this
  exact (hpos _).ne' this

/-- Acemoglu, Example 7.1, sufficiency (Theorem 7.4 for the fixed-endpoint problem): with
`u` concave, a path with `a(1) = 0` satisfying (7.9)–(7.10) is optimal among all admissible
paths with `a(0) = a₀`, `a(1) = 0` (in particular among those with `a ≥ 0`). -/
theorem example_7_1_optimal {u u' : ℝ → ℝ} (hu : ∀ c, HasDerivAt u (u' c) c)
    (hu' : Continuous u') (huc : ConcaveOn ℝ univ u) {ρ r w a0 : ℝ} {ah ch lam : ℝ → ℝ}
    (hadm : finiteHorizon_AdmissibleFixed (fun _ a c => r * (a + w - c)) (fun _ => univ) a0 0 1
      ah ch) (hcc : ContinuousOn ch (Icc 0 1))
    (hlam : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (-(0 + lam t * r)) (Icc 0 1) t)
    (h79 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * u' (ch t) + lam t * -r = 0)
    {a c : ℝ → ℝ}
    (hac : finiteHorizon_AdmissibleFixed (fun _ a c => r * (a + w - c)) (fun _ => univ) a0 0 1
      a c) (hfi : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1) :
    finiteHorizon_W (fun t _ c => Real.exp (-ρ * t) * u c) 1 a c ≤
      finiteHorizon_W (fun t _ c => Real.exp (-ρ * t) * u c) 1 ah ch := by
  refine theorem_7_4_fixed (example_7_1_C1 hu hu' ρ) (example_7_1_C1_budget r w) zero_le_one hadm
    hcc hlam h79 (fun _ _ => rfl) (fun t _ => ⟨convex_univ.prod convex_univ,
      fun p _ q _ α β hα hβ hαβ => ?_⟩) hac hfi
  simp only [finiteHorizon_H, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hu2 := huc.2 (mem_univ p.2) (mem_univ q.2) hα hβ hαβ
  simp only [smul_eq_mul] at hu2
  have hE := (Real.exp_pos (-ρ * t)).le
  have h3 := mul_le_mul_of_nonneg_left hu2 hE
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  nlinarith

/-- `∫_0^1 e^{−ρt} dt = (1 − e^{−ρ})/ρ` for `ρ ≠ 0`. -/
theorem exercise_7_6_integral_exp {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) = (1 - Real.exp (-ρ)) / ρ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -1 / ρ * Real.exp (-ρ * t))
      (Real.exp (-ρ * t)) t := by
    intro t _
    have h : HasDerivAt (fun t => Real.exp (-ρ * t)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    convert h.const_mul (-1 / ρ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).intervalIntegrable 0 1)]
  field_simp
  simp
  ring

/-- Acemoglu, Exercise 7.6, the budget step: along `ȧ = r(a + w(t) − c(t))` on `[0, 1]` with
`a(1) = 0` (Example 7.1), the present value of consumption equals initial assets plus the
present value of labour income: `∫_0^1 r e^{−rt} c = a(0) + ∫_0^1 r e^{−rt} w`. -/
theorem exercise_7_6_budget {r : ℝ} {a c w : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (r * (a t + w t - c t)) (Icc 0 1) t)
    (ha1 : a 1 = 0) :
    ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * c t =
      a 0 + ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w t := by
  have hE : Continuous fun t : ℝ => r * Real.exp (-r * t) := by fun_prop
  have hci : IntervalIntegrable (fun t => r * Real.exp (-r * t) * c t) volume 0 1 :=
    (hE.continuousOn.mul hc).intervalIntegrable_of_Icc zero_le_one
  have hwi : IntervalIntegrable (fun t => r * Real.exp (-r * t) * w t) volume 0 1 :=
    (hE.continuousOn.mul hw).intervalIntegrable_of_Icc zero_le_one
  have hac : ContinuousOn a (Icc 0 1) := fun t ht => (ha t ht).continuousWithinAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (f := fun t => a t * Real.exp (-r * t))
    (f' := fun t => r * Real.exp (-r * t) * w t - r * Real.exp (-r * t) * c t)
    (hac.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t)).continuousOn)
    (fun t ht => by
      have h1 := (ha t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h2 : HasDerivAt (fun s => Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-r)).exp
      convert (h1.mul h2).hasDerivWithinAt using 1
      ring)
    (hwi.sub hci)
  rw [intervalIntegral.integral_sub hwi hci, ha1] at hF
  simp only [zero_mul, mul_zero, Real.exp_zero, mul_one, zero_sub] at hF
  linarith

/-- Acemoglu, Exercise 7.6 with log utility (`u'(c) = 1/c`): the Euler rule of Example 7.1,
`e^{−ρt}/ĉ(t) = rλ(0)e^{−rt}`, gives `ĉ(t) = ĉ(0) e^{(r−ρ)t}`. -/
theorem exercise_7_6_log_rule {ρ r lam0 : ℝ} {c : ℝ → ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t)
    (heul : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-ρ * t) * (c t)⁻¹ = r * lam0 * Real.exp (-r * t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, c t = c 0 * Real.exp ((r - ρ) * t) := by
  intro t ht
  have h0 := heul 0 ⟨le_rfl, zero_le_one⟩
  have h1 := heul t ht
  have hc0 := hc 0 ⟨le_rfl, zero_le_one⟩
  have hct := hc t ht
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at h0
  have hk : r * lam0 = (c 0)⁻¹ := h0.symm
  rw [hk] at h1
  have hE : Real.exp ((r - ρ) * t) = Real.exp (-ρ * t) * (Real.exp (-r * t))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [hE]
  field_simp at h1 ⊢
  linarith

/-- Acemoglu, **Exercise 7.6 (1)**, MS p. 302, with log utility: if `ĉ(t) = c₀ e^{(r−ρ)t}`
and the budget holds with `a(1) = 0`, then
`c₀ = ρ (a(0) + ∫_0^1 r e^{−rt} w(t) dt) / (r (1 − e^{−ρ}))`; with a constant wage the
present value is `w (1 − e^{−r})` (`exercise_7_6_const_wage`). (Printed in terms of `β`, a
discrete-time symbol; here `ρ`.) -/
theorem exercise_7_6 {ρ r c0 : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) {a c w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (r * (a t + w t - c t)) (Icc 0 1) t)
    (ha1 : a 1 = 0) (hcf : ∀ t ∈ Icc (0 : ℝ) 1, c t = c0 * Real.exp ((r - ρ) * t)) :
    c0 = ρ * (a 0 + ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w t) /
      (r * (1 - Real.exp (-ρ))) := by
  have hcc : ContinuousOn c (Icc 0 1) :=
    ContinuousOn.congr (f := fun t => c0 * Real.exp ((r - ρ) * t)) (by fun_prop) hcf
  have hb := exercise_7_6_budget hcc hw ha ha1
  have hl : ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * c t =
      r * c0 * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hcf t ht]
    have : Real.exp (-r * t) * Real.exp ((r - ρ) * t) = Real.exp (-ρ * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring
  rw [hl, exercise_7_6_integral_exp hρ] at hb
  have hne : 1 - Real.exp (-ρ) ≠ 0 := by
    intro h
    have : Real.exp (-ρ) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hρ (by linarith [Real.exp_injective this])
  rw [eq_div_iff (mul_ne_zero hr hne), ← hb]
  field_simp

/-- The present value of a constant wage: `∫_0^1 r e^{−rt} w dt = w (1 − e^{−r})`. -/
theorem exercise_7_6_const_wage (r w : ℝ) :
    ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w = w * (1 - Real.exp (-r)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -w * Real.exp (-r * t))
      (r * Real.exp (-r * t) * w) t := by
    intro t _
    have h : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    convert h.const_mul (-w) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => r * Real.exp (-r * t) * w).intervalIntegrable 0 1)]
  simp
  ring

/-- Acemoglu, **Exercise 7.6 (2)**: for `r, ρ > 0`, initial consumption is strictly increasing
in initial assets (by `ρ/(r(1 − e^{−ρ})) > 0` per unit), and the whole path
`c(t) = c₀ e^{(r−ρ)t}` shifts up proportionally. -/
theorem exercise_7_6_assets {ρ r a0 a0' P : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h : a0 < a0') :
    ρ * (a0 + P) / (r * (1 - Real.exp (-ρ))) < ρ * (a0' + P) / (r * (1 - Real.exp (-ρ))) ∧
    ∀ t : ℝ, ρ * (a0 + P) / (r * (1 - Real.exp (-ρ))) * Real.exp ((r - ρ) * t) <
      ρ * (a0' + P) / (r * (1 - Real.exp (-ρ))) * Real.exp ((r - ρ) * t) := by
  have hpos : 0 < r * (1 - Real.exp (-ρ)) := by
    have : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have h1 : ρ * (a0 + P) / (r * (1 - Real.exp (-ρ))) <
      ρ * (a0' + P) / (r * (1 - Real.exp (-ρ))) :=
    div_lt_div_of_pos_right (by nlinarith) hpos
  exact ⟨h1, fun t => mul_lt_mul_of_pos_right h1 (Real.exp_pos _)⟩

/-- Acemoglu, **Exercise 7.6 (3)**: with a time-varying wage `w(t)`, consumption depends on
labour income only through its present value `∫_0^1 r e^{−rt} w(t) dt`: two wage profiles with
the same present value give the same initial consumption, hence the same consumption path. -/
theorem exercise_7_6_wage_profile {ρ r c0 c0' : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0)
    {a a' c c' w w' : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) (hw' : ContinuousOn w' (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (r * (a t + w t - c t)) (Icc 0 1) t)
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a' (r * (a' t + w' t - c' t)) (Icc 0 1) t)
    (ha1 : a 1 = 0) (ha1' : a' 1 = 0) (h0 : a 0 = a' 0)
    (hcf : ∀ t ∈ Icc (0 : ℝ) 1, c t = c0 * Real.exp ((r - ρ) * t))
    (hcf' : ∀ t ∈ Icc (0 : ℝ) 1, c' t = c0' * Real.exp ((r - ρ) * t))
    (hPV : ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w t =
      ∫ t in (0 : ℝ)..1, r * Real.exp (-r * t) * w' t) :
    ∀ t ∈ Icc (0 : ℝ) 1, c t = c' t := by
  have e1 := exercise_7_6 hρ hr hw ha ha1 hcf
  have e2 := exercise_7_6 hρ hr hw' ha' ha1' hcf'
  intro t ht
  rw [hcf t ht, hcf' t ht, e1, e2, h0, hPV]

/-- **Exercise 7.2 as printed is false** (no concavity): for `max ∫_0^1 (xy − (y² − 1)²) dt`,
`ẋ = 0`, `x(0) = 0`, `Y = ℝ`, the pair `x̂ = 0`, `ŷ = 1` is optimal (with `λ̇ = −y`,
`λ(1) = 0`), but the maximized Hamiltonian `M(x) = sup_y (xy − (y² − 1)²) ≥ |x|` with
`M(0) = 0` has a kink at `x̂ = 0`: it is not differentiable there. -/
theorem exercise_7_2_printed_false :
    (∀ x y, finiteHorizon_Admissible (fun _ _ _ => (0 : ℝ)) (fun _ => univ) 0 1 x y →
      ContinuousOn y (Icc 0 1) →
      finiteHorizon_W (fun _ x y => x * y - (y ^ 2 - 1) ^ 2) 1 x y ≤
        finiteHorizon_W (fun _ x y => x * y - (y ^ 2 - 1) ^ 2) 1 (fun _ => 0) (fun _ => 1)) ∧
    ∀ M : ℝ → ℝ, (∀ u, IsLUB ((fun v => u * v - (v ^ 2 - 1) ^ 2) '' univ) (M u)) →
      ¬ DifferentiableAt ℝ M 0 := by
  refine ⟨fun x y hxy hy => ?_, fun M hM hdiff => ?_⟩
  · have hx0 : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
      have := constant_of_has_deriv_right_zero
        (fun t ht => (hxy.2.1 t ht).continuousWithinAt)
        (fun t ht => (hxy.2.1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      intro t ht
      rw [this t ht, hxy.1]
    have hxc : ContinuousOn x (Icc 0 1) := fun t ht => (hxy.2.1 t ht).continuousWithinAt
    have hint : IntervalIntegrable (fun t => x t * y t - (y t ^ 2 - 1) ^ 2) volume 0 1 :=
      ((hxc.mul hy).sub
        ((hy.pow 2).sub continuousOn_const |>.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have := intervalIntegral.integral_mono_on zero_le_one hint
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
        rw [hx0 t ht, zero_mul, zero_sub]
        exact neg_nonpos.2 (sq_nonneg _)
    simpa [finiteHorizon_W] using this
  · have hge : ∀ u, |u| ≤ M u := by
      intro u
      have h1 := (hM u).1 (mem_image_of_mem _ (mem_univ (1 : ℝ)))
      have h2 := (hM u).1 (mem_image_of_mem _ (mem_univ (-1 : ℝ)))
      rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have hM0 : M 0 = 0 := by
      refine le_antisymm ((hM 0).2 ?_) (by simpa using hge 0)
      rintro _ ⟨v, -, rfl⟩
      simp only [zero_mul, zero_sub]
      exact neg_nonpos.2 (sq_nonneg _)
    have hd := hdiff.hasDerivAt
    have hr := hd.tendsto_slope_zero_right
    have hl := hd.tendsto_slope_zero_left
    have h1 : 1 ≤ deriv M 0 := by
      refine ge_of_tendsto hr (eventually_nhdsWithin_of_forall fun s hs => ?_)
      have hs : 0 < s := hs
      simp only [zero_add, hM0, sub_zero, smul_eq_mul]
      rw [le_inv_mul_iff₀ hs, mul_one]
      have := hge s
      rwa [abs_of_pos hs] at this
    have h2 : deriv M 0 ≤ -1 := by
      refine le_of_tendsto hl (eventually_nhdsWithin_of_forall fun s hs => ?_)
      have hs : s < 0 := hs
      simp only [zero_add, hM0, sub_zero, smul_eq_mul]
      have := hge s
      rw [abs_of_neg hs] at this
      have h3 := mul_le_mul_of_nonpos_left this (inv_lt_zero.2 hs).le
      rw [mul_neg, inv_mul_cancel₀ hs.ne] at h3
      exact h3
    linarith

end Examples

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The infinite-horizon problem: admissibility, value, principle of optimality, HJB

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.1 and §7.3.3, MS pp. 273–283.

The problem (7.28)–(7.30) is to maximise `∫_{t₀}^∞ f(t, x, y)` subject to `ẋ = g(t, x, y)`,
`x(t₀) = x₀` and `lim x(t) ≥ x₁`. In Lean:

* `InfHorizonAdmissible f g t₀ x₀ x₁ x y`: `x(t₀) = x₀`; `x` is continuous on `[t₀, ∞)` and has
  derivative `g(t, x(t), y(t))` at every `t > t₀` outside a countable set (this covers the book's
  piecewise continuous controls, whose kinks are finitely many); `lim x ≥ x₁` in the liminf form
  `infHorizon_LimGe`; `f` and `g` along the path are integrable on bounded intervals; and the
  improper integral `∫_{t₀}^T f` converges as `T → ∞` (the book assumes every admissible pair has
  a finite value, MS p. 274). `infHorizonPayoff` is its limit.
* `InfHorizonOptimal`: admissible with the largest payoff; `infHorizonValue` is the value
  function (7.31), the supremum of the payoffs; `infHorizonValue_eq_of_optimal` is (7.32) at an
  optimum.
* Gluing and tails: `InfHorizonAdmissible.tail`, `InfHorizonAdmissible.glue`.
* Lemma 7.1 (principle of optimality, (7.33)): `lemma_7_1` (the tail of an optimal pair is
  optimal and `V(t₀, x₀) = ∫_{t₀}^{t₁} f + V(t₁, x̂(t₁))`), `lemma_7_1_tail_optimal`;
  `infHorizonValue_along_tendsto_zero`: `V(t, x̂(t)) → 0` along an optimal path.
* Theorem 7.10 (HJB along the optimal path, (7.37)): `theorem_7_10`, whenever `V` is
  differentiable at `(t, x̂(t))`, `ŷ` continuous at `t` and `x̂` differentiable at `t`.
* §7.3.3 (the sketch of Theorem 7.9 under a twice differentiable value function):
  `section_7_3_3_needle` (the limit step: the needle inequality for small `Δt` gives
  `f + V_t + V_x g ≤ 0`), `section_7_3_3_maximum_principle` (with (7.42) this gives the maximum
  principle (7.43)–(7.44)), `section_7_3_3_hy_zero` ((7.34)) and `section_7_3_3_costate`
  ((7.35), from the HJB inequality holding at all states near `x̂(t)`, which is what the book's
  "differentiating (7.42) with respect to x" needs). Instance: `section_7_3_3_instance`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section InfiniteHorizon

/-- Acemoglu, (7.30), MS p. 273: the terminal constraint `lim_{t → ∞} x(t) ≥ x₁`, in the liminf
form (the limit need not exist): for every `ε > 0`, eventually `x(t) ≥ x₁ − ε`. -/
def infHorizon_LimGe (x : ℝ → ℝ) (x1 : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, x1 - ε ≤ x t

/-- Acemoglu, (7.28)–(7.30), MS pp. 273–274: an admissible pair from `(t₀, x₀)`. -/
structure InfHorizonAdmissible (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop where
  init : x t0 = x0
  cont : ContinuousOn x (Ici t0)
  deriv : ∃ S : Set ℝ, S.Countable ∧ ∀ t, t0 < t → t ∉ S → HasDerivAt x (g t (x t) (y t)) t
  limGe : infHorizon_LimGe x x1
  intf : ∀ T, IntervalIntegrable (fun t => f t (x t) (y t)) volume t0 T
  intg : ∀ T, IntervalIntegrable (fun t => g t (x t) (y t)) volume t0 T
  conv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W)

/-- Acemoglu, (7.28), MS p. 273: the payoff `∫_{t₀}^∞ f(t, x(t), y(t)) dt` (an improper
integral, the limit of `∫_{t₀}^T` as `T → ∞`). -/
noncomputable def infHorizonPayoff (f : ℝ → ℝ → ℝ → ℝ) (t0 : ℝ) (x y : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun T => ∫ t in t0..T, f t (x t) (y t))

/-- Acemoglu, MS p. 274: an optimal pair (it reaches the maximal value). -/
def InfHorizonOptimal (f g : ℝ → ℝ → ℝ → ℝ) (t0 x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  InfHorizonAdmissible f g t0 x0 x1 x y ∧
    ∀ x' y', InfHorizonAdmissible f g t0 x0 x1 x' y' →
      infHorizonPayoff f t0 x' y' ≤ infHorizonPayoff f t0 x y

/-- Acemoglu, (7.31), MS p. 274: the value function `V(t₀, x₀)`, the supremum of the payoffs of
the admissible pairs from `(t₀, x₀)`. -/
noncomputable def infHorizonValue (f g : ℝ → ℝ → ℝ → ℝ) (x1 t0 x0 : ℝ) : ℝ :=
  sSup {W | ∃ x y, InfHorizonAdmissible f g t0 x0 x1 x y ∧ infHorizonPayoff f t0 x y = W}

variable {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}

/-- The truncated payoffs converge to the payoff. -/
theorem InfHorizonAdmissible.tendsto_payoff (h : InfHorizonAdmissible f g t0 x0 x1 x y) :
    Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 (infHorizonPayoff f t0 x y)) := by
  obtain ⟨W, hW⟩ := h.conv
  rw [infHorizonPayoff, hW.limUnder_eq]
  exact hW

/-- The payoff is the limit of any convergent sequence of truncations. -/
theorem infHorizonPayoff_eq_of_tendsto {W : ℝ}
    (hW : Tendsto (fun T => ∫ t in t0..T, f t (x t) (y t)) atTop (𝓝 W)) :
    infHorizonPayoff f t0 x y = W := hW.limUnder_eq

/-- Acemoglu, (7.32), MS p. 274: at an optimal pair, the value is the payoff. -/
theorem infHorizonValue_eq_of_optimal (h : InfHorizonOptimal f g t0 x0 x1 x y) :
    infHorizonValue f g x1 t0 x0 = infHorizonPayoff f t0 x y := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, y, h.1, rfl⟩, ?_⟩
  rintro W ⟨x', y', h', rfl⟩
  exact h.2 x' y' h'

/-- Acemoglu, (7.32), MS p. 274: the value bounds every admissible payoff when an optimum
exists. -/
theorem infHorizonValue_ge (h : InfHorizonOptimal f g t0 x0 x1 x y) {x' y' : ℝ → ℝ}
    (h' : InfHorizonAdmissible f g t0 x0 x1 x' y') :
    infHorizonPayoff f t0 x' y' ≤ infHorizonValue f g x1 t0 x0 := by
  rw [infHorizonValue_eq_of_optimal h]
  exact h.2 x' y' h'

/-- Strong measurability near a point, from integrability on every bounded interval. -/
theorem infHorizon_stronglyMeasurableAtFilter {φ : ℝ → ℝ}
    (hφ : ∀ T, IntervalIntegrable φ volume t0 T) (t : ℝ) :
    StronglyMeasurableAtFilter φ (𝓝 t) volume := by
  have hI : IntervalIntegrable φ volume (t - 1) (t + 1) := (hφ (t - 1)).symm.trans (hφ (t + 1))
  refine ⟨Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (hI.1.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable

/-- The tail `(x, y)` restricted to `[t₁, ∞)` of an admissible pair from `(t₀, x₀)` is admissible
from `(t₁, x(t₁))`, and its payoff is the payoff minus `∫_{t₀}^{t₁} f`. -/
theorem InfHorizonAdmissible.tail (h : InfHorizonAdmissible f g t0 x0 x1 x y) {t1 : ℝ}
    (ht : t0 ≤ t1) :
    InfHorizonAdmissible f g t1 (x t1) x1 x y ∧
      infHorizonPayoff f t1 x y =
        infHorizonPayoff f t0 x y - ∫ t in t0..t1, f t (x t) (y t) := by
  have hint : ∀ T, IntervalIntegrable (fun t => f t (x t) (y t)) volume t1 T :=
    fun T => (h.intf t1).symm.trans (h.intf T)
  have heq : ∀ T, ∫ t in t1..T, f t (x t) (y t) =
      (∫ t in t0..T, f t (x t) (y t)) - ∫ t in t0..t1, f t (x t) (y t) := fun T =>
    (intervalIntegral.integral_interval_sub_left (h.intf T) (h.intf t1)).symm
  have hlim : Tendsto (fun T => ∫ t in t1..T, f t (x t) (y t)) atTop
      (𝓝 (infHorizonPayoff f t0 x y - ∫ t in t0..t1, f t (x t) (y t))) := by
    simp_rw [heq]
    exact h.tendsto_payoff.sub_const _
  obtain ⟨S, hS, hd⟩ := h.deriv
  refine ⟨⟨rfl, h.cont.mono (Ici_subset_Ici.2 ht), ⟨S, hS, fun t htt hts => hd t
    (lt_of_le_of_lt ht htt) hts⟩, h.limGe, hint, fun T => (h.intg t1).symm.trans (h.intg T),
    ⟨_, hlim⟩⟩, infHorizonPayoff_eq_of_tendsto hlim⟩

/-- Integrability of a glued path: `φ` along `x̂` up to `t₁`, along `x̃` afterwards. -/
theorem infHorizon_glue_intervalIntegrable (φ : ℝ → ℝ → ℝ → ℝ) {t1 : ℝ} (ht : t0 ≤ t1)
    {xh yh xt yt : ℝ → ℝ}
    (hh : ∀ T, IntervalIntegrable (fun t => φ t (xh t) (yh t)) volume t0 T)
    (htl : ∀ T, IntervalIntegrable (fun t => φ t (xt t) (yt t)) volume t1 T) (T : ℝ) :
    IntervalIntegrable (fun t => φ t (if t ≤ t1 then xh t else xt t)
      (if t ≤ t1 then yh t else yt t)) volume t0 T := by
  have h1 : IntervalIntegrable (fun t => φ t (if t ≤ t1 then xh t else xt t)
      (if t ≤ t1 then yh t else yt t)) volume t0 t1 := by
    refine IntervalIntegrable.congr (fun t htt => ?_) (hh t1)
    rw [uIoc_of_le ht] at htt
    simp [htt.2]
  have h2 : IntervalIntegrable (fun t => φ t (if t ≤ t1 then xh t else xt t)
      (if t ≤ t1 then yh t else yt t)) volume t1 T := by
    rcases le_total t1 T with hT | hT
    · refine IntervalIntegrable.congr (fun t htt => ?_) (htl T)
      rw [uIoc_of_le hT] at htt
      simp [not_le.2 htt.1]
    · refine IntervalIntegrable.congr (fun t htt => ?_) ((hh t1).symm.trans (hh T))
      rw [uIoc_of_ge hT] at htt
      simp [htt.2]
  exact h1.trans h2

/-- Gluing: follow an admissible `(x̂, ŷ)` from `(t₀, x₀)` up to `t₁ ≥ t₀`, then an admissible
`(x̃, ỹ)` from `(t₁, x̂(t₁))`. The result is admissible from `(t₀, x₀)` with payoff
`∫_{t₀}^{t₁} f(x̂, ŷ) + payoff(x̃, ỹ)`. -/
theorem InfHorizonAdmissible.glue {xh yh xt yt : ℝ → ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) {t1 : ℝ} (ht : t0 ≤ t1)
    (htl : InfHorizonAdmissible f g t1 (xh t1) x1 xt yt) :
    InfHorizonAdmissible f g t0 x0 x1 (fun t => if t ≤ t1 then xh t else xt t)
        (fun t => if t ≤ t1 then yh t else yt t) ∧
      infHorizonPayoff f t0 (fun t => if t ≤ t1 then xh t else xt t)
          (fun t => if t ≤ t1 then yh t else yt t) =
        (∫ t in t0..t1, f t (xh t) (yh t)) + infHorizonPayoff f t1 xt yt := by
  set X : ℝ → ℝ := fun t => if t ≤ t1 then xh t else xt t with hX
  set Y : ℝ → ℝ := fun t => if t ≤ t1 then yh t else yt t with hY
  have hint := infHorizon_glue_intervalIntegrable f ht hh.intf htl.intf
  have hconv : ∀ T, t1 ≤ T → ∫ t in t0..T, f t (X t) (Y t) =
      (∫ t in t0..t1, f t (xh t) (yh t)) + ∫ t in t1..T, f t (xt t) (yt t) := by
    intro T hT
    have hiT : IntervalIntegrable (fun t => f t (X t) (Y t)) volume t1 T :=
      (hint t1).symm.trans (hint T)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint t1) hiT]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t htt => ?_)
      rw [uIoc_of_le ht] at htt
      simp [htt.2]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t htt => ?_)
      rw [uIoc_of_le hT] at htt
      simp [not_le.2 htt.1]
  have hlim : Tendsto (fun T => ∫ t in t0..T, f t (X t) (Y t)) atTop
      (𝓝 ((∫ t in t0..t1, f t (xh t) (yh t)) + infHorizonPayoff f t1 xt yt)) := by
    refine Tendsto.congr' ?_ (htl.tendsto_payoff.const_add _)
    filter_upwards [eventually_ge_atTop t1] with T hT
    exact (hconv T hT).symm
  obtain ⟨Sh, hSh, hdh⟩ := hh.deriv
  obtain ⟨St, hSt, hdt⟩ := htl.deriv
  have hcont : ContinuousOn X (Ici t0) := by
    refine ContinuousOn.if (fun t ht' => ?_) ?_ ?_
    · have hfr : frontier {a : ℝ | a ≤ t1} = {t1} := frontier_Iic
      rw [hfr] at ht'
      rw [ht'.2]
      exact htl.init.symm
    · have hcl : closure {a : ℝ | a ≤ t1} = Iic t1 := closure_Iic t1
      rw [hcl]
      exact hh.cont.mono inter_subset_left
    · have hcl : closure {a : ℝ | ¬a ≤ t1} = Ici t1 := by
        simp only [not_le]
        exact closure_Ioi t1
      rw [hcl]
      exact htl.cont.mono inter_subset_right
  refine ⟨⟨by simp [hX, ht, hh.init], hcont, ⟨Sh ∪ St ∪ {t1}, (hSh.union hSt).union
      (countable_singleton t1), fun t htt hts => ?_⟩, ?_, hint,
      infHorizon_glue_intervalIntegrable g ht hh.intg htl.intg, ⟨_, hlim⟩⟩,
      infHorizonPayoff_eq_of_tendsto hlim⟩
  · simp only [mem_union, mem_singleton_iff, not_or] at hts
    rcases lt_or_gt_of_ne hts.2 with hlt | hgt
    · have hev : X =ᶠ[𝓝 t] xh :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by
          simp [hX, le_of_lt (mem_Iio.1 hs)]
      have hd := (hdh t htt hts.1.1).congr_of_eventuallyEq hev
      simpa [hX, hY, le_of_lt hlt] using hd
    · have hev : X =ᶠ[𝓝 t] xt :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => by
          simp [hX, not_le.2 (mem_Ioi.1 hs)]
      have hd := (hdt t hgt hts.1.2).congr_of_eventuallyEq hev
      simpa [hX, hY, not_le.2 hgt] using hd
  · intro ε hε
    filter_upwards [htl.limGe ε hε, eventually_gt_atTop t1] with t h1 h2
    simpa [hX, not_le.2 h2] using h1

/-- Acemoglu, Lemma 7.1 (principle of optimality), MS p. 275: the tail from `t₁ ≥ t₀` of an
optimal pair is optimal from `(t₁, x̂(t₁))`. -/
theorem lemma_7_1_tail_optimal (h : InfHorizonOptimal f g t0 x0 x1 x y) {t1 : ℝ}
    (ht : t0 ≤ t1) : InfHorizonOptimal f g t1 (x t1) x1 x y := by
  obtain ⟨htail, hpay⟩ := h.1.tail ht
  refine ⟨htail, fun x' y' h' => ?_⟩
  obtain ⟨hg, hgpay⟩ := h.1.glue ht h'
  have := h.2 _ _ hg
  rw [hgpay] at this
  rw [hpay]
  linarith

/-- Acemoglu, Lemma 7.1 (principle of optimality), (7.33), MS p. 275:
`V(t₀, x₀) = ∫_{t₀}^{t₁} f(t, x̂, ŷ) dt + V(t₁, x̂(t₁))` for all `t₁ ≥ t₀`. -/
theorem lemma_7_1 (h : InfHorizonOptimal f g t0 x0 x1 x y) {t1 : ℝ} (ht : t0 ≤ t1) :
    infHorizonValue f g x1 t0 x0 =
      (∫ t in t0..t1, f t (x t) (y t)) + infHorizonValue f g x1 t1 (x t1) := by
  rw [infHorizonValue_eq_of_optimal h, infHorizonValue_eq_of_optimal (lemma_7_1_tail_optimal h ht),
    (h.1.tail ht).2]
  ring

/-- Along an optimal path, `V(t, x̂(t)) → 0` as `t → ∞` (the tails of a convergent integral). -/
theorem infHorizonValue_along_tendsto_zero (h : InfHorizonOptimal f g t0 x0 x1 x y) :
    Tendsto (fun t => infHorizonValue f g x1 t (x t)) atTop (𝓝 0) := by
  have hev : ∀ᶠ t in atTop, infHorizonValue f g x1 t (x t) =
      infHorizonPayoff f t0 x y - ∫ s in t0..t, f s (x s) (y s) := by
    filter_upwards [eventually_ge_atTop t0] with t ht
    linarith [lemma_7_1 h ht, infHorizonValue_eq_of_optimal h]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have := h.1.tendsto_payoff.const_sub (infHorizonPayoff f t0 x y)
  simpa using this

/-- Acemoglu, Theorem 7.10 (Hamilton–Jacobi–Bellman equation along the optimal path), (7.37),
MS p. 277. Let `(x̂, ŷ)` be optimal from `(t₀, x₀)` and `t > t₀` a date at which `x̂` has
derivative `g(t, x̂(t), ŷ(t))`, the payoff flow is continuous, and `V` is (Fréchet) differentiable
at `(t, x̂(t))` with derivative `L`. Then
`f(t, x̂, ŷ) + V_t + V_x · g(t, x̂, ŷ) = 0` with `V_t = L(1, 0)`, `V_x = L(0, 1)`. -/
theorem theorem_7_10 (h : InfHorizonOptimal f g t0 x0 x1 x y) {t : ℝ} (ht : t0 < t)
    (hx : HasDerivAt x (g t (x t) (y t)) t)
    (hfc : ContinuousAt (fun s => f s (x s) (y s)) t) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => infHorizonValue f g x1 p.1 p.2) L (t, x t)) :
    f t (x t) (y t) + L (1, 0) + L (0, 1) * g t (x t) (y t) = 0 := by
  have hpath : HasDerivAt (fun s => (s, x s)) ((1 : ℝ), g t (x t) (y t)) t :=
    (hasDerivAt_id t).prodMk hx
  have hVs : HasDerivAt (fun s => infHorizonValue f g x1 s (x s))
      (L ((1 : ℝ), g t (x t) (y t))) t := by
    have := hV.comp_hasDerivAt t hpath
    exact this
  have hI : HasDerivAt (fun s => ∫ r in t0..s, f r (x r) (y r)) (f t (x t) (y t)) t :=
    intervalIntegral.integral_hasDerivAt_right (h.1.intf t)
      (infHorizon_stronglyMeasurableAtFilter h.1.intf t) hfc
  have hsum := hI.add hVs
  have hconst : (fun s => (∫ r in t0..s, f r (x r) (y r)) +
      infHorizonValue f g x1 s (x s)) =ᶠ[𝓝 t] fun _ => infHorizonValue f g x1 t0 x0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
      (lemma_7_1 h (le_of_lt (mem_Ioi.1 hs))).symm
  have h0 := (hasDerivAt_const t (infHorizonValue f g x1 t0 x0)).congr_of_eventuallyEq hconst
  have huniq := hsum.unique h0
  have hL : L ((1 : ℝ), g t (x t) (y t)) = L (1, 0) + L (0, 1) * g t (x t) (y t) := by
    have : ((1 : ℝ), g t (x t) (y t)) = (1, 0) + g t (x t) (y t) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hL] at huniq
  linarith

/-- Acemoglu, §7.3.3, sketch proof of Theorem 7.9, MS pp. 281–282, the limit step. Suppose the
needle path `ξ` (control `δ` from date `t` and state `ξ(t)`) satisfies the dynamic-programming
inequality `∫_t^{t+Δ} f(s, ξ, δ) ds + V(t + Δ, ξ(t + Δ)) ≤ V(t, ξ(t))` for all small `Δ > 0`, `ξ`
has derivative `g(t, ξ(t), δ)` at `t`, the needle flow is continuous at `t` and integrable near
it, and `V` is differentiable at `(t, ξ(t))` with derivative `L`. Then
`f(t, ξ(t), δ) + V_t + V_x g(t, ξ(t), δ) ≤ 0`. -/
theorem section_7_3_3_needle {V : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t δ ε : ℝ} (hε : 0 < ε)
    (hξ : HasDerivAt ξ (g t (ξ t) δ) t)
    (hfc : ContinuousAt (fun s => f s (ξ s) δ) t)
    (hfi : ∀ T, IntervalIntegrable (fun s => f s (ξ s) δ) volume t T)
    {L : ℝ × ℝ →L[ℝ] ℝ} (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (t, ξ t))
    (hdp : ∀ Δ, 0 < Δ → Δ < ε →
      (∫ s in t..t + Δ, f s (ξ s) δ) + V (t + Δ) (ξ (t + Δ)) ≤ V t (ξ t)) :
    f t (ξ t) δ + L (1, 0) + L (0, 1) * g t (ξ t) δ ≤ 0 := by
  set ψ : ℝ → ℝ := fun s => (∫ r in t..s, f r (ξ r) δ) + V s (ξ s) - V t (ξ t) with hψ
  have hpath : HasDerivAt (fun s => (s, ξ s)) ((1 : ℝ), g t (ξ t) δ) t :=
    (hasDerivAt_id t).prodMk hξ
  have hVs : HasDerivAt (fun s => V s (ξ s)) (L ((1 : ℝ), g t (ξ t) δ)) t := by
    have := hV.comp_hasDerivAt t hpath
    exact this
  have hI : HasDerivAt (fun s => ∫ r in t..s, f r (ξ r) δ) (f t (ξ t) δ) t :=
    intervalIntegral.integral_hasDerivAt_right (hfi t)
      (infHorizon_stronglyMeasurableAtFilter hfi t) hfc
  have hψd : HasDerivAt ψ (f t (ξ t) δ + L ((1 : ℝ), g t (ξ t) δ)) t :=
    (hI.add hVs).sub_const _
  have hψt : ψ t = 0 := by simp [hψ]
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).1
    hψd.hasDerivWithinAt
  have hle : f t (ξ t) δ + L ((1 : ℝ), g t (ξ t) δ) ≤ 0 := by
    refine le_of_tendsto hslope ?_
    have hmem : Ioo t (t + ε) ∈ 𝓝[Ioi t] t := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with s hs
    rw [slope_def_field, hψt, sub_zero]
    have hΔ := hdp (s - t) (by linarith [hs.1]) (by linarith [hs.2])
    simp only [add_sub_cancel] at hΔ
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hs.1])
    simp only [hψ]
    linarith
  have hL : L ((1 : ℝ), g t (ξ t) δ) = L (1, 0) + L (0, 1) * g t (ξ t) δ := by
    have : ((1 : ℝ), g t (ξ t) δ) = (1, 0) + g t (ξ t) δ • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hL] at hle
  linarith

/-- Acemoglu, §7.3.3, (7.42)–(7.44), MS p. 282: with the HJB inequality `f + V_t + V_x g ≤ 0` at
every control `δ` (from `section_7_3_3_needle`) and the HJB equality (7.42) at `ŷ(t)`, the
costate `λ(t) = V_x(t, x̂(t))` (7.44) makes `ŷ(t)` maximise the Hamiltonian (7.43). -/
theorem section_7_3_3_maximum_principle {t xh yh Vt Vx : ℝ}
    (hineq : ∀ δ, f t xh δ + Vt + Vx * g t xh δ ≤ 0)
    (heq : f t xh yh + Vt + Vx * g t xh yh = 0) (δ : ℝ) :
    f t xh δ + Vx * g t xh δ ≤ f t xh yh + Vx * g t xh yh := by
  linarith [hineq δ]

/-- Acemoglu, §7.3.3, MS p. 282, (7.34): an interior maximiser of the Hamiltonian in `y` has
`H_y = 0`. -/
theorem section_7_3_3_hy_zero {t xh yh lam Hy : ℝ}
    (hmax : ∀ δ, f t xh δ + lam * g t xh δ ≤ f t xh yh + lam * g t xh yh)
    (hHy : HasDerivAt (fun δ => f t xh δ + lam * g t xh δ) Hy yh) : Hy = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hHy

/-- Acemoglu, §7.3.3, MS pp. 282–283, (7.35), under the book's assumption that `V` is twice
differentiable. `Vt`, `Vx : ℝ → ℝ → ℝ` are the first partial derivatives of `V`. Suppose the HJB
inequality `f(t, x, ŷ(t)) + V_t(t, x) + V_x(t, x) g(t, x, ŷ(t)) ≤ 0` holds at every state `x`
(the needle inequality from every state, `section_7_3_3_needle`) with equality at `x̂(t)` (7.42).
Let `f`, `g`, `V_t(t, ·)` have `x`-derivatives `fx`, `gx`, `Vtx` at `x̂(t)`, and `V_x` be
differentiable at `(t, x̂(t))` with `∂_x V_x = Vxx` and `∂_t V_x = Vtx` (symmetry of the mixed
partials of a `C²` function). Then `λ(s) = V_x(s, x̂(s))` satisfies `λ̇ = −(f_x + λ g_x)`. (The
book differentiates (7.42) along the path; the step needs the inequality at nearby states.) -/
theorem section_7_3_3_costate {Vt Vx : ℝ → ℝ → ℝ} {t : ℝ} {xh yh : ℝ → ℝ}
    {fx gx Vtx Vxx : ℝ}
    (hineq : ∀ z, f t z (yh t) + Vt t z + Vx t z * g t z (yh t) ≤ 0)
    (heq : f t (xh t) (yh t) + Vt t (xh t) + Vx t (xh t) * g t (xh t) (yh t) = 0)
    (hf : HasDerivAt (fun z => f t z (yh t)) fx (xh t))
    (hg : HasDerivAt (fun z => g t z (yh t)) gx (xh t))
    (hVt : HasDerivAt (fun z => Vt t z) Vtx (xh t))
    {L : ℝ × ℝ →L[ℝ] ℝ} (hVx : HasFDerivAt (fun p : ℝ × ℝ => Vx p.1 p.2) L (t, xh t))
    (hVxx : L (0, 1) = Vxx) (hsymm : L (1, 0) = Vtx)
    (hx : HasDerivAt xh (g t (xh t) (yh t)) t) :
    HasDerivAt (fun s => Vx s (xh s)) (-(fx + Vx t (xh t) * gx)) t := by
  have hVxz : HasDerivAt (fun z => Vx t z) Vxx (xh t) := by
    have hp : HasDerivAt (fun z => (t, z)) ((0 : ℝ), (1 : ℝ)) (xh t) :=
      (hasDerivAt_const (xh t) t).prodMk (hasDerivAt_id (xh t))
    have := hVx.comp_hasDerivAt (xh t) hp
    rw [hVxx] at this
    exact this
  have hΦ : HasDerivAt (fun z => f t z (yh t) + Vt t z + Vx t z * g t z (yh t))
      (fx + Vtx + (Vxx * g t (xh t) (yh t) + Vx t (xh t) * gx)) (xh t) :=
    (hf.add hVt).add (hVxz.mul hg)
  have hzero := IsLocalMax.hasDerivAt_eq_zero (a := xh t)
    (Eventually.of_forall fun z => by rw [heq]; exact hineq z) hΦ
  have hpath : HasDerivAt (fun s => (s, xh s)) ((1 : ℝ), g t (xh t) (yh t)) t :=
    (hasDerivAt_id t).prodMk hx
  have hd := hVx.comp_hasDerivAt t hpath
  have hL : L ((1 : ℝ), g t (xh t) (yh t)) = Vtx + Vxx * g t (xh t) (yh t) := by
    have : ((1 : ℝ), g t (xh t) (yh t)) = (1, 0) + g t (xh t) (yh t) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [this, map_add, map_smul, smul_eq_mul, hsymm, hVxx, mul_comm]
  rw [hL] at hd
  have hval : -(fx + Vx t (xh t) * gx) = Vtx + Vxx * g t (xh t) (yh t) := by linarith
  rw [hval]
  exact hd

/-- §7.3.3 non-vacuity instance: for `f = −y²`, `g = y` with value function `V ≡ 0`, the
hypotheses of `section_7_3_3_costate` hold at `x̂ = ŷ = 0` (and give `λ̇ = 0`). -/
theorem section_7_3_3_instance (t : ℝ) :
    HasDerivAt (fun s => (fun _ _ => (0 : ℝ)) s ((fun _ => (0 : ℝ)) s)) (-(0 + 0 * 0)) t :=
  section_7_3_3_costate (f := fun _ _ v => -v ^ 2) (g := fun _ _ v => v)
    (Vt := fun _ _ => 0) (Vx := fun _ _ => 0) (xh := fun _ => 0) (yh := fun _ => 0)
    (L := 0) (fun z => by simp) (by simp) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (by simpa using hasFDerivAt_const (0 : ℝ) (t, (0 : ℝ))) rfl rfl
    (by simpa using hasDerivAt_const t (0 : ℝ))

end InfiniteHorizon

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Infinite-horizon necessity: Theorems 7.9 and 7.13, Example 7.2, Exercise 7.20

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.1 and §7.4, MS pp. 276–285, and
Exercise 7.20 (MS p. 305).

* Theorem 7.9 (infinite-horizon maximum principle) is false as printed: it omits the abnormal
  multiplier `λ₀`. For `f = w(t) y`, `g = −y²`, `x₀ = 0`, `lim x ≥ 0` only `y = 0` is admissible
  (`infHorizon_abnormal_payoff`, `infHorizon_abnormal_optimal`), and
  `H_y = w(t) − 2λ·0 = w(t) ≠ 0`: `theorem_7_9_printed_false`. The corrected statement (Halkin
  1974) carries `λ₀ ≥ 0`, `(λ₀, λ(t₀)) ≠ 0`: `InfHorizonMaxPrincipleMult`, with an abnormal
  instance `theorem_7_9_abnormal_instance` (where necessarily `λ₀ = 0`,
  `theorem_7_9_abnormal_lam0_zero`) and a normal one `theorem_7_9_normal_instance`. The general
  proof (needle variations on `[0, ∞)`) is deferred (decision 6); §7.3.3 gives the book's sketch
  under a twice differentiable value function (`InfiniteHorizon`).
* Theorem 7.13 (`lim H = 0`) is false as printed: `theorem_7_13_printed_false`, with
  `f = a(t) − y²`, `g = y`, `a(t) = sin(eᵗ)e⁻ᵗ − cos(eᵗ)`: `ŷ = 0`, `λ = 0`, `V(t, 0) → 0`, yet
  `H(t) = a(t)` equals `−1` at `t = log(2πn)`. What the book's proof does show: along the path
  `H(t) = −V_t(t, x̂(t))` whenever `V` is differentiable there (`theorem_7_13_hamiltonian_eq`), so
  `H → 0` exactly when `V_t(t, x̂(t)) → 0` (`theorem_7_13_iff`); the existence of `lim V` does not
  give that. For discounted problems see `theorem_7_14_tvc_7_55` (`Discounted`).
* Example 7.2 and Exercise 7.20 (undiscounted growth): the golden rule maximises steady-state
  consumption (`example_7_2_golden_rule`, reusing RamseyCassKoopmans), and along any path with
  `c → c*`, `k → k*` and `λ = u'(c)`: `λ → u'(c*) > 0` (so `lim λ = 0`, (7.38), fails),
  `λk → u'(c*)k* ≠ 0` (Exercise 7.20(3)) and `H → 0`: `exercise_7_20`, `example_7_2`. That the
  optimal path has `c → c*` is asserted by the book and not formalised.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section InfHorizonNecessity

/-- The abnormal problem `f = w(t) y`, `g = −y²`, `x(0) = 0`, `lim x ≥ 0`: every admissible pair
has `x ≡ 0`, `y = 0` almost everywhere and payoff `0`. -/
theorem infHorizon_abnormal_payoff {w : ℝ → ℝ} {x y : ℝ → ℝ}
    (hc : InfHorizonAdmissible (fun t _ v => w t * v) (fun _ _ v => -v ^ 2) 0 0 0 x y) :
    (∀ t, 0 ≤ t → x t = 0) ∧ infHorizonPayoff (fun t _ v => w t * v) 0 x y = 0 := by
  obtain ⟨S, hS, hd⟩ := hc.deriv
  have hanti : ∀ s t, 0 ≤ s → s ≤ t → x t ≤ x s := by
    intro s t hs hst
    have hsub : uIcc s t ⊆ Ici 0 := by
      rw [uIcc_of_le hst]
      exact fun u hu => le_trans hs hu.1
    have hint : IntervalIntegrable (fun u => -y u ^ 2) volume s t :=
      (hc.intg s).symm.trans (hc.intg t)
    have hFTC := integral_eq_of_hasDerivAt_off_countable x (fun u => -y u ^ 2) hS
      (hc.cont.mono hsub) (fun u hu => by
        rw [min_eq_left hst, max_eq_right hst] at hu
        exact hd u (lt_of_le_of_lt hs hu.1.1) hu.2) hint
    have := infHorizon_integral_nonpos (δ := fun u => -y u ^ 2) hst countable_empty
      fun u _ _ => by
        have := sq_nonneg (y u)
        linarith
    linarith
  have hzero : ∀ t, 0 ≤ t → x t = 0 := by
    intro t ht
    have hle : x t ≤ 0 := by have := hanti 0 t le_rfl ht; rwa [hc.init] at this
    by_contra hne
    have hlt : x t < 0 := lt_of_le_of_ne hle hne
    obtain ⟨u, hu1, hu2⟩ := ((hc.limGe (-x t / 2) (by linarith)).and
      (eventually_ge_atTop t)).exists
    have := hanti t u ht hu2
    linarith
  refine ⟨hzero, infHorizonPayoff_eq_of_tendsto (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hy : ∀ t, 0 < t → t ∉ S → y t = 0 := by
    intro t ht hts
    have hev : x =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => hzero s (le_of_lt hs)
    have h1 := (hd t ht hts).congr_of_eventuallyEq hev.symm
    have h2 := (hasDerivAt_const t (0 : ℝ)).unique h1
    have : y t ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
  · simp
  filter_upwards [hS.ae_notMem volume] with t hts ht
  rw [uIoc_of_le hT] at ht
  simp [hy t ht.1 hts]

/-- The abnormal problem: `(x̂, ŷ) = (0, 0)` is optimal. -/
theorem infHorizon_abnormal_optimal {w : ℝ → ℝ} (hw : Continuous w) :
    InfHorizonOptimal (fun t _ v => w t * v) (fun _ _ v => -v ^ 2) 0 0 0 (fun _ => 0)
      (fun _ => 0) := by
  have hadm : InfHorizonAdmissible (fun t _ v => w t * v) (fun _ _ v => -v ^ 2) 0 0 0
      (fun _ => 0) (fun _ => 0) :=
    InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)) (by fun_prop) (by fun_prop)
      (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, by simp⟩
  refine ⟨hadm, fun x y hc => ?_⟩
  rw [(infHorizon_abnormal_payoff hc).2, (infHorizon_abnormal_payoff hadm).2]

/-- Acemoglu, Theorem 7.9 (infinite-horizon maximum principle) as printed, MS p. 276: for `C¹`
`f`, `g` (with partial derivatives `fx`, `fy`, `gx`, `gy`), an optimal pair from `(0, x₀)` with
continuous control admits a costate with the maximum principle, (7.34) and (7.35). -/
def printedTheorem_7_9 : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
    (∀ t z v, HasDerivAt (fun z => f t z v) (fx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => f t z v) (fy t z v) v) →
    (∀ t z v, HasDerivAt (fun z => g t z v) (gx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => g t z v) (gy t z v) v) →
    InfHorizonOptimal f g 0 x0 x1 xh yh → Continuous yh →
    ∃ lam : ℝ → ℝ,
      (∀ t, 0 ≤ t → ∀ v, f t (xh t) v + lam t * g t (xh t) v ≤
        f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) ∧
      (∀ t, 0 ≤ t → fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt lam (-(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t)

/-- `−v²` has derivative `−2v`. -/
theorem infHorizon_hasDerivAt_neg_sq (v : ℝ) : HasDerivAt (fun v : ℝ => -v ^ 2) (-(2 * v)) v := by
  convert (hasDerivAt_pow 2 v).fun_neg using 1
  ring

/-- Acemoglu, Theorem 7.9, MS p. 276: false as printed (the abnormal case). For `f = y`,
`g = −y²`, `x(0) = 0`, `lim x ≥ 0`, the only admissible control is `0`, which is optimal, but
`H_y = 1 − 2λ·0 = 1 ≠ 0` for every costate. -/
theorem theorem_7_9_printed_false : ¬ printedTheorem_7_9 := by
  intro h
  obtain ⟨lam, -, h734, -⟩ := h (fun _ _ v => v) (fun _ _ v => -v ^ 2) (fun _ _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ v => -(2 * v)) 0 0 (fun _ => 0) (fun _ => 0)
    (by fun_prop) (by fun_prop) (fun _ z _ => hasDerivAt_const z _)
    (fun _ _ v => hasDerivAt_id' v) (fun _ z _ => hasDerivAt_const z _)
    (fun _ _ v => infHorizon_hasDerivAt_neg_sq v)
    (by simpa using infHorizon_abnormal_optimal (w := fun _ => 1) continuous_const)
    continuous_const
  have := h734 0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.9 corrected (Halkin 1974): the maximum principle with a multiplier
`λ₀ ≥ 0` on the payoff, `(λ₀, λ(t₀)) ≠ 0`, the maximum condition, `λ₀f_y + λg_y = 0` and
`λ̇ = −(λ₀f_x + λg_x)` along `(x̂, ŷ)`. The general theorem (every optimal pair with continuous
control satisfies it) is deferred (decision 6). -/
def InfHorizonMaxPrincipleMult (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (t0 : ℝ) (xh yh : ℝ → ℝ) :
    Prop :=
  ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam t0 ≠ 0) ∧
    (∀ t, t0 ≤ t → ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
      lam0 * f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) ∧
    (∀ t, t0 ≤ t → lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
    (∀ t, t0 ≤ t →
      HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t)

/-- Theorem 7.9 corrected, abnormal instance: the counterexample satisfies the multiplier form
with `λ₀ = 0`, `λ = 1`. -/
theorem theorem_7_9_abnormal_instance :
    InfHorizonMaxPrincipleMult (fun _ _ v => v) (fun _ _ v => -v ^ 2) (fun _ _ _ => 0)
      (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ v => -(2 * v)) 0 (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun _ => 1, le_rfl, Or.inr one_ne_zero, fun _ _ v => by nlinarith [sq_nonneg v],
    fun _ _ => by norm_num, fun t _ => by simpa using hasDerivAt_const t (1 : ℝ)⟩

/-- In the abnormal counterexample every multiplier pair has `λ₀ = 0`. -/
theorem theorem_7_9_abnormal_lam0_zero {lam0 : ℝ} {lam : ℝ → ℝ}
    (h734 : ∀ t, 0 ≤ t → lam0 * (1 : ℝ) + lam t * (-(2 * 0)) = 0) : lam0 = 0 := by
  have := h734 0 le_rfl
  linarith

/-- Theorem 7.9 corrected, normal instance: `f = −y²`, `g = y`, `x₀ = 0`, `lim x ≥ 0`, with
`(x̂, ŷ) = (0, 0)` optimal, `λ₀ = 1`, `λ = 0`. -/
theorem theorem_7_9_normal_instance :
    InfHorizonOptimal (fun _ _ v => -v ^ 2) (fun _ _ v => v) 0 0 0 (fun _ => 0) (fun _ => 0) ∧
    InfHorizonMaxPrincipleMult (fun _ _ v => -v ^ 2) (fun _ _ v => v) (fun _ _ _ => 0)
      (fun _ _ v => -(2 * v)) (fun _ _ _ => 0) (fun _ _ _ => 1) 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)) (by fun_prop) (by fun_prop)
      (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, by simp⟩, fun x y hc => ?_⟩,
    ⟨1, fun _ => 0, zero_le_one, Or.inl one_ne_zero, fun _ _ v => by nlinarith [sq_nonneg v],
      fun _ _ => by norm_num, fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)⟩⟩
  have h0 : infHorizonPayoff (fun _ _ v => -v ^ 2) 0 (fun _ => (0 : ℝ)) (fun _ => 0) = 0 :=
    infHorizonPayoff_eq_of_tendsto (by simp)
  rw [h0]
  refine le_of_tendsto hc.tendsto_payoff ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have := infHorizon_integral_nonpos (δ := fun t => -y t ^ 2) hT countable_empty
    fun t _ _ => by nlinarith [sq_nonneg (y t)]
  exact this

/-- The flow of the Theorem 7.13 counterexample: `a(t) = sin(eᵗ)e⁻ᵗ − cos(eᵗ)`. -/
noncomputable def infHorizonSpike (t : ℝ) : ℝ :=
  Real.sin (Real.exp t) * Real.exp (-t) - Real.cos (Real.exp t)

/-- `b(t) = sin(eᵗ)e⁻ᵗ` has derivative `−a(t)`. -/
theorem infHorizonSpike_antideriv (t : ℝ) :
    HasDerivAt (fun s => Real.sin (Real.exp s) * Real.exp (-s)) (-infHorizonSpike t) t := by
  have h1 := ((Real.hasDerivAt_exp t).sin).mul ((hasDerivAt_neg t).exp)
  convert h1 using 1
  simp only [infHorizonSpike]
  have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -(Real.cos (Real.exp t)) * this

/-- `∫_s^T a = b(s) − b(T)`. -/
theorem infHorizonSpike_integral (s T : ℝ) :
    ∫ t in s..T, infHorizonSpike t =
      Real.sin (Real.exp s) * Real.exp (-s) - Real.sin (Real.exp T) * Real.exp (-T) := by
  have hc : Continuous infHorizonSpike := by unfold infHorizonSpike; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => infHorizonSpike_antideriv t)
    (hc.neg.intervalIntegrable s T)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- `b(T) = sin(e^T)e^{−T} → 0`. -/
theorem infHorizonSpike_tail_tendsto :
    Tendsto (fun T => Real.sin (Real.exp T) * Real.exp (-T)) atTop (𝓝 0) := by
  have he : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  refine squeeze_zero_norm (fun T => ?_) he
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)

/-- `a(t)` does not tend to `0`: it equals `−1` at `t = log(2πn)`. -/
theorem infHorizonSpike_not_tendsto : ¬ Tendsto infHorizonSpike atTop (𝓝 0) := by
  intro h
  obtain ⟨T, -, hT⟩ := (atTop_basis.tendsto_iff Metric.nhds_basis_ball).1 h (1 / 2)
    (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp T)
  have hpi := Real.pi_gt_three
  have hpos : 0 < 2 * Real.pi * n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (Real.exp_pos T).le hn
    positivity
  have hge : T ≤ Real.log (2 * Real.pi * n) := by
    rw [Real.le_log_iff_exp_le hpos]
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith
    nlinarith [Real.exp_pos T]
  have := hT _ hge
  rw [Metric.mem_ball, dist_zero_right, infHorizonSpike, Real.exp_log hpos] at this
  have hs : Real.sin (2 * Real.pi * n) = 0 := by
    have := Real.sin_nat_mul_pi (2 * n)
    rw [← this]
    push_cast
    ring_nf
  have hc : Real.cos (2 * Real.pi * n) = 1 := by
    rw [← Real.cos_nat_mul_two_pi n]
    ring_nf
  rw [hs, hc] at this
  norm_num at this

/-- Acemoglu, Theorem 7.13 as printed, MS p. 284: under the hypotheses of Theorem 7.9 and the
existence of `lim V(t, x̂(t))`, there is a costate with (7.34)–(7.35) and `lim H = 0` (7.45). -/
def printedTheorem_7_13 : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
    (∀ t z v, HasDerivAt (fun z => f t z v) (fx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => f t z v) (fy t z v) v) →
    (∀ t z v, HasDerivAt (fun z => g t z v) (gx t z v) z) →
    (∀ t z v, HasDerivAt (fun v => g t z v) (gy t z v) v) →
    InfHorizonOptimal f g 0 x0 x1 xh yh → Continuous yh →
    (∃ l, Tendsto (fun t => infHorizonValue f g x1 t (xh t)) atTop (𝓝 l)) →
    ∃ lam : ℝ → ℝ,
      (∀ t, 0 ≤ t → fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt lam (-(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      Tendsto (fun t => f t (xh t) (yh t) + lam t * g t (xh t) (yh t)) atTop (𝓝 0)

/-- The Theorem 7.13 counterexample: `(0, 0)` is optimal for `f = a(t) − y²`, `g = y`,
`x(0) = 0`, `lim x ≥ 0`. -/
theorem theorem_7_13_counterexample_optimal :
    InfHorizonOptimal (fun t _ v => infHorizonSpike t - v ^ 2) (fun _ _ v => v) 0 0 0
      (fun _ => 0) (fun _ => 0) := by
  have hc : Continuous infHorizonSpike := by unfold infHorizonSpike; fun_prop
  have hlimA : Tendsto (fun T => ∫ t in (0 : ℝ)..T, infHorizonSpike t) atTop
      (𝓝 (Real.sin 1)) := by
    simp_rw [infHorizonSpike_integral]
    simpa using infHorizonSpike_tail_tendsto.const_sub (Real.sin (Real.exp 0) * Real.exp (-0))
  have hadm : InfHorizonAdmissible (fun t _ v => infHorizonSpike t - v ^ 2) (fun _ _ v => v) 0 0 0
      (fun _ => 0) (fun _ => 0) :=
    InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)) (by simpa using hc)
      continuous_const (fun ε hε => Eventually.of_forall fun _ => by linarith)
      ⟨_, by simpa using hlimA⟩
  refine ⟨hadm, fun x y hxy => ?_⟩
  rw [infHorizonPayoff_eq_of_tendsto (f := fun t _ v => infHorizonSpike t - v ^ 2)
    (x := fun _ => 0) (y := fun _ => 0) (by simpa using hlimA)]
  refine le_of_tendsto_of_tendsto hxy.tendsto_payoff hlimA ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hi := hxy.intf T
  have hsq : IntervalIntegrable (fun t => y t ^ 2) volume 0 T := by
    have := (hc.intervalIntegrable 0 T).sub hi
    simpa using this
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 T) hsq]
  have : 0 ≤ ∫ t in (0 : ℝ)..T, y t ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg (y t)
  linarith

/-- Acemoglu, Theorem 7.13, MS p. 284: false as printed. In the counterexample `λ` is forced to
be `0` by (7.34), and `H(t) = a(t)` does not tend to `0`, although `lim V(t, x̂(t))` exists. -/
theorem theorem_7_13_printed_false : ¬ printedTheorem_7_13 := by
  intro h
  have hopt := theorem_7_13_counterexample_optimal
  obtain ⟨lam, h734, -, hlim⟩ := h (fun t _ v => infHorizonSpike t - v ^ 2) (fun _ _ v => v)
    (fun _ _ _ => 0) (fun _ _ v => -(2 * v)) (fun _ _ _ => 0) (fun _ _ _ => 1) 0 0
    (fun _ => 0) (fun _ => 0) (by unfold infHorizonSpike; fun_prop) (by fun_prop)
    (fun _ z _ => hasDerivAt_const z _)
    (fun t _ v => by
      have := (infHorizon_hasDerivAt_neg_sq v).const_add (infHorizonSpike t)
      simp only [← sub_eq_add_neg] at this
      exact this)
    (fun _ z _ => hasDerivAt_const z _) (fun _ _ v => hasDerivAt_id' v) hopt continuous_const
    ⟨0, infHorizonValue_along_tendsto_zero hopt⟩
  have hlam : ∀ t, 0 ≤ t → lam t = 0 := fun t ht => by
    have := h734 t ht
    simpa using this
  apply infHorizonSpike_not_tendsto
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [hlam t ht]

/-- What the proof of Theorem 7.13 does show (MS pp. 284–285): where `V` is differentiable at
`(t, x̂(t))` (and the conditions of Theorem 7.10 hold), with `λ(t) = V_x` (7.44), the Hamiltonian
along the optimal path is `H(t) = −V_t(t, x̂(t))` (7.46). -/
theorem theorem_7_13_hamiltonian_eq {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 x y) {t : ℝ} (ht : t0 < t)
    (hx : HasDerivAt x (g t (x t) (y t)) t)
    (hfc : ContinuousAt (fun s => f s (x s) (y s)) t) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => infHorizonValue f g x1 p.1 p.2) L (t, x t)) :
    f t (x t) (y t) + L (0, 1) * g t (x t) (y t) = -L (1, 0) := by
  have := theorem_7_10 h ht hx hfc hV
  linarith

/-- Theorem 7.13 corrected: if the HJB conditions hold at all large dates, then `lim H = 0`
(7.45) holds exactly when `V_t(t, x̂(t)) → 0`; the existence of `lim V(t, x̂(t))` (which always
holds, `infHorizonValue_along_tendsto_zero`) is not enough (`theorem_7_13_printed_false`). -/
theorem theorem_7_13_iff {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 x y) {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hall : ∀ᶠ t in atTop, HasDerivAt x (g t (x t) (y t)) t ∧
      ContinuousAt (fun s => f s (x s) (y s)) t ∧
      HasFDerivAt (fun p : ℝ × ℝ => infHorizonValue f g x1 p.1 p.2) (L t) (t, x t)) :
    Tendsto (fun t => f t (x t) (y t) + L t (0, 1) * g t (x t) (y t)) atTop (𝓝 0) ↔
      Tendsto (fun t => L t (1, 0)) atTop (𝓝 0) := by
  have hev : (fun t => f t (x t) (y t) + L t (0, 1) * g t (x t) (y t)) =ᶠ[atTop]
      fun t => -L t (1, 0) := by
    filter_upwards [hall, eventually_gt_atTop t0] with t ht ht0
    exact theorem_7_13_hamiltonian_eq h ht0 ht.1 ht.2.1 ht.2.2
  rw [tendsto_congr' hev]
  constructor
  · intro h1
    simpa using h1.neg
  · intro h1
    simpa using h1.neg

/-- Acemoglu, Exercise 7.20 (undiscounted optimal growth), MS p. 305, parts (1) and (3), and the
claims of Example 7.2 (MS pp. 283–284). The Hamiltonian is
`H = u(c) − u(c*) + λ(f(k) − c − δk)` with `c* = f(k*) − δk*`. Along any path with `c → c* > 0`,
`k → k* > 0`, `u'` continuous at `c*` with `u'(c*) > 0`, and the first-order condition
`λ = u'(c)`: `λ → u'(c*) > 0`, `λk → u'(c*)k* ≠ 0` (so the standard transversality condition
fails) and, if `u` and `f` are continuous at `c*` and `k*`, `H → 0`. -/
theorem exercise_7_20 {u u' F : ℝ → ℝ} {δ kstar : ℝ} {k c : ℝ → ℝ}
    (hk : Tendsto k atTop (𝓝 kstar)) (hkpos : 0 < kstar)
    (hc : Tendsto c atTop (𝓝 (F kstar - δ * kstar)))
    (hu' : ContinuousAt u' (F kstar - δ * kstar)) (hu'pos : 0 < u' (F kstar - δ * kstar))
    (hu : ContinuousAt u (F kstar - δ * kstar)) (hF : ContinuousAt F kstar) :
    Tendsto (fun t => u' (c t)) atTop (𝓝 (u' (F kstar - δ * kstar))) ∧
      0 < u' (F kstar - δ * kstar) ∧
      Tendsto (fun t => u' (c t) * k t) atTop (𝓝 (u' (F kstar - δ * kstar) * kstar)) ∧
      u' (F kstar - δ * kstar) * kstar ≠ 0 ∧
      Tendsto (fun t => u (c t) - u (F kstar - δ * kstar) +
        u' (c t) * (F (k t) - c t - δ * k t)) atTop (𝓝 0) := by
  have hl : Tendsto (fun t => u' (c t)) atTop (𝓝 (u' (F kstar - δ * kstar))) := hu'.tendsto.comp hc
  refine ⟨hl, hu'pos, hl.mul hk, (mul_pos hu'pos hkpos).ne', ?_⟩
  have h1 : Tendsto (fun t => u (c t) - u (F kstar - δ * kstar)) atTop (𝓝 0) := by
    simpa using (hu.tendsto.comp hc).sub_const (u (F kstar - δ * kstar))
  have h2 : Tendsto (fun t => F (k t) - c t - δ * k t) atTop
      (𝓝 (F kstar - (F kstar - δ * kstar) - δ * kstar)) :=
    ((hF.tendsto.comp hk).sub hc).sub (hk.const_mul δ)
  have h3 := h1.add (hl.mul h2)
  simpa using h3

/-- Acemoglu, Example 7.2, MS pp. 283–284: the golden-rule capital stock
`k* = (α/δ)^{1/(1−α)}` satisfies `αk*^{α−1} = δ` and strictly maximises steady-state consumption
`k^α − δk` over `k ≥ 0` (reusing
`RamseyCassKoopmans.golden_rule_strictly_maximizes_consumption`). -/
theorem example_7_2_golden_rule {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {k : ℝ}
    (hk : 0 ≤ k) (hne : k ≠ (α / δ) ^ (1 / (1 - α))) :
    α * ((α / δ) ^ (1 / (1 - α))) ^ (α - 1) = δ ∧
      k ^ α - δ * k < ((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)) := by
  set ks := (α / δ) ^ (1 / (1 - α)) with hks
  have had : 0 < α / δ := div_pos hα0 hδ
  have hkspos : 0 < ks := Real.rpow_pos_of_pos had _
  have hpow : ks ^ (α - 1) = δ / α := by
    rw [hks, ← Real.rpow_mul had.le]
    have h1a : 1 - α ≠ 0 := by linarith
    have : 1 / (1 - α) * (α - 1) = -1 := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff h1a]
      ring
    rw [this, Real.rpow_neg_one, inv_div]
  have hfoc : α * ks ^ (α - 1) = δ := by
    rw [hpow]
    field_simp
  refine ⟨hfoc, ?_⟩
  have hd : HasDerivAt (fun x => x ^ α) (α * ks ^ (α - 1)) ks :=
    Real.hasDerivAt_rpow_const (Or.inl hkspos.ne')
  have := RamseyCassKoopmans.golden_rule_strictly_maximizes_consumption (fun x => x ^ α) ks k δ
    (Real.strictConcaveOn_rpow hα0 hα1) hkspos hk hne hd.differentiableAt
    (by rw [hd.deriv, hfoc])
  simpa [mul_comm] using this

/-- Acemoglu, Example 7.2, MS p. 284: with `u = log`, `λ = 1/c`, along any path with `c → c*`
and `k → k*`: `lim λ = 1/c* > 0` (so (7.38) fails) and `lim H = 0` (7.39). -/
theorem example_7_2 {α δ : ℝ} (hα0 : 0 < α) (hδ : 0 < δ) {k c : ℝ → ℝ}
    (hcs : 0 < ((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)))
    (hk : Tendsto k atTop (𝓝 ((α / δ) ^ (1 / (1 - α)))))
    (hc : Tendsto c atTop
      (𝓝 (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α))))) :
    Tendsto (fun t => (c t)⁻¹) atTop
        (𝓝 (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)))⁻¹) ∧
      0 < (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α)))⁻¹ ∧
      Tendsto (fun t => Real.log (c t) -
        Real.log (((α / δ) ^ (1 / (1 - α))) ^ α - δ * (α / δ) ^ (1 / (1 - α))) +
        (c t)⁻¹ * (k t ^ α - c t - δ * k t)) atTop (𝓝 0) := by
  have hkspos : 0 < (α / δ) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (div_pos hα0 hδ) _
  have := exercise_7_20 (u := Real.log) (u' := fun c => c⁻¹) (F := fun x => x ^ α) (δ := δ) hk
    hkspos hc (continuousAt_inv₀ hcs.ne') (inv_pos.2 hcs) (Real.continuousAt_log hcs.ne')
    (Real.continuousAt_rpow_const _ _ (Or.inl hkspos.ne'))
  exact ⟨this.1, this.2.1, this.2.2.2.2⟩

end InfHorizonNecessity

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Discounted infinite-horizon problems (Acemoglu, §7.5 and §7.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.2 (MS pp. 279–281), §7.5
(MS pp. 285–288) and Exercises 7.12, 7.13, 7.15, 7.16, 7.21(1).

The problem (7.47)–(7.49): `f(t, x, y) = e^{−ρt}F(x, y)` (`discountedF`), `g(t, x, y) = G(x, y)`
(`autonomousG`).

* Current-value form (7.50)–(7.54): `equation_7_51` (`H = e^{−ρt}Ĥ` with `μ = e^{ρt}λ`),
  `equation_7_52_iff` (`H_y = 0 ↔ Ĥ_y = 0`), `equation_7_53_iff` (`λ̇ = −H_x ↔ μ̇ = ρμ − Ĥ_x`), and
  for a general discount factor `β(t)` (Exercise 7.21(1)): `exercise_7_21_costate_iff`.
* Exercise 7.13 (necessity of (7.52)–(7.54)) is false as printed (abnormal case,
  `exercise_7_13_printed_false`); what holds is that the normal conditions (7.34)–(7.35) for
  `λ` give (7.52)–(7.53) for `μ = e^{ρt}λ`: `exercise_7_13`.
* Exercise 7.15 (time shifts): `discounted_shift` (shifting a pair by `c` multiplies its payoff
  by `e^{ρc}`), `discounted_value_shift` (`V(t, x) = e^{−ρt}V(0, x)`), `exercise_7_15`
  (the shifted optimal pair is optimal from `(s, x₀)`).
* (7.41), stationary HJB, and Exercise 7.16: `exercise_7_16` (the identity
  `V(x₀) = ∫_0^Δ e^{−ρt}F + e^{−ρΔ}V(x̂(Δ))`) and `equation_7_41`
  (`ρV(x̂(t)) = F(x̂, ŷ) + V'(x̂(t)) ẋ̂(t)` wherever `V` is differentiable at `x̂(t)`).
* Theorem 7.14, (7.55) under the book's assumption that the value function is differentiable
  along the path with `μ = V'(x̂)` ((7.44)): `theorem_7_14_tvc_7_55`.
* Theorems 7.15–7.16 (Exercise 7.12), corrected with the sign hypotheses the book omits
  (`μ ≥ 0` and `x̃ ≥ 0` eventually) and without "unique": `theorem_7_15`, `theorem_7_16`
  (from Theorems 7.11–7.12 with `λ = e^{−ρt}μ`). Counterexamples to the printed statements are in
  `DiscountedExamples`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section Discounted

/-- Acemoglu, (7.47), MS p. 285: the discounted payoff flow `e^{−ρt}F(x, y)`. -/
noncomputable def discountedF (ρ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun t z v => Real.exp (-ρ * t) * F z v

/-- Acemoglu, (7.48), MS p. 285: the autonomous law of motion `G(x, y)`. -/
def autonomousG (G : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ z v => G z v

/-- Acemoglu, (7.50)–(7.51), MS p. 285: with `μ = e^{ρt}λ`, the Hamiltonian is `e^{−ρt}` times the
current-value Hamiltonian `Ĥ = F + μG`. -/
theorem equation_7_51 (ρ t lam z v : ℝ) (F G : ℝ → ℝ → ℝ) :
    discountedF ρ F t z v + lam * autonomousG G t z v =
      Real.exp (-ρ * t) * (F z v + Real.exp (ρ * t) * lam * G z v) := by
  simp only [discountedF, autonomousG]
  have : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(lam * G z v)) * this

/-- Acemoglu, (7.52), MS p. 286: with `λ = e^{−ρt}μ`, `H_y = 0` iff `Ĥ_y = 0`. -/
theorem equation_7_52_iff (ρ t μ Fy Gy : ℝ) :
    Real.exp (-ρ * t) * Fy + Real.exp (-ρ * t) * μ * Gy = 0 ↔ Fy + μ * Gy = 0 := by
  constructor
  · intro h
    have hpos := Real.exp_pos (-ρ * t)
    have : Real.exp (-ρ * t) * (Fy + μ * Gy) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact h1
  · intro h
    linear_combination Real.exp (-ρ * t) * h

/-- Acemoglu, Exercise 7.21(1), MS p. 305: with a discount factor `β(t) ≠ 0` and `λ = βμ`, the
costate equation `λ̇ = −(βF_x + λG_x)` holds iff `μ̇ = −(β̇/β)μ − (F_x + μG_x)`. -/
theorem exercise_7_21_costate_iff {β μ : ℝ → ℝ} {t β' Fx Gx : ℝ} (hβ : ∀ s, β s ≠ 0)
    (hβd : HasDerivAt β β' t) :
    HasDerivAt (fun s => β s * μ s) (-(β t * Fx + β t * μ t * Gx)) t ↔
      HasDerivAt μ (-(β' / β t) * μ t - (Fx + μ t * Gx)) t := by
  constructor
  · intro h
    have hq := h.div hβd (hβ t)
    have heq : (fun s => β s * μ s) / β = μ := funext fun s => by
      simp only [Pi.div_apply]
      field_simp [hβ s]
    rw [heq] at hq
    convert hq using 1
    field_simp [hβ t]
    ring
  · intro h
    convert hβd.mul h using 1
    field_simp [hβ t]
    ring

/-- Acemoglu, (7.53), MS p. 286: with `λ = e^{−ρt}μ`, `λ̇ = −H_x = −e^{−ρt}(F_x + μG_x)` iff
`ρμ − μ̇ = Ĥ_x = F_x + μG_x`. -/
theorem equation_7_53_iff {ρ t Fx Gx : ℝ} {μ : ℝ → ℝ} :
    HasDerivAt (fun s => Real.exp (-ρ * s) * μ s)
        (-(Real.exp (-ρ * t) * Fx + Real.exp (-ρ * t) * μ t * Gx)) t ↔
      HasDerivAt μ (ρ * μ t - (Fx + μ t * Gx)) t := by
  have hβd : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  rw [exercise_7_21_costate_iff (fun s => (Real.exp_pos _).ne') hβd]
  have : -(Real.exp (-ρ * t) * -ρ / Real.exp (-ρ * t)) * μ t - (Fx + μ t * Gx) =
      ρ * μ t - (Fx + μ t * Gx) := by
    field_simp [(Real.exp_pos (-ρ * t)).ne']
  rw [this]

/-- Acemoglu, Exercise 7.13, MS p. 302, corrected (normal case): if `λ` satisfies (7.34)–(7.35)
for the discounted problem, then `μ = e^{ρt}λ` satisfies (7.52)–(7.53). -/
theorem exercise_7_13 {ρ : ℝ} {Fx Fy Gx Gy : ℝ → ℝ} {lam : ℝ → ℝ} {t : ℝ}
    (h734 : Real.exp (-ρ * t) * Fy t + lam t * Gy t = 0)
    (h735 : HasDerivAt lam (-(Real.exp (-ρ * t) * Fx t + lam t * Gx t)) t) :
    Fy t + Real.exp (ρ * t) * lam t * Gy t = 0 ∧
      HasDerivAt (fun s => Real.exp (ρ * s) * lam s)
        (ρ * (Real.exp (ρ * t) * lam t) - (Fx t + Real.exp (ρ * t) * lam t * Gx t)) t := by
  have hinv : ∀ s, Real.exp (-ρ * s) * Real.exp (ρ * s) = 1 := fun s => by
    rw [← Real.exp_add]; simp
  refine ⟨?_, ?_⟩
  · linear_combination Real.exp (ρ * t) * h734 - Fy t * hinv t
  · rw [← equation_7_53_iff]
    have heq : (fun s => Real.exp (-ρ * s) * (Real.exp (ρ * s) * lam s)) = lam :=
      funext fun s => by rw [← mul_assoc, hinv s, one_mul]
    rw [heq]
    convert h735 using 2
    rw [← mul_assoc, hinv t, one_mul]

variable {ρ : ℝ} {F G : ℝ → ℝ → ℝ} {x0 x1 : ℝ}

/-- Acemoglu, Exercise 7.15, MS p. 303 (the shift step): shifting an admissible pair of a
discounted autonomous problem by `c` (`t ↦ (x(t + c), y(t + c))`, starting at `t₀ − c`) gives an
admissible pair whose payoff is `e^{ρc}` times the original payoff. -/
theorem discounted_shift {t0 : ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) t0 x0 x1 x y) (c : ℝ) :
    InfHorizonAdmissible (discountedF ρ F) (autonomousG G) (t0 - c) x0 x1 (fun t => x (t + c))
        (fun t => y (t + c)) ∧
      infHorizonPayoff (discountedF ρ F) (t0 - c) (fun t => x (t + c)) (fun t => y (t + c)) =
        Real.exp (ρ * c) * infHorizonPayoff (discountedF ρ F) t0 x y := by
  have hfun : (fun t => discountedF ρ F t (x (t + c)) (y (t + c))) =
      fun t => Real.exp (ρ * c) * discountedF ρ F (t + c) (x (t + c)) (y (t + c)) := by
    funext t
    simp only [discountedF]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hint : ∀ T, IntervalIntegrable (fun t => discountedF ρ F t (x (t + c)) (y (t + c)))
      volume (t0 - c) T := by
    intro T
    rw [hfun]
    have := (h.intf (T + c)).comp_add_right c
    simp only [add_sub_cancel_right] at this
    exact this.const_mul _
  have hintg : ∀ T, IntervalIntegrable (fun t => autonomousG G t (x (t + c)) (y (t + c)))
      volume (t0 - c) T := by
    intro T
    have := (h.intg (T + c)).comp_add_right c
    simp only [add_sub_cancel_right] at this
    exact this
  have hval : ∀ T, ∫ t in (t0 - c)..T, discountedF ρ F t (x (t + c)) (y (t + c)) =
      Real.exp (ρ * c) * ∫ t in t0..(T + c), discountedF ρ F t (x t) (y t) := by
    intro T
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => discountedF ρ F t (x t) (y t)) c,
      sub_add_cancel]
  have hlim : Tendsto (fun T => ∫ t in (t0 - c)..T, discountedF ρ F t (x (t + c)) (y (t + c)))
      atTop (𝓝 (Real.exp (ρ * c) * infHorizonPayoff (discountedF ρ F) t0 x y)) := by
    simp_rw [hval]
    exact (h.tendsto_payoff.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).const_mul _
  obtain ⟨S, hS, hd⟩ := h.deriv
  refine ⟨⟨by simp [h.init], ?_, ⟨(· + c) ⁻¹' S, hS.preimage (add_left_injective c),
    fun t ht hts => ?_⟩, fun ε hε => ?_, hint, hintg, ⟨_, hlim⟩⟩,
    infHorizonPayoff_eq_of_tendsto hlim⟩
  · exact h.cont.comp (continuous_id.add continuous_const).continuousOn fun t ht => by
      simp only [mem_Ici] at ht ⊢; linarith
  · exact (hd (t + c) (by linarith) hts).comp_add_const t c
  · exact (tendsto_atTop_add_const_right atTop c tendsto_id).eventually (h.limGe ε hε)

/-- Acemoglu, MS p. 280: in a discounted autonomous problem `V(t, x) = e^{−ρt}V(0, x)`. -/
theorem discounted_value_shift (t z : ℝ) :
    infHorizonValue (discountedF ρ F) (autonomousG G) x1 t z =
      Real.exp (-ρ * t) * infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 z := by
  unfold infHorizonValue
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (Real.exp_pos _).le]
  congr 1
  ext W
  simp only [Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨h1, h2⟩ := discounted_shift hxy t
    rw [sub_self] at h1 h2
    refine ⟨_, ⟨_, _, h1, h2⟩, ?_⟩
    rw [← mul_assoc, ← Real.exp_add]
    simp
  · rintro ⟨W', ⟨x, y, hxy, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := discounted_shift hxy (-t)
    rw [zero_sub, neg_neg] at h1 h2
    exact ⟨_, _, h1, by rw [h2]; ring_nf⟩

/-- Acemoglu, Exercise 7.15, MS p. 303 (as intended: the printed "optimal for the problem
starting at `t = s` with initial condition `x(s) = x₀`" holds for the time-shifted pair): if
`(x̂, ŷ)` is optimal from `(0, x₀)`, then `t ↦ (x̂(t − s), ŷ(t − s))` is optimal from `(s, x₀)`.
(For the tail of `(x̂, ŷ)` itself, from `(s, x̂(s))`, see `lemma_7_1_tail_optimal`.) -/
theorem exercise_7_15 {xh yh : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) (s : ℝ) :
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) s x0 x1 (fun t => xh (t + -s))
      (fun t => yh (t + -s)) := by
  obtain ⟨h1, h2⟩ := discounted_shift h.1 (-s)
  rw [zero_sub, neg_neg] at h1 h2
  refine ⟨h1, fun x y hxy => ?_⟩
  obtain ⟨k1, k2⟩ := discounted_shift hxy s
  rw [sub_self] at k1 k2
  have := h.2 _ _ k1
  rw [k2] at this
  rw [h2]
  have hpos := Real.exp_pos (ρ * s)
  have e : Real.exp (ρ * -s) = (Real.exp (ρ * s))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [e, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- Acemoglu, Exercise 7.16, MS pp. 303–304 (the identity): along an optimal path of a discounted
problem, `V(x₀) = ∫_0^Δ e^{−ρt}F(x̂, ŷ) dt + e^{−ρΔ}V(x̂(Δ))` with `V(x) = V(0, x)`. -/
theorem exercise_7_16 {xh yh : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 x0 =
      (∫ t in (0 : ℝ)..Δ, Real.exp (-ρ * t) * F (xh t) (yh t)) +
        Real.exp (-ρ * Δ) * infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 (xh Δ) := by
  rw [lemma_7_1 h hΔ, discounted_value_shift]
  rfl

/-- Acemoglu, (7.41), MS p. 280, and Exercise 7.16: the stationary HJB equation
`ρV(x̂(t)) = F(x̂(t), ŷ(t)) + V'(x̂(t)) ẋ̂(t)` at every `t > 0` where `V = V(0, ·)` is
differentiable at `x̂(t)`, `x̂` has derivative `G(x̂, ŷ)` and the flow is continuous. -/
theorem equation_7_41 {xh yh : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) {t V' : ℝ}
    (ht : 0 < t) (hx : HasDerivAt xh (G (xh t) (yh t)) t)
    (hfc : ContinuousAt (fun s => F (xh s) (yh s)) t)
    (hV : HasDerivAt (infHorizonValue (discountedF ρ F) (autonomousG G) x1 0) V' (xh t)) :
    ρ * infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 (xh t) =
      F (xh t) (yh t) + V' * G (xh t) (yh t) := by
  set V := infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 with hVdef
  have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  have hVx : HasDerivAt (fun s => V (xh s)) (V' * G (xh t) (yh t)) t := hV.comp t hx
  have hL : HasDerivAt (fun s => Real.exp (-ρ * s) * V (xh s))
      (Real.exp (-ρ * t) * (-ρ) * V (xh t) + Real.exp (-ρ * t) * (V' * G (xh t) (yh t))) t :=
    hE.mul hVx
  have hfc' : ContinuousAt (fun s => discountedF ρ F s (xh s) (yh s)) t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul hfc
  have hI : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, discountedF ρ F r (xh r) (yh r))
      (discountedF ρ F t (xh t) (yh t)) t :=
    intervalIntegral.integral_hasDerivAt_right (h.1.intf t)
      (infHorizon_stronglyMeasurableAtFilter h.1.intf t) hfc'
  have hR : HasDerivAt (fun s => V x0 - ∫ r in (0 : ℝ)..s, discountedF ρ F r (xh r) (yh r))
      (-discountedF ρ F t (xh t) (yh t)) t := by
    simpa using hI.const_sub (V x0)
  have hev : (fun s => Real.exp (-ρ * s) * V (xh s)) =ᶠ[𝓝 t]
      fun s => V x0 - ∫ r in (0 : ℝ)..s, discountedF ρ F r (xh r) (yh r) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have := exercise_7_16 h (le_of_lt hs)
    simp only [discountedF] at this ⊢
    linarith
  have huniq := hL.unique (hR.congr_of_eventuallyEq hev)
  simp only [discountedF] at huniq
  have hpos := Real.exp_pos (-ρ * t)
  have : Real.exp (-ρ * t) * (ρ * V (xh t) - F (xh t) (yh t) - V' * G (xh t) (yh t)) = 0 := by
    linear_combination -huniq
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hpos.ne'
  · linarith

/-- Acemoglu, Theorem 7.14, (7.55), MS p. 286, under the book's standing assumption that the
value function is differentiable along the optimal path with the current-value costate equal to
its derivative, `μ(t) = V'(x̂(t))` ((7.44) in current value): then
`e^{−ρt}Ĥ(x̂(t), ŷ(t), μ(t)) = ρV(t, x̂(t)) → 0`. -/
theorem theorem_7_14_tvc_7_55 {xh yh μ : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hall : ∀ᶠ t in atTop, HasDerivAt xh (G (xh t) (yh t)) t ∧
      ContinuousAt (fun s => F (xh s) (yh s)) t ∧
      HasDerivAt (infHorizonValue (discountedF ρ F) (autonomousG G) x1 0) (μ t) (xh t)) :
    Tendsto (fun t => Real.exp (-ρ * t) * (F (xh t) (yh t) + μ t * G (xh t) (yh t))) atTop
      (𝓝 0) := by
  have hV := infHorizonValue_along_tendsto_zero h
  have hlim : Tendsto (fun t => ρ * infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 0) := by simpa using hV.const_mul ρ
  refine hlim.congr' ?_
  filter_upwards [hall, eventually_gt_atTop 0] with t ht ht0
  rw [discounted_value_shift, ← equation_7_41 h ht0 ht.1 ht.2.1 ht.2.2]
  ring

/-- Acemoglu, Theorem 7.15 (Mangasarian sufficient conditions for discounted infinite-horizon
problems), MS p. 288, and Exercise 7.12, corrected. Let `(x̂, ŷ)` be admissible from `(0, x₀)`,
`μ` satisfy (7.53) `μ̇ = ρμ − Ĥ_x` for `t ≥ 0`, (7.52) `Ĥ_y = 0`, `Ĥ(·, ·, μ(t))` be jointly
concave and differentiable at `(x̂, ŷ)` with derivative `L(t)`, and (7.56)
`e^{−ρt}μ(t)x̂(t) → 0`. If moreover `μ ≥ 0` eventually (a hypothesis the book omits), every
admissible competitor that is eventually nonnegative does no better. -/
theorem theorem_7_15 {xh yh μ : ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hconc : ∀ t, 0 < t → ConcaveOn ℝ univ (fun p : ℝ × ℝ => F p.1 p.2 + μ t * G p.1 p.2))
    (hdiff : ∀ t, 0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2 + μ t * G p.1 p.2) (L t) (xh t, yh t))
    (h752 : ∀ t, 0 < t → L t (0, 1) = 0)
    (h753 : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - L t (1, 0)) t)
    (hHx : ∀ T, IntervalIntegrable (fun t => L t (1, 0)) volume 0 T)
    (h756 : Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0))
    (hμ : ∀ᶠ t in atTop, 0 ≤ μ t)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 x y)
    (hx : ∀ᶠ t in atTop, 0 ≤ x t) :
    infHorizonPayoff (discountedF ρ F) 0 x y ≤ infHorizonPayoff (discountedF ρ F) 0 xh yh := by
  set lam : ℝ → ℝ := fun s => Real.exp (-ρ * s) * μ s with hlam
  set L' : ℝ → ℝ × ℝ →L[ℝ] ℝ := fun t => Real.exp (-ρ * t) • L t with hL'
  have hfun : ∀ t, (fun p : ℝ × ℝ => discountedF ρ F t p.1 p.2 + lam t * autonomousG G t p.1 p.2)
      = fun p => Real.exp (-ρ * t) * (F p.1 p.2 + μ t * G p.1 p.2) := fun t => by
    funext p
    simp only [discountedF, autonomousG, hlam]
    ring
  have hlamd : ∀ t, 0 ≤ t → HasDerivAt lam (-(L' t (1, 0))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    convert hE.mul (h753 t ht) using 1
    simp [hL']
    ring
  refine theorem_7_11 (L := L') hh (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => (hlamd t ht).continuousAt.continuousWithinAt)
    ⟨∅, countable_empty, fun t ht _ => hlamd t (le_of_lt ht)⟩ (fun T => ?_) hc (fun ε hε => ?_)
  · rw [hfun]
    exact (hconc t ht).smul (Real.exp_pos _).le
  · rw [hfun]
    exact (hdiff t ht).const_smul (Real.exp (-ρ * t))
  · simp [hL', h752 t ht]
  · have : (fun t => L' t (1, 0)) = fun t => Real.exp (-ρ * t) * L t (1, 0) := by
      funext t; simp [hL']
    rw [this]
    exact (hHx T).continuousOn_mul (by fun_prop)
  · refine Eventually.frequently ?_
    filter_upwards [h756.eventually (gt_mem_nhds hε), hμ, hx] with t h1 h2 h3
    have : 0 ≤ lam t * x t := mul_nonneg (mul_nonneg (Real.exp_pos _).le h2) h3
    simp only [hlam] at this ⊢
    nlinarith

/-- Acemoglu, Theorem 7.16 (Arrow sufficient conditions for discounted infinite-horizon problems),
MS p. 288, corrected as Theorem 7.15: `ŷ` maximises `Ĥ(x̂, ·, μ)`, the maximised current-value
Hamiltonian `M̂(t, x) = sup_y [F + μ(t)G]` is concave in `x`, (7.53), (7.56), `μ ≥ 0` eventually,
and the competitor is eventually nonnegative. -/
theorem theorem_7_16 {xh yh μ Hx : ℝ → ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hbdd : ∀ t, 0 < t → ∀ z, BddAbove (range fun v => F z v + μ t * G z v))
    (hmax : ∀ t, 0 < t → ∀ v, F (xh t) v + μ t * G (xh t) v ≤
      F (xh t) (yh t) + μ t * G (xh t) (yh t))
    (hM : ∀ t, 0 < t →
      ConcaveOn ℝ univ (infHorizonArrowM (fun _ z v => F z v) (autonomousG G) μ t))
    (hHxd : ∀ t, 0 < t → HasDerivAt (fun z => F z (yh t) + μ t * G z (yh t)) (Hx t) (xh t))
    (h753 : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume 0 T)
    (h756 : Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0))
    (hμ : ∀ᶠ t in atTop, 0 ≤ μ t)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 x y)
    (hx : ∀ᶠ t in atTop, 0 ≤ x t) :
    infHorizonPayoff (discountedF ρ F) 0 x y ≤ infHorizonPayoff (discountedF ρ F) 0 xh yh := by
  set lam : ℝ → ℝ := fun s => Real.exp (-ρ * s) * μ s with hlam
  have hfun : ∀ t z v, discountedF ρ F t z v + lam t * autonomousG G t z v =
      Real.exp (-ρ * t) * (F z v + μ t * G z v) := fun t z v => by
    simp only [discountedF, autonomousG, hlam]
    ring
  have hMeq : ∀ t, infHorizonArrowM (discountedF ρ F) (autonomousG G) lam t =
      fun z => Real.exp (-ρ * t) * infHorizonArrowM (fun _ z v => F z v) (autonomousG G) μ t z := by
    intro t
    funext z
    simp only [infHorizonArrowM, hfun]
    exact (Real.mul_iSup_of_nonneg (Real.exp_pos (-ρ * t)).le fun v => F z v + μ t * G z v).symm
  have hlamd : ∀ t, 0 ≤ t → HasDerivAt lam (-(Real.exp (-ρ * t) * Hx t)) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    convert hE.mul (h753 t ht) using 1
    ring
  refine theorem_7_12 (Hx := fun t => Real.exp (-ρ * t) * Hx t) hh (fun t ht z => ?_)
    (fun t ht v => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => (hlamd t ht).continuousAt.continuousWithinAt)
    ⟨∅, countable_empty, fun t ht _ => hlamd t (le_of_lt ht)⟩
    (fun T => (hHx T).continuousOn_mul (by fun_prop)) hc (fun ε hε => ?_)
  · obtain ⟨B, hB⟩ := hbdd t ht z
    refine ⟨Real.exp (-ρ * t) * B, ?_⟩
    rintro _ ⟨v, rfl⟩
    simp only [hfun]
    exact mul_le_mul_of_nonneg_left (hB ⟨v, rfl⟩) (Real.exp_pos _).le
  · simp only [hfun]
    exact mul_le_mul_of_nonneg_left (hmax t ht v) (Real.exp_pos _).le
  · rw [hMeq]
    exact (hM t ht).smul (Real.exp_pos _).le
  · simp only [hfun]
    exact (hHxd t ht).const_mul _
  · refine Eventually.frequently ?_
    filter_upwards [h756.eventually (gt_mem_nhds hε), hμ, hx] with t h1 h2 h3
    have : 0 ≤ lam t * x t := mul_nonneg (mul_nonneg (Real.exp_pos _).le h2) h3
    simp only [hlam] at this ⊢
    nlinarith

end Discounted

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Discounted problems: counterexamples, Hotelling (Example 7.3), Exercises 7.13, 7.19, 7.22

Acemoglu, *Introduction to Modern Economic Growth*, §7.5, MS pp. 285–290, and Exercises 7.13,
7.19 and 7.22 (MS pp. 302–305).

* The exhaustion problem `max ∫ e^{−t} y` subject to `ẋ = −e^y`, `x(0) = x₀`, `lim x ≥ a`
  (`F = y`, `G = −e^y`: weakly monotone, `C¹`, `Ĥ` concave): the path `ŷ = log(x₀ − a) − t`,
  `x̂ = a + (x₀ − a)e^{−t}` is admissible with payoff `log(x₀ − a) − 1`
  (`exhaust_admissible`) and optimal (`exhaust_optimal`); `V(t, z) = e^{−t}(log(z − a) − 1)`
  (`exhaust_value`).
* Theorem 7.14, strong transversality (7.56), is false as printed: with `x₀ = 1`, `x₁ = 1/2` the
  unique multiplier is `μ = 2eᵗ` and `e^{−t}μx̂ → 1` (`theorem_7_14_printed_false`). The
  transversality condition that holds is `e^{−ρt}μ(x̂ − x₁) → 0`
  (`theorem_7_14_corrected_tvc_instance`). Conditions (7.52)–(7.54) also fail in the abnormal case
  (`exercise_7_13_printed_false`, also refuting Theorem 7.14's first part).
* Theorems 7.15 and 7.16 are false as printed: (i) without a sign condition, the candidate that
  exhausts to `0` when `x₁ = −1/2` satisfies (7.52)–(7.54), (7.56), concavity, weak monotonicity,
  and `lim V` exists, but is beaten by exhausting to `−1/2` (`theorem_7_15_printed_false`,
  `theorem_7_16_printed_false`); (ii) "unique" fails for `F = G = 0`
  (`theorem_7_15_printed_false_unique`).
* Example 7.3 (Hotelling): `example_7_3` (optimality of the path with `u'(ŷ) = μ₀e^{ρt}` and
  `x̂ → 0` against admissible competitors with positive consumption), `example_7_3_decreasing`
  (consumption decreases), `example_7_3_resource` (`x̂(t) = 1 − ∫_0^t ŷ`, so `∫_0^∞ ŷ = 1`),
  `exercise_7_22` ((7.56) holds), and the instance `u = log`, `ρ = 1`: `example_7_3_log`.
* Exercise 7.19: the claimed solution violates (7.52) unless `ρ = 1`
  (`exercise_7_19_claimed_violates_7_52`), the problem has no optimum at all (payoffs unbounded,
  `exercise_7_19_no_optimum`), and part (4) (`exercise_7_19_part4`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section DiscountedExamples

/-- Acemoglu, MS p. 286: `F` is weakly monotone if it is monotone in each argument. -/
def DiscountedWeaklyMonotone (F : ℝ → ℝ → ℝ) : Prop :=
  ((∀ v, Monotone fun z => F z v) ∨ ∀ v, Antitone fun z => F z v) ∧
    ((∀ z, Monotone (F z)) ∨ ∀ z, Antitone (F z))

/-- `∫_0^T e^{−t}(L − t) dt = (T + 1 − L)e^{−T} − (1 − L)`. -/
theorem discounted_integral_lin (L T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (L - t) = (T + 1 - L) * Real.exp (-T) - (1 - L) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => (s + 1 - L) * Real.exp (-s))
      (Real.exp (-1 * t) * (L - t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => (s + 1 - L) * Real.exp (-s))
        (1 * Real.exp (-t) + (t + 1 - L) * (Real.exp (-t) * -1)) t :=
      (((hasDerivAt_id' t).add_const 1).sub_const L).mul (hasDerivAt_neg t).exp
    have : Real.exp (-1 * t) * (L - t) =
        1 * Real.exp (-t) + (t + 1 - L) * (Real.exp (-t) * -1) := by
      rw [show -1 * t = -t by ring]
      ring
    rw [this]
    exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The truncated integrals `∫_0^T e^{−t}(L − t)` converge to `L − 1`. -/
theorem discounted_integral_lin_tendsto (L : ℝ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (L - t)) atTop (𝓝 (L - 1)) := by
  simp_rw [discounted_integral_lin]
  have h1 : Tendsto (fun T : ℝ => T * Real.exp (-T)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : Tendsto (fun T : ℝ => (T + 1 - L) * Real.exp (-T)) atTop (𝓝 0) := by
    have := h1.add (h2.const_mul (1 - L))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun T => ?_
    ring
  simpa using h3.sub_const (1 - L)

/-- The exhaustion problem's payoff flow `F(x, y) = y`. -/
def exhaustF : ℝ → ℝ → ℝ := fun _ v => v

/-- The exhaustion problem's law of motion `G(x, y) = −e^y`. -/
noncomputable def exhaustG : ℝ → ℝ → ℝ := fun _ v => -Real.exp v

/-- The exhaustion path's state `a + (x₀ − a)e^{−t}`. -/
noncomputable def exhaustX (x0 a t : ℝ) : ℝ := a + (x0 - a) * Real.exp (-t)

/-- The exhaustion path's control `log(x₀ − a) − t`. -/
noncomputable def exhaustY (x0 a t : ℝ) : ℝ := Real.log (x0 - a) - t

/-- The exhaustion path is admissible (for any `x₁ ≤ a`) with payoff `log(x₀ − a) − 1`. -/
theorem exhaust_admissible {x0 a x1 : ℝ} (ha : a < x0) (hx1 : x1 ≤ a) :
    InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 x0 x1 (exhaustX x0 a)
        (exhaustY x0 a) ∧
      infHorizonPayoff (discountedF 1 exhaustF) 0 (exhaustX x0 a) (exhaustY x0 a) =
        Real.log (x0 - a) - 1 := by
  have hc : 0 < x0 - a := by linarith
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF 1 exhaustF t (exhaustX x0 a t) (exhaustY x0 a t)) atTop
      (𝓝 (Real.log (x0 - a) - 1)) := by
    simpa [discountedF, exhaustF, exhaustY] using
      discounted_integral_lin_tendsto (Real.log (x0 - a))
  refine ⟨InfHorizonAdmissible.of_continuous (by simp [exhaustX]) (by unfold exhaustX; fun_prop)
    (fun t _ => ?_) (by simp only [discountedF, exhaustF, exhaustY]; fun_prop)
    (by simp only [autonomousG, exhaustG, exhaustY]; fun_prop) (fun ε hε => ?_) ⟨_, hlim⟩,
    infHorizonPayoff_eq_of_tendsto hlim⟩
  · have h2 : HasDerivAt (fun t => a + (x0 - a) * Real.exp (-t))
        ((x0 - a) * (Real.exp (-t) * -1)) t :=
      (((hasDerivAt_neg t).exp).const_mul (x0 - a)).const_add a
    have hval : autonomousG exhaustG t (exhaustX x0 a t) (exhaustY x0 a t) =
        (x0 - a) * (Real.exp (-t) * -1) := by
      simp only [autonomousG, exhaustG, exhaustY, Real.exp_sub, Real.exp_log hc, Real.exp_neg]
      field_simp
    rw [hval]
    exact h2
  · refine Eventually.of_forall fun t => ?_
    have : 0 ≤ (x0 - a) * Real.exp (-t) := mul_nonneg hc.le (Real.exp_pos _).le
    simp only [exhaustX]
    linarith

/-- The exhaustion path to `a = x₁` is optimal (Theorem 7.11's argument with `λ = 1/(x₀ − a)`). -/
theorem exhaust_optimal {x0 a : ℝ} (ha : a < x0) :
    InfHorizonOptimal (discountedF 1 exhaustF) (autonomousG exhaustG) 0 x0 a (exhaustX x0 a)
      (exhaustY x0 a) := by
  have hc : 0 < x0 - a := by linarith
  obtain ⟨hh, -⟩ := exhaust_admissible ha le_rfl
  refine ⟨hh, fun x y hxy => ?_⟩
  have key := infHorizon_payoff_le_of_remainder (c := 0) (lam := fun _ => (x0 - a)⁻¹)
    (Hx := fun _ => 0) hh hxy continuousOn_const
    ⟨∅, countable_empty, fun t _ _ => by simpa using hasDerivAt_const t (x0 - a)⁻¹⟩
    (fun _ => intervalIntegrable_const) ?_ ?_
  · linarith
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine infHorizon_integral_nonpos hT countable_empty fun t _ _ => ?_
    have hrem : infHorizonRemainder (discountedF 1 exhaustF) (autonomousG exhaustG)
        (fun _ => (x0 - a)⁻¹) (fun _ => 0) (exhaustX x0 a) (exhaustY x0 a) x y t =
        Real.exp (-t) * ((y t - (Real.log (x0 - a) - t)) + 1 -
          Real.exp (y t - (Real.log (x0 - a) - t))) := by
      simp only [infHorizonRemainder, discountedF, autonomousG, exhaustF, exhaustG, exhaustY,
        neg_mul, one_mul, zero_mul, sub_zero, Real.exp_sub, Real.exp_log hc, Real.exp_neg]
      field_simp
      ring
    rw [hrem]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [Real.add_one_le_exp (y t - (Real.log (x0 - a) - t))])
  · intro ε hε
    refine Eventually.frequently ?_
    have hx : Tendsto (exhaustX x0 a) atTop (𝓝 a) := by
      change Tendsto (fun t => a + (x0 - a) * Real.exp (-t)) atTop (𝓝 a)
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (x0 - a)).const_add a
      simpa [exhaustX] using this
    filter_upwards [hx.eventually (gt_mem_nhds (show a < a + (x0 - a) * ε / 2 by
      have := mul_pos hc hε; linarith)), hxy.limGe ((x0 - a) * ε / 2) (by positivity)]
      with t h1 h2
    rw [inv_mul_le_iff₀ hc]
    linarith

/-- The value of the exhaustion problem: `V(t, z) = e^{−t}(log(z − a) − 1)` for `z > a`. -/
theorem exhaust_value {a z : ℝ} (hz : a < z) (t : ℝ) :
    infHorizonValue (discountedF 1 exhaustF) (autonomousG exhaustG) a t z =
      Real.exp (-t) * (Real.log (z - a) - 1) := by
  rw [discounted_value_shift, infHorizonValue_eq_of_optimal (exhaust_optimal hz),
    (exhaust_admissible hz le_rfl).2]
  ring_nf

/-- Acemoglu, Theorem 7.14 (strong transversality (7.56)) as printed, MS p. 286: for weakly
monotone `C¹` `F`, `G`, an optimal pair with continuous control and `lim V(t, x̂(t))` existing
admits `μ` with (7.52)–(7.53) and `lim e^{−ρt}μ(t)x̂(t) = 0`. -/
def printedTheorem_7_14_strongTVC : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    DiscountedWeaklyMonotone F → DiscountedWeaklyMonotone G →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh → Continuous yh →
    (∃ l, Tendsto (fun t => infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 l)) →
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t) ∧
      Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0)

/-- The exhaustion problem's data are weakly monotone and `C¹`, with partial derivatives
`F_x = 0`, `F_y = 1`, `G_x = 0`, `G_y = −e^y`. -/
theorem exhaust_data :
    DiscountedWeaklyMonotone exhaustF ∧ DiscountedWeaklyMonotone exhaustG ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ => exhaustF p.1 p.2) ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ => exhaustG p.1 p.2) ∧
      (∀ z v, HasDerivAt (fun z => exhaustF z v) 0 z) ∧
      (∀ z v, HasDerivAt (fun v => exhaustF z v) 1 v) ∧
      (∀ z v, HasDerivAt (fun z => exhaustG z v) 0 z) ∧
      (∀ z v, HasDerivAt (fun v => exhaustG z v) (-Real.exp v) v) := by
  refine ⟨⟨Or.inl fun v => monotone_const, Or.inl fun z => monotone_id⟩,
    ⟨Or.inl fun v => monotone_const, Or.inr fun z => fun a b hab => by
      simp only [exhaustG, neg_le_neg_iff]; exact Real.exp_le_exp.2 hab⟩,
    by unfold exhaustF; fun_prop, by unfold exhaustG; fun_prop,
    fun z v => hasDerivAt_const z v, fun z v => hasDerivAt_id' v,
    fun z v => hasDerivAt_const z _, fun z v => (Real.hasDerivAt_exp v).neg⟩

/-- Acemoglu, Theorem 7.14, MS p. 286: the strong transversality condition (7.56) is false as
printed. In the exhaustion problem with `x₀ = 1`, `x₁ = 1/2`, (7.52) forces `μ = e^{−ŷ} = 2eᵗ`,
and `e^{−t}μ(t)x̂(t) = 1 + e^{−t} → 1`. (The book's proof assumes `λ(t)x̂(t) → 0` from
`λ → κ` without using `x₁ = 0`.) -/
theorem theorem_7_14_printed_false : ¬ printedTheorem_7_14_strongTVC := by
  intro h
  obtain ⟨hF, hG, hFc, hGc, hFx, hFy, hGx, hGy⟩ := exhaust_data
  have hopt := exhaust_optimal (x0 := 1) (a := 1 / 2) (by norm_num)
  obtain ⟨μ, h752, -, h756⟩ := h 1 exhaustF exhaustG (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => 0) (fun _ v => -Real.exp v) 1 (1 / 2) (exhaustX 1 (1 / 2)) (exhaustY 1 (1 / 2))
    one_pos hFc hGc hFx hFy hGx hGy hF hG hopt (by unfold exhaustY; fun_prop)
    ⟨0, infHorizonValue_along_tendsto_zero hopt⟩
  have hμ : ∀ t, 0 ≤ t → μ t = 2 * Real.exp t := by
    intro t ht
    have := h752 t ht
    simp only [exhaustY] at this
    rw [Real.exp_sub, Real.exp_log (by norm_num)] at this
    have hpos := Real.exp_pos t
    field_simp at this
    linarith
  have hlim : Tendsto (fun t => Real.exp (-1 * t) * μ t * exhaustX 1 (1 / 2) t) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atTop (𝓝 (1 + 0)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hμ t ht, exhaustX, neg_mul, one_mul, Real.exp_neg]
    field_simp
    ring
  have := tendsto_nhds_unique hlim h756
  norm_num at this

/-- Theorem 7.14 corrected transversality, instance: in the same problem
`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`. (Kamihigashi 2001 gives conditions for this form in general;
the general proof is deferred.) -/
theorem theorem_7_14_corrected_tvc_instance :
    Tendsto (fun t => Real.exp (-1 * t) * (2 * Real.exp t) * (exhaustX 1 (1 / 2) t - 1 / 2))
      atTop (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => ?_
  rw [exhaustX, neg_mul, one_mul, Real.exp_neg]
  field_simp
  ring

/-- Acemoglu, Exercise 7.13 and Theorem 7.14 (first part), MS pp. 286 and 302, as printed:
conditions (7.52)–(7.53) are necessary for every `C¹` discounted problem. -/
def printedExercise_7_13 : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh → Continuous yh →
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t)

/-- Acemoglu, Exercise 7.13 and Theorem 7.14, MS pp. 286 and 302: false as printed (abnormal
case). For `F = y`, `G = −y²`, `x₀ = x₁ = 0`, only `y = 0` is admissible, and
`Ĥ_y = 1 − 2μ·0 = 1 ≠ 0`. -/
theorem exercise_7_13_printed_false : ¬ printedExercise_7_13 := by
  intro h
  have hopt := infHorizon_abnormal_optimal (w := fun t => Real.exp (-1 * t)) (by fun_prop)
  obtain ⟨μ, h752, -⟩ := h 1 (fun _ v => v) (fun _ v => -v ^ 2) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => 0) (fun _ v => -(2 * v)) 0 0 (fun _ => 0) (fun _ => 0) one_pos (by fun_prop)
    (by fun_prop) (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_id' v)
    (fun z _ => hasDerivAt_const z _) (fun _ v => infHorizon_hasDerivAt_neg_sq v)
    hopt continuous_const
  have := h752 0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.15 as printed, MS p. 288: for weakly monotone `C¹` `F`, `G`, a pair
satisfying (7.52)–(7.54) and (7.56), with `lim V(t, x̂(t))` existing and `Ĥ(·, ·, μ(t))` jointly
concave, achieves the **unique** global maximum. -/
def printedTheorem_7_15 : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh μ : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    DiscountedWeaklyMonotone F → DiscountedWeaklyMonotone G →
    InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh →
    (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) →
    (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t) →
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0) →
    (∃ l, Tendsto (fun t => infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 l)) →
    (∀ t, 0 ≤ t → ConcaveOn ℝ univ (fun p : ℝ × ℝ => F p.1 p.2 + μ t * G p.1 p.2)) →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh ∧
      ∀ x y, InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 x y →
        ∀ t, 0 ≤ t → x t = xh t ∧ y t = yh t

/-- `Ĥ = y − μe^y` is jointly concave for `μ ≥ 0`. -/
theorem exhaust_concave {μ : ℝ} (hμ : 0 ≤ μ) :
    ConcaveOn ℝ univ (fun p : ℝ × ℝ => exhaustF p.1 p.2 + μ * exhaustG p.1 p.2) := by
  have h1 : ConvexOn ℝ univ (Real.exp ∘ (LinearMap.snd ℝ ℝ ℝ)) := by
    simpa using convexOn_exp.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)
  have h3 : ConcaveOn ℝ univ (fun p : ℝ × ℝ => p.2) := (LinearMap.snd ℝ ℝ ℝ).concaveOn convex_univ
  convert h3.add (h1.smul hμ).neg using 1
  funext p
  simp [exhaustF, exhaustG]

/-- Acemoglu, Theorem 7.15, MS p. 288: false as printed (missing sign hypothesis). With
`x₀ = 1`, `x₁ = −1/2`, the candidate exhausting to `0` (`x̂ = e^{−t}`, `ŷ = −t`, `μ = eᵗ`)
satisfies every printed hypothesis, but exhausting to `−1/2` gives the larger payoff
`log(3/2) − 1 > −1`. -/
theorem theorem_7_15_printed_false : ¬ printedTheorem_7_15 := by
  intro h
  obtain ⟨hF, hG, hFc, hGc, hFx, hFy, hGx, hGy⟩ := exhaust_data
  obtain ⟨hh, hpay⟩ := exhaust_admissible (x0 := 1) (a := 0) (x1 := -1 / 2) (by norm_num)
    (by norm_num)
  have hyh : ∀ t, exhaustY 1 0 t = -t := fun t => by simp [exhaustY]
  have hxh : ∀ t, exhaustX 1 0 t = Real.exp (-t) := fun t => by simp [exhaustX]
  have hopt := (h 1 exhaustF exhaustG (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ v => -Real.exp v) 1 (-1 / 2) (exhaustX 1 0) (exhaustY 1 0) Real.exp one_pos hFc hGc
    hFx hFy hGx hGy hF hG hh (fun t _ => by
      rw [hyh, Real.exp_neg]; field_simp; ring)
    (fun t _ => by simpa using Real.hasDerivAt_exp t)
    (Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => by
      rw [hxh, neg_mul, one_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf)
    ⟨0, ?_⟩ (fun t _ => exhaust_concave (Real.exp_pos t).le)).1
  · obtain ⟨hh2, hpay2⟩ := exhaust_admissible (x0 := 1) (a := -1 / 2) (x1 := -1 / 2)
      (by norm_num) le_rfl
    have := hopt.2 _ _ hh2
    rw [hpay, hpay2, sub_zero, Real.log_one] at this
    have hlog : Real.log 1 < Real.log (1 - -1 / 2) := Real.log_lt_log one_pos (by norm_num)
    rw [Real.log_one] at hlog
    linarith
  · have hval : ∀ t, infHorizonValue (discountedF 1 exhaustF) (autonomousG exhaustG) (-1 / 2) t
        (exhaustX 1 0 t) = Real.exp (-t) * (Real.log (Real.exp (-t) + 1 / 2) - 1) := by
      intro t
      rw [exhaust_value (by rw [hxh]; linarith [Real.exp_pos (-t)]), hxh]
      ring_nf
    simp_rw [hval]
    have h1 : Tendsto (fun t : ℝ => Real.log (Real.exp (-t) + 1 / 2) - 1) atTop
        (𝓝 (Real.log (0 + 1 / 2) - 1)) :=
      ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.add_const _)).sub_const 1
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul h1

/-- Acemoglu, Theorem 7.15, MS p. 288: the printed uniqueness claim is false (`F = G = 0`,
`μ = 0`: every control is optimal). -/
theorem theorem_7_15_printed_false_unique : ¬ printedTheorem_7_15 := by
  intro h
  have hpay : ∀ x y, infHorizonPayoff (discountedF 1 fun _ _ => 0) 0 x y = 0 := fun x y =>
    infHorizonPayoff_eq_of_tendsto (by simp [discountedF])
  have hadm : ∀ c : ℝ, InfHorizonAdmissible (discountedF 1 fun _ _ => 0)
      (autonomousG fun _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => c) := fun c =>
    InfHorizonAdmissible.of_continuous rfl continuousOn_const
      (fun t _ => by simpa [autonomousG] using hasDerivAt_const t (0 : ℝ))
      (by simpa [discountedF] using continuous_const)
      (by simpa [autonomousG] using continuous_const)
      (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, by simp [discountedF]⟩
  have hopt : ∀ c : ℝ, InfHorizonOptimal (discountedF 1 fun _ _ => 0)
      (autonomousG fun _ _ => 0) 0 0 0 (fun _ => 0) (fun _ => c) :=
    fun c => ⟨hadm c, fun x y _ => by rw [hpay, hpay]⟩
  have := (h 1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) one_pos contDiff_const
    contDiff_const (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_const v _)
    (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_const v _)
    ⟨Or.inl fun _ => monotone_const, Or.inl fun _ => monotone_const⟩
    ⟨Or.inl fun _ => monotone_const, Or.inl fun _ => monotone_const⟩ (hadm 0)
    (fun _ _ => by ring) (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (by simp) ⟨0, infHorizonValue_along_tendsto_zero (hopt 0)⟩
    (fun _ _ => by simpa using concaveOn_const (𝕜 := ℝ) (0 : ℝ) convex_univ)).2 _ _ (hopt 1)
    0 le_rfl
  norm_num at this

/-- Acemoglu, Theorem 7.16 as printed, MS p. 288: as Theorem 7.15 with concavity of the maximised
current-value Hamiltonian `M̂(t, x) = sup_y Ĥ(x, y, μ(t))` in `x` in place of joint concavity. -/
def printedTheorem_7_16 : Prop :=
  ∀ (ρ : ℝ) (F G Fx Fy Gx Gy : ℝ → ℝ → ℝ) (x0 x1 : ℝ) (xh yh μ : ℝ → ℝ), 0 < ρ →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => F z v) (Fx z v) z) →
    (∀ z v, HasDerivAt (fun v => F z v) (Fy z v) v) →
    (∀ z v, HasDerivAt (fun z => G z v) (Gx z v) z) →
    (∀ z v, HasDerivAt (fun v => G z v) (Gy z v) v) →
    DiscountedWeaklyMonotone F → DiscountedWeaklyMonotone G →
    InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh →
    (∀ t, 0 ≤ t → Fy (xh t) (yh t) + μ t * Gy (xh t) (yh t) = 0) →
    (∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - (Fx (xh t) (yh t) + μ t * Gx (xh t) (yh t))) t) →
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0) →
    (∃ l, Tendsto (fun t => infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 l)) →
    (∀ t, 0 ≤ t → ConcaveOn ℝ univ (infHorizonArrowM (fun _ z v => F z v) (autonomousG G) μ t)) →
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh ∧
      ∀ x y, InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 x y →
        ∀ t, 0 ≤ t → x t = xh t ∧ y t = yh t

/-- Acemoglu, Theorem 7.16, MS p. 288: false as printed (same counterexample as
`theorem_7_15_printed_false`; `M̂` does not depend on `x`, so it is concave). -/
theorem theorem_7_16_printed_false : ¬ printedTheorem_7_16 := by
  intro h
  obtain ⟨hF, hG, hFc, hGc, hFx, hFy, hGx, hGy⟩ := exhaust_data
  obtain ⟨hh, hpay⟩ := exhaust_admissible (x0 := 1) (a := 0) (x1 := -1 / 2) (by norm_num)
    (by norm_num)
  have hyh : ∀ t, exhaustY 1 0 t = -t := fun t => by simp [exhaustY]
  have hxh : ∀ t, exhaustX 1 0 t = Real.exp (-t) := fun t => by simp [exhaustX]
  have hopt := (h 1 exhaustF exhaustG (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ v => -Real.exp v) 1 (-1 / 2) (exhaustX 1 0) (exhaustY 1 0) Real.exp one_pos hFc hGc
    hFx hFy hGx hGy hF hG hh (fun t _ => by
      rw [hyh, Real.exp_neg]; field_simp; ring)
    (fun t _ => by simpa using Real.hasDerivAt_exp t)
    (Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => by
      rw [hxh, neg_mul, one_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf)
    ⟨0, ?_⟩ (fun t _ => by
      change ConcaveOn ℝ univ fun _ => sSup (range fun v => v + Real.exp t * -Real.exp v)
      exact concaveOn_const _ convex_univ)).1
  · obtain ⟨hh2, hpay2⟩ := exhaust_admissible (x0 := 1) (a := -1 / 2) (x1 := -1 / 2)
      (by norm_num) le_rfl
    have := hopt.2 _ _ hh2
    rw [hpay, hpay2, sub_zero, Real.log_one] at this
    have hlog : Real.log 1 < Real.log (1 - -1 / 2) := Real.log_lt_log one_pos (by norm_num)
    rw [Real.log_one] at hlog
    linarith
  · have hval : ∀ t, infHorizonValue (discountedF 1 exhaustF) (autonomousG exhaustG) (-1 / 2) t
        (exhaustX 1 0 t) = Real.exp (-t) * (Real.log (Real.exp (-t) + 1 / 2) - 1) := by
      intro t
      rw [exhaust_value (by rw [hxh]; linarith [Real.exp_pos (-t)]), hxh]
      ring_nf
    simp_rw [hval]
    have h1 : Tendsto (fun t : ℝ => Real.log (Real.exp (-t) + 1 / 2) - 1) atTop
        (𝓝 (Real.log (0 + 1 / 2) - 1)) :=
      ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.add_const _)).sub_const 1
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul h1


end DiscountedExamples

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Hotelling (Example 7.3) and Exercises 7.19, 7.22

Acemoglu, *Introduction to Modern Economic Growth*, Example 7.3 (MS pp. 288–290) and
Exercises 7.19, 7.22 (MS pp. 304–305).

* Example 7.3: `max ∫ e^{−ρt}u(y)` subject to `ẋ = −y`, `x(0) = 1`, `lim x ≥ 0`. If `u` is
  concave on `(0, ∞)` with derivative `u'`, `ŷ > 0` satisfies `u'(ŷ(t)) = μ₀e^{ρt}` (the
  Hotelling rule `μ̇ = ρμ` with (7.52)) and `x̂ → 0` (the whole resource is used), then the path
  is optimal against every admissible competitor with positive consumption: `example_7_3`.
  Consumption decreases (`example_7_3_decreasing`), `x̂(t) = 1 − ∫_0^t ŷ` and `∫_0^∞ ŷ = 1`
  (`example_7_3_resource`). Exercise 7.22 ((7.56) holds): `exercise_7_22`. Instance with
  `u = log`, `ρ = 1`: `ŷ = x̂ = e^{−t}`, `μ = eᵗ` (`example_7_3_log`).
* Exercise 7.19: `max ∫ e^{−ρt}[2y^{1/2} + x²/2]` subject to `ẋ = −ρxy`, `x(0) = 1`. The claimed
  solution `y = 1`, `x = e^{−ρt}`, `μ = e^{ρt}` violates (7.52) unless `ρ = 1`
  (`exercise_7_19_claimed_violates_7_52`); constant controls give payoffs at least `2√c/ρ`, so the
  problem has no optimum (`exercise_7_19_no_optimum`); part (4): `e^{−ρt}μ = 1 ↛ 0` while
  `e^{−ρt}μx = e^{−ρt} → 0` (`exercise_7_19_part4`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section Hotelling

variable {ρ μ0 : ℝ} {u u' : ℝ → ℝ}

/-- Acemoglu, Example 7.3 (Hotelling), MS pp. 288–290: the path with `u'(ŷ(t)) = μ₀e^{ρt}`,
`μ₀ > 0`, that uses up the resource is optimal against every admissible competitor with positive
consumption (the book's `u` is defined on nonnegative consumption). The costate `λ = e^{−ρt}μ`
is the constant `μ₀`. -/
theorem example_7_3 (hμ0 : 0 < μ0) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hu' : ∀ v, 0 < v → HasDerivAt u (u' v) v) {xh yh : ℝ → ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ fun _ v => u v) (autonomousG fun _ v => -v) 0 1 0
      xh yh)
    (hyh : ∀ t, 0 < t → 0 < yh t) (hfoc : ∀ t, 0 < t → u' (yh t) = μ0 * Real.exp (ρ * t))
    (hx0 : Tendsto xh atTop (𝓝 0)) {x y : ℝ → ℝ}
    (hc : InfHorizonAdmissible (discountedF ρ fun _ v => u v) (autonomousG fun _ v => -v) 0 1 0
      x y) (hy : ∀ t, 0 < t → 0 < y t) :
    infHorizonPayoff (discountedF ρ fun _ v => u v) 0 x y ≤
      infHorizonPayoff (discountedF ρ fun _ v => u v) 0 xh yh := by
  have key := infHorizon_payoff_le_of_remainder (c := 0) (lam := fun _ => μ0) (Hx := fun _ => 0)
    hh hc continuousOn_const ⟨∅, countable_empty, fun t _ _ => by simpa using hasDerivAt_const t μ0⟩
    (fun _ => intervalIntegrable_const) ?_ ?_
  · linarith
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine infHorizon_integral_nonpos hT countable_empty fun t ht _ => ?_
    have hs := RamseyCassKoopmans.concave_support hu (hyh t ht) (hy t ht) (hu' _ (hyh t ht))
    rw [hfoc t ht] at hs
    have he : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (-ρ * t)
    simp only [infHorizonRemainder, discountedF, autonomousG, zero_mul, sub_zero]
    have h2 := mul_le_mul_of_nonneg_left hs hE.le
    have h3 : Real.exp (-ρ * t) * (μ0 * Real.exp (ρ * t) * (y t - yh t)) = μ0 * (y t - yh t) := by
      linear_combination (μ0 * (y t - yh t)) * he
    nlinarith [h2, h3]
  · intro ε hε
    refine Eventually.frequently ?_
    have hδ : 0 < ε / (2 * μ0) := by positivity
    filter_upwards [hx0.eventually (gt_mem_nhds hδ), hc.limGe _ hδ] with t h1 h2
    have : μ0 * (xh t - x t) ≤ μ0 * (2 * (ε / (2 * μ0))) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0.le
    have h3 : μ0 * (2 * (ε / (2 * μ0))) = ε := by field_simp
    linarith

/-- Acemoglu, Example 7.3, MS p. 289: consumption decreases over time (`u'` strictly decreasing,
`ρ > 0`). -/
theorem example_7_3_decreasing (hρ : 0 < ρ) (hμ0 : 0 < μ0) (hanti : StrictAntiOn u' (Ioi 0))
    {yh : ℝ → ℝ} (hyh : ∀ t, 0 < t → 0 < yh t)
    (hfoc : ∀ t, 0 < t → u' (yh t) = μ0 * Real.exp (ρ * t)) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) : yh t < yh s := by
  by_contra hle
  push Not at hle
  have := hanti.antitoneOn (hyh s hs) (hyh t (hs.trans hst)) hle
  rw [hfoc s hs, hfoc t (hs.trans hst)] at this
  have h1 : Real.exp (ρ * t) ≤ Real.exp (ρ * s) := le_of_mul_le_mul_left this hμ0
  rw [Real.exp_le_exp] at h1
  nlinarith

/-- Acemoglu, Example 7.3, MS pp. 289–290: `x̂(t) = 1 − ∫_0^t ŷ` and, since `x̂ → 0`,
`∫_0^∞ ŷ = 1` (the condition that pins down `μ₀`). -/
theorem example_7_3_resource {F : ℝ → ℝ → ℝ} {xh yh : ℝ → ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ F) (autonomousG fun _ v => -v) 0 1 0 xh yh)
    (hx0 : Tendsto xh atTop (𝓝 0)) :
    (∀ t, 0 ≤ t → xh t = 1 - ∫ s in (0 : ℝ)..t, yh s) ∧
      Tendsto (fun t => ∫ s in (0 : ℝ)..t, yh s) atTop (𝓝 1) := by
  obtain ⟨S, hS, hd⟩ := hh.deriv
  have hx : ∀ t, 0 ≤ t → xh t = 1 - ∫ s in (0 : ℝ)..t, yh s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have := integral_eq_of_hasDerivAt_off_countable xh (fun s => -yh s) hS (hh.cont.mono hsub)
      (fun s hs => by
        rw [min_eq_left ht, max_eq_right ht] at hs
        exact hd s hs.1.1 hs.2) (hh.intg t)
    rw [intervalIntegral.integral_neg, hh.init] at this
    linarith
  refine ⟨hx, ?_⟩
  have : Tendsto (fun t => 1 - xh t) atTop (𝓝 (1 - 0)) := hx0.const_sub 1
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hx t ht]
  ring

/-- Acemoglu, Exercise 7.22, MS p. 305: the Hotelling path satisfies the strong transversality
condition (7.56): `e^{−ρt}μ(t)x̂(t) = μ₀x̂(t) → 0`. -/
theorem exercise_7_22 {xh : ℝ → ℝ} (hx0 : Tendsto xh atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-ρ * t) * (μ0 * Real.exp (ρ * t)) * xh t) atTop (𝓝 0) := by
  have := hx0.const_mul μ0
  rw [mul_zero] at this
  refine this.congr fun t => ?_
  have he : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(μ0 * xh t)) * he

/-- Acemoglu, Example 7.3 with `u = log`, `ρ = 1`: `ŷ = x̂ = e^{−t}`, `μ = eᵗ` is admissible
(payoff `−1`), optimal against admissible competitors with positive consumption, decreasing,
uses up the resource and satisfies (7.56). -/
theorem example_7_3_log :
    InfHorizonAdmissible (discountedF 1 fun _ v => Real.log v) (autonomousG fun _ v => -v) 0 1 0
        (fun t => Real.exp (-t)) (fun t => Real.exp (-t)) ∧
      (∀ x y, InfHorizonAdmissible (discountedF 1 fun _ v => Real.log v)
          (autonomousG fun _ v => -v) 0 1 0 x y → (∀ t, 0 < t → 0 < y t) →
        infHorizonPayoff (discountedF 1 fun _ v => Real.log v) 0 x y ≤
          infHorizonPayoff (discountedF 1 fun _ v => Real.log v) 0 (fun t => Real.exp (-t))
            (fun t => Real.exp (-t))) ∧
      Tendsto (fun t => Real.exp (-1 * t) * (1 * Real.exp (1 * t)) * Real.exp (-t)) atTop
        (𝓝 0) := by
  have hx0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF 1 (fun _ v => Real.log v) t (Real.exp (-t)) (Real.exp (-t))) atTop
      (𝓝 (0 - 1)) := by
    simpa [discountedF] using discounted_integral_lin_tendsto 0
  have hh : InfHorizonAdmissible (discountedF 1 fun _ v => Real.log v) (autonomousG fun _ v => -v)
      0 1 0 (fun t => Real.exp (-t)) (fun t => Real.exp (-t)) :=
    InfHorizonAdmissible.of_continuous (by simp) (by fun_prop)
      (fun t _ => by simpa [autonomousG] using (hasDerivAt_neg t).exp)
      (by simp only [discountedF, Real.log_exp]; fun_prop)
      (by simp only [autonomousG]; fun_prop)
      (fun ε hε => Eventually.of_forall fun t => by linarith [Real.exp_pos (-t)]) ⟨_, hlim⟩
  refine ⟨hh, fun x y hc hy => example_7_3 (μ0 := 1) (u' := fun v => v⁻¹) one_pos
    (strictConcaveOn_log_Ioi.concaveOn) (fun v hv => Real.hasDerivAt_log hv.ne') hh
    (fun t _ => Real.exp_pos _) (fun t _ => by simp [Real.exp_neg]) hx0 hc hy,
    exercise_7_22 hx0⟩

end Hotelling

section Exercise719

/-- Exercise 7.19's payoff flow `2y^{1/2} + x²/2`. -/
noncomputable def ex719F : ℝ → ℝ → ℝ := fun z v => 2 * Real.sqrt v + z ^ 2 / 2

/-- Exercise 7.19's law of motion `−ρxy`. -/
def ex719G (ρ : ℝ) : ℝ → ℝ → ℝ := fun z v => -ρ * z * v

/-- Acemoglu, Exercise 7.19(3), MS p. 304: at the claimed solution (`y = 1`, `x = e^{−ρt}`,
`μ = e^{ρt}`), `Ĥ_y = F_y + μG_y = 1 − ρ`, so (7.52) fails unless `ρ = 1`. -/
theorem exercise_7_19_claimed_violates_7_52 (ρ t : ℝ) :
    HasDerivAt (fun v => ex719F (Real.exp (-ρ * t)) v) 1 1 ∧
      HasDerivAt (fun v => ex719G ρ (Real.exp (-ρ * t)) v) (-ρ * Real.exp (-ρ * t)) 1 ∧
      1 + Real.exp (ρ * t) * (-ρ * Real.exp (-ρ * t)) = 1 - ρ := by
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun v => 2 * Real.sqrt v + Real.exp (-ρ * t) ^ 2 / 2) 1 1
    have h := ((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).add_const
      (Real.exp (-ρ * t) ^ 2 / 2)
    convert h using 1
    norm_num
  · simpa [ex719G] using (hasDerivAt_id' (1 : ℝ)).const_mul (-ρ * Real.exp (-ρ * t))
  · have : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-ρ) * this

/-- Acemoglu, Exercise 7.19(4), MS p. 305: `e^{−ρt}μ(t) = 1` does not tend to `0`, while
`e^{−ρt}μ(t)x(t) = e^{−ρt} → 0` (`ρ > 0`). -/
theorem exercise_7_19_part4 {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Tendsto (fun t => Real.exp (-ρ * t) * Real.exp (ρ * t)) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (-ρ * t) * Real.exp (ρ * t) * Real.exp (-ρ * t)) atTop
        (𝓝 0) := by
  have he : ∀ t, Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := fun t => by
    rw [← Real.exp_add]; simp
  simp_rw [he, one_mul]
  refine ⟨fun h => ?_, ?_⟩
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this
  · have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    simpa [Function.comp_def, neg_mul] using this

/-- `∫_0^T e^{−kt} = (1 − e^{−kT})/k` for `k ≠ 0`. -/
theorem ex719_integral_exp {k : ℝ} (hk : k ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-k * t) = (1 - Real.exp (-k * T)) / k := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -Real.exp (-k * s) / k)
      (Real.exp (-k * t)) t := by
    intro t _
    have h0 : HasDerivAt (fun s => -k * s) (-k) t := by
      simpa using (hasDerivAt_id t).const_mul (-k)
    have h : HasDerivAt (fun s => -Real.exp (-k * s) / k) (-(Real.exp (-k * t) * (-k)) / k) t :=
      (h0.exp.neg).div_const k
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  simp
  ring

/-- Acemoglu, Exercise 7.19, MS pp. 304–305: a constant control `c > 0` (with
`x(t) = e^{−ρct}`) is admissible with payoff `2√c/ρ + 1/(2ρ(1 + 2c))`. -/
theorem exercise_7_19_constant {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    InfHorizonAdmissible (discountedF ρ ex719F) (autonomousG (ex719G ρ)) 0 1 0
        (fun t => Real.exp (-(ρ * c) * t)) (fun _ => c) ∧
      infHorizonPayoff (discountedF ρ ex719F) 0 (fun t => Real.exp (-(ρ * c) * t)) (fun _ => c) =
        2 * Real.sqrt c / ρ + 1 / (2 * (ρ + 2 * ρ * c)) := by
  have hk : ρ + 2 * ρ * c ≠ 0 := by positivity
  have hflow : ∀ t, discountedF ρ ex719F t (Real.exp (-(ρ * c) * t)) c =
      2 * Real.sqrt c * Real.exp (-ρ * t) + 1 / 2 * Real.exp (-(ρ + 2 * ρ * c) * t) := by
    intro t
    simp only [discountedF, ex719F]
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-ρ * t)) 2, mul_div_assoc', ← Real.exp_add]
    ring_nf
  have hint : ∀ T, ∫ t in (0 : ℝ)..T, discountedF ρ ex719F t (Real.exp (-(ρ * c) * t)) c =
      2 * Real.sqrt c * ((1 - Real.exp (-ρ * T)) / ρ) +
        1 / 2 * ((1 - Real.exp (-(ρ + 2 * ρ * c) * T)) / (ρ + 2 * ρ * c)) := by
    intro T
    simp_rw [hflow]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ex719_integral_exp hρ.ne', ex719_integral_exp hk]
  have he : ∀ k : ℝ, 0 < k → Tendsto (fun T : ℝ => Real.exp (-k * T)) atTop (𝓝 0) := by
    intro k hk
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    simpa [Function.comp_def, neg_mul] using this
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF ρ ex719F t (Real.exp (-(ρ * c) * t)) c) atTop
      (𝓝 (2 * Real.sqrt c / ρ + 1 / (2 * (ρ + 2 * ρ * c)))) := by
    simp_rw [hint]
    have h1 := ((((he ρ hρ).const_sub 1).div_const ρ).const_mul (2 * Real.sqrt c)).add
      ((((he (ρ + 2 * ρ * c) (by positivity)).const_sub 1).div_const (ρ + 2 * ρ * c)).const_mul
        (1 / 2))
    have hv : 2 * Real.sqrt c * ((1 - 0) / ρ) + 1 / 2 * ((1 - 0) / (ρ + 2 * ρ * c)) =
        2 * Real.sqrt c / ρ + 1 / (2 * (ρ + 2 * ρ * c)) := by
      simp only [sub_zero]
      field_simp
    rw [hv] at h1
    exact h1
  refine ⟨InfHorizonAdmissible.of_continuous (by simp) (by fun_prop) (fun t _ => ?_)
    (by simp only [discountedF, ex719F]; fun_prop) (by simp only [autonomousG, ex719G]; fun_prop)
    (fun ε hε => Eventually.of_forall fun t => by linarith [Real.exp_pos (-(ρ * c) * t)])
    ⟨_, hlim⟩, infHorizonPayoff_eq_of_tendsto hlim⟩
  have h0 : HasDerivAt (fun s => -(ρ * c) * s) (-(ρ * c)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(ρ * c))
  have hval : autonomousG (ex719G ρ) t (Real.exp (-(ρ * c) * t)) c =
      Real.exp (-(ρ * c) * t) * (-(ρ * c)) := by
    simp only [autonomousG, ex719G]
    ring
  rw [hval]
  exact h0.exp

/-- Acemoglu, Exercise 7.19(3), MS p. 304: false as printed. The problem has no optimal pair at
all: constant controls give payoffs at least `2√c/ρ`, which is unbounded. -/
theorem exercise_7_19_no_optimum {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ x y, InfHorizonOptimal (discountedF ρ ex719F) (autonomousG (ex719G ρ)) 0 1 0 x y := by
  rintro ⟨x, y, hopt⟩
  set P := infHorizonPayoff (discountedF ρ ex719F) 0 x y
  set c := (ρ * (|P| + 1) / 2) ^ 2 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨hadm, hpay⟩ := exercise_7_19_constant hρ hc
  have := hopt.2 _ _ hadm
  rw [hpay] at this
  have hsq : Real.sqrt c = ρ * (|P| + 1) / 2 := Real.sqrt_sq (by positivity)
  rw [hsq] at this
  have h1 : 2 * (ρ * (|P| + 1) / 2) / ρ = |P| + 1 := by field_simp
  have h2 : 0 < 1 / (2 * (ρ + 2 * ρ * c)) := by positivity
  have h3 := le_abs_self P
  linarith

end Exercise719

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Time consistency and exponential discounting (Acemoglu, Exercise 7.21(2))

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 7.21, MS p. 305. With payoff
`β(t)f(x, y)` and autonomous `g`, the self at date `s` evaluates the continuation with weights
`β(t − s)` on dates `t ≥ s`, the date-0 self with weights `β(t)`. Both rank every continuation
plan in the same way for every payoff stream exactly when the weights are proportional:
`TimeConsistentDiscount β` (for each `s ≥ 0` there is `k > 0` with `β(t − s) = kβ(t)` for
`t ≥ s`). (That proportionality is necessary for agreement on all streams is the economic step
of the exercise and is taken as the definition here.)

* `exercise_7_21_exp_consistent`: exponential discounting `β(t) = e^{−ρt}` is time consistent.
* `exercise_7_21_consistent_exp`: a positive, continuous, time-consistent `β` with `β(0) = 1` is
  exponential on `[0, ∞)` (via the multiplicative Cauchy equation `β(a + b) = β(a)β(b)`,
  `exercise_7_21_cauchy`, and continuity of additive maps); `ρ ≥ 0` iff `β(1) ≤ 1`
  (`exercise_7_21_rho_nonneg`).
-/

namespace Acemoglu.OptimalControl

open Set

section TimeConsistency

/-- Acemoglu, Exercise 7.21(2), MS p. 305: the date-`s` weights `β(t − s)` on dates `t ≥ s` are
proportional to the date-0 weights `β(t)`. -/
def TimeConsistentDiscount (β : ℝ → ℝ) : Prop :=
  ∀ s, 0 ≤ s → ∃ k > 0, ∀ t, s ≤ t → β (t - s) = k * β t

/-- Exercise 7.21(2), "if": exponential discounting is time consistent. -/
theorem exercise_7_21_exp_consistent (ρ : ℝ) :
    TimeConsistentDiscount fun t => Real.exp (-ρ * t) := fun s _ =>
  ⟨Real.exp (ρ * s), Real.exp_pos _, fun t _ => by rw [← Real.exp_add]; ring_nf⟩

/-- Exercise 7.21(2): time consistency with `β(0) = 1` and `β > 0` gives the multiplicative
Cauchy equation `β(a + b) = β(a)β(b)` for `a, b ≥ 0`. -/
theorem exercise_7_21_cauchy {β : ℝ → ℝ} (h0 : β 0 = 1) (hpos : ∀ t, 0 ≤ t → 0 < β t)
    (h : TimeConsistentDiscount β) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    β (a + b) = β a * β b := by
  obtain ⟨k, -, hk⟩ := h a ha
  have h1 := hk a le_rfl
  rw [sub_self, h0] at h1
  have h2 := hk (a + b) (by linarith)
  rw [add_sub_cancel_left] at h2
  have hka : k = (β a)⁻¹ := eq_inv_of_mul_eq_one_left h1.symm
  rw [hka] at h2
  field_simp [(hpos a ha).ne'] at h2
  linarith

/-- Exercise 7.21(2), "only if": a positive, continuous, time-consistent discount factor with
`β(0) = 1` is exponential on `[0, ∞)`. -/
theorem exercise_7_21_consistent_exp {β : ℝ → ℝ} (h0 : β 0 = 1)
    (hpos : ∀ t, 0 ≤ t → 0 < β t) (hc : ContinuousOn β (Ici 0)) (h : TimeConsistentDiscount β) :
    ∀ t, 0 ≤ t → β t = Real.exp (-(-Real.log (β 1)) * t) := by
  set g : ℝ → ℝ := fun t => Real.log (β t) with hg
  have hadd : ∀ a b, 0 ≤ a → 0 ≤ b → g (a + b) = g a + g b := fun a b ha hb => by
    simp only [hg, exercise_7_21_cauchy h0 hpos h ha hb]
    exact Real.log_mul (hpos a ha).ne' (hpos b hb).ne'
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hgc : Continuous fun t => g (max t 0) := by
    have : ContinuousOn g (Ici 0) := fun t ht =>
      (Real.continuousAt_log (hpos t ht).ne').comp_continuousWithinAt (hc t ht)
    exact this.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  set G : ℝ → ℝ := fun t => if 0 ≤ t then g (max t 0) else -g (max (-t) 0) with hG
  have hGpos : ∀ t, 0 ≤ t → G t = g t := fun t ht => by simp [hG, ht]
  have hGneg : ∀ t, t < 0 → G t = -g (-t) := fun t ht => by
    simp [hG, not_le.2 ht, max_eq_left (by linarith : (0 : ℝ) ≤ -t)]
  have hGadd : ∀ a b, G (a + b) = G a + G b := by
    intro a b
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · rw [hGpos _ (by linarith), hGpos a ha, hGpos b hb, hadd a b ha hb]
    · rw [hGpos a ha, hGneg b hb]
      rcases le_or_gt 0 (a + b) with hab | hab
      · rw [hGpos _ hab]
        have := hadd (a + b) (-b) hab (by linarith)
        rw [show a + b + -b = a by ring] at this
        linarith
      · rw [hGneg _ hab]
        have := hadd a (-(a + b)) ha (by linarith)
        rw [show a + -(a + b) = -b by ring] at this
        linarith
    · rw [hGneg a ha, hGpos b hb]
      rcases le_or_gt 0 (a + b) with hab | hab
      · rw [hGpos _ hab]
        have := hadd (a + b) (-a) hab (by linarith)
        rw [show a + b + -a = b by ring] at this
        linarith
      · rw [hGneg _ hab]
        have := hadd b (-(a + b)) hb (by linarith)
        rw [show b + -(a + b) = -a by ring] at this
        linarith
    · rw [hGneg _ (by linarith), hGneg a ha, hGneg b hb]
      have := hadd (-a) (-b) (by linarith) (by linarith)
      rw [show -a + -b = -(a + b) by ring] at this
      linarith
  have hGc : Continuous G := by
    refine Continuous.if_le hgc ?_ continuous_const continuous_id fun t ht => ?_
    · exact (hgc.comp continuous_neg).neg
    · rw [← ht]
      simp [hg0]
  set Φ : ℝ →+ ℝ := ⟨⟨G, by simp [hGpos 0 le_rfl, hg0]⟩, hGadd⟩ with hΦ
  have hlin : ∀ t, G t = t * G 1 := fun t => by
    have := map_real_smul Φ hGc t 1
    simpa [hΦ] using this
  intro t ht
  have hβ : β t = Real.exp (g t) := (Real.exp_log (hpos t ht)).symm
  rw [hβ, ← hGpos t ht, hlin t, hGpos 1 zero_le_one]
  congr 1
  simp only [hg]
  ring

/-- Exercise 7.21(2): the discount rate `ρ = −log β(1)` is nonnegative iff `β(1) ≤ 1`. -/
theorem exercise_7_21_rho_nonneg {β : ℝ → ℝ} (h1 : 0 < β 1) :
    0 ≤ -Real.log (β 1) ↔ β 1 ≤ 1 := by
  rw [neg_nonneg]
  exact Real.log_nonpos_iff h1.le |>.trans (by constructor <;> intro h <;> linarith)

end TimeConsistency

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Existence of solutions (Acemoglu, §7.6, Theorem 7.17)

Acemoglu, *Introduction to Modern Economic Growth*, §7.6, MS p. 290.

(7.59) defines the feasible controls as the Lebesgue integrable `y : ℝ₊ → Y` whose state
`x(t) = x₀ + ∫_0^t g(x, y)` satisfies the constraints; Theorem 7.17 claims a maximiser of
`∫_0^∞ e^{−ρt}f(x, y)` exists when `f`, `g` are continuous, `ρ > 0`, `Y`, `X` are compact and the
feasible set is nonempty.

* `ExistenceFeasible` is (7.59) as printed (controls integrable on `ℝ₊`), `existenceObjective` is
  (7.47) as a Lebesgue integral over `(0, ∞)`.
* Theorem 7.17 is false as printed: `theorem_7_17_printed_false`. With `f = y`, `g = 0`,
  `Y = {0, 1}`, `X = {0}`, the objective of every feasible control is `< 1` (an integrable
  `{0, 1}`-valued control is `0` on a set of infinite measure), while `y = 1_{[0, T]}` gives
  `1 − e^{−T} → 1`. The book's proof uses a compactness in the product topology that the space
  of integrable controls does not have.
* The survey's counterexample (`Y = {−1, 1}`, `f = −x²`, `ẋ = y`: chattering) needs controls that
  are only locally integrable (under the printed (7.59) it has no feasible control at all); it
  refutes the theorem for measurable controls (`ExistenceFeasibleLocal`,
  `theorem_7_17_printed_false_nonconvex` in `ExistenceChattering`). Both
  defects are removed by the Filippov–Cesari conditions with measurable controls (`Y` convex,
  `g` affine and `f` concave in `y`): `ExistenceFilippovCesari` (statement of the corrected
  theorem; its proof, by weak compactness, is deferred, decision 6) with the conditions holding in
  `existence_filippovCesari_instance_hyp` and the conclusion in
  `existence_filippovCesari_instance`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section Existence

/-- Acemoglu, (7.59), MS p. 290, as printed: `y` is Lebesgue integrable on `ℝ₊` with values in
`Y`, the state solves `x(t) = x₀ + ∫_0^t g(x, y)`, stays in `X`, and `lim x ≥ x₁`. -/
def ExistenceFeasible (g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  IntegrableOn y (Ioi 0) ∧ Measurable y ∧ (∀ t, 0 ≤ t → y t ∈ Y) ∧
    (∀ T, IntervalIntegrable (fun s => g (x s) (y s)) volume 0 T) ∧
    (∀ t, 0 ≤ t → x t = x0 + ∫ s in (0 : ℝ)..t, g (x s) (y s)) ∧ (∀ t, 0 ≤ t → x t ∈ X) ∧
    infHorizon_LimGe x x1

/-- Acemoglu, (7.47), MS p. 285: the objective `∫_0^∞ e^{−ρt}f(x(t), y(t)) dt` (Lebesgue). -/
noncomputable def existenceObjective (ρ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-ρ * t) * f (x t) (y t)

/-- Acemoglu, Theorem 7.17 (existence of solutions) as printed, MS p. 290. -/
def printedTheorem_7_17 : Prop :=
  ∀ (ρ : ℝ) (f g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ), 0 < ρ →
    Continuous (fun p : ℝ × ℝ => f p.1 p.2) → Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
    IsCompact Y → IsCompact X → (∃ x y, ExistenceFeasible g Y X x0 x1 x y) →
    ∃ x y, ExistenceFeasible g Y X x0 x1 x y ∧
      ∀ x' y', ExistenceFeasible g Y X x0 x1 x' y' →
        existenceObjective ρ f x' y' ≤ existenceObjective ρ f x y

/-- The counterexample's controls `y_T = 1_{(−∞, T]}` are feasible with objective `1 − e^{−T}`. -/
theorem existence_counterexample_family {T : ℝ} (hT : 0 ≤ T) :
    ExistenceFeasible (fun _ _ => 0) {0, 1} {0} 0 0 (fun _ => 0) ((Iic T).indicator fun _ => 1) ∧
      existenceObjective 1 (fun _ v => v) (fun _ => 0) ((Iic T).indicator fun _ => 1) =
        1 - Real.exp (-T) := by
  refine ⟨⟨?_, measurable_const.indicator measurableSet_Iic, fun t _ => ?_, fun _ => by simp,
    fun t _ => by simp, fun t _ => rfl, fun ε hε => Eventually.of_forall fun _ => by linarith⟩, ?_⟩
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    refine (integrableOn_const_iff (C := (1 : ℝ))).2 (Or.inr ?_)
    refine lt_of_le_of_lt (measure_mono (t := Icc 0 T) fun s hs => ⟨le_of_lt hs.2, hs.1⟩) ?_
    simp
  · by_cases h : t ≤ T <;> simp [indicator, h]
  · unfold existenceObjective
    have : (fun t => Real.exp (-1 * t) * (Iic T).indicator (fun _ => (1 : ℝ)) t) =
        (Iic T).indicator fun t => Real.exp (-t) := by
      funext t
      by_cases h : t ∈ Iic T <;> simp [indicator, h]
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t :=
      fun t _ => by convert ((hasDerivAt_neg t).exp).fun_neg using 1; ring
    rw [this, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring

/-- In the counterexample every feasible control has objective `< 1`. -/
theorem existence_counterexample_lt_one {x y : ℝ → ℝ}
    (h : ExistenceFeasible (fun _ _ => 0) {0, 1} {0} 0 0 x y) :
    existenceObjective 1 (fun _ v => v) x y < 1 := by
  obtain ⟨hint, hmeas, hY, -⟩ := h
  have hE : IntegrableOn (fun t => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hEy : IntegrableOn (fun t => Real.exp (-1 * t) * y t) (Ioi 0) := by
    refine Integrable.bdd_mul (c := 1) hint (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    simp only [mem_Ioi] at ht
    linarith
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) = 1 := by simpa using integral_exp_neg_Ioi_zero
  have hdiff : 1 - existenceObjective 1 (fun _ v => v) x y =
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - y t) := by
    have : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - y t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t)) - ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * y t := by
      rw [← integral_sub hE hEy]
      congr 1
      funext t
      ring
    rw [this, h1]
    rfl
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-1 * t) * (1 - y t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := hY t (le_of_lt ht)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h0 | h0 <;> simp [h0, (Real.exp_pos _).le]
  have hi : Integrable (fun t => Real.exp (-1 * t) * (1 - y t)) (volume.restrict (Ioi 0)) := by
    have := hE.sub hEy
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  suffices hpos : 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - y t) by linarith
  rcases (integral_nonneg_of_ae hnn).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 heq.symm
  have hy1 : y =ᵐ[volume.restrict (Ioi 0)] fun _ => 1 := by
    filter_upwards [hz] with t ht
    simp only [Pi.zero_apply, mul_eq_zero, (Real.exp_pos _).ne', false_or] at ht
    linarith
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := hint.congr_fun_ae hy1
  rw [integrableOn_const_iff] at hc
  simp at hc

/-- Acemoglu, Theorem 7.17, MS p. 290: false as printed. With `f = y`, `g = 0`, `Y = {0, 1}`,
`X = {0}`, `x₀ = x₁ = 0`, `ρ = 1`, every feasible control has objective `< 1` and
`1_{[0, T]}` has objective `1 − e^{−T}`: the supremum `1` is not attained. -/
theorem theorem_7_17_printed_false : ¬ printedTheorem_7_17 := by
  intro h
  obtain ⟨x, y, hxy, hmax⟩ := h 1 (fun _ v => v) (fun _ _ => 0) {0, 1} {0} 0 0 one_pos
    (by fun_prop) continuous_const (Set.toFinite _).isCompact isCompact_singleton
    ⟨_, _, (existence_counterexample_family le_rfl).1⟩
  have hlt := existence_counterexample_lt_one hxy
  obtain ⟨T, hT, hTe⟩ : ∃ T : ℝ, 0 ≤ T ∧ Real.exp (-T) <
      1 - existenceObjective 1 (fun _ v => v) x y := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (sub_pos.2 hlt))).and
      (eventually_ge_atTop 0)
    obtain ⟨T, h1, h2⟩ := this.exists
    exact ⟨T, h2, h1⟩
  obtain ⟨hf, hv⟩ := existence_counterexample_family hT
  have := hmax _ _ hf
  rw [hv] at this
  linarith

/-- The local reading of (7.59): measurable `Y`-valued controls (locally integrable), with no
integrability over `ℝ₊`. -/
def ExistenceFeasibleLocal (g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  Measurable y ∧ (∀ t, 0 ≤ t → y t ∈ Y) ∧
    (∀ T, IntervalIntegrable (fun s => g (x s) (y s)) volume 0 T) ∧
    (∀ t, 0 ≤ t → x t = x0 + ∫ s in (0 : ℝ)..t, g (x s) (y s)) ∧ (∀ t, 0 ≤ t → x t ∈ X) ∧
    infHorizon_LimGe x x1

/-- Theorem 7.17 corrected (Filippov–Cesari, measurable controls): with `f`, `g` continuous,
`ρ > 0`, `Y` compact and convex, `X` compact, `g` affine in `y` (`g(x, y) = a(x) + b(x) y`) and
`f` concave in `y`, and a feasible control, an optimum exists. This is the statement; the general
proof (weak compactness of controls) is deferred (decision 6). -/
def ExistenceFilippovCesari (ρ : ℝ) (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (Y X : Set ℝ)
    (x0 x1 : ℝ) : Prop :=
  0 < ρ → Continuous (fun p : ℝ × ℝ => f p.1 p.2) → Continuous a → Continuous b →
    IsCompact Y → Convex ℝ Y → IsCompact X → (∀ z, ConcaveOn ℝ Y (f z)) →
    (∃ x y, ExistenceFeasibleLocal (fun z v => a z + b z * v) Y X x0 x1 x y) →
    ∃ x y, ExistenceFeasibleLocal (fun z v => a z + b z * v) Y X x0 x1 x y ∧
      ∀ x' y', ExistenceFeasibleLocal (fun z v => a z + b z * v) Y X x0 x1 x' y' →
        existenceObjective ρ f x' y' ≤ existenceObjective ρ f x y

/-- The corrected existence statement, instance: `f = −x²`, `ẋ = y`, `Y = X = [−1, 1]`,
`x₀ = 0`, `x₁ = −1`, `ρ = 1`: the conclusion holds (`y = 0` is optimal with objective `0`). -/
theorem existence_filippovCesari_instance :
    ExistenceFilippovCesari 1 (fun z _ => -z ^ 2) (fun _ => 0) (fun _ => 1) (Icc (-1) 1)
      (Icc (-1) 1) 0 (-1) := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨fun _ => 0, fun _ => 0, ⟨measurable_const, fun _ _ => by simp, fun _ => by simp,
    fun t _ => by simp, fun _ _ => by simp, fun ε hε => Eventually.of_forall fun _ => by linarith⟩,
    fun x' y' _ => ?_⟩
  have h0 : existenceObjective 1 (fun z _ => -z ^ 2) (fun _ => 0) (fun _ => 0) = 0 := by
    simp [existenceObjective]
  rw [h0, existenceObjective]
  refine integral_nonpos fun t => ?_
  change Real.exp (-1 * t) * -x' t ^ 2 ≤ 0
  have := sq_nonneg (x' t)
  have := (Real.exp_pos (-1 * t)).le
  nlinarith

/-- The hypotheses of the corrected statement hold in the instance (so the instance is not
vacuous). -/
theorem existence_filippovCesari_instance_hyp :
    Continuous (fun p : ℝ × ℝ => -p.1 ^ 2) ∧ IsCompact (Icc (-1 : ℝ) 1) ∧
      Convex ℝ (Icc (-1 : ℝ) 1) ∧ (∀ z : ℝ, ConcaveOn ℝ (Icc (-1 : ℝ) 1) fun _ => -z ^ 2) ∧
      ExistenceFeasibleLocal (fun z v => (fun _ => (0 : ℝ)) z + (fun _ => (1 : ℝ)) z * v)
        (Icc (-1) 1) (Icc (-1) 1) 0 (-1) (fun _ => 0) (fun _ => 0) :=
  ⟨by fun_prop, isCompact_Icc, convex_Icc _ _, fun z => concaveOn_const _ (convex_Icc _ _),
    measurable_const, fun _ _ => by simp, fun _ => by simp, fun t _ => by simp,
    fun _ _ => by simp, fun ε hε => Eventually.of_forall fun _ => by linarith⟩

end Existence

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Theorem 7.17 without convexity: chattering (Acemoglu, §7.6)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.17, MS p. 290, under the local
reading of (7.59) (measurable controls, `ExistenceFeasibleLocal`). The survey's counterexample:
`max ∫_0^∞ e^{−t}(−x²)` subject to `ẋ = y`, `y(t) ∈ Y = {−1, 1}`, `x(t) ∈ X = [−1, 1]`,
`x(0) = 0`.

* `chatter_feasible`, `chatter_objective_ge`: the square-wave controls `y_c(t) = sq(t/c)`
  (period `c`) keep `|x| ≤ c`, so their objective is at least `−c²`.
* `chatter_objective_neg`: every feasible control has objective `< 0` (objective `0` forces
  `x ≡ 0`, hence `y = ẋ = 0` almost everywhere by the Lebesgue differentiation theorem,
  impossible with `y ∈ {−1, 1}`).
* `theorem_7_17_printed_false_nonconvex`: hence no maximiser exists: Theorem 7.17 also fails with
  measurable controls, because the velocity set `{g(x, y) : y ∈ Y}` is not convex.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section ExistenceChattering

/-- The square wave `sq(t) = 1` if `frac(t) < 1/2`, `−1` otherwise. -/
noncomputable def chatterSq (t : ℝ) : ℝ := if Int.fract t < 1 / 2 then 1 else -1

theorem chatterSq_measurable : Measurable chatterSq :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const
    measurable_const

theorem chatterSq_abs (t : ℝ) : |chatterSq t| = 1 := by
  unfold chatterSq
  split_ifs <;> simp

theorem chatterSq_intervalIntegrable (a b : ℝ) : IntervalIntegrable chatterSq volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
    chatterSq_measurable.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simp [chatterSq_abs]

theorem chatterSq_periodic : Function.Periodic chatterSq 1 := fun t => by
  simp [chatterSq, Int.fract_add_one]

theorem chatterSq_integral_one : ∫ t in (0 : ℝ)..1, chatterSq t = 0 := by
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), chatterSq t = ∫ t in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (1 / 2 : ℝ)).ae_notMem volume] with t ht htt
    rw [uIoc_of_le (by norm_num)] at htt
    have hlt : t < 1 / 2 := lt_of_le_of_ne htt.2 ht
    rw [chatterSq, Int.fract_eq_self.2 ⟨htt.1.le, by linarith⟩]
    simp only [hlt, ↓reduceIte]
  have h2 : ∫ t in (1 / 2 : ℝ)..1, chatterSq t = ∫ t in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht htt
    rw [uIoc_of_le (by norm_num)] at htt
    have hlt : t < 1 := lt_of_le_of_ne htt.2 ht
    rw [chatterSq, Int.fract_eq_self.2 ⟨by linarith [htt.1], hlt⟩]
    simp only [not_lt.2 htt.1.le, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals (chatterSq_intervalIntegrable 0 (1 / 2))
    (chatterSq_intervalIntegrable (1 / 2) 1), h1, h2]
  simp
  norm_num

theorem chatterSq_primitive_bound {t : ℝ} (ht : 0 ≤ t) : |∫ s in (0 : ℝ)..t, chatterSq s| ≤ 1 := by
  set n := ⌊t⌋₊ with hn
  have hn0 : ∫ s in (0 : ℝ)..(n : ℝ), chatterSq s = 0 := by
    have := chatterSq_periodic.intervalIntegral_add_zsmul_eq (n : ℤ) 0
      chatterSq_intervalIntegrable
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at this
    rw [this, chatterSq_integral_one, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (chatterSq_intervalIntegrable 0 n)
    (chatterSq_intervalIntegrable n t), hn0, zero_add]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := t)
    (C := 1) (f := chatterSq) fun s _ => by rw [Real.norm_eq_abs, chatterSq_abs]
  rw [Real.norm_eq_abs, one_mul] at hle
  have h1 : (n : ℝ) ≤ t := Nat.floor_le ht
  have h2 : t < n + 1 := Nat.lt_floor_add_one t
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - n)] at hle
  linarith

/-- The chattering state `x_c(t) = ∫_0^t sq(s/c) ds`. -/
noncomputable def chatterX (c t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, chatterSq (s / c)

theorem chatterX_bound {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : |chatterX c t| ≤ c := by
  rw [chatterX, intervalIntegral.integral_comp_div _ hc.ne', zero_div, smul_eq_mul, abs_mul,
    abs_of_pos hc]
  have := chatterSq_primitive_bound (div_nonneg ht hc.le)
  nlinarith

theorem chatterX_continuous (c : ℝ) : Continuous (chatterX c) :=
  intervalIntegral.continuous_primitive (fun a b => by
    refine IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
      (chatterSq_measurable.comp (measurable_id.div_const c)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    simp [chatterSq_abs]) 0

/-- The chattering pair is feasible (local reading) for `c ∈ (0, 1]`. -/
theorem chatter_feasible {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ExistenceFeasibleLocal (fun _ v => v) {-1, 1} (Icc (-1) 1) 0 (-1) (chatterX c)
      (fun t => chatterSq (t / c)) := by
  refine ⟨chatterSq_measurable.comp (measurable_id.div_const c), fun t _ => ?_, fun T => ?_,
    fun t _ => by simp [chatterX], fun t ht => ?_, fun ε hε => ?_⟩
  · change (if Int.fract (t / c) < 1 / 2 then (1 : ℝ) else -1) ∈ ({-1, 1} : Set ℝ)
    split_ifs <;> simp
  · refine IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
      (chatterSq_measurable.comp (measurable_id.div_const c)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    simp [chatterSq_abs]
  · have := abs_le.1 ((chatterX_bound hc ht).trans hc1)
    exact ⟨this.1, this.2⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have := abs_le.1 ((chatterX_bound hc ht).trans hc1)
    linarith [this.1]

/-- The chattering controls have objective at least `−c²`. -/
theorem chatter_objective_ge {c : ℝ} (hc : 0 < c) :
    -c ^ 2 ≤ existenceObjective 1 (fun z _ => -z ^ 2) (chatterX c) fun t => chatterSq (t / c) := by
  have hE : IntegrableOn (fun t => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hint : IntegrableOn (fun t => Real.exp (-1 * t) * -chatterX c t ^ 2) (Ioi 0) := by
    refine Integrable.mono' (hE.const_mul (c ^ 2)) ((by
      have := chatterX_continuous c
      fun_prop : Continuous fun t => Real.exp (-1 * t) * -chatterX c t ^ 2).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := chatterX_bound hc (le_of_lt ht)
    have hsq : chatterX c t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
      abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.exp_pos (-1 * t)]
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) = 1 := by simpa using integral_exp_neg_Ioi_zero
  have hle : ∫ t in Ioi (0 : ℝ), -c ^ 2 * Real.exp (-1 * t) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * -chatterX c t ^ 2 := by
    refine setIntegral_mono_on (hE.const_mul _) hint measurableSet_Ioi fun t ht => ?_
    have hb := chatterX_bound hc (le_of_lt ht)
    have hsq : chatterX c t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [Real.exp_pos (-1 * t)]
  rw [integral_const_mul, h1, mul_one] at hle
  exact hle

/-- Every feasible control of the chattering problem has objective `< 0`. -/
theorem chatter_objective_neg {x y : ℝ → ℝ}
    (h : ExistenceFeasibleLocal (fun _ v => v) {-1, 1} (Icc (-1) 1) 0 (-1) x y) :
    existenceObjective 1 (fun z _ => -z ^ 2) x y < 0 := by
  obtain ⟨hmeas, hY, hint, heq, hX, -⟩ := h
  have hint' : ∀ a b, IntervalIntegrable y volume a b := fun a b => (hint a).symm.trans (hint b)
  have hP : Continuous fun t => ∫ s in (0 : ℝ)..t, y s :=
    intervalIntegral.continuous_primitive hint' 0
  have hxc : ContinuousOn x (Ici 0) :=
    hP.continuousOn.congr fun t ht => by simpa using heq t ht
  have hE : IntegrableOn (fun t => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hint2 : IntegrableOn (fun t => Real.exp (-1 * t) * -x t ^ 2) (Ioi 0) := by
    refine Integrable.mono' hE ?_ ?_
    · have : ContinuousOn (fun t => Real.exp (-1 * t) * -x t ^ 2) (Ioi 0) :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-1 * t)).continuousOn.mul
          ((hxc.mono Ioi_subset_Ici_self).pow 2).neg
      exact this.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hb := hX t (le_of_lt ht)
      have hsq : x t ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.exp_pos (-1 * t)]
  have hnp : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => -(Real.exp (-1 * t) * -x t ^ 2) :=
    Eventually.of_forall fun t => by
      simp only [Pi.zero_apply, mul_neg, neg_neg]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hle : existenceObjective 1 (fun z _ => -z ^ 2) x y ≤ 0 := by
    have := integral_nonneg_of_ae hnp
    rw [integral_neg] at this
    exact neg_nonneg.1 this
  rcases hle.lt_or_eq with hlt | hzero
  · exact hlt
  exfalso
  have hz : (∫ t in Ioi (0 : ℝ), -(Real.exp (-1 * t) * -x t ^ 2)) = 0 := by
    rw [integral_neg]
    exact neg_eq_zero.2 hzero
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnp hint2.neg).1 hz
  have hnull : volume {t | 0 < t ∧ x t ≠ (fun _ => (0 : ℝ)) t} = 0 := by
    have hae' : ∀ᵐ t ∂(volume.restrict (Ioi 0)), -(Real.exp (-1 * t) * -x t ^ 2) = 0 := hae
    rw [ae_restrict_iff' measurableSet_Ioi] at hae'
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae'] with t ht hmem
    have := ht hmem.1
    simp only [mul_neg, neg_neg, mul_eq_zero, (Real.exp_pos _).ne', false_or,
      pow_eq_zero_iff (two_ne_zero)] at this
    exact hmem.2 this
  have hx0 : ∀ t, 0 ≤ t → x t = 0 := infHorizon_eq_of_null hxc continuousOn_const
    (by rw [heq 0 le_rfl]; simp) hnull
  have hLDT := (hint 2).ae_hasDerivAt_integral
  have hbad : volume (Ioo (0 : ℝ) 2) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hLDT] with t ht hmem
    have h02 : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le (by norm_num)
    have hd := ht (by rw [h02]; exact Ioo_subset_Icc_self hmem) 0
      (by rw [h02]; exact ⟨le_rfl, by norm_num⟩)
    have hev : (fun s => ∫ r in (0 : ℝ)..s, y r) =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hmem.1) fun s hs => by
        have h1 := heq s (le_of_lt hs)
        rw [hx0 s (le_of_lt hs)] at h1
        simpa using h1.symm
    have h0 := (hasDerivAt_const t (0 : ℝ)).unique (hd.congr_of_eventuallyEq hev.symm)
    have := hY t (le_of_lt hmem.1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h <;> simp only [h] at h0 <;> norm_num at h0
  simp at hbad

/-- Acemoglu, Theorem 7.17 under the local reading of (7.59) (measurable controls). -/
def printedTheorem_7_17_local : Prop :=
  ∀ (ρ : ℝ) (f g : ℝ → ℝ → ℝ) (Y X : Set ℝ) (x0 x1 : ℝ), 0 < ρ →
    Continuous (fun p : ℝ × ℝ => f p.1 p.2) → Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
    IsCompact Y → IsCompact X → (∃ x y, ExistenceFeasibleLocal g Y X x0 x1 x y) →
    ∃ x y, ExistenceFeasibleLocal g Y X x0 x1 x y ∧
      ∀ x' y', ExistenceFeasibleLocal g Y X x0 x1 x' y' →
        existenceObjective ρ f x' y' ≤ existenceObjective ρ f x y

/-- Acemoglu, Theorem 7.17, MS p. 290: false also with measurable controls, for lack of convexity
(survey's counterexample): with `f = −x²`, `ẋ = y ∈ {−1, 1}`, `X = [−1, 1]`, every feasible
objective is `< 0` but chattering makes it `≥ −c²` for every `c ∈ (0, 1]`. -/
theorem theorem_7_17_printed_false_nonconvex : ¬ printedTheorem_7_17_local := by
  intro h
  obtain ⟨x, y, hxy, hmax⟩ := h 1 (fun z _ => -z ^ 2) (fun _ v => v) {-1, 1} (Icc (-1) 1) 0 (-1)
    one_pos (by fun_prop) (by fun_prop) (Set.toFinite _).isCompact isCompact_Icc
    ⟨_, _, chatter_feasible one_pos le_rfl⟩
  have hneg := chatter_objective_neg hxy
  set J := existenceObjective 1 (fun z _ => -z ^ 2) x y
  set c := min 1 (Real.sqrt (-J) / 2) with hc
  have hsq : 0 < Real.sqrt (-J) := Real.sqrt_pos.2 (by linarith)
  have hcpos : 0 < c := lt_min one_pos (by positivity)
  have hc2 : c ^ 2 < -J := by
    have h1 : c ≤ Real.sqrt (-J) / 2 := min_le_right _ _
    have h2 : Real.sqrt (-J) ^ 2 = -J := Real.sq_sqrt (by linarith)
    nlinarith
  have := hmax _ _ (chatter_feasible hcpos (min_le_left _ _))
  have := chatter_objective_ge hcpos
  linarith

end ExistenceChattering

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 7.14(1), 7.17 and 7.18 (finite horizon)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 7.14, 7.17 and 7.18,
MS pp. 302–304.

* Exercise 7.14(1): integration by parts,
  `W = ∫_0^{t₁}[H + λ̇x] − λ(t₁)x(t₁) + λ(0)x₀`: `exercise_7_14_1`.
* Exercise 7.17 (`max ∫_0^1 f(x, y)`, `ẋ = y²`, `x(0) = 0`, `x(1) = 1`) is false as printed: for
  `f = 0`, both `y ≡ 1` and `y ≡ −1` are optimal (no uniqueness), and `y ≡ 1`, `λ ≡ 0` satisfies
  the conditions of Theorem 7.2 (`exercise_7_17_printed_false`). With the probably intended
  endpoint `x(1) = 0`, only `y = 0` is feasible (`exercise_7_17_corrected_feasible`) and the
  conditions fail whenever `f_y(0, 0) ≠ 0` (`exercise_7_17_corrected`): the problem is abnormal.
* Exercise 7.18 (`max −∫_0^1 x²`, `ẋ = y²`, `x(0) = 0`, `x(1) = 1`): every feasible payoff is
  negative, but `x = tⁿ` gives `−1/(2n + 1)`, so no solution exists at all
  (`exercise_7_18`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section FiniteHorizonExercises

/-- Acemoglu, Exercise 7.14(1), MS p. 302: with `ẋ = g` and any differentiable `λ`,
`∫_0^{t₁} f = ∫_0^{t₁}[f + λg + λ̇x] − λ(t₁)x(t₁) + λ(0)x(0)`. -/
theorem exercise_7_14_1 {f g : ℝ → ℝ → ℝ → ℝ} {x y lam lam' : ℝ → ℝ} {t1 : ℝ}
    (hx : ∀ t ∈ uIcc 0 t1, HasDerivAt x (g t (x t) (y t)) t)
    (hl : ∀ t ∈ uIcc 0 t1, HasDerivAt lam (lam' t) t)
    (hf : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1)
    (hg : IntervalIntegrable (fun t => g t (x t) (y t)) volume 0 t1)
    (hl' : IntervalIntegrable lam' volume 0 t1) :
    ∫ t in (0 : ℝ)..t1, f t (x t) (y t) =
      (∫ t in (0 : ℝ)..t1, (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t)) -
        lam t1 * x t1 + lam 0 * x 0 := by
  have hlc : ContinuousOn lam (uIcc 0 t1) := fun t ht => (hl t ht).continuousAt.continuousWithinAt
  have hxc : ContinuousOn x (uIcc 0 t1) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hl hx hl' hg
  have h1 : IntervalIntegrable (fun t => lam t * g t (x t) (y t)) volume 0 t1 :=
    hg.continuousOn_mul hlc
  have h2 : IntervalIntegrable (fun t => lam' t * x t) volume 0 t1 := hl'.mul_continuousOn hxc
  rw [intervalIntegral.integral_add (hf.add h1) h2, intervalIntegral.integral_add hf h1, hibp]
  ring

/-- Exercises 7.17–7.18: feasibility for `ẋ = y²` on `[0, 1]` with `x(0) = 0`, `x(1) = x₁`
(continuous control). -/
def SquareControlFeasible (x1 : ℝ) (x y : ℝ → ℝ) : Prop :=
  Continuous y ∧ (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (y t ^ 2) t) ∧ x 0 = 0 ∧ x 1 = x1

/-- Acemoglu, Exercise 7.17 as printed, MS p. 304: for every `C¹` `f`, the problem has a solution,
unique on `[0, 1]`, and it violates the conditions of Theorem 7.2 (no `C¹` costate with
`f_y + λ·2y = 0` and `λ̇ = −f_x` on `[0, 1]`). -/
def printedExercise_7_17 : Prop :=
  ∀ (f fx fy : ℝ → ℝ → ℝ), ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) →
    (∀ z v, HasDerivAt (fun z => f z v) (fx z v) z) →
    (∀ z v, HasDerivAt (fun v => f z v) (fy z v) v) →
    ∃ x y, SquareControlFeasible 1 x y ∧
      (∀ x' y', SquareControlFeasible 1 x' y' →
        ∫ t in (0 : ℝ)..1, f (x' t) (y' t) ≤ ∫ t in (0 : ℝ)..1, f (x t) (y t)) ∧
      (∀ x' y', SquareControlFeasible 1 x' y' →
        (∫ t in (0 : ℝ)..1, f (x t) (y t)) ≤ ∫ t in (0 : ℝ)..1, f (x' t) (y' t) →
        ∀ t ∈ Icc (0 : ℝ) 1, x' t = x t ∧ y' t = y t) ∧
      ¬ ∃ lam : ℝ → ℝ, ∀ t ∈ Icc (0 : ℝ) 1, fy (x t) (y t) + lam t * (2 * y t) = 0 ∧
        HasDerivAt lam (-(fx (x t) (y t) + lam t * 0)) t

/-- `x = t`, `y ≡ c` with `c² = 1` is feasible. -/
theorem squareControl_linear {c : ℝ} (hc : c ^ 2 = 1) :
    SquareControlFeasible 1 (fun t => t) (fun _ => c) :=
  ⟨continuous_const, fun t _ => by rw [hc]; exact hasDerivAt_id' t, rfl, rfl⟩

/-- Acemoglu, Exercise 7.17, MS p. 304: false as printed. For `f = 0` every feasible pair is
optimal; `y ≡ 1` and `y ≡ −1` are distinct solutions, and every solution together with `λ ≡ 0`
satisfies the conditions of Theorem 7.2. -/
theorem exercise_7_17_printed_false : ¬ printedExercise_7_17 := by
  intro h
  obtain ⟨x, y, hxy, -, huniq, hviol⟩ := h (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    contDiff_const (fun z _ => hasDerivAt_const z _) (fun _ v => hasDerivAt_const v _)
  apply hviol
  exact ⟨fun _ => 0, fun t _ => ⟨by ring, by simpa using hasDerivAt_const t (0 : ℝ)⟩⟩

/-- Exercise 7.17 (non-uniqueness): for `f = 0`, the two feasible pairs `y ≡ 1`, `y ≡ −1` have
the same (maximal) payoff and differ. -/
theorem exercise_7_17_not_unique :
    SquareControlFeasible 1 (fun t => t) (fun _ => 1) ∧
      SquareControlFeasible 1 (fun t => t) (fun _ => -1) ∧ (fun _ : ℝ => (1 : ℝ)) 0 ≠ -1 :=
  ⟨squareControl_linear (by norm_num), squareControl_linear (by norm_num), by norm_num⟩

/-- Exercise 7.17 corrected (endpoint `x(1) = 0`): the only feasible control is `0` on `(0, 1)`
(and the state is `0` on `[0, 1]`). -/
theorem exercise_7_17_corrected_feasible {x y : ℝ → ℝ} (h : SquareControlFeasible 0 x y) :
    (∀ t ∈ Icc (0 : ℝ) 1, x t = 0) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, y t = 0 := by
  obtain ⟨-, hd, h0, h1⟩ := h
  have hmono : MonotoneOn x (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => y t ^ 2) (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
      (fun t _ => sq_nonneg (y t))
    rw [interior_Icc] at ht
    exact (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
  have hx : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
    intro t ht
    have a := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    have b := hmono ht ⟨zero_le_one, le_rfl⟩ ht.2
    rw [h0] at a
    rw [h1] at b
    linarith
  refine ⟨hx, fun t ht => ?_⟩
  have hev : x =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hx s (Ioo_subset_Icc_self hs)
  have := (hasDerivAt_const t (0 : ℝ)).unique
    ((hd t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq hev.symm)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm

/-- Exercise 7.17 corrected: with `x(1) = 0` and `f_y(0, 0) ≠ 0`, no costate satisfies
`f_y + λ·2y = 0` at the (only) feasible pair: the problem is abnormal, so Theorem 7.2 as
printed (without `λ₀`) fails. -/
theorem exercise_7_17_corrected {fy : ℝ → ℝ → ℝ} (hfy : fy 0 0 ≠ 0) {x y : ℝ → ℝ}
    (h : SquareControlFeasible 0 x y) :
    ¬ ∃ lam : ℝ → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, fy (x t) (y t) + lam t * (2 * y t) = 0 := by
  rintro ⟨lam, hlam⟩
  obtain ⟨hx, hy⟩ := exercise_7_17_corrected_feasible h
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := hlam _ ht
  rw [hx _ (Ioo_subset_Icc_self ht), hy _ ht, mul_zero, mul_zero, add_zero] at this
  exact hfy this

/-- Acemoglu, Exercise 7.18, MS p. 304: `max −∫_0^1 x²` subject to `ẋ = y²`, `x(0) = 0`,
`x(1) = 1` has no solution (with continuous control, a fortiori no continuously differentiable
one): every feasible payoff is negative, while `x = tⁿ` gives `−1/(2n + 1) → 0`. -/
theorem exercise_7_18 :
    ¬ ∃ x y, SquareControlFeasible 1 x y ∧ ∀ x' y', SquareControlFeasible 1 x' y' →
      -(∫ t in (0 : ℝ)..1, x' t ^ 2) ≤ -(∫ t in (0 : ℝ)..1, x t ^ 2) := by
  rintro ⟨x, y, ⟨-, hd, -, h1⟩, hmax⟩
  have hxc : ContinuousOn x (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hpos : 0 < ∫ t in (0 : ℝ)..1, x t ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one (hxc.pow 2) (fun t _ => sq_nonneg _)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h1]; norm_num⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (∫ t in (0 : ℝ)..1, x t ^ 2))
  set m := n + 2 with hm
  have hfeas : SquareControlFeasible 1 (fun t => t ^ m) (fun t => Real.sqrt (m * t ^ (m - 1))) := by
    refine ⟨by fun_prop, fun t ht => ?_, by simp [hm], by simp⟩
    rw [Real.sq_sqrt (by have := pow_nonneg ht.1 (m - 1); positivity)]
    exact hasDerivAt_pow m t
  have := hmax _ _ hfeas
  have hint : ∫ t in (0 : ℝ)..1, (t ^ m) ^ 2 = 1 / (2 * m + 1) := by
    simp_rw [← pow_mul]
    rw [integral_pow]
    push_cast
    ring_nf
  rw [hint] at this
  have hm' : (n : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; linarith
  have h2 : 1 / (2 * (m : ℝ) + 1) < ∫ t in (0 : ℝ)..1, x t ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  linarith

end FiniteHorizonExercises

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Optimal growth in continuous time (Acemoglu §7.7, Exercise 7.23)

Acemoglu, *Introduction to Modern Economic Growth*, §7.7, MS pp. 291–292, and Exercise 7.23,
MS pp. 305–306. The planner maximises `∫ e^{-ρt} u(c) dt` subject to
`k̇ = f(k) - δk - c`. Paths are `RamseyCassKoopmans.FeasiblePath f δ` (continuous controls,
positive consumption, nonnegative capital; investment of either sign).

* (7.60) and the necessary conditions: `optimalGrowthHamiltonian` (equal to the
  RamseyCassKoopmans `currentHamiltonian`, `equation_7_60_eq_currentHamiltonian`), its partial
  derivatives `equation_7_60_hasDerivAt_c`, `equation_7_60_hasDerivAt_k`, positivity of the costate
  (`section_7_7_costate_pos`) and joint concavity of `Ĥ` in `(k, c)` (`section_7_7_concave`).
* Sufficiency (the application of Theorem 7.15): a feasible path with `μ = u'(c)`, the costate
  equation `μ(f'(k) - δ) = ρμ - μ̇` and `lim e^{-ρt} μ k = 0` is optimal against every feasible
  path with finite welfare (`section_7_7_sufficiency`, from RamseyCassKoopmans'
  `cassSupportingPrices` and `finite_horizon_comparison`); instance
  `section_7_7_sufficiency_instance`.
* Existence and characterisation from any `k(0) > 0` (`section_7_7_existence`, RamseyCassKoopmans'
  `cass_general_dynamic`).
* The restriction to `k ≤ k̄` "without loss of generality" is impossible when `k(0) > k̄`
  (`section_7_7_restriction_printed_false`).
* Exercise 7.23: Euler equation (`exercise_7_23_1`), sufficiency of Euler + transversality
  (`exercise_7_23_2`, the case `δ = 0` of `section_7_7_sufficiency`), the unique steady state
  `g'(x*) = ρ` (`exercise_7_23_3_steady_state`) and optimality of the stationary path from
  `x(0) = x*` (`exercise_7_23_3_stationary`).
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set
open RamseyCassKoopmans

section OptimalGrowthHamiltonian

/-- Acemoglu, (7.60), MS p. 291: the current-value Hamiltonian
`Ĥ(k, c, μ) = u(c) + μ (f(k) - δk - c)`. -/
def optimalGrowthHamiltonian (u f : ℝ → ℝ) (δ k c μ : ℝ) : ℝ := u c + μ * (f k - δ * k - c)

/-- (7.60) is RamseyCassKoopmans' `currentHamiltonian` with `g(k) = f(k) - δk`. -/
theorem equation_7_60_eq_currentHamiltonian (u f : ℝ → ℝ) (δ : ℝ) (k c μ : ℝ → ℝ) (t : ℝ) :
    optimalGrowthHamiltonian u f δ (k t) (c t) (μ t) =
      currentHamiltonian u (fun x => f x - δ * x) k c μ t := rfl

/-- Acemoglu, §7.7, MS p. 291: `Ĥ_c = u'(c) - μ`. -/
theorem equation_7_60_hasDerivAt_c {u f : ℝ → ℝ} {u'c δ k c μ : ℝ} (hu : HasDerivAt u u'c c) :
    HasDerivAt (fun c => optimalGrowthHamiltonian u f δ k c μ) (u'c - μ) c := by
  have := hu.add (((hasDerivAt_id c).const_sub (f k - δ * k)).const_mul μ)
  refine this.congr_deriv ?_
  ring

/-- Acemoglu, §7.7, MS p. 291: `Ĥ_k = μ (f'(k) - δ)`. -/
theorem equation_7_60_hasDerivAt_k {u f : ℝ → ℝ} {f'k δ k c μ : ℝ} (hf : HasDerivAt f f'k k) :
    HasDerivAt (fun k => optimalGrowthHamiltonian u f δ k c μ) (μ * (f'k - δ)) k := by
  have := (((hf.sub ((hasDerivAt_id k).const_mul δ)).sub_const c).const_mul μ).const_add (u c)
  refine this.congr_deriv ?_
  ring

/-- Acemoglu, §7.7, MS p. 292: `Ĥ_c = 0` and `u' > 0` give `μ > 0`. -/
theorem section_7_7_costate_pos {u'c μ : ℝ} (hfoc : u'c - μ = 0) (hu' : 0 < u'c) : 0 < μ := by
  linarith

/-- Acemoglu, §7.7, MS p. 292: for `μ ≥ 0`, concave `u` and concave `f`, the Hamiltonian is
jointly concave in `(k, c)` (the text says strictly concave; concavity is what Theorem 7.15
uses). -/
theorem section_7_7_concave {u f : ℝ → ℝ} {δ μ : ℝ} (hμ : 0 ≤ μ) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hf : ConcaveOn ℝ (Ici 0) f) :
    ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => optimalGrowthHamiltonian u f δ p.1 p.2 μ) := by
  have h1 : ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => u p.2) :=
    (hu.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).subset (fun p hp => hp.2)
      ((convex_Ici 0).prod (convex_Ioi 0))
  have h2 : ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => f p.1) :=
    (hf.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).subset (fun p hp => hp.1)
      ((convex_Ici 0).prod (convex_Ioi 0))
  have h3 : ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => -(δ * p.1) - p.2) :=
    (LinearMap.concaveOn (-(δ • LinearMap.fst ℝ ℝ ℝ) - LinearMap.snd ℝ ℝ ℝ)
      ((convex_Ici 0).prod (convex_Ioi 0)))
  have := h1.add ((h2.add h3).smul hμ)
  refine this.congr fun p _ => ?_
  simp only [optimalGrowthHamiltonian, Pi.add_apply, smul_eq_mul]
  ring

end OptimalGrowthHamiltonian

section OptimalGrowthSufficiency

/-- Acemoglu, §7.7, MS pp. 291–292 (the application of Theorem 7.15): a feasible path with
positive capital, a current-value costate `μ = u'(c)` (`Ĥ_c = 0`) obeying
`Ĥ_k = μ(f'(k) - δ) = ρμ - μ̇`, and the transversality condition `lim e^{-ρt} μ(t) k(t) = 0`,
attains at least the welfare of every feasible path from the same initial capital whose welfare
is finite. Here `u` and `f` are concave and differentiable with continuous derivatives on
`(0, ∞)` and `u' > 0`; competitors may disinvest. -/
theorem section_7_7_sufficiency (f U μ μd : ℝ → ℝ) (ρ δ Ja : ℝ) (a : FeasiblePath f δ)
    (hfconc : ConcaveOn ℝ (Ici 0) f) (hUconc : ConcaveOn ℝ (Ioi 0) U)
    (hUcont : ContinuousOn U (Ioi 0)) (hfderiv : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hUderiv : ∀ c, 0 < c → DifferentiableAt ℝ U c) (hfprime : ContinuousOn (deriv f) (Ioi 0))
    (hUprime : ContinuousOn (deriv U) (Ioi 0)) (hUpos : ∀ c, 0 < c → 0 < deriv U c)
    (hak : ∀ t, 0 ≤ t → 0 < a.capital t)
    (hfoc : ∀ t, 0 ≤ t → deriv U (a.consumption t) - μ t = 0)
    (hμd : ∀ t, 0 ≤ t → HasDerivAt μ (μd t) t)
    (hcostate : ∀ t, 0 ≤ t → μ t * (deriv f (a.capital t) - δ) = ρ * μ t - μd t)
    (htvc : Tendsto (fun t => Real.exp (-ρ * t) * μ t * a.capital t) atTop (𝓝 0))
    (ha : HasWelfare U (discount ρ) a.consumption Ja) :
    ∀ (b : FeasiblePath f δ) (Jb : ℝ), b.capital 0 = a.capital 0 →
      HasWelfare U (discount ρ) b.consumption Jb → Jb ≤ Ja := by
  intro b Jb hinit hb
  have hμ : ∀ t, 0 ≤ t → μ t = deriv U (a.consumption t) := fun t ht => by
    linarith [hfoc t ht]
  have hq : ∀ t, 0 ≤ t → HasDerivAt μ
      ((ρ + δ) * μ t - deriv U (a.consumption t) * deriv f (a.capital t)) t := by
    intro t ht
    refine (hμd t ht).congr_deriv ?_
    rw [← hμ t ht]
    linarith [hcostate t ht]
  have hmu : ∀ t, 0 ≤ t → 0 ≤ deriv U (a.consumption t) :=
    fun t ht => (hUpos _ (a.consumption_pos t ht)).le
  let v := cassSupportingPrices f U μ ρ δ a hfconc hUconc hUcont hfderiv hUderiv hfprime hUprime
    hak hmu hq
  have halloc : AllocationComparison v b := by
    refine allocation_of_interior v fun t ht => ?_
    change discount ρ t * μ t = discount ρ t * deriv U (a.consumption t)
    rw [hμ t ht]
  have hbound : ∀ T, 0 ≤ T → welfare U (discount ρ) b.consumption T -
      welfare U (discount ρ) a.consumption T ≤ Real.exp (-ρ * T) * μ T * a.capital T := by
    intro T hT
    have h1 := finite_horizon_comparison v b halloc hinit.symm hT
    have h2 : boundary v.price a.capital b.capital T =
        Real.exp (-ρ * T) * μ T * (a.capital T - b.capital T) := rfl
    have hμT : 0 ≤ μ T := by rw [hμ T hT]; exact hmu T hT
    have hp : 0 ≤ Real.exp (-ρ * T) * μ T := mul_nonneg (Real.exp_pos _).le hμT
    have hbk := b.capital_nonneg T hT
    rw [h2] at h1
    nlinarith
  have := le_of_tendsto_of_tendsto (hb.sub ha) htvc (eventually_atTop.2 ⟨0, hbound⟩)
  linarith

/-- Non-vacuity of `section_7_7_sufficiency`: with `f(k) = 2k`, `u = log`, `ρ = δ = 1`, the
stationary path `k = c = 1`, `μ = 1` satisfies every hypothesis, so it is optimal. -/
theorem section_7_7_sufficiency_instance :
    ∃ a : FeasiblePath (fun k => 2 * k) 1, a.capital 0 = 1 ∧
      HasWelfare Real.log (discount 1) a.consumption 0 ∧
      ∀ (b : FeasiblePath (fun k => 2 * k) 1) (Jb : ℝ), b.capital 0 = a.capital 0 →
        HasWelfare Real.log (discount 1) b.consumption Jb → Jb ≤ 0 := by
  have hres : (1 : ℝ) + 1 * 1 = (fun k : ℝ => 2 * k) 1 := by norm_num
  set a := stationaryPath (fun k : ℝ => 2 * k) 1 1 1 zero_le_one one_pos hres
  have hW : HasWelfare Real.log (discount 1) a.consumption 0 := by
    have := stationaryPath_hasWelfare (fun k : ℝ => 2 * k) Real.log 1 1 1 1 zero_le_one one_pos
      hres one_pos
    simp only [Real.log_one, zero_div] at this
    exact this
  have hdf : ∀ k, deriv (fun k : ℝ => 2 * k) k = 2 := fun k => by
    simp
  have hdlog : deriv Real.log = fun x => x⁻¹ := funext Real.deriv_log
  refine ⟨a, rfl, hW, section_7_7_sufficiency (fun k => 2 * k) Real.log (fun _ => 1) (fun _ => 0)
    1 1 0 a ?_ (strictConcaveOn_log_Ioi.concaveOn)
    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hW⟩
  · refine ⟨convex_Ici 0, fun x _ y _ p q _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    ring
  · exact fun k _ => ((hasDerivAt_id k).const_mul (2 : ℝ)).differentiableAt
  · exact fun c hc => Real.differentiableAt_log (ne_of_gt hc)
  · rw [funext hdf]
    exact continuousOn_const
  · rw [hdlog]
    exact continuousOn_inv₀.mono fun x hx => ne_of_gt hx
  · intro c hc
    rw [hdlog]
    exact inv_pos.2 hc
  · intro t _
    exact one_pos
  · intro t _
    change deriv Real.log 1 - 1 = 0
    rw [hdlog]
    norm_num
  · intro t _
    exact hasDerivAt_const t 1
  · intro t _
    change 1 * (deriv (fun k : ℝ => 2 * k) 1 - 1) = 1 * 1 - 0
    rw [hdf]
    norm_num
  · change Tendsto (fun t => Real.exp (-1 * t) * 1 * 1) atTop (𝓝 0)
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero

/-- Acemoglu, §7.7, MS p. 292: "characterizing the solution of these necessary conditions also
establishes the existence of a solution". With `ρ, δ > 0`, strictly concave `f` with `f(0) = 0`
and Inada conditions, and strictly concave `u` with `u'' < 0` and `u'(0+) = ∞` (all `C²`), from
every `k(0) > 0` there is an optimal path (within the Cass class: continuous controls,
nonnegative investment) converging monotonically to the modified golden rule `f'(k*) = ρ + δ`.
This is RamseyCassKoopmans' `cass_general_dynamic`. -/
theorem section_7_7_existence (f U : ℝ → ℝ) (ρ δ k0 : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hk0 : 0 < k0)
    (hfconc : StrictConcaveOn ℝ (Ici 0) f) (hfzero : f 0 = 0)
    (hfdiff : ∀ k, 0 < k → DifferentiableAt ℝ f k) (hfprime : ContinuousOn (deriv f) (Ioi 0))
    (hfprimepos : ∀ k, 0 < k → 0 < deriv f k)
    (hfsecond : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hfsecondcont : ContinuousOn (deriv (deriv f)) (Ioi 0))
    (hfInada0 : Tendsto (deriv f) (𝓝[>] (0 : ℝ)) atTop)
    (hfInadaTop : Tendsto (deriv f) atTop (𝓝 (0 : ℝ)))
    (hUconc : StrictConcaveOn ℝ (Ioi 0) U) (hUdiff : ∀ c, 0 < c → DifferentiableAt ℝ U c)
    (hUprimepos : ∀ c, 0 < c → 0 < deriv U c)
    (hUsecond : ∀ c, 0 < c → DifferentiableAt ℝ (deriv U) c)
    (hUsecondcont : ContinuousOn (deriv (deriv U)) (Ioi 0))
    (hUsecondneg : ∀ c, 0 < c → deriv (deriv U) c < 0)
    (hUInada0 : Tendsto (deriv U) (𝓝[>] (0 : ℝ)) atTop) :
    ∃ ks : ℝ, 0 < ks ∧ deriv f ks = ρ + δ ∧
      ∃ a : FeasiblePath f δ, ∃ J : ℝ, a.capital 0 = k0 ∧ IsCassOptimal U ρ a J ∧
        Tendsto a.capital atTop (𝓝 ks) ∧ Tendsto a.consumption atTop (𝓝 (f ks - δ * ks)) ∧
        (k0 < ks → StrictMonoOn a.capital (Ici 0)) ∧ (ks < k0 → StrictAntiOn a.capital (Ici 0)) ∧
        (k0 < ks → StrictMonoOn a.consumption (Ici 0)) ∧
        (ks < k0 → StrictAntiOn a.consumption (Ici 0)) := by
  obtain ⟨ks, hks, hst, a, J, ha0, hopt, hk, hc, h1, h2, h3, h4, -⟩ :=
    cass_general_dynamic f U ρ δ k0 hρ hδ hk0 hfconc hfzero hfdiff hfprime hfprimepos hfsecond
      hfsecondcont hfInada0 hfInadaTop hUconc hUdiff hUprimepos hUsecond hUsecondcont
      hUsecondneg hUInada0
  exact ⟨ks, hks, hst, a, J, ha0, hopt, hk, hc, h1, h2, h3, h4⟩

/-- Acemoglu, §7.7, MS p. 291, as printed: one may restrict attention "without loss of
generality" to `k(t) ∈ [0, k̄]` (`f'(k̄) = δ`). When `k(0) > k̄` no feasible path satisfies the
restriction, since it already fails at `t = 0`; the restriction is harmless only for
`k(0) ≤ k̄` (or eventually, after the capital stock has fallen below `k̄`). -/
theorem section_7_7_restriction_printed_false {f : ℝ → ℝ} {δ kbar k0 : ℝ} (h : kbar < k0) :
    ¬ ∃ a : FeasiblePath f δ, a.capital 0 = k0 ∧ ∀ t, 0 ≤ t → a.capital t ≤ kbar := by
  rintro ⟨a, ha0, hle⟩
  have := hle 0 le_rfl
  linarith

end OptimalGrowthSufficiency

section Exercise723

/-- Acemoglu, Exercise 7.23(1), MS p. 306: with `Ĥ = u(c) + μ(g(x) - c)`, the conditions
`μ = u'(c)` and `Ĥ_x = μ g'(x) = ρμ - μ̇` give the Euler equation
`ċ = -(u'(c)/u''(c)) (g'(x) - ρ)`. -/
theorem exercise_7_23_1 {u' c μ : ℝ → ℝ} {u''c cd μd g'x ρ t : ℝ}
    (hμ : ∀ s, μ s = u' (c s)) (hu' : HasDerivAt u' u''c (c t)) (hu'' : u''c ≠ 0)
    (hc : HasDerivAt c cd t) (hμd : HasDerivAt μ μd t) (hcostate : μ t * g'x = ρ * μ t - μd) :
    cd = -(u' (c t) / u''c) * (g'x - ρ) := by
  have hfun : μ = fun s => u' (c s) := funext hμ
  have h1 : HasDerivAt μ (u''c * cd) t := by rw [hfun]; exact hu'.comp t hc
  have h2 := hμd.unique h1
  rw [hμ t] at hcostate
  field_simp
  linarith

/-- Acemoglu, Exercise 7.23(2), MS p. 306, sufficiency: for `ẋ = g(x) - c` (paths
`FeasiblePath g 0`), the Euler conditions (`μ = u'(c)`, `μ g'(x) = ρμ - μ̇`) and the
transversality condition `lim e^{-ρt} μ x = 0` imply optimality against every feasible path
with finite welfare. (Necessity of the transversality condition is not formalised.) -/
theorem exercise_7_23_2 (g U μ μd : ℝ → ℝ) (ρ Ja : ℝ) (a : FeasiblePath g 0)
    (hgconc : ConcaveOn ℝ (Ici 0) g) (hUconc : ConcaveOn ℝ (Ioi 0) U)
    (hUcont : ContinuousOn U (Ioi 0)) (hgderiv : ∀ x, 0 < x → DifferentiableAt ℝ g x)
    (hUderiv : ∀ c, 0 < c → DifferentiableAt ℝ U c) (hgprime : ContinuousOn (deriv g) (Ioi 0))
    (hUprime : ContinuousOn (deriv U) (Ioi 0)) (hUpos : ∀ c, 0 < c → 0 < deriv U c)
    (hax : ∀ t, 0 ≤ t → 0 < a.capital t)
    (hfoc : ∀ t, 0 ≤ t → deriv U (a.consumption t) - μ t = 0)
    (hμd : ∀ t, 0 ≤ t → HasDerivAt μ (μd t) t)
    (hcostate : ∀ t, 0 ≤ t → μ t * deriv g (a.capital t) = ρ * μ t - μd t)
    (htvc : Tendsto (fun t => Real.exp (-ρ * t) * μ t * a.capital t) atTop (𝓝 0))
    (ha : HasWelfare U (discount ρ) a.consumption Ja) :
    ∀ (b : FeasiblePath g 0) (Jb : ℝ), b.capital 0 = a.capital 0 →
      HasWelfare U (discount ρ) b.consumption Jb → Jb ≤ Ja :=
  section_7_7_sufficiency g U μ μd ρ 0 Ja a hgconc hUconc hUcont hgderiv hUderiv hgprime hUprime
    hUpos hax hfoc hμd (fun t ht => by rw [sub_zero]; exact hcostate t ht) htvc ha

/-- Acemoglu, Exercise 7.23(3), MS p. 306: under the Inada conditions on `g` there is exactly
one steady state `x* > 0`, with `g'(x*) = ρ`. -/
theorem exercise_7_23_3_steady_state (g' : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn g' (Ioi 0)) (hanti : StrictAntiOn g' (Ioi 0))
    (h0 : Tendsto g' (𝓝[>] (0 : ℝ)) atTop) (htop : Tendsto g' atTop (𝓝 0)) :
    ∃! xs : ℝ, 0 < xs ∧ g' xs = ρ :=
  existsUnique_positive_root_of_inada g' ρ hρ hcont hanti h0 htop

/-- Acemoglu, Exercise 7.23(3), MS p. 306: starting at the steady state (`g'(x*) = ρ`,
`g(x*) > 0`), the stationary path `x = x*`, `c = g(x*)` is optimal against every feasible path
with finite welfare. -/
theorem exercise_7_23_3_stationary (g U : ℝ → ℝ) {ρ xs : ℝ} (hρ : 0 < ρ) (hxs : 0 < xs)
    (hg : deriv g xs = ρ) (hgpos : 0 < g xs)
    (hgconc : ConcaveOn ℝ (Ici 0) g) (hUconc : ConcaveOn ℝ (Ioi 0) U)
    (hUcont : ContinuousOn U (Ioi 0)) (hgderiv : ∀ x, 0 < x → DifferentiableAt ℝ g x)
    (hUderiv : ∀ c, 0 < c → DifferentiableAt ℝ U c) (hgprime : ContinuousOn (deriv g) (Ioi 0))
    (hUprime : ContinuousOn (deriv U) (Ioi 0)) (hUpos : ∀ c, 0 < c → 0 < deriv U c) :
    ∃ a : FeasiblePath g 0, a.capital 0 = xs ∧ (∀ t, a.consumption t = g xs) ∧
      HasWelfare U (discount ρ) a.consumption (U (g xs) / ρ) ∧
      ∀ (b : FeasiblePath g 0) (Jb : ℝ), b.capital 0 = xs →
        HasWelfare U (discount ρ) b.consumption Jb → Jb ≤ U (g xs) / ρ := by
  have hres : g xs + 0 * xs = g xs := by ring
  set a := stationaryPath g 0 xs (g xs) hxs.le hgpos hres
  have hW := stationaryPath_hasWelfare g U 0 xs (g xs) ρ hxs.le hgpos hres hρ
  refine ⟨a, rfl, fun _ => rfl, hW, fun b Jb hb hJb => ?_⟩
  refine exercise_7_23_2 g U (fun _ => deriv U (g xs)) (fun _ => 0) ρ _ a hgconc hUconc hUcont
    hgderiv hUderiv hgprime hUprime hUpos (fun _ _ => hxs) (fun _ _ => sub_self _)
    (fun t _ => hasDerivAt_const t _) (fun _ _ => ?_) ?_ hW b Jb hb hJb
  · change deriv U (g xs) * deriv g xs = ρ * deriv U (g xs) - 0
    rw [hg]
    ring
  · change Tendsto (fun t => Real.exp (-ρ * t) * deriv U (g xs) * xs) atTop (𝓝 0)
    have := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hρ))).mul_const (deriv U (g xs))).mul_const xs
    simpa using this

end Exercise723

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Linear saddle paths and stable manifolds (Acemoglu §7.8, Theorems 7.18–7.19)

Acemoglu, *Introduction to Modern Economic Growth*, §7.8, MS pp. 294–295.

* `stableEigenCount A`: the number of eigenvalues of `A` with negative real part, counted with
  algebraic multiplicity (complex roots of the characteristic polynomial).
* `saddleStableSpace A`: the real stable subspace, the real points of the sum of the generalised
  eigenspaces of eigenvalues with negative real part. Its dimension is `stableEigenCount A`
  (`saddle_finrank_real`, `saddle_finrank_complex`: the complex subspace is closed under
  conjugation, and `LinearMap.finrank_maxGenEigenspace_eq` gives the algebraic multiplicities).
* Theorem 7.18: `theorem_7_18` (an `m`-dimensional invariant subspace `E` such that from every
  `x(0) ∈ x* + E` the unique solution of `ẋ = Ax + b` converges to `x*`), the affine form
  `theorem_7_18_affine`, and the hyperbolic case `theorem_7_18_hyperbolic` (a solution converges
  if and only if `x(0) - x* ∈ E`; via `saddle_decomposition` and `saddle_unstable_eq_zero`).
  As printed the stable set is a linear subspace: `theorem_7_18_printed_false`.
* Theorem 7.19: the conclusion `StableManifoldConclusion` (an `m`-dimensional graph over a
  subspace, inside an open neighbourhood, of initial values with unique convergent solutions) and
  the statement `StableManifoldStatement` (programme decision 6: not proved in general). Proved for
  linear systems (`theorem_7_19_linear`, `theorem_7_19_affine_instance`) and for the nonlinear
  system `ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²` with the curved stable manifold `x₁ = -x₀²/3`
  (`theorem_7_19_example`, `theorem_7_19_example_instance`, hypotheses checked).
* `2 × 2` saddles: a real `2 × 2` matrix with negative determinant has real eigenvalues
  `l₁ < 0 < l₂` (`saddle2_eigen`), one stable eigenvalue (`saddle2_stableEigenCount`) and is
  hyperbolic (`saddle2_hyperbolic`); used for Exercise 7.24(3).
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations Acemoglu.Solow

section LinearSaddle

variable {n : ℕ}

/-- The complexification of `A`, acting on `ℂⁿ`. -/
noncomputable abbrev saddleEnd (A : Matrix (Fin n) (Fin n) ℝ) : Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLin' (A.map (algebraMap ℝ ℂ))

noncomputable def saddleStableSpaceC (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ : {μ : ℂ // μ.re < 0}, (saddleEnd A).maxGenEigenspace μ.1

theorem saddle_mem_maxGen_iff (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ) :
    w ∈ Module.End.maxGenEigenspace (Matrix.toLin' M) μ ↔ ∃ k : ℕ, ((M - μ • 1) ^ k) *ᵥ w = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have e : ∀ k : ℕ, (Matrix.toLin' M - μ • 1) ^ k = Matrix.toLin' ((M - μ • 1) ^ k) := by
    intro k
    rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
    rfl
  simp only [e, Matrix.toLin'_apply]

theorem saddle_conj_maxGen (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : w ∈ (saddleEnd A).maxGenEigenspace μ) :
    star w ∈ (saddleEnd A).maxGenEigenspace (star μ) := by
  rw [saddle_mem_maxGen_iff] at hw ⊢
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, ?_⟩
  have hM : (A.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  have hmap : ((A.map (algebraMap ℝ ℂ) - μ • 1) ^ k).map (starRingEnd ℂ) =
      (A.map (algebraMap ℝ ℂ) - star μ • 1) ^ k := by
    change (starRingEnd ℂ).mapMatrix ((A.map (algebraMap ℝ ℂ) - μ • 1) ^ k) = _
    rw [map_pow, map_sub, RingHom.mapMatrix_apply, hM]
    congr 2
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) ((A.map (algebraMap ℝ ℂ) - μ • 1) ^ k) w i
  rw [hk, hmap] at this
  have hs : star w = (starRingEnd ℂ) ∘ w := rfl
  rw [hs]
  simpa using this.symm

noncomputable def saddleStableSpace (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  ((saddleStableSpaceC A).restrictScalars ℝ).comap
    (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ)).toLinearMap

theorem saddle_star_mem (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℂ}
    (hw : w ∈ saddleStableSpaceC A) : star w ∈ saddleStableSpaceC A := by
  unfold saddleStableSpaceC at *
  refine Submodule.iSup_induction _ (motive := fun w => star w ∈ _) hw ?_ ?_ ?_
  · intro μ v hv
    exact Submodule.mem_iSup_of_mem ⟨star μ.1, by simpa using μ.2⟩ (saddle_conj_maxGen A μ.1 v hv)
  · simp
  · intro x y hx hy
    rw [star_add]
    exact add_mem hx hy

theorem saddle_mem_iff (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ saddleStableSpace A ↔ hurwitzComplexify v ∈ saddleStableSpaceC A := Iff.rfl

theorem saddle_finrank_real (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℝ (saddleStableSpace A) = finrank ℂ (saddleStableSpaceC A) := by
  set W := saddleStableSpaceC A
  set E := saddleStableSpace A
  set C : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
    (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ)).toLinearMap with hCdef
  have hC : ∀ u : Fin n → ℝ, C u = hurwitzComplexify u := fun _ => rfl
  set g : (E × E) →ₗ[ℝ] (Fin n → ℂ) :=
    C ∘ₗ E.subtype ∘ₗ LinearMap.fst ℝ E E + Complex.I • (C ∘ₗ E.subtype ∘ₗ LinearMap.snd ℝ E E)
    with hgdef
  have hg : ∀ p : E × E, g p = hurwitzComplexify (p.1 : Fin n → ℝ) +
      Complex.I • hurwitzComplexify (p.2 : Fin n → ℝ) := fun _ => rfl
  have hgmem : ∀ p, g p ∈ W.restrictScalars ℝ := by
    intro p
    rw [hg]
    exact add_mem p.1.2 (W.smul_mem Complex.I p.2.2)
  set Φ := g.codRestrict (W.restrictScalars ℝ) hgmem
  have hinj : Function.Injective Φ := by
    intro p q hpq
    have h1 : g p = g q := congrArg Subtype.val hpq
    rw [hg, hg] at h1
    have hre : ∀ i, (p.1 : Fin n → ℝ) i = (q.1 : Fin n → ℝ) i := by
      intro i
      have := congrArg (fun w : Fin n → ℂ => (w i).re) h1
      simpa [hurwitzComplexify_apply] using this
    have him : ∀ i, (p.2 : Fin n → ℝ) i = (q.2 : Fin n → ℝ) i := by
      intro i
      have := congrArg (fun w : Fin n → ℂ => (w i).im) h1
      simpa [hurwitzComplexify_apply] using this
    exact Prod.ext (Subtype.ext (funext hre)) (Subtype.ext (funext him))
  have hsurj : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ W := hw
    have hs := saddle_star_mem A hw'
    have hu : hurwitzComplexify (fun i => (w i).re) = (1 / 2 : ℂ) • (w + star w) := by
      funext i
      apply Complex.ext <;> simp [hurwitzComplexify_apply]
      ring
    have hv : hurwitzComplexify (fun i => (w i).im) = (-(Complex.I / 2)) • (w - star w) := by
      funext i
      apply Complex.ext <;> simp [hurwitzComplexify_apply]
      ring
    have huE : (fun i => (w i).re) ∈ E := by
      change hurwitzComplexify _ ∈ W
      rw [hu]
      exact W.smul_mem _ (add_mem hw' hs)
    have hvE : (fun i => (w i).im) ∈ E := by
      change hurwitzComplexify _ ∈ W
      rw [hv]
      exact W.smul_mem _ (sub_mem hw' hs)
    refine ⟨(⟨_, huE⟩, ⟨_, hvE⟩), Subtype.ext ?_⟩
    change g _ = w
    rw [hg]
    funext i
    apply Complex.ext <;> simp [hurwitzComplexify_apply]
  have e1 := (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq
  have e2 := ((Submodule.restrictScalarsEquiv ℝ ℂ (Fin n → ℂ) W).restrictScalars ℝ).finrank_eq
  have e3 := Module.finrank_mul_finrank ℝ ℂ W
  rw [Module.finrank_prod, e2, ← e3, Complex.finrank_real_complex] at e1
  omega

/-- The number of eigenvalues of `A` (complex roots of its characteristic polynomial, counted with
algebraic multiplicity) with negative real part. -/
noncomputable def stableEigenCount (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun μ => μ.re < 0)).card

theorem saddle_finrank_biSup {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (T : Finset ℂ) :
    finrank ℂ (⨆ μ ∈ T, f.maxGenEigenspace μ : Submodule ℂ V) =
      ∑ μ ∈ T, finrank ℂ (f.maxGenEigenspace μ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hdisj : Disjoint (f.maxGenEigenspace a) (⨆ μ ∈ s, f.maxGenEigenspace μ) := by
      have := (Module.End.independent_maxGenEigenspace f).disjoint_biSup (y := (s : Set ℂ))
        (by simpa using ha)
      simpa using this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (f.maxGenEigenspace a)
      (⨆ μ ∈ s, f.maxGenEigenspace μ)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h

theorem saddle_finrank_complex (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℂ (saddleStableSpaceC A) = stableEigenCount A := by
  classical
  set M := A.map (algebraMap ℝ ℂ)
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  set P := A.charpoly.map (algebraMap ℝ ℂ) with hPdef
  have hP : f.charpoly = P := by
    rw [Matrix.charpoly_toLin', hPdef, Matrix.charpoly_map]
  set T := (P.roots.filter (fun μ => μ.re < 0)).toFinset
  have hfin : ∀ μ, finrank ℂ (f.maxGenEigenspace μ) = P.roots.count μ := by
    intro μ
    rw [LinearMap.finrank_maxGenEigenspace_eq, hP, Polynomial.count_roots]
  have hW : saddleStableSpaceC A = ⨆ μ ∈ T, f.maxGenEigenspace μ := by
    apply le_antisymm
    · refine iSup_le fun μ => ?_
      by_cases hμ : μ.1 ∈ T
      · exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ T) => f.maxGenEigenspace μ) μ.1 hμ le_rfl
      · have h0 : f.maxGenEigenspace μ.1 = ⊥ := by
          rw [← Submodule.finrank_eq_zero, hfin, Multiset.count_eq_zero]
          intro hr
          exact hμ (Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨hr, μ.2⟩))
        change f.maxGenEigenspace μ.1 ≤ _
        rw [h0]
        exact bot_le
    · refine iSup₂_le fun μ hμ => ?_
      exact le_iSup_of_le (f := fun μ : {μ : ℂ // μ.re < 0} => f.maxGenEigenspace μ.1)
        ⟨μ, (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hμ)).2⟩ le_rfl
  rw [hW, saddle_finrank_biSup, stableEigenCount, ← hPdef,
    ← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [hfin, Multiset.count_filter_of_pos (p := fun μ : ℂ => μ.re < 0)
    (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hμ)).2]

/-- The real and complex flows agree: `C (exp(tA) v) = exp(t A_ℂ) (C v)`. -/
theorem saddle_complexify_exp (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    hurwitzComplexify (exp (t • matrixCLM A) v) =
      exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ))) (hurwitzComplexify v) := by
  set M := A.map (algebraMap ℝ ℂ)
  set C := (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ))
  have hC : ∀ u, C (A *ᵥ u) = M *ᵥ C u := by
    intro u
    funext i
    exact RingHom.map_mulVec (algebraMap ℝ ℂ) A u i
  set Lc := (hurwitzCLMc M).restrictScalars ℝ
  set z := fun t : ℝ => C (exp (t • matrixCLM A) v) with hzdef
  set Z := fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) (C v) with hZdef
  have hz : ∀ t, HasDerivAt z (Lc (z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matrixCLM A) t).clm_apply
      (hasDerivAt_const t v)
    have h2 := C.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    simp [Lc, z, matrixCLM_apply, hC, hurwitzCLMc_apply]
  have hZ : ∀ t, HasDerivAt Z (Lc (Z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (hurwitzCLMc M) (t : ℂ)).clm_apply
      (hasDerivAt_const (t : ℂ) (C v))
    have h2 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    have hcs : ((t : ℂ) • hurwitzCLMc M) = (t • hurwitzCLMc M) := by
      ext u i
      simp
    refine h2.congr_deriv ?_
    simp [Lc, Z, hcs]
  have heq : z = Z :=
    linearODE_unique (fun _ => Lc) continuous_const hz hZ (t₀ := 0) (by
      have h0 : ((0 : ℝ) : ℂ) • hurwitzCLMc M = 0 := by
        ext u i
        simp
      simp only [z, Z, zero_smul, NormedSpace.exp_zero, h0]
      rfl)
  exact congrFun heq t

theorem saddle_tendsto_complex (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℂ}
    (hw : w ∈ saddleStableSpaceC A) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ))) w) atTop
      (𝓝 0) := by
  unfold saddleStableSpaceC at hw
  refine Submodule.iSup_induction _ (motive := fun w => Tendsto (fun t : ℝ =>
    exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ))) w) atTop (𝓝 0)) hw ?_ ?_ ?_
  · intro μ v hv
    obtain ⟨k, hk⟩ := (saddle_mem_maxGen_iff _ _ _).1 hv
    exact hurwitz_genEigen_tendsto _ μ.2 k v hk
  · simp
  · intro x y hx hy
    simpa using hx.add hy

/-- On the stable subspace the linear flow decays: `exp(tA) v → 0`. -/
theorem saddle_tendsto (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ saddleStableSpace A) :
    Tendsto (fun t : ℝ => exp (t • matrixCLM A) v) atTop (𝓝 0) := by
  have hR : Continuous (fun w : Fin n → ℂ => fun i => (w i).re) := by fun_prop
  have hlim := (hR.tendsto 0).comp (saddle_tendsto_complex A hv)
  have hRC : ∀ u : Fin n → ℝ, (fun i => (hurwitzComplexify u i).re) = u := by
    intro u
    funext i
    simp [hurwitzComplexify_apply]
  refine (hlim.congr fun t => ?_).trans (le_of_eq (congrArg 𝓝 (funext fun i => by simp)))
  change (fun i => (exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ)))
    (hurwitzComplexify v) i).re) = _
  rw [← saddle_complexify_exp]
  exact hRC _

/-- The stable subspace is invariant under `A`. -/
theorem saddle_mulVec_mem (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ saddleStableSpace A) : A *ᵥ v ∈ saddleStableSpace A := by
  set M := A.map (algebraMap ℝ ℂ)
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  have hC : hurwitzComplexify (A *ᵥ v) = f (hurwitzComplexify v) := by
    funext i
    exact RingHom.map_mulVec (algebraMap ℝ ℂ) A v i
  have hle : saddleStableSpaceC A ≤ (saddleStableSpaceC A).comap f := by
    refine iSup_le fun μ => ?_
    intro w hw
    have := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ.1 hw
    exact Submodule.mem_iSup_of_mem μ this
  change hurwitzComplexify (A *ᵥ v) ∈ saddleStableSpaceC A
  rw [hC]
  exact hle hv

/-- The stable subspace is invariant under the flow `exp(tA)`. -/
theorem saddle_exp_mem (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ saddleStableSpace A) (t : ℝ) : exp (t • matrixCLM A) v ∈ saddleStableSpace A := by
  set E := saddleStableSpace A
  set L := t • matrixCLM A
  have hL : ∀ w ∈ E, L w ∈ E := by
    intro w hw
    change t • (A *ᵥ w) ∈ E
    exact E.smul_mem t (saddle_mulVec_mem A hw)
  have hpow : ∀ k : ℕ, (L ^ k) v ∈ E := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ']
      exact hL _ ih
  have hsum := ((exp_series_hasSum_exp' (𝕂 := ℝ) L).mapL
    (ContinuousLinearMap.apply ℝ (Fin n → ℝ) v)).tendsto_sum_nat
  refine (Submodule.closed_of_finiteDimensional E).mem_of_tendsto hsum
    (Eventually.of_forall fun N => ?_)
  refine E.sum_mem fun k _ => ?_
  simpa using E.smul_mem _ (hpow k)

/-- Solutions of `ẋ = Ax + b` on `[0, ∞)` are `x(t) = x* + exp(tA)(x(0) - x*)`. -/
theorem saddle_solution_eq (A : Matrix (Fin n) (Fin n) ℝ) {b xs : Fin n → ℝ}
    (hxs : A *ᵥ xs + b = 0) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + b) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = xs + exp (t • matrixCLM A) (y 0 - xs) := by
  have hz : ∀ s, 0 ≤ s → HasDerivAt (fun s => y s - xs) (matrixCLM A (y s - xs)) s := by
    intro s hs
    refine ((hy s hs).sub_const xs).congr_deriv ?_
    rw [matrixCLM_apply, Matrix.mulVec_sub, eq_neg_of_add_eq_zero_right hxs]
    abel
  have := hurwitz_solution_eq_exp (matrixCLM A) hz ht
  rw [← this]
  abel

/-- The explicit solution `x(t) = x* + exp(tA)(x(0) - x*)` of `ẋ = Ax + b`. -/
theorem saddle_solution_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) {b xs : Fin n → ℝ}
    (hxs : A *ᵥ xs + b = 0) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => xs + exp (s • matrixCLM A) v)
      (A *ᵥ (xs + exp (t • matrixCLM A) v) + b) t := by
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matrixCLM A) t).clm_apply
    (hasDerivAt_const t v)
  refine (h1.const_add xs).congr_deriv ?_
  rw [Matrix.mulVec_add, add_right_comm, hxs, zero_add]
  simp [matrixCLM_apply]

/-- Acemoglu, Theorem 7.18, MS p. 294 (linear saddle-path theorem), with the stable set as the
affine subspace `x* + E` (as printed, a linear "subspace `M`"; see
`theorem_7_18_printed_false`). For `ẋ = Ax + b` with steady state `Ax* + b = 0`, let `m` be the
number of eigenvalues of `A` with negative real part, counted with algebraic multiplicity
(`stableEigenCount A`). Then there is an `m`-dimensional subspace `E` of `ℝⁿ`, invariant under
`A`, such that from every `x(0) ∈ x* + E` the system has a solution that stays in `x* + E` and
converges to `x*`, and every solution on `[0, ∞)` from `x(0)` coincides with it. `E` is the
real part of the sum of the generalised eigenspaces of eigenvalues with negative real part. -/
theorem theorem_7_18 (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = 0) :
    ∃ E : Submodule ℝ (Fin n → ℝ), finrank ℝ E = stableEigenCount A ∧
      (∀ v ∈ E, A *ᵥ v ∈ E) ∧
      ∀ x0, x0 - xs ∈ E → ∃ x : ℝ → Fin n → ℝ, x 0 = x0 ∧
        (∀ t, HasDerivAt x (A *ᵥ x t + b) t) ∧ (∀ t, x t - xs ∈ E) ∧
        Tendsto x atTop (𝓝 xs) ∧
        ∀ y : ℝ → Fin n → ℝ, y 0 = x0 → (∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + b) t) →
          ∀ t, 0 ≤ t → y t = x t := by
  refine ⟨saddleStableSpace A, by rw [saddle_finrank_real, saddle_finrank_complex],
    fun v hv => saddle_mulVec_mem A hv, fun x0 hx0 => ?_⟩
  refine ⟨fun t => xs + exp (t • matrixCLM A) (x0 - xs), by simp,
    saddle_solution_hasDerivAt A hxs _, fun t => by simpa using saddle_exp_mem A hx0 t, ?_, ?_⟩
  · simpa using (saddle_tendsto A hx0).const_add xs
  · intro y hy0 hy t ht
    rw [saddle_solution_eq A hxs hy ht, hy0]

/-- Acemoglu, Theorem 7.18, MS p. 294, in the book's affine form: the set of convergent initial
conditions contains an affine subspace through `x*` whose direction has dimension `m`. -/
theorem theorem_7_18_affine (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = 0) :
    ∃ S : AffineSubspace ℝ (Fin n → ℝ), xs ∈ S ∧ finrank ℝ S.direction = stableEigenCount A ∧
      ∀ x0 ∈ S, ∃ x : ℝ → Fin n → ℝ, x 0 = x0 ∧ (∀ t, HasDerivAt x (A *ᵥ x t + b) t) ∧
        (∀ t, x t ∈ S) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨E, hE, -, hconv⟩ := theorem_7_18 A b xs hxs
  refine ⟨AffineSubspace.mk' xs E, AffineSubspace.self_mem_mk' xs E, by
    rw [AffineSubspace.direction_mk']; exact hE, fun x0 hx0 => ?_⟩
  rw [AffineSubspace.mem_mk'] at hx0
  obtain ⟨x, h0, hd, hmem, hlim, -⟩ := hconv x0 hx0
  refine ⟨x, h0, hd, fun t => ?_, hlim⟩
  rw [AffineSubspace.mem_mk']
  exact hmem t

/-- The identity `1 × 1` matrix has no eigenvalue with negative real part. -/
theorem saddle_stableEigenCount_one : stableEigenCount (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  rw [stableEigenCount, Matrix.charpoly_one, Fintype.card_fin, pow_one, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C]
  simp

/-- Acemoglu, Theorem 7.18, MS p. 294, as printed: the set of convergent initial values is claimed
to be an `m`-dimensional (linear) subspace `M`. False when `x* ≠ 0`: for `ẋ = x - 1` (`n = 1`,
`A = 1`, `b = -1`, `x* = 1`) no eigenvalue is stable, so `M = {0}`, but the solution from
`x(0) = 0` is `1 - e^t`, which diverges. The correct set is the affine subspace `x* + E`
(`theorem_7_18`, `theorem_7_18_affine`). -/
theorem theorem_7_18_printed_false :
    ¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ), A *ᵥ xs + b = 0 →
      ∃ M : Submodule ℝ (Fin n → ℝ), finrank ℝ M = stableEigenCount A ∧
        ∀ x0 ∈ M, ∃ x : ℝ → Fin n → ℝ, x 0 = x0 ∧ (∀ t, HasDerivAt x (A *ᵥ x t + b) t) ∧
          Tendsto x atTop (𝓝 xs) := by
  intro h
  obtain ⟨M, hM, hconv⟩ := h 1 1 (fun _ => -1) (fun _ => 1) (by funext i; simp)
  rw [saddle_stableEigenCount_one, Submodule.finrank_eq_zero] at hM
  obtain ⟨x, hx0, hx, hlim⟩ := hconv 0 (by rw [hM]; exact Submodule.zero_mem _)
  set u : ℝ → ℝ := fun t => x t 0 - 1
  have hu : ∀ t, HasDerivAt u (1 * u t) t := by
    intro t
    have := (hasDerivAt_pi.1 (hx t) 0).sub_const 1
    refine this.congr_deriv ?_
    simp [u, sub_eq_add_neg]
  have hsol : ∀ t, u t = -Real.exp t := by
    intro t
    rw [equation_B_6_unique 1 u hu t]
    simp [u, hx0]
  have hulim : Tendsto u atTop (𝓝 0) := by
    have := ((continuous_apply 0).tendsto _).comp hlim
    simpa [u] using this.sub_const 1
  have hneg : Tendsto u atTop atBot := by
    have he : u = fun t => -Real.exp t := funext hsol
    rw [he]
    exact tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
  exact not_tendsto_nhds_of_tendsto_atBot hneg 0 hulim

theorem saddle_matrixCLM_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM (-A) = -matrixCLM A := by
  ext v i
  simp [matrixCLM_apply, Matrix.neg_mulVec]

/-- Uniform decay on the stable subspace: there is `s(t) → 0` with
`‖exp(tA) w‖ ≤ s(t) ‖w‖` for every `w` in it (expand `w` in a basis). -/
theorem saddle_uniform_decay (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ s : ℝ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ t, ∀ w ∈ saddleStableSpace A,
      ‖exp (t • matrixCLM A) w‖ ≤ s t * ‖w‖ := by
  set F := saddleStableSpace A
  set bF := Module.finBasis ℝ F
  set K : Fin (finrank ℝ F) → ℝ := fun j => ‖LinearMap.toContinuousLinearMap (bF.coord j)‖
  refine ⟨fun t => ∑ j, K j * ‖exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖, ?_, ?_⟩
  · have := tendsto_finsetSum (Finset.univ : Finset (Fin (finrank ℝ F))) fun j _ =>
      ((saddle_tendsto A (bF j).2).norm).const_mul (K j)
    simpa using this
  · intro t w hw
    have hsum : w = ∑ j, (bF.coord j ⟨w, hw⟩) • (bF j : Fin n → ℝ) := by
      have h2 := congrArg Subtype.val (bF.sum_repr ⟨w, hw⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      simp only [Module.Basis.coord_apply]
      exact h2.symm
    have hcoord : ∀ j, |bF.coord j ⟨w, hw⟩| ≤ K j * ‖w‖ := by
      intro j
      have := (LinearMap.toContinuousLinearMap (bF.coord j)).le_opNorm ⟨w, hw⟩
      simpa [Real.norm_eq_abs] using this
    calc ‖exp (t • matrixCLM A) w‖
        = ‖∑ j, (bF.coord j ⟨w, hw⟩) • exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖ := by
          conv_lhs => rw [hsum]
          simp [map_sum, map_smul]
      _ ≤ ∑ j, ‖(bF.coord j ⟨w, hw⟩) • exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j, (K j * ‖w‖) * ‖exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg _)
      _ = (∑ j, K j * ‖exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖) * ‖w‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring

/-- On the unstable subspace (the stable subspace of `-A`) no nonzero vector decays under
`exp(tA)`. -/
theorem saddle_unstable_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) {u : Fin n → ℝ}
    (hu : u ∈ saddleStableSpace (-A))
    (hlim : Tendsto (fun t : ℝ => exp (t • matrixCLM A) u) atTop (𝓝 0)) : u = 0 := by
  let : NormedAlgebra ℚ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  obtain ⟨s, hs, hbound⟩ := saddle_uniform_decay (-A)
  have hkey : ∀ t, ‖u‖ ≤ s t * ‖exp (t • matrixCLM A) u‖ := by
    intro t
    have hw := saddle_exp_mem (-A) hu (-t)
    have hneg : (-t) • matrixCLM (-A) = t • matrixCLM A := by
      rw [saddle_matrixCLM_neg, smul_neg, neg_smul, neg_neg]
    rw [hneg] at hw
    have hinv : exp (t • matrixCLM (-A)) * exp (t • matrixCLM A) = 1 := by
      rw [saddle_matrixCLM_neg, smul_neg, ← NormedSpace.exp_add_of_commute
        ((Commute.refl (t • matrixCLM A)).neg_left), neg_add_cancel, NormedSpace.exp_zero]
    have h := hbound t _ hw
    have he : exp (t • matrixCLM (-A)) (exp (t • matrixCLM A) u) = u := by
      change (exp (t • matrixCLM (-A)) * exp (t • matrixCLM A)) u = u
      rw [hinv]
      rfl
    rwa [he] at h
  have hprod : Tendsto (fun t => s t * ‖exp (t • matrixCLM A) u‖) atTop (𝓝 0) := by
    simpa using hs.mul hlim.norm
  have : ‖u‖ ≤ 0 := ge_of_tendsto hprod (Eventually.of_forall hkey)
  exact norm_le_zero_iff.mp this

theorem saddle_re_mem (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℂ}
    (hw : w ∈ saddleStableSpaceC A) : (fun i => (w i).re) ∈ saddleStableSpace A := by
  have hu : hurwitzComplexify (fun i => (w i).re) = (1 / 2 : ℂ) • (w + star w) := by
    funext i
    apply Complex.ext <;> simp [hurwitzComplexify_apply]
    ring
  change hurwitzComplexify _ ∈ saddleStableSpaceC A
  rw [hu]
  exact Submodule.smul_mem _ _ (add_mem hw (saddle_star_mem A hw))

theorem saddle_maxGen_neg (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    (saddleEnd A).maxGenEigenspace μ ≤
      (saddleEnd (-A)).maxGenEigenspace (-μ) := by
  intro w hw
  rw [saddle_mem_maxGen_iff] at hw ⊢
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, ?_⟩
  have e : (-A).map (algebraMap ℝ ℂ) - (-μ) • 1 = -(A.map (algebraMap ℝ ℂ) - μ • 1) := by
    rw [Matrix.map_neg _ (fun a => map_neg _ a), neg_smul, neg_sub, sub_neg_eq_add,
      neg_add_eq_sub]
  rw [e, neg_pow, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]

/-- With no eigenvalue on the imaginary axis, `ℝⁿ` is the sum of the stable subspace of `A` and
the stable subspace of `-A` (the unstable subspace of `A`). -/
theorem saddle_decomposition (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A)
    (v : Fin n → ℝ) :
    ∃ e ∈ saddleStableSpace A, ∃ u ∈ saddleStableSpace (-A), v = e + u := by
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A.map (algebraMap ℝ ℂ))
  have htop : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤
      saddleStableSpaceC A ⊔ saddleStableSpaceC (-A) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ => ?_
    by_cases h0 : f.maxGenEigenspace μ = ⊥
    · rw [h0]
      exact bot_le
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨k, hk⟩ := (saddle_mem_maxGen_iff _ _ _).1 hw
    have hdet : (A.map (algebraMap ℝ ℂ) - μ • 1).det = 0 := by
      have h1 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hk⟩
      rw [Matrix.det_pow] at h1
      exact pow_eq_zero_iff'.mp h1 |>.1
    rcases lt_or_gt_of_ne (hA μ hdet) with hlt | hgt
    · exact (le_iSup_of_le (f := fun μ : {μ : ℂ // μ.re < 0} => f.maxGenEigenspace μ.1)
        ⟨μ, hlt⟩ le_rfl).trans le_sup_left
    · refine (saddle_maxGen_neg A μ).trans ?_
      exact (le_iSup_of_le (f := fun μ : {μ : ℂ // μ.re < 0} =>
        (saddleEnd (-A)).maxGenEigenspace μ.1)
        ⟨-μ, by simpa using hgt⟩ le_rfl).trans le_sup_right
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top
    (x := hurwitzComplexify v)))
  refine ⟨_, saddle_re_mem A hy, _, saddle_re_mem (-A) hz, ?_⟩
  funext i
  have := congrArg (fun w : Fin n → ℂ => (w i).re) hyz
  simpa [hurwitzComplexify_apply] using this.symm

/-- Acemoglu, Theorem 7.18, MS p. 294, with the remaining eigenvalues off the imaginary axis (the
saddle case used in §7.8): a solution of `ẋ = Ax + b` on `[0, ∞)` converges to `x*` if and only
if `x(0) - x*` lies in the stable subspace of `theorem_7_18`; every other initial value gives a
divergent (non-convergent) solution. -/
theorem theorem_7_18_hyperbolic (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A)
    {b xs : Fin n → ℝ} (hxs : A *ᵥ xs + b = 0) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + b) t) :
    Tendsto y atTop (𝓝 xs) ↔ y 0 - xs ∈ saddleStableSpace A := by
  constructor
  · intro hlim
    obtain ⟨e, he, u, hu, hv⟩ := saddle_decomposition A hA (y 0 - xs)
    have hdiff : Tendsto (fun t : ℝ => (y t - xs) - exp (t • matrixCLM A) e) atTop (𝓝 0) := by
      simpa using (hlim.sub_const xs).sub (saddle_tendsto A he)
    have hu0 : Tendsto (fun t : ℝ => exp (t • matrixCLM A) u) atTop (𝓝 0) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [saddle_solution_eq A hxs hy ht, hv, map_add]
      abel
    have := saddle_unstable_eq_zero A hu hu0
    rw [hv, this, add_zero]
    exact he
  · intro hmem
    have := (saddle_tendsto A hmem).const_add xs
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [saddle_solution_eq A hxs hy ht]

/-- A real eigenvector of a negative real eigenvalue lies in the stable subspace. -/
theorem saddle_eigenvector_mem (A : Matrix (Fin n) (Fin n) ℝ) {l : ℝ} (hl : l < 0)
    {v : Fin n → ℝ} (hv : A *ᵥ v = l • v) : v ∈ saddleStableSpace A := by
  change hurwitzComplexify v ∈ saddleStableSpaceC A
  refine Submodule.mem_iSup_of_mem (⟨(l : ℂ), by simpa using hl⟩ : {μ : ℂ // μ.re < 0}) ?_
  rw [saddle_mem_maxGen_iff]
  refine ⟨1, ?_⟩
  rw [pow_one, Matrix.sub_mulVec]
  funext i
  have := RingHom.map_mulVec (algebraMap ℝ ℂ) A v i
  have h2 := congrFun hv i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  simp only [Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  change (A.map (algebraMap ℝ ℂ) *ᵥ ((algebraMap ℝ ℂ) ∘ v)) i - (l : ℂ) * (v i : ℂ) = 0
  rw [← this, h2]
  simp

end LinearSaddle

section SaddleTwo

/-- A real `2 × 2` matrix with negative determinant has two real eigenvalues of opposite sign:
`charpoly = (X - l₁)(X - l₂)` with `l₁ < 0 < l₂`. -/
theorem saddle2_eigen (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det < 0) :
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ l1 + l2 = J.trace ∧ l1 * l2 = J.det ∧
      J.charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) := by
  set τ := J.trace
  set D := J.det
  have hdisc : 0 ≤ τ ^ 2 - 4 * D := by nlinarith [sq_nonneg τ]
  set s := Real.sqrt (τ ^ 2 - 4 * D)
  have hs : s ^ 2 = τ ^ 2 - 4 * D := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsτ : |τ| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(τ - s) / 2, (τ + s) / 2, ?_, ?_, by ring, ?_, ?_⟩
  · linarith [le_abs_self τ]
  · linarith [neg_abs_le τ]
  · nlinarith
  · rw [Matrix.charpoly_fin_two]
    have ht : Polynomial.C J.trace = Polynomial.C ((τ - s) / 2) + Polynomial.C ((τ + s) / 2) := by
      rw [← map_add]; congr 1; ring
    have hd : Polynomial.C J.det = Polynomial.C ((τ - s) / 2) * Polynomial.C ((τ + s) / 2) := by
      rw [← map_mul]; congr 1; nlinarith
    rw [ht, hd]
    ring

/-- A real `2 × 2` matrix with negative determinant has exactly one stable eigenvalue. -/
theorem saddle2_stableEigenCount (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det < 0) :
    stableEigenCount J = 1 := by
  obtain ⟨l1, l2, h1, h2, -, -, hJ⟩ := saddle2_eigen J hdet
  rw [stableEigenCount, hJ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [h1, h2.le]

/-- A real `2 × 2` matrix with negative determinant is hyperbolic. -/
theorem saddle2_hyperbolic (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det < 0) :
    DifferentialEquations.IsHyperbolic J := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := saddle2_eigen J hdet
  intro μ hμ
  have e : (J.map (algebraMap ℝ ℂ) - μ • 1).det = (μ - l1) * (μ - l2) := by
    rw [Matrix.det_fin_two]
    have hs : (l1 : ℂ) + l2 = J 0 0 + J 1 1 := by
      have := hsum
      rw [Matrix.trace_fin_two] at this
      exact_mod_cast this
    have hp : (l1 : ℂ) * l2 = J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
      have := hprod
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    simp
    linear_combination μ * hs - hp
  rw [e] at hμ
  rcases mul_eq_zero.1 hμ with h | h
  · rw [sub_eq_zero.1 h]; simp; linarith
  · rw [sub_eq_zero.1 h]; simp; linarith

end SaddleTwo

section StableManifold

variable {n : ℕ}

/-- Acemoglu, Theorem 7.19, MS p. 295, conclusion made precise. There are an open neighbourhood
`B` of `x*`, an `m`-dimensional subspace `E`, a subspace `F` with `E ∩ F = 0` and a continuous
`h : ℝⁿ → F` with `h 0 = 0`, such that from every point `x* + e + h(e)` (`e ∈ E`) of the
`m`-dimensional manifold `M = {x* + e + h(e) : e ∈ E} ∩ B` (the graph of `h` over `E`, an open
piece of it) the system `ẋ = G(x)` has a solution converging to `x*`, and every solution on
`[0, ∞)` from that point coincides with it. -/
def StableManifoldConclusion {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (m : ℕ) :
    Prop :=
  ∃ (B : Set (Fin n → ℝ)) (E F : Submodule ℝ (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ),
    IsOpen B ∧ xs ∈ B ∧ finrank ℝ E = m ∧ Disjoint E F ∧ Continuous h ∧ h 0 = 0 ∧
    (∀ e, h e ∈ F) ∧
    ∀ e ∈ E, xs + e + h e ∈ B → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
      ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for flows), as a statement
on `ℝⁿ`: for `C¹` `G` with `G(x*) = 0` whose Jacobian `A = DG(x*)` has `m` eigenvalues with
negative real part and the rest with positive real part, the conclusion
`StableManifoldConclusion G x* m` holds. (Printed "`F(x*) = 0`" means `G(x*) = 0`.) Not proved
here in general (programme decision 6); proved for linear systems (`theorem_7_19_linear`,
`theorem_7_19_affine_instance`) and for a nonlinear example (`theorem_7_19_example`). -/
def StableManifoldStatement (n : ℕ) : Prop :=
  ∀ (G : (Fin n → ℝ) → Fin n → ℝ) (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (xs : Fin n → ℝ), (∀ x, HasFDerivAt G (DG x) x) → Continuous DG → G xs = 0 →
    DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) →
    StableManifoldConclusion G xs
      (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))

/-- Acemoglu, Theorem 7.19, MS p. 295, linear case (from Theorem 7.18): for `G(x) = A(x - x*)`
the conclusion holds with `B = ℝⁿ`, `E` the stable subspace and `h = 0` (no hyperbolicity
needed). -/
theorem theorem_7_19_linear (A : Matrix (Fin n) (Fin n) ℝ) (xs : Fin n → ℝ) :
    StableManifoldConclusion (fun x => A *ᵥ (x - xs)) xs (stableEigenCount A) := by
  obtain ⟨F, hF⟩ := (saddleStableSpace A).exists_isCompl
  have hxs : A *ᵥ xs + -(A *ᵥ xs) = 0 := add_neg_cancel _
  have hG : ∀ x, A *ᵥ (x - xs) = A *ᵥ x + -(A *ᵥ xs) := by
    intro x
    rw [Matrix.mulVec_sub, sub_eq_add_neg]
  refine ⟨univ, saddleStableSpace A, F, 0, isOpen_univ, trivial,
    by rw [saddle_finrank_real, saddle_finrank_complex], hF.disjoint, continuous_const, rfl,
    fun _ => F.zero_mem, fun e he _ => ?_⟩
  have hmem : xs + e + (0 : (Fin n → ℝ) → Fin n → ℝ) e - xs ∈ saddleStableSpace A := by
    simpa using he
  refine ⟨fun t => xs + exp (t • matrixCLM A) (xs + e + (0 : (Fin n → ℝ) → Fin n → ℝ) e - xs),
    by simp, fun t _ => ?_, by simpa using (saddle_tendsto A hmem).const_add xs, ?_⟩
  · simp only [hG]
    exact saddle_solution_hasDerivAt A hxs _ t
  · intro y hy0 hy t ht
    have hy' : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + -(A *ᵥ xs)) t := fun t ht => by
      rw [← hG]; exact hy t ht
    rw [saddle_solution_eq A hxs hy' ht, hy0]

/-- `x(0)`-uniqueness for the scalar linear equation `ḋ = c d` on `[0, ∞)`. -/
theorem stableManifold_scalar_unique {c : ℝ} {d : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (c * d t) t) (h0 : d 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    d t = 0 := by
  set g := fun s => Real.exp (-c * s) * d s
  have hg : ∀ s, 0 ≤ s → HasDerivAt g 0 s := by
    intro s hs
    have h1 := ((hasDerivAt_id s).const_mul (-c)).exp.mul (hd s hs)
    refine h1.congr_deriv ?_
    simp only [id]
    ring
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun s hs => hg s hs.1)
    (fun s hs => (hg s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have : g t = 0 := by rw [hconst]; simp [g, h0]
  simpa [g, (Real.exp_pos _).ne'] using this

/-- The nonlinear system `ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²` (steady state `0`, Jacobian
`diag(-1, 1)`); its stable manifold is the parabola `x₁ = -x₀²/3`. -/
def stableManifoldExampleG (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 0, x 1 + x 0 ^ 2]

/-- Acemoglu, Theorem 7.19, MS p. 295, a genuinely nonlinear instance: for
`stableManifoldExampleG` the conclusion holds with `m = 1`, `E = span{e₀}`, `F = span{e₁}` and the
curved graph `h(e) = (0, -e₀²/3)`; from `(a, -a²/3)` the solution is
`(a e^{-t}, -(a²/3) e^{-2t})`. -/
theorem theorem_7_19_example : StableManifoldConclusion stableManifoldExampleG 0 1 := by
  set e0 : Fin 2 → ℝ := Pi.single 0 1
  set e1 : Fin 2 → ℝ := Pi.single 1 1
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e0] at this
  refine ⟨univ, Submodule.span ℝ {e0}, Submodule.span ℝ {e1},
    fun e => ![0, -(e 0) ^ 2 / 3], isOpen_univ, trivial, finrank_span_singleton he0, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv0 hv1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hv1
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp [e0, e1] at h0 h1
    funext i
    fin_cases i <;> simp [e0, ← h0]
  · refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact ((continuous_apply 0).pow 2).neg.div_const 3
  · funext i
    fin_cases i <;> simp
  · intro e
    refine Submodule.mem_span_singleton.2 ⟨-(e 0) ^ 2 / 3, ?_⟩
    funext i
    fin_cases i <;> simp [e1]
  · intro e he _
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 he
    set x : ℝ → Fin 2 → ℝ := fun t => ![a * Real.exp (-t), -(a ^ 2 / 3) * Real.exp (-t) ^ 2]
    have hx0 : x 0 = 0 + a • e0 + ![0, -((a • e0) 0) ^ 2 / 3] := by
      funext i
      fin_cases i
      · simp [x, e0]
      · simp [x, e0]
        ring
    have hx : ∀ t, HasDerivAt x (stableManifoldExampleG (x t)) t := by
      intro t
      have hE : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [x, stableManifoldExampleG] using hE.const_mul a
      · refine ((hE.pow 2).const_mul (-(a ^ 2 / 3))).congr_deriv ?_
        simp [x, stableManifoldExampleG]
        ring
    refine ⟨x, hx0, fun t _ => hx t, ?_, ?_⟩
    · refine tendsto_pi_nhds.2 fun i => ?_
      have hE := Real.tendsto_exp_neg_atTop_nhds_zero
      fin_cases i
      · simpa [x] using hE.const_mul a
      · simpa [x] using (hE.pow 2).const_mul (-(a ^ 2 / 3))
    · intro y hy0 hy t ht
      have hy0' : y 0 = x 0 := by rw [hy0, hx0]
      have hd0 : ∀ s, 0 ≤ s → y s 0 = x s 0 := by
        intro s hs
        have := stableManifold_scalar_unique (c := -1) (d := fun s => y s 0 - x s 0)
          (fun s hs => by
            refine ((hasDerivAt_pi.1 (hy s hs) 0).sub (hasDerivAt_pi.1 (hx s) 0)).congr_deriv ?_
            simp [stableManifoldExampleG]
            ring)
          (by simp [hy0']) hs
        linarith
      have hd1 : y t 1 = x t 1 := by
        have := stableManifold_scalar_unique (c := 1) (d := fun s => y s 1 - x s 1)
          (fun s hs => by
            refine ((hasDerivAt_pi.1 (hy s hs) 1).sub (hasDerivAt_pi.1 (hx s) 1)).congr_deriv ?_
            simp only [stableManifoldExampleG, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hd0 s hs]
            ring)
          (by simp [hy0']) ht
        linarith
      funext i
      fin_cases i
      · exact hd0 t ht
      · exact hd1

theorem saddle_toMatrix'_matrixCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.toMatrix' (matrixCLM A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = A :=
  LinearMap.toMatrix'_toLin' A

/-- Acemoglu, Theorem 7.19, MS p. 295, for affine `G(x) = A(x - x*)`: whatever derivative `DG`
is supplied, `DG(x*) = A`, and the conclusion of `StableManifoldStatement` holds. -/
theorem theorem_7_19_affine_instance (A : Matrix (Fin n) (Fin n) ℝ) (xs : Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hDG : ∀ x, HasFDerivAt (fun x => A *ᵥ (x - xs)) (DG x) x) :
    StableManifoldConclusion (fun x => A *ᵥ (x - xs)) xs
      (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) := by
  have h1 : HasFDerivAt (fun x => A *ᵥ (x - xs)) (matrixCLM A) xs := by
    have := (matrixCLM A).hasFDerivAt.comp xs ((hasFDerivAt_id xs).sub_const xs)
    simpa [Function.comp_def, matrixCLM_apply] using this
  rw [(hDG xs).unique h1, saddle_toMatrix'_matrixCLM]
  exact theorem_7_19_linear A xs

/-- The derivative of `stableManifoldExampleG`: the matrix `[[-1, 0], [2x₀, 1]]`. -/
noncomputable def stableManifoldExampleDG (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  matrixCLM !![-1, 0; 0, 1] + (2 * x 0) • matrixCLM !![0, 0; 1, 0]

theorem stableManifold_example_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt stableManifoldExampleG (stableManifoldExampleDG x) x := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine (hasFDerivAt_apply (𝕜 := ℝ) 0 x).neg.congr_fderiv ?_
    ext v
    simp [stableManifoldExampleDG, matrixCLM_apply, dotProduct, Fin.sum_univ_two]
  · have h := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).add ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).pow 2)
    refine h.congr_fderiv ?_
    ext v
    simp [stableManifoldExampleDG, matrixCLM_apply, dotProduct, Fin.sum_univ_two]

theorem stableManifold_example_stableEigenCount :
    stableEigenCount !![(-1 : ℝ), 0; 0, 1] = 1 :=
  saddle2_stableEigenCount _ (by rw [Matrix.det_fin_two]; norm_num)

theorem stableManifold_example_hyperbolic :
    DifferentialEquations.IsHyperbolic !![(-1 : ℝ), 0; 0, 1] :=
  saddle2_hyperbolic _ (by rw [Matrix.det_fin_two]; norm_num)

/-- Acemoglu, Theorem 7.19, MS p. 295, nonlinear instance with the hypotheses checked: for
`stableManifoldExampleG` the derivative exists everywhere and is continuous, `G(0) = 0`, the
Jacobian `diag(-1, 1)` is hyperbolic with one stable eigenvalue, and for every derivative `DG`
the conclusion of `StableManifoldStatement` holds. -/
theorem theorem_7_19_example_instance :
    (∀ x, HasFDerivAt stableManifoldExampleG (stableManifoldExampleDG x) x) ∧
      Continuous stableManifoldExampleDG ∧ stableManifoldExampleG 0 = 0 ∧
      DifferentialEquations.IsHyperbolic (LinearMap.toMatrix'
        (stableManifoldExampleDG 0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) ∧
      ∀ DG : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        (∀ x, HasFDerivAt stableManifoldExampleG (DG x) x) →
        StableManifoldConclusion stableManifoldExampleG 0
          (stableEigenCount (LinearMap.toMatrix' (DG 0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) := by
  have h0 : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
    simp [stableManifoldExampleDG]
  refine ⟨stableManifold_example_hasFDerivAt, ?_, ?_, ?_, fun DG hDG => ?_⟩
  · unfold stableManifoldExampleDG
    exact continuous_const.add (((continuous_const.mul (continuous_apply 0))).smul
      continuous_const)
  · funext i
    fin_cases i <;> simp [stableManifoldExampleG]
  · rw [h0, saddle_toMatrix'_matrixCLM]
    exact stableManifold_example_hyperbolic
  · rw [(hDG 0).unique (stableManifold_example_hasFDerivAt 0), h0, saddle_toMatrix'_matrixCLM,
      stableManifold_example_stableEigenCount]
    exact theorem_7_19_example

end StableManifold

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The q-theory of investment (Acemoglu §7.8, Exercise 7.24)

Acemoglu, *Introduction to Modern Economic Growth*, §7.8, MS pp. 292–297, and Exercise 7.24,
MS p. 306. The firm maximises `∫ e^{-rt} [f(k) - i - φ(i)] dt` subject to `k̇ = i - δk` (7.61).

* Hamiltonian and necessary conditions: `qTheoryHamiltonian`,
  `qTheory_hamiltonian_hasDerivAt_i`, `qTheory_hamiltonian_hasDerivAt_k`; (7.62) `equation_7_62`,
  (7.63) `equation_7_63`, (7.64) `equation_7_64`.
* Steady state (`QTheoryModel`, instance `qTheoryExample`): a unique `k* > 0` with
  `f'(k*) = (r + δ)(1 + φ'(δk*))` (`qTheory_steady_state`), the only rest point
  (`qTheory_rest_point`), Tobin's `q* = f'(k*)/(r + δ) > 1` (`qTheory_tobin_q`).
* Exercise 7.24(2): the `i̇ = 0` locus is strictly decreasing everywhere (`exercise_7_24_2`) with
  slope `f''/((r + δ)φ'') < 0` at the steady state (`exercise_7_24_2_slope`).
* Exercise 7.24(3): the Jacobian (`exercise_7_24_3_jacobian`), one negative and one positive
  eigenvalue with a downward-sloping stable arm spanning the stable subspace (`exercise_7_24_3`),
  and convergence of the linearisation exactly on the arm (`exercise_7_24_3_saddle`, from
  `theorem_7_18_hyperbolic`).
* Exercise 7.24(4) (nonlinear): along a convergent solution with `k(0) < k*`, `i(0) > i*`,
  `i(t) ↓ i*` and `k(t) ↑ k*` (`exercise_7_24_4`; hypotheses bundled in `QTheoryPath`, instance
  `exercise_7_24_4_instance`). Proof: `k̇` and `φ''(i) i̇` solve a linear cooperative system
  (`QTheoryPath.hasDerivAt_h`, `QTheoryPath.hasDerivAt_g`), whose positive cone is forward
  invariant (`qTheory_cone_invariant`, barrier `qTheory_pair_barrier`); a convergent path enters
  either cone only at the steady state (`QTheoryPath.steady_of_cone`).
* Paths off the arm: above it the transversality condition fails (`qTheory_tvc_violation`,
  instance `qTheory_tvc_violation_instance`); below it a spell of zero investment contradicts the
  costate equation (`qTheory_below_arm`).
* Exercise 7.24(1): with `φ' = 0` the necessary conditions force `k(t) = k̂` for all `t ≥ 0`, so
  no admissible path exists from `k(0) ≠ k̂` (`exercise_7_24_1`, `exercise_7_24_1_no_path`).
* Exercise 7.24(5): `φ(i/k)` adjustment costs (`exercise_7_24_5_hamiltonian`,
  `exercise_7_24_5`: `f'(k*) = r + δ + rφ'(δ)/k*`).
* Exercise 7.24(6) (read as `i ≥ 0`): the constrained maximiser of the Hamiltonian
  (`exercise_7_24_6`).
* Printed inconsistency: `φ` strictly increasing with `φ'(0) = 0` and strictly convex
  (`qTheory_phi_strictMono_printed_false`).
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set Matrix Module

section QTheoryBarrier

/-- Two-function barrier on `[a, b]`: if `f, g ≤ B` at `a` and, at a first contact of either
with `B` (the other still below), it crosses `B` strictly downwards, then `f, g ≤ B` on
`[a, b]`. Derivatives are needed only on `[a, b]`. -/
theorem qTheory_pair_barrier {f g df dg B dB : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (df t) t) (hg : ∀ t ∈ Icc a b, HasDerivAt g (dg t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (dB t) t) (hf0 : f a ≤ B a) (hg0 : g a ≤ B a)
    (hb1 : ∀ t ∈ Ico a b, f t = B t → g t ≤ B t → df t < dB t)
    (hb2 : ∀ t ∈ Ico a b, g t = B t → f t ≤ B t → dg t < dB t) :
    ∀ t ∈ Icc a b, f t ≤ B t ∧ g t ≤ B t := by
  let S : Set ℝ := {t | f t ≤ B t ∧ g t ≤ B t}
  have hcont : ContinuousOn (fun t => (f t - B t, g t - B t)) (Icc a b) := by
    intro t ht
    exact (((hf t ht).continuousAt.sub (hB t ht).continuousAt).prodMk
      ((hg t ht).continuousAt.sub (hB t ht).continuousAt)).continuousWithinAt
  have hclosed : IsClosed (S ∩ Icc a b) := by
    have hC : IsClosed {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} :=
      (isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd continuous_const)
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc hC
    convert this using 1
    ext t
    simp only [S, mem_inter_iff, mem_preimage]
    change (f t ≤ B t ∧ g t ≤ B t) ∧ t ∈ Icc a b ↔ t ∈ Icc a b ∧ (f t - B t ≤ 0 ∧ g t - B t ≤ 0)
    rw [sub_nonpos, sub_nonpos]
    tauto
  have hsub := hclosed.Icc_subset_of_forall_exists_gt (a := a) (b := b) ⟨hf0, hg0⟩ ?_
  · exact fun t ht => hsub ht
  rintro t ⟨htS, ht⟩ y hy
  have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
  have h1 := RamseyCassKoopmans.ODE.eventually_below_right (hf t htI) (hB t htI) htS.1
    (fun heq => hb1 t ht heq htS.2)
  have h2 := RamseyCassKoopmans.ODE.eventually_below_right (hg t htI) (hB t htI) htS.2
    (fun heq => hb2 t ht heq htS.1)
  obtain ⟨u, hu1, hu2, huy⟩ := (h1.and (h2.and (Ioc_mem_nhdsGT hy))).exists
  exact ⟨u, ⟨hu1, hu2⟩, huy⟩

/-- The positive cone is forward invariant for the linear cooperative system
`ḣ = a(t) g - δ h`, `ġ = ρ g + c(t) h` with `a, c ≥ 0` continuous. -/
theorem qTheory_cone_invariant {h g a c : ℝ → ℝ} {δ ρ t0 : ℝ}
    (ha : ∀ t, t0 ≤ t → 0 ≤ a t) (hc : ∀ t, t0 ≤ t → 0 ≤ c t)
    (hac : ContinuousOn a (Ici t0)) (hcc : ContinuousOn c (Ici t0))
    (hh : ∀ t, t0 ≤ t → HasDerivAt h (a t * g t - δ * h t) t)
    (hg : ∀ t, t0 ≤ t → HasDerivAt g (ρ * g t + c t * h t) t)
    (hh0 : 0 ≤ h t0) (hg0 : 0 ≤ g t0) : ∀ t, t0 ≤ t → 0 ≤ h t ∧ 0 ≤ g t := by
  intro T hT
  obtain ⟨Ka, hKa⟩ := isCompact_Icc.exists_bound_of_continuousOn (hac.mono
    (Icc_subset_Ici_self : Icc t0 T ⊆ Ici t0))
  obtain ⟨Kc, hKc⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcc.mono
    (Icc_subset_Ici_self : Icc t0 T ⊆ Ici t0))
  set L := |δ| + |ρ| + |Ka| + |Kc| + 1 with hLdef
  have hbar : ∀ ε > 0, -h T ≤ ε * Real.exp (L * (T - t0)) ∧ -g T ≤ ε * Real.exp (L * (T - t0)) := by
    intro ε hε
    set B := fun t => ε * Real.exp (L * (t - t0))
    have hBd : ∀ t, HasDerivAt B (L * B t) t := by
      intro t
      have := (((hasDerivAt_id t).sub_const t0).const_mul L).exp.const_mul ε
      refine this.congr_deriv ?_
      simp only [B, id]
      ring
    have hBpos : ∀ t, 0 < B t := fun t => mul_pos hε (Real.exp_pos _)
    have hres := qTheory_pair_barrier (a := t0) (b := T) (f := fun t => -h t)
      (g := fun t => -g t) (fun t ht => (hh t ht.1).neg) (fun t ht => (hg t ht.1).neg)
      (fun t _ => hBd t) (by simp [B]; linarith) (by simp [B]; linarith) ?_ ?_ T ⟨hT, le_rfl⟩
    · exact hres
    · intro t ht h1 h2
      have hat := ha t ht.1
      have hKat : a t ≤ |Ka| := (le_abs_self _).trans ((hKa t (Ico_subset_Icc_self ht)).trans
        (le_abs_self _))
      have hB := hBpos t
      have e1 : -(a t * g t - δ * h t) = a t * (-g t) - δ * (-h t) := by ring
      rw [e1, h1]
      have i1 : a t * (-g t) ≤ a t * B t := mul_le_mul_of_nonneg_left h2 hat
      have i2 : a t * B t ≤ |Ka| * B t := mul_le_mul_of_nonneg_right hKat hB.le
      have i3 : -δ * B t ≤ |δ| * B t := mul_le_mul_of_nonneg_right (by
        have := neg_abs_le δ; linarith) hB.le
      have i4 : (|δ| + |Ka|) * B t < L * B t := by
        apply mul_lt_mul_of_pos_right _ hB
        have := abs_nonneg ρ
        have := abs_nonneg Kc
        linarith
      nlinarith
    · intro t ht h1 h2
      have hct := hc t ht.1
      have hKct : c t ≤ |Kc| := (le_abs_self _).trans ((hKc t (Ico_subset_Icc_self ht)).trans
        (le_abs_self _))
      have hB := hBpos t
      have e1 : -(ρ * g t + c t * h t) = ρ * (-g t) + c t * (-h t) := by ring
      rw [e1, h1]
      have i1 : c t * (-h t) ≤ c t * B t := mul_le_mul_of_nonneg_left h2 hct
      have i2 : c t * B t ≤ |Kc| * B t := mul_le_mul_of_nonneg_right hKct hB.le
      have i3 : ρ * B t ≤ |ρ| * B t := mul_le_mul_of_nonneg_right (le_abs_self ρ) hB.le
      have i4 : (|ρ| + |Kc|) * B t < L * B t := by
        apply mul_lt_mul_of_pos_right _ hB
        have := abs_nonneg δ
        have := abs_nonneg Ka
        linarith
      nlinarith
  constructor
  · by_contra hneg
    have hpos : 0 < -h T := by linarith [not_le.mp hneg]
    have := (hbar (-h T / (2 * Real.exp (L * (T - t0)))) (by positivity)).1
    rw [div_mul_eq_mul_div, mul_comm 2, ← div_div,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at this
    linarith
  · by_contra hneg
    have hpos : 0 < -g T := by linarith [not_le.mp hneg]
    have := (hbar (-g T / (2 * Real.exp (L * (T - t0)))) (by positivity)).2
    rw [div_mul_eq_mul_div, mul_comm 2, ← div_div,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at this
    linarith

end QTheoryBarrier

section QTheoryPathDef

/-- A solution `(k, i)` on `[0, ∞)` of the q-theory dynamics (7.61), (7.64),
`k̇ = i - δk`, `i̇ = [(r + δ)(1 + φ'(i)) - f'(k)] / φ''(i)`, with the regularity used in
Exercise 7.24: `f'' < 0` and `φ'' > 0` continuous, `r + δ > 0`, `k > 0`. -/
structure QTheoryPath (r δ : ℝ) (f' f'' φ' φ'' k i : ℝ → ℝ) : Prop where
  hf' : ∀ x, 0 < x → HasDerivAt f' (f'' x) x
  hf'' : ∀ x, 0 < x → f'' x < 0
  hf''c : ContinuousOn f'' (Ioi 0)
  hφ' : ∀ x, HasDerivAt φ' (φ'' x) x
  hφ'' : ∀ x, 0 < φ'' x
  hφ''c : Continuous φ''
  hrδ : 0 < r + δ
  hkpos : ∀ t, 0 ≤ t → 0 < k t
  hk : ∀ t, 0 ≤ t → HasDerivAt k (i t - δ * k t) t
  hi : ∀ t, 0 ≤ t → HasDerivAt i (((r + δ) * (1 + φ' (i t)) - f' (k t)) / φ'' (i t)) t

end QTheoryPathDef

section QTheoryPathLemmas

variable {r δ : ℝ} {f' f'' φ' φ'' k i : ℝ → ℝ}

/-- `ḣ` for `h = i - δk` (the `k̇ = 0` locus is `h = 0`). -/
theorem QTheoryPath.hasDerivAt_h (P : QTheoryPath r δ f' f'' φ' φ'' k i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => i s - δ * k s)
      ((1 / φ'' (i t)) * ((r + δ) * (1 + φ' (i t)) - f' (k t)) - δ * (i t - δ * k t)) t := by
  refine ((P.hi t ht).sub ((P.hk t ht).const_mul δ)).congr_deriv ?_
  rw [div_eq_inv_mul, one_div]

/-- `ġ` for `g = (r + δ)(1 + φ'(i)) - f'(k)` (the `i̇ = 0` locus is `g = 0`). -/
theorem QTheoryPath.hasDerivAt_g (P : QTheoryPath r δ f' f'' φ' φ'' k i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (r + δ) * (1 + φ' (i s)) - f' (k s))
      ((r + δ) * ((r + δ) * (1 + φ' (i t)) - f' (k t)) + (-f'' (k t)) * (i t - δ * k t)) t := by
  have h1 := (((P.hφ' (i t)).comp t (P.hi t ht)).const_add 1).const_mul (r + δ)
  have h2 := (P.hf' (k t) (P.hkpos t ht)).comp t (P.hk t ht)
  refine (h1.sub h2).congr_deriv ?_
  have := (P.hφ'' (i t)).ne'
  field_simp
  ring

theorem QTheoryPath.i_continuousOn (P : QTheoryPath r δ f' f'' φ' φ'' k i) :
    ContinuousOn i (Ici 0) :=
  fun t ht => (P.hi t ht).continuousAt.continuousWithinAt

theorem QTheoryPath.k_continuousOn (P : QTheoryPath r δ f' f'' φ' φ'' k i) :
    ContinuousOn k (Ici 0) :=
  fun t ht => (P.hk t ht).continuousAt.continuousWithinAt

theorem QTheoryPath.f'_strictAntiOn (P : QTheoryPath r δ f' f'' φ' φ'' k i) :
    StrictAntiOn f' (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f'') (convex_Ioi 0)
    (fun x hx => (P.hf' x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioi] at hx
    exact (P.hf' x hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    exact P.hf'' x hx

/-- Forward invariance of `{h ≥ 0, g ≥ 0}` and of `{h ≤ 0, g ≤ 0}` along the path. -/
theorem QTheoryPath.cone (P : QTheoryPath r δ f' f'' φ' φ'' k i) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (σ : ℝ) (h0 : 0 ≤ σ * (i t0 - δ * k t0))
    (g0 : 0 ≤ σ * ((r + δ) * (1 + φ' (i t0)) - f' (k t0))) :
    ∀ t, t0 ≤ t → 0 ≤ σ * (i t - δ * k t) ∧
      0 ≤ σ * ((r + δ) * (1 + φ' (i t)) - f' (k t)) := by
  refine qTheory_cone_invariant (a := fun t => 1 / φ'' (i t)) (c := fun t => -f'' (k t))
    (δ := δ) (ρ := r + δ) (fun t _ => (one_div_pos.2 (P.hφ'' _)).le)
    (fun t ht => by linarith [P.hf'' (k t) (P.hkpos t (ht0.trans ht))]) ?_ ?_ ?_ ?_ h0 g0
  · refine ContinuousOn.div continuousOn_const
      (P.hφ''c.comp_continuousOn (P.i_continuousOn.mono (Ici_subset_Ici.2 ht0)))
      fun t _ => (P.hφ'' _).ne'
  · refine (P.hf''c.comp (P.k_continuousOn.mono (Ici_subset_Ici.2 ht0))
      fun t ht => P.hkpos t (ht0.trans ht)).neg
  · intro t ht
    refine ((P.hasDerivAt_h (ht0.trans ht)).const_mul σ).congr_deriv ?_
    ring
  · intro t ht
    refine ((P.hasDerivAt_g (ht0.trans ht)).const_mul σ).congr_deriv ?_
    ring

/-- A convergent path that enters a closed cone `{h, g ≥ 0}` or `{h, g ≤ 0}` is at the steady
state at that moment. -/
theorem QTheoryPath.steady_of_cone (P : QTheoryPath r δ f' f'' φ' φ'' k i) {ks : ℝ}
    (hks : 0 < ks) (hss : f' ks = (r + δ) * (1 + φ' (δ * ks)))
    (hklim : Tendsto k atTop (𝓝 ks)) (hilim : Tendsto i atTop (𝓝 (δ * ks)))
    {t0 : ℝ} (ht0 : 0 ≤ t0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ σ * (i t0 - δ * k t0)) (g0 : 0 ≤ σ * ((r + δ) * (1 + φ' (i t0)) - f' (k t0))) :
    k t0 = ks ∧ i t0 = δ * ks := by
  have hcone := P.cone ht0 σ h0 g0
  have hφmono : StrictMono φ' := strictMono_of_hasDerivAt_pos P.hφ' P.hφ''
  have hfanti : StrictAntiOn f' (Ioi 0) := P.f'_strictAntiOn
  have hderivk : ∀ t, t0 < t → HasDerivWithinAt k (i t - δ * k t) (Ioi t0) t :=
    fun t ht => (P.hk t (ht0.trans ht.le)).hasDerivWithinAt
  have hderivi : ∀ t, t0 < t → HasDerivWithinAt i
      (((r + δ) * (1 + φ' (i t)) - f' (k t)) / φ'' (i t)) (Ioi t0) t :=
    fun t ht => (P.hi t (ht0.trans ht.le)).hasDerivWithinAt
  have hkc : ContinuousOn k (Ici t0) := P.k_continuousOn.mono (Ici_subset_Ici.2 ht0)
  have hic : ContinuousOn i (Ici t0) := P.i_continuousOn.mono (Ici_subset_Ici.2 ht0)
  rcases hσ with rfl | rfl
  · have hkm : MonotoneOn k (Ici t0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t0) hkc
        (by rw [interior_Ici]; exact hderivk)
        (by rw [interior_Ici]; intro t ht; simpa using (hcone t ht.le).1)
    have him : MonotoneOn i (Ici t0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t0) hic
        (by rw [interior_Ici]; exact hderivi)
        (by rw [interior_Ici]; intro t ht
            exact div_nonneg (by simpa using (hcone t ht.le).2) (P.hφ'' _).le)
    have hk1 : k t0 ≤ ks := ge_of_tendsto hklim (eventually_atTop.2 ⟨t0, fun s hs =>
      hkm self_mem_Ici hs hs⟩)
    have hi1 : i t0 ≤ δ * ks := ge_of_tendsto hilim (eventually_atTop.2 ⟨t0, fun s hs =>
      him self_mem_Ici hs hs⟩)
    have hg := g0
    simp only [one_mul] at hg
    have hf1 : f' ks ≤ f' (k t0) := hfanti.antitoneOn (P.hkpos t0 ht0) hks hk1
    have hφ1 : φ' (δ * ks) ≤ φ' (i t0) := by
      have := P.hrδ
      nlinarith
    have hi2 : i t0 = δ * ks := le_antisymm hi1 (hφmono.le_iff_le.1 hφ1)
    refine ⟨le_antisymm hk1 ?_, hi2⟩
    by_contra hlt
    have := hfanti (P.hkpos t0 ht0) hks (not_le.1 hlt)
    rw [hi2] at hg
    linarith
  · have hka : AntitoneOn k (Ici t0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t0) hkc
        (by rw [interior_Ici]; exact hderivk)
        (by rw [interior_Ici]; intro t ht; linarith [(hcone t ht.le).1])
    have hia : AntitoneOn i (Ici t0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t0) hic
        (by rw [interior_Ici]; exact hderivi)
        (by rw [interior_Ici]; intro t ht
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [(hcone t ht.le).2])
              (P.hφ'' _).le)
    have hk1 : ks ≤ k t0 := le_of_tendsto hklim (eventually_atTop.2 ⟨t0, fun s hs =>
      hka self_mem_Ici hs hs⟩)
    have hi1 : δ * ks ≤ i t0 := le_of_tendsto hilim (eventually_atTop.2 ⟨t0, fun s hs =>
      hia self_mem_Ici hs hs⟩)
    have hg : (r + δ) * (1 + φ' (i t0)) ≤ f' (k t0) := by linarith
    have hf1 : f' (k t0) ≤ f' ks := hfanti.antitoneOn hks (P.hkpos t0 ht0) hk1
    have hφ1 : φ' (i t0) ≤ φ' (δ * ks) := by
      have := P.hrδ
      nlinarith
    have hi2 : i t0 = δ * ks := le_antisymm (hφmono.le_iff_le.1 hφ1) hi1
    refine ⟨le_antisymm ?_ hk1, hi2⟩
    by_contra hlt
    have := hfanti hks (P.hkpos t0 ht0) (not_le.1 hlt)
    rw [hi2] at hg
    linarith


/-- Acemoglu, Exercise 7.24(4), MS p. 306 (and the claim on p. 296): along a solution of the
q-theory dynamics converging to the steady state `(k*, i* = δk*)`, if `k(0) < k*` then
`i(0) > i*`, investment falls monotonically towards `i*` (`i(t) ↓ i*`), and capital rises
monotonically towards `k*`. Proof: `h = k̇` and `g = φ''(i) i̇` satisfy a linear cooperative
system, so the cones `{h, g ≥ 0}` and `{h, g ≤ 0}` are forward invariant; a convergent path can
enter them only at the steady state, so `h g < 0` until the steady state is reached. -/
theorem exercise_7_24_4 (P : QTheoryPath r δ f' f'' φ' φ'' k i) {ks : ℝ}
    (hks : 0 < ks) (hss : f' ks = (r + δ) * (1 + φ' (δ * ks)))
    (hklim : Tendsto k atTop (𝓝 ks)) (hilim : Tendsto i atTop (𝓝 (δ * ks)))
    (hk0 : k 0 < ks) :
    δ * ks < i 0 ∧ AntitoneOn i (Ici 0) ∧ MonotoneOn k (Ici 0) ∧
      ∀ t, 0 ≤ t → δ * ks ≤ i t ∧ k t ≤ ks := by
  set H := fun s => i s - δ * k s with hHdef
  set G := fun s => (r + δ) * (1 + φ' (i s)) - f' (k s) with hGdef
  have hHc : ∀ t, 0 ≤ t → ContinuousAt H t := fun t ht => (P.hasDerivAt_h ht).continuousAt
  have hGc : ∀ t, 0 ≤ t → ContinuousAt G t := fun t ht => (P.hasDerivAt_g ht).continuousAt
  have hss' : ∀ t, 0 ≤ t → (0 ≤ H t ∧ 0 ≤ G t ∨ H t ≤ 0 ∧ G t ≤ 0) → k t = ks ∧ i t = δ * ks := by
    intro t ht hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact P.steady_of_cone hks hss hklim hilim ht 1 (Or.inl rfl)
        (by rw [one_mul]; exact h1) (by rw [one_mul]; exact h2)
    · exact P.steady_of_cone hks hss hklim hilim ht (-1) (Or.inr rfl)
        (by rw [neg_one_mul, neg_nonneg]; exact h1) (by rw [neg_one_mul, neg_nonneg]; exact h2)
  have hnot0 : ¬ (0 ≤ H 0 ∧ 0 ≤ G 0 ∨ H 0 ≤ 0 ∧ G 0 ≤ 0) := by
    intro hc
    have := (hss' 0 le_rfl hc).1
    linarith
  -- the derivative of `i` has the sign of `G`
  have hdi : ∀ t, 0 ≤ t → HasDerivAt i (G t / φ'' (i t)) t := fun t ht => P.hi t ht
  have hdk : ∀ t, 0 ≤ t → HasDerivAt k (H t) t := fun t ht => P.hk t ht
  -- at a steady-state moment both cones apply, so `H = G = 0` afterwards
  have hafter : ∀ T, 0 ≤ T → k T = ks → i T = δ * ks → ∀ t, T ≤ t → H t = 0 ∧ G t = 0 := by
    intro T hT hkT hiT t ht
    have hH0 : H T = 0 := by simp [H, hkT, hiT]
    have hG0 : G T = 0 := by simp [G, hkT, hiT, hss]
    have h1 := P.cone hT 1 (by rw [one_mul]; exact hH0.ge) (by rw [one_mul]; exact hG0.ge) t ht
    have h2 := P.cone hT (-1) (by rw [neg_one_mul, neg_nonneg]; exact hH0.le)
      (by rw [neg_one_mul, neg_nonneg]; exact hG0.le) t ht
    simp only [one_mul, neg_one_mul, neg_nonneg] at h1 h2
    exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩
  -- monotonicity on an interval from the sign of the derivative
  have hmonoIcc : ∀ a b, 0 ≤ a → (∀ t ∈ Icc a b, 0 ≤ H t) → MonotoneOn k (Icc a b) := by
    intro a b ha hpos
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hdk t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hdk t (ha.trans (interior_subset ht).1)).hasDerivWithinAt)
      (fun t ht => hpos t (interior_subset ht))
  have hantiI : ∀ a b, 0 ≤ a → (∀ t ∈ Icc a b, G t ≤ 0) → AntitoneOn i (Icc a b) := by
    intro a b ha hneg
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hdi t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hdi t (ha.trans (interior_subset ht).1)).hasDerivWithinAt)
      (fun t ht => div_nonpos_of_nonpos_of_nonneg (hneg t (interior_subset ht))
        (P.hφ'' _).le)
  rcases lt_trichotomy (H 0) 0 with hH0 | hH0 | hH0
  · -- `k̇(0) < 0` is impossible
    exfalso
    set Z := Ici (0 : ℝ) ∩ H ⁻¹' Ici 0
    have hZc : IsClosed Z := ContinuousOn.preimage_isClosed_of_isClosed
      (fun t ht => (hHc t ht).continuousWithinAt) isClosed_Ici isClosed_Ici
    by_cases hZ : Z.Nonempty
    · set T := sInf Z
      have hTZ : T ∈ Z := hZc.csInf_mem hZ ⟨0, fun t ht => ht.1⟩
      have hbefore : ∀ t, 0 ≤ t → t < T → H t < 0 := by
        intro t ht htT
        by_contra hc
        have hmem : t ∈ Z := ⟨ht, not_lt.1 hc⟩
        have hbdd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
        exact absurd (csInf_le hbdd hmem) (not_le.2 htT)
      have hT0 : 0 < T := by
        rcases (show (0 : ℝ) ≤ T from hTZ.1).lt_or_eq with h | h
        · exact h
        · have := hTZ.2
          rw [← h] at this
          exact absurd (this : 0 ≤ H 0) (not_le.2 hH0)
      have hHT : H T ≤ 0 := by
        refine le_of_tendsto ((hHc T hTZ.1).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))) ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
        exact (hbefore t ht.1.le ht.2).le
      have hHT0 : H T = 0 := le_antisymm hHT hTZ.2
      have hkT := (hss' T hTZ.1 ((le_total 0 (G T)).elim (fun h => Or.inl ⟨hHT0.ge, h⟩)
        (fun h => Or.inr ⟨hHT0.le, h⟩))).1
      have hanti : AntitoneOn k (Icc 0 T) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
          (fun t ht => (hdk t ht.1).continuousAt.continuousWithinAt)
          (fun t ht => (hdk t (interior_subset ht).1).hasDerivWithinAt) (fun t ht => ?_)
        rw [interior_Icc] at ht
        exact (hbefore t ht.1.le ht.2).le
      have := hanti ⟨le_rfl, hT0.le⟩ ⟨hT0.le, le_rfl⟩ hT0.le
      linarith
    · have hneg : ∀ t, 0 ≤ t → H t < 0 := fun t ht => not_le.1 fun h => hZ ⟨t, ht, h⟩
      have hanti : AntitoneOn k (Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (fun t ht => (hdk t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdk t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => (hneg t (interior_subset ht)).le)
      have : ks ≤ k 0 := le_of_tendsto hklim (eventually_atTop.2 ⟨0, fun s hs =>
        hanti self_mem_Ici hs hs⟩)
      linarith
  · exact absurd (le_total 0 (G 0) |>.elim (fun h => Or.inl ⟨hH0.ge, h⟩)
      (fun h => Or.inr ⟨hH0.le, h⟩)) hnot0
  · have hG0 : G 0 < 0 := not_le.1 fun h => hnot0 (Or.inl ⟨hH0.le, h⟩)
    -- it suffices to prove the monotonicity and `i(0) > i*`
    suffices hsuff : δ * ks < i 0 ∧ AntitoneOn i (Ici 0) ∧ MonotoneOn k (Ici 0) by
      refine ⟨hsuff.1, hsuff.2.1, hsuff.2.2, fun t ht => ⟨?_, ?_⟩⟩
      · exact le_of_tendsto hilim (eventually_atTop.2 ⟨t, fun s hs =>
          hsuff.2.1 (show (0 : ℝ) ≤ t from ht) (show (0 : ℝ) ≤ s from ht.trans hs) hs⟩)
      · exact ge_of_tendsto hklim (eventually_atTop.2 ⟨t, fun s hs =>
          hsuff.2.2 (show (0 : ℝ) ≤ t from ht) (show (0 : ℝ) ≤ s from ht.trans hs) hs⟩)
    have hstrictI : ∀ a b, 0 ≤ a → (∀ t ∈ Ioo a b, G t < 0) → StrictAntiOn i (Icc a b) := by
      intro a b ha hneg
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
        (fun t ht => (hdi t (ha.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hdi t (ha.trans (interior_subset ht).1)).hasDerivWithinAt) (fun t ht => ?_)
      rw [interior_Icc] at ht
      exact div_neg_of_neg_of_pos (hneg t ht) (P.hφ'' _)
    set Z := Ici (0 : ℝ) ∩ ((H ⁻¹' Iic 0) ∪ (G ⁻¹' Ici 0))
    have hZc : IsClosed Z := by
      change IsClosed (Ici (0 : ℝ) ∩ ((H ⁻¹' Iic 0) ∪ (G ⁻¹' Ici 0)))
      rw [inter_union_distrib_left]
      exact (ContinuousOn.preimage_isClosed_of_isClosed
        (fun t ht => (hHc t ht).continuousWithinAt) isClosed_Ici isClosed_Iic).union
        (ContinuousOn.preimage_isClosed_of_isClosed
        (fun t ht => (hGc t ht).continuousWithinAt) isClosed_Ici isClosed_Ici)
    by_cases hZ : Z.Nonempty
    · set T := sInf Z
      have hbdd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
      have hTZ : T ∈ Z := hZc.csInf_mem hZ hbdd
      have hT0' : (0 : ℝ) ≤ T := hTZ.1
      have hbefore : ∀ t, 0 ≤ t → t < T → 0 < H t ∧ G t < 0 := by
        intro t ht htT
        by_contra hc
        have hmem : t ∈ Z := ⟨ht, by
          rcases not_and_or.1 hc with h | h
          · exact Or.inl (not_lt.1 h)
          · exact Or.inr (not_lt.1 h)⟩
        exact absurd (csInf_le hbdd hmem) (not_le.2 htT)
      have hT0 : 0 < T := by
        rcases hT0'.lt_or_eq with h | h
        · exact h
        · have := hTZ.2
          rw [← h] at this
          rcases this with h1 | h1
          · exact absurd (h1 : H 0 ≤ 0) (not_le.2 hH0)
          · exact absurd (h1 : 0 ≤ G 0) (not_le.2 hG0)
      have hHT : 0 ≤ H T := by
        refine ge_of_tendsto ((hHc T hT0').tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))) ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
        exact (hbefore t ht.1.le ht.2).1.le
      have hGT : G T ≤ 0 := by
        refine le_of_tendsto ((hGc T hT0').tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))) ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
        exact (hbefore t ht.1.le ht.2).2.le
      have hTss : k T = ks ∧ i T = δ * ks := by
        refine hss' T hT0' ?_
        rcases hTZ.2 with h | h
        · exact Or.inr ⟨h, hGT⟩
        · exact Or.inl ⟨hHT, h⟩
      have haft := hafter T hT0' hTss.1 hTss.2
      have hiconst : ∀ t, T ≤ t → i t = δ * ks := by
        intro t ht
        have h1 := hantiI T t hT0' (fun s hs => (haft s hs.1).2.le) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        have h2 : MonotoneOn i (Icc T t) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T t)
            (fun s hs => (hdi s (hT0'.trans hs.1)).continuousAt.continuousWithinAt)
            (fun s hs => (hdi s (hT0'.trans (interior_subset hs).1)).hasDerivWithinAt)
            (fun s hs => by rw [(haft s (interior_subset hs).1).2, zero_div])
        have h3 := h2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        rw [← hTss.2]
        exact le_antisymm h1 h3
      have hkconst : ∀ t, T ≤ t → k t = ks := by
        intro t ht
        have h1 := hmonoIcc T t hT0' (fun s hs => (haft s hs.1).1.ge) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        have h2 : AntitoneOn k (Icc T t) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T t)
            (fun s hs => (hdk s (hT0'.trans hs.1)).continuousAt.continuousWithinAt)
            (fun s hs => (hdk s (hT0'.trans (interior_subset hs).1)).hasDerivWithinAt)
            (fun s hs => (haft s (interior_subset hs).1).1.le)
        have h3 := h2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        rw [← hTss.1]
        exact le_antisymm h3 h1
      have hGle : ∀ t ∈ Icc 0 T, G t ≤ 0 := by
        intro t ht
        rcases ht.2.lt_or_eq with h | h
        · exact (hbefore t ht.1 h).2.le
        · rw [h]; exact hGT
      have hHge : ∀ t ∈ Icc 0 T, 0 ≤ H t := by
        intro t ht
        rcases ht.2.lt_or_eq with h | h
        · exact (hbefore t ht.1 h).1.le
        · rw [h]; exact hHT
      have hA0 := hantiI 0 T le_rfl hGle
      have hM0 := hmonoIcc 0 T le_rfl hHge
      refine ⟨?_, ?_, ?_⟩
      · have := hstrictI 0 T le_rfl (fun t ht => (hbefore t ht.1.le ht.2).2)
          ⟨le_rfl, hT0'⟩ ⟨hT0', le_rfl⟩ hT0
        rw [hTss.2] at this
        exact this
      · intro s (hs : (0 : ℝ) ≤ s) t (ht : (0 : ℝ) ≤ t) hst
        rcases le_or_gt t T with htT | htT
        · exact hA0 ⟨hs, hst.trans htT⟩ ⟨ht, htT⟩ hst
        · rw [hiconst t htT.le]
          rcases le_or_gt T s with hsT | hsT
          · rw [hiconst s hsT]
          · rw [← hTss.2]
            exact hA0 ⟨hs, hsT.le⟩ ⟨hT0', le_rfl⟩ hsT.le
      · intro s (hs : (0 : ℝ) ≤ s) t (ht : (0 : ℝ) ≤ t) hst
        rcases le_or_gt t T with htT | htT
        · exact hM0 ⟨hs, hst.trans htT⟩ ⟨ht, htT⟩ hst
        · rw [hkconst t htT.le]
          rcases le_or_gt T s with hsT | hsT
          · rw [hkconst s hsT]
          · rw [← hTss.1]
            exact hM0 ⟨hs, hsT.le⟩ ⟨hT0', le_rfl⟩ hsT.le
    · have hall : ∀ t, 0 ≤ t → 0 < H t ∧ G t < 0 := by
        intro t ht
        by_contra hc
        refine hZ ⟨t, ht, ?_⟩
        rcases not_and_or.1 hc with h | h
        · exact Or.inl (not_lt.1 h)
        · exact Or.inr (not_lt.1 h)
      have hSA : StrictAntiOn i (Ici 0) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
          (fun t ht => (hdi t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdi t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
        exact div_neg_of_neg_of_pos (hall t (interior_subset ht)).2 (P.hφ'' _)
      have hM : MonotoneOn k (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun t ht => (hdk t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdk t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => (hall t (interior_subset ht)).1.le)
      refine ⟨?_, hSA.antitoneOn, hM⟩
      have h1 : i 1 < i 0 := hSA (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 1 from zero_le_one)
        zero_lt_one
      have h2 : δ * ks ≤ i 1 := le_of_tendsto hilim (eventually_atTop.2 ⟨1, fun s hs =>
        hSA.antitoneOn (show (0 : ℝ) ≤ 1 from zero_le_one) (show (0 : ℝ) ≤ s by linarith) hs⟩)
      linarith

end QTheoryPathLemmas


section QTheoryModel

/-- The current-value Hamiltonian of the firm's problem in §7.8,
`Ĥ(k, i, q) = f(k) - i - φ(i) + q (i - δk)`. -/
def qTheoryHamiltonian (f φ : ℝ → ℝ) (δ k i q : ℝ) : ℝ := f k - i - φ i + q * (i - δ * k)

/-- Acemoglu, §7.8, MS p. 293: `Ĥ_i = -1 - φ'(i) + q`. -/
theorem qTheory_hamiltonian_hasDerivAt_i (f φ : ℝ → ℝ) {φ'i δ k i q : ℝ}
    (hφ : HasDerivAt φ φ'i i) :
    HasDerivAt (fun i => qTheoryHamiltonian f φ δ k i q) (-1 - φ'i + q) i := by
  have := ((((hasDerivAt_const i (f k)).sub (hasDerivAt_id i)).sub hφ).add
    (((hasDerivAt_id i).sub_const (δ * k)).const_mul q))
  refine this.congr_deriv ?_
  simp

/-- Acemoglu, §7.8, MS p. 293: `Ĥ_k = f'(k) - δ q`. -/
theorem qTheory_hamiltonian_hasDerivAt_k (f φ : ℝ → ℝ) {f'k δ k i q : ℝ}
    (hf : HasDerivAt f f'k k) :
    HasDerivAt (fun k => qTheoryHamiltonian f φ δ k i q) (f'k - δ * q) k := by
  have := ((hf.sub_const i).sub_const (φ i)).add
    ((((hasDerivAt_id k).const_mul δ).const_sub i).const_mul q)
  refine this.congr_deriv ?_
  simp
  ring

/-- Acemoglu, (7.62), MS p. 293: the first-order condition `Ĥ_i = 0` is `q = 1 + φ'(i)`. -/
theorem equation_7_62 {φ'i q : ℝ} : -1 - φ'i + q = 0 ↔ q = 1 + φ'i := by
  constructor <;> intro h <;> linarith

/-- Acemoglu, (7.63), MS p. 293: differentiating `q(t) = 1 + φ'(i(t))` gives
`q̇ = φ''(i) i̇`. -/
theorem equation_7_63 {φ' q i : ℝ → ℝ} {φ''i di t : ℝ} (hq : ∀ s, q s = 1 + φ' (i s))
    (hφ' : HasDerivAt φ' φ''i (i t)) (hi : HasDerivAt i di t) : HasDerivAt q (φ''i * di) t := by
  have hfun : q = fun s => 1 + φ' (i s) := funext hq
  rw [hfun]
  exact ((hφ'.comp t hi).const_add 1).congr_deriv (by ring)

/-- Acemoglu, (7.64), MS p. 293: with (7.62), (7.63) and the costate condition
`Ĥ_k = f'(k) - δq = rq - q̇`, investment obeys
`i̇ = [(r + δ)(1 + φ'(i)) - f'(k)] / φ''(i)`. -/
theorem equation_7_64 {φ' q i k f' : ℝ → ℝ} {φ''i di qd r δ t : ℝ}
    (hq : ∀ s, q s = 1 + φ' (i s)) (hφ' : HasDerivAt φ' φ''i (i t)) (hφ'' : φ''i ≠ 0)
    (hi : HasDerivAt i di t) (hqd : HasDerivAt q qd t)
    (hcostate : f' (k t) - δ * q t = r * q t - qd) :
    di = ((r + δ) * (1 + φ' (i t)) - f' (k t)) / φ''i := by
  have h1 := hqd.unique (equation_7_63 hq hφ' hi)
  rw [eq_div_iff hφ'', ← hq t]
  linarith

/-- The firm's primitives in §7.8 as used for the steady state: the marginal product `f'` is
continuous, strictly decreasing and satisfies the Inada conditions on `(0, ∞)` (Assumptions 1–2),
the marginal adjustment cost `φ'` is continuous and strictly increasing (strict convexity of `φ`)
with `φ'(0) = 0`, and `r, δ > 0`. -/
structure QTheoryModel where
  r : ℝ
  δ : ℝ
  f' : ℝ → ℝ
  φ' : ℝ → ℝ
  hr : 0 < r
  hδ : 0 < δ
  f'_cont : ContinuousOn f' (Ioi 0)
  f'_anti : StrictAntiOn f' (Ioi 0)
  inada0 : Tendsto f' (𝓝[>] 0) atTop
  inadaTop : Tendsto f' atTop (𝓝 0)
  φ'_cont : Continuous φ'
  φ'_mono : StrictMono φ'
  φ'_zero : φ' 0 = 0

/-- A concrete model: `f'(k) = 1/k` (`f = log`), `φ'(i) = i` (`φ(i) = i²/2`), `r = δ = 1`. -/
noncomputable def qTheoryExample : QTheoryModel where
  r := 1
  δ := 1
  f' := fun k => k⁻¹
  φ' := id
  hr := one_pos
  hδ := one_pos
  f'_cont := continuousOn_inv₀.mono fun _ hx => ne_of_gt hx
  f'_anti := fun _ ha _ _ hab => inv_strictAnti₀ ha hab
  inada0 := tendsto_inv_nhdsGT_zero
  inadaTop := tendsto_inv_atTop_zero
  φ'_cont := continuous_id
  φ'_mono := strictMono_id
  φ'_zero := rfl

/-- Acemoglu, §7.8, MS pp. 293–294: there is exactly one steady-state capital stock `k* > 0`,
characterised by `f'(k*) = (r + δ)(1 + φ'(δk*))`. -/
theorem qTheory_steady_state (Q : QTheoryModel) :
    ∃! ks : ℝ, 0 < ks ∧ Q.f' ks = (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * ks)) := by
  set D := fun k => Q.f' k - (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * k)) with hD
  have hrd : 0 < Q.r + Q.δ := add_pos Q.hr Q.hδ
  have hDanti : StrictAntiOn D (Ioi 0) := by
    intro a ha b hb hab
    have h1 := Q.f'_anti ha hb hab
    have h2 := Q.φ'_mono (mul_lt_mul_of_pos_left hab Q.hδ)
    simp only [D]
    nlinarith
  have hDcont : ContinuousOn D (Ioi 0) := Q.f'_cont.sub (continuousOn_const.mul
    (continuousOn_const.add ((Q.φ'_cont.comp (continuous_const.mul continuous_id)).continuousOn)))
  -- `D > 0` near `0`
  have hnear0 : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < D k := by
    have hφlim : Tendsto (fun k => (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * k))) (𝓝[>] (0 : ℝ))
        (𝓝 ((Q.r + Q.δ) * (1 + Q.φ' (Q.δ * 0)))) :=
      ((continuous_const.mul (continuous_const.add (Q.φ'_cont.comp
        (continuous_const.mul continuous_id)))).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [(Q.inada0.atTop_add hφlim.neg).eventually_gt_atTop 0] with k hk
    simpa [D, sub_eq_add_neg] using hk
  -- `D < 0` for large `k`
  have hfar : ∀ᶠ k in atTop, 0 < k ∧ D k < 0 := by
    filter_upwards [Q.inadaTop.eventually (gt_mem_nhds hrd), eventually_gt_atTop 0] with k hk hk0
    refine ⟨hk0, ?_⟩
    have hφ : 0 ≤ Q.φ' (Q.δ * k) := by
      rw [← Q.φ'_zero]
      exact Q.φ'_mono.monotone (mul_nonneg Q.hδ.le hk0.le)
    simp only [D]
    nlinarith
  obtain ⟨a, haD, ha⟩ := (hnear0.and self_mem_nhdsWithin).exists
  have ha : (0 : ℝ) < a := ha
  obtain ⟨b, hb, hbD⟩ := hfar.exists
  have hab : a ≤ b := by
    by_contra h
    have := hDanti hb ha (not_le.1 h)
    linarith
  obtain ⟨ks, hks, hDks⟩ := intermediate_value_Icc' hab
    (hDcont.mono fun x hx => lt_of_lt_of_le ha hx.1) ⟨hbD.le, haD.le⟩
  have hks0 : 0 < ks := lt_of_lt_of_le ha hks.1
  refine ⟨ks, ⟨hks0, by simp only [D] at hDks; linarith⟩, fun y ⟨hy0, hy⟩ => ?_⟩
  have hDy : D y = 0 := by simp only [D]; linarith
  exact hDanti.injOn hy0 hks0 (hDy.trans hDks.symm)

/-- Acemoglu, §7.8, MS p. 297: at the steady state Tobin's `q* = 1 + φ'(δk*)` equals
`f'(k*)/(r + δ)`, and `q* > 1`. -/
theorem qTheory_tobin_q (Q : QTheoryModel) {ks : ℝ} (hks : 0 < ks)
    (hss : Q.f' ks = (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * ks))) :
    1 + Q.φ' (Q.δ * ks) = Q.f' ks / (Q.r + Q.δ) ∧ 1 < 1 + Q.φ' (Q.δ * ks) := by
  have hrd : 0 < Q.r + Q.δ := add_pos Q.hr Q.hδ
  refine ⟨by rw [hss, mul_div_cancel_left₀ _ hrd.ne'], ?_⟩
  have := Q.φ'_mono (mul_pos Q.hδ hks)
  rw [Q.φ'_zero] at this
  linarith

/-- Acemoglu, §7.8, MS p. 293: the steady state `(k*, i* = δk*)` is the only rest point of
(7.61), (7.64) with `k > 0` (`k̇ = 0` and `i̇ = 0`). -/
theorem qTheory_rest_point (Q : QTheoryModel) {ks : ℝ} (hks : 0 < ks)
    (hss : Q.f' ks = (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * ks))) {k i : ℝ} (hk : 0 < k) :
    (i - Q.δ * k = 0 ∧ (Q.r + Q.δ) * (1 + Q.φ' i) - Q.f' k = 0) ↔ (k = ks ∧ i = Q.δ * ks) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i = Q.δ * k := by linarith
    rw [hi] at h2
    have hk' : k = ks := (qTheory_steady_state Q).unique ⟨hk, by linarith⟩ ⟨hks, hss⟩
    exact ⟨hk', by rw [hi, hk']⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by rw [hss]; ring⟩

/-- Acemoglu, Exercise 7.24(2), MS p. 306: the `i̇ = 0` locus `(r + δ)(1 + φ'(i)) = f'(k)` is
downward sloping. In fact it is strictly decreasing everywhere (not only near the steady state;
the text's remark that it "can be nonmonotonic" does not apply to adjustment costs `φ(i)`). -/
theorem exercise_7_24_2 (Q : QTheoryModel) {k1 k2 i1 i2 : ℝ} (hk1 : 0 < k1) (hk12 : k1 < k2)
    (h1 : (Q.r + Q.δ) * (1 + Q.φ' i1) = Q.f' k1) (h2 : (Q.r + Q.δ) * (1 + Q.φ' i2) = Q.f' k2) :
    i2 < i1 := by
  have hrd : 0 < Q.r + Q.δ := add_pos Q.hr Q.hδ
  have hf := Q.f'_anti hk1 (hk1.trans hk12) hk12
  rw [← Q.φ'_mono.lt_iff_lt]
  nlinarith

/-- Acemoglu, Exercise 7.24(2), MS p. 306, slope: if the `i̇ = 0` locus is the graph of a
function `ψ` differentiable at `k*`, then `ψ'(k*) = f''(k*)/((r + δ) φ''(i*)) < 0`. -/
theorem exercise_7_24_2_slope {r δ ks f''ks φ''is ψ' : ℝ} {f' φ' ψ : ℝ → ℝ}
    (hrd : 0 < r + δ) (hf'' : f''ks < 0) (hφ'' : 0 < φ''is)
    (hf' : HasDerivAt f' f''ks ks) (hφ' : HasDerivAt φ' φ''is (ψ ks)) (hψ : HasDerivAt ψ ψ' ks)
    (hlocus : ∀ᶠ k in 𝓝 ks, (r + δ) * (1 + φ' (ψ k)) = f' k) :
    ψ' = f''ks / ((r + δ) * φ''is) ∧ ψ' < 0 := by
  have h1 : HasDerivAt (fun k => (r + δ) * (1 + φ' (ψ k))) ((r + δ) * (φ''is * ψ')) ks :=
    ((hφ'.comp ks hψ).const_add 1).const_mul (r + δ)
  have h2 : HasDerivAt (fun k => (r + δ) * (1 + φ' (ψ k))) f''ks ks :=
    hf'.congr_of_eventuallyEq hlocus
  have heq := h1.unique h2
  have hpos : 0 < (r + δ) * φ''is := mul_pos hrd hφ''
  refine ⟨by rw [eq_div_iff hpos.ne', ← heq]; ring, ?_⟩
  have : ψ' * ((r + δ) * φ''is) = f''ks := by rw [← heq]; ring
  nlinarith


/-- Acemoglu, Exercise 7.24(3), MS p. 306, linearisation: at the steady state the partial
derivatives of the right-hand side of (7.64) are `∂/∂k = -f''(k*)/φ''(i*)` and
`∂/∂i = r + δ` (the numerator vanishes there); those of (7.61) are `-δ` and `1`. -/
theorem exercise_7_24_3_jacobian {r δ ks f''ks φ''is φ3 : ℝ} {f' φ' φ'' : ℝ → ℝ}
    (hss : f' ks = (r + δ) * (1 + φ' (δ * ks))) (hf' : HasDerivAt f' f''ks ks)
    (hφ' : HasDerivAt φ' φ''is (δ * ks)) (hφ''v : φ'' (δ * ks) = φ''is)
    (hφ''d : HasDerivAt φ'' φ3 (δ * ks)) (hφ''pos : 0 < φ''is) :
    HasDerivAt (fun k => ((r + δ) * (1 + φ' (δ * ks)) - f' k) / φ'' (δ * ks))
      (-f''ks / φ''is) ks ∧
    HasDerivAt (fun i => ((r + δ) * (1 + φ' i) - f' ks) / φ'' i) (r + δ) (δ * ks) ∧
    HasDerivAt (fun k => δ * ks - δ * k) (-δ) ks ∧
    HasDerivAt (fun i => i - δ * ks) 1 (δ * ks) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hf'.const_sub ((r + δ) * (1 + φ' (δ * ks)))).div_const (φ'' (δ * ks))
    rw [hφ''v] at this ⊢
    simpa [neg_div] using this
  · have hN := ((hφ'.const_add 1).const_mul (r + δ)).sub_const (f' ks)
    have := hN.div hφ''d (by rw [hφ''v]; exact hφ''pos.ne')
    refine this.congr_deriv ?_
    rw [hφ''v, ← hss, sub_self, zero_mul, sub_zero]
    field_simp
  · simpa using ((hasDerivAt_id ks).const_mul δ).const_sub (δ * ks)
  · simpa using (hasDerivAt_id (δ * ks)).sub_const (δ * ks)

/-- Acemoglu, Exercise 7.24(3), MS p. 306: the linearisation of (7.61), (7.64) at the steady
state, `J = [[-δ, 1], [a, r + δ]]` with `a = -f''(k*)/φ''(i*) > 0`, has negative determinant,
hence one negative and one positive eigenvalue (`stableEigenCount J = 1`, hyperbolic). The
stable eigenvalue satisfies `l₁ < -δ`, so the stable arm (spanned by `(1, l₁ + δ)`) is downward
sloping, and it is the whole stable subspace of `J`. -/
theorem exercise_7_24_3 {r δ a : ℝ} (hδ : 0 < δ) (hrd : 0 < r + δ) (ha : 0 < a) :
    (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 ∧
      stableEigenCount (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      DifferentialEquations.IsHyperbolic (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ l1 l2 : ℝ, l1 < -δ ∧ 0 < l2 ∧
        (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, l1 + δ] = l1 • ![1, l1 + δ] ∧
        (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, l2 + δ] = l2 • ![1, l2 + δ] ∧
        saddleStableSpace (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) =
          Submodule.span ℝ {![1, l1 + δ]} := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![-δ, 1; a, r + δ]
  have hdet : J.det < 0 := by
    rw [Matrix.det_fin_two]
    simp [J]
    nlinarith
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := saddle2_eigen J hdet
  rw [Matrix.trace_fin_two] at hsum
  rw [Matrix.det_fin_two] at hprod
  have hJ00 : J 0 0 = -δ := rfl
  have hJ01 : J 0 1 = 1 := rfl
  have hJ10 : J 1 0 = a := rfl
  have hJ11 : J 1 1 = r + δ := rfl
  rw [hJ00, hJ11] at hsum
  rw [hJ00, hJ01, hJ10, hJ11] at hprod
  have hev : ∀ l, l * l - r * l + (-(δ * (r + δ)) - a) = 0 →
      J *ᵥ ![1, l + δ] = l • ![1, l + δ] := by
    intro l hl
    funext i
    fin_cases i
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  have hr1 : l1 * l1 - r * l1 + (-(δ * (r + δ)) - a) = 0 := by nlinarith
  have hr2 : l2 * l2 - r * l2 + (-(δ * (r + δ)) - a) = 0 := by nlinarith
  have hl1 : l1 < -δ := by
    have : (l1 + δ) * (l2 + δ) = -a := by nlinarith
    by_contra h
    have : 0 ≤ (l1 + δ) * (l2 + δ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hv1 := hev l1 hr1
  have hv0 : (![1, l1 + δ] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  refine ⟨hdet, saddle2_stableEigenCount J hdet, saddle2_hyperbolic J hdet, l1, l2, hl1, h2, hv1,
    hev l2 hr2, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact saddle_eigenvector_mem J h1 hv1
  · rw [finrank_span_singleton hv0, saddle_finrank_real, saddle_finrank_complex,
      saddle2_stableEigenCount J hdet]

/-- Acemoglu, Exercise 7.24(3), MS p. 306, consequence: for the linearised system
`ẏ = J y` (`y = (k - k*, i - i*)`) a solution converges to the steady state if and only if it
starts on the stable arm `y₁ = s y₀` with slope `s = l₁ + δ < 0`. So for each `k(0)` exactly one
`i(0)` is consistent with convergence, and `k(0) < k*` forces `i(0) > i*`. -/
theorem exercise_7_24_3_saddle {r δ a : ℝ} (hδ : 0 < δ) (hrd : 0 < r + δ) (ha : 0 < a) :
    ∃ s : ℝ, s < 0 ∧ ∀ y : ℝ → Fin 2 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt y ((!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y t) t) →
      (Tendsto y atTop (𝓝 0) ↔ y 0 1 = s * y 0 0) := by
  obtain ⟨-, -, hhyp, l1, -, hl1, -, -, -, hspan⟩ := exercise_7_24_3 hδ hrd ha
  refine ⟨l1 + δ, by linarith, fun y hy => ?_⟩
  have h := theorem_7_18_hyperbolic _ hhyp (b := 0) (xs := 0) (by simp)
    (y := y) (fun t ht => by simpa using hy t ht)
  rw [h, sub_zero, hspan, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc]
    simp
    ring
  · intro h1
    refine ⟨y 0 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp [h1]
      ring

/-- Acemoglu, §7.8, MS p. 296, the transversality argument above the stable arm (corrected
form): if `q ≥ 1`, `q̇ = (r + δ) q - F` with `F(t) = f'(k(t)) → 0` (capital grows without
bound), `δ > 0` and capital is nondecreasing and positive, then `e^{-rt} q(t) k(t) → ∞`, so the
transversality condition `lim e^{-rt} q k = 0` fails. (The printed chain asserts
`lim e^{-rt} q k ≥ lim e^{δt}`; the proof here uses growth rate `r + δ/2` eventually.) -/
theorem qTheory_tvc_violation {r δ : ℝ} (hδ : 0 < δ) {q k F : ℝ → ℝ}
    (hq : ∀ t, 0 ≤ t → HasDerivAt q ((r + δ) * q t - F t) t) (hq1 : ∀ t, 0 ≤ t → 1 ≤ q t)
    (hk : MonotoneOn k (Ici 0)) (hk0 : 0 < k 0) (hF : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-r * t) * q t * k t) atTop atTop := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hδ)))
  set T := max T0 0
  have hT : 0 ≤ T := le_max_right _ _
  set c := r + δ / 2
  -- `q e^{-ct}` is nondecreasing on `[T, ∞)`
  have hmono : MonotoneOn (fun t => q t * Real.exp (-c * t)) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (f' := fun t => ((r + δ) * q t - F t - c * q t) * Real.exp (-c * t))
      (fun t ht => ((hq t (hT.trans ht)).continuousAt.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)
          |>.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have h1 := (hq t (hT.trans ht.out.le)).mul ((hasDerivAt_id t).const_mul (-c)).exp
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only [id]
      ring
    · rw [interior_Ici] at ht
      have ht' : T0 ≤ t := (le_max_left _ _).trans ht.out.le
      have hFt := hT0 t ht'
      have hqt := hq1 t (hT.trans ht.out.le)
      refine mul_nonneg ?_ (Real.exp_pos _).le
      simp only [c]
      nlinarith
  have hbound : ∀ t, T ≤ t → q T * Real.exp (-c * T) * k 0 * Real.exp (δ / 2 * t) ≤
      Real.exp (-r * t) * q t * k t := by
    intro t ht
    have h1 := hmono (self_mem_Ici) ht ht
    have h2 : k 0 ≤ k t := hk self_mem_Ici (show (0 : ℝ) ≤ t from hT.trans ht) (hT.trans ht)
    have hqt : 0 ≤ q t := by linarith [hq1 t (hT.trans ht)]
    have e : Real.exp (-r * t) = Real.exp (-c * t) * Real.exp (δ / 2 * t) := by
      rw [← Real.exp_add]; congr 1; simp only [c]; ring
    rw [e]
    have hE := Real.exp_pos (δ / 2 * t)
    have hE2 := Real.exp_pos (-c * t)
    calc q T * Real.exp (-c * T) * k 0 * Real.exp (δ / 2 * t)
        ≤ q t * Real.exp (-c * t) * k 0 * Real.exp (δ / 2 * t) := by
          have := mul_le_mul_of_nonneg_right h1 hk0.le
          exact mul_le_mul_of_nonneg_right this hE.le
      _ ≤ q t * Real.exp (-c * t) * k t * Real.exp (δ / 2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hqt hE2.le)
      _ = Real.exp (-c * t) * Real.exp (δ / 2 * t) * q t * k t := by ring
  have hC : 0 < q T * Real.exp (-c * T) * k 0 :=
    mul_pos (mul_pos (by linarith [hq1 T hT]) (Real.exp_pos _)) hk0
  have hlim : Tendsto (fun t => q T * Real.exp (-c * T) * k 0 * Real.exp (δ / 2 * t)) atTop
      atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hδ))).const_mul_atTop hC
  exact tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨T, hbound⟩) hlim

/-- Non-vacuity of `qTheory_tvc_violation`: `q = e^{(r+δ)t}`, `k = 1`, `F = 0`. -/
theorem qTheory_tvc_violation_instance {r δ : ℝ} (hrd : 0 ≤ r + δ) :
    (∀ t, 0 ≤ t → HasDerivAt (fun t => Real.exp ((r + δ) * t))
      ((r + δ) * Real.exp ((r + δ) * t) - (fun _ => (0 : ℝ)) t) t) ∧
    (∀ t, 0 ≤ t → 1 ≤ Real.exp ((r + δ) * t)) := by
  refine ⟨fun t _ => ?_, fun t ht => Real.one_le_exp (mul_nonneg hrd ht)⟩
  have := ((hasDerivAt_id t).const_mul (r + δ)).exp
  refine this.congr_deriv ?_
  simp only [id]
  ring

/-- Acemoglu, §7.8, MS p. 297, below the stable arm: no solution of the necessary conditions can
have investment `i = 0` on a time interval. There `q = 1 + φ'(0) = 1` is constant, so the costate
condition `q̇ = (r + δ) q - f'(k)` forces `f'(k(t)) = r + δ`, so `k` is constant, contradicting
`k̇ = -δk < 0`. -/
theorem qTheory_below_arm {r δ a b : ℝ} (hδ : 0 < δ) (hab : a < b) {q k f' : ℝ → ℝ}
    (hf' : StrictAntiOn f' (Ioi 0)) (hq : ∀ t ∈ Ioo a b, q t = 1)
    (hqd : ∀ t ∈ Ioo a b, HasDerivAt q ((r + δ) * q t - f' (k t)) t)
    (hk : ∀ t ∈ Ioo a b, HasDerivAt k (0 - δ * k t) t) (hkpos : ∀ t ∈ Ioo a b, 0 < k t) :
    False := by
  have hfk : ∀ t ∈ Ioo a b, f' (k t) = r + δ := by
    intro t ht
    have h0 : HasDerivAt q 0 t := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hq s hs)
    have := (hqd t ht).unique h0
    rw [hq t ht] at this
    linarith
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hconst : ∀ t ∈ Ioo a b, k t = k m := fun t ht =>
    hf'.injOn (hkpos t ht) (hkpos m hm) ((hfk t ht).trans (hfk m hm).symm)
  have h0 : HasDerivAt k 0 m := (hasDerivAt_const m (k m)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) fun s hs => hconst s hs)
  have := (hk m hm).unique h0
  have := mul_pos hδ (hkpos m hm)
  linarith

/-- Acemoglu, Exercise 7.24(1), MS p. 306: with `φ'' = 0` (so `φ' = 0` given `φ'(0) = 0`), the
first-order condition gives `q = 1`, and the costate condition then forces `f'(k(t)) = r + δ`,
i.e. `k(t) = k̂` (the modified golden rule `f'(k̂) = r + δ`) at every `t ≥ 0`: capital must sit at
its steady state from the start. Hence when `k(0) ≠ k̂` no (continuous) path satisfies the
necessary conditions; the "jump" of the text is not an admissible path (the exercise is
ill-posed within the model's class of paths, `exercise_7_24_1_no_path`). -/
theorem exercise_7_24_1 {r δ kg : ℝ} {q k i f' : ℝ → ℝ} (hkg : 0 < kg)
    (hfkg : f' kg = r + δ) (hf' : StrictAntiOn f' (Ioi 0))
    {φ' : ℝ → ℝ} (hφ'0 : ∀ x, φ' x = 0) (hq : ∀ t, 0 ≤ t → q t = 1 + φ' (i t))
    (hqd : ∀ t, 0 < t → HasDerivAt q ((r + δ) * q t - f' (k t)) t)
    (hkc : ContinuousWithinAt k (Ici 0) 0) (hkpos : ∀ t, 0 ≤ t → 0 < k t) :
    ∀ t, 0 ≤ t → k t = kg := by
  have hpos : ∀ t, 0 < t → k t = kg := by
    intro t ht
    have h0 : HasDerivAt q 0 t := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => by
        rw [hq s (le_of_lt hs), hφ'0, add_zero])
    have := (hqd t ht).unique h0
    rw [hq t ht.le, hφ'0, add_zero, mul_one] at this
    exact hf'.injOn (hkpos t ht.le) hkg (by linarith)
  intro t ht
  rcases ht.lt_or_eq with h | h
  · exact hpos t h
  · subst h
    have hlim : Tendsto k (𝓝[>] 0) (𝓝 (k 0)) := hkc.tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlim2 : Tendsto k (𝓝[>] 0) (𝓝 kg) := tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs => (hpos s hs).symm)
    exact tendsto_nhds_unique hlim hlim2

/-- Acemoglu, Exercise 7.24(1), MS p. 306: when `k(0) ≠ k̂` no path satisfies the necessary
conditions with `φ' = 0`. -/
theorem exercise_7_24_1_no_path {r δ kg : ℝ} {q k i f' : ℝ → ℝ} (hkg : 0 < kg)
    (hfkg : f' kg = r + δ) (hf' : StrictAntiOn f' (Ioi 0))
    {φ' : ℝ → ℝ} (hφ'0 : ∀ x, φ' x = 0) (hq : ∀ t, 0 ≤ t → q t = 1 + φ' (i t))
    (hqd : ∀ t, 0 < t → HasDerivAt q ((r + δ) * q t - f' (k t)) t)
    (hkc : ContinuousWithinAt k (Ici 0) 0) (hkpos : ∀ t, 0 ≤ t → 0 < k t) (hk0 : k 0 ≠ kg) :
    False :=
  hk0 (exercise_7_24_1 hkg hfkg hf' hφ'0 hq hqd hkc hkpos 0 le_rfl)


/-- Support inequality for a differentiable function with nondecreasing derivative (convexity):
`φ(x) + φ'(x)(y - x) ≤ φ(y)` (mean value theorem). -/
theorem qTheory_convex_support {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hmono : Monotone φ') (x y : ℝ) : φ x + φ' x * (y - x) ≤ φ y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hxy
      (fun z _ => (hφ z).continuousAt.continuousWithinAt) (fun z _ => hφ z)
    have h1 : φ' x ≤ φ' c := hmono hc.1.le
    rw [hcd, eq_div_iff (sub_ne_zero.2 hxy.ne')] at *
    have : φ' x * (y - x) ≤ (φ y - φ x) := by
      rw [← hcd]
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hxy.le)
    linarith
  · simp
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hxy
      (fun z _ => (hφ z).continuousAt.continuousWithinAt) (fun z _ => hφ z)
    have h1 : φ' c ≤ φ' x := hmono hc.2.le
    have hpos : 0 < x - y := sub_pos.2 hxy
    have e : φ x - φ y = φ' c * (x - y) := by rw [hcd]; field_simp
    nlinarith

/-- Acemoglu, Exercise 7.24(6), MS p. 306, with the irreversibility constraint read as `i ≥ 0`
(printed `i̇ ≥ 0`): maximising the Hamiltonian over `i ≥ 0`, investment is zero when `q ≤ 1`
and is the interior solution `φ'(i) = q - 1 > 0` when `q > 1`. -/
theorem exercise_7_24_6 (f : ℝ → ℝ) {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hmono : StrictMono φ') (h0 : φ' 0 = 0) (δ k q : ℝ) :
    (q ≤ 1 → ∀ i, 0 ≤ i → qTheoryHamiltonian f φ δ k i q ≤ qTheoryHamiltonian f φ δ k 0 q) ∧
    (∀ i0, φ' i0 = q - 1 → 1 < q →
      0 < i0 ∧ ∀ i, qTheoryHamiltonian f φ δ k i q ≤ qTheoryHamiltonian f φ δ k i0 q) := by
  refine ⟨fun hq i hi => ?_, fun i0 hi0 hq => ⟨?_, fun i => ?_⟩⟩
  · have := qTheory_convex_support hφ hmono.monotone 0 i
    rw [h0] at this
    simp only [qTheoryHamiltonian]
    nlinarith
  · rw [← hmono.lt_iff_lt, h0, hi0]
    linarith
  · have := qTheory_convex_support hφ hmono.monotone i0 i
    rw [hi0] at this
    simp only [qTheoryHamiltonian]
    nlinarith

/-- The current-value Hamiltonian with adjustment cost `φ(i/k)` (Exercise 7.24(5)). -/
noncomputable def qTheoryHamiltonianRatio (f φ : ℝ → ℝ) (δ k i q : ℝ) : ℝ :=
  f k - i - φ (i / k) + q * (i - δ * k)

/-- Acemoglu, Exercise 7.24(5), MS p. 306: with adjustment cost `φ(i/k)`,
`Ĥ_i = -1 - φ'(i/k)/k + q` and `Ĥ_k = f'(k) + φ'(i/k) i/k² - δq`. -/
theorem exercise_7_24_5_hamiltonian (f φ : ℝ → ℝ) {f'k φ'x δ k i q : ℝ} (hk : k ≠ 0)
    (hf : HasDerivAt f f'k k) (hφ : HasDerivAt φ φ'x (i / k)) :
    HasDerivAt (fun i => qTheoryHamiltonianRatio f φ δ k i q) (-1 - φ'x / k + q) i ∧
    HasDerivAt (fun k => qTheoryHamiltonianRatio f φ δ k i q)
      (f'k + φ'x * i / k ^ 2 - δ * q) k := by
  constructor
  · have h1 := hφ.comp i ((hasDerivAt_id i).div_const k)
    have := (((hasDerivAt_const i (f k)).sub (hasDerivAt_id i)).sub h1).add
      (((hasDerivAt_id i).sub_const (δ * k)).const_mul q)
    refine this.congr_deriv ?_
    ring
  · have hdiv : HasDerivAt (fun k => i / k) (-(i / k ^ 2)) k := by
      have := (hasDerivAt_inv hk).const_mul i
      simpa [div_eq_mul_inv] using this
    have h1 := hφ.comp k hdiv
    have := ((hf.sub_const i).sub h1).add
      ((((hasDerivAt_id k).const_mul δ).const_sub i).const_mul q)
    refine this.congr_deriv ?_
    ring

/-- Acemoglu, Exercise 7.24(5), MS p. 306: at a steady state of the `φ(i/k)` model
(`i = δk`, so `i/k = δ`, and `q̇ = 0`), the first-order condition `q = 1 + φ'(δ)/k` and the
costate condition `Ĥ_k = rq` give `f'(k*) = r + δ + r φ'(δ)/k*`: the marginal product exceeds
`r + δ` exactly when `φ'(δ) > 0`. -/
theorem exercise_7_24_5 {r δ k q f'k φ'δ : ℝ} (hk : 0 < k) (hfoc : -1 - φ'δ / k + q = 0)
    (hcostate : f'k + φ'δ * (δ * k) / k ^ 2 - δ * q = r * q) :
    f'k = r + δ + r * φ'δ / k := by
  have hq : q = 1 + φ'δ / k := by linarith
  rw [hq] at hcostate
  field_simp at hcostate ⊢
  linarith

/-- Acemoglu, §7.8, MS p. 292, as printed: `φ` "strictly increasing", strictly convex
(`φ'` strictly increasing) with `φ'(0) = 0` is inconsistent: such a `φ` decreases on `i < 0`. -/
theorem qTheory_phi_strictMono_printed_false :
    ¬ ∃ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) ∧ StrictMono φ' ∧ φ' 0 = 0 ∧ StrictMono φ := by
  rintro ⟨φ, φ', hφ, hmono, h0, hinc⟩
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' (show (-1 : ℝ) < 0 by norm_num)
    (fun z _ => (hφ z).continuousAt.continuousWithinAt) (fun z _ => hφ z)
  have h1 : φ' c < 0 := by rw [← h0]; exact hmono hc.2
  have h2 := hinc (show (-1 : ℝ) < 0 by norm_num)
  rw [hcd] at h1
  norm_num at h1
  linarith

end QTheoryModel

section QTheoryInstance

/-- Non-vacuity of `QTheoryPath` and of the hypotheses of `exercise_7_24_4`: with `r = δ = 1`,
`f'(k) = 6 - 2k`, `φ'(i) = i` the steady state is `k* = i* = 1`, and with
`λ = (1 - √17)/2 < 0` the stable-arm solution `k = 1 - e^{λt}/2`,
`i = 1 - ((λ + 1)/2) e^{λt}` starts at `k(0) = 1/2 < k*` and converges. -/
theorem exercise_7_24_4_instance :
    ∃ k i : ℝ → ℝ, QTheoryPath 1 1 (fun x => 6 - 2 * x) (fun _ => -2) id (fun _ => 1) k i ∧
      (fun x : ℝ => 6 - 2 * x) 1 = (1 + 1) * (1 + id (1 * 1)) ∧
      Tendsto k atTop (𝓝 1) ∧ Tendsto i atTop (𝓝 (1 * 1)) ∧ k 0 < 1 := by
  set l := (1 - Real.sqrt 17) / 2 with hl
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 17 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlneg : l < 0 := by simp only [l]; linarith
  have hlq : l * l = l + 4 := by simp only [l]; nlinarith
  set E := fun t : ℝ => Real.exp (l * t)
  have hE : ∀ t, HasDerivAt E (l * E t) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul l).exp
    refine this.congr_deriv ?_
    simp only [E, id]
    ring
  have hEle : ∀ t, 0 ≤ t → E t ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hlneg.le ht)
  have hElim : Tendsto E atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlneg)
  refine ⟨fun t => 1 - E t / 2, fun t => 1 - (l + 1) / 2 * E t, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, by norm_num, ?_, ?_, ?_⟩
  · intro x _
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 6
  · intro x _
    norm_num
  · exact continuousOn_const
  · intro x
    simpa using hasDerivAt_id x
  · intro x
    norm_num
  · exact continuous_const
  · norm_num
  · intro t ht
    have := hEle t ht
    have := Real.exp_pos (l * t)
    simp only [E] at *
    linarith
  · intro t _
    refine ((hE t).div_const 2).const_sub 1 |>.congr_deriv ?_
    ring
  · intro t _
    refine ((hE t).const_mul ((l + 1) / 2)).const_sub 1 |>.congr_deriv ?_
    simp only [id, div_one]
    linear_combination (-(E t) / 2) * hlq
  · simpa using (hElim.div_const 2).const_sub 1
  · simpa using (hElim.const_mul ((l + 1) / 2)).const_sub 1
  · simp only [E, mul_zero, Real.exp_zero]
    norm_num

end QTheoryInstance

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Necessity of the transversality condition under concavity (corrected Theorems 7.13, 7.14)

Acemoglu, *Introduction to Modern Economic Growth*, Theorems 7.13 and 7.14, (7.45), (7.56)–(7.58),
MS pp. 284–287. The printed strong transversality condition (7.56) `e^{−ρt}μ(t)x̂(t) → 0` is false
when the terminal constraint `lim x ≥ x₁` binds at `x₁ ≠ 0` (`theorem_7_14_printed_false`). This
module proves the corrected condition `e^{−ρt}μ(t)(x̂(t) − x₁) → 0` in general, by the scaling
argument of Kamihigashi (2001, *Econometrica* 69, "Necessity of transversality conditions for
infinite horizon problems"), without any maximum principle.

**The costate.** `λ(T)` is a supergradient of the value function `V(T, ·)` at `x̂(T)`
(`InfHorizonValueSupergradient`, a junk-free form: every admissible pair from `(T, z)` has payoff
at most `V(T, x̂(T)) + λ(T)(z − x̂(T))`). This is the book's own costate, (7.44) `λ = V_x`, used in
the proofs of Theorems 7.13–7.14; when `V(T, ·)` is concave and differentiable the derivative is
such a supergradient. For discounted problems the current-value costate `μ(t)` is a supergradient
of `V(0, ·)` at `x̂(t)` (`DiscountedValueSupergradient`), and then `e^{−ρt}μ(t)` is one of
`V(t, ·)` (`discountedValueSupergradient_shift`).

**The scaling hypothesis.** For some `ε ∈ (0, 1]` the path scaled towards the terminal bound,
`x̃ = x₁ + (1 − ε)(x̂ − x₁)`, is admissible with some control `ỹ`, and its payoff flow is at least
the concave combination `(1 − ε)f(x̂, ŷ) + εf₀` for a flow `f₀` with a convergent integral.
For a jointly concave `F` and an affine `G` with a rest point `(x₁, y₀)`, this holds with
`ỹ = (1 − ε)ŷ + εy₀` and `f₀ = e^{−ρt}F(x₁, y₀)` (`theorem_7_14_corrected_concave`).

**The argument.** Glue nothing: the tail of `x̃` from `T` starts at `x̂(T) − ε(x̂(T) − x₁)`. The
supergradient inequality bounds its payoff by `V(T, x̂(T)) − ελ(T)(x̂(T) − x₁)`, the scaling
bounds it below by `(1 − ε)V(T, x̂(T)) + ε∫_T^∞ f₀`, hence
`λ(T)(x̂(T) − x₁) ≤ V(T, x̂(T)) − ∫_T^∞ f₀ → 0` (`tvcNecessity_bound`). Discounting is not needed:
only the finiteness of the value (the tails of convergent integrals vanish).

Results:
* `tvcNecessity_bound`, `theorem_7_13_corrected_limsup` (`limsup λ(t)(x̂(t) − x₁) ≤ 0`) and
  `theorem_7_13_corrected` (`λ(t)(x̂(t) − x₁) → 0` when it is eventually nonnegative), for the
  general problem (7.28)–(7.30) of Theorem 7.13; `infHorizon_scaled_admissible` builds the scaled
  pair from `g(t, x̃, ỹ) = (1 − ε)g(t, x̂, ŷ)`.
* Discounted problems (Theorem 7.14): `theorem_7_14_corrected_limsup`, `theorem_7_14_corrected`
  (`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`), `theorem_7_14_corrected_concave` (jointly concave `F`, affine
  `G`), `theorem_7_14_corrected_growth` (the neoclassical growth problem `F = u(c)`,
  `G = φ(k) − c` with `u`, `φ` concave and `u` nondecreasing: TVC necessity for the Ramsey–Cass–
  Koopmans problem of Chapter 8).
* The recorded instance follows from the general theorem:
  `theorem_7_14_corrected_tvc_instance_general` re-derives
  `theorem_7_14_corrected_tvc_instance` (the exhaustion problem, `μ = 2eᵗ`), with the supergradient
  property proved from the value function (`exhaust_value_supergradient`,
  `exhaust_shift_state`, `exhaust_payoff_le`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section TVCNecessity

/-- The costate as a supergradient of the value function: `lam` is a supergradient of
`V(T, ·)` at `z`, in the junk-free form that every admissible pair from `(T, z')` has payoff at
most `V(T, z) + lam (z' − z)` (Acemoglu (7.44): `λ(t) = V_x(t, x̂(t))`). -/
def InfHorizonValueSupergradient (f g : ℝ → ℝ → ℝ → ℝ) (x1 T z lam : ℝ) : Prop :=
  ∀ z' x y, InfHorizonAdmissible f g T z' x1 x y →
    infHorizonPayoff f T x y ≤ infHorizonValue f g x1 T z + lam * (z' - z)

variable {f g : ℝ → ℝ → ℝ → ℝ} {t0 x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- The tail payoff along an optimal path tends to `0`. -/
theorem tvcNecessity_tail_payoff_tendsto (h : InfHorizonOptimal f g t0 x0 x1 xh yh) :
    Tendsto (fun T => infHorizonPayoff f T xh yh) atTop (𝓝 0) := by
  refine (infHorizonValue_along_tendsto_zero h).congr' ?_
  filter_upwards [eventually_ge_atTop t0] with T hT
  exact infHorizonValue_eq_of_optimal (lemma_7_1_tail_optimal h hT)

/-- Tails of a convergent improper integral: `W − ∫_{t₀}^T f₀ → 0`. -/
theorem tvcNecessity_tail_tendsto {f0 : ℝ → ℝ} {W : ℝ}
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W)) :
    Tendsto (fun T => W - ∫ t in t0..T, f0 t) atTop (𝓝 0) := by
  simpa using hW.const_sub W

/-- The scaled tail does at least as well as the concave combination: for `T ≥ t₀`, the payoff
from `T` of the scaled pair is at least `(1 − ε)` times that of `(x̂, ŷ)` plus `ε(W − ∫_{t₀}^T f₀)`
(`W = ∫_{t₀}^∞ f₀`). -/
theorem tvcNecessity_scaled_payoff_ge {xs ys f0 : ℝ → ℝ} {ε xs0 W T : ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W)) (hT : t0 ≤ T) :
    (1 - ε) * infHorizonPayoff f T xh yh + ε * (W - ∫ t in t0..T, f0 t) ≤
      infHorizonPayoff f T xs ys := by
  have h1 := (hh.tail hT).1.tendsto_payoff
  have h2 := (hsc.tail hT).1.tendsto_payoff
  have h3 : Tendsto (fun S => ∫ t in T..S, f0 t) atTop (𝓝 (W - ∫ t in t0..T, f0 t)) := by
    refine (hW.sub_const (∫ t in t0..T, f0 t)).congr fun S => ?_
    exact intervalIntegral.integral_interval_sub_left (hf0 S) (hf0 T)
  refine le_of_tendsto_of_tendsto ((h1.const_mul (1 - ε)).add (h3.const_mul ε)) h2 ?_
  filter_upwards [eventually_ge_atTop T] with S hS
  have i1 : IntervalIntegrable (fun t => f t (xh t) (yh t)) volume T S :=
    (hh.intf T).symm.trans (hh.intf S)
  have i2 : IntervalIntegrable (fun t => f t (xs t) (ys t)) volume T S :=
    (hsc.intf T).symm.trans (hsc.intf S)
  have i3 : IntervalIntegrable f0 volume T S := (hf0 T).symm.trans (hf0 S)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul _) (i3.const_mul _)]
  exact intervalIntegral.integral_mono_on hS ((i1.const_mul _).add (i3.const_mul _)) i2
    fun t ht => hf t (hT.trans ht.1)

/-- Transversality bound (the core of corrected Theorems 7.13 and 7.14). Let `(x̂, ŷ)` be
optimal, `λ(T)` a supergradient of `V(T, ·)` at `x̂(T)` for large `T`, and the scaled pair
`x̃ = x₁ + (1 − ε)(x̂ − x₁)` (`ε > 0`) admissible with payoff flow at least
`(1 − ε)f(x̂, ŷ) + εf₀`, where `∫_{t₀}^∞ f₀ = W`. Then eventually
`λ(T)(x̂(T) − x₁) ≤ V(T, x̂(T)) − (W − ∫_{t₀}^T f₀)`, and the bound tends to `0`. -/
theorem tvcNecessity_bound {xs ys f0 lam : ℝ → ℝ} {ε xs0 W : ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 xh yh) (hε : 0 < ε)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hxs : ∀ t, t0 ≤ t → xs t = x1 + (1 - ε) * (xh t - x1))
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W))
    (hsup : ∀ᶠ T in atTop, InfHorizonValueSupergradient f g x1 T (xh T) (lam T)) :
    (∀ᶠ T in atTop, lam T * (xh T - x1) ≤
      infHorizonPayoff f T xh yh - (W - ∫ t in t0..T, f0 t)) ∧
    Tendsto (fun T => infHorizonPayoff f T xh yh - (W - ∫ t in t0..T, f0 t)) atTop (𝓝 0) := by
  have hlim := (tvcNecessity_tail_payoff_tendsto h).sub (tvcNecessity_tail_tendsto hW)
  rw [sub_zero] at hlim
  refine ⟨?_, hlim⟩
  filter_upwards [hsup, eventually_ge_atTop t0] with T hT hT0
  have hge := tvcNecessity_scaled_payoff_ge h.1 hsc hf hf0 hW hT0
  have hle := hT (xs T) xs ys (hsc.tail hT0).1
  rw [infHorizonValue_eq_of_optimal (lemma_7_1_tail_optimal h hT0), hxs T hT0] at hle
  have key : ε * (lam T * (xh T - x1)) ≤
      ε * (infHorizonPayoff f T xh yh - (W - ∫ t in t0..T, f0 t)) := by
    nlinarith
  exact le_of_mul_le_mul_left key hε

/-- Acemoglu, Theorem 7.13, MS p. 284, corrected (the transversality condition in `λx` form,
upper half). Under the hypotheses of `tvcNecessity_bound`,
`limsup_{t → ∞} λ(t)(x̂(t) − x₁) ≤ 0`. -/
theorem theorem_7_13_corrected_limsup {xs ys f0 lam : ℝ → ℝ} {ε xs0 W : ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 xh yh) (hε : 0 < ε)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hxs : ∀ t, t0 ≤ t → xs t = x1 + (1 - ε) * (xh t - x1))
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W))
    (hsup : ∀ᶠ T in atTop, InfHorizonValueSupergradient f g x1 T (xh T) (lam T)) :
    ∀ δ > 0, ∀ᶠ T in atTop, lam T * (xh T - x1) ≤ δ := by
  intro δ hδ
  obtain ⟨hb, hlim⟩ := tvcNecessity_bound h hε hsc hxs hf hf0 hW hsup
  filter_upwards [hb, hlim.eventually (gt_mem_nhds hδ)] with T h1 h2
  linarith

/-- Acemoglu, Theorem 7.13, MS p. 284, corrected: necessity of the transversality condition
`lim λ(t)(x̂(t) − x₁) = 0` for the general infinite-horizon problem (7.28)–(7.30) under the
concave scaling hypothesis, with `λ(t)` a supergradient of `V(t, ·)` at `x̂(t)`, when
`λ(t)(x̂(t) − x₁)` is eventually nonnegative (e.g. `λ ≥ 0` and `x̂ ≥ x₁`). (The printed (7.45),
`lim H = 0`, is false: `theorem_7_13_printed_false`.) -/
theorem theorem_7_13_corrected {xs ys f0 lam : ℝ → ℝ} {ε xs0 W : ℝ}
    (h : InfHorizonOptimal f g t0 x0 x1 xh yh) (hε : 0 < ε)
    (hsc : InfHorizonAdmissible f g t0 xs0 x1 xs ys)
    (hxs : ∀ t, t0 ≤ t → xs t = x1 + (1 - ε) * (xh t - x1))
    (hf : ∀ t, t0 ≤ t → (1 - ε) * f t (xh t) (yh t) + ε * f0 t ≤ f t (xs t) (ys t))
    (hf0 : ∀ T, IntervalIntegrable f0 volume t0 T)
    (hW : Tendsto (fun T => ∫ t in t0..T, f0 t) atTop (𝓝 W))
    (hsup : ∀ᶠ T in atTop, InfHorizonValueSupergradient f g x1 T (xh T) (lam T))
    (hnn : ∀ᶠ T in atTop, 0 ≤ lam T * (xh T - x1)) :
    Tendsto (fun T => lam T * (xh T - x1)) atTop (𝓝 0) := by
  obtain ⟨hb, hlim⟩ := tvcNecessity_bound h hε hsc hxs hf hf0 hW hsup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnn hb

/-- The scaled pair is admissible: if `(x̂, ŷ)` is admissible, `0 ≤ ε ≤ 1`, the control `ỹ`
satisfies `g(t, x̃, ỹ) = (1 − ε)g(t, x̂, ŷ)` with `x̃ = x₁ + (1 − ε)(x̂ − x₁)`, and its payoff flow
is locally integrable with a convergent integral, then `(x̃, ỹ)` is admissible from
`x₁ + (1 − ε)(x₀ − x₁)`. -/
theorem infHorizon_scaled_admissible {ys : ℝ → ℝ} {ε : ℝ}
    (hh : InfHorizonAdmissible f g t0 x0 x1 xh yh) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hg : ∀ t, g t (x1 + (1 - ε) * (xh t - x1)) (ys t) = (1 - ε) * g t (xh t) (yh t))
    (hint : ∀ T, IntervalIntegrable (fun t => f t (x1 + (1 - ε) * (xh t - x1)) (ys t))
      volume t0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in t0..T, f t (x1 + (1 - ε) * (xh t - x1)) (ys t))
      atTop (𝓝 W)) :
    InfHorizonAdmissible f g t0 (x1 + (1 - ε) * (x0 - x1)) x1
      (fun t => x1 + (1 - ε) * (xh t - x1)) ys := by
  obtain ⟨S, hS, hd⟩ := hh.deriv
  refine ⟨by simp [hh.init], ?_, ⟨S, hS, fun t ht hts => ?_⟩, fun δ hδ => ?_, hint, ?_, hconv⟩
  · exact (continuousOn_const.mul (hh.cont.sub continuousOn_const)).const_add _ |>.congr
      fun t _ => rfl
  · rw [hg t]
    exact (((hd t ht hts).sub_const x1).const_mul (1 - ε)).const_add x1
  · filter_upwards [hh.limGe δ hδ] with t ht
    have h1 : 0 ≤ 1 - ε := by linarith
    have h2 := mul_le_mul_of_nonneg_left (show -δ ≤ xh t - x1 by linarith) h1
    nlinarith
  · intro T
    simp_rw [hg]
    exact (hh.intg T).const_mul _

/-- Acemoglu, (7.44) in current value, MS p. 280: `μ` is a supergradient of the current-value
value function `V(0, ·)` of the discounted problem at `z`. -/
def DiscountedValueSupergradient (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (x1 z μ : ℝ) : Prop :=
  InfHorizonValueSupergradient (discountedF ρ F) (autonomousG G) x1 0 z μ

variable {ρ : ℝ} {F G : ℝ → ℝ → ℝ}

/-- If `μ` is a supergradient of `V(0, ·)` at `z`, then `e^{−ρT}μ` is a supergradient of
`V(T, ·) = e^{−ρT}V(0, ·)` at `z` (present value). -/
theorem discountedValueSupergradient_shift {z μ : ℝ}
    (hs : DiscountedValueSupergradient ρ F G x1 z μ) (T : ℝ) :
    InfHorizonValueSupergradient (discountedF ρ F) (autonomousG G) x1 T z
      (Real.exp (-ρ * T) * μ) := by
  intro z' x y hxy
  obtain ⟨h1, h2⟩ := discounted_shift hxy T
  rw [sub_self] at h1 h2
  have hle := hs z' _ _ h1
  rw [h2] at hle
  rw [discounted_value_shift (ρ := ρ) (F := F) (G := G) (x1 := x1) T z]
  have he : Real.exp (-ρ * T) * Real.exp (ρ * T) = 1 := by
    rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-ρ * T)).le
  calc infHorizonPayoff (discountedF ρ F) T x y
      = Real.exp (-ρ * T) * (Real.exp (ρ * T) * infHorizonPayoff (discountedF ρ F) T x y) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ _ := hm
    _ = _ := by ring

/-- `∫_0^T e^{−ρt}C dt → C/ρ` for `ρ > 0`. -/
theorem tvcNecessity_discount_const_tendsto (hρ : 0 < ρ) (C : ℝ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * C) atTop (𝓝 (C / ρ)) := by
  have hd : ∀ T, ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -(C / ρ) * Real.exp (-ρ * s))
      (Real.exp (-ρ * t) * C) t := by
    intro T t _
    have h1 := (((hasDerivAt_id' t).const_mul (-ρ)).exp).const_mul (-(C / ρ))
    convert h1 using 1
    field_simp
  have he : Tendsto (fun T : ℝ => Real.exp (-ρ * T)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => -(ρ * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hρ tendsto_id)
    exact (Real.tendsto_exp_atBot.comp h2).congr fun T => by simp [neg_mul]
  have hval : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * C =
      C / ρ - C / ρ * Real.exp (-ρ * T) := by
    intro T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hd T)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  simp_rw [hval]
  simpa using (he.const_mul (C / ρ)).const_sub (C / ρ)

/-- Acemoglu, Theorem 7.14, (7.56), MS p. 286, corrected (upper half): for the discounted
problem, with `μ(t)` a supergradient of `V(0, ·)` at `x̂(t)` and the scaling hypothesis
(`G(x̃, ỹ) = (1 − ε)G(x̂, ŷ)` and `F(x̃, ỹ) ≥ (1 − ε)F(x̂, ŷ) + εF₀` with
`x̃ = x₁ + (1 − ε)(x̂ − x₁)`, `∫e^{−ρt}F₀` convergent, the scaled payoff finite),
`limsup e^{−ρt}μ(t)(x̂(t) − x₁) ≤ 0`. -/
theorem theorem_7_14_corrected_limsup {ys F0 μ : ℝ → ℝ} {ε W0 : ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hG : ∀ t, G (x1 + (1 - ε) * (xh t - x1)) (ys t) = (1 - ε) * G (xh t) (yh t))
    (hF : ∀ t, 0 ≤ t →
      (1 - ε) * F (xh t) (yh t) + ε * F0 t ≤ F (x1 + (1 - ε) * (xh t - x1)) (ys t))
    (hint : ∀ T, IntervalIntegrable
      (fun t => Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) atTop (𝓝 W))
    (hF0 : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) * F0 t) volume 0 T)
    (hW0 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * F0 t) atTop (𝓝 W0))
    (hsup : ∀ᶠ t in atTop, DiscountedValueSupergradient ρ F G x1 (xh t) (μ t)) :
    ∀ δ > 0, ∀ᶠ t in atTop, Real.exp (-ρ * t) * μ t * (xh t - x1) ≤ δ := by
  have hsc := infHorizon_scaled_admissible (f := discountedF ρ F) (g := autonomousG G) h.1
    hε.le hε1 hG hint hconv
  refine theorem_7_13_corrected_limsup (f0 := fun t => Real.exp (-ρ * t) * F0 t) h hε hsc
    (fun _ _ => rfl) (fun t ht => ?_) hF0 hW0
    (hsup.mono fun t ht => discountedValueSupergradient_shift ht t)
  simp only [discountedF]
  nlinarith [mul_le_mul_of_nonneg_left (hF t ht) (Real.exp_pos (-ρ * t)).le]

/-- Acemoglu, Theorem 7.14, (7.56), MS p. 286, corrected: necessity of the transversality
condition `lim_{t → ∞} e^{−ρt}μ(t)(x̂(t) − x₁) = 0` for the discounted problem under the scaling
hypothesis of `theorem_7_14_corrected_limsup`, when `μ(t)(x̂(t) − x₁) ≥ 0` eventually. The
printed `lim e^{−ρt}μ(t)x̂(t) = 0` is false when `x₁ ≠ 0` binds (`theorem_7_14_printed_false`);
for `x₁ = 0` this is the printed (7.56). -/
theorem theorem_7_14_corrected {ys F0 μ : ℝ → ℝ} {ε W0 : ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hG : ∀ t, G (x1 + (1 - ε) * (xh t - x1)) (ys t) = (1 - ε) * G (xh t) (yh t))
    (hF : ∀ t, 0 ≤ t →
      (1 - ε) * F (xh t) (yh t) + ε * F0 t ≤ F (x1 + (1 - ε) * (xh t - x1)) (ys t))
    (hint : ∀ T, IntervalIntegrable
      (fun t => Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-ρ * t) * F (x1 + (1 - ε) * (xh t - x1)) (ys t)) atTop (𝓝 W))
    (hF0 : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) * F0 t) volume 0 T)
    (hW0 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * F0 t) atTop (𝓝 W0))
    (hsup : ∀ᶠ t in atTop, DiscountedValueSupergradient ρ F G x1 (xh t) (μ t))
    (hnn : ∀ᶠ t in atTop, 0 ≤ μ t * (xh t - x1)) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  have hsc := infHorizon_scaled_admissible (f := discountedF ρ F) (g := autonomousG G) h.1
    hε.le hε1 hG hint hconv
  refine theorem_7_13_corrected (f0 := fun t => Real.exp (-ρ * t) * F0 t) h hε hsc
    (fun _ _ => rfl) (fun t ht => ?_) hF0 hW0
    (hsup.mono fun t ht => discountedValueSupergradient_shift ht t)
    (hnn.mono fun t ht => ?_)
  · simp only [discountedF]
    nlinarith [mul_le_mul_of_nonneg_left (hF t ht) (Real.exp_pos (-ρ * t)).le]
  · rw [mul_assoc]
    exact mul_nonneg (Real.exp_pos _).le ht

/-- Acemoglu, Theorem 7.14, (7.56), MS p. 286, corrected, concave case (Kamihigashi 2001): `F`
jointly concave, `G` affine with a rest point `G(x₁, y₀) = 0`, `ρ > 0`, `μ(t)` a supergradient
of `V(0, ·)` at `x̂(t)`, `μ(t)(x̂(t) − x₁) ≥ 0` eventually, and the scaled pair
`(x₁ + (1 − ε)(x̂ − x₁), (1 − ε)ŷ + εy₀)` has a finite payoff: then
`e^{−ρt}μ(t)(x̂(t) − x₁) → 0`. -/
theorem theorem_7_14_corrected_concave {μ : ℝ → ℝ} {ε a b c y0 : ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) (hρ : 0 < ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hFc : ConcaveOn ℝ univ (fun p : ℝ × ℝ => F p.1 p.2))
    (hGa : ∀ z v, G z v = a * z + b * v + c) (hG0 : G x1 y0 = 0)
    (hint : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) *
      F (x1 + (1 - ε) * (xh t - x1)) ((1 - ε) * yh t + ε * y0)) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
      F (x1 + (1 - ε) * (xh t - x1)) ((1 - ε) * yh t + ε * y0)) atTop (𝓝 W))
    (hsup : ∀ᶠ t in atTop, DiscountedValueSupergradient ρ F G x1 (xh t) (μ t))
    (hnn : ∀ᶠ t in atTop, 0 ≤ μ t * (xh t - x1)) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  refine theorem_7_14_corrected (ys := fun t => (1 - ε) * yh t + ε * y0)
    (F0 := fun _ => F x1 y0) h hε hε1 (fun t => ?_) (fun t _ => ?_) hint hconv
    (fun _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (tvcNecessity_discount_const_tendsto hρ (F x1 y0)) hsup hnn
  · rw [hGa] at hG0
    rw [hGa, hGa]
    linear_combination ε * hG0
  · have := hFc.2 (mem_univ (xh t, yh t)) (mem_univ (x1, y0))
      (show (0 : ℝ) ≤ 1 - ε by linarith) hε.le (show 1 - ε + ε = 1 by ring)
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this
    convert this using 2
    ring

/-- Acemoglu, Theorem 7.14, (7.56), corrected, for the neoclassical growth problem (§7.7 and
Chapter 8, Ramsey–Cass–Koopmans): `F(k, c) = u(c)`, `G(k, c) = φ(k) − c` with `u` concave and
nondecreasing on `[0, ∞)`, `φ` concave on `[x₁, ∞)` with `φ(x₁) ≥ 0`, an optimal path with
`k̂ ≥ x₁` and `ĉ ≥ 0`, a nonnegative current-value costate `μ(t)` that is a supergradient of
`V(0, ·)` at `k̂(t)`, and a finite payoff for the scaled path
`k̃ = x₁ + (1 − ε)(k̂ − x₁)`, `c̃ = φ(k̃) − (1 − ε)(φ(k̂) − ĉ)`: then
`e^{−ρt}μ(t)(k̂(t) − x₁) → 0` (with `x₁ = 0`: the standard condition `e^{−ρt}μk → 0`). -/
theorem theorem_7_14_corrected_growth {u φ μ : ℝ → ℝ} {ε : ℝ}
    (h : InfHorizonOptimal (discountedF ρ fun _ c => u c) (autonomousG fun k c => φ k - c) 0
      x0 x1 xh yh)
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : ConcaveOn ℝ (Ici 0) u) (hum : MonotoneOn u (Ici 0))
    (hφ : ConcaveOn ℝ (Ici x1) φ) (hφ0 : 0 ≤ φ x1)
    (hk : ∀ t, 0 ≤ t → x1 ≤ xh t) (hc : ∀ t, 0 ≤ t → 0 ≤ yh t)
    (hint : ∀ T, IntervalIntegrable (fun t => Real.exp (-ρ * t) *
      u (φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t))) volume 0 T)
    (hconv : ∃ W, Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
      u (φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t))) atTop (𝓝 W))
    (hsup : ∀ᶠ t in atTop,
      DiscountedValueSupergradient ρ (fun _ c => u c) (fun k c => φ k - c) x1 (xh t) (μ t))
    (hμ : ∀ᶠ t in atTop, 0 ≤ μ t) :
    Tendsto (fun t => Real.exp (-ρ * t) * μ t * (xh t - x1)) atTop (𝓝 0) := by
  refine theorem_7_14_corrected
    (ys := fun t => φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t))
    (F0 := fun _ => u 0) h hε hε1 (fun t => by ring) (fun t ht => ?_) hint hconv
    (fun _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (tvcNecessity_discount_const_tendsto hρ (u 0)) hsup ?_
  · have h1e : 0 ≤ 1 - ε := by linarith
    have hφc := hφ.2 (mem_Ici.2 (hk t ht)) (mem_Ici.2 (le_refl x1)) h1e hε.le
      (show 1 - ε + ε = 1 by ring)
    simp only [smul_eq_mul] at hφc
    have hxe : (1 - ε) * xh t + ε * x1 = x1 + (1 - ε) * (xh t - x1) := by ring
    rw [hxe] at hφc
    have hc0 : 0 ≤ (1 - ε) * yh t := mul_nonneg h1e (hc t ht)
    have huc := hu.2 (mem_Ici.2 (hc t ht)) (mem_Ici.2 (le_refl (0 : ℝ))) h1e hε.le
      (show 1 - ε + ε = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at huc
    have hmono := hum (mem_Ici.2 hc0) (mem_Ici.2 (by nlinarith))
      (show (1 - ε) * yh t ≤ φ (x1 + (1 - ε) * (xh t - x1)) - (1 - ε) * (φ (xh t) - yh t) by
        nlinarith)
    linarith
  · filter_upwards [hμ, eventually_ge_atTop 0] with t h1 h2
    exact mul_nonneg h1 (by linarith [hk t h2])

/-- In the exhaustion problem the payoff does not depend on the state, so raising an admissible
state path by `c ≥ 0` gives an admissible pair from `z + c` with the same payoff. -/
theorem exhaust_shift_state {a z c : ℝ} {x y : ℝ → ℝ}
    (hxy : InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 z a x y)
    (hc : 0 ≤ c) :
    InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 (z + c) a
        (fun t => x t + c) y ∧
      infHorizonPayoff (discountedF 1 exhaustF) 0 (fun t => x t + c) y =
        infHorizonPayoff (discountedF 1 exhaustF) 0 x y := by
  obtain ⟨S, hS, hd⟩ := hxy.deriv
  refine ⟨⟨by simp [hxy.init], hxy.cont.add continuousOn_const,
    ⟨S, hS, fun t ht hts => (hd t ht hts).add_const c⟩, fun δ hδ => ?_, hxy.intf, hxy.intg,
    hxy.conv⟩, rfl⟩
  filter_upwards [hxy.limGe δ hδ] with t ht
  linarith

/-- In the exhaustion problem with target `a`, an admissible pair from `(0, z)` forces `a < z`,
and its payoff is at most `V(0, z) = log(z − a) − 1`. -/
theorem exhaust_payoff_le {a z : ℝ} {x y : ℝ → ℝ}
    (hxy : InfHorizonAdmissible (discountedF 1 exhaustF) (autonomousG exhaustG) 0 z a x y) :
    a < z ∧ infHorizonPayoff (discountedF 1 exhaustF) 0 x y ≤ Real.log (z - a) - 1 := by
  have key : ∀ c, 0 ≤ c → a < z + c →
      infHorizonPayoff (discountedF 1 exhaustF) 0 x y ≤ Real.log (z + c - a) - 1 := by
    intro c hc hzc
    obtain ⟨h1, h2⟩ := exhaust_shift_state hxy hc
    have := (exhaust_optimal hzc).2 _ _ h1
    rwa [h2, (exhaust_admissible hzc le_rfl).2] at this
  have hz : a < z := by
    by_contra hcon
    replace hcon := not_lt.1 hcon
    set P := infHorizonPayoff (discountedF 1 exhaustF) 0 x y
    have hP := key (a - z + Real.exp P) (by linarith [Real.exp_pos P])
      (by linarith [Real.exp_pos P])
    rw [show z + (a - z + Real.exp P) - a = Real.exp P by ring, Real.log_exp] at hP
    linarith
  refine ⟨hz, ?_⟩
  simpa using key 0 le_rfl (by linarith)

/-- In the exhaustion problem `x₀ = 1`, `x₁ = 1/2`, the current-value costate `μ(t) = 2eᵗ` is a
supergradient of `V(0, z) = log(z − 1/2) − 1` at `x̂(t) = 1/2 + e^{−t}/2`. -/
theorem exhaust_value_supergradient (t : ℝ) :
    DiscountedValueSupergradient 1 exhaustF exhaustG (1 / 2) (exhaustX 1 (1 / 2) t)
      (2 * Real.exp t) := by
  intro z' x y hxy
  obtain ⟨hz, hP⟩ := exhaust_payoff_le hxy
  have hw : exhaustX 1 (1 / 2) t - 1 / 2 = Real.exp (-t) / 2 := by
    unfold exhaustX; ring
  have hwpos : 0 < Real.exp (-t) / 2 := by positivity
  have hxt : 1 / 2 < exhaustX 1 (1 / 2) t := by linarith
  rw [exhaust_value hxt, hw]
  have hzpos : 0 < z' - 1 / 2 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hzpos hwpos)
  rw [Real.log_div hzpos.ne' hwpos.ne'] at hlog
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hdiv : (z' - 1 / 2) / (Real.exp (-t) / 2) = 2 * Real.exp t * (z' - 1 / 2) := by
    rw [Real.exp_neg]
    field_simp
  rw [hdiv] at hlog
  have hx : exhaustX 1 (1 / 2) t = 1 / 2 + Real.exp (-t) / 2 := by linarith
  rw [hx]
  simp only [neg_zero, Real.exp_zero, one_mul]
  nlinarith

/-- The recorded instance of the corrected Theorem 7.14 (`theorem_7_14_corrected_tvc_instance`)
follows from the general theorem `theorem_7_14_corrected`: in the exhaustion problem with
`x₀ = 1`, `x₁ = 1/2`, `μ(t) = 2eᵗ` is a supergradient of `V(0, ·)` along the path, and the path
scaled by `ε = 1/2` towards `x₁` is the exhaustion path from `3/4`. -/
theorem theorem_7_14_corrected_tvc_instance_general :
    Tendsto (fun t => Real.exp (-1 * t) * (2 * Real.exp t) * (exhaustX 1 (1 / 2) t - 1 / 2))
      atTop (𝓝 0) := by
  have hA := (exhaust_admissible (x0 := 3 / 4) (a := 1 / 2) (x1 := 1 / 2) (by norm_num)
    le_rfl).1
  have hL : (fun t => Real.exp (-1 * t) *
      (2 * exhaustY (3 / 4) (1 / 2) t - exhaustY 1 (1 / 2) t)) = fun t => Real.exp (-1 * t) *
      ((2 * Real.log (3 / 4 - 1 / 2) - Real.log (1 - 1 / 2)) - t) := by
    funext t
    simp only [exhaustY]
    ring
  refine theorem_7_14_corrected (ρ := 1) (ε := 1 / 2) (ys := exhaustY (3 / 4) (1 / 2))
    (F0 := fun t => 2 * exhaustY (3 / 4) (1 / 2) t - exhaustY 1 (1 / 2) t)
    (μ := fun t => 2 * Real.exp t)
    (W0 := (2 * Real.log (3 / 4 - 1 / 2) - Real.log (1 - 1 / 2)) - 1)
    (exhaust_optimal (by norm_num)) (by norm_num) (by norm_num)
    (fun t => ?_) (fun t _ => ?_) hA.intf hA.conv
    (fun _ => Continuous.intervalIntegrable (by unfold exhaustY; fun_prop) _ _) ?_
    (Eventually.of_forall exhaust_value_supergradient) (Eventually.of_forall fun t => ?_)
  · simp only [exhaustG, exhaustY]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    ring
  · simp only [exhaustF]
    linarith
  · rw [hL]
    exact discounted_integral_lin_tendsto _
  · have hw : exhaustX 1 (1 / 2) t - 1 / 2 = Real.exp (-t) / 2 := by
      unfold exhaustX; ring
    rw [hw]
    positivity

end TVCNecessity

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exponential dichotomy of a hyperbolic matrix (for Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, preparation. For a
real `n × n` matrix `A` let `E = saddleStableSpace A` (generalised eigenvectors of eigenvalues with
negative real part) and `F = saddleStableSpace (-A)` (those with positive real part).

* `dichotomy_stable_decay`: exponential decay on `E`, `‖e^{tA} w‖ ≤ K e^{-αt} ‖w‖` for `t ≥ 0`,
  from the uniform decay `saddle_uniform_decay` of `LinearSaddle` by the semigroup property
  (no Jordan form: one time `T` with `‖e^{TA}‖_E ≤ 1/2`, then induction over `[kT, (k+1)T]`).
* `dichotomy_isCompl`: for hyperbolic `A`, `ℝⁿ = E ⊕ F`.
* `exponential_dichotomy`: projections `P_s`, `P_u` onto `E` and `F` with `P_s + P_u = 1`, `P_u`
  commuting with `e^{tA}`, and the dichotomy estimates `‖e^{tA} P_s v‖ ≤ K e^{-αt} ‖v‖`,
  `‖e^{-tA} P_u v‖ ≤ K e^{-αt} ‖v‖` for `t ≥ 0`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations Acemoglu.Solow

section ExponentialDichotomy

variable {n : ℕ}

/-- The flow `t ↦ e^{tL}` is continuous. -/
theorem dichotomy_exp_continuous (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Continuous (fun t : ℝ => exp (t • L)) :=
  continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).continuousAt

/-- The semigroup law `e^{(a+b)L} = e^{aL} e^{bL}`. -/
theorem dichotomy_exp_add (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (a b : ℝ) :
    exp ((a + b) • L) = exp (a • L) * exp (b • L) := by
  let : NormedAlgebra ℚ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left a).smul_right b)

theorem dichotomy_exp_add_apply (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (a b : ℝ)
    (v : Fin n → ℝ) : exp ((a + b) • L) v = exp (a • L) (exp (b • L) v) := by
  rw [dichotomy_exp_add]
  rfl

theorem dichotomy_exp_zero_apply (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) :
    exp ((0 : ℝ) • L) v = v := by
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

theorem dichotomy_exp_neg_cancel (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (t : ℝ)
    (v : Fin n → ℝ) : exp (t • L) (exp ((-t) • L) v) = v := by
  rw [← dichotomy_exp_add_apply, add_neg_cancel, dichotomy_exp_zero_apply]

theorem dichotomy_neg_smul_matrixCLM (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (-t) • matrixCLM (-A) = t • matrixCLM A := by
  rw [saddle_matrixCLM_neg, smul_neg, neg_smul, neg_neg]

/-- The unstable subspace (the stable subspace of `-A`) is invariant under `e^{tA}`. -/
theorem dichotomy_unstable_exp_mem (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ}
    (hw : w ∈ saddleStableSpace (-A)) (t : ℝ) :
    exp (t • matrixCLM A) w ∈ saddleStableSpace (-A) := by
  have := saddle_exp_mem (-A) hw (-t)
  rwa [dichotomy_neg_smul_matrixCLM] at this

/-- Exponential decay on the stable subspace: `‖e^{tA} w‖ ≤ K e^{-αt} ‖w‖` for `t ≥ 0`. -/
theorem dichotomy_stable_decay (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t, 0 ≤ t → ∀ w ∈ saddleStableSpace A,
      ‖exp (t • matrixCLM A) w‖ ≤ K * Real.exp (-α * t) * ‖w‖ := by
  set L := matrixCLM A
  obtain ⟨s, hs, hb⟩ := saddle_uniform_decay A
  obtain ⟨T, hsT, hT1⟩ := ((hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 1)).exists
  have hT0 : 0 < T := by linarith
  have hhalf : ∀ w ∈ saddleStableSpace A, ‖exp (T • L) w‖ ≤ 1 / 2 * ‖w‖ := fun w hw =>
    (hb T w hw).trans (mul_le_mul_of_nonneg_right hsT.le (norm_nonneg w))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (dichotomy_exp_continuous L).continuousOn
  set C0 := max C 1
  have hC0 : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hstep : ∀ k : ℕ, ∀ τ ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T),
      ∀ w ∈ saddleStableSpace A, ‖exp (τ • L) w‖ ≤ C0 * (1 / 2) ^ k * ‖w‖ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ w _
      have hτ' : τ ∈ Icc 0 T := by simpa using hτ
      calc ‖exp (τ • L) w‖ ≤ ‖exp (τ • L)‖ * ‖w‖ := (exp (τ • L)).le_opNorm w
        _ ≤ C0 * ‖w‖ := mul_le_mul_of_nonneg_right ((hC τ hτ').trans (le_max_left _ _))
            (norm_nonneg w)
        _ = C0 * (1 / 2) ^ 0 * ‖w‖ := by ring
    | succ k ih =>
      intro τ hτ w hw
      have hτ' : τ - T ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
        push_cast at hτ
        constructor <;> nlinarith [hτ.1, hτ.2]
      have he : exp (τ • L) w = exp ((τ - T) • L) (exp (T • L) w) := by
        rw [← dichotomy_exp_add_apply, sub_add_cancel]
      rw [he]
      calc ‖exp ((τ - T) • L) (exp (T • L) w)‖
          ≤ C0 * (1 / 2) ^ k * ‖exp (T • L) w‖ := ih _ hτ' _ (saddle_exp_mem A hw T)
        _ ≤ C0 * (1 / 2) ^ k * (1 / 2 * ‖w‖) :=
            mul_le_mul_of_nonneg_left (hhalf w hw) (by positivity)
        _ = C0 * (1 / 2) ^ (k + 1) * ‖w‖ := by ring
  refine ⟨2 * C0, Real.log 2 / T, by positivity, div_pos (Real.log_pos one_lt_two) hT0,
    fun t ht w hw => ?_⟩
  set k := ⌊t / T⌋₊
  have hk1 : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT0.le)
  have hk2 : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkt : t ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
    constructor
    · exact (le_div_iff₀ hT0).1 hk1
    · exact ((div_lt_iff₀ hT0).1 hk2).le
  refine (hstep k t hkt w hw).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) = 2 ^ (k + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hmono : Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.log 2)) ≤ Real.exp (-(Real.log 2 / T) * t) := by
    refine Real.exp_le_exp.2 ?_
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : Real.log 2 / T * t = Real.log 2 * (t / T) := by ring
    push_cast
    nlinarith
  rw [Real.exp_neg, hexp] at hmono
  have hpow : ((1 : ℝ) / 2) ^ k = 2 * (2 ^ (k + 1))⁻¹ := by
    rw [pow_succ, mul_inv, one_div, inv_pow]
    field_simp
  rw [hpow]
  nlinarith [hmono, hC0]

/-- For hyperbolic `A`, the stable and unstable subspaces are complementary: `ℝⁿ = E ⊕ F`. -/
theorem dichotomy_isCompl (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A) :
    IsCompl (saddleStableSpace A) (saddleStableSpace (-A)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hvE hvF
    exact saddle_unstable_eq_zero A hvF (saddle_tendsto A hvE)
  · rw [codisjoint_iff_le_sup]
    intro v _
    obtain ⟨e, he, u, hu, hv⟩ := saddle_decomposition A hA v
    rw [hv]
    exact Submodule.add_mem_sup he hu

/-- Acemoglu, Theorem 7.19, MS p. 295, preparation (exponential dichotomy): for hyperbolic `A`
there are continuous projections `P_s` onto the stable subspace `E` and `P_u` onto the unstable
subspace `F` with `P_s + P_u = 1`, `P_u e^{tA} = e^{tA} P_u`, and constants `K, α > 0` with
`‖e^{tA} P_s v‖ ≤ K e^{-αt} ‖v‖` and `‖e^{-tA} P_u v‖ ≤ K e^{-αt} ‖v‖` for `t ≥ 0`. -/
theorem exponential_dichotomy (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A) :
    ∃ (Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (K α : ℝ), 0 < K ∧ 0 < α ∧
      (∀ v, Ps v + Pu v = v) ∧ (∀ v, Ps v ∈ saddleStableSpace A) ∧
      (∀ v, Pu v ∈ saddleStableSpace (-A)) ∧ (∀ v ∈ saddleStableSpace A, Ps v = v) ∧
      (∀ v ∈ saddleStableSpace (-A), Pu v = v) ∧
      (∀ (t : ℝ) v, Pu (exp (t • matrixCLM A) v) = exp (t • matrixCLM A) (Pu v)) ∧
      (∀ t, 0 ≤ t → ∀ v, ‖exp (t • matrixCLM A) (Ps v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t, 0 ≤ t → ∀ v, ‖exp ((-t) • matrixCLM A) (Pu v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) := by
  set E := saddleStableSpace A
  set F := saddleStableSpace (-A)
  have hc := dichotomy_isCompl A hA
  set Ps : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (E.projection F hc)
  set Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (F.projection E hc.symm)
  have hPs : ∀ v, Ps v = E.projection F hc v := fun _ => rfl
  have hPu : ∀ v, Pu v = F.projection E hc.symm v := fun _ => rfl
  have hsum : ∀ v, Ps v + Pu v = v := fun v => by
    rw [hPs, hPu]
    exact Submodule.projection_add_projection_eq_self hc v
  have hPsE : ∀ v, Ps v ∈ E := fun v => Submodule.projection_apply_mem _ v
  have hPuF : ∀ v, Pu v ∈ F := fun v => Submodule.projection_apply_mem _ v
  have hPsId : ∀ v ∈ E, Ps v = v := fun v hv => Submodule.projection_apply_of_mem_left hc hv
  have hPuId : ∀ v ∈ F, Pu v = v := fun v hv =>
    Submodule.projection_apply_of_mem_left hc.symm hv
  have hPuE : ∀ v ∈ E, Pu v = 0 := fun v hv => Submodule.projection_apply_of_mem_right hc.symm hv
  obtain ⟨K1, α1, hK1, hα1, hd1⟩ := dichotomy_stable_decay A
  obtain ⟨K2, α2, hK2, hα2, hd2⟩ := dichotomy_stable_decay (-A)
  set K := (K1 + K2) * (‖Ps‖ + ‖Pu‖ + 1)
  set α := min α1 α2
  have hKpos : 0 < K := by positivity
  refine ⟨Ps, Pu, K, α, hKpos, lt_min hα1 hα2, hsum, hPsE, hPuF, hPsId, hPuId, ?_, ?_, ?_⟩
  · intro t v
    conv_lhs => rw [← hsum v]
    rw [map_add, map_add, hPuE _ (saddle_exp_mem A (hPsE v) t),
      hPuId _ (dichotomy_unstable_exp_mem A (hPuF v) t), zero_add]
  · intro t ht v
    have h1 := hd1 t ht (Ps v) (hPsE v)
    have h2 : ‖Ps v‖ ≤ ‖Ps‖ * ‖v‖ := Ps.le_opNorm v
    have h3 : Real.exp (-α1 * t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left α1 α2])
    have h4 : K1 * ‖Ps‖ ≤ K := by
      have : K1 * ‖Ps‖ ≤ (K1 + K2) * (‖Ps‖ + ‖Pu‖ + 1) := by
        have := norm_nonneg Pu
        have := norm_nonneg Ps
        nlinarith
      exact this
    calc ‖exp (t • matrixCLM A) (Ps v)‖ ≤ K1 * Real.exp (-α1 * t) * (‖Ps‖ * ‖v‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (K1 * ‖Ps‖) * Real.exp (-α1 * t) * ‖v‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖v‖ := by gcongr
  · intro t ht v
    have h1 := hd2 t ht (Pu v) (hPuF v)
    have hneg : t • matrixCLM (-A) = (-t) • matrixCLM A := by
      rw [saddle_matrixCLM_neg, smul_neg, ← neg_smul]
    rw [hneg] at h1
    have h2 : ‖Pu v‖ ≤ ‖Pu‖ * ‖v‖ := Pu.le_opNorm v
    have h3 : Real.exp (-α2 * t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right α1 α2])
    have h4 : K2 * ‖Pu‖ ≤ K := by
      have : K2 * ‖Pu‖ ≤ (K1 + K2) * (‖Ps‖ + ‖Pu‖ + 1) := by
        have := norm_nonneg Pu
        have := norm_nonneg Ps
        nlinarith
      exact this
    calc ‖exp ((-t) • matrixCLM A) (Pu v)‖ ≤ K2 * Real.exp (-α2 * t) * (‖Pu‖ * ‖v‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (K2 * ‖Pu‖) * Real.exp (-α2 * t) * ‖v‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖v‖ := by gcongr

end ExponentialDichotomy

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Lyapunov–Perron integral equation (for Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, the analytic core.
Let `L` be a linear map on `ℝⁿ` with an exponential dichotomy: projections `P_s + P_u = 1`,
`P_u` commuting with `e^{tL}`, and `‖e^{tL} P_s v‖ ≤ K e^{-αt} ‖v‖`,
`‖e^{-tL} P_u v‖ ≤ K e^{-αt} ‖v‖` for `t ≥ 0`. Let `N` be globally `ℓ`-Lipschitz with
`N 0 = 0` and `3Kℓ/α ≤ 1/2`. For `e = P_s e` the Lyapunov–Perron equation

`u(t) = e^{tL} e + ∫₀ᵗ e^{(t-s)L} P_s N(u(s)) ds - ∫ₜ^∞ e^{(t-s)L} P_u N(u(s)) ds`

is solved by Banach's fixed point theorem in the space of bounded continuous functions, after the
weight `e^{αt/2}` (so the solution decays). In the form used here the solution is
`u(t) = e^{tL}(e - J + ∫₀ᵗ e^{-sL} N(u(s)) ds)` with `J = ∫₀^∞ e^{-sL} P_u N(u(s)) ds`
(`lpCore`); the two forms agree (`lp_key_estimate`).

* `lp_key_estimate`: the weighted estimate of the integral terms, `≤ 3KD/α`.
* `lp_core_diff`: the contraction estimate, `≤ K‖e - e'‖ + 3Kℓ‖w - v‖/α`.
* `lp_core_hasDerivAt`: `u̇ = Lu + N(u)` (variation of constants).
* `lyapunovPerron_stable`: for every `e = P_s e` a solution of `u̇ = Lu + N(u)` on `[0, ∞)` with
  `u(0) = e + h(e)`, `u → 0`, `‖u(t)‖ ≤ 2K‖e‖`, where `h` is continuous (Lipschitz), `h 0 = 0`
  and `P_u h = h`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace MeasureTheory
open scoped NNReal BoundedContinuousFunction

section LyapunovPerron

variable {n : ℕ}

/-- `∫₀ᵗ e^{-c(t-s)} ds ≤ 1/c`. -/
theorem lp_kernel_interval {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) ≤ 1 / c := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (-c * (t - s)) / c)
      (Real.exp (-c * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -c * (t - s)) c s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-c)
    have := h1.exp.div_const c
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => Real.exp (-c * (t - s))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have : 0 < Real.exp (-c * (t - 0)) / c := by positivity
  linarith

/-- `e^{-c(s-t)}` is integrable on `(t, ∞)` with integral `1/c`. -/
theorem lp_kernel_Ioi {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IntegrableOn (fun s => Real.exp (-c * (s - t))) (Ioi t) ∧
      ∫ s in Ioi t, Real.exp (-c * (s - t)) = 1 / c := by
  have he : (fun s => Real.exp (-c * (s - t))) = fun s => Real.exp (c * t) * Real.exp (-c * s) := by
    funext s
    rw [← Real.exp_add]
    ring_nf
  have hint : IntegrableOn (fun s => Real.exp (-c * (s - t))) (Ioi t) := by
    rw [he]
    exact (exp_neg_integrableOn_Ioi t hc).const_mul _
  refine ⟨hint, ?_⟩
  have hd : ∀ s ∈ Ioi t, HasDerivAt (fun s => -Real.exp (-c * (s - t)) / c)
      (Real.exp (-c * (s - t))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -c * (s - t)) (-c) s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul (-c)
    have := (h1.exp.neg).div_const c
    convert this using 1
    field_simp
  have hlim : Tendsto (fun s => -Real.exp (-c * (s - t)) / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * (s - t)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hc) (tendsto_atTop_add_const_right _ _
        tendsto_id)
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const c
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous fun s =>
    -Real.exp (-c * (s - t)) / c).continuousWithinAt hd hint hlim]
  simp
  ring

/-- The integrand `e^{-sL} P_u Δ(s)` is integrable on `(0, ∞)` when `Δ` is continuous and bounded
on `[0, ∞)`. -/
theorem lp_integrableOn_unstable (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Δ : ℝ → Fin n → ℝ} (hΔ : Continuous Δ) {D : ℝ} (hD : ∀ s, 0 ≤ s → ‖Δ s‖ ≤ D) :
    IntegrableOn (fun s => exp ((-s) • L) (Pu (Δ s))) (Ioi 0) := by
  have hc : Continuous fun s : ℝ => exp ((-s) • L) (Pu (Δ s)) :=
    ((dichotomy_exp_continuous L).comp continuous_neg).clm_apply (Pu.continuous.comp hΔ)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).const_mul (K * D))
    hc.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  calc ‖exp ((-s) • L) (Pu (Δ s))‖ ≤ K * Real.exp (-α * s) * ‖Δ s‖ := hu s hs0 _
    _ ≤ K * Real.exp (-α * s) * D := mul_le_mul_of_nonneg_left (hD s hs0) (by positivity)
    _ = K * D * Real.exp (-α * s) := by ring

/-- The weighted Lyapunov–Perron estimate: if `‖Δ(s)‖ ≤ D e^{-αs/2}` on `[0, ∞)`, then for
`t ≥ 0`, `e^{αt/2} ‖e^{tL}(-∫₀^∞ e^{-sL} P_u Δ + ∫₀ᵗ e^{-sL} Δ)‖ ≤ 3KD/α`. Inside, the vector
equals `∫₀ᵗ e^{(t-s)L} P_s Δ - ∫ₜ^∞ e^{(t-s)L} P_u Δ`. -/
theorem lp_key_estimate (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v)
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Δ : ℝ → Fin n → ℝ} (hΔ : Continuous Δ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s, 0 ≤ s → ‖Δ s‖ ≤ D * Real.exp (-(α / 2) * s)) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (α / 2 * t) • exp (t • L) (-(∫ s in Ioi 0, exp ((-s) • L) (Pu (Δ s))) +
      ∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s))‖ ≤ 3 * K * D / α := by
  have hexpc : ∀ g : ℝ → ℝ, Continuous g → Continuous fun s => exp (g s • L) :=
    fun g hg => (dichotomy_exp_continuous L).comp hg
  have cf1 : Continuous fun s => exp ((t - s) • L) (Ps (Δ s)) :=
    (hexpc _ (continuous_const.sub continuous_id)).clm_apply (Ps.continuous.comp hΔ)
  have cf2 : Continuous fun s => exp ((t - s) • L) (Pu (Δ s)) :=
    (hexpc _ (continuous_const.sub continuous_id)).clm_apply (Pu.continuous.comp hΔ)
  have cψ : Continuous fun s => exp ((-s) • L) (Δ s) :=
    (hexpc _ continuous_neg).clm_apply hΔ
  have hDb : ∀ s, 0 ≤ s → ‖Δ s‖ ≤ D := fun s hs => (hD s hs).trans (by
    have : Real.exp (-(α / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith)
  have hφint := lp_integrableOn_unstable L Pu hK hα hu hΔ hDb
  have e1 : (fun s => exp (t • L) (exp ((-s) • L) (Pu (Δ s)))) =
      fun s => exp ((t - s) • L) (Pu (Δ s)) := by
    funext s
    rw [← dichotomy_exp_add_apply, ← sub_eq_add_neg]
  have e2 : (fun s => exp (t • L) (exp ((-s) • L) (Δ s))) =
      fun s => exp ((t - s) • L) (Ps (Δ s)) + exp ((t - s) • L) (Pu (Δ s)) := by
    funext s
    rw [← dichotomy_exp_add_apply, ← sub_eq_add_neg, ← map_add, hsum]
  have hf2int : IntegrableOn (fun s => exp ((t - s) • L) (Pu (Δ s))) (Ioi 0) := by
    have := (exp (t • L)).integrable_comp hφint
    rwa [e1] at this
  have hJ : exp (t • L) (∫ s in Ioi 0, exp ((-s) • L) (Pu (Δ s))) =
      ∫ s in Ioi 0, exp ((t - s) • L) (Pu (Δ s)) := by
    rw [← ContinuousLinearMap.integral_comp_comm _ hφint, e1]
  have hI : exp (t • L) (∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s)) =
      (∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) +
        ∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Pu (Δ s)) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (cψ.intervalIntegrable 0 t), e2,
      intervalIntegral.integral_add (cf1.intervalIntegrable _ _) (cf2.intervalIntegrable _ _)]
  have hsplit := intervalIntegral.integral_interval_add_Ioi hf2int
    (hf2int.mono_set (Ioi_subset_Ioi ht))
  rw [map_add, map_neg, hJ, hI, ← hsplit]
  have hvec : -((∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Pu (Δ s))) +
      ∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s))) +
      ((∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) +
        ∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Pu (Δ s))) =
      (∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) -
        ∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s)) := by abel
  rw [hvec]
  set c := α / 2
  have hc : 0 < c := by positivity
  -- the interval part
  have hb1 : ‖∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))‖ ≤
      K * D * Real.exp (-c * t) * (1 / c) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
      (f := fun s => exp ((t - s) • L) (Ps (Δ s)))
      (g := fun s => K * D * Real.exp (-c * t) * Real.exp (-c * (t - s)))
      (Eventually.of_forall fun s hsI => by
        have hts : 0 ≤ t - s := by linarith [hsI.2]
        calc ‖exp ((t - s) • L) (Ps (Δ s))‖ ≤ K * Real.exp (-α * (t - s)) * ‖Δ s‖ :=
              hs _ hts _
          _ ≤ K * Real.exp (-α * (t - s)) * (D * Real.exp (-c * s)) :=
              mul_le_mul_of_nonneg_left (hD s hsI.1.le) (by positivity)
          _ = K * D * Real.exp (-c * t) * Real.exp (-c * (t - s)) := by
              have : Real.exp (-α * (t - s)) * Real.exp (-c * s) =
                  Real.exp (-c * t) * Real.exp (-c * (t - s)) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                simp only [c]
                ring
              calc K * Real.exp (-α * (t - s)) * (D * Real.exp (-c * s))
                  = K * D * (Real.exp (-α * (t - s)) * Real.exp (-c * s)) := by ring
                _ = _ := by rw [this]; ring)
      ((by fun_prop : Continuous fun s =>
        K * D * Real.exp (-c * t) * Real.exp (-c * (t - s))).intervalIntegrable 0 t)
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (lp_kernel_interval hc t) (by positivity)
  -- the tail part
  have hb2 : ‖∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s))‖ ≤
      K * D * Real.exp (-c * t) * (1 / α) := by
    obtain ⟨hki, hkv⟩ := lp_kernel_Ioi hα t
    have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi t))
      (f := fun s => exp ((t - s) • L) (Pu (Δ s)))
      (g := fun s => K * D * Real.exp (-c * t) * Real.exp (-α * (s - t)))
      (hki.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
        have hst : 0 ≤ s - t := by linarith [mem_Ioi.1 hs]
        have hs0 : 0 ≤ s := ht.trans (le_of_lt hs)
        have hts : t - s = -(s - t) := by ring
        rw [hts]
        calc ‖exp ((-(s - t)) • L) (Pu (Δ s))‖ ≤ K * Real.exp (-α * (s - t)) * ‖Δ s‖ :=
              hu _ hst _
          _ ≤ K * Real.exp (-α * (s - t)) * (D * Real.exp (-c * s)) :=
              mul_le_mul_of_nonneg_left (hD s hs0) (by positivity)
          _ ≤ K * Real.exp (-α * (s - t)) * (D * Real.exp (-c * t)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 ?_) hD0) (by positivity)
              nlinarith [mem_Ioi.1 hs, hc]
          _ = K * D * Real.exp (-c * t) * Real.exp (-α * (s - t)) := by ring))
    refine hle.trans ?_
    rw [integral_const_mul, hkv]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsub := norm_sub_le (∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s)))
    (∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s)))
  have hcancel : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (c * t) * ‖(∫ s in (0 : ℝ)..t, exp ((t - s) • L) (Ps (Δ s))) -
        ∫ s in Ioi t, exp ((t - s) • L) (Pu (Δ s))‖
      ≤ Real.exp (c * t) * (K * D * Real.exp (-c * t) * (1 / c) +
          K * D * Real.exp (-c * t) * (1 / α)) :=
        mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hb1 hb2)) (Real.exp_pos _).le
    _ = (Real.exp (c * t) * Real.exp (-c * t)) * (K * D * (1 / c + 1 / α)) := by ring
    _ = 3 * K * D / α := by
        rw [hcancel]
        simp only [c]
        field_simp
        ring

/-- The nonlinearity along a weighted function `w`: `N(e^{-αs/2} w(s))`. -/
noncomputable def lpG (Nt : (Fin n → ℝ) → Fin n → ℝ) (α : ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) (s : ℝ) :
    Fin n → ℝ :=
  Nt (Real.exp (-(α / 2) * s) • w s)

/-- The unstable correction `J(w) = ∫₀^∞ e^{-sL} P_u N(u(s)) ds`. -/
noncomputable def lpJ (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Nt : (Fin n → ℝ) → Fin n → ℝ)
    (α : ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) : Fin n → ℝ :=
  ∫ s in Ioi 0, exp ((-s) • L) (Pu (lpG Nt α w s))

/-- The Lyapunov–Perron operator before weighting:
`u(t) = e^{tL}(e - J(w) + ∫₀ᵗ e^{-sL} N(u(s)) ds)`. -/
noncomputable def lpCore (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Nt : (Fin n → ℝ) → Fin n → ℝ)
    (α : ℝ) (e : Fin n → ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  exp (t • L) (e - lpJ L Pu Nt α w + ∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α w s))

theorem lp_G_continuous {Nt : (Fin n → ℝ) → Fin n → ℝ} (hN : Continuous Nt) (α : ℝ)
    (w : ℝ →ᵇ (Fin n → ℝ)) : Continuous (lpG Nt α w) :=
  hN.comp ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(α / 2) * s)).smul w.continuous)

theorem lp_G_diff {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (α : ℝ)
    (w v : ℝ →ᵇ (Fin n → ℝ)) (s : ℝ) :
    ‖lpG Nt α w s - lpG Nt α v s‖ ≤ ℓ * Real.exp (-(α / 2) * s) * dist w v := by
  have h := hN.dist_le_mul (Real.exp (-(α / 2) * s) • w s) (Real.exp (-(α / 2) * s) • v s)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  have hwv : ‖w s - v s‖ ≤ dist w v := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist s
  calc ‖lpG Nt α w s - lpG Nt α v s‖
      ≤ ℓ * (Real.exp (-(α / 2) * s) * ‖w s - v s‖) := h
    _ ≤ ℓ * (Real.exp (-(α / 2) * s) * dist w v) := by gcongr
    _ = ℓ * Real.exp (-(α / 2) * s) * dist w v := by ring

theorem lp_G_zero {Nt : (Fin n → ℝ) → Fin n → ℝ} (hN0 : Nt 0 = 0) (α s : ℝ) :
    lpG Nt α 0 s = 0 := by
  simp [lpG, hN0]

theorem lp_G_bound {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt)
    (hN0 : Nt 0 = 0) (α : ℝ) (w : ℝ →ᵇ (Fin n → ℝ)) {s : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) :
    ‖lpG Nt α w s‖ ≤ ℓ * ‖w‖ := by
  have h := lp_G_diff hN α w 0 s
  rw [lp_G_zero hN0, sub_zero, dist_zero_right] at h
  have he : Real.exp (-(α / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine h.trans ?_
  have := norm_nonneg w
  have := ℓ.2
  calc (ℓ : ℝ) * Real.exp (-(α / 2) * s) * ‖w‖ = ℓ * ‖w‖ * Real.exp (-(α / 2) * s) := by ring
    _ ≤ ℓ * ‖w‖ * 1 := by gcongr
    _ = ℓ * ‖w‖ := mul_one _

theorem lp_integrable_J (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w : ℝ →ᵇ (Fin n → ℝ)) :
    IntegrableOn (fun s => exp ((-s) • L) (Pu (lpG Nt α w s))) (Ioi 0) :=
  lp_integrableOn_unstable L Pu hK hα hu (lp_G_continuous hN.continuous α w)
    (fun _ hs => lp_G_bound hN hN0 α w hs hα.le)

theorem lp_J_sub (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w v : ℝ →ᵇ (Fin n → ℝ)) :
    lpJ L Pu Nt α w - lpJ L Pu Nt α v =
      ∫ s in Ioi 0, exp ((-s) • L) (Pu (lpG Nt α w s - lpG Nt α v s)) := by
  rw [lpJ, lpJ, ← integral_sub (lp_integrable_J L Pu hK hα hu hN hN0 w)
    (lp_integrable_J L Pu hK hα hu hN hN0 v)]
  congr 1
  funext s
  rw [map_sub, map_sub]

/-- `J` is Lipschitz: `‖J(w) - J(v)‖ ≤ Kℓ‖w - v‖/α`. -/
theorem lp_J_dist (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w v : ℝ →ᵇ (Fin n → ℝ)) :
    ‖lpJ L Pu Nt α w - lpJ L Pu Nt α v‖ ≤ K * ℓ * dist w v / α := by
  rw [lp_J_sub L Pu hK hα hu hN hN0]
  obtain ⟨hki, hkv⟩ := lp_kernel_Ioi hα 0
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0))
    (f := fun s => exp ((-s) • L) (Pu (lpG Nt α w s - lpG Nt α v s)))
    (g := fun s => K * ℓ * dist w v * Real.exp (-α * (s - 0)))
    (hki.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
      have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
      have h1 := lp_G_diff hN α w v s
      have he : Real.exp (-(α / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hd := dist_nonneg (x := w) (y := v)
      have := ℓ.2
      calc ‖exp ((-s) • L) (Pu (lpG Nt α w s - lpG Nt α v s))‖
          ≤ K * Real.exp (-α * s) * ‖lpG Nt α w s - lpG Nt α v s‖ := hu s hs0 _
        _ ≤ K * Real.exp (-α * s) * (ℓ * Real.exp (-(α / 2) * s) * dist w v) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ K * Real.exp (-α * s) * (ℓ * 1 * dist w v) := by gcongr
        _ = K * ℓ * dist w v * Real.exp (-α * (s - 0)) := by ring_nf))
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, hkv]
  ring

theorem lp_J_zero (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {Nt : (Fin n → ℝ) → Fin n → ℝ}
    (hN0 : Nt 0 = 0) (α : ℝ) : lpJ L Pu Nt α 0 = 0 := by
  simp [lpJ, lp_G_zero hN0]

theorem lp_core_zero (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {Nt : (Fin n → ℝ) → Fin n → ℝ}
    (hN0 : Nt 0 = 0) (α t : ℝ) : lpCore L Pu Nt α 0 0 t = 0 := by
  simp [lpCore, lp_J_zero L Pu hN0, lp_G_zero hN0]

/-- `J(w)` lies in the unstable subspace: `P_u J(w) = J(w)`. -/
theorem lp_J_Pu (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (w : ℝ →ᵇ (Fin n → ℝ)) : Pu (lpJ L Pu Nt α w) = lpJ L Pu Nt α w := by
  rw [lpJ, ← ContinuousLinearMap.integral_comp_comm _ (lp_integrable_J L Pu hK hα hu hN hN0 w)]
  congr 1
  funext s
  rw [hcomm, hPu2]

/-- The contraction estimate: for `t ≥ 0` and `P_s(e - e') = e - e'`,
`‖e^{αt/2}(u_{e,w}(t) - u_{e',v}(t))‖ ≤ K‖e - e'‖ + 3Kℓ‖w - v‖/α`. -/
theorem lp_core_diff (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v)
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    {e e' : Fin n → ℝ} (hee : Ps (e - e') = e - e') (w v : ℝ →ᵇ (Fin n → ℝ)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖Real.exp (α / 2 * t) • lpCore L Pu Nt α e w t -
        Real.exp (α / 2 * t) • lpCore L Pu Nt α e' v t‖ ≤
      K * ‖e - e'‖ + 3 * K * ℓ * dist w v / α := by
  have hNc := hN.continuous
  set Δ := fun s => lpG Nt α w s - lpG Nt α v s with hΔdef
  have hΔc : Continuous Δ := (lp_G_continuous hNc α w).sub (lp_G_continuous hNc α v)
  have hJ := lp_J_sub L Pu hK hα hu hN hN0 w v
  have hci : ∀ z : ℝ →ᵇ (Fin n → ℝ), IntervalIntegrable
      (fun s => exp ((-s) • L) (lpG Nt α z s)) volume 0 t := fun z =>
    (((dichotomy_exp_continuous L).comp continuous_neg).clm_apply
      (lp_G_continuous hNc α z)).intervalIntegrable 0 t
  have hI : (∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α w s)) -
      (∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α v s)) =
      ∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s) := by
    rw [← intervalIntegral.integral_sub (hci w) (hci v)]
    congr 1
    funext s
    rw [map_sub]
  have hdiff : Real.exp (α / 2 * t) • lpCore L Pu Nt α e w t -
      Real.exp (α / 2 * t) • lpCore L Pu Nt α e' v t =
      Real.exp (α / 2 * t) • exp (t • L) (e - e') +
        Real.exp (α / 2 * t) • exp (t • L) (-(∫ s in Ioi 0, exp ((-s) • L) (Pu (Δ s))) +
          ∫ s in (0 : ℝ)..t, exp ((-s) • L) (Δ s)) := by
    rw [← hJ, ← hI]
    simp only [lpCore]
    rw [← smul_sub, ← map_sub, ← smul_add, ← map_add]
    congr 2
    abel
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hs t ht (e - e')
    rw [hee] at h1
    have h2 : Real.exp (α / 2 * t) * Real.exp (-α * t) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    have := norm_nonneg (e - e')
    calc Real.exp (α / 2 * t) * ‖exp (t • L) (e - e')‖
        ≤ Real.exp (α / 2 * t) * (K * Real.exp (-α * t) * ‖e - e'‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = K * ‖e - e'‖ * (Real.exp (α / 2 * t) * Real.exp (-α * t)) := by ring
      _ ≤ K * ‖e - e'‖ * 1 := by gcongr
      _ = K * ‖e - e'‖ := mul_one _
  · have h := lp_key_estimate L Ps Pu hK hα hsum hs hu hΔc (D := ℓ * dist w v)
      (by positivity) (fun s _ => by
        have := lp_G_diff hN α w v s
        calc ‖Δ s‖ ≤ ℓ * Real.exp (-(α / 2) * s) * dist w v := this
          _ = ℓ * dist w v * Real.exp (-(α / 2) * s) := by ring) ht
    refine h.trans (le_of_eq ?_)
    ring

/-- Variation of constants: `u = lpCore` satisfies `u̇ = Lu + N(e^{-αt/2} w(t))`. -/
theorem lp_core_hasDerivAt (L Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    {Nt : (Fin n → ℝ) → Fin n → ℝ} (hNc : Continuous Nt) {α : ℝ} (e : Fin n → ℝ)
    (w : ℝ →ᵇ (Fin n → ℝ)) (t : ℝ) :
    HasDerivAt (lpCore L Pu Nt α e w) (L (lpCore L Pu Nt α e w t) + lpG Nt α w t) t := by
  have hψc : Continuous fun s => exp ((-s) • L) (lpG Nt α w s) :=
    ((dichotomy_exp_continuous L).comp continuous_neg).clm_apply (lp_G_continuous hNc α w)
  have hI := intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable 0 t)
    (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt
  have hc := hI.const_add (e - lpJ L Pu Nt α w)
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
  have h := hE.clm_apply hc
  have hfun : lpCore L Pu Nt α e w = fun t => exp (t • L) (e - lpJ L Pu Nt α w +
      ∫ s in (0 : ℝ)..t, exp ((-s) • L) (lpG Nt α w s)) := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  rw [dichotomy_exp_neg_cancel]
  rfl

/-- Acemoglu, Theorem 7.19, MS p. 295, analytic core (Lyapunov–Perron): under an exponential
dichotomy for `L` (constants `K, α`), for a globally `ℓ`-Lipschitz `N` with `N 0 = 0` and
`3Kℓ/α ≤ 1/2`, there is a continuous `h` with `h 0 = 0` and values in the range of `P_u`, such that
for every `e = P_s e` the system `u̇ = Lu + N(u)` has a solution on `[0, ∞)` with
`u(0) = e + h(e)`, `u(t) → 0`, and `‖u(t)‖ ≤ 2K‖e‖`. -/
theorem lyapunovPerron_stable (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, Continuous h ∧ h 0 = 0 ∧ (∀ v, Pu (h v) = h v) ∧
      ∀ e, Ps e = e → ∃ u : ℝ → Fin n → ℝ, u 0 = e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * K * ‖e‖ := by
  have hNc : Continuous Nt := hN.continuous
  have hcoreC : ∀ e w, Continuous (lpCore L Pu Nt α e w) := fun e w =>
    continuous_iff_continuousAt.2 fun t => (lp_core_hasDerivAt L Pu hNc e w t).continuousAt
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hΦex : ∀ (e : Fin n → ℝ) (w : ℝ →ᵇ (Fin n → ℝ)), ∃ Φ : ℝ →ᵇ (Fin n → ℝ), ∀ t,
      Φ t = Real.exp (α / 2 * max t 0) • lpCore L Pu Nt α (Ps e) w (max t 0) := by
    intro e w
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (((by fun_prop : Continuous fun t : ℝ => Real.exp (α / 2 * t)).comp hmax).smul
        ((hcoreC _ w).comp hmax)) (K * ‖Ps e‖ + 3 * K * ℓ * ‖w‖ / α) (fun t => ?_),
      fun t => rfl⟩
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := 0)
      (by rw [sub_zero, hPs2]) w 0 (le_max_right t 0)
    rw [lp_core_zero L Pu hN0, smul_zero, sub_zero, sub_zero, dist_zero_right] at h
    exact h
  choose Φ hΦ using hΦex
  have hcon : ∀ e, ContractingWith (1 / 2) (Φ e) := by
    intro e
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [hΦ, hΦ, dist_eq_norm]
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e)
      (by rw [sub_self, map_zero]) w v (le_max_right t 0)
    rw [sub_self, norm_zero, mul_zero, zero_add] at h
    refine h.trans ?_
    have e1 : 3 * K * ℓ * dist w v / α = (3 * K * ℓ / α) * dist w v := by ring
    rw [e1]
    push_cast
    exact mul_le_mul_of_nonneg_right hℓ dist_nonneg
  have hfix : ∀ e, ∃ w, Function.IsFixedPt (Φ e) w := fun e =>
    ⟨_, (hcon e).fixedPoint_isFixedPt⟩
  choose W hW using hfix
  have hWd : ∀ e e', dist (W e) (W e') ≤ 2 * K * ‖Ps e - Ps e'‖ := by
    intro e e'
    have h := (hcon e).dist_fixedPoint_fixedPoint_of_dist_le' (Φ e') (hW e) (hW e')
      (C := K * ‖Ps e - Ps e'‖) (fun z => by
        rw [BoundedContinuousFunction.dist_le (by positivity)]
        intro t
        rw [hΦ, hΦ, dist_eq_norm]
        have := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e')
          (by rw [map_sub, hPs2, hPs2]) z z (le_max_right t 0)
        rwa [dist_self, mul_zero, zero_div, add_zero] at this)
    refine h.trans (le_of_eq ?_)
    norm_num
    ring
  have hΦ0 : Function.IsFixedPt (Φ 0) 0 := by
    change Φ 0 0 = 0
    ext t
    rw [hΦ, map_zero, lp_core_zero L Pu hN0, smul_zero]
    rfl
  have hW0 : W 0 = 0 := (hcon 0).fixedPoint_unique' (hW 0) hΦ0
  set h : (Fin n → ℝ) → Fin n → ℝ := fun v => -lpJ L Pu Nt α (W v) with hhdef
  have hC : 0 ≤ K * ℓ / α * (2 * K) * ‖Ps‖ := by positivity
  have hlip : ∀ v v', dist (h v) (h v') ≤ (K * ℓ / α * (2 * K) * ‖Ps‖) * dist v v' := by
    intro v v'
    have h1 : dist (h v) (h v') = ‖lpJ L Pu Nt α (W v) - lpJ L Pu Nt α (W v')‖ := by
      rw [dist_eq_norm, hhdef]
      simp only
      rw [neg_sub_neg, norm_sub_rev]
    have h2 := lp_J_dist L Pu hK hα hu hN hN0 (W v) (W v')
    have h3 := hWd v v'
    have h4 : ‖Ps v - Ps v'‖ ≤ ‖Ps‖ * dist v v' := by
      rw [← map_sub, dist_eq_norm]
      exact Ps.le_opNorm _
    rw [h1]
    refine h2.trans ?_
    have hKl : 0 ≤ K * ℓ / α := by positivity
    calc K * ℓ * dist (W v) (W v') / α = (K * ℓ / α) * dist (W v) (W v') := by ring
      _ ≤ (K * ℓ / α) * (2 * K * ‖Ps v - Ps v'‖) := mul_le_mul_of_nonneg_left h3 hKl
      _ ≤ (K * ℓ / α) * (2 * K * (‖Ps‖ * dist v v')) := by gcongr
      _ = _ := by ring
  have hcont : Continuous h :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K * ℓ / α * (2 * K) * ‖Ps‖))
      fun v v' => by rw [Real.coe_toNNReal _ hC]; exact hlip v v').continuous
  refine ⟨h, hcont, by simp [hhdef, hW0, lp_J_zero L Pu hN0], fun v => by
    rw [hhdef]
    simp only [map_neg]
    rw [lp_J_Pu L Pu hK hα hPu2 hcomm hu hN hN0], fun e he => ?_⟩
  set u := lpCore L Pu Nt α e (W e) with hudef
  have hfixt : ∀ t, 0 ≤ t → W e t = Real.exp (α / 2 * t) • u t := by
    intro t ht
    have h1 := congrArg (fun f : ℝ →ᵇ (Fin n → ℝ) => f t) (hW e)
    rw [← h1, hΦ, max_eq_left ht, he]
  have hinv : ∀ t, 0 ≤ t → u t = Real.exp (-(α / 2) * t) • W e t := by
    intro t ht
    rw [hfixt t ht, smul_smul, ← Real.exp_add]
    have : -(α / 2) * t + α / 2 * t = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hGu : ∀ s, 0 ≤ s → lpG Nt α (W e) s = Nt (u s) := by
    intro s hs
    rw [lpG, hinv s hs]
  have hWe : ‖W e‖ ≤ 2 * K * ‖e‖ := by
    have := hWd e 0
    rwa [hW0, dist_zero_right, map_zero, sub_zero, he] at this
  have hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ Real.exp (-(α / 2) * t) * ‖W e‖ := by
    intro t ht
    rw [hinv t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ t)
      (Real.exp_pos _).le
  refine ⟨u, ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [hudef, lpCore, zero_smul, NormedSpace.exp_zero, intervalIntegral.integral_same,
      add_zero, hhdef]
    rw [sub_eq_add_neg]
    rfl
  · have := lp_core_hasDerivAt L Pu hNc (α := α) e (W e) t
    rwa [hGu t ht] at this
  · refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hbd t ht) ?_
    have h1 : Tendsto (fun t : ℝ => -(α / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖W e‖
  · refine (hbd t ht).trans ?_
    have he1 : Real.exp (-(α / 2) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-(α / 2) * t) * ‖W e‖ ≤ 1 * ‖W e‖ :=
          mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
      _ ≤ 2 * K * ‖e‖ := by rw [one_mul]; exact hWe

end LyapunovPerron

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The stable manifold theorem for hyperbolic flows (Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295: proof of
`StableManifoldStatement n` for every `n` (the statement of `LinearSaddle`, unchanged).

Write `G(x* + u) = Au + N(u)` with `A = DG(x*)`. Continuity of `DG` makes `N` Lipschitz with a
small constant `ℓ` on a small closed ball (mean value inequality); composing with the
coordinatewise clamp onto the ball (`existUniq_retract_pi`) makes it globally `ℓ`-Lipschitz. The
exponential dichotomy of `A` (`exponential_dichotomy`) and the Lyapunov–Perron fixed point
(`lyapunovPerron_stable`) give, for every `e` in the stable subspace `E`, a solution from
`x* + e + h(e)` that converges to `x*` and stays in the ball (where the clamp is inactive) when
`e` is small. Uniqueness of solutions on `[0, ∞)` follows from Grönwall on compact intervals,
since `G` is `C¹` and hence Lipschitz on every ball (`stableManifold_unique_of_C1`).

* `stableManifold_unique_of_C1`: uniqueness forward in time for `C¹` fields.
* `theorem_7_19`: `StableManifoldStatement n` (no hypothesis left).
* `theorem_7_19_conclusion`: the conclusion for given `G, DG, x*`; `stableManifoldStatement_holds`.
* `theorem_7_19_saddle2`: the planar saddle case (`det DG(x*) < 0`, `m = 1`), with the instance
  `theorem_7_19_saddle2_instance`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations
open scoped NNReal

section StableManifoldFlows

variable {n : ℕ}

/-- Forward uniqueness for a `C¹` field on `ℝⁿ`: two solutions of `ẋ = G(x)` on `[0, ∞)` with the
same initial value agree on `[0, ∞)` (on `[0, t]` both stay in a ball, where `G` is Lipschitz). -/
theorem stableManifold_unique_of_C1 {G : (Fin n → ℝ) → Fin n → ℝ}
    {DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDGc : Continuous DG) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t)
    (h0 : y 0 = x 0) {t : ℝ} (ht : 0 ≤ t) : y t = x t := by
  have hxc : ContinuousOn x (Icc 0 t) := fun s hs => (hx s hs.1).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 t) := fun s hs => (hy s hs.1).continuousAt.continuousWithinAt
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set R := max C1 C2
  set X : Set (Fin n → ℝ) := Metric.closedBall 0 R
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn
    hDGc.continuousOn
  set M' := max M 0
  have hlip : LipschitzOnWith (Real.toNNReal M') G X :=
    (convex_closedBall (0 : Fin n → ℝ) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z _ => (hG z).hasFDerivWithinAt) (fun z hz => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hM z hz).trans (le_max_left _ _))
  have hmemx : ∀ s ∈ Icc 0 t, x s ∈ X := fun s hs =>
    mem_closedBall_zero_iff.2 ((hC1 s hs).trans (le_max_left _ _))
  have hmemy : ∀ s ∈ Icc 0 t, y s ∈ X := fun s hs =>
    mem_closedBall_zero_iff.2 ((hC2 s hs).trans (le_max_right _ _))
  have hX : IsIVPSolutionOn (fun z (_ : ℝ) => G z) X (x 0) 0 (Icc 0 t) x :=
    ⟨rfl, fun s hs => ⟨(hx s hs.1).hasDerivWithinAt, hmemx s hs⟩⟩
  have hY : IsIVPSolutionOn (fun z (_ : ℝ) => G z) X (x 0) 0 (Icc 0 t) y :=
    ⟨h0, fun s hs => ⟨(hy s hs.1).hasDerivWithinAt, hmemy s hs⟩⟩
  exact (existUniq_eqOn ⟨le_rfl, ht⟩ (fun _ _ => hlip) hX hY ⟨ht, le_rfl⟩).symm

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for flows), for given data:
if `G` is `C¹` on `ℝⁿ`, `G(x*) = 0` and `DG(x*)` is hyperbolic with `m` eigenvalues of negative
real part, then `StableManifoldConclusion G x* m` holds. `E` is the stable subspace of `DG(x*)`,
`F` the unstable one, `h` the Lyapunov–Perron graph map, `B` a small open ball around `x*`. -/
theorem theorem_7_19_conclusion (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) :
    StableManifoldConclusion G xs
      (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) := by
  set A := LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hAdef
  set L := matrixCLM A
  have hL : L = DG xs := by
    ext1 v
    change A *ᵥ v = DG xs v
    rw [hAdef, LinearMap.toMatrix'_mulVec]
    rfl
  obtain ⟨Ps, Pu, K, α, hK, hα, hsum, hPsE, hPuF, hPsId, hPuId, hcomm, hs, hu⟩ :=
    exponential_dichotomy A hA
  have hPs2 : ∀ v, Ps (Ps v) = Ps v := fun v => hPsId _ (hPsE v)
  have hPu2 : ∀ v, Pu (Pu v) = Pu v := fun v => hPuId _ (hPuF v)
  have hPsPu : ∀ v, Ps (Pu v) = 0 := fun v => by
    have := hsum (Pu v)
    rw [hPu2] at this
    simpa using this
  -- the small Lipschitz constant
  set ℓr : ℝ := α / (6 * K)
  have hℓr : 0 < ℓr := by positivity
  set ℓ : ℝ≥0 := Real.toNNReal ℓr
  have hℓc : (ℓ : ℝ) = ℓr := Real.coe_toNNReal _ hℓr.le
  have hℓ : 3 * K * ℓ / α ≤ 1 / 2 := by
    rw [hℓc]
    simp only [ℓr]
    field_simp
    norm_num
  -- the nonlinearity and its small Lipschitz constant on a ball
  set N : (Fin n → ℝ) → Fin n → ℝ := fun u => G (xs + u) - L u
  have hNd : ∀ u, HasFDerivAt N (DG (xs + u) - L) u := by
    intro u
    have h1 := (hG (xs + u)).comp u ((hasFDerivAt_id u).const_add xs)
    exact (h1.sub L.hasFDerivAt).congr_fderiv (by simp)
  obtain ⟨δ0, hδ0, hδ0b⟩ := Metric.continuousAt_iff.1 (hDGc.continuousAt (x := xs)) ℓr hℓr
  set r := δ0 / 2
  have hr : 0 < r := by positivity
  have hNlip : ∀ a ∈ Metric.closedBall (0 : Fin n → ℝ) r, ∀ b ∈ Metric.closedBall 0 r,
      ‖N b - N a‖ ≤ ℓr * ‖b - a‖ := by
    intro a ha b hb
    refine (convex_closedBall (0 : Fin n → ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hNd z).hasFDerivWithinAt) (fun z hz => ?_) ha hb
    have hz' : dist (xs + z) xs < δ0 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have := mem_closedBall_zero_iff.1 hz
      have hrd : r = δ0 / 2 := rfl
      linarith
    rw [hL, ← dist_eq_norm]
    exact (hδ0b hz').le
  obtain ⟨ρ, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin n → ℝ) r hr.le
  set Nt : (Fin n → ℝ) → Fin n → ℝ := fun u => N (ρ u)
  have hNt : LipschitzWith ℓ Nt := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, hℓc]
    have h1 := hNlip (ρ b) (hρmem b) (ρ a) (hρmem a)
    have h2 := hρ.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hℓr.le)
  have hNt0 : Nt 0 = 0 := by
    simp only [Nt, N]
    rw [hρid 0 (Metric.mem_closedBall_self hr.le), add_zero, hxs, map_zero, sub_zero]
  obtain ⟨h, hcont, h0, hPuh, hsol⟩ := lyapunovPerron_stable L Ps Pu hK hα hsum hPs2 hPu2 hcomm
    hs hu hNt hNt0 hℓ
  -- the neighbourhood
  set δ := r / (2 * K * (‖Ps‖ + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨Metric.ball xs δ, saddleStableSpace A, saddleStableSpace (-A), h, Metric.isOpen_ball,
    Metric.mem_ball_self hδ, by rw [saddle_finrank_real, saddle_finrank_complex],
    (dichotomy_isCompl A hA).disjoint, hcont, h0, fun e => hPuh e ▸ hPuF (h e),
    fun e heE hB => ?_⟩
  have he : Ps e = e := hPsId e heE
  have hsmall : 2 * K * ‖e‖ ≤ r := by
    have h1 : Ps (e + h e) = e := by rw [map_add, he, ← hPuh e, hPsPu, add_zero]
    have h2 : ‖e + h e‖ < δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left] at hB
      exact hB
    have h3 : ‖e‖ ≤ ‖Ps‖ * δ := by
      calc ‖e‖ = ‖Ps (e + h e)‖ := by rw [h1]
        _ ≤ ‖Ps‖ * ‖e + h e‖ := Ps.le_opNorm _
        _ ≤ ‖Ps‖ * δ := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
    have h4 : 2 * K * (‖Ps‖ * δ) ≤ r := by
      have hP := norm_nonneg Ps
      have : 2 * K * ((‖Ps‖ + 1) * δ) = r := by
        simp only [δ]
        field_simp
      nlinarith
    nlinarith
  obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol e he
  have hGu : ∀ t, 0 ≤ t → L (u t) + Nt (u t) = G (xs + u t) := by
    intro t ht
    have hmem : u t ∈ Metric.closedBall (0 : Fin n → ℝ) r :=
      mem_closedBall_zero_iff.2 ((hub t ht).trans hsmall)
    simp only [Nt, N]
    rw [hρid _ hmem]
    abel
  have hx : ∀ t, 0 ≤ t → HasDerivAt (fun t => xs + u t) (G (xs + u t)) t := fun t ht => by
    rw [← hGu t ht]
    exact (hud t ht).const_add xs
  refine ⟨fun t => xs + u t, by beta_reduce; rw [hu0, add_assoc], hx, ?_, ?_⟩
  · simpa using hulim.const_add xs
  · intro y hy0 hy t ht
    refine stableManifold_unique_of_C1 hG hDGc hx hy ?_ ht
    rw [hy0, hu0, add_assoc]

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for hyperbolic `C¹` flows on
`ℝⁿ`), proved in general: `StableManifoldStatement n` holds for every `n`. -/
theorem theorem_7_19 : StableManifoldStatement n :=
  fun G DG xs hG hDGc hxs hA => theorem_7_19_conclusion G DG xs hG hDGc hxs hA

/-- `StableManifoldStatement` (programme decision 6) holds: alias of `theorem_7_19`. -/
theorem stableManifoldStatement_holds (n : ℕ) : StableManifoldStatement n :=
  theorem_7_19

/-- Acemoglu, Theorem 7.19, MS p. 295, planar saddle case (as used in §7.8 and Exercise 7.24): for
`C¹` `G : ℝ² → ℝ²` with `G(x*) = 0` and `det DG(x*) < 0`, a one-dimensional stable manifold
through `x*` exists (`StableManifoldConclusion G x* 1`). -/
theorem theorem_7_19_saddle2 (G : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (DG : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (xs : Fin 2 → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hdet : (LinearMap.toMatrix' (DG xs : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det < 0) :
    StableManifoldConclusion G xs 1 := by
  have h := theorem_7_19_conclusion G DG xs hG hDGc hxs (saddle2_hyperbolic _ hdet)
  rwa [saddle2_stableEigenCount _ hdet] at h

/-- Non-vacuity of `theorem_7_19_saddle2`: its hypotheses hold for the nonlinear system
`stableManifoldExampleG` (`ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²`) at `x* = 0`, so the general theorem
reproves `theorem_7_19_example` (without the explicit parabola). -/
theorem theorem_7_19_saddle2_instance : StableManifoldConclusion stableManifoldExampleG 0 1 := by
  obtain ⟨hd, hc, h0, -, -⟩ := theorem_7_19_example_instance
  refine theorem_7_19_saddle2 _ _ 0 hd hc h0 ?_
  have e : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
    simp [stableManifoldExampleDG]
  rw [e, saddle_toMatrix'_matrixCLM, Matrix.det_fin_two]
  norm_num

end StableManifoldFlows

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Sensitivity of a controlled ODE to its control (tool for Theorems 7.2, 7.6)

Analytic machinery behind the fixed-endpoint necessary conditions of Acemoglu, *Introduction to
Modern Economic Growth*, §7.1–§7.2 (MS pp. 264–272). For a state equation `ż = G(t, z, u)` on
`[0, T]` with `G` continuously differentiable in `(z, u)` (derivative jointly continuous in
`(t, z, u)`), a reference solution `(ẑ, û)` with `û` continuous, and a finite-dimensional family
of control perturbations `u_ε(t) = û(t) + V(t) ε` (`V` continuous, `ε ∈ P`):

* `sensitivity_uniform_near`: a continuous map is uniformly continuous near a compact set.
* `sensitivity_tube`: uniform strict linearisation of `G` in a tube around the reference path.
* `sensitivity_retract_coef`, `sensitivity_retract`: the radial retraction onto a closed ball is
  `2`-Lipschitz in any normed space.
* `sensitivity_exists`: existence on `[0, T]` of a solution of `ẇ = H(t, w)`, `w(0) = 0`, for a
  field Lipschitz on a ball whose Grönwall bound stays in the ball (Picard–Lindelöf applied to
  the field truncated by the radial retraction).
* `sensitivity_linear_exists`: the linearised (variational) equation
  `Ξ̇ = D G(t, ẑ, û) ∘ (Ξ, V)`, `Ξ(0) = 0`, in the operator space `P →L Z`.
* `sensitivity_hasStrictFDerivAt`: the perturbed state `z_ε` exists on `[0, T]` for small `ε`,
  `z_0 = ẑ`, and `ε ↦ z_ε(T)` is strictly differentiable at `0` with derivative `Ξ(T)`.
* `sensitivity_linear_backward`: a linear equation `ż = B(t) z + c(t)` with a terminal value.
* `sensitivity_globalize`: a function `C¹` on `[a, b]` (one-sided derivatives at the ends) agrees
  on `[a, b]` with a function `C¹` on all of `ℝ`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology Metric Acemoglu.DifferentialEquations
open scoped NNReal

section ControlSensitivity

variable {Z U P : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A map continuous at every point of a compact set `K` is uniformly continuous near `K`:
`h b` is close to `h a` whenever `a ∈ K` and `b` is close to `a`. -/
theorem sensitivity_uniform_near {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : Set α} (hK : IsCompact K) {h : α → β} (hc : ∀ a ∈ K, ContinuousAt h a) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ K, ∀ b, dist a b < δ → dist (h a) (h b) < ε := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt h hc (Metric.dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun a ha b hab => hsub hab ha⟩

/-- Uniform strict linearisation in a tube: if `G(t, ·)` has derivative `DG(t, ·)`, jointly
continuous in `(t, p)`, then along a path `P̂` continuous on a compact `S`, for every `ω > 0`
there is `δ > 0` with `‖G(t,p) − G(t,q) − DG(t, P̂ t)(p − q)‖ ≤ ω ‖p − q‖` for `p, q` within
`δ` of `P̂ t`. -/
theorem sensitivity_tube {G : ℝ → Z × U → Z} {DG : ℝ → Z × U → (Z × U →L[ℝ] Z)}
    (hG : ∀ t p, HasFDerivAt (G t) (DG t p) p)
    (hDG : Continuous fun q : ℝ × (Z × U) => DG q.1 q.2) {S : Set ℝ} (hS : IsCompact S)
    {Ph : ℝ → Z × U} (hP : ContinuousOn Ph S) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ t ∈ S, ∀ p q : Z × U, ‖p - Ph t‖ ≤ δ → ‖q - Ph t‖ ≤ δ →
      ‖G t p - G t q - DG t (Ph t) (p - q)‖ ≤ ω * ‖p - q‖ := by
  have hK : IsCompact ((fun t => (t, Ph t)) '' S) :=
    hS.image_of_continuousOn (continuousOn_id.prodMk hP)
  obtain ⟨δ, hδ, hu⟩ := sensitivity_uniform_near hK
    (h := fun q : ℝ × (Z × U) => DG q.1 q.2) (fun _ _ => hDG.continuousAt) hω
  refine ⟨δ / 2, half_pos hδ, fun t ht p q hp hq => ?_⟩
  have hball : ∀ z ∈ closedBall (Ph t) (δ / 2), ‖DG t z - DG t (Ph t)‖ ≤ ω := by
    intro z hz
    rw [mem_closedBall] at hz
    have hd : dist (t, Ph t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, dist_comm]
      exact max_lt hδ (by linarith)
    have := hu (t, Ph t) ⟨t, ht, rfl⟩ (t, z) hd
    rw [dist_eq_norm] at this
    rw [norm_sub_rev]
    exact this.le
  exact (convex_closedBall (Ph t) (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := G t) (fun z _ => (hG t z).hasFDerivWithinAt) hball
    (by rw [mem_closedBall, dist_eq_norm]; exact hq)
    (by rw [mem_closedBall, dist_eq_norm]; exact hp)

/-- The coefficient `c(a) = min 1 (ρ / a)` of the radial retraction satisfies
`|c(A) − c(B)| B ≤ |A − B|` for `A, B ≥ 0`. -/
theorem sensitivity_retract_coef {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |min 1 (ρ / A) - min 1 (ρ / B)| * B ≤ |A - B| := by
  rcases hA.eq_or_lt with rfl | hA'
  · have h1 : 0 ≤ min 1 (ρ / B) := le_min zero_le_one (div_nonneg hρ.le hB)
    have h2 : min 1 (ρ / B) ≤ 1 := min_le_left _ _
    rw [div_zero, min_eq_right zero_le_one, zero_sub, abs_neg, abs_of_nonneg h1, zero_sub,
      abs_neg, abs_of_nonneg hB]
    nlinarith
  rcases hB.eq_or_lt with rfl | hB'
  · simp
  rcases le_or_gt A ρ with hAρ | hAρ <;> rcases le_or_gt B ρ with hBρ | hBρ
  · rw [min_eq_left ((one_le_div hA').2 hAρ), min_eq_left ((one_le_div hB').2 hBρ)]
    simp
  · rw [min_eq_left ((one_le_div hA').2 hAρ), min_eq_right ((div_le_one hB').2 hBρ.le)]
    have h : ρ / B * B = ρ := div_mul_cancel₀ ρ hB'.ne'
    have h1 : ρ / B ≤ 1 := (div_le_one hB').2 hBρ.le
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), sub_mul, one_mul, h]
    linarith
  · rw [min_eq_right ((div_le_one hA').2 hAρ.le), min_eq_left ((one_le_div hB').2 hBρ)]
    have h1 : ρ / A ≤ 1 := (div_le_one hA').2 hAρ.le
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    have h2 : ρ / A * A = ρ := div_mul_cancel₀ ρ hA'.ne'
    have h3 : 0 ≤ (1 - ρ / A) := by linarith
    nlinarith
  · rw [min_eq_right ((div_le_one hA').2 hAρ.le), min_eq_right ((div_le_one hB').2 hBρ.le)]
    have h : (ρ / A - ρ / B) * B = ρ / A * (B - A) := by field_simp
    have h' : |ρ / A - ρ / B| * B = |(ρ / A - ρ / B) * B| := by rw [abs_mul, abs_of_pos hB']
    rw [h', h, abs_mul, abs_of_pos (div_pos hρ hA'), abs_sub_comm]
    have h1 : ρ / A ≤ 1 := (div_le_one hA').2 hAρ.le
    nlinarith [abs_nonneg (A - B)]

/-- The radial retraction `w ↦ min 1 (ρ / ‖w‖) • w` onto the closed ball of radius `ρ > 0`: it is
`2`-Lipschitz, lands in the ball, does not increase norms and fixes the ball. -/
theorem sensitivity_retract {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R : Z → Z, (∀ w w', ‖R w - R w'‖ ≤ 2 * ‖w - w'‖) ∧ (∀ w, ‖R w‖ ≤ ρ) ∧
      (∀ w, ‖R w‖ ≤ ‖w‖) ∧ ∀ w, ‖w‖ ≤ ρ → R w = w := by
  have hc0 : ∀ w : Z, 0 ≤ min 1 (ρ / ‖w‖) := fun w =>
    le_min zero_le_one (div_nonneg hρ.le (norm_nonneg w))
  have hc1 : ∀ w : Z, min 1 (ρ / ‖w‖) ≤ 1 := fun w => min_le_left _ _
  have hn : ∀ w : Z, ‖min 1 (ρ / ‖w‖) • w‖ = min 1 (ρ / ‖w‖) * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 w)]
  refine ⟨fun w => min 1 (ρ / ‖w‖) • w, fun w w' => ?_, fun w => ?_, fun w => ?_, fun w hw => ?_⟩
  · have heq : min 1 (ρ / ‖w‖) • w - min 1 (ρ / ‖w'‖) • w' =
        min 1 (ρ / ‖w‖) • (w - w') + (min 1 (ρ / ‖w‖) - min 1 (ρ / ‖w'‖)) • w' := by
      rw [smul_sub, sub_smul]; abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc0 w)]
    have h1 := sensitivity_retract_coef hρ (norm_nonneg w) (norm_nonneg w')
    have h2 := abs_norm_sub_norm_le w w'
    have h3 : min 1 (ρ / ‖w‖) * ‖w - w'‖ ≤ ‖w - w'‖ := by
      nlinarith [hc1 w, norm_nonneg (w - w')]
    linarith
  · rw [hn]
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; simp [hρ.le]
    · calc min 1 (ρ / ‖w‖) * ‖w‖ ≤ ρ / ‖w‖ * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
        _ = ρ := div_mul_cancel₀ ρ h.ne'
  · rw [hn]
    nlinarith [hc1 w, norm_nonneg w]
  · rcases (norm_nonneg w).eq_or_lt with h | h
    · change min 1 (ρ / ‖w‖) • w = w
      rw [norm_eq_zero.1 h.symm, smul_zero]
    · change min 1 (ρ / ‖w‖) • w = w
      rw [min_eq_left ((one_le_div h).2 hw), one_smul]

/-- Existence on `[0, T]` for `ẇ = H(t, w)`, `w(0) = 0`, when `H(t, ·)` is `K`-Lipschitz on the
closed ball of radius `ρ`, continuous in `t`, `‖H(t, 0)‖ ≤ β`, and the Grönwall bound
`gronwallBound 0 K β T` is `< ρ`; the solution obeys the Grönwall bound (so it stays in the
ball). Proof: Picard–Lindelöf for the field truncated by the radial retraction. -/
theorem sensitivity_exists [CompleteSpace Z] {H : ℝ → Z → Z} {T ρ K β : ℝ} (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hc : ∀ w, ‖w‖ ≤ ρ → ContinuousOn (fun t => H t w) (Icc 0 T))
    (hl : ∀ t ∈ Icc 0 T, ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖H t w - H t w'‖ ≤ K * ‖w - w'‖)
    (h0 : ∀ t ∈ Icc 0 T, ‖H t 0‖ ≤ β) (hsmall : gronwallBound 0 K β T < ρ) :
    ∃ w : ℝ → Z, w 0 = 0 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt w (H t (w t)) (Icc 0 T) t ∧ ‖w t‖ ≤ gronwallBound 0 K β t := by
  obtain ⟨R, hRl, hRρ, hRn, hRfix⟩ := sensitivity_retract (Z := Z) hρ
  have hFl : ∀ t ∈ Icc 0 T, ∀ w w', ‖H t (R w) - H t (R w')‖ ≤ 2 * K * ‖w - w'‖ :=
    fun t ht w w' => (hl t ht _ _ (hRρ w) (hRρ w')).trans
      (by nlinarith [hRl w w', norm_nonneg (R w - R w')])
  have hFb : ∀ t ∈ Icc 0 T, ∀ w, ‖H t (R w)‖ ≤ K * ‖R w‖ + β := by
    intro t ht w
    have h1 := hl t ht (R w) 0 (hRρ w) (by simpa using hρ.le)
    rw [sub_zero] at h1
    have h2 := norm_sub_norm_le (H t (R w)) (H t 0)
    linarith [h0 t ht]
  set L : ℝ≥0 := ⟨K * ρ + β, by positivity⟩ with hL
  set a : ℝ≥0 := ⟨(K * ρ + β) * T, by positivity⟩ with ha
  have hPL : IsPicardLindelof (fun t w => H t (R w)) (tmin := 0) (tmax := T)
      ⟨0, le_rfl, hT⟩ 0 a 0 L ⟨2 * K, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun w _ => hc (R w) (hRρ w), fun t ht w _ => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun w _ w' _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact hFl t ht w w'
    · refine (hFb t ht w).trans ?_
      change K * ‖R w‖ + β ≤ K * ρ + β
      nlinarith [hRρ w]
    · change (K * ρ + β) * max (T - 0) (0 - 0) ≤ (K * ρ + β) * T - 0
      rw [max_eq_left (by linarith), sub_zero, sub_zero]
  obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0) (α := α)
    (v := fun t => H t (R (α t))) hαd hα0 (K := K) (M := β) fun t ht => by
      rw [sub_zero]
      exact (hFb t ht (α t)).trans (by nlinarith [hRn (α t)])
  have hin : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ gronwallBound 0 K β t := fun t ht => by
    simpa using hbd t ht
  refine ⟨α, hα0, fun t ht => ⟨?_, hin t ht⟩⟩
  have hle : ‖α t‖ ≤ ρ := ((hin t ht).trans (gronwallBound_mono le_rfl hβ hK ht.2)).trans
    hsmall.le
  have := hαd t ht
  rwa [hRfix (α t) hle] at this

/-- The linearised (variational) equation in operator form: for `A(t) : Z × U →L Z` and
`V(t) : P →L U` continuous on `[0, T]` there is `Ξ : ℝ → (P →L Z)` with `Ξ(0) = 0` and
`Ξ̇ = A(t) ∘ (Ξ, V(t))` on `[0, T]` (Acemoglu's linearised state, (7.4), for a whole family of
variations at once). -/
theorem sensitivity_linear_exists [CompleteSpace Z] {A : ℝ → Z × U →L[ℝ] Z}
    {V : ℝ → P →L[ℝ] U} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hV : ContinuousOn V (Icc 0 T)) :
    ∃ Ξ : ℝ → P →L[ℝ] Z, Ξ 0 = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Ξ ((A t).comp ((Ξ t).prod (V t))) (Icc 0 T) t := by
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨BV, hBV⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  set K := max KA 0
  have hK : 0 ≤ K := le_max_right _ _
  set B := max BV 0
  have hB : 0 ≤ B := le_max_right _ _
  have hAb : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K := fun t ht => (hKA t ht).trans (le_max_left _ _)
  have hVb : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ B := fun t ht => (hBV t ht).trans (le_max_left _ _)
  have hprod : ∀ (X : P →L[ℝ] Z) (Y : P →L[ℝ] U), ‖X.prod Y‖ = max ‖X‖ ‖Y‖ := fun X Y =>
    ContinuousLinearMap.opNorm_prod X Y
  have hg0 : 0 ≤ gronwallBound 0 K (K * B) T := by
    have := gronwallBound_mono le_rfl (by positivity : 0 ≤ K * B) hK hT
    rwa [gronwallBound_x0] at this
  obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := P →L[ℝ] Z)
    (H := fun t X => (A t).comp (X.prod (V t))) (ρ := gronwallBound 0 K (K * B) T + 1)
    (K := K) (β := K * B) hT (by linarith) hK (by positivity)
    (fun X _ => hA.clm_comp
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
        (continuousOn_const.prodMk hV)))
    (fun t ht X X' _ _ => by
      have heq : (A t).comp (X.prod (V t)) - (A t).comp (X'.prod (V t)) =
          (A t).comp ((X - X').prod 0) := by
        ext e
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, zero_apply]
        rw [← (A t).map_sub, Prod.mk_sub_mk, sub_self]
      rw [heq]
      refine ((A t).opNorm_comp_le _).trans ?_
      rw [hprod, norm_zero, max_eq_left (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hAb t ht) (norm_nonneg _))
    (fun t ht => by
      refine ((A t).opNorm_comp_le _).trans ?_
      rw [hprod, norm_zero, max_eq_right (norm_nonneg _)]
      exact mul_le_mul (hAb t ht) (hVb t ht) (norm_nonneg _) hK)
    (by linarith)
  exact ⟨w, hw0, fun t ht => (hw t ht).1⟩

/-- **Sensitivity of the state to the control** (strict differentiability of the endpoint map).
Let `ż = G(t, z, u)` with `G(t, ·)` differentiable, `G` and its derivative `DG` jointly
continuous, `(ẑ, û)` a solution on `[0, T]` with `û` continuous, and `u_ε(t) = û(t) + V(t) ε`
(`V` continuous, `ε ∈ P`). Then there are states `z_ε` (`sol ε`) with `z_ε(0) = ẑ(0)` solving
the perturbed equation on `[0, T]` for all small `ε`, `z_0 = ẑ` on `[0, T]`, and
`ε ↦ z_ε(T)` is strictly differentiable at `0` with derivative `Ξ(T)`, where `Ξ` solves the
linearised equation `Ξ̇ = DG(t, ẑ, û) ∘ (Ξ, V)`, `Ξ(0) = 0`. -/
theorem sensitivity_hasStrictFDerivAt [CompleteSpace Z] {G : ℝ → Z × U → Z}
    {DG : ℝ → Z × U → (Z × U →L[ℝ] Z)} (hG : ∀ t p, HasFDerivAt (G t) (DG t p) p)
    (hGc : Continuous fun q : ℝ × (Z × U) => G q.1 q.2)
    (hDG : Continuous fun q : ℝ × (Z × U) => DG q.1 q.2) {T : ℝ} (hT : 0 ≤ T)
    {zh : ℝ → Z} {uh : ℝ → U}
    (hzh : ∀ t ∈ Icc 0 T, HasDerivWithinAt zh (G t (zh t, uh t)) (Icc 0 T) t)
    (huh : ContinuousOn uh (Icc 0 T)) {V : ℝ → P →L[ℝ] U} (hV : ContinuousOn V (Icc 0 T)) :
    ∃ (sol : P → ℝ → Z) (Ξ : ℝ → P →L[ℝ] Z), Ξ 0 = 0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Ξ ((DG t (zh t, uh t)).comp ((Ξ t).prod (V t)))
        (Icc 0 T) t) ∧
      (∀ᶠ ε in 𝓝 0, sol ε 0 = zh 0 ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (sol ε) (G t (sol ε t, uh t + V t ε)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, sol 0 t = zh t) ∧ HasStrictFDerivAt (fun ε => sol ε T) (Ξ T) 0 := by
  classical
  set S := Icc (0 : ℝ) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hzc : ContinuousOn zh S := fun t ht => (hzh t ht).continuousWithinAt
  have hPc : ContinuousOn (fun t => (zh t, uh t)) S := hzc.prodMk huh
  have hAc : ContinuousOn (fun t => DG t (zh t, uh t)) S :=
    hDG.comp_continuousOn (continuousOn_id.prodMk hPc)
  obtain ⟨K1, hK1⟩ := hS.exists_bound_of_continuousOn hAc
  obtain ⟨B1, hB1⟩ := hS.exists_bound_of_continuousOn hV
  set K := max K1 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hKb : ∀ t ∈ S, ‖DG t (zh t, uh t)‖ ≤ K := fun t ht =>
    (hK1 t ht).trans (le_max_left _ _)
  set Bv := max B1 0 with hBvdef
  have hBv : 0 ≤ Bv := le_max_right _ _
  have hVb : ∀ t ∈ S, ‖V t‖ ≤ Bv := fun t ht => (hB1 t ht).trans (le_max_left _ _)
  have hVe : ∀ t ∈ S, ∀ ε : P, ‖V t ε‖ ≤ Bv * ‖ε‖ := fun t ht ε =>
    ((V t).le_opNorm ε).trans (mul_le_mul_of_nonneg_right (hVb t ht) (norm_nonneg ε))
  have hAe : ∀ t ∈ S, ∀ p : Z × U, ‖DG t (zh t, uh t) p‖ ≤ K * ‖p‖ := fun t ht p =>
    ((DG t (zh t, uh t)).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (hKb t ht) (norm_nonneg p))
  obtain ⟨δ₀, hδ₀, htube⟩ := sensitivity_tube hG hDG hS hPc one_pos
  set M := K + 1 with hMdef
  have hM : 0 ≤ M := by positivity
  have hlip : ∀ t ∈ S, ∀ p q : Z × U, ‖p - (zh t, uh t)‖ ≤ δ₀ → ‖q - (zh t, uh t)‖ ≤ δ₀ →
      ‖G t p - G t q‖ ≤ M * ‖p - q‖ := by
    intro t ht p q hp hq
    have h1 := htube t ht p q hp hq
    have h2 := hAe t ht (p - q)
    have h3 := norm_sub_norm_le (G t p - G t q) (DG t (zh t, uh t) (p - q))
    rw [hMdef]
    linarith
  have hpn : ∀ (a : Z) (b : U), ‖(a, b)‖ = max ‖a‖ ‖b‖ := fun a b => rfl
  set Γ := gronwallBound 0 M 1 T with hΓdef
  have hΓt : ∀ t ∈ S, gronwallBound 0 M 1 t ≤ Γ := fun t ht =>
    gronwallBound_mono le_rfl zero_le_one hM ht.2
  have hΓ : 0 ≤ Γ := by
    have := hΓt 0 ⟨le_rfl, hT⟩
    rwa [gronwallBound_x0] at this
  set C₁ := M * Bv * Γ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set r₀ := δ₀ / (2 * (C₁ + Bv + 1)) with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  have hr₀C : ∀ ε : P, ‖ε‖ < r₀ → (C₁ + Bv) * ‖ε‖ < δ₀ / 2 := by
    intro ε hε
    rw [hr₀def, lt_div_iff₀ (by positivity)] at hε
    nlinarith [norm_nonneg ε]
  have hVsmall : ∀ ε : P, ‖ε‖ < r₀ → ∀ t ∈ S, ‖V t ε‖ ≤ δ₀ / 2 := fun ε hε t ht =>
    (hVe t ht ε).trans (by nlinarith [hr₀C ε hε, norm_nonneg ε])
  -- solutions of the perturbed equation in the tube
  set Good : P → (ℝ → Z) → Prop := fun ε w => w 0 = zh 0 ∧
    (∀ t ∈ S, HasDerivWithinAt w (G t (w t, uh t + V t ε)) S t) ∧
    ∀ t ∈ S, ‖w t - zh t‖ ≤ δ₀ / 2 with hGood
  have hex : ∀ ε : P, ‖ε‖ < r₀ → ∃ w, Good ε w := by
    intro ε hε
    have hCε := hr₀C ε hε
    have hmem : ∀ t ∈ S, ∀ w : Z, ‖w‖ ≤ δ₀ / 2 →
        ‖(zh t + w, uh t + V t ε) - (zh t, uh t)‖ ≤ δ₀ := by
      intro t ht w hw
      rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, hpn]
      exact max_le (by linarith) (by linarith [hVsmall ε hε t ht])
    have hgb : gronwallBound 0 M (M * (Bv * ‖ε‖)) T < δ₀ / 2 := by
      rw [variational_gronwallBound_linear]
      have : M * (Bv * ‖ε‖) * Γ = C₁ * ‖ε‖ := by rw [hC₁]; ring
      rw [← hΓdef, this]
      nlinarith [norm_nonneg ε]
    obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := Z)
      (H := fun t w => G t (zh t + w, uh t + V t ε) - G t (zh t, uh t)) (ρ := δ₀ / 2) (K := M)
      (β := M * (Bv * ‖ε‖)) hT (half_pos hδ₀) hM (by positivity)
      (fun w _ => (hGc.comp_continuousOn (continuousOn_id.prodMk
        ((hzc.add continuousOn_const).prodMk (huh.add (hV.clm_apply continuousOn_const))))).sub
        (hGc.comp_continuousOn (continuousOn_id.prodMk hPc)))
      (fun t ht w w' hw hw' => by
        rw [sub_sub_sub_cancel_right]
        refine (hlip t ht _ _ (hmem t ht w hw) (hmem t ht w' hw')).trans (le_of_eq ?_)
        rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, sub_self, hpn, norm_zero,
          max_eq_left (norm_nonneg _)])
      (fun t ht => by
        refine (hlip t ht _ _ (hmem t ht 0 (by rw [norm_zero]; exact (half_pos hδ₀).le))
          (by rw [sub_self, norm_zero]; exact hδ₀.le)).trans ?_
        rw [Prod.mk_sub_mk, add_zero, sub_self, add_sub_cancel_left, hpn, norm_zero,
          max_eq_right (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hVe t ht ε) hM)
      hgb
    refine ⟨fun t => zh t + w t, by simp [hw0], fun t ht => ?_, fun t ht => ?_⟩
    · have := (hzh t ht).add (hw t ht).1
      rwa [add_sub_cancel] at this
    · rw [add_sub_cancel_left]
      exact ((hw t ht).2.trans (gronwallBound_mono le_rfl (by positivity) hM ht.2)).trans
        hgb.le
  set sol : P → ℝ → Z := fun ε => if h : ∃ w, Good ε w then h.choose else zh with hsol
  have hsolG : ∀ ε : P, ‖ε‖ < r₀ → Good ε (sol ε) := by
    intro ε hε
    have h := hex ε hε
    simp only [hsol, h, ↓reduceDIte]
    exact h.choose_spec
  clear_value sol
  -- two solutions in the tube are Lipschitz in the parameter
  have hdiff : ∀ ε ε' : P, ‖ε‖ < r₀ → ‖ε'‖ < r₀ → ∀ w w', Good ε w → Good ε' w' →
      ∀ t ∈ S, ‖w t - w' t‖ ≤ C₁ * ‖ε - ε'‖ := by
    intro ε ε' hε hε' w w' hw hw' t ht
    have hmem : ∀ (e : P) (v : ℝ → Z), ‖e‖ < r₀ → Good e v → ∀ t ∈ S,
        ‖(v t, uh t + V t e) - (zh t, uh t)‖ ≤ δ₀ := by
      intro e v he hv t ht
      rw [Prod.mk_sub_mk, add_sub_cancel_left, hpn]
      exact max_le ((hv.2.2 t ht).trans (by linarith)) ((hVsmall e he t ht).trans (by linarith))
    have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0)
      (α := fun t => w t - w' t)
      (v := fun t => G t (w t, uh t + V t ε) - G t (w' t, uh t + V t ε'))
      (K := M) (M := M * (Bv * ‖ε - ε'‖))
      (fun t ht => (hw.2.1 t ht).sub (hw'.2.1 t ht)) (by simp [hw.1, hw'.1])
      (fun t ht => by
        rw [sub_zero]
        refine (hlip t ht _ _ (hmem ε w hε hw t ht) (hmem ε' w' hε' hw' t ht)).trans ?_
        rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← map_sub, hpn]
        have h1 := hVe t ht (ε - ε')
        have hmax : max ‖w t - w' t‖ ‖V t (ε - ε')‖ ≤ ‖w t - w' t‖ + Bv * ‖ε - ε'‖ :=
          max_le (by nlinarith [norm_nonneg (ε - ε')]) (by linarith [norm_nonneg (w t - w' t)])
        nlinarith)
    have h := hbd t ht
    rw [sub_zero, sub_zero, variational_gronwallBound_linear] at h
    refine h.trans ?_
    have h2 := hΓt t ht
    have h3 : 0 ≤ M * (Bv * ‖ε - ε'‖) := by positivity
    calc M * (Bv * ‖ε - ε'‖) * gronwallBound 0 M 1 t ≤ M * (Bv * ‖ε - ε'‖) * Γ :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = C₁ * ‖ε - ε'‖ := by rw [hC₁]; ring
  have hzG : Good 0 zh := ⟨rfl, fun t ht => by simpa using hzh t ht, fun t _ => by
    rw [sub_self, norm_zero]; exact (half_pos hδ₀).le⟩
  have h0r : ‖(0 : P)‖ < r₀ := by simpa using hr₀
  have hsol0 : ∀ t ∈ S, sol 0 t = zh t := fun t ht => by
    have h := hdiff 0 0 h0r h0r (sol 0) zh (hsolG 0 h0r) hzG t ht
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  obtain ⟨Ξ, hΞ0, hΞ⟩ := sensitivity_linear_exists (P := P) hT hAc hV
  refine ⟨sol, Ξ, hΞ0, hΞ, ?_, hsol0, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : P) hr₀] with ε hε
    rw [mem_ball_zero_iff] at hε
    exact ⟨(hsolG ε hε).1, (hsolG ε hε).2.1⟩
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set ΓK := gronwallBound 0 K 1 T with hΓKdef
  have hΓK : 0 ≤ ΓK := by
    have := gronwallBound_mono le_rfl zero_le_one hK hT
    rwa [gronwallBound_x0] at this
  set C₂ := C₁ + Bv with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set ω := c / (C₂ * ΓK + 1) with hωdef
  have hω : 0 < ω := by positivity
  have hωc : ω * C₂ * ΓK ≤ c := by
    have : ω * (C₂ * ΓK + 1) = c := div_mul_cancel₀ c (by positivity)
    nlinarith
  obtain ⟨δω, hδω, htω⟩ := sensitivity_tube hG hDG hS hPc hω
  set r := min r₀ (δω / (C₂ + 1)) with hrdef
  have hr : 0 < r := lt_min hr₀ (by positivity)
  filter_upwards [Metric.ball_mem_nhds ((0 : P), (0 : P)) hr] with p hp
  obtain ⟨ε, ε'⟩ := p
  simp only [mem_ball, Prod.dist_eq, dist_zero_right] at hp
  have hε : ‖ε‖ < r := (le_max_left _ _).trans_lt hp
  have hε' : ‖ε'‖ < r := (le_max_right _ _).trans_lt hp
  have hεr₀ : ‖ε‖ < r₀ := hε.trans_le (min_le_left _ _)
  have hεr₀' : ‖ε'‖ < r₀ := hε'.trans_le (min_le_left _ _)
  have hsmallω : ∀ e : P, ‖e‖ < r → C₂ * ‖e‖ ≤ δω := by
    intro e he
    have h1 : ‖e‖ < δω / (C₂ + 1) := he.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg e]
  have hGε := hsolG ε hεr₀
  have hGε' := hsolG ε' hεr₀'
  have hmemω : ∀ e : P, ‖e‖ < r → ∀ t ∈ S,
      ‖(sol e t, uh t + V t e) - (zh t, uh t)‖ ≤ δω := by
    intro e he t ht
    have hc1 := hdiff e 0 (he.trans_le (min_le_left _ _)) h0r (sol e) zh
      (hsolG e (he.trans_le (min_le_left _ _))) hzG t ht
    rw [sub_zero] at hc1
    rw [Prod.mk_sub_mk, add_sub_cancel_left, hpn]
    have h2 := hVe t ht e
    have h3 := hsmallω e he
    have h4 : 0 ≤ Bv * ‖e‖ := by positivity
    have h5 : 0 ≤ C₁ * ‖e‖ := by positivity
    have h6 : C₂ * ‖e‖ = C₁ * ‖e‖ + Bv * ‖e‖ := by rw [hC₂]; ring
    exact max_le (by linarith) (by linarith)
  have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0)
    (α := fun t => sol ε t - sol ε' t - Ξ t (ε - ε'))
    (v := fun t => G t (sol ε t, uh t + V t ε) - G t (sol ε' t, uh t + V t ε') -
      (DG t (zh t, uh t)).comp ((Ξ t).prod (V t)) (ε - ε'))
    (K := K) (M := ω * (C₂ * ‖ε - ε'‖))
    (fun t ht => ((hGε.2.1 t ht).sub (hGε'.2.1 t ht)).sub (by
      simpa using (hΞ t ht).clm_apply (hasDerivWithinAt_const t S (ε - ε'))))
    (by simp [hGε.1, hGε'.1, hΞ0])
    (fun t ht => by
      rw [sub_zero]
      set pε : Z × U := (sol ε t, uh t + V t ε) with hpε
      set pε' : Z × U := (sol ε' t, uh t + V t ε') with hpε'
      set D := sol ε t - sol ε' t - Ξ t (ε - ε') with hD
      have hq : pε - pε' - (D, 0) = ((Ξ t).prod (V t)) (ε - ε') := by
        refine Prod.ext ?_ ?_
        · simp only [hpε, hpε', hD, Prod.fst_sub, ContinuousLinearMap.prod_apply, map_sub]
          abel
        · simp only [hpε, hpε', Prod.snd_sub, ContinuousLinearMap.prod_apply, map_sub, sub_zero]
          abel
      have hsplit : G t pε - G t pε' - (DG t (zh t, uh t)).comp ((Ξ t).prod (V t)) (ε - ε') =
          (G t pε - G t pε' - DG t (zh t, uh t) (pε - pε')) + DG t (zh t, uh t) (D, 0) := by
        rw [ContinuousLinearMap.comp_apply, ← hq, map_sub]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h1 := htω t ht pε pε' (hmemω ε hε t ht) (hmemω ε' hε' t ht)
      have h2 := hAe t ht (D, 0)
      rw [hpn, norm_zero, max_eq_left (norm_nonneg _)] at h2
      have hpp : ‖pε - pε'‖ ≤ C₂ * ‖ε - ε'‖ := by
        rw [hpε, hpε', Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← map_sub, hpn]
        have h3 := hdiff ε ε' hεr₀ hεr₀' (sol ε) (sol ε') hGε hGε' t ht
        have h4 := hVe t ht (ε - ε')
        have h5 : 0 ≤ Bv * ‖ε - ε'‖ := by positivity
        have h6 : 0 ≤ C₁ * ‖ε - ε'‖ := by positivity
        have h7 : C₂ * ‖ε - ε'‖ = C₁ * ‖ε - ε'‖ + Bv * ‖ε - ε'‖ := by rw [hC₂]; ring
        exact max_le (by linarith) (by linarith)
      have h5 : ω * ‖pε - pε'‖ ≤ ω * (C₂ * ‖ε - ε'‖) := mul_le_mul_of_nonneg_left hpp hω.le
      linarith)
  have h := hbd T ⟨hT, le_rfl⟩
  rw [sub_zero, sub_zero, variational_gronwallBound_linear, ← hΓKdef] at h
  change ‖sol ε T - sol ε' T - Ξ T (ε - ε')‖ ≤ c * ‖ε - ε'‖
  refine h.trans ?_
  have : ω * (C₂ * ‖ε - ε'‖) * ΓK = (ω * C₂ * ΓK) * ‖ε - ε'‖ := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hωc (norm_nonneg _)

/-- A function with one-sided derivatives on `[a, b]` and continuous derivative there agrees on
`[a, b]` with a function that is `C¹` on all of `ℝ` (the derivative extended constantly outside
`[a, b]`, then integrated). -/
theorem sensitivity_globalize [CompleteSpace Z] {a b : ℝ} (hab : a ≤ b) {l l' : ℝ → Z}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt l (l' t) (Icc a b) t)
    (hc : ContinuousOn l' (Icc a b)) :
    ∃ L L' : ℝ → Z, Continuous L' ∧ (∀ t, HasDerivAt L (L' t) t) ∧
      ∀ t ∈ Icc a b, L t = l t ∧ L' t = l' t := by
  set c : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ) with hcdef
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ t, c t ∈ Icc a b := fun t => (projIcc a b hab t).2
  have hL'c : Continuous (fun t => l' (c t)) := hc.comp_continuous hcc hcm
  have hct : ∀ s ∈ Icc a b, c s = s := fun s hs => by simp [hcdef, projIcc_of_mem hab hs]
  refine ⟨fun t => l a + ∫ s in a..t, l' (c s), fun t => l' (c t), hL'c,
    fun t => (hL'c.integral_hasStrictDerivAt a t).hasDerivAt.const_add (l a),
    fun t ht => ⟨?_, by simp only; rw [hct t ht]⟩⟩
  have hlc : ContinuousOn l (Icc a t) := fun s hs =>
    ((hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hlc
    (fun s hs => ((hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have hcongr : ∫ s in a..t, l' (c s) = ∫ s in a..t, l' s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      rw [hct s ⟨hs.1, hs.2.trans ht.2⟩]
  simp only
  rw [hcongr, hftc]
  abel

/-- A backward linear equation: for `B(t) : Z →L Z` and `c(t)` continuous on `[0, T]` and any
terminal value `z_T`, there is `z` with `z(T) = z_T` and `ż = B(t) z + c(t)` on `[0, T]` (by
time reversal and `sensitivity_exists`). -/
theorem sensitivity_linear_backward [CompleteSpace Z] {B : ℝ → Z →L[ℝ] Z} {c : ℝ → Z} {T : ℝ}
    (hT : 0 ≤ T) (hB : ContinuousOn B (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T)) (zT : Z) :
    ∃ z : ℝ → Z, z T = zT ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt z (B t (z t) + c t) (Icc 0 T) t := by
  have hmaps : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev : ContinuousOn (fun s : ℝ => T - s) (Icc 0 T) := continuousOn_const.sub continuousOn_id
  obtain ⟨KB, hKB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set K := max KB 0
  have hK : 0 ≤ K := le_max_right _ _
  set C := max Cc 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBb : ∀ s ∈ Icc 0 T, ‖B (T - s)‖ ≤ K := fun s hs =>
    (hKB _ (hmaps hs)).trans (le_max_left _ _)
  have hcb : ∀ s ∈ Icc 0 T, ‖c (T - s)‖ ≤ C := fun s hs =>
    (hCc _ (hmaps hs)).trans (le_max_left _ _)
  have hg0 : 0 ≤ gronwallBound 0 K (K * ‖zT‖ + C) T := by
    have := gronwallBound_mono le_rfl (by positivity : 0 ≤ K * ‖zT‖ + C) hK hT
    rwa [gronwallBound_x0] at this
  obtain ⟨w, hw0, hw⟩ := sensitivity_exists (Z := Z)
    (H := fun s w => -(B (T - s) (zT + w) + c (T - s)))
    (ρ := gronwallBound 0 K (K * ‖zT‖ + C) T + 1) (K := K) (β := K * ‖zT‖ + C) hT
    (by linarith) hK (by positivity)
    (fun w _ => (((hB.comp hrev hmaps).clm_apply continuousOn_const).add
      (hc.comp hrev hmaps)).neg)
    (fun s hs w w' _ _ => by
      have heq : -(B (T - s) (zT + w) + c (T - s)) - -(B (T - s) (zT + w') + c (T - s)) =
          -(B (T - s) (w - w')) := by rw [map_sub, map_add, map_add]; abel
      rw [heq, norm_neg]
      exact ((B (T - s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBb s hs) (norm_nonneg _)))
    (fun s hs => by
      rw [add_zero, norm_neg]
      refine (norm_add_le _ _).trans ?_
      have := ((B (T - s)).le_opNorm zT).trans
        (mul_le_mul_of_nonneg_right (hBb s hs) (norm_nonneg zT))
      linarith [hcb s hs])
    (by linarith)
  refine ⟨fun t => zT + w (T - t), by simp [hw0], fun t ht => ?_⟩
  have hh : HasDerivWithinAt (fun t : ℝ => T - t) (-1) (Icc 0 T) t := by
    simpa using ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
  have hcomp := ((hw (T - t) (hmaps ht)).1.scomp t hh hmaps).const_add zT
  refine hcomp.congr_deriv ?_
  rw [sub_sub_cancel, neg_smul, one_smul, neg_neg]

end ControlSensitivity

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Fixed-endpoint necessary conditions with `λ₀`: Theorems 7.2 and 7.6 proved

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.2 (MS p. 265), Theorem 7.6
(MS p. 272) and Exercises 7.5, 7.10, in the corrected (Fritz John / Pontryagin) form with an
abnormal multiplier `λ₀ ∈ {0, 1}` (`theorem_7_2_conclusion`, `theorem_7_6_conclusion`).

The proof is a Fritz John argument with continuous control variations only.
* `fritzJohn_C1`: `f(t, ·, ·)` differentiable with derivative jointly continuous in `(t, x, y)`;
  instances `fritzJohn_C1_of_variational` (the scalar `variational_C1` of §7.1) and
  `fritzJohn_C1_of_contDiff` (`C¹` in `(t, x, y)`, as in Theorem 7.6).
* `fritzJohn_costate_operator`: the costate operator `Λ(t) : ℝ × E →L E`,
  `Λ(t)(λ₀, ν) = λ(t)` solving the adjoint equation `λ̇ = −(λ₀ ∇ₓf + D_x g* λ)` with
  `λ(t₁) = ν`, linear in `(λ₀, ν)`.
* `fritzJohn_fixedEndpoint`: the general vector theorem. The control is perturbed by
  `ŷ + V(t) ℓ`, `ℓ ∈ ℝ × E`, where `V(t) ℓ` is the gradient in `y` of `λ₀ f + ⟪λ, g⟫` along the
  costate of `ℓ`. By `sensitivity_hasStrictFDerivAt` the map `ℓ ↦ (W, x(t₁))` is strictly
  differentiable with derivative `Q`, and the costate gives the Gram identity
  `⟨ℓ, Q e⟩ = ∫ ⟪V ℓ, V e⟫`. If `Q` is onto, the inverse function theorem
  (`HasStrictFDerivAt.map_nhds_eq_of_surj`) yields a continuous competitor with the same endpoint
  and a higher payoff; otherwise some `ℓ ≠ 0` annihilates the range of `Q`, so `∫ ‖V ℓ‖² = 0`,
  i.e. `D_y(λ₀ f + ⟪λ, g⟫) = 0` on `[0, t₁]`.
* `theorem_7_6_statement_holds` (Theorem 7.6 corrected, Exercise 7.10) and
  `theorem_7_2_statement_holds` (Theorem 7.2 corrected, Exercise 7.5).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology Metric MeasureTheory InnerProductSpace

section FritzJohn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `f : ℝ → E → F → W` is continuously differentiable in `(x, y)` with derivative `Df`:
`f(t, ·, ·)` has Fréchet derivative `Df t p` at every `p`, and `f`, `Df` are jointly continuous
in `(t, x, y)` (the regularity of §7.1–§7.2; no differentiability in `t` is needed). -/
def fritzJohn_C1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → E → F → W)
    (Df : ℝ → E × F → (E × F →L[ℝ] W)) : Prop :=
  (∀ t p, HasFDerivAt (fun q : E × F => f t q.1 q.2) (Df t p) p) ∧
    Continuous (fun q : ℝ × (E × F) => f q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × (E × F) => Df q.1 q.2)

/-- The costate operator: for `a(t) : E →L ℝ` and `A(t) : E →L E` continuous on `[0, T]` there
is `Λ(t) : ℝ × E →L E` with `Λ(T)(λ₀, ν) = ν` and
`⟪Λ̇(t) ℓ, u⟫ = −(ℓ₁ a(t) u + ⟪Λ(t) ℓ, A(t) u⟫)`, i.e. `t ↦ Λ(t)(λ₀, ν)` is the costate solving
`λ̇ = −(λ₀ a + A* λ)`, `λ(T) = ν`. -/
theorem fritzJohn_costate_operator {a : ℝ → E →L[ℝ] ℝ} {A : ℝ → E →L[ℝ] E} {T : ℝ}
    (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T)) :
    ∃ Λ Λ' : ℝ → (ℝ × E →L[ℝ] E), Λ T = ContinuousLinearMap.snd ℝ ℝ E ∧
      ContinuousOn Λ (Icc 0 T) ∧ ContinuousOn Λ' (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Λ (Λ' t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ∀ (ℓ : ℝ × E) (u : E),
        inner ℝ (Λ' t ℓ) u = -(ℓ.1 * a t u + inner ℝ (Λ t ℓ) (A t u)) := by
  have hB : ContinuousOn (fun t => -(ContinuousLinearMap.compL ℝ (ℝ × E) E E
      (ContinuousLinearMap.adjoint (A t)))) (Icc 0 T) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E E).continuous.comp_continuousOn
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_continuousOn
        hA)).neg
  have hc : ContinuousOn (fun t => -(ContinuousLinearMap.smulRightL ℝ (ℝ × E) E
      (ContinuousLinearMap.fst ℝ ℝ E) ((toDual ℝ E).symm (a t)))) (Icc 0 T) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn
        ((toDual ℝ E).symm.continuous.comp_continuousOn ha)).neg
  obtain ⟨Λ, hΛT, hΛ⟩ := sensitivity_linear_backward hT hB hc (ContinuousLinearMap.snd ℝ ℝ E)
  have hΛc : ContinuousOn Λ (Icc 0 T) := fun t ht => (hΛ t ht).continuousWithinAt
  refine ⟨Λ, _, hΛT, hΛc, (hB.clm_apply hΛc).add hc, hΛ, fun t _ ℓ u => ?_⟩
  simp [inner_add_left, inner_neg_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply]

/-- **Fixed-endpoint necessary conditions with an abnormal multiplier** (vector form; Acemoglu,
Theorems 7.2 and 7.6 corrected). For `f, g` continuously differentiable in `(x, y)`
(`fritzJohn_C1`) and an optimal uniformly interior continuous control of the fixed-endpoint
problem, there are `λ₀ ∈ {0, 1}` and a `C¹` costate `λ`, with `λ₀ = 1` or `λ(t₁) ≠ 0`, such
that `D_y(λ₀ f + ⟪λ, g⟫) = 0` and `⟪λ̇, u⟫ = −D_x(λ₀ f + ⟪λ, g⟫) u` along `(x̂, ŷ)`. -/
theorem fritzJohn_fixedEndpoint {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    {Df : ℝ → E × F → (E × F →L[ℝ] ℝ)} {Dg : ℝ → E × F → (E × F →L[ℝ] E)}
    (hf : fritzJohn_C1 f Df) (hg : fritzJohn_C1 g Dg) {Y : ℝ → Set F} {x0 x1 : E} {t1 : ℝ}
    (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F}
    (had : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) :
    ∃ (lam0 : ℝ) (lam lam' : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 = 1 ∨ lam t1 ≠ 0) ∧
      Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, ∀ v : F,
        lam0 * Df t (xh t, yh t) (0, v) + inner ℝ (lam t) (Dg t (xh t, yh t) (0, v)) = 0) ∧
      (∀ t ∈ Icc 0 t1, ∀ u : E,
        lam0 * Df t (xh t, yh t) (u, 0) + inner ℝ (lam t) (Dg t (xh t, yh t) (u, 0)) =
          -inner ℝ (lam' t) u) := by
  classical
  obtain ⟨hfd, hfc, hDfc⟩ := hf
  obtain ⟨hgd, hgc, hDgc⟩ := hg
  obtain ⟨⟨hx0, hxd, -⟩, hx1⟩ := had
  obtain ⟨r, hr, hball⟩ := hint
  set S := Icc (0 : ℝ) t1 with hSdef
  have hT : 0 ≤ t1 := ht1.le
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hpc : ContinuousOn (fun t => (xh t, yh t)) S := hxc.prodMk hyc
  have hDfp : ContinuousOn (fun t => Df t (xh t, yh t)) S :=
    hDfc.comp_continuousOn (continuousOn_id.prodMk hpc)
  have hDgp : ContinuousOn (fun t => Dg t (xh t, yh t)) S :=
    hDgc.comp_continuousOn (continuousOn_id.prodMk hpc)
  set a : ℝ → E →L[ℝ] ℝ := fun t => (Df t (xh t, yh t)).comp (ContinuousLinearMap.inl ℝ E F)
    with hadef
  set A : ℝ → E →L[ℝ] E := fun t => (Dg t (xh t, yh t)).comp (ContinuousLinearMap.inl ℝ E F)
    with hAdef
  set b : ℝ → F →L[ℝ] ℝ := fun t => (Df t (xh t, yh t)).comp (ContinuousLinearMap.inr ℝ E F)
    with hbdef
  set B : ℝ → F →L[ℝ] E := fun t => (Dg t (xh t, yh t)).comp (ContinuousLinearMap.inr ℝ E F)
    with hBdef
  have hsplitf : ∀ t (u : E) (v : F), Df t (xh t, yh t) (u, v) = a t u + b t v := by
    intro t u v
    rw [hadef, hbdef]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hsplitg : ∀ t (u : E) (v : F), Dg t (xh t, yh t) (u, v) = A t u + B t v := by
    intro t u v
    rw [hAdef, hBdef]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have ha : ContinuousOn a S := hDfp.clm_comp continuousOn_const
  have hA : ContinuousOn A S := hDgp.clm_comp continuousOn_const
  have hb : ContinuousOn b S := hDfp.clm_comp continuousOn_const
  have hB : ContinuousOn B S := hDgp.clm_comp continuousOn_const
  obtain ⟨Λ, Λ', hΛT, hΛc, hΛ'c, hΛd, hΛkey⟩ := fritzJohn_costate_operator hT ha hA
  -- the gradient variations
  set V : ℝ → (ℝ × E) →L[ℝ] F := fun t =>
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) F (ContinuousLinearMap.fst ℝ ℝ E)
      ((toDual ℝ F).symm (b t)) + (ContinuousLinearMap.adjoint (B t)).comp (Λ t) with hVdef
  have hV : ContinuousOn V S :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) F
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn
        ((toDual ℝ F).symm.continuous.comp_continuousOn hb)).add
    ((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.comp_continuousOn
      hB)).clm_comp hΛc)
  have hVinner : ∀ t (ℓ : ℝ × E) (w : F),
      inner ℝ (V t ℓ) w = ℓ.1 * b t w + inner ℝ (Λ t ℓ) (B t w) := by
    intro t ℓ w
    simp [hVdef, inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      toDual_symm_apply]
  -- the augmented system `z = (w, x)`, `ẇ = f`, `ẋ = g`
  set Lp : (ℝ × E) × F →L[ℝ] E × F :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) F)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × E) F) with hLp
  set G : ℝ → (ℝ × E) × F → ℝ × E := fun t q => (f t q.1.2 q.2, g t q.1.2 q.2) with hGdef
  set DG : ℝ → (ℝ × E) × F → ((ℝ × E) × F →L[ℝ] ℝ × E) := fun t q =>
    ((Df t (q.1.2, q.2)).comp Lp).prod ((Dg t (q.1.2, q.2)).comp Lp) with hDGdef
  have hLq : ∀ q : (ℝ × E) × F, Lp q = (q.1.2, q.2) := fun q => rfl
  have hG : ∀ t q, HasFDerivAt (G t) (DG t q) q := fun t q => by
    have h1 := (hfd t (Lp q)).comp q Lp.hasFDerivAt
    have h2 := (hgd t (Lp q)).comp q Lp.hasFDerivAt
    rw [hLq] at h1 h2
    exact h1.prodMk h2
  have hm : Continuous fun q : ℝ × ((ℝ × E) × F) => (q.1, (q.2.1.2, q.2.2)) := by fun_prop
  have hGc : Continuous fun q : ℝ × ((ℝ × E) × F) => G q.1 q.2 :=
    (hfc.comp hm).prodMk (hgc.comp hm)
  have hDGc : Continuous fun q : ℝ × ((ℝ × E) × F) => DG q.1 q.2 :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (((hDfc.comp hm).clm_comp continuous_const).prodMk ((hDgc.comp hm).clm_comp
        continuous_const))
  -- the reference augmented path
  set c : ℝ → ℝ := fun t => (projIcc 0 t1 hT t : ℝ) with hcdef
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ t, c t ∈ S := fun t => (projIcc 0 t1 hT t).2
  have hct : ∀ t ∈ S, c t = t := fun t ht => by simp [hcdef, projIcc_of_mem hT ht]
  have hfp : ContinuousOn (fun t => f t (xh t) (yh t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk hpc)
  set φ : ℝ → ℝ := fun s => f (c s) (xh (c s)) (yh (c s)) with hφdef
  have hφc : Continuous φ := hfp.comp_continuous hcc hcm
  set zh : ℝ → ℝ × E := fun t => (∫ s in (0 : ℝ)..t, φ s, xh t) with hzhdef
  have hzh : ∀ t ∈ S, HasDerivWithinAt zh (G t (zh t, yh t)) S t := by
    intro t ht
    have h := ((hφc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := S)).prodMk
      (hxd t ht)
    refine h.congr_deriv ?_
    simp only [hGdef, hzhdef, hφdef, hct t ht]
  have hW : finiteHorizon_W f t1 xh yh = (zh t1).1 := by
    simp only [finiteHorizon_W, hzhdef]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    simp only [hφdef, hct s hs]
  obtain ⟨sol, Ξ, hΞ0, hΞ, hev, hsol0, hstrict⟩ :=
    sensitivity_hasStrictFDerivAt (P := ℝ × E) hG hGc hDGc hT hzh hyc hV
  -- the Gram identity `⟨ℓ, Q e⟩ = ∫ ⟪V ℓ, V e⟫`
  have hDGe : ∀ t (e : ℝ × E) (v : F), DG t (zh t, yh t) (Ξ t e, v) =
      (a t (Ξ t e).2 + b t v, A t (Ξ t e).2 + B t v) := by
    intro t e v
    rw [← hsplitf, ← hsplitg]
    rfl
  have hpair : ∀ ℓ e : ℝ × E, ℓ.1 * (Ξ t1 e).1 + inner ℝ ℓ.2 (Ξ t1 e).2 =
      ∫ t in (0 : ℝ)..t1, inner ℝ (V t ℓ) (V t e) := by
    intro ℓ e
    have hΞe : ∀ t ∈ S, HasDerivWithinAt (fun t => Ξ t e)
        (DG t (zh t, yh t) (Ξ t e, V t e)) S t := fun t ht => by
      simpa using (hΞ t ht).clm_apply (hasDerivWithinAt_const t S e)
    have hΛℓ : ∀ t ∈ S, HasDerivWithinAt (fun t => Λ t ℓ) (Λ' t ℓ) S t := fun t ht => by
      simpa using (hΛd t ht).clm_apply (hasDerivWithinAt_const t S ℓ)
    have hφ2 : ∀ t ∈ S, HasDerivWithinAt
        (fun t => ℓ.1 * (Ξ t e).1 + inner ℝ (Λ t ℓ) (Ξ t e).2)
        (inner ℝ (V t ℓ) (V t e)) S t := by
      intro t ht
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t
        (hΞe t ht)).const_mul ℓ.1
      have h2 := (hΛℓ t ht).inner ℝ
        ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t (hΞe t ht))
      refine (h1.add h2).congr_deriv ?_
      simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hDGe, hVinner, inner_add_right, hΛkey t ht]
      ring
    have hcont : ContinuousOn (fun t => ℓ.1 * (Ξ t e).1 + inner ℝ (Λ t ℓ) (Ξ t e).2) S :=
      fun t ht => (hφ2 t ht).continuousWithinAt
    have hint : IntervalIntegrable (fun t => inner ℝ (V t ℓ) (V t e)) volume 0 t1 :=
      ((hV.clm_apply continuousOn_const).inner
        (hV.clm_apply continuousOn_const)).intervalIntegrable_of_Icc hT
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont
      (fun t ht => ((hφ2 t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hint
    rw [h, hΛT, hΞ0]
    simp
  by_cases hsurj : (Ξ t1).range = ⊤
  · -- `Q` onto: a continuous competitor with the same endpoint and a higher payoff
    exfalso
    obtain ⟨Bv0, hBv0⟩ := (isCompact_Icc : IsCompact S).exists_bound_of_continuousOn (f := V) hV
    set Bv := max Bv0 0 with hBvdef
    have hBv : 0 ≤ Bv := le_max_right _ _
    have hVe : ∀ t ∈ S, ∀ ε : ℝ × E, ‖V t ε‖ ≤ Bv * ‖ε‖ := fun t ht ε =>
      ((V t).le_opNorm ε).trans
        (mul_le_mul_of_nonneg_right ((hBv0 t ht).trans (le_max_left _ _)) (norm_nonneg ε))
    have hU : ∀ᶠ ε : ℝ × E in 𝓝 0, ‖ε‖ < r / (Bv + 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) (by positivity : 0 < r / (Bv + 1))]
        with ε hε
      rwa [mem_ball_zero_iff] at hε
    have himg := image_mem_map (m := fun ε => sol ε t1) (hev.and hU)
    rw [hstrict.map_nhds_eq_of_surj hsurj, hsol0 t1 ⟨hT, le_rfl⟩] at himg
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 himg
    have hq : ((zh t1).1 + ρ / 2, (zh t1).2) ∈ ball (zh t1) ρ := by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hρ)]
      exact max_lt (half_lt_self hρ) hρ
    obtain ⟨ε, ⟨⟨hε0, hεd⟩, hεr⟩, hεq⟩ := hρsub hq
    have hεq' : sol ε t1 = ((zh t1).1 + ρ / 2, (zh t1).2) := hεq
    set x : ℝ → E := fun t => (sol ε t).2 with hxdef
    set y : ℝ → F := fun t => yh t + V t ε with hydef
    have hyc' : ContinuousOn y S := hyc.add (hV.clm_apply continuousOn_const)
    have hsx : ∀ t ∈ S, HasDerivWithinAt x (g t (x t) (y t)) S t := fun t ht =>
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t (hεd t ht)
    have hsw : ∀ t ∈ S, HasDerivWithinAt (fun t => (sol ε t).1) (f t (x t) (y t)) S t :=
      fun t ht => (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t (hεd t ht)
    have hxc' : ContinuousOn x S := fun t ht => (hsx t ht).continuousWithinAt
    have hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y := by
      refine ⟨⟨?_, hsx, fun t ht => hball t ht ?_⟩, ?_⟩
      · rw [hxdef]
        simp only [hε0, hzhdef, hx0]
      · rw [mem_ball, dist_eq_norm, hydef, add_sub_cancel_left]
        have h1 := hVe t ht ε
        have h2 : Bv * ‖ε‖ < r := by
          have h3 : ‖ε‖ * (Bv + 1) < r := (lt_div_iff₀ (by positivity)).1 hεr
          nlinarith [norm_nonneg ε]
        linarith
      · rw [hxdef]
        simp only [hεq', hzhdef, hx1]
    have hWx : finiteHorizon_W f t1 x y = (zh t1).1 + ρ / 2 := by
      have hcw : ContinuousOn (fun t => (sol ε t).1) S := fun t ht => (hsw t ht).continuousWithinAt
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcw
        (fun t ht => ((hsw t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
        ((hfc.comp_continuousOn
          (continuousOn_id.prodMk (hxc'.prodMk hyc'))).intervalIntegrable_of_Icc hT)
      rw [finiteHorizon_W, h, hεq', hε0]
      simp [hzhdef]
    have := hopt x y hadm hyc'
    rw [hWx, hW] at this
    linarith
  -- `Q` not onto: a nonzero `ℓ = (λ₀, ν)` annihilates its range
  obtain ⟨φl, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hsurj)
  set lam0 : ℝ := φl (1, 0) with hlam0
  set ν : E := (toDual ℝ E).symm (LinearMap.toContinuousLinearMap (φl ∘ₗ LinearMap.inr ℝ ℝ E))
    with hν
  have hφrep : ∀ w : ℝ × E, φl w = lam0 * w.1 + inner ℝ ν w.2 := by
    intro w
    rw [hν, toDual_symm_apply]
    have hw : w = w.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w.2) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, smul_eq_mul, hlam0]
    simp [mul_comm]
  set ℓ : ℝ × E := (lam0, ν) with hℓdef
  have hℓ : ℓ ≠ 0 := by
    intro h0
    apply hφ0
    refine LinearMap.ext fun w => ?_
    rw [hφrep, LinearMap.zero_apply]
    have h1 : lam0 = 0 := congrArg Prod.fst h0
    have h2 : ν = 0 := congrArg Prod.snd h0
    rw [h1, h2, zero_mul, inner_zero_left, add_zero]
  have hann : ∫ t in (0 : ℝ)..t1, inner ℝ (V t ℓ) (V t ℓ) = 0 := by
    rw [← hpair ℓ ℓ]
    have h := hφker (LinearMap.mem_range_self (Ξ t1 : (ℝ × E) →ₗ[ℝ] (ℝ × E)) ℓ)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hφrep] at h
    exact h
  have hV0 : ∀ t ∈ S, V t ℓ = 0 := by
    have h := variational_eq_zero_of_integral_sq ht1 (h := fun t => ‖V t ℓ‖)
      (hV.clm_apply continuousOn_const).norm
      ((intervalIntegral.integral_congr fun t _ =>
          (real_inner_self_eq_norm_mul_norm (V t ℓ)).symm).trans hann)
    exact fun t ht => norm_eq_zero.1 (h t ht)
  -- normalise `λ₀ ∈ {0, 1}`
  obtain ⟨ℓ', hℓ'V, hℓ'01, hℓ'nt⟩ : ∃ ℓ' : ℝ × E, (∀ t ∈ S, V t ℓ' = 0) ∧
      (ℓ'.1 = 0 ∨ ℓ'.1 = 1) ∧ (ℓ'.1 = 1 ∨ ℓ'.2 ≠ 0) := by
    by_cases h0 : lam0 = 0
    · refine ⟨ℓ, hV0, Or.inl h0, Or.inr fun h2 => hℓ ?_⟩
      exact Prod.ext h0 h2
    · refine ⟨lam0⁻¹ • ℓ, fun t ht => by rw [map_smul, hV0 t ht, smul_zero], Or.inr ?_,
        Or.inl ?_⟩ <;>
      · rw [Prod.smul_fst, smul_eq_mul, hℓdef]
        exact inv_mul_cancel₀ h0
  obtain ⟨L, L', hL'c, hLd, hLeq⟩ := sensitivity_globalize hT (l := fun t => Λ t ℓ')
    (l' := fun t => Λ' t ℓ')
    (fun t ht => by simpa using (hΛd t ht).clm_apply (hasDerivWithinAt_const t S ℓ'))
    (hΛ'c.clm_apply continuousOn_const)
  refine ⟨ℓ'.1, L, L', hℓ'01, ?_, hL'c, hLd, fun t ht v => ?_, fun t ht u => ?_⟩
  · rcases hℓ'nt with h | h
    · exact Or.inl h
    · right
      rw [(hLeq t1 ⟨hT, le_rfl⟩).1, hΛT]
      exact h
  · rw [(hLeq t ht).1, hsplitf, hsplitg, map_zero, map_zero, zero_add, zero_add]
    have h := hVinner t ℓ' v
    rw [hℓ'V t ht, inner_zero_left] at h
    exact h.symm
  · rw [(hLeq t ht).1, (hLeq t ht).2, hsplitf, hsplitg, map_zero, map_zero, add_zero, add_zero,
      hΛkey t ht, neg_neg]

/-- Non-vacuity of `fritzJohn_C1` (scalar case): the book's `C¹` notion `variational_C1`
gives it with `Df(t, x, y)(u, v) = f_x u + f_y v`. -/
theorem fritzJohn_C1_of_variational {f fx fy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy) :
    fritzJohn_C1 f (fun t p => fx t p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy t p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  refine ⟨fun t p => variational_hasFDerivAt hf t p.1 p.2, hf.2.2.1, ?_⟩
  exact (hf.2.2.2.1.smul continuous_const).add (hf.2.2.2.2.smul continuous_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Non-vacuity of `fritzJohn_C1` (the hypothesis of Theorem 7.6): a function `C¹` in
`(t, x, y)` satisfies it with `Df(t, p) = D f(t, p) ∘ inr`. -/
theorem fritzJohn_C1_of_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → E → F → W} (hf : ContDiff ℝ 1 (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)) :
    fritzJohn_C1 f (fun t p => (fderiv ℝ (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2) (t, p)).comp
      (ContinuousLinearMap.inr ℝ ℝ (E × F))) := by
  refine ⟨fun t p => ?_, hf.continuous, ?_⟩
  · exact ((hf.differentiable one_ne_zero (t, p)).hasFDerivAt).comp p
      (hasFDerivAt_prodMk_right t p)
  · exact (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- **Theorem 7.6 corrected** (Acemoglu, MS p. 272; Exercise 7.10): every optimal uniformly
interior continuous control of the vector fixed-endpoint problem (7.21)–(7.23) with `C¹` data
satisfies the multiplier form `theorem_7_6_conclusion`. -/
theorem theorem_7_6_statement_holds : theorem_7_6_statement := by
  intro E F _ _ _ _ _ _ f g Y x0 x1 t1 xh yh hf hg ht1 had hyc hint hopt
  have hf1 := fritzJohn_C1_of_contDiff hf
  have hg1 := fritzJohn_C1_of_contDiff hg
  obtain ⟨lam0, lam, lam', h01, hnt, hc, hd, hy, hx⟩ :=
    fritzJohn_fixedEndpoint hf1 hg1 ht1 had hyc hint hopt
  refine ⟨lam0, lam, lam', h01, ?_, hc, hd, fun t ht => ?_, fun t ht u => ?_⟩
  · rcases hnt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨t1, ⟨ht1.le, le_rfl⟩, h⟩
  · have hfv := (hf1.1 t (xh t, yh t)).comp (yh t) (hasFDerivAt_prodMk_right (xh t) (yh t))
    have hgv := (hg1.1 t (xh t, yh t)).comp (yh t) (hasFDerivAt_prodMk_right (xh t) (yh t))
    have h : HasFDerivAt (fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v))
        (lam0 • (_ : F →L[ℝ] ℝ) + (innerSL ℝ (lam t)).comp (_ : F →L[ℝ] E)) (yh t) :=
      (hfv.const_mul lam0).add ((innerSL ℝ (lam t)).hasFDerivAt.comp (yh t) hgv)
    rw [h.fderiv]
    ext v
    have := hy t ht v
    simpa using this
  · have hfu := (hf1.1 t (xh t, yh t)).comp (xh t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (xh t) (yh t))
    have hgu := (hg1.1 t (xh t, yh t)).comp (xh t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (xh t) (yh t))
    have h : HasFDerivAt (fun w => lam0 * f t w (yh t) + inner ℝ (lam t) (g t w (yh t)))
        (lam0 • (_ : E →L[ℝ] ℝ) + (innerSL ℝ (lam t)).comp (_ : E →L[ℝ] E)) (xh t) :=
      (hfu.const_mul lam0).add ((innerSL ℝ (lam t)).hasFDerivAt.comp (xh t) hgu)
    rw [h.fderiv]
    have := hx t ht u
    simpa using this

/-- **Theorem 7.2 corrected** (Acemoglu, MS p. 265; Exercise 7.5): every optimal uniformly
interior continuous control of the scalar fixed-endpoint problem (7.11) satisfies
`theorem_7_2_conclusion` (`λ₀ ∈ {0, 1}`, `λ₀ = 1` or `λ ≢ 0`, (7.9) and (7.10) with `λ₀`). -/
theorem theorem_7_2_statement_holds : theorem_7_2_statement := by
  intro f g fx fy gx gy Y x0 x1 t1 xh yh hf hg ht1 had hyc hint hopt
  obtain ⟨lam0, lam, lam', h01, hnt, hc, hd, hy, hx⟩ :=
    fritzJohn_fixedEndpoint (fritzJohn_C1_of_variational hf) (fritzJohn_C1_of_variational hg)
      ht1 had hyc hint hopt
  refine ⟨lam0, lam, lam', h01, ?_, hc, hd, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hnt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨t1, ⟨ht1.le, le_rfl⟩, h⟩
  · have := hy t ht 1
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      finiteHorizon_inner_real] at this
    linarith
  · have := hx t ht 1
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      finiteHorizon_inner_real] at this
    linarith

end FritzJohn

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Halkin's infinite-horizon necessary conditions: corrected Theorem 7.9 proved

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.9 (MS p. 276), corrected with the
abnormal multiplier (Halkin 1974; `InfHorizonMaxPrincipleMult`, correction 15).

* `halkin_state_C1`: along an admissible pair with continuous control the state is `C¹` on
  `[0, T]` (the countable exceptional set of `InfHorizonAdmissible` is removable).
* `halkin_restrict`: an optimal infinite-horizon pair (optimal among *all* admissible pairs, the
  project's notion `InfHorizonOptimal`, a finite improper integral) is optimal on `[0, T]` among
  continuous-control competitors with the endpoint `x(T) = x̂(T)` fixed (glue the competitor
  with the tail of `x̂`).
* `halkin_linear_unique`: uniqueness for the scalar linear costate equation.
* `theorem_7_9_multiplier`: Halkin's theorem without the maximum condition. For each `T` the
  fixed-endpoint Theorem 7.2 (`theorem_7_2_statement_holds`) gives `(λ₀ᵀ, λᵀ)`; the costate is
  linear in `(λ₀ᵀ, λᵀ(0))`, so after normalising `‖(λ₀ᵀ, λᵀ(0))‖ = 1` the sets of admissible
  normalised multipliers on `[0, n]` are a decreasing sequence of nonempty compact sets, and a
  point of their intersection gives `λ₀ ≥ 0`, `(λ₀, λ(0)) ≠ 0`, `λ₀ f_y + λ g_y = 0` and
  `λ̇ = −(λ₀ f_x + λ g_x)` on `[0, ∞)`.
* `theorem_7_9_concave`: the full `InfHorizonMaxPrincipleMult` (with the maximum condition)
  when `f` is concave and `g` affine in the control.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section HalkinNecessity

variable {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- Along an admissible pair from `(0, x₀)` with continuous control, the state has the one-sided
derivative `g(t, x̂, ŷ)` at every point of `[0, T]`. -/
theorem halkin_state_C1 (hg : variational_C1 g gx gy)
    (hh : InfHorizonAdmissible f g 0 x0 x1 xh yh) (hy : Continuous yh) {T : ℝ} :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt xh (g t (xh t) (yh t)) (Icc 0 T) t := by
  obtain ⟨S, hSc, hSd⟩ := hh.deriv
  have hcl : Continuous fun t : ℝ => max t 0 := by fun_prop
  have hclm : ∀ t, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right _ _)
  have hxc : Continuous fun t => xh (max t 0) := hh.cont.comp_continuous hcl hclm
  set G : ℝ → ℝ := fun t => g (max t 0) (xh (max t 0)) (yh (max t 0)) with hGdef
  have hGc : Continuous G :=
    hg.2.2.1.comp (hcl.prodMk (hxc.prodMk (hy.comp hcl)))
  have hGt : ∀ t, 0 ≤ t → G t = g t (xh t) (yh t) := fun t ht => by
    simp only [hGdef, max_eq_left ht]
  have heq : ∀ t ∈ Icc 0 T, xh t = x0 + ∫ s in (0 : ℝ)..t, G s := by
    intro t ht
    have h := integral_eq_of_hasDerivAt_off_countable_of_le xh G ht.1 hSc
      (hh.cont.mono Icc_subset_Ici_self) (fun s hs => by
        rw [hGt s hs.1.1.le]
        exact hSd s hs.1.1 hs.2) (hGc.intervalIntegrable _ _)
    rw [h, hh.init]
    ring
  intro t ht
  have hd := ((hGc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x0).hasDerivWithinAt
    (s := Icc 0 T)
  rw [hGt t ht.1] at hd
  exact hd.congr (fun s hs => heq s hs) (heq t ht)

/-- **Restriction to a finite horizon**: an optimal pair of the infinite-horizon problem, with
continuous control, is optimal on `[0, T]` among pairs with continuous controls and the fixed
endpoint `x(T) = x̂(T)`. -/
theorem halkin_restrict (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh) {T : ℝ} (hT : 0 ≤ T) :
    finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 (xh T) T xh yh ∧
      ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 (xh T) T x y →
        ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  classical
  have hh := hopt.1
  refine ⟨⟨⟨hh.init, halkin_state_C1 hg hh hy, fun _ _ => mem_univ _⟩, rfl⟩,
    fun x y hxy hyc => ?_⟩
  obtain ⟨⟨hx0, hxd, -⟩, hxT⟩ := hxy
  set I := Icc (0 : ℝ) T with hIdef
  have hxc : ContinuousOn x I := fun t ht => (hxd t ht).continuousWithinAt
  have hxhc : ContinuousOn xh I := hh.cont.mono Icc_subset_Ici_self
  set X : ℝ → ℝ := fun t => if t ∈ I then x t else xh t with hXdef
  set Yc : ℝ → ℝ := fun t => if t ∈ I then y t else yh t with hYdef
  -- the integrands differ from those of `(x̂, ŷ)` by an integrable function supported on `[0, T]`
  have hsplit : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
      (fun t => φ t (X t) (Yc t)) = fun t => φ t (xh t) (yh t) +
        I.indicator (fun t => φ t (x t) (y t) - φ t (xh t) (yh t)) t := by
    intro φ _
    funext t
    by_cases ht : t ∈ I <;> simp [hXdef, hYdef, ht]
  have hdiff_int : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
      ∀ a b : ℝ, IntervalIntegrable
        (I.indicator fun t => φ t (x t) (y t) - φ t (xh t) (yh t)) volume a b := by
    intro φ hφ a b
    have hon : IntegrableOn (fun t => φ t (x t) (y t) - φ t (xh t) (yh t)) I volume :=
      ((variational_continuousOn_comp hφ hxc hyc).sub (variational_continuousOn_comp hφ hxhc
        hy.continuousOn)).integrableOn_Icc
    exact (hon.integrable_indicator measurableSet_Icc).intervalIntegrable
  have hint : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
      (∀ T', IntervalIntegrable (fun t => φ t (xh t) (yh t)) volume 0 T') →
      ∀ T', IntervalIntegrable (fun t => φ t (X t) (Yc t)) volume 0 T' := by
    intro φ hφ hφh T'
    rw [hsplit φ hφ]
    exact (hφh T').add (hdiff_int φ hφ 0 T')
  have hind : ∀ T', T ≤ T' → ∫ t in (0 : ℝ)..T',
      I.indicator (fun t => f t (x t) (y t) - f t (xh t) (yh t)) t =
      finiteHorizon_W f T x y - finiteHorizon_W f T xh yh := by
    intro T' hT'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hdiff_int f hf.2.2.1 0 T)
      (hdiff_int f hf.2.2.1 T T')]
    have h1 : ∫ t in (0 : ℝ)..T, I.indicator
        (fun t => f t (x t) (y t) - f t (xh t) (yh t)) t =
        ∫ t in (0 : ℝ)..T, (f t (x t) (y t) - f t (xh t) (yh t)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hT] at ht
        exact indicator_of_mem ht _
    have h2 : ∫ t in T..T', I.indicator
        (fun t => f t (x t) (y t) - f t (xh t) (yh t)) t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Eventually.of_forall fun t ht => ?_)]
      · simp
      rw [uIoc_of_le hT'] at ht
      exact indicator_of_notMem (fun h => by linarith [h.2, ht.1]) _
    rw [h1, h2, add_zero, intervalIntegral.integral_sub
      ((variational_continuousOn_comp hf.2.2.1 hxc hyc).intervalIntegrable_of_Icc hT)
      ((variational_continuousOn_comp hf.2.2.1 hxhc hy.continuousOn).intervalIntegrable_of_Icc
        hT)]
    rfl
  -- the glued pair is admissible
  obtain ⟨S, hSc, hSd⟩ := hh.deriv
  have hXT : ∀ t, T < t → X t = xh t := fun t ht => by
    simp [hXdef, hIdef, not_le.2 ht]
  have hYT : ∀ t, T < t → Yc t = yh t := fun t ht => by
    simp [hYdef, hIdef, not_le.2 ht]
  have hadm : InfHorizonAdmissible f g 0 x0 x1 X Yc := by
    refine ⟨?_, ?_, ⟨S ∪ {T}, hSc.union (countable_singleton T), fun t ht hts => ?_⟩, ?_,
      hint f hf.2.2.1 hh.intf, hint g hg.2.2.1 hh.intg, ?_⟩
    · simp [hXdef, hIdef, hT, hx0]
    · have hIci : Ici (0 : ℝ) = I ∪ Ici T := by
        ext t; simp only [mem_Ici, mem_union, hIdef, mem_Icc]
        constructor
        · intro h; by_cases h' : t ≤ T
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (le_of_lt (not_le.1 h'))
        · rintro (h | h)
          · exact h.1
          · linarith
      rw [hIci]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
      · exact hxc.congr fun t ht => by simp [hXdef, ht]
      · refine (hh.cont.mono (Ici_subset_Ici.2 hT)).congr fun t ht => ?_
        rcases (mem_Ici.1 ht).eq_or_lt with h | h
        · subst h
          simp [hXdef, hIdef, hT, hxT]
        · exact hXT t h
    · simp only [mem_union, mem_singleton_iff, not_or] at hts
      rcases lt_or_gt_of_ne hts.2 with hlt | hgt
      · have hev : X =ᶠ[𝓝 t] x := Filter.eventually_of_mem (Ioo_mem_nhds ht hlt) fun s hs => by
          simp [hXdef, hIdef, hs.1.le, hs.2.le]
        have hxt : HasDerivAt x (g t (x t) (y t)) t :=
          (hxd t ⟨ht.le, hlt.le⟩).hasDerivAt (Icc_mem_nhds ht hlt)
        have hXt : X t = x t := by simp [hXdef, hIdef, ht.le, hlt.le]
        have hYt : Yc t = y t := by simp [hYdef, hIdef, ht.le, hlt.le]
        rw [hXt, hYt]
        exact hxt.congr_of_eventuallyEq hev
      · have hev : X =ᶠ[𝓝 t] xh := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
          hXT s hs
        rw [hXT t hgt, hYT t hgt]
        exact (hSd t ht hts.1).congr_of_eventuallyEq hev
    · intro ε hε
      filter_upwards [hh.limGe ε hε, eventually_gt_atTop T] with t h1 h2
      rw [hXT t h2]
      exact h1
    · refine ⟨infHorizonPayoff f 0 xh yh + (finiteHorizon_W f T x y - finiteHorizon_W f T xh yh),
        ?_⟩
      refine (hh.tendsto_payoff.add_const _).congr' ?_
      filter_upwards [eventually_ge_atTop T] with T' hT'
      rw [hsplit f hf.2.2.1, intervalIntegral.integral_add (hh.intf T')
        (hdiff_int f hf.2.2.1 0 T'), hind T' hT']
  -- compare payoffs
  have hpay : infHorizonPayoff f 0 X Yc = infHorizonPayoff f 0 xh yh +
      (finiteHorizon_W f T x y - finiteHorizon_W f T xh yh) := by
    refine infHorizonPayoff_eq_of_tendsto ((hh.tendsto_payoff.add_const _).congr' ?_)
    filter_upwards [eventually_ge_atTop T] with T' hT'
    rw [hsplit f hf.2.2.1, intervalIntegral.integral_add (hh.intf T')
      (hdiff_int f hf.2.2.1 0 T'), hind T' hT']
  have := hopt.2 X Yc hadm
  linarith

/-- Uniqueness for the scalar linear equation `δ̇ = a(t) δ` on `[0, T]` with `δ(0) = 0`
(Grönwall). -/
theorem halkin_linear_unique {a δ : ℝ → ℝ} {T : ℝ} (ha : ContinuousOn a (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt δ (a t * δ t) (Icc 0 T) t) (h0 : δ 0 = 0) :
    ∀ t ∈ Icc 0 T, δ t = 0 := by
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  set K := max K0 0
  have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0) (α := δ)
    (v := fun t => a t * δ t) (K := K) (M := 0) hd h0 fun t ht => by
      rw [sub_zero, add_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hK0 t ht).trans (le_max_left _ _)) (norm_nonneg _)
  intro t ht
  have h := hbd t ht
  rw [sub_zero, variational_gronwallBound_linear, zero_mul] at h
  exact norm_le_zero_iff.1 h

/-- **Theorem 7.9 corrected, without the maximum condition** (Halkin 1974; Acemoglu, MS
p. 276). Let `f, g` be `C¹` (`variational_C1`) and `(x̂, ŷ)` optimal for the infinite-horizon
problem from `(0, x₀)` (`InfHorizonOptimal`), with `ŷ` continuous. Then there are `λ₀ ≥ 0` and
a costate `λ`, with `(λ₀, λ(0)) ≠ 0`, such that `λ₀ f_y + λ g_y = 0` and
`λ̇ = −(λ₀ f_x + λ g_x)` along `(x̂, ŷ)` for all `t ≥ 0`. -/
theorem theorem_7_9_multiplier (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam 0 ≠ 0) ∧
      (∀ t, 0 ≤ t → lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t →
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) := by
  have hh := hopt.1
  have hcl : Continuous fun t : ℝ => max t 0 := by fun_prop
  have hclm : ∀ t, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right _ _)
  have hxc : Continuous fun t => xh (max t 0) := hh.cont.comp_continuous hcl hclm
  have hpath : Continuous fun t : ℝ => (max t 0, xh (max t 0), yh (max t 0)) :=
    hcl.prodMk (hxc.prodMk (hy.comp hcl))
  set A : ℝ → ℝ := fun t => gx (max t 0) (xh (max t 0)) (yh (max t 0)) with hAdef
  set Bf : ℝ → ℝ := fun t => fx (max t 0) (xh (max t 0)) (yh (max t 0)) with hBdef
  have hAc : Continuous A := hg.2.2.2.1.comp hpath
  have hBc : Continuous Bf := hf.2.2.2.1.comp hpath
  have hAt : ∀ t, 0 ≤ t → A t = gx t (xh t) (yh t) := fun t ht => by
    simp only [hAdef, max_eq_left ht]
  have hBt : ∀ t, 0 ≤ t → Bf t = fx t (xh t) (yh t) := fun t ht => by
    simp only [hBdef, max_eq_left ht]
  obtain ⟨φ, hφd, hφ0⟩ := variational_linear_solution (a := fun t => -A t) (b := fun _ => 0)
    hAc.neg continuous_const 0 1
  obtain ⟨ψ, hψd, hψ0⟩ := variational_linear_solution (a := fun t => -A t)
    (b := fun t => -Bf t) hAc.neg hBc.neg 0 0
  set Stat : ℝ → ℝ × ℝ → ℝ := fun t p =>
    p.1 * fy t (xh t) (yh t) + (p.2 * φ t + p.1 * ψ t) * gy t (xh t) (yh t) with hStat
  have hStatc : ∀ t, Continuous (Stat t) := fun t => by
    simp only [hStat]
    fun_prop
  -- the normalised multipliers admissible on `[0, n + 1]`
  set Kn : ℕ → Set (ℝ × ℝ) := fun n => {p | ‖p‖ = 1} ∩ {p | 0 ≤ p.1} ∩
    ⋂ t ∈ Icc (0 : ℝ) (n + 1), {p | Stat t p = 0} with hKn
  have hKcl : ∀ n, IsClosed (Kn n) := fun n =>
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_fst)).inter
      (isClosed_biInter fun t _ => isClosed_eq (hStatc t) continuous_const)
  have hKmono : ∀ n, Kn (n + 1) ⊆ Kn n := by
    intro n p hp
    simp only [hKn, mem_inter_iff, mem_iInter₂, mem_ofPred_eq] at hp ⊢
    refine ⟨hp.1, fun t ht => hp.2 t ⟨ht.1, ht.2.trans ?_⟩⟩
    push_cast
    linarith
  have hKne : ∀ n, (Kn n).Nonempty := by
    intro n
    set T : ℝ := n + 1 with hTdef
    have hT : 0 < T := by positivity
    obtain ⟨hadm, hoptT⟩ := halkin_restrict hf hg hopt hy hT.le
    obtain ⟨lam0, lam, lam', h01, hnt, -, hld, h79, h710⟩ :=
      theorem_7_2_statement_holds f g fx fy gx gy (fun _ => univ) x0 (xh T) T xh yh hf hg hT
        hadm hy.continuousOn ⟨1, one_pos, fun _ _ => subset_univ _⟩ hoptT
    have hδd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => lam t - (lam 0 * φ t + lam0 * ψ t))
        (-A t * (lam t - (lam 0 * φ t + lam0 * ψ t))) (Icc 0 T) t := by
      intro t ht
      have hd := ((hld t).sub (((hφd t).const_mul (lam 0)).add ((hψd t).const_mul lam0)))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [h710 t ht, hAt t ht.1, hBt t ht.1]
      ring
    have hrep : ∀ t ∈ Icc 0 T, lam t = lam 0 * φ t + lam0 * ψ t := by
      have h := halkin_linear_unique (T := T) hAc.neg.continuousOn hδd (by simp [hφ0, hψ0])
      exact fun t ht => sub_eq_zero.1 (h t ht)
    have hp0 : (lam0, lam 0) ≠ 0 := by
      intro h0
      have h1 : lam0 = 0 := congrArg Prod.fst h0
      have h2 : lam 0 = 0 := congrArg Prod.snd h0
      rcases hnt with h | ⟨t, ht, hne⟩
      · rw [h] at h1; exact one_ne_zero h1
      · apply hne
        rw [hrep t ht, h1, h2]
        ring
    have hN : 0 < ‖(lam0, lam 0)‖ := norm_pos_iff.2 hp0
    refine ⟨‖(lam0, lam 0)‖⁻¹ • (lam0, lam 0), ?_⟩
    simp only [hKn, mem_inter_iff, mem_iInter₂, mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, fun t ht => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    · simp only [Prod.smul_fst, smul_eq_mul]
      rcases h01 with h | h <;> rw [h] <;> positivity
    · simp only [hStat, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 := h79 t ht
      rw [hrep t ht] at h1
      linear_combination ‖(lam0, lam 0)‖⁻¹ * h1
  have hK0 : IsCompact (Kn 0) :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).of_isClosed_subset (hKcl 0) fun p hp => by
      simpa using hp.1.1
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kn hKmono
    hKne hK0 hKcl
  simp only [mem_iInter, hKn, mem_inter_iff, mem_ofPred_eq] at hp
  refine ⟨p.1, fun t => p.2 * φ t + p.1 * ψ t, (hp 0).1.2, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : p = 0 := Prod.ext hcon.1 (by simpa [hφ0, hψ0] using hcon.2)
    have h2 := (hp 0).1.1
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    have h := (hp n).2 t ⟨ht, by linarith⟩
    simpa [hStat] using h
  · have hd := ((hφd t).const_mul p.2).add ((hψd t).const_mul p.1)
    refine hd.congr_deriv ?_
    rw [hAt t ht, hBt t ht]
    ring

/-- **Theorem 7.9 corrected, full form** (`InfHorizonMaxPrincipleMult`, with the maximum
condition) when `f(t, x̂, ·)` is concave and `g(t, x̂, ·)` affine in the control: the maximum
condition then follows from `λ₀ f_y + λ g_y = 0` and `λ₀ ≥ 0`. -/
theorem theorem_7_9_concave (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh)
    (hfconc : ∀ t, 0 ≤ t → ConcaveOn ℝ univ (fun v => f t (xh t) v))
    (hgaff : ∀ t, 0 ≤ t → ∀ v, g t (xh t) v =
      g t (xh t) (yh t) + gy t (xh t) (yh t) * (v - yh t)) :
    InfHorizonMaxPrincipleMult f g fx fy gx gy 0 xh yh := by
  obtain ⟨lam0, lam, h0, hnt, h734, h735⟩ := theorem_7_9_multiplier hf hg hopt hy
  refine ⟨lam0, lam, h0, hnt, fun t ht v => ?_, h734, h735⟩
  have hc := DPExtensions.EulerTransversality.concave_tangent (hfconc t ht) (mem_univ (yh t))
    (mem_univ v) (hf.2.1 t (xh t) (yh t))
  have hst := h734 t ht
  rw [hgaff t ht v]
  have : lam0 * (f t (xh t) v - f t (xh t) (yh t) - fy t (xh t) (yh t) * (v - yh t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
  have heq : lam0 * fy t (xh t) (yh t) * (v - yh t) +
      lam t * gy t (xh t) (yh t) * (v - yh t) = 0 := by
    rw [← add_mul, hst, zero_mul]
  nlinarith

end HalkinNecessity

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The fixed-endpoint maximum principle with `λ₀` (scalar state, control set `ℝ`)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.2 (MS p. 265) with the maximum
condition of Theorem 7.3 (MS p. 268), in the corrected Pontryagin form with an abnormal
multiplier: the input of Halkin's infinite-horizon theorem (corrected Theorem 7.9).

Proof by the cone of needle variations. With the costates `ψ` (`ψ(t₁) = 0`, `ψ̇ = −(f_x + ψ g_x)`)
and `μ` (`μ(t₁) = 1`, `μ̇ = −μ g_x`), a needle at `τ` with value `v` moves
`(W, x(t₁))` to first order by `E(τ, v) = (Δf + ψ Δg, μ Δg)`, `Δ = (·)(τ, x̂, v) − (·)(τ, x̂, ŷ)`.
* `coneCrossing_of_no_separation`: if no `(λ₀, ν) ≠ 0` with `λ₀ ≥ 0` has
  `λ₀ E₁ + ν E₂ ≤ 0` for all needles, then finitely many needles span two points
  `p⁺ = ∑ αᵢ Eᵢ`, `p⁻ = ∑ βᵢ Eᵢ` (`αᵢ, βᵢ > 0`) with `p⁺₂ > 0 > p⁻₂` whose segment crosses the
  positive payoff axis (`coneCrossing`). A planar separation argument by a supremum of slopes.
* `coneCrossing_perturb`: the needle times can be taken distinct.
* `fixedEndpoint_needle_contradiction`: such a configuration contradicts optimality. Along the
  segment `εᵢ(s) = ρ((1 − s) αᵢ + s βᵢ)` the endpoint `x_s(t₁)` is continuous in `s`
  (`needleMulti_gronwall`, uniform continuity of the controls) and changes sign
  (`needleMulti_expansion` applied to `W` and to `x(t₁) = x₀ + ∫ g`), so the intermediate value
  theorem gives a competitor with the same endpoint and a higher payoff.
* `fixedEndpoint_maxPrinciple`: for an optimal continuous control of the fixed-endpoint problem
  there are `λ₀ ≥ 0` and a `C¹` costate `λ`, `(λ₀, λ(t₁)) ≠ 0`, with
  `λ̇ = −(λ₀ f_x + λ g_x)` and the maximum condition
  `λ₀ f(t, x̂, v) + λ g(t, x̂, v) ≤ λ₀ f(t, x̂, ŷ) + λ g(t, x̂, ŷ)` for all `t ∈ [0, t₁]`, `v ∈ ℝ`;
  `fixedEndpoint_stationary` derives `λ₀ f_y + λ g_y = 0` from it
  (`fixedEndpoint_maxPrinciple_full`).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section ConeGeometry

/-- Two nonnegative combinations `p⁺ = ∑ αᵢ eᵢ`, `p⁻ = ∑ βᵢ eᵢ` with `p⁺₂ > 0 > p⁻₂` and
`p⁻₁ p⁺₂ − p⁻₂ p⁺₁ > 0`: the segment from `p⁺` to `p⁻` crosses the positive first axis. -/
def coneCrossing {n : ℕ} (α β : Fin n → ℝ) (e : Fin n → ℝ × ℝ) : Prop :=
  0 < ∑ i, α i * (e i).2 ∧ ∑ i, β i * (e i).2 < 0 ∧
    0 < (∑ i, β i * (e i).1) * (∑ i, α i * (e i).2) -
      (∑ i, β i * (e i).2) * (∑ i, α i * (e i).1)

/-- Two generators `u` (above the axis) and `w` (below) with `w₁ u₂ − w₂ u₁ > 0`: the pair
`p⁺ = u + δ w`, `p⁻ = δ u + w` works for small `δ > 0`. -/
theorem coneCrossing_pair (e : Fin 2 → ℝ × ℝ) (hu : 0 < (e 0).2) (hw : (e 1).2 < 0)
    (hx : 0 < (e 1).1 * (e 0).2 - (e 1).2 * (e 0).1) :
    ∃ δ > 0, coneCrossing ![1, δ] ![δ, 1] e := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < (e 0).2 + δ * (e 1).2 := by
    have : Tendsto (fun δ : ℝ => (e 0).2 + δ * (e 1).2) (𝓝 0) (𝓝 ((e 0).2 + 0 * (e 1).2)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.eventually_const_lt hu
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ * (e 0).2 + (e 1).2 < 0 := by
    have : Tendsto (fun δ : ℝ => δ * (e 0).2 + (e 1).2) (𝓝 0) (𝓝 (0 * (e 0).2 + (e 1).2)) :=
      ((continuous_id.mul continuous_const).add continuous_const).tendsto 0
    rw [zero_mul, zero_add] at this
    exact this.eventually_lt_const hw
  have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := eventually_lt_nhds one_pos
  obtain ⟨δ, ⟨hδ1, hδ2, hδ3⟩, hδ⟩ :=
    (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hδ0 : 0 < δ := hδ
  refine ⟨δ, hδ0, ?_⟩
  simp only [coneCrossing, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul]
  refine ⟨hδ1, hδ2, ?_⟩
  have hd : 0 < (1 - δ ^ 2) * ((e 1).1 * (e 0).2 - (e 1).2 * (e 0).1) :=
    mul_pos (by nlinarith) hx
  ring_nf
  ring_nf at hd
  linarith

/-- A generator `r = (r₁, 0)` on the positive axis, plus `u` above and `w` below: the pair
`p⁺ = M r + u + c w`, `p⁻ = M r + c u + w` works for small `c > 0` and large `M`. -/
theorem coneCrossing_triple {r1 : ℝ} {u w : ℝ × ℝ} (hr : 0 < r1) (hu : 0 < u.2) (hw : w.2 < 0) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ coneCrossing ![M, 1, c] ![M, c, 1] ![(r1, 0), u, w] := by
  have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), 0 < u.2 + c * w.2 := by
    have : Tendsto (fun c : ℝ => u.2 + c * w.2) (𝓝 0) (𝓝 (u.2 + 0 * w.2)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.eventually_const_lt hu
  have h2 : ∀ᶠ c in 𝓝 (0 : ℝ), c * u.2 + w.2 < 0 := by
    have : Tendsto (fun c : ℝ => c * u.2 + w.2) (𝓝 0) (𝓝 (0 * u.2 + w.2)) :=
      ((continuous_id.mul continuous_const).add continuous_const).tendsto 0
    rw [zero_mul, zero_add] at this
    exact this.eventually_lt_const hw
  have h3 : ∀ᶠ c in 𝓝 (0 : ℝ), c < 1 := eventually_lt_nhds one_pos
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, hc⟩ :=
    (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hc0 : 0 < c := hc
  set X := (1 - c ^ 2) * (w.1 * u.2 - w.2 * u.1) with hXdef
  have hs : 0 < (1 - c) * r1 * (u.2 - w.2) := by
    have : 0 < 1 - c := by linarith
    have : 0 < u.2 - w.2 := by linarith
    positivity
  set M := (|X| + 1) / ((1 - c) * r1 * (u.2 - w.2)) with hMdef
  have hM : 0 < M := by positivity
  have hMs : M * ((1 - c) * r1 * (u.2 - w.2)) = |X| + 1 := div_mul_cancel₀ _ hs.ne'
  refine ⟨c, M, hc0, hM, ?_⟩
  simp only [coneCrossing, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, one_mul]
  refine ⟨hc1, hc2, ?_⟩
  have hd : 0 < M * ((1 - c) * r1 * (u.2 - w.2)) + X := by
    rw [hMs]
    linarith [neg_abs_le X]
  rw [hXdef] at hd
  ring_nf
  ring_nf at hd
  linarith

/-- `−b₁/b₂ ≤ −a₁/a₂` for `a₂ > 0 > b₂` when `b₁ a₂ − b₂ a₁ ≤ 0`. -/
theorem cone_slope_le {a1 a2 b1 b2 : ℝ} (ha : 0 < a2) (hb : b2 < 0)
    (h : b1 * a2 - b2 * a1 ≤ 0) : -b1 / b2 ≤ -a1 / a2 := by
  rw [le_div_iff₀ ha]
  have e : -b1 / b2 * b2 = -b1 := div_mul_cancel₀ _ hb.ne
  nlinarith

/-- **The planar separation step.** Let `E(τ, v) ∈ ℝ²` for `τ ∈ (0, T)`, `v ∈ ℝ`. If no
`(λ₀, ν) ≠ 0` with `λ₀ ≥ 0` satisfies `λ₀ E₁ + ν E₂ ≤ 0` everywhere, then finitely many
`E(τᵢ, vᵢ)` (two or three) carry a `coneCrossing` with positive coefficients. -/
theorem coneCrossing_of_no_separation {E : ℝ → ℝ → ℝ × ℝ} {T : ℝ}
    (H : ∀ l0 ν : ℝ, (l0, ν) ≠ 0 → 0 ≤ l0 →
      ∃ τ ∈ Ioo 0 T, ∃ v, 0 < l0 * (E τ v).1 + ν * (E τ v).2) :
    ∃ (n : ℕ) (τ v α β : Fin n → ℝ), (∀ i, τ i ∈ Ioo 0 T ∧ 0 < α i ∧ 0 < β i) ∧
      coneCrossing α β (fun i => E (τ i) (v i)) := by
  obtain ⟨τu, hτu, vu, hu⟩ := H 0 1 (by simp) le_rfl
  obtain ⟨τw, hτw, vw, hw⟩ := H 0 (-1) (by simp) le_rfl
  simp only [zero_mul, zero_add, one_mul, neg_mul, neg_pos] at hu hw
  by_cases hr : ∃ τ ∈ Ioo 0 T, ∃ v, (E τ v).2 = 0 ∧ 0 < (E τ v).1
  · obtain ⟨τr, hτr, vr, hr2, hr1⟩ := hr
    obtain ⟨c, M, hc, hM, hcc⟩ := coneCrossing_triple hr1 hu hw
    refine ⟨3, ![τr, τu, τw], ![vr, vu, vw], ![M, 1, c], ![M, c, 1], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hτr, hτu, hτw, hc, hM]
    · convert hcc using 2 with i
      fin_cases i <;> simp [Prod.ext_iff, hr2]
  by_cases hp : ∃ τ ∈ Ioo 0 T, ∃ v, ∃ τ' ∈ Ioo 0 T, ∃ v', 0 < (E τ v).2 ∧ (E τ' v').2 < 0 ∧
      0 < (E τ' v').1 * (E τ v).2 - (E τ' v').2 * (E τ v).1
  · obtain ⟨τ1, hτ1, v1, τ2, hτ2, v2, h1, h2, h3⟩ := hp
    obtain ⟨δ, hδ, hδc⟩ := coneCrossing_pair (fun i => E (![τ1, τ2] i) (![v1, v2] i)) h1 h2 h3
    refine ⟨2, ![τ1, τ2], ![v1, v2], ![1, δ], ![δ, 1], fun i => ?_, hδc⟩
    fin_cases i <;> simp [hτ1, hτ2, hδ]
  exfalso
  push Not at hr hp
  -- the slopes of the generators below the axis
  set Lo : Set ℝ := {s | ∃ τ ∈ Ioo 0 T, ∃ v, (E τ v).2 < 0 ∧ s = -(E τ v).1 / (E τ v).2}
    with hLodef
  have hne : Lo.Nonempty := ⟨_, τw, hτw, vw, hw, rfl⟩
  have hbd : ∀ τ ∈ Ioo 0 T, ∀ v, 0 < (E τ v).2 → ∀ s ∈ Lo, s ≤ -(E τ v).1 / (E τ v).2 := by
    rintro τ hτ v hv s ⟨τ', hτ', v', hv', rfl⟩
    exact cone_slope_le hv hv' (hp τ hτ v τ' hτ' v' hv hv')
  have hbdd : BddAbove Lo := ⟨_, hbd τu hτu vu hu⟩
  obtain ⟨τ, hτ, v, hpos⟩ := H 1 (sSup Lo) (by simp) zero_le_one
  rw [one_mul] at hpos
  rcases lt_trichotomy (E τ v).2 0 with hneg | hzero | hposit
  · have hle : -(E τ v).1 / (E τ v).2 ≤ sSup Lo := le_csSup hbdd ⟨τ, hτ, v, hneg, rfl⟩
    have e : -(E τ v).1 / (E τ v).2 * (E τ v).2 = -(E τ v).1 := div_mul_cancel₀ _ hneg.ne
    nlinarith
  · have := hr τ hτ v hzero
    rw [hzero, mul_zero, add_zero] at hpos
    linarith
  · have hle : sSup Lo ≤ -(E τ v).1 / (E τ v).2 := csSup_le hne (hbd τ hτ v hposit)
    have e : -(E τ v).1 / (E τ v).2 * (E τ v).2 = -(E τ v).1 := div_mul_cancel₀ _ hposit.ne'
    nlinarith

/-- **Distinct needle times.** A `coneCrossing` survives moving the times `τᵢ` to
`τᵢ + h i` for small `h > 0`, which makes them distinct. -/
theorem coneCrossing_perturb {E : ℝ → ℝ → ℝ × ℝ} {T : ℝ} {n : ℕ} {τ v α β : Fin n → ℝ}
    (hτ : ∀ i, τ i ∈ Ioo 0 T) (hE : ∀ i, ContinuousAt (fun s => E s (v i)) (τ i))
    (hc : coneCrossing α β (fun i => E (τ i) (v i))) :
    ∃ σ : Fin n → ℝ, Function.Injective σ ∧ (∀ i, σ i ∈ Ioo 0 T) ∧
      coneCrossing α β (fun i => E (σ i) (v i)) := by
  set σ : ℝ → Fin n → ℝ := fun h i => τ i + h * ((i : ℕ) : ℝ) with hσdef
  have hσt : ∀ i, Tendsto (fun h => σ h i) (𝓝 0) (𝓝 (τ i)) := fun i => by
    have : Tendsto (fun h : ℝ => τ i + h * ((i : ℕ) : ℝ)) (𝓝 0)
        (𝓝 (τ i + 0 * ((i : ℕ) : ℝ))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rwa [zero_mul, add_zero] at this
  have hEt : ∀ i, Tendsto (fun h => E (σ h i) (v i)) (𝓝 0) (𝓝 (E (τ i) (v i))) :=
    fun i => (hE i).tendsto.comp (hσt i)
  have h1 : ∀ i, Tendsto (fun h => (E (σ h i) (v i)).1) (𝓝 0) (𝓝 (E (τ i) (v i)).1) :=
    fun i => (continuous_fst.tendsto _).comp (hEt i)
  have h2 : ∀ i, Tendsto (fun h => (E (σ h i) (v i)).2) (𝓝 0) (𝓝 (E (τ i) (v i)).2) :=
    fun i => (continuous_snd.tendsto _).comp (hEt i)
  have hA1 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).const_mul (α i)
  have hA2 := tendsto_finsetSum Finset.univ fun i _ => (h2 i).const_mul (α i)
  have hB1 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).const_mul (β i)
  have hB2 := tendsto_finsetSum Finset.univ fun i _ => (h2 i).const_mul (β i)
  have hC : ∀ᶠ h in 𝓝 (0 : ℝ), coneCrossing α β (fun i => E (σ h i) (v i)) :=
    (hA2.eventually_const_lt hc.1).and ((hB2.eventually_lt_const hc.2.1).and
      (((hB1.mul hA2).sub (hB2.mul hA1)).eventually_const_lt hc.2.2))
  have hM : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, σ h i ∈ Ioo 0 T :=
    eventually_all.2 fun i => (hσt i).eventually (isOpen_Ioo.mem_nhds (hτ i))
  have hI : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → σ h i ≠ σ h j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    by_cases hτij : τ i = τ j
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) _ heq
      apply hij
      have h3 : h * ((i : ℕ) : ℝ) = h * ((j : ℕ) : ℝ) := by
        simp only [hσdef, hτij] at heq
        linarith
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hh.ne' h3)
    · have : Tendsto (fun h => σ h i - σ h j) (𝓝[>] 0) (𝓝 (τ i - τ j)) :=
        ((hσt i).sub (hσt j)).mono_left nhdsWithin_le_nhds
      filter_upwards [this.eventually_ne (sub_ne_zero.2 hτij)] with h hh _ heq
      exact hh (sub_eq_zero.2 heq)
  obtain ⟨h, ⟨hhC, hhM⟩, hhI⟩ :=
    (((hC.and hM).filter_mono nhdsWithin_le_nhds).and hI).exists
  exact ⟨σ h, fun i j hij => by_contra fun hne => hhI i j hne hij, hhM, hhC⟩

/-- Distinct times in `(0, T)` have pairwise disjoint needle windows `(σᵢ, σᵢ + ε̄) ⊆ (0, T)`. -/
theorem needle_disjoint_windows {n : ℕ} {σ : Fin n → ℝ} {T : ℝ} (hinj : Function.Injective σ)
    (hσ : ∀ i, σ i ∈ Ioo 0 T) :
    ∃ εb > 0, (∀ i, 0 ≤ σ i ∧ σ i + εb ≤ T) ∧
      ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb) := by
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, e < T - σ i :=
    eventually_all.2 fun i => eventually_lt_nhds (by linarith [(hσ i).2])
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → e < |σ i - σ j| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hinj.ne hij)))).mono
        fun _ h _ => h
  obtain ⟨e, ⟨he1, he2⟩, he⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨e, he, fun i => ⟨(hσ i).1.le, by linarith [he1 i]⟩, fun i j hij t hti htj => ?_⟩
  have h3 := he2 i j hij
  have h4 : |σ i - σ j| < e := by
    rw [abs_lt]
    constructor <;> linarith [hti.1, hti.2, htj.1, htj.2]
  linarith

end ConeGeometry

section FixedEndpointMaxPrinciple

/-- A needle whose length is a continuous nonvanishing function of a parameter is jointly
continuous in (parameter, time). -/
theorem needleRamp_continuous_param {σ : ℝ} {e : ℝ → ℝ} (he : Continuous e)
    (h0 : ∀ s, e s ≠ 0) : Continuous (fun p : ℝ × ℝ => needleRamp σ (e p.1) p.2) := by
  unfold needleRamp
  have hd : Continuous (fun p : ℝ × ℝ => e p.1 ^ 2) := (he.comp continuous_fst).pow 2
  have hd0 : ∀ p : ℝ × ℝ, e p.1 ^ 2 ≠ 0 := fun p => pow_ne_zero 2 (h0 p.1)
  exact continuous_const.max (continuous_const.min
    (((continuous_snd.sub continuous_const).div hd hd0).min
      (((continuous_const.add (he.comp continuous_fst)).sub continuous_snd).div hd hd0)))

/-- The algebra of the crossing: with `D = a⁻ b⁺ − b⁻ a⁺` and `|b(s)| ≤ η S` small, the payoff
coordinate `a(s) = (1 − s) a⁺ + s a⁻` of the segment exceeds `η S`. -/
theorem coneCrossing_algebra {ap bp am bm η S s : ℝ} (hb : bm < bp)
    (hη : η * S * (bp - bm + |ap - am|) < am * bp - bm * ap)
    (hbs : |(1 - s) * bp + s * bm| ≤ η * S) : η * S < (1 - s) * ap + s * am := by
  have key : (bp - bm) * ((1 - s) * ap + s * am) - (am * bp - bm * ap) =
      (ap - am) * ((1 - s) * bp + s * bm) := by ring
  have h1 : -(|ap - am| * (η * S)) ≤ (ap - am) * ((1 - s) * bp + s * bm) := by
    have h2 := neg_abs_le ((ap - am) * ((1 - s) * bp + s * bm))
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hbs (abs_nonneg (ap - am))
    linarith
  by_contra hcon
  push Not at hcon
  have h4 : (bp - bm) * ((1 - s) * ap + s * am) ≤ (bp - bm) * (η * S) :=
    mul_le_mul_of_nonneg_left hcon (by linarith)
  have h5 : η * S * (bp - bm + |ap - am|) = (bp - bm) * (η * S) + |ap - am| * (η * S) := by
    ring
  linarith

/-- **A crossing needle configuration contradicts optimality** (fixed endpoint). Let `ψ` and
`μ` be the costates of the payoff (`ψ(t₁) = 0`) and of the endpoint (`μ(t₁) = 1`; `μ − 1` is
the costate of `∫ g`). If needles at distinct times `σᵢ ∈ (0, t₁)` with values `vᵢ` have
first-order effects `Eᵢ = (H_f(ψ) gain, H_g(μ − 1) gain)` carrying a `coneCrossing`, then
`(x̂, ŷ)` is not optimal among continuous controls with the same endpoint. -/
theorem fixedEndpoint_needle_contradiction {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {x0 x1 T : ℝ} (hT : 0 < T)
    {xh yh : ℝ → ℝ} (had : finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T xh yh)
    (hyc : ContinuousOn yh (Icc 0 T))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh)
    {ψ ψ' μ μ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : Continuous ψ')
    (hψT : ψ T = 0)
    (hψeq : ∀ t ∈ Icc 0 T, ψ' t = -(fx t (xh t) (yh t) + ψ t * gx t (xh t) (yh t)))
    (hμ : ∀ t, HasDerivAt μ (μ' t) t) (hμ' : Continuous μ') (hμT : μ T = 1)
    (hμeq : ∀ t ∈ Icc 0 T, μ' t = -(gx t (xh t) (yh t) + (μ t - 1) * gx t (xh t) (yh t)))
    {n : ℕ} {σ v α β : Fin n → ℝ} (hinj : Function.Injective σ) (hσ : ∀ i, σ i ∈ Ioo 0 T)
    (hαβ : ∀ i, 0 < α i ∧ 0 < β i)
    (hc : coneCrossing α β (fun i =>
      (finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (ψ (σ i)) -
        finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (ψ (σ i)),
      finiteHorizon_H g g (σ i) (xh (σ i)) (v i) (μ (σ i) - 1) -
        finiteHorizon_H g g (σ i) (xh (σ i)) (yh (σ i)) (μ (σ i) - 1)))) : False := by
  obtain ⟨hh, hx1⟩ := had
  have hh' := hh
  obtain ⟨hx0, hxd, -⟩ := hh'
  set S := Icc (0 : ℝ) T with hSdef
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  obtain ⟨εb, hεb, hσw, hdisj⟩ := needle_disjoint_windows hinj hσ
  obtain ⟨K, ε₂, hK, hε₂, hε₂b, hstate⟩ :=
    needleMulti_state hg hT.le hx0 hxd hyc σ v hεb hσw hdisj
  obtain ⟨B, -, -, hyB⟩ := needleMulti_bound hyc σ v hdisj
  obtain ⟨Cg, hCg, hgron⟩ := needleMulti_gronwall hg hT.le hxc hyc B
  -- the crossing data
  set e1 : Fin n → ℝ := fun i => finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (ψ (σ i)) -
    finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (ψ (σ i)) with he1
  set e2 : Fin n → ℝ := fun i => finiteHorizon_H g g (σ i) (xh (σ i)) (v i) (μ (σ i) - 1) -
    finiteHorizon_H g g (σ i) (xh (σ i)) (yh (σ i)) (μ (σ i) - 1) with he2
  dsimp only [coneCrossing] at hc
  obtain ⟨hbp, hbm, hD⟩ := hc
  set ap := ∑ i, α i * e1 i with hap
  set bp := ∑ i, α i * e2 i with hbpdef
  set am := ∑ i, β i * e1 i with ham
  set bm := ∑ i, β i * e2 i with hbmdef
  set Sa := ∑ i, α i with hSa
  set Sb := ∑ i, β i with hSb
  have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun i _ => (hαβ i).1.le
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun i _ => (hαβ i).2.le
  set Sab := Sa + Sb with hSabdef
  have hSab : 0 ≤ Sab := by positivity
  -- the tolerance `η`
  set Q := bp - bm + |ap - am| with hQdef
  have hQ : 0 < Q := by have := abs_nonneg (ap - am); linarith
  set D := am * bp - bm * ap with hDdef
  set m := min (min bp (-bm)) (D / Q) with hmdef
  have hm : 0 < m := lt_min (lt_min hbp (by linarith)) (div_pos hD hQ)
  set η := m / (2 * (Sab + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηS : η * (Sab + 1) = m / 2 := by
    rw [hηdef]; field_simp
  have hηSab : η * Sab ≤ m / 2 := by nlinarith only [hηS, hη]
  have hη1 : η * Sab < bp := by
    have := (min_le_left _ _).trans (min_le_left bp (-bm)) |>.trans_eq' hmdef.symm
    linarith
  have hη2 : η * Sab < -bm := by
    have := (min_le_left _ _).trans (min_le_right bp (-bm)) |>.trans_eq' hmdef.symm
    linarith
  have hη3 : η * Sab * Q < D := by
    have h1 : m ≤ D / Q := min_le_right _ _
    rw [le_div_iff₀ hQ] at h1
    have h2 : η * Sab * Q ≤ m / 2 * Q := mul_le_mul_of_nonneg_right hηSab hQ.le
    nlinarith only [h1, h2, hm, hQ]
  -- the expansions of the payoff and of the endpoint
  obtain ⟨εW, hεW, hexpW⟩ := needleMulti_expansion hf hg hT.le hh hyc hψ hψ' hψT hψeq σ v hεb
    hσw hdisj hK hη
  obtain ⟨εX, hεX, hexpX⟩ := needleMulti_expansion hg hg hT.le hh hyc
    (lam := fun t => μ t - 1) (fun t => (hμ t).sub_const 1) hμ' (by simp [hμT]) hμeq σ v hεb
    hσw hdisj hK hη
  set m' := min (min ε₂ (min εW εX)) (1 / (K + 1)) with hm'def
  have hm' : 0 < m' := lt_min (lt_min hε₂ (lt_min hεW hεX)) (by positivity)
  set ρ := m' / (Sab + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρS : ρ * Sab ≤ m' := by
    have : ρ * (Sab + 1) = m' := by rw [hρdef]; field_simp
    nlinarith only [this, hρ]
  -- the segment of needle lengths
  set c : ℝ → ℝ := fun s => max 0 (min s 1) with hcdef
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc01 : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcs : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by
    simp only [hcdef, min_eq_left hs.2, max_eq_right hs.1]
  set ε : ℝ → Fin n → ℝ := fun s i => ρ * ((1 - c s) * α i + c s * β i) with hεdef
  have hεpos : ∀ s i, 0 < ε s i := fun s i => by
    have h1 := hc01 s
    have h2 := hαβ i
    have : 0 < (1 - c s) * α i + c s * β i := by
      rcases h1.2.lt_or_eq with hlt | heq
      · have : 0 < (1 - c s) * α i := mul_pos (by linarith) h2.1
        have : 0 ≤ c s * β i := mul_nonneg h1.1 h2.2.le
        linarith
      · rw [heq]; linarith [h2.2]
    exact mul_pos hρ this
  have hεle : ∀ s i, ε s i ≤ m' := fun s i => by
    have h1 := hc01 s
    have h2 := hαβ i
    have hα : α i ≤ Sa := Finset.single_le_sum (fun j _ => (hαβ j).1.le) (Finset.mem_univ i)
    have hβ : β i ≤ Sb := Finset.single_le_sum (fun j _ => (hαβ j).2.le) (Finset.mem_univ i)
    have h3 : (1 - c s) * α i + c s * β i ≤ Sab := by
      have : (1 - c s) * α i ≤ α i := by nlinarith only [h1.1, h2.1]
      have : c s * β i ≤ β i := by nlinarith only [h1.2, h2.2]
      linarith
    calc ε s i ≤ ρ * Sab := mul_le_mul_of_nonneg_left h3 hρ.le
      _ ≤ m' := hρS
  have hlin : ∀ s (w : Fin n → ℝ), ∑ i, ε s i * w i =
      ρ * ((1 - c s) * ∑ i, α i * w i + c s * ∑ i, β i * w i) := by
    intro s w
    have : ∀ i, ε s i * w i = ρ * (1 - c s) * (α i * w i) + ρ * c s * (β i * w i) :=
      fun i => by simp only [hεdef]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  have hsum : ∀ s, ∑ i, ε s i = ρ * ((1 - c s) * Sa + c s * Sb) := by
    intro s
    have := hlin s (fun _ => 1)
    simp only [mul_one] at this
    exact this
  have hsumle : ∀ s, ∑ i, ε s i ≤ ρ * Sab := by
    intro s
    rw [hsum s]
    have h1 := hc01 s
    have : (1 - c s) * Sa + c s * Sb ≤ Sab := by
      have : (1 - c s) * Sa ≤ Sa := by nlinarith only [h1.1, hSa0]
      have : c s * Sb ≤ Sb := by nlinarith only [h1.2, hSb0]
      linarith
    exact mul_le_mul_of_nonneg_left this hρ.le
  have hε₂' : ∀ s i, 0 ≤ ε s i ∧ ε s i ≤ ε₂ := fun s i =>
    ⟨(hεpos s i).le, (hεle s i).trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεW' : ∀ s i, 0 ≤ ε s i ∧ ε s i ≤ εW := fun s i => ⟨(hεpos s i).le,
    (hεle s i).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hεX' : ∀ s i, 0 ≤ ε s i ∧ ε s i ≤ εX := fun s i => ⟨(hεpos s i).le,
    (hεle s i).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hεb' : ∀ s i, ε s i ≤ εb := fun s i => (hε₂' s i).2.trans hε₂b
  -- the states along the segment
  have hX : ∀ s, ∃ x : ℝ → ℝ, finiteHorizon_Admissible g (fun _ => univ) x0 T x
      (needleMultiControl yh σ v (ε s)) ∧ ∀ t ∈ S, |x t - xh t| ≤ K * ∑ i, ε s i :=
    fun s => hstate (ε s) (hε₂' s)
  choose X hXadm hXK using hX
  have hXtube : ∀ s, ∀ t ∈ S, |X s t - xh t| ≤ 1 := by
    intro s t ht
    have h1 := hXK s t ht
    have h2 : K * ∑ i, ε s i ≤ K * (ρ * Sab) := mul_le_mul_of_nonneg_left (hsumle s) hK
    have h3 : ρ * Sab ≤ 1 / (K + 1) := hρS.trans (min_le_right _ _)
    have h4 : K * (1 / (K + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hK
    linarith
  -- continuity of the endpoint along the segment
  set Y : ℝ × ℝ → ℝ := fun p =>
    yh p.2 + ∑ i, needleRamp (σ i) (ε p.1 i) p.2 * (v i - yh p.2) with hYdef
  have hεc : ∀ i, Continuous fun s => ε s i := fun i =>
    continuous_const.mul (((continuous_const.sub hcc).mul continuous_const).add
      (hcc.mul continuous_const))
  have hYc : ContinuousOn Y (univ ×ˢ S) := by
    have hy2 : ContinuousOn (fun p : ℝ × ℝ => yh p.2) (univ ×ˢ S) :=
      hyc.comp continuous_snd.continuousOn fun p hp => hp.2
    exact hy2.add (continuousOn_finsetSum _ fun i _ =>
      (needleRamp_continuous_param (hεc i) fun s => (hεpos s i).ne').continuousOn.mul
        (continuousOn_const.sub hy2))
  have hU : UniformContinuousOn Y (Icc 0 1 ×ˢ S) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hYc.mono (prod_mono (subset_univ _) subset_rfl))
  have hGc : ContinuousOn (fun s => X s T - x1) (Icc 0 1) := by
    refine Metric.continuousOn_iff.2 fun s₀ hs₀ ε' hε' => ?_
    obtain ⟨δ, hδ, hδY⟩ := Metric.uniformContinuousOn_iff.1 hU (ε' / (Cg + 1)) (by positivity)
    refine ⟨δ, hδ, fun s hs hss => ?_⟩
    have hb := hgron (X s) (needleMultiControl yh σ v (ε s)) (X s₀)
      (needleMultiControl yh σ v (ε s₀)) (ε' / (Cg + 1)) (by rw [(hXadm s).1, (hXadm s₀).1])
      (hXadm s).2.1 (hXadm s₀).2.1 (fun t ht => ⟨hXtube s t ht, hXtube s₀ t ht,
        hyB _ (hεb' s) t ht, hyB _ (hεb' s₀) t ht, by
          have hd : dist (s, t) (s₀, t) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hss
          have := hδY (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hd
          rw [Real.dist_eq] at this
          exact this.le⟩) T ⟨hT.le, le_rfl⟩
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    have : Cg * (ε' / (Cg + 1)) < ε' := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  -- the first-order expansions along the segment
  have hEX : ∀ s ∈ Icc (0 : ℝ) 1,
      |(X s T - x1) - ρ * ((1 - s) * bp + s * bm)| ≤ η * (ρ * Sab) := by
    intro s hs
    have h := hexpX (ε s) (X s) (hεX' s) (hXadm s) (hXK s)
    rw [needleMulti_W_g hg.2.2.1 hT.le (hXadm s)
        (needleMultiControl_continuousOn hyc σ v (ε s)),
      needleMulti_W_g hg.2.2.1 hT.le hh hyc, hx1] at h
    have e : ∑ i, ε s i * (finiteHorizon_H g g (σ i) (xh (σ i)) (v i) (μ (σ i) - 1) -
        finiteHorizon_H g g (σ i) (xh (σ i)) (yh (σ i)) (μ (σ i) - 1)) =
        ρ * ((1 - s) * bp + s * bm) := by
      have := hlin s e2
      rw [hcs s hs] at this
      exact this
    rw [e] at h
    have e2' : X s T - x0 - (x1 - x0) - ρ * ((1 - s) * bp + s * bm) =
        (X s T - x1) - ρ * ((1 - s) * bp + s * bm) := by ring
    rw [e2'] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hsumle s) hη.le)
  have hEW : ∀ s ∈ Icc (0 : ℝ) 1,
      |finiteHorizon_W f T (X s) (needleMultiControl yh σ v (ε s)) - finiteHorizon_W f T xh yh -
        ρ * ((1 - s) * ap + s * am)| ≤ η * (ρ * Sab) := by
    intro s hs
    have h := hexpW (ε s) (X s) (hεW' s) (hXadm s) (hXK s)
    have e : ∑ i, ε s i * (finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (ψ (σ i)) -
        finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (ψ (σ i))) =
        ρ * ((1 - s) * ap + s * am) := by
      have := hlin s e1
      rw [hcs s hs] at this
      exact this
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hsumle s) hη.le)
  -- the sign change and the intermediate value theorem
  have hG0 : 0 < X 0 T - x1 := by
    have h := hEX 0 ⟨le_rfl, zero_le_one⟩
    rw [abs_le] at h
    have : 0 < ρ * bp - η * (ρ * Sab) := by
      have : η * (ρ * Sab) = ρ * (η * Sab) := by ring
      rw [this, ← mul_sub]
      exact mul_pos hρ (by linarith)
    have e : ρ * ((1 - 0) * bp + 0 * bm) = ρ * bp := by ring
    linarith [h.1]
  have hG1 : X 1 T - x1 < 0 := by
    have h := hEX 1 ⟨zero_le_one, le_rfl⟩
    rw [abs_le] at h
    have : ρ * bm + η * (ρ * Sab) < 0 := by
      have : ρ * bm + η * (ρ * Sab) = ρ * (bm + η * Sab) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg hρ (by linarith)
    have e : ρ * ((1 - 1) * bp + 1 * bm) = ρ * bm := by ring
    linarith [h.2]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hGc ⟨hG1.le, hG0.le⟩
  simp only at hs0
  -- at the crossing time the payoff is higher
  have hb : |(1 - s) * bp + s * bm| ≤ η * Sab := by
    have h := hEX s hs
    rw [hs0, zero_sub, abs_neg, abs_mul, abs_of_pos hρ] at h
    have e : η * (ρ * Sab) = ρ * (η * Sab) := by ring
    rw [e] at h
    exact le_of_mul_le_mul_left h hρ
  have ha := coneCrossing_algebra (by linarith) (by rw [← hQdef, ← hDdef]; exact hη3) hb
  have hW := hEW s hs
  rw [abs_le] at hW
  have hcomp := hopt (X s) (needleMultiControl yh σ v (ε s)) ⟨hXadm s, by linarith⟩
    (needleMultiControl_continuousOn hyc σ v (ε s))
  have : 0 < ρ * ((1 - s) * ap + s * am) - η * (ρ * Sab) := by
    have : ρ * ((1 - s) * ap + s * am) - η * (ρ * Sab) =
        ρ * (((1 - s) * ap + s * am) - η * Sab) := by ring
    rw [this]
    exact mul_pos hρ (by linarith)
  linarith [hW.1]

/-- The maximum condition gives stationarity: if `v ↦ λ₀ f(t, z, v) + λ g(t, z, v)` is maximal
at `w`, then `λ₀ f_y + λ g_y = 0` there (Theorem 7.2's (7.9) from Theorem 7.3's (7.15)). -/
theorem fixedEndpoint_stationary {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {lam0 l t z w : ℝ}
    (hmax : ∀ v, lam0 * f t z v + l * g t z v ≤ lam0 * f t z w + l * g t z w) :
    lam0 * fy t z w + l * gy t z w = 0 := by
  have hd : HasDerivAt (fun v => lam0 * f t z v + l * g t z v)
      (lam0 * fy t z w + l * gy t z w) w :=
    ((hf.2.1 t z w).const_mul lam0).add ((hg.2.1 t z w).const_mul l)
  exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hd

/-- **Fixed-endpoint maximum principle with `λ₀`** (Acemoglu, Theorems 7.2 and 7.3 corrected,
scalar state, control set `ℝ`, MS pp. 265–268). Let `f, g` be `C¹` (`variational_C1`) and
`(x̂, ŷ)` an admissible pair of the fixed-endpoint problem on `[0, t₁]` with continuous control,
optimal among continuous-control pairs with the same endpoint. Then there are `λ₀ ≥ 0` and a
`C¹` costate `λ` with `(λ₀, λ(t₁)) ≠ 0`, `λ̇ = −(λ₀ f_x + λ g_x)` on `[0, t₁]` and the maximum
condition `λ₀ f(t, x̂, v) + λ g(t, x̂, v) ≤ λ₀ f(t, x̂, ŷ) + λ g(t, x̂, ŷ)` for all
`t ∈ [0, t₁]`, `v ∈ ℝ`. -/
theorem fixedEndpoint_maxPrinciple {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {x0 x1 T : ℝ} (hT : 0 < T)
    {xh yh : ℝ → ℝ} (had : finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T xh yh)
    (hyc : ContinuousOn yh (Icc 0 T))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      ∀ t ∈ Icc 0 T, ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
        lam0 * f t (xh t) (yh t) + lam t * g t (xh t) (yh t) := by
  have hh := had.1
  obtain ⟨-, hxd, -⟩ := hh
  set S := Icc (0 : ℝ) T with hSdef
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hf' := hf
  have hg' := hg
  obtain ⟨-, -, hfc, hfxc, -⟩ := hf'
  obtain ⟨-, -, hgc, hgxc, -⟩ := hg'
  -- the costates of the payoff and of the endpoint
  set cl : ℝ → ℝ := fun t => (projIcc 0 T hT.le t : ℝ) with hcldef
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclm : ∀ t, cl t ∈ S := fun t => (projIcc 0 T hT.le t).2
  have hclt : ∀ t ∈ S, cl t = t := fun t ht => by simp [hcldef, projIcc_of_mem hT.le ht]
  set A : ℝ → ℝ := fun t => gx (cl t) (xh (cl t)) (yh (cl t)) with hAdef
  set Bf : ℝ → ℝ := fun t => fx (cl t) (xh (cl t)) (yh (cl t)) with hBdef
  have hAc : Continuous A :=
    (variational_continuousOn_comp hgxc hxc hyc).comp_continuous hclc hclm
  have hBc : Continuous Bf :=
    (variational_continuousOn_comp hfxc hxc hyc).comp_continuous hclc hclm
  have hAt : ∀ t ∈ S, A t = gx t (xh t) (yh t) := fun t ht => by simp only [hAdef, hclt t ht]
  have hBt : ∀ t ∈ S, Bf t = fx t (xh t) (yh t) := fun t ht => by simp only [hBdef, hclt t ht]
  obtain ⟨ψ, hψd, hψT⟩ := variational_linear_solution (a := fun t => -A t)
    (b := fun t => -Bf t) hAc.neg hBc.neg T 0
  obtain ⟨μ, hμd, hμT⟩ := variational_linear_solution (a := fun t => -A t) (b := fun _ => 0)
    hAc.neg continuous_const T 1
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψd t).continuousAt
  have hμc : Continuous μ := continuous_iff_continuousAt.2 fun t => (hμd t).continuousAt
  have hψ'c : Continuous fun t => -A t * ψ t + -Bf t := (hAc.neg.mul hψc).add hBc.neg
  have hμ'c : Continuous fun t => -A t * μ t + 0 := (hAc.neg.mul hμc).add continuous_const
  have hψeq : ∀ t ∈ S, -A t * ψ t + -Bf t =
      -(fx t (xh t) (yh t) + ψ t * gx t (xh t) (yh t)) := fun t ht => by
    rw [hAt t ht, hBt t ht]; ring
  have hμeq : ∀ t ∈ S, -A t * μ t + 0 =
      -(gx t (xh t) (yh t) + (μ t - 1) * gx t (xh t) (yh t)) := fun t ht => by
    rw [hAt t ht]; ring
  -- the first-order effects of a needle
  set E : ℝ → ℝ → ℝ × ℝ := fun τ v =>
    (finiteHorizon_H f g τ (xh τ) v (ψ τ) - finiteHorizon_H f g τ (xh τ) (yh τ) (ψ τ),
      finiteHorizon_H g g τ (xh τ) v (μ τ - 1) -
        finiteHorizon_H g g τ (xh τ) (yh τ) (μ τ - 1)) with hEdef
  have hEc : ∀ v, ContinuousOn (fun τ => E τ v) S := fun v =>
    (((variational_continuousOn_comp hfc hxc continuousOn_const).add
      (hψc.continuousOn.mul (variational_continuousOn_comp hgc hxc continuousOn_const))).sub
      ((variational_continuousOn_comp hfc hxc hyc).add
      (hψc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc)))).prodMk
    (((variational_continuousOn_comp hgc hxc continuousOn_const).add
      ((hμc.continuousOn.sub continuousOn_const).mul
        (variational_continuousOn_comp hgc hxc continuousOn_const))).sub
      ((variational_continuousOn_comp hgc hxc hyc).add
      ((hμc.continuousOn.sub continuousOn_const).mul
        (variational_continuousOn_comp hgc hxc hyc))))
  by_cases hsep : ∃ l0 ν : ℝ, (l0, ν) ≠ 0 ∧ 0 ≤ l0 ∧
      ∀ τ ∈ Ioo 0 T, ∀ v, l0 * (E τ v).1 + ν * (E τ v).2 ≤ 0
  · obtain ⟨l0, ν, hne, hl0, hle⟩ := hsep
    have hlc : Continuous fun t => l0 * ψ t + ν * μ t :=
      (continuous_const.mul hψc).add (continuous_const.mul hμc)
    refine ⟨l0, fun t => l0 * ψ t + ν * μ t, hl0, ?_, fun t ht => ?_, fun t ht v => ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [hψT, hμT, mul_zero, zero_add, mul_one] at h2
      exact hne (Prod.ext h1 h2)
    · refine (((hψd t).const_mul l0).add ((hμd t).const_mul ν)).congr_deriv ?_
      rw [hAt t ht, hBt t ht]
      ring
    · have hcl : closure (Ioo 0 T) = S := closure_Ioo hT.ne
      have hlhs : ContinuousOn (fun t => l0 * f t (xh t) v +
          (l0 * ψ t + ν * μ t) * g t (xh t) v) S :=
        (continuousOn_const.mul (variational_continuousOn_comp hfc hxc continuousOn_const)).add
          (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc continuousOn_const))
      have hrhs : ContinuousOn (fun t => l0 * f t (xh t) (yh t) +
          (l0 * ψ t + ν * μ t) * g t (xh t) (yh t)) S :=
        (continuousOn_const.mul (variational_continuousOn_comp hfc hxc hyc)).add
          (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc))
      refine le_on_closure (s := Ioo 0 T) (fun τ hτ => ?_) (hcl ▸ hlhs) (hcl ▸ hrhs)
        (hcl ▸ ht)
      have h := hle τ hτ v
      have e : l0 * (E τ v).1 + ν * (E τ v).2 =
          (l0 * f τ (xh τ) v + (l0 * ψ τ + ν * μ τ) * g τ (xh τ) v) -
            (l0 * f τ (xh τ) (yh τ) + (l0 * ψ τ + ν * μ τ) * g τ (xh τ) (yh τ)) := by
        simp only [hEdef, finiteHorizon_H]
        ring
      linarith
  · exfalso
    push Not at hsep
    obtain ⟨n, τ, v, α, β, hτ, hc⟩ := coneCrossing_of_no_separation hsep
    obtain ⟨σ, hinj, hσ, hc'⟩ := coneCrossing_perturb (fun i => (hτ i).1)
      (fun i => (hEc (v i)).continuousAt (Icc_mem_nhds (hτ i).1.1 (hτ i).1.2)) hc
    exact fixedEndpoint_needle_contradiction hf hg hT had hyc hopt hψd hψ'c hψT hψeq
      (fun t => hμd t) hμ'c hμT hμeq hinj hσ (fun i => (hτ i).2) hc'

/-- **Fixed-endpoint maximum principle, full form** (Acemoglu, Theorems 7.2 and 7.3 corrected,
scalar state, control set `ℝ`): `fixedEndpoint_maxPrinciple` together with the stationarity
condition `λ₀ f_y + λ g_y = 0` on `[0, t₁]`. -/
theorem fixedEndpoint_maxPrinciple_full {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {x0 x1 T : ℝ} (hT : 0 < T)
    {xh yh : ℝ → ℝ} (had : finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T xh yh)
    (hyc : ContinuousOn yh (Icc 0 T))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      (∀ t ∈ Icc 0 T, lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
        lam0 * f t (xh t) (yh t) + lam t * g t (xh t) (yh t) := by
  obtain ⟨lam0, lam, h0, hnt, hadj, hmax⟩ := fixedEndpoint_maxPrinciple hf hg hT had hyc hopt
  exact ⟨lam0, lam, h0, hnt, hadj, fun t ht => fixedEndpoint_stationary hf hg (hmax t ht), hmax⟩

end FixedEndpointMaxPrinciple

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Halkin's infinite-horizon maximum principle: corrected Theorem 7.9 in full

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.9 (MS p. 276), corrected with the
abnormal multiplier (Halkin 1974; `InfHorizonMaxPrincipleMult`, correction 15), now with the
maximum condition and from any initial time.

* `theorem_7_9`: for `C¹` data (`variational_C1`) and an optimal pair from `(0, x₀)` with
  continuous control, `InfHorizonMaxPrincipleMult f g fx fy gx gy 0 x̂ ŷ` holds: `λ₀ ≥ 0`,
  `(λ₀, λ(0)) ≠ 0`, the maximum condition over `v ∈ ℝ`, `λ₀ f_y + λ g_y = 0` and
  `λ̇ = −(λ₀ f_x + λ g_x)` for all `t ≥ 0`. Proof: on each `[0, n + 1]` the restricted pair is
  optimal for the fixed-endpoint problem (`halkin_restrict`), so the fixed-endpoint maximum
  principle (`fixedEndpoint_maxPrinciple`) gives normalised multipliers; the costate is linear in
  `(λ₀, λ(0))` and the maximum condition is closed in it, so the admissible normalised multipliers
  form a decreasing sequence of nonempty compact sets (Cantor's intersection theorem).
  Stationarity follows from the maximum condition (`fixedEndpoint_stationary`).
* `infHorizon_shift_admissible`: time shifts preserve admissibility and payoffs;
  `theorem_7_9_general`: the corrected Theorem 7.9 from any initial time `t₀`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section HalkinMaxPrinciple

variable {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- **Theorem 7.9 corrected, in full** (Halkin 1974; Acemoglu, MS p. 276). Let `f, g` be `C¹`
(`variational_C1`) and `(x̂, ŷ)` optimal for the infinite-horizon problem from `(0, x₀)`
(`InfHorizonOptimal`), with `ŷ` continuous. Then `InfHorizonMaxPrincipleMult` holds: there are
`λ₀ ≥ 0` and a costate `λ` with `(λ₀, λ(0)) ≠ 0`, the maximum condition
`λ₀ f(t, x̂, v) + λ g(t, x̂, v) ≤ λ₀ f(t, x̂, ŷ) + λ g(t, x̂, ŷ)` for all `v ∈ ℝ`,
`λ₀ f_y + λ g_y = 0` and `λ̇ = −(λ₀ f_x + λ g_x)` along `(x̂, ŷ)` for all `t ≥ 0`. -/
theorem theorem_7_9 (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh) :
    InfHorizonMaxPrincipleMult f g fx fy gx gy 0 xh yh := by
  have hh := hopt.1
  have hcl : Continuous fun t : ℝ => max t 0 := by fun_prop
  have hclm : ∀ t, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right _ _)
  have hxc : Continuous fun t => xh (max t 0) := hh.cont.comp_continuous hcl hclm
  have hpath : Continuous fun t : ℝ => (max t 0, xh (max t 0), yh (max t 0)) :=
    hcl.prodMk (hxc.prodMk (hy.comp hcl))
  set A : ℝ → ℝ := fun t => gx (max t 0) (xh (max t 0)) (yh (max t 0)) with hAdef
  set Bf : ℝ → ℝ := fun t => fx (max t 0) (xh (max t 0)) (yh (max t 0)) with hBdef
  have hAc : Continuous A := hg.2.2.2.1.comp hpath
  have hBc : Continuous Bf := hf.2.2.2.1.comp hpath
  have hAt : ∀ t, 0 ≤ t → A t = gx t (xh t) (yh t) := fun t ht => by
    simp only [hAdef, max_eq_left ht]
  have hBt : ∀ t, 0 ≤ t → Bf t = fx t (xh t) (yh t) := fun t ht => by
    simp only [hBdef, max_eq_left ht]
  obtain ⟨φ, hφd, hφ0⟩ := variational_linear_solution (a := fun t => -A t) (b := fun _ => 0)
    hAc.neg continuous_const 0 1
  obtain ⟨ψ, hψd, hψ0⟩ := variational_linear_solution (a := fun t => -A t)
    (b := fun t => -Bf t) hAc.neg hBc.neg 0 0
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψd t).continuousAt
  -- the maximum condition at `(t, v)` for the normalised multiplier `p = (λ₀, λ(0))`
  set Mx : ℝ → ℝ → ℝ × ℝ → Prop := fun t v p =>
    p.1 * f t (xh t) v + (p.2 * φ t + p.1 * ψ t) * g t (xh t) v ≤
      p.1 * f t (xh t) (yh t) + (p.2 * φ t + p.1 * ψ t) * g t (xh t) (yh t) with hMxdef
  have hMxc : ∀ t v, IsClosed {p : ℝ × ℝ | Mx t v p} := fun t v => by
    simp only [hMxdef]
    exact isClosed_le (by fun_prop) (by fun_prop)
  set Kn : ℕ → Set (ℝ × ℝ) := fun n => {p | ‖p‖ = 1} ∩ {p | 0 ≤ p.1} ∩
    ⋂ t ∈ Icc (0 : ℝ) (n + 1), ⋂ v : ℝ, {p | Mx t v p} with hKn
  have hKcl : ∀ n, IsClosed (Kn n) := fun n =>
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_fst)).inter
      (isClosed_biInter fun t _ => isClosed_iInter fun v => hMxc t v)
  have hKmono : ∀ n, Kn (n + 1) ⊆ Kn n := by
    intro n p hp
    simp only [hKn, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hp ⊢
    refine ⟨hp.1, fun t ht v => hp.2 t ⟨ht.1, ht.2.trans ?_⟩ v⟩
    push_cast
    linarith
  have hKne : ∀ n, (Kn n).Nonempty := by
    intro n
    set T : ℝ := n + 1 with hTdef
    have hT : 0 < T := by positivity
    obtain ⟨hadm, hoptT⟩ := halkin_restrict hf hg hopt hy hT.le
    obtain ⟨lam0, lam, h0, hnt, hadj, hmax⟩ :=
      fixedEndpoint_maxPrinciple hf hg hT hadm hy.continuousOn hoptT
    have hδd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => lam t - (lam 0 * φ t + lam0 * ψ t))
        (-A t * (lam t - (lam 0 * φ t + lam0 * ψ t))) (Icc 0 T) t := by
      intro t ht
      have hd := ((hadj t ht).sub (((hφd t).const_mul (lam 0)).add ((hψd t).const_mul lam0)))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [hAt t ht.1, hBt t ht.1]
      ring
    have hrep : ∀ t ∈ Icc 0 T, lam t = lam 0 * φ t + lam0 * ψ t := by
      have h := halkin_linear_unique (T := T) hAc.neg.continuousOn hδd (by simp [hφ0, hψ0])
      exact fun t ht => sub_eq_zero.1 (h t ht)
    have hp0 : (lam0, lam 0) ≠ 0 := by
      intro h0'
      have h1 : lam0 = 0 := congrArg Prod.fst h0'
      have h2 : lam 0 = 0 := congrArg Prod.snd h0'
      rcases hnt with h | h
      · exact h h1
      · apply h
        rw [hrep T ⟨hT.le, le_rfl⟩, h1, h2]
        ring
    have hN : 0 < ‖(lam0, lam 0)‖ := norm_pos_iff.2 hp0
    refine ⟨‖(lam0, lam 0)‖⁻¹ • (lam0, lam 0), ?_⟩
    simp only [hKn, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, fun t ht v => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    · simp only [Prod.smul_fst, smul_eq_mul]
      positivity
    · have h1 := mul_le_mul_of_nonneg_left (hmax t ht v) (inv_nonneg.2 hN.le)
      rw [hrep t ht] at h1
      simp only [hMxdef, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have e1 : ‖(lam0, lam 0)‖⁻¹ * lam0 * f t (xh t) v + (‖(lam0, lam 0)‖⁻¹ * lam 0 * φ t +
          ‖(lam0, lam 0)‖⁻¹ * lam0 * ψ t) * g t (xh t) v = ‖(lam0, lam 0)‖⁻¹ *
          (lam0 * f t (xh t) v + (lam 0 * φ t + lam0 * ψ t) * g t (xh t) v) := by ring
      have e2 : ‖(lam0, lam 0)‖⁻¹ * lam0 * f t (xh t) (yh t) + (‖(lam0, lam 0)‖⁻¹ * lam 0 *
          φ t + ‖(lam0, lam 0)‖⁻¹ * lam0 * ψ t) * g t (xh t) (yh t) = ‖(lam0, lam 0)‖⁻¹ *
          (lam0 * f t (xh t) (yh t) + (lam 0 * φ t + lam0 * ψ t) * g t (xh t) (yh t)) := by
        ring
      rw [e1, e2]
      exact h1
  have hK0 : IsCompact (Kn 0) :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).of_isClosed_subset (hKcl 0) fun p hp => by
      simpa using hp.1.1
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kn hKmono
    hKne hK0 hKcl
  simp only [mem_iInter, hKn, mem_inter_iff, mem_ofPred_eq] at hp
  have hmaxp : ∀ t, 0 ≤ t → ∀ v, Mx t v p := by
    intro t ht v
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (hp n).2 t ⟨ht, by linarith⟩ v
  refine ⟨p.1, fun t => p.2 * φ t + p.1 * ψ t, (hp 0).1.2, ?_, fun t ht v => hmaxp t ht v,
    fun t ht => fixedEndpoint_stationary hf hg (hmaxp t ht), fun t ht => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : p = 0 := Prod.ext hcon.1 (by simpa [hφ0, hψ0] using hcon.2)
    have h2 := (hp 0).1.1
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  · have hd := ((hφd t).const_mul p.2).add ((hψd t).const_mul p.1)
    refine hd.congr_deriv ?_
    rw [hAt t ht, hBt t ht]
    ring

/-- **Time shifts** of the infinite-horizon problem: if `F'(t) = F(t + c)`, `G'(t) = G(t + c)`,
`x'(t) = x(t + c)`, `y'(t) = y(t + c)` and `a = b + c`, then `(x, y)` admissible from `(a, x₀)`
for `(F, G)` makes `(x', y')` admissible from `(b, x₀)` for `(F', G')`, with the same payoff. -/
theorem infHorizon_shift_admissible {F G F' G' : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ} (habc : a = b + c)
    (hF : ∀ t, F' t = F (t + c)) (hG : ∀ t, G' t = G (t + c)) {x y x' y' : ℝ → ℝ}
    (hx : ∀ t, x' t = x (t + c)) (hy : ∀ t, y' t = y (t + c))
    (h : InfHorizonAdmissible F G a x0 x1 x y) :
    InfHorizonAdmissible F' G' b x0 x1 x' y' ∧
      infHorizonPayoff F' b x' y' = infHorizonPayoff F a x y := by
  have hxe : x' = fun t => x (t + c) := funext hx
  have hfe : ∀ t, F' t (x' t) (y' t) = F (t + c) (x (t + c)) (y (t + c)) := fun t => by
    rw [hF, hx, hy]
  have hge : ∀ t, G' t (x' t) (y' t) = G (t + c) (x (t + c)) (y (t + c)) := fun t => by
    rw [hG, hx, hy]
  have hint : ∀ (Φ : ℝ → ℝ), (∀ T, IntervalIntegrable Φ volume a T) →
      ∀ T, IntervalIntegrable (fun t => Φ (t + c)) volume b T := by
    intro Φ hΦ T
    have := (hΦ (T + c)).comp_add_right c
    rwa [habc, add_sub_cancel_right, add_sub_cancel_right] at this
  have hconv : ∀ T, ∫ t in b..T, F' t (x' t) (y' t) =
      ∫ t in a..(T + c), F t (x t) (y t) := by
    intro T
    rw [intervalIntegral.integral_congr fun t _ => hfe t,
      intervalIntegral.integral_comp_add_right (fun t => F t (x t) (y t)) c, habc]
  have hshift : Tendsto (fun T : ℝ => T + c) atTop atTop := tendsto_atTop_add_const_right _ c
    tendsto_id
  have hlim : Tendsto (fun T => ∫ t in b..T, F' t (x' t) (y' t)) atTop
      (𝓝 (infHorizonPayoff F a x y)) := by
    simp_rw [hconv]
    exact h.tendsto_payoff.comp hshift
  obtain ⟨S, hSc, hSd⟩ := h.deriv
  refine ⟨⟨by rw [hx, ← habc, h.init], ?_, ⟨(fun t => t + c) ⁻¹' S,
      hSc.preimage (add_left_injective c), fun t ht hts => ?_⟩, fun ε hε => ?_,
      fun T => ?_, fun T => ?_, ⟨_, hlim⟩⟩, infHorizonPayoff_eq_of_tendsto hlim⟩
  · rw [hxe]
    refine h.cont.comp (continuous_id.add continuous_const).continuousOn fun t ht => ?_
    simp only [mem_Ici] at ht ⊢
    linarith
  · have hd := (hSd (t + c) (by linarith) hts).comp_add_const t c
    rw [hge t, hxe]
    exact hd
  · exact (hshift.eventually (h.limGe ε hε)).mono fun t ht => by rw [hx]; exact ht
  · simp_rw [hfe]
    exact hint (fun t => F t (x t) (y t)) h.intf T
  · simp_rw [hge]
    exact hint (fun t => G t (x t) (y t)) h.intg T

/-- **Theorem 7.9 corrected, from any initial time `t₀`** (Acemoglu, MS p. 276): for `C¹` data
and an optimal pair from `(t₀, x₀)` with continuous control, `InfHorizonMaxPrincipleMult` holds
from `t₀`: `λ₀ ≥ 0`, `(λ₀, λ(t₀)) ≠ 0`, the maximum condition, `λ₀ f_y + λ g_y = 0` and
`λ̇ = −(λ₀ f_x + λ g_x)` for all `t ≥ t₀`. Proof: shift time by `t₀` and apply `theorem_7_9`. -/
theorem theorem_7_9_general {t0 : ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) (hopt : InfHorizonOptimal f g t0 x0 x1 xh yh)
    (hy : Continuous yh) : InfHorizonMaxPrincipleMult f g fx fy gx gy t0 xh yh := by
  set f' : ℝ → ℝ → ℝ → ℝ := fun t => f (t + t0) with hf'def
  set g' : ℝ → ℝ → ℝ → ℝ := fun t => g (t + t0) with hg'def
  have hsh : Continuous fun p : ℝ × ℝ × ℝ => (p.1 + t0, p.2.1, p.2.2) := by fun_prop
  have hf' : variational_C1 f' (fun t => fx (t + t0)) (fun t => fy (t + t0)) :=
    ⟨fun t => hf.1 (t + t0), fun t => hf.2.1 (t + t0), hf.2.2.1.comp hsh,
      hf.2.2.2.1.comp hsh, hf.2.2.2.2.comp hsh⟩
  have hg' : variational_C1 g' (fun t => gx (t + t0)) (fun t => gy (t + t0)) :=
    ⟨fun t => hg.1 (t + t0), fun t => hg.2.1 (t + t0), hg.2.2.1.comp hsh,
      hg.2.2.2.1.comp hsh, hg.2.2.2.2.comp hsh⟩
  obtain ⟨hadm', hpay'⟩ := infHorizon_shift_admissible (F' := f') (G' := g') (b := 0)
    (x' := fun t => xh (t + t0)) (y' := fun t => yh (t + t0)) (zero_add t0).symm
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hopt.1
  have hopt' : InfHorizonOptimal f' g' 0 x0 x1 (fun t => xh (t + t0)) (fun t => yh (t + t0)) := by
    refine ⟨hadm', fun x y hxy => ?_⟩
    obtain ⟨hadm, hpay⟩ := infHorizon_shift_admissible (F := f') (G := g') (F' := f) (G' := g)
      (a := 0) (b := t0) (c := -t0) (x' := fun t => x (t + -t0)) (y' := fun t => y (t + -t0))
      (by ring) (fun t => by simp [hf'def]) (fun t => by simp [hg'def]) (fun _ => rfl)
      (fun _ => rfl) hxy
    rw [← hpay, hpay']
    exact hopt.2 _ _ hadm
  obtain ⟨lam0, lam, h0, hnt, hmax, hstat, hadj⟩ :=
    theorem_7_9 hf' hg' hopt' (hy.comp (continuous_id.add continuous_const))
  refine ⟨lam0, fun t => lam (t - t0), h0, by simpa using hnt, fun t ht v => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have := hmax (t - t0) (by linarith) v
    simpa [hf'def, hg'def] using this
  · have := hstat (t - t0) (by linarith)
    simpa using this
  · have := (hadj (t - t0) (by linarith)).comp_sub_const t t0
    simpa using this

end HalkinMaxPrinciple

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The converse half of the Lyapunov–Perron theorem (for Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, the analytic core of
the converse: a solution of `u̇ = Lu + N(u)` that stays bounded on `[0, ∞)` lies on the graph
constructed by `lyapunovPerron_stable`.

Let `L` have an exponential dichotomy (`P_s + P_u = 1`, constants `K, α`). If `ḋ = Ld + Δ(t)` with
`‖Δ‖ ≤ D` and `d` bounded on `[0, ∞)`, then `‖P_s d(t)‖ ≤ K e^{-αt}‖P_s d(0)‖ + KD/α`, and
`‖P_u d(t)‖ ≤ KD/α`: the unstable part has no free initial value, since
`P_u d(t) = e^{-(T-t)L} P_u d(T) - ∫ₜᵀ e^{-(s-t)L} P_u Δ(s) ds` for every `T ≥ t` and the first
term vanishes as `T → ∞`. Applied to the difference of two bounded solutions this shows that a
bounded solution is determined by the stable part of its initial value.

* `lpConverse_step`: the estimate above.
* `lpConverse_diff`: two bounded solutions satisfy `‖u(t) - v(t)‖ ≤ 2K‖P_s(u(0) - v(0))‖` and
  `‖P_u(u(t) - v(t))‖ ≤ (Kℓ/α)(2K)‖P_s(u(0) - v(0))‖`.
* `lyapunovPerron_converse`: `lyapunovPerron_stable` with a Lipschitz graph map `h` and the
  converse: every bounded solution satisfies `u(t) = P_s u(t) + h(P_s u(t))` for all `t ≥ 0` and
  converges to `0`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace
open scoped NNReal

section LyapunovPerronConverse

variable {n : ℕ}

/-- For `ḋ = Ld + Δ`, the function `s ↦ e^{(t-s)L} d(s)` has derivative `e^{(t-s)L} Δ(s)`. -/
theorem lpConverse_hasDerivAt (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {d : ℝ → Fin n → ℝ}
    {w : Fin n → ℝ} {s : ℝ} (hd : HasDerivAt d (L (d s) + w) s) (t : ℝ) :
    HasDerivAt (fun s => exp ((t - s) • L) (d s)) (exp ((t - s) • L) w) s := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - s)).scomp s
    ((hasDerivAt_id s).const_sub t)
  refine (h1.clm_apply hd).congr_deriv ?_
  simp

/-- Bounded solutions of `ḋ = Ld + Δ(t)` on `[0, ∞)` with `‖Δ‖ ≤ D`: the stable part is at most
`K e^{-αt}‖P_s d(0)‖ + KD/α` and the unstable part at most `KD/α`. -/
theorem lpConverse_step (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {d Δ : ℝ → Fin n → ℝ} {D M : ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt d (L (d t) + Δ t) t)
    (hD : ∀ t, 0 ≤ t → ‖Δ t‖ ≤ D) (hM : ∀ t, 0 ≤ t → ‖d t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖Ps (d t)‖ ≤ K * Real.exp (-α * t) * ‖Ps (d 0)‖ + K * D / α ∧
      ‖Pu (d t)‖ ≤ K * D / α := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 le_rfl)
  have hcommS : ∀ (t : ℝ) v, Ps (exp (t • L) v) = exp (t • L) (Ps v) := by
    intro t v
    have h1 := hsum (exp (t • L) v)
    have h2 : exp (t • L) (Ps v + Pu v) = exp (t • L) v := by rw [hsum]
    rw [map_add, ← hcomm] at h2
    exact add_right_cancel (h1.trans h2.symm)
  have hg : ∀ s, 0 ≤ s → HasDerivAt (fun s => exp ((t - s) • L) (d s))
      (exp ((t - s) • L) (Δ s)) s := fun s hs0 => lpConverse_hasDerivAt L (hd s hs0) t
  have hgt : exp ((t - t) • L) (d t) = d t := by
    rw [sub_self]; exact dichotomy_exp_zero_apply L _
  constructor
  · have hf : ∀ s, 0 ≤ s → HasDerivAt (fun s => Ps (exp ((t - s) • L) (d s)))
        (Ps (exp ((t - s) • L) (Δ s))) s := fun s hs0 =>
      Ps.hasFDerivAt.comp_hasDerivAt s (hg s hs0)
    have hB : ∀ s, HasDerivAt (fun s => K * Real.exp (-α * t) * ‖Ps (d 0)‖ +
        K * D / α * Real.exp (-α * (t - s))) (K * Real.exp (-α * (t - s)) * D) s := by
      intro s
      have h1 : HasDerivAt (fun s => -α * (t - s)) α s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul (-α)
      refine ((h1.exp.const_mul (K * D / α)).const_add _).congr_deriv ?_
      field_simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (HasDerivAt.continuousOn fun s hs0 => hf s hs0.1)
      (fun s hs0 => (hf s hs0.1).hasDerivWithinAt) (ha := by
        rw [hcommS, sub_zero]
        have h1 := hs t ht (Ps (d 0))
        rw [hPs2] at h1
        have : 0 ≤ K * D / α * Real.exp (-α * t) := by positivity
        linarith) hB (fun s hs0 => by
        rw [hcommS]
        exact (hs _ (by linarith [hs0.2]) _).trans
          (mul_le_mul_of_nonneg_left (hD s hs0.1) (by positivity))) ⟨ht, le_rfl⟩
    simp only [hgt] at h
    simpa using h
  · have hT : ∀ T, t ≤ T → ‖Pu (d t)‖ ≤ K * Real.exp (-α * (T - t)) * M + K * D / α := by
      intro T htT
      have hf : ∀ s, 0 ≤ s → HasDerivAt
          (fun s => Pu (exp ((t - s) • L) (d s)) - Pu (d t))
          (Pu (exp ((t - s) • L) (Δ s))) s := fun s hs0 =>
        (Pu.hasFDerivAt.comp_hasDerivAt s (hg s hs0)).sub_const _
      have hB : ∀ s, HasDerivAt (fun s => K * D / α - K * D / α * Real.exp (-α * (s - t)))
          (K * Real.exp (-α * (s - t)) * D) s := by
        intro s
        have h1 : HasDerivAt (fun s => -α * (s - t)) (-α) s := by
          simpa using ((hasDerivAt_id s).sub_const t).const_mul (-α)
        refine ((h1.exp.const_mul (K * D / α)).const_sub _).congr_deriv ?_
        field_simp
      have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := t) (b := T)
        (HasDerivAt.continuousOn fun s hs0 => hf s (ht.trans hs0.1))
        (fun s hs0 => (hf s (ht.trans hs0.1)).hasDerivWithinAt) (ha := by
          rw [hgt]; simp) hB (fun s hs0 => by
          rw [hcomm, show t - s = -(s - t) by ring]
          exact (hu _ (by linarith [hs0.1]) _).trans
            (mul_le_mul_of_nonneg_left (hD s (ht.trans hs0.1)) (by positivity))) ⟨htT, le_rfl⟩
      have h2 : ‖Pu (exp ((t - T) • L) (d T))‖ ≤ K * Real.exp (-α * (T - t)) * M := by
        rw [hcomm, show t - T = -(T - t) by ring]
        exact (hu _ (by linarith) _).trans
          (mul_le_mul_of_nonneg_left (hM T (ht.trans htT)) (by positivity))
      have h3 := norm_sub_norm_le (Pu (d t)) (Pu (exp ((t - T) • L) (d T)))
      rw [norm_sub_rev] at h3
      have : 0 ≤ K * D / α * Real.exp (-α * (T - t)) := by positivity
      linarith
    have h1 : Tendsto (fun T : ℝ => -α * (T - t)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
        (tendsto_atTop_add_const_right _ _ tendsto_id)
    have hlim := (((Real.tendsto_exp_atBot.comp h1).const_mul K).mul_const M).add_const
      (K * D / α)
    rw [mul_zero, zero_mul, zero_add] at hlim
    exact ge_of_tendsto hlim ((eventually_ge_atTop t).mono hT)

/-- Two solutions of `u̇ = Lu + N(u)` that are bounded on `[0, ∞)` (`N` globally `ℓ`-Lipschitz,
`3Kℓ/α ≤ 1/2`) differ by at most `2K‖P_s(u(0) - v(0))‖`, and their unstable parts by at most
`(Kℓ/α)(2K)‖P_s(u(0) - v(0))‖`. In particular they are equal if `P_s u(0) = P_s v(0)`. -/
theorem lpConverse_diff (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) {u v : ℝ → Fin n → ℝ} {Mu Mv : ℝ}
    (hud : ∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t)
    (hvd : ∀ t, 0 ≤ t → HasDerivAt v (L (v t) + Nt (v t)) t)
    (hub : ∀ t, 0 ≤ t → ‖u t‖ ≤ Mu) (hvb : ∀ t, 0 ≤ t → ‖v t‖ ≤ Mv) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t - v t‖ ≤ 2 * K * ‖Ps (u 0 - v 0)‖ ∧
      ‖Pu (u t - v t)‖ ≤ K * ℓ / α * (2 * K) * ‖Ps (u 0 - v 0)‖ := by
  set c := K * ‖Ps (u 0 - v 0)‖
  have hdd : ∀ t, 0 ≤ t → HasDerivAt (fun t => u t - v t)
      (L (u t - v t) + (Nt (u t) - Nt (v t))) t := fun t ht => by
    refine ((hud t ht).sub (hvd t ht)).congr_deriv ?_
    rw [map_sub]; abel
  have hstep : ∀ M, (∀ t, 0 ≤ t → ‖u t - v t‖ ≤ M) → ∀ t, 0 ≤ t →
      ‖u t - v t‖ ≤ c + M / 2 ∧ ‖Pu (u t - v t)‖ ≤ K * (ℓ * M) / α := by
    intro M hM t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
    obtain ⟨h1, h2⟩ := lpConverse_step L Ps Pu hK hα hsum hPs2 hcomm hs hu hdd
      (D := ℓ * M) (fun t ht => by
        have := hN.dist_le_mul (u t) (v t)
        rw [dist_eq_norm, dist_eq_norm] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hM t ht) ℓ.2)) hM ht
    refine ⟨?_, h2⟩
    have h3 : ‖u t - v t‖ ≤ ‖Ps (u t - v t)‖ + ‖Pu (u t - v t)‖ := by
      conv_lhs => rw [← hsum (u t - v t)]
      exact norm_add_le _ _
    have h4 : K * Real.exp (-α * t) * ‖Ps (u 0 - v 0)‖ ≤ c := by
      have he : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have := norm_nonneg (Ps (u 0 - v 0))
      calc K * Real.exp (-α * t) * ‖Ps (u 0 - v 0)‖ ≤ K * 1 * ‖Ps (u 0 - v 0)‖ := by gcongr
        _ = c := by rw [mul_one]
    have h5 : K * (ℓ * M) / α = (3 * K * ℓ / α) * M / 3 := by ring
    have h6 : (3 * K * ℓ / α) * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hℓ hM0
    linarith
  have hiter : ∀ k : ℕ, ∀ t, 0 ≤ t → ‖u t - v t‖ ≤ 2 * c + (Mu + Mv) * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have hc : 0 ≤ c := by positivity
      have := norm_sub_le (u t) (v t)
      have := hub t ht
      have := hvb t ht
      rw [pow_zero]
      linarith
    | succ k ih =>
      intro t ht
      refine (hstep _ ih t ht).1.trans (le_of_eq ?_)
      ring
  have hfin : ∀ t, 0 ≤ t → ‖u t - v t‖ ≤ 2 * c := by
    intro t ht
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Mu + Mv)).const_add (2 * c)
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim fun k => hiter k t ht
  refine ⟨(hfin t ht).trans (le_of_eq (by ring)), ((hstep _ hfin t ht).2).trans (le_of_eq ?_)⟩
  simp only [c]
  ring

/-- Acemoglu, Theorem 7.19, MS p. 295, analytic core with its converse. Under the hypotheses of
`lyapunovPerron_stable` there is a graph map `h` (`h 0 = 0`, values in the range of `P_u`,
Lipschitz with constant `(Kℓ/α)(2K)‖P_s‖`, depending on `P_s v` only) such that
* from `e + h(e)`, `e = P_s e`, there is a solution of `u̇ = Lu + N(u)` on `[0, ∞)` with `u → 0`
  and `‖u(t)‖ ≤ 2K‖e‖`;
* (converse) every solution that is bounded on `[0, ∞)` satisfies
  `u(t) = P_s u(t) + h(P_s u(t))` for all `t ≥ 0`, and converges to `0`. -/
theorem lyapunovPerron_converse (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ (∀ v, Pu (h v) = h v) ∧ (∀ v, h (Ps v) = h v) ∧
      (∀ v w, ‖h v - h w‖ ≤ K * ℓ / α * (2 * K) * ‖Ps‖ * ‖v - w‖) ∧
      (∀ e, Ps e = e → ∃ u : ℝ → Fin n → ℝ, u 0 = e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * K * ‖e‖) ∧
      ∀ (u : ℝ → Fin n → ℝ) (M : ℝ), (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) →
        (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
        Tendsto u atTop (𝓝 0) ∧ ∀ t, 0 ≤ t → u t = Ps (u t) + h (Ps (u t)) := by
  obtain ⟨h, -, h0, hPuh, hsol⟩ := lyapunovPerron_stable L Ps Pu hK hα hsum hPs2 hPu2 hcomm hs hu
    hN hN0 hℓ
  have hPsh : ∀ v, Ps (h v) = 0 := fun v => by
    have := hsum (h v)
    rw [hPuh] at this
    simpa using this
  have hPuS : ∀ v, Pu (Ps v) = 0 := fun v => by
    have := hsum (Ps v)
    rw [hPs2] at this
    simpa using this
  -- a bounded solution is the constructed solution with the same stable part
  have key : ∀ (u : ℝ → Fin n → ℝ) (M : ℝ),
      (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) → (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
      Tendsto u atTop (𝓝 0) ∧ u 0 = Ps (u 0) + h (Ps (u 0)) := by
    intro u M hud hub
    obtain ⟨w, hw0, hwd, hwl, hwb⟩ := hsol (Ps (u 0)) (hPs2 _)
    have heq : ∀ t, 0 ≤ t → u t = w t := fun t ht => by
      have h1 := (lpConverse_diff L Ps Pu hK hα hsum hPs2 hcomm hs hu hN hℓ hud hwd hub hwb
        ht).1
      have h2 : Ps (u 0 - w 0) = 0 := by
        rw [map_sub, hw0, map_add, hPs2, hPsh, add_zero, sub_self]
      rw [h2, norm_zero, mul_zero] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    exact ⟨hwl.congr' ((eventually_ge_atTop 0).mono fun t ht => (heq t ht).symm),
      by rw [← hw0]; exact heq 0 le_rfl⟩
  refine ⟨fun v => h (Ps v), by simp only [map_zero, h0], fun v => hPuh _,
    fun v => by simp only [hPs2], fun v w => ?_, fun e he => by simpa only [he] using hsol e he,
    fun u M hud hub => ⟨(key u M hud hub).1, fun t ht => ?_⟩⟩
  · obtain ⟨x, hx0, hxd, -, hxb⟩ := hsol (Ps v) (hPs2 _)
    obtain ⟨y, hy0, hyd, -, hyb⟩ := hsol (Ps w) (hPs2 _)
    have h1 := (lpConverse_diff L Ps Pu hK hα hsum hPs2 hcomm hs hu hN hℓ hxd hyd hxb hyb
      le_rfl).2
    have e1 : Pu (x 0 - y 0) = h (Ps v) - h (Ps w) := by
      rw [hx0, hy0, map_sub, map_add, map_add, hPuS, hPuS, hPuh, hPuh, zero_add, zero_add]
    have e2 : Ps (x 0 - y 0) = Ps (v - w) := by
      rw [hx0, hy0, map_sub, map_add, map_add, hPs2, hPs2, hPsh, hPsh, add_zero, add_zero,
        map_sub]
    rw [e1, e2] at h1
    refine h1.trans ?_
    rw [mul_assoc _ ‖Ps‖]
    exact mul_le_mul_of_nonneg_left (Ps.le_opNorm _) (by positivity)
  · have h1 := (key (fun s => u (s + t)) M
      (fun s hs0 => (hud (s + t) (by linarith)).comp_add_const s t)
      (fun s hs0 => hub (s + t) (by linarith))).2
    simp only [zero_add] at h1
    simpa only [hPs2] using h1

end LyapunovPerronConverse

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The stable manifold theorem with its converse (Theorem 7.19)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295. `theorem_7_19` builds
a graph `M = {x* + e + h(e) : e ∈ E}` over the stable subspace whose points near `x*` start
solutions converging to `x*`. This module adds the converse: near `x*` there are no others.

* `stableManifold_confined`: the local theorem in the form used downstream. `G` is only assumed
  strictly differentiable at `x*` (e.g. `C¹` near `x*`), with hyperbolic derivative. For every
  confinement radius `r₀` and Lipschitz bound `c₀` there are `0 < δ ≤ r ≤ r₀` and `h` (Lipschitz
  constant `c₀`, tangent to `0` at `0`) such that points of `M` within `δ` start solutions that
  converge and stay within `r`; **every solution that stays within `r` lies on `M` for all `t ≥ 0`
  and converges**; and two solutions that stay within `r` and whose initial values differ by an
  unstable vector are equal.
* `IsLocalStableManifold G x* m B C E F h`: the conclusion of `StableManifoldConclusion` for
  these `B, E, F, h`, together with confinement to an open `C ⊇ B`, tangency of `M` to `E` at
  `x*`, and the converse for solutions staying in `C`.
* `theorem_7_19_converse`: it holds for `C¹` hyperbolic `G`, with `C` inside any given
  neighbourhood of `x*`. `theorem_7_19_converse_unbundled`: the plain statement with one
  neighbourhood `B`. `theorem_7_19_converse_saddle2`: the planar saddle.
* `IsLocalStableManifold.stays_iff`, `.stays_iff_converges`, `.stays_iff_forall`,
  `.mem_iff_exists`: for a solution starting in `B`: staying in `C` iff starting on `M` iff staying
  in `C` and converging iff staying in `C` and on `M` for ever.
  `.eventually_mem`: every solution converging to `x*` is eventually on `M`. ("Converges" alone does
  not put `y(0)` on the local graph: a solution may leave `C` and come back, as on a homoclinic
  orbit.)
* `theorem_7_19_converse_saddle2_instance`: non-vacuity, a nonlinear planar saddle. (The jump
  variable form and an explicit example are in `StableManifoldJump`.)
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations
open scoped NNReal

section StableManifoldConfined

variable {n : ℕ}

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for flows), with confinement,
a prescribed Lipschitz constant, tangency and the converse. Let `G(x*) = 0` and let `G` be strictly
differentiable at `x*` (it need not be `C¹`, or meaningful, away from `x*`) with hyperbolic
derivative `L`; `E`, `F` are the stable and unstable subspaces of `L`. For `r₀, c₀ > 0` there are
`0 < δ ≤ r ≤ r₀` and `h` with values in `F`, `h 0 = 0`, Lipschitz constant `c₀` and `Dh(0) = 0`,
such that
* from `x* + e + h(e)`, `e ∈ E`, `‖e + h(e)‖ < δ`, there is a solution on `[0, ∞)` converging to
  `x*` and staying within `r` of `x*`;
* every solution on `[0, ∞)` that stays within `r` of `x*` converges to `x*` and is on the graph
  `{x* + e + h(e) : e ∈ E}` at every `t ≥ 0`;
* two solutions on `[0, ∞)` that stay within `r` of `x*` and have `y(0) - z(0) ∈ F` are equal. -/
theorem stableManifold_confined (G : (Fin n → ℝ) → Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ) (hG : HasStrictFDerivAt G L xs)
    (hxs : G xs = 0) (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) :
    ∃ (r δ : ℝ) (h : (Fin n → ℝ) → Fin n → ℝ), 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ δ ≤ r ∧ h 0 = 0 ∧
      (∀ v, h v ∈ saddleStableSpace
        (-LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) ∧
      (∀ v w, ‖h v - h w‖ ≤ c₀ * ‖v - w‖) ∧
      HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 ∧
      (∀ e ∈ saddleStableSpace (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))),
        ‖e + h e‖ < δ → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
          (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
          ∀ t, 0 ≤ t → ‖x t - xs‖ < r) ∧
      (∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → Tendsto y atTop (𝓝 xs) ∧ ∀ t, 0 ≤ t →
          ∃ e ∈ saddleStableSpace (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))),
            y t = xs + e + h e) ∧
      ∀ y z : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt z (G (z t)) t) → (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) →
        (∀ t, 0 ≤ t → ‖z t - xs‖ ≤ r) → y 0 - z 0 ∈ saddleStableSpace
          (-LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) →
        ∀ t, 0 ≤ t → y t = z t := by
  set A := LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hAdef
  have hL : matrixCLM A = L := by
    ext1 v
    change A *ᵥ v = L v
    rw [hAdef, LinearMap.toMatrix'_mulVec]
    rfl
  obtain ⟨Ps, Pu, K, α, hK, hα, hsum, hPsE, hPuF, hPsId, hPuId, hcomm, hs, hu⟩ :=
    exponential_dichotomy A hA
  rw [hL] at hcomm hs hu
  have hPs2 : ∀ v, Ps (Ps v) = Ps v := fun v => hPsId _ (hPsE v)
  have hPu2 : ∀ v, Pu (Pu v) = Pu v := fun v => hPuId _ (hPuF v)
  have hPsF : ∀ v ∈ saddleStableSpace (-A), Ps v = 0 := fun v hv => by
    have := hsum v
    rw [hPuId v hv] at this
    simpa using this
  have hPsPu : ∀ v, Ps (Pu v) = 0 := fun v => hPsF _ (hPuF v)
  have hPuS : ∀ v, Pu (Ps v) = 0 := fun v => by
    have := hsum (Ps v)
    rw [hPs2] at this
    simpa using this
  -- the small Lipschitz constant
  set P := ‖Ps‖
  have hP : 0 ≤ P := norm_nonneg _
  set ℓr : ℝ := α * c₀ / (6 * K * (1 + c₀) * (1 + K * P))
  have hKP : 0 ≤ K * P := mul_nonneg hK.le hP
  have hℓr : 0 < ℓr := by positivity
  set ℓ : ℝ≥0 := Real.toNNReal ℓr
  have hℓc : (ℓ : ℝ) = ℓr := Real.coe_toNNReal _ hℓr.le
  have hℓ : 3 * K * ℓ / α ≤ 1 / 2 := by
    rw [hℓc]
    have e1 : 3 * K * ℓr / α = c₀ / (2 * ((1 + c₀) * (1 + K * P))) := by
      simp only [ℓr]
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hKP]
  have hℓlip : K * ℓ / α * (2 * K) * ‖Ps‖ ≤ c₀ := by
    rw [hℓc]
    have e1 : K * ℓr / α * (2 * K) * P = c₀ * (K * P) / (3 * ((1 + c₀) * (1 + K * P))) := by
      simp only [ℓr]
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hKP, mul_nonneg (mul_nonneg hc₀.le hc₀.le) hKP]
  -- the nonlinearity, with an arbitrarily small Lipschitz constant near `0`
  set N : (Fin n → ℝ) → Fin n → ℝ := fun u => G (xs + u) - L u with hNdef
  have hN0 : N 0 = 0 := by simp only [N, add_zero, hxs, map_zero, sub_zero]
  have hNd : HasStrictFDerivAt N (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    have h0 : HasStrictFDerivAt G L (xs + (0 : Fin n → ℝ)) := by rwa [add_zero]
    have h1 := h0.comp (0 : Fin n → ℝ) ((hasStrictFDerivAt_id (0 : Fin n → ℝ)).const_add xs)
    exact (h1.sub L.hasStrictFDerivAt).congr_fderiv (by simp)
  have hNsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ a ∈ Metric.closedBall (0 : Fin n → ℝ) ρ,
      ∀ b ∈ Metric.closedBall (0 : Fin n → ℝ) ρ, ‖N a - N b‖ ≤ ε * ‖a - b‖ := by
    intro ε hε
    obtain ⟨s, hs0, hsL⟩ := hNd.exists_lipschitzOnWith_of_nnnorm_lt (Real.toNNReal ε)
      (by simpa using hε)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs0
    refine ⟨ρ, hρ, fun a ha b hb => ?_⟩
    have := hsL.dist_le_mul a (hρs ha) b (hρs hb)
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hε.le] at this
  obtain ⟨r1, hr1, hN1⟩ := hNsmall ℓr hℓr
  set r := min r1 r₀
  have hr : 0 < r := lt_min hr1 hr₀
  have hrr1 : Metric.closedBall (0 : Fin n → ℝ) r ⊆ Metric.closedBall 0 r1 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨ρ, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin n → ℝ) r hr.le
  set Nt : (Fin n → ℝ) → Fin n → ℝ := fun u => N (ρ u)
  have hNt : LipschitzWith ℓ Nt := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, hℓc]
    have h1 := hN1 (ρ a) (hrr1 (hρmem a)) (ρ b) (hrr1 (hρmem b))
    have h2 := hρ.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hℓr.le)
  have hNtN : ∀ u, ‖u‖ ≤ r → Nt u = N u := fun u hu' => by
    simp only [Nt]
    rw [hρid u (mem_closedBall_zero_iff.2 hu')]
  have hNt0 : Nt 0 = 0 := by rw [hNtN 0 (by rw [norm_zero]; exact hr.le), hN0]
  have hGN : ∀ u, ‖u‖ ≤ r → L u + Nt u = G (xs + u) := fun u hu' => by
    rw [hNtN u hu']
    simp only [N]
    abel
  obtain ⟨h, h0, hPuh, hhP, hhlip, hsol, hconv⟩ := lyapunovPerron_converse L Ps Pu hK hα hsum
    hPs2 hPu2 hcomm hs hu hNt hNt0 hℓ
  have hPsh : ∀ v, Ps (h v) = 0 := fun v => by rw [← hPuh, hPsPu]
  -- solutions confined to the ball are bounded solutions of the clamped system
  have hshift : ∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
      (∀ t, 0 ≤ t → ‖y t - xs‖ ≤ r) → ∀ t, 0 ≤ t →
        HasDerivAt (fun t => y t - xs) (L (y t - xs) + Nt (y t - xs)) t := by
    intro y hy hyb t ht
    rw [hGN _ (hyb t ht), add_sub_cancel]
    exact (hy t ht).sub_const xs
  set δ := min r (r / (4 * K * (‖Ps‖ + 1)))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨r, δ, h, hr, min_le_right _ _, hδ, min_le_left _ _, h0, fun e => hPuh e ▸ hPuF (h e),
    fun v w => (hhlip v w).trans (mul_le_mul_of_nonneg_right hℓlip (norm_nonneg _)), ?_,
    fun e heE hB => ?_, fun y hy hyb => ?_, fun y z hy hz hyb hzb hyz t ht => ?_⟩
  · -- tangency
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
    set ε := c * α / (2 * K ^ 2 * (P + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨r2, hr2, hN2⟩ := hNsmall ε hε
    set r3 := min r2 r
    have hr3 : 0 < r3 := lt_min hr2 hr
    refine Metric.eventually_nhds_iff.2 ⟨r3 / (2 * K * (P + 1)), by positivity, fun v hv => ?_⟩
    rw [dist_zero_right, lt_div_iff₀ (by positivity)] at hv
    have hPv : ‖Ps v‖ ≤ (P + 1) * ‖v‖ :=
      (Ps.le_opNorm v).trans (by nlinarith [norm_nonneg v])
    have hPv2 : 2 * K * ‖Ps v‖ ≤ r3 := by
      calc 2 * K * ‖Ps v‖ ≤ 2 * K * ((P + 1) * ‖v‖) := by gcongr
        _ = ‖v‖ * (2 * K * (P + 1)) := by ring
        _ ≤ r3 := hv.le
    obtain ⟨u, hu0, hud, -, hub⟩ := hsol (Ps v) (hPs2 v)
    have hD : ∀ t, 0 ≤ t → ‖Nt (u t)‖ ≤ ε * (2 * K * ‖Ps v‖) := fun t ht => by
      have h1 := (hub t ht).trans hPv2
      rw [hNtN _ (h1.trans (min_le_right _ _))]
      have h2 := hN2 (u t) (mem_closedBall_zero_iff.2 (h1.trans (min_le_left _ _))) 0
        (Metric.mem_closedBall_self hr2.le)
      rw [hN0, sub_zero, sub_zero] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hub t ht) hε.le)
    have h1 := (lpConverse_step L Ps Pu hK hα hsum hPs2 hcomm hs hu hud hD hub le_rfl).2
    rw [hu0, map_add, hPuS, hPuh, zero_add, hhP] at h1
    simp only [h0, sub_zero, _root_.zero_apply]
    refine h1.trans ?_
    calc K * (ε * (2 * K * ‖Ps v‖)) / α ≤ K * (ε * (2 * K * ((P + 1) * ‖v‖))) / α := by gcongr
      _ = c * ‖v‖ := by
        rw [hεdef]
        field_simp
  · -- the solutions on the graph
    have he : Ps e = e := hPsId e heE
    have hsmall : 2 * K * ‖e‖ < r := by
      have h1 : Ps (e + h e) = e := by rw [map_add, he, hPsh, add_zero]
      have h3 : ‖e‖ ≤ P * δ := by
        calc ‖e‖ = ‖Ps (e + h e)‖ := by rw [h1]
          _ ≤ P * ‖e + h e‖ := Ps.le_opNorm _
          _ ≤ P * δ := mul_le_mul_of_nonneg_left hB.le hP
      have h4 : (P + 1) * δ ≤ r / (4 * K) := by
        calc (P + 1) * δ ≤ (P + 1) * (r / (4 * K * (P + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = r / (4 * K) := by field_simp
      have h5 : ‖e‖ ≤ r / (4 * K) := by nlinarith
      calc 2 * K * ‖e‖ ≤ 2 * K * (r / (4 * K)) := by gcongr
        _ = r / 2 := by field_simp; norm_num
        _ < r := by linarith
    obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol e he
    refine ⟨fun t => xs + u t, by beta_reduce; rw [hu0, add_assoc], fun t ht => ?_, ?_,
      fun t ht => ?_⟩
    · rw [← hGN _ ((hub t ht).trans hsmall.le)]
      exact (hud t ht).const_add xs
    · simpa using hulim.const_add xs
    · rw [add_sub_cancel_left]
      exact (hub t ht).trans_lt hsmall
  · -- the converse
    obtain ⟨h1, h2⟩ := hconv _ r (hshift y hy hyb) hyb
    refine ⟨by simpa using h1.add_const xs, fun t ht => ⟨_, hPsE (y t - xs), ?_⟩⟩
    have := h2 t ht
    rw [add_assoc, ← this, add_sub_cancel]
  · -- uniqueness along the unstable directions
    have h1 := (lpConverse_diff L Ps Pu hK hα hsum hPs2 hcomm hs hu hNt hℓ (hshift y hy hyb)
      (hshift z hz hzb) hyb hzb ht).1
    simp only [sub_sub_sub_cancel_right] at h1
    rw [hPsF _ hyz, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end StableManifoldConfined

section LocalStableManifold

variable {n : ℕ}
variable (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (m : ℕ) (B C : Set (Fin n → ℝ))
variable (E F : Submodule ℝ (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ)

/-- Acemoglu, Theorem 7.19, MS p. 295, strengthened conclusion for given data. The fields up to
`forward` are those of `StableManifoldConclusion` for `B, E, F, h`: the points of
`M = {x* + e + h(e) : e ∈ E}` in the open neighbourhood `B` of `x*` start a solution converging to
`x*`, the only solution from that point. In addition: `M` is tangent to `E` at `x*`; solutions
starting on `M ∩ B` stay in the open set `C ⊇ B`; and (`converse`) **every** solution on `[0, ∞)`
that stays in `C` is on `M` at all times and converges to `x*`. -/
structure IsLocalStableManifold : Prop where
  isOpen_left : IsOpen B
  mem_left : xs ∈ B
  finrank_eq : finrank ℝ E = m
  disjoint : Disjoint E F
  continuous_graph : Continuous h
  graph_zero : h 0 = 0
  graph_mem : ∀ e, h e ∈ F
  forward : ∀ e ∈ E, xs + e + h e ∈ B → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
      ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t
  isOpen_right : IsOpen C
  subset : B ⊆ C
  tangent : HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0
  confined : ∀ e ∈ E, xs + e + h e ∈ B → ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e →
      (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) → ∀ t, 0 ≤ t → y t ∈ C
  converse : ∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
      (∀ t, 0 ≤ t → y t ∈ C) →
      Tendsto y atTop (𝓝 xs) ∧ ∀ t, 0 ≤ t → ∃ e ∈ E, y t = xs + e + h e

variable {G xs m B C E F h}

/-- The strengthened conclusion contains the original one, with the same `B, E, F, h`. -/
theorem IsLocalStableManifold.conclusion (H : IsLocalStableManifold G xs m B C E F h) :
    StableManifoldConclusion G xs m :=
  ⟨B, E, F, h, H.isOpen_left, H.mem_left, H.finrank_eq, H.disjoint, H.continuous_graph,
    H.graph_zero, H.graph_mem, H.forward⟩

/-- A solution starting in `B` stays in `C` for all `t ≥ 0` iff it starts on the manifold. -/
theorem IsLocalStableManifold.stays_iff (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) (hB : y 0 ∈ B) :
    (∀ t, 0 ≤ t → y t ∈ C) ↔ ∃ e ∈ E, y 0 = xs + e + h e := by
  refine ⟨fun hC => (H.converse y hy hC).2 0 le_rfl, ?_⟩
  rintro ⟨e, he, h0⟩
  exact H.confined e he (h0 ▸ hB) y h0 hy

/-- A solution stays in `C` for all `t ≥ 0` iff it stays in `C` and converges to `x*`. -/
theorem IsLocalStableManifold.stays_iff_converges (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) :
    (∀ t, 0 ≤ t → y t ∈ C) ↔ (∀ t, 0 ≤ t → y t ∈ C) ∧ Tendsto y atTop (𝓝 xs) :=
  ⟨fun hC => ⟨hC, (H.converse y hy hC).1⟩, fun hC => hC.1⟩

/-- A solution stays in `C` for all `t ≥ 0` iff it stays in `C` and on the manifold. -/
theorem IsLocalStableManifold.stays_iff_forall (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) :
    (∀ t, 0 ≤ t → y t ∈ C) ↔ ∀ t, 0 ≤ t → y t ∈ C ∧ ∃ e ∈ E, y t = xs + e + h e :=
  ⟨fun hC t ht => ⟨hC t ht, (H.converse y hy hC).2 t ht⟩, fun hC t ht => (hC t ht).1⟩

/-- Characterisation of the local stable manifold by initial values: a point `z ∈ B` is on the
manifold iff some solution on `[0, ∞)` from `z` stays in `C` and converges to `x*`. -/
theorem IsLocalStableManifold.mem_iff_exists (H : IsLocalStableManifold G xs m B C E F h)
    {z : Fin n → ℝ} (hz : z ∈ B) :
    (∃ e ∈ E, z = xs + e + h e) ↔ ∃ y : ℝ → Fin n → ℝ, y 0 = z ∧
      (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) ∧ (∀ t, 0 ≤ t → y t ∈ C) ∧
        Tendsto y atTop (𝓝 xs) := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨x, hx0, hx, hxl, -⟩ := H.forward e he hz
    exact ⟨x, hx0, hx, H.confined e he hz x hx0 hx, hxl⟩
  · rintro ⟨y, rfl, hy, hC, -⟩
    exact (H.converse y hy hC).2 0 le_rfl

/-- Every solution on `[0, ∞)` that converges to `x*` is on the manifold from some date on. -/
theorem IsLocalStableManifold.eventually_mem (H : IsLocalStableManifold G xs m B C E F h)
    {y : ℝ → Fin n → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t)
    (hlim : Tendsto y atTop (𝓝 xs)) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∃ e ∈ E, y t = xs + e + h e := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hlim.eventually (H.isOpen_right.mem_nhds (H.subset H.mem_left)))
  refine ⟨max T 0, le_max_right _ _, fun t ht => ?_⟩
  have h0 : 0 ≤ max T 0 := le_max_right _ _
  have h1 := (H.converse (fun s => y (s + max T 0))
    (fun s hs => (hy (s + max T 0) (by linarith)).comp_add_const s _)
    (fun s hs => hT _ (by linarith [le_max_left T 0]))).2 (t - max T 0) (by linarith)
  simpa only [sub_add_cancel] using h1

end LocalStableManifold

section StableManifoldTheoremConverse

variable {n : ℕ}

/-- Acemoglu, Theorem 7.19, MS p. 295, with its converse. For `C¹` `G` on `ℝⁿ` with `G(x*) = 0` and
hyperbolic `DG(x*)`, and for every neighbourhood `V` of `x*`, there are `B ⊆ C ⊆ V` and `h` such
that `IsLocalStableManifold` holds with `E` the stable and `F` the unstable subspace of `DG(x*)`:
the points of the graph in `B` start solutions that converge to `x*`, and every solution that stays
in `C` is on the graph. -/
theorem theorem_7_19_converse (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 xs) :
    ∃ (B C : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ), C ⊆ V ∧
      IsLocalStableManifold G xs
        (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) B C
        (saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
        (saddleStableSpace (-LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) h := by
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.1 hV
  have hstrict : HasStrictFDerivAt G (DG xs) xs :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hG)
      hDGc.continuousAt
  obtain ⟨r, δ, h, hr, hrr₀, hδ, hδr, h0, hF, hlip, htan, hfwd, hconv, -⟩ :=
    stableManifold_confined G (DG xs) xs hstrict hxs hA hr₀ one_pos
  have hball : ∀ (v : Fin n → ℝ) (ρ : ℝ), v ∈ Metric.ball xs ρ ↔ ‖v - xs‖ < ρ := fun v ρ => by
    rw [Metric.mem_ball, dist_eq_norm]
  have hB : ∀ e, xs + e + h e ∈ Metric.ball xs δ → ‖e + h e‖ < δ := fun e he => by
    rw [hball, add_assoc, add_sub_cancel_left] at he
    exact he
  refine ⟨Metric.ball xs δ, Metric.ball xs r, h, (Metric.ball_subset_ball hrr₀).trans hr₀V,
    { isOpen_left := Metric.isOpen_ball
      mem_left := Metric.mem_ball_self hδ
      finrank_eq := by rw [saddle_finrank_real, saddle_finrank_complex]
      disjoint := (dichotomy_isCompl _ hA).disjoint
      continuous_graph := (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
        rw [dist_eq_norm, dist_eq_norm]; exact hlip v w).continuous
      graph_zero := h0
      graph_mem := hF
      forward := fun e he hBe => ?_
      isOpen_right := Metric.isOpen_ball
      subset := Metric.ball_subset_ball hδr
      tangent := htan
      confined := fun e he hBe y hy0 hy t ht => ?_
      converse := fun y hy hC =>
        hconv y hy fun t ht => ((hball _ _).1 (hC t ht)).le }⟩
  · obtain ⟨x, hx0, hx, hxl, -⟩ := hfwd e he (hB e hBe)
    exact ⟨x, hx0, hx, hxl, fun y hy0 hy t ht =>
      stableManifold_unique_of_C1 hG hDGc hx hy (hy0.trans hx0.symm) ht⟩
  · obtain ⟨x, hx0, hx, -, hxb⟩ := hfwd e he (hB e hBe)
    rw [stableManifold_unique_of_C1 hG hDGc hx hy (hy0.trans hx0.symm) ht, hball]
    exact hxb t ht

/-- Acemoglu, Theorem 7.19, MS p. 295, with its converse, in the form of
`StableManifoldConclusion` with one neighbourhood `B`: the same `B, E, F, h` satisfy the original
conclusion; every solution on `[0, ∞)` that stays in `B` is on the graph for all `t ≥ 0` and
converges to `x*`; and every solution converging to `x*` is eventually on the graph. -/
theorem theorem_7_19_converse_unbundled (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) :
    ∃ (B : Set (Fin n → ℝ)) (E F : Submodule ℝ (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ),
      IsOpen B ∧ xs ∈ B ∧ finrank ℝ E = stableEigenCount
        (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ∧
      Disjoint E F ∧ Continuous h ∧ h 0 = 0 ∧ (∀ e, h e ∈ F) ∧
      (∀ e ∈ E, xs + e + h e ∈ B → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
        ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
          ∀ t, 0 ≤ t → y t = x t) ∧
      (∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        (∀ t, 0 ≤ t → y t ∈ B) →
        Tendsto y atTop (𝓝 xs) ∧ ∀ t, 0 ≤ t → ∃ e ∈ E, y t = xs + e + h e) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        Tendsto y atTop (𝓝 xs) → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∃ e ∈ E, y t = xs + e + h e := by
  obtain ⟨B, C, h, -, H⟩ := theorem_7_19_converse G DG xs hG hDGc hxs hA univ_mem
  exact ⟨B, _, _, h, H.isOpen_left, H.mem_left, H.finrank_eq, H.disjoint, H.continuous_graph,
    H.graph_zero, H.graph_mem, H.forward,
    fun y hy hB => H.converse y hy fun t ht => H.subset (hB t ht),
    fun y hy hlim => H.eventually_mem hy hlim⟩

/-- Acemoglu, Theorem 7.19, MS p. 295, with its converse, planar saddle case: for `C¹`
`G : ℝ² → ℝ²` with `G(x*) = 0` and `det DG(x*) < 0` there is a one-dimensional local stable
manifold (`IsLocalStableManifold` with `m = 1`) inside any neighbourhood of `x*`. -/
theorem theorem_7_19_converse_saddle2 (G : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (DG : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (xs : Fin 2 → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hdet : (LinearMap.toMatrix' (DG xs : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det < 0)
    {V : Set (Fin 2 → ℝ)} (hV : V ∈ 𝓝 xs) :
    ∃ (B C : Set (Fin 2 → ℝ)) (E F : Submodule ℝ (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Fin 2 → ℝ),
      C ⊆ V ∧ IsLocalStableManifold G xs 1 B C E F h := by
  obtain ⟨B, C, h, hCV, H⟩ := theorem_7_19_converse G DG xs hG hDGc hxs
    (saddle2_hyperbolic _ hdet) hV
  rw [saddle2_stableEigenCount _ hdet] at H
  exact ⟨B, C, _, _, h, hCV, H⟩

/-- Non-vacuity: the nonlinear planar saddle `stableManifoldExampleG` (`ẋ₀ = -x₀`,
`ẋ₁ = x₁ + x₀²`) has a local stable manifold in the strengthened sense at `0`. -/
theorem theorem_7_19_converse_saddle2_instance :
    ∃ (B C : Set (Fin 2 → ℝ)) (E F : Submodule ℝ (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsLocalStableManifold stableManifoldExampleG 0 1 B C E F h := by
  obtain ⟨hd, hc, h0, -, -⟩ := theorem_7_19_example_instance
  obtain ⟨B, C, E, F, h, -, H⟩ := theorem_7_19_converse_saddle2 _ _ 0 hd hc h0 (by
    have e : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
      simp [stableManifoldExampleDG]
    rw [e, saddle_toMatrix'_matrixCLM, Matrix.det_fin_two]
    norm_num) univ_mem
  exact ⟨B, C, E, F, h, H⟩

end StableManifoldTheoremConverse

end Acemoglu.OptimalControl

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Planar saddles with an exponentially vanishing forcing term

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, for asymptotically
autonomous planar systems such as the normalised Ramsey system with technology diffusion of
Proposition 18.3, MS pp. 709–710: `ẋ = Ax + F(q(t), x)` in `ℝ²` with `q(t) = q₀e^{-βt}`,
`det A < 0` and `F` of higher order at `0`. With `q` as a third state the system is autonomous with
Jacobian `diag(-β) ⊕ A`, which is hyperbolic with two stable eigenvalues, and
`stableManifold_jump_coord` gives existence and uniqueness of the jump variable among all solutions
that stay near `0`.

* `saddle_left_eigenvector_zero`: a left eigenvector of a positive eigenvalue annihilates the
  stable subspace (a criterion for "the jump direction is not stable" in any dimension).
* `forcedSaddleMatrix` and `forcedSaddle_eigen`, `forcedSaddle_hyperbolic`,
  `forcedSaddle_stableEigenCount`, `forcedSaddle_jump_not_mem`: the `3 × 3` Jacobian.
* `stableManifold_jump_planar_forced`: the theorem; instance
  `stableManifold_jump_planar_forced_instance`.
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module Polynomial
open Acemoglu.DifferentialEquations

section StableManifoldForced

/-- If `w` is a left eigenvector of `M` with eigenvalue `l > 0` (`w ⬝ Mv = l (w ⬝ v)` for all `v`),
then `w ⬝ v = 0` for every `v` in the stable subspace: `w ⬝ e^{tM}v = e^{lt}(w ⬝ v)` tends to
`0`. -/
theorem saddle_left_eigenvector_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (w : (Fin n → ℝ) →L[ℝ] ℝ) {l : ℝ} (hl : 0 < l) (hw : ∀ v, w (M *ᵥ v) = l * w v)
    {v : Fin n → ℝ} (hv : v ∈ saddleStableSpace M) : w v = 0 := by
  set z : ℝ → ℝ := fun t => w (exp (t • matrixCLM M) v)
  have hz : ∀ t, HasDerivAt z (l * z t) t := by
    intro t
    have h1 := saddle_solution_hasDerivAt M (xs := 0) (b := 0) (by simp) v t
    simp only [zero_add, add_zero] at h1
    exact (w.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (hw _)
  have hz0 : z 0 = w v := by simp [z]
  have hform : ∀ t, 0 ≤ t → z t = w v * Real.exp (l * t) := by
    intro t ht
    have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => z s - w v * Real.exp (l * s))
        (l * (z s - w v * Real.exp (l * s))) s := by
      intro s _
      have h1 : HasDerivAt (fun s => Real.exp (l * s)) (l * Real.exp (l * s)) s := by
        have := ((hasDerivAt_id s).const_mul l).exp
        exact this.congr_deriv (by simp only [id, mul_one]; ring)
      exact ((hz s).sub (h1.const_mul (w v))).congr_deriv (by ring)
    exact sub_eq_zero.1 (stableManifold_scalar_unique hd (by simp [hz0]) ht)
  have hlim : Tendsto z atTop (𝓝 0) := by
    have h1 := (w.continuous.tendsto 0).comp (saddle_tendsto M hv)
    rw [map_zero] at h1
    exact h1
  have hle : ∀ t, 0 ≤ t → |w v| ≤ |z t| := by
    intro t ht
    rw [hform t ht, abs_mul, Real.abs_exp]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  have h0 := ge_of_tendsto hlim.abs ((eventually_ge_atTop 0).mono hle)
  rw [abs_zero] at h0
  exact abs_nonpos_iff.1 h0

/-- The Jacobian `diag(-β) ⊕ A` of a planar system with the forcing state `q̇ = -βq` added as the
first coordinate. -/
def forcedSaddleMatrix (β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-β, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1]

/-- `forcedSaddleMatrix β A` with `det A < 0` has the eigenvalues `-β` and `l₁ < 0 < l₂`. -/
theorem forcedSaddle_eigen (β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det < 0) :
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ l1 + l2 = A 0 0 + A 1 1 ∧
      l1 * l2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
      (forcedSaddleMatrix β A).charpoly = (X - C (-β)) * (X - C l1) * (X - C l2) := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := saddle2_eigen A hdet
  rw [Matrix.trace_fin_two] at hsum
  rw [Matrix.det_fin_two] at hprod
  refine ⟨l1, l2, h1, h2, hsum, hprod, ?_⟩
  have hs : (C l1 + C l2 : ℝ[X]) = C (A 0 0) + C (A 1 1) := by
    rw [← map_add, hsum, map_add]
  have hp : (C l1 * C l2 : ℝ[X]) = C (A 0 0) * C (A 1 1) - C (A 0 1) * C (A 1 0) := by
    rw [← map_mul, hprod, map_sub, map_mul, map_mul]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [forcedSaddleMatrix, Matrix.charmatrix_apply]
  simp
  linear_combination (X + C β) * X * hs - (X + C β) * hp

/-- `forcedSaddleMatrix β A` is hyperbolic if `β > 0` and `det A < 0`. -/
theorem forcedSaddle_hyperbolic {β : ℝ} (hβ : 0 < β) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det < 0) : DifferentialEquations.IsHyperbolic (forcedSaddleMatrix β A) := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := forcedSaddle_eigen β A hdet
  intro z hz
  have hs : (l1 : ℂ) + l2 = A 0 0 + A 1 1 := by exact_mod_cast hsum
  have hp : (l1 : ℂ) * l2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by exact_mod_cast hprod
  have e : ((forcedSaddleMatrix β A).map (algebraMap ℝ ℂ) - z • 1).det =
      -((z + β) * (z - l1) * (z - l2)) := by
    rw [Matrix.det_fin_three]
    simp [forcedSaddleMatrix]
    linear_combination (z + β) * hp - (z + β) * z * hs
  rw [e, neg_eq_zero] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [eq_neg_of_add_eq_zero_left h]; simp; linarith
    · rw [sub_eq_zero.1 h]; simp; linarith
  · rw [sub_eq_zero.1 h]; simp; linarith

/-- `forcedSaddleMatrix β A` has two stable eigenvalues if `β > 0` and `det A < 0`. -/
theorem forcedSaddle_stableEigenCount {β : ℝ} (hβ : 0 < β) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det < 0) : stableEigenCount (forcedSaddleMatrix β A) = 2 := by
  obtain ⟨l1, l2, h1, h2, -, -, hcp⟩ := forcedSaddle_eigen β A hdet
  rw [stableEigenCount, hcp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_C,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [hβ, h1, h2.le]

/-- If `det A < 0` and `A₀₁ ≠ 0`, the jump direction `(0, 0, 1)` is not in the stable subspace of
`forcedSaddleMatrix β A`: `(0, l₂ - A₁₁, A₀₁)` is a left eigenvector of the positive root `l₂`. -/
theorem forcedSaddle_jump_not_mem (β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det < 0)
    (h01 : A 0 1 ≠ 0) :
    (Pi.single 2 1 : Fin 3 → ℝ) ∉ saddleStableSpace (forcedSaddleMatrix β A) := by
  obtain ⟨l1, l2, -, h2, hsum, hprod, -⟩ := forcedSaddle_eigen β A hdet
  intro hmem
  set w : (Fin 3 → ℝ) →L[ℝ] ℝ := (l2 - A 1 1) • ContinuousLinearMap.proj 1 +
    A 0 1 • ContinuousLinearMap.proj 2
  have hw : ∀ v : Fin 3 → ℝ, w v = (l2 - A 1 1) * v 1 + A 0 1 * v 2 := fun v => by simp [w]
  have h := saddle_left_eigenvector_zero (forcedSaddleMatrix β A) w h2 (fun v => by
    rw [hw, hw]
    simp [forcedSaddleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (-(l2 * v 1)) * hsum + v 1 * hprod) hmem
  rw [hw] at h
  exact h01 (by simpa using h)

/-- Acemoglu, Theorem 7.19, MS p. 295, for a planar saddle with forcing `q(t) = q₀e^{-βt}` (as in
Proposition 18.3, MS pp. 709–710). Let `det A < 0`, `A₀₁ ≠ 0`, `β > 0`, and let `F(q, x, y)` vanish
at `0` with strict derivative `0` there. For every `r₀ > 0` there are `0 < r ≤ r₀` and `δ > 0` such
that for `|q₀| < δ`, `|x₀| < δ` the system `(ẋ, ẏ) = A(x, y) + F(q₀e^{-βt}, x, y)` has a solution
on `[0, ∞)` with `x(0) = x₀` that converges to `0` and stays within `r` of it, and **every**
solution on `[0, ∞)` with `x(0) = x₀` that stays within `r` of `0`, whatever its `y(0)`, equals
it. -/
theorem stableManifold_jump_planar_forced {β : ℝ} (hβ : 0 < β) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det < 0) (h01 : A 0 1 ≠ 0) (F : (Fin 3 → ℝ) → Fin 2 → ℝ) (hF0 : F 0 = 0)
    (hF : HasStrictFDerivAt F (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧ ∀ q₀ x₀ : ℝ, |q₀| < δ → |x₀| < δ →
      ∃ x y : ℝ → ℝ, x 0 = x₀ ∧
        (∀ t, 0 ≤ t →
          HasDerivAt x (A 0 0 * x t + A 0 1 * y t +
            F ![q₀ * Real.exp (-β * t), x t, y t] 0) t ∧
          HasDerivAt y (A 1 0 * x t + A 1 1 * y t +
            F ![q₀ * Real.exp (-β * t), x t, y t] 1) t ∧ |x t| < r ∧ |y t| < r) ∧
        Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
        ∀ x' y' : ℝ → ℝ, x' 0 = x₀ →
          (∀ t, 0 ≤ t →
            HasDerivAt x' (A 0 0 * x' t + A 0 1 * y' t +
              F ![q₀ * Real.exp (-β * t), x' t, y' t] 0) t ∧
            HasDerivAt y' (A 1 0 * x' t + A 1 1 * y' t +
              F ![q₀ * Real.exp (-β * t), x' t, y' t] 1) t ∧ |x' t| ≤ r ∧ |y' t| ≤ r) →
          ∀ t, 0 ≤ t → x' t = x t ∧ y' t = y t := by
  set M := forcedSaddleMatrix β A with hMdef
  set R : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => ![0, F v 0, F v 1]
  set G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => matrixCLM M v + R v
  have hG0 : ∀ v, G v 0 = -β * v 0 := fun v => by
    simp [G, R, hMdef, forcedSaddleMatrix, matrixCLM_apply, dotProduct, Fin.sum_univ_three]
  have hG1 : ∀ v, G v 1 = A 0 0 * v 1 + A 0 1 * v 2 + F v 0 := fun v => by
    simp [G, R, hMdef, forcedSaddleMatrix, matrixCLM_apply, dotProduct, Fin.sum_univ_three]
  have hG2 : ∀ v, G v 2 = A 1 0 * v 1 + A 1 1 * v 2 + F v 1 := fun v => by
    simp [G, R, hMdef, forcedSaddleMatrix, matrixCLM_apply, dotProduct, Fin.sum_univ_three]
  have hR : HasStrictFDerivAt R (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 := by
    have hFi := hasStrictFDerivAt_pi'.1 hF
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (hasStrictFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)).congr_fderiv (by ext; simp)
    · exact (hFi 0).congr_fderiv (by ext; simp)
    · exact (hFi 1).congr_fderiv (by ext; simp)
  have hG : HasStrictFDerivAt G (matrixCLM M) 0 :=
    ((matrixCLM M).hasStrictFDerivAt.add hR).congr_fderiv (add_zero _)
  have hGz : G 0 = 0 := by
    funext i
    fin_cases i <;> simp [G, R, hF0]
  have hMM := saddle_toMatrix'_matrixCLM M
  obtain ⟨r, δ, hr, hrr₀, hδ, H⟩ := stableManifold_jump_coord G (matrixCLM M) 0 hG hGz
    (by rw [hMM]; exact forcedSaddle_hyperbolic hβ A hdet) 2
    (by rw [hMM, forcedSaddle_stableEigenCount hβ A hdet])
    (by rw [hMM]; exact forcedSaddle_jump_not_mem β A hdet h01) hr₀
  refine ⟨r, min δ r, hr, hrr₀, lt_min hδ hr, fun q₀ x₀ hq hx => ?_⟩
  have hexp : ∀ t, HasDerivAt (fun t => q₀ * Real.exp (-β * t))
      (-β * (q₀ * Real.exp (-β * t))) t := fun t => by
    have h1 := (((hasDerivAt_id t).const_mul (-β)).exp).const_mul q₀
    exact h1.congr_deriv (by simp only [id, mul_one]; ring)
  obtain ⟨u, hu0, hud, hul, hub, huu⟩ := H ![q₀, x₀, 0] (by
    intro j hj
    fin_cases j
    · simpa using hq.trans_le (min_le_left _ _)
    · simpa using hx.trans_le (min_le_left _ _)
    · exact absurd rfl hj)
  have hud' := fun t ht => hasDerivAt_pi.1 (hud t ht)
  have hu00 : u 0 0 = q₀ := by simpa using hu0 0 (by decide)
  have hu01 : u 0 1 = x₀ := by simpa using hu0 1 (by decide)
  have huq : ∀ t, 0 ≤ t → u t 0 = q₀ * Real.exp (-β * t) := fun t ht => by
    refine sub_eq_zero.1 (stableManifold_scalar_unique (c := -β)
      (d := fun t => u t 0 - q₀ * Real.exp (-β * t)) (fun s hs => ?_) (by simp [hu00]) ht)
    have h1 := hud' s hs 0
    rw [hG0] at h1
    exact (h1.sub (hexp s)).congr_deriv (by ring)
  have huv : ∀ t, 0 ≤ t → ![q₀ * Real.exp (-β * t), u t 1, u t 2] = u t := fun t ht => by
    rw [← huq t ht]
    funext i
    fin_cases i <;> rfl
  have hco : ∀ t, 0 ≤ t → ∀ i, |u t i| < r := fun t ht i => by
    have h1 := hub t ht
    rw [sub_zero] at h1
    exact (norm_le_pi_norm (u t) i).trans_lt h1
  refine ⟨fun t => u t 1, fun t => u t 2, hu01, fun t ht => ⟨?_, ?_, hco t ht 1, hco t ht 2⟩,
    by simpa using tendsto_pi_nhds.1 hul 1, by simpa using tendsto_pi_nhds.1 hul 2,
    fun x' y' hx0 hxy t ht => ?_⟩
  · have h1 := hud' t ht 1
    rw [hG1] at h1
    simpa only [huv t ht] using h1
  · have h1 := hud' t ht 2
    rw [hG2] at h1
    simpa only [huv t ht] using h1
  · have h1 := huu (fun t => ![q₀ * Real.exp (-β * t), x' t, y' t]) (fun j hj => by
      fin_cases j
      · simp
      · simpa using hx0
      · exact absurd rfl hj) (fun s hs => by
      obtain ⟨h1, h2, -, -⟩ := hxy s hs
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact (hexp s).congr_deriv (by simp [hG0])
      · exact h1.congr_deriv (by simp [hG1])
      · exact h2.congr_deriv (by simp [hG2])) (fun s hs => by
      obtain ⟨-, -, h1, h2⟩ := hxy s hs
      rw [sub_zero]
      refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
      fin_cases i
      · have he : Real.exp (-β * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hq' : |q₀| ≤ r := (hq.trans_le (min_le_right _ _)).le
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, Real.abs_exp]
        calc |q₀| * Real.exp (-β * s) ≤ |q₀| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
          _ ≤ r := by linarith
      · simpa using h1
      · simpa using h2) t ht
    exact ⟨by simpa using congrFun h1 1, by simpa using congrFun h1 2⟩

/-- Non-vacuity of `stableManifold_jump_planar_forced`: `β = 1`, `A = [[0, -1], [-1, 0]]` and the
forcing `F(q, x, y) = (q², q x)` satisfy its hypotheses. -/
theorem stableManifold_jump_planar_forced_instance :
    (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 ∧
      (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0 ∧
      (fun v : Fin 3 → ℝ => ![v 0 ^ 2, v 0 * v 1]) 0 = 0 ∧
      HasStrictFDerivAt (fun v : Fin 3 → ℝ => ![v 0 ^ 2, v 0 * v 1])
        (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
  refine ⟨by rw [Matrix.det_fin_two]; norm_num, by simp, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp
  · have h0 := hasStrictFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (0 : Fin 3 → ℝ)
    have h1 := hasStrictFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (0 : Fin 3 → ℝ)
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (h0.pow 2).congr_fderiv (by ext; simp)
    · exact (h0.mul h1).congr_fderiv (by ext; simp)

end StableManifoldForced

end Acemoglu.OptimalControl

set_option linter.style.longLine false
#print axioms Acemoglu.OptimalControl.variational_C1
#print axioms Acemoglu.OptimalControl.variational_C1_poly
#print axioms Acemoglu.OptimalControl.variational_continuousOn_comp
#print axioms Acemoglu.OptimalControl.variational_bound_near
#print axioms Acemoglu.OptimalControl.variational_uniform_near
#print axioms Acemoglu.OptimalControl.variational_linearise
#print axioms Acemoglu.OptimalControl.variational_hasFDerivAt
#print axioms Acemoglu.OptimalControl.variational_integral_pos
#print axioms Acemoglu.OptimalControl.variational_eq_zero_of_integral_sq
#print axioms Acemoglu.OptimalControl.variational_gronwallBound_linear
#print axioms Acemoglu.OptimalControl.variational_linear_solution
#print axioms Acemoglu.OptimalControl.variational_clamp_mem
#print axioms Acemoglu.OptimalControl.variational_clamp_eq
#print axioms Acemoglu.OptimalControl.variational_clamp_lip
#print axioms Acemoglu.OptimalControl.variational_first_variation
#print axioms Acemoglu.OptimalControl.variational_derivative_zero
#print axioms Acemoglu.OptimalControl.finiteHorizon_W
#print axioms Acemoglu.OptimalControl.finiteHorizon_Admissible
#print axioms Acemoglu.OptimalControl.finiteHorizon_AdmissibleFixed
#print axioms Acemoglu.OptimalControl.equation_7_6
#print axioms Acemoglu.OptimalControl.equation_7_7
#print axioms Acemoglu.OptimalControl.theorem_7_1
#print axioms Acemoglu.OptimalControl.variational_oddDyadic_unique
#print axioms Acemoglu.OptimalControl.variational_dyadicBound
#print axioms Acemoglu.OptimalControl.variational_thomaeY
#print axioms Acemoglu.OptimalControl.variational_dyadicBound_pos
#print axioms Acemoglu.OptimalControl.variational_dyadicBound_odd
#print axioms Acemoglu.OptimalControl.variational_oddDyadic_near
#print axioms Acemoglu.OptimalControl.variational_thomaeY_nonpos
#print axioms Acemoglu.OptimalControl.theorem_7_1_printed
#print axioms Acemoglu.OptimalControl.theorem_7_1_printed_false
#print axioms Acemoglu.OptimalControl.finiteHorizon_sufficiency_core
#print axioms Acemoglu.OptimalControl.finiteHorizon_concave_le
#print axioms Acemoglu.OptimalControl.finiteHorizon_strictConcave_lt
#print axioms Acemoglu.OptimalControl.finiteHorizon_envelope
#print axioms Acemoglu.OptimalControl.finiteHorizon_envelope_strict
#print axioms Acemoglu.OptimalControl.finiteHorizon_envelope_hasFDerivAt
#print axioms Acemoglu.OptimalControl.finiteHorizon_mangasarian
#print axioms Acemoglu.OptimalControl.finiteHorizon_mangasarian_unique
#print axioms Acemoglu.OptimalControl.finiteHorizon_arrow
#print axioms Acemoglu.OptimalControl.finiteHorizon_arrow_unique
#print axioms Acemoglu.OptimalControl.finiteHorizon_inner_real
#print axioms Acemoglu.OptimalControl.finiteHorizon_H
#print axioms Acemoglu.OptimalControl.finiteHorizon_H_hasFDerivAt
#print axioms Acemoglu.OptimalControl.finiteHorizon_H_hasFDerivAt_x
#print axioms Acemoglu.OptimalControl.finiteHorizon_integrable
#print axioms Acemoglu.OptimalControl.theorem_7_4
#print axioms Acemoglu.OptimalControl.theorem_7_4_unique
#print axioms Acemoglu.OptimalControl.exercise_7_7
#print axioms Acemoglu.OptimalControl.finiteHorizon_max_implies_7_13
#print axioms Acemoglu.OptimalControl.theorem_7_5
#print axioms Acemoglu.OptimalControl.theorem_7_5_unique
#print axioms Acemoglu.OptimalControl.theorem_7_5_printed
#print axioms Acemoglu.OptimalControl.finiteHorizon_C1_sq
#print axioms Acemoglu.OptimalControl.finiteHorizon_C1_zero
#print axioms Acemoglu.OptimalControl.finiteHorizon_admissible_zero
#print axioms Acemoglu.OptimalControl.theorem_7_5_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_5_printed_unique
#print axioms Acemoglu.OptimalControl.theorem_7_5_printed_unique_false
#print axioms Acemoglu.OptimalControl.theorem_7_3
#print axioms Acemoglu.OptimalControl.theorem_7_3_printed
#print axioms Acemoglu.OptimalControl.finiteHorizon_jumpY
#print axioms Acemoglu.OptimalControl.finiteHorizon_jumpY_bound
#print axioms Acemoglu.OptimalControl.theorem_7_3_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_3_statement
#print axioms Acemoglu.OptimalControl.theorem_7_2_printed
#print axioms Acemoglu.OptimalControl.theorem_7_2_conclusion
#print axioms Acemoglu.OptimalControl.theorem_7_2_statement
#print axioms Acemoglu.OptimalControl.theorem_7_2_only_zero
#print axioms Acemoglu.OptimalControl.theorem_7_2_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_2_abnormal
#print axioms Acemoglu.OptimalControl.exercise_7_5
#print axioms Acemoglu.OptimalControl.eulerLagrange_first_variation
#print axioms Acemoglu.OptimalControl.eulerLagrange_integrated
#print axioms Acemoglu.OptimalControl.exercise_7_3
#print axioms Acemoglu.OptimalControl.theorem_7_2_euler_lagrange
#print axioms Acemoglu.OptimalControl.theorem_7_4_fixed
#print axioms Acemoglu.OptimalControl.exercise_7_8
#print axioms Acemoglu.OptimalControl.shortestPath_tangent
#print axioms Acemoglu.OptimalControl.shortestPath_injective
#print axioms Acemoglu.OptimalControl.shortestPath_C1
#print axioms Acemoglu.OptimalControl.exercise_7_4_line_optimal
#print axioms Acemoglu.OptimalControl.exercise_7_4
#print axioms Acemoglu.OptimalControl.theorem_7_6_printed
#print axioms Acemoglu.OptimalControl.theorem_7_6_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_6_conclusion
#print axioms Acemoglu.OptimalControl.theorem_7_6_statement
#print axioms Acemoglu.OptimalControl.theorem_7_6_abnormal
#print axioms Acemoglu.OptimalControl.theorem_7_7
#print axioms Acemoglu.OptimalControl.theorem_7_7_unique
#print axioms Acemoglu.OptimalControl.theorem_7_8
#print axioms Acemoglu.OptimalControl.theorem_7_8_unique
#print axioms Acemoglu.OptimalControl.examples_C1_quad
#print axioms Acemoglu.OptimalControl.examples_C1_y
#print axioms Acemoglu.OptimalControl.examples_quad_deriv
#print axioms Acemoglu.OptimalControl.examples_quad_concave
#print axioms Acemoglu.OptimalControl.theorem_7_4_instance
#print axioms Acemoglu.OptimalControl.theorem_7_1_instance
#print axioms Acemoglu.OptimalControl.exercise_7_9
#print axioms Acemoglu.OptimalControl.exercise_7_9_free
#print axioms Acemoglu.OptimalControl.exercise_7_9_printed_false_free
#print axioms Acemoglu.OptimalControl.exercise_7_9_printed_false_fixed
#print axioms Acemoglu.OptimalControl.exercise_7_1_printed
#print axioms Acemoglu.OptimalControl.exercise_7_1_printed_false
#print axioms Acemoglu.OptimalControl.exercise_7_1
#print axioms Acemoglu.OptimalControl.exercise_7_2
#print axioms Acemoglu.OptimalControl.example_7_1_C1
#print axioms Acemoglu.OptimalControl.example_7_1_C1_budget
#print axioms Acemoglu.OptimalControl.example_7_1_costate
#print axioms Acemoglu.OptimalControl.example_7_1_euler
#print axioms Acemoglu.OptimalControl.example_7_1_profile
#print axioms Acemoglu.OptimalControl.example_7_1_continued
#print axioms Acemoglu.OptimalControl.example_7_1_optimal
#print axioms Acemoglu.OptimalControl.exercise_7_6_integral_exp
#print axioms Acemoglu.OptimalControl.exercise_7_6_budget
#print axioms Acemoglu.OptimalControl.exercise_7_6_log_rule
#print axioms Acemoglu.OptimalControl.exercise_7_6
#print axioms Acemoglu.OptimalControl.exercise_7_6_const_wage
#print axioms Acemoglu.OptimalControl.exercise_7_6_assets
#print axioms Acemoglu.OptimalControl.exercise_7_6_wage_profile
#print axioms Acemoglu.OptimalControl.exercise_7_2_printed_false
#print axioms Acemoglu.OptimalControl.infHorizon_LimGe
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.mk
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.init
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.cont
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.deriv
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.limGe
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.intf
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.intg
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.conv
#print axioms Acemoglu.OptimalControl.infHorizonPayoff
#print axioms Acemoglu.OptimalControl.InfHorizonOptimal
#print axioms Acemoglu.OptimalControl.infHorizonValue
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.tendsto_payoff
#print axioms Acemoglu.OptimalControl.infHorizonPayoff_eq_of_tendsto
#print axioms Acemoglu.OptimalControl.infHorizonValue_eq_of_optimal
#print axioms Acemoglu.OptimalControl.infHorizonValue_ge
#print axioms Acemoglu.OptimalControl.infHorizon_stronglyMeasurableAtFilter
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.tail
#print axioms Acemoglu.OptimalControl.infHorizon_glue_intervalIntegrable
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.glue
#print axioms Acemoglu.OptimalControl.lemma_7_1_tail_optimal
#print axioms Acemoglu.OptimalControl.lemma_7_1
#print axioms Acemoglu.OptimalControl.infHorizonValue_along_tendsto_zero
#print axioms Acemoglu.OptimalControl.theorem_7_10
#print axioms Acemoglu.OptimalControl.section_7_3_3_needle
#print axioms Acemoglu.OptimalControl.section_7_3_3_maximum_principle
#print axioms Acemoglu.OptimalControl.section_7_3_3_hy_zero
#print axioms Acemoglu.OptimalControl.section_7_3_3_costate
#print axioms Acemoglu.OptimalControl.section_7_3_3_instance
#print axioms Acemoglu.OptimalControl.infHorizonRemainder
#print axioms Acemoglu.OptimalControl.InfHorizonAdmissible.of_continuous
#print axioms Acemoglu.OptimalControl.infHorizon_payoff_identity
#print axioms Acemoglu.OptimalControl.infHorizon_payoff_le_of_remainder
#print axioms Acemoglu.OptimalControl.infHorizon_concave_gradient
#print axioms Acemoglu.OptimalControl.infHorizon_strictConcave_gradient
#print axioms Acemoglu.OptimalControl.infHorizon_arrow_supergradient
#print axioms Acemoglu.OptimalControl.infHorizonRemainder_intervalIntegrable
#print axioms Acemoglu.OptimalControl.infHorizon_integral_nonpos
#print axioms Acemoglu.OptimalControl.infHorizon_integral_neg_of_pos_measure
#print axioms Acemoglu.OptimalControl.infHorizon_clm_apply_pair
#print axioms Acemoglu.OptimalControl.infHorizon_eq_of_null
#print axioms Acemoglu.OptimalControl.theorem_7_11
#print axioms Acemoglu.OptimalControl.theorem_7_11_optimal
#print axioms Acemoglu.OptimalControl.theorem_7_11_unique
#print axioms Acemoglu.OptimalControl.infHorizonArrowM
#print axioms Acemoglu.OptimalControl.infHorizon_arrow_remainder
#print axioms Acemoglu.OptimalControl.theorem_7_12
#print axioms Acemoglu.OptimalControl.theorem_7_12_optimal
#print axioms Acemoglu.OptimalControl.theorem_7_12_unique_state
#print axioms Acemoglu.OptimalControl.infHorizonPayoff_zero_flow
#print axioms Acemoglu.OptimalControl.infHorizon_state_const_of_g_zero
#print axioms Acemoglu.OptimalControl.infHorizon_admissible_g_zero
#print axioms Acemoglu.OptimalControl.printedTheorem_7_11
#print axioms Acemoglu.OptimalControl.infHorizon_zero_problem_optimal
#print axioms Acemoglu.OptimalControl.theorem_7_11_printed_false
#print axioms Acemoglu.OptimalControl.printedTheorem_7_12
#print axioms Acemoglu.OptimalControl.theorem_7_12_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_12_strict_control_not_unique
#print axioms Acemoglu.OptimalControl.infHorizon_abnormal_payoff
#print axioms Acemoglu.OptimalControl.infHorizon_abnormal_optimal
#print axioms Acemoglu.OptimalControl.printedTheorem_7_9
#print axioms Acemoglu.OptimalControl.infHorizon_hasDerivAt_neg_sq
#print axioms Acemoglu.OptimalControl.theorem_7_9_printed_false
#print axioms Acemoglu.OptimalControl.InfHorizonMaxPrincipleMult
#print axioms Acemoglu.OptimalControl.theorem_7_9_abnormal_instance
#print axioms Acemoglu.OptimalControl.theorem_7_9_abnormal_lam0_zero
#print axioms Acemoglu.OptimalControl.theorem_7_9_normal_instance
#print axioms Acemoglu.OptimalControl.infHorizonSpike
#print axioms Acemoglu.OptimalControl.infHorizonSpike_antideriv
#print axioms Acemoglu.OptimalControl.infHorizonSpike_integral
#print axioms Acemoglu.OptimalControl.infHorizonSpike_tail_tendsto
#print axioms Acemoglu.OptimalControl.infHorizonSpike_not_tendsto
#print axioms Acemoglu.OptimalControl.printedTheorem_7_13
#print axioms Acemoglu.OptimalControl.theorem_7_13_counterexample_optimal
#print axioms Acemoglu.OptimalControl.theorem_7_13_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_13_hamiltonian_eq
#print axioms Acemoglu.OptimalControl.theorem_7_13_iff
#print axioms Acemoglu.OptimalControl.exercise_7_20
#print axioms Acemoglu.OptimalControl.example_7_2_golden_rule
#print axioms Acemoglu.OptimalControl.example_7_2
#print axioms Acemoglu.OptimalControl.discountedF
#print axioms Acemoglu.OptimalControl.autonomousG
#print axioms Acemoglu.OptimalControl.equation_7_51
#print axioms Acemoglu.OptimalControl.equation_7_52_iff
#print axioms Acemoglu.OptimalControl.exercise_7_21_costate_iff
#print axioms Acemoglu.OptimalControl.equation_7_53_iff
#print axioms Acemoglu.OptimalControl.exercise_7_13
#print axioms Acemoglu.OptimalControl.discounted_shift
#print axioms Acemoglu.OptimalControl.discounted_value_shift
#print axioms Acemoglu.OptimalControl.exercise_7_15
#print axioms Acemoglu.OptimalControl.exercise_7_16
#print axioms Acemoglu.OptimalControl.equation_7_41
#print axioms Acemoglu.OptimalControl.theorem_7_14_tvc_7_55
#print axioms Acemoglu.OptimalControl.theorem_7_15
#print axioms Acemoglu.OptimalControl.theorem_7_16
#print axioms Acemoglu.OptimalControl.DiscountedWeaklyMonotone
#print axioms Acemoglu.OptimalControl.discounted_integral_lin
#print axioms Acemoglu.OptimalControl.discounted_integral_lin_tendsto
#print axioms Acemoglu.OptimalControl.exhaustF
#print axioms Acemoglu.OptimalControl.exhaustG
#print axioms Acemoglu.OptimalControl.exhaustX
#print axioms Acemoglu.OptimalControl.exhaustY
#print axioms Acemoglu.OptimalControl.exhaust_admissible
#print axioms Acemoglu.OptimalControl.exhaust_optimal
#print axioms Acemoglu.OptimalControl.exhaust_value
#print axioms Acemoglu.OptimalControl.printedTheorem_7_14_strongTVC
#print axioms Acemoglu.OptimalControl.exhaust_data
#print axioms Acemoglu.OptimalControl.theorem_7_14_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_14_corrected_tvc_instance
#print axioms Acemoglu.OptimalControl.printedExercise_7_13
#print axioms Acemoglu.OptimalControl.exercise_7_13_printed_false
#print axioms Acemoglu.OptimalControl.printedTheorem_7_15
#print axioms Acemoglu.OptimalControl.exhaust_concave
#print axioms Acemoglu.OptimalControl.theorem_7_15_printed_false
#print axioms Acemoglu.OptimalControl.theorem_7_15_printed_false_unique
#print axioms Acemoglu.OptimalControl.printedTheorem_7_16
#print axioms Acemoglu.OptimalControl.theorem_7_16_printed_false
#print axioms Acemoglu.OptimalControl.example_7_3
#print axioms Acemoglu.OptimalControl.example_7_3_decreasing
#print axioms Acemoglu.OptimalControl.example_7_3_resource
#print axioms Acemoglu.OptimalControl.exercise_7_22
#print axioms Acemoglu.OptimalControl.example_7_3_log
#print axioms Acemoglu.OptimalControl.ex719F
#print axioms Acemoglu.OptimalControl.ex719G
#print axioms Acemoglu.OptimalControl.exercise_7_19_claimed_violates_7_52
#print axioms Acemoglu.OptimalControl.exercise_7_19_part4
#print axioms Acemoglu.OptimalControl.ex719_integral_exp
#print axioms Acemoglu.OptimalControl.exercise_7_19_constant
#print axioms Acemoglu.OptimalControl.exercise_7_19_no_optimum
#print axioms Acemoglu.OptimalControl.TimeConsistentDiscount
#print axioms Acemoglu.OptimalControl.exercise_7_21_exp_consistent
#print axioms Acemoglu.OptimalControl.exercise_7_21_cauchy
#print axioms Acemoglu.OptimalControl.exercise_7_21_consistent_exp
#print axioms Acemoglu.OptimalControl.exercise_7_21_rho_nonneg
#print axioms Acemoglu.OptimalControl.ExistenceFeasible
#print axioms Acemoglu.OptimalControl.existenceObjective
#print axioms Acemoglu.OptimalControl.printedTheorem_7_17
#print axioms Acemoglu.OptimalControl.existence_counterexample_family
#print axioms Acemoglu.OptimalControl.existence_counterexample_lt_one
#print axioms Acemoglu.OptimalControl.theorem_7_17_printed_false
#print axioms Acemoglu.OptimalControl.ExistenceFeasibleLocal
#print axioms Acemoglu.OptimalControl.ExistenceFilippovCesari
#print axioms Acemoglu.OptimalControl.existence_filippovCesari_instance
#print axioms Acemoglu.OptimalControl.existence_filippovCesari_instance_hyp
#print axioms Acemoglu.OptimalControl.chatterSq
#print axioms Acemoglu.OptimalControl.chatterSq_measurable
#print axioms Acemoglu.OptimalControl.chatterSq_abs
#print axioms Acemoglu.OptimalControl.chatterSq_intervalIntegrable
#print axioms Acemoglu.OptimalControl.chatterSq_periodic
#print axioms Acemoglu.OptimalControl.chatterSq_integral_one
#print axioms Acemoglu.OptimalControl.chatterSq_primitive_bound
#print axioms Acemoglu.OptimalControl.chatterX
#print axioms Acemoglu.OptimalControl.chatterX_bound
#print axioms Acemoglu.OptimalControl.chatterX_continuous
#print axioms Acemoglu.OptimalControl.chatter_feasible
#print axioms Acemoglu.OptimalControl.chatter_objective_ge
#print axioms Acemoglu.OptimalControl.chatter_objective_neg
#print axioms Acemoglu.OptimalControl.printedTheorem_7_17_local
#print axioms Acemoglu.OptimalControl.theorem_7_17_printed_false_nonconvex
#print axioms Acemoglu.OptimalControl.exercise_7_14_1
#print axioms Acemoglu.OptimalControl.SquareControlFeasible
#print axioms Acemoglu.OptimalControl.printedExercise_7_17
#print axioms Acemoglu.OptimalControl.squareControl_linear
#print axioms Acemoglu.OptimalControl.exercise_7_17_printed_false
#print axioms Acemoglu.OptimalControl.exercise_7_17_not_unique
#print axioms Acemoglu.OptimalControl.exercise_7_17_corrected_feasible
#print axioms Acemoglu.OptimalControl.exercise_7_17_corrected
#print axioms Acemoglu.OptimalControl.exercise_7_18
#print axioms Acemoglu.OptimalControl.optimalGrowthHamiltonian
#print axioms Acemoglu.OptimalControl.equation_7_60_eq_currentHamiltonian
#print axioms Acemoglu.OptimalControl.equation_7_60_hasDerivAt_c
#print axioms Acemoglu.OptimalControl.equation_7_60_hasDerivAt_k
#print axioms Acemoglu.OptimalControl.section_7_7_costate_pos
#print axioms Acemoglu.OptimalControl.section_7_7_concave
#print axioms Acemoglu.OptimalControl.section_7_7_sufficiency
#print axioms Acemoglu.OptimalControl.section_7_7_sufficiency_instance
#print axioms Acemoglu.OptimalControl.section_7_7_existence
#print axioms Acemoglu.OptimalControl.section_7_7_restriction_printed_false
#print axioms Acemoglu.OptimalControl.exercise_7_23_1
#print axioms Acemoglu.OptimalControl.exercise_7_23_2
#print axioms Acemoglu.OptimalControl.exercise_7_23_3_steady_state
#print axioms Acemoglu.OptimalControl.exercise_7_23_3_stationary
#print axioms Acemoglu.OptimalControl.saddleEnd
#print axioms Acemoglu.OptimalControl.saddleStableSpaceC
#print axioms Acemoglu.OptimalControl.saddle_mem_maxGen_iff
#print axioms Acemoglu.OptimalControl.saddle_conj_maxGen
#print axioms Acemoglu.OptimalControl.saddleStableSpace
#print axioms Acemoglu.OptimalControl.saddle_star_mem
#print axioms Acemoglu.OptimalControl.saddle_mem_iff
#print axioms Acemoglu.OptimalControl.saddle_finrank_real
#print axioms Acemoglu.OptimalControl.stableEigenCount
#print axioms Acemoglu.OptimalControl.saddle_finrank_biSup
#print axioms Acemoglu.OptimalControl.saddle_finrank_complex
#print axioms Acemoglu.OptimalControl.saddle_complexify_exp
#print axioms Acemoglu.OptimalControl.saddle_tendsto_complex
#print axioms Acemoglu.OptimalControl.saddle_tendsto
#print axioms Acemoglu.OptimalControl.saddle_mulVec_mem
#print axioms Acemoglu.OptimalControl.saddle_exp_mem
#print axioms Acemoglu.OptimalControl.saddle_solution_eq
#print axioms Acemoglu.OptimalControl.saddle_solution_hasDerivAt
#print axioms Acemoglu.OptimalControl.theorem_7_18
#print axioms Acemoglu.OptimalControl.theorem_7_18_affine
#print axioms Acemoglu.OptimalControl.saddle_stableEigenCount_one
#print axioms Acemoglu.OptimalControl.theorem_7_18_printed_false
#print axioms Acemoglu.OptimalControl.saddle_matrixCLM_neg
#print axioms Acemoglu.OptimalControl.saddle_uniform_decay
#print axioms Acemoglu.OptimalControl.saddle_unstable_eq_zero
#print axioms Acemoglu.OptimalControl.saddle_re_mem
#print axioms Acemoglu.OptimalControl.saddle_maxGen_neg
#print axioms Acemoglu.OptimalControl.saddle_decomposition
#print axioms Acemoglu.OptimalControl.theorem_7_18_hyperbolic
#print axioms Acemoglu.OptimalControl.saddle_eigenvector_mem
#print axioms Acemoglu.OptimalControl.saddle2_eigen
#print axioms Acemoglu.OptimalControl.saddle2_stableEigenCount
#print axioms Acemoglu.OptimalControl.saddle2_hyperbolic
#print axioms Acemoglu.OptimalControl.StableManifoldConclusion
#print axioms Acemoglu.OptimalControl.StableManifoldStatement
#print axioms Acemoglu.OptimalControl.theorem_7_19_linear
#print axioms Acemoglu.OptimalControl.stableManifold_scalar_unique
#print axioms Acemoglu.OptimalControl.stableManifoldExampleG
#print axioms Acemoglu.OptimalControl.theorem_7_19_example
#print axioms Acemoglu.OptimalControl.saddle_toMatrix'_matrixCLM
#print axioms Acemoglu.OptimalControl.theorem_7_19_affine_instance
#print axioms Acemoglu.OptimalControl.stableManifoldExampleDG
#print axioms Acemoglu.OptimalControl.stableManifold_example_hasFDerivAt
#print axioms Acemoglu.OptimalControl.stableManifold_example_stableEigenCount
#print axioms Acemoglu.OptimalControl.stableManifold_example_hyperbolic
#print axioms Acemoglu.OptimalControl.theorem_7_19_example_instance
#print axioms Acemoglu.OptimalControl.qTheory_pair_barrier
#print axioms Acemoglu.OptimalControl.qTheory_cone_invariant
#print axioms Acemoglu.OptimalControl.QTheoryPath
#print axioms Acemoglu.OptimalControl.QTheoryPath.mk
#print axioms Acemoglu.OptimalControl.QTheoryPath.hf'
#print axioms Acemoglu.OptimalControl.QTheoryPath.hf''
#print axioms Acemoglu.OptimalControl.QTheoryPath.hf''c
#print axioms Acemoglu.OptimalControl.QTheoryPath.hφ'
#print axioms Acemoglu.OptimalControl.QTheoryPath.hφ''
#print axioms Acemoglu.OptimalControl.QTheoryPath.hφ''c
#print axioms Acemoglu.OptimalControl.QTheoryPath.hrδ
#print axioms Acemoglu.OptimalControl.QTheoryPath.hkpos
#print axioms Acemoglu.OptimalControl.QTheoryPath.hk
#print axioms Acemoglu.OptimalControl.QTheoryPath.hi
#print axioms Acemoglu.OptimalControl.QTheoryPath.hasDerivAt_h
#print axioms Acemoglu.OptimalControl.QTheoryPath.hasDerivAt_g
#print axioms Acemoglu.OptimalControl.QTheoryPath.i_continuousOn
#print axioms Acemoglu.OptimalControl.QTheoryPath.k_continuousOn
#print axioms Acemoglu.OptimalControl.QTheoryPath.f'_strictAntiOn
#print axioms Acemoglu.OptimalControl.QTheoryPath.cone
#print axioms Acemoglu.OptimalControl.QTheoryPath.steady_of_cone
#print axioms Acemoglu.OptimalControl.exercise_7_24_4
#print axioms Acemoglu.OptimalControl.qTheoryHamiltonian
#print axioms Acemoglu.OptimalControl.qTheory_hamiltonian_hasDerivAt_i
#print axioms Acemoglu.OptimalControl.qTheory_hamiltonian_hasDerivAt_k
#print axioms Acemoglu.OptimalControl.equation_7_62
#print axioms Acemoglu.OptimalControl.equation_7_63
#print axioms Acemoglu.OptimalControl.equation_7_64
#print axioms Acemoglu.OptimalControl.QTheoryModel
#print axioms Acemoglu.OptimalControl.QTheoryModel.mk
#print axioms Acemoglu.OptimalControl.QTheoryModel.r
#print axioms Acemoglu.OptimalControl.QTheoryModel.δ
#print axioms Acemoglu.OptimalControl.QTheoryModel.f'
#print axioms Acemoglu.OptimalControl.QTheoryModel.φ'
#print axioms Acemoglu.OptimalControl.QTheoryModel.hr
#print axioms Acemoglu.OptimalControl.QTheoryModel.hδ
#print axioms Acemoglu.OptimalControl.QTheoryModel.f'_cont
#print axioms Acemoglu.OptimalControl.QTheoryModel.f'_anti
#print axioms Acemoglu.OptimalControl.QTheoryModel.inada0
#print axioms Acemoglu.OptimalControl.QTheoryModel.inadaTop
#print axioms Acemoglu.OptimalControl.QTheoryModel.φ'_cont
#print axioms Acemoglu.OptimalControl.QTheoryModel.φ'_mono
#print axioms Acemoglu.OptimalControl.QTheoryModel.φ'_zero
#print axioms Acemoglu.OptimalControl.qTheoryExample
#print axioms Acemoglu.OptimalControl.qTheory_steady_state
#print axioms Acemoglu.OptimalControl.qTheory_tobin_q
#print axioms Acemoglu.OptimalControl.qTheory_rest_point
#print axioms Acemoglu.OptimalControl.exercise_7_24_2
#print axioms Acemoglu.OptimalControl.exercise_7_24_2_slope
#print axioms Acemoglu.OptimalControl.exercise_7_24_3_jacobian
#print axioms Acemoglu.OptimalControl.exercise_7_24_3
#print axioms Acemoglu.OptimalControl.exercise_7_24_3_saddle
#print axioms Acemoglu.OptimalControl.qTheory_tvc_violation
#print axioms Acemoglu.OptimalControl.qTheory_tvc_violation_instance
#print axioms Acemoglu.OptimalControl.qTheory_below_arm
#print axioms Acemoglu.OptimalControl.exercise_7_24_1
#print axioms Acemoglu.OptimalControl.exercise_7_24_1_no_path
#print axioms Acemoglu.OptimalControl.qTheory_convex_support
#print axioms Acemoglu.OptimalControl.exercise_7_24_6
#print axioms Acemoglu.OptimalControl.qTheoryHamiltonianRatio
#print axioms Acemoglu.OptimalControl.exercise_7_24_5_hamiltonian
#print axioms Acemoglu.OptimalControl.exercise_7_24_5
#print axioms Acemoglu.OptimalControl.qTheory_phi_strictMono_printed_false
#print axioms Acemoglu.OptimalControl.exercise_7_24_4_instance
#print axioms Acemoglu.OptimalControl.InfHorizonValueSupergradient
#print axioms Acemoglu.OptimalControl.tvcNecessity_tail_payoff_tendsto
#print axioms Acemoglu.OptimalControl.tvcNecessity_tail_tendsto
#print axioms Acemoglu.OptimalControl.tvcNecessity_scaled_payoff_ge
#print axioms Acemoglu.OptimalControl.tvcNecessity_bound
#print axioms Acemoglu.OptimalControl.theorem_7_13_corrected_limsup
#print axioms Acemoglu.OptimalControl.theorem_7_13_corrected
#print axioms Acemoglu.OptimalControl.infHorizon_scaled_admissible
#print axioms Acemoglu.OptimalControl.DiscountedValueSupergradient
#print axioms Acemoglu.OptimalControl.discountedValueSupergradient_shift
#print axioms Acemoglu.OptimalControl.tvcNecessity_discount_const_tendsto
#print axioms Acemoglu.OptimalControl.theorem_7_14_corrected_limsup
#print axioms Acemoglu.OptimalControl.theorem_7_14_corrected
#print axioms Acemoglu.OptimalControl.theorem_7_14_corrected_concave
#print axioms Acemoglu.OptimalControl.theorem_7_14_corrected_growth
#print axioms Acemoglu.OptimalControl.exhaust_shift_state
#print axioms Acemoglu.OptimalControl.exhaust_payoff_le
#print axioms Acemoglu.OptimalControl.exhaust_value_supergradient
#print axioms Acemoglu.OptimalControl.theorem_7_14_corrected_tvc_instance_general
#print axioms Acemoglu.OptimalControl.dichotomy_exp_continuous
#print axioms Acemoglu.OptimalControl.dichotomy_exp_add
#print axioms Acemoglu.OptimalControl.dichotomy_exp_add_apply
#print axioms Acemoglu.OptimalControl.dichotomy_exp_zero_apply
#print axioms Acemoglu.OptimalControl.dichotomy_exp_neg_cancel
#print axioms Acemoglu.OptimalControl.dichotomy_neg_smul_matrixCLM
#print axioms Acemoglu.OptimalControl.dichotomy_unstable_exp_mem
#print axioms Acemoglu.OptimalControl.dichotomy_stable_decay
#print axioms Acemoglu.OptimalControl.dichotomy_isCompl
#print axioms Acemoglu.OptimalControl.exponential_dichotomy
#print axioms Acemoglu.OptimalControl.lp_kernel_interval
#print axioms Acemoglu.OptimalControl.lp_kernel_Ioi
#print axioms Acemoglu.OptimalControl.lp_integrableOn_unstable
#print axioms Acemoglu.OptimalControl.lp_key_estimate
#print axioms Acemoglu.OptimalControl.lpG
#print axioms Acemoglu.OptimalControl.lpJ
#print axioms Acemoglu.OptimalControl.lpCore
#print axioms Acemoglu.OptimalControl.lp_G_continuous
#print axioms Acemoglu.OptimalControl.lp_G_diff
#print axioms Acemoglu.OptimalControl.lp_G_zero
#print axioms Acemoglu.OptimalControl.lp_G_bound
#print axioms Acemoglu.OptimalControl.lp_integrable_J
#print axioms Acemoglu.OptimalControl.lp_J_sub
#print axioms Acemoglu.OptimalControl.lp_J_dist
#print axioms Acemoglu.OptimalControl.lp_J_zero
#print axioms Acemoglu.OptimalControl.lp_core_zero
#print axioms Acemoglu.OptimalControl.lp_J_Pu
#print axioms Acemoglu.OptimalControl.lp_core_diff
#print axioms Acemoglu.OptimalControl.lp_core_hasDerivAt
#print axioms Acemoglu.OptimalControl.lyapunovPerron_stable
#print axioms Acemoglu.OptimalControl.stableManifold_unique_of_C1
#print axioms Acemoglu.OptimalControl.theorem_7_19_conclusion
#print axioms Acemoglu.OptimalControl.theorem_7_19
#print axioms Acemoglu.OptimalControl.stableManifoldStatement_holds
#print axioms Acemoglu.OptimalControl.theorem_7_19_saddle2
#print axioms Acemoglu.OptimalControl.theorem_7_19_saddle2_instance
#print axioms Acemoglu.OptimalControl.sensitivity_uniform_near
#print axioms Acemoglu.OptimalControl.sensitivity_tube
#print axioms Acemoglu.OptimalControl.sensitivity_retract_coef
#print axioms Acemoglu.OptimalControl.sensitivity_retract
#print axioms Acemoglu.OptimalControl.sensitivity_exists
#print axioms Acemoglu.OptimalControl.sensitivity_linear_exists
#print axioms Acemoglu.OptimalControl.sensitivity_hasStrictFDerivAt
#print axioms Acemoglu.OptimalControl.sensitivity_globalize
#print axioms Acemoglu.OptimalControl.sensitivity_linear_backward
#print axioms Acemoglu.OptimalControl.fritzJohn_C1
#print axioms Acemoglu.OptimalControl.fritzJohn_costate_operator
#print axioms Acemoglu.OptimalControl.fritzJohn_fixedEndpoint
#print axioms Acemoglu.OptimalControl.fritzJohn_C1_of_variational
#print axioms Acemoglu.OptimalControl.fritzJohn_C1_of_contDiff
#print axioms Acemoglu.OptimalControl.theorem_7_6_statement_holds
#print axioms Acemoglu.OptimalControl.theorem_7_2_statement_holds
#print axioms Acemoglu.OptimalControl.needleRamp
#print axioms Acemoglu.OptimalControl.needleRamp_continuous
#print axioms Acemoglu.OptimalControl.needleRamp_mem
#print axioms Acemoglu.OptimalControl.needleRamp_eq_zero
#print axioms Acemoglu.OptimalControl.needleRamp_eq_one
#print axioms Acemoglu.OptimalControl.needle_integral_abs_le
#print axioms Acemoglu.OptimalControl.needle_integral_ge
#print axioms Acemoglu.OptimalControl.needle_lip_x
#print axioms Acemoglu.OptimalControl.needle_state
#print axioms Acemoglu.OptimalControl.needle_payoff
#print axioms Acemoglu.OptimalControl.theorem_7_3_statement_holds
#print axioms Acemoglu.OptimalControl.halkin_state_C1
#print axioms Acemoglu.OptimalControl.halkin_restrict
#print axioms Acemoglu.OptimalControl.halkin_linear_unique
#print axioms Acemoglu.OptimalControl.theorem_7_9_multiplier
#print axioms Acemoglu.OptimalControl.theorem_7_9_concave
#print axioms Acemoglu.OptimalControl.needleMultiControl
#print axioms Acemoglu.OptimalControl.needleRamp_ne_zero_mem
#print axioms Acemoglu.OptimalControl.needleMulti_active
#print axioms Acemoglu.OptimalControl.needleMulti_sum
#print axioms Acemoglu.OptimalControl.needleMulti_abs_sum_le
#print axioms Acemoglu.OptimalControl.needleMultiControl_continuousOn
#print axioms Acemoglu.OptimalControl.needleMulti_exists_pos_le
#print axioms Acemoglu.OptimalControl.needleMulti_sum_le
#print axioms Acemoglu.OptimalControl.needle_integral_approx
#print axioms Acemoglu.OptimalControl.needleMulti_lip_y
#print axioms Acemoglu.OptimalControl.needleMulti_W_g
#print axioms Acemoglu.OptimalControl.needleMulti_state_of_integral
#print axioms Acemoglu.OptimalControl.needleMulti_gronwall
#print axioms Acemoglu.OptimalControl.needleMulti_split
#print axioms Acemoglu.OptimalControl.needleMulti_bound
#print axioms Acemoglu.OptimalControl.needleMulti_single_dev
#print axioms Acemoglu.OptimalControl.needleMulti_state
#print axioms Acemoglu.OptimalControl.needleMulti_main_bound
#print axioms Acemoglu.OptimalControl.needleMulti_remainder_bound
#print axioms Acemoglu.OptimalControl.needleMulti_expansion
#print axioms Acemoglu.OptimalControl.coneCrossing
#print axioms Acemoglu.OptimalControl.coneCrossing_pair
#print axioms Acemoglu.OptimalControl.coneCrossing_triple
#print axioms Acemoglu.OptimalControl.cone_slope_le
#print axioms Acemoglu.OptimalControl.coneCrossing_of_no_separation
#print axioms Acemoglu.OptimalControl.coneCrossing_perturb
#print axioms Acemoglu.OptimalControl.needle_disjoint_windows
#print axioms Acemoglu.OptimalControl.needleRamp_continuous_param
#print axioms Acemoglu.OptimalControl.coneCrossing_algebra
#print axioms Acemoglu.OptimalControl.fixedEndpoint_needle_contradiction
#print axioms Acemoglu.OptimalControl.fixedEndpoint_stationary
#print axioms Acemoglu.OptimalControl.fixedEndpoint_maxPrinciple
#print axioms Acemoglu.OptimalControl.fixedEndpoint_maxPrinciple_full
#print axioms Acemoglu.OptimalControl.theorem_7_9
#print axioms Acemoglu.OptimalControl.infHorizon_shift_admissible
#print axioms Acemoglu.OptimalControl.theorem_7_9_general
#print axioms Acemoglu.OptimalControl.lpConverse_hasDerivAt
#print axioms Acemoglu.OptimalControl.lpConverse_step
#print axioms Acemoglu.OptimalControl.lpConverse_diff
#print axioms Acemoglu.OptimalControl.lyapunovPerron_converse
#print axioms Acemoglu.OptimalControl.stableManifold_confined
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.mk
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.isOpen_left
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.mem_left
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.finrank_eq
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.disjoint
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.continuous_graph
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.graph_zero
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.graph_mem
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.forward
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.isOpen_right
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.subset
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.tangent
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.confined
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.converse
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.conclusion
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.stays_iff
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.stays_iff_converges
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.stays_iff_forall
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.mem_iff_exists
#print axioms Acemoglu.OptimalControl.IsLocalStableManifold.eventually_mem
#print axioms Acemoglu.OptimalControl.theorem_7_19_converse
#print axioms Acemoglu.OptimalControl.theorem_7_19_converse_unbundled
#print axioms Acemoglu.OptimalControl.theorem_7_19_converse_saddle2
#print axioms Acemoglu.OptimalControl.theorem_7_19_converse_saddle2_instance
#print axioms Acemoglu.OptimalControl.stableManifold_graph
#print axioms Acemoglu.OptimalControl.stableManifold_jump
#print axioms Acemoglu.OptimalControl.stableManifold_jump_coord
#print axioms Acemoglu.OptimalControl.stableManifold_planar_not_mem
#print axioms Acemoglu.OptimalControl.stableManifold_jump_planar
#print axioms Acemoglu.OptimalControl.stableManifold_jump_planar_instance
#print axioms Acemoglu.OptimalControl.theorem_7_19_converse_example
#print axioms Acemoglu.OptimalControl.saddle_left_eigenvector_zero
#print axioms Acemoglu.OptimalControl.forcedSaddleMatrix
#print axioms Acemoglu.OptimalControl.forcedSaddle_eigen
#print axioms Acemoglu.OptimalControl.forcedSaddle_hyperbolic
#print axioms Acemoglu.OptimalControl.forcedSaddle_stableEigenCount
#print axioms Acemoglu.OptimalControl.forcedSaddle_jump_not_mem
#print axioms Acemoglu.OptimalControl.stableManifold_jump_planar_forced
#print axioms Acemoglu.OptimalControl.stableManifold_jump_planar_forced_instance
