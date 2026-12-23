/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.CapitalFlows

/-! # Existence of the world equilibrium with free capital flows (Acemoglu, Prop. 19.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Proposition 19.3, MS p. 756.
`proposition_19_3` (module `CapitalFlows`) characterises every world equilibrium; here such an
equilibrium is constructed from any initial wealth distribution `w₀` with positive world
capital `k(0) = Σ A_jw₀_j/Σ A_j`, under the solvency condition `w₀_j + H > 0` that the book
leaves implicit, `H = ∫_0^∞ e^{−∫_0^t(r−g−n)} w(t) dt` the world's human wealth per effective
worker along the saddle path (`capitalFlows_humanWealth`).

* `capitalFlows_discount_decay`: once `r − n' ≥ b`, the discount factor decays like `e^{−bt}`.
* `capitalFlows_integrableOn_Ioi`: a continuous function, eventually bounded, times such a
  discount factor is integrable on `(0, ∞)`; `capitalFlows_integral_Ioi_pos`: a positive one has
  positive integral.
* `proposition_19_3_exists`: the construction. The world follows the Chapter 8 saddle path
  `(k, c)` from `k(0)` (`proposition_8_7`); `r = f'(k) − δ` (glued at `t = 0` by `k(max t 0)` so
  that `r` is continuous on `ℝ`); consumption is rebuilt from the costate,
  `ĉ = (e^{dt}μ)^{−1/θ}`, which has a two-sided derivative at `0`; country `j` consumes
  `λ_jĉ` with `λ_j = 1 + (w₀_j − k(0))/C`, `C = ∫_0^∞ e^{−∫(r−g−n)}c`, borrows
  `b_j = (λ_j − 1)ĉ`, and holds `a_j = (λ_j − 1)(C − ∫_0^t e^{−∫(r−g−n)}c)/e^{−∫_0^t(r−g−n)}`.
  The world budget `C = k(0) + H` (integration of `d(e^{−∫(r−g−n)}k)/dt` and the TVC) turns
  `λ_j > 0` into the solvency condition, so `λ_j = (w₀_j + H)/(k(0) + H)`.
* `proposition_19_3_needs_solvency`: conversely, every equilibrium has `w₀_j + H > 0` (the
  integrated household budget gives `∫_0^∞ e^{−∫(r−g−n)}c_j = w₀_j + H`); hence
  `proposition_19_3_exists_iff` (existence iff solvency) and `proposition_19_3_existsUnique`.
* `proposition_19_3_exists_of_pos`: with positive initial wealth in every country the solvency
  condition holds (`capitalFlows_wage_pos`, `capitalFlows_humanWealth_nonneg`), so an
  equilibrium exists; closed instance `proposition_19_3_exists_cobbDouglas` (wealth `1`, `2`).
-/

namespace Acemoglu.TradeAndGrowth

open MeasureTheory Filter Topology Set RamseyCassKoopmans Acemoglu.NeoclassicalGrowth

section CapitalFlowsExistence

/-- Acemoglu, (19.5) and §19.1.1, MS pp. 754–756: the world's human wealth per effective worker
along a capital path `k`, `H = ∫_0^∞ e^{−∫_0^t(r−g−n)} w(t) dt` with `r = f'(k) − δ` and wage
`w = f(k) − f'(k)k` (the integral is `0` if not integrable; it is integrable along the saddle
path). -/
noncomputable def capitalFlows_humanWealth (f : ℝ → ℝ) (δ g n : ℝ) (k : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, household_discount (g + n) (fun s => deriv f (k s) - δ) t *
    (f (k t) - deriv f (k t) * k t)

/-- Exponential decay of the discount factor: if `r(t) − n' ≥ b` for `t ≥ T`, then
`e^{−∫_0^t(r−n')} ≤ e^{−∫_0^T(r−n')} e^{bT} e^{−bt}` for `t ≥ T`. -/
theorem capitalFlows_discount_decay {n' b T : ℝ} {r : ℝ → ℝ} (hr : Continuous r)
    (hb : ∀ t, T ≤ t → b ≤ r t - n') :
    ∀ t, T ≤ t → household_discount n' r t ≤
      household_discount n' r T * Real.exp (b * T) * Real.exp (-b * t) := by
  set G : ℝ → ℝ := fun t => household_discount n' r t * Real.exp (b * t) with hG
  have hGd : ∀ t, HasDerivAt G (household_discount n' r t * Real.exp (b * t) *
      (b - (r t - n'))) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (b * s)) (Real.exp (b * t) * b) t := by
      simpa using ((hasDerivAt_id' t).const_mul b).exp
    refine ((household_discount_hasDerivAt hr t).mul he).congr_deriv ?_
    ring
  have hanti : AntitoneOn G (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t _ => (hGd t).continuousAt.continuousWithinAt)
      (fun t _ => (hGd t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro t ht
    rw [(hGd t).deriv]
    have := household_discount_pos n' r t
    have := Real.exp_pos (b * t)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hb t (le_of_lt ht)])
  intro t ht
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hG] at h
  have e : Real.exp (b * t) * Real.exp (-b * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc household_discount n' r t
      = household_discount n' r t * Real.exp (b * t) * Real.exp (-b * t) := by
        rw [mul_assoc, e, mul_one]
    _ ≤ household_discount n' r T * Real.exp (b * T) * Real.exp (-b * t) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` of `D x`, `D, x` continuous, `D ≥ 0`, when `D(t) ≤ Ce^{−bt}`
(`b > 0`) and `|x(t)| ≤ X` for `t ≥ T ≥ 0`. -/
theorem capitalFlows_integrableOn_Ioi {D x : ℝ → ℝ} {C X b T : ℝ} (hD : Continuous D)
    (hx : Continuous x) (hT : 0 ≤ T) (hb : 0 < b) (hD0 : ∀ t, 0 ≤ D t)
    (hDb : ∀ t, T ≤ t → D t ≤ C * Real.exp (-b * t)) (hxb : ∀ t, T ≤ t → |x t| ≤ X) :
    IntegrableOn (fun t => D t * x t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  refine IntegrableOn.union ((hD.mul hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi T hb).const_mul (C * X))
    (hD.mul hx).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht' : T ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD0 t)]
  have h1 := hDb t ht'
  have h2 := hxb t ht'
  have hC : 0 ≤ C * Real.exp (-b * t) := (hD0 t).trans h1
  calc D t * |x t| ≤ C * Real.exp (-b * t) * X :=
        mul_le_mul h1 h2 (abs_nonneg _) hC
    _ = C * X * Real.exp (-b * t) := by ring

/-- A continuous function, positive on `[0, ∞)` and integrable on `(0, ∞)`, has positive
integral over `(0, ∞)`. -/
theorem capitalFlows_integral_Ioi_pos {F : ℝ → ℝ} (hF : Continuous F)
    (hpos : ∀ t, 0 ≤ t → 0 < F t) (hint : IntegrableOn F (Ioi 0)) :
    0 < ∫ t in Ioi 0, F t := by
  have h1 : 0 < ∫ t in (0 : ℝ)..1, F t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable _ _)
      (fun t ht => hpos t ht.1.le) zero_lt_one
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine h1.trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  simp only [id]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 1)
    (hF.intervalIntegrable 1 t)]
  have : 0 ≤ ∫ u in (1 : ℝ)..t, F u :=
    intervalIntegral.integral_nonneg ht fun u hu => (hpos u (by linarith [hu.1])).le
  linarith

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ ρ n g δ : ℝ} {A w0 : ι → ℝ}

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence of the equilibrium path). Common
discount rate `ρ`, `0 < θ ≠ 1`, the Cass primitives `P`, `A_j > 0`, positive initial world
capital `k(0) = Σ_j A_jw₀_j/Σ_j A_j`, and the solvency condition `w₀_j + H > 0` for every
country, `H` the human wealth (`capitalFlows_humanWealth`) along the world saddle path from
`k(0)` (stated for every solution of the Ramsey system from `k(0)` with the TVC; there is
exactly one, `proposition_8_7`). Then a world equilibrium with free capital flows from `w₀`
exists (and by `proposition_19_3` it is unique and has all the properties listed there). -/
theorem proposition_19_3_exists [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hK0 : 0 < (∑ j, A j * w0 j) / ∑ j, A j)
    (hsolv : ∀ ks cs μs : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f
        (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) ks cs μs →
      (∀ t, 0 ≤ t → 0 < ks t) → ks 0 = (∑ j, A j * w0 j) / ∑ j, A j →
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (cs T) * ks T) atTop (𝓝 0) →
      ∀ j, 0 < w0 j + capitalFlows_humanWealth f δ g n ks) :
    ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b := by
  have hsumA : 0 < ∑ j, A j := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  have hspec := cassSteady_spec P
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  obtain ⟨ks, cs, μs, h0, hsol, hkpos, -, htvc, hlimk, hlimc, -, -, -, -⟩ :=
    proposition_8_7 hθ hθ1 P hK0
  have hH := hsolv ks cs μs hsol hkpos h0 htvc
  obtain ⟨hcpos, hccont, hkd, hμrel, hμd⟩ := hsol
  set K0 := (∑ j, A j * w0 j) / ∑ j, A j with hK0def
  -- the glued capital path and the interest rate
  have hkc : ContinuousOn ks (Ici 0) := fun t ht => (hkd t ht).continuousAt.continuousWithinAt
  set kk : ℝ → ℝ := fun t => ks (max t 0) with hkk
  have hkkc : Continuous kk :=
    hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hkkpos : ∀ t, 0 < kk t := fun t => hkpos _ (le_max_right t 0)
  have hkk_eq : ∀ t, 0 ≤ t → kk t = ks t := fun t ht => by simp only [hkk, max_eq_left ht]
  set r : ℝ → ℝ := fun t => deriv f (kk t) - δ with hr
  have hfpc : ∀ t, ContinuousAt (fun s => deriv f (kk s)) t := fun t =>
    (P.f_prime_cont.continuousAt (Ioi_mem_nhds (hkkpos t))).comp hkkc.continuousAt
  have hrc : Continuous r :=
    continuous_iff_continuousAt.2 fun t => (hfpc t).sub continuousAt_const
  have hr_eq : ∀ t, 0 ≤ t → r t = deriv f (ks t) - δ := fun t ht => by
    simp only [hr, hkk_eq t ht]
  set D : ℝ → ℝ := household_discount (g + n) r with hD
  have hDc : Continuous D := household_discount_continuous hrc
  have hDpos : ∀ t, 0 < D t := household_discount_pos _ _
  have hDd : ∀ t, HasDerivAt D (-(r t - (g + n)) * D t) t := household_discount_hasDerivAt hrc
  have hD0 : D 0 = 1 := household_discount_zero _ _
  -- the current-value costate `X = e^{dt}μ = c^{−θ}` and consumption rebuilt from it
  set X : ℝ → ℝ := fun t => Real.exp ((ρ - n - (1 - θ) * g) * t) * μs t with hX
  have hcrra : ∀ t, 0 ≤ t →
      deriv (AKMM.ContinuousTime.crraUtility θ) (cs t) = cs t ^ (-θ) := fun t ht =>
    (AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hcpos t ht)).1.deriv
  have hXeq : ∀ t, 0 ≤ t → X t = cs t ^ (-θ) := fun t ht => by
    simp only [hX]
    rw [hμrel t ht, hcrra t ht, ← mul_assoc, ← Real.exp_add,
      show (ρ - n - (1 - θ) * g) * t + -(ρ - n - (1 - θ) * g) * t = 0 by ring, Real.exp_zero,
      one_mul]
  have hXpos : ∀ t, 0 ≤ t → 0 < X t := fun t ht => by
    rw [hXeq t ht]; exact Real.rpow_pos_of_pos (hcpos t ht) _
  have hXd : ∀ t, 0 ≤ t → HasDerivAt X (-(r t - (ρ + θ * g)) * X t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp ((ρ - n - (1 - θ) * g) * s))
        (Real.exp ((ρ - n - (1 - θ) * g) * t) * (ρ - n - (1 - θ) * g)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (ρ - n - (1 - θ) * g)).exp
    refine (he.mul (hμd t ht)).congr_deriv ?_
    rw [hr_eq t ht]
    simp only [hX]
    ring
  have htvcD : Tendsto (fun t => D t * ks t) atTop (𝓝 0) := by
    refine (household_tvc_iff_strict_npg (ρ := ρ + θ * g) (n := g + n) (a := ks) hrc hXd
      (hXpos 0 le_rfl)).1 (htvc.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hX]
    rw [hμrel t ht, show ρ + θ * g - (g + n) = ρ - n - (1 - θ) * g by ring]
    have e : Real.exp (-(ρ - n - (1 - θ) * g) * t) *
        Real.exp ((ρ - n - (1 - θ) * g) * t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    linear_combination -(deriv (AKMM.ContinuousTime.crraUtility θ) (cs t) * ks t *
      Real.exp (-(ρ - n - (1 - θ) * g) * t)) * e
  set ch : ℝ → ℝ := fun t => X t ^ (-1 / θ) with hch
  have hch_eq : ∀ t, 0 ≤ t → ch t = cs t := fun t ht => by
    simp only [hch]
    rw [hXeq t ht, ← Real.rpow_mul (hcpos t ht).le,
      show -θ * (-1 / θ) = 1 by field_simp, Real.rpow_one]
  have hchd : ∀ t, 0 ≤ t → HasDerivAt ch (ch t * ((r t - ρ - θ * g) / θ)) t := by
    intro t ht
    refine ((hXd t ht).rpow_const (p := -1 / θ) (Or.inl (hXpos t ht).ne')).congr_deriv ?_
    simp only [hch]
    rw [Real.rpow_sub_one (hXpos t ht).ne']
    have := (hXpos t ht).ne'
    field_simp
    ring
  -- the discounted integrals of consumption and wages
  set cc : ℝ → ℝ := fun t => cs (max t 0) with hcc
  have hccc : Continuous cc :=
    hccont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hcc_eq : ∀ t, 0 ≤ t → cc t = ch t := fun t ht => by
    simp only [hcc, max_eq_left ht]; exact (hch_eq t ht).symm
  set ww : ℝ → ℝ := fun t => f (kk t) - deriv f (kk t) * kk t with hww
  have hwwc : Continuous ww := continuous_iff_continuousAt.2 fun t =>
    ((P.f_diff _ (hkkpos t)).continuousAt.comp hkkc.continuousAt).sub
      ((hfpc t).mul hkkc.continuousAt)
  set Ic : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * cc s with hIc
  set Iw : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * ww s with hIw
  have hIcd : ∀ t, HasDerivAt Ic (D t * cc t) t :=
    household_hasDerivAt_integral (hDc.mul hccc)
  have hIwd : ∀ t, HasDerivAt Iw (D t * ww t) t :=
    household_hasDerivAt_integral (hDc.mul hwwc)
  -- exponential decay of the discount factor and eventual bounds
  have hrlim : Tendsto (fun t => r t - (g + n)) atTop (𝓝 (ρ - n - (1 - θ) * g)) := by
    have h := ((P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp hlimk).sub_const
      (δ + (g + n))
    rw [hspec.2, show ρ - n - (1 - θ) * g + (n + g + δ) - (δ + (g + n)) =
      ρ - n - (1 - θ) * g by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp, hr_eq t ht]
    ring
  have hcclim : Tendsto cc atTop (𝓝 (cassSteadyConsumption P)) := by
    refine hlimc.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change cs t = cs (max t 0)
    rw [max_eq_left ht]
  have hwwlim : Tendsto ww atTop
      (𝓝 (f (cassSteady P) - deriv f (cassSteady P) * cassSteady P)) := by
    have hfc := (P.f_diff _ hspec.1).continuousAt.tendsto.comp hlimk
    have hfpl := (P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp hlimk
    refine (hfc.sub (hfpl.mul hlimk)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hww, Function.comp, hkk_eq t ht]
  set b := (ρ - n - (1 - θ) * g) / 2 with hb
  have hbpos : 0 < b := by positivity
  have hev := ((hrlim.eventually (eventually_ge_nhds (show b < ρ - n - (1 - θ) * g by
    rw [hb]; linarith))).and ((hcclim.abs.eventually (eventually_le_nhds
      (lt_add_one |cassSteadyConsumption P|))).and (hwwlim.abs.eventually (eventually_le_nhds
      (lt_add_one |f (cassSteady P) - deriv f (cassSteady P) * cassSteady P|)))))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
  set T := max T0 0 with hT
  have hT0le : T0 ≤ T := le_max_left _ _
  have hTnn : 0 ≤ T := le_max_right _ _
  have hdecay := capitalFlows_discount_decay (n' := g + n) (T := T) hrc
    (fun t ht => (hT0 t (hT0le.trans ht)).1)
  have hDnn : ∀ t, 0 ≤ D t := fun t => (hDpos t).le
  have hintc : IntegrableOn (fun t => D t * cc t) (Ioi 0) :=
    capitalFlows_integrableOn_Ioi hDc hccc hTnn hbpos hDnn hdecay
      (fun t ht => (hT0 t (hT0le.trans ht)).2.1)
  have hintw : IntegrableOn (fun t => D t * ww t) (Ioi 0) :=
    capitalFlows_integrableOn_Ioi hDc hwwc hTnn hbpos hDnn hdecay
      (fun t ht => (hT0 t (hT0le.trans ht)).2.2)
  set Cint := ∫ t in Ioi 0, D t * cc t with hCint
  set Hw := ∫ t in Ioi 0, D t * ww t with hHw
  have hIclim : Tendsto Ic atTop (𝓝 Cint) :=
    intervalIntegral_tendsto_integral_Ioi 0 hintc tendsto_id
  have hIwlim : Tendsto Iw atTop (𝓝 Hw) :=
    intervalIntegral_tendsto_integral_Ioi 0 hintw tendsto_id
  have hCpos : 0 < Cint := capitalFlows_integral_Ioi_pos (hDc.mul hccc)
    (fun t ht => mul_pos (hDpos t) (by rw [hcc_eq t ht, hch_eq t ht]; exact hcpos t ht)) hintc
  -- the human wealth of the statement is `Hw`
  have hHeq : capitalFlows_humanWealth f δ g n ks = Hw := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [hww, hkk_eq t ht0]
    rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := r)
      (fun s hs => (hr_eq s hs).symm) ht0]
  -- the world budget: `C = k(0) + H`
  have hbudget : Cint = K0 + Hw := by
    set Φ : ℝ → ℝ := fun t => D t * ks t - Iw t + Ic t with hΦ
    have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ 0 t := by
      intro t ht
      refine (((hDd t).mul (hkd t ht)).sub (hIwd t) |>.add (hIcd t)).congr_deriv ?_
      rw [hcc_eq t ht, hch_eq t ht, hr_eq t ht]
      simp only [hww, hkk_eq t ht]
      ring
    have hΦlim : Tendsto Φ atTop (𝓝 (0 - Hw + Cint)) := (htvcD.sub hIwlim).add hIclim
    have h := capitalFlows_eq_of_const_tendsto (capitalFlows_const_of_deriv_zero hΦd) hΦlim
    simp only [hΦ, hD0, h0, one_mul, hIw, hIc, intervalIntegral.integral_same] at h
    linarith
  -- the consumption shares
  set lam : ι → ℝ := fun j => 1 + (w0 j - K0) / Cint with hlam
  have hlampos : ∀ j, 0 < lam j := by
    intro j
    have := hH j
    rw [hHeq] at this
    simp only [hlam]
    have : 0 < (w0 j - K0) / Cint + 1 := by
      rw [div_add_one hCpos.ne']
      exact div_pos (by linarith) hCpos
    linarith
  have hlam_sum : ∑ j, A j * (lam j - 1) = 0 := by
    simp only [hlam, add_sub_cancel_left]
    have e0 : ∀ x, A x * ((w0 x - K0) / Cint) = A x * (w0 x - K0) / Cint := fun x => by ring
    simp only [e0]
    rw [← Finset.sum_div, div_eq_zero_iff]
    left
    have e : ∑ j, A j * (w0 j - K0) = ∑ j, A j * w0 j - K0 * ∑ j, A j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hK0def, div_mul_cancel₀ _ hsumA.ne', sub_self]
  refine ⟨r, fun _ => ks, fun j t => lam j * ch t,
    fun j t => (lam j - 1) * (Cint - Ic t) / D t, fun j t => (lam j - 1) * ch t,
    ⟨hrc, fun _ t ht => hkpos t ht, fun _ t ht x hx => ?_, fun j t ht => ?_,
      fun j t ht => ?_, fun j t ht => ?_, fun j => ?_, fun j t ht => ?_, fun j => ?_,
      fun _ => htvcD, fun t _ => ?_, fun j => ?_⟩⟩
  · -- firms
    refine (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff (hkpos t ht)).2 ?_ x hx
    rw [hr_eq t ht]
    ring
  · -- capital accumulation
    refine (hkd t ht).congr_deriv ?_
    rw [← hch_eq t ht]
    ring
  · -- foreign assets
    have h := (((hIcd t).const_sub Cint).const_mul (lam j - 1)).div (hDd t) (hDpos t).ne'
    refine h.congr_deriv ?_
    rw [hcc_eq t ht]
    have := (hDpos t).ne'
    field_simp
    ring
  · -- positive consumption
    exact mul_pos (hlampos j) (by rw [hch_eq t ht]; exact hcpos t ht)
  · -- continuous consumption
    exact fun t ht => ((hchd t ht).continuousAt.const_mul (lam j)).continuousWithinAt
  · -- the Euler equation
    refine ((hchd t ht).const_mul (lam j)).congr_deriv ?_
    ring
  · -- the no-Ponzi condition
    simp only [← hD]
    have h := (tendsto_const_nhds (x := Cint)).sub hIclim |>.const_mul (lam j - 1)
    rw [sub_self, mul_zero] at h
    refine h.congr fun t => ?_
    have := (hDpos t).ne'
    field_simp
  · -- market clearing
    have e : ∑ j, A j * ((lam j - 1) * ch t) = (∑ j, A j * (lam j - 1)) * ch t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hlam_sum, zero_mul]
  · -- initial wealth
    simp only [hIc, intervalIntegral.integral_same, sub_zero, hD0, div_one, h0, hlam]
    field_simp
    ring

/-- The wage per effective worker is positive: `f(k) − f'(k)k > 0` for `k > 0` (strict
concavity and `f(0) = 0`). -/
theorem capitalFlows_wage_pos {U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {k : ℝ}
    (hk : 0 < k) : 0 < f k - deriv f k * k := by
  have h := P.f_conc.deriv_lt_slope (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk.le) hk
    (P.f_diff k hk)
  rw [slope_def_field, P.f_zero, sub_zero, sub_zero, lt_div_iff₀ hk] at h
  linarith

/-- Human wealth along any positive capital path is nonnegative (positive wages). -/
theorem capitalFlows_humanWealth_nonneg {U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 < k t) : 0 ≤ capitalFlows_humanWealth f δ g n k :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (household_discount_pos _ _ _).le (capitalFlows_wage_pos P (hk t (le_of_lt ht))).le

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence, the case of positive initial
wealth): if every country starts with positive wealth `w₀_j > 0`, the solvency condition of
`proposition_19_3_exists` holds (human wealth is nonnegative) and a world equilibrium with free
capital flows exists. -/
theorem proposition_19_3_exists_of_pos [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hw0 : ∀ j, 0 < w0 j) :
    ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b := by
  have hsumA : 0 < ∑ j, A j := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  refine proposition_19_3_exists hθ hθ1 P hA
    (div_pos (Finset.sum_pos (fun j _ => mul_pos (hA j) (hw0 j)) Finset.univ_nonempty) hsumA)
    fun ks _ _ _ hks _ _ j => ?_
  have := capitalFlows_humanWealth_nonneg (δ := δ) (g := g) (n := n) P hks
  linarith [hw0 j]

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence and uniqueness): under the
hypotheses of `proposition_19_3_exists` there is a world equilibrium with free capital flows
from `w₀`, and every equilibrium from `w₀` has the same interest rate, capital, consumption
and foreign assets on `[0, ∞)` (`proposition_19_3`, item 5). -/
theorem proposition_19_3_existsUnique [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hK0 : 0 < (∑ j, A j * w0 j) / ∑ j, A j)
    (hsolv : ∀ ks cs μs : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f
        (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) ks cs μs →
      (∀ t, 0 ≤ t → 0 < ks t) → ks 0 = (∑ j, A j * w0 j) / ∑ j, A j →
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (cs T) * ks T) atTop (𝓝 0) →
      ∀ j, 0 < w0 j + capitalFlows_humanWealth f δ g n ks) :
    ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b ∧
      ∀ (r' : ℝ → ℝ) (k' c' a' b' : ι → ℝ → ℝ),
        capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r' k' c' a' b' →
        ∀ j t, 0 ≤ t → r' t = r t ∧ k' j t = k j t ∧ c' j t = c j t ∧ a' j t = a j t := by
  obtain ⟨r, k, c, a, b, E⟩ := proposition_19_3_exists hθ hθ1 P hA hK0 hsolv
  exact ⟨r, k, c, a, b, E, (proposition_19_3 hθ hθ1 P hA E).2.2.2.2.2.2.2.2⟩

/-- Acemoglu, Proposition 19.3, MS p. 756 (the solvency condition is necessary; correction to
the printed "from any initial distribution"): in every world equilibrium with free capital
flows, every country has `w₀_j + H > 0`, `H` the human wealth along the equilibrium capital
path (which is the world saddle path, `proposition_19_3`). The household budget integrates to
`∫_0^t e^{−∫(r−g−n)}c_j → w₀_j + H`, and the left side is positive. With
`proposition_19_3_exists`, an equilibrium exists iff every country is solvent. -/
theorem proposition_19_3_needs_solvency [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) (j : ι) :
    0 < w0 j + capitalFlows_humanWealth f δ g n (k j) := by
  have hspec := cassSteady_spec P
  obtain ⟨-, -, -, -, hrlim0, hkj, -⟩ := proposition_19_3 hθ hθ1 P hA E
  have hr_eq : ∀ t, 0 ≤ t → r t = deriv f (k j t) - δ := fun t ht => by
    have := (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff (E.kpos j t ht)).1
      (E.firm j t ht)
    linarith
  set D : ℝ → ℝ := household_discount (g + n) r with hD
  have hDc : Continuous D := household_discount_continuous E.rcont
  have hDpos : ∀ t, 0 < D t := household_discount_pos _ _
  have hDd : ∀ t, HasDerivAt D (-(r t - (g + n)) * D t) t :=
    household_discount_hasDerivAt E.rcont
  -- glued continuous versions of the country's capital, wage and consumption
  have hkc : ContinuousOn (k j) (Ici 0) := fun t ht =>
    (E.capital j t ht).continuousAt.continuousWithinAt
  set kk : ℝ → ℝ := fun t => k j (max t 0) with hkk
  have hkkc : Continuous kk :=
    hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hkkpos : ∀ t, 0 < kk t := fun t => E.kpos j _ (le_max_right t 0)
  have hkk_eq : ∀ t, 0 ≤ t → kk t = k j t := fun t ht => by simp only [hkk, max_eq_left ht]
  set ww : ℝ → ℝ := fun t => f (kk t) - deriv f (kk t) * kk t with hww
  have hwwc : Continuous ww := continuous_iff_continuousAt.2 fun t =>
    ((P.f_diff _ (hkkpos t)).continuousAt.comp hkkc.continuousAt).sub
      (((P.f_prime_cont.continuousAt (Ioi_mem_nhds (hkkpos t))).comp hkkc.continuousAt).mul
        hkkc.continuousAt)
  set cc : ℝ → ℝ := fun t => c j (max t 0) with hcc
  have hccc : Continuous cc :=
    (E.ccont j).comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hcc_eq : ∀ t, 0 ≤ t → cc t = c j t := fun t ht => by simp only [hcc, max_eq_left ht]
  set Ic : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * cc s with hIc
  set Iw : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * ww s with hIw
  have hIcd : ∀ t, HasDerivAt Ic (D t * cc t) t :=
    household_hasDerivAt_integral (hDc.mul hccc)
  have hIwd : ∀ t, HasDerivAt Iw (D t * ww t) t :=
    household_hasDerivAt_integral (hDc.mul hwwc)
  -- integrability of the discounted wage
  have hrlim : Tendsto (fun t => r t - (g + n)) atTop (𝓝 (ρ - n - (1 - θ) * g)) := by
    have h := hrlim0.sub_const (g + n)
    rwa [show ρ + θ * g - (g + n) = ρ - n - (1 - θ) * g by ring] at h
  have hwwlim : Tendsto ww atTop
      (𝓝 (f (cassSteady P) - deriv f (cassSteady P) * cassSteady P)) := by
    have hfc := (P.f_diff _ hspec.1).continuousAt.tendsto.comp (hkj j)
    have hfpl := (P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp (hkj j)
    refine (hfc.sub (hfpl.mul (hkj j))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hww, Function.comp, hkk_eq t ht]
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  set bb := (ρ - n - (1 - θ) * g) / 2 with hbb
  have hbpos : 0 < bb := by positivity
  have hev := (hrlim.eventually (eventually_ge_nhds (show bb < ρ - n - (1 - θ) * g by
    rw [hbb]; linarith))).and (hwwlim.abs.eventually (eventually_le_nhds
      (lt_add_one |f (cassSteady P) - deriv f (cassSteady P) * cassSteady P|)))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
  set T := max T0 0 with hT
  have hT0le : T0 ≤ T := le_max_left _ _
  have hTnn : 0 ≤ T := le_max_right _ _
  have hintw : IntegrableOn (fun t => D t * ww t) (Ioi 0) :=
    capitalFlows_integrableOn_Ioi hDc hwwc hTnn hbpos (fun t => (hDpos t).le)
      (capitalFlows_discount_decay (n' := g + n) (T := T) E.rcont
        fun t ht => (hT0 t (hT0le.trans ht)).1)
      (fun t ht => (hT0 t (hT0le.trans ht)).2)
  set Hw := ∫ t in Ioi 0, D t * ww t with hHw
  have hIwlim : Tendsto Iw atTop (𝓝 Hw) :=
    intervalIntegral_tendsto_integral_Ioi 0 hintw tendsto_id
  have hHeq : capitalFlows_humanWealth f δ g n (k j) = Hw := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [hww, hkk_eq t ht0]
    rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := r)
      (fun s hs => (hr_eq s hs).symm) ht0]
  -- the integrated household budget
  set Φ : ℝ → ℝ := fun t => D t * (k j t + a j t) - Iw t + Ic t with hΦ
  have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ 0 t := by
    intro t ht
    refine (((hDd t).mul ((E.capital j t ht).add (E.assets j t ht))).sub (hIwd t) |>.add
      (hIcd t)).congr_deriv ?_
    rw [hcc_eq t ht, hr_eq t ht]
    simp only [hww, hkk_eq t ht, Pi.add_apply]
    ring
  have hΦc := capitalFlows_const_of_deriv_zero hΦd
  have hΦ0 : Φ 0 = w0 j := by
    simp only [hΦ, hD, household_discount_zero, one_mul, hIw, hIc,
      intervalIntegral.integral_same, sub_zero, add_zero, E.init j]
  have hDKA : Tendsto (fun t => D t * (k j t + a j t)) atTop (𝓝 0) := by
    have h := (E.tvc j).add (E.npg j)
    rw [add_zero] at h
    exact h.congr fun t => by ring
  have hIclim : Tendsto Ic atTop (𝓝 (w0 j + Hw)) := by
    have h := ((tendsto_const_nhds (x := w0 j)).sub hDKA).add hIwlim
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hΦc t ht
    rw [hΦ0] at this
    simp only [hΦ] at this
    linarith
  have hpos : ∀ t, 0 ≤ t → 0 < D t * cc t := fun t ht =>
    mul_pos (hDpos t) (by rw [hcc_eq t ht]; exact E.cpos j t ht)
  have h1 : 0 < Ic 1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hDc.mul hccc).intervalIntegrable _ _)
      (fun t ht => hpos t ht.1.le) zero_lt_one
  rw [hHeq]
  refine h1.trans_le (ge_of_tendsto hIclim ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have e : (∫ s in (0 : ℝ)..1, D s * cc s) + (∫ s in (1 : ℝ)..t, D s * cc s) =
      ∫ s in (0 : ℝ)..t, D s * cc s := intervalIntegral.integral_add_adjacent_intervals
    ((hDc.mul hccc).intervalIntegrable 0 1) ((hDc.mul hccc).intervalIntegrable 1 t)
  have : 0 ≤ ∫ u in (1 : ℝ)..t, D u * cc u :=
    intervalIntegral.integral_nonneg ht fun u hu => (hpos u (by linarith [hu.1])).le
  change ∫ s in (0 : ℝ)..1, D s * cc s ≤ ∫ s in (0 : ℝ)..t, D s * cc s
  linarith

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence, exact condition): with positive
initial world capital, a world equilibrium with free capital flows from `w₀` exists iff every
country is solvent, `w₀_j + H > 0`, `H` the human wealth along the world saddle path
(`proposition_19_3_exists`, `proposition_19_3_needs_solvency`). -/
theorem proposition_19_3_exists_iff [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hK0 : 0 < (∑ j, A j * w0 j) / ∑ j, A j) :
    (∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) ↔
    ∀ ks cs μs : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f
        (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) ks cs μs →
      (∀ t, 0 ≤ t → 0 < ks t) → ks 0 = (∑ j, A j * w0 j) / ∑ j, A j →
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (cs T) * ks T) atTop (𝓝 0) →
      ∀ j, 0 < w0 j + capitalFlows_humanWealth f δ g n ks := by
  refine ⟨fun ⟨r, k, c, a, b, E⟩ ks cs μs hsol hks h0 htvc j => ?_,
    proposition_19_3_exists hθ hθ1 P hA hK0⟩
  have hsolv := proposition_19_3_needs_solvency hθ hθ1 P hA E j
  obtain ⟨hsolw, hKpos, htvcw, -, -⟩ := capitalFlows_world hθ hθ1 P hA E
  obtain ⟨ks1, cs1, μs1, -, -, -, -, -, -, -, -, -, -, huniq⟩ := proposition_8_7 hθ hθ1 P hK0
  have hcom := capitalFlows_common P hA E
  have hk0 := (proposition_19_3 hθ hθ1 P hA E).1
  have heq : ∀ t, 0 ≤ t → ks t = k j t := fun t ht => by
    have e1 := (huniq ks cs μs hsol hks h0 (Or.inl htvc) t ht).1
    have e2 := (huniq _ _ _ hsolw hKpos hk0 (Or.inl htvcw) t ht).1
    rw [e1, ← e2, hcom j t ht]
  have hH : capitalFlows_humanWealth f δ g n ks = capitalFlows_humanWealth f δ g n (k j) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [heq t ht0]
    rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := fun s => deriv f (k j s) - δ)
      (fun s hs => by simp only [heq s hs]) ht0]
  rw [hH]
  exact hsolv

/-- A closed instance of `proposition_19_3_exists_of_pos` away from the steady state: two
countries with initial wealth `1` and `2`, `f(k) = k^{1/2}`, `θ = 2`, `ρ = g = 1`,
`n = δ = 0`, `A_j = 1`. -/
theorem proposition_19_3_exists_cobbDouglas :
    ∃ (r : ℝ → ℝ) (k c a b : Fin 2 → ℝ → ℝ),
      capitalFlows_Equilibrium (fun x : ℝ => x ^ (1 / 2 : ℝ)) 2 0 1 0 (fun _ => 1) (fun _ => 1)
        ![1, 2] r k c a b := by
  have P0 := (proposition_8_4_hypotheses_cobbDouglas_crra (α := 1 / 2) (θ := 2) (ρ := 3) (n := 1)
    (δ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1
  have e1 : (3 : ℝ) - 1 = 1 - 0 - (1 - 2) * 1 := by norm_num
  have e2 : (1 : ℝ) + 0 = 0 + 1 + 0 := by norm_num
  rw [e1, e2] at P0
  exact proposition_19_3_exists_of_pos (A := fun _ : Fin 2 => (1 : ℝ)) (by norm_num)
    (by norm_num) P0 (fun _ => one_pos) (fun j => by fin_cases j <;> norm_num)

end CapitalFlowsExistence

end Acemoglu.TradeAndGrowth
