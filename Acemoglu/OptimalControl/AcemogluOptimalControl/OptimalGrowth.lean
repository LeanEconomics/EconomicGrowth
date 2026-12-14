/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import RamseyCassKoopmans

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
