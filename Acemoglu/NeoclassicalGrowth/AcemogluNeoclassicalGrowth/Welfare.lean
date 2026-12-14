/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Household
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Competitive equilibrium and optimal growth (Acemoglu, §§8.1–8.3, Proposition 8.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 8, (8.5)–(8.6) (MS p. 311),
Definitions 8.1–8.2 (MS pp. 313–314), §8.3 and Proposition 8.1 (MS pp. 317–318).

* Factor prices (8.5)–(8.6): `equation_8_5_8_6` (from AKMM `market_firm_marginal_products` and
  `market_firm_optimal`: `R = f'(k)`, `w = f(k) − kf'(k)`, zero and maximal profit).
* Aggregate household (`HouseholdAggregateFeasible`, `HouseholdAggregateOptimal`) and its
  per-capita reduction (`household_aggregate_objective_eq`, `household_aggregate_feasible_iff`,
  `household_aggregate_optimal_iff`).
* Definition 8.1 (`definition_8_1`, aggregates `C, K, w, R`) and Definition 8.2
  (`definition_8_2`, per capita, assets `a = k` unrestricted in sign, no-Ponzi-game condition
  (8.10)); their equivalence `definition_8_1_iff_definition_8_2`.
* The optimal growth problem (`PlannerFeasible`, `PlannerOptimal`), its Hamiltonian conditions
  (`section_8_3_planner_hamiltonian`), the planner's Euler equation is (8.20)
  (`section_8_3_planner_euler`) and its transversality condition is (8.11)
  (`section_8_3_planner_tvc`).
* Proposition 8.1, without irreversible investment and with households holding bonds:
  a path satisfying the planner's conditions is a competitive equilibrium
  (`proposition_8_1_decentralization`, second welfare theorem); every competitive equilibrium
  is optimal against every feasible path with `k ≥ 0`, disinvestment allowed
  (`proposition_8_1_pareto`, first welfare theorem, via `welfare_objective_mono`); together
  `proposition_8_1`.
* Non-vacuity: `proposition_8_1_instance` (log utility, `f(k) = 2√k`: the steady state is an
  equilibrium in the sense of Definition 8.2 and optimal) and `definition_8_1_instance`.
-/

namespace Acemoglu.NeoclassicalGrowth

open MeasureTheory Filter Topology Set

section Welfare

/-- Acemoglu, (8.5)–(8.6), MS p. 311: with constant returns `F(λK, λL) = λF(K, L)` and
`f(k) = F(k, 1)` concave and differentiable at `k = K/L`, the competitive factor prices are
`R = F_K(K, L) = f'(k)` (8.5) and `w = F_L(K, L) = f(k) − kf'(k)` (8.6); at these prices the
firm earns zero profit and no input choice earns more (from AKMM). -/
theorem equation_8_5_8_6 {F : ℝ → ℝ → ℝ}
    (hcrs : ∀ l > 0, ∀ K N, F (l * K) (l * N) = l * F K N)
    (hconc : ConcaveOn ℝ (Ici 0) fun k => F k 1) {K L f'k : ℝ} (hK : 0 ≤ K) (hL : 0 < L)
    (hf : HasDerivAt (fun k => F k 1) f'k (K / L)) :
    HasDerivAt (fun x => F x L) f'k K ∧
      HasDerivAt (fun y => F K y) (F (K / L) 1 - K / L * f'k) L ∧
      F K L - f'k * K - (F (K / L) 1 - K / L * f'k) * L = 0 ∧
      ∀ K' L', 0 ≤ K' → 0 < L' → F K' L' - f'k * K' - (F (K / L) 1 - K / L * f'k) * L' ≤ 0 :=
  ⟨(AKMM.ContinuousTime.market_firm_marginal_products hcrs hL hf).2.1,
    (AKMM.ContinuousTime.market_firm_marginal_products hcrs hL hf).2.2,
    AKMM.ContinuousTime.market_firm_optimal hcrs hconc hK hL hf⟩

/-- Acemoglu, MS pp. 310–313: the aggregate household problem's objective, truncated at `T`:
`∫_0^T e^{−ρt} L(t) u(C(t)/L(t)) dt` with `L(t) = e^{nt}` (8.2). -/
noncomputable def household_aggregate_objective (ρ n : ℝ) (u C : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (Real.exp (n * t) * u (C t / Real.exp (n * t)))

/-- Acemoglu, MS p. 311: an aggregate household plan `(A, C)` from `A(0) = A₀`: the flow budget
`Ȧ = rA + wL − C` with `L = e^{nt}` and the no-Ponzi-game condition
`lim A(t) exp(−∫_0^t r) ≥ 0`, with positive continuous total consumption. -/
structure HouseholdAggregateFeasible (n : ℝ) (r w : ℝ → ℝ) (A0 : ℝ) (A C : ℝ → ℝ) : Prop where
  init : A 0 = A0
  cpos : ∀ t, 0 ≤ t → 0 < C t
  ccont : ContinuousOn C (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt A (r t * A t + w t * Real.exp (n * t) - C t) t
  npg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ Real.exp (-∫ s in (0 : ℝ)..T, r s) * A T

/-- Acemoglu, Definition 8.1, MS p. 313: the aggregate household's plan is optimal
(catching-up) among aggregate plans. -/
def HouseholdAggregateOptimal (ρ n : ℝ) (u r w : ℝ → ℝ) (A0 : ℝ) (A C : ℝ → ℝ) : Prop :=
  HouseholdAggregateFeasible n r w A0 A C ∧ ∀ A' C', HouseholdAggregateFeasible n r w A0 A' C' →
    ∀ ε > 0, ∀ᶠ T in atTop,
      household_aggregate_objective ρ n u C' T ≤ household_aggregate_objective ρ n u C T + ε

/-- Acemoglu, (8.3), MS p. 310: with `C = Lc`, `e^{−ρt}L(t)u(C/L) = e^{−(ρ−n)t}u(c)`, so the
aggregate objective is (8.3). -/
theorem household_aggregate_objective_eq (ρ n : ℝ) (u c : ℝ → ℝ) (T : ℝ) :
    household_aggregate_objective ρ n u (fun t => Real.exp (n * t) * c t) T =
      household_objective ρ n u c T := by
  unfold household_aggregate_objective household_objective
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only
  rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne', ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The aggregate discount factor times aggregate assets is the per-capita discount factor
times per-capita assets: `e^{−∫_0^T r} e^{nT} a(T) = e^{−∫_0^T (r−n)} a(T)`. -/
theorem household_aggregate_discount {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) (a : ℝ → ℝ)
    (T : ℝ) :
    Real.exp (-∫ s in (0 : ℝ)..T, r s) * (Real.exp (n * T) * a T) =
      household_discount n r T * a T := by
  rw [← mul_assoc, ← Real.exp_add, household_discount,
    intervalIntegral.integral_sub (hr.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring_nf

/-- Acemoglu, MS pp. 310–313 (and Exercise 8.1(2)): the aggregate plan `(La, Lc)` is feasible if
and only if the per-capita plan `(a, c)` is: (8.7) is the aggregate budget per capita and the
two no-Ponzi-game conditions coincide. -/
theorem household_aggregate_feasible_iff {n a0 : ℝ} {r w a c : ℝ → ℝ} (hr : Continuous r) :
    HouseholdAggregateFeasible n r w a0 (fun t => Real.exp (n * t) * a t)
        (fun t => Real.exp (n * t) * c t) ↔ HouseholdFeasible n r w a0 a c := by
  have hcont : ContinuousOn (fun t => Real.exp (n * t) * c t) (Ici 0) ↔
      ContinuousOn c (Ici 0) := by
    constructor
    · intro h
      have := (by fun_prop : Continuous fun t : ℝ => Real.exp (-(n * t))).continuousOn.mul h
      refine this.congr fun t _ => ?_
      rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add]
      simp
    · intro h
      exact (by fun_prop : Continuous fun t : ℝ => Real.exp (n * t)).continuousOn.mul h
  constructor
  · rintro ⟨h0, hc, hcc, hb, hnpg⟩
    refine ⟨by simpa using h0, fun t ht => ?_, hcont.1 hcc, fun t ht => ?_, ?_⟩
    · exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hc t ht)
    · refine (equation_8_7 t).1 ?_
      convert hb t ht using 1
      ring
    · intro η hη
      filter_upwards [hnpg η hη] with T hT
      rwa [household_aggregate_discount hr] at hT
  · rintro ⟨h0, hc, hcc, hb, hnpg⟩
    refine ⟨by simpa using h0, fun t ht => mul_pos (Real.exp_pos _) (hc t ht), hcont.2 hcc,
      fun t ht => ?_, ?_⟩
    · convert (equation_8_7 t).2 (hb t ht) using 1
      ring
    · intro η hη
      filter_upwards [hnpg η hη] with T hT
      rwa [household_aggregate_discount hr]

/-- Every function is `L` times its per-capita version. -/
theorem household_aggregate_eta (n : ℝ) (A : ℝ → ℝ) :
    (fun t => Real.exp (n * t) * (Real.exp (-(n * t)) * A t)) = A := by
  funext t
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- Acemoglu, MS pp. 310–313: the aggregate household's optimum is the per-capita optimum:
`(La, Lc)` solves the aggregate problem if and only if `(a, c)` maximises (8.3) subject to (8.7)
and (8.10). -/
theorem household_aggregate_optimal_iff {ρ n a0 : ℝ} {u r w a c : ℝ → ℝ} (hr : Continuous r) :
    HouseholdAggregateOptimal ρ n u r w a0 (fun t => Real.exp (n * t) * a t)
        (fun t => Real.exp (n * t) * c t) ↔ HouseholdOptimal ρ n u r w a0 a c := by
  constructor
  · rintro ⟨hf, hopt⟩
    refine ⟨(household_aggregate_feasible_iff hr).1 hf, fun a' c' hf' ε hε => ?_⟩
    have := hopt _ _ ((household_aggregate_feasible_iff hr).2 hf') ε hε
    simpa only [household_aggregate_objective_eq] using this
  · rintro ⟨hf, hopt⟩
    refine ⟨(household_aggregate_feasible_iff hr).2 hf, fun A' C' hf' ε hε => ?_⟩
    rw [← household_aggregate_eta n A', ← household_aggregate_eta n C'] at hf'
    have := hopt _ _ ((household_aggregate_feasible_iff hr).1 hf') ε hε
    rw [← household_aggregate_eta n C']
    simpa only [household_aggregate_objective_eq] using this

/-- Acemoglu, Definition 8.1, MS p. 313: a competitive equilibrium in aggregates. Paths of total
consumption `C`, capital `K`, wages `w` and rental rates `R` such that factor prices are the
marginal products (`R = F_K(K, L)`, `w = F_L(K, L)`, `L = e^{nt}`), and the representative
household, holding assets `A = K` (bonds are in zero net supply) and earning `r = R − δ` (8.8),
maximises its utility from `K(0) = K₀` subject to its flow budget and the no-Ponzi-game
condition. Capital is positive. -/
structure definition_8_1 (ρ n δ : ℝ) (u : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (K0 : ℝ)
    (C K w R : ℝ → ℝ) : Prop where
  kpos : ∀ t, 0 ≤ t → 0 < K t
  rental : ∀ t, 0 ≤ t → HasDerivAt (fun x => F x (Real.exp (n * t))) (R t) (K t)
  wage : ∀ t, 0 ≤ t → HasDerivAt (fun y => F (K t) y) (w t) (Real.exp (n * t))
  household : HouseholdAggregateOptimal ρ n u (fun t => R t - δ) w K0 K C

/-- Acemoglu, Definition 8.2, MS p. 314: a competitive equilibrium per capita. Paths
`c, k, w, R` with `k > 0`, factor prices (8.5) `R = f'(k)` and (8.6) `w = f(k) − kf'(k)`, and
the household maximising (8.3) subject to (8.7) and (8.10) from `a(0) = k(0) = k₀` at the
interest rate (8.8) `r = R − δ`, with its assets equal to the capital-labor ratio (`a = k`). -/
structure definition_8_2 (ρ n δ : ℝ) (u f f' : ℝ → ℝ) (k0 : ℝ) (c k w R : ℝ → ℝ) : Prop where
  kpos : ∀ t, 0 ≤ t → 0 < k t
  rental : ∀ t, 0 ≤ t → R t = f' (k t)
  wage : ∀ t, 0 ≤ t → w t = f (k t) - k t * f' (k t)
  household : HouseholdOptimal ρ n u (fun t => R t - δ) w k0 k c

/-- Acemoglu, MS pp. 313–314 ("everything can be equivalently defined in terms of per capita
variables"): with constant returns, `f(k) = F(k, 1)` differentiable with derivative `f'(k)` at
`k > 0`, and a continuous rental rate, the aggregate paths `(Lc, Lk, w, R)` form an equilibrium
in the sense of Definition 8.1 if and only if `(c, k, w, R)` does in the sense of
Definition 8.2. -/
theorem definition_8_1_iff_definition_8_2 {ρ n δ k0 : ℝ} {u f' : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hcrs : ∀ l > 0, ∀ K N, F (l * K) (l * N) = l * F K N)
    (hf : ∀ k, 0 < k → HasDerivAt (fun x => F x 1) (f' k) k) {c k w R : ℝ → ℝ}
    (hR : Continuous R) :
    definition_8_1 ρ n δ u F k0 (fun t => Real.exp (n * t) * c t)
        (fun t => Real.exp (n * t) * k t) w R ↔
      definition_8_2 ρ n δ u (fun x => F x 1) f' k0 c k w R := by
  have hr : Continuous fun t => R t - δ := hR.sub continuous_const
  have hratio : ∀ t, Real.exp (n * t) * k t / Real.exp (n * t) = k t := fun t =>
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  have hmp : ∀ t, 0 < k t →
      HasDerivAt (fun x => F x (Real.exp (n * t))) (f' (k t)) (Real.exp (n * t) * k t) ∧
        HasDerivAt (fun y => F (Real.exp (n * t) * k t) y)
          (F (k t) 1 - k t * f' (k t)) (Real.exp (n * t)) := by
    intro t hk
    have h := AKMM.ContinuousTime.market_firm_marginal_products (K := Real.exp (n * t) * k t)
      hcrs (Real.exp_pos (n * t)) (by rw [hratio t]; exact hf (k t) hk)
    rw [hratio t] at h
    exact h.2
  have hkpos : ∀ t, 0 < Real.exp (n * t) * k t ↔ 0 < k t := fun t =>
    mul_pos_iff_of_pos_left (Real.exp_pos _)
  constructor
  · rintro ⟨hk, hRt, hwt, hh⟩
    have hk' : ∀ t, 0 ≤ t → 0 < k t := fun t ht => (hkpos t).1 (hk t ht)
    exact ⟨hk', fun t ht => (hRt t ht).unique (hmp t (hk' t ht)).1,
      fun t ht => (hwt t ht).unique (hmp t (hk' t ht)).2,
      (household_aggregate_optimal_iff hr).1 hh⟩
  · rintro ⟨hk, hRt, hwt, hh⟩
    refine ⟨fun t ht => (hkpos t).2 (hk t ht), fun t ht => ?_, fun t ht => ?_,
      (household_aggregate_optimal_iff hr).2 hh⟩
    · rw [hRt t ht]
      exact (hmp t (hk t ht)).1
    · rw [hwt t ht]
      exact (hmp t (hk t ht)).2

/-- Acemoglu, §8.3, MS p. 317: a feasible path of the optimal growth problem from `k(0) = k₀`:
`k̇ = f(k) − (n + δ)k − c`, `k ≥ 0`, positive continuous consumption. Investment may be
negative (no irreversibility constraint). -/
structure PlannerFeasible (n δ : ℝ) (f : ℝ → ℝ) (k0 : ℝ) (k c : ℝ → ℝ) : Prop where
  init : k 0 = k0
  knonneg : ∀ t, 0 ≤ t → 0 ≤ k t
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  resource : ∀ t, 0 ≤ t → HasDerivAt k (f (k t) - (n + δ) * k t - c t) t

/-- Acemoglu, §8.3, MS p. 317: the path solves the optimal growth problem (maximises (8.3)
over feasible paths, in the catching-up sense). -/
def PlannerOptimal (ρ n δ : ℝ) (u f : ℝ → ℝ) (k0 : ℝ) (k c : ℝ → ℝ) : Prop :=
  PlannerFeasible n δ f k0 k c ∧ ∀ k' c', PlannerFeasible n δ f k0 k' c' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- Acemoglu, §8.3, MS p. 318: the planner's current-value Hamiltonian
`Ĥ = u(c) + μ(f(k) − (n + δ)k − c)` is Chapter 7's `optimalGrowthHamiltonian` with depreciation
`n + δ`; `Ĥ_c = u'(c) − μ`, `Ĥ_k = μ(f'(k) − δ − n)`, and `Ĥ` is jointly concave for `μ ≥ 0`. -/
theorem section_8_3_planner_hamiltonian {u f : ℝ → ℝ} {n δ k c μ u'c f'k : ℝ}
    (hu : HasDerivAt u u'c c) (hf : HasDerivAt f f'k k) :
    HasDerivAt (fun c => OptimalControl.optimalGrowthHamiltonian u f (n + δ) k c μ)
        (u'c - μ) c ∧
      HasDerivAt (fun k => OptimalControl.optimalGrowthHamiltonian u f (n + δ) k c μ)
        (μ * (f'k - δ - n)) k := by
  refine ⟨OptimalControl.equation_7_60_hasDerivAt_c hu, ?_⟩
  refine (OptimalControl.equation_7_60_hasDerivAt_k hf).congr_deriv ?_
  ring

/-- Acemoglu, §8.3, MS p. 318: for `μ ≥ 0`, concave `u` and concave `f`, the planner's
Hamiltonian is jointly concave in `(k, c)` (Chapter 7's `section_7_7_concave`). -/
theorem section_8_3_planner_concave {u f : ℝ → ℝ} {n δ μ : ℝ} (hμ : 0 ≤ μ)
    (hu : ConcaveOn ℝ (Ioi 0) u) (hf : ConcaveOn ℝ (Ici 0) f) :
    ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0)
      (fun p : ℝ × ℝ => OptimalControl.optimalGrowthHamiltonian u f (n + δ) p.1 p.2 μ) :=
  OptimalControl.section_7_7_concave hμ hu hf

/-- Acemoglu, §8.3, MS p. 318: the planner's conditions `u'(c) = μ` and
`−μ̇ + (ρ − n)μ = μ(f'(k) − δ − n)` give `ċ/c = (f'(k) − δ − ρ)/ε_u(c)`, identical to (8.20). -/
theorem section_8_3_planner_euler {ρ n δ t cdot μdot u''c fk : ℝ} {c μ u' : ℝ → ℝ}
    (hc : HasDerivAt c cdot t) (hu' : HasDerivAt u' u''c (c t))
    (hμ : μ =ᶠ[𝓝 t] fun s => u' (c s)) (hμd : HasDerivAt μ μdot t)
    (hcost : -μdot + (ρ - n) * μ t = μ t * (fk - δ - n)) (hpos : 0 < u' (c t))
    (hc0 : 0 < c t) (hu'' : u''c < 0) :
    cdot / c t = (fk - δ - ρ) / household_elasticity (u' (c t)) u''c (c t) :=
  equation_8_20 (n := n) hc hu' hμ hμd (by linarith) hpos hc0 hu''

/-- Acemoglu, §8.3, MS p. 318: the planner's transversality condition
`lim e^{−(ρ−n)t}μ(t)k(t) = 0` is `lim k(t) exp(−∫_0^t (f'(k) − δ − n)) = 0`, identical to
(8.11) at `r = f'(k) − δ`. -/
theorem section_8_3_planner_tvc {ρ n δ : ℝ} {f' k μ : ℝ → ℝ} (hfk : Continuous fun t => f' (k t))
    (hcost : ∀ t, 0 ≤ t → HasDerivAt μ (-(f' (k t) - δ - ρ) * μ t) t) (hμ0 : 0 < μ 0) :
    Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * k t) atTop (𝓝 0) ↔
      Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, (f' (k s) - δ - n)) * k t) atTop (𝓝 0) :=
  household_tvc_iff_strict_npg (r := fun t => f' (k t) - δ) (hfk.sub continuous_const) hcost hμ0

/-- Acemoglu, Proposition 8.1, MS p. 318, the decentralisation half (second welfare theorem):
a path satisfying the planner's conditions (the resource constraint, `μ = u'(c)`,
`μ̇ = −(f'(k) − δ − ρ)μ`, the transversality condition) is a competitive equilibrium in the
sense of Definition 8.2, with prices `R = f'(k)`, `w = f(k) − kf'(k)`, `r = R − δ`. The household
may hold any (also negative) amount of assets subject to (8.10); `u` concave with `u' > 0`,
`f'(k(·))` continuous. -/
theorem proposition_8_1_decentralization {ρ n δ k0 : ℝ} {u u' f f' k c μ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hfk : Continuous fun t => f' (k t))
    (h0 : k 0 = k0) (hk : ∀ t, 0 ≤ t → 0 < k t) (hc : ∀ t, 0 ≤ t → 0 < c t)
    (hcc : ContinuousOn c (Ici 0))
    (hres : ∀ t, 0 ≤ t → HasDerivAt k (f (k t) - (n + δ) * k t - c t) t)
    (hfoc : ∀ t, 0 ≤ t → μ t = u' (c t))
    (hcost : ∀ t, 0 ≤ t → HasDerivAt μ (-(f' (k t) - δ - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * k t) atTop (𝓝 0)) :
    definition_8_2 ρ n δ u f f' k0 c k (fun t => f (k t) - k t * f' (k t)) fun t => f' (k t) :=
  ⟨hk, fun _ _ => rfl, fun _ _ => rfl,
    (household_sufficiency (r := fun t => f' (k t) - δ) (hfk.sub continuous_const) hconc hu
      hu'pos h0 hc hcc (fun t ht => by convert hres t ht using 1; ring) hfoc hcost htvc).2⟩

/-- Higher consumption at every date gives a higher truncated objective (`u` increasing). -/
theorem welfare_objective_mono {ρ n T : ℝ} {u u' c1 c2 : ℝ → ℝ} (hT : 0 ≤ T)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hc1 : ∀ t, 0 ≤ t → 0 < c1 t)
    (hc1c : ContinuousOn c1 (Ici 0)) (hc2c : ContinuousOn c2 (Ici 0))
    (hle : ∀ t, 0 ≤ t → c1 t ≤ c2 t) :
    household_objective ρ n u c1 T ≤ household_objective ρ n u c2 T := by
  have hc2 : ∀ t, 0 ≤ t → 0 < c2 t := fun t ht => lt_of_lt_of_le (hc1 t ht) (hle t ht)
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hsub : uIcc 0 T ⊆ Ici 0 := by
    rw [uIcc_of_le hT]
    exact Icc_subset_Ici_self
  have hint : ∀ c : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < c t) → ContinuousOn c (Ici 0) →
      IntervalIntegrable (fun t => Real.exp (-(ρ - n) * t) * u (c t)) volume 0 T := by
    intro c hc hcc
    refine ContinuousOn.intervalIntegrable ?_
    exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(ρ - n) * t)).continuousOn.mul
      (hucont.comp hcc fun t ht => hc t ht)).mono hsub
  refine intervalIntegral.integral_mono_on hT (hint c1 hc1 hc1c) (hint c2 hc2 hc2c) ?_
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hs := RamseyCassKoopmans.concave_support hconc (mem_Ioi.mpr (hc2 t ht0))
    (mem_Ioi.mpr (hc1 t ht0)) (hu _ (hc2 t ht0))
  have : u (c1 t) ≤ u (c2 t) := by
    nlinarith [hu'pos _ (hc2 t ht0), hle t ht0]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-- Acemoglu, Proposition 8.1, MS p. 318, the Pareto-optimality half (first welfare theorem):
every competitive equilibrium (Definition 8.2: the household holds bonds, assets unrestricted in
sign, no-Ponzi-game condition (8.10)) solves the optimal growth problem against every feasible
path with `k ≥ 0`, disinvestment allowed. Here `u` is concave with `u' > 0`, `f` concave and
continuous on `[0, ∞)` with derivative `f'` on `(0, ∞)`, and the rental rate is continuous. A
planner's path is turned into a household plan by giving the household the concavity slack
`f(k) + f'(k)(k̃ − k) − f(k̃) ≥ 0` as extra consumption. -/
theorem proposition_8_1_pareto {ρ n δ k0 : ℝ} {u u' f f' c k w R : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hf : ConcaveOn ℝ (Ici 0) f)
    (hfc : ContinuousOn f (Ici 0)) (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hR : Continuous R) (he : definition_8_2 ρ n δ u f f' k0 c k w R) :
    PlannerOptimal ρ n δ u f k0 k c := by
  obtain ⟨hk, hRt, hwt, ⟨hh, hopt⟩⟩ := he
  have hfeas : PlannerFeasible n δ f k0 k c := by
    refine ⟨hh.init, fun t ht => (hk t ht).le, hh.cpos, hh.ccont, fun t ht => ?_⟩
    convert hh.budget t ht using 1
    rw [hRt t ht, hwt t ht]
    ring
  refine ⟨hfeas, fun k' c' hp ε hε => ?_⟩
  set s : ℝ → ℝ := fun t => f (k t) + f' (k t) * (k' t - k t) - f (k' t) with hs
  set c'' : ℝ → ℝ := fun t => c' t + s t with hc''
  have hs0 : ∀ t, 0 ≤ t → 0 ≤ s t := by
    intro t ht
    have := RamseyCassKoopmans.concave_support hf (mem_Ici.mpr (hk t ht).le)
      (mem_Ici.mpr (hp.knonneg t ht)) (hfd _ (hk t ht))
    simp only [hs]
    linarith
  have hkc : ∀ t, 0 ≤ t → ContinuousAt k t := fun t ht => (hh.budget t ht).continuousAt
  have hk'c : ContinuousOn k' (Ici 0) := fun t ht =>
    (hp.resource t ht).continuousAt.continuousWithinAt
  have hfkc : ContinuousOn (fun t => f (k t)) (Ici 0) := fun t ht =>
    ((hfd _ (hk t ht)).continuousAt.comp (f := k) (hkc t ht)).continuousWithinAt
  have hf'kc : ContinuousOn (fun t => f' (k t)) (Ici 0) :=
    hR.continuousOn.congr fun t ht => (hRt t ht).symm
  have hfk'c : ContinuousOn (fun t => f (k' t)) (Ici 0) :=
    hfc.comp hk'c fun t ht => mem_Ici.mpr (hp.knonneg t ht)
  have hkcon : ContinuousOn k (Ici 0) := fun t ht => (hkc t ht).continuousWithinAt
  have hc''c : ContinuousOn c'' (Ici 0) :=
    hp.ccont.add ((hfkc.add (hf'kc.mul (hk'c.sub hkcon))).sub hfk'c)
  have hhf : HouseholdFeasible n (fun t => R t - δ) w k0 k' c'' := by
    refine ⟨hp.init, fun t ht => ?_, hc''c, fun t ht => ?_, fun η hη => ?_⟩
    · exact add_pos_of_pos_of_nonneg (hp.cpos t ht) (hs0 t ht)
    · convert hp.resource t ht using 1
      rw [hRt t ht, hwt t ht]
      simp only [hc'', hs]
      ring
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have := mul_nonneg (household_discount_pos n (fun t => R t - δ) T).le (hp.knonneg T hT)
      linarith
  filter_upwards [hopt k' c'' hhf ε hε, eventually_ge_atTop (0 : ℝ)] with T h1 hT
  have h2 := welfare_objective_mono (ρ := ρ) (n := n) hT hconc hu hu'pos hp.cpos hp.ccont hc''c
    (fun t ht => by simp only [hc'']; linarith [hs0 t ht])
  linarith

/-- Acemoglu, Proposition 8.1, MS p. 318: in Acemoglu's economy (households holding bonds with
assets unrestricted in sign, no irreversibility of investment), a path satisfying the planner's
conditions is a competitive equilibrium and an optimal growth path; and every competitive
equilibrium is an optimal growth path. -/
theorem proposition_8_1 {ρ n δ k0 : ℝ} {u u' f f' k c μ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hf : ConcaveOn ℝ (Ici 0) f)
    (hfc : ContinuousOn f (Ici 0)) (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hfk : Continuous fun t => f' (k t))
    (h0 : k 0 = k0) (hk : ∀ t, 0 ≤ t → 0 < k t) (hc : ∀ t, 0 ≤ t → 0 < c t)
    (hcc : ContinuousOn c (Ici 0))
    (hres : ∀ t, 0 ≤ t → HasDerivAt k (f (k t) - (n + δ) * k t - c t) t)
    (hfoc : ∀ t, 0 ≤ t → μ t = u' (c t))
    (hcost : ∀ t, 0 ≤ t → HasDerivAt μ (-(f' (k t) - δ - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * k t) atTop (𝓝 0)) :
    (definition_8_2 ρ n δ u f f' k0 c k (fun t => f (k t) - k t * f' (k t)) (fun t => f' (k t)) ∧
      PlannerOptimal ρ n δ u f k0 k c) ∧
    ∀ c' k' w' R' : ℝ → ℝ, Continuous R' → definition_8_2 ρ n δ u f f' k0 c' k' w' R' →
      PlannerOptimal ρ n δ u f k0 k' c' := by
  have he := proposition_8_1_decentralization hconc hu hu'pos hfk h0 hk hc hcc hres hfoc hcost
    htvc
  exact ⟨⟨he, proposition_8_1_pareto hconc hu hu'pos hf hfc hfd hfk he⟩,
    fun _ _ _ _ hR' he' => proposition_8_1_pareto hconc hu hu'pos hf hfc hfd hR' he'⟩

/-- Acemoglu, Proposition 8.1, MS p. 318, a concrete instance (non-vacuity of Definition 8.2
and of the planner's conditions): log utility, `f(k) = 2√k`, `ρ = δ = 1/2`, `n = 0`. The
modified golden rule `f'(k*) = ρ + δ` gives `k* = 1`, `c* = f(k*) − δk* = 3/2`; the steady state
is a competitive equilibrium (with `R = 1`, `w = 1`) and an optimal growth path. -/
theorem proposition_8_1_instance :
    definition_8_2 (1 / 2) 0 (1 / 2) Real.log (fun x => 2 * √x) (fun x => 1 / √x) 1
        (fun _ => 3 / 2) (fun _ => 1) (fun _ => 2 * √1 - 1 * (1 / √1)) (fun _ => 1 / √1) ∧
      PlannerOptimal (1 / 2) 0 (1 / 2) Real.log (fun x => 2 * √x) 1
        (fun _ => 1) fun _ => 3 / 2 := by
  have h := (proposition_8_1 (ρ := 1 / 2) (n := 0) (δ := 1 / 2) (u' := fun y => y⁻¹)
    (μ := fun _ => 2 / 3)
    (f := fun x => 2 * √x) (f' := fun x => 1 / √x) (k := fun _ => 1) (c := fun _ => 3 / 2)
    strictConcaveOn_log_Ioi.concaveOn (fun y hy => Real.hasDerivAt_log hy.ne')
    (fun y hy => inv_pos.mpr hy)
    ((Real.strictConcaveOn_sqrt.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 2)).congr fun x _ => rfl)
    (by fun_prop) (fun x hx => ?_) continuous_const rfl (fun _ _ => one_pos)
    (fun _ _ => by norm_num) continuousOn_const (fun t _ => ?_) (fun _ _ => by norm_num)
    (fun t _ => ?_) ?_).1
  · exact h
  · refine ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv ?_
    have : 0 < √x := Real.sqrt_pos.mpr hx
    field_simp
  · convert hasDerivAt_const t (1 : ℝ) using 1
    simp only [Real.sqrt_one]
    norm_num
  · convert hasDerivAt_const t (2 / 3 : ℝ) using 1
    simp only [Real.sqrt_one]
    norm_num
  · have := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto (by norm_num : (0 : ℝ) < 1 / 2 - 0))
    simpa using this.mul_const (2 / 3 : ℝ)

/-- Acemoglu, Definition 8.1, MS p. 313, a concrete instance (non-vacuity): with
`F(K, L) = 2√(KL)` (so `f(k) = 2√k`), the steady state of `proposition_8_1_instance` in
aggregates, `C = (3/2)L`, `K = L`, `L = e^{0·t}`, is a competitive equilibrium. -/
theorem definition_8_1_instance :
    definition_8_1 (1 / 2) 0 (1 / 2) Real.log (fun K L => 2 * √(K * L)) 1
      (fun t => Real.exp (0 * t) * (3 / 2)) (fun t => Real.exp (0 * t) * 1)
      (fun _ => 2 * √1 - 1 * (1 / √1)) (fun _ => 1 / √1) := by
  have hcrs : ∀ l > 0, ∀ K N : ℝ, 2 * √(l * K * (l * N)) = l * (2 * √(K * N)) := by
    intro l hl K N
    rw [show l * K * (l * N) = l ^ 2 * (K * N) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hl.le]
    ring
  have hf : ∀ k : ℝ, 0 < k → HasDerivAt (fun x => 2 * √(x * 1)) (1 / √k) k := by
    intro k hk
    have h := (Real.hasDerivAt_sqrt hk.ne').const_mul 2
    have hs : 0 < √k := Real.sqrt_pos.mpr hk
    simp only [mul_one]
    refine h.congr_deriv ?_
    field_simp
  refine (definition_8_1_iff_definition_8_2 (F := fun K L => 2 * √(K * L))
    (f' := fun x => 1 / √x) (fun l hl K N => hcrs l hl K N) hf continuous_const).2 ?_
  have h := proposition_8_1_instance.1
  simp only [mul_one] at h ⊢
  exact h

end Welfare

end Acemoglu.NeoclassicalGrowth
