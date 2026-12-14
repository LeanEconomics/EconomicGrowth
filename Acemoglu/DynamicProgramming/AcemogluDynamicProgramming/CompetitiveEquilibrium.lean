/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicProgramming.OptimalGrowth

/-!
# Competitive equilibrium growth in discrete time (Acemoglu §6.7)

Households own the capital stock and rent it to competitive firms. With capital `k(t) > 0` the
rental rate is `R(t) = f'(k(t))`, the wage is `w(t) = f(k(t)) − k(t)f'(k(t))`, and a unit of
assets held at `t` returns `ρ(t) = f'(k(t)) + 1 − δ` (the book's `1 + r(t+1)`, (6.39)). The
household budget (6.40) is `a(t+1) = ρ(t)a(t) + w(t) − c(t)`, with `a(t) ≥ 0` and `c(t) ≥ 0` (a
no-borrowing constraint in place of the no-Ponzi condition the text postpones). Household
optimality is taken in the catching-up sense (no feasible plan is eventually ahead by any
`ε > 0`); market clearing is `a = k`.

* `definition_6_3`: competitive equilibrium.
* `equation_6_40_clearing`: with these prices the household budget is the resource constraint.
* `competitiveEquilibrium_isOptimal` (first welfare theorem): a competitive equilibrium path is
  the optimal growth path.
* `optimal_isCompetitiveEquilibrium` (second welfare theorem): the optimal path, with these
  prices, is a competitive equilibrium (household optimality via concavity, the Euler equation
  and the transversality condition).
* `exercise_6_20`: the competitive equilibrium from `k(0)` exists, is unique and equals the
  optimal growth path.
* `equation_6_42`: the equilibrium Euler equation `u'(c(t)) = β[f'(k(t+1)) + 1 − δ]u'(c(t+1))`,
  identical to (6.37); `equation_6_41_steady`: in a steady state `β[f'(k*) + 1 − δ] = 1`.
* `equation_6_39_printed_false`: substituting (6.39) as printed into (6.41) gives
  `u'(c(t)) = β[f'(k(t)) + 1 − δ]u'(c(t+1))`, which fails along every non-stationary equilibrium
  path: the return relevant at `t + 1` is `f'(k(t+1)) + 1 − δ`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology
open RamseyCassKoopmans.DiscreteTime

section CompetitiveEquilibrium

variable {f u : ℝ → ℝ} {β δ : ℝ}

/-- The gross return `ρ(t) = f'(k(t)) + 1 − δ` on assets held at `t` ((6.39)). -/
noncomputable def ceReturn (f : ℝ → ℝ) (δ : ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  deriv f (k t) + (1 - δ)

/-- The competitive wage `w(t) = f(k(t)) − k(t)f'(k(t))`. -/
noncomputable def ceWage (f : ℝ → ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  f (k t) - k t * deriv f (k t)

/-- Household consumption implied by the budget (6.40): `c(t) = ρ(t)a(t) + w(t) − a(t+1)`. -/
def ceConsumption (ρ w a : ℕ → ℝ) (t : ℕ) : ℝ := ρ t * a t + w t - a (t + 1)

/-- A feasible household plan: `a(0) = a₀`, `a(t+1) ≥ 0`, `c(t) ≥ 0`. -/
def ceFeasible (ρ w : ℕ → ℝ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  a 0 = a₀ ∧ ∀ t, 0 ≤ a (t + 1) ∧ 0 ≤ ceConsumption ρ w a t

/-- Household optimality given prices (catching-up sense). -/
def IsHouseholdOptimal (u : ℝ → ℝ) (β : ℝ) (ρ w : ℕ → ℝ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  ceFeasible ρ w a₀ a ∧ ∀ a', ceFeasible ρ w a₀ a' → ∀ ε > 0, ∀ᶠ T in atTop,
    ∑ t ∈ Finset.range T, β ^ t * u (ceConsumption ρ w a' t) ≤
      ∑ t ∈ Finset.range T, β ^ t * u (ceConsumption ρ w a t) + ε

/-- **Acemoglu, Definition 6.3, MS p. 251: competitive equilibrium.** A positive capital path `k`
from `k(0)` such that, at the prices `R(t) = f'(k(t))`, `w(t) = f(k(t)) − k(t)f'(k(t))`, the
representative household's optimal asset plan is `a = k` (market clearing). Consumption is then
`C(t) = ρ(t)k(t) + w(t) − k(t+1)`. -/
def definition_6_3 (f u : ℝ → ℝ) (β δ k₀ : ℝ) (k : ℕ → ℝ) : Prop :=
  (∀ t, 0 < k t) ∧ IsHouseholdOptimal u β (ceReturn f δ k) (ceWage f k) k₀ k

/-- **Acemoglu, (6.39)–(6.40), MS p. 251: market clearing.** With competitive prices and `a = k`
the household budget is the resource constraint (6.34): `ρ(t)k(t) + w(t) = f(k(t)) + (1 − δ)k(t)`.
-/
theorem equation_6_40_clearing (k : ℕ → ℝ) (t : ℕ) :
    ceConsumption (ceReturn f δ k) (ceWage f k) k t = consumption f δ k t := by
  simp only [ceConsumption, ceReturn, ceWage, consumption, resources]
  ring

/-- With competitive prices at `k`, every alternative household plan buys at least the planner's
consumption along it: `ρ(t)a(t) + w(t) ≥ f(a(t)) + (1 − δ)a(t)` (concavity of `f`). -/
theorem ce_resources_le (P : Primitives f u β δ) {k : ℕ → ℝ} (hk : ∀ t, 0 < k t) {a : ℕ → ℝ}
    (t : ℕ) (ha : 0 ≤ a t) :
    resources f δ (a t) ≤ ceReturn f δ k t * a t + ceWage f k t := by
  have h := DPExtensions.EulerTransversality.concave_tangent
    (optimalGrowthModel P).f_concave (mem_Ici.2 (hk t).le) (mem_Ici.2 ha)
    (hasDerivAt_resources P (hk t))
  simp only [optimalGrowthModel] at h
  simp only [ceReturn, ceWage]
  simp only [resources] at h ⊢
  nlinarith

/-- **The first welfare theorem (Acemoglu, MS pp. 250–252).** A competitive equilibrium path is
optimal for the planner, hence it is the optimal growth path. -/
theorem competitiveEquilibrium_isOptimal (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {k : ℕ → ℝ} (hce : definition_6_3 f u β δ k₀ k) :
    IsOptimal f u β δ k₀ k ∧ k = optimalPath P hk₀.le := by
  obtain ⟨hpos, ⟨h0, hfe⟩, hopt⟩ := hce
  have hfeas : Feasible f δ k₀ k := by
    refine ⟨h0, fun t => ⟨(hfe t).1, ?_⟩⟩
    have := (hfe t).2
    rw [equation_6_40_clearing] at this
    simp only [consumption] at this
    linarith
  have hIO : IsOptimal f u β δ k₀ k := by
    refine optimalGrowth_isOptimal_of_catchingUp P hk₀.le hfeas fun x hx ε hε => ?_
    have hx' : Feasible f δ k₀ x := ⟨by rw [hx.1, hfeas.1], fun t => ⟨(hx.2 t).2.1, (hx.2 t).2.2⟩⟩
    have hxh : ceFeasible (ceReturn f δ k) (ceWage f k) k₀ x := by
      refine ⟨hx'.1, fun t => ⟨(hx'.2 t).1, ?_⟩⟩
      have := ce_resources_le P hpos t (hx'.nonneg hk₀.le t)
      have := (hx'.2 t).2
      simp only [ceConsumption]
      linarith
    filter_upwards [hopt x hxh ε hε] with T hT
    simp only [DPExtensions.EulerTransversality.partialValue,
      DPExtensions.EulerTransversality.GrowthModel.F, optimalGrowthModel]
    have hk_eq : ∀ t, ceConsumption (ceReturn f δ k) (ceWage f k) k t =
        resources f δ (k t) - k (t + 1) := fun t => equation_6_40_clearing k t
    simp only [hk_eq] at hT
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) hT
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos P.β_pos t).le
    have h1 := ce_resources_le P hpos t (hx'.nonneg hk₀.le t)
    have h2 := (hx'.2 t).2
    refine P.u_strictMono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 ?_) ?_
    · simp only [ceConsumption]; linarith
    · simp only [ceConsumption]; linarith
  exact ⟨hIO, optimal_unique P hk₀.le hIO.1 hIO.2⟩

/-- The household's finite-horizon bound along the optimal path: for every feasible household
plan `a`, `Σ_{t<T} βᵗ[u(c_a(t)) − u(c(t))] ≤ −βᵀu'(c(T))ρ(T)(a(T) − k(T))`. -/
theorem ce_household_bound (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hk : IsOptimal f u β δ k₀ k) {a : ℕ → ℝ}
    (ha : ceFeasible (ceReturn f δ k) (ceWage f k) k₀ a) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * u (ceConsumption (ceReturn f δ k) (ceWage f k) a t) ≤
      ∑ t ∈ Finset.range T, β ^ t * u (consumption f δ k t) -
        β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * (a T - k T)) := by
  induction T with
  | zero => simp [ha.1, hk.1.1]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hint := hk.interior P hk₀ T
    have htan := DPExtensions.EulerTransversality.concave_tangent P.u_conc.concaveOn
      (mem_Ici.2 hint.2.2.le) (mem_Ici.2 (ha.2 T).2) (P.u_diff _ hint.2.2).hasDerivAt
    have heul := hk.euler P hk₀ T
    have hcT : ceConsumption (ceReturn f δ k) (ceWage f k) a T - consumption f δ k T =
        ceReturn f δ k T * (a T - k T) - (a (T + 1) - k (T + 1)) := by
      rw [← equation_6_40_clearing k T]
      simp only [ceConsumption]
      ring
    rw [hcT] at htan
    have hb := pow_pos P.β_pos T
    have key := mul_le_mul_of_nonneg_left htan hb.le
    have hρ : ceReturn f δ k (T + 1) = deriv f (k (T + 1)) + (1 - δ) := rfl
    rw [hρ, pow_succ]
    have e : β ^ T * (deriv u (consumption f δ k T) * (a (T + 1) - k (T + 1))) =
        β ^ T * β * (deriv u (consumption f δ k (T + 1)) * (deriv f (k (T + 1)) + (1 - δ)) *
          (a (T + 1) - k (T + 1))) := by
      rw [heul]; ring
    have e2 : β ^ T * (u (consumption f δ k T) + deriv u (consumption f δ k T) *
        (ceReturn f δ k T * (a T - k T) - (a (T + 1) - k (T + 1)))) =
        β ^ T * u (consumption f δ k T) +
          β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * (a T - k T)) -
          β ^ T * (deriv u (consumption f δ k T) * (a (T + 1) - k (T + 1))) := by ring
    linarith [key, ih, e, e2]

/-- **The second welfare theorem (Acemoglu, MS pp. 250–252).** The optimal growth path from
`k(0) > 0`, with competitive prices, is a competitive equilibrium. -/
theorem optimal_isCompetitiveEquilibrium (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {k : ℕ → ℝ} (hk : IsOptimal f u β δ k₀ k) : definition_6_3 f u β δ k₀ k := by
  have hpos : ∀ t, 0 < k t := fun t => (hk.interior P hk₀ t).1
  refine ⟨hpos, ⟨hk.1.1, fun t => ⟨(hk.1.2 t).1, ?_⟩⟩, fun a ha ε hε => ?_⟩
  · rw [equation_6_40_clearing]; exact (hk.interior P hk₀ t).2.2.le
  have htvc := optimalGrowth_tvc P hk₀ hk
  filter_upwards [htvc.eventually (gt_mem_nhds hε)] with T hT
  have hb := ce_household_bound P hk₀ hk ha T
  have hsame : ∀ t, ceConsumption (ceReturn f δ k) (ceWage f k) k t = consumption f δ k t :=
    fun t => equation_6_40_clearing k t
  simp only [hsame]
  have haT : 0 ≤ a T := by
    rcases T with _ | T
    · rw [ha.1]; exact hk₀.le
    · exact (ha.2 T).1
  have hint := hk.interior P hk₀ T
  have hup := P.u_prime_pos _ hint.2.2
  have hρ : 0 < ceReturn f δ k T := by
    have := P.f_prime_pos _ (hpos T); simp only [ceReturn]; linarith [P.δ_le_one]
  have hβT := pow_pos P.β_pos T
  have h1 : 0 ≤ β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * a T) := by
    positivity
  have e : β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * (a T - k T)) =
      β ^ T * (deriv u (consumption f δ k T) * ceReturn f δ k T * a T) -
        β ^ T * (deriv u (consumption f δ k T) * (deriv f (k T) + (1 - δ)) * k T) := by
    simp only [ceReturn]; ring
  rw [e] at hb
  linarith

/-- **Acemoglu, Exercise 6.20, MS p. 258.** From `k(0) > 0` the competitive equilibrium exists and
is unique, and its capital path is the optimal growth path (the solution of (6.37), equivalently
(6.42)). -/
theorem exercise_6_20 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    definition_6_3 f u β δ k₀ (optimalPath P hk₀.le) ∧
    ∀ k, definition_6_3 f u β δ k₀ k ↔ k = optimalPath P hk₀.le := by
  have hopt := isOptimal_optimalPath P hk₀.le
  refine ⟨optimal_isCompetitiveEquilibrium P hk₀ hopt, fun k => ⟨fun h =>
    (competitiveEquilibrium_isOptimal P hk₀ h).2, fun h => ?_⟩⟩
  rw [h]
  exact optimal_isCompetitiveEquilibrium P hk₀ hopt

/-- **Acemoglu, (6.41)–(6.42), MS p. 252.** Along a competitive equilibrium the consumption
Euler equation holds with the return on capital held at `t + 1`:
`u'(c(t)) = β[f'(k(t+1)) + 1 − δ]u'(c(t+1))`, identical to (6.37). -/
theorem equation_6_42 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hce : definition_6_3 f u β δ k₀ k) (t : ℕ) :
    deriv u (consumption f δ k t) =
      β * ceReturn f δ k (t + 1) * deriv u (consumption f δ k (t + 1)) :=
  equation_6_37 P hk₀ (competitiveEquilibrium_isOptimal P hk₀ hce).1 t

/-- **Acemoglu, MS p. 251.** If consumption is constant between `t` and `t + 1` (a steady state),
the Euler equation gives `β[f'(k(t+1)) + 1 − δ] = 1`. -/
theorem equation_6_41_steady (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀) {k : ℕ → ℝ}
    (hce : definition_6_3 f u β δ k₀ k) {t : ℕ}
    (hc : consumption f δ k t = consumption f δ k (t + 1)) :
    β * ceReturn f δ k (t + 1) = 1 := by
  have h := equation_6_42 P hk₀ hce t
  have hint := (competitiveEquilibrium_isOptimal P hk₀ hce).1.interior P hk₀ (t + 1)
  have hup := P.u_prime_pos _ hint.2.2
  rw [hc] at h
  have : (β * ceReturn f δ k (t + 1) - 1) * deriv u (consumption f δ k (t + 1)) = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- **Acemoglu, (6.39) with (6.41), MS pp. 251–252, as printed.** Substituting
`1 + r(t+1) = f'(k(t)) + 1 − δ` into `u'(c(t)) = (1 + r(t+1))βu'(c(t+1))` gives
`u'(c(t)) = β[f'(k(t)) + 1 − δ]u'(c(t+1))`, not (6.42). This fails along every competitive
equilibrium starting below (or above) `k*`, already at `t = 0`; the text's claim that the
substitution yields (6.42) is a timing slip (the return on assets carried into `t + 1` is
`f'(k(t+1)) + 1 − δ`). Non-vacuous by `optimalGrowth_sqrt_primitives` and `exercise_6_20`. -/
theorem equation_6_39_printed_false (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hne : k₀ ≠ steady P) {k : ℕ → ℝ} (hce : definition_6_3 f u β δ k₀ k) :
    ¬ ∀ t, deriv u (consumption f δ k t) =
      β * (deriv f (k t) + (1 - δ)) * deriv u (consumption f δ k (t + 1)) := by
  intro hprint
  have hIO := (competitiveEquilibrium_isOptimal P hk₀ hce).1
  have h1 := equation_6_42 P hk₀ hce 0
  have h2 := hprint 0
  have hint := hIO.interior P hk₀ 1
  have hup := P.u_prime_pos _ hint.2.2
  have hβ := P.β_pos
  have hf : deriv f (k 0) = deriv f (k 1) := by
    simp only [ceReturn] at h1
    have : β * (deriv f (k 0) - deriv f (k 1)) * deriv u (consumption f δ k 1) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · linarith
    · linarith
  have hanti := RamseyCassKoopmans.production_deriv_strictAnti f P.f_conc P.f_diff
  have hk01 : k 0 ≠ k 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hIO.dynamics_below P hk₀ h).1 (show 0 < 1 from one_pos)).ne
    · exact ((hIO.dynamics_above P hk₀ h).1 (show 0 < 1 from one_pos)).ne'
  have hp0 : k 0 ∈ Ioi (0 : ℝ) := (hIO.interior P hk₀ 0).1
  have hp1 : k 1 ∈ Ioi (0 : ℝ) := (hIO.interior P hk₀ 1).1
  rcases lt_or_gt_of_ne hk01 with h | h
  · exact (hanti hp0 hp1 h).ne' hf
  · exact (hanti hp1 hp0 h).ne hf

end CompetitiveEquilibrium

end Acemoglu.DynamicProgramming
