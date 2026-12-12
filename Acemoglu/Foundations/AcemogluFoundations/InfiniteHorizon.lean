/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Infinite planning horizon (Acemoglu §5.3, Exercises 5.7 and 5.8(1))

Random death in discrete time.
* `infHor_survival_sum`: the finite summation-by-parts identity behind (5.9).
* `equation_5_9`: with a constant death probability `ν ∈ (0, 1]`, pure discount factor
  `β̂ ∈ [0, 1)`, `u(0) = 0` as the utility of death, and bounded felicity, expected lifetime
  utility `∑_s ν(1-ν)^s ∑_{t ≤ s} β̂ᵗ u(c(t))` (death after period `s` with probability
  `ν(1-ν)^s`) equals `∑_t (β̂(1-ν))ᵗ u(c(t))`: the effective discount factor is `β̂(1-ν)`.
* `equation_5_9_printed_false`: the first line of (5.9) as printed (consumption `c(t-1)` dated
  one period late) is not equal to the second line.

Random death in continuous time.
* `exercise_5_7`: with a Poisson death rate `ν > 0` (death time with density `ν e^{-νs}`) and
  discount rate `ρ ≥ 0`, expected utility `E ∫₀^τ e^{-ρt} u(c(t)) dt` equals
  `∫₀^∞ e^{-(ρ+ν)t} u(c(t)) dt`: the effective discount **rate** is `ρ + ν`.

Dynastic altruism.
* `section_5_3_dynastic_bellman`: if a bounded `V` solves the dynasty's Bellman equation
  `V(y) = max_{c + b ≤ y} {u(c) + βV(b + w)}` (with a maximising policy), then `V(y₀)` is the
  maximal value of `∑_t βᵗ u(c(t))` over feasible dynastic plans, attained by the policy plan.
  `section_5_3_dynastic_bellman_unique`: hence there is at most one bounded solution.
  `section_5_3_dynastic_bellman_instance`: `u(c) = min(c, 1)`, `w ≥ 1`,
  `V(y) = min(y, 1) + β/(1-β)` is a solution (non-vacuity).
* `exercise_5_8_1`: generation-specific felicities `u_t`: recursive (purely altruistic)
  utilities `U_t = u_t(c_t) + βU_{t+1}` that are bounded equal `∑_s βˢ u_{t+s}(c_{t+s})`, an
  infinite-horizon objective.
-/

namespace Acemoglu.Foundations

open Filter Topology MeasureTheory Set Finset

section InfiniteHorizon

/-! ### Random death in discrete time: (5.9) -/

/-- Acemoglu, §5.3, MS p. 189: realised lifetime utility `∑_{t ≤ s} β̂ᵗ u(c(t))` of an individual
alive in periods `0, …, s` and dead afterwards (death has utility `u(0) = 0`). -/
noncomputable def infHor_lifetimeUtility (βh : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ range (s + 1), βh ^ t * u (c t)

/-- Summation by parts behind (5.9): with survival probability `q` per period,
`∑_{s ≤ N} (1-q) qˢ ∑_{t ≤ s} a_t = ∑_{t ≤ N} qᵗ a_t - q^{N+1} ∑_{t ≤ N} a_t`. -/
theorem infHor_survival_sum (q : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ range (N + 1), (1 - q) * q ^ s * ∑ t ∈ range (s + 1), a t =
      ∑ t ∈ range (N + 1), q ^ t * a t - q ^ (N + 1) * ∑ t ∈ range (N + 1), a t := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun t => q ^ t * a t) (N + 1),
      sum_range_succ a (N + 1)]
    ring

theorem infHor_partial_bound {βh : ℝ} (hβ0 : 0 ≤ βh) (hβ1 : βh < 1) {f : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (n : ℕ) :
    |∑ t ∈ range n, βh ^ t * f t| ≤ M / (1 - βh) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hgeo : ∑ t ∈ range n, βh ^ t ≤ (1 - βh)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hβ0 hβ1]
    exact (summable_geometric_of_lt_one hβ0 hβ1).sum_le_tsum _ fun t _ => pow_nonneg hβ0 t
  calc |∑ t ∈ range n, βh ^ t * f t| ≤ ∑ t ∈ range n, |βh ^ t * f t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ range n, M * βh ^ t := by
        refine sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hβ0 t)
    _ = M * ∑ t ∈ range n, βh ^ t := (mul_sum _ _ _).symm
    _ ≤ M * (1 - βh)⁻¹ := mul_le_mul_of_nonneg_left hgeo hM0
    _ = M / (1 - βh) := (div_eq_mul_inv _ _).symm

theorem infHor_geom_summable {βh : ℝ} (hβ0 : 0 ≤ βh) (hβ1 : βh < 1) {f : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) : Summable fun t => βh ^ t * f t := by
  refine Summable.of_norm_bounded (g := fun t => M * βh ^ t)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hβ0 t)

/-- Acemoglu, equation (5.9), MS p. 189 (corrected): with death probability `ν ∈ (0, 1]` per
period, pure discount factor `β̂ ∈ [0, 1)`, utility of death `u(0) = 0` and bounded felicity,
the expected utility `∑_s ν(1-ν)^s ∑_{t ≤ s} β̂ᵗ u(c(t))` is `∑_t (β̂(1-ν))ᵗ u(c(t))`. -/
theorem equation_5_9 {βh ν : ℝ} (hβ0 : 0 ≤ βh) (hβ1 : βh < 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {u : ℝ → ℝ} {c : ℕ → ℝ} {M : ℝ} (hM : ∀ t, |u (c t)| ≤ M) :
    HasSum (fun s => ν * (1 - ν) ^ s * infHor_lifetimeUtility βh u c s)
      (∑' t, (βh * (1 - ν)) ^ t * u (c t)) := by
  set q := 1 - ν with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B := M / (1 - βh) with hB
  have hS : ∀ s, |infHor_lifetimeUtility βh u c s| ≤ B := fun s =>
    infHor_partial_bound hβ0 hβ1 hM (s + 1)
  have hsum : Summable fun s => ν * q ^ s * infHor_lifetimeUtility βh u c s := by
    refine Summable.of_norm_bounded (g := fun s => ν * B * q ^ s)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hν0, abs_of_nonneg (pow_nonneg hq0 s)]
    calc ν * q ^ s * |infHor_lifetimeUtility βh u c s| ≤ ν * q ^ s * B :=
          mul_le_mul_of_nonneg_left (hS s) (mul_nonneg hν0.le (pow_nonneg hq0 s))
      _ = ν * B * q ^ s := by ring
  have hβq0 : 0 ≤ βh * q := mul_nonneg hβ0 hq0
  have hβq1 : βh * q < 1 := by nlinarith
  have hA := (infHor_geom_summable hβq0 hβq1 hM).hasSum.tendsto_sum_nat
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  have hrew : ∀ N, ∑ s ∈ range (N + 1), ν * q ^ s * infHor_lifetimeUtility βh u c s =
      ∑ t ∈ range (N + 1), (βh * q) ^ t * u (c t) -
        q ^ (N + 1) * infHor_lifetimeUtility βh u c N := by
    intro N
    have h := infHor_survival_sum q (fun t => βh ^ t * u (c t)) N
    have hν : ν = 1 - q := by rw [hq]; ring
    simp only [infHor_lifetimeUtility]
    rw [hν]
    convert h using 2
    refine sum_congr rfl fun t _ => ?_
    rw [mul_pow]; ring
  simp_rw [hrew]
  have hzero : Tendsto (fun N => q ^ (N + 1) * infHor_lifetimeUtility βh u c N) atTop (𝓝 0) := by
    have hg : Tendsto (fun N : ℕ => B * q ^ (N + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul B
    refine squeeze_zero_norm (fun N => ?_) hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS N) (pow_nonneg hq0 _)
  simpa using ((tendsto_add_atTop_iff_nat 1).2 hA).sub hzero

/-- Acemoglu, (5.9), MS p. 189, the first line **as printed**: `u(c(0)) + β̂(1-ν)u(c(0)) +
β̂νu(0) + β̂²(1-ν)²u(c(1)) + β̂²(1-ν)νu(0) + ⋯`, i.e. the consumption paired with
`(β̂(1-ν))^{t+1}` is `c(t)` instead of `c(t+1)`. -/
noncomputable def equation_5_9_printed (βh ν : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  u (c 0) + ∑' t, ((βh * (1 - ν)) ^ (t + 1) * u (c t) + βh ^ (t + 1) * (1 - ν) ^ t * ν * u 0)

/-- Acemoglu, (5.9), MS p. 189: the printed first line does not equal `∑ (β̂(1-ν))ᵗ u(c(t))`,
even with `u(0) = 0`: with `β̂ = ν = 1/2`, `u = id`, `c = (1, 0, 0, …)` it is `5/4`, not `1`. -/
theorem equation_5_9_printed_false :
    ¬ ∀ (βh ν : ℝ), 0 < βh → βh < 1 → 0 < ν → ν < 1 → ∀ (u : ℝ → ℝ) (c : ℕ → ℝ), u 0 = 0 →
      equation_5_9_printed βh ν u c = ∑' t, (βh * (1 - ν)) ^ t * u (c t) := by
  intro h
  have hc := h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) id
    (Pi.single 0 1) rfl
  simp only [equation_5_9_printed, id] at hc
  rw [tsum_eq_single 0 (fun t ht => by simp [ht]),
    tsum_eq_single 0 (fun t ht => by simp [ht])] at hc
  norm_num at hc

/-! ### Random death in continuous time: Exercise 5.7 -/

/-- Acemoglu, Exercise 5.7, MS p. 213: with a constant (Poisson) death rate `ν > 0`, so that the
death time has density `ν e^{-νs}`, and a discount rate `ρ ≥ 0`, expected utility
`∫₀^∞ ν e^{-νs} (∫₀^s e^{-ρt} u(c(t)) dt) ds` equals `∫₀^∞ e^{-(ρ+ν)t} u(c(t)) dt`: the
individual behaves as an infinitely lived one with discount **rate** `ρ + ν` (the book says
"discount factor"). Here `f = u ∘ c` is continuous and bounded. -/
theorem exercise_5_7 {ρ ν : ℝ} (hρ : 0 ≤ ρ) (hν : 0 < ν) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    ∫ s in Ioi 0, ν * Real.exp (-ν * s) * ∫ t in Ioc 0 s, Real.exp (-ρ * t) * f t =
      ∫ t in Ioi 0, Real.exp (-(ρ + ν) * t) * f t := by
  set g : ℝ → ℝ := fun t => Real.exp (-ρ * t) * f t with hg
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hgb : ∀ t, 0 < t → |g t| ≤ M := by
    intro t ht
    rw [hg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-ρ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-ρ * t) * |f t| ≤ 1 * |f t| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM t
  set H : ℝ → ℝ → ℝ := fun s t => if 0 < t ∧ t < s then ν * Real.exp (-ν * s) * g t else 0
    with hH
  -- step 1: the inner integral
  have h1 : ∀ s, ∫ t in Ioi 0, H s t = ν * Real.exp (-ν * s) * ∫ t in Ioc 0 s, g t := by
    intro s
    have : (fun t => H s t) = (Ioo 0 s).indicator (fun t => ν * Real.exp (-ν * s) * g t) := by
      funext t
      simp only [hH, Set.indicator_apply, Set.mem_Ioo]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ioi_self, integral_const_mul,
      integral_Ioc_eq_integral_Ioo]
  -- step 3: the swapped inner integral
  have h3 : ∀ t ∈ Ioi (0 : ℝ), ∫ s in Ioi 0, H s t = Real.exp (-(ρ + ν) * t) * f t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have : (fun s => H s t) = (Ioi t).indicator (fun s => ν * Real.exp (-ν * s) * g t) := by
      funext s
      simp only [hH, Set.indicator_apply, Set.mem_Ioi, ht', true_and]
    rw [this, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi ht'.le), integral_mul_const, integral_const_mul]
    have hint := integral_exp_mul_Ioi (a := -ν) (by linarith) t
    rw [hint, hg]
    have hexp : Real.exp (-(ρ + ν) * t) = Real.exp (-ν * t) * Real.exp (-ρ * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    field_simp
  -- integrability on the product
  have hmeas : Measurable (Function.uncurry H) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul (hgc.comp continuous_snd) |>.measurable
  have hbound : Integrable
      (fun p : ℝ × ℝ => (ν * M * Real.exp (-(ν / 2) * p.1)) * Real.exp (-(ν / 2) * p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Integrable.mul_prod (f := fun s => ν * M * Real.exp (-(ν / 2) * s))
      (g := fun t => Real.exp (-(ν / 2) * t)) ?_ ?_
    · exact (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
    · exact exp_neg_integrableOn_Ioi 0 (by linarith)
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine hbound.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hH]
    split_ifs with hp
    · obtain ⟨ht, hts⟩ := hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hν, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-ν * p.1) ≤ Real.exp (-(ν / 2) * p.1) * Real.exp (-(ν / 2) * p.2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hgt := hgb p.2 ht
      have he0 := Real.exp_pos (-ν * p.1)
      calc ν * Real.exp (-ν * p.1) * |g p.2| ≤ ν * Real.exp (-ν * p.1) * M :=
            mul_le_mul_of_nonneg_left hgt (by positivity)
        _ ≤ ν * (Real.exp (-(ν / 2) * p.1) * Real.exp (-(ν / 2) * p.2)) * M := by
            gcongr
        _ = ν * M * Real.exp (-(ν / 2) * p.1) * Real.exp (-(ν / 2) * p.2) := by ring
    · simp only [norm_zero]; positivity
  calc ∫ s in Ioi 0, ν * Real.exp (-ν * s) * ∫ t in Ioc 0 s, Real.exp (-ρ * t) * f t
      = ∫ s in Ioi 0, ∫ t in Ioi 0, H s t := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [h1 s, hg]
    _ = ∫ t in Ioi 0, ∫ s in Ioi 0, H s t := integral_integral_swap hint
    _ = ∫ t in Ioi 0, Real.exp (-(ρ + ν) * t) * f t := setIntegral_congr_fun measurableSet_Ioi h3

/-! ### Dynastic altruism -/

/-- Income of the generation living at date `t` when bequests are `b` and each generation also
earns `w`: `y(0) = y₀`, `y(t+1) = b(t) + w` (Acemoglu, §5.3, MS p. 190). -/
def infHor_income (w y0 : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => b t + w

/-- A feasible dynastic plan: `c(t), b(t) ≥ 0` and `c(t) + b(t) ≤ y(t)` at every date. -/
def infHor_feasiblePlan (w y0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ c t ∧ 0 ≤ b t ∧ c t + b t ≤ infHor_income w y0 b t

/-- Incomes along the plan generated by a policy `g : y ↦ (c, b)`. -/
def infHor_policyIncome (g : ℝ → ℝ × ℝ) (w y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => (g (infHor_policyIncome g w y0 t)).2 + w

theorem infHor_income_nonneg {w y0 : ℝ} (hw : 0 ≤ w) (hy0 : 0 ≤ y0) {c b : ℕ → ℝ}
    (hplan : infHor_feasiblePlan w y0 c b) : ∀ t, 0 ≤ infHor_income w y0 b t
  | 0 => hy0
  | t + 1 => add_nonneg (hplan t).2.1 hw

/-- Acemoglu, §5.3, MS p. 190 (dynastic altruism): suppose `V` is bounded on `[0, ∞)`, `u` is
bounded on `[0, ∞)`, `β ∈ [0, 1)`, `w ≥ 0`, and `V` solves the Bellman equation
`V(y) = max_{c + b ≤ y} {u(c) + βV(b + w)}` with maximising policy `g`. Then for `y₀ ≥ 0`, the
plan generated by `g` is feasible and attains `∑ βᵗ u(c(t)) = V(y₀)`, and every feasible plan
has `∑ βᵗ u(c(t)) ≤ V(y₀)`: the dynasty maximises an infinite-horizon objective. -/
theorem section_5_3_dynastic_bellman {β w M K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hw : 0 ≤ w)
    {u V : ℝ → ℝ} (hu : ∀ c, 0 ≤ c → |u c| ≤ M) (hV : ∀ y, 0 ≤ y → |V y| ≤ K)
    (hBle : ∀ y c b, 0 ≤ c → 0 ≤ b → c + b ≤ y → u c + β * V (b + w) ≤ V y)
    {g : ℝ → ℝ × ℝ}
    (hg : ∀ y, 0 ≤ y → 0 ≤ (g y).1 ∧ 0 ≤ (g y).2 ∧ (g y).1 + (g y).2 ≤ y ∧
      V y = u (g y).1 + β * V ((g y).2 + w))
    {y0 : ℝ} (hy0 : 0 ≤ y0) :
    (infHor_feasiblePlan w y0 (fun t => (g (infHor_policyIncome g w y0 t)).1)
        (fun t => (g (infHor_policyIncome g w y0 t)).2) ∧
      ∑' t, β ^ t * u (g (infHor_policyIncome g w y0 t)).1 = V y0) ∧
    ∀ c b, infHor_feasiblePlan w y0 c b → ∑' t, β ^ t * u (c t) ≤ V y0 := by
  have hdisc : ∀ {x : ℕ → ℝ}, (∀ t, 0 ≤ x t) →
      Tendsto (fun T => β ^ T * V (x T)) atTop (𝓝 0) := by
    intro x hx
    have hK : Tendsto (fun T : ℕ => K * β ^ T) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul K
    refine squeeze_zero_norm (fun T => ?_) hK
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 T), mul_comm]
    exact mul_le_mul_of_nonneg_right (hV _ (hx T)) (pow_nonneg hβ0 T)
  set y := infHor_policyIncome g w y0 with hy
  have hynn : ∀ t, 0 ≤ y t := by
    intro t
    induction t with
    | zero => exact hy0
    | succ t ih => exact add_nonneg (hg _ ih).2.1 hw
  refine ⟨⟨fun t => ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hg (y t) (hynn t)
    refine ⟨h1, h2, ?_⟩
    cases t with
    | zero => exact h3
    | succ t => exact h3
  · have hiter : ∀ T, ∑ t ∈ range T, β ^ t * u (g (y t)).1 + β ^ T * V (y T) = V y0 := by
      intro T
      induction T with
      | zero => simp [hy, infHor_policyIncome]
      | succ T ih =>
        rw [sum_range_succ, ← ih, (hg (y T) (hynn T)).2.2.2]
        have : y (T + 1) = (g (y T)).2 + w := rfl
        rw [this]; ring
    have hsum := infHor_geom_summable hβ0 hβ1
      (fun t => hu _ (hg (y t) (hynn t)).1)
    have hlim := hsum.hasSum.tendsto_sum_nat.add (hdisc hynn)
    rw [add_zero] at hlim
    exact tendsto_nhds_unique hlim (by simp_rw [hiter]; exact tendsto_const_nhds)
  · intro c b hplan
    have hinc := infHor_income_nonneg hw hy0 hplan
    have hiter : ∀ T, ∑ t ∈ range T, β ^ t * u (c t) +
        β ^ T * V (infHor_income w y0 b T) ≤ V y0 := by
      intro T
      induction T with
      | zero => simp [infHor_income]
      | succ T ih =>
        refine le_trans ?_ ih
        rw [sum_range_succ]
        have hb := hBle (infHor_income w y0 b T) (c T) (b T) (hplan T).1 (hplan T).2.1
          (hplan T).2.2
        have hpow := pow_nonneg hβ0 T
        have : infHor_income w y0 b (T + 1) = b T + w := rfl
        rw [this, pow_succ]
        nlinarith
    have hsum := infHor_geom_summable hβ0 hβ1 (fun t => hu _ (hplan t).1)
    have hlim := hsum.hasSum.tendsto_sum_nat.add (hdisc hinc)
    rw [add_zero] at hlim
    exact le_of_tendsto' hlim hiter

/-- Acemoglu, §5.3, MS p. 190: a bounded solution of the dynasty's Bellman equation (with a
maximising policy) is unique on `[0, ∞)`, since it equals the maximal infinite-horizon value. -/
theorem section_5_3_dynastic_bellman_unique {β w M K K' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hw : 0 ≤ w) {u V V' : ℝ → ℝ} (hu : ∀ c, 0 ≤ c → |u c| ≤ M)
    (hV : ∀ y, 0 ≤ y → |V y| ≤ K) (hV' : ∀ y, 0 ≤ y → |V' y| ≤ K')
    (hBle : ∀ y c b, 0 ≤ c → 0 ≤ b → c + b ≤ y → u c + β * V (b + w) ≤ V y)
    (hBle' : ∀ y c b, 0 ≤ c → 0 ≤ b → c + b ≤ y → u c + β * V' (b + w) ≤ V' y)
    {g g' : ℝ → ℝ × ℝ}
    (hg : ∀ y, 0 ≤ y → 0 ≤ (g y).1 ∧ 0 ≤ (g y).2 ∧ (g y).1 + (g y).2 ≤ y ∧
      V y = u (g y).1 + β * V ((g y).2 + w))
    (hg' : ∀ y, 0 ≤ y → 0 ≤ (g' y).1 ∧ 0 ≤ (g' y).2 ∧ (g' y).1 + (g' y).2 ≤ y ∧
      V' y = u (g' y).1 + β * V' ((g' y).2 + w))
    {y0 : ℝ} (hy0 : 0 ≤ y0) : V y0 = V' y0 := by
  obtain ⟨⟨hp, hv⟩, hle⟩ := section_5_3_dynastic_bellman hβ0 hβ1 hw hu hV hBle hg hy0
  obtain ⟨⟨hp', hv'⟩, hle'⟩ := section_5_3_dynastic_bellman hβ0 hβ1 hw hu hV' hBle' hg' hy0
  exact le_antisymm (hv ▸ hle' _ _ hp) (hv' ▸ hle _ _ hp')

/-- Acemoglu, §5.3, MS p. 190, non-vacuity of `section_5_3_dynastic_bellman`: with
`u(c) = min(c, 1)` and `w ≥ 1`, `V(y) = min(y, 1) + β/(1-β)` solves the Bellman equation, with
policy "consume `min(y, 1)`, bequeath the rest". -/
theorem section_5_3_dynastic_bellman_instance {β w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hw : 1 ≤ w) :
    (∀ c : ℝ, 0 ≤ c → |min c 1| ≤ 1) ∧
    (∀ y : ℝ, 0 ≤ y → |min y 1 + β / (1 - β)| ≤ 1 + β / (1 - β)) ∧
    (∀ y c b : ℝ, 0 ≤ c → 0 ≤ b → c + b ≤ y →
      min c 1 + β * (min (b + w) 1 + β / (1 - β)) ≤ min y 1 + β / (1 - β)) ∧
    (∀ y : ℝ, 0 ≤ y → 0 ≤ min y 1 ∧ 0 ≤ y - min y 1 ∧ min y 1 + (y - min y 1) ≤ y ∧
      min y 1 + β / (1 - β) =
        min (min y 1) 1 + β * (min (y - min y 1 + w) 1 + β / (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hkey : β * (1 + β / (1 - β)) = β / (1 - β) := by field_simp; ring
  have hq : 0 ≤ β / (1 - β) := div_nonneg hβ0 h1β.le
  refine ⟨fun c hc => ?_, fun y hy => ?_, fun y c b hc hb hcb => ?_, fun y hy => ?_⟩
  · rw [abs_of_nonneg (le_min hc zero_le_one)]; exact min_le_right _ _
  · rw [abs_of_nonneg (add_nonneg (le_min hy zero_le_one) hq)]
    linarith [min_le_right y 1]
  · rw [min_eq_right (by linarith : (1 : ℝ) ≤ b + w), hkey]
    linarith [min_le_min_right 1 (show c ≤ y by linarith)]
  · refine ⟨le_min hy zero_le_one, by linarith [min_le_left y 1], by linarith, ?_⟩
    rw [min_eq_left (min_le_right y 1),
      min_eq_right (by linarith [min_le_left y 1] : (1 : ℝ) ≤ y - min y 1 + w), hkey]

/-- Acemoglu, Exercise 5.8(1), MS p. 213: if the felicity `u_t` of generation `t` may differ
across generations, purely altruistic recursive utilities `U_t = u_t(c_t) + βU_{t+1}` that are
bounded (with bounded felicities, `β ∈ [0, 1)`) are still infinite-horizon objectives:
`U_t = ∑_s βˢ u_{t+s}(c_{t+s})`. -/
theorem exercise_5_8_1 {β M K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u : ℕ → ℝ → ℝ} {c U : ℕ → ℝ}
    (hrec : ∀ t, U t = u t (c t) + β * U (t + 1)) (hU : ∀ t, |U t| ≤ K)
    (hu : ∀ t, |u t (c t)| ≤ M) (t : ℕ) :
    U t = ∑' s, β ^ s * u (t + s) (c (t + s)) := by
  have hiter : ∀ T, ∑ s ∈ range T, β ^ s * u (t + s) (c (t + s)) + β ^ T * U (t + T) = U t := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, ← ih, hrec (t + T), ← add_assoc t T 1, pow_succ]
      ring
  have hsum := infHor_geom_summable hβ0 hβ1 (fun s => hu (t + s))
  have hdisc : Tendsto (fun T => β ^ T * U (t + T)) atTop (𝓝 0) := by
    have hK : Tendsto (fun T : ℕ => K * β ^ T) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul K
    refine squeeze_zero_norm (fun T => ?_) hK
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 T), mul_comm]
    exact mul_le_mul_of_nonneg_right (hU _) (pow_nonneg hβ0 T)
  have hlim := hsum.hasSum.tendsto_sum_nat.add hdisc
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (by simp_rw [hiter]; exact tendsto_const_nhds) hlim

end InfiniteHorizon

end Acemoglu.Foundations
