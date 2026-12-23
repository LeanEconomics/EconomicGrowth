/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import DiscreteTime.SolowSwanDynamics

/-!
# A simple Malthusian model (Acemoglu §21.2.1, Exercise 21.3)

Acemoglu, *Introduction to Modern Economic Growth*, §21.2.1, MS pp. 859–861, and Exercise 21.3
(MS pp. 916–917). Preferences `c^β [y(n − 1) − η₀ n²/2]` (21.6), output `L^{1−α}` (21.7) with land
normalised to one, `L(t+1) = n(t+1) L(t)` (21.8) and wage `(1 − α)L^{−α}` (21.9).

* Fertility: `n = y/η₀` is the unique maximiser of the bracket, with maximal value
  `y²/(2η₀) − y` (`section_21_2_1_fertility`, `malthus_bracket_max`).
* Consumption: `c = w` is optimal when the maximal bracket is positive, `y > 2η₀`
  (`section_21_2_1_consumption`); the book's unqualified "`c(t) = w(t)`" is false at the steady
  state,
  where `y = η₀` and the bracket is negative, so `c = 0` does strictly better
  (`section_21_2_1_consumption_printed_false`).
* (21.10): the symmetric equilibrium law of motion
  `L(t+1) = (1−α)^{1/(1+α)} η₀^{−1/(1+α)} L(t)^{1/(1+α)}` (`equation_21_10`,
  `equation_21_10_book_form`); it is the discrete Solow map with `f(L) = L^{1/(1+α)}`, full
  depreciation and no growth (`malthus_next_eq_solow`), strictly increasing and strictly concave
  (`section_21_2_1_next_strictMonoOn`, `section_21_2_1_next_strictConcaveOn`).
* (21.11): `L* = ((1−α)/η₀)^{1/α}` is the unique positive steady state (`equation_21_11`); it is
  globally stable, the path is monotone, explicitly `L(t) = L*^{1−a^t} L(0)^{a^t}` with
  `a = 1/(1+α)` (`section_21_2_1_global_stability`, `section_21_2_1_path_closed_form`); wages
  fall while population rises and rise while it falls (`section_21_2_1_wages`).
* `c* = (1−α)L*^{−α} = η₀` (`section_21_2_1_consumption_steady`) and consumption converges to it
  (`section_21_2_1_consumption_tendsto`).
* Exercise 21.3 (stochastic Malthus, with (21.8) in place of the printed `n − 1`, see
  `exercise_21_3_printed_false`): the shock rescales `η₀` (`exercise_21_3_law`); `ln L` is a linear
  AR(1) with coefficient `1/(1+α)` (`exercise_21_3_log_ar1`); the band
  `[L*_{1−ε}, L*_{1+ε}]` of the two deterministic steady states is invariant
  (`exercise_21_3_band_invariant`); every path satisfies
  `|ln L(t) − ln L*| ≤ a^t |ln L(0) − ln L*| + |ln(1−ε)|/α` (`exercise_21_3_log_bound`); and a
  rising population means a falling wage (`exercise_21_3_wage_cycle`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section Malthus

/-- Acemoglu, (21.6)/(21.13), MS pp. 859, 862: the bracket `y(n − 1) − (η/2) n²` multiplying
`c^β` (child income `y`, child-rearing cost coefficient `η`). -/
noncomputable def malthus_bracket (η y n : ℝ) : ℝ := y * (n - 1) - η / 2 * n ^ 2

theorem malthus_bracket_gap {η y : ℝ} (hη : 0 < η) (n : ℝ) :
    malthus_bracket η y (y / η) - malthus_bracket η y n = η / 2 * (n - y / η) ^ 2 := by
  unfold malthus_bracket
  field_simp
  ring

/-- The maximal value of the bracket is `y²/(2η) − y`. -/
theorem malthus_bracket_max {η y : ℝ} (hη : 0 < η) :
    malthus_bracket η y (y / η) = y ^ 2 / (2 * η) - y := by
  unfold malthus_bracket
  field_simp
  ring

/-- Acemoglu, §21.2.1, MS p. 861: the optimal number of offspring is `n = y/η₀`, the unique
maximiser of the bracket (for any `c > 0`), i.e. `n(t+1) = (1 − α)L(t+1)^{−α}/η₀`. -/
theorem section_21_2_1_fertility {η y : ℝ} (hη : 0 < η) (n : ℝ) :
    malthus_bracket η y n ≤ malthus_bracket η y (y / η) ∧
      (malthus_bracket η y n = malthus_bracket η y (y / η) → n = y / η) := by
  have h := malthus_bracket_gap (y := y) hη n
  constructor
  · nlinarith [sq_nonneg (n - y / η)]
  · intro he
    have : η / 2 * (n - y / η) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp this]

/-- Acemoglu, §21.2.1, MS p. 861, with the missing hypothesis: when the child income exceeds
`2η₀` (so that the maximal bracket is positive) the choice `c = w`, `n = y/η₀` is optimal among all
`c ∈ [0, w]` and all `n`. -/
theorem section_21_2_1_consumption {β η y w c n : ℝ} (hβ : 0 < β) (hη : 0 < η) (hy : 2 * η < y)
    (hc : 0 ≤ c) (hcw : c ≤ w) :
    c ^ β * malthus_bracket η y n ≤ w ^ β * malthus_bracket η y (y / η) := by
  have hmax := malthus_bracket_max (y := y) hη
  have hpos : 0 < malthus_bracket η y (y / η) := by
    rw [hmax, sub_pos, lt_div_iff₀ (by linarith)]
    nlinarith
  have h1 := (section_21_2_1_fertility (y := y) hη n).1
  have h2 : c ^ β ≤ w ^ β := Real.rpow_le_rpow hc hcw hβ.le
  have h3 : 0 ≤ c ^ β := Real.rpow_nonneg hc β
  calc c ^ β * malthus_bracket η y n ≤ c ^ β * malthus_bracket η y (y / η) :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ w ^ β * malthus_bracket η y (y / η) := mul_le_mul_of_nonneg_right h2 hpos.le

/-- Acemoglu, §21.2.1, MS p. 861: "this maximization problem immediately gives `c(t) = w(t)`" is
false at the steady state, where child income is `y = c* = η₀`: the bracket is then negative for
every `n`, and `c = 0` gives utility `0`, strictly more than `c = w` with the optimal `n`. -/
theorem section_21_2_1_consumption_printed_false {β η w : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hw : 0 < w) :
    ¬ ∀ c n : ℝ, 0 ≤ c → c ≤ w →
      c ^ β * malthus_bracket η η n ≤ w ^ β * malthus_bracket η η (η / η) := by
  intro h
  have := h 0 0 le_rfl hw.le
  rw [Real.zero_rpow hβ.ne', zero_mul, malthus_bracket_max hη] at this
  have hneg : η ^ 2 / (2 * η) - η < 0 := by
    rw [sub_neg, div_lt_iff₀ (by linarith)]
    nlinarith
  have := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hw β) hneg
  linarith

/-- `x = A x^{−a}` iff `x^{1+a} = A` (for `x > 0`). -/
theorem malthus_rpow_neg_fixed_iff {x A a : ℝ} (hx : 0 < x) :
    x = A * x ^ (-a) ↔ x ^ (1 + a) = A := by
  have h1 : x ^ (1 + a) = x * x ^ a := by rw [Real.rpow_add hx, Real.rpow_one]
  have h2 : x ^ (-a) * x ^ a = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  rw [h1]
  constructor
  · intro h
    calc x * x ^ a = A * (x ^ (-a) * x ^ a) := by rw [← mul_assoc, ← h]
      _ = A := by rw [h2, mul_one]
  · intro h
    calc x = x * (x ^ a * x ^ (-a)) := by rw [mul_comm (x ^ a), h2, mul_one]
      _ = A * x ^ (-a) := by rw [← mul_assoc, h]

/-- `x^{1+a} = A` iff `x = A^{1/(1+a)}` (for `x > 0`, `A ≥ 0`, `1 + a > 0`). -/
theorem malthus_rpow_root_iff {x A a : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (ha : 0 < 1 + a) :
    x ^ (1 + a) = A ↔ x = A ^ (1 / (1 + a)) := by
  rw [one_div]
  constructor
  · intro h
    rw [← h, Real.rpow_rpow_inv hx.le ha.ne']
  · intro h
    rw [h, Real.rpow_inv_rpow hA ha.ne']

/-- Acemoglu, (21.10), MS p. 861: the map `L ↦ ((1−α)/η₀)^{1/(1+α)} L^{1/(1+α)}`. -/
noncomputable def malthus_next (α η L : ℝ) : ℝ := ((1 - α) / η) ^ (1 / (1 + α)) * L ^ (1 / (1 + α))

/-- Acemoglu, (21.11), MS p. 861: the steady-state population `L* = ((1−α)/η₀)^{1/α}`. -/
noncomputable def malthus_steady (α η : ℝ) : ℝ := ((1 - α) / η) ^ (1 / α)

/-- Acemoglu, (21.10), MS p. 861: in a symmetric equilibrium `L(t+1) = n(t+1)L(t)` with
`n(t+1) = (1−α)L(t+1)^{−α}/η₀`; for `L(t) > 0` this pins down `L(t+1) > 0` uniquely as
`malthus_next`. -/
theorem equation_21_10 {α η L L' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (hL' : 0 < L') :
    L' = (1 - α) * L' ^ (-α) / η * L ↔ L' = malthus_next α η L := by
  have hA : 0 ≤ (1 - α) / η * L := (mul_pos (div_pos (by linarith) hη) hL).le
  have e : (1 - α) * L' ^ (-α) / η * L = (1 - α) / η * L * L' ^ (-α) := by ring
  rw [e, malthus_rpow_neg_fixed_iff hL', malthus_rpow_root_iff hL' hA (by linarith),
    Real.mul_rpow (div_pos (by linarith) hη).le hL.le]
  rfl

/-- Acemoglu, (21.10), MS p. 861, in the book's factorised form. -/
theorem equation_21_10_book_form {α η L : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    malthus_next α η L = (1 - α) ^ (1 / (1 + α)) * η ^ (-(1 / (1 + α))) * L ^ (1 / (1 + α)) := by
  unfold malthus_next
  rw [Real.div_rpow (by linarith) hη.le, Real.rpow_neg hη.le, div_eq_mul_inv]

/-- Acemoglu, §21.2.1, MS p. 861: (21.10) is the discrete Solow map with `f(L) = L^{1/(1+α)}`,
saving `((1−α)/η₀)^{1/(1+α)}`, full depreciation and no growth. -/
theorem malthus_next_eq_solow (α η L : ℝ) :
    malthus_next α η L = Solow1956.DiscreteTime.next (fun k : ℝ => k ^ (1 / (1 + α)))
      (((1 - α) / η) ^ (1 / (1 + α))) 1 1 L := by
  rw [Solow1956.DiscreteTime.CobbDouglas.next_full_depreciation, div_one]
  rfl

theorem malthus_exponent_bounds {α : ℝ} (hα : 0 < α) :
    0 < 1 / (1 + α) ∧ 1 / (1 + α) < 1 :=
  ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem malthus_saving_pos {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    0 < ((1 - α) / η) ^ (1 / (1 + α)) :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hη) _

theorem malthus_params {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    Solow1956.DiscreteTime.Params (((1 - α) / η) ^ (1 / (1 + α))) 1 1 :=
  ⟨malthus_saving_pos hα1 hη, le_rfl, one_pos, by norm_num⟩

/-- Acemoglu, §21.2.1, MS p. 861: `L(t+1)` is a strictly increasing function of `L(t)`. -/
theorem section_21_2_1_next_strictMonoOn {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    StrictMonoOn (malthus_next α η) (Ici 0) := by
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy (malthus_exponent_bounds hα).1)
    (malthus_saving_pos hα1 hη)

/-- Acemoglu, §21.2.1, MS p. 861: `L(t+1)` is a strictly concave function of `L(t)`. -/
theorem section_21_2_1_next_strictConcaveOn {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    StrictConcaveOn ℝ (Ici 0) (malthus_next α η) := by
  obtain ⟨h0, h1⟩ := malthus_exponent_bounds hα
  have h := Real.strictConcaveOn_rpow h0 h1
  refine ⟨h.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := h.2 hx hy hxy ha hb hab
  have hc := malthus_saving_pos hα1 hη
  simp only [smul_eq_mul] at this ⊢
  unfold malthus_next
  nlinarith [mul_lt_mul_of_pos_left this hc]

theorem malthus_steady_pos {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) : 0 < malthus_steady α η :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hη) _

/-- The Solow steady state of the map is `L*`. -/
theorem malthus_steady_eq_solow {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    Solow1956.SolowSwan.CobbDouglas.steadyState (((1 - α) / η) ^ (1 / (1 + α))) (1 - 1 + 1)
      (1 / (1 + α)) = malthus_steady α η := by
  have hc : 0 ≤ (1 - α) / η := (div_pos (by linarith) hη).le
  unfold Solow1956.SolowSwan.CobbDouglas.steadyState malthus_steady
  rw [show (1 : ℝ) - 1 + 1 = 1 by norm_num, div_one, ← Real.rpow_mul hc]
  congr 1
  field_simp
  rw [add_sub_cancel_left, div_self hα.ne']

/-- `L*` is a fixed point of (21.10). -/
theorem malthus_next_steady {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    malthus_next α η (malthus_steady α η) = malthus_steady α η := by
  have hc : 0 < (1 - α) / η := div_pos (by linarith) hη
  unfold malthus_next malthus_steady
  rw [← Real.rpow_mul hc.le, ← Real.rpow_add hc]
  congr 1
  field_simp
  ring

/-- Acemoglu, (21.11), MS p. 861: `L* = ((1−α)/η₀)^{1/α}` is the unique positive steady state of
(21.10) (uniqueness from the discrete Solow model). -/
theorem equation_21_11 {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃! L : ℝ, 0 < L ∧ malthus_next α η L = L := by
  obtain ⟨h0, h1⟩ := malthus_exponent_bounds hα
  obtain ⟨L, ⟨hL, hLe⟩, hu⟩ := Solow1956.DiscreteTime.existsUnique_steadyState
    (Solow1956.Neoclassical.technology_rpow h0 h1) (malthus_params hα1 hη)
  refine ⟨L, ⟨hL, by rw [malthus_next_eq_solow]; exact hLe⟩, fun L' hL' => hu L' ?_⟩
  exact ⟨hL'.1, by rw [← malthus_next_eq_solow]; exact hL'.2⟩

/-- The unique positive steady state is `L*`. -/
theorem malthus_steady_unique {α η L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (h : malthus_next α η L = L) : L = malthus_steady α η :=
  (equation_21_11 hα hα1 hη).unique ⟨hL, h⟩
    ⟨malthus_steady_pos hα1 hη, malthus_next_steady hα hα1 hη⟩

/-- The population path `L(t) = (21.10)^t (L(0))`. -/
noncomputable def malthus_path (α η L₀ : ℝ) (t : ℕ) : ℝ := (malthus_next α η)^[t] L₀

theorem malthus_path_eq_solow (α η L₀ : ℝ) :
    malthus_path α η L₀ = Solow1956.DiscreteTime.path (fun k : ℝ => k ^ (1 / (1 + α)))
      (((1 - α) / η) ^ (1 / (1 + α))) 1 1 L₀ := by
  funext t
  unfold malthus_path Solow1956.DiscreteTime.path
  congr 1
  funext L
  exact malthus_next_eq_solow α η L

theorem malthus_path_succ (α η L₀ : ℝ) (t : ℕ) :
    malthus_path α η L₀ (t + 1) = malthus_next α η (malthus_path α η L₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Acemoglu, §21.2.1, MS p. 861 (Figure 21.2): from any `L(0) > 0` the path is positive and
converges to `L*`; it increases strictly if `L(0) < L*`, decreases strictly if `L(0) > L*`, and
is constant at `L*`. -/
theorem section_21_2_1_global_stability {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hL₀ : 0 < L₀) :
    (∀ t, 0 < malthus_path α η L₀ t) ∧
      Tendsto (malthus_path α η L₀) atTop (𝓝 (malthus_steady α η)) ∧
      (L₀ < malthus_steady α η → StrictMono (malthus_path α η L₀)) ∧
      (malthus_steady α η < L₀ → StrictAnti (malthus_path α η L₀)) := by
  obtain ⟨h0, h1⟩ := malthus_exponent_bounds hα
  have P := malthus_params hα1 hη
  obtain ⟨hp, hpos, hlim, _⟩ :=
    Solow1956.DiscreteTime.CobbDouglas.positive_dynamics h0 h1 P hL₀
  rw [malthus_steady_eq_solow hα hα1 hη] at hlim
  rw [malthus_path_eq_solow]
  refine ⟨hpos, hlim, fun hlt => ?_, fun hgt => ?_⟩
  · exact Solow1956.DiscreteTime.CobbDouglas.path_strictMono_of_lt h0 h1 P hp
      (by rw [malthus_steady_eq_solow hα hα1 hη]; exact hlt)
  · exact Solow1956.DiscreteTime.CobbDouglas.path_strictAnti_of_gt h0 h1 P hp
      (by rw [malthus_steady_eq_solow hα hα1 hη]; exact hgt)

/-- Acemoglu, §21.2.1, MS p. 861: the explicit path `L(t) = L*^{1 − a^t} L(0)^{a^t}`,
`a = 1/(1+α)` (log distance to `L*` shrinks by the factor `a` each period). -/
theorem section_21_2_1_path_closed_form {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hL₀ : 0 < L₀) (t : ℕ) :
    malthus_path α η L₀ t = malthus_steady α η ^ (1 - (1 / (1 + α)) ^ t) *
      L₀ ^ ((1 / (1 + α)) ^ t) := by
  rw [malthus_path_eq_solow, Solow1956.DiscreteTime.CobbDouglas.path_full_depreciation
    (malthus_saving_pos hα1 hη) one_pos (malthus_exponent_bounds hα).2 hL₀,
    ← malthus_steady_eq_solow hα hα1 hη]
  norm_num

/-- Acemoglu, (21.9), MS p. 860: the wage `(1 − α)L^{−α}`. -/
noncomputable def malthus_wage (α L : ℝ) : ℝ := (1 - α) * L ^ (-α)

theorem malthus_wage_strictAnti {α L₁ L₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hL₁ : 0 < L₁)
    (h : L₁ < L₂) : malthus_wage α L₂ < malthus_wage α L₁ :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hL₁ h (by linarith)) (by linarith)

/-- Acemoglu, §21.2.1, MS p. 861: starting below `L*`, population rises and wages fall every
period; starting above `L*`, population falls and wages rise. -/
theorem section_21_2_1_wages {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hL₀ : 0 < L₀) :
    (L₀ < malthus_steady α η →
      StrictAnti (fun t => malthus_wage α (malthus_path α η L₀ t))) ∧
    (malthus_steady α η < L₀ →
      StrictMono (fun t => malthus_wage α (malthus_path α η L₀ t))) := by
  obtain ⟨hpos, _, hlo, hhi⟩ := section_21_2_1_global_stability hα hα1 hη hL₀
  refine ⟨fun h => fun s t hst => ?_, fun h => fun s t hst => ?_⟩
  · exact malthus_wage_strictAnti hα hα1 (hpos s) (hlo h hst)
  · exact malthus_wage_strictAnti hα hα1 (hpos t) (hhi h hst)

/-- Acemoglu, §21.2.1, MS p. 861: steady-state consumption `c* = (1 − α)(L*)^{−α} = η₀`. -/
theorem section_21_2_1_consumption_steady {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    malthus_wage α (malthus_steady α η) = η := by
  have hc : 0 < (1 - α) / η := div_pos (by linarith) hη
  unfold malthus_wage malthus_steady
  rw [← Real.rpow_mul hc.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one, inv_div]
  field_simp [show (1 - α) ≠ 0 by linarith]

/-- Acemoglu, §21.2.1, MS p. 861: consumption (the wage) converges to `c* = η₀`. -/
theorem section_21_2_1_consumption_tendsto {α η L₀ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hL₀ : 0 < L₀) :
    Tendsto (fun t => malthus_wage α (malthus_path α η L₀ t)) atTop (𝓝 η) := by
  have hlim := (section_21_2_1_global_stability hα hα1 hη hL₀).2.1
  have h := ((Real.continuousAt_rpow_const _ (-α)
    (Or.inl (malthus_steady_pos hα1 hη).ne')).tendsto.comp hlim).const_mul (1 - α)
  have hs := section_21_2_1_consumption_steady hα hα1 hη
  unfold malthus_wage at hs
  rw [hs] at h
  exact h

end Malthus

section MalthusStochastic

/-- Exercise 21.3, MS p. 916, misprint: the printed law `L(t+1) = ε(t)(n(t+1) − 1)L(t)` does not
reduce to (21.8) `L(t+1) = n(t+1)L(t)` when the shock is switched off (`ε(t) = 1`). -/
theorem exercise_21_3_printed_false : ¬ ∀ n L : ℝ, 1 * (n - 1) * L = n * L := by
  intro h
  have := h 0 1
  norm_num at this

/-- Exercise 21.3, MS p. 916 (with (21.8)): if `L(t+1) = ε n(t+1) L(t)` and
`n(t+1) = (1−α)L(t+1)^{−α}/η₀`, then `L(t+1)` is the deterministic map (21.10) with `η₀/ε` in
place of `η₀`. -/
theorem exercise_21_3_law {α η e L L' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) (he : 0 < e)
    (hL : 0 < L) (hL' : 0 < L') :
    L' = e * ((1 - α) * L' ^ (-α) / η) * L ↔ L' = malthus_next α (η / e) L := by
  rw [← equation_21_10 hα hα1 (div_pos hη he) hL hL']
  have : e * ((1 - α) * L' ^ (-α) / η) * L = (1 - α) * L' ^ (-α) / (η / e) * L := by
    field_simp
  rw [this]

/-- Exercise 21.3: `ln L(t+1) − ln L* = a (ln L(t) − ln L*) + a ln ε(t)`, `a = 1/(1+α)`: a linear
AR(1) in logs around the deterministic steady state. -/
theorem exercise_21_3_log_ar1 {α η e L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (he : 0 < e) (hL : 0 < L) :
    Real.log (malthus_next α (η / e) L) - Real.log (malthus_steady α η) =
      1 / (1 + α) * (Real.log L - Real.log (malthus_steady α η)) + 1 / (1 + α) * Real.log e := by
  have hc : 0 < (1 - α) / η := div_pos (by linarith) hη
  have h1α : (1 - α) ≠ 0 := by linarith
  unfold malthus_next malthus_steady
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos (by linarith) (div_pos hη he)) _).ne'
    (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow (div_pos (by linarith) (div_pos hη he)),
    Real.log_rpow hL, Real.log_rpow hc, Real.log_div h1α (div_pos hη he).ne',
    Real.log_div h1α hη.ne', Real.log_div hη.ne' he.ne']
  field_simp
  ring

/-- The stochastic population path driven by shocks `ε(t)`. -/
noncomputable def malthus_stochPath (α η L₀ : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => L₀
  | t + 1 => malthus_next α (η / e t) (malthus_stochPath α η L₀ e t)

theorem malthus_stochPath_succ (α η L₀ : ℝ) (e : ℕ → ℝ) (t : ℕ) :
    malthus_stochPath α η L₀ e (t + 1) = malthus_next α (η / e t) (malthus_stochPath α η L₀ e t) :=
  rfl

theorem malthus_stochPath_pos {α η L₀ : ℝ} {e : ℕ → ℝ} (hα1 : α < 1) (hη : 0 < η)
    (he : ∀ t, 0 < e t) (hL₀ : 0 < L₀) (t : ℕ) : 0 < malthus_stochPath α η L₀ e t := by
  induction t with
  | zero => exact hL₀
  | succ t ih =>
    exact mul_pos (malthus_saving_pos hα1 (div_pos hη (he t))) (Real.rpow_pos_of_pos ih _)

/-- Exercise 21.3, MS p. 916: with shocks `ε(t) ∈ {1 − ε, 1 + ε}`, `0 < ε < 1`, the band between
the two deterministic steady states, `ln L* + ln(1−ε)/α ≤ ln L ≤ ln L* + ln(1+ε)/α`, is invariant:
once the population is in it, it stays there. -/
theorem exercise_21_3_band_invariant {α η ε L₀ : ℝ} {e : ℕ → ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1) (he : ∀ t, e t = 1 - ε ∨ e t = 1 + ε)
    (hL₀ : 0 < L₀)
    (hband : Real.log (1 - ε) / α ≤ Real.log L₀ - Real.log (malthus_steady α η) ∧
      Real.log L₀ - Real.log (malthus_steady α η) ≤ Real.log (1 + ε) / α) (t : ℕ) :
    Real.log (1 - ε) / α ≤ Real.log (malthus_stochPath α η L₀ e t) -
        Real.log (malthus_steady α η) ∧
      Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η) ≤
        Real.log (1 + ε) / α := by
  have hepos : ∀ t, 0 < e t := fun t => by rcases he t with h | h <;> rw [h] <;> linarith
  have hlo : ∀ t, Real.log (1 - ε) ≤ Real.log (e t) := fun t => by
    rcases he t with h | h
    · rw [h]
    · rw [h]
      exact Real.log_le_log (by linarith) (by linarith)
  have hhi : ∀ t, Real.log (e t) ≤ Real.log (1 + ε) := fun t => by
    rcases he t with h | h
    · rw [h]
      exact Real.log_le_log (by linarith) (by linarith)
    · rw [h]
  have ha : 1 / (1 + α) * (1 / α) + 1 / (1 + α) = 1 / α := by field_simp
  have ha0 : 0 < 1 / (1 + α) := (malthus_exponent_bounds hα).1
  induction t with
  | zero => exact hband
  | succ t ih =>
    have hpos := malthus_stochPath_pos hα1 hη hepos hL₀ t
    rw [malthus_stochPath_succ]
    rw [exercise_21_3_log_ar1 hα hα1 hη (hepos t) hpos]
    set x := Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η)
    set a := 1 / (1 + α)
    have e1 : Real.log (1 - ε) / α = a * (Real.log (1 - ε) / α) + a * Real.log (1 - ε) := by
      rw [div_eq_mul_one_div, ← mul_assoc, mul_comm a, mul_assoc, ← mul_add, ha]
    have e2 : Real.log (1 + ε) / α = a * (Real.log (1 + ε) / α) + a * Real.log (1 + ε) := by
      rw [div_eq_mul_one_div, ← mul_assoc, mul_comm a, mul_assoc, ← mul_add, ha]
    constructor
    · rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left ih.1 ha0.le, mul_le_mul_of_nonneg_left (hlo t) ha0.le]
    · rw [e2]
      nlinarith [mul_le_mul_of_nonneg_left ih.2 ha0.le, mul_le_mul_of_nonneg_left (hhi t) ha0.le]

/-- Exercise 21.3, MS p. 916: for every shock path the log population stays within
`a^t |ln L(0) − ln L*| + |ln(1−ε)|/α` of `ln L*` (`a = 1/(1+α)`): the initial condition is forgotten
geometrically and the economy fluctuates in a bounded band around `L*`. -/
theorem exercise_21_3_log_bound {α η ε L₀ : ℝ} {e : ℕ → ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1) (he : ∀ t, e t = 1 - ε ∨ e t = 1 + ε)
    (hL₀ : 0 < L₀) (t : ℕ) :
    |Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η)| ≤
      (1 / (1 + α)) ^ t * |Real.log L₀ - Real.log (malthus_steady α η)| +
        -Real.log (1 - ε) / α := by
  have hepos : ∀ t, 0 < e t := fun t => by rcases he t with h | h <;> rw [h] <;> linarith
  have hB : ∀ t, |Real.log (e t)| ≤ -Real.log (1 - ε) := fun t => by
    have hneg : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
    rcases he t with h | h <;> rw [h]
    · rw [abs_of_neg hneg]
    · have h1 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
      rw [abs_of_pos h1]
      have : Real.log (1 + ε) + Real.log (1 - ε) ≤ 0 := by
        rw [← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_nonpos (by nlinarith) (by nlinarith)
      linarith
  have ha : 1 / (1 + α) * (-Real.log (1 - ε) / α) + 1 / (1 + α) * -Real.log (1 - ε) =
      -Real.log (1 - ε) / α := by field_simp; ring
  have ha0 : 0 < 1 / (1 + α) := (malthus_exponent_bounds hα).1
  induction t with
  | zero =>
    have : 0 ≤ -Real.log (1 - ε) / α :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) hα.le
    simp only [malthus_stochPath, pow_zero, one_mul]
    linarith
  | succ t ih =>
    have hpos := malthus_stochPath_pos hα1 hη hepos hL₀ t
    rw [malthus_stochPath_succ]
    rw [exercise_21_3_log_ar1 hα hα1 hη (hepos t) hpos]
    set x := Real.log (malthus_stochPath α η L₀ e t) - Real.log (malthus_steady α η)
    set a := 1 / (1 + α)
    calc |a * x + a * Real.log (e t)| ≤ |a * x| + |a * Real.log (e t)| := abs_add_le _ _
      _ = a * |x| + a * |Real.log (e t)| := by rw [abs_mul, abs_mul, abs_of_pos ha0]
      _ ≤ a * ((1 / (1 + α)) ^ t * |Real.log L₀ - Real.log (malthus_steady α η)| +
            -Real.log (1 - ε) / α) + a * -Real.log (1 - ε) := by
          gcongr
          exact hB t
      _ = _ := by rw [mul_add, add_assoc, ha, pow_succ]; ring

/-- Exercise 21.3, MS p. 916 (Malthusian cycles): whenever population rises from one period to
the next, the wage falls, and whenever it falls the wage rises. -/
theorem exercise_21_3_wage_cycle {α L L' : ℝ} (hα : 0 < α) (hα1 : α < 1) (hL : 0 < L)
    (hL' : 0 < L') :
    (L < L' → malthus_wage α L' < malthus_wage α L) ∧
      (L' < L → malthus_wage α L < malthus_wage α L') :=
  ⟨malthus_wage_strictAnti hα hα1 hL, malthus_wage_strictAnti hα hα1 hL'⟩

end MalthusStochastic

end Acemoglu.DevelopmentTraps
