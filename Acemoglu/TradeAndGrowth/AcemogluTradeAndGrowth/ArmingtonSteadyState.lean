/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.ArmingtonHousehold
import AcemogluTradeAndGrowth.ArmingtonPrices

/-! # The world equilibrium of the Acemoglu–Ventura model (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.4.2–§19.4.3 and Exercises
19.15–19.22, MS pp. 776–784 and 803–804.

* `ArmingtonWorld`: a world path of `J` countries with capital `K_j(t) > 0`, rental rates
  `r_j(t) > 0`, a growth law `K̇_j = K_j φ_j(r_j)` and the trade balance
  `K_j h_j(r_j) = μ_j r_j^{1−ε} Σ_i K_i h_i(r_i)` (income `Y_j = K_j h_j(r_j)`). The AK model is
  `φ_j(r) = r^τ/ζ_j − ρ_j` (19.34) (`armingtonAKGrowth`) with `h_j(r) = r` (19.35); the general
  model has the same `φ` (`armington_general_capital_growth`) and
  `h_j(r) = r + β_j r^{1−τ}` (`armingtonGeneralIncome`).
* Generic steady state: income shares sum to one (`armington_world_normalisation`); constant
  rental rates force a common growth rate, exponential capital, (19.31) and the income shares
  (`armington_steady_state_characterisation`); conversely such data give a steady-state path
  (`armington_steady_state_path`).
* AK model: (19.37) has a unique root `g* > −min ρ_j` (`equation_19_37`, from
  `armingtonF_strictAntiOn`, `armingtonF_root_exists`); (19.38) (`equation_19_38`), (19.36)
  (`equation_19_36`), (19.39) (`equation_19_39`); Proposition 19.10 (steady-state part:
  `proposition_19_10`; global stability in `ArmingtonStability`).
* Exercise 19.15: (19.39) (`exercise_19_15_1`), (19.40) for the Solow model
  (`equation_19_40`), a numerical comparison (`exercise_19_15_3`).
* §19.4.3: (19.46) corrected (`equation_19_46`) and refuted as printed
  (`equation_19_46_printed_false`); Proposition 19.11 (`proposition_19_11`, `exercise_19_17`);
  Proposition 19.12, steady-state part (`proposition_19_12`, `exercise_19_18`).
* Exercise 19.19: `τ` raises `g*` if every `ζ_j(ρ_j+g*) > 1` and lowers it if every
  `ζ_j(ρ_j+g*) < 1` (`exercise_19_19_4`, `exercise_19_19_4_lower`), both cases occur
  (`exercise_19_19_1`); part (2) is false under the text's normalisation
  (`exercise_19_19_2_printed_false`).
* Exercise 19.20: with constant saving rates the steady state is not degenerate
  (`exercise_19_20`, `exercise_19_20_printed_false`).
* Exercise 19.21: with `ε < 1` the root is unique and patient countries are poorer
  (`exercise_19_21`).
* Exercise 19.22(1): a country planner would restrict exports, so the competitive allocation is
  not the planner's (`exercise_19_22_1`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real

section ArmingtonSteadyState

/-- Acemoglu, §19.4.2, MS pp. 776–777: a world path. `K j t > 0` is country `j`'s capital,
`r j t > 0` its rental rate (= its terms of trade, (19.22)); capital grows at `φ_j(r_j)` and the
trade balance (19.33) holds with income `Y_j = K_j h_j(r_j)`. -/
structure ArmingtonWorld (J : ℕ) (μ : Fin J → ℝ) (ε : ℝ) (φ h r K : Fin J → ℝ → ℝ) : Prop where
  K_pos : ∀ j t, 0 ≤ t → 0 < K j t
  r_pos : ∀ j t, 0 ≤ t → 0 < r j t
  law : ∀ j t, 0 ≤ t → HasDerivAt (K j) (K j t * φ j (r j t)) t
  trade : ∀ j t, 0 ≤ t →
    K j t * h j (r j t) = μ j * r j t ^ (1 - ε) * ∑ i, K i t * h i (r i t)

/-- Acemoglu, (19.34), MS p. 777: the AK growth law `K̇_j/K_j = r_j^τ/ζ_j − ρ_j`. -/
noncomputable def armingtonAKGrowth {J : ℕ} (ζ ρ : Fin J → ℝ) (τ : ℝ) : Fin J → ℝ → ℝ :=
  fun j x => x ^ τ / ζ j - ρ j

/-- Acemoglu, (19.37), MS p. 778: the left side `Σ_j μ_j [ζ_j(ρ_j + g)]^{(1−ε)/τ}`. -/
noncomputable def armingtonF {J : ℕ} (μ ζ ρ : Fin J → ℝ) (τ ε g : ℝ) : ℝ :=
  ∑ j, μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ)

/-- Acemoglu, (19.38), MS p. 778: the steady-state rental rate `[ζ_j(ρ_j + g)]^{1/τ}`. -/
noncomputable def armingtonSteadyRate {J : ℕ} (ζ ρ : Fin J → ℝ) (τ g : ℝ) (j : Fin J) : ℝ :=
  (ζ j * (ρ j + g)) ^ (1 / τ)

/-- `K̇ = gK` on `[0, ∞)` gives `K(t) = K(0)e^{gt}`. -/
theorem armington_exp_solution {g : ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (f t * g) t) :
    ∀ t, 0 ≤ t → f t = f 0 * Real.exp (g * t) := by
  set φ : ℝ → ℝ := fun t => f t * Real.exp (-g * t) with hφ
  have hd : ∀ t, 0 ≤ t → HasDerivAt φ 0 t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-g)).exp
    refine ((hf t ht).mul hE).congr_deriv ?_
    ring
  intro T hT
  have hc : ContinuousOn φ (Icc 0 T) := fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  have h := constant_of_has_deriv_right_zero hc (fun x hx => (hd x hx.1).hasDerivWithinAt) T
    ⟨hT, le_rfl⟩
  simp only [hφ, mul_zero, Real.exp_zero, mul_one] at h
  have : f T = f T * Real.exp (-g * T) * Real.exp (g * T) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [this, h]

/-- World income is positive. -/
theorem armington_world_income_pos {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ} {φ h r K : Fin J → ℝ → ℝ}
    (hw : ArmingtonWorld J μ ε φ h r K) (hh : ∀ j x, 0 < x → 0 < h j x) (hJ : 0 < J) {t : ℝ}
    (ht : 0 ≤ t) : 0 < ∑ i, K i t * h i (r i t) :=
  Finset.sum_pos (fun i _ => mul_pos (hw.K_pos i t ht) (hh i _ (hw.r_pos i t ht)))
    ⟨⟨0, hJ⟩, Finset.mem_univ _⟩

/-- Acemoglu, (19.31) and (19.33), MS p. 776: summing the trade balance over countries, the
income shares `μ_j r_j^{1−ε}` sum to one, which is the price normalisation (19.31). -/
theorem armington_world_normalisation {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ} {φ h r K : Fin J → ℝ → ℝ}
    (hw : ArmingtonWorld J μ ε φ h r K) (hh : ∀ j x, 0 < x → 0 < h j x) (hJ : 0 < J) {t : ℝ}
    (ht : 0 ≤ t) : ∑ j, μ j * r j t ^ (1 - ε) = 1 := by
  have hY := armington_world_income_pos hw hh hJ ht
  have hsum : ∑ j, K j t * h j (r j t) =
      (∑ j, μ j * r j t ^ (1 - ε)) * ∑ i, K i t * h i (r i t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hw.trade j t ht
  have := hsum
  rw [eq_comm, mul_eq_right₀ hY.ne'] at this
  exact this

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (generic form): along a world path with
constant rental rates `r_j(t) = r̄_j`, all countries grow at a common rate `g`, capital is
`K_j(0)e^{gt}`, the shares satisfy (19.31) and country `j`'s share of world income is
`μ_j r̄_j^{1−ε}`. -/
theorem armington_steady_state_characterisation {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ}
    {φ h r K : Fin J → ℝ → ℝ} {rs : Fin J → ℝ} (hw : ArmingtonWorld J μ ε φ h r K)
    (hh : ∀ j x, 0 < x → 0 < h j x) (hμ : ∀ j, 0 < μ j) (hJ : 0 < J)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g : ℝ, (∀ j, φ j (rs j) = g) ∧ (∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t)) ∧
      ∑ j, μ j * rs j ^ (1 - ε) = 1 ∧
      ∀ j t, 0 ≤ t → K j t * h j (rs j) / ∑ i, K i t * h i (rs i) = μ j * rs j ^ (1 - ε) := by
  have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
  have htr : ∀ j t, 0 ≤ t →
      K j t * h j (rs j) = μ j * rs j ^ (1 - ε) * ∑ i, K i t * h i (rs i) := by
    intro j t ht
    have := hw.trade j t ht
    simp only [hconst _ t ht] at this
    exact this
  have hY : ∀ t, 0 ≤ t → 0 < ∑ i, K i t * h i (rs i) := fun t ht => by
    have := armington_world_income_pos hw hh hJ ht
    simp only [hconst _ t ht] at this
    exact this
  set j0 : Fin J := ⟨0, hJ⟩
  -- common growth rates
  have hcommon : ∀ j, φ j (rs j) = φ j0 (rs j0) := by
    intro j
    set A := h j (rs j) * (μ j0 * rs j0 ^ (1 - ε))
    set B := h j0 (rs j0) * (μ j * rs j ^ (1 - ε))
    have hA : 0 < A := mul_pos (hh j _ (hrs j)) (mul_pos (hμ j0) (Real.rpow_pos_of_pos (hrs j0) _))
    have hB : 0 < B := mul_pos (hh j0 _ (hrs j0)) (mul_pos (hμ j) (Real.rpow_pos_of_pos (hrs j) _))
    have hprop : ∀ t, 0 ≤ t → A * K j t = B * K j0 t := by
      intro t ht
      have e1 := htr j t ht
      have e2 := htr j0 t ht
      simp only [A, B]
      calc h j (rs j) * (μ j0 * rs j0 ^ (1 - ε)) * K j t
          = (K j t * h j (rs j)) * (μ j0 * rs j0 ^ (1 - ε)) := by ring
        _ = (K j0 t * h j0 (rs j0)) * (μ j * rs j ^ (1 - ε)) := by rw [e1, e2]; ring
        _ = _ := by ring
    have d1 := ((hw.law j 1 zero_le_one).const_mul A)
    have d2 := ((hw.law j0 1 zero_le_one).const_mul B)
    have heq : (fun t => A * K j t) =ᶠ[𝓝 1] fun t => B * K j0 t := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hprop t ht.le
    have hu := (d1.congr_of_eventuallyEq heq.symm).unique d2
    rw [hconst j 1 zero_le_one, hconst j0 1 zero_le_one] at hu
    have h1 := hprop 1 zero_le_one
    have hK : 0 < A * K j 1 := mul_pos hA (hw.K_pos j 1 zero_le_one)
    have : A * K j 1 * φ j (rs j) = A * K j 1 * φ j0 (rs j0) := by
      calc A * K j 1 * φ j (rs j) = A * (K j 1 * φ j (rs j)) := by ring
        _ = B * (K j0 1 * φ j0 (rs j0)) := hu
        _ = (B * K j0 1) * φ j0 (rs j0) := by ring
        _ = A * K j 1 * φ j0 (rs j0) := by rw [h1]
    exact mul_left_cancel₀ hK.ne' this
  refine ⟨φ j0 (rs j0), hcommon, ?_, ?_, ?_⟩
  · intro j
    apply armington_exp_solution
    intro t ht
    have := hw.law j t ht
    rwa [hconst j t ht, hcommon j] at this
  · have := armington_world_normalisation hw hh hJ le_rfl
    simp only [hconst _ 0 le_rfl] at this
    exact this
  · intro j t ht
    rw [htr j t ht, mul_div_assoc, div_self (hY t ht).ne', mul_one]

/-- Acemoglu, Proposition 19.10, MS p. 777 (generic existence): if the constant rates
`r̄_j > 0` give every country the same growth rate `g` and satisfy (19.31), then
`K_j(t) = K̄ μ_j r̄_j^{1−ε} e^{gt}/h_j(r̄_j)` with `r_j(t) = r̄_j` is a world path. -/
theorem armington_steady_state_path {J : ℕ} {μ : Fin J → ℝ} {ε g Kbar : ℝ}
    {φ h : Fin J → ℝ → ℝ} {rs : Fin J → ℝ} (hrs : ∀ j, 0 < rs j) (hμ : ∀ j, 0 < μ j)
    (hh : ∀ j, 0 < h j (rs j)) (hK : 0 < Kbar) (hg : ∀ j, φ j (rs j) = g)
    (hnorm : ∑ j, μ j * rs j ^ (1 - ε) = 1) :
    ArmingtonWorld J μ ε φ h (fun j _ => rs j)
      (fun j t => Kbar * μ j * rs j ^ (1 - ε) / h j (rs j) * Real.exp (g * t)) := by
  refine ⟨fun j t _ => ?_, fun j _ _ => hrs j, fun j t _ => ?_, fun j t _ => ?_⟩
  · have := hμ j; have := hrs j; have := hh j
    positivity
  · have hE : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul g).exp
    refine (hE.const_mul (Kbar * μ j * rs j ^ (1 - ε) / h j (rs j))).congr_deriv ?_
    simp only [hg j]
    ring
  · have e : ∀ i, Kbar * μ i * rs i ^ (1 - ε) / h i (rs i) * Real.exp (g * t) * h i (rs i) =
        Kbar * Real.exp (g * t) * (μ i * rs i ^ (1 - ε)) := by
      intro i
      have := (hh i).ne'
      field_simp
    simp only [e]
    rw [← Finset.mul_sum, hnorm]
    ring

/-- Each term of (19.37) is strictly decreasing in `g` when `ε > 1`. -/
theorem armingtonF_strictAntiOn {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    StrictAntiOn (armingtonF μ ζ ρ τ ε) {g | ∀ j, 0 < ρ j + g} := by
  intro g₁ h₁ g₂ h₂ hlt
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
  refine mul_lt_mul_of_pos_left ?_ (hμ j)
  exact Real.rpow_lt_rpow_of_neg (mul_pos (hζ j) (h₁ j))
    (mul_lt_mul_of_pos_left (by linarith) (hζ j)) he

/-- `armingtonF` is continuous on `[a, ∞)` when `ρ_j + a > 0` for all `j`. -/
theorem armingtonF_continuousOn {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε a b : ℝ}
    (hζ : ∀ j, 0 < ζ j) (ha : ∀ j, 0 < ρ j + a) :
    ContinuousOn (armingtonF μ ζ ρ τ ε) (Icc a b) := by
  intro g hg
  refine ContinuousAt.continuousWithinAt ?_
  unfold armingtonF
  refine tendsto_finsetSum _ fun j _ => ?_
  refine ContinuousAt.mul continuousAt_const ?_
  refine ContinuousAt.rpow_const (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
    (Or.inl ?_)
  exact (mul_pos (hζ j) (by linarith [ha j, hg.1])).ne'

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (existence of the root of (19.37)): for
`ε > 1` there is `g > −min_j ρ_j` with `Σ_j μ_j [ζ_j(ρ_j+g)]^{(1−ε)/τ} = 1`. The left side
exceeds one near `−min ρ_j` and tends to zero as `g → ∞`. -/
theorem armingtonF_root_exists {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 := by
  set e := (1 - ε) / τ with he_def
  have he : e < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ ρ ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  -- the low end
  set x0 := μ j0 ^ (τ / (ε - 1)) / 2 with hx0
  have hx0pos : 0 < x0 := by have := hμ j0; positivity
  set glo := x0 / ζ j0 - ρ j0 with hglo
  have hlo : ∀ j, 0 < ρ j + glo := by
    intro j
    have := hj0 j (Finset.mem_univ _)
    have : 0 < x0 / ζ j0 := div_pos hx0pos (hζ j0)
    simp only [hglo]
    linarith
  have hFlo : 1 < armingtonF μ ζ ρ τ ε glo := by
    have hterm : μ j0 * (ζ j0 * (ρ j0 + glo)) ^ e = 2 ^ (-e) := by
      have : ζ j0 * (ρ j0 + glo) = x0 := by
        simp only [hglo]; field_simp [(hζ j0).ne']; ring
      rw [this, hx0, Real.div_rpow (by have := hμ j0; positivity) (by norm_num),
        ← Real.rpow_mul (hμ j0).le, Real.rpow_neg (by norm_num)]
      have : τ / (ε - 1) * e = -1 := by
        simp only [he_def]
        have : ε - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [this, Real.rpow_neg_one]
      have := (hμ j0).ne'
      field_simp
    have h2 : 1 < (2 : ℝ) ^ (-e) := Real.one_lt_rpow (by norm_num) (by linarith)
    calc 1 < μ j0 * (ζ j0 * (ρ j0 + glo)) ^ e := by rw [hterm]; exact h2
      _ ≤ armingtonF μ ζ ρ τ ε glo := by
        unfold armingtonF
        exact Finset.single_le_sum (f := fun j => μ j * (ζ j * (ρ j + glo)) ^ e)
          (fun j _ => mul_nonneg (hμ j).le (Real.rpow_nonneg (mul_pos (hζ j) (hlo j)).le _))
          (Finset.mem_univ j0)
  -- the high end
  have hlim : Tendsto (armingtonF μ ζ ρ τ ε) atTop (𝓝 0) := by
    have : Tendsto (fun g => ∑ j, μ j * (ζ j * (ρ j + g)) ^ e) atTop
        (𝓝 (∑ _j : Fin J, μ _j * 0)) := by
      refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
      have hb : Tendsto (fun g => ζ j * (ρ j + g)) atTop atTop :=
        (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop (hζ j)
      have := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp hb
      simp only [neg_neg] at this
      exact this
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this
  obtain ⟨ghi, hFhi, hghi⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop glo)).exists
  obtain ⟨g, hg, hFg⟩ := intermediate_value_Icc' hghi (armingtonF_continuousOn hζ hlo)
    ⟨hFhi.le, hFlo.le⟩
  exact ⟨g, fun j => by linarith [hlo j, hg.1], hFg⟩

/-- Acemoglu, (19.37), MS p. 778: for `ε > 1` the world growth rate `g*` is the unique root of
`Σ_j μ_j [ζ_j(ρ_j + g*)]^{(1−ε)/τ} = 1` with `ρ_j + g* > 0` for all `j`. -/
theorem equation_19_37 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 := by
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  refine ⟨g, ⟨hg, hF⟩, fun g' ⟨hg', hF'⟩ => ?_⟩
  exact (armingtonF_strictAntiOn hJ hμ hζ hτ hε).injOn hg' hg (hF'.trans hF.symm)

/-- Acemoglu, (19.38), MS p. 778: a constant rental rate with `r̄_j^τ/ζ_j − ρ_j = g` is
`r̄_j = [ζ_j(ρ_j + g)]^{1/τ}`, and then `ρ_j + g > 0` and
`r̄_j^{1−ε} = [ζ_j(ρ_j+g)]^{(1−ε)/τ}`. -/
theorem equation_19_38 {ζ ρ τ ε g rs : ℝ} (hζ : 0 < ζ) (hτ : 0 < τ) (hrs : 0 < rs)
    (hg : rs ^ τ / ζ - ρ = g) :
    0 < ρ + g ∧ rs = (ζ * (ρ + g)) ^ (1 / τ) ∧
      rs ^ (1 - ε) = (ζ * (ρ + g)) ^ ((1 - ε) / τ) := by
  have hx : ζ * (ρ + g) = rs ^ τ := by rw [← hg]; field_simp; ring
  have hpos : 0 < ρ + g := by
    have : 0 < rs ^ τ / ζ := div_pos (Real.rpow_pos_of_pos hrs τ) hζ
    linarith
  have hr : rs = (ζ * (ρ + g)) ^ (1 / τ) := by
    rw [hx, one_div, Real.rpow_rpow_inv hrs.le hτ.ne']
  refine ⟨hpos, hr, ?_⟩
  rw [hr, ← Real.rpow_mul (mul_pos hζ hpos).le]
  congr 1
  ring

/-- `[ζ(ρ + g)]^{1/τ}` raised to `τ`, over `ζ`, minus `ρ`, is `g`. -/
theorem armington_steady_rate_growth {ζ ρ τ g : ℝ} (hζ : 0 < ζ) (hτ : 0 < τ)
    (hg : 0 < ρ + g) : ((ζ * (ρ + g)) ^ (1 / τ)) ^ τ / ζ - ρ = g := by
  rw [one_div, Real.rpow_inv_rpow (mul_pos hζ hg).le hτ.ne']
  field_simp
  ring

/-- `r̄_j^{1−ε}` at the steady-state rate (19.38). -/
theorem armington_steady_rate_share {ζ ρ τ ε g : ℝ} (hζ : 0 < ζ) (hg : 0 < ρ + g) :
    ((ζ * (ρ + g)) ^ (1 / τ)) ^ (1 - ε) = (ζ * (ρ + g)) ^ ((1 - ε) / τ) := by
  rw [← Real.rpow_mul (mul_pos hζ hg).le]
  congr 1
  ring

/-- Acemoglu, (19.36), MS p. 777: in a steady state with constant `r̄_j`, `K_j` and
`Y_j = r̄_j K_j` grow at the same rate `g`. -/
theorem equation_19_36 {g rs : ℝ} {K : ℝ → ℝ} (hK : ∀ t, 0 ≤ t → K t = K 0 * Real.exp (g * t)) :
    ∀ t, 0 ≤ t → rs * K t = rs * K 0 * Real.exp (g * t) := by
  intro t ht
  rw [hK t ht]; ring

/-- Acemoglu, (19.39), MS p. 779 (and Exercise 19.15(1)): in the steady state, country `j`'s
share of world income is `y_j* = μ_j [ζ_j(ρ_j + g*)]^{(1−ε)/τ}`. -/
theorem equation_19_39 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} {r K : Fin J → ℝ → ℝ}
    {rs : Fin J → ℝ} (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hJ : 0 < J)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g, ∀ j t, 0 ≤ t → rs j * K j t / ∑ i, rs i * K i t =
      μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) := by
  obtain ⟨g, hg, -, -, hshare⟩ := armington_steady_state_characterisation hw
    (fun _ _ hx => hx) hμ hJ hconst
  have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
  refine ⟨g, fun j t ht => ?_⟩
  have := hshare j t ht
  simp only [mul_comm (K _ t)] at this
  rw [this, (equation_19_38 (ε := ε) (hζ j) hτ (hrs j) (hg j)).2.2]

/-- Acemoglu, Proposition 19.10, MS p. 777 (existence of the steady state, AK model): for a root
`g` of (19.37) and any scale `K̄ > 0`, constant rates (19.38) and
`K_j(t) = K̄ μ_j r̄_j^{1−ε} e^{gt}/r̄_j` form a world equilibrium. -/
theorem armington_ak_steady_state_path {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g Kbar : ℝ}
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hg : ∀ j, 0 < ρ j + g)
    (hF : armingtonF μ ζ ρ τ ε g = 1) (hK : 0 < Kbar) :
    ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x)
      (fun j _ => armingtonSteadyRate ζ ρ τ g j)
      (fun j t => Kbar * μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) /
        armingtonSteadyRate ζ ρ τ g j * Real.exp (g * t)) := by
  have hrs : ∀ j, 0 < armingtonSteadyRate ζ ρ τ g j := fun j =>
    Real.rpow_pos_of_pos (mul_pos (hζ j) (hg j)) _
  refine armington_steady_state_path hrs hμ hrs hK (fun j => ?_) ?_
  · exact armington_steady_rate_growth (hζ j) hτ (hg j)
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans hF
    rw [armingtonSteadyRate, armington_steady_rate_share (hζ j) (hg j)]

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (AK model, any `ε`): in every world
equilibrium with constant rental rates all countries grow at a common rate `g` solving (19.37),
the rates are (19.38) and capital is `K_j(0)e^{gt}`. -/
theorem armington_ak_steady_state_characterisation {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ}
    {r K : Fin J → ℝ → ℝ} {rs : Fin J → ℝ} (hJ : 0 < J) (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ)
    (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
      (∀ j, rs j = armingtonSteadyRate ζ ρ τ g j) ∧
      ∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t) := by
  obtain ⟨g, hgφ, hK, hnorm, -⟩ := armington_steady_state_characterisation hw
    (fun _ _ hx => hx) hμ hJ hconst
  have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
  have h38 := fun j => equation_19_38 (ε := ε) (hζ j) hτ (hrs j) (hgφ j)
  refine ⟨g, fun j => (h38 j).1, ?_, fun j => (h38 j).2.1, hK⟩
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hnorm
  rw [(h38 j).2.2]

/-- Acemoglu, Proposition 19.10, MS p. 777 (steady state): for `ε > 1`, (i) the world growth
rate `g*` solving (19.37) exists and is unique; (ii) for every scale `K̄ > 0` there is a
steady-state world equilibrium with the rates (19.38) in which every country grows at `g*`;
(iii) in every world equilibrium with constant rental rates, all countries grow at a common
rate that solves (19.37) (hence equals `g*`), the rates are (19.38) and capital is
`K_j(0)e^{g t}` (19.36). Global stability: module `ArmingtonStability`. -/
theorem proposition_19_10 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    (∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1) ∧
    (∀ g, (∀ j, 0 < ρ j + g) → armingtonF μ ζ ρ τ ε g = 1 → ∀ Kbar, 0 < Kbar →
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x)
        (fun j _ => armingtonSteadyRate ζ ρ τ g j)
        (fun j t => Kbar * μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) /
          armingtonSteadyRate ζ ρ τ g j * Real.exp (g * t))) ∧
    (∀ (r K : Fin J → ℝ → ℝ) (rs : Fin J → ℝ),
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K →
      (∀ j t, 0 ≤ t → r j t = rs j) →
      ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
        (∀ j, rs j = armingtonSteadyRate ζ ρ τ g j) ∧
        ∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t)) :=
  ⟨equation_19_37 hJ hμ hζ hτ hε, fun _ hg hF _ hK =>
    armington_ak_steady_state_path hμ hζ hτ hg hF hK,
    fun _ _ _ hw hconst => armington_ak_steady_state_characterisation hJ hμ hζ hτ hw hconst⟩

/-- Acemoglu, Exercise 19.15(1), MS p. 803: derive (19.39) (`equation_19_39`). -/
theorem exercise_19_15_1 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} {r K : Fin J → ℝ → ℝ}
    {rs : Fin J → ℝ} (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hJ : 0 < J)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g, ∀ j t, 0 ≤ t → rs j * K j t / ∑ i, rs i * K i t =
      μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) :=
  equation_19_39 hw hμ hζ hτ hJ hconst

/-- Acemoglu, (19.40), MS p. 780 (and Exercise 19.15(1)): in the Solow model with
`f(k) = k^α` in effective units, saving rate `s` and world growth `g` (no depreciation or
population growth), the positive steady state `s k^α = g k` gives relative income
`A k^α = A (s/g)^{α/(1−α)}`. -/
theorem equation_19_40 {A s g α k : ℝ} (hg : 0 < g) (hα : α < 1) (hk : 0 < k)
    (hss : s * k ^ α - g * k = 0) : A * k ^ α = A * (s / g) ^ (α / (1 - α)) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hk1 : k ^ (1 - α) = s / g := by
    rw [Real.rpow_sub hk, Real.rpow_one, eq_div_iff hg.ne']
    field_simp
    linarith
  rw [← hk1, ← Real.rpow_mul hk.le]
  congr 2
  field_simp

/-- Acemoglu, Exercise 19.15(3), MS p. 803 (a numerical illustration): with `ε = 3` and
`τ = 1/4`, two countries that differ only in `ζ` by a factor of two have steady-state incomes
(19.39) in the ratio `256`; in the Solow model (19.40) with `α = 1/3` a doubling of the saving
rate raises relative income only by the factor `2^{1/2} < 2`. -/
theorem exercise_19_15_3 {μ ζ x : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hx : 0 < x) :
    μ * (ζ * x) ^ ((1 - 3) / (1 / 4 : ℝ)) / (μ * (2 * ζ * x) ^ ((1 - 3) / (1 / 4 : ℝ))) = 256 ∧
      (2 : ℝ) ^ ((1 / 3 : ℝ) / (1 - 1 / 3)) < 2 := by
  have he : (1 - 3) / (1 / 4 : ℝ) = -8 := by norm_num
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc 2 ζ x, Real.mul_rpow (x := 2) (y := ζ * x) (by norm_num) (by positivity)]
    have h2 : (2 : ℝ) ^ (-8 : ℝ) = 1 / 256 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h2]
    have := (Real.rpow_pos_of_pos (mul_pos hζ hx) (-8)).ne'
    field_simp
  · have : (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 := by norm_num
    rw [this]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) < 2 ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2

/-- Acemoglu, MS p. 782: the general model's income `Y_j = r K + w`, with
`w = β_j r^{1−τ} K` (from (19.43)–(19.44)), is `K h_j(r)`, `h_j(r) = r + β_j r^{1−τ}`. -/
noncomputable def armingtonGeneralIncome {J : ℕ} (β : Fin J → ℝ) (τ : ℝ) : Fin J → ℝ → ℝ :=
  fun j x => x + β j * x ^ (1 - τ)

/-- Acemoglu, (19.43)–(19.44), MS pp. 781–782: wages are
`w = β r^{1−τ} K` with `β = sρζ/(1−s)`, `s = (1−γ)(1−τ)`. -/
theorem armington_general_wage {r w E K ζ τ ρ s : ℝ} (hs : s < 1) (h1943 : w = s * E)
    (h1944 : (1 - s) * E = ρ * (ζ * r ^ (1 - τ) * K)) :
    r * K + w = K * (r + s * ρ * ζ / (1 - s) * r ^ (1 - τ)) := by
  have h1s : 1 - s ≠ 0 := (sub_pos.2 hs).ne'
  have hE : E = ρ * (ζ * r ^ (1 - τ) * K) / (1 - s) := by
    rw [eq_div_iff h1s]; linarith
  rw [h1943, hE]
  field_simp

/-- Acemoglu, (19.46), MS p. 782, corrected: with (19.43) `w = sE`, (19.44)
`(1−s)E = ρ p^I K`, `p^I = ζ r^{1−τ}`, `s = (1−γ)(1−τ)` (so `1 − s = γ + (1−γ)τ`), the labour
share of income is `w/(rK + w) = sρ/((γ + (1−γ)τ) r^τ/ζ + sρ)`: the rental rate enters as
`r^τ`, not `r`. -/
theorem equation_19_46 {r w E K ζ τ ρ γ : ℝ} (hr : 0 < r) (hK : 0 < K) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h1943 : w = (1 - γ) * (1 - τ) * E)
    (h1944 : (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K)) :
    w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
      ((γ + (1 - γ) * τ) * (r ^ τ / ζ) + (1 - γ) * (1 - τ) * ρ) := by
  set s := (1 - γ) * (1 - τ) with hs
  have hs0 : 0 < s := mul_pos (by linarith) (by linarith)
  have h1s : 0 < 1 - s := by nlinarith [mul_pos (sub_pos.2 hγ1) hτ]
  have h1s' : 1 - s = γ + (1 - γ) * τ := by rw [hs]; ring
  set X := ζ * r ^ (1 - τ) with hX
  have hXpos : 0 < X := mul_pos hζ (Real.rpow_pos_of_pos hr _)
  have hrX : r = X * (r ^ τ / ζ) := by
    rw [hX, ← armington_return_investment_units (ζ := ζ) (τ := τ) hr]
    field_simp
  have hw : w = s * ρ * X * K / (1 - s) := by
    rw [h1943, eq_div_iff h1s.ne']; linear_combination s * h1944
  have hrK : r * K = X * (r ^ τ / ζ) * K := by rw [← hrX]
  rw [← h1s', hw, hrK]
  have hq : 0 < r ^ τ / ζ := div_pos (Real.rpow_pos_of_pos hr τ) hζ
  field_simp

/-- Acemoglu, (19.46), MS p. 782, as printed: `w/(rK+w) = sρ/((γ + (1−γ)τ) ζ^{−1} r + sρ)`
whenever (19.43)–(19.44) hold. -/
def equation_19_46_printed : Prop :=
  ∀ r w E K ζ τ ρ γ : ℝ, 0 < r → 0 < K → 0 < ζ → 0 < ρ → 0 < γ → γ < 1 → 0 < τ → τ < 1 →
    w = (1 - γ) * (1 - τ) * E →
    (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K) →
    w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
      ((γ + (1 - γ) * τ) * ζ⁻¹ * r + (1 - γ) * (1 - τ) * ρ)

/-- Acemoglu, (19.46), MS p. 782, refuted: at `γ = τ = 1/2`, `r = 4`, `ζ = ρ = K = 1` (so
`E = 8/3`, `w = 2/3`) the labour share is `1/7`, while the printed formula gives `1/13`. -/
theorem equation_19_46_printed_false : ¬ equation_19_46_printed := by
  intro h
  have h4 : (4 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have := h 4 (2 / 3) (8 / 3) 1 1 (1 / 2) 1 (1 / 2) (by norm_num) one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h4]; norm_num)
  norm_num at this

/-- Acemoglu, Proposition 19.11, MS p. 782: in the general model, at each date, the household
conditions (19.43) `w = sE` and (19.44) `(1−s)E = ρ p^I K` (`s = (1−γ)(1−τ)`,
`p^I = ζ r^{1−τ}`), the budget (19.20) `p^I K̇ + E = rK + w` and capital-market clearing
`rK = (1−τ)γE + (1−τ)p^I K̇ + μ τ Y r^{1−ε}` (cost shares of capital in the two final sectors,
world CES demand for the country's `μ` varieties) imply (19.34) `p^I K̇ = p^I K(r^τ/ζ − ρ)`,
the trade balance (19.45) `rK + w = μ r^{1−ε} Y`, and (19.46) corrected. -/
theorem proposition_19_11 {r w E K IK ζ τ ρ γ μ ε Y : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hζ : 0 < ζ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h1920 : IK + E = r * K + w) (h1943 : w = (1 - γ) * (1 - τ) * E)
    (h1944 : (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K))
    (hcap : r * K = (1 - τ) * γ * E + (1 - τ) * IK + μ * τ * Y * r ^ (1 - ε)) :
    IK = ζ * r ^ (1 - τ) * K * (r ^ τ / ζ - ρ) ∧ r * K + w = μ * r ^ (1 - ε) * Y ∧
      w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
        ((γ + (1 - γ) * τ) * (r ^ τ / ζ) + (1 - γ) * (1 - τ) * ρ) := by
  refine ⟨?_, ?_, equation_19_46 hr hK hζ hρ hγ hγ1 hτ hτ1 h1943 h1944⟩
  · have hpI : 0 < ζ * r ^ (1 - τ) := mul_pos hζ (Real.rpow_pos_of_pos hr _)
    have hg := armington_general_capital_growth (K := K) (w := w) (E := E) (ρ := ρ) hr hζ
      h1943 h1944
    have : IK = r * K + w - E := by linarith
    rw [this, mul_assoc, ← hg]
    field_simp
  · have : τ * (r * K + w) = τ * (μ * r ^ (1 - ε) * Y) := by
      rw [h1943] at h1920 ⊢
      linear_combination hcap + (1 - τ) * h1920
    exact mul_left_cancel₀ hτ.ne' this

/-- Acemoglu, Exercise 19.17, MS p. 803: prove Proposition 19.11 (`proposition_19_11`). -/
theorem exercise_19_17 {r w E K IK ζ τ ρ γ μ ε Y : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hζ : 0 < ζ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h1920 : IK + E = r * K + w) (h1943 : w = (1 - γ) * (1 - τ) * E)
    (h1944 : (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K))
    (hcap : r * K = (1 - τ) * γ * E + (1 - τ) * IK + μ * τ * Y * r ^ (1 - ε)) :
    IK = ζ * r ^ (1 - τ) * K * (r ^ τ / ζ - ρ) ∧ r * K + w = μ * r ^ (1 - ε) * Y ∧
      w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
        ((γ + (1 - γ) * τ) * (r ^ τ / ζ) + (1 - γ) * (1 - τ) * ρ) :=
  proposition_19_11 hr hK hζ hρ hγ hγ1 hτ hτ1 h1920 h1943 h1944 hcap

/-- Acemoglu, Proposition 19.12, MS p. 782 (steady state of the general model): with the law
(19.34) and income `Y_j = K_j(r_j + β_j r_j^{1−τ})`, `β_j > 0`, for `ε > 1`: (i) `g*` is the
unique root of (19.37); (ii) a steady-state world equilibrium exists at every scale; (iii) in
every equilibrium with constant rental rates all countries grow at a common rate solving
(19.37), the rates are (19.38), and country `j`'s income share is (19.39). Global stability:
module `ArmingtonStability`. -/
theorem proposition_19_12 {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ) (hε : 1 < ε) :
    (∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1) ∧
    (∀ g, (∀ j, 0 < ρ j + g) → armingtonF μ ζ ρ τ ε g = 1 → ∀ Kbar, 0 < Kbar →
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (armingtonGeneralIncome β τ)
        (fun j _ => armingtonSteadyRate ζ ρ τ g j)
        (fun j t => Kbar * μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) /
          armingtonGeneralIncome β τ j (armingtonSteadyRate ζ ρ τ g j) * Real.exp (g * t))) ∧
    (∀ (r K : Fin J → ℝ → ℝ) (rs : Fin J → ℝ),
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (armingtonGeneralIncome β τ) r K →
      (∀ j t, 0 ≤ t → r j t = rs j) →
      ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
        (∀ j, rs j = armingtonSteadyRate ζ ρ τ g j) ∧
        (∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t)) ∧
        ∀ j t, 0 ≤ t → K j t * armingtonGeneralIncome β τ j (rs j) /
          ∑ i, K i t * armingtonGeneralIncome β τ i (rs i) =
            μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ)) := by
  have hh : ∀ j x, 0 < x → 0 < armingtonGeneralIncome β τ j x := fun j x hx => by
    unfold armingtonGeneralIncome
    have := hβ j
    positivity
  refine ⟨equation_19_37 hJ hμ hζ hτ hε, fun g hg hF Kbar hK => ?_, fun r K rs hw hconst => ?_⟩
  · have hrs : ∀ j, 0 < armingtonSteadyRate ζ ρ τ g j := fun j =>
      Real.rpow_pos_of_pos (mul_pos (hζ j) (hg j)) _
    refine armington_steady_state_path hrs hμ (fun j => hh j _ (hrs j)) hK (fun j => ?_) ?_
    · exact armington_steady_rate_growth (hζ j) hτ (hg j)
    · refine (Finset.sum_congr rfl fun j _ => ?_).trans hF
      rw [armingtonSteadyRate, armington_steady_rate_share (hζ j) (hg j)]
  · obtain ⟨g, hgφ, hK, hnorm, hshare⟩ := armington_steady_state_characterisation hw hh hμ hJ
      hconst
    have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
    have h38 := fun j => equation_19_38 (ε := ε) (hζ j) hτ (hrs j) (hgφ j)
    refine ⟨g, fun j => (h38 j).1, ?_, fun j => (h38 j).2.1, hK, fun j t ht => ?_⟩
    · refine (Finset.sum_congr rfl fun j _ => ?_).trans hnorm
      rw [(h38 j).2.2]
    · rw [hshare j t ht, (h38 j).2.2]

/-- Acemoglu, Exercise 19.18, MS p. 803: prove Proposition 19.12 (steady-state part,
`proposition_19_12`). -/
theorem exercise_19_18 {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 :=
  (proposition_19_12 (β := β) hJ hμ hζ hβ hτ hε).1

end ArmingtonSteadyState

end Acemoglu.TradeAndGrowth
