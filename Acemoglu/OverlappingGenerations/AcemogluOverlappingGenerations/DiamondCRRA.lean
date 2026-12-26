/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.Diamond

/-!
# CRRA utility and Cobb–Douglas technology: Proposition 9.4 (Acemoglu §9.2.4)

Acemoglu, *Introduction to Modern Economic Growth*, §9.2.4, MS pp. 352–353, and Exercise 9.5
(MS p. 377). Utility `(c^{1−θ} − 1)/(1 − θ)`, technology `f(k) = k^α`, `δ = 1`.

* (9.13)–(9.14): the CRRA law of motion `k(t + 1) = w(t)/((1 + n)ψ(t + 1))` for a general
  technology (`equation_9_14`); (9.17) with `f(k) = k^α` (`equation_9_17`,
  `IsDiamondCRRAPath`).
* (9.15) and (9.16): the steady-state equation in `k*` and in `R* = αk*^{α−1}`
  (`equation_9_15`, `equation_9_16`); both have exactly one positive solution
  (`equation_9_15_unique`, `equation_9_16_unique`).
* (9.17) defines a map: `k′[1 + β^{−1/θ}(αk′^{α−1})^{(θ−1)/θ}] = k′ + Dk′^{(1−α+αθ)/θ}` is
  strictly increasing from 0 to ∞, so for every `k(t) > 0` there is exactly one `k(t + 1) > 0`
  (`equation_9_17_map`), and every `k(0) > 0` starts exactly one equilibrium path
  (`equation_9_17_path`).
* **Proposition 9.4** (`proposition_9_4`, = Exercise 9.5, `exercise_9_5`): a unique steady state
  `k*` solving (9.15), globally stable for `θ ≥ 1`; paths are monotone (`proposition_9_4_monotone`).

Remark (strengthening, not an error): the hypothesis `θ ≥ 1` is not needed. Writing (9.15) as
`k^{1−α} + Dk^{(1−α)/θ} = (1 − α)/(1 + n)` (both exponents positive for every `θ > 0`), the map
of (9.17) is increasing and lies above the diagonal exactly below `k*`, for every `θ > 0`
(`proposition_9_4_all_theta`).
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-! ### Power sums `k^p + Dk^q` -/

/-- `k^p + Dk^q`. -/
noncomputable def diamondPowSum (p q D k : ℝ) : ℝ := k ^ p + D * k ^ q

theorem diamond_powSum_strictMonoOn {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) :
    StrictMonoOn (diamondPowSum p q D) (Ici 0) := by
  intro x hx y _ hxy
  have h1 := Real.rpow_lt_rpow hx hxy hp
  have h2 := Real.rpow_lt_rpow hx hxy hq
  unfold diamondPowSum; nlinarith

theorem diamond_powSum_continuous {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (diamondPowSum p q D) := by
  unfold diamondPowSum
  exact (Real.continuous_rpow_const hp.le).add
    (continuous_const.mul (Real.continuous_rpow_const hq.le))

theorem diamond_powSum_zero {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) :
    diamondPowSum p q D 0 = 0 := by
  unfold diamondPowSum
  rw [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']; ring

theorem diamond_powSum_pos {p q D k : ℝ} (hD : 0 < D) (hk : 0 < k) :
    0 < diamondPowSum p q D k := by
  have := Real.rpow_pos_of_pos hk p
  have := Real.rpow_pos_of_pos hk q
  unfold diamondPowSum; positivity

/-- `k^p + Dk^q = y` has exactly one positive solution for every `y > 0`. -/
theorem diamond_powSum_existsUnique {p q D y : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (hy : 0 < y) : ∃! k, 0 < k ∧ diamondPowSum p q D k = y := by
  set K := (y + 1) ^ p⁻¹ with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have hKp : K ^ p = y + 1 := Real.rpow_inv_rpow (by linarith) hp.ne'
  have hgK : y ≤ diamondPowSum p q D K := by
    have := Real.rpow_pos_of_pos hK0 q
    unfold diamondPowSum; rw [hKp]; nlinarith
  have hmem : y ∈ Icc (diamondPowSum p q D 0) (diamondPowSum p q D K) :=
    ⟨by rw [diamond_powSum_zero hp hq]; exact hy.le, hgK⟩
  obtain ⟨k, hk, hkv⟩ := intermediate_value_Icc hK0.le
    (diamond_powSum_continuous (D := D) hp hq).continuousOn hmem
  have hk0 : 0 < k := by
    rcases hk.1.lt_or_eq with h | h
    · exact h
    · rw [← h, diamond_powSum_zero hp hq] at hkv; linarith
  refine ⟨k, ⟨hk0, hkv⟩, fun k' ⟨hk', hk'v⟩ => ?_⟩
  exact (diamond_powSum_strictMonoOn hp hq hD).injOn (mem_Ici.2 hk'.le) (mem_Ici.2 hk0.le)
    (hk'v.trans hkv.symm)

/-! ### The Cobb–Douglas form of `kψ` -/

/-- The constant `D = β^{−1/θ}α^{−(1−θ)/θ}`. -/
noncomputable def diamondD (β θ α : ℝ) : ℝ := β ^ (-1 / θ) * α ^ (-(1 - θ) / θ)

theorem diamondD_pos {β θ α : ℝ} (hβ : 0 < β) (hα : 0 < α) : 0 < diamondD β θ α :=
  mul_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos hα _)

/-- `(αk^{α−1})^e = α^e k^{(α−1)e}`. -/
theorem diamond_rpow_mpk {α k e : ℝ} (hα : 0 < α) (hk : 0 < k) :
    (α * k ^ (α - 1)) ^ e = α ^ e * k ^ ((α - 1) * e) := by
  rw [Real.mul_rpow hα.le (Real.rpow_pos_of_pos hk _).le, ← Real.rpow_mul hk.le]

/-- `kψ(αk^{α−1}) = k + Dk^{(1−α+αθ)/θ}`. -/
theorem diamond_phi_eq {β θ α k : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hk : 0 < k) :
    k * diamondPsi β θ (α * k ^ (α - 1)) =
      diamondPowSum 1 ((1 - α + α * θ) / θ) (diamondD β θ α) k := by
  unfold diamondPsi diamondPowSum diamondD
  rw [diamond_rpow_mpk hα hk, Real.rpow_one]
  have : k * k ^ ((α - 1) * (-(1 - θ) / θ)) = k ^ ((1 - α + α * θ) / θ) := by
    rw [show (1 - α + α * θ) / θ = 1 + (α - 1) * (-(1 - θ) / θ) by field_simp; ring,
      Real.rpow_add hk, Real.rpow_one]
  rw [← this]; ring

/-- `k^{1−α}ψ(αk^{α−1}) = k^{1−α} + Dk^{(1−α)/θ}`. -/
theorem diamond_h_eq {β θ α k : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hk : 0 < k) :
    k ^ (1 - α) * diamondPsi β θ (α * k ^ (α - 1)) =
      diamondPowSum (1 - α) ((1 - α) / θ) (diamondD β θ α) k := by
  unfold diamondPsi diamondPowSum diamondD
  rw [diamond_rpow_mpk hα hk]
  have : k ^ (1 - α) * k ^ ((α - 1) * (-(1 - θ) / θ)) = k ^ ((1 - α) / θ) := by
    rw [← Real.rpow_add hk]; congr 1; field_simp; ring
  rw [← this]; ring

/-- `k + Dk^{(1−α+αθ)/θ} = k^α(k^{1−α} + Dk^{(1−α)/θ})`. -/
theorem diamond_phi_eq_mul {θ α D k : ℝ} (hθ : 0 < θ) (hk : 0 < k) :
    diamondPowSum 1 ((1 - α + α * θ) / θ) D k =
      k ^ α * diamondPowSum (1 - α) ((1 - α) / θ) D k := by
  unfold diamondPowSum
  have e1 : k ^ α * k ^ (1 - α) = k ^ (1 : ℝ) := by
    rw [← Real.rpow_add hk]; congr 1; ring
  have e2 : k ^ α * k ^ ((1 - α) / θ) = k ^ ((1 - α + α * θ) / θ) := by
    rw [← Real.rpow_add hk]; congr 1; field_simp; ring
  rw [mul_add, e1, ← e2]; ring

theorem diamond_q1_pos {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (1 - α + α * θ) / θ := by
  have : 0 < α * θ := mul_pos hα0 hθ
  exact div_pos (by linarith) hθ

theorem diamond_q2_pos {θ α : ℝ} (hθ : 0 < θ) (hα1 : α < 1) : 0 < (1 - α) / θ :=
  div_pos (by linarith) hθ

/-! ### The laws of motion -/

/-- Acemoglu, (9.13)–(9.14), MS p. 352: with CRRA saving the law of motion (9.8) is
`k(t + 1) = (f(k(t)) − k(t)f′(k(t)))/((1 + n)[1 + β^{−1/θ}f′(k(t + 1))^{−(1−θ)/θ}])`. -/
theorem equation_9_14 {β θ n : ℝ} {f fp : ℝ → ℝ} {k : ℕ → ℝ} :
    IsDiamondPath (diamondSaving β θ) f fp n k ↔
      ∀ t, 0 < k t ∧ k (t + 1) = (f (k t) - k t * fp (k t)) /
        ((1 + n) * (1 + β ^ (-1 / θ) * fp (k (t + 1)) ^ (-(1 - θ) / θ))) := by
  refine forall_congr' fun t => and_congr_right fun _ => ?_
  unfold diamondSaving diamondPsi
  rw [div_div, mul_comm (1 + n)]

/-- Acemoglu, (9.17), MS p. 352: the equilibrium law of motion with CRRA utility and
`f(k) = k^α`, written with the bracket `ψ(αk(t + 1)^{α−1})`. -/
def IsDiamondCRRAPath (β θ α n : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧
    k (t + 1) = (1 - α) * k t ^ α / ((1 + n) * diamondPsi β θ (α * k (t + 1) ^ (α - 1)))

/-- Acemoglu, (9.17), MS p. 352: with `f(k) = k^α` (Miao's `opCD 1 α`, `f′ = αk^{α−1}`) the
law (9.14) is (9.17). -/
theorem equation_9_17 {β θ α n : ℝ} {k : ℕ → ℝ} :
    IsDiamondPath (diamondSaving β θ) (opCD 1 α) (opCDfp 1 α) n k ↔
      IsDiamondCRRAPath β θ α n k := by
  refine forall_congr' fun t => ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  · have hw := op_cd_wage (A := 1) (α := α) h1
    unfold opWage at hw
    rw [hw] at h2
    refine h2.trans ?_
    unfold diamondSaving opCDfp
    simp only [one_mul, mul_one]
    rw [div_div, mul_comm (diamondPsi _ _ _)]
  · have hw := op_cd_wage (A := 1) (α := α) h1
    unfold opWage at hw
    rw [hw]
    refine h2.trans ?_
    unfold diamondSaving opCDfp
    simp only [one_mul, mul_one]
    rw [div_div, mul_comm (diamondPsi _ _ _)]

/-- The relation (9.17) between positive `k(t)` and `k(t + 1)` is
`k′ + Dk′^{(1−α+αθ)/θ} = ((1 − α)/(1 + n))k^α`. -/
theorem diamond_law_iff {β θ α n k k' : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα : 0 < α)
    (hn : 0 < 1 + n) (hk' : 0 < k') :
    k' = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k' ^ (α - 1))) ↔
      diamondPowSum 1 ((1 - α + α * θ) / θ) (diamondD β θ α) k' = (1 - α) / (1 + n) * k ^ α := by
  have hψ := diamondPsi_pos (θ := θ) hβ (mul_pos hα (Real.rpow_pos_of_pos hk' (α - 1)))
  rw [← diamond_phi_eq hθ hα hk', eq_div_iff (by positivity)]
  constructor <;> intro h
  · field_simp; linarith
  · field_simp at h; linarith

/-! ### Steady state: (9.15)–(9.16) -/

/-- Acemoglu, (9.15), MS p. 352: a positive `k*` is a steady state of (9.17) iff
`(1 + n)[1 + β^{−1/θ}(αk*^{α−1})^{(θ−1)/θ}] = (1 − α)k*^{α−1}`, iff
`k*^{1−α} + Dk*^{(1−α)/θ} = (1 − α)/(1 + n)`. -/
theorem equation_9_15 {β θ α n k : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα : 0 < α)
    (hn : 0 < 1 + n) (hk : 0 < k) :
    (k = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k ^ (α - 1))) ↔
      (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1)) ∧
    ((1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) ↔
      diamondPowSum (1 - α) ((1 - α) / θ) (diamondD β θ α) k = (1 - α) / (1 + n)) := by
  have hψ := diamondPsi_pos (θ := θ) hβ (mul_pos hα (Real.rpow_pos_of_pos hk (α - 1)))
  have hk1 : k ^ α = k * k ^ (α - 1) := op_rpow_eq_mul hk
  have hka := Real.rpow_pos_of_pos hk (α - 1)
  have hinv : k ^ (1 - α) * k ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hk, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
  have hkb := Real.rpow_pos_of_pos hk (1 - α)
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (by positivity), hk1]
    constructor <;> intro h
    · have : k * ((1 + n) * diamondPsi β θ (α * k ^ (α - 1)) - (1 - α) * k ^ (α - 1)) = 0 := by
        linarith
      have := (mul_eq_zero.1 this).resolve_left hk.ne'
      linarith
    · rw [h]; ring
  · rw [← diamond_h_eq hθ hα hk, eq_div_iff hn.ne']
    constructor <;> intro h
    · calc k ^ (1 - α) * diamondPsi β θ (α * k ^ (α - 1)) * (1 + n)
          = k ^ (1 - α) * ((1 + n) * diamondPsi β θ (α * k ^ (α - 1))) := by ring
        _ = 1 - α := by rw [h, ← mul_assoc, mul_comm (k ^ (1 - α)), mul_assoc, hinv, mul_one]
    · have : k ^ (1 - α) * ((1 + n) * diamondPsi β θ (α * k ^ (α - 1)) -
          (1 - α) * k ^ (α - 1)) = 0 := by
        have e : k ^ (1 - α) * ((1 - α) * k ^ (α - 1)) = 1 - α := by
          rw [mul_comm (1 - α), ← mul_assoc, hinv, one_mul]
        nlinarith
      have := (mul_eq_zero.1 this).resolve_left hkb.ne'
      linarith

/-- Acemoglu, (9.15), MS p. 352: there is exactly one positive solution `k*`. -/
theorem equation_9_15_unique {β θ α n : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) :
    ∃! k, 0 < k ∧ (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) := by
  obtain ⟨k, ⟨hk, hkv⟩, huniq⟩ := diamond_powSum_existsUnique (D := diamondD β θ α)
    (by linarith : (0 : ℝ) < 1 - α) (diamond_q2_pos hθ hα1) (diamondD_pos hβ hα0)
    (div_pos (by linarith : (0 : ℝ) < 1 - α) hn)
  refine ⟨k, ⟨hk, ((equation_9_15 hβ hθ hα0 hn hk).2).2 hkv⟩, fun k' ⟨hk', hk'v⟩ =>
    huniq k' ⟨hk', ((equation_9_15 hβ hθ hα0 hn hk').2).1 hk'v⟩⟩

/-- Acemoglu, (9.16), MS p. 352: in terms of `R* = αk*^{α−1}`, (9.15) reads
`(1 + n)[1 + β^{−1/θ}R*^{(θ−1)/θ}] = ((1 − α)/α)R*`. -/
theorem equation_9_16 {β θ α n k : ℝ} (hα : 0 < α) :
    (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) ↔
      (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) / α * (α * k ^ (α - 1)) := by
  rw [show (1 - α) / α * (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) by field_simp]

/-- `(1 + n)ψ(R) = ((1 − α)/α)R` iff, with `x = 1/R`, `x + β^{−1/θ}x^{1/θ} = (1 − α)/(α(1 + n))`. -/
theorem diamond_R_iff {β θ α n R : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hn : 0 < 1 + n)
    (hR : 0 < R) :
    (1 + n) * diamondPsi β θ R = (1 - α) / α * R ↔
      diamondPowSum 1 (1 / θ) (β ^ (-1 / θ)) R⁻¹ = (1 - α) / (α * (1 + n)) := by
  have e : R⁻¹ ^ (1 / θ) * R = R ^ (-(1 - θ) / θ) := by
    rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
    nth_rewrite 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR]; congr 1; field_simp; ring
  have hR1 : R⁻¹ ^ (1 : ℝ) * R = 1 := by rw [Real.rpow_one, inv_mul_cancel₀ hR.ne']
  set P := R⁻¹ ^ (1 : ℝ) + β ^ (-1 / θ) * R⁻¹ ^ (1 / θ) with hP
  have h2 : P * R = diamondPsi β θ R := by
    rw [hP, add_mul, hR1, mul_assoc, e]; rfl
  unfold diamondPowSum
  rw [← hP, ← h2]
  constructor <;> intro h
  · have h1 : (1 + n) * P = (1 - α) / α :=
      mul_right_cancel₀ hR.ne' (by rw [mul_assoc]; exact h)
    rw [← div_div, eq_div_iff hn.ne', mul_comm]; exact h1
  · rw [h]; field_simp

/-- Acemoglu, (9.16), MS p. 352: "(9.16) always has a unique solution": exactly one `R* > 0`. -/
theorem equation_9_16_unique {β θ α n : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) :
    ∃! R, 0 < R ∧ (1 + n) * diamondPsi β θ R = (1 - α) / α * R := by
  obtain ⟨x, ⟨hx, hxv⟩, huniq⟩ := diamond_powSum_existsUnique (p := 1) (q := 1 / θ)
    (D := β ^ (-1 / θ)) one_pos (div_pos one_pos hθ) (Real.rpow_pos_of_pos hβ _)
    (div_pos (by linarith : (0 : ℝ) < 1 - α) (mul_pos hα0 hn))
  refine ⟨x⁻¹, ⟨inv_pos.2 hx, (diamond_R_iff hθ hα0 hn (inv_pos.2 hx)).2 (by rwa [inv_inv])⟩,
    fun R ⟨hR, hRv⟩ => ?_⟩
  have := huniq R⁻¹ ⟨inv_pos.2 hR, (diamond_R_iff hθ hα0 hn hR).1 hRv⟩
  rw [← this, inv_inv]

/-! ### The map `k(t) ↦ k(t + 1)` -/

/-- Acemoglu, (9.17), MS p. 352: the left side `k′ψ(αk′^{α−1})` is strictly increasing in `k′`
(for every `θ > 0`), so (9.17) determines exactly one `k(t + 1) > 0` for each `k(t) > 0`. -/
theorem equation_9_17_map {β θ α n k : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) (hk : 0 < k) :
    StrictMonoOn (fun k' => k' * diamondPsi β θ (α * k' ^ (α - 1))) (Ioi 0) ∧
      ∃! k', 0 < k' ∧ k' = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k' ^ (α - 1))) := by
  have hq1 := diamond_q1_pos hθ hα0 hα1
  have hD := diamondD_pos hβ hα0 (θ := θ)
  refine ⟨fun x hx y hy hxy => ?_, ?_⟩
  · simp only
    rw [diamond_phi_eq hθ hα0 hx, diamond_phi_eq hθ hα0 hy]
    exact diamond_powSum_strictMonoOn one_pos hq1 hD (mem_Ici.2 (le_of_lt hx))
      (mem_Ici.2 (le_of_lt hy)) hxy
  · have hy : 0 < (1 - α) / (1 + n) * k ^ α :=
      mul_pos (div_pos (by linarith) hn) (Real.rpow_pos_of_pos hk _)
    obtain ⟨k', ⟨hk', hv⟩, hu⟩ := diamond_powSum_existsUnique one_pos hq1 hD hy
    exact ⟨k', ⟨hk', (diamond_law_iff hβ hθ hα0 hn hk').2 hv⟩, fun z ⟨hz, hzv⟩ =>
      hu z ⟨hz, (diamond_law_iff hβ hθ hα0 hn hz).1 hzv⟩⟩

/-- Acemoglu, (9.17): every `k(0) > 0` starts exactly one equilibrium path. -/
theorem equation_9_17_path {β θ α n k0 : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) (hk0 : 0 < k0) :
    ∃ k : ℕ → ℝ, k 0 = k0 ∧ IsDiamondCRRAPath β θ α n k ∧
      ∀ k' : ℕ → ℝ, k' 0 = k0 → IsDiamondCRRAPath β θ α n k' → k' = k := by
  have hex : ∀ x : ℝ, 0 < x → ∃ y, 0 < y ∧
      y = (1 - α) * x ^ α / ((1 + n) * diamondPsi β θ (α * y ^ (α - 1))) :=
    fun x hx => ((equation_9_17_map hβ hθ hα0 hα1 hn hx).2).exists
  classical
  set G : ℝ → ℝ := fun x => if hx : 0 < x then Classical.choose (hex x hx) else 1 with hG
  have hGspec : ∀ x, 0 < x → 0 < G x ∧
      G x = (1 - α) * x ^ α / ((1 + n) * diamondPsi β θ (α * G x ^ (α - 1))) := by
    intro x hx
    simp only [hG, dite_eq_left hx]
    exact Classical.choose_spec (hex x hx)
  set k : ℕ → ℝ := fun t => G^[t] k0 with hk
  have hks : ∀ t, k (t + 1) = G (k t) := fun t => by
    simp only [hk]; rw [Function.iterate_succ_apply']
  have hpos : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact (hGspec _ ih).1
  have hpath : IsDiamondCRRAPath β θ α n k := fun t =>
    ⟨hpos t, by rw [hks]; exact (hGspec _ (hpos t)).2⟩
  refine ⟨k, rfl, hpath, fun k' hk'0 hk' => ?_⟩
  funext t
  induction t with
  | zero => rw [hk'0]; rfl
  | succ t ih =>
    have hu := ((equation_9_17_map hβ hθ hα0 hα1 hn (hpos t)).2).unique
      (y₁ := k' (t + 1)) (y₂ := k (t + 1)) ⟨(hk' (t + 1)).1, by rw [← ih]; exact (hk' t).2⟩
      ⟨hpos (t + 1), (hpath t).2⟩
    exact hu

/-! ### Proposition 9.4 -/

/-- One step of (9.17) relative to the steady state: below `k*` capital rises but stays below,
above `k*` it falls but stays above, at `k*` it stays. -/
theorem diamond_step {β θ α n kstar k k' : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) (hks : 0 < kstar)
    (hstar : (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1))
    (hk : 0 < k) (hk' : 0 < k')
    (hlaw : k' = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k' ^ (α - 1)))) :
    (k < kstar → k < k' ∧ k' < kstar) ∧ (kstar < k → k' < k ∧ kstar < k') ∧
      (k = kstar → k' = kstar) := by
  set c := (1 - α) / (1 + n) with hc
  set D := diamondD β θ α
  have hq1 := diamond_q1_pos hθ hα0 hα1
  have hq2 := diamond_q2_pos hθ hα1
  have hD : 0 < D := diamondD_pos hβ hα0
  have hP := diamond_powSum_strictMonoOn (D := D) one_pos hq1 hD
  have hH := diamond_powSum_strictMonoOn (D := D) (by linarith : (0 : ℝ) < 1 - α) hq2 hD
  have hlaw' := (diamond_law_iff hβ hθ hα0 hn hk').1 hlaw
  have hHs : diamondPowSum (1 - α) ((1 - α) / θ) D kstar = c :=
    ((equation_9_15 hβ hθ hα0 hn hks).2).1 hstar
  have hPs : diamondPowSum 1 ((1 - α + α * θ) / θ) D kstar = c * kstar ^ α := by
    rw [diamond_phi_eq_mul hθ hks, hHs, mul_comm]
  have hPk : diamondPowSum 1 ((1 - α + α * θ) / θ) D k =
      k ^ α * diamondPowSum (1 - α) ((1 - α) / θ) D k := diamond_phi_eq_mul hθ hk
  have hc0 : 0 < c := div_pos (by linarith) hn
  have hka := Real.rpow_pos_of_pos hk α
  have mem : ∀ {x : ℝ}, 0 < x → x ∈ Ici (0 : ℝ) := fun hx => mem_Ici.2 hx.le
  refine ⟨fun hlt => ⟨?_, ?_⟩, fun hgt => ⟨?_, ?_⟩, fun heq => ?_⟩
  · have h1 : diamondPowSum (1 - α) ((1 - α) / θ) D k < c := by
      rw [← hHs]; exact hH (mem hk) (mem hks) hlt
    have : diamondPowSum 1 ((1 - α + α * θ) / θ) D k <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D k' := by
      rw [hPk, hlaw']; nlinarith
    exact (hP.lt_iff_lt (mem hk) (mem hk')).1 this
  · have : diamondPowSum 1 ((1 - α + α * θ) / θ) D k' <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D kstar := by
      rw [hlaw', hPs]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hk.le hlt hα0) hc0
    exact (hP.lt_iff_lt (mem hk') (mem hks)).1 this
  · have h1 : c < diamondPowSum (1 - α) ((1 - α) / θ) D k := by
      rw [← hHs]; exact hH (mem hks) (mem hk) hgt
    have : diamondPowSum 1 ((1 - α + α * θ) / θ) D k' <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D k := by
      rw [hPk, hlaw']; nlinarith
    exact (hP.lt_iff_lt (mem hk') (mem hk)).1 this
  · have : diamondPowSum 1 ((1 - α + α * θ) / θ) D kstar <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D k' := by
      rw [hlaw', hPs]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hks.le hgt hα0) hc0
    exact (hP.lt_iff_lt (mem hks) (mem hk')).1 this
  · subst heq
    exact hP.injOn (mem hk') (mem hk) (hlaw'.trans hPs.symm)

/-- A positive limit of a path of (9.17) is a steady state. -/
theorem diamond_limit_steady {β θ α n L : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < 1 + n) (hpath : IsDiamondCRRAPath β θ α n k)
    (hL : 0 < L) (hlim : Tendsto k atTop (𝓝 L)) :
    (1 + n) * diamondPsi β θ (α * L ^ (α - 1)) = (1 - α) * L ^ (α - 1) := by
  set D := diamondD β θ α
  have hq1 := diamond_q1_pos hθ hα0 hα1
  have hcontP := diamond_powSum_continuous (D := D) one_pos hq1
  have h1 : Tendsto (fun t => diamondPowSum 1 ((1 - α + α * θ) / θ) D (k (t + 1))) atTop
      (𝓝 (diamondPowSum 1 ((1 - α + α * θ) / θ) D L)) :=
    (hcontP.tendsto L).comp (hlim.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun t => (1 - α) / (1 + n) * k t ^ α) atTop
      (𝓝 ((1 - α) / (1 + n) * L ^ α)) :=
    ((Real.continuousAt_rpow_const L α (Or.inl hL.ne')).tendsto.comp hlim).const_mul _
  have heq : (fun t => diamondPowSum 1 ((1 - α + α * θ) / θ) D (k (t + 1))) =
      fun t => (1 - α) / (1 + n) * k t ^ α := by
    funext t
    exact (diamond_law_iff hβ hθ hα0 hn (hpath (t + 1)).1).1 (hpath t).2
  rw [heq] at h1
  have hP := tendsto_nhds_unique h1 h2
  rw [diamond_phi_eq_mul hθ hL] at hP
  have hka := Real.rpow_pos_of_pos hL α
  have hH : diamondPowSum (1 - α) ((1 - α) / θ) D L = (1 - α) / (1 + n) := by
    have := mul_left_cancel₀ hka.ne' (hP.trans (mul_comm _ _))
    exact this
  exact ((equation_9_15 hβ hθ hα0 hn hL).2).2 hH

/-- Acemoglu, Proposition 9.4 (monotone form), MS p. 353 and Figure 9.2: for every `θ > 0`
paths of (9.17) are monotone: from `k(0) < k*` capital rises strictly and stays below `k*`,
from `k(0) > k*` it falls strictly and stays above, from `k*` it stays at `k*`. -/
theorem proposition_9_4_monotone {β θ α n kstar : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < 1 + n) (hks : 0 < kstar)
    (hstar : (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1))
    (hpath : IsDiamondCRRAPath β θ α n k) :
    (k 0 < kstar → StrictMono k ∧ ∀ t, k t < kstar) ∧
      (kstar < k 0 → StrictAnti k ∧ ∀ t, kstar < k t) ∧ (k 0 = kstar → ∀ t, k t = kstar) := by
  have step := fun t => diamond_step hβ hθ hα0 hα1 hn hks hstar (hpath t).1 (hpath (t + 1)).1
    (hpath t).2
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · have hb : ∀ t, k t < kstar := by
      intro t
      induction t with
      | zero => exact h0
      | succ t ih => exact ((step t).1 ih).2
    exact ⟨strictMono_nat_of_lt_succ fun t => ((step t).1 (hb t)).1, hb⟩
  · have hb : ∀ t, kstar < k t := by
      intro t
      induction t with
      | zero => exact h0
      | succ t ih => exact ((step t).2.1 ih).2
    exact ⟨strictAnti_nat_of_succ_lt fun t => ((step t).2.1 (hb t)).1, hb⟩
  · intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact (step t).2.2 ih

/-- Acemoglu, Proposition 9.4, strengthened: for every `θ > 0` (not only `θ ≥ 1`) there is a
unique steady state `k* > 0` solving (9.15), and every equilibrium path (9.17) from
`k(0) > 0` converges to it. -/
theorem proposition_9_4_all_theta {β θ α n : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) :
    ∃ kstar, 0 < kstar ∧
      (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1) ∧
      (∀ k, 0 < k → (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) →
        k = kstar) ∧
      ∀ k : ℕ → ℝ, IsDiamondCRRAPath β θ α n k → Tendsto k atTop (𝓝 kstar) := by
  obtain ⟨kstar, ⟨hks, hstar⟩, huniq⟩ := equation_9_15_unique hβ hθ hα0 hα1 hn
  refine ⟨kstar, hks, hstar, fun k hk hkv => huniq k ⟨hk, hkv⟩, fun k hpath => ?_⟩
  obtain ⟨hlow, hhigh, heq⟩ := proposition_9_4_monotone hβ hθ hα0 hα1 hn hks hstar hpath
  have hlimit : ∀ L, 0 < L → Tendsto k atTop (𝓝 L) → L = kstar := fun L hL hlim =>
    huniq L ⟨hL, diamond_limit_steady hβ hθ hα0 hα1 hn hpath hL hlim⟩
  rcases lt_trichotomy (k 0) kstar with h | h | h
  · obtain ⟨hmono, hb⟩ := hlow h
    have hbdd : BddAbove (range k) := ⟨kstar, by rintro _ ⟨t, rfl⟩; exact (hb t).le⟩
    have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
    have hL : 0 < ⨆ t, k t := lt_of_lt_of_le (hpath 0).1 (le_ciSup hbdd 0)
    rwa [hlimit _ hL hlim] at hlim
  · have : k = fun _ => kstar := funext (heq h)
    rw [this]; exact tendsto_const_nhds
  · obtain ⟨hanti, hb⟩ := hhigh h
    have hbdd : BddBelow (range k) := ⟨kstar, by rintro _ ⟨t, rfl⟩; exact (hb t).le⟩
    have hlim := tendsto_atTop_ciInf hanti.antitone hbdd
    have hL : 0 < ⨅ t, k t := lt_of_lt_of_le hks (le_ciInf fun t => (hb t).le)
    rwa [hlimit _ hL hlim] at hlim

/-- Acemoglu, Proposition 9.4, MS p. 353: with two-period lives, Cobb–Douglas technology and
CRRA preferences there is a unique steady state `k*` given by (9.15), and for `θ ≥ 1` it is
globally stable: every equilibrium path from `k(0) > 0` converges to `k*`. -/
theorem proposition_9_4 {β θ α n : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ) (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < 1 + n) :
    ∃ kstar, 0 < kstar ∧
      (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1) ∧
      (∀ k, 0 < k → (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) →
        k = kstar) ∧
      ∀ k : ℕ → ℝ, IsDiamondCRRAPath β θ α n k → Tendsto k atTop (𝓝 kstar) :=
  proposition_9_4_all_theta hβ (by linarith) hα0 hα1 hn

/-- Acemoglu, Exercise 9.5, MS p. 377: prove Proposition 9.4 (`proposition_9_4`). -/
theorem exercise_9_5 {β θ α n : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ) (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < 1 + n) :
    ∃ kstar, 0 < kstar ∧
      (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1) ∧
      (∀ k, 0 < k → (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) →
        k = kstar) ∧
      ∀ k : ℕ → ℝ, IsDiamondCRRAPath β θ α n k → Tendsto k atTop (𝓝 kstar) :=
  proposition_9_4 hβ hθ hα0 hα1 hn

end Acemoglu.OverlappingGenerations
