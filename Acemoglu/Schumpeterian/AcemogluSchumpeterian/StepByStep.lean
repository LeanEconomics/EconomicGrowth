/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MWGMarketPower.BertrandCosts

/-!
# Step-by-step innovation (Acemoglu, §14.4)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4, MS pp. 539–552: two Bertrand duopolists
per industry, Cobb–Douglas aggregator, technology gap `n` with leader R&D `zₙ`, neck-and-neck R&D
`z₀` (by each firm), follower R&D `z₋₁`, IPR expiry rate `κ`, normalised values `vₙ = Vₙ/Y`,
labour share `ω = w/Y`, R&D cost `ωG(z)`.

Static block: `equation_14_77`, `exercise_14_27` (= (14.78), the limit price `w/q₋ᵢ`, as a Nash
equilibrium of MWG's `bcGame` with ties to the leader), `equation_14_79`, `equation_14_85`,
`equation_14_86`, `exercise_14_28` (= (14.91)), `equation_14_94` ((14.92) normalised by `Y`).
R&D technology: `equation_14_80_printed_false`, `equation_14_80_concavity_printed_false`
(assumptions on `Φ` inconsistent), `equation_14_81` (`G = Φ⁻¹` strictly convex),
`equation_14_97_concave_printed_false` ("`G` strictly concave", p. 546, is false).

Steady-state Markov perfect equilibrium: `stepByStep_IsValueSystem` ((14.94)–(14.99)),
`stepByStep_IsStationaryDist` ((14.100)–(14.101)), `stepByStep_LabourClears` ((14.103)),
`stepByStep_growthRate` ((14.104)), `definition_14_1`.

* Policies: `equation_14_97` (interior first-order condition), `stepByStep_policy_mono`
  (monotone comparative statics), `stepByStep_policy_unique`.
* Proposition 14.10: `proposition_14_10`. Proposition 14.11: `proposition_14_11`,
  `proposition_14_11_bound` (`vₙ ≤ 1/ρ`). Proposition 14.12 / Exercise 14.29:
  `proposition_14_12`, `exercise_14_29`. Proposition 14.13: `proposition_14_13`,
  `proposition_14_13_neck_strict`; Exercise 14.30 corrected: `exercise_14_30`
  (`z₁ ≤ z₀`, strict iff `z₀ > 0`), `exercise_14_30_printed_false`.
* Stationary distribution (programme decision 6 (ii)): `equation_14_102` (corrected:
  `2z₀μ₀ = (1 − μ₀)(z₋₁ + κ)`), `equation_14_102_printed_false`,
  `stepByStep_stationaryDist_existsUnique` (explicit recursive solution, finite support).
* Existence (programme decision 6 (iii), cited from Acemoglu–Akcigit):
  `stepByStep_SteadyStateExists`
  with the solved instances `stepByStep_instance_positive` (`g = log 2/15 > 0`) and
  `stepByStep_instance_zero` (no R&D, `g = 0`).
* Exercise 14.31: `exercise_14_31_printed_false`, `exercise_14_31_1`, `exercise_14_31_1_instance`,
  `exercise_14_31_2`. Exercise 14.33(2)(a): `exercise_14_33_2a_limit`,
  `exercise_14_33_2a_expected`.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset
open MWG.MarketPower MWG.NoncooperativeGames MWG.SimultaneousMoveGames

section StepByStep

/-! ### Static equilibrium in an industry: (14.75)–(14.91) -/

/-- Acemoglu (14.77), MS p. 541: with `y = q l`, the cost `w y/q` of output `y` has marginal cost
`w/q`. -/
theorem equation_14_77 (w q y : ℝ) : HasDerivAt (fun y => w * (y / q)) (w / q) y := by
  exact (((hasDerivAt_id y).div_const q).const_mul w).congr_deriv (by ring)

/-- The unit-elastic Cobb–Douglas demand (14.75), MS p. 541: `y = Y/p` at positive prices. -/
noncomputable def stepByStep_demand (Y p : ℝ) : ℝ := if 0 < p then Y / p else 0

/-- Leader's profit from selling the whole market at `p ≤ c₂` is at most its profit at `c₂`,
strictly so for `p ≠ c₂` (profit `Y(1 − c₁/p)` is increasing in `p`). -/
theorem stepByStep_leader_best {Y c₁ c₂ p : ℝ} (hY : 0 < Y) (hc₁ : 0 < c₁) (h12 : c₁ < c₂)
    (hp : p ≠ c₂) :
    bcTieProfit₁ (stepByStep_demand Y) c₁ p c₂ < bcTieProfit₁ (stepByStep_demand Y) c₁ c₂ c₂ := by
  have hc₂ : 0 < c₂ := by linarith
  have hrhs : bcTieProfit₁ (stepByStep_demand Y) c₁ c₂ c₂ = (c₂ - c₁) * (Y / c₂) := by
    simp [bcTieProfit₁, stepByStep_demand, hc₂]
  have hpos : 0 < (c₂ - c₁) * (Y / c₂) := mul_pos (by linarith) (div_pos hY hc₂)
  rw [hrhs]
  unfold bcTieProfit₁ stepByStep_demand
  by_cases hle : p ≤ c₂
  · rw [ite_eq_left hle]
    by_cases hp0 : 0 < p
    · rw [ite_eq_left hp0]
      have hlt : p < c₂ := lt_of_le_of_ne hle hp
      have : (p - c₁) * (Y / p) = Y - c₁ * Y / p := by field_simp
      have h2 : (c₂ - c₁) * (Y / c₂) = Y - c₁ * Y / c₂ := by field_simp
      rw [this, h2]
      have : c₁ * Y / c₂ < c₁ * Y / p := div_lt_div_of_pos_left (by positivity) hp0 hlt
      linarith
    · rw [ite_eq_right hp0, mul_zero]; exact hpos
  · rw [ite_eq_right hle, mul_zero]; exact hpos

/-- Acemoglu (14.78), Exercise 14.27, MS pp. 542, 561: with marginal costs `c₁ = w/qᵢ < c₂ = w/q₋ᵢ`
and ties resolved in favour of the leader, both firms pricing at the follower's marginal cost
`w/q₋ᵢ` is a Nash equilibrium of the Bertrand game (MWG's `bcGame`), and it is the leader's unique
best reply to the follower's price `w/q₋ᵢ`. -/
theorem exercise_14_27 {w qL qF Y : ℝ} (hw : 0 < w) (hqF : 0 < qF) (hq : qF < qL) (hY : 0 < Y) :
    IsNashEquilibrium (bcGame ℝ (bcTieProfit₁ (stepByStep_demand Y) (w / qL))
        (bcTieProfit₂ (stepByStep_demand Y) (w / qF))) ![w / qF, w / qF] ∧
      ∀ p, p ≠ w / qF → bcTieProfit₁ (stepByStep_demand Y) (w / qL) p (w / qF) <
        bcTieProfit₁ (stepByStep_demand Y) (w / qL) (w / qF) (w / qF) := by
  have hqL : 0 < qL := by linarith
  have hc₁ : 0 < w / qL := div_pos hw hqL
  have h12 : w / qL < w / qF := div_lt_div_of_pos_left hw hqF hq
  refine ⟨(bcGame_nash_iff _ _ _ _).2 ⟨fun s => ?_, fun s => ?_⟩,
    fun p hp => stepByStep_leader_best hY hc₁ h12 hp⟩
  · rcases eq_or_ne s (w / qF) with rfl | hs
    · exact le_rfl
    · exact (stepByStep_leader_best hY hc₁ h12 hs).le
  · unfold bcTieProfit₂ stepByStep_demand
    simp only [sub_self, zero_mul]
    split_ifs with h1 h2
    · have : 0 < s := h2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_pos hY this).le
    · simp
    · simp

/-- Acemoglu (14.79), MS p. 542: at the limit price `p = w/q₋ᵢ` the demand `Y/p` is
`q₋ᵢY/w`. -/
theorem equation_14_79 {w qF Y : ℝ} (hw : 0 < w) (hqF : 0 < qF) :
    stepByStep_demand Y (w / qF) = qF * Y / w := by
  rw [stepByStep_demand, ite_eq_left (div_pos hw hqF)]; field_simp

/-- Acemoglu (14.85), MS p. 543: with `qᵢ = lam^{nᵢ}`, `q₋ᵢ = lam^{n₋ᵢ}`, operating profit
`(w/q₋ᵢ − w/qᵢ)·Y/(w/q₋ᵢ) = (1 − lam^{−n})Y`, `n = nᵢ − n₋ᵢ`. -/
theorem equation_14_85 {lam w Y : ℝ} (hlam : 0 < lam) (hw : 0 < w) (ni nf : ℤ) :
    (w / lam ^ nf - w / lam ^ ni) * (Y / (w / lam ^ nf)) = (1 - lam ^ (-(ni - nf))) * Y := by
  have h1 : lam ^ ni ≠ 0 := zpow_ne_zero _ hlam.ne'
  have h2 : lam ^ nf ≠ 0 := zpow_ne_zero _ hlam.ne'
  rw [neg_sub, zpow_sub₀ hlam.ne']
  field_simp

/-- Acemoglu (14.86), MS p. 545: production labour of the leader, `l = y/qᵢ = lam^{−n}Y/w`. -/
theorem equation_14_86 {lam w Y : ℝ} (hlam : 0 < lam) (hw : 0 < w) (ni nf : ℤ) :
    (lam ^ nf * Y / w) / lam ^ ni = lam ^ (-(ni - nf)) * Y / w := by
  have h1 : lam ^ ni ≠ 0 := zpow_ne_zero _ hlam.ne'
  rw [neg_sub, zpow_sub₀ hlam.ne']
  field_simp

/-- Acemoglu (14.91), Exercise 14.28, MS pp. 546, 561, for finitely many industry types `j` with
weights `μⱼ` (`∑ μⱼ = 1`), leader quality `qⱼ` and gap `nⱼ`: if
`ln Y = ∑ μⱼ ln(qⱼ lⱼ)` with `lⱼ = lam^{−nⱼ}Y/w` (14.86), then `w = Q·lam^{−∑ μⱼnⱼ}`, where
`ln Q = ∑ μⱼ ln qⱼ` (14.90). -/
theorem exercise_14_28 {ι : Type*} (s : Finset ι) (μ q n : ι → ℝ) {lam w Y : ℝ}
    (hlam : 0 < lam) (hw : 0 < w) (hY : 0 < Y) (hq : ∀ j ∈ s, 0 < q j)
    (hμ : ∑ j ∈ s, μ j = 1)
    (hlnY : log Y = ∑ j ∈ s, μ j * log (q j * (lam ^ (-(n j)) * Y / w))) :
    w = exp (∑ j ∈ s, μ j * log (q j)) * lam ^ (-(∑ j ∈ s, μ j * n j)) := by
  have hexp : ∀ j ∈ s, μ j * log (q j * (lam ^ (-(n j)) * Y / w)) =
      μ j * log (q j) + μ j * (log Y - log w) - μ j * n j * log lam := by
    intro j hj
    have hqj := hq j hj
    rw [log_mul hqj.ne' (by positivity), log_div (by positivity) hw.ne',
      log_mul (by positivity) hY.ne', log_rpow hlam (-(n j))]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hμ, one_mul] at hlnY
  have hlw : log w = ∑ j ∈ s, μ j * log (q j) + log lam * -(∑ j ∈ s, μ j * n j) := by linarith
  rw [rpow_def_of_pos hlam, ← exp_add, ← hlw, exp_log hw]

/-- Acemoglu (14.92)–(14.94), MS p. 546: with `Vₙ = vₙY`, `V̇ₙ = g vₙY`, `r = g + ρ`, profit
`πₙY` and wage `ωY`, the HJB equation (14.92) at a given R&D level `z` is equivalent to its
normalised form (14.94); so the two maximisation problems coincide. -/
theorem equation_14_94 {Y g ρ v vnext v0 ω pr c z Gz : ℝ} (hY : 0 < Y) :
    ((g + ρ) * (v * Y) - g * (v * Y) =
        pr * Y - ω * Y * Gz + z * (vnext * Y - v * Y) + c * (v0 * Y - v * Y)) ↔
      ρ * v = pr - ω * Gz + z * (vnext - v) + c * (v0 - v) := by
  have e1 : (g + ρ) * (v * Y) - g * (v * Y) = Y * (ρ * v) := by ring
  have e2 : pr * Y - ω * Y * Gz + z * (vnext * Y - v * Y) + c * (v0 * Y - v * Y) =
      Y * (pr - ω * Gz + z * (vnext - v) + c * (v0 - v)) := by ring
  rw [e1, e2]
  exact mul_right_inj' hY.ne'

/-! ### The R&D technology (14.80)–(14.81) -/

/-- Acemoglu (14.80), MS p. 542: the printed assumptions `Φ′ > 0` everywhere and `Φ′(h) = 0` for
`h ≥ h̄` are inconsistent. -/
theorem equation_14_80_printed_false :
    ¬ ∃ (Φ : ℝ → ℝ) (hbar : ℝ), 0 < hbar ∧ (∀ h, 0 < deriv Φ h) ∧ ∀ h, hbar ≤ h → deriv Φ h = 0 :=
  fun ⟨_, hbar, _, hpos, hzero⟩ => (hpos hbar).ne' (hzero hbar le_rfl)

/-- Acemoglu (14.80), MS p. 542: `Φ″ < 0` everywhere is also inconsistent with `Φ′ = 0` on
`[h̄, ∞)` (there `Φ′` is constant, so `Φ″ = 0`). -/
theorem equation_14_80_concavity_printed_false :
    ¬ ∃ (Φ : ℝ → ℝ) (hbar : ℝ), (∀ h, deriv (deriv Φ) h < 0) ∧
      ∀ h, hbar ≤ h → deriv Φ h = 0 := by
  rintro ⟨Φ, hbar, hneg, hzero⟩
  have hev : deriv Φ =ᶠ[𝓝 (hbar + 1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (by linarith : hbar < hbar + 1)] with h hh
    exact hzero h hh.le
  have := hneg (hbar + 1)
  rw [hev.deriv_eq, deriv_const] at this
  exact lt_irrefl _ this

/-- Acemoglu (14.81), MS p. 542: if `Φ` is strictly increasing and strictly concave on `[0, ∞)`,
its inverse `G` (on a convex set `T` of innovation rates) is strictly convex. -/
theorem equation_14_81 {Φ G : ℝ → ℝ} {T : Set ℝ} (hT : Convex ℝ T)
    (hmono : StrictMonoOn Φ (Ici 0)) (hconc : StrictConcaveOn ℝ (Ici 0) Φ)
    (hG : ∀ z ∈ T, 0 ≤ G z ∧ Φ (G z) = z) : StrictConvexOn ℝ T G := by
  refine ⟨hT, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab => ?_⟩
  obtain ⟨h₁, e₁⟩ := hG z₁ hz₁
  obtain ⟨h₂, e₂⟩ := hG z₂ hz₂
  have hne' : G z₁ ≠ G z₂ := fun h => hne (by rw [← e₁, ← e₂, h])
  have hc := hconc.2 (mem_Ici.2 h₁) (mem_Ici.2 h₂) hne' ha hb hab
  have hz : a • z₁ + b • z₂ ∈ T := hT hz₁ hz₂ ha.le hb.le hab
  obtain ⟨h₃, e₃⟩ := hG _ hz
  simp only [smul_eq_mul] at hc hz h₃ e₃ ⊢
  rw [e₁, e₂] at hc
  have hmem : a * G z₁ + b * G z₂ ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
  rw [← e₃] at hc
  exact (hmono.lt_iff_lt (mem_Ici.2 h₃) hmem).1 hc

/-- Acemoglu, MS p. 546: "since `G` is ... strictly concave" is false. For `Φ = √·` (strictly
increasing, strictly concave on `[0, ∞)`), the inverse `G(z) = z²` is strictly convex by
`equation_14_81`, hence not strictly concave. -/
theorem equation_14_97_concave_printed_false :
    StrictConvexOn ℝ (Ici 0) (fun z : ℝ => z ^ 2) ∧
      ¬ StrictConcaveOn ℝ (Ici 0) (fun z : ℝ => z ^ 2) := by
  have hconv : StrictConvexOn ℝ (Ici 0) (fun z : ℝ => z ^ 2) :=
    equation_14_81 (convex_Ici 0) (fun x hx y _ hxy => sqrt_lt_sqrt hx hxy) strictConcaveOn_sqrt
      (fun z hz => ⟨sq_nonneg z, sqrt_sq hz⟩)
  refine ⟨hconv, fun hcc => ?_⟩
  have h1 := hconv.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 zero_le_one) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hcc.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 zero_le_one) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  linarith

/-! ### The steady-state value system (14.94)–(14.99) -/

/-- Normalised operating profit of a leader `n` steps ahead, `1 − lam^{−n}` (14.85). -/
noncomputable def stepByStep_profit (lam : ℝ) (n : ℕ) : ℝ := 1 - (lam ^ n)⁻¹

theorem stepByStep_profit_nonneg {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) :
    0 ≤ stepByStep_profit lam n :=
  sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hlam))

theorem stepByStep_profit_le_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    stepByStep_profit lam n ≤ 1 := by
  unfold stepByStep_profit; have := inv_nonneg.2 (pow_pos hlam n).le; linarith

theorem stepByStep_profit_zero (lam : ℝ) : stepByStep_profit lam 0 = 0 := by
  simp [stepByStep_profit]

theorem stepByStep_profit_succ (lam : ℝ) (n : ℕ) :
    stepByStep_profit lam (n + 1) - stepByStep_profit lam n = (lam ^ n)⁻¹ * (1 - lam⁻¹) := by
  unfold stepByStep_profit
  rw [pow_succ, mul_inv]; ring

theorem stepByStep_profit_second (lam : ℝ) (n : ℕ) :
    stepByStep_profit lam (n + 2) - 2 * stepByStep_profit lam (n + 1) + stepByStep_profit lam n =
      -((lam ^ n)⁻¹ * (1 - lam⁻¹) ^ 2) := by
  unfold stepByStep_profit
  rw [pow_succ, pow_succ, mul_inv, mul_inv]; ring

theorem stepByStep_profit_lt {lam : ℝ} (hlam : 1 < lam) (n : ℕ) :
    stepByStep_profit lam n < stepByStep_profit lam (n + 1) := by
  have h := stepByStep_profit_succ lam n
  have h1 : 0 < (lam ^ n)⁻¹ := inv_pos.2 (pow_pos (by linarith) n)
  have h2 : 0 < 1 - lam⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)
  nlinarith [mul_pos h1 h2]

/-- The right side of (14.94), MS p. 546, for a leader `n ≥ 1` steps ahead choosing `z`, with
`c = z₋₁* + κ` the rate at which the follower catches up. -/
noncomputable def stepByStep_leaderObj (lam ω c : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    ℝ :=
  stepByStep_profit lam n - ω * G z + z * (v (n + 1) - v n) + c * (v 0 - v n)

/-- The right side of (14.95), MS p. 546, for a neck-and-neck firm choosing `z` when its rival
chooses `z0`. -/
def stepByStep_neckObj (ω : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (vm1 z0 z : ℝ) : ℝ :=
  -(ω * G z) + z * (v 1 - v 0) + z0 * (vm1 - v 0)

/-- The right side of (14.96), MS p. 547, for a follower choosing `z`. -/
def stepByStep_followerObj (ω κ : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (vm1 z : ℝ) : ℝ :=
  -(ω * G z) + (z + κ) * (v 0 - vm1)

/-- `z ≥ 0` maximises `F` over `[0, ∞)`. -/
def stepByStep_IsMax (F : ℝ → ℝ) (z : ℝ) : Prop := 0 ≤ z ∧ ∀ z', 0 ≤ z' → F z' ≤ F z

/-- Acemoglu (14.94)–(14.99), MS pp. 546–547: the normalised values `v` (`vₙ`, `n ≥ 0`) and
`vm1` (`v₋₁`) satisfy the Bellman equations, the maxima being attained at the equilibrium
policies `z` (`zₙ`, with `z 0` the neck-and-neck rate) and `zm1` (`z₋₁`). -/
def stepByStep_IsValueSystem (lam ρ κ ω : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ)
    (zm1 : ℝ) : Prop :=
  (∀ n, 1 ≤ n → ρ * v n = stepByStep_leaderObj lam ω (zm1 + κ) G v n (z n) ∧
      stepByStep_IsMax (stepByStep_leaderObj lam ω (zm1 + κ) G v n) (z n)) ∧
  ρ * v 0 = stepByStep_neckObj ω G v vm1 (z 0) (z 0) ∧
  stepByStep_IsMax (stepByStep_neckObj ω G v vm1 (z 0)) (z 0) ∧
  ρ * vm1 = stepByStep_followerObj ω κ G v vm1 zm1 ∧
  stepByStep_IsMax (stepByStep_followerObj ω κ G v vm1) zm1

/-! ### Optimal R&D policies (14.97)–(14.99) -/

/-- Acemoglu (14.97)–(14.99), MS p. 547: at a positive optimal R&D rate the first-order
condition `ωG′(z) = Δv` holds (for objectives `K + zΔ − ωG(z)`). -/
theorem equation_14_97 {G F : ℝ → ℝ} {K Δ ω z d : ℝ} (hF : ∀ x, F x = K + x * Δ - ω * G x)
    (hz : stepByStep_IsMax F z) (hpos : 0 < z) (hd : HasDerivAt G d z) : Δ = ω * d := by
  have hmax : IsLocalMax F z :=
    Filter.eventually_of_mem (Ioi_mem_nhds hpos) (fun x hx => hz.2 x (le_of_lt hx))
  have hFd : HasDerivAt F (Δ - ω * d) z := by
    have h : HasDerivAt (fun x => K + x * Δ - ω * G x) (Δ - ω * d) z :=
      ((((hasDerivAt_id z).mul_const Δ).const_add K).sub (hd.const_mul ω)).congr_deriv (by ring)
    have hfun : F = fun x => K + x * Δ - ω * G x := funext fun x => hF x
    rw [hfun]; exact h
  have := hmax.hasDerivAt_eq_zero hFd
  linarith

/-- Monotone comparative statics of R&D (MS p. 547: "innovation rates are increasing in the
incremental value"): maximisers of `K + zΔ − ωG(z)` and `K′ + zΔ′ − ωG(z)` with `Δ < Δ′` satisfy
`z ≤ z′`. -/
theorem stepByStep_policy_mono {G F F' : ℝ → ℝ} {K K' Δ Δ' ω z z' : ℝ}
    (hF : ∀ x, F x = K + x * Δ - ω * G x) (hF' : ∀ x, F' x = K' + x * Δ' - ω * G x)
    (hz : stepByStep_IsMax F z) (hz' : stepByStep_IsMax F' z') (h : Δ < Δ') : z ≤ z' := by
  have h1 := hz.2 z' hz'.1
  have h2 := hz'.2 z hz.1
  rw [hF, hF] at h1
  rw [hF', hF'] at h2
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h)]

/-- With `G` strictly convex and `ω > 0`, the optimal R&D rate for a given increment `Δ` is
unique (objectives that differ by a constant). -/
theorem stepByStep_policy_unique {G F F' : ℝ → ℝ} {K K' Δ ω z z' : ℝ}
    (hconv : StrictConvexOn ℝ (Ici 0) G) (hω : 0 < ω)
    (hF : ∀ x, F x = K + x * Δ - ω * G x) (hF' : ∀ x, F' x = K' + x * Δ - ω * G x)
    (hz : stepByStep_IsMax F z) (hz' : stepByStep_IsMax F' z') : z = z' := by
  by_contra hne
  have h1 := hz.2 z' hz'.1
  have h2 := hz'.2 z hz.1
  rw [hF, hF] at h1
  rw [hF', hF'] at h2
  have hm := hz.2 ((1 / 2) * z + (1 / 2) * z') (by linarith [hz.1, hz'.1])
  have hc := hconv.2 (mem_Ici.2 hz.1) (mem_Ici.2 hz'.1) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [hF, hF] at hm
  nlinarith [mul_lt_mul_of_pos_left hc hω]

/-! ### Proposition 14.11 -/

/-- Acemoglu, Proposition 14.11, MS p. 549, first step: values are nonnegative (each firm can
choose `z = 0`). -/
theorem stepByStep_values_nonneg {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 ≤ lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hG0 : G 0 = 0)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) :
    0 ≤ v 0 ∧ 0 ≤ vm1 ∧ ∀ n, 0 ≤ v n := by
  obtain ⟨hL, hN, hNm, hF, hFm⟩ := hV
  have hz0 := hNm.1
  have hzm1 := hFm.1
  have hn0 := hNm.2 0 le_rfl
  have hf0 := hFm.2 0 le_rfl
  rw [← hN] at hn0
  rw [← hF] at hf0
  simp only [stepByStep_neckObj, stepByStep_followerObj, hG0, mul_zero, neg_zero, zero_mul,
    zero_add] at hn0 hf0
  have hv0 : 0 ≤ v 0 := by
    by_contra h
    push Not at h
    have hlt : v 0 < vm1 := by nlinarith
    nlinarith [mul_nonneg hz0 (sub_nonneg.2 hlt.le)]
  have hvm1 : 0 ≤ vm1 := by nlinarith
  refine ⟨hv0, hvm1, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hv0
  have h := (hL n hn).2.2 0 le_rfl
  rw [← (hL n hn).1] at h
  simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h
  have hp := stepByStep_profit_nonneg hlam n
  nlinarith [mul_nonneg (add_nonneg hzm1 hκ) hv0]

/-- Acemoglu, Proposition 14.11, MS pp. 549–550: `v₋₁ ≤ v₀`, `v₀ ≥ 0`, `v₋₁ ≥ 0` and `(vₙ)_{n≥0}`
is strictly increasing; if the values are bounded (finite net present values) they converge to
some `v∞ > 0` from below. -/
theorem proposition_14_11 {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 ≤ ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) :
    0 ≤ v 0 ∧ 0 ≤ vm1 ∧ vm1 ≤ v 0 ∧ StrictMono v ∧
      (BddAbove (range v) → ∃ vinf, 0 < vinf ∧ Tendsto v atTop (𝓝 vinf) ∧ ∀ n, v n < vinf) := by
  obtain ⟨hv0, hvm1, hvn⟩ := stepByStep_values_nonneg hlam.le hρ hκ hG0 hV
  obtain ⟨hL, hN, hNm, hF, hFm⟩ := hV
  have hz0 := hNm.1
  have hzm1 := hFm.1
  have hc : 0 ≤ zm1 + κ := add_nonneg hzm1 hκ
  -- `v₋₁ ≤ v₀`
  have hfv : vm1 ≤ v 0 := by
    by_contra h
    push Not at h
    have : ρ * vm1 ≤ 0 := by
      rw [hF, stepByStep_followerObj]
      nlinarith [hGnn zm1 hzm1, mul_nonneg hω (hGnn zm1 hzm1),
        mul_nonneg (add_nonneg hzm1 hκ) (sub_nonneg.2 h.le)]
    nlinarith
  -- `v₀ < v₁`
  have h01 : v 0 < v 1 := by
    by_contra h
    push Not at h
    have h1 := (hL 1 le_rfl).2.2 0 le_rfl
    rw [← (hL 1 le_rfl).1] at h1
    simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h1
    have hp1 : 0 < stepByStep_profit lam 1 := by
      have := stepByStep_profit_lt hlam 0; rwa [stepByStep_profit_zero] at this
    have hρv0 : stepByStep_profit lam 1 ≤ ρ * v 0 := by nlinarith [mul_nonneg hc (sub_nonneg.2 h)]
    have : ρ * v 0 ≤ 0 := by
      rw [hN, stepByStep_neckObj]
      nlinarith [mul_nonneg hω (hGnn _ hz0), mul_nonneg hz0 (sub_nonneg.2 h),
        mul_nonneg hz0 (sub_nonneg.2 hfv)]
    linarith
  -- `vₙ < vₙ₊₁` for `n ≥ 1`
  have hstep : ∀ n, 1 ≤ n → v n < v (n + 1) := by
    intro n hn
    by_contra h
    push Not at h
    have he := (hL n hn).1
    have hzn := (hL n hn).2.1
    have h1 := (hL (n + 1) (by omega)).2.2 0 le_rfl
    rw [← (hL (n + 1) (by omega)).1] at h1
    simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h1
    rw [stepByStep_leaderObj] at he
    have hp := stepByStep_profit_lt hlam n
    nlinarith [mul_nonneg hω (hGnn _ hzn), mul_nonneg hzn (sub_nonneg.2 h)]
  have hmono : StrictMono v := strictMono_nat_of_lt_succ fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h01
    · exact hstep n hn
  refine ⟨hv0, hvm1, hfv, hmono, fun hbdd => ?_⟩
  refine ⟨⨆ n, v n, lt_of_lt_of_le (lt_of_le_of_lt hv0 h01) (le_ciSup hbdd 1),
    tendsto_atTop_ciSup hmono.monotone hbdd, fun n => ?_⟩
  exact lt_of_lt_of_le (hmono (Nat.lt_succ_self n)) (le_ciSup hbdd (n + 1))

/-- Increments of a bounded increasing value sequence vanish: `vₙ₊₁ − vₙ → 0`. -/
theorem stepByStep_increments_tendsto {v : ℕ → ℝ} (hmono : Monotone v)
    (hbdd : BddAbove (range v)) : Tendsto (fun n => v (n + 1) - v n) atTop (𝓝 0) := by
  have h := tendsto_atTop_ciSup hmono hbdd
  have h1 : Tendsto (fun n => v (n + 1)) atTop (𝓝 (⨆ n, v n)) := (tendsto_add_atTop_iff_nat 1).2 h
  simpa using h1.sub h

/-! ### Proposition 14.12 -/

/-- Acemoglu, Proposition 14.12 (Exercise 14.29), MS p. 550: there is `n* ≥ 1` with `zₙ = 0` for
all `n ≥ n*`. Hypotheses: `ω > 0` and `G(z) ≥ γz` with `γ > 0` (from `G(0) = 0`, `G′(0) > 0` and
convexity); bounded values. Proof: `vₙ₊₁ − vₙ → 0`, while `zₙ > 0` forces `vₙ₊₁ − vₙ ≥ ωγ`. -/
theorem proposition_14_12 {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    ∃ nstar, 1 ≤ nstar ∧ ∀ n, nstar ≤ n → z n = 0 := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨-, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hD := stepByStep_increments_tendsto hmono.monotone hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds (mul_pos hω hγ)))
  refine ⟨N + 1, by omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨-, hzn, hmax⟩ := hV.1 n hn1
  have h0 := hmax 0 le_rfl
  simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h0
  have hlt := hN n (by omega)
  by_contra hne
  have hpos : 0 < z n := lt_of_le_of_ne hzn (Ne.symm hne)
  have := hGγ (z n) hzn
  nlinarith [mul_lt_mul_of_pos_left hlt hpos, mul_le_mul_of_nonneg_left this hω.le]

/-- Acemoglu, Exercise 14.29, MS p. 561: prove Proposition 14.12. -/
theorem exercise_14_29 {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    ∃ nstar, 1 ≤ nstar ∧ ∀ n, nstar ≤ n → z n = 0 :=
  proposition_14_12 hlam hρ hκ hω hγ hG0 hGγ hV hbdd

/-- Acemoglu, Proposition 14.11, MS p. 549, the bound: `vₙ ≤ 1/ρ` for all `n` and the limit
`v∞ ∈ (0, 1/ρ]` (flow profits are below one). -/
theorem proposition_14_11_bound {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    (∀ n, v n ≤ 1 / ρ) ∧ 0 < ⨆ n, v n ∧ ⨆ n, v n ≤ 1 / ρ := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨hv0, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  obtain ⟨nstar, hns, hz⟩ := proposition_14_12 hlam hρ hκ hω hγ hG0 hGγ hV hbdd
  have hzm1 := hV.2.2.2.2.1
  have htail : ∀ n, nstar ≤ n → v n ≤ 1 / ρ := by
    intro n hn
    have he := (hV.1 n (by omega)).1
    rw [stepByStep_leaderObj, hz n hn, hG0] at he
    have hp := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam) n
    have h0n : v 0 ≤ v n := hmono.monotone (Nat.zero_le n)
    rw [le_div_iff₀ hρ]
    nlinarith [mul_nonneg (add_nonneg hzm1 hκ) (sub_nonneg.2 h0n)]
  have hall : ∀ n, v n ≤ 1 / ρ := fun n =>
    le_trans (hmono.monotone (Nat.le_add_right n nstar)) (htail _ (by omega))
  refine ⟨hall, ?_, ciSup_le hall⟩
  exact lt_of_lt_of_le (lt_of_le_of_lt hv0 (hmono Nat.zero_lt_one)) (le_ciSup hbdd 1)

/-! ### Proposition 14.13 -/

/-- The second-difference inequality in the proof of Proposition 14.13, MS p. 551, for `m ≥ 1`
(states `m, m+1, m+2` are all leader states, so (14.108) applies); with `Dₙ = vₙ₊₁ − vₙ` and
`ρ̄ = ρ + z₋₁ + κ`: `(ρ̄ + zₘ)(Dₘ₊₁ − Dₘ) ≤ −lam^{−m}(1 − lam⁻¹)² + zₘ₊₂(Dₘ₊₂ − Dₘ₊₁)`. -/
theorem stepByStep_second_diff {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ}
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) {m : ℕ} (hm : 1 ≤ m) :
    (ρ + (zm1 + κ) + z m) * ((v (m + 2) - v (m + 1)) - (v (m + 1) - v m)) ≤
      -((lam ^ m)⁻¹ * (1 - lam⁻¹) ^ 2) +
        z (m + 2) * ((v (m + 3) - v (m + 2)) - (v (m + 2) - v (m + 1))) := by
  have e2 := (hV.1 (m + 2) (by omega)).1
  have i1 := (hV.1 (m + 1) (by omega)).2.2 (z (m + 2)) (hV.1 (m + 2) (by omega)).2.1
  have i1' := (hV.1 (m + 1) (by omega)).2.2 (z m) (hV.1 m hm).2.1
  have e0 := (hV.1 m hm).1
  have e1 := (hV.1 (m + 1) (by omega)).1
  rw [← e1] at i1 i1'
  have hp := stepByStep_profit_second lam m
  simp only [stepByStep_leaderObj] at e2 i1 i1' e0
  have h3 : m + 2 + 1 = m + 3 := rfl
  have h2 : m + 1 + 1 = m + 2 := rfl
  rw [h3] at e2
  rw [h2] at i1 i1'
  nlinarith

/-- Acemoglu, Proposition 14.13, MS p. 550, (14.107) re-indexed: the increments
`Dₘ = vₘ₊₁ − vₘ` are strictly decreasing from `m = 1` on. (The book's (14.107) compares
`vₙ₊₁ − vₙ` with `vₙ − vₙ₋₁` for `zₙ₊₁ ≤ zₙ`; the relevant comparison is `Dₙ₊₁ < Dₙ`.) -/
theorem stepByStep_increments_decreasing {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 ≤ ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v))
    {m : ℕ} (hm : 1 ≤ m) : v (m + 2) - v (m + 1) < v (m + 1) - v m := by
  obtain ⟨-, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω hG0 hGnn hV
  have hzm1 := hV.2.2.2.2.1
  set D : ℕ → ℝ := fun n => v (n + 1) - v n with hDdef
  have hkey : ∀ j, 1 ≤ j → D j ≤ D (j + 1) → D (j + 1) < D (j + 2) := by
    intro j hj h
    have hs := stepByStep_second_diff hV hj
    have hk : 0 < (lam ^ j)⁻¹ * (1 - lam⁻¹) ^ 2 :=
      mul_pos (inv_pos.2 (pow_pos (by linarith) j))
        (pow_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)) 2)
    have hzj := (hV.1 j hj).2.1
    have hzj2 := (hV.1 (j + 2) (by omega)).2.1
    simp only [hDdef] at h ⊢
    by_contra hc
    push Not at hc
    have hnn : 0 ≤ (ρ + (zm1 + κ) + z j) * ((v (j + 2) - v (j + 1)) - (v (j + 1) - v j)) :=
      mul_nonneg (by linarith) (by linarith)
    have hnp : z (j + 2) * ((v (j + 3) - v (j + 2)) - (v (j + 2) - v (j + 1))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hzj2 (by linarith)
    linarith
  by_contra hc
  push Not at hc
  have hchain : ∀ i, D (m + i) ≤ D (m + i + 1) := by
    intro i
    induction i with
    | zero => simpa [hDdef] using hc
    | succ i ih =>
      have := hkey (m + i) (by omega) ih
      exact this.le
  have hge : ∀ i, D m ≤ D (m + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact le_trans ih (hchain i)
  have hDpos : 0 < D m := sub_pos.2 (hmono (Nat.lt_succ_self m))
  have hlim := stepByStep_increments_tendsto hmono.monotone hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hDpos))
  have := hN (m + N) (by omega)
  have := hge N
  simp only [hDdef] at *
  linarith

/-- Acemoglu, Proposition 14.13, MS p. 550: in any steady-state equilibrium `zₙ₊₁ ≤ zₙ` for all
`n ≥ 1`, with `zₙ₊₁ < zₙ` whenever `zₙ > 0` (`G` differentiable on `(0, ∞)`), and
`z₀ ≥ z₋₁` (`G` strictly convex, `ω > 0`). -/
theorem proposition_14_13 {lam ρ κ ω : ℝ} {G G' : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) (hconv : StrictConvexOn ℝ (Ici 0) G)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    (∀ n, 1 ≤ n → z (n + 1) ≤ z n) ∧ (∀ n, 1 ≤ n → 0 < z n → z (n + 1) < z n) ∧
      zm1 ≤ z 0 := by
  obtain ⟨hv0, hvm1, hfv, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hdec := fun n (hn : 1 ≤ n) =>
    stepByStep_increments_decreasing hlam hρ hκ hω.le hG0 hGnn hV hbdd hn
  have hL : ∀ n, ∀ x, stepByStep_leaderObj lam ω (zm1 + κ) G v n x =
      (stepByStep_profit lam n + (zm1 + κ) * (v 0 - v n)) + x * (v (n + 1) - v n) - ω * G x :=
    fun n x => by unfold stepByStep_leaderObj; ring
  have hmonoz : ∀ n, 1 ≤ n → z (n + 1) ≤ z n := fun n hn =>
    stepByStep_policy_mono (hL (n + 1)) (hL n) (hV.1 (n + 1) (by omega)).2
      (hV.1 n hn).2 (hdec n hn)
  refine ⟨hmonoz, fun n hn hpos => ?_, ?_⟩
  · rcases lt_or_eq_of_le (hmonoz n hn) with h | h
    · exact h
    · exfalso
      have h1 := equation_14_97 (hL (n + 1)) (hV.1 (n + 1) (by omega)).2 (h ▸ hpos)
        (hGd _ (h ▸ hpos))
      have h2 := equation_14_97 (hL n) (hV.1 n hn).2 hpos (hGd _ hpos)
      rw [h] at h1
      have := hdec n hn
      linarith
  · have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
        z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
      fun x => by unfold stepByStep_neckObj; ring
    have hFo : ∀ x, stepByStep_followerObj ω κ G v vm1 x =
        κ * (v 0 - vm1) + x * (v 0 - vm1) - ω * G x :=
      fun x => by unfold stepByStep_followerObj; ring
    have hz0 := hV.2.2.1.1
    have hcmp : v 0 - vm1 ≤ v 1 - v 0 := by
      rcases eq_or_lt_of_le hz0 with h0 | h0
      · have he := hV.2.1
        rw [stepByStep_neckObj, ← h0, hG0] at he
        have : v 0 = 0 := by nlinarith
        have h01 := hmono (Nat.zero_lt_one)
        linarith
      · have he := hV.2.1
        rw [stepByStep_neckObj] at he
        have := mul_nonneg hω.le (hGnn _ hz0)
        by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc h0]
    rcases lt_or_eq_of_le hcmp with h | h
    · exact stepByStep_policy_mono hFo hNo hV.2.2.2.2 hV.2.2.1 h
    · rw [h] at hFo
      exact (stepByStep_policy_unique hconv hω hFo hNo hV.2.2.2.2 hV.2.2.1).le

/-- Acemoglu, Proposition 14.13, proof, MS p. 551: if `v₀ > 0` then `z₀ > z₋₁`. -/
theorem proposition_14_13_neck_strict {lam ρ κ ω : ℝ} {G G' : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hv : 0 < v 0) : zm1 < z 0 := by
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hFo : ∀ x, stepByStep_followerObj ω κ G v vm1 x =
      κ * (v 0 - vm1) + x * (v 0 - vm1) - ω * G x :=
    fun x => by unfold stepByStep_followerObj; ring
  have hz0 := hV.2.2.1.1
  have he := hV.2.1
  rw [stepByStep_neckObj] at he
  have hz0p : 0 < z 0 := by
    rcases eq_or_lt_of_le hz0 with h0 | h0
    · rw [← h0, hG0] at he; nlinarith
    · exact h0
  have hcmp : v 0 - vm1 < v 1 - v 0 := by
    have := mul_nonneg hω.le (hGnn _ hz0)
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hz0]
  have hle := stepByStep_policy_mono hFo hNo hV.2.2.2.2 hV.2.2.1 hcmp
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h1 := equation_14_97 hNo hV.2.2.1 hz0p (hGd _ hz0p)
    have h2 := equation_14_97 hFo hV.2.2.2.2 (h ▸ hz0p) (hGd _ (h ▸ hz0p))
    rw [h] at h2
    linarith

/-- Acemoglu, Exercise 14.30 (Proposition 14.13, `z₀* > z₁*`), MS pp. 551, 561, corrected:
`z₁ ≤ z₀` always, and `z₁ < z₀` whenever `z₀ > 0`. (When `z₀ = 0`, also `z₁ = 0`; see
`exercise_14_30_printed_false`.) The proof compares the neck-and-neck equation (14.95) with the
leader equations at `n = 1, 2`, as the hint suggests. -/
theorem exercise_14_30 {lam ρ κ ω : ℝ} {G G' : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    z 1 ≤ z 0 ∧ (0 < z 0 → z 1 < z 0) := by
  obtain ⟨-, -, hfv, -, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hD21 := stepByStep_increments_decreasing hlam hρ hκ hω.le hG0 hGnn hV hbdd le_rfl
  have hz0 := hV.2.2.1.1
  have hzm1 := hV.2.2.2.2.1
  -- `D₁ < D₀`
  have hD10 : v 2 - v 1 < v 1 - v 0 := by
    have ia := (hV.1 1 le_rfl).2.2 (z 0) hz0
    rw [← (hV.1 1 le_rfl).1] at ia
    have eb := hV.2.1
    have ec := (hV.1 2 (by norm_num)).1
    have id := (hV.1 1 le_rfl).2.2 (z 2) (hV.1 2 (by norm_num)).2.1
    rw [← (hV.1 1 le_rfl).1] at id
    have hp := stepByStep_profit_second lam 0
    rw [stepByStep_profit_zero, pow_zero, inv_one, one_mul] at hp
    have hk : 0 < (1 - lam⁻¹) ^ 2 := pow_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)) 2
    simp only [stepByStep_leaderObj, stepByStep_neckObj] at ia eb ec id
    have hz2 := (hV.1 2 (by norm_num)).2.1
    by_contra hc
    push Not at hc
    have hnp : z 2 * ((v 3 - v 2) - (v 2 - v 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hz2 (by linarith)
    have hnn : 0 ≤ (ρ + (zm1 + κ) + z 0) * ((v 2 - v 1) - (v 1 - v 0)) :=
      mul_nonneg (by linarith) (by linarith)
    have hvm : z 0 * (vm1 - v 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz0 (by linarith)
    nlinarith
  have hL : ∀ x, stepByStep_leaderObj lam ω (zm1 + κ) G v 1 x =
      (stepByStep_profit lam 1 + (zm1 + κ) * (v 0 - v 1)) + x * (v (1 + 1) - v 1) - ω * G x :=
    fun x => by unfold stepByStep_leaderObj; ring
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hle := stepByStep_policy_mono hL hNo (hV.1 1 le_rfl).2 hV.2.2.1 hD10
  refine ⟨hle, fun hpos => ?_⟩
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h1 := equation_14_97 hNo hV.2.2.1 hpos (hGd _ hpos)
    have h2 := equation_14_97 hL (hV.1 1 le_rfl).2 (h ▸ hpos) (hGd _ (h ▸ hpos))
    rw [h] at h2
    norm_num at h2
    linarith

/-! ### The stationary distribution of the technology gap (14.100)–(14.102) -/

/-- Acemoglu (14.100)–(14.101), MS p. 547: `μ` is a distribution over gaps `n ≤ N` (finite support,
cf. Proposition 14.12) balancing exit and entry for every state `n ≥ 1`. -/
def stepByStep_IsStationaryDist (κ zm1 : ℝ) (z : ℕ → ℝ) (N : ℕ) (μ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ μ n) ∧ (∀ n, N < n → μ n = 0) ∧ ∑ n ∈ range (N + 1), μ n = 1 ∧
  (∀ n, 1 ≤ n → (z (n + 1) + zm1 + κ) * μ (n + 1) = z n * μ n) ∧
  (z 1 + zm1 + κ) * μ 1 = 2 * z 0 * μ 0

/-- Acemoglu (14.102), MS p. 547, corrected: exit from the neck-and-neck state equals entry from
all states `n ≥ 1`, `2z₀μ₀ = (1 − μ₀)(z₋₁ + κ)`; it follows from (14.100)–(14.101). -/
theorem equation_14_102 {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hμ : stepByStep_IsStationaryDist κ zm1 z N μ) :
    2 * z 0 * μ 0 = (1 - μ 0) * (zm1 + κ) := by
  obtain ⟨-, hsupp, hsum, h100, h101⟩ := hμ
  have hpart : ∀ k, 1 ≤ k →
      (zm1 + κ) * ∑ m ∈ Ico 1 (k + 1), μ m + z k * μ k = 2 * z 0 * μ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp; linarith
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      have := h100 k hk
      linarith
  have h := hpart (N + 1) (by omega)
  rw [hsupp (N + 1) (by omega), mul_zero, add_zero] at h
  have hs : ∑ m ∈ Ico 1 (N + 1 + 1), μ m = 1 - μ 0 := by
    have h1 : ∑ m ∈ range (N + 1 + 1), μ m = μ 0 + ∑ m ∈ Ico 1 (N + 1 + 1), μ m := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [Finset.sum_range_succ, hsum, hsupp (N + 1) (by omega)] at h1
    linarith
  rw [hs] at h
  linarith

/-- Acemoglu (14.102), MS p. 547, as printed (`2z₀μ₀ = z₋₁ + κ`) is false: together with
(14.100)–(14.101) it has no solution when `z₋₁ + κ > 0`. -/
theorem equation_14_102_printed_false {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hc : 0 < zm1 + κ) :
    ¬ (stepByStep_IsStationaryDist κ zm1 z N μ ∧ 2 * z 0 * μ 0 = zm1 + κ) := by
  rintro ⟨hμ, hp⟩
  have h := equation_14_102 hμ
  have hμ0 : μ 0 = 0 := by nlinarith
  rw [hμ0, mul_zero] at hp
  linarith

/-- The unnormalised solution of (14.100)–(14.101) with `μ₀ = 1`:
`m₁ = 2z₀/(z₁ + c)`, `mₙ₊₁ = zₙmₙ/(zₙ₊₁ + c)`. -/
noncomputable def stepByStep_unnormDist (c : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * z 0 / (z 1 + c)
  | (n + 2) => z (n + 1) * stepByStep_unnormDist c z (n + 1) / (z (n + 2) + c)

theorem stepByStep_unnormDist_nonneg {c : ℝ} {z : ℕ → ℝ} (hc : 0 < c) (hz : ∀ n, 0 ≤ z n)
    (n : ℕ) : 0 ≤ stepByStep_unnormDist c z n := by
  have : ∀ n, 0 ≤ stepByStep_unnormDist c z n ∧ 0 ≤ stepByStep_unnormDist c z (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [stepByStep_unnormDist], ?_⟩
      simp only [stepByStep_unnormDist]
      exact div_nonneg (mul_nonneg zero_le_two (hz 0)) (add_nonneg (hz 1) hc.le)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      simp only [stepByStep_unnormDist]
      exact div_nonneg (mul_nonneg (hz _) ih.2) (add_nonneg (hz _) hc.le)
  exact (this n).1

/-- Programme decision 6 (ii): for given R&D policies (`z ≥ 0`, `c = z₋₁ + κ > 0`) with
`z_N = 0` for some `N ≥ 1` (Proposition 14.12), the stationary distribution of the technology gap
exists and is unique: `μₙ = mₙ / ∑_{k ≤ N} m_k` with `m = stepByStep_unnormDist`. -/
theorem stepByStep_stationaryDist_existsUnique {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ}
    (hc : 0 < zm1 + κ) (hz : ∀ n, 0 ≤ z n) (hN : 1 ≤ N) (hzN : z N = 0) :
    ∃! μ, stepByStep_IsStationaryDist κ zm1 z N μ := by
  set c := zm1 + κ with hcdef
  set m := stepByStep_unnormDist c z with hmdef
  have hm0 : m 0 = 1 := rfl
  have hm1 : m 1 = 2 * z 0 / (z 1 + c) := rfl
  have hm2 : ∀ n, m (n + 2) = z (n + 1) * m (n + 1) / (z (n + 2) + c) := fun _ => rfl
  have hmnn := stepByStep_unnormDist_nonneg hc hz
  have hden : ∀ n, 0 < z n + c := fun n => add_pos_of_nonneg_of_pos (hz n) hc
  -- support
  have hsupp : ∀ n, N < n → m n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [hm2, hzN, zero_mul, zero_div]
    | succ n hn ih =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hm2, ih, mul_zero, zero_div]
  set S := ∑ n ∈ range (N + 1), m n with hSdef
  have hS : 0 < S := by
    have := Finset.single_le_sum (fun n _ => hmnn n) (Finset.mem_range.2 (Nat.succ_pos N))
    rw [← hSdef] at this
    have h1 : m 0 = 1 := hm0
    linarith
  -- recursion for any solution
  have hrec : ∀ μ, stepByStep_IsStationaryDist κ zm1 z N μ → ∀ n, μ n = μ 0 * m n := by
    intro μ ⟨_, _, _, h100, h101⟩
    have : ∀ n, μ n = μ 0 * m n ∧ μ (n + 1) = μ 0 * m (n + 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [hm0, mul_one], ?_⟩
        change μ 1 = μ 0 * m 1
        rw [hm1]
        have hd := hden 1
        have h' : (z 1 + c) * μ 1 = 2 * z 0 * μ 0 := by rw [hcdef]; linarith
        rw [mul_div_assoc', eq_div_iff hd.ne']
        linarith
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        change μ (n + 2) = μ 0 * m (n + 2)
        rw [hm2]
        have h := h100 (n + 1) (by omega)
        have hd := hden (n + 2)
        have h' : (z (n + 2) + c) * μ (n + 2) = z (n + 1) * (μ 0 * m (n + 1)) := by
          rw [← ih.2, hcdef]; linarith
        rw [mul_div_assoc', eq_div_iff hd.ne']
        linarith
    exact fun n => (this n).1
  refine ⟨fun n => m n / S, ⟨fun n => div_nonneg (hmnn n) hS.le, fun n hn => ?_, ?_, ?_, ?_⟩,
    fun μ hμ => ?_⟩
  · simp [hsupp n hn]
  · rw [← Finset.sum_div, ← hSdef, div_self hS.ne']
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only
    rw [show k + 1 + 1 = k + 2 from rfl, hm2]
    have hd := hden (k + 2)
    field_simp
    ring
  · simp only
    rw [hm1, hm0]
    have hd := hden 1
    field_simp
    ring
  · funext n
    have h := hrec μ hμ n
    have hsum := hμ.2.2.1
    rw [Finset.sum_congr rfl (fun k _ => hrec μ hμ k), ← Finset.mul_sum, ← hSdef] at hsum
    rw [h, eq_div_iff hS.ne']
    calc μ 0 * m n * S = m n * (μ 0 * S) := by ring
      _ = m n := by rw [hsum, mul_one]

/-! ### Labour market, growth and Definition 14.1 -/

/-- R&D labour (14.87), MS p. 545: `2G(z₀)` in neck-and-neck industries, `G(zₙ) + G(z₋₁)`
otherwise. -/
noncomputable def stepByStep_rdLabour (G : ℝ → ℝ) (z : ℕ → ℝ) (zm1 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 * G (z 0) else G (z n) + G zm1

/-- Acemoglu (14.103), MS p. 548: labour market clearing with `ω > 0` (so with equality). -/
def stepByStep_LabourClears (lam ω : ℝ) (G : ℝ → ℝ) (z : ℕ → ℝ) (zm1 : ℝ) (N : ℕ) (μ : ℕ → ℝ) :
    Prop :=
  0 < ω ∧ ∑ n ∈ range (N + 1), μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) = 1

/-- Acemoglu (14.104), MS p. 548: the steady-state growth rate
`g = ln lam · (2μ₀z₀ + ∑_{n≥1} μₙzₙ)` (innovation rate times log step size). -/
noncomputable def stepByStep_growthRate (lam : ℝ) (z : ℕ → ℝ) (N : ℕ) (μ : ℕ → ℝ) : ℝ :=
  log lam * (2 * μ 0 * z 0 + ∑ n ∈ Ico 1 (N + 1), μ n * z n)

/-- Acemoglu, Proposition 14.10, MS p. 548: with `Y = w/ω` and `w = Q·lam^{−∑nμₙ}` (14.91), a
constant labour share and a constant gap distribution, output grows at the growth rate of `Q`;
in particular at the rate (14.104) when `ln Q` increases at the mean-field innovation rate. -/
theorem proposition_14_10 {Q Y : ℝ → ℝ} {lam S ω g t : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    (hQ : ∀ s, 0 < Q s) (hY : ∀ s, Y s = Q s * lam ^ (-S) / ω)
    (hg : HasDerivAt (fun s => log (Q s)) g t) : HasDerivAt (fun s => log (Y s)) g t := by
  have hK : 0 < lam ^ (-S) / ω := div_pos (rpow_pos_of_pos hlam _) hω
  have hfun : (fun s => log (Y s)) = fun s => log (Q s) + log (lam ^ (-S) / ω) := by
    funext s
    rw [hY s, mul_div_assoc, log_mul (hQ s).ne' hK.ne']
  rw [hfun]
  exact hg.add_const _

/-- The growth rate (14.104) is nonnegative for `lam ≥ 1`, `z, μ ≥ 0`. -/
theorem stepByStep_growthRate_nonneg {lam : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hlam : 1 ≤ lam) (hz : ∀ n, 0 ≤ z n) (hμ : ∀ n, 0 ≤ μ n) :
    0 ≤ stepByStep_growthRate lam z N μ :=
  mul_nonneg (log_nonneg hlam) (add_nonneg (by have := hz 0; have := hμ 0; positivity)
    (Finset.sum_nonneg fun n _ => mul_nonneg (hμ n) (hz n)))

/-- Acemoglu, Definition 14.1, MS p. 549: a steady-state (Markov perfect) equilibrium
`⟨μ*, v, z*, ω*, g*⟩`: stationary gap distribution (14.100)–(14.101) (with finite support `N`, cf.
Proposition 14.12; (14.102) corrected is then implied, `equation_14_102`), bounded values solving
(14.94)–(14.96) with the maximising policies (14.97)–(14.99), labour market clearing (14.103) and
growth (14.104). -/
def definition_14_1 (lam ρ κ : ℝ) (G : ℝ → ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ)
    (zm1 ω g : ℝ) : Prop :=
  stepByStep_IsStationaryDist κ zm1 z N μ ∧ stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1 ∧
  BddAbove (range v) ∧ stepByStep_LabourClears lam ω G z zm1 N μ ∧
  g = stepByStep_growthRate lam z N μ

/-- Existence of a steady-state equilibrium (Acemoglu, MS p. 552, citing Acemoglu–Akcigit, 2006):
deferred (programme decision 6 (iii)); it enters only as this hypothesis, with the solved instances
`stepByStep_instance_positive` and `stepByStep_instance_zero`. -/
def stepByStep_SteadyStateExists (lam ρ κ : ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
    definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g

/-! ### Solved instances -/

/-- The R&D cost function of the positive instance, `G(z) = (65/32)z + (75/16)z²`. -/
noncomputable def stepByStep_instG (x : ℝ) : ℝ := 65 / 32 * x + 75 / 16 * x ^ 2

/-- Policies of the positive instance: `z₀ = 1/10`, `zₙ = 0` for `n ≥ 1`. -/
noncomputable def stepByStep_instZ (n : ℕ) : ℝ := if n = 0 then 1 / 10 else 0

/-- Gap distribution of the positive instance: `μ₀ = 1/3`, `μ₁ = 2/3`. -/
noncomputable def stepByStep_instMu (n : ℕ) : ℝ :=
  if n = 0 then 1 / 3 else if n = 1 then 2 / 3 else 0

/-- Values of the positive instance: `v₀ = 1/4`, `vₙ = 41/8 − 5·2^{−n}` for `n ≥ 1`. -/
noncomputable def stepByStep_instV (n : ℕ) : ℝ :=
  if n = 0 then 1 / 4 else 41 / 8 - 5 * ((2 : ℝ) ^ n)⁻¹

theorem stepByStep_instZ_pos {n : ℕ} (hn : 1 ≤ n) : stepByStep_instZ n = 0 := by
  simp [stepByStep_instZ, show n ≠ 0 by omega]

theorem stepByStep_instV_pos {n : ℕ} (hn : 1 ≤ n) :
    stepByStep_instV n = 41 / 8 - 5 * ((2 : ℝ) ^ n)⁻¹ := by
  simp [stepByStep_instV, show n ≠ 0 by omega]

theorem stepByStep_instMu_ge {n : ℕ} (hn : 2 ≤ n) : stepByStep_instMu n = 0 := by
  simp [stepByStep_instMu, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- A solved steady-state equilibrium with positive growth (`n* = 1`): `lam = 2`, `ρ = κ = 1/10`,
`G(z) = (65/32)z + (75/16)z²`; `ω = 4/5`, `z₀ = 1/10`, `zₙ = 0` (`n ≥ 1`), `z₋₁ = 0`,
`v₀ = 1/4`, `v₋₁ = 1/8`, `vₙ = 41/8 − 5·2^{−n}` (`n ≥ 1`), `μ₀ = 1/3`, `μ₁ = 2/3`,
`g = (log 2)/15`. -/
theorem stepByStep_instance_positive :
    definition_14_1 2 (1 / 10) (1 / 10) stepByStep_instG 1 stepByStep_instMu stepByStep_instV
      (1 / 8) stepByStep_instZ 0 (4 / 5) (log 2 / 15) := by
  have ht : ∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
    intro n hn
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 2 : ℝ)⁻¹ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hsucc : ∀ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
    intro n; rw [pow_succ, mul_inv]; ring
  have htp : ∀ n : ℕ, 0 < ((2 : ℝ) ^ n)⁻¹ := fun n => by positivity
  have hz0 : stepByStep_instZ 0 = 1 / 10 := by simp [stepByStep_instZ]
  have hv0 : stepByStep_instV 0 = 1 / 4 := by simp [stepByStep_instV]
  have hv1 : stepByStep_instV 1 = 21 / 8 := by
    rw [stepByStep_instV_pos le_rfl]; norm_num
  have hμ0 : stepByStep_instMu 0 = 1 / 3 := by simp [stepByStep_instMu]
  have hμ1 : stepByStep_instMu 1 = 2 / 3 := by simp [stepByStep_instMu]
  refine ⟨⟨fun n => ?_, fun n hn => stepByStep_instMu_ge (by omega), ?_, fun n hn => ?_, ?_⟩,
    ⟨fun n hn => ⟨?_, ?_, fun x hx => ?_⟩, ?_, ⟨by rw [hz0]; norm_num, fun x hx => ?_⟩, ?_,
      ⟨le_rfl, fun x hx => ?_⟩⟩, ⟨41 / 8, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · unfold stepByStep_instMu; split_ifs <;> norm_num
  · simp [Finset.sum_range_succ, hμ0, hμ1]; norm_num
  · rw [stepByStep_instMu_ge (by omega), stepByStep_instZ_pos hn]; ring
  · rw [hμ0, hμ1, hz0, stepByStep_instZ_pos le_rfl]; norm_num
  · simp only [stepByStep_leaderObj, stepByStep_profit, stepByStep_instG]
    rw [stepByStep_instZ_pos hn, stepByStep_instV_pos hn, stepByStep_instV_pos (by omega), hv0]
    ring
  · rw [stepByStep_instZ_pos hn]
  · simp only [stepByStep_leaderObj, stepByStep_profit, stepByStep_instG]
    rw [stepByStep_instZ_pos hn, stepByStep_instV_pos hn, stepByStep_instV_pos (by omega), hv0,
      hsucc]
    have := ht n hn
    nlinarith [sq_nonneg x, htp n, mul_nonneg hx (htp n).le]
  · simp only [stepByStep_neckObj, stepByStep_instG]
    rw [hz0, hv0, hv1]; norm_num
  · simp only [stepByStep_neckObj, stepByStep_instG]
    rw [hz0, hv0, hv1]
    nlinarith [sq_nonneg (x - 1 / 10)]
  · simp only [stepByStep_followerObj, stepByStep_instG]
    rw [hv0]; norm_num
  · simp only [stepByStep_followerObj, stepByStep_instG]
    rw [hv0]
    nlinarith [sq_nonneg x]
  · rintro y ⟨n, rfl⟩
    unfold stepByStep_instV
    split_ifs
    · norm_num
    · have := htp n; linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, stepByStep_rdLabour,
      stepByStep_instG]
    rw [hμ0, hμ1, hz0, stepByStep_instZ_pos le_rfl]; norm_num
  · simp only [stepByStep_growthRate]
    rw [hμ0, hz0]
    simp only [Finset.Ico_self, Finset.sum_empty, show (1 + 1 : ℕ) = 2 from rfl,
      Finset.sum_Ico_succ_top (le_refl 1)]
    rw [hμ1, stepByStep_instZ_pos le_rfl]
    ring

/-- Gap distribution of the zero instance: all industries neck and neck. -/
noncomputable def stepByStep_instZeroMu (n : ℕ) : ℝ := if n = 0 then 1 else 0

/-- A solved steady-state equilibrium with no R&D and zero growth: `lam = 2`, `ρ = κ = 1`,
`G(z) = z + z²`, `ω = 1`, `z ≡ 0`, `z₋₁ = 0`, `vₙ = (1 − 2^{−n})/2`, `v₋₁ = 0`, all industries
neck and neck. -/
theorem stepByStep_instance_zero :
    definition_14_1 2 1 1 (fun x => x + x ^ 2) 0 stepByStep_instZeroMu
      (fun n => (1 - ((2 : ℝ) ^ n)⁻¹) / 2) 0 (fun _ => 0) 0 1 0 := by
  have ht : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (one_le_pow₀
    (by norm_num))
  have hsucc : ∀ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
    intro n; rw [pow_succ, mul_inv]; ring
  have htp : ∀ n : ℕ, 0 < ((2 : ℝ) ^ n)⁻¹ := fun n => by positivity
  have hμ0 : stepByStep_instZeroMu 0 = 1 := by simp [stepByStep_instZeroMu]
  have hμn : ∀ n, 0 < n → stepByStep_instZeroMu n = 0 := fun n hn => by
    simp [stepByStep_instZeroMu, show n ≠ 0 by omega]
  refine ⟨⟨fun n => ?_, fun n hn => hμn n hn, ?_, fun n hn => ?_, ?_⟩,
    ⟨fun n hn => ⟨?_, le_rfl, fun x hx => ?_⟩, ?_, ⟨le_rfl, fun x hx => ?_⟩, ?_,
      ⟨le_rfl, fun x hx => ?_⟩⟩, ⟨1 / 2, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · unfold stepByStep_instZeroMu; split_ifs <;> norm_num
  · simp [hμ0]
  · rw [hμn (n + 1) (by omega)]; ring
  · rw [hμn 1 (by omega)]; ring
  · simp only [stepByStep_leaderObj, stepByStep_profit]; ring
  · simp only [stepByStep_leaderObj, stepByStep_profit]
    rw [hsucc]
    nlinarith [sq_nonneg x, ht n, mul_nonneg hx (htp n).le]
  · simp [stepByStep_neckObj]
  · simp [stepByStep_neckObj]; nlinarith [sq_nonneg x]
  · simp [stepByStep_followerObj]
  · simp [stepByStep_followerObj]; nlinarith [sq_nonneg x]
  · rintro y ⟨n, rfl⟩
    have := htp n
    change (1 - ((2 : ℝ) ^ n)⁻¹) / 2 ≤ 1 / 2
    linarith
  · simp [stepByStep_rdLabour, hμ0]
  · simp [stepByStep_growthRate]

/-- Programme decision 6 (iii): the existence hypothesis has a solved instance with positive
growth. -/
theorem stepByStep_existence_instance : stepByStep_SteadyStateExists 2 (1 / 10) (1 / 10)
    stepByStep_instG :=
  ⟨_, _, _, _, _, _, _, _, stepByStep_instance_positive⟩

/-- The positive instance has strictly positive growth `log 2/15`. -/
theorem stepByStep_instance_positive_growth : 0 < log 2 / 15 := by
  have := log_pos (by norm_num : (1 : ℝ) < 2); positivity

/-- Acemoglu, Proposition 14.13 / Exercise 14.30, MS pp. 550, 561: "`z₀* > z₁*`" is false as
stated: in the no-R&D steady state `stepByStep_instance_zero`, `z₀ = z₁ = 0`. -/
theorem exercise_14_30_printed_false :
    ¬ ∀ (lam ρ κ : ℝ) (G : ℝ → ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g → z 1 < z 0 := fun h =>
  lt_irrefl (0 : ℝ) (h _ _ _ _ _ _ _ _ _ _ _ _ stepByStep_instance_zero)

/-! ### Exercise 14.31 -/

/-- Acemoglu, Exercise 14.31, MS p. 561: the printed hypothesis `G′(0) < (1 − lam)/ρ` is
impossible, since `G′(0) > 0 > (1 − lam)/ρ` (the intended bound uses `1 − lam⁻¹`). -/
theorem exercise_14_31_printed_false {lam ρ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (Gd0 : ℝ) :
    ¬ (0 < Gd0 ∧ Gd0 < (1 - lam) / ρ) := by
  rintro ⟨h1, h2⟩
  have : (1 - lam) / ρ < 0 := div_neg_of_neg_of_pos (by linarith) hρ
  linarith

/-- Acemoglu, Exercise 14.31(1), MS p. 561: with `κ = 0` and no follower R&D (`z₋₁ = 0`, which the
exercise's corrected conditions are meant to ensure), every stationary gap distribution has
zero growth: no industry ever returns to neck and neck, and all mass sits where `zₙμₙ = 0`. -/
theorem exercise_14_31_1 {lam : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hμ : stepByStep_IsStationaryDist 0 0 z N μ) : stepByStep_growthRate lam z N μ = 0 := by
  have h102 := equation_14_102 hμ
  simp only [add_zero, mul_zero] at h102
  obtain ⟨-, -, -, h100, h101⟩ := hμ
  simp only [add_zero] at h100 h101
  have hz : ∀ n, 1 ≤ n → z n * μ n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih => rw [h100 n hn, ih]
  unfold stepByStep_growthRate
  rw [Finset.sum_eq_zero (fun n hn => by
    rw [mul_comm]; exact hz n (Finset.mem_Ico.1 hn).1)]
  have : 2 * μ 0 * z 0 = 0 := by linarith
  rw [this]; ring

/-- Non-vacuity for `exercise_14_31_1`: with `κ = 0`, `z ≡ 0` the point mass at the neck-and-neck
state is stationary. -/
theorem exercise_14_31_1_instance :
    stepByStep_IsStationaryDist 0 0 (fun _ => 0) 0 stepByStep_instZeroMu := by
  refine ⟨fun n => ?_, fun n hn => ?_, by simp [stepByStep_instZeroMu], fun n hn => ?_, by simp⟩
  · unfold stepByStep_instZeroMu; split_ifs <;> norm_num
  · simp [stepByStep_instZeroMu, show n ≠ 0 by omega]
  · simp

/-- Acemoglu, Exercise 14.31(2), MS p. 561: with `κ > 0`, any stationary distribution has a
positive share of neck-and-neck industries, and hence positive growth whenever neck-and-neck
firms do R&D (`z₀ > 0`). -/
theorem exercise_14_31_2 {lam κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ} (hlam : 1 < lam)
    (hκ : 0 < κ) (hzm1 : 0 ≤ zm1) (hz : ∀ n, 0 ≤ z n) (hz0 : 0 < z 0)
    (hμ : stepByStep_IsStationaryDist κ zm1 z N μ) :
    0 < μ 0 ∧ 0 < stepByStep_growthRate lam z N μ := by
  have h102 := equation_14_102 hμ
  have hμ0 : 0 < μ 0 := by
    rcases eq_or_lt_of_le (hμ.1 0) with h | h
    · rw [← h] at h102; nlinarith
    · exact h
  refine ⟨hμ0, mul_pos (log_pos hlam) ?_⟩
  have hs : 0 ≤ ∑ n ∈ Ico 1 (N + 1), μ n * z n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hμ.1 n) (hz n)
  have : 0 < 2 * μ 0 * z 0 := by positivity
  linarith

/-! ### Exercise 14.33(2)(a) -/

/-- Acemoglu, Exercise 14.33(2)(a), MS p. 562: with demand `Q = A − P` and `A > 2 max{c̄₁, c̄₂}`,
the low-cost duopolist's monopoly price `(A + c₁)/2` exceeds the rival's cost `c₂`, so it prices
at `c₂` (limit pricing, as in `exercise_14_27`) and earns `(c₂ − c₁)(A − c₂)`. -/
theorem exercise_14_33_2a_limit {A c₁ c₂ cb : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ cb) (hA : 2 * cb < A) :
    c₂ < (A + c₁) / 2 := by linarith

/-- Acemoglu, Exercise 14.33(2)(a), MS p. 562, symmetric case `c̄₁ = c̄₂ = c̄`: firm 1's expected
profit `E[(c₂ − c₁)(A − c₂)·1{c₁ < c₂}]` with independent uniform costs on `[0, c̄]` is
`Ac̄/6 − c̄²/8`. -/
theorem exercise_14_33_2a_expected {A cb : ℝ} (hcb : 0 < cb) :
    (∫ c₂ in (0 : ℝ)..cb, ∫ c₁ in (0 : ℝ)..c₂, (c₂ - c₁) * (A - c₂)) / cb ^ 2 =
      A * cb / 6 - cb ^ 2 / 8 := by
  have inner : ∀ c₂ : ℝ,
      ∫ c₁ in (0 : ℝ)..c₂, (c₂ - c₁) * (A - c₂) = A / 2 * c₂ ^ 2 - c₂ ^ 3 / 2 := by
    intro c₂
    have e : (fun c₁ : ℝ => (c₂ - c₁) * (A - c₂)) = fun c₁ => c₂ * (A - c₂) - (A - c₂) * c₁ := by
      funext c₁; ring
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun c₁ : ℝ => (A - c₂) * c₁).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul]
    ring
  simp only [inner]
  have e2 : (fun c₂ : ℝ => A / 2 * c₂ ^ 2 - c₂ ^ 3 / 2) =
      fun c₂ => A / 2 * c₂ ^ 2 - (1 / 2) * c₂ ^ 3 := by funext c₂; ring
  rw [e2, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun c₂ : ℝ => A / 2 * c₂ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun c₂ : ℝ => 1 / 2 * c₂ ^ 3).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  field_simp
  ring

end StepByStep

end Acemoglu.Schumpeterian
