/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.EliteCompetition
import DynamicGames.CGRepeated

/-!
# Subgame perfect versus Markov perfect equilibria; holdup (Acemoglu, §§22.3.3–22.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, §§22.3.3–22.3.4, MS pp. 959–962, and
Exercises 22.9 and 22.11 (MS p. 1014).

The elite are the only strategic player; entrepreneurs are infinitesimal and play their unique
best response. We use the government–private-sector repeated game of Miao (Chari–Kehoe,
`DynamicGames.CGRepeated`): `CGProfile X Y = List (X × Y) → X × Y`, `cg_IsSPE δ r C σ` is
subgame perfection with only the government (here the elite) deviating, `C` the set of
competitive (private best-response) pairs.

* Without holdup (taxes for `t + 1` committed at `t`, investment after), the entrepreneurs'
  response is pinned down, so the elite face a payoff `R(y)` of the current policy only (`X`
  trivial). Then `σ` is an SPE iff it prescribes a maximiser of `R` after every history
  (`oligarchy_spe_iff`); with a unique maximiser the unique SPE is the constant (Markov)
  strategy (`oligarchy_unique_spe`). This is Proposition 22.7 / Exercise 22.9, applied to the
  equilibria of Propositions 22.4–22.6 (`proposition_22_7_RE`, `proposition_22_7_FPM`,
  `proposition_22_7_COM`); and the uniqueness part of Proposition 22.2 in the Cobb–Douglas case
  (`proposition_22_2_cd`).
* Holdup (taxes set after investment): households choose `x` (the tax they expect, hence
  `k̂(x)`) before the elite choose `y`; competitive pairs have `x = y`. The elite's revenue is
  `K y (1 − x)^{α/(1−α)}`, `K > 0` (zero wages, Condition 22.1 failing).
  - Proposition 22.8: the unique Markov (history-independent) SPE has `τ = τ̄`
    (`proposition_22_8`).
  - Trigger strategies (`oligarchy_trigger`): a general characterisation
    (`oligarchy_trigger_spe_iff`).
  - Proposition 22.9 (corrected hypothesis: Condition 22.1 fails, `τ̄ = 1`): the trigger profile
    with `τ = 1 − α` is an SPE iff `β ≥ α` (`proposition_22_9`); (22.31) ≥ (22.32) iff `β ≥ α`
    (`equation_22_31_22_32`); the MPE gives the elite `0`, the trigger SPE a positive revenue
    (`proposition_22_9_improves`).
  - Exercise 22.11(2) (`τ̄ < 1`): the MPE value is the worst SPE value
    (`exercise_22_11_worst`); a constant path `τ₀` is supported by some SPE iff
    `(1 − β)τ̄(1 − τ₀)^γ + βτ̄(1 − τ̄)^γ ≤ τ₀(1 − τ₀)^γ` (`exercise_22_11_stationary`); no SPE value
    exceeds the revenue at `1 − α` (`exercise_22_11_best`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Miao.DynamicGames

section NoHoldup

variable {Y : Type*}

/-- The value of every profile is at most `b` when `R ≤ b`. -/
theorem oligarchy_U_le {δ M b : ℝ} {R : Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ y, |R y| ≤ M) (hb : ∀ y, R y ≤ b) (σ : CGProfile Unit Y) :
    cg_U δ (fun _ y => R y) σ ≤ b :=
  cg_pathValue_le hδ0 hδ1 (fun _ y => hM y) (fun _ => hb _)

/-- Acemoglu, Proposition 22.7 / Exercise 22.9 (abstract form), MS p. 959. When the private
response is pinned down and the elite's payoff `R` depends only on the current policy and has a
maximiser, a history-dependent strategy is an SPE iff it prescribes a maximiser of `R` after
every history: there is no room for history-dependent punishments. -/
theorem oligarchy_spe_iff {δ M : ℝ} {R : Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ y, |R y| ≤ M) {ystar : Y} (hmax : ∀ y, R y ≤ R ystar) (σ : CGProfile Unit Y) :
    cg_IsSPE δ (fun _ y => R y) univ σ ↔ ∀ h y, R y ≤ R (σ h).2 := by
  have hM' : ∀ (x : Unit) (y : Y), |(fun (_ : Unit) y => R y) x y| ≤ M := fun _ y => hM y
  constructor
  · intro hS h y
    -- every SPE has value `R ystar`
    have hval : ∀ ρ : CGProfile Unit Y, cg_IsSPE δ (fun _ y => R y) univ ρ →
        cg_U δ (fun _ y => R y) ρ = R ystar := by
      intro ρ hρ
      refine le_antisymm (oligarchy_U_le hδ0 hδ1 hM hmax ρ) ?_
      exact cg_V_lower hδ0 hδ1 hM' (fun _ _ _ => ⟨ystar, le_rfl⟩) _ ⟨ρ, hρ, rfl⟩
    have hρ := hS.cont hδ0 hδ1 hM' h
    have hos := (hρ.root hδ0 hδ1 hM').2 y
    have h1 := hval _ (hρ.cont hδ0 hδ1 hM' [((cg_cont σ h []).1, y)])
    have h2 := hval _ hρ
    have hrec := cg_U_rec hδ0 hδ1 hM' (cg_cont σ h)
    have h3 := hval _ (hρ.cont hδ0 hδ1 hM' [cg_cont σ h []])
    rw [h1, h2] at hos
    rw [h2, h3] at hrec
    have e : cg_cont σ h [] = σ h := by simp [cg_cont]
    rw [e] at hos hrec
    have hd : 0 < 1 - δ := by linarith
    have : R (σ h).2 = R ystar := by nlinarith
    rw [this]
    nlinarith
  · intro hopt h
    refine ⟨mem_univ _, fun g => ?_⟩
    have hb : ∀ y, R y ≤ R (σ h).2 := hopt h
    refine (oligarchy_U_le hδ0 hδ1 hM hb _).trans ?_
    apply cg_le_pathValue hδ0 hδ1 hM'
    intro t
    rw [cg_path_spec]
    simp only [cg_cont]
    exact hopt _ _

/-- Acemoglu, Proposition 22.7 / Exercise 22.9, MS p. 959: with a unique maximiser `y*` of the
elite's payoff, the unique SPE prescribes `y*` after every history; it is the (history
independent, hence Markov) MPE. -/
theorem oligarchy_unique_spe {δ M : ℝ} {R : Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ y, |R y| ≤ M) {ystar : Y} (hmax : ∀ y, y ≠ ystar → R y < R ystar)
    (σ : CGProfile Unit Y) :
    cg_IsSPE δ (fun _ y => R y) univ σ ↔ σ = fun _ => ((), ystar) := by
  have hle : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  rw [oligarchy_spe_iff hδ0 hδ1 hM hle]
  constructor
  · intro h
    funext k
    have := h k ystar
    have hk : (σ k).2 = ystar := by
      by_contra hne
      exact absurd (hmax _ hne) (not_lt.2 this)
    exact Prod.ext rfl hk
  · rintro rfl h y
    exact hle y

/-- A bound `|R| ≤ |a| + |b|` from `a ≤ R ≤ b`. -/
theorem oligarchy_abs_le {R : Y → ℝ} {a b : ℝ} (ha : ∀ y, a ≤ R y) (hb : ∀ y, R y ≤ b) (y : Y) :
    |R y| ≤ |a| + |b| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, ha y],
    by linarith [le_abs_self b, abs_nonneg a, hb y]⟩

end NoHoldup

section Instances

/-- Net revenue per worker is nonnegative on `τ ≤ 1`. -/
theorem oligarchy_netRev_nonneg {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) (hτ : τ ≤ 1) : 0 ≤ elite_netRev α β A τ := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ]
  have := taxGrowth_cdKhat_nonneg (α := α) hβ hA hτ
  have : 0 < 1 - α := by linarith
  positivity

/-- Acemoglu, Proposition 22.2 (Cobb–Douglas case, MS pp. 948 and 950) together with
Proposition 22.7: the elite's per-period payoff is `T^e = τ f(k̂(τ))/θ^e`; the unique SPE of
the elite's tax game prescribes `τ̂ = 1 − α` after every history, and it is the MPE. -/
theorem proposition_22_2_cd {α β A θe : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hA : 0 < A) (hθe : 0 < θe) (σ : CGProfile Unit ↥(Icc (0 : ℝ) 1)) :
    cg_IsSPE β (fun _ (y : ↥(Icc (0 : ℝ) 1)) => taxGrowth_cdRevenue α β A y / θe) univ σ ↔
      σ = fun _ => ((), ⟨1 - α, by constructor <;> linarith⟩) := by
  set ystar : ↥(Icc (0 : ℝ) 1) := ⟨1 - α, by constructor <;> linarith⟩
  have hmax : ∀ y : ↥(Icc (0 : ℝ) 1), y ≠ ystar →
      taxGrowth_cdRevenue α β A y / θe < taxGrowth_cdRevenue α β A ystar / θe := by
    intro y hy
    apply div_lt_div_of_pos_right _ hθe
    exact equation_22_2_tauHat hα0 hα1 hβ hA y.2 (fun h => hy (Subtype.ext h))
  have hlo : ∀ y : ↥(Icc (0 : ℝ) 1), 0 ≤ taxGrowth_cdRevenue α β A y / θe := by
    intro y
    unfold taxGrowth_cdRevenue
    have := elite_output_nonneg hα0 hβ hA y.2.2 (α := α) (β := β) (A := A)
    have := y.2.1
    positivity
  have hhi : ∀ y : ↥(Icc (0 : ℝ) 1), taxGrowth_cdRevenue α β A y / θe ≤
      taxGrowth_cdRevenue α β A ystar / θe := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  exact oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ

/-- Acemoglu, Proposition 22.7, MS p. 959, for Proposition 22.4 (MS p. 953): with zero wages
and `0 < φ ≤ 1`, the unique SPE of the elite's game prescribes `τ^e = 0`,
`τ^m = min(1 − α, τ̄)` after every history; it is the unique MPE. -/
theorem proposition_22_7_RE {α β φ θe θm Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ y => elite_payoffRE α β φ θe θm Lbar Ae Am RN y.1.1 y.1.2) univ σ ↔
      σ = fun _ => ((), ⟨(0, min (1 - α) τbar),
        ⟨⟨le_rfl, hτ0.le⟩, ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩⟩⟩) := by
  set ystar : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) := ⟨(0, min (1 - α) τbar),
        ⟨⟨le_rfl, hτ0.le⟩, ⟨le_min (by linarith) hτ0.le, min_le_right _ _⟩⟩⟩
  set R : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) → ℝ :=
    fun y => elite_payoffRE α β φ θe θm Lbar Ae Am RN y.1.1 y.1.2
  have hmax : ∀ y, y ≠ ystar → R y < R ystar := by
    intro y hy
    exact proposition_22_4 hα0 hα1 hβ hφ0 hφ1 hθe hθm hL hAe hAm hτ0 hτ1 y.2.1 y.2.2
      (fun h => hy (Subtype.ext h))
  have hlo : ∀ y, RN / θe ≤ R y := by
    intro y
    have h1 := y.2.1; have h2 := y.2.2
    simp only [R, elite_payoffRE]
    have := oligarchy_netRev_nonneg hα0 hα1 hβ hAe (h1.2.trans hτ1)
    have := elite_output_nonneg hα0 hβ hAe (h1.2.trans hτ1) (α := α) (β := β) (A := Ae)
    have := elite_output_nonneg hα0 hβ hAm (h2.2.trans hτ1) (α := α) (β := β) (A := Am)
    have := h1.1; have := h2.1
    have : 0 ≤ φ / θe * (θe * Lbar * y.1.1 *
        taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae y.1.1) +
        θm * Lbar * y.1.2 * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am y.1.2)) := by positivity
    nlinarith
  have hhi : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  exact oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ

/-- Acemoglu, Proposition 22.7, MS p. 959, for Proposition 22.5 (MS p. 953): with `φ = 0`,
Conditions 22.1–22.2, the unique SPE prescribes `τ^e = 0`, `τ^m = τ̄` after every history. -/
theorem proposition_22_7_FPM {α β θe Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (h22 : condition_22_2 α Ae Am τbar)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ y => elite_payoffFPM α β θe Lbar Ae Am RN y.1.1 y.1.2) univ σ ↔
      σ = fun _ => ((), ⟨(0, τbar), ⟨⟨le_rfl, hτ0.le⟩, ⟨hτ0.le, le_rfl⟩⟩⟩) := by
  set ystar : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) := ⟨(0, τbar), ⟨⟨le_rfl, hτ0.le⟩,
    ⟨hτ0.le, le_rfl⟩⟩⟩
  set R : ↥(Icc (0 : ℝ) τbar ×ˢ Icc (0 : ℝ) τbar) → ℝ :=
    fun y => elite_payoffFPM α β θe Lbar Ae Am RN y.1.1 y.1.2
  have hmax : ∀ y, y ≠ ystar → R y < R ystar := by
    intro y hy
    exact proposition_22_5 hα0 hα1 hβ hL hAe hAm hτ0 hτ1 h22 y.2.1 y.2.2
      (fun h => hy (Subtype.ext h))
  have hlo : ∀ y, RN / θe ≤ R y := by
    intro y
    simp only [R, elite_payoffFPM]
    nlinarith [le_max_right (elite_netRev α β Ae y.1.1 - elite_netRev α β Am y.1.2) 0]
  have hhi : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  exact oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ

/-- Acemoglu, Proposition 22.7, MS p. 959, for Proposition 22.6 (corrected, MS p. 955): with
`τ^e = 0`, Condition 22.1, `0 < φ`, (22.27) and `τ^COM ≤ τ̄ ≤ 1`, the unique SPE prescribes
`τ^m = τ^COM` after every history. -/
theorem proposition_22_7_COM {α β φ θe θm Lbar Ae Am RN τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae)
    (hAm : 0 < Am) (h27 : φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae)
    (hτbar : elite_tauCOM α φ θe Lbar ≤ τbar) (hτbar1 : τbar ≤ 1)
    (σ : CGProfile Unit ↥(Icc (0 : ℝ) τbar)) :
    cg_IsSPE β (fun _ (y : ↥(Icc (0 : ℝ) τbar)) =>
      elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 y) univ σ ↔
      ∀ h, ((σ h).2 : ℝ) = elite_tauCOM α φ θe Lbar := by
  have hb : 0 < φ * (1 - θe * Lbar) / θe := by have := sub_pos.2 he; positivity
  have h4 : 0 < 1 - α := by linarith
  have hp := taxGrowth_peak_mem (c := Lbar * (1 - α)) (by positivity) hb (div_pos hα0 h4)
  have hmem : elite_tauCOM α φ θe Lbar ∈ Icc (0 : ℝ) τbar := ⟨hp.1.le, hτbar⟩
  set ystar : ↥(Icc (0 : ℝ) τbar) := ⟨elite_tauCOM α φ θe Lbar, hmem⟩
  set R : ↥(Icc (0 : ℝ) τbar) → ℝ := fun y => elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 y
  have hmax : ∀ y, y ≠ ystar → R y < R ystar := by
    intro y hy
    exact (proposition_22_6 hα0 hα1 hβ hφ hθe hθm hL he hC hAe hAm h27 hτbar hτbar1 y.2
      (fun h => hy (Subtype.ext h))).2.2
  have hlo : ∀ y, RN / θe ≤ R y := by
    intro y
    have h2 := y.2
    simp only [R, elite_payoffCOM]
    have := elite_output_nonneg hα0 hβ hAe zero_le_one (α := α) (β := β) (A := Ae)
    have := elite_output_nonneg hα0 hβ hAm (h2.2.trans hτbar1) (α := α) (β := β) (A := Am)
    have := h2.1
    have h1e : 0 ≤ 1 - θe * Lbar := by linarith
    have h1m : 0 ≤ 1 - θm * Lbar := by linarith
    split_ifs with hc
    · have : 0 ≤ φ / θe * (θe * Lbar * 0 * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae 0) +
          (1 - θe * Lbar) * y * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am y)) := by positivity
      nlinarith
    · have : 0 ≤ φ / θe * ((1 - θm * Lbar) * 0 * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae 0) +
          θm * Lbar * y * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am y)) := by positivity
      linarith
  have hhi : ∀ y, R y ≤ R ystar := fun y => by
    by_cases h : y = ystar
    · rw [h]
    · exact (hmax y h).le
  rw [oligarchy_unique_spe hβ.le hβ1 (oligarchy_abs_le hlo hhi) hmax σ]
  constructor
  · rintro rfl h; rfl
  · intro h
    funext k
    exact Prod.ext rfl (Subtype.ext (h k))

end Instances

section Trigger

variable {X Y : Type*}

/-- A history-independent profile repeating `q` is an SPE iff `q` is competitive and the
government's action is a static best response to the private action (the "only if" direction
of Miao's `cg_nash_repetition_spe`). -/
theorem oligarchy_const_spe_iff {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (q : X × Y) :
    cg_IsSPE δ r C (fun _ => q) ↔ q ∈ C ∧ ∀ y, r q.1 y ≤ r q.1 q.2 := by
  constructor
  · intro hS
    have hroot := hS.root hδ0 hδ1 hM
    refine ⟨hroot.1, fun y => ?_⟩
    have h := hroot.2 y
    have e : ∀ k, cg_cont (fun _ : List (X × Y) => q) k = fun _ => q := fun k => rfl
    rw [e, cg_U_const hδ0 hδ1] at h
    have : 0 < 1 - δ := by linarith
    nlinarith
  · rintro ⟨hC, hN⟩
    exact (cg_nash_repetition_spe hδ0 hδ1 hM hC hN).1

/-- The trigger-strategy profile (MS p. 961): play `q₀` as long as every past outcome was `q₀`,
otherwise play the punishment `q^N` forever. -/
noncomputable def oligarchy_trigger (q0 qN : X × Y) : CGProfile X Y := fun h =>
  @ite _ (∀ p ∈ h, p = q0) (Classical.propDecidable _) q0 qN

/-- Along any on-path history the trigger profile keeps playing `q₀`. -/
theorem oligarchy_trigger_path (q0 qN : X × Y) (h : List (X × Y)) (hon : ∀ p ∈ h, p = q0) :
    cg_path (cg_cont (oligarchy_trigger q0 qN) h) = fun _ => q0 := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [cg_path_spec]
    simp only [cg_cont, oligarchy_trigger]
    rw [ite_eq_left]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hon p hp
    · simp only [cg_prefix, List.mem_map, List.mem_range] at hp
      obtain ⟨s, hs, rfl⟩ := hp
      exact ih s hs

/-- On-path value of the trigger profile: `r(q₀)`. -/
theorem oligarchy_trigger_U_on {δ : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (q0 qN : X × Y) (h : List (X × Y)) (hon : ∀ p ∈ h, p = q0) :
    cg_U δ r (cg_cont (oligarchy_trigger q0 qN) h) = r q0.1 q0.2 := by
  unfold cg_U
  rw [oligarchy_trigger_path q0 qN h hon, cg_pathValue_const hδ0 hδ1]

/-- Off the path the trigger profile is the constant punishment. -/
theorem oligarchy_trigger_off (q0 qN : X × Y) (h : List (X × Y)) (hoff : ¬ ∀ p ∈ h, p = q0) :
    cg_cont (oligarchy_trigger q0 qN) h = fun _ => qN := by
  funext k
  simp only [cg_cont, oligarchy_trigger]
  rw [ite_eq_right]
  intro hall
  exact hoff (fun p hp => hall p (List.mem_append_left _ hp))

/-- Trigger strategies (MS pp. 961–962): with `q₀, q^N` competitive and `q^N` a static best
response (so reverting to it forever is an SPE), the trigger profile is an SPE iff no one-shot
deviation `η ≠ q₀.2` followed by punishment pays:
`(1 − δ) r(q₀.1, η) + δ r(q^N) ≤ r(q₀)`. -/
theorem oligarchy_trigger_spe_iff {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {q0 qN : X × Y} (hq0 : q0 ∈ C) (hqN : qN ∈ C)
    (hN : ∀ y, r qN.1 y ≤ r qN.1 qN.2) :
    cg_IsSPE δ r C (oligarchy_trigger q0 qN) ↔
      ∀ η, η ≠ q0.2 → (1 - δ) * r q0.1 η + δ * r qN.1 qN.2 ≤ r q0.1 q0.2 := by
  have hroot : oligarchy_trigger q0 qN [] = q0 := by
    simp [oligarchy_trigger]
  have hdev : ∀ (h : List (X × Y)) (η : Y), η ≠ q0.2 →
      ¬ ∀ p ∈ h ++ [(q0.1, η)], p = q0 := by
    intro h η hη hall
    have := hall (q0.1, η) (List.mem_append_right _ (List.mem_singleton_self _))
    exact hη (by rw [← this])
  rw [cg_isSPE_iff_oneShot hδ0 hδ1 hM]
  constructor
  · intro hO η hη
    have h := (hO []).2 η
    rw [cg_cont_nil, hroot] at h
    have e := oligarchy_trigger_off q0 qN [(q0.1, η)] (by simpa using hdev [] η hη)
    rw [e, cg_U_const hδ0 hδ1] at h
    have e2 := oligarchy_trigger_U_on (r := r) hδ0 hδ1 q0 qN [] (by simp)
    rw [cg_cont_nil] at e2
    rw [e2] at h
    exact h
  · intro hcond h
    by_cases hon : ∀ p ∈ h, p = q0
    · have h0 : cg_cont (oligarchy_trigger q0 qN) h [] = q0 := by
        have hon' : ∀ p ∈ h ++ [], p = q0 := by simpa using hon
        simp only [cg_cont, oligarchy_trigger]
        exact ite_eq_left hon'
      refine ⟨by rw [h0]; exact hq0, fun η => ?_⟩
      rw [h0, cg_cont_cont, oligarchy_trigger_U_on hδ0 hδ1 q0 qN h hon]
      by_cases hη : η = q0.2
      · have hon' : ∀ p ∈ h ++ [(q0.1, η)], p = q0 := by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hon p hp
          · rw [List.mem_singleton.1 hp, hη]
        rw [oligarchy_trigger_U_on hδ0 hδ1 q0 qN _ hon', hη]
        linarith
      · rw [oligarchy_trigger_off q0 qN _ (hdev h η hη), cg_U_const hδ0 hδ1]
        exact hcond η hη
    · rw [oligarchy_trigger_off q0 qN h hon]
      exact ((oligarchy_const_spe_iff hδ0 hδ1 hM qN).2 ⟨hqN, hN⟩).root hδ0 hδ1 hM

end Trigger

section Holdup

/-- The holdup game (MS p. 960): private action `x` = the tax entrepreneurs expect when they
invest (capital `k̂(x)`), government action `y` = the tax set afterwards, both in `[0, τ̄]`; the
elite's revenue is `K y (1 − x)^γ` (`γ = α/(1 − α)`, zero wages, `K > 0` collects
`φβ^γA^mθ^mL̄/α`). -/
noncomputable def oligarchy_holdupR (K γ τbar : ℝ) (x y : ↥(Icc (0 : ℝ) τbar)) : ℝ :=
  K * (y : ℝ) * (1 - (x : ℝ)) ^ γ

/-- Competitive pairs of the holdup game: investment anticipates the tax correctly. -/
def oligarchy_holdupC (τbar : ℝ) : Set (↥(Icc (0 : ℝ) τbar) × ↥(Icc (0 : ℝ) τbar)) :=
  {p | (p.1 : ℝ) = p.2}

/-- The holdup payoff is bounded by `K`. -/
theorem oligarchy_holdupR_abs {K γ τbar : ℝ} (hK : 0 < K) (hγ : 0 ≤ γ) (hτ : τbar ≤ 1)
    (x y : ↥(Icc (0 : ℝ) τbar)) : |oligarchy_holdupR K γ τbar x y| ≤ K := by
  unfold oligarchy_holdupR
  have hx := x.2; have hy := y.2
  have h1 : 0 ≤ (1 - (x : ℝ)) ^ γ := Real.rpow_nonneg (by linarith [hx.2]) _
  have h2 : (1 - (x : ℝ)) ^ γ ≤ 1 := Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hγ
  rw [abs_of_nonneg (by have := hy.1; positivity)]
  have : (y : ℝ) * (1 - (x : ℝ)) ^ γ ≤ 1 := by
    calc (y : ℝ) * (1 - (x : ℝ)) ^ γ ≤ 1 * 1 :=
          mul_le_mul (hy.2.trans hτ) h2 h1 zero_le_one
      _ = 1 := by ring
  nlinarith

/-- Acemoglu, Proposition 22.8, MS p. 960: with holdup the unique Markov (history-independent)
SPE has `τ^m = τ^HP = τ̄`: a constant profile `q` is an SPE iff `q = (τ̄, τ̄)`. -/
theorem proposition_22_8 {K γ τbar δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (q : ↥(Icc (0 : ℝ) τbar) × ↥(Icc (0 : ℝ) τbar)) :
    cg_IsSPE δ (oligarchy_holdupR K γ τbar) (oligarchy_holdupC τbar) (fun _ => q) ↔
      (q.1 : ℝ) = τbar ∧ (q.2 : ℝ) = τbar := by
  rw [oligarchy_const_spe_iff hδ0 hδ1 (oligarchy_holdupR_abs hK hγ.le hτ1)]
  set top : ↥(Icc (0 : ℝ) τbar) := ⟨τbar, hτ0.le, le_rfl⟩
  constructor
  · rintro ⟨hC, hN⟩
    have hC' : (q.1 : ℝ) = q.2 := hC
    have h := hN top
    unfold oligarchy_holdupR at h
    have htop : (top : ℝ) = τbar := rfl
    rw [htop] at h
    by_cases hx : (q.1 : ℝ) < 1
    · have hp : 0 < (1 - (q.1 : ℝ)) ^ γ := Real.rpow_pos_of_pos (by linarith) _
      have : τbar ≤ q.2 := by
        have h' : (K * (1 - (q.1 : ℝ)) ^ γ) * τbar ≤ (K * (1 - (q.1 : ℝ)) ^ γ) * q.2 := by
          linarith [h]
        exact le_of_mul_le_mul_left h' (mul_pos hK hp)
      have h2 := q.2.2.2
      constructor <;> linarith
    · have h1 := q.1.2.2
      constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨show (q.1 : ℝ) = q.2 by rw [h1, h2], fun y => ?_⟩
    unfold oligarchy_holdupR
    rw [h2]
    have hy := y.2.2
    have h0 : 0 ≤ (1 - (q.1 : ℝ)) ^ γ := Real.rpow_nonneg (by linarith [q.1.2.2]) _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK.le) h0
    linarith

/-- Acemoglu, (22.31)–(22.32), MS p. 961: the trigger profile's discounted transfers (22.31)
exceed the best one-period deviation (22.32) iff `β ≥ α`. -/
theorem equation_22_31_22_32 {α β φ Am θm Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hφ : 0 < φ) (hAm : 0 < Am) (hθm : 0 < θm) (hL : 0 < Lbar) :
    φ * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am * θm * Lbar ≤
        φ / (1 - β) * (1 - α) * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am *
          θm * Lbar ↔ α ≤ β := by
  set P := φ * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am * θm * Lbar with hP
  have hP0 : 0 < P := by
    have := Real.rpow_pos_of_pos hα0 (-(1 - 2 * α) / (1 - α))
    have := Real.rpow_pos_of_pos hβ0 (α / (1 - α))
    positivity
  have e : φ / (1 - β) * (1 - α) * α ^ (-(1 - 2 * α) / (1 - α)) * β ^ (α / (1 - α)) * Am *
      θm * Lbar = (1 - α) / (1 - β) * P := by rw [hP]; ring
  have hb : 0 < 1 - β := by linarith
  rw [e]
  constructor
  · intro h
    have h2 : 1 * P ≤ (1 - α) / (1 - β) * P := by linarith
    have h3 := le_of_mul_le_mul_right h2 hP0
    rw [le_div_iff₀ hb] at h3
    linarith
  · intro h
    have h3 : 1 ≤ (1 - α) / (1 - β) := by rw [le_div_iff₀ hb]; linarith
    nlinarith

/-- The maximal Laffer revenue: `τ(1 − τ)^{α/(1−α)} ≤ (1 − α)α^{α/(1−α)}` on `[0, 1]`. -/
theorem oligarchy_laffer_le {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    τ * (1 - τ) ^ (α / (1 - α)) ≤ (1 - α) * α ^ (α / (1 - α)) := by
  have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
  by_cases h : τ = 1 - α
  · rw [h, show 1 - (1 - α) = α by ring]
  · have := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hτ (by rw [hm]; exact h)
    rw [hm, show 1 - (1 - α) = α by ring] at this
    exact this.le

/-- Acemoglu, Proposition 22.9 and Exercise 22.11(1), MS p. 961 (corrected hypothesis: the
derivation, with zero wages and (22.31)–(22.32), is the case where Condition 22.1 *fails*; the
statement says it holds). With `τ̄ = 1`, the trigger profile "tax `1 − α` while the history is
`(1 − α, 1 − α)` only, else tax `1` (and entrepreneurs invest nothing) forever" is an SPE iff
`β ≥ α`, and its path taxes `1 − α` at every date. -/
theorem proposition_22_9 {α β K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hK : 0 < K) :
    let a : ↥(Icc (0 : ℝ) 1) := ⟨1 - α, by constructor <;> linarith⟩
    let one : ↥(Icc (0 : ℝ) 1) := ⟨1, zero_le_one, le_rfl⟩
    (cg_IsSPE β (oligarchy_holdupR K (α / (1 - α)) 1) (oligarchy_holdupC 1)
        (oligarchy_trigger (a, a) (one, one)) ↔ α ≤ β) ∧
      cg_path (oligarchy_trigger (a, a) (one, one)) = fun _ => (a, a) := by
  intro a one
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  refine ⟨?_, by simpa [cg_cont_nil] using oligarchy_trigger_path (a, a) (one, one) [] (by simp)⟩
  have hM := oligarchy_holdupR_abs hK hγ.le le_rfl
  have hr0 : ∀ y, oligarchy_holdupR K (α / (1 - α)) 1 one y = 0 := by
    intro y
    simp [oligarchy_holdupR, one, Real.zero_rpow hγ.ne']
  rw [oligarchy_trigger_spe_iff hβ0 hβ1 hM (show (a, a) ∈ oligarchy_holdupC 1 from rfl)
    (show (one, one) ∈ oligarchy_holdupC 1 from rfl) (fun y => by rw [hr0, hr0])]
  have hra : ∀ η : ↥(Icc (0 : ℝ) 1), oligarchy_holdupR K (α / (1 - α)) 1 a η =
      K * η * α ^ (α / (1 - α)) := by
    intro η; simp [oligarchy_holdupR, a]
  have hp : 0 < α ^ (α / (1 - α)) := Real.rpow_pos_of_pos hα0 _
  simp only [hra, hr0, mul_zero, add_zero]
  constructor
  · intro h
    have h1 := h one (fun h' => by
      have := congrArg Subtype.val h'
      simp [one, a] at this
      linarith)
    simp only [one] at h1
    have : (1 - β) * (K * α ^ (α / (1 - α))) ≤ (1 - α) * (K * α ^ (α / (1 - α))) := by
      nlinarith
    have := le_of_mul_le_mul_right this (mul_pos hK hp)
    linarith
  · intro h η _
    have hη := η.2.2
    simp only [a]
    have h1 : (1 - β) * (η : ℝ) ≤ 1 - α := by nlinarith [η.2.1]
    have := mul_le_mul_of_nonneg_right h1 (mul_pos hK hp).le
    nlinarith

/-- Acemoglu, MS pp. 960–961: with `τ̄ = 1` the holdup MPE gives the elite nothing (the middle
class stop investing), while the trigger SPE of Proposition 22.9 gives `K(1 − α)α^{α/(1−α)} > 0`
per period (and the middle class invest): the MPE is Pareto inefficient. -/
theorem proposition_22_9_improves {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 < K) :
    oligarchy_holdupR K (α / (1 - α)) 1 ⟨1, zero_le_one, le_rfl⟩ ⟨1, zero_le_one, le_rfl⟩ = 0 ∧
      0 < oligarchy_holdupR K (α / (1 - α)) 1 ⟨1 - α, by constructor <;> linarith⟩
        ⟨1 - α, by constructor <;> linarith⟩ := by
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  constructor
  · simp [oligarchy_holdupR, Real.zero_rpow hγ.ne']
  · simp only [oligarchy_holdupR, sub_sub_cancel]
    have := Real.rpow_pos_of_pos hα0 (α / (1 - α))
    have : 0 < 1 - α := by linarith
    positivity

/-- Acemoglu, Exercise 22.11(2), MS p. 1015 (`τ̄ < 1`): the MPE value `Kτ̄(1 − τ̄)^γ`
(Proposition 22.8) is the worst SPE value. -/
theorem exercise_22_11_worst {K γ τbar δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : CGProfile ↥(Icc (0 : ℝ) τbar) ↥(Icc (0 : ℝ) τbar))
    (hσ : cg_IsSPE δ (oligarchy_holdupR K γ τbar) (oligarchy_holdupC τbar) σ) :
    K * τbar * (1 - τbar) ^ γ ≤ cg_U δ (oligarchy_holdupR K γ τbar) σ := by
  have hM := oligarchy_holdupR_abs hK hγ.le hτ1
  refine cg_V_lower hδ0 hδ1 hM (fun x y hxy => ⟨⟨τbar, hτ0.le, le_rfl⟩, ?_⟩) _ ⟨σ, hσ, rfl⟩
  unfold oligarchy_holdupR
  have hx := x.2
  have : (1 - τbar) ^ γ ≤ (1 - (x : ℝ)) ^ γ :=
    Real.rpow_le_rpow (by linarith) (by linarith [hx.2]) hγ.le
  exact mul_le_mul_of_nonneg_left this (mul_pos hK hτ0).le

/-- Acemoglu, Exercise 22.11(2), MS p. 1015: stationary SPE with `τ̄ < 1`. A constant tax path
`τ₀ ∈ [0, τ̄]` is the outcome of some SPE iff
`(1 − δ)Kτ̄(1 − τ₀)^γ + δKτ̄(1 − τ̄)^γ ≤ Kτ₀(1 − τ₀)^γ` (deviate to `τ̄` once, then the worst
SPE, which is the MPE); the trigger profile with Nash reversion to `(τ̄, τ̄)` then supports it. -/
theorem exercise_22_11_stationary {K γ τbar δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hτ0 : 0 < τbar)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (t0 : ↥(Icc (0 : ℝ) τbar)) :
    (∃ σ, cg_IsSPE δ (oligarchy_holdupR K γ τbar) (oligarchy_holdupC τbar) σ ∧
        cg_path σ = fun _ => (t0, t0)) ↔
      (1 - δ) * (K * τbar * (1 - (t0 : ℝ)) ^ γ) + δ * (K * τbar * (1 - τbar) ^ γ) ≤
        K * t0 * (1 - (t0 : ℝ)) ^ γ := by
  have hM := oligarchy_holdupR_abs hK hγ.le hτ1
  set top : ↥(Icc (0 : ℝ) τbar) := ⟨τbar, hτ0.le, le_rfl⟩
  constructor
  · rintro ⟨σ, hσ, hpath⟩
    have h0 : σ [] = (t0, t0) := by
      have := congrFun hpath 0
      simpa [cg_path] using this
    have hroot := (hσ.root hδ0 hδ1 hM).2 top
    have hU : cg_U δ (oligarchy_holdupR K γ τbar) σ = oligarchy_holdupR K γ τbar t0 t0 := by
      unfold cg_U; rw [hpath, cg_pathValue_const hδ0 hδ1]
    have hw := exercise_22_11_worst hK hγ hτ0 hτ1 hδ0 hδ1 _
      (hσ.cont hδ0 hδ1 hM [((σ []).1, top)])
    rw [hU, h0] at hroot
    rw [h0] at hw
    simp only [oligarchy_holdupR] at hroot ⊢
    have := mul_le_mul_of_nonneg_left hw hδ0
    linarith
  · intro h
    refine ⟨oligarchy_trigger (t0, t0) (top, top), ?_,
      by simpa [cg_cont_nil] using oligarchy_trigger_path (t0, t0) (top, top) [] (by simp)⟩
    have hN : ∀ y, oligarchy_holdupR K γ τbar top y ≤ oligarchy_holdupR K γ τbar top top := by
      intro y
      unfold oligarchy_holdupR
      have hy := y.2.2
      have h0 : 0 ≤ (1 - τbar) ^ γ := Real.rpow_nonneg (by linarith) _
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK.le) h0
      simpa [top] using this
    rw [oligarchy_trigger_spe_iff hδ0 hδ1 hM (show (t0, t0) ∈ oligarchy_holdupC τbar from rfl)
      (show (top, top) ∈ oligarchy_holdupC τbar from rfl) hN]
    intro η _
    unfold oligarchy_holdupR
    have hη := η.2.2
    have h0 : 0 ≤ (1 - (t0 : ℝ)) ^ γ := Real.rpow_nonneg (by linarith [t0.2.2]) _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη hK.le) h0) (by linarith : (0 : ℝ) ≤ 1 - δ)
    simp only [top] at h ⊢
    nlinarith

/-- Acemoglu, Exercise 22.11(2), MS p. 1015: no SPE of the holdup game gives the elite more
than the revenue-maximising `K(1 − α)α^{α/(1−α)}`, so whenever `1 − α ≤ τ̄` and the stationary
condition holds at `τ₀ = 1 − α`, the trigger profile at `1 − α` is the best SPE. -/
theorem exercise_22_11_best {α K τbar δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 < K)
    (hτ1 : τbar ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : CGProfile ↥(Icc (0 : ℝ) τbar) ↥(Icc (0 : ℝ) τbar))
    (hσ : cg_IsSPE δ (oligarchy_holdupR K (α / (1 - α)) τbar) (oligarchy_holdupC τbar) σ) :
    cg_U δ (oligarchy_holdupR K (α / (1 - α)) τbar) σ ≤ K * ((1 - α) * α ^ (α / (1 - α))) := by
  have hγ : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hM := oligarchy_holdupR_abs hK hγ.le hτ1
  have := cg_V_subset_Icc hδ0 hδ1 hM (a := 0) (b := K * ((1 - α) * α ^ (α / (1 - α))))
    (fun p hp => by
      have hp' : (p.1 : ℝ) = p.2 := hp
      unfold oligarchy_holdupR
      rw [hp']
      have hx := p.2.2
      have h0 : 0 ≤ (1 - (p.2 : ℝ)) ^ (α / (1 - α)) := Real.rpow_nonneg (by linarith [hx.2]) _
      refine ⟨by have := hx.1; positivity, ?_⟩
      have := oligarchy_laffer_le hα0 hα1 ⟨hx.1, hx.2.trans hτ1⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hK.le) ⟨σ, hσ, rfl⟩
  exact this.2

end Holdup

end Acemoglu.PoliticalEconomy
