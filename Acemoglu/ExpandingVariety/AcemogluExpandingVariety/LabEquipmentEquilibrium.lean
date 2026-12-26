/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.LabEquipment
import AcemogluNeoclassicalGrowth.Household

/-! # The lab-equipment model: equilibrium, balanced growth and transitional dynamics

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.2–13.1.4 (MS pp. 476–480),
Propositions 13.1–13.2 and Exercises 13.3–13.5, 13.7 (MS pp. 498–499).

The equilibrium is stated for a general version of the model (`LabEquipEquilibrium`), with
R&D productivity `η`, entry cost `c_R` per unit of R&D, per-firm profit flow `π̄` and net output
per variety `κ` (the resource constraint is `C + Z = κN`); the book's model is `c_R = 1`,
`π̄ = βL`, `κ = β(2−β)L/(1−β)` (`labEquipmentEquilibrium`). The general form is reused for the
policy exercises. The interest rate is an arbitrary continuous path; the firm value is the
present value (13.7); free entry is in complementary-slackness form (13.14); the TVC is (13.17).

* Ex 13.4 / §13.1.4: under `ρc_R < ηπ̄`, free entry binds at every date in **every** equilibrium
  (`exercise_13_4`): where `ηV < c_R` there is no entry, so `C = κN` is locally constant and
  `r = ρ` (`labEquip_rate_no_entry`), and then `V̇ = ρV − π̄` is bounded below zero, driving
  `V` negative, against (13.7). Hence `r ≡ ηπ̄/c_R` (`labEquip_rate_of_entry`).
* With `r` constant, the Euler equation and the resource constraint leave one free constant;
  the TVC kills it (`labEquip_path_of_entry`, via AKMM `ak_footnote_24_general`).
* The balanced path is an equilibrium (`labEquip_bgp_equilibrium`), so the equilibrium exists
  and is unique (`labEquip_equilibrium_unique`).
* Book model: (13.18)–(13.20) (`equation_13_18`, `equation_13_18_rstar`, `equation_13_19`,
  `equation_13_20`), Ex 13.7 TVC iff (13.21)'s second half (`exercise_13_7`, from AKMM
  `romer_tvc_iff`), Proposition 13.1 (`proposition_13_1`), Proposition 13.2
  (`proposition_13_2`).
* Ex 13.4, converse direction: with `ηπ̄ < ρc_R` no equilibrium has entry at every date
  (`exercise_13_4_converse`), and the no-entry path is an equilibrium (`labEquip_no_entry_eqm`).
* Ex 13.3: the equilibrium consumption plan is optimal for the household (Chapter 8's
  `household_sufficiency`, assets `NV`, wage bill `wL`) (`exercise_13_3`).
* Ex 13.5: `g_C > g` contradicts `C ≤ Y` (`exercise_13_5_1`); on a balanced path the
  resource constraint forces `g_C = g` (`exercise_13_5`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section LabEquipmentEquilibrium

/-- Acemoglu, §13.1.2, MS pp. 476–478: **an equilibrium** of the lab-equipment model in a
general form. With the static allocation (13.9)–(13.13) substituted, the dynamic objects are
`N, C, Z` (varieties, consumption, R&D), the interest rate `r` (continuous) and the value `V` of a
patent. Conditions on `[0, ∞)`: (13.4) `Ṅ = ηZ`, `Z ≥ 0`; the resource constraint (13.3) with
(13.15), `C + Z = κN`; the Euler equation (13.16) with `C > 0`; the value (13.7) of the profit
flow `π̄`; free entry (13.14) `ηV ≤ c_R`, `(ηV − c_R)Z = 0`; and the TVC (13.17). -/
structure LabEquipEquilibrium (η cR prof κ ρ θ N0 : ℝ) (N C Z r V : ℝ → ℝ) : Prop where
  init : N 0 = N0
  r_cont : Continuous r
  ndot : ∀ t, 0 ≤ t → HasDerivAt N (η * Z t) t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ Z t
  resource : ∀ t, 0 ≤ t → C t + Z t = κ * N t
  c_pos : ∀ t, 0 ≤ t → 0 < C t
  euler : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((r t - ρ) / θ)) t
  value : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r (fun _ => prof) t) atTop (𝓝 (V t))
  free_entry : ∀ t, 0 ≤ t → η * V t ≤ cR
  slack : ∀ t, 0 ≤ t → (η * V t - cR) * Z t = 0
  tvc : Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * (N t * V t)) atTop (𝓝 0)

/-- Acemoglu, §13.1.2, MS p. 478: the book's equilibrium: `c_R = 1`, `π̄ = βL` (13.11), and
`κ = β(2−β)L/(1−β)`, so that `C + Z = κN` is (13.3) with `Y = NL/(1−β)` (13.12) and
`X = (1−β)NL` (13.15) (`labEquip_resource_iff`). -/
def labEquipmentEquilibrium (β η L ρ θ N0 : ℝ) (N C Z r V : ℝ → ℝ) : Prop :=
  LabEquipEquilibrium η 1 (β * L) (labEquip_kappa β L) ρ θ N0 N C Z r V

/-- Acemoglu, (13.3), (13.12), (13.15), MS pp. 475–478: the resource constraint
`C + X + Z = Y` with `X = (1−β)NL` and `Y = NL/(1−β)` is `C + Z = κN`. -/
theorem labEquip_resource_iff {β L N C Z : ℝ} (hβ1 : β < 1) :
    C + (1 - β) * N * L + Z = N * L / (1 - β) ↔ C + Z = labEquip_kappa β L * N := by
  have h := (labEquip_net_output (N := N) (L := L) hβ1).1
  constructor <;> intro h' <;> linarith

/-- The BGP interest rate `r* = ηπ̄/c_R` of the general model. -/
noncomputable def labEquip_rstar (η cR prof : ℝ) : ℝ := η * prof / cR

/-- The BGP growth rate `g = (r* − ρ)/θ` of the general model. -/
noncomputable def labEquip_g (η cR prof ρ θ : ℝ) : ℝ := (labEquip_rstar η cR prof - ρ) / θ

/-- In an equilibrium the value solves the HJB equation (13.8) (from `equation_13_8`). -/
theorem labEquip_hjb {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt V (r t * V t - prof) (Ici t) t ∧
      (0 < t → HasDerivAt V (r t * V t - prof) t) :=
  equation_13_8 hE.r_cont continuous_const hE.value ht

/-- Acemoglu, §13.1.4 and Exercise 13.4, MS pp. 480, 498: **where free entry is slack the
interest rate is `ρ`**. If `ηV(t) < c_R` then, by continuity, there is no entry just after
`t`, so `C = κN` with `N` locally constant there, `Ċ(t) = 0`, and (13.16) gives `r(t) = ρ`. -/
theorem labEquip_rate_no_entry {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t)
    (hlt : η * V t < cR) : r t = ρ := by
  have hVc : ContinuousWithinAt V (Ici t) t := (labEquip_hjb hE ht).1.continuousWithinAt
  have hev : ∀ᶠ s in 𝓝[≥] t, η * V s < cR := (hVc.const_mul η).eventually_lt_const hlt
  have hZ : ∀ᶠ s in 𝓝[≥] t, Z s = 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hst
    rcases mul_eq_zero.mp (hE.slack s (ht.trans hst)) with h | h
    · linarith
    · exact h
  have hZt : Z t = 0 := hZ.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
  have hCeq : C =ᶠ[𝓝[≥] t] fun s => κ * N s := by
    filter_upwards [hZ, self_mem_nhdsWithin] with s hs hst
    have := hE.resource s (ht.trans hst)
    linarith
  have hCt : C t = κ * N t := by
    have := hE.resource t ht
    linarith
  have h1 : HasDerivWithinAt C (κ * (η * Z t)) (Ici t) t :=
    ((hE.ndot t ht).const_mul κ).hasDerivWithinAt.congr_of_eventuallyEq hCeq hCt
  have h2 := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.euler t ht).hasDerivWithinAt h1
  rw [hZt, mul_zero, mul_zero] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (hE.c_pos t ht).ne'
  · rcases div_eq_zero_iff.mp h with h' | h'
    · linarith
    · exact absurd h' hθ.ne'

/-- Acemoglu, Exercise 13.4 and §13.1.4, MS pp. 480, 498: **free entry binds at every date**.
If `ρc_R < ηπ̄` (in the book `ρ < ηβL`, the first half of (13.21)), every equilibrium has
`ηV(t) = c_R` for all `t ≥ 0`. If `ηV(t₁) < c_R`, then `r = ρ` wherever the inequality holds, so
`V̇ = ρV − π̄ < 0` there; a barrier argument keeps `V` below `V(t₁)` and then `V` falls at a
rate bounded away from zero, becoming negative, against `V ≥ 0` from (13.7). -/
theorem exercise_13_4 {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hprof : 0 < prof) (hgrow : ρ * cR < η * prof) :
    ∀ t, 0 ≤ t → η * V t = cR := by
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht =>
    labEquip_value_nonneg (fun _ => hprof.le) hE.value ht
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hne⟩ := hcon
  have hlt1 : η * V t1 < cR := lt_of_le_of_ne (hE.free_entry t1 ht1) hne
  have hcont : ∀ b, ContinuousOn V (Icc t1 b) := fun b x hx => by
    rcases eq_or_lt_of_le (ht1.trans hx.1) with h0 | hpos
    · refine ((labEquip_hjb hE (ht1.trans hx.1)).1.continuousWithinAt).mono fun y hy => ?_
      rw [← h0]
      exact Set.mem_Ici.mpr (ht1.trans hy.1)
    · exact ((labEquip_hjb hE (ht1.trans hx.1)).2 hpos).continuousAt.continuousWithinAt
  set ε := cR / η - V t1 with hεdef
  have hε : 0 < ε := by
    have : V t1 < cR / η := by rw [lt_div_iff₀' hη]; exact hlt1
    linarith
  have hprofbd : ρ * (cR / η) < prof := by
    rw [mul_div_assoc', div_lt_iff₀ hη]
    linarith
  have hstay : ∀ x, t1 ≤ x → V x ≤ cR / η - ε := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := fun s => r s * V s - prof)
      (hcont x) (fun s hs => (labEquip_hjb hE (ht1.trans hs.1)).1) (B := fun _ => cR / η - ε)
      (B' := fun _ => 0) (by simp [hεdef]) (fun _ => hasDerivAt_const _ _) ?_
      (right_mem_Icc.mpr hx)
    intro s hs heq
    have hs0 : 0 ≤ s := ht1.trans hs.1
    have heq' : V s = cR / η - ε := heq
    have hVs : V s < cR / η := by linarith
    have hlts : η * V s < cR := by rwa [lt_div_iff₀' hη] at hVs
    rw [labEquip_rate_no_entry hE hθ hs0 hlts]
    nlinarith
  set δ := prof - ρ * (cR / η - ε) with hδdef
  have hδ : 0 < δ := by nlinarith
  have hdec : ∀ x, t1 ≤ x → V x ≤ V t1 - δ * (x - t1) := by
    intro x hx
    refine image_le_of_deriv_right_le_deriv_boundary (f' := fun s => r s * V s - prof)
      (hcont x) (fun s hs => (labEquip_hjb hE (ht1.trans hs.1)).1)
      (B := fun y => V t1 - δ * (y - t1)) (B' := fun _ => -δ) (by simp) (by fun_prop)
      (fun s _ => ?_) (fun s hs => ?_) (right_mem_Icc.mpr hx)
    · have := ((hasDerivAt_id' s).sub_const t1).const_mul δ |>.const_sub (V t1)
      simpa using this.hasDerivWithinAt
    · have hs0 : 0 ≤ s := ht1.trans hs.1
      have hVs := hstay s hs.1
      have hlts : η * V s < cR := by
        have : V s < cR / η := by linarith
        rwa [lt_div_iff₀' hη] at this
      rw [labEquip_rate_no_entry hE hθ hs0 hlts]
      nlinarith
  have hx : t1 ≤ t1 + V t1 / δ + 1 := by
    have : 0 ≤ V t1 / δ := div_nonneg (hV0 t1 ht1) hδ.le
    linarith
  have h1 := hdec _ hx
  have h2 := hV0 _ (ht1.trans hx)
  have h3 : δ * (t1 + V t1 / δ + 1 - t1) = V t1 + δ := by field_simp; ring
  linarith

/-- Acemoglu, §13.1.4, MS p. 480: **if free entry binds at every date, `r ≡ ηπ̄/c_R`**:
differentiating `ηV = c_R` gives `V̇ = 0`, and (13.8) gives `rV = π̄`. -/
theorem labEquip_rate_of_entry {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hcR : 0 < cR)
    (hent : ∀ t, 0 ≤ t → η * V t = cR) {t : ℝ} (ht : 0 ≤ t) :
    r t = labEquip_rstar η cR prof := by
  have hVv : ∀ s, 0 ≤ s → V s = cR / η := fun s hs => by
    rw [eq_div_iff hη.ne', mul_comm]; exact hent s hs
  have hc : HasDerivWithinAt V 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (cR / η)).congr_of_mem
      (fun y hy => hVv y (ht.trans hy)) (Set.mem_Ici.mpr le_rfl)
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ (labEquip_hjb hE ht).1 hc
  rw [hVv t ht] at h
  unfold labEquip_rstar
  field_simp at h ⊢
  linarith

/-- The general solution of `Ṅ = ηκN − ηC₀e^{gt}` (`ηκ ≠ g`), from AKMM
`ak_footnote_24_general` (with `A − δ = ηκ` and `n + g_{AK} = g`). -/
theorem labEquip_resource_solution {η κ g c0 : ℝ} {N : ℝ → ℝ} (ρ θ : ℝ) (hm : η * κ - g ≠ 0)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * κ * N t - Real.exp (g * t) * c0) t) :
    ∀ t, 0 ≤ t → N t = (N 0 - c0 / (η * κ - g)) * Real.exp (η * κ * t) +
      c0 / (η * κ - g) * Real.exp (g * t) := by
  set n := g - AKMM.Growth.akG (η * κ) 0 ρ θ
  have hng : n + AKMM.Growth.akG (η * κ) 0 ρ θ = g := by simp only [n]; ring
  have hm' : η * κ - 0 - n - AKMM.Growth.akG (η * κ) 0 ρ θ = η * κ - g := by
    simp only [n]; ring
  have h := AKMM.Growth.ak_footnote_24_general (A := η * κ) (δ := 0) (ρ := ρ) (σ := θ) (n := n)
    (c0 := c0) (K := N) (by rw [hm']; exact hm) (fun t ht => by
      rw [hng, sub_zero]; exact hN t ht)
  intro t ht
  rw [h t ht, hm', hng, sub_zero]

/-- Acemoglu, §13.1.3–13.1.4, MS pp. 479–480: **the equilibrium path once free entry binds**.
If `ηV ≡ c_R` on `[0, ∞)` (so `r ≡ r* = ηπ̄/c_R`), `g = (r* − ρ)/θ < r*` and `r* ≤ ηκ`, then
`C(t) = C(0)e^{gt}`, `N(t) = N(0)e^{gt}`, `C(0) = (κ − g/η)N(0)` and `Z = (g/η)N`: the free
constant in the solution of the resource constraint is killed by the TVC (13.17). -/
theorem labEquip_path_of_entry {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hcR : 0 < cR)
    (hent : ∀ t, 0 ≤ t → η * V t = cR)
    (hg : labEquip_g η cR prof ρ θ < labEquip_rstar η cR prof)
    (hκ : labEquip_rstar η cR prof ≤ η * κ) :
    C 0 = (κ - labEquip_g η cR prof ρ θ / η) * N0 ∧
      ∀ t, 0 ≤ t → C t = C 0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        N t = N0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        Z t = labEquip_g η cR prof ρ θ / η * N t := by
  set g := labEquip_g η cR prof ρ θ with hgdef
  set rs := labEquip_rstar η cR prof with hrsdef
  have hr : ∀ t, 0 ≤ t → r t = rs := fun t ht => labEquip_rate_of_entry hE hη hcR hent ht
  have hVv : ∀ s, 0 ≤ s → V s = cR / η := fun s hs => by
    rw [eq_div_iff hη.ne', mul_comm]; exact hent s hs
  have hC : ∀ t, 0 ≤ t → C t = C 0 * Real.exp (g * t) := by
    intro t ht
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => g)
      continuous_const (y := C) (fun s hs => (hE.euler s hs).congr_deriv (by
        rw [hr s hs]; simp only [hgdef, labEquip_g, hrsdef]; ring)) ht
    rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
  have hm : 0 < η * κ - g := by linarith
  have hN := labEquip_resource_solution (c0 := η * C 0) ρ θ hm.ne' (N := N) (fun t ht => by
    have h := hE.ndot t ht
    have hz : Z t = κ * N t - C t := by have := hE.resource t ht; linarith
    rw [hz, hC t ht] at h
    convert h using 1
    ring)
  set Ξ := N 0 - η * C 0 / (η * κ - g)
  set D := η * C 0 / (η * κ - g)
  have hC0 : 0 < C 0 := hE.c_pos 0 le_rfl
  have hD : 0 < D := by positivity
  -- the TVC term splits into a constant times `e^{(ηκ − r*)t}` and a vanishing term
  have hint : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, r s = rs * t := fun t ht => by
    rw [intervalIntegral.integral_congr (g := fun _ => rs) (fun s hs => by
      rw [uIcc_of_le ht] at hs; exact hr s hs.1), intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm]
  have hsecond : Tendsto (fun t => cR / η * D * Real.exp ((g - rs) * t)) atTop (𝓝 0) :=
    (AKMM.Growth.istc_exp_tendsto_zero_iff (by positivity)).mpr (by linarith)
  have hfirst : Tendsto (fun t => cR / η * Ξ * Real.exp ((η * κ - rs) * t)) atTop (𝓝 0) := by
    have h := hE.tvc.sub hsecond
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hint t ht, hN t ht, hVv t ht]
    have e1 : Real.exp (-(rs * t)) * Real.exp (η * κ * t) = Real.exp ((η * κ - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(rs * t)) * Real.exp (g * t) = Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination (cR / η * Ξ) * e1 + (cR / η * D) * e2
  have hΞ : Ξ = 0 := by
    have hle : |cR / η * Ξ| ≤ 0 := by
      refine ge_of_tendsto (hfirst.abs.trans (by simp)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [abs_mul (cR / η * Ξ), abs_of_pos (Real.exp_pos _)]
      have : 1 ≤ Real.exp ((η * κ - rs) * t) := Real.one_le_exp (by nlinarith)
      nlinarith [abs_nonneg (cR / η * Ξ)]
    have h0 : cR / η * Ξ = 0 := abs_nonpos_iff.mp hle
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hN0 : N 0 = D := by simp only [Ξ] at hΞ; linarith
  rw [hE.init] at hN0
  have hC0eq : C 0 = (κ - g / η) * N0 := by
    rw [hN0]
    simp only [D]
    rw [show κ - g / η = (η * κ - g) / η by field_simp, div_mul_div_comm,
      mul_comm (η * κ - g) (η * C 0), mul_div_mul_right _ _ hm.ne', mul_div_cancel_left₀ _ hη.ne']
  refine ⟨hC0eq, fun t ht => ?_⟩
  have hNt : N t = N0 * Real.exp (g * t) := by
    rw [hN t ht, hΞ, hN0]
    simp
  refine ⟨hC t ht, hNt, ?_⟩
  have hz : Z t = κ * N t - C t := by have := hE.resource t ht; linarith
  rw [hz, hC t ht, hC0eq, hNt]
  ring

/-- Acemoglu, §13.1.3, MS pp. 478–479: **the balanced growth path is an equilibrium**. With
`r* = ηπ̄/c_R > 0`, `0 ≤ g = (r* − ρ)/θ < r*`, `g < ηκ` and `N(0) > 0`, the path `r ≡ r*`,
`V ≡ c_R/η`, `N = N(0)e^{gt}`, `C = (κ − g/η)N`, `Z = (g/η)N` satisfies every equilibrium
condition (the value (13.7) via `equation_13_7_of_hjb`). -/
theorem labEquip_bgp_equilibrium {η cR prof κ ρ θ N0 : ℝ} (hη : 0 < η) (hcR : 0 < cR)
    (hprof : 0 < prof) (hN0 : 0 < N0) (hg0 : 0 ≤ labEquip_g η cR prof ρ θ)
    (hg : labEquip_g η cR prof ρ θ < labEquip_rstar η cR prof)
    (hκ : labEquip_g η cR prof ρ θ < η * κ) :
    LabEquipEquilibrium η cR prof κ ρ θ N0
      (fun t => N0 * Real.exp (labEquip_g η cR prof ρ θ * t))
      (fun t => (κ - labEquip_g η cR prof ρ θ / η) * N0 *
        Real.exp (labEquip_g η cR prof ρ θ * t))
      (fun t => labEquip_g η cR prof ρ θ / η * N0 * Real.exp (labEquip_g η cR prof ρ θ * t))
      (fun _ => labEquip_rstar η cR prof) (fun _ => cR / η) := by
  set g := labEquip_g η cR prof ρ θ with hgdef
  set rs := labEquip_rstar η cR prof with hrsdef
  have hrs : 0 < rs := by simp only [hrsdef, labEquip_rstar]; positivity
  have hκg : 0 < κ - g / η := by
    rw [sub_pos, div_lt_iff₀ hη]; linarith
  have hrsV : rs * (cR / η) - prof = 0 := by
    simp only [hrsdef, labEquip_rstar]; field_simp; ring
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  refine ⟨by simp, continuous_const, fun t _ => ?_, fun t _ => by positivity, fun t _ => ?_,
    fun t _ => by positivity, fun t _ => ?_, fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, ?_⟩
  · convert (hexpd t).const_mul N0 using 1
    field_simp
  · ring
  · convert (hexpd t).const_mul ((κ - g / η) * N0) using 1
    simp only [hgdef, labEquip_g]
    ring
  · refine equation_13_7_of_hjb continuous_const continuous_const
      (fun s _ => by rw [hrsV]; exact hasDerivAt_const s _) (fun s _ => ?_) ht
    have h : Tendsto (fun T => cR / η * Real.exp ((-rs) * T) * Real.exp (rs * s)) atTop
        (𝓝 0) := by
      have := ((AKMM.Growth.istc_exp_tendsto_zero_iff (C := cR / η) (b := -rs)
        (by positivity)).mpr (by linarith)).mul_const (Real.exp (rs * s))
      simpa using this
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [mul_div_cancel₀ _ hη.ne']
  · rw [mul_div_cancel₀ _ hη.ne', sub_self, zero_mul]
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := N0 * (cR / η)) (b := g - rs)
      (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : Real.exp (-(t * rs)) * Real.exp (g * t) = Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring

/-- Acemoglu, Propositions 13.1–13.2, MS pp. 479–480, general form: **existence and
uniqueness of the equilibrium**. If `ρc_R < ηπ̄`, `g < r*` (that is `(1−θ)r* < ρ`) and
`r* ≤ ηκ`, then from any `N(0) > 0` the balanced path is an equilibrium, and every
equilibrium has `r ≡ r*`, `ηV ≡ c_R`, and `N`, `C`, `Z` growing at the constant rate `g` from
`t = 0`. -/
theorem labEquip_equilibrium_unique {η cR prof κ ρ θ N0 : ℝ} (hη : 0 < η) (hcR : 0 < cR)
    (hprof : 0 < prof) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (hgrow : ρ * cR < η * prof)
    (hg : labEquip_g η cR prof ρ θ < labEquip_rstar η cR prof)
    (hκ : labEquip_rstar η cR prof ≤ η * κ) :
    (∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V →
      C 0 = (κ - labEquip_g η cR prof ρ θ / η) * N0 ∧
      ∀ t, 0 ≤ t → r t = labEquip_rstar η cR prof ∧ η * V t = cR ∧
        N t = N0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        Z t = labEquip_g η cR prof ρ θ / η * N t := by
  have hg0 : 0 ≤ labEquip_g η cR prof ρ θ := by
    unfold labEquip_g labEquip_rstar
    apply div_nonneg _ hθ.le
    rw [sub_nonneg, le_div_iff₀ hcR]
    linarith
  refine ⟨⟨_, _, _, _, _, labEquip_bgp_equilibrium hη hcR hprof hN0 hg0 hg
    (by linarith)⟩, ?_⟩
  intro N C Z r V hE
  have hent := exercise_13_4 hE hη hρ hθ hprof hgrow
  obtain ⟨hC0, hpath⟩ := labEquip_path_of_entry hE hη hcR hent hg hκ
  refine ⟨hC0, fun t ht => ⟨labEquip_rate_of_entry hE hη hcR hent ht, hent t ht,
    (hpath t ht).2.1, (hpath t ht).1, (hpath t ht).2.2⟩⟩

/-- Acemoglu, Exercise 13.4, MS p. 498, the converse direction: **with `ηπ̄ < ρc_R` there is
no equilibrium with entry at every date**. Free entry binding throughout would give
`r ≡ r* < ρ`, so `g < 0`, and the TVC would force `N(t) = N(0)e^{gt}` to fall, while
`Ṅ = ηZ ≥ 0`. -/
theorem exercise_13_4_converse {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hcR : 0 < cR)
    (hθ : 0 < θ) (hprof : 0 < prof) (hN0 : 0 < N0) (hno : η * prof < ρ * cR)
    (hκ : labEquip_rstar η cR prof ≤ η * κ) : ¬ ∀ t, 0 ≤ t → η * V t = cR := by
  intro hent
  have hrs : 0 < labEquip_rstar η cR prof := by unfold labEquip_rstar; positivity
  have hgneg : labEquip_g η cR prof ρ θ < 0 := by
    unfold labEquip_g labEquip_rstar
    apply div_neg_of_neg_of_pos _ hθ
    rw [sub_neg, div_lt_iff₀ hcR]
    linarith
  obtain ⟨_, hpath⟩ := labEquip_path_of_entry hE hη hcR hent (by linarith) hκ
  have h1 : N 1 < N 0 := by
    rw [(hpath 1 zero_le_one).2.1, (hpath 0 le_rfl).2.1]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have : Real.exp (labEquip_g η cR prof ρ θ) < 1 := Real.exp_lt_one_iff.mpr hgneg
    nlinarith
  have hmono : MonotoneOn N (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hE.ndot t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hE.ndot t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hE.ndot t (interior_subset ht)).deriv]
        exact mul_nonneg hη.le (hE.z_nonneg t (interior_subset ht)))
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  linarith

/-- Acemoglu, §13.1.3, MS p. 478 (the case of no entry): with `ηπ̄ < ρc_R` the path with no
research, `N ≡ N(0)`, `C ≡ κN(0)`, `r ≡ ρ` and `V ≡ π̄/ρ` is an equilibrium (`ηV < c_R`). -/
theorem labEquip_no_entry_eqm {η cR prof κ ρ θ N0 : ℝ} (hρ : 0 < ρ) (hprof : 0 < prof)
    (hκ : 0 < κ) (hN0 : 0 < N0)
    (hno : η * prof < ρ * cR) :
    LabEquipEquilibrium η cR prof κ ρ θ N0 (fun _ => N0) (fun _ => κ * N0) (fun _ => 0)
      (fun _ => ρ) (fun _ => prof / ρ) := by
  have hρV : ρ * (prof / ρ) - prof = 0 := by field_simp; ring
  refine ⟨rfl, continuous_const, fun t _ => by simpa using hasDerivAt_const t N0,
    fun _ _ => le_rfl, fun _ _ => by ring, fun _ _ => by positivity,
    fun t _ => by simpa using hasDerivAt_const t (κ * N0), fun t ht => ?_, fun _ _ => ?_,
    fun _ _ => by ring, ?_⟩
  · refine equation_13_7_of_hjb continuous_const continuous_const
      (fun s _ => by rw [hρV]; exact hasDerivAt_const s _) (fun s _ => ?_) ht
    have h : Tendsto (fun T => prof / ρ * Real.exp ((-ρ) * T) * Real.exp (ρ * s)) atTop
        (𝓝 0) := by
      have := ((AKMM.Growth.istc_exp_tendsto_zero_iff (C := prof / ρ) (b := -ρ)
        (by positivity)).mpr (by linarith)).mul_const
        (Real.exp (ρ * s))
      simpa using this
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [mul_div_assoc', div_le_iff₀ hρ]; linarith
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := N0 * (prof / ρ)) (b := -ρ)
      (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf

end LabEquipmentEquilibrium

end Acemoglu.ExpandingVariety
