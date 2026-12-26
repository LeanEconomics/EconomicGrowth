/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.LabEquipmentEquilibrium
import AKMMGrowth.QualityLadders

/-! # The lab-equipment model: balanced growth path and Propositions 13.1–13.2

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.3–13.1.4 (MS pp. 478–480) and
Exercises 13.3, 13.5, 13.7 (MS pp. 498–499), for the book's parametrisation (`c_R = 1`,
`π̄ = βL`, `κ = β(2−β)L/(1−β)`) of the general equilibrium in `LabEquipmentEquilibrium`.

* (13.18): with a constant `r*`, (13.8) and no bubble give `V* = βL/r*` (`equation_13_18`, from
  AKMM `quality_value`); free entry `ηV* = 1` iff `r* = ηβL` (`equation_13_18_rstar`).
* (13.19)–(13.20): with `r ≡ ηβL` the Euler equation gives `C = C(0)e^{g*t}` with
  `g* = (ηβL − ρ)/θ` (`equation_13_19`, `labEquip_gstar`, `equation_13_20`).
* (13.21) gives `g* > 0` and `g* < r*` (`equation_13_21`).
* Exercise 13.7: along the BGP the TVC (13.17) holds iff `(1−θ)ηβL < ρ` (`exercise_13_7`, from
  AKMM `romer_tvc_iff`).
* Proposition 13.1: under (13.21) there is a balanced growth path, every balanced growth path has
  `N`, `C`, `Z` growing at `g*`, and it is unique (`proposition_13_1`, `labEquip_IsBGP`).
* Proposition 13.2: under (13.21), from any `N(0) > 0` the equilibrium exists, is unique and grows
  at `g*` from `t = 0` (`proposition_13_2`).
* Exercise 13.3: on the equilibrium path the household's plan (assets `NV = N/η`, wage bill
  `wL`) is optimal, by Chapter 8's `household_sufficiency` (`exercise_13_3`).
* Exercise 13.5 (`exercise_13_5_1`, `exercise_13_5`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section LabEquipmentBGP

/-- Acemoglu, (13.20), MS p. 479: the equilibrium growth rate `g* = (ηβL − ρ)/θ`. -/
noncomputable def labEquip_gstar (β η L ρ θ : ℝ) : ℝ := (η * β * L - ρ) / θ

/-- The book's `r* = ηβL` and `g*` are the general model's at `c_R = 1`, `π̄ = βL`. -/
theorem labEquip_book_rates (β η L ρ θ : ℝ) :
    labEquip_rstar η 1 (β * L) = η * β * L ∧
      labEquip_g η 1 (β * L) ρ θ = labEquip_gstar β η L ρ θ := by
  unfold labEquip_g labEquip_rstar labEquip_gstar
  constructor <;> ring

/-- Acemoglu, (13.18), MS p. 479: with a constant interest rate `r* > 0`, a value solving
(13.8) `V̇ = r*V − βL` without a bubble is `V* = βL/r*` (from AKMM `quality_value`). -/
theorem equation_13_18 {β L rs : ℝ} {V : ℝ → ℝ} (hrs : 0 < rs)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (rs * V t - β * L) t)
    (hnb : Tendsto (fun T => Real.exp (-rs * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * L / rs := by
  have h := AKMM.Growth.quality_value (r := rs) (z := 0) (πq := β * L) (V := V) (by simpa)
    (fun t ht => by simpa using hV t ht) (by simpa using hnb)
  intro t ht
  simpa using h t ht

/-- Acemoglu, MS p. 479: free entry `ηV* = 1` with `V* = βL/r*` pins down `r* = ηβL`. -/
theorem equation_13_18_rstar {β η L rs : ℝ} (hrs : 0 < rs) :
    η * (β * L / rs) = 1 ↔ rs = η * β * L := by
  rw [mul_div_assoc', div_eq_one_iff_eq hrs.ne']
  constructor <;> intro h <;> linarith

/-- Acemoglu, (13.19), MS p. 479: with `r ≡ r*` the Euler equation (13.16) gives
`C(t) = C(0)e^{(r*−ρ)t/θ}`. -/
theorem equation_13_19 {ρ θ rs : ℝ} {C : ℝ → ℝ}
    (h816 : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((rs - ρ) / θ)) t) {t : ℝ} (ht : 0 ≤ t) :
    C t = C 0 * Real.exp ((rs - ρ) / θ * t) := by
  have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => (rs - ρ) / θ)
    continuous_const (y := C) (fun s hs => (h816 s hs).congr_deriv (mul_comm _ _)) ht
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]

/-- Acemoglu, (13.20), MS p. 479: with `r* = ηβL`, `g* = (r* − ρ)/θ = (ηβL − ρ)/θ`. -/
theorem equation_13_20 (β η L ρ θ : ℝ) :
    (η * β * L - ρ) / θ = labEquip_gstar β η L ρ θ := rfl

/-- Acemoglu, (13.21), MS p. 479: under `ηβL > ρ` and `(1−θ)ηβL < ρ` (with `θ > 0`),
`g* > 0` and `g* < r* = ηβL`. -/
theorem equation_13_21 {β η L ρ θ : ℝ} (hθ : 0 < θ) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    0 < labEquip_gstar β η L ρ θ ∧ labEquip_gstar β η L ρ θ < η * β * L := by
  unfold labEquip_gstar
  refine ⟨div_pos (by linarith) hθ, ?_⟩
  rw [div_lt_iff₀ hθ]
  linarith

/-- Acemoglu, Exercise 13.7 and Proposition 13.1, MS pp. 480, 499: **the TVC on the BGP**. Along
`N(t) = N(0)e^{g*t}` with `V = 1/η` and `r ≡ ηβL`, the TVC (13.17)
`e^{−ηβLt}N(t)V → 0` holds iff `(1−θ)ηβL < ρ` (from AKMM `romer_tvc_iff`). -/
theorem exercise_13_7 {β η L ρ θ N0 : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hN0 : 0 < N0) :
    Tendsto (fun t => Real.exp (-(η * β * L) * t) *
        (N0 * Real.exp (labEquip_gstar β η L ρ θ * t) * (1 / η))) atTop (𝓝 0) ↔
      (1 - θ) * (η * β * L) < ρ := by
  have hr : θ * labEquip_gstar β η L ρ θ + ρ = η * β * L := by
    unfold labEquip_gstar; field_simp; ring
  have h := AKMM.Growth.romer_tvc_iff (σ := θ) (ρ := ρ) (g := labEquip_gstar β η L ρ θ)
    (a0 := N0 * (1 / η)) (by positivity)
  rw [hr] at h
  have e : (fun t => Real.exp (-(η * β * L) * t) *
      (N0 * Real.exp (labEquip_gstar β η L ρ θ * t) * (1 / η))) =
      fun T => Real.exp (-(η * β * L) * T) *
        (N0 * (1 / η) * Real.exp (labEquip_gstar β η L ρ θ * T)) := by
    funext T; ring
  rw [e, h]
  unfold labEquip_gstar
  rw [show (1 - θ) * ((η * β * L - ρ) / θ) = ((1 - θ) * (η * β * L - ρ)) / θ by ring,
    div_lt_iff₀ hθ]
  constructor <;> intro h' <;> nlinarith

/-- Acemoglu, §13.1.2, MS p. 478: **a balanced growth path** is an equilibrium in which `N`,
`C` and `Z` grow at constant rates. -/
def labEquip_IsBGP (β η L ρ θ N0 : ℝ) (N C Z r V : ℝ → ℝ) : Prop :=
  labEquipmentEquilibrium β η L ρ θ N0 N C Z r V ∧ ∃ gN gC gZ : ℝ, ∀ t, 0 ≤ t →
    N t = N0 * Real.exp (gN * t) ∧ C t = C 0 * Real.exp (gC * t) ∧ Z t = Z 0 * Real.exp (gZ * t)

/-- The hypotheses of Propositions 13.1–13.2 give those of `labEquip_equilibrium_unique`. -/
theorem labEquip_book_conditions {β η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (h1 : ρ < η * β * L) (h2 : (1 - θ) * (η * β * L) < ρ) :
    ρ * 1 < η * (β * L) ∧ labEquip_g η 1 (β * L) ρ θ < labEquip_rstar η 1 (β * L) ∧
      labEquip_rstar η 1 (β * L) ≤ η * labEquip_kappa β L := by
  obtain ⟨hr, hg⟩ := labEquip_book_rates β η L ρ θ
  rw [hr, hg]
  refine ⟨by linarith, (equation_13_21 hθ h1 h2).2, ?_⟩
  have := labEquip_profit_lt_kappa hβ0 hβ1 hL
  nlinarith

/-- Acemoglu, Proposition 13.2, MS p. 480: **no transitional dynamics**. Under (13.21) (with
`0 < β < 1`, `η, L, ρ, θ > 0`), from any `N(0) > 0` an equilibrium exists, and in every
equilibrium `r ≡ ηβL`, `ηV ≡ 1`, `C(0) = (κ − g*/η)N(0)`, and technology, consumption and R&D
grow at `g*` from `t = 0` (so does output `Y = NL/(1−β)`, (13.12)). -/
theorem proposition_13_2 {β η L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η L ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η L ρ θ N0 N C Z r V →
      C 0 = (labEquip_kappa β L - labEquip_gstar β η L ρ θ / η) * N0 ∧
      ∀ t, 0 ≤ t → r t = η * β * L ∧ η * V t = 1 ∧
        N t = N0 * Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        Z t = labEquip_gstar β η L ρ θ / η * N t := by
  obtain ⟨c1, c2, c3⟩ := labEquip_book_conditions hβ0 hβ1 hη hL hθ h1 h2
  obtain ⟨hr, hg⟩ := labEquip_book_rates β η L ρ θ
  have h := labEquip_equilibrium_unique hη one_pos (by positivity) hρ hθ hN0 c1 c2 c3
  rw [hr, hg] at h
  exact h

/-- Acemoglu, Proposition 13.1, MS p. 479: **the balanced growth path**. Under (13.21) (with
`0 < β < 1`, `η, L, ρ, θ > 0`, `N(0) > 0`), there is a balanced growth path; in every balanced
growth path technology, consumption and R&D all grow at the same rate `g* > 0`, the interest
rate is `ηβL`, and the path is unique. The TVC part is Exercise 13.7. -/
theorem proposition_13_1 {β η L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    0 < labEquip_gstar β η L ρ θ ∧
    (∃ N C Z r V : ℝ → ℝ, labEquip_IsBGP β η L ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, labEquip_IsBGP β η L ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = η * β * L ∧
        N t = N0 * Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        C t = (labEquip_kappa β L - labEquip_gstar β η L ρ θ / η) * N0 *
          Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        Z t = labEquip_gstar β η L ρ θ / η * N0 * Real.exp (labEquip_gstar β η L ρ θ * t) := by
  have hgpos := (equation_13_21 hθ h1 h2).1
  obtain ⟨hex, huniq⟩ := proposition_13_2 hβ0 hβ1 hη hL hρ hθ hN0 h1 h2
  refine ⟨hgpos, ?_, fun N C Z r V hB t ht => ?_⟩
  · obtain ⟨N, C, Z, r, V, hE⟩ := hex
    obtain ⟨hC0, hpath⟩ := huniq N C Z r V hE
    refine ⟨N, C, Z, r, V, hE, labEquip_gstar β η L ρ θ, labEquip_gstar β η L ρ θ,
      labEquip_gstar β η L ρ θ, fun t ht => ⟨(hpath t ht).2.2.1, (hpath t ht).2.2.2.1, ?_⟩⟩
    rw [(hpath t ht).2.2.2.2, (hpath 0 le_rfl).2.2.2.2, (hpath t ht).2.2.1,
      (hpath 0 le_rfl).2.2.1]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  · obtain ⟨hC0, hpath⟩ := huniq N C Z r V hB.1
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hpath t ht
    refine ⟨h1', h3', by rw [h4', hC0], by rw [h5', h3']; ring⟩

/-- Acemoglu, Exercise 13.3, MS p. 498: **the household side**. On the equilibrium path of
Proposition 13.2 (`θ ≠ 1`), the household with CRRA utility, assets `a = NV = N/η`, interest
rate `ηβL` and wage income `wL = βNL/(1−β)` (13.13) satisfies the budget `ȧ = ra + wL − C`; its
Hamiltonian conditions (8.12)–(8.13) and TVC hold, so its consumption plan is optimal
(`household_sufficiency`) and the market-value TVC (13.17) holds. -/
theorem exercise_13_3 {β η L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hN0 : 0 < N0) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    Tendsto (fun t => Acemoglu.NeoclassicalGrowth.household_discount 0 (fun _ => η * β * L) t *
        (N0 * Real.exp (labEquip_gstar β η L ρ θ * t) / η)) atTop (𝓝 0) ∧
    Acemoglu.NeoclassicalGrowth.HouseholdOptimal ρ 0 (AKMM.ContinuousTime.crraUtility θ)
      (fun _ => η * β * L)
      (fun t => β / (1 - β) * (N0 * Real.exp (labEquip_gstar β η L ρ θ * t)) * L) (N0 / η)
      (fun t => N0 * Real.exp (labEquip_gstar β η L ρ θ * t) / η)
      (fun t => (labEquip_kappa β L - labEquip_gstar β η L ρ θ / η) * N0 *
        Real.exp (labEquip_gstar β η L ρ θ * t)) := by
  set g := labEquip_gstar β η L ρ θ with hgdef
  set C0 := (labEquip_kappa β L - g / η) * N0 with hC0def
  have hgr := equation_13_21 hθ h1 h2
  have hκ := labEquip_profit_lt_kappa hβ0 hβ1 hL
  have hC0 : 0 < C0 := by
    have : g / η < labEquip_kappa β L := by
      rw [div_lt_iff₀ hη]; nlinarith
    simp only [hC0def]
    exact mul_pos (by linarith) hN0
  have hθg : θ * g = η * β * L - ρ := by simp only [hgdef, labEquip_gstar]; field_simp
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  have hμ : ∀ t, (C0 * Real.exp (g * t)) ^ (-θ) = C0 ^ (-θ) * Real.exp (-θ * g * t) := fun t => by
    rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have hcrra := AKMM.Growth.istc_crra_concave hθ hθ1
  refine Acemoglu.NeoclassicalGrowth.household_sufficiency (u' := fun y => y ^ (-θ))
    (μ := fun t => C0 ^ (-θ) * Real.exp (-θ * g * t)) continuous_const hcrra.1 hcrra.2
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => (hμ t).symm) (fun t _ => ?_) ?_
  · have h := ((hexpd t).const_mul N0).div_const η
    convert h using 1
    have e := (labEquip_net_output (N := N0 * Real.exp (g * t)) (L := L) hβ1).2
    have e2 : (η * β * L - 0) * (N0 * Real.exp (g * t) / η) =
        β * L * (N0 * Real.exp (g * t)) := by rw [sub_zero]; field_simp
    rw [e2]
    linear_combination (-1 : ℝ) * e
  · have := (((hasDerivAt_id' t).const_mul (-θ * g)).exp).const_mul (C0 ^ (-θ))
    convert this using 1
    linear_combination (C0 ^ (-θ) * Real.exp (-θ * g * t)) * hθg
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := C0 ^ (-θ) * (N0 / η))
      (b := g - η * β * L) (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    have e : Real.exp (-(ρ - 0) * t) * Real.exp (-θ * g * t) * Real.exp (g * t) =
        Real.exp ((g - η * β * L) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-t) * hθg
    rw [← e]
    ring

/-- Acemoglu, Exercise 13.5 (1), MS p. 498: **`g_C > g` is infeasible**. If
`C(0)e^{g_C t} ≤ Y(0)e^{gt}` for all `t ≥ 0` (consumption cannot exceed output, (13.3)), with
`C(0), Y(0) > 0`, then `g_C ≤ g`. -/
theorem exercise_13_5_1 {C0 Y0 gC g : ℝ} (hC0 : 0 < C0) (hY0 : 0 < Y0)
    (h : ∀ t, 0 ≤ t → C0 * Real.exp (gC * t) ≤ Y0 * Real.exp (g * t)) : gC ≤ g := by
  by_contra hlt
  push Not at hlt
  set d := gC - g
  have hd : 0 < d := by simp only [d]; linarith
  set t := Y0 / (C0 * d)
  have ht : 0 ≤ t := by positivity
  have h1 := h t ht
  have e : Real.exp (gC * t) = Real.exp (d * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]; congr 1; simp only [d]; ring
  rw [e] at h1
  have h2 : C0 * Real.exp (d * t) ≤ Y0 := by
    have := Real.exp_pos (g * t)
    nlinarith
  have h3 : d * t + 1 ≤ Real.exp (d * t) := Real.add_one_le_exp _
  have h4 : C0 * (d * t) = Y0 := by simp only [t]; field_simp
  nlinarith

/-- Acemoglu, Exercise 13.5, MS p. 498: **on a balanced path consumption grows at the rate of
technology**. If `N(t) = N(0)e^{gt}` and `C(t) = C(0)e^{g_C t}` (`C(0) > 0`) satisfy
`Ṅ = η(κN − C)` (the resource constraint (13.3) with (13.4)) on `[0, ∞)` and `η > 0`, then
`g_C = g` and `C(0) = (κ − g/η)N(0)`. So neither `g_C > g` nor `g_C < g` is possible on a
balanced growth path; when `C` grows more slowly than an exponential `N`, `N` can only grow at
`ηκ ≥ ηβL = r*`, which violates the TVC (the free constant in `labEquip_path_of_entry`). -/
theorem exercise_13_5 {η κ N0 C0 g gC : ℝ} (hη : 0 < η) (hC0 : 0 < C0)
    (hN : ∀ t, 0 ≤ t → HasDerivAt (fun s => N0 * Real.exp (g * s))
      (η * (κ * (N0 * Real.exp (g * t)) - C0 * Real.exp (gC * t))) t) :
    gC = g ∧ C0 = (κ - g / η) * N0 := by
  have hd : ∀ t, HasDerivAt (fun s => N0 * Real.exp (g * s)) (N0 * (g * Real.exp (g * t))) t :=
    fun t => by
      have := (((hasDerivAt_id' t).const_mul g).exp).const_mul N0
      convert this using 1; ring
  have hid : ∀ t, 0 ≤ t → N0 * (g * Real.exp (g * t)) =
      η * (κ * (N0 * Real.exp (g * t)) - C0 * Real.exp (gC * t)) := fun t ht =>
    (hd t).unique (hN t ht)
  have h0 := hid 0 le_rfl
  have h1 := hid 1 zero_le_one
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have hC0eq : C0 = (κ - g / η) * N0 := by
    field_simp
    linarith
  refine ⟨?_, hC0eq⟩
  have e : η * C0 * Real.exp gC = η * C0 * Real.exp g := by
    linear_combination h1 - Real.exp g * h0
  have := mul_left_cancel₀ (mul_pos hη hC0).ne' e
  exact Real.exp_injective this

end LabEquipmentBGP

end Acemoglu.ExpandingVariety
