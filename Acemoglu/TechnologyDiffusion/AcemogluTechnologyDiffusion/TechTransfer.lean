/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.LabEquipmentBGP

/-! # Technology transfer with an exogenous world growth rate (§18.3.1)

Acemoglu, *Introduction to Modern Economic Growth*, §18.3.1 (MS pp. 713–715), equations
(18.7)–(18.11), Proposition 18.4 (steady-state part) and Exercises 18.12–18.13 (MS pp. 746–747).

Each country `j` is the Chapter 13 lab-equipment economy (`AcemogluExpandingVariety`), except that
the innovation possibilities frontier is (18.9) `Ṅ_j = η_j (N/N_j)^φ Z_j` and research costs `ζ_j`
per unit; the world frontier grows exogenously, (18.10) `N(t) = N(0)e^{gt}`.

* Statics (18.7)–(18.8) are Chapter 13's: `Y_j = N_jL_j/(1−β)`, `π_j = βL_j`, and the resource
  constraint is `C_j + ζ_jZ_j = κ_jN_j` (`equation_18_7`, `equation_18_8`).
* The equilibrium of one country given the world path: `TechTransferEquilibrium` (general
  profit flow `π̄` and net output per variety `κ`), `techTransferEquilibrium` (the book's
  `π̄ = βL_j`, `κ = β(2−β)L_j/(1−β)`). While the relative position `N/N_j` is constant, a country is
  a Chapter 13 economy with research productivity `η(N/N_j)^φ/ζ` (`techTransfer_toLabEquip`,
  `techTransfer_ofLabEquip`).
* (18.11): free entry with `V* = π̄/r*` holds iff `ν = ν* = (ηπ̄/(ζr*))^{1/φ}`
  (`equation_18_11`, `techTransfer_nu`, `techTransfer_nu_rpow`); `ν*` rises with `η` and `L`
  and falls with `ζ` (`equation_18_11_comparative`).
* Proposition 18.4, steady state: under `ρ > (1−θ)g` the path `N_j = ν*N(0)e^{gt}` with
  `r ≡ r* = ρ + θg` is an equilibrium, and every equilibrium in which `N_j/N` is constant has
  `N_j/N = ν*` and `r ≡ r*` (`proposition_18_4`, core `techTransfer_steady_core`). The condition
  `ρ > (1−θ)g` is necessary (`proposition_18_4_condition_necessary`). The stability half is in
  `TechTransferDynamics`.
* Exercise 18.12: relative incomes are `(ζ_k/ζ_i)^{1/φ}` (`exercise_18_12_1`); a fourfold
  difference in `ζ` gives a thirtyfold income difference iff `φ = ln 4/ln 30`
  (`exercise_18_12_2`), and `2/5 < ln 4/ln 30 < 1/2` (`exercise_18_12_2_bounds`).
* Exercise 18.13: with country-specific discount rates `ρ_j` each country has the unique steady
  state `ν_j* = (η_jπ̄_j/(ζ_j(ρ_j+θg)))^{1/φ}`, all growing at `g` (`exercise_18_13`).
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set MeasureTheory
open Acemoglu.ExpandingVariety

section TechTransfer

/-- Acemoglu, (18.7), MS p. 713 (with Chapter 13's (13.10)–(13.12)): with every machine variety
used in quantity `x = L_j` (the monopoly price is `1` at `ψ = 1−β`), output is
`Y_j = N_jL_j/(1−β)` and each technology monopolist earns `π_j = βL_j`. -/
theorem equation_18_7 {β Nj Lj : ℝ} (hL : 0 < Lj) :
    1 / (1 - β) * (∫ _v in (0 : ℝ)..Nj, Lj ^ (1 - β)) * Lj ^ β = Nj * Lj / (1 - β) ∧
      (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * Lj) = β * Lj :=
  ⟨by rw [equation_13_2, equation_13_12 hL], equation_13_10_11.2⟩

/-- Acemoglu, (18.8), MS p. 714: with `X_j = (1−β)N_jL_j` and `Y_j = N_jL_j/(1−β)` the resource
constraint `C_j + X_j + ζ_jZ_j = Y_j` is `C_j + ζ_jZ_j = κ_jN_j`, `κ_j = β(2−β)L_j/(1−β)`. -/
theorem equation_18_8 {β L N C ζ Z : ℝ} (hβ1 : β < 1) :
    C + (1 - β) * N * L + ζ * Z = N * L / (1 - β) ↔ C + ζ * Z = labEquip_kappa β L * N :=
  labEquip_resource_iff hβ1

/-- Acemoglu, (18.10), MS p. 714: the world technology frontier `N(t) = N(0)e^{gt}`. -/
noncomputable def techTransfer_world (N0 g t : ℝ) : ℝ := N0 * Real.exp (g * t)

/-- Acemoglu, (18.10), MS p. 714: `Ṅ = gN`. -/
theorem equation_18_10 (N0 g t : ℝ) :
    HasDerivAt (techTransfer_world N0 g) (g * techTransfer_world N0 g t) t := by
  have h := (((hasDerivAt_id' t).const_mul g).exp).const_mul N0
  unfold techTransfer_world
  convert h using 1
  ring

theorem techTransfer_world_pos {N0 g : ℝ} (hN0 : 0 < N0) (t : ℝ) :
    0 < techTransfer_world N0 g t := by
  unfold techTransfer_world; positivity

/-- The common steady-state interest rate `r* = ρ + θg` (MS p. 715). -/
noncomputable def techTransfer_rstar (ρ θ g : ℝ) : ℝ := ρ + θ * g

/-- Acemoglu, (18.11), MS p. 715: the steady-state relative technology
`ν* = (ηπ̄/(ζr))^{1/φ}` (in the book `π̄ = βL_j`, `r = r*`). -/
noncomputable def techTransfer_nu (η ζ φ prof r : ℝ) : ℝ := (η * prof / (ζ * r)) ^ (1 / φ)

theorem techTransfer_nu_pos {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hprof : 0 < prof)
    (hr : 0 < r) : 0 < techTransfer_nu η ζ φ prof r := by
  unfold techTransfer_nu; positivity

/-- `(ν*)^φ = ηπ̄/(ζr)`. -/
theorem techTransfer_nu_rpow {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) :
    techTransfer_nu η ζ φ prof r ^ φ = η * prof / (ζ * r) := by
  unfold techTransfer_nu
  rw [one_div, Real.rpow_inv_rpow (by positivity) hφ.ne']

/-- Acemoglu, (18.11), MS pp. 714–715: **free entry pins down relative technology**. With
`N_j = νN` the benefit of a unit of research spending is `η(1/ν)^φV*`, `V* = π̄/r`; it equals the
cost `ζ` iff `ν = ν* = (ηπ̄/(ζr))^{1/φ}`. -/
theorem equation_18_11 {η ζ φ prof r ν : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) (hν : 0 < ν) :
    η * (1 / ν) ^ φ * (prof / r) = ζ ↔ ν = techTransfer_nu η ζ φ prof r := by
  have hνφ : 0 < ν ^ φ := Real.rpow_pos_of_pos hν φ
  rw [one_div, Real.inv_rpow hν.le]
  constructor
  · intro h
    have h' : ν ^ φ = η * prof / (ζ * r) := by
      field_simp at h ⊢
      linarith
    unfold techTransfer_nu
    rw [← h', one_div, Real.rpow_rpow_inv hν.le hφ.ne']
  · intro h
    rw [h, techTransfer_nu_rpow hη hζ hφ hprof hr]
    field_simp

/-- Acemoglu, MS p. 715 (after (18.11)): **countries with better innovation possibilities,
lower research costs or more workers are more advanced**: `ν*` is strictly increasing in `η` and
in `π̄ = βL`, strictly decreasing in `ζ`. -/
theorem equation_18_11_comparative {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    techTransfer_nu x ζ φ prof r < techTransfer_nu y ζ φ prof r ∧
      techTransfer_nu η ζ φ x r < techTransfer_nu η ζ φ y r ∧
      techTransfer_nu η y φ prof r < techTransfer_nu η x φ prof r := by
  have hy : 0 < y := hx.trans hxy
  have hp : 0 < 1 / φ := by positivity
  unfold techTransfer_nu
  refine ⟨Real.rpow_lt_rpow (by positivity) ?_ hp, Real.rpow_lt_rpow (by positivity) ?_ hp,
    Real.rpow_lt_rpow (by positivity) ?_ hp⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hprof) (by positivity)
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hη) (by positivity)
  · exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_right hxy hr)

/-- `(1/ν*)^φ = ζr/(ηπ̄)`. -/
theorem techTransfer_inv_nu_rpow {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) :
    (1 / techTransfer_nu η ζ φ prof r) ^ φ = ζ * r / (η * prof) := by
  rw [one_div, Real.inv_rpow (techTransfer_nu_pos hη hζ hprof hr).le,
    techTransfer_nu_rpow hη hζ hφ hprof hr, inv_div]

/-- Acemoglu, §18.3.1, MS pp. 713–715: **an equilibrium of country `j` given the world path**
`N_w(t)`. As in Chapter 13 (`LabEquipEquilibrium`), with the static allocation substituted:
(18.9) `Ṅ_j = η(N_w/N_j)^φ Z_j`, `Z_j ≥ 0`; (18.8) `C_j + ζZ_j = κN_j`; the Euler equation with
`C_j > 0` (preferences (18.6) with `n_j = 0`); the value (13.7) of the profit flow `π̄`; free
entry `η(N_w/N_j)^φ V_j ≤ ζ` with complementary slackness; and the TVC. -/
structure TechTransferEquilibrium (η ζ φ prof κ ρ θ Nj0 : ℝ) (Nw Nj C Z r V : ℝ → ℝ) : Prop where
  init : Nj 0 = Nj0
  r_cont : Continuous r
  nj_pos : ∀ t, 0 ≤ t → 0 < Nj t
  ndot : ∀ t, 0 ≤ t → HasDerivAt Nj (η * (Nw t / Nj t) ^ φ * Z t) t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ Z t
  resource : ∀ t, 0 ≤ t → C t + ζ * Z t = κ * Nj t
  c_pos : ∀ t, 0 ≤ t → 0 < C t
  euler : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((r t - ρ) / θ)) t
  value : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r (fun _ => prof) t) atTop (𝓝 (V t))
  free_entry : ∀ t, 0 ≤ t → η * (Nw t / Nj t) ^ φ * V t ≤ ζ
  slack : ∀ t, 0 ≤ t → (η * (Nw t / Nj t) ^ φ * V t - ζ) * Z t = 0
  tvc : Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * (Nj t * V t)) atTop (𝓝 0)

/-- Acemoglu, §18.3.1, MS pp. 713–714: the book's country equilibrium, `π̄ = βL_j` and
`κ = β(2−β)L_j/(1−β)` (`equation_18_7`, `equation_18_8`). -/
def techTransferEquilibrium (β η ζ φ L ρ θ Nj0 : ℝ) (Nw Nj C Z r V : ℝ → ℝ) : Prop :=
  TechTransferEquilibrium η ζ φ (β * L) (labEquip_kappa β L) ρ θ Nj0 Nw Nj C Z r V

/-- While `(N_w/N_j)^φ ≡ q`, a country equilibrium is a Chapter 13 equilibrium with research
productivity `ηq/ζ`, unit entry cost and research spending `ζZ_j`. -/
theorem techTransfer_toLabEquip {η ζ φ prof κ ρ θ Nj0 q : ℝ} {Nw Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 Nw Nj C Z r V) (hζ : 0 < ζ)
    (hq : ∀ t, 0 ≤ t → (Nw t / Nj t) ^ φ = q) :
    LabEquipEquilibrium (η * q / ζ) 1 prof κ ρ θ Nj0 Nj C (fun t => ζ * Z t) r V := by
  refine ⟨hE.init, hE.r_cont, fun t ht => ?_, fun t ht => mul_nonneg hζ.le (hE.z_nonneg t ht),
    hE.resource, hE.c_pos, hE.euler, hE.value, fun t ht => ?_, fun t ht => ?_, hE.tvc⟩
  · convert hE.ndot t ht using 1
    rw [hq t ht]; field_simp
  · have h := hE.free_entry t ht
    rw [hq t ht] at h
    rw [div_mul_eq_mul_div, div_le_one hζ]; exact h
  · have h := hE.slack t ht
    rw [hq t ht] at h
    rw [show (η * q / ζ * V t - 1) * (ζ * Z t) = (η * q * V t - ζ) * Z t by field_simp]
    exact h

/-- Conversely, a Chapter 13 equilibrium with research productivity `ηq/ζ` and positive `N_j`
with `(N_w/N_j)^φ ≡ q` is a country equilibrium (research spending `Z'/ζ`). -/
theorem techTransfer_ofLabEquip {η ζ φ prof κ ρ θ Nj0 q : ℝ} {Nw Nj C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium (η * q / ζ) 1 prof κ ρ θ Nj0 Nj C Z r V) (hζ : 0 < ζ)
    (hpos : ∀ t, 0 ≤ t → 0 < Nj t) (hq : ∀ t, 0 ≤ t → (Nw t / Nj t) ^ φ = q) :
    TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 Nw Nj C (fun t => Z t / ζ) r V := by
  refine ⟨hE.init, hE.r_cont, hpos, fun t ht => ?_, fun t ht => div_nonneg (hE.z_nonneg t ht)
    hζ.le, fun t ht => ?_, hE.c_pos, hE.euler, hE.value, fun t ht => ?_, fun t ht => ?_, hE.tvc⟩
  · convert hE.ndot t ht using 1
    rw [hq t ht]; field_simp
  · have h := hE.resource t ht
    rw [mul_div_cancel₀ _ hζ.ne']; exact h
  · have h := hE.free_entry t ht
    rw [hq t ht]
    rw [div_mul_eq_mul_div, div_le_one hζ] at h; exact h
  · have h := hE.slack t ht
    rw [hq t ht]
    rw [show (η * q * V t - ζ) * (Z t / ζ) = (η * q / ζ * V t - 1) * Z t by field_simp]
    exact h

/-- Acemoglu, §18.3.1, MS pp. 714–715: **the steady-state equations**. In an equilibrium with
`N_j = νN_w` (`ν > 0`) and `g > 0`, research is positive, so free entry binds,
`η(1/ν)^φ V_j ≡ ζ`; the value is constant, so (13.8) gives `r ≡ η(1/ν)^φπ̄/ζ`; and consumption
grows at `g`, so the Euler equation gives `r ≡ ρ + θg`. -/
theorem techTransfer_steady_core {η ζ φ prof κ ρ θ Nj0 N0 g ν : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hη : 0 < η) (hζ : 0 < ζ) (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (hν : 0 < ν)
    (hss : ∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) :
    ∀ t, 0 ≤ t → η * (1 / ν) ^ φ * V t = ζ ∧ r t = η * (1 / ν) ^ φ * prof / ζ ∧
      r t = techTransfer_rstar ρ θ g := by
  set q := (1 / ν) ^ φ with hqdef
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by positivity) φ
  have hq : ∀ t, 0 ≤ t → (techTransfer_world N0 g t / Nj t) ^ φ = q := fun t ht => by
    rw [hss t ht, div_mul_cancel_right₀ (techTransfer_world_pos hN0 t).ne']
    simp only [q, one_div]
  have hE' := techTransfer_toLabEquip hE hζ hq
  -- the derivative of `N_j` from the right, from `N_j = νN_w`
  have hNd : ∀ s, 0 ≤ s → HasDerivWithinAt Nj (g * Nj s) (Ici s) s := fun s hs => by
    rw [hss s hs]
    refine (((equation_18_10 N0 g s).const_mul ν).hasDerivWithinAt).congr_of_mem
      (fun y hy => hss y (hs.trans hy)) (Set.mem_Ici.mpr le_rfl) |>.congr_deriv ?_
    ring
  have hZ : ∀ s, 0 ≤ s → η * q * Z s = g * Nj s := fun s hs => by
    have h1 := (hE.ndot s hs).hasDerivWithinAt (s := Ici s)
    rw [hq s hs] at h1
    exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 (hNd s hs)
  have hent : ∀ s, 0 ≤ s → η * q * V s = ζ := fun s hs => by
    have hZpos : 0 < Z s := by
      have h := hZ s hs
      have : 0 < g * Nj s := mul_pos hg (hE.nj_pos s hs)
      by_contra hc
      have hz0 : Z s = 0 := le_antisymm (not_lt.mp hc) (hE.z_nonneg s hs)
      rw [hz0, mul_zero] at h; linarith
    have h := hE.slack s hs
    rw [hq s hs] at h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have hent' : ∀ s, 0 ≤ s → η * q / ζ * V s = 1 := fun s hs => by
    rw [div_mul_eq_mul_div, hent s hs, div_self hζ.ne']
  intro t ht
  have hr := labEquip_rate_of_entry hE' (by positivity) one_pos hent' ht
  unfold labEquip_rstar at hr
  rw [div_one] at hr
  refine ⟨hent t ht, by rw [hr, div_mul_eq_mul_div], ?_⟩
  -- consumption grows at `g`
  set c := κ - ζ * g / (η * q)
  have hCs : ∀ s, 0 ≤ s → C s = c * Nj s := fun s hs => by
    have h1 := hE.resource s hs
    have h2 := hZ s hs
    have hZs : Z s = g * Nj s / (η * q) := by
      rw [eq_div_iff (by positivity)]; linarith
    simp only [c]
    rw [hZs] at h1
    field_simp at h1 ⊢
    linarith
  have hCd : HasDerivWithinAt C (g * C t) (Ici t) t := by
    rw [hCs t ht]
    refine (((hNd t ht).const_mul c).congr_of_mem (fun y hy => hCs y (ht.trans hy))
      (Set.mem_Ici.mpr le_rfl)).congr_deriv ?_
    ring
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.euler t ht).hasDerivWithinAt hCd
  have hC := hE.c_pos t ht
  have h' : (r t - ρ) / θ = g := by
    have := mul_left_cancel₀ hC.ne' (h.trans (mul_comm _ _))
    exact this
  unfold techTransfer_rstar
  field_simp at h'
  linarith

/-- Acemoglu, Proposition 18.4 (first part, uniqueness), MS p. 715: every equilibrium in which
`N_j/N` is a constant `ν > 0` (with `g > 0`) has `ν = ν*` and `r ≡ r* = ρ + θg`. No condition
on `ρ` is needed here (`proposition_18_4_condition_necessary` derives `ρ > (1−θ)g`). -/
theorem proposition_18_4_unique {η ζ φ prof κ ρ θ N0 g ν Nj0 : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hθ : 0 < θ) (hN0 : 0 < N0)
    (hg : 0 < g) (hν : 0 < ν)
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hss : ∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) :
    ν = techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) ∧
      ∀ t, 0 ≤ t → r t = techTransfer_rstar ρ θ g := by
  have hcore := techTransfer_steady_core hE hη hζ hθ hN0 hg hν hss
  refine ⟨?_, fun t ht => (hcore t ht).2.2⟩
  have h1 := (hcore 0 le_rfl).2.1
  rw [(hcore 0 le_rfl).2.2] at h1
  have hq : 0 < (1 / ν) ^ φ := Real.rpow_pos_of_pos (by positivity) φ
  have hrs : 0 < techTransfer_rstar ρ θ g := by rw [h1]; positivity
  rw [← equation_18_11 hη hζ hφ hprof hrs hν, h1]
  field_simp

/-- Acemoglu, Proposition 18.4 (first part), MS p. 715: **the steady state exists and is
unique**. Suppose `g > 0`, `ρ > (1−θ)g`, and `gπ̄ < r*κ` (automatic in the book, where
`κ/π̄ = (2−β)/(1−β) > 1 > g/r*`, see `techTransfer_book_kappa`). Then (1) the path
`N_j = ν*N(0)e^{gt}`, `r ≡ r* = ρ + θg`, with `ν*` from (18.11), is an equilibrium; (2) every
equilibrium in which `N_j/N` is a constant `ν > 0` has `ν = ν*` and `r ≡ r*`. -/
theorem proposition_18_4 {η ζ φ prof κ ρ θ N0 g : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (htvc : (1 - θ) * g < ρ)
    (hκ : g * prof < techTransfer_rstar ρ θ g * κ) :
    (∃ C Z r V : ℝ → ℝ, TechTransferEquilibrium η ζ φ prof κ ρ θ
        (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) * N0) (techTransfer_world N0 g)
        (fun t => techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) * N0 *
          Real.exp (g * t)) C Z r V ∧ ∀ t, r t = techTransfer_rstar ρ θ g) ∧
      ∀ (ν Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ), 0 < ν →
        TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V →
        (∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) →
        ν = techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) ∧
          ∀ t, 0 ≤ t → r t = techTransfer_rstar ρ θ g := by
  set rs := techTransfer_rstar ρ θ g with hrsdef
  have hrs : 0 < rs := by simp only [hrsdef, techTransfer_rstar]; nlinarith
  set νs := techTransfer_nu η ζ φ prof rs with hνsdef
  have hνs : 0 < νs := techTransfer_nu_pos hη hζ hprof hrs
  refine ⟨?_, fun ν Nj0 Nj C Z r V hν hE hss => ?_⟩
  · set q := (1 / νs) ^ φ with hqdef
    have hqv : q = ζ * rs / (η * prof) := techTransfer_inv_nu_rpow hη hζ hφ hprof hrs
    have hη' : η * q / ζ = rs / prof := by rw [hqv]; field_simp
    have hrs' : labEquip_rstar (η * q / ζ) 1 prof = rs := by
      unfold labEquip_rstar; rw [hη']; field_simp
    have hg' : labEquip_g (η * q / ζ) 1 prof ρ θ = g := by
      unfold labEquip_g; rw [hrs']; simp only [hrsdef, techTransfer_rstar]; field_simp; ring
    have h := labEquip_bgp_equilibrium (η := η * q / ζ) (κ := κ) (ρ := ρ) (θ := θ) (N0 := νs * N0)
      (by rw [hη']; positivity) one_pos hprof (by positivity) (by rw [hg']; exact hg.le)
      (by rw [hg', hrs']; simp only [hrsdef, techTransfer_rstar]; nlinarith)
      (by rw [hg', hη', div_mul_eq_mul_div, lt_div_iff₀ hprof]; nlinarith)
    rw [hg', hrs'] at h
    refine ⟨_, _, _, _, techTransfer_ofLabEquip (Nw := techTransfer_world N0 g) (φ := φ) h hζ
      (fun t _ => by positivity) (fun t _ => ?_), fun _ => rfl⟩
    unfold techTransfer_world
    rw [show N0 * Real.exp (g * t) / (νs * N0 * Real.exp (g * t)) = 1 / νs by
      field_simp]
  · exact proposition_18_4_unique hη hζ hφ hprof hθ hN0 hg hν hE hss

/-- In the book's parametrisation the condition `gπ̄ < r*κ` of `proposition_18_4` follows from
`g < r*` (the TVC condition): `κ = β(2−β)L/(1−β) > βL = π̄`. -/
theorem techTransfer_book_kappa {β L ρ θ g : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hg : 0 < g) (htvc : (1 - θ) * g < ρ) :
    g * (β * L) < techTransfer_rstar ρ θ g * labEquip_kappa β L := by
  have hk := labEquip_profit_lt_kappa hβ0 hβ1 hL
  have hgr : g < techTransfer_rstar ρ θ g := by unfold techTransfer_rstar; nlinarith
  have hp : 0 < β * L := by positivity
  nlinarith

/-- Acemoglu, Proposition 18.4, MS p. 715: **the condition `ρ > (1−θ)g` is necessary**. Every
steady state (`N_j = νN`, `ν > 0`, `g > 0`) has `g < r* = ρ + θg`: the value is the constant
`ζ/(η(1/ν)^φ) > 0` and `r ≡ r*`, so the TVC term is a positive multiple of `e^{(g−r*)t}`. -/
theorem proposition_18_4_condition_necessary {η ζ φ prof κ ρ θ Nj0 N0 g ν : ℝ}
    {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hη : 0 < η) (hζ : 0 < ζ) (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (hν : 0 < ν)
    (hss : ∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) : (1 - θ) * g < ρ := by
  have hcore := techTransfer_steady_core hE hη hζ hθ hN0 hg hν hss
  set q := (1 / ν) ^ φ
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by positivity) φ
  set rs := techTransfer_rstar ρ θ g
  have hV : ∀ t, 0 ≤ t → V t = ζ / (η * q) := fun t ht => by
    rw [eq_div_iff (by positivity)]; linarith [(hcore t ht).1]
  have hint : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, r s = rs * t := fun t ht => by
    rw [intervalIntegral.integral_congr (g := fun _ => rs) (fun s hs => by
      rw [uIcc_of_le ht] at hs; exact (hcore s hs.1).2.2), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  have h : Tendsto (fun t => ν * N0 * (ζ / (η * q)) * Real.exp ((g - rs) * t)) atTop (𝓝 0) := by
    refine hE.tvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hint t ht, hss t ht, hV t ht]
    unfold techTransfer_world
    rw [show (g - rs) * t = -(rs * t) + g * t by ring, Real.exp_add]
    ring
  have hlt := (AKMM.Growth.istc_exp_tendsto_zero_iff (by positivity)).mp h
  simp only [rs, techTransfer_rstar] at hlt
  linarith

/-- Acemoglu, Exercise 18.12 (1), MS p. 746: with `L_j = 1` and a common `η`, income per capita
`y_j = N_j/(1−β)` is proportional to `ν_j*`, so relative incomes are
`ν_i*/ν_k* = (ζ_k/ζ_i)^{1/φ}`. -/
theorem exercise_18_12_1 {η ζi ζk φ prof r : ℝ} (hη : 0 < η) (hζi : 0 < ζi) (hζk : 0 < ζk)
    (hprof : 0 < prof) (hr : 0 < r) :
    techTransfer_nu η ζi φ prof r / techTransfer_nu η ζk φ prof r = (ζk / ζi) ^ (1 / φ) := by
  unfold techTransfer_nu
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Acemoglu, Exercise 18.12 (2), MS p. 746: **a fourfold difference in `ζ` gives a thirtyfold
income difference iff `φ = ln 4/ln 30`**. -/
theorem exercise_18_12_2 {φ : ℝ} (hφ : 0 < φ) :
    (4 : ℝ) ^ (1 / φ) = 30 ↔ φ = Real.log 4 / Real.log 30 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by norm_num)] at this
    field_simp at this ⊢
    linarith
  · intro h
    rw [Real.rpow_def_of_pos (by norm_num), h]
    field_simp
    exact Real.exp_log (by norm_num)

/-- Acemoglu, Exercise 18.12 (2), MS p. 746: `2/5 < ln 4/ln 30 < 1/2` (`4² = 16 < 30 < 32 =
4^{5/2}`): a small `φ`, i.e. a strong effect of the technology gap on adoption, is needed. -/
theorem exercise_18_12_2_bounds : 2 / 5 < Real.log 4 / Real.log 30 ∧
    Real.log 4 / Real.log 30 < 1 / 2 := by
  have h30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  have e16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e1024 : Real.log 1024 = 5 * Real.log 4 := by
    rw [show (1024 : ℝ) = 4 ^ 5 by norm_num, Real.log_pow]; norm_num
  have e900 : Real.log 900 = 2 * Real.log 30 := by
    rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l1 : Real.log 16 < Real.log 30 := Real.log_lt_log (by norm_num) (by norm_num)
  have l2 : Real.log 900 < Real.log 1024 := Real.log_lt_log (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ h30]; linarith
  · rw [div_lt_iff₀ h30]; linarith

/-- Acemoglu, Exercise 18.13, MS p. 747 (steady-state part): **country-specific discount
rates**. With `ρ_j` differing, each country `j` with `ρ_j > (1−θ)g` has the steady state
`ν_j* = (η_jπ̄_j/(ζ_j(ρ_j+θg)))^{1/φ}` growing at the common rate `g`, and it is the only one
(interest rates `ρ_j + θg` differ across countries, as there is no capital mobility). -/
theorem exercise_18_13 {J : ℕ} {η ζ prof κ ρ : Fin J → ℝ} {φ θ N0 g : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (htvc : ∀ j, (1 - θ) * g < ρ j)
    (hκ : ∀ j, g * prof j < techTransfer_rstar (ρ j) θ g * κ j) (j : Fin J) :
    (∃ C Z r V : ℝ → ℝ, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ
        (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0)
        (techTransfer_world N0 g)
        (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0 *
          Real.exp (g * t)) C Z r V ∧ ∀ t, r t = techTransfer_rstar (ρ j) θ g) ∧
      ∀ (ν Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ), 0 < ν →
        TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ Nj0
          (techTransfer_world N0 g) Nj C Z r V →
        (∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) →
        ν = techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) ∧
          ∀ t, 0 ≤ t → r t = techTransfer_rstar (ρ j) θ g :=
  proposition_18_4 (hη j) (hζ j) hφ (hprof j) hθ hN0 hg (htvc j) (hκ j)

end TechTransfer

end Acemoglu.TechnologyDiffusion
