/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.TechTransferDynamics

/-! # Endogenous growth of the world economy (§18.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §18.3.2 (MS pp. 716–718), equations
(18.12)–(18.14), Proposition 18.5, and Exercises 18.14–18.19 (MS p. 747).

World technology is the average of national technologies, (18.12) `N = J⁻¹ΣN_j`; each country is
the economy of `TechTransfer` given the world path. Write `a_j = η_jπ̄_j/ζ_j` (`π̄_j = βL_j` in the
book, `worldGrowth_a`).

* (18.12) on a steady state: `J⁻¹Σν_j = 1` (`equation_18_12`).
* (18.13): the left side `Ψ(g) = J⁻¹Σ(a_j/(ρ_j+θg))^{1/φ}` (`worldGrowth_Psi`, equal to
  `J⁻¹Σν_j*(g)` by `worldGrowth_Psi_eq_nu`) is strictly decreasing (`equation_18_13`). With a
  common `ρ` it equals `S/(ρ+θg)^{1/φ}`, `S = J⁻¹Σa_j^{1/φ}`, so the root is explicit:
  `g* = (S^φ − ρ)/θ` (`equation_18_13_root`, `worldGrowth_gstar`).
* (18.14) iff `g* > 0` (`equation_18_14`); Exercise 18.14: (18.14) is necessary and sufficient
  for a positive world growth rate (`exercise_18_14`), and when it fails the zero-growth
  configuration with slack free entry exists iff `Ψ(0) ≤ 1` (`exercise_18_14_corner`,
  `worldGrowth_free_entry_iff`).
* World steady states for arbitrary `ρ_j` (`worldGrowth_steadyState`): a root of `Ψ = 1` gives a
  steady-state world equilibrium, and every one has `Ψ(g) = 1`, `ν_j = ν_j*(g)`.
* Proposition 18.5 (`proposition_18_5`, `exercise_18_15`): existence and uniqueness, with
  `g = g*`; comparative statics: `g*` strictly increasing in `η_k`, `π̄_k` (i.e. `L_k`), strictly
  decreasing in `ζ_k` (`proposition_18_5_comparative`).
* Exercise 18.16 (country block only): given the world growth rate, each country's reduced
  system is locally a saddle (`exercise_18_16`, from `proposition_18_4_local`); the coupled
  `2J`-dimensional world linearisation is not formalised.
* Exercise 18.17: with `ρ_j` differing, `Ψ(0) > 1` gives a unique `g > 0` with `Ψ(g) = 1`
  (intermediate value theorem; `exercise_18_17`), hence a unique world steady state
  (`exercise_18_17_world`).
* Exercise 18.18: an aggregator `G` homogeneous of degree one: steady states need `G(ν) = 1`
  (`exercise_18_18_steady`), so `g* = (G(a^{1/φ})^φ − ρ)/θ` (`exercise_18_18_1`); with
  `G = max`, `g* = (max_j a_j − ρ)/θ` (`exercise_18_18_2`).
* Exercise 18.19: with growing population no steady state exists (`exercise_18_19_1`); the
  semi-endogenous variant `Ṅ_j = η_jN^φN_j^{−φ̃}Z_j`: value `βL_j(t)/(r−n)`
  (`exercise_18_19_2`), steady-state growth `g = n/(φ̃−φ)` with explicit `ν_j`
  (`exercise_18_19_3`), and a unique level of world technology (`exercise_18_19_3_level`).
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set MeasureTheory
open Acemoglu.ExpandingVariety

section WorldGrowth

/-- `a_j = η_jπ̄_j/ζ_j` (in the book `η_jβL_j/ζ_j`). -/
noncomputable def worldGrowth_a {J : ℕ} (η ζ prof : Fin J → ℝ) (j : Fin J) : ℝ :=
  η j * prof j / ζ j

/-- Acemoglu, (18.13), MS p. 717: the left-hand side `Ψ(g) = J⁻¹Σ_j(a_j/(ρ_j+θg))^{1/φ}`
(country-specific `ρ_j` for Exercise 18.17; the book has a common `ρ`). -/
noncomputable def worldGrowth_Psi {J : ℕ} (a ρ : Fin J → ℝ) (φ θ g : ℝ) : ℝ :=
  (∑ j, (a j / (ρ j + θ * g)) ^ (1 / φ)) / J

/-- `S = J⁻¹Σ_j a_j^{1/φ}`. -/
noncomputable def worldGrowth_S {J : ℕ} (a : Fin J → ℝ) (φ : ℝ) : ℝ :=
  (∑ j, a j ^ (1 / φ)) / J

/-- The world growth rate solving (18.13) with a common `ρ`: `g* = (S^φ − ρ)/θ`. -/
noncomputable def worldGrowth_gstar {J : ℕ} (a : Fin J → ℝ) (φ ρ θ : ℝ) : ℝ :=
  (worldGrowth_S a φ ^ φ - ρ) / θ

theorem worldGrowth_S_pos {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} (ha : ∀ j, 0 < a j) (φ : ℝ) :
    0 < worldGrowth_S a φ := by
  unfold worldGrowth_S
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hs : 0 < ∑ j, a j ^ (1 / φ) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (ha j) _) Finset.univ_nonempty
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  positivity

/-- `ν_j*(g)` of (18.11) is `(a_j/(ρ_j+θg))^{1/φ}`, so `Ψ(g) = J⁻¹Σ_jν_j*(g)` (MS p. 717). -/
theorem worldGrowth_Psi_eq_nu {J : ℕ} (η ζ prof ρ : Fin J → ℝ) (φ θ g : ℝ) :
    worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ g =
      (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g)) / J := by
  unfold worldGrowth_Psi worldGrowth_a techTransfer_nu techTransfer_rstar
  simp only [div_div]

/-- Acemoglu, (18.12), MS p. 717: **on a steady state relative technologies average to one**.
If `N = J⁻¹ΣN_j`, `N_j = ν_jN` and `N > 0`, then `J⁻¹Σν_j = 1`. -/
theorem equation_18_12 {J : ℕ} (hJ : 0 < J) {ν Nj : Fin J → ℝ} {N : ℝ} (hN : 0 < N)
    (havg : N = (∑ j, Nj j) / J) (hss : ∀ j, Nj j = ν j * N) : (∑ j, ν j) / J = 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  simp only [hss, ← Finset.sum_mul] at havg
  field_simp at havg ⊢
  nlinarith

/-- Acemoglu, (18.13), MS p. 717: **the left-hand side is strictly decreasing in `g`** (on
`g ≥ 0`, with `a_j, ρ_j > 0`), so (18.13) has at most one solution. -/
theorem equation_18_13 {J : ℕ} (hJ : 0 < J) {a ρ : Fin J → ℝ} {φ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hρ : ∀ j, 0 < ρ j) (hφ : 0 < φ) (hθ : 0 < θ) :
    StrictAntiOn (worldGrowth_Psi a ρ φ θ) (Ici 0) := by
  intro x hx y hy hxy
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  unfold worldGrowth_Psi
  apply div_lt_div_of_pos_right _ hJ'
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
  have h1 : 0 < ρ j + θ * x := by have := hρ j; positivity
  have h2 : 0 < ρ j + θ * y := by have := hρ j; positivity
  refine Real.rpow_lt_rpow (by have := ha j; positivity) ?_ (by positivity)
  exact div_lt_div_of_pos_left (ha j) h1 (by nlinarith)

/-- With a common discount rate, `Ψ(g) = S/(ρ+θg)^{1/φ}`. -/
theorem worldGrowth_Psi_const {J : ℕ} {a : Fin J → ℝ} {φ ρ θ g : ℝ} (ha : ∀ j, 0 < a j)
    (hr : 0 < ρ + θ * g) :
    worldGrowth_Psi a (fun _ => ρ) φ θ g = worldGrowth_S a φ / (ρ + θ * g) ^ (1 / φ) := by
  unfold worldGrowth_Psi worldGrowth_S
  have e : ∀ j, (a j / (ρ + θ * g)) ^ (1 / φ) = a j ^ (1 / φ) / (ρ + θ * g) ^ (1 / φ) :=
    fun j => Real.div_rpow (ha j).le hr.le _
  simp only [e]
  rw [← Finset.sum_div, div_right_comm]

/-- Acemoglu, (18.13), MS p. 717: **the unique solution**. With a common `ρ` and `ρ + θg > 0`,
`Ψ(g) = 1` iff `g = g* = (S^φ − ρ)/θ`. -/
theorem equation_18_13_root {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ g : ℝ}
    (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ) (hr : 0 < ρ + θ * g) :
    worldGrowth_Psi a (fun _ => ρ) φ θ g = 1 ↔ g = worldGrowth_gstar a φ ρ θ := by
  have hS := worldGrowth_S_pos hJ ha φ
  rw [worldGrowth_Psi_const ha hr, div_eq_one_iff_eq (Real.rpow_pos_of_pos hr _).ne']
  unfold worldGrowth_gstar
  constructor
  · intro h
    have h' : ρ + θ * g = worldGrowth_S a φ ^ φ := by
      rw [h, one_div, Real.rpow_inv_rpow hr.le hφ.ne']
    rw [eq_div_iff hθ.ne']; linarith
  · intro h
    have h' : ρ + θ * g = worldGrowth_S a φ ^ φ := by rw [h]; field_simp; ring
    rw [h', one_div, Real.rpow_rpow_inv hS.le hφ.ne']

/-- Acemoglu, (18.14), MS p. 717: **condition (18.14) holds iff `g* > 0`**:
`J⁻¹Σ(a_j/ρ)^{1/φ} > 1 ⇔ S^φ > ρ`. -/
theorem equation_18_14 {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hφ : 0 < φ) (hρ : 0 < ρ) (hθ : 0 < θ) :
    1 < (∑ j, (a j / ρ) ^ (1 / φ)) / J ↔ 0 < worldGrowth_gstar a φ ρ θ := by
  have hS := worldGrowth_S_pos hJ ha φ
  have h0 := worldGrowth_Psi_const (a := a) (φ := φ) (θ := θ) (g := 0) ha (by simpa using hρ)
  simp only [mul_zero, add_zero] at h0
  have e : (∑ j, (a j / ρ) ^ (1 / φ)) / J = worldGrowth_Psi a (fun _ => ρ) φ θ 0 := by
    unfold worldGrowth_Psi; simp
  rw [e, h0, one_lt_div (Real.rpow_pos_of_pos hρ _)]
  unfold worldGrowth_gstar
  rw [div_pos_iff_of_pos_right hθ, sub_pos]
  have hρ' : ρ = (ρ ^ (1 / φ)) ^ φ := by rw [one_div, Real.rpow_inv_rpow hρ.le hφ.ne']
  conv_rhs => rw [hρ']
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hρ.le _) hS.le hφ).symm

/-- Acemoglu, Exercise 18.14, MS p. 747: **(18.14) is necessary and sufficient for a positive
world growth rate**: some `g > 0` solves (18.13) iff (18.14) holds. -/
theorem exercise_18_14 {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hφ : 0 < φ) (hρ : 0 < ρ) (hθ : 0 < θ) :
    (∃ g, 0 < g ∧ worldGrowth_Psi a (fun _ => ρ) φ θ g = 1) ↔
      1 < (∑ j, (a j / ρ) ^ (1 / φ)) / J := by
  rw [equation_18_14 hJ ha hφ hρ hθ]
  constructor
  · rintro ⟨g, hg, h⟩
    rw [equation_18_13_root hJ ha hφ hθ (by positivity)] at h
    rwa [← h]
  · intro h
    refine ⟨_, h, (equation_18_13_root hJ ha hφ hθ (by positivity)).mpr rfl⟩

/-- Free entry at zero growth (`r = ρ`): for `ν > 0`, `η(1/ν)^φπ̄/ρ ≤ ζ` iff
`ν ≥ (ηπ̄/(ζρ))^{1/φ}`. -/
theorem worldGrowth_free_entry_iff {η ζ φ prof ρ ν : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hρ : 0 < ρ) (hν : 0 < ν) :
    η * (1 / ν) ^ φ * (prof / ρ) ≤ ζ ↔ (η * prof / (ζ * ρ)) ^ (1 / φ) ≤ ν := by
  have hνφ : 0 < ν ^ φ := Real.rpow_pos_of_pos hν φ
  rw [one_div ν, Real.inv_rpow hν.le]
  have e : η * (ν ^ φ)⁻¹ * (prof / ρ) ≤ ζ ↔ η * prof / (ζ * ρ) ≤ ν ^ φ := by
    rw [div_le_iff₀ (by positivity)]
    constructor <;> intro h
    · field_simp at h; nlinarith
    · field_simp; nlinarith
  rw [e]
  conv_rhs => rw [show ν = (ν ^ φ) ^ (1 / φ) by rw [one_div, Real.rpow_rpow_inv hν.le hφ.ne']]
  exact (Real.rpow_le_rpow_iff (by positivity) hνφ.le (by positivity)).symm

/-- Acemoglu, Exercise 18.14 (second part), MS p. 747: **the world equilibrium when (18.14)
fails**. With `g = 0` (`r = ρ`) free entry requires `ν_j ≥ (a_j/ρ)^{1/φ}` for every `j`
(`worldGrowth_free_entry_iff`); relative technologies with this property averaging to one exist
iff `J⁻¹Σ(a_j/ρ)^{1/φ} ≤ 1`, i.e. iff (18.14) fails. -/
theorem exercise_18_14_corner {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ : ℝ} :
    (∑ j, (a j / ρ) ^ (1 / φ)) / J ≤ 1 ↔
      ∃ ν : Fin J → ℝ, (∀ j, (a j / ρ) ^ (1 / φ) ≤ ν j) ∧ (∑ j, ν j) / J = 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  constructor
  · intro h
    set d := 1 - (∑ j, (a j / ρ) ^ (1 / φ)) / J
    refine ⟨fun j => (a j / ρ) ^ (1 / φ) + d, fun j => by simp only; linarith, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hJ'.ne']
    simp only [d]; ring
  · rintro ⟨ν, hν, h⟩
    exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hν j) hJ'.le).trans h.le

/-- Acemoglu, §18.3.2, MS pp. 716–717: **world steady states** (country-specific `ρ_j`, as in
Exercise 18.17). Let `g > 0`. (1) If `Ψ(g) = 1`, `ρ_j > (1−θ)g` and `gπ̄_j < (ρ_j+θg)κ_j` for all
`j`, then the paths `N_j = ν_j*(g)N(0)e^{gt}` are country equilibria for the world path
`N(0)e^{gt}`, which is their average (18.12). (2) Conversely, in every steady-state world
equilibrium (`N_j = ν_jN`, `ν_j > 0`, (18.12)) `ν_j = ν_j*(g)` and `Ψ(g) = 1`. -/
theorem worldGrowth_steadyState {J : ℕ} (hJ : 0 < J) {η ζ prof κ ρ : Fin J → ℝ} {φ θ N0 g : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) :
    (worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ g = 1 → (∀ j, (1 - θ) * g < ρ j) →
      (∀ j, g * prof j < techTransfer_rstar (ρ j) θ g * κ j) →
      ∃ C Z r V : Fin J → ℝ → ℝ, (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j)
          (ρ j) θ (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0)
          (techTransfer_world N0 g)
          (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0 *
            Real.exp (g * t)) (C j) (Z j) (r j) (V j)) ∧
        ∀ t, techTransfer_world N0 g t = (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
          (techTransfer_rstar (ρ j) θ g) * N0 * Real.exp (g * t)) / J) ∧
      ∀ (ν Nj0 : Fin J → ℝ) (Nj C Z r V : Fin J → ℝ → ℝ), (∀ j, 0 < ν j) →
        (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ (Nj0 j)
          (techTransfer_world N0 g) (Nj j) (C j) (Z j) (r j) (V j)) →
        (∀ j t, 0 ≤ t → Nj j t = ν j * techTransfer_world N0 g t) →
        (∀ t, 0 ≤ t → techTransfer_world N0 g t = (∑ j, Nj j t) / J) →
        (∀ j, ν j = techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g)) ∧
          worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ g = 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨fun hΨ htvc hκ => ?_, fun ν Nj0 Nj C Z r V hν hE hss havg => ?_⟩
  · have h := fun j => (proposition_18_4 (hη j) (hζ j) hφ (hprof j) hθ hN0 hg (htvc j)
      (hκ j)).1
    choose C Z r V hEq _ using h
    refine ⟨C, Z, r, V, hEq, fun t => ?_⟩
    rw [worldGrowth_Psi_eq_nu] at hΨ
    simp only [← Finset.sum_mul] at ⊢
    unfold techTransfer_world
    rw [show (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g)) *
      N0 * Real.exp (g * t) / J = ((∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
      (techTransfer_rstar (ρ j) θ g)) / J) * (N0 * Real.exp (g * t)) by ring, hΨ, one_mul]
  · have hνs : ∀ j, ν j = techTransfer_nu (η j) (ζ j) φ (prof j)
        (techTransfer_rstar (ρ j) θ g) := fun j =>
      (proposition_18_4_unique (hη j) (hζ j) hφ (hprof j) hθ hN0 hg (hν j) (hE j)
        (hss j)).1
    refine ⟨hνs, ?_⟩
    have h12 := equation_18_12 hJ (ν := ν) (Nj := fun j => Nj j 0)
      (techTransfer_world_pos hN0 (g := g) 0) (havg 0 le_rfl) (fun j => hss j 0 le_rfl)
    rw [worldGrowth_Psi_eq_nu, ← h12]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hνs j).symm

/-- Acemoglu, Proposition 18.5, MS p. 717: **the world growth rate**. Suppose (18.14) holds and
`ρ > (1−θ)g*` (and `g*π̄_j < r*κ_j`, automatic in the book by `techTransfer_book_kappa`). Then
there is a steady-state world equilibrium in which every country grows at `g*`, and every
steady-state world equilibrium with a positive common growth rate `g` has `g = g*` and
`ν_j = ν_j*(g*)`. -/
theorem proposition_18_5 {J : ℕ} (hJ : 0 < J) {η ζ prof κ : Fin J → ℝ} {φ ρ θ N0 : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0)
    (h14 : 1 < (∑ j, (worldGrowth_a η ζ prof j / ρ) ^ (1 / φ)) / J)
    (htvc : (1 - θ) * worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ < ρ)
    (hκ : ∀ j, worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ * prof j <
      techTransfer_rstar ρ θ (worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ) * κ j) :
    let gs := worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ
    0 < gs ∧
    (∃ C Z r V : Fin J → ℝ → ℝ, (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j)
          ρ θ (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar ρ θ gs) * N0)
          (techTransfer_world N0 gs)
          (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar ρ θ gs) * N0 *
            Real.exp (gs * t)) (C j) (Z j) (r j) (V j)) ∧
        ∀ t, techTransfer_world N0 gs t = (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
          (techTransfer_rstar ρ θ gs) * N0 * Real.exp (gs * t)) / J) ∧
      ∀ (g : ℝ) (ν Nj0 : Fin J → ℝ) (Nj C Z r V : Fin J → ℝ → ℝ), 0 < g → (∀ j, 0 < ν j) →
        (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) ρ θ (Nj0 j)
          (techTransfer_world N0 g) (Nj j) (C j) (Z j) (r j) (V j)) →
        (∀ j t, 0 ≤ t → Nj j t = ν j * techTransfer_world N0 g t) →
        (∀ t, 0 ≤ t → techTransfer_world N0 g t = (∑ j, Nj j t) / J) →
        g = gs ∧ ∀ j, ν j = techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar ρ θ gs) := by
  intro gs
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  have hgs : 0 < gs := (equation_18_14 hJ ha hφ hρ hθ).mp h14
  refine ⟨hgs, ?_, fun g ν Nj0 Nj C Z r V hg hν hE hss havg => ?_⟩
  · exact (worldGrowth_steadyState (ρ := fun _ => ρ) (κ := κ) hJ hη hζ hφ hprof hθ hN0 hgs).1
      ((equation_18_13_root hJ ha hφ hθ (by positivity)).mpr rfl) (fun _ => htvc) hκ
  · obtain ⟨hνs, hΨ⟩ := (worldGrowth_steadyState (ρ := fun _ => ρ) hJ hη hζ hφ hprof hθ hN0
      hg).2 ν Nj0 Nj C Z r V hν hE hss havg
    have hgeq : g = gs := (equation_18_13_root hJ ha hφ hθ (by positivity)).mp hΨ
    subst hgeq
    exact ⟨rfl, hνs⟩

/-- Acemoglu, Exercise 18.15, MS p. 747: **prove Proposition 18.5** (`proposition_18_5`). -/
theorem exercise_18_15 {J : ℕ} (hJ : 0 < J) {η ζ prof : Fin J → ℝ} {φ ρ θ : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∀ g, 0 < g → (worldGrowth_Psi (worldGrowth_a η ζ prof) (fun _ => ρ) φ θ g = 1 ↔
      g = worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ) := by
  intro g hg
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  exact equation_18_13_root hJ ha hφ hθ (by positivity)

/-- `g*` is strictly increasing in each `a_k`. -/
theorem worldGrowth_gstar_strictMono {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ : ℝ}
    (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ) (k : Fin J) :
    StrictMonoOn (fun x => worldGrowth_gstar (Function.update a k x) φ ρ θ) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  have hupd : ∀ z : ℝ, 0 < z → ∀ j, 0 < Function.update a k z j := fun z hz j => by
    by_cases hj : j = k
    · subst hj; simpa using hz
    · rw [Function.update_of_ne hj]; exact ha j
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hS : worldGrowth_S (Function.update a k x) φ < worldGrowth_S (Function.update a k y) φ := by
    unfold worldGrowth_S
    apply div_lt_div_of_pos_right _ hJ'
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
        exact Real.rpow_le_rpow hx0.le hxy.le (by positivity)
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · simp only [Function.update_self]
      exact Real.rpow_lt_rpow hx0.le hxy (by positivity)
  unfold worldGrowth_gstar
  apply div_lt_div_of_pos_right _ hθ
  have := Real.rpow_lt_rpow (worldGrowth_S_pos hJ (hupd x hx0) φ).le hS hφ
  linarith

/-- Acemoglu, Proposition 18.5 (comparative statics), MS p. 717: **a higher `η_k` or `L_k`, or a
lower `ζ_k`, raises the world growth rate**: `g*` is strictly increasing in `η_k` and in
`π̄_k = βL_k`, strictly decreasing in `ζ_k` (each on positive values, the others fixed). -/
theorem proposition_18_5_comparative {J : ℕ} (hJ : 0 < J) {η ζ prof : Fin J → ℝ} {φ ρ θ : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hθ : 0 < θ) (k : Fin J) :
    StrictMonoOn (fun e => worldGrowth_gstar (worldGrowth_a (Function.update η k e) ζ prof)
        φ ρ θ) (Ioi 0) ∧
      StrictMonoOn (fun l => worldGrowth_gstar (worldGrowth_a η ζ (Function.update prof k l))
        φ ρ θ) (Ioi 0) ∧
      StrictAntiOn (fun z => worldGrowth_gstar (worldGrowth_a η (Function.update ζ k z) prof)
        φ ρ θ) (Ioi 0) := by
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  have hM := worldGrowth_gstar_strictMono (ρ := ρ) hJ ha hφ hθ k
  have upd : ∀ (f : Fin J → ℝ) (v : ℝ) (j : Fin J), j ≠ k → Function.update f k v j = f j :=
    fun f v j hj => Function.update_of_ne hj v f
  have e1 : ∀ e, worldGrowth_a (Function.update η k e) ζ prof =
      Function.update (worldGrowth_a η ζ prof) k (e * prof k / ζ k) := fun e => by
    funext j; by_cases hj : j = k
    · subst hj; simp [worldGrowth_a]
    · simp only [worldGrowth_a]; rw [upd _ _ _ hj, upd _ _ _ hj]; rfl
  have e2 : ∀ l, worldGrowth_a η ζ (Function.update prof k l) =
      Function.update (worldGrowth_a η ζ prof) k (η k * l / ζ k) := fun l => by
    funext j; by_cases hj : j = k
    · subst hj; simp [worldGrowth_a]
    · simp only [worldGrowth_a]; rw [upd _ _ _ hj, upd _ _ _ hj]; rfl
  have e3 : ∀ z, worldGrowth_a η (Function.update ζ k z) prof =
      Function.update (worldGrowth_a η ζ prof) k (η k * prof k / z) := fun z => by
    funext j; by_cases hj : j = k
    · subst hj; simp [worldGrowth_a]
    · simp only [worldGrowth_a]; rw [upd _ _ _ hj, upd _ _ _ hj]; rfl
  have hηk := hη k
  have hζk := hζ k
  have hpk := hprof k
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · have hx0 : (0 : ℝ) < x := hx
    simp only [e1]
    exact hM (show (0 : ℝ) < x * prof k / ζ k by positivity)
      (show (0 : ℝ) < y * prof k / ζ k by have : (0 : ℝ) < y := hy; positivity)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hpk) hζk)
  · have hx0 : (0 : ℝ) < x := hx
    simp only [e2]
    exact hM (show (0 : ℝ) < η k * x / ζ k by positivity)
      (show (0 : ℝ) < η k * y / ζ k by have : (0 : ℝ) < y := hy; positivity)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hηk) hζk)
  · have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    simp only [e3]
    exact hM (show (0 : ℝ) < η k * prof k / y by positivity)
      (show (0 : ℝ) < η k * prof k / x by positivity)
      (div_lt_div_of_pos_left (by positivity) hx0 hxy)

/-- Acemoglu, Exercise 18.16, MS p. 747 (country block): **local dynamics of the world steady
state, taking the world growth rate as given**. At `g = g*` each country's reduced system
(`techTransfer_reduced_dynamics`) has a Jacobian with negative determinant at its steady state,
so one stable and one unstable eigenvalue (from `proposition_18_4_local`). The coupled world
system (where `g` is the endogenous growth rate of the average) is not formalised. -/
theorem exercise_18_16 {J : ℕ} {η ζ prof κ : Fin J → ℝ} {φ ρ θ : ℝ} (hη : ∀ j, 0 < η j)
    (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j) (hθ : 0 < θ)
    (hr : 0 < techTransfer_rstar ρ θ (worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ))
    (hκ : ∀ j, worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ * prof j <
      techTransfer_rstar ρ θ (worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ) * κ j)
    (j : Fin J) :
    let gs := worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ
    let rs := techTransfer_rstar ρ θ gs
    let ms := techTransfer_mstar (η j) (ζ j) (prof j) rs
    let cs := techTransfer_cstar (κ j) (prof j) gs rs
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ ∀ l, (-(φ * gs) - l) *
        (cs * (η j / (ζ j * ms)) * (1 - φ / θ) - l) - (-(φ * η j / ζ j)) *
        (cs * (gs - (rs + φ * gs) / θ) / ms) = (l - l1) * (l - l2) :=
  (proposition_18_4_local (hη j) (hζ j) hφ (hprof j) hθ hr (hκ j)).2.2

/-- Acemoglu, Exercise 18.17, MS p. 747: **different discount rates**. If `ρ_j > 0` and
`Ψ(0) = J⁻¹Σ(a_j/ρ_j)^{1/φ} > 1`, there is exactly one `g > 0` with `Ψ(g) = 1` (the left side
of (18.13) is continuous, strictly decreasing and eventually below one). -/
theorem exercise_18_17 {J : ℕ} (hJ : 0 < J) {a ρ : Fin J → ℝ} {φ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hρ : ∀ j, 0 < ρ j) (hφ : 0 < φ) (hθ : 0 < θ) (h0 : 1 < worldGrowth_Psi a ρ φ θ 0) :
    ∃! g, 0 < g ∧ worldGrowth_Psi a ρ φ θ g = 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set S := worldGrowth_S a φ
  have hS := worldGrowth_S_pos hJ ha φ
  set G := S ^ φ / θ + 1 with hGdef
  have hG : 0 < G := by positivity
  -- `Ψ(G) < 1`
  have hθG : S < (θ * G) ^ (1 / φ) := by
    have h1 : S ^ φ < θ * G := by rw [hGdef]; field_simp; linarith
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hS.le φ) h1 (show 0 < 1 / φ by positivity)
    rw [one_div, Real.rpow_rpow_inv hS.le hφ.ne'] at h2
    rw [one_div]; exact h2
  have hPG : worldGrowth_Psi a ρ φ θ G < 1 := by
    have hlt : worldGrowth_Psi a ρ φ θ G < S / (θ * G) ^ (1 / φ) := by
      unfold worldGrowth_Psi
      rw [show S / (θ * G) ^ (1 / φ) = (∑ j, (a j / (θ * G)) ^ (1 / φ)) / J by
        simp only [S, worldGrowth_S]
        have e : ∀ j, (a j / (θ * G)) ^ (1 / φ) = a j ^ (1 / φ) / (θ * G) ^ (1 / φ) :=
          fun j => Real.div_rpow (ha j).le (by positivity) _
        simp only [e]
        rw [← Finset.sum_div, div_right_comm]]
      apply div_lt_div_of_pos_right _ hJ'
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
      refine Real.rpow_lt_rpow (by have := ha j; have := hρ j; positivity) ?_ (by positivity)
      exact div_lt_div_of_pos_left (ha j) (by positivity) (by linarith [hρ j])
    have : S / (θ * G) ^ (1 / φ) < 1 := by
      rw [div_lt_one (by positivity)]; exact hθG
    linarith
  have hanti := equation_18_13 hJ ha hρ hφ hθ
  -- continuity on `[0, G]`
  have hcont : ContinuousOn (worldGrowth_Psi a ρ φ θ) (Icc 0 G) := by
    unfold worldGrowth_Psi
    refine ContinuousOn.div_const (continuousOn_finsetSum _ fun j _ => ?_) _
    refine ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by positivity)
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul
      continuousOn_id)) fun x hx => ?_
    have := hρ j; have : (0 : ℝ) ≤ x := hx.1; positivity
  obtain ⟨g, hgI, hgv⟩ := intermediate_value_Icc' hG.le hcont
    (show (1 : ℝ) ∈ Icc (worldGrowth_Psi a ρ φ θ G) (worldGrowth_Psi a ρ φ θ 0) from
      ⟨hPG.le, h0.le⟩)
  have hg : 0 < g := by
    rcases eq_or_lt_of_le hgI.1 with h | h
    · rw [← h] at hgv; linarith
    · exact h
  refine ⟨g, ⟨hg, hgv⟩, fun g' ⟨hg', hg'v⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti (Set.mem_Ici.mpr hg'.le) (Set.mem_Ici.mpr hg.le) h; linarith
  · have := hanti (Set.mem_Ici.mpr hg.le) (Set.mem_Ici.mpr hg'.le) h; linarith

/-- Acemoglu, Exercise 18.17, MS p. 747: **a unique steady-state world equilibrium with
different discount rates**. Under the hypotheses of `exercise_18_17` let `g*` be the root; if
`ρ_j > (1−θ)g*` and `g*π̄_j < (ρ_j+θg*)κ_j`, a steady-state world equilibrium growing at `g*`
exists, and every steady-state world equilibrium with positive growth grows at `g*`. -/
theorem exercise_18_17_world {J : ℕ} (hJ : 0 < J) {η ζ prof κ ρ : Fin J → ℝ} {φ θ N0 gs : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hρ : ∀ j, 0 < ρ j) (hθ : 0 < θ) (hN0 : 0 < N0) (hgs : 0 < gs)
    (hroot : worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ gs = 1)
    (htvc : ∀ j, (1 - θ) * gs < ρ j)
    (hκ : ∀ j, gs * prof j < techTransfer_rstar (ρ j) θ gs * κ j) :
    (∃ C Z r V : Fin J → ℝ → ℝ, (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j)
          (ρ j) θ (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ gs) * N0)
          (techTransfer_world N0 gs)
          (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ gs) * N0 *
            Real.exp (gs * t)) (C j) (Z j) (r j) (V j)) ∧
        ∀ t, techTransfer_world N0 gs t = (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
          (techTransfer_rstar (ρ j) θ gs) * N0 * Real.exp (gs * t)) / J) ∧
      ∀ (g : ℝ) (ν Nj0 : Fin J → ℝ) (Nj C Z r V : Fin J → ℝ → ℝ), 0 < g → (∀ j, 0 < ν j) →
        (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ (Nj0 j)
          (techTransfer_world N0 g) (Nj j) (C j) (Z j) (r j) (V j)) →
        (∀ j t, 0 ≤ t → Nj j t = ν j * techTransfer_world N0 g t) →
        (∀ t, 0 ≤ t → techTransfer_world N0 g t = (∑ j, Nj j t) / J) → g = gs := by
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  refine ⟨(worldGrowth_steadyState hJ hη hζ hφ hprof hθ hN0 hgs).1 hroot htvc hκ,
    fun g ν Nj0 Nj C Z r V hg hν hE hss havg => ?_⟩
  have hΨ := ((worldGrowth_steadyState hJ hη hζ hφ hprof hθ hN0 hg).2 ν Nj0 Nj C Z r V hν hE
    hss havg).2
  by_contra hne
  have hanti := equation_18_13 hJ ha hρ hφ hθ
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti (Set.mem_Ici.mpr hg.le) (Set.mem_Ici.mpr hgs.le) h; linarith
  · have := hanti (Set.mem_Ici.mpr hgs.le) (Set.mem_Ici.mpr hg.le) h; linarith

/-- An aggregator homogeneous of degree one: `G(cv) = cG(v)` for `c > 0` (Exercise 18.18). -/
def worldGrowth_HD1 {J : ℕ} (G : (Fin J → ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (v : Fin J → ℝ), 0 < c → G (c • v) = c * G v

/-- Acemoglu, Exercise 18.18 (1), MS p. 747: with `N = G(N_1, …, N_J)`, `G` homogeneous of
degree one, a steady state `N_j = ν_jN` (`N > 0`) requires `G(ν) = 1`. -/
theorem exercise_18_18_steady {J : ℕ} {G : (Fin J → ℝ) → ℝ} (hG : worldGrowth_HD1 G)
    {N : ℝ} {ν Nv : Fin J → ℝ} (hN : 0 < N) (hagg : N = G Nv) (hss : Nv = N • ν) : G ν = 1 := by
  rw [hss, hG N ν hN] at hagg
  have := mul_left_cancel₀ hN.ne' (hagg.symm.trans (mul_one N).symm)
  exact this

/-- Acemoglu, Exercise 18.18 (1), MS p. 747: **the world growth rate with a homogeneous
aggregator**. Since `ν_j*(g) = (ρ+θg)^{−1/φ}a_j^{1/φ}`, `G(ν*(g)) = 1` iff
`g = (G(a^{1/φ})^φ − ρ)/θ` (for `ρ + θg > 0`, `G(a^{1/φ}) > 0`). -/
theorem exercise_18_18_1 {J : ℕ} {G : (Fin J → ℝ) → ℝ} (hG : worldGrowth_HD1 G)
    {a : Fin J → ℝ} {φ ρ θ g : ℝ} (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ)
    (hr : 0 < ρ + θ * g) (hGa : 0 < G (fun j => a j ^ (1 / φ))) :
    G (fun j => (a j / (ρ + θ * g)) ^ (1 / φ)) = 1 ↔
      g = (G (fun j => a j ^ (1 / φ)) ^ φ - ρ) / θ := by
  set x := ρ + θ * g
  have hx : 0 < x ^ (1 / φ) := Real.rpow_pos_of_pos hr _
  have hv : (fun j => (a j / x) ^ (1 / φ)) = (1 / x ^ (1 / φ)) • fun j => a j ^ (1 / φ) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.div_rpow (ha j).le hr.le]; ring
  rw [hv, hG _ _ (by positivity), one_div_mul_eq_div, div_eq_one_iff_eq hx.ne']
  constructor
  · intro h
    have h' : x = G (fun j => a j ^ (1 / φ)) ^ φ := by
      rw [h, one_div, Real.rpow_inv_rpow hr.le hφ.ne']
    rw [eq_div_iff hθ.ne']; simp only [x] at h'; linarith
  · intro h
    have h' : x = G (fun j => a j ^ (1 / φ)) ^ φ := by
      simp only [x]; rw [h]; field_simp; ring
    rw [h']
    generalize G (fun j => a j ^ (1 / φ)) = y at hGa ⊢
    rw [one_div, Real.rpow_rpow_inv hGa.le hφ.ne']

/-- Acemoglu, Exercise 18.18 (2), MS p. 747: **`N = max_j N_j`**. The maximum is homogeneous of
degree one, and the world growth rate is explicit: `G(ν*(g)) = 1` iff
`g = (max_j a_j − ρ)/θ`. -/
theorem exercise_18_18_2 {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ g : ℝ}
    (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ) (hr : 0 < ρ + θ * g) :
    let hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    worldGrowth_HD1 (fun v : Fin J → ℝ => Finset.univ.sup' hne v) ∧
      (Finset.univ.sup' hne (fun j => (a j / (ρ + θ * g)) ^ (1 / φ)) = 1 ↔
        g = (Finset.univ.sup' hne a - ρ) / θ) := by
  intro hne
  -- the maximum of a function is attained
  have hmax : ∀ f : Fin J → ℝ, ∀ k, (∀ j, f j ≤ f k) → Finset.univ.sup' hne f = f k :=
    fun f k hk => le_antisymm (Finset.sup'_le _ _ fun j _ => hk j)
      (Finset.le_sup' f (Finset.mem_univ k))
  have hHD : worldGrowth_HD1 (fun v : Fin J → ℝ => Finset.univ.sup' hne v) := by
    intro c v hc
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ v hne
    simp only
    rw [hmax v k fun j => hk j (Finset.mem_univ j), hmax (c • v) k fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) hc.le]
    simp
  refine ⟨hHD, ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ a hne
  have hGa : Finset.univ.sup' hne (fun j => a j ^ (1 / φ)) = a k ^ (1 / φ) :=
    hmax _ k fun j => Real.rpow_le_rpow (ha j).le (hk j (Finset.mem_univ j)) (by positivity)
  have hpos : 0 < Finset.univ.sup' hne (fun j => a j ^ (1 / φ)) := by
    rw [hGa]; exact Real.rpow_pos_of_pos (ha k) _
  have h := exercise_18_18_1 hHD ha hφ hθ hr hpos
  beta_reduce at h
  rw [h, hGa, hmax a k fun j => hk j (Finset.mem_univ j), one_div,
    Real.rpow_inv_rpow (ha k).le hφ.ne']

/-- Acemoglu, Exercise 18.19 (1), MS p. 747: **no steady state with population growth**. If
labour grows, `L(t) = L(0)e^{nt}` with `n > 0`, profits `βL(t)` grow; with a constant interest
rate `r` and a constant relative position (`(N/N_j)^φ ≡ q`), binding free entry
`ηqV(t) = ζ` would make the value (13.7) constant, but then (13.8) gives `rV = βL(t)` for all
`t > 0`, impossible. -/
theorem exercise_18_19_1 {β L0 n r η ζ q : ℝ} (hn : 0 < n) (hβL : 0 < β * L0) (hη : 0 < η)
    (hq : 0 < q) {V : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv (fun _ => r) (fun s => β * L0 * Real.exp (n * s)) t)
      atTop (𝓝 (V t))) :
    ¬ ∀ t, 0 ≤ t → η * q * V t = ζ := by
  intro hent
  have hπc : Continuous fun s => β * L0 * Real.exp (n * s) := by fun_prop
  have hVc : ∀ t, 0 ≤ t → V t = ζ / (η * q) := fun t ht => by
    rw [eq_div_iff (by positivity)]; linarith [hent t ht]
  have hkey : ∀ t, 0 < t → r * V t - β * L0 * Real.exp (n * t) = 0 := fun t ht => by
    have h1 := (equation_13_8 continuous_const hπc hV ht.le).2 ht
    have h2 : HasDerivAt V 0 t := (hasDerivAt_const t (ζ / (η * q))).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds ht] with s hs using hVc s hs.le)
    exact h1.unique h2
  have k1 := hkey 1 one_pos
  have k2 := hkey 2 two_pos
  rw [hVc 1 zero_le_one] at k1
  rw [hVc 2 zero_le_two] at k2
  have : Real.exp (n * 1) < Real.exp (n * 2) := Real.exp_lt_exp.mpr (by linarith)
  nlinarith

/-- Acemoglu, Exercise 18.19 (2), MS p. 747: **the value of a variety with growing labour**.
If `r > n`, `V(t) = βL(0)e^{nt}/(r−n)` is the value (13.7) of the profit flow `βL(0)e^{ns}` at
the constant interest rate `r` (Chapter 13's (13.35)); via `equation_13_7_of_hjb`. -/
theorem exercise_18_19_2 {β L0 n r : ℝ} (hβL : 0 < β * L0) (hrn : n < r) :
    ∀ t, 0 ≤ t → Tendsto (labEquip_pv (fun _ => r) (fun s => β * L0 * Real.exp (n * s)) t)
      atTop (𝓝 (β * L0 * Real.exp (n * t) / (r - n))) := by
  have hrn' : 0 < r - n := by linarith
  intro t ht
  refine equation_13_7_of_hjb (V := fun s => β * L0 * Real.exp (n * s) / (r - n))
    continuous_const (by fun_prop) (fun s _ => ?_) (fun s _ => ?_) ht
  · have h := ((((hasDerivAt_id' s).const_mul n).exp).const_mul (β * L0)).div_const (r - n)
    convert h using 1
    field_simp
    ring
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff
      (C := β * L0 / (r - n) * Real.exp (r * s)) (b := n - r) (by positivity)).mpr
      (by linarith)
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [show Real.exp (-((T - s) * r)) * (β * L0 * Real.exp (n * T) / (r - n)) =
      β * L0 / (r - n) * (Real.exp (-((T - s) * r)) * Real.exp (n * T)) by ring,
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- Acemoglu, Exercise 18.19 (2)–(3), MS p. 747: **the semi-endogenous variant**. With
`Ṅ_j = η N^φ N_j^{−φ̃} Z_j` (`φ̃ > φ`), world technology `N(0)e^{gt}`, `N_j = νN`, labour
`ℓe^{nt}` and the value `βℓe^{nt}/(r−n)` (`exercise_18_19_2`), free entry binds at every date
iff `g = n/(φ̃ − φ)` and `ν^{φ̃} = ηβℓN(0)^{φ−φ̃}/(ζ(r−n))`: the growth rate is pinned down by
population growth alone (no scale effect). -/
theorem exercise_18_19_3 {η ζ β ℓ n r φ φt N0 ν g : ℝ} (hη : 0 < η) (hζ : 0 < ζ)
    (hβℓ : 0 < β * ℓ) (hrn : n < r) (hφφ : φ < φt) (hN0 : 0 < N0) (hν : 0 < ν) :
    (∀ t, η * (N0 * Real.exp (g * t)) ^ φ * (ν * (N0 * Real.exp (g * t))) ^ (-φt) *
        (β * ℓ * Real.exp (n * t) / (r - n)) = ζ) ↔
      g = n / (φt - φ) ∧ ν ^ φt = η * β * ℓ * N0 ^ (φ - φt) / (ζ * (r - n)) := by
  have hrn' : 0 < r - n := by linarith
  have hφ' : 0 < φt - φ := by linarith
  -- the left side is `K e^{((φ−φ̃)g + n)t}` with `K = ηβℓ N0^{φ−φ̃} ν^{−φ̃}/(r−n)`
  have hform : ∀ t, η * (N0 * Real.exp (g * t)) ^ φ * (ν * (N0 * Real.exp (g * t))) ^ (-φt) *
      (β * ℓ * Real.exp (n * t) / (r - n)) =
      η * β * ℓ * N0 ^ (φ - φt) * ν ^ (-φt) / (r - n) *
        Real.exp (((φ - φt) * g + n) * t) := fun t => by
    rw [Real.mul_rpow hν.le (by positivity), Real.mul_rpow hN0.le (by positivity),
      Real.mul_rpow hN0.le (by positivity), ← Real.exp_mul, ← Real.exp_mul,
      Real.rpow_sub hN0, Real.rpow_neg hN0.le]
    rw [show ((φ - φt) * g + n) * t = g * t * φ + g * t * -φt + n * t by ring,
      Real.exp_add, Real.exp_add]
    have : 0 < N0 ^ φt := Real.rpow_pos_of_pos hN0 _
    field_simp
  have hK : 0 < η * β * ℓ * N0 ^ (φ - φt) * ν ^ (-φt) / (r - n) := by
    have := Real.rpow_pos_of_pos hN0 (φ - φt)
    have := Real.rpow_pos_of_pos hν (-φt)
    rw [show η * β * ℓ = η * (β * ℓ) by ring]
    positivity
  have hνφ : 0 < ν ^ φt := Real.rpow_pos_of_pos hν _
  have hνneg : ν ^ (-φt) = 1 / ν ^ φt := by rw [Real.rpow_neg hν.le, one_div]
  simp only [hform]
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have h1 := h 1
    rw [h0, mul_one] at h1
    have hexp : (φ - φt) * g + n = 0 := by
      have := Real.exp_eq_one_iff _ |>.mp (by
        have := mul_left_cancel₀ hζ.ne' (h1.trans (mul_one ζ).symm)
        exact this)
      exact this
    refine ⟨by field_simp; linarith, ?_⟩
    rw [hνneg] at h0
    field_simp at h0 ⊢
    linarith
  · rintro ⟨hg, hν'⟩ t
    have hexp : ((φ - φt) * g + n) * t = 0 := by rw [hg]; field_simp; ring
    rw [hexp, Real.exp_zero, mul_one, hνneg, hν']
    field_simp
    exact div_self hβℓ.ne'

/-- Acemoglu, Exercise 18.19 (3), MS p. 747: **the level of world technology**. If
`ν_j^{φ̃} = b_jN(0)^{φ−φ̃}` (`b_j > 0`, from `exercise_18_19_3`), the world-average condition
`J⁻¹Σν_j = 1` holds for exactly one `N(0) > 0`. -/
theorem exercise_18_19_3_level {J : ℕ} (hJ : 0 < J) {b : Fin J → ℝ} {φ φt : ℝ}
    (hb : ∀ j, 0 < b j) (hφφ : φ < φt) (hφt : 0 < φt) :
    ∃! N0 : ℝ, 0 < N0 ∧ (∑ j, (b j * N0 ^ (φ - φt)) ^ (1 / φt)) / J = 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set T := worldGrowth_S b φt
  have hT := worldGrowth_S_pos hJ hb φt
  set e := (φt - φ) / φt with hedef
  have he : 0 < e := by rw [hedef]; exact div_pos (by linarith) hφt
  -- the average is `T N0^{−e}`
  have hform : ∀ N0, 0 < N0 →
      (∑ j, (b j * N0 ^ (φ - φt)) ^ (1 / φt)) / J = T / N0 ^ e := fun N0 hN0 => by
    simp only [T, worldGrowth_S]
    have e' : ∀ j, (b j * N0 ^ (φ - φt)) ^ (1 / φt) = b j ^ (1 / φt) / N0 ^ e := fun j => by
      rw [Real.mul_rpow (hb j).le (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le,
        div_eq_mul_inv (b j ^ (1 / φt)), ← Real.rpow_neg hN0.le]
      congr 2
      rw [hedef]; field_simp; ring
    simp only [e']
    rw [← Finset.sum_div, div_right_comm]
  refine ⟨T ^ (1 / e), ⟨Real.rpow_pos_of_pos hT _, ?_⟩, fun N0 ⟨hN0, h⟩ => ?_⟩
  · rw [hform _ (Real.rpow_pos_of_pos hT _), ← Real.rpow_mul hT.le,
      one_div_mul_cancel he.ne', Real.rpow_one, div_self hT.ne']
  · rw [hform N0 hN0, div_eq_one_iff_eq (Real.rpow_pos_of_pos hN0 _).ne'] at h
    rw [h, ← Real.rpow_mul hN0.le, mul_one_div_cancel he.ne', Real.rpow_one]

end WorldGrowth

end Acemoglu.TechnologyDiffusion
