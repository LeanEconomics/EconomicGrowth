/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Trefler's factor-content equations (Acemoglu, (3.29))

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, §3.6, MS pp. 119–120.

For one factor (capital, say), (3.29) reads `X_j = A_j K_j − c_j Σ_i A_i K_i` for
`j = 1, …, N`, where `c_j` are consumption shares (`Σ_j c_j = 1`). In terms of the effective
supplies `z_i = A_i K_i` this is `X = (I − c 1ᵀ) z` (`treflerMap c`).

* `treflerMap` is a linear projection (`equation_3_29_idempotent`) whose kernel is the line
  spanned by `c` (`equation_3_29_ker`) and whose range has dimension `N − 1`
  (`equation_3_29_rank`).
* Every image satisfies `Σ_j X_j = 0` (`equation_3_29_sum_zero`), and the system is solvable
  iff `Σ_j X_j = 0` (`equation_3_29_solvable_iff`); two solutions differ by a multiple of `c`
  (`equation_3_29_solutions`); for the productivities themselves, `A` and `A'` give the same net
  factor exports iff `A'_i = A_i + λ c_i/K_i` (`equation_3_29_productivity`).
* With a normalisation (one country's `z_{j₀}` fixed, `c_{j₀} ≠ 0`) and `Σ X = 0`, the solution
  is unique (`equation_3_29_normalised`).
* The book's claim that the `2N` equations can be solved for the `2N` unknowns is false:
  `equation_3_29_printed_false` (the solution is never unique, and does not exist unless
  `Σ X = 0`).
-/

namespace Acemoglu.SolowData

open Finset

section TreflerHOV

variable {N : ℕ}

/-- Acemoglu, (3.29), MS p. 120: the map `z ↦ X`, `X_j = z_j − c_j Σ_i z_i`, from effective
factor supplies `z_i = A_i K_i` to net factor exports. -/
noncomputable def treflerMap (c : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun z := fun j => z j - c j * ∑ i, z i
  map_add' z w := by
    funext j
    simp only [Pi.add_apply, sum_add_distrib]
    ring
  map_smul' r z := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

theorem treflerMap_apply (c z : Fin N → ℝ) (j : Fin N) :
    treflerMap c z j = z j - c j * ∑ i, z i := rfl

/-- Acemoglu, (3.29): net factor exports sum to zero across countries. -/
theorem equation_3_29_sum_zero {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (z : Fin N → ℝ) :
    ∑ j, treflerMap c z j = 0 := by
  simp only [treflerMap_apply, sum_sub_distrib, ← sum_mul, hc, one_mul, sub_self]

/-- Acemoglu, (3.29): `I − c 1ᵀ` is a projection (`1ᵀ c = 1`). -/
theorem equation_3_29_idempotent {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (z : Fin N → ℝ) :
    treflerMap c (treflerMap c z) = treflerMap c z := by
  funext j
  rw [treflerMap_apply, equation_3_29_sum_zero hc, mul_zero, sub_zero]

/-- Acemoglu, (3.29): the kernel of `I − c 1ᵀ` is the line spanned by `c`. -/
theorem equation_3_29_ker {c : Fin N → ℝ} (hc : ∑ i, c i = 1) :
    LinearMap.ker (treflerMap c) = Submodule.span ℝ {c} := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨∑ i, z i, ?_⟩
    funext j
    have := congrFun h j
    rw [treflerMap_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, this, mul_comm]
  · rintro ⟨r, rfl⟩
    funext j
    simp only [treflerMap_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← mul_sum, hc]
    ring

/-- Acemoglu, (3.29): two effective-supply vectors give the same net factor exports iff they
differ by a multiple of the consumption shares `c`. -/
theorem equation_3_29_solutions {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (z z' : Fin N → ℝ) :
    treflerMap c z = treflerMap c z' ↔ ∃ r : ℝ, z' = z + r • c := by
  have hk := equation_3_29_ker hc
  constructor
  · intro h
    have hm : z' - z ∈ LinearMap.ker (treflerMap c) := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    rw [hk, Submodule.mem_span_singleton] at hm
    obtain ⟨r, hr⟩ := hm
    exact ⟨r, by rw [hr]; abel⟩
  · rintro ⟨r, rfl⟩
    have hm : r • c ∈ LinearMap.ker (treflerMap c) := by
      rw [hk]; exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self c)
    rw [LinearMap.mem_ker] at hm
    rw [map_add, hm, add_zero]

/-- Acemoglu, (3.29): the system `X = (I − c 1ᵀ) z` has a solution iff `Σ_j X_j = 0`
(then `z = X` is one). -/
theorem equation_3_29_solvable_iff {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (X : Fin N → ℝ) :
    (∃ z, treflerMap c z = X) ↔ ∑ j, X j = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact equation_3_29_sum_zero hc z
  · intro hX
    refine ⟨X, ?_⟩
    funext j
    rw [treflerMap_apply, hX, mul_zero, sub_zero]

/-- Acemoglu, (3.29): the range of `I − c 1ᵀ` has dimension `N − 1` (rank–nullity, with the
kernel spanned by `c ≠ 0`). -/
theorem equation_3_29_rank {c : Fin N → ℝ} (hc : ∑ i, c i = 1) :
    Module.finrank ℝ (LinearMap.range (treflerMap c)) = N - 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h := LinearMap.finrank_range_add_finrank_ker (treflerMap c)
  rw [equation_3_29_ker hc, finrank_span_singleton hc0, Module.finrank_fin_fun] at h
  omega

/-- Acemoglu, (3.29) for the productivities: with `K_i > 0`, two productivity vectors give the
same net capital exports iff `A'_i = A_i + λ c_i / K_i` for some `λ`. -/
theorem equation_3_29_productivity {c K A A' : Fin N → ℝ} (hc : ∑ i, c i = 1)
    (hK : ∀ i, 0 < K i) :
    (∀ j, A j * K j - c j * ∑ i, A i * K i = A' j * K j - c j * ∑ i, A' i * K i) ↔
      ∃ r : ℝ, ∀ i, A' i = A i + r * c i / K i := by
  have := equation_3_29_solutions hc (fun i => A i * K i) (fun i => A' i * K i)
  rw [funext_iff] at this
  simp only [treflerMap_apply] at this
  rw [this]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i => ?_⟩
    have := congrFun hr i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    field_simp [(hK i).ne']
    linarith
  · rintro ⟨r, hr⟩
    refine ⟨r, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr i]
    field_simp [(hK i).ne']

/-- Acemoglu, (3.29) with a normalisation: if `Σ X = 0`, `c_{j₀} ≠ 0` and the effective supply
of one country `z_{j₀} = v` is fixed (e.g. `A_US = 1`), the solution is unique. -/
theorem equation_3_29_normalised {c : Fin N → ℝ} (hc : ∑ i, c i = 1) {X : Fin N → ℝ}
    (hX : ∑ j, X j = 0) {j₀ : Fin N} (hj₀ : c j₀ ≠ 0) (v : ℝ) :
    ∃! z : Fin N → ℝ, treflerMap c z = X ∧ z j₀ = v := by
  have hsol : treflerMap c X = X := by
    funext j; rw [treflerMap_apply, hX, mul_zero, sub_zero]
  set r := (v - X j₀) / c j₀ with hr
  refine ⟨X + r • c, ⟨?_, ?_⟩, ?_⟩
  · exact (((equation_3_29_solutions hc X (X + r • c)).mpr ⟨r, rfl⟩).symm).trans hsol
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    field_simp
    ring
  · rintro z ⟨hz, hzv⟩
    obtain ⟨r', hr'⟩ := (equation_3_29_solutions hc X z).mp (by rw [hsol, hz])
    have hrr : r' = r := by
      have := congrFun hr' j₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzv] at this
      rw [hr]
      field_simp
      linarith
    rw [hr', hrr]

/-- Acemoglu, (3.29), MS p. 120, is false as stated ("the above system of `2 × N` equations can
be solved for the same number of unknowns"): for `N ≥ 1` and any shares with `Σ c = 1`, the
two systems (capital and human capital) never have a unique solution; with `X = 0` both `z = 0`
and `z = c` solve them. -/
theorem equation_3_29_printed_false {c : Fin N → ℝ} (hc : ∑ i, c i = 1) :
    ¬ ∀ XK XH : Fin N → ℝ, ∃! zz : (Fin N → ℝ) × (Fin N → ℝ),
      treflerMap c zz.1 = XK ∧ treflerMap c zz.2 = XH := by
  intro h
  obtain ⟨zz, _, huniq⟩ := h 0 0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcz : treflerMap c c = 0 := by
    have : c ∈ LinearMap.ker (treflerMap c) := by
      rw [equation_3_29_ker hc]; exact Submodule.mem_span_singleton_self c
    exact this
  have h1 := huniq (0, 0) ⟨map_zero _, map_zero _⟩
  have h2 := huniq (c, c) ⟨hcz, hcz⟩
  have : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) = (c, c) := h1.trans h2.symm
  exact hc0 (congrArg Prod.fst this).symm

end TreflerHOV

end Acemoglu.SolowData
