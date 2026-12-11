/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import DifferenceEquations.Scalar
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Difference equations (Acemoglu, §B.8 and Exercises B.9–B.10)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, MS pp. 1175–1178.

* Scalar `x(t + 1) = a x(t) + b`: closed form `text_B_8_scalar_solution`, steady state
  `text_B_8_scalar_steady_state`, convergence for `|a| < 1` (`text_B_8_scalar_tendsto`) and
  divergence for `|a| > 1` (`text_B_8_scalar_diverges`), reusing Miao's `eq_1_3` family from
  `DifferenceEquations.Scalar`.
* Theorem B.14 (distinct real eigenvalues): `theorem_B_14`, `theorem_B_14_solves`.
* Theorem B.15 (time-varying linear system; printed title says "Differential"): with the
  product state-transition matrix `diffEqB_stateTransition` (`Φ(t, s) = A(t − 1) ⋯ A(s)`),
  `theorem_B_15` = `exercise_B_9`, no invertibility needed. The representation
  `Φ(t, s) = X(t)X(s)⁻¹` holds when every `A(t)` is invertible
  (`theorem_B_15_fundamental_inverse`) and fails otherwise (`theorem_B_15_printed_false`,
  `theorem_B_15_printed_false_singular`).
* Theorem B.16 (existence and uniqueness for `x(t + 1) = G(x(t))`): `theorem_B_16`.
* Exercise B.10 (`n`th-order equation, `H` taking `t` as an argument): `exercise_B_10`, via the
  recursive solution `exerciseB10Solution`; the autonomous form `exercise_B_10_autonomous`.
-/

namespace Acemoglu.DifferentialEquations

open Filter Topology Finset
open scoped Matrix

section DifferenceEquationsB

/-- Acemoglu, §B.8, MS p. 1175: the solution of `x(t + 1) = a x(t) + b`, `x(0) = x₀`, is
`x₀ + bt` if `a = 1` and `aᵗ(x₀ − b/(1 − a)) + b/(1 − a)` otherwise (the case `a ≠ 1` is Miao's
(1.3), `Miao.DifferenceEquations.eq_1_3`). -/
theorem text_B_8_scalar_solution (a b x₀ : ℝ) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = a * x t + b)
    (h0 : x 0 = x₀) (t : ℕ) :
    x t = if a = 1 then x₀ + b * t else a ^ t * (x₀ - b / (1 - a)) + b / (1 - a) := by
  by_cases ha : a = 1
  · simp only [ha, ↓reduceIte]
    subst ha
    induction t with
    | zero => simp [h0]
    | succ k ih => rw [hx k, ih]; push_cast; ring
  · simp only [ha, ↓reduceIte]
    have hs : Miao.DifferenceEquations.IsScalarSol a b (fun _ => 1) x := fun t => by
      rw [hx t, mul_one]
    rw [(Miao.DifferenceEquations.eq_1_3 ha x).1 hs t, h0]
    ring

/-- Acemoglu, §B.8, MS p. 1175: for `a ≠ 1` the point `x* = b/(1 − a)` is a steady state of
`x(t + 1) = a x(t) + b`. -/
theorem text_B_8_scalar_steady_state {a : ℝ} (ha : a ≠ 1) (b : ℝ) :
    b / (1 - a) = a * (b / (1 - a)) + b := by
  have h : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  field_simp
  ring

/-- Acemoglu, §B.8, MS p. 1175: if `|a| < 1` every solution converges to `x* = b/(1 − a)`
(Miao, `eq_1_3_tendsto`). -/
theorem text_B_8_scalar_tendsto {a b : ℝ} (ha : |a| < 1) {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = a * x t + b) : Tendsto x atTop (𝓝 (b / (1 - a))) :=
  Miao.DifferenceEquations.eq_1_3_tendsto ha fun t => by rw [hx t, mul_one]

/-- Acemoglu, §B.8, MS p. 1175: if `|a| > 1` every solution not starting at `x*` diverges,
`|x(t)| → ∞` (Miao, `eq_1_3_diverges`). -/
theorem text_B_8_scalar_diverges {a b : ℝ} (ha : 1 < |a|) {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = a * x t + b) (h0 : x 0 ≠ b / (1 - a)) :
    Tendsto (fun t => |x t|) atTop atTop :=
  Miao.DifferenceEquations.eq_1_3_diverges ha (fun t => by rw [hx t, mul_one]) h0

/-- The sequence `∑ⱼ cⱼ ξⱼᵗ v_{ξⱼ}` solves `x(t + 1) = A x(t)` when each `v_{ξⱼ}` is an
eigenvector of `A` for `ξⱼ`. -/
theorem theorem_B_14_solves {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (v : Fin n → Fin n → ℝ) (hAv : ∀ j, A *ᵥ v j = ξ j • v j) (c : Fin n → ℝ) (t : ℕ) :
    ∑ j, (c j * ξ j ^ (t + 1)) • v j = A *ᵥ ∑ j, (c j * ξ j ^ t) • v j := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, hAv j, smul_smul, pow_succ]
  ring_nf

/-- Acemoglu, Theorem B.14, MS p. 1175: if `A` has `n` distinct real eigenvalues `ξ₁, …, ξₙ`
with eigenvectors `v_{ξ₁}, …, v_{ξₙ}`, then there are unique constants `c₁, …, cₙ` (fixed by
`x₀`) such that every solution of `x(t + 1) = A x(t)`, `x(0) = x₀`, is
`x(t) = ∑ⱼ cⱼ ξⱼᵗ v_{ξⱼ}`. (The eigenvectors are linearly independent, hence a basis of `ℝⁿ`;
existence and uniqueness of the solution itself is Theorem B.16; that the formula solves the
equation is `theorem_B_14_solves`.) -/
theorem theorem_B_14 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (hξ : Function.Injective ξ) (v : Fin n → Fin n → ℝ) (hv0 : ∀ j, v j ≠ 0)
    (hAv : ∀ j, A *ᵥ v j = ξ j • v j) (x₀ : Fin n → ℝ) :
    ∃! c : Fin n → ℝ, ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = A *ᵥ x t) → x 0 = x₀ →
      ∀ t, x t = ∑ j, (c j * ξ j ^ t) • v j := by
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) ξ hξ v fun j =>
      Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact hAv j), hv0 j⟩
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : x₀ ∈ Submodule.span ℝ (Set.range v))
  -- the formula, for any `c'`, matches every solution once it matches at `t = 0`
  have hform : ∀ c' : Fin n → ℝ, ∑ j, c' j • v j = x₀ → ∀ x : ℕ → Fin n → ℝ,
      (∀ t, x (t + 1) = A *ᵥ x t) → x 0 = x₀ → ∀ t, x t = ∑ j, (c' j * ξ j ^ t) • v j := by
    intro c' hc' x hx h0 t
    induction t with
    | zero => simp [h0, hc']
    | succ k ih => rw [hx k, ih, theorem_B_14_solves A ξ v hAv c' k]
  refine ⟨c, hform c hc, fun c' hc' => ?_⟩
  have h0 := hc' (fun t => (A ^ t) *ᵥ x₀) (fun t => by rw [pow_succ', Matrix.mulVec_mulVec])
    (by simp) 0
  simp only [pow_zero, Matrix.one_mulVec, mul_one] at h0
  have hsum : ∑ j, (c' j - c j) • v j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← h0, hc, sub_self]
  have := Fintype.linearIndependent_iff.1 hli _ hsum
  funext j
  linarith [this j]

/-- The state-transition matrix of `x(t + 1) = A(t) x(t)`: `Φ(t, s) = A(t − 1) ⋯ A(s)` for
`s ≤ t` (the identity when `s = t`, and also, by convention, when `s > t`). -/
def diffEqB_stateTransition {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | t + 1, s => if s ≤ t then A t * diffEqB_stateTransition A t s else 1

/-- `Φ(t, t) = I`. -/
theorem diffEqB_stateTransition_self {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    diffEqB_stateTransition A t t = 1 := by
  cases t with
  | zero => rfl
  | succ k => simp [diffEqB_stateTransition]

/-- `Φ(t + 1, s) = A(t) Φ(t, s)` for `s ≤ t`. -/
theorem diffEqB_stateTransition_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) {s t : ℕ}
    (h : s ≤ t) : diffEqB_stateTransition A (t + 1) s = A t * diffEqB_stateTransition A t s := by
  simp [diffEqB_stateTransition, h]

/-- Acemoglu, Theorem B.15, MS p. 1176 (printed title "… Differential Equations"; it is about
difference equations), with the state-transition matrix as the product
`Φ(t, s) = A(t − 1) ⋯ A(s)`: the solution of `x(t + 1) = A(t) x(t) + B(t)`, `x(0) = x₀`, is
`x(t) = Φ(t, 0) x₀ + ∑_{s<t} Φ(t, s + 1) B(s)`. No invertibility is needed in this form. -/
theorem theorem_B_15 {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t) (t : ℕ) :
    x t = diffEqB_stateTransition A t 0 *ᵥ x 0 +
      ∑ s ∈ range t, diffEqB_stateTransition A t (s + 1) *ᵥ B s := by
  induction t with
  | zero => simp [diffEqB_stateTransition]
  | succ k ih =>
    rw [hx k, ih, Finset.sum_range_succ, diffEqB_stateTransition_self, Matrix.one_mulVec,
      diffEqB_stateTransition_succ A (Nat.zero_le k), Matrix.mulVec_add, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec]
    have hsum : ∑ s ∈ range k, A k *ᵥ (diffEqB_stateTransition A k (s + 1) *ᵥ B s) =
        ∑ s ∈ range k, diffEqB_stateTransition A (k + 1) (s + 1) *ᵥ B s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [diffEqB_stateTransition_succ A (Finset.mem_range.1 hs), Matrix.mulVec_mulVec]
    rw [hsum]
    abel

/-- Acemoglu, Exercise B.9, MS p. 1178: prove Theorem B.15 (by induction; `theorem_B_15`). -/
theorem exercise_B_9 {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t) (t : ℕ) :
    x t = diffEqB_stateTransition A t 0 *ᵥ x 0 +
      ∑ s ∈ range t, diffEqB_stateTransition A t (s + 1) *ᵥ B s :=
  theorem_B_15 A B x hx t

/-- A matrix solution `X(t + 1) = A(t) X(t)` satisfies `X(t) = Φ(t, s) X(s)` for `s ≤ t`. -/
theorem diffEqB_stateTransition_fundamental {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ t, X (t + 1) = A t * X t) {s t : ℕ}
    (hst : s ≤ t) : X t = diffEqB_stateTransition A t s * X s := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.1 hst
    simp [diffEqB_stateTransition]
  | succ k ih =>
    rcases Nat.lt_or_ge k s with h | h
    · obtain rfl : s = k + 1 := by omega
      rw [diffEqB_stateTransition_self, Matrix.one_mul]
    · rw [hX k, ih h, diffEqB_stateTransition_succ A h, Matrix.mul_assoc]

/-- Acemoglu, (B.18) for difference equations, MS p. 1176, corrected: if every `A(t)` is
invertible and `X(0)` is invertible (so `X` is a fundamental matrix), then
`Φ(t, s) = X(t) X(s)⁻¹` for `s ≤ t`. -/
theorem theorem_B_15_fundamental_inverse {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, IsUnit (A t).det) (X : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ t, X (t + 1) = A t * X t) (hX0 : IsUnit (X 0).det) {s t : ℕ} (hst : s ≤ t) :
    diffEqB_stateTransition A t s = X t * (X s)⁻¹ := by
  have hXs : ∀ k, IsUnit (X k).det := by
    intro k
    induction k with
    | zero => exact hX0
    | succ k ih => rw [hX k, Matrix.det_mul]; exact (hA k).mul ih
  rw [diffEqB_stateTransition_fundamental A X hX hst, Matrix.mul_nonsing_inv_cancel_right _ _
    (hXs s)]

/-- Acemoglu, (B.18) and Theorem B.15 in the form `Φ(t, s) = X(t) X(s)⁻¹`, MS p. 1176, as
printed (no invertibility) are false: for `n = 1`, `A ≡ 0`, `B ≡ 1`, `X(0) = I`, the
fundamental matrix `X(1) = 0` is singular, `X(1)X(1)⁻¹ ≠ I`, and the solution formula with
`X(t)X(s + 1)⁻¹` gives `x(1) = 0` whereas `x(1) = 1`. (Lean's `⁻¹` is total, `0⁻¹ = 0`; in
the book's reading `X(1)⁻¹` does not exist.) -/
theorem theorem_B_15_printed_false :
    ¬ ∀ (n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Fin n → ℝ)
      (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : ℕ → Fin n → ℝ),
      (∀ t, X (t + 1) = A t * X t) → X 0 = 1 → (∀ t, x (t + 1) = A t *ᵥ x t + B t) →
      ∀ t, x t = (X t * (X 0)⁻¹) *ᵥ x 0 + ∑ s ∈ range t, (X t * (X (s + 1))⁻¹) *ᵥ B s := by
  intro h
  have := h 1 (fun _ => 0) (fun _ _ => 1) (fun t => if t = 0 then 1 else 0)
    (fun t => if t = 0 then 0 else fun _ => 1) (fun t => by simp) (by simp)
    (fun t => by simp) 1
  have h1 := congrFun this 0
  simp at h1

/-- The fundamental matrix in `theorem_B_15_printed_false` is singular at `t = 1`. -/
theorem theorem_B_15_printed_false_singular :
    ¬ IsUnit ((fun t : ℕ => if t = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) 1) := by
  simp

/-- Acemoglu, Theorem B.16, MS p. 1177: for any map `G : ℝⁿ → ℝⁿ` the equation
`x(t + 1) = G(x(t))`, `x(0) = x₀`, has a unique solution on `ℕ` (`x(t) = Gᵗ(x₀)`). -/
theorem theorem_B_16 {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    ∃! x : ℕ → Fin n → ℝ, x 0 = x₀ ∧ ∀ t, x (t + 1) = G (x t) := by
  refine ⟨fun t => G^[t] x₀, ⟨rfl, fun t => Function.iterate_succ_apply' G t x₀⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  funext t
  induction t with
  | zero => exact hy0
  | succ k ih => rw [hy k, ih, Function.iterate_succ_apply']

/-- The solution of the `n`th-order equation of Exercise B.10, defined by recursion: the first
`n` values are the initial values, and `x(m) = H(x(m − 1), …, x(m − n), m − n)` for `m ≥ n`. -/
def exerciseB10Solution (n : ℕ) (H : (Fin n → ℝ) → ℕ → ℝ) (init : Fin n → ℝ) : ℕ → ℝ
  | m => if h : m < n then init ⟨m, h⟩ else
      H (fun i => have := i.isLt; exerciseB10Solution n H init (m - 1 - i)) (m - n)
termination_by m => m
decreasing_by omega

/-- Acemoglu, Exercise B.10, MS p. 1178, with `H` taking `t` as an argument (as printed, `H` has
domain `ℝⁿ` but is applied to `n + 1` arguments): the `n`th-order difference equation
`x(t + n) = H(x(t + n − 1), …, x(t), t)` with given `x(0), …, x(n − 1)` has a unique solution. -/
theorem exercise_B_10 (n : ℕ) (H : (Fin n → ℝ) → ℕ → ℝ) (init : Fin n → ℝ) :
    ∃! x : ℕ → ℝ, (∀ i : Fin n, x i = init i) ∧
      ∀ t, x (t + n) = H (fun i : Fin n => x (t + n - 1 - i)) t := by
  have hinit : ∀ i : Fin n, exerciseB10Solution n H init i = init i := fun i => by
    rw [exerciseB10Solution]
    simp only [i.isLt, ↓reduceDIte]
  have hrec : ∀ t, exerciseB10Solution n H init (t + n) =
      H (fun i : Fin n => exerciseB10Solution n H init (t + n - 1 - i)) t := fun t => by
    rw [exerciseB10Solution]
    simp only [show ¬ (t + n < n) by omega, ↓reduceDIte, Nat.add_sub_cancel]
  refine ⟨exerciseB10Solution n H init, ⟨hinit, hrec⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < n
    · rw [show m = ((⟨m, hm⟩ : Fin n) : ℕ) from rfl, hy0, hinit]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + n := ⟨m - n, by omega⟩
      rw [hy t, hrec t]
      congr 1
      funext i
      exact ih _ (by have := i.isLt; omega)

/-- Exercise B.10 in the printed (autonomous) form, `H : ℝⁿ → ℝ` not depending on `t`: a
special case of `exercise_B_10`. -/
theorem exercise_B_10_autonomous (n : ℕ) (H : (Fin n → ℝ) → ℝ) (init : Fin n → ℝ) :
    ∃! x : ℕ → ℝ, (∀ i : Fin n, x i = init i) ∧
      ∀ t, x (t + n) = H (fun i : Fin n => x (t + n - 1 - i)) :=
  exercise_B_10 n (fun v _ => H v) init

end DifferenceEquationsB

end Acemoglu.DifferentialEquations
