/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Acemoglu Appendix A.10: the saddle point theorem and (A.10)

Book items (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 1153–1155, 1159), for
problem (A.5) `sup f(x)` over `x ∈ X` subject to `g(x) ≤ 0`:

* Lagrangian: `constrainedLagrangian`. Convexity of the feasible set: `constrained_feasible_convex`.
  Slater vs interior points: `slater_interior_of_continuous`, `slater_iff_interior_printed_false`.
* Theorem A.27 (false as printed for quasi-concave `f`): `theorem_A_27_part1` (concave `f`,
  convex `g`, Slater; (A.6)–(A.9)), `theorem_A_27_part2`, `theorem_A_27_printed_false`.
* (A.10): `equation_A_10_of_saddle`; sufficiency (needs concavity and complementary slackness):
  `equation_A_10_sufficient`, `equation_A_10_sufficiency_printed_false_quasiconcave`,
  `equation_A_10_sufficiency_printed_false_concave`.
* Exercise A.33: `exercise_A_33`. Exercise A.34: `exercise_A_34_unique_solution`,
  `exercise_A_34_not_slater`, `exercise_A_34_no_saddle_multiplier`,
  `exercise_A_34_no_A10_multiplier`.
-/

namespace Acemoglu.RealAnalysis

open Filter Set Topology

/-- Acemoglu, MS p. 1153: the Lagrangian `L(x, λ) = f(x) - λ · g(x)` of problem (A.5). -/
def constrainedLagrangian {E : Type*} {N : ℕ} (f : E → ℝ) (g : Fin N → E → ℝ) (x : E)
    (lam : Fin N → ℝ) : ℝ :=
  f x - ∑ j, lam j * g j x

/-- Helper: `K + c s < u` cannot hold for all `s > 0` when `c > 0`. -/
theorem saddle_false_of_forall_pos {K c u : ℝ} (hc : 0 < c) (h : ∀ s > 0, K + c * s < u) :
    False := by
  have hs : 0 < (|u - K| + 1) / c := div_pos (by positivity) hc
  have := h _ hs
  rw [mul_div_cancel₀ _ hc.ne'] at this
  linarith [le_abs_self (u - K)]

/-- Helper: if `A + s c < B` for all `s > 0` then `A ≤ B`. -/
theorem saddle_le_of_forall_pos {A c B : ℝ} (h : ∀ s > 0, A + s * c < B) : A ≤ B := by
  by_contra hAB
  push Not at hAB
  have hd : 0 < A - B := by linarith
  set s := (A - B) / (2 * (|c| + 1)) with hs
  have hspos : 0 < s := div_pos hd (by positivity)
  have h1 := h s hspos
  have h2 : -(s * |c|) ≤ s * c := by
    have := neg_abs_le c
    nlinarith
  have h3 : s * |c| < (A - B) / 2 := by
    rw [hs, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  linarith

/-- Helper: a continuous linear functional on `ℝ × ℝ^N` is `(a, b) ↦ ρ a + λ · b`. -/
theorem saddle_dual_decomp {N : ℕ} (φ : StrongDual ℝ (ℝ × (Fin N → ℝ))) (p : ℝ × (Fin N → ℝ)) :
    φ p = φ (1, 0) * p.1 + ∑ j, φ (0, Pi.single j 1) * p.2 j := by
  have hp : p = p.1 • ((1 : ℝ), (0 : Fin N → ℝ)) + ∑ j, p.2 j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_sum]
  simp_rw [map_smul, smul_eq_mul, mul_comm (p.2 _)]
  ring

/-- Acemoglu, Theorem A.27(1) (saddle point), MS p. 1153, corrected: with `f` concave
(not merely quasi-concave) on a convex `X`, each `g_j` convex and Slater's condition, a solution
`x*` of (A.5) has `λ* ≥ 0` satisfying the saddle-point inequalities (A.6) and complementary
slackness (A.7). Proof as in the text (A.8)–(A.9), separating `Y¹` (open) from `Y²` with
`geometric_hahn_banach_open`. -/
theorem theorem_A_27_part1 {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} {X : Set E}
    {f : E → ℝ} {g : Fin N → E → ℝ} (hf : ConcaveOn ℝ X f) (hg : ∀ j, ConvexOn ℝ X (g j))
    (hslater : ∃ x0 ∈ X, ∀ j, g j x0 < 0) {xs : E} (hxs : xs ∈ X) (hgxs : ∀ j, g j xs ≤ 0)
    (hsol : ∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs) :
    ∃ lam : Fin N → ℝ, (∀ j, 0 ≤ lam j) ∧
      (∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam) ∧
      (∀ mu : Fin N → ℝ, (∀ j, 0 ≤ mu j) →
        constrainedLagrangian f g xs lam ≤ constrainedLagrangian f g xs mu) ∧
      ∑ j, lam j * g j xs = 0 := by
  set Y1 : Set (ℝ × (Fin N → ℝ)) := {p | f xs < p.1 ∧ ∀ j, p.2 j < 0} with hY1
  set Y2 : Set (ℝ × (Fin N → ℝ)) := {p | ∃ x ∈ X, p.1 ≤ f x ∧ ∀ j, g j x ≤ p.2 j} with hY2
  have hY1conv : Convex ℝ Y1 := by
    rw [convex_iff_forall_pos]
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    refine ⟨?_, fun j => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hfx : f xs = a * f xs + b * f xs := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_pos ha (sub_pos.2 hp1), mul_pos hb (sub_pos.2 hq1)]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_pos ha (neg_pos.2 (hp2 j)), mul_pos hb (neg_pos.2 (hq2 j))]
  have hY1open : IsOpen Y1 := by
    have : Y1 = {p : ℝ × (Fin N → ℝ) | f xs < p.1} ∩ ⋂ j, {p | p.2 j < 0} := by
      ext p
      simp [hY1]
    rw [this]
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).comp continuous_snd) continuous_const)
  have hY2conv : Convex ℝ Y2 := by
    rintro p ⟨x, hx, hp1, hp2⟩ q ⟨y, hy, hq1, hq2⟩ a b ha hb hab
    refine ⟨a • x + b • y, hf.1 hx hy ha hb hab, ?_, fun j => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have := hf.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hg j).2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hp2 j, hq2 j]
  have hdisj : Disjoint Y1 Y2 := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, hp2⟩ ⟨x, hx, hpx, hgx⟩
    have := hsol x hx fun j => ((hgx j).trans (hp2 j).le)
    linarith
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_open hY1conv hY1open hY2conv hdisj
  set α := φ (1, 0) with hα
  set β : Fin N → ℝ := fun j => φ (0, Pi.single j 1) with hβ
  have hφ : ∀ p, φ p = α * p.1 + ∑ j, β j * p.2 j := saddle_dual_decomp φ
  have hmemY2 : ∀ x ∈ X, ((f x, fun j => g j x) : ℝ × (Fin N → ℝ)) ∈ Y2 :=
    fun x hx => ⟨x, hx, le_rfl, fun _ => le_rfl⟩
  -- the separating functional on `Y2`
  have hY2u : ∀ x ∈ X, u ≤ α * f x + ∑ j, β j * g j x := by
    intro x hx
    have := h2 _ (hmemY2 x hx)
    rwa [hφ] at this
  have hαle : α ≤ 0 := by
    by_contra hpos
    push Not at hpos
    refine saddle_false_of_forall_pos hpos (K := α * f xs - ∑ j, β j) (u := u) fun s hs => ?_
    have hmem : ((f xs + s, fun _ => -1) : ℝ × (Fin N → ℝ)) ∈ Y1 :=
      ⟨by linarith, fun _ => by norm_num⟩
    have := h1 _ hmem
    rw [hφ] at this
    simp only [mul_neg, mul_one, Finset.sum_neg_distrib] at this
    linarith
  have hβnn : ∀ j, 0 ≤ β j := by
    intro j
    by_contra hneg
    push Not at hneg
    refine saddle_false_of_forall_pos (neg_pos.2 hneg)
      (K := α * (f xs + 1) - ∑ i, β i) (u := u) fun s hs => ?_
    have hmem : ((f xs + 1, fun i => -1 - s * (Pi.single j (1 : ℝ) : Fin N → ℝ) i) :
        ℝ × (Fin N → ℝ)) ∈ Y1 := by
      refine ⟨by linarith, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp; linarith
      · simp [hij]
    have := h1 _ hmem
    rw [hφ] at this
    simp only [mul_sub, mul_neg, mul_one, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at this
    have hsum : ∑ i, β i * (s * (Pi.single j (1 : ℝ) : Fin N → ℝ) i) = s * β j := by
      simp [Pi.single_apply, mul_comm]
    rw [hsum] at this
    linarith
  -- the key inequality (A.9)
  have hkey : ∀ x ∈ X, α * f xs ≤ α * f x + ∑ j, β j * g j x := by
    intro x hx
    refine saddle_le_of_forall_pos (c := α - ∑ j, β j) fun s hs => ?_
    have hmem : ((f xs + s, fun _ => -s) : ℝ × (Fin N → ℝ)) ∈ Y1 :=
      ⟨by linarith, fun _ => by linarith⟩
    have := h1 _ hmem
    rw [hφ] at this
    have hsum : ∑ j, β j * -s = -(s * ∑ j, β j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at this
    linarith [hY2u x hx]
  have hαlt : α < 0 := by
    refine lt_of_le_of_ne hαle fun hα0 => ?_
    obtain ⟨x0, hx0, hgx0⟩ := hslater
    by_cases hβ0 : ∀ j, β j = 0
    · have hu1 := h1 ((f xs + 1, fun _ => -1) : ℝ × (Fin N → ℝ))
        ⟨by linarith, fun _ => by norm_num⟩
      have hu2 := hY2u xs hxs
      rw [hφ] at hu1
      simp [hβ0, hα0] at hu1 hu2
      linarith
    · push Not at hβ0
      obtain ⟨j0, hj0⟩ := hβ0
      have hlt : ∑ j, β j * g j x0 < ∑ _j : Fin N, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hβnn j) (hgx0 j).le)
          ⟨j0, Finset.mem_univ _, mul_neg_of_pos_of_neg (lt_of_le_of_ne (hβnn j0)
            (Ne.symm hj0)) (hgx0 j0)⟩
      have := hkey x0 hx0
      rw [hα0] at this
      simp at hlt this
      linarith
  set lam : Fin N → ℝ := fun j => β j / (-α) with hlam
  have hlamnn : ∀ j, 0 ≤ lam j := fun j => div_nonneg (hβnn j) (by linarith)
  have hlsum : ∀ x, (-α) * ∑ j, lam j * g j x = ∑ j, β j * g j x := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hαne : α ≠ 0 := hαlt.ne
    simp only [hlam]
    field_simp
  have hmaxL : ∀ x ∈ X, f x - ∑ j, lam j * g j x ≤ f xs := by
    intro x hx
    have h := hkey x hx
    have h' := hlsum x
    nlinarith
  have hcs : ∑ j, lam j * g j xs = 0 := by
    have hle : ∑ j, lam j * g j xs ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlamnn j) (hgxs j)
    have hge := hmaxL xs hxs
    linarith
  refine ⟨lam, hlamnn, fun x hx => ?_, fun mu hmu => ?_, hcs⟩
  · simp only [constrainedLagrangian, hcs, sub_zero]
    exact hmaxL x hx
  · simp only [constrainedLagrangian, hcs, sub_zero]
    have : ∑ j, mu j * g j xs ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hmu j) (hgxs j)
    linarith

/-- Acemoglu, Theorem A.27(2), MS p. 1153: a feasible saddle point `(x*, λ*)` with
`λ* ≥ 0` solves (A.5) and satisfies complementary slackness (no convexity needed). -/
theorem theorem_A_27_part2 {E : Type*} {N : ℕ} {X : Set E} {f : E → ℝ} {g : Fin N → E → ℝ}
    {xs : E} {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hgxs : ∀ j, g j xs ≤ 0)
    (hs1 : ∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam)
    (hs2 : ∀ mu : Fin N → ℝ, (∀ j, 0 ≤ mu j) →
      constrainedLagrangian f g xs lam ≤ constrainedLagrangian f g xs mu) :
    (∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs) ∧ ∑ j, lam j * g j xs = 0 := by
  have hle : ∑ j, lam j * g j xs ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam j) (hgxs j)
  have hge : 0 ≤ ∑ j, lam j * g j xs := by
    have := hs2 0 fun _ => le_rfl
    simp only [constrainedLagrangian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      sub_zero] at this
    linarith
  have hcs : ∑ j, lam j * g j xs = 0 := le_antisymm hle hge
  refine ⟨fun x hx hgx => ?_, hcs⟩
  have h1 := hs1 x hx
  have h2 : ∑ j, lam j * g j x ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam j) (hgx j)
  simp only [constrainedLagrangian, hcs, sub_zero] at h1
  linarith

/-- Acemoglu, Theorem A.27(1), MS p. 1153, as printed (quasi-concave `f`) is false:
`max x³` subject to `x - 1 ≤ 0` on `ℝ` has the solution `x* = 1` and satisfies Slater, but
`x³ - λ(x - 1)` is unbounded above for every `λ ≥ 0`. -/
theorem theorem_A_27_printed_false :
    ¬ ∀ (X : Set ℝ) (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ), Convex ℝ X → QuasiconcaveOn ℝ X f →
      (∀ j, ConvexOn ℝ X (g j)) → (∃ x0 ∈ X, ∀ j, g j x0 < 0) →
      ∀ xs ∈ X, (∀ j, g j xs ≤ 0) → (∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs) →
      ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧
        ∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam := by
  intro H
  have hmono : Monotone fun x : ℝ => x ^ 3 := (Odd.strictMono_pow (by decide)).monotone
  obtain ⟨lam, hlam, hsad⟩ := H univ (fun x => x ^ 3) (fun _ x => x - 1) convex_univ
    hmono.quasiconcaveOn (fun _ => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]; nlinarith⟩) ⟨0, mem_univ _, fun _ => by norm_num⟩ 1 (mem_univ _)
    (fun _ => by norm_num)
    (fun x _ hx => by
      have := hx 0
      have h1 : x ≤ 1 := by linarith
      nlinarith [hmono h1])
  have h := hsad (lam 0 + 2) (mem_univ _)
  have hl := hlam 0
  simp only [constrainedLagrangian, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h
  nlinarith [sq_nonneg (lam 0)]

/-- Helper: a concave function lies below its tangent plane at a point of
differentiability. -/
theorem saddle_concaveOn_le_add_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {φ : E → ℝ} {φ' : StrongDual ℝ E} {xs x : E} (hφ : ConcaveOn ℝ X φ)
    (hxs : xs ∈ X) (hx : x ∈ X) (hd : HasFDerivAt φ φ' xs) : φ x ≤ φ xs + φ' (x - xs) := by
  have hline : HasDerivAt (fun t : ℝ => xs + t • (x - xs)) (x - xs) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (x - xs)).const_add xs
    simpa only [one_smul, id] using this
  have hu : HasDerivAt (fun t : ℝ => φ (xs + t • (x - xs))) (φ' (x - xs)) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have ht := hu.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      φ x - φ xs ≤ t⁻¹ • (φ (xs + (0 + t) • (x - xs)) - φ (xs + (0 : ℝ) • (x - xs))) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
    have hpt : xs + t • (x - xs) = (1 - t) • xs + t • x := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hc := hφ.2 hxs hx (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hpt]
    simp only [smul_eq_mul] at hc
    rw [le_inv_mul_iff₀ ht0]
    nlinarith
  have := ge_of_tendsto ht hev
  linarith

/-- Helper: a convex function lies above its tangent plane at a point of
differentiability. -/
theorem saddle_convexOn_add_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {φ : E → ℝ} {φ' : StrongDual ℝ E} {xs x : E} (hφ : ConvexOn ℝ X φ)
    (hxs : xs ∈ X) (hx : x ∈ X) (hd : HasFDerivAt φ φ' xs) : φ xs + φ' (x - xs) ≤ φ x := by
  have := saddle_concaveOn_le_add_fderiv hφ.neg hxs hx hd.neg
  simp only [Pi.neg_apply, neg_apply] at this
  linarith

/-- Acemoglu, equation (A.10), MS p. 1155: if `x* ∈ Int X` and (A.6) holds then
`Df(x*) = λ* · Dg(x*)`. -/
theorem equation_A_10_of_saddle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {X : Set E} {f : E → ℝ} {g : Fin N → E → ℝ} {f' : StrongDual ℝ E}
    {g' : Fin N → StrongDual ℝ E} {xs : E} {lam : Fin N → ℝ} (hint : xs ∈ interior X)
    (hf : HasFDerivAt f f' xs) (hg : ∀ j, HasFDerivAt (g j) (g' j) xs)
    (hs1 : ∀ x ∈ X, constrainedLagrangian f g x lam ≤ constrainedLagrangian f g xs lam) :
    f' = ∑ j, lam j • g' j := by
  have hmax : IsLocalMax (fun x => constrainedLagrangian f g x lam) xs := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with x hx using hs1 x hx
  have hL : HasFDerivAt (fun x => constrainedLagrangian f g x lam)
      (f' - ∑ j, lam j • g' j) xs :=
    hf.sub (HasFDerivAt.fun_sum fun j _ => (hg j).const_mul (lam j))
  exact sub_eq_zero.1 (hmax.hasFDerivAt_eq_zero hL)

/-- Acemoglu, MS p. 1155 (sufficiency of (A.10)), corrected: for concave `f`, convex `g_j`,
`λ ≥ 0`, (A.10) and complementary slackness `λ · g(x*) = 0` (the text omits it), `x*`
solves (A.5). -/
theorem equation_A_10_sufficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {X : Set E} {f : E → ℝ} {g : Fin N → E → ℝ} {f' : StrongDual ℝ E}
    {g' : Fin N → StrongDual ℝ E} {xs : E} {lam : Fin N → ℝ} (hf : ConcaveOn ℝ X f)
    (hg : ∀ j, ConvexOn ℝ X (g j)) (hxs : xs ∈ X) (hdf : HasFDerivAt f f' xs)
    (hdg : ∀ j, HasFDerivAt (g j) (g' j) xs) (hlam : ∀ j, 0 ≤ lam j)
    (hA10 : f' = ∑ j, lam j • g' j) (hcs : ∑ j, lam j * g j xs = 0) :
    ∀ x ∈ X, (∀ j, g j x ≤ 0) → f x ≤ f xs := by
  intro x hx hgx
  have h1 := saddle_concaveOn_le_add_fderiv hf hxs hx hdf
  have h2 : f' (x - xs) ≤ ∑ j, lam j * g j x - ∑ j, lam j * g j xs := by
    rw [hA10, ← Finset.sum_sub_distrib]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have := saddle_convexOn_add_fderiv_le (hg j) hxs hx (hdg j)
    nlinarith [hlam j]
  have h3 : ∑ j, lam j * g j x ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam j) (hgx j)
  linarith

/-- Acemoglu, MS p. 1155: "(A.10) with `g(x*) ≤ 0` is sufficient" is false for
quasi-concave `f`: `max x³` s.t. `x - 1 ≤ 0` at `x = 0` with `λ = 0`. -/
theorem equation_A_10_sufficiency_printed_false_quasiconcave :
    ¬ ∀ (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (f' : StrongDual ℝ ℝ) (g' : Fin 1 → StrongDual ℝ ℝ)
      (xs : ℝ) (lam : Fin 1 → ℝ), QuasiconcaveOn ℝ univ f → (∀ j, ConvexOn ℝ univ (g j)) →
      HasFDerivAt f f' xs → (∀ j, HasFDerivAt (g j) (g' j) xs) → (∀ j, 0 ≤ lam j) →
      f' = ∑ j, lam j • g' j → (∀ j, g j xs ≤ 0) → ∀ x, (∀ j, g j x ≤ 0) → f x ≤ f xs := by
  intro H
  have hmono : Monotone fun x : ℝ => x ^ 3 := (Odd.strictMono_pow (by decide)).monotone
  have hdf : HasFDerivAt (fun x : ℝ => x ^ 3) (0 : StrongDual ℝ ℝ) 0 := by
    have := (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt
    simpa using this
  have hdg : HasFDerivAt (fun x : ℝ => x - 1) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).sub_const 1
  have := H (fun x => x ^ 3) (fun _ x => x - 1) 0 (fun _ => ContinuousLinearMap.id ℝ ℝ) 0 0
    hmono.quasiconcaveOn (fun _ => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]; nlinarith⟩) hdf (fun _ => hdg) (fun _ => le_rfl) (by simp)
    (fun _ => by norm_num) 1 (fun _ => by norm_num)
  norm_num at this

/-- Acemoglu, MS p. 1155: "(A.10) with `g(x*) ≤ 0` is sufficient" is false even for
concave `f` without complementary slackness: `max -(x-2)²` s.t. `x - 1 ≤ 0` at `x = 0`, `λ = 4`. -/
theorem equation_A_10_sufficiency_printed_false_concave :
    ¬ ∀ (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (f' : StrongDual ℝ ℝ) (g' : Fin 1 → StrongDual ℝ ℝ)
      (xs : ℝ) (lam : Fin 1 → ℝ), ConcaveOn ℝ univ f → (∀ j, ConvexOn ℝ univ (g j)) →
      HasFDerivAt f f' xs → (∀ j, HasFDerivAt (g j) (g' j) xs) → (∀ j, 0 ≤ lam j) →
      f' = ∑ j, lam j • g' j → (∀ j, g j xs ≤ 0) → ∀ x, (∀ j, g j x ≤ 0) → f x ≤ f xs := by
  intro H
  have hconc : ConcaveOn ℝ univ fun x : ℝ => -(x - 2) ^ 2 :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      simp only [smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
  have hdf : HasFDerivAt (fun x : ℝ => -(x - 2) ^ 2) ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
    have h2 : HasDerivAt (fun x : ℝ => -(x - 2) ^ 2) 4 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).sub_const 2).pow 2).neg using 1
      · ext x
        simp
      · norm_num
    convert h2.hasFDerivAt using 1
    ext
    simp
  have hdg : HasFDerivAt (fun x : ℝ => x - 1) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).sub_const 1
  have := H (fun x => -(x - 2) ^ 2) (fun _ x => x - 1) ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) 0 (fun _ => 4) hconc
    (fun _ => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]; nlinarith⟩) hdf (fun _ => hdg) (fun _ => by norm_num) (by simp)
    (fun _ => by norm_num) 1 (fun _ => by norm_num)
  norm_num at this

/-- Acemoglu, MS p. 1153: if each `g_j` is convex the feasible set
`G = {x ∈ X : g(x) ≤ 0}` is convex. -/
theorem constrained_feasible_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    {X : Set E} {g : Fin N → E → ℝ} (hX : Convex ℝ X) (hg : ∀ j, ConvexOn ℝ X (g j)) :
    Convex ℝ {x | x ∈ X ∧ ∀ j, g j x ≤ 0} := by
  rintro x ⟨hx, hgx⟩ y ⟨hy, hgy⟩ a b ha hb hab
  refine ⟨hX hx hy ha hb hab, fun j => ?_⟩
  have := (hg j).2 hx hy ha hb hab
  simp only [smul_eq_mul] at this
  nlinarith [hgx j, hgy j]

/-- Acemoglu, Exercise A.33, MS p. 1159: `g(x) = x³` is not convex but `{x : g x ≤ 0}` is
convex. -/
theorem exercise_A_33 :
    ¬ ConvexOn ℝ univ (fun x : ℝ => x ^ 3) ∧ Convex ℝ {x : ℝ | x ^ 3 ≤ 0} := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at this
  · have : {x : ℝ | x ^ 3 ≤ 0} = Iic 0 := by
      ext x
      change x ^ 3 ≤ 0 ↔ x ≤ 0
      constructor
      · intro hx
        by_contra hpos
        push Not at hpos
        have : 0 < x ^ 3 := by positivity
        linarith
      · intro hx
        have : 0 ≤ (-x) ^ 3 := by have : 0 ≤ -x := by linarith
                                  positivity
        nlinarith
    rw [this]
    exact convex_Iic 0

/-- Acemoglu, MS p. 1153: for continuous `g`, Slater's condition gives `G` an interior
point. -/
theorem slater_interior_of_continuous {E : Type*} [TopologicalSpace E] {N : ℕ}
    {g : Fin N → E → ℝ} (hg : ∀ j, Continuous (g j)) (hslater : ∃ x0, ∀ j, g j x0 < 0) :
    (interior {x | ∀ j, g j x ≤ 0}).Nonempty := by
  obtain ⟨x0, hx0⟩ := hslater
  have hopen : IsOpen {x | ∀ j, g j x < 0} := by
    have : {x | ∀ j, g j x < 0} = ⋂ j, {x | g j x < 0} := by
      ext
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hg j) continuous_const
  have hsub : {x | ∀ j, g j x < 0} ⊆ {x | ∀ j, g j x ≤ 0} := fun x hx j => (hx j).le
  exact ⟨x0, interior_mono hsub (by rw [hopen.interior_eq]; exact hx0)⟩

/-- Acemoglu, MS p. 1153: Slater's condition is not equivalent to `G` having an
interior point (`g ≡ 0`: `G = ℝ`, but no `x` has `g x < 0`). -/
theorem slater_iff_interior_printed_false :
    ¬ ∀ g : Fin 1 → ℝ → ℝ, (∀ j, ConvexOn ℝ univ (g j)) →
      ((∃ x0, ∀ j, g j x0 < 0) ↔ (interior {x | ∀ j, g j x ≤ 0}).Nonempty) := by
  intro H
  have h := (H (fun _ _ => 0) fun _ => convexOn_const 0 convex_univ).2 (by simp)
  obtain ⟨x0, hx0⟩ := h
  exact lt_irrefl _ (hx0 0)

/-- Acemoglu, Exercise A.34, MS p. 1159: `x² ≤ 0` only at `x = 0`, so `x* = 0` is the
unique solution of `max x` s.t. `x² ≤ 0`. -/
theorem exercise_A_34_unique_solution (x : ℝ) : x ^ 2 ≤ 0 ↔ x = 0 := by
  constructor
  · intro hx
    nlinarith [sq_nonneg x]
  · rintro rfl
    norm_num

/-- Acemoglu, Exercise A.34, MS p. 1159: Slater's condition fails. -/
theorem exercise_A_34_not_slater : ¬ ∃ x : ℝ, x ^ 2 < 0 := by
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

/-- Acemoglu, Exercise A.34, MS p. 1159: no `λ ≥ 0` satisfies the saddle-point
inequality (A.6) at `x* = 0`. -/
theorem exercise_A_34_no_saddle_multiplier :
    ¬ ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ ∀ x : ℝ,
      constrainedLagrangian (fun x => x) (fun _ x => x ^ 2) x lam ≤
        constrainedLagrangian (fun x => x) (fun _ x => x ^ 2) 0 lam := by
  rintro ⟨lam, hlam, h⟩
  have hl := hlam 0
  have hx := h (1 / (lam 0 + 1))
  simp only [constrainedLagrangian, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hx
  have hpos : 0 < lam 0 + 1 := by linarith
  field_simp at hx
  nlinarith

/-- Acemoglu, Exercise A.34, MS p. 1159: no `λ` satisfies (A.10), `1 = λ · 2x*`, at
`x* = 0`. -/
theorem exercise_A_34_no_A10_multiplier : ¬ ∃ lam : ℝ, (1 : ℝ) = lam * (2 * 0) := by
  rintro ⟨lam, h⟩
  norm_num at h

end Acemoglu.RealAnalysis
