/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Existence, uniqueness and continuity of solutions (Acemoglu, §§B.6–B.7)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, MS pp. 1173–1175. The equation is
`ẋ(t) = g(x(t), t)` (book argument order), solutions are `IsIVPSolutionOn g X x₀ t₀ I x`
(derivatives within `I`, values in `X`).

* Definitions B.1, B.2 (Lipschitz condition on a strip): `definition_B_1`, `definition_B_2`,
  with instances `definition_B_1_affine`, `definition_B_2_affine`.
* Theorem B.8 / B.10 (Picard, local): `theorem_B_8`, `theorem_B_10`, with `x₀` interior to `X`;
  for `x₀` on the boundary of `X` the printed statement fails: `theorem_B_8_printed_false`.
* Theorem B.9 / B.11 (compact `D`) corrected to `X = ℝ` / `X = ℝⁿ`: `theorem_B_9`,
  `theorem_B_11`; for a proper subset `X` the solution can leave `X`:
  `theorem_B_9_printed_false`, `theorem_B_11_printed_false`.
* Theorem B.12 (Peano): stated as `theorem_B_12_conclusion`; the general theorem is not proved
  (programme decision 6). Instances: locally Lipschitz `g` (`theorem_B_12_of_locally_lipschitz`)
  and `ẋ = 2√|x|` (`theorem_B_12_sqrt`, not Lipschitz: `existUniq_sqrt_not_lipschitz`). For a
  non-open `X` the conclusion fails: `theorem_B_12_printed_false`.
* Theorem B.13 (continuous dependence) corrected to Lipschitz `g`: `theorem_B_13`,
  `theorem_B_13_system`; as printed (continuity only) it is false for `ẋ = 2√|x|`:
  `theorem_B_13_printed_false`.

Machinery (generic normed space `E`): uniqueness via Grönwall (`existUniq_eqOn`, from Mathlib's
`ODE_solution_unique_of_mem_Icc_left/right`), local existence from Mathlib's
`IsPicardLindelof` (`existUniq_exists_local`), global existence on a compact interval by
truncating the field with a 1-Lipschitz ball retraction and a two-sided Grönwall a-priori bound
(`existUniq_exists_global`, `existUniq_norm_sub_le`), and continuous dependence
(`existUniq_continuous_dependence`).
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section ExistenceUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of the initial value problem `ẋ(t) = g(x(t), t)`, `x(t₀) = x₀`, on the time set
`I`, staying in the state set `X` (Acemoglu's (B.24)/(B.25), with the book's argument order
`g(x, t)`). Derivatives are taken within `I`, so endpoints of a compact `I` are one-sided. -/
def IsIVPSolutionOn (g : E → ℝ → E) (X : Set E) (x₀ : E) (t₀ : ℝ) (I : Set ℝ) (x : ℝ → E) :
    Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (g (x t) t) I t ∧ x t ∈ X

/-- Uniqueness on a compact interval: two solutions of `ẋ = g(x, t)` that stay in a set `X` on
which `g(·, t)` is `K`-Lipschitz, and agree at `t₀ ∈ [a, b]`, agree on `[a, b]` (Grönwall). -/
theorem existUniq_eqOn {g : E → ℝ → E} {X : Set E} {K : ℝ≥0} {a b t₀ : ℝ} {x₀ : E}
    (ht₀ : t₀ ∈ Icc a b) (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => g x t) X)
    {x y : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ (Icc a b) x)
    (hy : IsIVPSolutionOn g X x₀ t₀ (Icc a b) y) : EqOn x y (Icc a b) := by
  have hcx : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  have hcy : ContinuousOn y (Icc a b) := fun t ht => (hy.2 t ht).1.continuousWithinAt
  have heq : x t₀ = y t₀ := hx.1.trans hy.1.symm
  intro t ht
  rcases le_total t₀ t with h | h
  · have hsub : ∀ s ∈ Ico t₀ b, s ∈ Icc a b := fun s hs => ⟨ht₀.1.trans hs.1, hs.2.le⟩
    have hnhds : ∀ s ∈ Ico t₀ b, Icc a b ∈ 𝓝[≥] s := fun s hs =>
      mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left (ht₀.1.trans hs.1))
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => g x t) (s := fun _ => X)
      (fun s hs => hlip s (hsub s hs)) (hcx.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs => (hx.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hx.2 s (hsub s hs)).2) (hcy.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs => (hy.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hy.2 s (hsub s hs)).2) heq ⟨h, ht.2⟩
  · have hsub : ∀ s ∈ Ioc a t₀, s ∈ Icc a b := fun s hs => ⟨hs.1.le, hs.2.trans ht₀.2⟩
    have hnhds : ∀ s ∈ Ioc a t₀, Icc a b ∈ 𝓝[≤] s := fun s hs =>
      mem_of_superset (Icc_mem_nhdsLE hs.1) (Icc_subset_Icc_right (hs.2.trans ht₀.2))
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t x => g x t) (s := fun _ => X)
      (fun s hs => hlip s (hsub s hs)) (hcx.mono (Icc_subset_Icc_right ht₀.2))
      (fun s hs => (hx.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hx.2 s (hsub s hs)).2) (hcy.mono (Icc_subset_Icc_right ht₀.2))
      (fun s hs => (hy.2 s (hsub s hs)).1.mono_of_mem_nhdsWithin (hnhds s hs))
      (fun s hs => (hy.2 s (hsub s hs)).2) heq ⟨ht.1, h⟩

/-- Time reversal: if `x` has derivative `v t` within `[a, b]` at every `t ∈ [a, b]`, then
`s ↦ x(-s)` has derivative `-v(-s)` within `[-b, -a]`. -/
theorem existUniq_hasDerivWithinAt_neg {x v : ℝ → E} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t) :
    ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun s => x (-s)) (-v (-s)) (Icc (-b) (-a)) s := by
  intro s hs
  have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmaps : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have := (h (-s) hs').scomp s (hasDerivWithinAt_neg (s := Icc (-b) (-a)) (x := s)) hmaps
  simpa [Function.comp_def] using this

/-- Forward a-priori bound (Grönwall): if `‖ẋ‖ ≤ K‖x − x₀‖ + M` on `[c, b]` and `x(c) = x₀`,
then `‖x(t) − x₀‖ ≤ gronwallBound 0 K M (t − c)`. -/
theorem existUniq_norm_sub_le_right {α v : ℝ → E} {x₀ : E} {c b K M : ℝ}
    (hd : ∀ t ∈ Icc c b, HasDerivWithinAt α (v t) (Icc c b) t) (h0 : α c = x₀)
    (hbd : ∀ t ∈ Icc c b, ‖v t‖ ≤ K * ‖α t - x₀‖ + M) :
    ∀ t ∈ Icc c b, ‖α t - x₀‖ ≤ gronwallBound 0 K M (t - c) := by
  have hc : ContinuousOn (fun t => α t - x₀) (Icc c b) := fun t ht =>
    ((hd t ht).sub_const x₀).continuousWithinAt
  exact norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun t ht => ((hd t (Ico_subset_Icc_self ht)).sub_const x₀).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp [h0]) (fun t ht => hbd t (Ico_subset_Icc_self ht))

/-- Two-sided a-priori bound: if `‖ẋ‖ ≤ K‖x − x₀‖ + M` on `[a, b]` and `x(t₀) = x₀` with
`t₀ ∈ [a, b]`, then `‖x(t) − x₀‖ ≤ gronwallBound 0 K M (b − a)` on `[a, b]`. -/
theorem existUniq_norm_sub_le {α v : ℝ → E} {x₀ : E} {a b t₀ K M : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (ht₀ : t₀ ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt α (v t) (Icc a b) t) (h0 : α t₀ = x₀)
    (hbd : ∀ t ∈ Icc a b, ‖v t‖ ≤ K * ‖α t - x₀‖ + M) :
    ∀ t ∈ Icc a b, ‖α t - x₀‖ ≤ gronwallBound 0 K M (b - a) := by
  have hmono := gronwallBound_mono le_rfl hM hK
  intro t ht
  rcases le_total t₀ t with h | h
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have := existUniq_norm_sub_le_right (c := t₀) (b := b)
      (fun s hs => (hd s (hsub hs)).mono hsub) h0 (fun s hs => hbd s (hsub hs)) t ⟨h, ht.2⟩
    exact this.trans (hmono (by linarith [ht₀.1, ht.2]))
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    have hrev := existUniq_hasDerivWithinAt_neg (x := α) (v := v) (a := a) (b := t₀)
      (fun s hs => (hd s (hsub hs)).mono hsub)
    have := existUniq_norm_sub_le_right (α := fun s => α (-s)) (v := fun s => -v (-s))
      (c := -t₀) (b := -a) hrev (by simpa using h0)
      (fun s hs => by
        rw [norm_neg]
        exact hbd (-s) (hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (-t) ⟨by linarith, by linarith [ht.1]⟩
    simp only [neg_neg] at this
    exact this.trans (hmono (by linarith [ht₀.2, ht.1]))

/-- Global existence on a compact interval for a field that is globally `K`-Lipschitz in `x`
(on all of `E`) and continuous in `t`, provided `E` has `1`-Lipschitz retractions onto closed
balls about `x₀` (true for `ℝ` and for `ℝⁿ` with the sup norm). Proof: Picard–Lindelöf for the
field truncated by the retraction (bounded, so one step covers `[a, b]`), and a Grönwall
a-priori bound showing the solution never reaches the truncation radius. -/
theorem existUniq_exists_global [CompleteSpace E] (g : E → ℝ → E) {a b t₀ : ℝ} (x₀ : E)
    (ht₀ : t₀ ∈ Icc a b) {K : ℝ≥0} (hcont : ∀ x, ContinuousOn (g x) (Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (fun x => g x t))
    (hret : ∀ R : ℝ, 0 ≤ R → ∃ ρ : E → E, LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x) :
    ∃ x : ℝ → E, IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont x₀)
  set M : ℝ := max C 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hba : 0 ≤ b - a := by linarith [ht₀.1, ht₀.2]
  have hmono := gronwallBound_mono le_rfl hM K.2
  set R : ℝ := gronwallBound 0 K M (b - a) with hRdef
  have hR : 0 ≤ R := by
    have := hmono hba
    rwa [gronwallBound_x0] at this
  obtain ⟨ρ, hρL, hρin, hρfix⟩ := hret R hR
  have hρx₀ : ρ x₀ = x₀ := hρfix x₀ (mem_closedBall_self hR)
  set L : ℝ := M + K * R with hLdef
  have hL : 0 ≤ L := by positivity
  set A : ℝ := L * (b - a) with hAdef
  have hA : 0 ≤ A := by positivity
  have hnorm : ∀ t ∈ Icc a b, ∀ x, ‖g (ρ x) t‖ ≤ M + K * dist (ρ x) x₀ := by
    intro t ht x
    have h1 := (hlip t ht).dist_le_mul (ρ x) x₀
    have h2 := norm_sub_norm_le (g (ρ x) t) (g x₀ t)
    have h3 : ‖g x₀ t‖ ≤ M := (hC t ht).trans (le_max_left _ _)
    rw [dist_eq_norm] at h1
    linarith
  have hf : IsPicardLindelof (fun t x => g (ρ x) t) (⟨t₀, ht₀⟩ : Icc a b) x₀
      A.toNNReal 0 L.toNNReal K := by
    refine ⟨fun t ht => ?_, fun x _ => hcont (ρ x), fun t ht x _ => ?_, ?_⟩
    · have := ((hlip t ht).comp hρL).lipschitzOnWith (s := closedBall x₀ A)
      rw [mul_one] at this
      rw [Real.coe_toNNReal _ hA]
      exact this
    · have := hnorm t ht x
      have h4 : dist (ρ x) x₀ ≤ R := hρin x
      have : (K : ℝ) * dist (ρ x) x₀ ≤ K * R := mul_le_mul_of_nonneg_left h4 K.2
      rw [Real.coe_toNNReal _ hL]
      linarith
    · change (L.toNNReal : ℝ) * max (b - t₀) (t₀ - a) ≤ (A.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hL, Real.coe_toNNReal _ hA, NNReal.coe_zero]
      have : max (b - t₀) (t₀ - a) ≤ b - a := max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left this hL
  obtain ⟨α, hα0, hαd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hbound := existUniq_norm_sub_le (K := K) (M := M) K.2 hM ht₀ hαd hα0 (fun t ht => by
    have := hnorm t ht (α t)
    have h5 : dist (ρ (α t)) x₀ ≤ dist (α t) x₀ := by
      have := hρL.dist_le_mul (α t) x₀
      rw [hρx₀] at this
      simpa using this
    simp only [dist_eq_norm] at h5
    have : (K : ℝ) * dist (ρ (α t)) x₀ ≤ K * ‖α t - x₀‖ := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left h5 K.2
    linarith)
  have hfixα : ∀ t ∈ Icc a b, ρ (α t) = α t := fun t ht =>
    hρfix _ (by rw [mem_closedBall, dist_eq_norm]; exact hbound t ht)
  refine ⟨α, hα0, fun t ht => ⟨?_, mem_univ _⟩⟩
  have := hαd t ht
  rwa [hfixα t ht] at this

/-- Local existence (Picard–Lindelöf) near `t₀ ∈ [a, b]` for a field continuous on
`X × [a, b]` and `K`-Lipschitz in `x` on `X`, when `X` contains a closed ball about `x₀` (and
`E` is finite dimensional, so the ball is compact). The time interval is
`[max a (t₀ − δ), min b (t₀ + δ)]` and the solution stays in that ball. -/
theorem existUniq_exists_local [CompleteSpace E] [ProperSpace E] (g : E → ℝ → E) {X : Set E}
    {a b t₀ ρ : ℝ} {x₀ : E} {K : ℝ≥0} (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ)
    (hball : closedBall x₀ ρ ⊆ X)
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => g x t) X) :
    ∃ δ > 0, ∃ x : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x := by
  have hcpt : IsCompact (closedBall x₀ ρ ×ˢ Icc a b) :=
    (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hcont.mono (prod_mono hball subset_rfl))
  set L : ℝ := max C 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  set δ : ℝ := ρ / (L + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hLδ : L * δ ≤ ρ := by
    rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set lo := max a (t₀ - δ)
  set hi := min b (t₀ + δ)
  have ht₀' : t₀ ∈ Icc lo hi := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hf : IsPicardLindelof (fun t x => g x t) (⟨t₀, ht₀'⟩ : Icc lo hi) x₀
      ρ.toNNReal 0 L.toNNReal K := by
    rw [← Real.coe_toNNReal _ hρ.le] at hball
    refine ⟨fun t ht => (hlip t (hsub ht)).mono hball, fun x hx => ?_, fun t ht x hx => ?_, ?_⟩
    · have hmaps : MapsTo (fun t => (x, t)) (Icc lo hi) (X ×ˢ Icc a b) := fun t ht =>
        ⟨hball hx, hsub ht⟩
      exact hcont.comp (continuousOn_const.prodMk continuousOn_id) hmaps
    · rw [Real.coe_toNNReal _ hL]
      rw [Real.coe_toNNReal _ hρ.le] at hx
      exact (hC (x, t) ⟨hx, hsub ht⟩).trans (le_max_left _ _)
    · change (L.toNNReal : ℝ) * max (hi - t₀) (t₀ - lo) ≤ (ρ.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hL, Real.coe_toNNReal _ hρ.le, NNReal.coe_zero]
      have : max (hi - t₀) (t₀ - lo) ≤ δ :=
        max_le (by linarith [min_le_right b (t₀ + δ)]) (by linarith [le_max_right a (t₀ - δ)])
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left this hL).trans hLδ
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf
    (mem_closedBall_self le_rfl : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ))
  refine ⟨α.compProj, ?_, fun t ht => ⟨?_, hball (by
    have := α.compProj_mem_closedBall hf.mul_max_le (t := t)
    rwa [Real.coe_toNNReal _ hρ.le] at this)⟩⟩
  · change α.compProj ((⟨t₀, ht₀'⟩ : Icc lo hi) : ℝ) = x₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc ht₀' hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Enlarging the state set keeps a solution a solution. -/
theorem existUniq_isIVPSolutionOn_mono {g : E → ℝ → E} {X Y : Set E} {x₀ : E} {t₀ : ℝ}
    {I : Set ℝ} {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ I x) (hXY : X ⊆ Y) :
    IsIVPSolutionOn g Y x₀ t₀ I x :=
  ⟨hx.1, fun t ht => ⟨(hx.2 t ht).1, hXY (hx.2 t ht).2⟩⟩

omit [NormedSpace ℝ E] in
/-- A Lipschitz bound in the book's form (some real `L`, possibly not given as nonnegative)
yields `LipschitzOnWith` with constant `max L 0`. -/
theorem existUniq_lipschitzOnWith_of_bound {g : E → ℝ → E} {X : Set E} {D : Set ℝ}
    (h : ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, ‖g x t - g x' t‖ ≤ L * ‖x - x'‖) :
    ∃ K : ℝ≥0, ∀ t ∈ D, LipschitzOnWith K (fun x => g x t) X := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.toNNReal, fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
  exact (hL x hx x' hx' t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

omit [NormedSpace ℝ E] in
/-- Joint continuity on `X × D` gives continuity in `t` for each fixed `x ∈ X`. -/
theorem existUniq_continuousOn_slice {g : E → ℝ → E} {X : Set E} {D : Set ℝ}
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ D)) {x : E} (hx : x ∈ X) :
    ContinuousOn (g x) D :=
  hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hx, ht⟩

/-- Local existence and uniqueness in the book's form (generic finite-dimensional state
space): `x₀` interior to `X`, `0` interior to `D`, `g` jointly continuous and Lipschitz in `x`
on `X × D`. There is `δ > 0` with `[-δ, δ] ⊆ D` and a solution on `[-δ, δ]` staying in `X`,
unique among solutions staying in `X`. -/
theorem existUniq_local_book [CompleteSpace E] [ProperSpace E] (g : E → ℝ → E) {X : Set E}
    {D : Set ℝ} {x₀ : E} (hX : X ∈ 𝓝 x₀) (hD : D ∈ 𝓝 (0 : ℝ))
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ D))
    (hlip : ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, ‖g x t - g x' t‖ ≤ L * ‖x - x'‖) :
    ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → E, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) y → EqOn x y (Icc (-δ) δ) := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound hlip
  obtain ⟨ρ, hρ, hρX⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hX
  obtain ⟨ε, hε, hεD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hD
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hεD
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  obtain ⟨δ', hδ', x, hx⟩ := existUniq_exists_local g h0 hρ hρX
    (hcont.mono (prod_mono subset_rfl hεD)) (fun t ht => hK t (hεD ht))
  have hI : Icc (max (-ε) (0 - δ')) (min ε (0 + δ')) = Icc (-min ε δ') (min ε δ') := by
    rw [zero_sub, zero_add, max_neg_neg]
  rw [hI] at hx
  set δ := min ε δ'
  have hδ : 0 < δ := lt_min hε hδ'
  have hsub : Icc (-δ) δ ⊆ D := (Icc_subset_Icc (neg_le_neg (min_le_left _ _))
    (min_le_left _ _)).trans hεD
  refine ⟨δ, hδ, hsub, x, hx, fun y hy => existUniq_eqOn ⟨by linarith, hδ.le⟩
    (fun t ht => hK t (hsub ht)) hx hy⟩

/-- Global existence and uniqueness in the book's form (generic state space with ball
retractions): `X` is the whole space, `D = [a, b]` compact with `0 ∈ D`, `g` jointly
continuous and Lipschitz in `x` on `E × D`. -/
theorem existUniq_global_book [CompleteSpace E] (g : E → ℝ → E) {a b : ℝ} (x₀ : E)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hlip : ∃ L : ℝ, ∀ x ∈ (univ : Set E), ∀ x' ∈ (univ : Set E), ∀ t ∈ Icc a b,
      ‖g x t - g x' t‖ ≤ L * ‖x - x'‖)
    (hret : ∀ R : ℝ, 0 ≤ R → ∃ ρ : E → E, LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x) :
    ∃ x : ℝ → E, IsIVPSolutionOn g univ x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g univ x₀ 0 (Icc a b) y → EqOn x y (Icc a b) := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound hlip
  obtain ⟨x, hx⟩ := existUniq_exists_global g x₀ h0 (K := K)
    (fun y => existUniq_continuousOn_slice hcont (mem_univ y))
    (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hret
  exact ⟨x, hx, fun y hy => existUniq_eqOn h0 hK hx hy⟩

/-- The clamp onto `[x₀ − R, x₀ + R]` is a `1`-Lipschitz retraction of `ℝ` onto the closed
ball. -/
theorem existUniq_retract_real (x₀ R : ℝ) (hR : 0 ≤ R) :
    ∃ ρ : ℝ → ℝ, LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x := by
  refine ⟨fun x => max (x₀ - R) (min (x₀ + R) x),
    (LipschitzWith.id.const_min _).const_max _, fun x => ?_, fun x hx => ?_⟩
  · rw [Real.closedBall_eq_Icc]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [Real.closedBall_eq_Icc] at hx
    simp only
    rw [min_eq_right hx.2, max_eq_right hx.1]

/-- The coordinatewise clamp is a `1`-Lipschitz retraction of `ℝⁿ` (sup norm) onto the closed
ball (a box). -/
theorem existUniq_retract_pi {n : ℕ} (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ ρ : (Fin n → ℝ) → (Fin n → ℝ), LipschitzWith 1 ρ ∧ (∀ x, ρ x ∈ closedBall x₀ R) ∧
      ∀ x ∈ closedBall x₀ R, ρ x = x := by
  refine ⟨fun x i => max (x₀ i - R) (min (x₀ i + R) (x i)), ?_, fun x => ?_, fun x hx => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    have h := ((LipschitzWith.id.const_min (x₀ i + R)).const_max (x₀ i - R)).dist_le_mul
      (x i) (y i)
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans (dist_le_pi_dist x y i)
  · rw [mem_closedBall, dist_pi_le_iff hR]
    intro i
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith [le_max_left (x₀ i - R) (min (x₀ i + R) (x i))]
    · have := max_le (by linarith : x₀ i - R ≤ x₀ i + R) (min_le_left (x₀ i + R) (x i))
      linarith
  · rw [mem_closedBall, dist_pi_le_iff hR] at hx
    funext i
    have := hx i
    rw [Real.dist_eq, abs_le] at this
    simp only
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Continuous dependence (Lipschitz case, generic state space): for a field `g` globally
`K`-Lipschitz in `x`, a solution `x` of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]`, and any
`ε > 0`, there is `δ > 0` such that every solution of any perturbed problem with
`‖g̃ − g‖ < δ` and `‖x̃₀ − x₀‖ < δ` stays within `ε` of `x` on `[a, b]`. -/
theorem existUniq_continuous_dependence {g : E → ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {K : ℝ≥0} (hlip : ∀ t ∈ Icc a b, LipschitzWith K (fun x => g x t)) {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ y, ∀ t ∈ Icc a b, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → E, IsIVPSolutionOn g' univ x₀' t₀ (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε := by
  intro ε hε
  have hK : (0 : ℝ) ≤ K := K.2
  set G : ℝ := gronwallBound 0 K (1 + K) (b - a) with hGdef
  have hG : 0 ≤ G := by
    have := gronwallBound_mono (δ := 0) (ε := 1 + (K : ℝ)) le_rfl (by positivity) hK
      (show (0 : ℝ) ≤ b - a by linarith [ht₀.1, ht₀.2])
    rwa [gronwallBound_x0] at this
  refine ⟨ε / (2 * (1 + G)), by positivity, fun g' x₀' hg hx₀ x' hx' t ht => ?_⟩
  set δ : ℝ := ε / (2 * (1 + G)) with hδdef
  have hδ : 0 < δ := by positivity
  have hw : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => x' s - x s)
      (g' (x' s) s - g (x s) s) (Icc a b) s := fun s hs => (hx'.2 s hs).1.sub (hx.2 s hs).1
  have hw0 : ‖x' t₀ - x t₀‖ < δ := by rw [hx'.1, hx.1]; exact hx₀
  have hbd : ∀ s ∈ Icc a b, ‖g' (x' s) s - g (x s) s‖ ≤
      K * ‖(x' s - x s) - (x' t₀ - x t₀)‖ + δ * (1 + K) := by
    intro s hs
    have h1 := (hg (x' s) s hs).le
    have h2 := (hlip s hs).dist_le_mul (x' s) (x s)
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (g' (x' s) s) (g (x' s) s) (g (x s) s)
    have h4 := norm_sub_norm_le (x' s - x s) (x' t₀ - x t₀)
    have h5 : (K : ℝ) * ‖x' s - x s‖ ≤ K * (‖(x' s - x s) - (x' t₀ - x t₀)‖ + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    nlinarith
  have hmain := existUniq_norm_sub_le hK (by positivity) ht₀ hw rfl hbd t ht
  have hlin : gronwallBound 0 K (δ * (1 + K)) (b - a) = δ * G := by
    rw [hGdef]
    unfold gronwallBound
    split_ifs <;> ring
  rw [hlin] at hmain
  have h6 := norm_sub_norm_le (x' t - x t) (x' t₀ - x t₀)
  have h7 : δ * (1 + G) = ε / 2 := by
    rw [hδdef]
    field_simp
  nlinarith

end ExistenceUniqueness

section ExistenceUniquenessBook

/-- Acemoglu, Definition B.1, MS p. 1173: the scalar equation `ẋ = g(x, t)` satisfies the
Lipschitz condition on the strip `X × D` if `|g(x, t) − g(x', t)| ≤ L|x − x'|` for some real
`L` and all `x, x' ∈ X`, `t ∈ D`. -/
def definition_B_1 (g : ℝ → ℝ → ℝ) (X D : Set ℝ) : Prop :=
  ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, |g x t - g x' t| ≤ L * |x - x'|

/-- Acemoglu, Definition B.2, MS p. 1174: the system `ẋ = G(x, t)` in `ℝⁿ` satisfies the
Lipschitz condition on `X × D`. (`ℝⁿ` is `Fin n → ℝ` with its sup norm; all norms on `ℝⁿ`
are equivalent, so the condition does not depend on the choice. The book's text refers to
(B.24) here; it means the system (B.25).) -/
def definition_B_2 {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (X : Set (Fin n → ℝ))
    (D : Set ℝ) : Prop :=
  ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ D, ‖G x t - G x' t‖ ≤ L * ‖x - x'‖

/-- Definition B.1 is satisfied (non-vacuity): `g(x, t) = c x + h(t)` with `L = |c|`. -/
theorem definition_B_1_affine (c : ℝ) (h : ℝ → ℝ) (X D : Set ℝ) :
    definition_B_1 (fun x t => c * x + h t) X D := by
  refine ⟨|c|, fun x _ x' _ t _ => ?_⟩
  rw [show c * x + h t - (c * x' + h t) = c * (x - x') by ring]
  exact (abs_mul _ _).le

/-- Definition B.2 is satisfied (non-vacuity): `G(x, t) = c x + h(t)` with `L = |c|`. -/
theorem definition_B_2_affine {n : ℕ} (c : ℝ) (h : ℝ → Fin n → ℝ) (X : Set (Fin n → ℝ))
    (D : Set ℝ) : definition_B_2 (fun x t => c • x + h t) X D := by
  refine ⟨|c|, fun x _ x' _ t _ => ?_⟩
  rw [show c • x + h t - (c • x' + h t) = c • (x - x') by rw [smul_sub]; abel, norm_smul,
    Real.norm_eq_abs]

/-- Acemoglu, Theorem B.8 (Picard's Theorem I), MS p. 1173, with the hypothesis made explicit
that `x₀` is an interior point of `X` (and, as the book assumes throughout, `0` is interior to
`D`): for `g` continuous on `X × D` and Lipschitz there (Definition B.1) there is `δ > 0` with
`[-δ, δ] ⊆ D` and a solution of `ẋ = g(x, t)`, `x(0) = x₀`, on `[-δ, δ]`, unique among solutions
staying in `X`. See `theorem_B_8_printed_false` for `x₀` on the boundary of `X`. -/
theorem theorem_B_8 (g : ℝ → ℝ → ℝ) {X D : Set ℝ} {x₀ : ℝ} (hX : X ∈ 𝓝 x₀)
    (hD : D ∈ 𝓝 (0 : ℝ)) (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ D))
    (hlip : definition_B_1 g X D) :
    ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) y → EqOn x y (Icc (-δ) δ) :=
  existUniq_local_book g hX hD hcont (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)

/-- Acemoglu, Theorem B.8, MS p. 1173, as printed (only `x₀ ∈ X`) is false: with
`X = [0, ∞)`, `D = ℝ`, `g ≡ −1`, `x₀ = 0`, the only solution is `x(t) = −t`, which leaves `X`
for every `t > 0`. -/
theorem theorem_B_8_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (X D : Set ℝ) (x₀ : ℝ), x₀ ∈ X → D ∈ 𝓝 (0 : ℝ) →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ D) → definition_B_1 g X D →
      ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc (-δ) δ) x := by
  intro h
  obtain ⟨δ, hδ, -, x, hx⟩ := h (fun _ _ => -1) (Ici 0) univ 0 (mem_Ici.2 le_rfl) univ_mem
    continuousOn_const ⟨0, fun _ _ _ _ _ _ => by simp⟩
  have hy : IsIVPSolutionOn (fun _ _ => (-1 : ℝ)) univ 0 0 (Icc (-δ) δ) (fun t => -t) :=
    ⟨neg_zero, fun t _ => ⟨hasDerivWithinAt_neg (x := t) (s := Icc (-δ) δ),
      mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) ⟨by linarith, hδ.le⟩
    (fun _ _ => (LipschitzWith.const (-1 : ℝ)).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by linarith, le_rfl⟩ : δ ∈ Icc (-δ) δ)
  have hmem : x δ ∈ Ici (0 : ℝ) := (hx.2 δ ⟨by linarith, le_rfl⟩).2
  rw [heq, mem_Ici] at hmem
  linarith

/-- Acemoglu, Theorem B.9 (Existence and Uniqueness on Compact Sets I), MS p. 1173, corrected:
with `X = ℝ` (so the Lipschitz condition holds on the whole strip `ℝ × D`) and `D = [a, b]`
compact containing `0`, a continuous `g` gives a unique solution on all of `D`. The printed
version allows a proper subset `X`; see `theorem_B_9_printed_false`. -/
theorem theorem_B_9 (g : ℝ → ℝ → ℝ) {a b : ℝ} (x₀ : ℝ) (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hlip : definition_B_1 g univ (Icc a b)) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn g univ x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g univ x₀ 0 (Icc a b) y → EqOn x y (Icc a b) :=
  existUniq_global_book g x₀ h0 hcont (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
    (existUniq_retract_real x₀)

/-- Acemoglu, Theorem B.9, MS p. 1173, as printed (Lipschitz on `X × D` for a subset `X`) is
false: `g ≡ 1`, `X = [-1, 1]`, `D = [-2, 2]`, `x₀ = 0`; the solution `x(t) = t` leaves `X`,
so there is no solution on all of `D` with values in `X`. -/
theorem theorem_B_9_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (X : Set ℝ) (a b x₀ : ℝ), x₀ ∈ X → a < 0 → 0 < b →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b) →
      definition_B_1 g X (Icc a b) → ∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc a b) x := by
  intro h
  obtain ⟨x, hx⟩ := h (fun _ _ => 1) (Icc (-1) 1) (-2) 2 0 ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) continuousOn_const ⟨0, fun _ _ _ _ _ _ => by simp⟩
  have hy : IsIVPSolutionOn (fun _ _ => (1 : ℝ)) univ 0 0 (Icc (-2) 2) (fun t => t) :=
    ⟨rfl, fun t _ => ⟨hasDerivWithinAt_id t _, mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-2) 2)
    (fun _ _ => (LipschitzWith.const (1 : ℝ)).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Icc (-2) 2)
  have hmem : x 2 ∈ Icc (-1 : ℝ) 1 := (hx.2 2 ⟨by norm_num, le_rfl⟩).2
  rw [heq] at hmem
  norm_num at hmem

/-- Acemoglu, Theorem B.10 (Picard's Theorem II), MS p. 1174, for systems in `ℝⁿ`, with `x₀`
interior to `X` and `0` interior to `D`. -/
theorem theorem_B_10 {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {X : Set (Fin n → ℝ)}
    {D : Set ℝ} {x₀ : Fin n → ℝ} (hX : X ∈ 𝓝 x₀) (hD : D ∈ 𝓝 (0 : ℝ))
    (hcont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ D))
    (hlip : definition_B_2 G X D) :
    ∃ δ > 0, Icc (-δ) δ ⊆ D ∧ ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc (-δ) δ) x ∧
      ∀ y, IsIVPSolutionOn G X x₀ 0 (Icc (-δ) δ) y → EqOn x y (Icc (-δ) δ) :=
  existUniq_local_book G hX hD hcont hlip

/-- Acemoglu, Theorem B.11 (Existence and Uniqueness on Compact Sets II), MS p. 1174,
corrected: `X = ℝⁿ`, `D = [a, b]` compact containing `0`. -/
theorem theorem_B_11 {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {a b : ℝ} (x₀ : Fin n → ℝ)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (univ ×ˢ Icc a b))
    (hlip : definition_B_2 G univ (Icc a b)) :
    ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G univ x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn G univ x₀ 0 (Icc a b) y → EqOn x y (Icc a b) :=
  existUniq_global_book G x₀ h0 hcont hlip (existUniq_retract_pi x₀)

/-- Acemoglu, Theorem B.11, MS p. 1174, as printed (a proper subset `X ⊂ ℝⁿ`) is false, already
for `n = 1`: `G ≡ 1`, `X` the closed unit ball, `D = [-2, 2]`, `x₀ = 0`. -/
theorem theorem_B_11_printed_false :
    ¬ ∀ (n : ℕ) (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (X : Set (Fin n → ℝ)) (a b : ℝ)
      (x₀ : Fin n → ℝ), x₀ ∈ X → a < 0 → 0 < b →
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ Icc a b) →
      definition_B_2 G X (Icc a b) → ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc a b) x := by
  intro h
  set v : Fin 1 → ℝ := fun _ => 1
  obtain ⟨x, hx⟩ := h 1 (fun _ _ => v) (closedBall 0 1) (-2) 2 0 (mem_closedBall_self zero_le_one)
    (by norm_num) (by norm_num) continuousOn_const ⟨0, fun _ _ _ _ _ _ => by simp⟩
  have hy : IsIVPSolutionOn (fun _ _ => v) univ 0 0 (Icc (-2) 2) (fun t => t • v) :=
    ⟨zero_smul _ _, fun t _ => ⟨by simpa using (hasDerivWithinAt_id t (Icc (-2) 2)).smul_const v,
      mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-2) 2)
    (fun _ _ => (LipschitzWith.const v).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Icc (-2) 2)
  have hmem : x 2 ∈ closedBall (0 : Fin 1 → ℝ) 1 := (hx.2 2 ⟨by norm_num, le_rfl⟩).2
  rw [heq, mem_closedBall, dist_zero_right] at hmem
  have : ‖(2 : ℝ) • v‖ = 2 := by
    rw [norm_smul, pi_norm_const]
    norm_num
  linarith

/-- The conclusion of Acemoglu, Theorem B.12 (Peano's Theorem), MS p. 1174, for a scalar
`g : X × [a, b] → ℝ`: through every `(x₀, t₀) ∈ X × [a, b]` passes at least one solution of
`ẋ = g(x, t)`, defined on `[a, b] ∩ [t₀ − δ, t₀ + δ]` for some `δ > 0` and staying in `X`. The
general theorem (continuity of `g` suffices, for open `X`) is not proved here (programme
decision 6: Euler polygons and Arzelà–Ascoli); instances follow. -/
def theorem_B_12_conclusion (g : ℝ → ℝ → ℝ) (X : Set ℝ) (a b : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∃ x : ℝ → ℝ,
    IsIVPSolutionOn g X x₀ t₀ (Icc (max a (t₀ - δ)) (min b (t₀ + δ))) x

/-- Acemoglu, Theorem B.12, MS p. 1174, instance: the Peano conclusion holds (with `X = ℝ`) for
every `g` continuous on `ℝ × [a, b]` that is locally Lipschitz in `x`, uniformly in `t`
(Picard–Lindelöf). -/
theorem theorem_B_12_of_locally_lipschitz (g : ℝ → ℝ → ℝ) {a b : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hloc : ∀ x₀ : ℝ, ∃ ρ > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith K (fun x => g x t) (closedBall x₀ ρ)) :
    theorem_B_12_conclusion g univ a b := by
  intro x₀ _ t₀ ht₀
  obtain ⟨ρ, hρ, K, hK⟩ := hloc x₀
  obtain ⟨δ, hδ, x, hx⟩ := existUniq_exists_local g ht₀ hρ subset_rfl
    (hcont.mono (prod_mono (subset_univ _) subset_rfl)) hK
  exact ⟨δ, hδ, x, existUniq_isIVPSolutionOn_mono hx (subset_univ _)⟩

/-- Acemoglu, Theorem B.12, MS p. 1174, as printed for an arbitrary set `X` is false: with
`X = [0, ∞)`, `g ≡ −1` (continuous) and `(x₀, t₀) = (0, 0)`, every solution is `x(t) = −t` near
`0` and leaves `X`. Peano's theorem needs `X` open (or `x₀` interior to `X`). -/
theorem theorem_B_12_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (X : Set ℝ) (a b : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b) →
      theorem_B_12_conclusion g X a b := by
  intro h
  obtain ⟨δ, hδ, x, hx⟩ := h (fun _ _ => -1) (Ici 0) (-1) 1 continuousOn_const 0
    (mem_Ici.2 le_rfl) 0 ⟨by norm_num, by norm_num⟩
  set lo : ℝ := max (-1) (0 - δ)
  set hi : ℝ := min 1 (0 + δ)
  have hlo : lo ≤ 0 := max_le (by norm_num) (by linarith)
  have hhi : 0 < hi := lt_min one_pos (by linarith)
  have hy : IsIVPSolutionOn (fun _ _ => (-1 : ℝ)) univ 0 0 (Icc lo hi) (fun t => -t) :=
    ⟨neg_zero, fun t _ => ⟨hasDerivWithinAt_neg (x := t) (s := Icc lo hi), mem_univ _⟩⟩
  have heq := existUniq_eqOn (K := 0) ⟨hlo, hhi.le⟩
    (fun _ _ => (LipschitzWith.const (-1 : ℝ)).lipschitzOnWith)
    (existUniq_isIVPSolutionOn_mono hx (subset_univ _)) hy
    (⟨by linarith, le_rfl⟩ : hi ∈ Icc lo hi)
  have hmem : x hi ∈ Ici (0 : ℝ) := (hx.2 hi ⟨by linarith, le_rfl⟩).2
  rw [heq, mem_Ici] at hmem
  linarith

/-- The derivative of `u ↦ u|u|` is `2|u|` (at every point, including `0`). -/
theorem existUniq_hasDerivAt_mul_abs (u : ℝ) :
    HasDerivAt (fun s : ℝ => s * |s|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hev : (fun s : ℝ => s * |s|) =ᶠ[𝓝 u] fun s => -(s * s) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [abs_of_neg hs]
      ring
    have hd := ((hasDerivAt_id u).mul (hasDerivAt_id u)).neg.congr_of_eventuallyEq hev
    rw [abs_of_neg h]
    convert hd using 1
    simp only [id]
    ring
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    have h1 : (fun h : ℝ => |h|) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have h2 := h1.mul_isBigO (Asymptotics.isBigO_refl (fun h : ℝ => h) (𝓝 0))
    simp only [one_mul] at h2
    refine h2.congr_left fun h => ?_
    ring
  · have hev : (fun s : ℝ => s * |s|) =ᶠ[𝓝 u] fun s => s * s := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [abs_of_pos hs]
    have hd := ((hasDerivAt_id u).mul (hasDerivAt_id u)).congr_of_eventuallyEq hev
    rw [abs_of_pos h]
    convert hd using 1
    simp only [id]
    ring

/-- Acemoglu, Theorem B.12, MS p. 1174, instance not covered by Picard: `ẋ = 2√|x|` (continuous,
not Lipschitz at `0`, `existUniq_sqrt_not_lipschitz`). Through `(x₀, t₀)` passes
`x(t) = s|s|` with `s = t − t₀ + c` and `c|c| = x₀`. -/
theorem theorem_B_12_sqrt (a b : ℝ) :
    theorem_B_12_conclusion (fun x _ => 2 * Real.sqrt |x|) univ a b := by
  intro x₀ _ t₀ _
  set c : ℝ := if 0 ≤ x₀ then Real.sqrt x₀ else -Real.sqrt (-x₀) with hcdef
  have hc : c * |c| = x₀ := by
    by_cases h : 0 ≤ x₀
    · simp only [hcdef, h, ↓reduceIte]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h]
    · simp only [hcdef, h, ↓reduceIte]
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
        Real.mul_self_sqrt (by linarith)]
      ring
  refine ⟨1, one_pos, fun t => (t - t₀ + c) * |t - t₀ + c|, by simp [hc],
    fun t _ => ⟨?_, mem_univ _⟩⟩
  have hd := (existUniq_hasDerivAt_mul_abs (t - t₀ + c)).comp t
    (((hasDerivAt_id t).sub_const t₀).add_const c)
  have hs : Real.sqrt (abs ((t - t₀ + c) * |t - t₀ + c|)) = |t - t₀ + c| := by
    rw [abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg _)]
  change HasDerivWithinAt _ (2 * Real.sqrt (abs ((t - t₀ + c) * |t - t₀ + c|))) _ t
  rw [hs]
  exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ t).hasDerivWithinAt

/-- `g(x, t) = 2√|x|` violates Definition B.1 on every strip `X × D` with `X` a neighbourhood
of `0` (and `D` nonempty): `2√x ≤ Lx` fails for small `x > 0`. -/
theorem existUniq_sqrt_not_lipschitz {X D : Set ℝ} (hX : X ∈ 𝓝 (0 : ℝ)) (hD : D.Nonempty) :
    ¬ definition_B_1 (fun x _ => 2 * Real.sqrt |x|) X D := by
  rintro ⟨L, hL⟩
  obtain ⟨t, ht⟩ := hD
  obtain ⟨ρ, hρ, hρX⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hX
  set s : ℝ := min (Real.sqrt ρ) (1 / (|L| + 1)) with hsdef
  have hs : 0 < s := lt_min (Real.sqrt_pos.2 hρ) (by positivity)
  have hsρ : s ^ 2 ≤ ρ := by
    calc s ^ 2 ≤ Real.sqrt ρ ^ 2 := pow_le_pow_left₀ hs.le (min_le_left _ _) 2
      _ = ρ := Real.sq_sqrt hρ.le
  have hx : s ^ 2 ∈ X := hρX (by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hsρ)
  have h0 : (0 : ℝ) ∈ X := hρX (mem_closedBall_self hρ.le)
  have hineq := hL (s ^ 2) hx 0 h0 t ht
  have e1 : Real.sqrt |s ^ 2| = s := by
    rw [abs_of_nonneg (by positivity), Real.sqrt_sq hs.le]
  simp only [e1, abs_zero, Real.sqrt_zero, mul_zero, sub_zero] at hineq
  rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)] at hineq
  have hs1 : s * (|L| + 1) ≤ 1 := by
    have : s ≤ 1 / (|L| + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hLs : L * s ^ 2 ≤ |L| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
  nlinarith [abs_nonneg L]

/-- Acemoglu, Theorem B.13 (Continuity of Solutions), MS p. 1174, corrected: assume `g`
satisfies the Lipschitz condition (Definition B.1) on `ℝ × D`, `D = [a, b]` compact with
`0 ∈ D`. Then for every `ε > 0` there is `δ > 0` such that every solution `x̃` of a perturbed
problem `ẋ = g̃(x, t)`, `x(0) = x̃₀`, with `|g̃ − g| < δ` on `ℝ × D` and `|x̃₀ − x₀| < δ` satisfies
`|x̃(t) − x(t)| < ε` on `D`. (Continuity of `g̃` is not needed.) Without a uniqueness hypothesis
the printed statement is false: `theorem_B_13_printed_false`. -/
theorem theorem_B_13 (g : ℝ → ℝ → ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hlip : definition_B_1 g univ (Icc a b)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g univ x₀ 0 (Icc a b) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      (∀ y, ∀ t ∈ Icc a b, |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
      ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, |x' t - x t| < ε := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound (g := g) (X := univ) (D := Icc a b)
    (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
  have := existUniq_continuous_dependence h0 (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hx
  simpa only [Real.norm_eq_abs] using this

/-- Acemoglu, Theorem B.13, MS p. 1174, for systems in `ℝⁿ` ("can also be extended to
systems"), under the Lipschitz condition of Definition B.2 on `ℝⁿ × D`. -/
theorem theorem_B_13_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (hlip : definition_B_2 G univ (Icc a b)) {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsIVPSolutionOn G univ x₀ 0 (Icc a b) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (G' : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀' : Fin n → ℝ),
      (∀ y, ∀ t ∈ Icc a b, ‖G' y t - G y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → Fin n → ℝ, IsIVPSolutionOn G' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound hlip
  exact existUniq_continuous_dependence h0 (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hx

/-- Acemoglu, Theorem B.13, MS p. 1174, as printed (only continuity of `g`) is false:
`ẋ = 2√|x|`, `x(0) = 0`, `D = [-1, 1]` has the solutions `x ≡ 0` and `x̃(t) = t|t|`; with
`g̃ = g` and `x̃₀ = x₀` every `δ` is admissible, yet `|x̃(1) − x(1)| = 1`. -/
theorem theorem_B_13_printed_false :
    ¬ ∀ (g : ℝ → ℝ → ℝ) (a b x₀ : ℝ) (x : ℝ → ℝ), a < 0 → 0 < b →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b) →
      IsIVPSolutionOn g univ x₀ 0 (Icc a b) x →
      ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2)
        (univ ×ˢ Icc a b) → ∀ x₀' : ℝ,
        (∀ y, ∀ t ∈ Icc a b, |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
        ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc a b) x' →
        ∀ t ∈ Icc a b, |x' t - x t| < ε := by
  intro h
  set g : ℝ → ℝ → ℝ := fun x _ => 2 * Real.sqrt |x| with hgdef
  have hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc (-1) 1) :=
    Continuous.continuousOn
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst)))
  have hzero : IsIVPSolutionOn g univ 0 0 (Icc (-1) 1) (fun _ => 0) :=
    ⟨rfl, fun t _ => ⟨by simpa [hgdef] using hasDerivWithinAt_const t (Icc (-1 : ℝ) 1) (0 : ℝ),
      mem_univ _⟩⟩
  have hsq : IsIVPSolutionOn g univ 0 0 (Icc (-1) 1) (fun t => t * |t|) := by
    refine ⟨by simp, fun t _ => ⟨?_, mem_univ _⟩⟩
    have hs : Real.sqrt (abs (t * |t|)) = |t| := by
      rw [abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg _)]
    change HasDerivWithinAt _ (2 * Real.sqrt (abs (t * |t|))) _ t
    rw [hs]
    exact (existUniq_hasDerivAt_mul_abs t).hasDerivWithinAt
  obtain ⟨δ, hδ, hδall⟩ := h g (-1) 1 0 (fun _ => 0) (by norm_num) (by norm_num) hcont hzero 1
    one_pos
  have := hδall g hcont 0 (fun y t _ => by simpa using hδ) (by simpa using hδ) _ hsq 1
    ⟨by norm_num, le_rfl⟩
  norm_num at this

end ExistenceUniquenessBook

end Acemoglu.DifferentialEquations
