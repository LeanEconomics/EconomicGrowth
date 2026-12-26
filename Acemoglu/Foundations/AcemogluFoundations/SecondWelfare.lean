/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import ParetoOptimaEquilibria.WelfareSecond
import ParetoOptimaEquilibria.SequenceSupport

/-! # The Second Welfare Theorem in `ℓ∞` (Acemoglu, §§5.6–5.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, Theorem 5.7 (MS pp. 199–200) and
its proof sketch in §5.7 (MS pp. 201–203).

The commodity space is `ℓ∞(ℝᴷ)` (`SWTSpace K`, SLP's `BddSeq (Fin K → ℝ)`): bounded sequences
`x = (x₀, x₁, …)` with `x_t ∈ ℝᴷ` the bundle at date `t`; `x[T] = (x₀, …, x_T, 0, …)` is SLP's
`seqTrunc T x`. There are finitely many households `i : ι` and firms `f : κ`, an aggregate
endowment `ω ≥ 0`, and feasibility is `Σᵢ xᵢ ≤ ω + Σ_f y_f` coordinatewise (`swtFeasible`,
`swtParetoOptimal`). Local nonsatiation (Definition 5.3) in this space: `swtLNS`.

* **Theorem 5.7** (`theorem_5_7`), with the book's hypotheses (convex consumption and production
  sets, cones, continuous quasi-concave utilities, local nonsatiation, `0 ∈ Xᵢ`), endowment
  `ω ≥ 0`, any shares `θ`, and the truncation hypotheses in SLP's form (Assumptions 15.6–15.7:
  `x[T] ∈ Xᵢ` and `y[T] ∈ Y_f` for large `T`, and `uᵢ(x) > uᵢ(x′) ⇒ uᵢ(x[T]) > uᵢ(x′)` for large
  `T`). The conclusion: a price sequence `p_{t,k} ≥ 0` with `Σ_t Σ_k p_{t,k} < ∞`, whose inner
  product `p · x` is a continuous linear functional, and endowments `ω**ᵢ` with `Σᵢ ω**ᵢ = ω`,
  such that (2) firms maximise profit, (3) preferred bundles cost at least `p · w**ᵢ`, and, if
  every `p · w**ᵢ > 0`, `(x**, y**, p)` is a competitive equilibrium.
* §5.7, Part 1, (5.17) (`section_5_7_part1`): separation of the preferred sets from the
  production set **with free disposal** `Σ_f Y_f + {ω} − ℓ∞₊`, which always has an interior
  point (`swt_interior_nonempty`). The book's set `Σ_f Y_f + {ω}` need not have one, although
  the book says it does because the `Y_f` are cones (`section_5_7_interior_printed_false`).
* §5.7, Part 2: the bound `Σ_{t ≤ T} |φ(x̄_t)| ≤ ‖φ‖ ‖x‖` (`section_5_7_part2_bound`, SLP
  Lemma 15.5) and the regular part `φ̄(x) = lim_T φ(x[T]) = Σ_t p_t · x_t`
  (`section_5_7_part2`, SLP Lemma 15.5 and (3)).

The proof follows the book's two parts, but where the book needs semistrict quasi-concavity (SLP
Assumption 15.2) it uses local nonsatiation: every weakly preferred bundle is a limit of strictly
preferred ones (`swt_lns_mem_closure`).
-/

namespace Acemoglu.Foundations

open Filter Topology StokeyLucasPrescott.ParetoOptimaEquilibria
open scoped ENNReal

section SecondWelfare

/-- The commodity space `ℓ∞(ℝᴷ)` of §5.6 (MS p. 199): bounded sequences of `ℝᴷ` bundles. -/
abbrev SWTSpace (K : ℕ) : Type := BddSeq (Fin K → ℝ)

variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinatewise nonnegativity `v ≥ 0` in `ℓ∞(ℝᴷ)`. -/
def swtNonneg (v : SWTSpace K) : Prop := ∀ t k, 0 ≤ v t k

/-- The unit bundle: one unit of good `k` at date `t`. -/
noncomputable def swtUnit (t : ℕ) (k : Fin K) : SWTSpace K := lp.single ∞ t (Pi.single k 1)

/-- Acemoglu, §5.6, MS p. 195, in `ℓ∞(ℝᴷ)`: feasibility `xᵢ ∈ Xᵢ`, `y_f ∈ Y_f`,
`Σᵢ xᵢ ≤ ω + Σ_f y_f`. -/
def swtFeasible (X : ι → Set (SWTSpace K)) (Y : κ → Set (SWTSpace K)) (ω : SWTSpace K)
    (x : ι → SWTSpace K) (y : κ → SWTSpace K) : Prop :=
  (∀ i, x i ∈ X i) ∧ (∀ f, y f ∈ Y f) ∧ swtNonneg (ω + ∑ f, y f - ∑ i, x i)

/-- Acemoglu, Definition 5.2, MS p. 196, in `ℓ∞(ℝᴷ)`. -/
def swtParetoOptimal (X : ι → Set (SWTSpace K)) (u : ι → SWTSpace K → ℝ)
    (Y : κ → Set (SWTSpace K)) (ω : SWTSpace K) (x : ι → SWTSpace K) (y : κ → SWTSpace K) :
    Prop :=
  swtFeasible X Y ω x y ∧ ¬ ∃ x' y', swtFeasible X Y ω x' y' ∧
    (∀ i, u i (x i) ≤ u i (x' i)) ∧ ∃ i, u i (x i) < u i (x' i)

/-- Acemoglu, Definition 5.3, MS p. 196, in `ℓ∞(ℝᴷ)`: `u` is strictly increasing in some good
`k` at some date `t` at `z`. -/
def swtLNS (X : Set (SWTSpace K)) (u : SWTSpace K → ℝ) (z : SWTSpace K) : Prop :=
  ∃ t k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + ε • swtUnit t k ∈ X ∧ u z < u (z + ε • swtUnit t k)

/-- Acemoglu, Definition 5.1, MS pp. 195–196, in `ℓ∞(ℝᴷ)`, for the economy with endowments `ω'ᵢ`
and shares `θ`, with the price system given by a functional `ψ` (the value `p · x`). -/
def swtCompetitiveEq (X : ι → Set (SWTSpace K)) (u : ι → SWTSpace K → ℝ)
    (Y : κ → Set (SWTSpace K)) (ω' : ι → SWTSpace K) (θ : ι → κ → ℝ) (x : ι → SWTSpace K)
    (y : κ → SWTSpace K) (ψ : StrongDual ℝ (SWTSpace K)) : Prop :=
  swtFeasible X Y (∑ i, ω' i) x y ∧ (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
    ∀ i, ∀ z ∈ X i, ψ z ≤ ψ (ω' i + ∑ f, θ i f • y f) → u i z ≤ u i (x i)

/-- Coordinates of a sum. -/
theorem swt_sum_apply {α : Type*} (s : Finset α) (v : α → SWTSpace K) (t : ℕ) (k : Fin K) :
    (∑ a ∈ s, v a) t k = ∑ a ∈ s, v a t k := by
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]

/-- Under local nonsatiation at `z`, `z` is a limit of strictly preferred bundles. -/
theorem swt_lns_mem_closure {X : Set (SWTSpace K)} {u : SWTSpace K → ℝ} {z : SWTSpace K}
    (h : swtLNS X u z) : z ∈ closure {v | v ∈ X ∧ u z < u v} := by
  obtain ⟨t, k, hev⟩ := h
  have hc : Continuous fun ε : ℝ => z + ε • swtUnit t k := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => z + ε • swtUnit t k) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim hev

/-- The production set with free disposal, `Σ_f Y_f + {ω} − ℓ∞₊` (the set `Y′` of §5.7, Part 1,
corrected): the bundles `b ≤ ω + Σ_f y_f` with `y_f ∈ Y_f`. -/
def swtDisposalSet (Y : κ → Set (SWTSpace K)) (ω : SWTSpace K) : Set (SWTSpace K) :=
  {b | ∃ y' : κ → SWTSpace K, (∀ f, y' f ∈ Y f) ∧ swtNonneg (ω + ∑ f, y' f - b)}

theorem swt_disposal_convex {Y : κ → Set (SWTSpace K)} (hY : ∀ f, Convex ℝ (Y f))
    (ω : SWTSpace K) : Convex ℝ (swtDisposalSet Y ω) := by
  rintro b₁ ⟨y₁, hy₁, hn₁⟩ b₂ ⟨y₂, hy₂, hn₂⟩ a b ha hb hab
  refine ⟨fun f => a • y₁ f + b • y₂ f, fun f => hY f (hy₁ f) (hy₂ f) ha hb hab, fun t k => ?_⟩
  have e : ω + ∑ f, (a • y₁ f + b • y₂ f) - (a • b₁ + b • b₂) =
      a • (ω + ∑ f, y₁ f - b₁) + b • (ω + ∑ f, y₂ f - b₂) := by
    have hω : ω = a • ω + b • ω := by rw [← add_smul, hab, one_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    conv_lhs => rw [hω]
    module
  rw [e, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hn₁ t k)) (mul_nonneg hb (hn₂ t k))

/-- The constant bundle `(c, c, …)` with every good equal to `c`. -/
noncomputable def swtConst (c : ℝ) : SWTSpace K :=
  BddSeq.mk (fun _ _ => c) |c| fun _ =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg c)).2 fun _ => by simp

theorem swtConst_apply (c : ℝ) (t : ℕ) (k : Fin K) : (swtConst c : SWTSpace K) t k = c := rfl

/-- §5.7, Part 1, corrected: when every `Y_f` contains `0` (e.g. is a cone), the production set
with free disposal has an interior point, `ω − (1, 1, …)`. -/
theorem swt_interior_nonempty {Y : κ → Set (SWTSpace K)} (hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f)
    (ω : SWTSpace K) : (interior (swtDisposalSet Y ω)).Nonempty := by
  refine ⟨ω - swtConst 1, interior_mono (s := Metric.ball (ω - swtConst 1) (1 / 2)) ?_
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by norm_num))⟩
  intro b hb
  refine ⟨fun _ => 0, hY0, fun t k => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hb
  set c : SWTSpace K := b - (ω - swtConst 1) with hc
  have h1 : |c t k| ≤ ‖c‖ := (norm_le_pi_norm (c t) k).trans (norm_seq_coord_le c t)
  rw [hc] at h1
  rw [lp.coeFn_sub, lp.coeFn_sub] at h1
  simp only [Pi.sub_apply, swtConst_apply] at h1
  simp only [Finset.sum_const_zero, add_zero, lp.coeFn_sub, Pi.sub_apply]
  have := (abs_le.1 (h1.trans hb.le)).2
  linarith

/-- **§5.7, Part 1, the interior-point claim is false as printed** (Acemoglu, MS p. 201: "since
each production set is a cone, `Y′ = Σ_f Y_f + {ω}` has an interior point"). With one firm,
`Y = {0}` (a convex cone) and `ω = 0`, `Y′ = {0}` has empty interior in `ℓ∞(ℝ)`. (With free
disposal the set does have interior points: `swt_interior_nonempty`.) -/
theorem section_5_7_interior_printed_false :
    ¬ ∀ (Y : Unit → Set (SWTSpace 1)) (ω : SWTSpace 1), (∀ f, Convex ℝ (Y f)) →
      (∀ f, ∀ v ∈ Y f, ∀ c : ℝ, 0 ≤ c → c • v ∈ Y f) →
      (interior {b | ∃ y' : Unit → SWTSpace 1, (∀ f, y' f ∈ Y f) ∧
        b = ω + ∑ f, y' f}).Nonempty := by
  intro hall
  obtain ⟨b, hb⟩ := hall (fun _ => {0}) 0 (fun _ => convex_singleton 0)
    (fun _ v hv c _ => by rw [Set.mem_singleton_iff.1 hv, smul_zero]; rfl)
  have hS : {b : SWTSpace 1 | ∃ y' : Unit → SWTSpace 1, (∀ f, y' f ∈ ({0} : Set (SWTSpace 1))) ∧
      b = 0 + ∑ f, y' f} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_add]
    exact ⟨fun ⟨y', hy', hv⟩ => by simp [hv, hy'],
      fun hv => ⟨fun _ => 0, fun _ => rfl, by simp [hv]⟩⟩
  rw [hS] at hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b hb
  have hb0 : b = 0 := Set.mem_singleton_iff.1 (interior_subset hb)
  subst hb0
  set v : SWTSpace 1 := (r / 2) • swtUnit 0 0 with hv
  have hvn : ‖v‖ < r := by
    rw [hv, norm_smul, swtUnit, lp.norm_single (by norm_num), Pi.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hmem : v ∈ ({0} : Set (SWTSpace 1)) :=
    interior_subset (hball (by rwa [Metric.mem_ball, dist_zero_right]))
  have h00 : v 0 0 = r / 2 := by
    rw [hv, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, swtUnit, lp.single_apply_self]
    simp
  rw [Set.mem_singleton_iff.1 hmem] at h00
  simp at h00
  linarith

/-- §5.7, Part 1, corrected: at a Pareto optimum, the set of sums of weakly preferred bundles
with one strictly preferred (`preferredSum`, SLP) misses the production set with free disposal,
and some nonzero continuous linear functional separates them (Theorem A.25 / SLP). -/
theorem swt_separation {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hYc : ∀ f, Convex ℝ (Y f))
    (hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f) (hPO : swtParetoOptimal X u Y ω x y) {h : ι}
    {xhat : SWTSpace K} (hxhat : xhat ∈ X h) (hsat : u h (x h) < u h xhat) :
    ∃ φ : StrongDual ℝ (SWTSpace K), φ ≠ 0 ∧
      ∀ a ∈ preferredSum X u x h, ∀ b ∈ swtDisposalSet Y ω, φ b ≤ φ a := by
  classical
  have hA : Convex ℝ (preferredSum X u x h) := by
    rintro _ ⟨z, hz, hzh, rfl⟩ _ ⟨z', hz', hzh', rfl⟩ a b ha hb hab
    refine ⟨fun i => a • z i + b • z' i, fun i => ?_, ?_, ?_⟩
    · exact (hqc i (u i (x i))) ⟨(hz i).1, (hz i).2⟩ ⟨(hz' i).1, (hz' i).2⟩ ha hb hab
    · exact ((hqc h).convex_gt (u h (x h)) ⟨(hz h).1, hzh⟩ ⟨(hz' h).1, hzh'⟩ ha hb hab).2
    · rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
  have hdisj : Disjoint (preferredSum X u x h) (swtDisposalSet Y ω) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, hzh, rfl⟩ ⟨y', hy', hn⟩
    exact hPO.2 ⟨z, y', ⟨fun i => (hz i).1, hy', hn⟩, fun i => (hz i).2, h, hzh⟩
  exact exists_separating_of_interior hA (swt_disposal_convex hYc ω)
    (preferredSum_nonempty hPO.1.1 hxhat hsat) (swt_interior_nonempty hY0 ω) hdisj

/-- §5.7, Part 1, the separation extended to every profile of weakly preferred bundles (the
book's `x ∈ P̄`): by local nonsatiation each weakly preferred bundle is a limit of strictly
preferred ones (replacing SLP's use of Assumption 15.2). -/
theorem swt_le_of_weaklyPreferred {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {B : Set (SWTSpace K)} {x : ι → SWTSpace K} {h : ι}
    (hlns : ∀ z ∈ X h, swtLNS (X h) (u h) z) {φ : StrongDual ℝ (SWTSpace K)}
    (hsep : ∀ a ∈ preferredSum X u x h, ∀ b ∈ B, φ b ≤ φ a) (z : ι → SWTSpace K)
    (hz : ∀ i, z i ∈ X i ∧ u i (x i) ≤ u i (z i)) {b : SWTSpace K} (hb : b ∈ B) :
    φ b ≤ φ (∑ i, z i) := by
  classical
  set R := ∑ i ∈ Finset.univ \ {h}, z i with hR
  have hstrict : {v | v ∈ X h ∧ u h (x h) < u h v} ⊆ {v | φ b ≤ φ (v + R)} := by
    rintro v ⟨hv, hvlt⟩
    have hmem : ∑ i, Function.update z h v i ∈ preferredSum X u x h := by
      refine ⟨Function.update z h v, fun i => ?_, by simpa using hvlt, rfl⟩
      rcases eq_or_ne i h with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hv, hvlt.le⟩
      · simp only [Function.update_of_ne hi]
        exact hz i
    have := hsep _ hmem b hb
    rwa [Finset.sum_update_of_mem (Finset.mem_univ h)] at this
  have hclosed : IsClosed {v | φ b ≤ φ (v + R)} :=
    isClosed_le continuous_const (φ.continuous.comp (continuous_id.add continuous_const))
  have hcl : z h ∈ closure {v | v ∈ X h ∧ u h (x h) < u h v} :=
    closure_mono (s := {v | v ∈ X h ∧ u h (z h) < u h v})
      (fun v (hv : v ∈ X h ∧ u h (z h) < u h v) =>
        (⟨hv.1, (hz h).2.trans_lt hv.2⟩ : v ∈ X h ∧ u h (x h) < u h v))
      (swt_lns_mem_closure (hlns _ (hz h).1))
  have hzh : z h ∈ {v | φ b ≤ φ (v + R)} := closure_minimal hstrict hclosed hcl
  rwa [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ h)]

/-- Truncations of a nonnegative bundle are nonnegative, and `v − v[T] ≥ 0`. -/
theorem swt_trunc_nonneg {v : SWTSpace K} (hv : swtNonneg v) (T : ℕ) :
    swtNonneg (seqTrunc T v) ∧ swtNonneg (v - seqTrunc T v) := by
  refine ⟨fun t k => ?_, fun t k => ?_⟩
  · rw [seqTrunc_apply]
    split_ifs
    · exact hv t k
    · simp
  · rw [lp.coeFn_sub, Pi.sub_apply, seqTrunc_apply]
    split_ifs
    · simp
    · simpa using hv t k

/-- **§5.7, Part 1** (Acemoglu, (5.17), MS p. 202), corrected: at a Pareto optimum (convex
production sets containing `0`, quasi-concave utilities, local nonsatiation everywhere) some
continuous linear functional `φ` is nonnegative on `ℓ∞₊`, vanishes on the unused resources
`d = ω + Σ_f y_f** − Σᵢ xᵢ**`, makes each `xᵢ**` cost-minimising on the weakly preferred set and
each `y_f**` profit-maximising. (The separating functional is nonzero; it is the separation of
the preferred sets from `Σ_f Y_f + {ω} − ℓ∞₊`.) -/
theorem section_5_7_part1 [Nonempty ι] {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hYc : ∀ f, Convex ℝ (Y f)) (hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f)
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z)
    (hPO : swtParetoOptimal X u Y ω x y) :
    ∃ φ : StrongDual ℝ (SWTSpace K), φ ≠ 0 ∧ (∀ v, swtNonneg v → 0 ≤ φ v) ∧
      φ (ω + ∑ f, y f - ∑ i, x i) = 0 ∧
      (∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → φ (x i) ≤ φ z) ∧
      ∀ f, ∀ w ∈ Y f, φ w ≤ φ (y f) := by
  classical
  obtain ⟨⟨hxX, hyY, hd⟩, -⟩ := id hPO
  obtain ⟨h⟩ := ‹Nonempty ι›
  obtain ⟨tt, kk, hev⟩ := hlns h _ (hxX h)
  obtain ⟨ε, hε⟩ := hev.exists
  obtain ⟨φ, hφ0, hsep⟩ := swt_separation hqc hYc hY0 hPO hε.1 hε.2
  have hext := swt_le_of_weaklyPreferred (hlns h) hsep
  have hB : ∀ b, swtNonneg (ω + ∑ f, y f - b) → φ b ≤ φ (∑ i, x i) := fun b hb =>
    hext x (fun i => ⟨hxX i, le_rfl⟩) ⟨y, hyY, hb⟩
  have hpos : ∀ v, swtNonneg v → 0 ≤ φ v := by
    intro v hv
    have := hB (∑ i, x i - v) fun t k => by
      have h1 := hd t k
      have e : ω + ∑ f, y f - (∑ i, x i - v) = (ω + ∑ f, y f - ∑ i, x i) + v := by abel
      rw [e, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
      exact add_nonneg h1 (hv t k)
    rw [map_sub] at this
    linarith
  have e : ∑ i, x i = ω + ∑ f, y f - (ω + ∑ f, y f - ∑ i, x i) := by abel
  have hφd : φ (ω + ∑ f, y f - ∑ i, x i) = 0 := by
    have h1 := hB (ω + ∑ f, y f) fun t k => by simp
    have h2 := hpos _ hd
    rw [e, map_sub] at h1
    linarith
  have hφsum : φ (∑ i, x i) = φ (ω + ∑ f, y f) := by
    rw [e, map_sub, hφd, sub_zero]
  refine ⟨φ, hφ0, hpos, hφd, fun i z hz hle => ?_, fun f w hw => ?_⟩
  · have key := hext (Function.update x i z) (fun i' => by
      rcases eq_or_ne i' i with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hz, hle⟩
      · simp only [Function.update_of_ne hi]
        exact ⟨hxX i', le_rfl⟩) (b := ∑ i, x i) ⟨y, hyY, hd⟩
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) x, map_add,
      map_add] at key
    linarith
  · have key := hext x (fun i => ⟨hxX i, le_rfl⟩)
      (b := ω + ∑ f', Function.update y f w f') ⟨Function.update y f w, fun f' => by
        rcases eq_or_ne f' f with rfl | hf
        · simp only [Function.update_self]
          exact hw
        · simp only [Function.update_of_ne hf]
          exact hyY f', fun t k => by simp⟩
    rw [hφsum, Finset.sum_update_of_mem (Finset.mem_univ f),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ f) y, map_add, map_add,
      map_add, map_add] at key
    linarith

/-- **§5.7, Part 2** (Acemoglu, MS pp. 202–203), corrected: under the truncation hypotheses
(SLP Assumptions 15.6–15.7), local nonsatiation, `ω ≥ 0` and feasibility, the regular part
`φ̄ = seqRegularPart φ` (`φ̄(x) = lim_T φ(x[T])`) of a functional `φ` as in Part 1 can replace
`φ`: it is nonnegative, vanishes on the unused resources, makes each `xᵢ**` cost-minimising on
the weakly preferred set and each `y_f**` profit-maximising. The book's argument ("not taking
limits") compares truncations of both bundles; the proof here compares `φ(xᵢ**)` with
`φ(z[T])` and uses that `φ̄` and `φ` agree on the allocation, as in SLP Theorem 15.6. -/
theorem section_5_7_part2 {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z)
    (hXT : ∀ i, SeqTruncClosed (X i)) (htail : ∀ i, SeqTailInsensitive (X i) (u i))
    (hYT : ∀ f, SeqTruncClosed (Y f)) (hω : swtNonneg ω) (hF : swtFeasible X Y ω x y)
    {φ : StrongDual ℝ (SWTSpace K)} (hpos : ∀ v, swtNonneg v → 0 ≤ φ v)
    (hφd : φ (ω + ∑ f, y f - ∑ i, x i) = 0)
    (hcons : ∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → φ (x i) ≤ φ z)
    (hfirm : ∀ f, ∀ w ∈ Y f, φ w ≤ φ (y f)) :
    (∀ v, swtNonneg v → 0 ≤ seqRegularPart φ v) ∧
      seqRegularPart φ (ω + ∑ f, y f - ∑ i, x i) = 0 ∧
      (∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → seqRegularPart φ (x i) ≤ seqRegularPart φ z) ∧
      (∀ f, ∀ w ∈ Y f, seqRegularPart φ w ≤ seqRegularPart φ (y f)) := by
  obtain ⟨hxX, hyY, hd⟩ := hF
  set d := ω + ∑ f, y f - ∑ i, x i with hd_def
  set ψ := seqRegularPart φ with hψ
  have hψcons : ∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → φ (x i) ≤ ψ z := by
    intro i z hz hle
    have key : ∀ v ∈ X i, u i (x i) < u i v → φ (x i) ≤ ψ v := fun v hv hlt =>
      ge_of_tendsto (tendsto_apply_seqTrunc φ v)
        (((htail i).eventually (hXT i) hv (hxX i) hlt).mono fun _ hT =>
          hcons i _ hT.1 hT.2.le)
    have hcl : z ∈ closure {v | v ∈ X i ∧ u i (x i) < u i v} :=
      closure_mono (s := {v | v ∈ X i ∧ u i z < u i v})
        (fun v (hv : v ∈ X i ∧ u i z < u i v) =>
          (⟨hv.1, hle.trans_lt hv.2⟩ : v ∈ X i ∧ u i (x i) < u i v))
        (swt_lns_mem_closure (hlns i z hz))
    exact closure_minimal (fun v hv => key v hv.1 hv.2)
      (isClosed_le continuous_const ψ.continuous) hcl
  have hψfirm : ∀ f, ∀ w ∈ Y f, ψ w ≤ φ (y f) := fun f =>
    seq_support_step1_firm (hYT f) (hfirm f)
  have hψpos : ∀ v, swtNonneg v → 0 ≤ ψ v := fun v hv =>
    ge_of_tendsto (tendsto_apply_seqTrunc φ v)
      (Eventually.of_forall fun T => hpos _ (swt_trunc_nonneg hv T).1)
  have hψω : ψ ω ≤ φ ω := le_of_tendsto (tendsto_apply_seqTrunc φ ω)
    (Eventually.of_forall fun T => by
      have := hpos _ (swt_trunc_nonneg hω T).2
      rw [map_sub] at this
      linarith)
  have eφ : ∑ i, φ (x i) + φ d = φ ω + ∑ f, φ (y f) := by
    rw [← map_sum, ← map_sum, ← map_add, ← map_add, hd_def]; congr 1; abel
  have eψ : ∑ i, ψ (x i) + ψ d = ψ ω + ∑ f, ψ (y f) := by
    rw [← map_sum, ← map_sum, ← map_add, ← map_add, hd_def]; congr 1; abel
  have hS1 : ∀ i ∈ Finset.univ, 0 ≤ ψ (x i) - φ (x i) := fun i _ =>
    sub_nonneg.2 (hψcons i _ (hxX i) le_rfl)
  have hS2 : ∀ f ∈ Finset.univ, 0 ≤ φ (y f) - ψ (y f) := fun f _ =>
    sub_nonneg.2 (hψfirm f _ (hyY f))
  have htot : ∑ i, (ψ (x i) - φ (x i)) + ψ d + ∑ f, (φ (y f) - ψ (y f)) + (φ ω - ψ ω) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hs1 := Finset.sum_nonneg hS1
  have hs2 := Finset.sum_nonneg hS2
  have hψd0 := hψpos d hd
  have hS1z : ∑ i, (ψ (x i) - φ (x i)) = 0 := by linarith
  have hS2z : ∑ f, (φ (y f) - ψ (y f)) = 0 := by linarith
  have hψx : ∀ i, ψ (x i) = φ (x i) := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg hS1).1 hS1z i (Finset.mem_univ i)
    linarith
  have hψy : ∀ f, ψ (y f) = φ (y f) := fun f => by
    have := (Finset.sum_eq_zero_iff_of_nonneg hS2).1 hS2z f (Finset.mem_univ f)
    linarith
  refine ⟨hψpos, by linarith, fun i z hz hle => ?_, fun f w hw => ?_⟩
  · rw [hψx]
    exact hψcons i z hz hle
  · rw [hψy]
    exact hψfirm f w hw

/-- **§5.7, Part 2, the bound** (Acemoglu, MS p. 202): `Σ_{t < n} |φ(x̄_t)| ≤ ‖φ‖ ‖x‖`, where
`x̄_t` is `x` with zeros everywhere except date `t` (SLP Lemma 15.5, `coordFunctional`). -/
theorem section_5_7_part2_bound (φ : StrongDual ℝ (SWTSpace K)) (x : SWTSpace K) (n : ℕ) :
    ∑ t ∈ Finset.range n, |φ (lp.single ∞ t (x t))| ≤ ‖φ‖ * ‖x‖ :=
  sum_abs_coordFunctional_le φ x n

/-- **§5.7, Part 2, the inner product** (Acemoglu, MS pp. 202–203): `φ̄(x) = lim_T φ(x[T])`
exists, is a continuous linear functional with `‖φ̄‖ ≤ ‖φ‖`, and equals `Σ_t p_t · x_t` with
`p_{t,k} = φ(e_{t,k})` and `Σ_t Σ_k |p_{t,k}| ≤ ‖φ‖` (SLP Lemma 15.5 and (3)). -/
theorem section_5_7_part2_prices (φ : StrongDual ℝ (SWTSpace K)) :
    (∀ x : SWTSpace K, Tendsto (fun T => φ (seqTrunc T x)) atTop (𝓝 (seqRegularPart φ x))) ∧
      ‖seqRegularPart φ‖ ≤ ‖φ‖ ∧
      Summable (fun t => ∑ k, |φ (swtUnit t k)|) ∧ ∑' t, ∑ k, |φ (swtUnit t k)| ≤ ‖φ‖ ∧
      ∀ x : SWTSpace K,
        HasSum (fun t => ∑ k, φ (swtUnit t k) * x t k) (seqRegularPart φ x) :=
  ⟨(lemma_15_5 φ).1, (lemma_15_5 φ).2.2.2.1, seqRegularPart_euclid φ⟩

/-- Assembling Theorem 5.7 from a price `ψ` with an inner-product form that supports the
allocation: the endowments `ω**ᵢ = xᵢ** − Σ_f θᵢ_f y_f**`, plus the unused resources
`ω + Σ_f y_f** − Σᵢ xᵢ**` for household `h`, sum to `ω` and give incomes `ψ(w**ᵢ) = ψ(xᵢ**)`;
with positive incomes, `0 ∈ Xᵢ` is a cheaper point and the budget maximisation follows
(the Remark after SLP Theorem 15.4). -/
theorem swt_assemble {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hXc : ∀ i, Convex ℝ (X i)) (hcont : ∀ i, ContinuousOn (u i) (X i))
    (h0 : ∀ i, (0 : SWTSpace K) ∈ X i) (hF : swtFeasible X Y ω x y) (θ : ι → κ → ℝ)
    (hθ : ∀ f, ∑ i, θ i f = 1) (h : ι) {ψ : StrongDual ℝ (SWTSpace K)}
    (hψd : ψ (ω + ∑ f, y f - ∑ i, x i) = 0)
    (hψcons : ∀ i, ∀ z ∈ X i, u i (x i) ≤ u i z → ψ (x i) ≤ ψ z)
    (hψfirm : ∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) (p : ℕ → Fin K → ℝ) (hp0 : ∀ t k, 0 ≤ p t k)
    (hps : Summable fun t => ∑ k, p t k)
    (hrep : ∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) :
    ∃ (p : ℕ → Fin K → ℝ) (ψ : StrongDual ℝ (SWTSpace K)) (ω' : ι → SWTSpace K),
      (∀ t k, 0 ≤ p t k) ∧ Summable (fun t => ∑ k, p t k) ∧
      (∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) ∧
      ∑ i, ω' i = ω ∧
      (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
      (∀ i, ∀ z ∈ X i, u i (x i) < u i z → ψ (ω' i + ∑ f, θ i f • y f) ≤ ψ z) ∧
      ((∀ i, 0 < ψ (ω' i + ∑ f, θ i f • y f)) → swtCompetitiveEq X u Y ω' θ x y ψ) := by
  classical
  obtain ⟨hxX, hyY, hd⟩ := hF
  set d := ω + ∑ f, y f - ∑ i, x i with hd_def
  obtain ⟨ω', hω'⟩ : ∃ ω' : ι → SWTSpace K,
      ∀ i, ω' i = x i - ∑ f, θ i f • y f + if i = h then d else 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, ω' i + ∑ f, θ i f • y f = x i + if i = h then d else 0 := fun i => by
    rw [hω']; abel
  have hψw : ∀ i, ψ (ω' i + ∑ f, θ i f • y f) = ψ (x i) := fun i => by
    rw [hw, map_add]
    split_ifs
    · rw [hψd, add_zero]
    · rw [ψ.map_zero, add_zero]
  have hsumω : ∑ i, ω' i = ω := by
    have e1 : ∑ i, ∑ f, θ i f • y f = ∑ f, y f := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => by rw [← Finset.sum_smul, hθ, one_smul]
    have e2 : ∑ i, (if i = h then d else 0) = d := by
      rw [Finset.sum_ite_eq' Finset.univ h, ite_eq_left (Finset.mem_univ h)]
    rw [Finset.sum_congr rfl fun i _ => hω' i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      e1, e2, hd_def]
    abel
  refine ⟨p, ψ, ω', hp0, hps, hrep, hsumω, hψfirm, fun i z hz hlt => ?_, fun hinc => ?_⟩
  · rw [hψw]
    exact hψcons i z hz hlt.le
  · refine ⟨⟨hxX, hyY, by rwa [hsumω]⟩, hψfirm, fun i z hz hbud => ?_⟩
    rw [hψw] at hbud
    have hcheap : ψ 0 < ψ (x i) := by
      rw [ψ.map_zero, ← hψw]
      exact hinc i
    exact seq_budget_max_of_cheaper (hXc i) (hcont i) (hψcons i) (h0 i) hcheap z hz hbud

/-- **Theorem 5.7** (Second Welfare Theorem, Acemoglu, MS pp. 199–200), corrected. Let
`(x**, y**)` be Pareto optimal in `ℓ∞(ℝᴷ)` with finitely many households and firms. Assume
convex consumption and production sets, production sets that are cones, continuous
quasi-concave utilities that are locally nonsatiated at every bundle, `0 ∈ Xᵢ`, an endowment
`ω ≥ 0`, and the truncation hypotheses (SLP Assumptions 15.6–15.7; the book's form differs, see
the notes). Let `θ` be any shares. Then there are prices `p_{t,k} ≥ 0` with
`Σ_t Σ_k p_{t,k} < ∞`, whose value `ψ(v) = Σ_t Σ_k p_{t,k} v_{t,k}` is a continuous linear
functional, and endowments `ω**` with
(1) `Σᵢ ω**ᵢ = ω`, (2) `ψ(y) ≤ ψ(y_f**)` for `y ∈ Y_f`, (3) `uᵢ(z) > uᵢ(xᵢ**)` implies
`ψ(z) ≥ ψ(w**ᵢ)`, `w**ᵢ = ω**ᵢ + Σ_f θᵢ_f y_f**`; and if `ψ(w**ᵢ) > 0` for every `i`, then
`(x**, y**, ψ)` is a competitive equilibrium of the economy with endowments `ω**` and shares
`θ`. -/
theorem theorem_5_7 [Nonempty ι] {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (hXc : ∀ i, Convex ℝ (X i)) (hYc : ∀ f, Convex ℝ (Y f))
    (hYcone : ∀ f, ∀ v ∈ Y f, ∀ c : ℝ, 0 ≤ c → c • v ∈ Y f)
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hcont : ∀ i, ContinuousOn (u i) (X i))
    (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z) (h0 : ∀ i, (0 : SWTSpace K) ∈ X i)
    (hXT : ∀ i, SeqTruncClosed (X i)) (htail : ∀ i, SeqTailInsensitive (X i) (u i))
    (hYT : ∀ f, SeqTruncClosed (Y f)) (hω : swtNonneg ω) (θ : ι → κ → ℝ)
    (hθ : ∀ f, ∑ i, θ i f = 1) (hPO : swtParetoOptimal X u Y ω x y) :
    ∃ (p : ℕ → Fin K → ℝ) (ψ : StrongDual ℝ (SWTSpace K)) (ω' : ι → SWTSpace K),
      (∀ t k, 0 ≤ p t k) ∧ Summable (fun t => ∑ k, p t k) ∧
      (∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) ∧
      ∑ i, ω' i = ω ∧
      (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
      (∀ i, ∀ z ∈ X i, u i (x i) < u i z → ψ (ω' i + ∑ f, θ i f • y f) ≤ ψ z) ∧
      ((∀ i, 0 < ψ (ω' i + ∑ f, θ i f • y f)) → swtCompetitiveEq X u Y ω' θ x y ψ) := by
  classical
  have hY0 : ∀ f, (0 : SWTSpace K) ∈ Y f := fun f => by
    simpa using hYcone f _ (hPO.1.2.1 f) 0 le_rfl
  obtain ⟨φ, -, hpos, hφd, hcons, hfirm⟩ := section_5_7_part1 hYc hY0 hqc hlns hPO
  obtain ⟨-, hψd, hψcons, hψfirm⟩ :=
    section_5_7_part2 hlns hXT htail hYT hω hPO.1 hpos hφd hcons hfirm
  obtain ⟨-, -, hsumm, -, hrep⟩ := section_5_7_part2_prices φ
  obtain ⟨h⟩ := ‹Nonempty ι›
  have hp0 : ∀ t k, 0 ≤ φ (swtUnit t k) := fun t k => hpos _ fun t' k' => by
    rw [swtUnit, lp.single_apply]
    by_cases h1 : t' = t
    · subst h1
      simp only [Pi.single_eq_same, Pi.single_apply]
      split_ifs <;> norm_num
    · simp [Pi.single_eq_of_ne h1]
  exact swt_assemble hXc hcont h0 hPO.1 θ hθ h hψd hψcons hψfirm
    (fun t k => φ (swtUnit t k)) hp0 (by simpa only [abs_of_nonneg (hp0 _ _)] using hsumm) hrep

end SecondWelfare

end Acemoglu.Foundations
