/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluFoundations.SecondWelfare

/-! # Exercises 5.13 and 5.14: the hypotheses of the Second Welfare Theorem

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, Exercises 5.13–5.14, MS p. 214.

* **Exercise 5.13 (1)** (`exercise_5_13_1`): discounted utility `Σ_t βᵗ u(x_t)` with `u`
  continuous on a compact `X ∋ 0` and `0 ≤ β < 1` satisfies the book's truncation hypothesis
  `u(x) > u(x′) ⇒ u(x[T]) > u(x′[T])` for large `T`, and also the form used by `theorem_5_7`
  (SLP Assumption 15.7), and truncations stay in `X × X × ⋯` (via SLP Exercise 15.10).
* **Exercise 5.13 (2)** (`exercise_5_13_2`): if date-`t + 1` production depends only on the
  date-`t` plan and producing nothing is always possible (free disposal), then `y[T] ∈ Y` for every
  `T`. A neoclassical instance: `exercise_5_13_2_neoclassical`.
* **Exercise 5.14 (1)** (`exercise_5_14_1`): CRRA utility `(c^{1−θ} − 1)/(1 − θ)` with `θ ≥ 1`
  (`log c` at `θ = 1`, `crraUtility`) tends to `−∞` at `0` (`crra_tendsto_atBot`), so no
  real-valued utility continuous at `0` extends it, and `0` cannot be in the consumption set as
  Theorem 5.7 requires.
* **Exercise 5.14 (2)** (`exercise_5_14_2`): Theorem 5.7 with a bundle `e = (ε, …, ε) ∈ Xᵢ` in
  place of `0 ∈ Xᵢ`, truncations padded with `e` (`e + (x − e)[T] ∈ Xᵢ`), and an aggregate
  endowment `ω ≥ |H| e`; the equilibrium conclusion holds when `p · w**ᵢ > p · e` (the book's "`ε`
  sufficiently small"). Proof: translate the economy by `e` and apply `theorem_5_7`
  (`swt_translate_pareto`).
* **Exercise 5.14 (3)** (`exercise_5_14_3`): for `θ > 1` the one-good CRRA economy with
  consumption bounded below by `ε > 0` satisfies the household hypotheses of the modified theorem
  (`crra_concaveOn`, `crra_strictMonoOn`, `crra_abs_le`). The case `θ = 1` (log utility, unbounded
  above) is not covered here.
-/

namespace Acemoglu.Foundations

open Filter Topology Set StokeyLucasPrescott.ParetoOptimaEquilibria
open scoped ENNReal

section SecondWelfareExercises

variable {K : ℕ}

/-! ### Exercise 5.13 -/

/-- **Exercise 5.13 (1)**: for `u` continuous on a compact `C ⊆ ℝᴷ` with `0 ∈ C` and
`0 ≤ β < 1`, the discounted utility `U(x) = Σ_t βᵗ u(x_t)` on `C × C × ⋯` satisfies the book's
hypothesis of Theorem 5.7 (`U(x) > U(x′)` implies `U(x[T]) > U(x′[T])` for all large `T`), SLP's
Assumption 15.7 (used by `theorem_5_7`) and truncation closure. -/
theorem exercise_5_13_1 {C : Set (Fin K → ℝ)} (hC : IsCompact C) (h0 : (0 : Fin K → ℝ) ∈ C)
    {u : (Fin K → ℝ) → ℝ} (hu : ContinuousOn u C) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ x ∈ seqSet C, ∀ x' ∈ seqSet C, discountedUtility β u x' < discountedUtility β u x →
      ∀ᶠ T in atTop, discountedUtility β u (seqTrunc T x') <
        discountedUtility β u (seqTrunc T x)) ∧
    SeqTailInsensitive (seqSet C) (discountedUtility β u) ∧ SeqTruncClosed (seqSet C) := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hu
  have hM' : ∀ c ∈ C, |u c| ≤ M := fun c hc => by simpa [Real.norm_eq_abs] using hM c hc
  refine ⟨fun x hx x' hx' hlt => ?_, ex_15_10b_tail hβ0 hβ1 h0 hM',
    fun x hx => Eventually.of_forall (seqTrunc_mem_seqSet h0 hx)⟩
  exact (tendsto_discountedUtility_seqTrunc hβ0 hβ1 h0 hM' hx').eventually_lt
    (tendsto_discountedUtility_seqTrunc hβ0 hβ1 h0 hM' hx) hlt

/-- The production plans of a date-separable technology: `y₀ ∈ Φ₀` and `y_{t+1} ∈ Φ(y_t)` (the
date-`t + 1` net output depends only on the date-`t` plan, e.g. on the capital chosen at `t`). -/
def separablePlans (Φ₀ : Set (Fin K → ℝ)) (Φ : (Fin K → ℝ) → Set (Fin K → ℝ)) :
    Set (SWTSpace K) :=
  {y | y 0 ∈ Φ₀ ∧ ∀ t, y (t + 1) ∈ Φ (y t)}

/-- **Exercise 5.13 (2)**: if producing nothing is always possible (`0 ∈ Φ(a)` for every `a`,
free disposal), the truncation of a plan of a date-separable technology is a plan, for every `T`;
so the hypothesis of Theorem 5.7 on `Y_f` holds (SLP Assumption 15.6, with `T̃ = 0`). -/
theorem exercise_5_13_2 {Φ₀ : Set (Fin K → ℝ)} {Φ : (Fin K → ℝ) → Set (Fin K → ℝ)}
    (hΦ : ∀ a, (0 : Fin K → ℝ) ∈ Φ a) :
    (∀ y ∈ separablePlans Φ₀ Φ, ∀ T, seqTrunc T y ∈ separablePlans Φ₀ Φ) ∧
      SeqTruncClosed (separablePlans Φ₀ Φ) := by
  have key : ∀ y ∈ separablePlans Φ₀ Φ, ∀ T, seqTrunc T y ∈ separablePlans Φ₀ Φ := by
    rintro y ⟨hy0, hy⟩ T
    refine ⟨by rw [seqTrunc_apply, ite_eq_left (Nat.zero_le T)]; exact hy0, fun t => ?_⟩
    rw [seqTrunc_apply, seqTrunc_apply]
    by_cases h : t + 1 ≤ T
    · rw [ite_eq_left h, ite_eq_left (by omega : t ≤ T)]
      exact hy t
    · rw [ite_eq_right h]
      exact hΦ _
  exact ⟨key, fun y hy => Eventually.of_forall (key y hy)⟩

/-- A neoclassical instance of Exercise 5.13 (2) with goods `(output, capital)`: the date-`t + 1`
output is at most `F` of the capital installed at `t` (recorded as `−y_t(1) ≥ 0`), and capital
inputs are nonpositive entries; with `F ≥ 0`, producing nothing is always possible. -/
theorem exercise_5_13_2_neoclassical {F : ℝ → ℝ} (hF : ∀ k, 0 ≤ F k) (Φ₀ : Set (Fin 2 → ℝ)) :
    SeqTruncClosed (separablePlans Φ₀ fun a => {b : Fin 2 → ℝ | b 0 ≤ F (-a 1) ∧ b 1 ≤ 0}) :=
  (exercise_5_13_2 fun a => (⟨by simpa using hF (-a 1), le_rfl⟩ :
    (0 : Fin 2 → ℝ) 0 ≤ F (-a 1) ∧ (0 : Fin 2 → ℝ) 1 ≤ 0)).2

/-! ### Exercise 5.14 (1): CRRA utility at zero -/

/-- CRRA utility `(c^{1−θ} − 1)/(1 − θ)`, and `log c` at `θ = 1`. -/
noncomputable def crraUtility (θ c : ℝ) : ℝ :=
  if θ = 1 then Real.log c else (c ^ (1 - θ) - 1) / (1 - θ)

/-- For `θ ≥ 1`, CRRA utility tends to `−∞` as `c ↓ 0`. -/
theorem crra_tendsto_atBot {θ : ℝ} (hθ : 1 ≤ θ) :
    Tendsto (crraUtility θ) (𝓝[>] 0) atBot := by
  by_cases h1 : θ = 1
  · have e : crraUtility θ = Real.log := funext fun c => by simp [crraUtility, h1]
    rw [e]
    exact Real.tendsto_log_nhdsGT_zero
  · have hlt : 1 - θ < 0 := by
      have : 1 < θ := lt_of_le_of_ne hθ (Ne.symm h1)
      linarith
    have h := ((tendsto_atTop_add_const_right _ (-1)
      (tendsto_rpow_neg_nhdsGT_zero hlt))).atTop_mul_const_of_neg (inv_lt_zero.2 hlt)
    refine h.congr fun c => ?_
    simp [crraUtility, h1, div_eq_mul_inv, sub_eq_add_neg]

/-- **Exercise 5.14 (1)**: for `θ ≥ 1` no real-valued function continuous at `0` (within
`c ≥ 0`) agrees with CRRA utility on `c > 0`. So a consumption set containing `0` with a
continuous real-valued utility, as Theorem 5.7 requires, cannot carry these preferences. -/
theorem exercise_5_14_1 {θ : ℝ} (hθ : 1 ≤ θ) :
    ¬ ∃ U : ℝ → ℝ, ContinuousWithinAt U (Ici 0) 0 ∧ ∀ c, 0 < c → U c = crraUtility θ c := by
  rintro ⟨U, hU, hUc⟩
  have h1 : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := (hU.mono Ioi_subset_Ici_self).tendsto
  have h2 : Tendsto U (𝓝[>] 0) atBot :=
    (crra_tendsto_atBot hθ).congr' (eventually_nhdsWithin_of_forall fun c hc => (hUc c hc).symm)
  exact not_tendsto_atBot_of_tendsto_nhds h1 h2

/-! ### Exercise 5.14 (2): Theorem 5.7 with `(ε, …, ε) ∈ Xᵢ` -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Translating an economy by a bundle `e`: `(x, y)` is Pareto optimal for `(X, u, ω)` iff
`(x − e, y)` is for the consumption sets `Xᵢ − e`, utilities `uᵢ(e + ·)` and endowment
`ω − |H| e` (one direction). -/
theorem swt_translate_pareto {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (e : SWTSpace K) (hPO : swtParetoOptimal X u Y ω x y) :
    swtParetoOptimal (fun i => (fun v => e + v) ⁻¹' X i) (fun i v => u i (e + v)) Y
      (ω - (Fintype.card ι : ℝ) • e) (fun i => x i - e) y := by
  have hsum : ∀ z : ι → SWTSpace K, ∑ i, (z i - e) = ∑ i, z i - (Fintype.card ι : ℝ) • e :=
    fun z => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hsum' : ∀ z : ι → SWTSpace K, ∑ i, (e + z i) = ∑ i, z i + (Fintype.card ι : ℝ) • e :=
    fun z => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      abel
  obtain ⟨⟨hx, hy, hd⟩, hno⟩ := hPO
  refine ⟨⟨fun i => by simpa using hx i, hy, ?_⟩, ?_⟩
  · have e1 : ω - (Fintype.card ι : ℝ) • e + ∑ f, y f - ∑ i, (x i - e) = ω + ∑ f, y f - ∑ i, x i :=
      by rw [hsum]; abel
    rw [e1]
    exact hd
  · rintro ⟨x', y', ⟨hx', hy', hd'⟩, hge, i, hlt⟩
    refine hno ⟨fun i => e + x' i, y', ⟨fun i => hx' i, hy', ?_⟩, fun i => ?_, i, ?_⟩
    · have e1 : ω + ∑ f, y' f - ∑ i, (e + x' i) =
          ω - (Fintype.card ι : ℝ) • e + ∑ f, y' f - ∑ i, x' i := by rw [hsum']; abel
      rw [e1]
      exact hd'
    · simpa using hge i
    · simpa using hlt

/-- **Exercise 5.14 (2)**: Theorem 5.7 with `0 ∈ Xᵢ` replaced by a bundle `e ∈ Xᵢ` for every
household (the book: `e = (ε, …, ε)` with `ε` small), the truncation hypotheses stated for
truncations padded with `e` (`e + (x − e)[T]`: `x` up to `T`, then `e`), and `ω ≥ |H| e`. Then
the conclusions (1)–(3) of Theorem 5.7 hold, and `(x**, y**, p)` is a competitive equilibrium
when every income exceeds the value of `e`, `p · w**ᵢ > p · e`. -/
theorem exercise_5_14_2 [Nonempty ι] {X : ι → Set (SWTSpace K)} {u : ι → SWTSpace K → ℝ}
    {Y : κ → Set (SWTSpace K)} {ω : SWTSpace K} {x : ι → SWTSpace K} {y : κ → SWTSpace K}
    (e : SWTSpace K) (he : ∀ i, e ∈ X i)
    (hXc : ∀ i, Convex ℝ (X i)) (hYc : ∀ f, Convex ℝ (Y f))
    (hYcone : ∀ f, ∀ v ∈ Y f, ∀ c : ℝ, 0 ≤ c → c • v ∈ Y f)
    (hqc : ∀ i, QuasiconcaveOn ℝ (X i) (u i)) (hcont : ∀ i, ContinuousOn (u i) (X i))
    (hlns : ∀ i, ∀ z ∈ X i, swtLNS (X i) (u i) z)
    (hXT : ∀ i, SeqTruncClosed ((fun v => e + v) ⁻¹' X i))
    (htail : ∀ i, SeqTailInsensitive ((fun v => e + v) ⁻¹' X i) (fun v => u i (e + v)))
    (hYT : ∀ f, SeqTruncClosed (Y f)) (hω : swtNonneg (ω - (Fintype.card ι : ℝ) • e))
    (θ : ι → κ → ℝ) (hθ : ∀ f, ∑ i, θ i f = 1) (hPO : swtParetoOptimal X u Y ω x y) :
    ∃ (p : ℕ → Fin K → ℝ) (ψ : StrongDual ℝ (SWTSpace K)) (ω' : ι → SWTSpace K),
      (∀ t k, 0 ≤ p t k) ∧ Summable (fun t => ∑ k, p t k) ∧
      (∀ v : SWTSpace K, HasSum (fun t => ∑ k, p t k * v t k) (ψ v)) ∧
      ∑ i, ω' i = ω ∧
      (∀ f, ∀ w ∈ Y f, ψ w ≤ ψ (y f)) ∧
      (∀ i, ∀ z ∈ X i, u i (x i) < u i z → ψ (ω' i + ∑ f, θ i f • y f) ≤ ψ z) ∧
      ((∀ i, ψ e < ψ (ω' i + ∑ f, θ i f • y f)) → swtCompetitiveEq X u Y ω' θ x y ψ) := by
  have hlns' : ∀ i, ∀ z ∈ (fun v => e + v) ⁻¹' X i,
      swtLNS ((fun v => e + v) ⁻¹' X i) (fun v => u i (e + v)) z := by
    intro i z hz
    obtain ⟨t, k, hev⟩ := hlns i _ hz
    exact ⟨t, k, hev.mono fun ε h => by simpa [Set.mem_preimage, add_assoc] using h⟩
  obtain ⟨p, ψ, ω'', hp0, hps, hrep, hsum, hfirm, hcons, hce⟩ := theorem_5_7
    (fun i => (hXc i).translate_preimage_right e) hYc hYcone
    (fun i r => (hqc i r).translate_preimage_right e)
    (fun i => (hcont i).comp (continuousOn_const.add continuousOn_id) fun v hv => hv) hlns'
    (fun i => by simpa using he i) hXT htail hYT hω θ hθ (swt_translate_pareto e hPO)
  have hw : ∀ i, ω'' i + e + ∑ f, θ i f • y f = (ω'' i + ∑ f, θ i f • y f) + e := fun i => by
    abel
  refine ⟨p, ψ, fun i => ω'' i + e, hp0, hps, hrep, ?_, hfirm, fun i z hz hlt => ?_,
    fun hinc => ?_⟩
  · rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  · have h := hcons i (z - e) (by simpa using hz) (by simpa using hlt)
    rw [hw, map_add]
    rw [map_sub] at h
    linarith
  · have hpos : ∀ i, 0 < ψ (ω'' i + ∑ f, θ i f • y f) := fun i => by
      have := hinc i
      rw [hw, map_add] at this
      linarith
    obtain ⟨-, -, hmax⟩ := hce hpos
    refine ⟨⟨hPO.1.1, hPO.1.2.1, ?_⟩, hfirm, fun i z hz hbud => ?_⟩
    · have : ∑ i, (ω'' i + e) = ω := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ]
        abel
      rw [this]
      exact hPO.1.2.2
    · have h := hmax i (z - e) (by simpa using hz) (by
        rw [hw, map_add] at hbud
        rw [map_sub]
        linarith)
      simpa using h

/-! ### Exercise 5.14 (3): the CRRA economy with `θ > 1` -/

/-- `c ↦ c^p` is convex on `(0, ∞)` for `p ≤ 0` (second-derivative test). -/
theorem crra_rpow_convexOn {p : ℝ} (hp : p ≤ 0) : ConvexOn ℝ (Ioi 0) fun c : ℝ => c ^ p := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) (f' := fun c => p * c ^ (p - 1))
    (f'' := fun c => p * ((p - 1) * c ^ (p - 1 - 1)))
    (fun c hc => (Real.continuousAt_rpow_const c p (Or.inl (ne_of_gt hc))).continuousWithinAt)
    (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
  · rw [interior_Ioi] at hc
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))).hasDerivWithinAt
  · rw [interior_Ioi] at hc
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))).const_mul p).hasDerivWithinAt
  · rw [interior_Ioi] at hc
    have := Real.rpow_pos_of_pos hc (p - 1 - 1)
    have h2 : 0 ≤ p * (p - 1) := mul_nonneg_of_nonpos_of_nonpos hp (by linarith)
    rw [← mul_assoc]
    positivity

/-- For `θ > 1`, CRRA utility is concave on `(0, ∞)`. -/
theorem crra_concaveOn {θ : ℝ} (hθ : 1 < θ) : ConcaveOn ℝ (Ioi 0) (crraUtility θ) := by
  have hne : θ ≠ 1 := ne_of_gt hθ
  have hd : 1 - θ < 0 := by linarith
  refine ⟨convex_Ioi 0, fun c hc c' hc' a b ha hb hab => ?_⟩
  have hf := (crra_rpow_convexOn hd.le).2 hc hc' ha hb hab
  simp only [smul_eq_mul] at hf ⊢
  simp only [crraUtility, hne, ↓reduceIte]
  have key : a * ((c ^ (1 - θ) - 1) / (1 - θ)) + b * ((c' ^ (1 - θ) - 1) / (1 - θ)) =
      (a * c ^ (1 - θ) + b * c' ^ (1 - θ) - (a + b)) / (1 - θ) := by ring
  rw [key, hab]
  exact div_le_div_of_nonpos_of_le hd.le (by linarith)

/-- For `θ > 1`, CRRA utility is strictly increasing on `(0, ∞)`. -/
theorem crra_strictMonoOn {θ : ℝ} (hθ : 1 < θ) : StrictMonoOn (crraUtility θ) (Ioi 0) := by
  intro c hc c' _ hlt
  have hne : θ ≠ 1 := ne_of_gt hθ
  have hd : 1 - θ < 0 := by linarith
  simp only [crraUtility, hne, ↓reduceIte]
  have := Real.rpow_lt_rpow_of_neg hc hlt hd
  exact div_lt_div_of_neg_of_lt hd (by linarith)

/-- For `θ > 1` and `c ≥ ε > 0`, `|u(c)| ≤ (1 + ε^{1−θ})/(θ − 1)`. -/
theorem crra_abs_le {θ ε c : ℝ} (hθ : 1 < θ) (hε : 0 < ε) (hc : ε ≤ c) :
    |crraUtility θ c| ≤ (1 + ε ^ (1 - θ)) / (θ - 1) := by
  have hne : θ ≠ 1 := ne_of_gt hθ
  have hd : 0 < θ - 1 := by linarith
  simp only [crraUtility, hne, ↓reduceIte]
  have h1 : c ^ (1 - θ) ≤ ε ^ (1 - θ) := Real.rpow_le_rpow_of_nonpos hε hc (by linarith)
  have h2 : 0 < c ^ (1 - θ) := Real.rpow_pos_of_pos (hε.trans_le hc) _
  have e : (c ^ (1 - θ) - 1) / (1 - θ) = (1 - c ^ (1 - θ)) / (θ - 1) := by
    rw [← neg_sub θ 1, div_neg, ← neg_div, neg_sub]
  rw [e, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right hd]
    linarith
  · rw [div_le_div_iff_of_pos_right hd]
    linarith

/-- The one-good consumption set `{c ≥ ε}` of Exercise 5.14 (3). -/
def crraSet (ε : ℝ) : Set (Fin 1 → ℝ) := {a | ε ≤ a 0}

/-- Coordinates of `z + c eₜ₀,ₖ₀`. -/
theorem swt_add_unit_apply (z : SWTSpace K) (c : ℝ) (t₀ : ℕ) (k₀ : Fin K) (t : ℕ) (k : Fin K) :
    (z + c • swtUnit t₀ k₀) t k = z t k + if t = t₀ ∧ k = k₀ then c else 0 := by
  rw [lp.coeFn_add, lp.coeFn_smul, swtUnit, lp.coeFn_single]
  by_cases ht : t = t₀
  · subst ht
    by_cases hk : k = k₀
    · subst hk
      simp
    · simp [hk]
  · simp [ht]

theorem crraSet_convex (ε : ℝ) : Convex ℝ (crraSet ε) := fun a ha b hb s t hs ht hst => by
  simp only [crraSet, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
  have e : s * ε + t * ε = ε := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

/-- The period utility `a ↦ u(a₀)` is bounded on `{a₀ ≥ ε}` for `θ > 1`. -/
theorem crra_period_bound {θ ε : ℝ} (hθ : 1 < θ) (hε : 0 < ε) :
    ∀ a ∈ crraSet ε, |crraUtility θ (a 0)| ≤ (1 + ε ^ (1 - θ)) / (θ - 1) :=
  fun _ ha => crra_abs_le hθ hε ha

theorem crra_period_concaveOn {θ ε : ℝ} (hθ : 1 < θ) (hε : 0 < ε) :
    ConcaveOn ℝ (crraSet ε) fun a : Fin 1 → ℝ => crraUtility θ (a 0) :=
  ⟨crraSet_convex ε, fun a ha b hb s t hs ht hst => by
    have h := (crra_concaveOn hθ).2 (show (0 : ℝ) < a 0 from hε.trans_le ha)
      (show (0 : ℝ) < b 0 from hε.trans_le hb) hs ht hst
    simpa using h⟩

theorem crra_period_continuousOn {θ ε : ℝ} (hθ : 1 < θ) (hε : 0 < ε) :
    ContinuousOn (fun a : Fin 1 → ℝ => crraUtility θ (a 0)) (crraSet ε) := by
  have hne : θ ≠ 1 := ne_of_gt hθ
  intro a ha
  have hpos : a 0 ≠ 0 := ne_of_gt (hε.trans_le ha)
  have hc : ContinuousAt (fun b : Fin 1 → ℝ => b 0) a := (continuous_apply 0).continuousAt
  have h1 : ContinuousAt (fun a : Fin 1 → ℝ => (a 0 ^ (1 - θ) - 1) / (1 - θ)) a :=
    ((hc.rpow_const (Or.inl hpos)).sub continuousAt_const).div_const _
  refine (h1.congr (Eventually.of_forall fun b => ?_)).continuousWithinAt
  simp [crraUtility, hne]

/-- Local nonsatiation of the CRRA economy at every bundle (in good 0 at date 0). -/
theorem crra_seq_lns {θ ε β : ℝ} (hθ : 1 < θ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ z ∈ seqSet (crraSet ε), swtLNS (seqSet (crraSet ε))
      (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z := by
  intro z hz
  have hU := crra_period_bound hθ hε
  refine ⟨0, 0, eventually_nhdsWithin_of_forall fun c (hc : 0 < c) => ?_⟩
  set z' : SWTSpace 1 := z + c • swtUnit 0 0 with hz'
  have hmem : z' ∈ seqSet (crraSet ε) := fun t => by
    have := hz t
    simp only [crraSet, mem_ofPred_eq] at this ⊢
    rw [hz', swt_add_unit_apply]
    split_ifs <;> linarith
  refine ⟨hmem, ?_⟩
  have hs := summable_discounted hβ0 hβ1 hU hz
  have hs' := summable_discounted hβ0 hβ1 hU hmem
  have hcoord : ∀ t, t ≠ 0 → z' t = z t := fun t ht => funext fun k => by
    rw [hz', swt_add_unit_apply, ite_eq_right (fun h => ht h.1), add_zero]
  have hd : discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z' -
      discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z =
      crraUtility θ (z' 0 0) - crraUtility θ (z 0 0) := by
    unfold discountedUtility
    rw [← hs'.tsum_sub hs, tsum_eq_single 0 fun t ht => by rw [hcoord t ht, sub_self]]
    simp
  have h0 := hz 0
  simp only [crraSet, mem_ofPred_eq] at h0
  have e1 : z' 0 0 = z 0 0 + c := by rw [hz', swt_add_unit_apply, ite_eq_left ⟨rfl, rfl⟩]
  have hlt := crra_strictMonoOn hθ (show (0 : ℝ) < z 0 0 from hε.trans_le h0)
    (show (0 : ℝ) < z' 0 0 by rw [e1]; linarith) (by rw [e1]; linarith)
  linarith

/-- Translating the CRRA consumption set by `e = (ε, ε, …)`: `X − e = {v : v_t ≥ 0}`. -/
theorem crra_translate_set (ε : ℝ) :
    (fun v => (swtConst ε : SWTSpace 1) + v) ⁻¹' seqSet (crraSet ε) = seqSet {a | 0 ≤ a 0} := by
  ext v
  simp only [mem_preimage, seqSet, crraSet, mem_ofPred_eq]
  refine forall_congr' fun t => ?_
  rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, swtConst_apply]
  constructor <;> intro h <;> linarith

/-- Translating the CRRA utility by `e`: `u(e + v) = Σ_t βᵗ u(ε + v_t)`. -/
theorem crra_translate_utility (θ ε β : ℝ) :
    (fun v => discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0))
      ((swtConst ε : SWTSpace 1) + v)) =
      discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (ε + a 0) := by
  funext v
  unfold discountedUtility
  refine tsum_congr fun t => ?_
  simp only [lp.coeFn_add, Pi.add_apply, swtConst_apply]

/-- **Exercise 5.14 (3)**: for `θ > 1`, `0 < ε` and `0 ≤ β < 1`, the one-good CRRA economy with
consumption set `X = {x ∈ ℓ∞ : x_t ≥ ε}` and utility `Σ_t βᵗ (x_t^{1−θ} − 1)/(1 − θ)` satisfies
every household hypothesis of the modified Theorem 5.7 (`exercise_5_14_2`) with
`e = (ε, ε, …)`: `e ∈ X`, `X` convex, utility quasi-concave (indeed concave), continuous, locally
nonsatiated everywhere, and the padded truncation hypotheses. (Theorem 5.7 itself does not apply,
`exercise_5_14_1`.) -/
theorem exercise_5_14_3 {θ ε β : ℝ} (hθ : 1 < θ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (swtConst ε : SWTSpace 1) ∈ seqSet (crraSet ε) ∧ Convex ℝ (seqSet (crraSet ε)) ∧
      QuasiconcaveOn ℝ (seqSet (crraSet ε))
        (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0)) ∧
      ContinuousOn (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0))
        (seqSet (crraSet ε)) ∧
      (∀ z ∈ seqSet (crraSet ε), swtLNS (seqSet (crraSet ε))
        (discountedUtility β fun a : Fin 1 → ℝ => crraUtility θ (a 0)) z) ∧
      SeqTruncClosed ((fun v => (swtConst ε : SWTSpace 1) + v) ⁻¹' seqSet (crraSet ε)) ∧
      SeqTailInsensitive ((fun v => (swtConst ε : SWTSpace 1) + v) ⁻¹' seqSet (crraSet ε))
        (fun v => discountedUtility β (fun a : Fin 1 → ℝ => crraUtility θ (a 0))
          ((swtConst ε : SWTSpace 1) + v)) := by
  have hU := crra_period_bound hθ hε
  have hXcv : Convex ℝ (seqSet (crraSet ε)) := convex_seqSet (crraSet_convex ε)
  have hU' : ∀ a ∈ {a : Fin 1 → ℝ | 0 ≤ a 0}, |crraUtility θ (ε + a 0)| ≤
      (1 + ε ^ (1 - θ)) / (θ - 1) := fun a ha => crra_abs_le hθ hε (by
    simp only [mem_ofPred_eq] at ha
    linarith)
  have hC' : Convex ℝ {a : Fin 1 → ℝ | 0 ≤ a 0} := fun a ha b hb s t hs ht hst => by
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    positivity
  refine ⟨fun t => by simp [crraSet, swtConst_apply], hXcv,
    ConcaveOn.quasiconcaveOn ⟨hXcv, fun x hx x' hx' a b ha hb hab => ?_⟩,
    ex_15_10b_continuousOn hβ0 hβ1 hU (crra_period_continuousOn hθ hε),
    crra_seq_lns hθ hε hβ0 hβ1, ?_, ?_⟩
  · have h := discountedUtility_concave hβ0 hβ1 hU (crra_period_concaveOn hθ hε) hx hx' ha
      (by linarith)
    rw [show 1 - a = b by linarith] at h
    simpa [smul_eq_mul] using h
  · rw [crra_translate_set]
    exact (ex_15_10a hC' (by simp)).2
  · rw [crra_translate_set, crra_translate_utility]
    exact ex_15_10b_tail hβ0 hβ1 (by simp) hU'

end SecondWelfareExercises

end Acemoglu.Foundations
