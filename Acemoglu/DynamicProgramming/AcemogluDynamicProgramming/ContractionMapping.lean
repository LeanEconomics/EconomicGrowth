/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import MathematicalPreliminaries
import DeterministicDP
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The contraction mapping theorem and applications (Acemoglu §6.3, Exercises 6.2–6.5)

The proofs come from Stokey–Lucas–Prescott Chapter 3 (`MathematicalPreliminaries`: Theorem 3.2,
Corollaries 1–2, Theorem 3.3, Exercise 3.10) and Chapter 4 (`DeterministicDP.blackwell`).

* `definition_6_1` (contraction with modulus `β`), `definition_6_2` (fixed point),
  `example_6_2` (contractions of an interval).
* `theorem_6_7` (contraction mapping theorem), with `equation_6_5`, `equation_6_6` and the rate
  `theorem_6_7_rate`; `theorem_6_7_printed_false`: the space must be nonempty.
* `theorem_6_8` (fixed points in closed invariant sets); `theorem_6_8_printed_false`: the
  invariant set must be nonempty.
* `theorem_6_9` (Blackwell's sufficient conditions) on the bounded functions on `X ⊆ ℝᴷ` with
  the sup distance, and `theorem_6_9_continuous` on the bounded continuous functions.
* `example_6_3`: `Tg(z) = c + ∫₀ᶻ f(g(x)) dx` is a contraction on `C[0, s]` when `sM < 1`, and
  its fixed point is the unique solution of `ẋ = f(x)`, `x(0) = c`.
* `exercise_6_2` (`Tⁿ` a contraction), `exercise_6_3` (corrected: `z′` is the fixed point; plus
  the a priori and a posteriori error bounds), `exercise_6_3_printed_false`.
* `exercise_6_4_1`–`exercise_6_4_4`: `‖Tⁿg − Tⁿg̃‖ ≤ Mⁿsⁿ/n! ‖g − g̃‖` and the unique solution
  on `[0, s]` for every `s > 0`.
* `exercise_6_5`: the implicit function `φ(y(x), x) = 0` by the contraction
  `Ty = y − φ(y, ·)/M` on `C[a, b]`, modulus `1 − m/M`; `exercise_6_5_printed_false`: `C¹[a, b]`
  with the sup norm (the book's space) is not complete.
-/

namespace Acemoglu.DynamicProgramming

open Filter Topology Set MeasureTheory intervalIntegral
open StokeyLucasPrescott.MathematicalPreliminaries

section ContractionMapping

variable {S : Type*} [MetricSpace S]

/-- Acemoglu, Definition 6.1, MS p. 225: `T : S → S` is a contraction with modulus `β ∈ (0, 1)`
if `d(Tz₁, Tz₂) ≤ βd(z₁, z₂)` for all `z₁, z₂`. -/
def definition_6_1 (T : S → S) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∀ z₁ z₂, dist (T z₁) (T z₂) ≤ β * dist z₁ z₂

/-- Definition 6.1 is SLP's definition of a contraction (p. 50). -/
theorem definition_6_1_iff (T : S → S) (β : ℝ) : definition_6_1 T β ↔ IsContraction T β :=
  Iff.rfl

/-- Acemoglu, Definition 6.2, MS p. 225: `z` is a fixed point of `T` if `Tz = z`. -/
def definition_6_2 (T : S → S) (z : S) : Prop := T z = z

omit [MetricSpace S] in
theorem definition_6_2_iff (T : S → S) (z : S) : definition_6_2 T z ↔ Function.IsFixedPt T z :=
  Iff.rfl

/-- Acemoglu, Example 6.2, MS p. 225: on `S = [a, b]` with `d(z₁, z₂) = |z₁ − z₂|`, `T` is a
contraction with modulus `β` iff `|Tz₁ − Tz₂|/|z₁ − z₂| ≤ β` whenever `z₁ ≠ z₂`. -/
theorem example_6_2 {a b : ℝ} (T : Icc a b → Icc a b) (β : ℝ) :
    definition_6_1 T β ↔ 0 < β ∧ β < 1 ∧
      ∀ z₁ z₂ : Icc a b, z₁ ≠ z₂ → |((T z₁ : ℝ) - T z₂)| / |((z₁ : ℝ) - z₂)| ≤ β := by
  have hd : ∀ z₁ z₂ : Icc a b, dist z₁ z₂ = |(z₁ : ℝ) - z₂| := fun _ _ => rfl
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z₁ z₂ hne => ?_,
    fun h z₁ z₂ => ?_⟩
  · have hpos : 0 < |(z₁ : ℝ) - z₂| := abs_pos.2 (sub_ne_zero.2 fun e => hne (Subtype.ext e))
    rw [div_le_iff₀ hpos]
    have := h z₁ z₂
    rwa [hd, hd] at this
  · rw [hd, hd]
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · simp
    · have hpos : 0 < |(z₁ : ℝ) - z₂| := abs_pos.2 (sub_ne_zero.2 fun e => hne (Subtype.ext e))
      exact (div_le_iff₀ hpos).1 (h z₁ z₂ hne)

variable {T : S → S} {β : ℝ}

/-- Acemoglu, (6.5), MS p. 226: `d(zₙ₊₁, zₙ) ≤ βⁿd(z₁, z₀)` along `zₙ = Tⁿz₀`. -/
theorem equation_6_5 (hT : definition_6_1 T β) (z₀ : S) (n : ℕ) :
    dist (T^[n + 1] z₀) (T^[n] z₀) ≤ β ^ n * dist (T z₀) z₀ :=
  dist_iterate_succ_le hT z₀ n

/-- Acemoglu, (6.6), MS p. 226: `d(zₘ, zₙ) ≤ βⁿ/(1 − β) d(z₁, z₀)` for `m ≥ n`. -/
theorem equation_6_6 (hT : definition_6_1 T β) (z₀ : S) {m n : ℕ} (hmn : n ≤ m) :
    dist (T^[m] z₀) (T^[n] z₀) ≤ β ^ n / (1 - β) * dist (T z₀) z₀ :=
  dist_iterate_le hT z₀ hmn

/-- Acemoglu, Theorem 6.7 (contraction mapping theorem), MS p. 225: a contraction on a complete
(nonempty) metric space has a unique fixed point. -/
theorem theorem_6_7 [CompleteSpace S] [Nonempty S] (hT : definition_6_1 T β) :
    ∃! z, definition_6_2 T z := by
  obtain ⟨v, hv, huniq, -⟩ := theorem_3_2 hT
  exact ⟨v, hv, huniq⟩

/-- The proof of Theorem 6.7 (MS p. 226): the successive approximations converge to the fixed
point at rate `βⁿ`. -/
theorem theorem_6_7_rate [CompleteSpace S] [Nonempty S] (hT : definition_6_1 T β) :
    ∃ z, T z = z ∧ ∀ z₀ (n : ℕ), dist (T^[n] z₀) z ≤ β ^ n * dist z₀ z := by
  obtain ⟨v, hv, -, hrate⟩ := theorem_3_2 hT
  exact ⟨v, hv, hrate⟩

/-- Acemoglu, Theorem 6.7 **as printed** needs `S` nonempty: on the empty (complete) metric space
every map is a contraction and there is no fixed point. -/
theorem theorem_6_7_printed_false :
    ¬ ∀ (S : Type) [MetricSpace S] [CompleteSpace S] (T : S → S) (β : ℝ),
      definition_6_1 T β → ∃ z, definition_6_2 T z := by
  intro h
  obtain ⟨z, -⟩ := h Empty id (1 / 2) ⟨by norm_num, by norm_num, fun z => z.elim⟩
  exact z.elim

/-- Acemoglu, Theorem 6.8, MS p. 227: if `T` is a contraction with fixed point `zh`, `S′` is a
nonempty closed set with `T(S′) ⊆ S′`, then `zh ∈ S′`; if moreover `T(S′) ⊆ S″ ⊆ S′`, then
`zh ∈ S″`. -/
theorem theorem_6_8 (hT : definition_6_1 T β) {zh : S} (hz : T zh = zh) {S' S'' : Set S}
    (hne : S'.Nonempty) (hcl : IsClosed S') (hmaps : MapsTo T S' S') :
    zh ∈ S' ∧ (MapsTo T S' S'' → S'' ⊆ S' → zh ∈ S'') :=
  ⟨(corollary_1 hT hz hne hcl hmaps hmaps).1, fun h'' _ => (corollary_1 hT hz hne hcl hmaps h'').2⟩

/-- Acemoglu, Theorem 6.8 **as printed** needs `S′` nonempty: `S′ = ∅` is closed and invariant
but does not contain the fixed point. -/
theorem theorem_6_8_printed_false :
    ¬ ∀ (S : Type) [MetricSpace S] [CompleteSpace S] (T : S → S) (β : ℝ) (zh : S),
      definition_6_1 T β → T zh = zh → ∀ S' : Set S, IsClosed S' → MapsTo T S' S' → zh ∈ S' := by
  intro h
  exact h Unit id (1 / 2) () ⟨by norm_num, by norm_num, fun _ _ => by simp⟩ rfl ∅ isClosed_empty
    (mapsTo_empty _ _)

/-- Acemoglu, Theorem 6.9 (Blackwell's sufficient conditions), MS p. 228: on the bounded functions
`B(X)` on `X ⊆ ℝᴷ`, an operator that maps `B(X)` into itself, is monotone and discounts
(`T(f + c) ≤ Tf + βc` for `c ≥ 0`, `β ∈ (0, 1)`) satisfies `‖Tf − Tg‖ ≤ β‖f − g‖` in the sup
distance. -/
theorem theorem_6_9 {K : ℕ} {X : Set (Fin K → ℝ)} {T : (X → ℝ) → (X → ℝ)}
    (hmono : ∀ f g, IsBdd f → IsBdd g → (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    (hdisc : ∀ f, IsBdd f → ∀ c, 0 ≤ c → ∀ x, T (fun x => f x + c) x ≤ T f x + β * c)
    {f g : X → ℝ} (hf : IsBdd f) (hg : IsBdd g) :
    supDist (T f) (T g) ≤ β * supDist f g := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [supDist, Real.iSup_of_isEmpty, mul_zero, le_refl]
  · exact theorem_3_3 (fun f g hf hg hfg => hmono f g hf hg hfg)
      (fun f hf a ha => hdisc f hf a ha) hf hg

/-- Acemoglu, Theorem 6.9 on the bounded continuous functions `C(X)` (with the sup metric): a
monotone, discounting operator is a contraction with modulus `β` in the sense of
Definition 6.1. -/
theorem theorem_6_9_continuous {Y : Type*} [TopologicalSpace Y]
    {T : BoundedContinuousFunction Y ℝ → BoundedContinuousFunction Y ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hmono : ∀ f g, f ≤ g → T f ≤ T g)
    (hdisc : ∀ f c, 0 ≤ c → T (f + BoundedContinuousFunction.const Y c) ≤
      T f + BoundedContinuousFunction.const Y (β * c)) :
    definition_6_1 T β :=
  ⟨hβ0, hβ1, StokeyLucasPrescott.DeterministicDP.blackwell hβ0.le hmono hdisc⟩

/-- Acemoglu, Exercise 6.2, MS p. 254: if `Tⁿ` is a contraction on a complete (nonempty) metric
space for some `n`, then `T` has a unique fixed point. -/
theorem exercise_6_2 [CompleteSpace S] [Nonempty S] {n : ℕ} (hT : definition_6_1 T^[n] β) :
    ∃! z, definition_6_2 T z := by
  obtain ⟨v, hv, huniq, -⟩ := corollary_2 hT
  exact ⟨v, hv, huniq⟩

/-- Acemoglu, Exercise 6.3, corrected, MS p. 254: for a contraction with fixed point `zh`,
`d(Tⁿz, zh) ≤ βⁿd(z, zh)` and `d(Tⁿz, Tⁿz′) ≤ βⁿd(z, z′)`; for computation, the a priori bound
`d(Tⁿz, zh) ≤ βⁿ/(1 − β) d(Tz, z)` and the a posteriori bound
`d(Tⁿz, zh) ≤ d(Tⁿz, Tⁿ⁺¹z)/(1 − β)` say how many iterations reach a given accuracy. -/
theorem exercise_6_3 (hT : definition_6_1 T β) {zh : S} (hz : T zh = zh) (z z' : S) (n : ℕ) :
    dist (T^[n] z) zh ≤ β ^ n * dist z zh ∧ dist (T^[n] z) (T^[n] z') ≤ β ^ n * dist z z' ∧
      dist (T^[n] z) zh ≤ β ^ n / (1 - β) * dist (T z) z ∧
      dist (T^[n] z) zh ≤ dist (T^[n] z) (T^[n + 1] z) / (1 - β) := by
  have hpair : ∀ k (w w' : S), dist (T^[k] w) (T^[k] w') ≤ β ^ k * dist w w' := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w w'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc dist (T (T^[k] w)) (T (T^[k] w')) ≤ β * dist (T^[k] w) (T^[k] w') := hT.2.2 _ _
        _ ≤ β * (β ^ k * dist w w') := mul_le_mul_of_nonneg_left (ih w w') hT.1.le
        _ = β * β ^ k * dist w w' := by ring
  have hfix : ∀ k, T^[k] zh = zh := fun k => Function.iterate_fixed hz k
  have h1 : dist (T^[n] z) zh ≤ β ^ n * dist z zh := by
    have := hpair n z zh
    rwa [hfix] at this
  have h1β : 0 < 1 - β := sub_pos.2 hT.2.1
  have hzz : dist z zh ≤ dist (T z) z / (1 - β) := by
    rw [le_div_iff₀ h1β]
    have ht := dist_triangle z (T z) zh
    have hc : dist (T z) zh ≤ β * dist z zh := by
      have := hT.2.2 z zh
      rwa [hz] at this
    rw [dist_comm z (T z)] at ht
    nlinarith
  refine ⟨h1, hpair n z z', ?_, dist_fixedPoint_le hT hz z n⟩
  calc dist (T^[n] z) zh ≤ β ^ n * dist z zh := h1
    _ ≤ β ^ n * (dist (T z) z / (1 - β)) :=
        mul_le_mul_of_nonneg_left hzz (pow_nonneg hT.1.le n)
    _ = β ^ n / (1 - β) * dist (T z) z := by ring

/-- Acemoglu, Exercise 6.3 **as printed** (`d(Tⁿz, z′) ≤ βⁿd(z, z′)` for all `z, z′`) is false:
for `Tz = z/2` on `ℝ`, `z = z′ = 1`, `n = 1`, the left side is `1/2` and the right side `0`. -/
theorem exercise_6_3_printed_false :
    ¬ ∀ (S : Type) [MetricSpace S] (T : S → S) (β : ℝ), definition_6_1 T β →
      ∀ (z z' : S) (n : ℕ), dist (T^[n] z) z' ≤ β ^ n * dist z z' := by
  intro h
  have hT : definition_6_1 (fun z : ℝ => z / 2) (1 / 2) := ⟨by norm_num, by norm_num,
    fun z₁ z₂ => by
      rw [Real.dist_eq, Real.dist_eq, show z₁ / 2 - z₂ / 2 = (z₁ - z₂) / 2 by ring, abs_div]
      norm_num; linarith [abs_nonneg (z₁ - z₂)]⟩
  have := h ℝ _ _ hT 1 1 1
  norm_num [Real.dist_eq] at this

/-! ### Example 6.3 and Exercise 6.4: `ẋ = f(x)` by successive approximations -/

variable {s M c : ℝ} {f : ℝ → ℝ}

/-- Acemoglu, Example 6.3, MS p. 227: if `f` is continuous and `|f(x″) − f(x′)| ≤ M|x″ − x′|`
(`M > 0`), `Tg(z) = c + ∫₀ᶻ f(g(x)) dx` maps `C[0, s]` into itself (`picard`) and is a
contraction with modulus `sM` when `sM < 1`; its unique fixed point `x*` satisfies `x*(0) = c`
and `ẋ* = f(x*)` on `[0, s]`, and every solution of the differential equation equals `x*`. -/
theorem example_6_3 (hM : 0 < M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 < s) (hsM : s * M < 1) :
    definition_6_1 (picard hs.le hf c) (s * M) ∧ (∃! v, definition_6_2 (picard hs.le hf c) v) ∧
      ∃ v : C(Icc 0 s, ℝ), picard hs.le hf c v = v ∧ ext hs.le v 0 = c ∧
        (∀ t ∈ Icc 0 s, HasDerivWithinAt (ext hs.le v) (f (ext hs.le v t)) (Icc 0 s) t) ∧
        ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 s) → x 0 = c →
          (∀ t ∈ Ioo 0 s, HasDerivAt x (f (x t)) t) → ∀ t ∈ Icc 0 s, x t = ext hs.le v t :=
  ⟨ex_3_10b hM hf hlip hs hsM, theorem_6_7 (ex_3_10b hM hf hlip hs hsM),
    ex_3_10c hM hf hlip hs hsM⟩

/-- Acemoglu, Exercise 6.4(1), MS p. 254: the claims of Example 6.3, and the differential
equation has a unique continuous solution on `[0, s]` when `sM < 1`. -/
theorem exercise_6_4_1 (hM : 0 < M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 < s) (hsM : s * M < 1) :
    definition_6_1 (picard hs.le hf c) (s * M) ∧
      ∃ v : C(Icc 0 s, ℝ), picard hs.le hf c v = v ∧ ext hs.le v 0 = c ∧
        (∀ t ∈ Icc 0 s, HasDerivWithinAt (ext hs.le v) (f (ext hs.le v t)) (Icc 0 s) t) ∧
        ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 s) → x 0 = c →
          (∀ t ∈ Ioo 0 s, HasDerivAt x (f (x t)) t) → ∀ t ∈ Icc 0 s, x t = ext hs.le v t :=
  ⟨(example_6_3 hM hf hlip hs hsM).1, (example_6_3 hM hf hlip hs hsM).2.2⟩

/-- The pointwise bound behind Exercise 6.4(2)–(3): for `z ∈ [0, s]`,
`|Tⁿg(z) − Tⁿg̃(z)| ≤ Mⁿzⁿ/n! ‖g − g̃‖`. -/
theorem contraction_picard_iterate_pointwise (hM : 0 ≤ M) (hf : Continuous f)
    (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|) (hs : 0 ≤ s) (g g' : C(Icc 0 s, ℝ)) (n : ℕ) :
    ∀ z ∈ Icc 0 s, |ext hs ((picard hs hf c)^[n] g) z - ext hs ((picard hs hf c)^[n] g') z| ≤
      M ^ n * z ^ n / n.factorial * dist g g' := by
  induction n with
  | zero =>
    intro z hz
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, ext_of_mem hs _ hz]
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  | succ n ih =>
    intro z hz
    set u := (picard hs hf c)^[n] g
    set w := (picard hs hf c)^[n] g'
    set D := dist g g'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ext_of_mem hs _ hz,
      ext_of_mem hs _ hz, picard_apply, picard_apply, add_sub_add_left_eq_sub]
    have hint : ∀ v : C(Icc 0 s, ℝ), IntervalIntegrable (fun t => f (ext hs v t)) volume 0 z :=
      fun v => (hf.comp (continuous_ext hs v)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hint u) (hint w)]
    have hbound : ∀ᵐ t ∂volume, t ∈ Ioc 0 z →
        ‖f (ext hs u t) - f (ext hs w t)‖ ≤ M ^ (n + 1) * D / n.factorial * t ^ n := by
      refine Eventually.of_forall fun t ht => ?_
      have htS : t ∈ Icc 0 s := ⟨ht.1.le, ht.2.trans hz.2⟩
      rw [Real.norm_eq_abs]
      calc |f (ext hs u t) - f (ext hs w t)| ≤ M * |ext hs u t - ext hs w t| := hlip _ _
        _ ≤ M * (M ^ n * t ^ n / n.factorial * D) := mul_le_mul_of_nonneg_left (ih t htS) hM
        _ = M ^ (n + 1) * D / n.factorial * t ^ n := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le hz.1 hbound
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, integral_pow, Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Acemoglu, Exercise 6.4(3), MS p. 254: `‖Tⁿg − Tⁿg̃‖ ≤ Mⁿ sⁿ/n! ‖g − g̃‖` on `C[0, s]`, for
every `s ≥ 0` and `n`. -/
theorem exercise_6_4_3 (hM : 0 ≤ M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 ≤ s) (g g' : C(Icc 0 s, ℝ)) (n : ℕ) :
    dist ((picard hs hf c)^[n] g) ((picard hs hf c)^[n] g') ≤
      M ^ n * (s ^ n / n.factorial) * dist g g' := by
  refine (ContinuousMap.dist_le (by positivity)).2 fun z => ?_
  have h := contraction_picard_iterate_pointwise (c := c) hM hf hlip hs g g' n z z.2
  rw [ext_of_mem hs _ z.2, ext_of_mem hs _ z.2] at h
  rw [Real.dist_eq]
  refine h.trans ?_
  have hz : (z : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ z.2.1 z.2.2 n
  have hD : 0 ≤ dist g g' := dist_nonneg
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [mul_div_assoc]
  gcongr

/-- Acemoglu, Exercise 6.4(2), MS p. 254: `‖T²g − T²g̃‖ ≤ M² s²/2 ‖g − g̃‖`. -/
theorem exercise_6_4_2 (hM : 0 ≤ M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 ≤ s) (g g' : C(Icc 0 s, ℝ)) :
    dist ((picard hs hf c)^[2] g) ((picard hs hf c)^[2] g') ≤ M ^ 2 * (s ^ 2 / 2) * dist g g' := by
  have := exercise_6_4_3 (c := c) hM hf hlip hs g g' 2
  norm_num at this ⊢
  exact this

/-- Acemoglu, Exercise 6.4(4), MS p. 255: for every `s > 0` (no smallness condition), some
iterate `Tⁿ` is a contraction on `C[0, s]` (as `(sM)ⁿ/n! → 0`), so by Exercise 6.2 `T` has a
unique fixed point `x*`; it solves `ẋ = f(x)`, `x(0) = c` on `[0, s]`, and every solution
coincides with it. -/
theorem exercise_6_4_4 (hM : 0 < M) (hf : Continuous f) (hlip : ∀ a b, |f a - f b| ≤ M * |a - b|)
    (hs : 0 < s) :
    (∃ n : ℕ, ∃ β, definition_6_1 (picard hs.le hf c)^[n] β) ∧
      ∃ v : C(Icc 0 s, ℝ), picard hs.le hf c v = v ∧
        (∀ w, picard hs.le hf c w = w → w = v) ∧ ext hs.le v 0 = c ∧
        (∀ t ∈ Icc 0 s, HasDerivWithinAt (ext hs.le v) (f (ext hs.le v t)) (Icc 0 s) t) ∧
        ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 s) → x 0 = c →
          (∀ t ∈ Ioo 0 s, HasDerivAt x (f (x t)) t) → ∀ t ∈ Icc 0 s, x t = ext hs.le v t := by
  -- some iterate is a contraction
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (M * s)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  set β := max ((M * s) ^ n / n.factorial) (1 / 2)
  have hcon : definition_6_1 (picard hs.le hf c)^[n] β := by
    refine ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num), fun g g' => ?_⟩
    refine (exercise_6_4_3 hM.le hf hlip hs.le g g' n).trans
      (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [← mul_div_assoc, ← mul_pow]
    exact le_max_left _ _
  refine ⟨⟨n, β, hcon⟩, ?_⟩
  obtain ⟨v, hv, huniq, -⟩ := corollary_2 hcon
  -- on `[0, s]` the fixed point is its own Picard integral
  have hfix : EqOn (ext hs.le v) (picardFn hs.le f c v) (Icc 0 s) := fun t ht => by
    rw [ext_of_mem hs.le v ht]
    conv_lhs => rw [← hv]
    rfl
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  refine ⟨v, hv, huniq, ?_, fun t ht => ?_, fun x hxc hx0 hxd t ht => ?_⟩
  · rw [hfix h0, picardFn, intervalIntegral.integral_same, add_zero]
  · have hd : HasDerivAt (picardFn hs.le f c v) (f (ext hs.le v t)) t :=
      ((hf.comp (continuous_ext hs.le v)).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c
    exact hd.hasDerivWithinAt.congr hfix (hfix ht)
  · -- `x` restricted to `[0, s]` is a fixed point of `T`
    set xv : C(Icc 0 s, ℝ) :=
      ⟨fun u => x u, hxc.comp_continuous continuous_subtype_val fun u => u.2⟩
    have hxv : picard hs.le hf c xv = xv := by
      ext u
      rw [picard_apply]
      have hsub : Icc 0 (u : ℝ) ⊆ Icc 0 s := Icc_subset_Icc le_rfl u.2.2
      have hcongr : ∫ z in (0 : ℝ)..u, f (ext hs.le xv z) = ∫ z in (0 : ℝ)..u, f (x z) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [uIcc_of_le u.2.1] at hz
        simp only [ext_of_mem hs.le xv (hsub hz)]
        rfl
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.2.1 (hxc.mono hsub)
        (fun z hz => hxd z ⟨hz.1, hz.2.trans_le u.2.2⟩)
        ((hf.comp_continuousOn (hxc.mono hsub)).intervalIntegrable_of_Icc u.2.1)
      rw [hcongr, hftc, hx0]
      change c + (x u - c) = x u
      ring
    have := huniq xv hxv
    rw [ext_of_mem hs.le v ht, ← this]
    rfl

/-! ### Exercise 6.5: the implicit function theorem by a contraction -/

/-- Acemoglu, Exercise 6.5(1), MS p. 255: the operator `(Ty)(x) = y(x) − φ(y(x), x)/M` on
`C[a, b]`. -/
noncomputable def exercise_6_5_T {a b : ℝ} (φ : ℝ → Icc a b → ℝ)
    (hφ : Continuous fun p : ℝ × Icc a b => φ p.1 p.2) (M : ℝ) (y : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) :=
  ⟨fun x => y x - φ (y x) x / M, by
    have : Continuous fun x : Icc a b => φ (y x) x :=
      hφ.comp (y.continuous.prodMk continuous_id)
    fun_prop⟩

/-- Acemoglu, Exercise 6.5, corrected to `C[a, b]`, MS p. 255: let `φ` be continuous on
`ℝ × [a, b]`, differentiable in `y` with `0 < m ≤ ∂φ/∂y ≤ M`, `m < M`. Then `T` is a contraction
on `C[a, b]` with modulus `1 − m/M`, and there is exactly one continuous `y` with
`φ(y(x), x) = 0` for all `x ∈ [a, b]`. -/
theorem exercise_6_5 {a b m : ℝ} [Nonempty (Icc a b)] {φ : ℝ → Icc a b → ℝ}
    (hφ : Continuous fun p : ℝ × Icc a b => φ p.1 p.2) {φy : ℝ → Icc a b → ℝ}
    (hderiv : ∀ x y, HasDerivAt (fun y => φ y x) (φy y x) y)
    (hm : 0 < m) (hmM : m < M) (hbd : ∀ x y, m ≤ φy y x ∧ φy y x ≤ M) :
    definition_6_1 (exercise_6_5_T φ hφ M) (1 - m / M) ∧
      ∃! y : C(Icc a b, ℝ), ∀ x, φ (y x) x = 0 := by
  have hM : 0 < M := hm.trans hmM
  -- the scalar map `g(y) = y − φ(y, x)/M` has derivative in `[0, 1 − m/M]`
  have hlip : ∀ x y y', |(y - φ y x / M) - (y' - φ y' x / M)| ≤ (1 - m / M) * |y - y'| := by
    intro x
    set g : ℝ → ℝ := fun y => y - φ y x / M
    have hg : ∀ y, HasDerivAt g (1 - φy y x / M) y := fun y =>
      (hasDerivAt_id y).sub ((hderiv x y).div_const M)
    have hdiff : Differentiable ℝ g := fun y => (hg y).differentiableAt
    have hmono : Monotone g := monotone_of_deriv_nonneg hdiff fun y => by
      rw [(hg y).deriv, sub_nonneg, div_le_one hM]; exact (hbd x y).2
    have hup : ∀ y y', y' ≤ y → g y - g y' ≤ (1 - m / M) * (y - y') := fun y y' hyy =>
      image_sub_le_mul_sub_of_deriv_le hdiff (fun z => by
        rw [(hg z).deriv]
        have := (hbd x z).1
        have : m / M ≤ φy z x / M := div_le_div_of_nonneg_right this hM.le
        linarith) hyy
    intro y y'
    rcases le_total y' y with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (hmono h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact hup y y' h
    · rw [abs_of_nonpos (sub_nonpos.2 (hmono h)), abs_of_nonpos (sub_nonpos.2 h)]
      have := hup y' y h
      linarith
  have hβ0 : 0 < 1 - m / M := by rw [sub_pos, div_lt_one hM]; exact hmM
  have hβ1 : 1 - m / M < 1 := by have := div_pos hm hM; linarith
  have hcon : definition_6_1 (exercise_6_5_T φ hφ M) (1 - m / M) := by
    refine ⟨hβ0, hβ1, fun y y' => (ContinuousMap.dist_le (by positivity)).2 fun x => ?_⟩
    rw [Real.dist_eq]
    refine (hlip x (y x) (y' x)).trans (mul_le_mul_of_nonneg_left ?_ hβ0.le)
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x
  refine ⟨hcon, ?_⟩
  have hfixiff : ∀ y, exercise_6_5_T φ hφ M y = y ↔ ∀ x, φ (y x) x = 0 := fun y => by
    constructor
    · intro h x
      have := congrArg (fun F : C(Icc a b, ℝ) => F x) h
      simp only [exercise_6_5_T, ContinuousMap.coe_mk] at this
      have h2 : φ (y x) x / M = 0 := by linarith
      rwa [div_eq_zero_iff, or_iff_left hM.ne'] at h2
    · intro h
      ext x
      simp [exercise_6_5_T, h x]
  obtain ⟨y, hy, huniq⟩ := theorem_6_7 hcon
  exact ⟨y, (hfixiff y).1 hy, fun w hw => huniq w ((hfixiff w).2 hw)⟩

/-- Acemoglu, Exercise 6.5 **as printed** applies Theorem 6.7 to `C¹([a, b])` with the sup norm;
that space is not complete (SLP Exercise 3.7b): the contraction argument only produces a
continuous implicit function. -/
theorem exercise_6_5_printed_false {a b : ℝ} (hab : a < b) :
    ¬ IsCompleteFor fun F G : ckSub hab.le 1 => ‖F.1 0 - G.1 0‖ :=
  (ex_3_7b hab).1

end ContractionMapping

end Acemoglu.DynamicProgramming
