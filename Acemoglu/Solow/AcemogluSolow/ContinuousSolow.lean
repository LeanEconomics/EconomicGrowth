/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import Solow1956
import AcemogluSolow.ScalarStability

/-!
# The Solow model in continuous time (Acemoglu §§2.4–2.5)

Acemoglu, *Introduction to Modern Economic Growth*, §§2.4–2.5, MS pp. 55–65, and Exercises 2.3,
2.4, 2.11, 2.14(4), 2.15. The neoclassical technology is EconomicGrowth's `Technology f`
(intensive form, `f(0) = 0`).

* (2.31) `equation_2_31`; `k̇/k = K̇/K - n`: `section_2_4_growth_rate`; (2.32) `equation_2_32`;
  Definition 2.5 `definition_2_5` with instance `definition_2_5_instance`;
  (2.33) `equation_2_33`.
* Proposition 2.7: `proposition_2_7` (= `exercise_2_3`); with `f(0) > 0`:
  `proposition_2_7_f0_pos` (hypotheses hold for `ctSolow_f0_pos_instance`).
* Proposition 2.8: `proposition_2_8` (= `exercise_2_4`), `proposition_2_8_steady`.
* Proposition 2.9: `proposition_2_9`, `proposition_2_9_via_theorem_2_6` (Theorem 2.6 on `(0, ∞)`;
  `theorem_2_6_needs_restriction` records why), `proposition_2_9_f0_pos`.
* Proposition 2.10 (AK, continuous time): `proposition_2_10`, `proposition_2_10_solution`.
* Exercise 2.11 (Kaldor saving): `exercise_2_11`. Exercise 2.14(4) (no cycles in continuous time):
  `exercise_2_14_4`, `exercise_2_14_4_solow`. Exercise 2.15 and (2.39): `exercise_2_15`.
-/

namespace Acemoglu.Solow

open Filter Topology Set
open Solow1956.Neoclassical

section ContinuousTimeSolow

/-- Acemoglu, (2.31), MS p. 56: `L(t) = exp(n t) L(0)` grows at the constant rate `n`,
`L̇ = n L`. -/
theorem equation_2_31 (n L0 t : ℝ) :
    HasDerivAt (fun u => Real.exp (n * u) * L0) (n * (Real.exp (n * t) * L0)) t := by
  have := ((hasDerivAt_id t).const_mul n).exp.mul_const L0
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- Acemoglu, §2.4.2, MS p. 57: with `k = K/L` and `L̇/L = n`, `k̇/k = K̇/K - n`. -/
theorem section_2_4_growth_rate {K L : ℝ → ℝ} {K' n t : ℝ} (hK : 0 < K t) (hL : 0 < L t)
    (hK' : HasDerivAt K K' t) (hL' : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => K u / L u) (K t / L t * (K' / K t - n)) t := by
  refine (hK'.div hL' hL.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, (2.32), MS p. 57: from `K̇ = s F(K, L) - δ K`, `L̇ = n L` and constant returns
`F(K, L) = L f(K/L)`, the capital-labour ratio satisfies `k̇ = s f(k) - (n + δ) k`, i.e.
`k̇/k = s f(k)/k - (n + δ)`. Reuses EconomicGrowth's
`Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker` (with zero technical progress). -/
theorem equation_2_32 {K L f : ℝ → ℝ} {Y s δ n t : ℝ} (hL : 0 < L t) (hK : 0 < K t)
    (hK' : HasDerivAt K (s * Y - δ * K t) t) (hL' : HasDerivAt L (n * L t) t)
    (hY : Y = L t * f (K t / L t)) :
    HasDerivAt (fun u => K u / L u) (s * f (K t / L t) - (n + δ) * (K t / L t)) t ∧
      (s * f (K t / L t) - (n + δ) * (K t / L t)) / (K t / L t) =
        s * (f (K t / L t) / (K t / L t)) - (n + δ) := by
  have hL'' : HasDerivAt L ((n + 0) * L t) t := by simpa using hL'
  have h := Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker hL hK' hL'' hY
  have hk : 0 < K t / L t := div_pos hK hL
  refine ⟨h.congr_deriv (by ring), ?_⟩
  field_simp

/-- Acemoglu, Definition 2.5, MS p. 57: an equilibrium path of the continuous-time Solow model
with population growth `n` and no technical progress: `L` satisfies (2.31), `k = K/L` satisfies
(2.32) (written in intensive form with `f(k) = F(k, 1)`), `Y = F(K, L)`, `C = (1 - s) Y`, and the
factor prices are the marginal products `w = F_L`, `R = F_K`. -/
def definition_2_5 (F : ℝ → ℝ → ℝ) (s δ n : ℝ) (K L Y C w R : ℝ → ℝ) : Prop :=
  (∀ t, L t = Real.exp (n * t) * L 0) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun u => K u / L u)
      (s * F (K t / L t) 1 - (n + δ) * (K t / L t)) t) ∧
    ∀ t, 0 ≤ t → Y t = F (K t) (L t) ∧ C t = (1 - s) * Y t ∧
      w t = deriv (fun l => F (K t) l) (L t) ∧ R t = deriv (fun k => F k (L t)) (K t)

/-- Non-vacuity of Definition 2.5: with `F(K, L) = √(K L)`, `s = δ = 1/2`, `n = 0`, the constant
path `K = L = 1`, `Y = 1`, `C = 1/2`, `w = R = 1/2` is an equilibrium path. -/
theorem definition_2_5_instance :
    definition_2_5 (fun K L => Real.sqrt (K * L)) (1 / 2) (1 / 2) 0 (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) := by
  have hd : deriv Real.sqrt 1 = 1 / 2 := by
    rw [(Real.hasDerivAt_sqrt one_ne_zero).deriv]
    norm_num
  refine ⟨fun t => by simp, fun t _ => ?_, fun t _ => ⟨by simp, by norm_num, ?_, ?_⟩⟩
  · convert hasDerivAt_const t (1 : ℝ) using 1
    · funext u
      simp
    · norm_num
  · simp only [one_mul]
    rw [hd]
  · simp only [mul_one]
    rw [hd]

/-- Acemoglu, (2.33), MS p. 57: for `k > 0`, `k` is a steady state of (2.32) iff
`f(k)/k = (n + δ)/s`. -/
theorem equation_2_33 {f : ℝ → ℝ} {s n δ k : ℝ} (hs : 0 < s) (hk : 0 < k) :
    rate f s (n + δ) k = 0 ↔ f k / k = (n + δ) / s := by
  rw [div_eq_div_iff hk.ne' hs.ne']
  unfold rate
  constructor <;> intro h <;> linarith

/-- Acemoglu, Proposition 2.7, MS p. 58: under Assumptions 1–2 there is a unique steady state
`k* ∈ (0, ∞)` of (2.32), characterised by (2.33); then `y* = f(k*)`, `c* = (1 - s) f(k*)`, and
the constant path at `k*` solves (2.32). Reuses EconomicGrowth `existsUnique_steadyState`. The
zero stock is also stationary (`rate_zero`); see `theorem_2_6_needs_restriction`. -/
theorem proposition_2_7 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ} (hs : 0 < s)
    (hm : 0 < n + δ) :
    ∃! ks : ℝ, 0 < ks ∧ f ks / ks = (n + δ) / s ∧
      ∀ t, HasDerivAt (fun _ : ℝ => ks) (s * f ks - (n + δ) * ks) t := by
  obtain ⟨ks, ⟨hks, he⟩, hu⟩ := existsUnique_steadyState h hs hm
  refine ⟨ks, ⟨hks, (equation_2_33 hs hks).mp he, fun t => ?_⟩, fun y hy => ?_⟩
  · have : s * f ks - (n + δ) * ks = 0 := he
    rw [this]
    exact hasDerivAt_const t ks
  · exact hu y ⟨hy.1, (equation_2_33 hs hy.1).mpr hy.2.1⟩

/-- Acemoglu, Exercise 2.3, MS p. 80: proof of Proposition 2.7. -/
theorem exercise_2_3 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ} (hs : 0 < s)
    (hm : 0 < n + δ) :
    ∃! ks : ℝ, 0 < ks ∧ f ks / ks = (n + δ) / s ∧
      ∀ t, HasDerivAt (fun _ : ℝ => ks) (s * f ks - (n + δ) * ks) t :=
  proposition_2_7 h hs hm

/-- Strict concavity of `f` makes `s f(k) - m k` strictly concave on `[0, ∞)`. -/
theorem ctSolow_comb {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f) {s m p q a b : ℝ}
    (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * rate f s m p + b * rate f s m q < rate f s m (a * p + b * q) := by
  have h := hconc.2 (mem_Ici.mpr hp) (mem_Ici.mpr hq) hpq ha hb hab
  simp only [smul_eq_mul] at h
  have h2 := mul_lt_mul_of_pos_left h hs
  unfold rate
  calc a * (s * f p - m * p) + b * (s * f q - m * q)
      = s * (a * f p + b * f q) - m * (a * p + b * q) := by ring
    _ < s * f (a * p + b * q) - m * (a * p + b * q) := by linarith

/-- Under `f(0) > 0` and strict concavity: `s f(k) - m k > 0` below a positive zero `k*` and
`< 0` above it (on `[0, ∞)`). -/
theorem ctSolow_sign_of_f0_pos {f : ℝ → ℝ} (h0 : 0 < f 0) (hconc : StrictConcaveOn ℝ (Ici 0) f)
    {s m ks : ℝ} (hs : 0 < s) (hks : 0 < ks) (hzero : rate f s m ks = 0) :
    (∀ y, 0 ≤ y → y < ks → 0 < rate f s m y) ∧ (∀ y, ks < y → rate f s m y < 0) := by
  have hr0 : rate f s m 0 = s * f 0 := by simp [rate]
  have hr0pos : 0 < rate f s m 0 := by rw [hr0]; positivity
  constructor
  · intro y hy hlt
    rcases hy.eq_or_lt with he | hpos
    · rw [← he]
      exact hr0pos
    · have hb : 0 < y / ks := div_pos hpos hks
      have hb1 : y / ks < 1 := (div_lt_one hks).mpr hlt
      have hc := ctSolow_comb hconc (m := m) hs le_rfl hks.le hks.ne (a := 1 - y / ks)
        (b := y / ks) (by linarith) hb (by ring)
      have he : (1 - y / ks) * 0 + y / ks * ks = y := by field_simp; ring
      rw [he, hzero, mul_zero, add_zero] at hc
      have := mul_pos (show (0 : ℝ) < 1 - y / ks by linarith) hr0pos
      linarith
  · intro y hlt
    have hy : 0 < y := hks.trans hlt
    have hb : 0 < ks / y := div_pos hks hy
    have hb1 : ks / y < 1 := (div_lt_one hy).mpr hlt
    have hc := ctSolow_comb hconc (m := m) hs le_rfl hy.le hy.ne (a := 1 - ks / y)
      (b := ks / y) (by linarith) hb (by ring)
    have he : (1 - ks / y) * 0 + ks / y * y = ks := by field_simp; ring
    rw [he, hzero] at hc
    have h1 := mul_pos (show (0 : ℝ) < 1 - ks / y by linarith) hr0pos
    by_contra hge
    push Not at hge
    have := mul_nonneg hb.le hge
    linarith

/-- Acemoglu, Proposition 2.7 when `f(0) > 0` (allowed by the book, Fig. 2.3, but excluded by
EconomicGrowth's `Technology`, which has `f(0) = 0`): with `f` continuous on `[0, ∞)`, strictly
concave, differentiable on `(0, ∞)` and `f'(k) → 0` as `k → ∞`, there is exactly one steady
state in `[0, ∞)`, and it is positive (zero is not stationary). -/
theorem proposition_2_7_f0_pos {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : 0 < f 0)
    (hconc : StrictConcaveOn ℝ (Ici 0) f) (hd : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hinf : Tendsto (deriv f) atTop (𝓝 0)) {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    ∃! ks : ℝ, 0 ≤ ks ∧ rate f s m ks = 0 := by
  have hr0 : rate f s m 0 = s * f 0 := by simp [rate]
  have hr0pos : 0 < rate f s m 0 := by rw [hr0]; positivity
  -- a large stock with negative net investment
  obtain ⟨a, ha, hfa⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hinf.eventually (gt_mem_nhds (show (0 : ℝ) < m / (2 * s) by positivity)))).exists
  set K := a + 1 + 2 * s * |f a| / m with hK
  have haK : a < K := by
    have : 0 ≤ 2 * s * |f a| / m := by positivity
    linarith
  have hKpos : 0 < K := ha.trans haK
  have hslope := hconc.concaveOn.slope_le_of_hasDerivAt (mem_Ici.mpr ha.le)
    (mem_Ici.mpr hKpos.le) haK (hd a ha).hasDerivAt
  rw [slope_def_field] at hslope
  have htan : f K - f a ≤ deriv f a * (K - a) := (div_le_iff₀ (sub_pos.mpr haK)).mp hslope
  have hrK : rate f s m K < 0 := by
    have h1 : s * deriv f a < m / 2 := by
      have := mul_lt_mul_of_pos_left hfa hs
      rwa [mul_div_assoc', mul_comm s m, mul_div_mul_right _ _ hs.ne'] at this
    have h2 : s * (deriv f a * (K - a)) ≤ m / 2 * (K - a) := by
      have := mul_le_mul_of_nonneg_right h1.le (sub_pos.mpr haK).le
      linarith
    have h3 : 2 * s * |f a| / m * m = 2 * s * |f a| := div_mul_cancel₀ _ hm.ne'
    unfold rate
    nlinarith [le_abs_self (f a), mul_le_mul_of_nonneg_left htan hs.le]
  have hcont : ContinuousOn (rate f s m) (Icc 0 K) :=
    ((hc.mono Icc_subset_Ici_self).const_smul s).sub (continuousOn_id.const_smul m)
  obtain ⟨ks, hks, hzero⟩ := intermediate_value_Icc' hKpos.le hcont ⟨hrK.le, hr0pos.le⟩
  refine ⟨ks, ⟨hks.1, hzero⟩, fun y hy => ?_⟩
  have hkspos : 0 < ks := by
    rcases hks.1.eq_or_lt with he | hlt
    · rw [← he] at hzero
      linarith
    · exact hlt
  obtain ⟨hbelow, habove⟩ := ctSolow_sign_of_f0_pos h0 hconc hs hkspos hzero
  rcases lt_trichotomy y ks with hlt | heq | hgt
  · exact absurd hy.2 (hbelow y hy.1 hlt).ne'
  · exact heq
  · exact absurd hy.2 (habove y hgt).ne

/-- Non-vacuity of the `f(0) > 0` hypotheses: `f(k) = f₀(k) + c` with `f₀` neoclassical and
`c > 0` (e.g. `√k + 1`) satisfies them. -/
theorem ctSolow_f0_pos_instance {f₀ : ℝ → ℝ} (h : Technology f₀) {c : ℝ}
    (hc : 0 < c) :
    ContinuousOn (fun k => f₀ k + c) (Ici 0) ∧ 0 < f₀ 0 + c ∧
      StrictConcaveOn ℝ (Ici 0) (fun k => f₀ k + c) ∧
      (∀ k, 0 < k → DifferentiableAt ℝ (fun k => f₀ k + c) k) ∧
      Tendsto (deriv fun k => f₀ k + c) atTop (𝓝 0) := by
  refine ⟨h.continuous.add continuousOn_const, by rw [h.zero]; linarith, ?_,
    fun k hk => (h.differentiable k hk).add_const c, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h.concave.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    nlinarith
  · have : deriv (fun k => f₀ k + c) = deriv f₀ := by
      funext k
      exact deriv_add_const c
    rw [this]
    exact h.inada_top

/-- Acemoglu, Proposition 2.8, MS p. 59: with `f = a f̃` the steady state is
`k*(a, s, δ, n) = steadyCapital f̃ (s a) (δ + n)` (`proposition_2_8_steady`), and `k*` and `y*` rise
with `a` and `s` and fall with `δ` and `n`. Reuses EconomicGrowth `acemoglu_capital_partials` and
`acemoglu_output_partials`. -/
theorem proposition_2_8 {ft : ℝ → ℝ} (h : Technology ft) {a s δ n : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hm : 0 < δ + n) :
    (0 < deriv (fun a => steadyCapital h (s * a) (δ + n)) a ∧
      0 < deriv (fun z => steadyCapital h (z * a) (δ + n)) s ∧
      deriv (fun z => steadyCapital h (s * a) (z + n)) δ < 0 ∧
      deriv (fun z => steadyCapital h (s * a) (δ + z)) n < 0) ∧
    (0 < deriv (fun a => a * ft (steadyCapital h (s * a) (δ + n))) a ∧
      0 < deriv (fun z => a * ft (steadyCapital h (z * a) (δ + n))) s ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (z + n))) δ < 0 ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (δ + z))) n < 0) :=
  ⟨acemoglu_capital_partials h ha hs hm, acemoglu_output_partials h ha hs hm⟩

/-- The comparative-statics object of Proposition 2.8 is the steady state of `f = a f̃`:
`s a f̃(k*) = (n + δ) k*`. -/
theorem proposition_2_8_steady {ft : ℝ → ℝ} (h : Technology ft) {a s δ n : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hm : 0 < δ + n) :
    0 < steadyCapital h (s * a) (δ + n) ∧
      s * (a * ft (steadyCapital h (s * a) (δ + n))) -
        (n + δ) * steadyCapital h (s * a) (δ + n) = 0 := by
  obtain ⟨hk, he⟩ := steadyCapital_spec h (mul_pos hs ha) hm
  refine ⟨hk, ?_⟩
  unfold rate at he
  linarith

/-- Acemoglu, Exercise 2.4, MS p. 80: proof of Proposition 2.8. -/
theorem exercise_2_4 {ft : ℝ → ℝ} (h : Technology ft) {a s δ n : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hm : 0 < δ + n) :
    (0 < deriv (fun a => steadyCapital h (s * a) (δ + n)) a ∧
      0 < deriv (fun z => steadyCapital h (z * a) (δ + n)) s ∧
      deriv (fun z => steadyCapital h (s * a) (z + n)) δ < 0 ∧
      deriv (fun z => steadyCapital h (s * a) (δ + z)) n < 0) ∧
    (0 < deriv (fun a => a * ft (steadyCapital h (s * a) (δ + n))) a ∧
      0 < deriv (fun z => a * ft (steadyCapital h (z * a) (δ + n))) s ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (z + n))) δ < 0 ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (δ + z))) n < 0) :=
  proposition_2_8 h ha hs hm

/-- Acemoglu, Theorem 2.6 / Proposition 2.9, MS p. 60 (printed gap): the book applies Theorem 2.6
(a function on `ℝ` with a *unique* zero) to `g(k) = s f(k) - (n + δ) k`, which has two zeros on
`[0, ∞)` when `f(0) = 0`: `0` and `k*`. Theorem 2.6 must be applied on `(0, ∞)`
(`theorem_2_6_on`, used in `proposition_2_9_via_theorem_2_6`). -/
theorem theorem_2_6_needs_restriction {f : ℝ → ℝ} (h : Technology f) {s m : ℝ} (hs : 0 < s)
    (hm : 0 < m) :
    rate f s m 0 = 0 ∧ rate f s m (steadyCapital h s m) = 0 ∧ steadyCapital h s m ≠ 0 :=
  ⟨rate_zero h s m, (steadyCapital_spec h hs hm).2, (steadyCapital_spec h hs hm).1.ne'⟩

/-- Acemoglu, Proposition 2.9, MS p. 60: under Assumptions 1–2 every solution of (2.32) from
`k(0) > 0` converges to `k*`. Reuses EconomicGrowth `every_path_converges`. -/
theorem proposition_2_9 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ} (hs : 0 < s)
    (hm : 0 < n + δ) {k : ℝ → ℝ} (h0 : 0 < k 0) (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (n + δ) * k t) t) :
    Tendsto k atTop (𝓝 (steadyCapital h s (n + δ))) :=
  every_path_converges h hs hm h0 hk hd

/-- Acemoglu, Proposition 2.9 by the book's route: Theorem 2.6 applied on `(0, ∞)`
(`theorem_2_6_on`), with the signs of `s f(k) - (n + δ) k` around `k*` (EconomicGrowth
`rate_pos_below`, `rate_neg_above`) and positivity of paths (`capital_positive`). -/
theorem proposition_2_9_via_theorem_2_6 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ}
    (hs : 0 < s) (hm : 0 < n + δ) {k : ℝ → ℝ} (h0 : 0 < k 0) (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (n + δ) * k t) t) :
    Tendsto k atTop (𝓝 (steadyCapital h s (n + δ))) := by
  obtain ⟨hks, he⟩ := steadyCapital_spec h hs hm
  have hcont : ContinuousOn (rate f s (n + δ)) (Ioi 0) := fun y hy =>
    (rate_hasDerivAt h s (n + δ) hy).continuousAt.continuousWithinAt
  exact theorem_2_6_on (S := Ioi 0) ordConnected_Ioi hks hcont
    (fun y hy hlt => rate_pos_below h hs hy hlt he)
    (fun y _ hlt => rate_neg_above h hs hks hlt he)
    (fun t ht => capital_positive h hs.le h0 hk hd ht) hd

/-- Acemoglu, Proposition 2.9 when `f(0) > 0` (hypotheses of `proposition_2_7_f0_pos`): every
nonnegative solution of `k̇ = s f(k) - m k`, including one starting from `k(0) = 0`, converges
to the unique steady state `k*`. -/
theorem proposition_2_9_f0_pos {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : 0 < f 0)
    (hconc : StrictConcaveOn ℝ (Ici 0) f) {s m ks : ℝ} (hs : 0 < s) (hks : 0 ≤ ks)
    (hzero : rate f s m ks = 0) {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (rate f s m (k t)) t) :
    Tendsto k atTop (𝓝 ks) := by
  have hkspos : 0 < ks := by
    rcases hks.eq_or_lt with he | hlt
    · rw [← he] at hzero
      have : rate f s m 0 = s * f 0 := by simp [rate]
      rw [this] at hzero
      have : 0 < s * f 0 := by positivity
      linarith
    · exact hlt
  obtain ⟨hbelow, habove⟩ := ctSolow_sign_of_f0_pos h0 hconc hs hkspos hzero
  have hcont : ContinuousOn (rate f s m) (Ici 0) :=
    (hc.const_smul s).sub (continuousOn_id.const_smul m)
  exact theorem_2_6_on (S := Ici 0) ordConnected_Ici hks hcont
    (fun y hy hlt => hbelow y hy hlt) (fun y _ hlt => habove y hlt) hk hd

/-- Solutions of `ẋ = a x` on `[0, ∞)` are `x(t) = e^{a t} x(0)`. -/
theorem ctSolow_linear_solution {a : ℝ} {x : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (a * x t) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (a * t) * x 0 := by
  set w := fun u => x u * Real.exp (-(a * u)) with hw
  have hwd : ∀ u, 0 ≤ u → HasDerivAt w 0 u := by
    intro u hu
    have h1 := ((hasDerivAt_id u).const_mul a).neg.exp
    refine ((hd u hu).mul h1).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hconst := constant_of_has_deriv_right_zero (f := w) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun u hu => hwd u hu.1)
    (fun u hu => (hwd u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [w, mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
  have he : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc x t = x t * (Real.exp (-(a * t)) * Real.exp (a * t)) := by rw [mul_comm (Real.exp _), he,
        mul_one]
    _ = Real.exp (a * t) * x 0 := by rw [← mul_assoc, hconst, mul_comm]

/-- Acemoglu, Proposition 2.10, MS p. 64 (AK model `F = A K`, in continuous time): every solution
of `k̇ = s A k - (δ + n) k` is `k(t) = e^{(sA - δ - n) t} k(0)`, output per worker is
`y(t) = e^{(sA - δ - n) t} A k(0)`, both grow at the rate `sA - δ - n` for all `t ≥ 0`, and with
`sA - δ - n > 0` and `k(0) > 0` capital per worker grows without bound (sustained growth). -/
theorem proposition_2_10 {s A δ n : ℝ} (hg : 0 < s * A - δ - n) {k : ℝ → ℝ} (hk0 : 0 < k 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * (A * k t) - (δ + n) * k t) t) :
    (∀ t, 0 ≤ t → k t = Real.exp ((s * A - δ - n) * t) * k 0 ∧
      A * k t = Real.exp ((s * A - δ - n) * t) * (A * k 0)) ∧
    (∀ t, 0 ≤ t → deriv k t / k t = s * A - δ - n) ∧ Tendsto k atTop atTop := by
  have hd' : ∀ t, 0 ≤ t → HasDerivAt k ((s * A - δ - n) * k t) t :=
    fun t ht => (hd t ht).congr_deriv (by ring)
  have hsol := fun t (ht : 0 ≤ t) => ctSolow_linear_solution hd' ht
  refine ⟨fun t ht => ⟨hsol t ht, by rw [hsol t ht]; ring⟩, fun t ht => ?_, ?_⟩
  · have hkt : 0 < k t := by rw [hsol t ht]; positivity
    rw [(hd' t ht).deriv]
    field_simp
  · have h1 : Tendsto (fun t => Real.exp ((s * A - δ - n) * t) * k 0) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)).atTop_mul_const hk0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hsol t ht).symm

/-- The AK path of Proposition 2.10 exists: `k(t) = e^{(sA - δ - n) t} k(0)` solves the law of
motion. -/
theorem proposition_2_10_solution (s A δ n k0 t : ℝ) :
    HasDerivAt (fun t => Real.exp ((s * A - δ - n) * t) * k0)
      (s * (A * (Real.exp ((s * A - δ - n) * t) * k0)) -
        (δ + n) * (Real.exp ((s * A - δ - n) * t) * k0)) t := by
  have := (((hasDerivAt_id t).const_mul (s * A - δ - n)).exp).mul_const k0
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- Acemoglu, Exercise 2.15, MS p. 83, and (2.39): `F = A_K K + A_L L`, no population growth,
`k̇ = s (A_K k + A_L) - δ k`. If `s A_K < δ` capital per worker converges to
`s A_L / (δ - s A_K)`; if `s A_K > δ` (and `k(0) ≥ 0`, `A_K, A_L > 0`, `s > 0`) it grows without
bound, its growth rate tends to `s A_K - δ`, and the labour share `A_L / (A_K k + A_L)` tends to
`0`. -/
theorem exercise_2_15 {s δ AK AL : ℝ} {k : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * (AK * k t + AL) - δ * k t) t) :
    (s * AK - δ < 0 → Tendsto k atTop (𝓝 (s * AL / (δ - s * AK)))) ∧
      (0 < s * AK - δ → 0 ≤ k 0 → 0 < s → 0 < AK → 0 < AL →
        Tendsto k atTop atTop ∧
          Tendsto (fun t => (s * (AK * k t + AL) - δ * k t) / k t) atTop (𝓝 (s * AK - δ)) ∧
          Tendsto (fun t => AL / (AK * k t + AL)) atTop (𝓝 0)) := by
  set a := s * AK - δ with ha
  set b := s * AL with hb
  have hsol : a ≠ 0 → ∀ t, 0 ≤ t → k t = -b / a + Real.exp (a * t) * (k 0 + b / a) := by
    intro ha0 t ht
    have hy : ∀ u, 0 ≤ u → HasDerivAt (fun u => k u + b / a) (a * (k u + b / a)) u := by
      intro u hu
      refine ((hd u hu).add_const (b / a)).congr_deriv ?_
      field_simp
      ring
    have := ctSolow_linear_solution hy ht
    rw [neg_div]
    linarith
  constructor
  · intro hneg
    have hlim : Tendsto (fun t => -b / a + Real.exp (a * t) * (k 0 + b / a)) atTop
        (𝓝 (-b / a)) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const (k 0 + b / a)
      have := h1.const_add (-b / a)
      simpa using this
    have he : -b / a = s * AL / (δ - s * AK) := by
      rw [hb, ha, neg_div, ← div_neg]
      congr 1
      ring
    rw [← he]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hsol hneg.ne t ht).symm
  · intro hpos hk0 hs hAK hAL
    have hbpos : 0 < b := mul_pos hs hAL
    have hc : 0 < k 0 + b / a := by
      have := div_pos hbpos hpos
      linarith
    have hk : Tendsto k atTop atTop := by
      have h1 : Tendsto (fun t => Real.exp (a * t) * (k 0 + b / a)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)).atTop_mul_const hc
      refine (tendsto_atTop_add_const_left _ (-b / a) h1).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hsol hpos.ne' t ht).symm
    refine ⟨hk, ?_, ?_⟩
    · have hinv : Tendsto (fun t => b / k t) atTop (𝓝 0) := hk.const_div_atTop b
      have := hinv.const_add a
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [hk.eventually_gt_atTop 0] with t ht
      field_simp
      ring
    · have hden : Tendsto (fun t => AK * k t + AL) atTop atTop :=
        tendsto_atTop_add_const_right _ AL (hk.const_mul_atTop hAK)
      exact hden.const_div_atTop AL

/-- Acemoglu, Exercise 2.11, MS p. 82 (Kaldor saving: capitalists save `s_K` of capital income,
workers consume): `k̇ = s_K f'(k) k - (n + δ) k`. (1) There is a unique positive steady state, with
`f'(k*) = (n + δ)/s_K`, and every positive solution converges to it; (2) relative to the golden rule
stock `f'(k_gold) = n + δ`, `k* < k_gold` iff `s_K < 1` and `k* = k_gold` iff `s_K = 1`.
Positivity of the path is assumed (capital per worker is positive). -/
theorem exercise_2_11 {f : ℝ → ℝ} (h : Technology f) {sK n δ : ℝ} (hs : 0 < sK)
    (hm : 0 < n + δ) :
    ∃ ks : ℝ, 0 < ks ∧ deriv f ks = (n + δ) / sK ∧
      (∀ k, 0 < k → deriv f k = (n + δ) / sK → k = ks) ∧
      (∀ k : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < k t) →
        (∀ t, 0 ≤ t → HasDerivAt k (sK * deriv f (k t) * k t - (n + δ) * k t) t) →
        Tendsto k atTop (𝓝 ks)) ∧
      ∀ kg, 0 < kg → deriv f kg = n + δ → (ks < kg ↔ sK < 1) ∧ (ks = kg ↔ sK = 1) := by
  set c := (n + δ) / sK with hc
  have hcpos : 0 < c := div_pos hm hs
  have hz : ∀ᶠ k : ℝ in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
  obtain ⟨a, ha, hfa⟩ := (hz.and (h.inada_zero.eventually_gt_atTop c)).exists
  obtain ⟨b, hb, hfb⟩ := ((eventually_gt_atTop a).and
    (h.inada_top.eventually (gt_mem_nhds hcpos))).exists
  have hcont : ContinuousOn (deriv f) (Icc a b) :=
    h.derivative_continuous.mono fun y hy => (mem_Ioi.mp ha).trans_le hy.1
  obtain ⟨ks, hks, hfks⟩ := intermediate_value_Icc' hb.le hcont ⟨hfb.le, hfa.le⟩
  have hkspos : 0 < ks := (mem_Ioi.mp ha).trans_le hks.1
  have hanti := h.marginal_strictAnti
  have huniq : ∀ k, 0 < k → deriv f k = c → k = ks := fun k hk hfk =>
    hanti.injOn hk hkspos (hfk.trans hfks.symm)
  refine ⟨ks, hkspos, hfks, huniq, fun k hkpos hd => ?_, fun kg hkg hfkg => ?_⟩
  · have hgc : ContinuousOn (fun y => sK * deriv f y * y - (n + δ) * y) (Ioi 0) :=
      ((continuousOn_const.mul h.derivative_continuous).mul continuousOn_id).sub
        (continuousOn_const.mul continuousOn_id)
    have hsc : sK * c = n + δ := by rw [hc]; field_simp
    refine theorem_2_6_on (S := Ioi 0) ordConnected_Ioi hkspos hgc (fun y hy hlt => ?_)
      (fun y hy hlt => ?_) hkpos hd
    · have hfy : c < deriv f y := hfks ▸ hanti hy hkspos hlt
      have : 0 < sK * deriv f y - (n + δ) := by
        have := mul_lt_mul_of_pos_left hfy hs
        linarith
      have hy' : 0 < y := hy
      nlinarith
    · have hfy : deriv f y < c := hfks ▸ hanti hkspos (hkspos.trans hlt) hlt
      have : sK * deriv f y - (n + δ) < 0 := by
        have := mul_lt_mul_of_pos_left hfy hs
        linarith
      have hy' : 0 < y := hkspos.trans hlt
      nlinarith
  · have hiff : c > n + δ ↔ sK < 1 := by
      rw [hc, gt_iff_lt, lt_div_iff₀ hs]
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        nlinarith
      · intro h1
        nlinarith
    have hiff2 : c = n + δ ↔ sK = 1 := by
      rw [hc, div_eq_iff hs.ne']
      constructor
      · intro h1
        have : (n + δ) * (1 - sK) = 0 := by linarith
        rcases mul_eq_zero.mp this with h2 | h2
        · linarith
        · linarith
      · intro h1
        rw [h1, mul_one]
    constructor
    · rw [← hiff, ← hfks, ← hfkg, gt_iff_lt]
      exact (StrictAntiOn.lt_iff_gt h.marginal_strictAnti (mem_Ioi.mpr hkg)
        (mem_Ioi.mpr hkspos)).symm
    · rw [← hiff2, ← hfks, ← hfkg]
      exact ⟨fun h1 => by rw [h1], fun h1 => hanti.injOn hkspos hkg h1⟩

/-- Acemoglu, Exercise 2.14(4), MS p. 83: in continuous time there are no cycles: for continuous
`g`, a solution of `ẋ = g(x)` with `x(T) = x(0)`, `T > 0`, is constant on `[0, T]`. (Along a
solution, `Φ(x(t))` with `Φ' = g` has derivative `ẋ² ≥ 0`.) -/
theorem exercise_2_14_4 {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) (hper : x T = x 0) :
    ∀ t ∈ Icc 0 T, x t = x 0 := by
  set Φ := fun y => ∫ u in (0 : ℝ)..y, g u with hΦ
  have hΦd : ∀ y, HasDerivAt Φ (g y) y := fun y => (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
  set P := fun t => Φ (x t) with hP
  have hPd : ∀ t, 0 ≤ t → HasDerivAt P (g (x t) * g (x t)) t :=
    fun t ht => (hΦd (x t)).comp t (hd t ht)
  have hmono : MonotoneOn P (Ici 0) :=
    scalarStab_monotoneOn hPd fun t _ => mul_self_nonneg _
  have hconst : ∀ t ∈ Icc 0 T, P t = P 0 := by
    intro t ht
    have h1 := hmono self_mem_Ici (mem_Ici.mpr ht.1) ht.1
    have h2 := hmono (mem_Ici.mpr ht.1) (mem_Ici.mpr hT.le) ht.2
    have h3 : P T = P 0 := by simp [P, hper]
    linarith
  have hzero : ∀ t ∈ Ioo 0 T, g (x t) = 0 := by
    intro t ht
    have hloc : HasDerivAt P 0 t := by
      refine (hasDerivAt_const t (P 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact hconst u (Ioo_subset_Icc_self hu)
    have := (hPd t ht.1.le).unique hloc
    exact mul_self_eq_zero.mp this
  intro t ht
  rcases ht.1.eq_or_lt with he | htpos
  · rw [← he]
  · obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope x (fun u => g (x u)) htpos
      (HasDerivAt.continuousOn fun u hu => hd u hu.1) (fun u hu => hd u hu.1.le)
    rw [hzero c ⟨hc.1, hc.2.trans_le ht.2⟩, sub_zero, eq_comm, div_eq_zero_iff] at hcv
    rcases hcv with h1 | h1
    · linarith [sub_eq_zero.mp h1]
    · linarith

/-- Exercise 2.14(4) for the Solow equation: with any continuous (possibly non-neoclassical)
production function, `k̇ = s f(k) - (n + δ) k` has no nonconstant periodic solution. -/
theorem exercise_2_14_4_solow {f : ℝ → ℝ} (hf : Continuous f) (s n δ : ℝ) {k : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (n + δ) * k t) t)
    (hper : k T = k 0) : ∀ t ∈ Icc 0 T, k t = k 0 :=
  exercise_2_14_4 (g := fun y => s * f y - (n + δ) * y)
    ((continuous_const.mul hf).sub (continuous_const.mul continuous_id)) hT hd hper

end ContinuousTimeSolow

end Acemoglu.Solow
