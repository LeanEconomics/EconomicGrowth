/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.FirstVariation

/-! # Variational necessary conditions (Acemoglu, §7.1)

Acemoglu, *Introduction to Modern Economic Growth*, §7.1 (MS pp. 260–267).

* (7.1)–(7.3): `finiteHorizon_W`, `finiteHorizon_Admissible` (free terminal state), the
  fixed-endpoint class `finiteHorizon_AdmissibleFixed` ((7.11)).
* (7.6)–(7.7) and the integration by parts after (7.7): `equation_7_6`, `equation_7_7`.
* Theorem 7.1 (free endpoint, interior continuous control): `theorem_7_1`, proved in full by the
  first variation (`variational_first_variation`), a costate solving (7.10) with `λ(t₁) = 0`,
  integration by parts and the choice `η = f_y + λ g_y`. The book's interiority hypothesis is
  pointwise; the variation needs a uniform margin `ball (ŷ(t)) r ⊆ Y(t)`, and with a merely
  pointwise interior the theorem is false: `theorem_7_1_printed_false`.
* Counterexample machinery: `variational_oddDyadic_unique`, `variational_dyadicBound`,
  `variational_thomaeY` (open convex control sets containing `0` whose bound has `liminf 0`
  everywhere), `variational_thomaeY_nonpos`; the printed statement `theorem_7_1_printed`.
* Exercise 7.1 (in `Examples`): `exercise_7_1`, `exercise_7_1_printed_false`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section NecessaryConditions

/-- Acemoglu, (7.1), MS p. 260: the objective `W(x, y) = ∫_0^{t₁} f(t, x(t), y(t)) dt`. -/
noncomputable def finiteHorizon_W {E F : Type*} (f : ℝ → E → F → ℝ) (t1 : ℝ) (x : ℝ → E)
    (y : ℝ → F) : ℝ :=
  ∫ t in (0 : ℝ)..t1, f t (x t) (y t)

/-- Acemoglu, (7.2)–(7.3), MS p. 260 (and (7.22)–(7.23), MS p. 272, for vector states and
controls): an admissible pair with free terminal state: `x(0) = x₀`, `ẋ = g(t, x, y)` on
`[0, t₁]` (one-sided at the endpoints) and `y(t) ∈ Y(t)`. -/
def finiteHorizon_Admissible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 : E) (t1 : ℝ) (x : ℝ → E) (y : ℝ → F) : Prop :=
  x 0 = x0 ∧ (∀ t ∈ Icc 0 t1, HasDerivWithinAt x (g t (x t) (y t)) (Icc 0 t1) t) ∧
    ∀ t ∈ Icc 0 t1, y t ∈ Y t

/-- Acemoglu, (7.11), MS p. 264: an admissible pair with fixed terminal state `x(t₁) = x₁`. -/
def finiteHorizon_AdmissibleFixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 x1 : E) (t1 : ℝ) (x : ℝ → E) (y : ℝ → F) : Prop :=
  finiteHorizon_Admissible g Y x0 t1 x y ∧ x t1 = x1

/-- Acemoglu, (7.6), MS p. 262: along an admissible pair, `∫ λ (g − ẋ) = 0` for every `λ`. -/
theorem equation_7_6 {g : ℝ → ℝ → ℝ → ℝ} {t1 : ℝ} {x y : ℝ → ℝ} (ht1 : 0 ≤ t1)
    (lam xdot : ℝ → ℝ) (hxdot : ∀ t ∈ Icc 0 t1, xdot t = g t (x t) (y t)) :
    ∫ t in (0 : ℝ)..t1, lam t * (g t (x t) (y t) - xdot t) = 0 := by
  refine (intervalIntegral.integral_congr fun t htt => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le ht1] at htt
  simp [hxdot t htt]

/-- Acemoglu, (7.7) and the integration by parts after it, MS p. 263: for an admissible pair with
continuous control and any `C¹` function `λ`,
`W = ∫_0^{t₁} [f + λ g + λ̇ x] dt − λ(t₁) x(t₁) + λ(0) x₀`. -/
theorem equation_7_7 {f g : ℝ → ℝ → ℝ → ℝ}
    (hfc : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hgc : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) {Y : ℝ → Set ℝ} {x0 t1 : ℝ}
    (ht1 : 0 ≤ t1) {x y : ℝ → ℝ} (h : finiteHorizon_Admissible g Y x0 t1 x y)
    (hy : ContinuousOn y (Icc 0 t1)) {lam lam' : ℝ → ℝ} (hlam : ∀ t, HasDerivAt lam (lam' t) t)
    (hlam' : Continuous lam') :
    finiteHorizon_W f t1 x y =
      (∫ t in (0 : ℝ)..t1, (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t)) -
        lam t1 * x t1 + lam 0 * x0 := by
  obtain ⟨hx0, hxd, -⟩ := h
  have hxc : ContinuousOn x (Icc 0 t1) := fun t ht => (hxd t ht).continuousWithinAt
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hlam t).continuousAt
  have hF := variational_continuousOn_comp hfc hxc hy
  have hG := variational_continuousOn_comp hgc hxc hy
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 t1) → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1
  have hD : ∫ t in (0 : ℝ)..t1, (lam t * g t (x t) (y t) + lam' t * x t) =
      lam t1 * x t1 - lam 0 * x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht1
      (hlc.continuousOn.mul hxc) (fun t ht => ?_)
      (hI ((hlc.continuousOn.mul hG).add (hlam'.continuousOn.mul hxc)))
    have hxa : HasDerivAt x (g t (x t) (y t)) t :=
      (hxd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ((hlam t).mul hxa).hasDerivWithinAt.congr_deriv (by ring)
  have hsplit : ∫ t in (0 : ℝ)..t1,
      (f t (x t) (y t) + lam t * g t (x t) (y t) + lam' t * x t) =
      finiteHorizon_W f t1 x y + ∫ t in (0 : ℝ)..t1, (lam t * g t (x t) (y t) + lam' t * x t) := by
    have hJ : IntervalIntegrable (fun t => lam t * g t (x t) (y t) + lam' t * x t) volume 0 t1 :=
      hI ((hlc.continuousOn.mul hG).add (hlam'.continuousOn.mul hxc))
    have hF' : IntervalIntegrable (fun t => f t (x t) (y t)) volume 0 t1 := hI hF
    rw [finiteHorizon_W, ← intervalIntegral.integral_add hF' hJ]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hsplit, hD, hx0]
  ring

/-- **Theorem 7.1** (Acemoglu, Necessary Conditions, MS p. 264). Let `f, g` be continuously
differentiable and let `(x̂, ŷ)` be an admissible pair (free terminal state) with `ŷ`
continuous and uniformly interior (`ball (ŷ(t)) r ⊆ Y(t)` for some `r > 0`; the book's pointwise
interiority does not suffice, `theorem_7_1_printed_false`) that maximizes `W` among admissible
pairs with continuous controls. Then there is a continuously differentiable costate `λ` with
(7.9) `f_y + λ g_y = 0`, (7.10) `λ̇ = −(f_x + λ g_x)` on `[0, t₁]`, and `λ(t₁) = 0`. -/
theorem theorem_7_1 {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) {Y : ℝ → Set ℝ} {x0 t1 : ℝ} (ht1 : 0 < t1) {xh yh : ℝ → ℝ}
    (had : finiteHorizon_Admissible g Y x0 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) :
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0 := by
  obtain ⟨hx0, hxd, -⟩ := had
  obtain ⟨r, hr, hball⟩ := hint
  have hf' := hf
  have hg' := hg
  obtain ⟨-, -, -, hfxc, hfyc⟩ := hf
  obtain ⟨-, -, -, hgxc, hgyc⟩ := hg
  set S := Icc (0 : ℝ) t1 with hSdef
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  set p : ℝ → ℝ := fun t => (projIcc 0 t1 ht1.le t : ℝ) with hpdef
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpS : ∀ t, p t ∈ S := fun t => (projIcc 0 t1 ht1.le t).2
  have hpeq : ∀ t ∈ S, p t = t := fun t ht => by simp [p, projIcc_of_mem ht1.le ht]
  have hext : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → Continuous (fun t => φ (p t)) :=
    fun hφ => hφ.comp_continuous hpc hpS
  have hextG : ∀ {G : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) →
      Continuous (fun t => G (p t) (xh (p t)) (yh (p t))) := fun hG =>
    hG.comp (hpc.prodMk ((hext hxc).prodMk (hext hyc)))
  -- the costate: `λ̇ = −g_x λ − f_x`, `λ(t₁) = 0`
  set a : ℝ → ℝ := fun t => -gx (p t) (xh (p t)) (yh (p t))
  set b : ℝ → ℝ := fun t => -fx (p t) (xh (p t)) (yh (p t))
  have ha : Continuous a := (hextG hgxc).neg
  have hb : Continuous b := (hextG hfxc).neg
  obtain ⟨lam, hlam, hlamT⟩ := variational_linear_solution ha hb t1 0
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun t => (hlam t).continuousAt
  have hlamS : ∀ t ∈ S, a t * lam t + b t =
      -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t)) := fun t ht => by
    simp only [a, b, hpeq t ht]; ring
  -- the direction `η = f_y + λ g_y`
  set η : ℝ → ℝ := fun t => fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) with hηdef
  have hηc : ContinuousOn η S := (variational_continuousOn_comp hfyc hxc hyc).add
    (hlc.continuousOn.mul (variational_continuousOn_comp hgyc hxc hyc))
  -- the linearised state `ξ̇ = g_x ξ + g_y η`, `ξ(0) = 0`
  set a2 : ℝ → ℝ := fun t => gx (p t) (xh (p t)) (yh (p t))
  set b2 : ℝ → ℝ := fun t => gy (p t) (xh (p t)) (yh (p t)) * η (p t)
  have ha2 : Continuous a2 := hextG hgxc
  have hb2 : Continuous b2 := (hextG hgyc).mul (hext hηc)
  obtain ⟨ξ, hξ, hξ0⟩ := variational_linear_solution ha2 hb2 0 0
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  have hξS : ∀ t ∈ S, HasDerivWithinAt ξ
      (gx t (xh t) (yh t) * ξ t + gy t (xh t) (yh t) * η t) S t := fun t ht =>
    (hξ t).hasDerivWithinAt.congr_deriv (by simp only [a2, b2, hpeq t ht])
  obtain ⟨K₀, hK₀, hvar⟩ := variational_first_variation hf' hg' ht1.le hx0 hxd hyc hηc hξ0 hξS
  -- `W'(0) = ∫ η²` by integration by parts
  set D := ∫ t in (0 : ℝ)..t1, (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t)
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S → IntervalIntegrable φ volume 0 t1 :=
    fun hφ => hφ.intervalIntegrable_of_Icc ht1.le
  have hDsq : D = ∫ t in (0 : ℝ)..t1, η t * η t := by
    have hP : ∫ t in (0 : ℝ)..t1, ((a t * lam t + b t) * ξ t + lam t * (a2 t * ξ t + b2 t)) =
        lam t1 * ξ t1 - lam 0 * ξ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hlam t).mul (hξ t))
        (((ha.mul hlc).add hb).mul hξc |>.add (hlc.mul ((ha2.mul hξc).add hb2))
          |>.intervalIntegrable _ _)
    rw [hlamT, hξ0, zero_mul, mul_zero, sub_zero] at hP
    have hcongr : ∫ t in (0 : ℝ)..t1,
        (fx t (xh t) (yh t) * ξ t + fy t (xh t) (yh t) * η t) =
        ∫ t in (0 : ℝ)..t1, (η t * η t -
          ((a t * lam t + b t) * ξ t + lam t * (a2 t * ξ t + b2 t))) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht1.le] at ht
      simp only [a, b, a2, b2, hpeq t ht, η]
      ring
    have hηη : IntervalIntegrable (fun t => η t * η t) volume 0 t1 := hI (hηc.mul hηc)
    have hcongr' : D = _ := hcongr
    have hPi : IntervalIntegrable
        (fun t => (a t * lam t + b t) * ξ t + lam t * (a2 t * ξ t + b2 t)) volume 0 t1 :=
      (((ha.mul hlc).add hb).mul hξc |>.add (hlc.mul ((ha2.mul hξc).add hb2)))
        |>.intervalIntegrable _ _
    rw [hcongr', intervalIntegral.integral_sub hηη hPi, hP, sub_zero]
  -- optimality forces `W'(0) = 0`
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hηc
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hηB : ∀ t ∈ S, |η t| ≤ B := fun t ht => (hB0 t ht).trans (le_max_left _ _)
  have hDle : ∀ ω > 0, |D| ≤ ω * K₀ := by
    intro ω hω
    obtain ⟨δ, hδ, hW⟩ := hvar ω hω
    set e := min δ (r / (2 * (B + 1)))
    have he : 0 < e := lt_min hδ (by positivity)
    have hside : ∀ ε : ℝ, |ε| = e → ε * D ≤ ω * K₀ * e := by
      intro ε hε
      obtain ⟨x, hx0', hxd', hWε⟩ := hW ε (hε ▸ min_le_left _ _)
      have hadm : finiteHorizon_Admissible g Y x0 t1 x (fun t => yh t + ε * η t) := by
        refine ⟨hx0', hxd', fun t ht => hball t ht ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hε]
        have h1 : e * |η t| ≤ e * B := mul_le_mul_of_nonneg_left (hηB t ht) he.le
        have h2 : e * B < r := by
          have : e ≤ r / (2 * (B + 1)) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith
        linarith
      have hopt' := hopt _ _ hadm (hyc.add (continuousOn_const.mul hηc))
      simp only [finiteHorizon_W] at hopt'
      rw [hε] at hWε
      have := (abs_le.1 hWε).1
      linarith
    have h1 := hside e (abs_of_pos he)
    have h2 := hside (-e) (by rw [abs_neg, abs_of_pos he])
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hD0 : D = 0 := by
    by_contra hne
    have hpos : 0 < |D| := abs_pos.2 hne
    have := hDle (|D| / (K₀ + 1)) (by positivity)
    have h3 : |D| / (K₀ + 1) * K₀ < |D| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hη0 := variational_eq_zero_of_integral_sq ht1 hηc (hDsq ▸ hD0)
  refine ⟨lam, fun t => a t * lam t + b t, (ha.mul hlc).add hb, hlam, hη0, hlamS, hlamT⟩

/-- Odd dyadic representations are unique: `(2k+1)/2ⁿ = (2j+1)/2ᵐ` forces `n = m`. -/
theorem variational_oddDyadic_unique {n m : ℕ} {k j : ℤ}
    (h : ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n = ((2 * j + 1 : ℤ) : ℝ) / 2 ^ m) : n = m := by
  have key : ∀ {n m : ℕ} {k j : ℤ}, n < m →
      ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n ≠ ((2 * j + 1 : ℤ) : ℝ) / 2 ^ m := by
    intro n m k j hnm heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    have hz : ((2 * k + 1) * 2 ^ (n + d + 1) : ℤ) = (2 * j + 1) * 2 ^ n := by exact_mod_cast heq
    have hz' : (2 * ((2 * k + 1) * 2 ^ d) : ℤ) * 2 ^ n = (2 * j + 1) * 2 ^ n := by
      rw [← hz]; ring
    have h2 := mul_right_cancel₀ (by positivity : (2 : ℤ) ^ n ≠ 0) hz'
    generalize (2 * k + 1) * 2 ^ d = z at h2
    omega
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd h (key hlt)
  · exact heq
  · exact absurd h.symm (key hgt)

/-- The bound of `variational_thomaeY`: `(1/2)ⁿ` at an odd dyadic `(2k+1)/2ⁿ`, `1` elsewhere. -/
noncomputable def variational_dyadicBound (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, ∃ k : ℤ, t = ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n then (1 / 2) ^ Nat.find h
    else 1

/-- The control sets of `theorem_7_1_printed_false`: `Y(t) = (−∞, b(t))` with
`b = variational_dyadicBound > 0`; each is open and convex and contains `0`, but `b` has
`liminf 0` at every point. -/
def variational_thomaeY (t : ℝ) : Set ℝ := Iio (variational_dyadicBound t)

theorem variational_dyadicBound_pos (t : ℝ) : 0 < variational_dyadicBound t := by
  unfold variational_dyadicBound
  split_ifs <;> positivity

theorem variational_dyadicBound_odd (n : ℕ) (k : ℤ) :
    variational_dyadicBound (((2 * k + 1 : ℤ) : ℝ) / 2 ^ n) = (1 / 2) ^ n := by
  have h : ∃ n' : ℕ, ∃ k' : ℤ, ((2 * k + 1 : ℤ) : ℝ) / 2 ^ n = ((2 * k' + 1 : ℤ) : ℝ) / 2 ^ n' :=
    ⟨n, k, rfl⟩
  classical
  unfold variational_dyadicBound
  split_ifs with h'
  · obtain ⟨j, hj⟩ := Nat.find_spec h'
    exact congrArg _ (variational_oddDyadic_unique hj).symm
  · exact absurd h h'

/-- Every point of `[0, 1]` is within `2⁻ⁿ` of an odd dyadic point of level `n ≥ 1` in
`[0, 1]`. -/
theorem variational_oddDyadic_near {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    ∃ k : ℤ, ((2 * k + 1 : ℤ) : ℝ) / 2 ^ (N + 1) ∈ Icc (0 : ℝ) 1 ∧
      |((2 * k + 1 : ℤ) : ℝ) / 2 ^ (N + 1) - t₀| ≤ 1 / 2 ^ (N + 1) := by
  set P : ℝ := 2 ^ (N + 1)
  have hP : 0 < P := by positivity
  have hP2 : (2 : ℝ) ≤ P := by
    simp only [P, pow_succ]
    nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := N)]
  set u := t₀ * P
  have hu0 : 0 ≤ u := mul_nonneg ht₀.1 hP.le
  have hu1 : u ≤ P := by nlinarith [ht₀.2]
  have hkey : ∀ q : ℤ, |(q : ℝ) - u| ≤ 1 → 0 ≤ (q : ℝ) → (q : ℝ) ≤ P →
      (q : ℝ) / P ∈ Icc (0 : ℝ) 1 ∧ |(q : ℝ) / P - t₀| ≤ 1 / P := by
    intro q hq h0 h1
    refine ⟨⟨div_nonneg h0 hP.le, (div_le_one hP).2 h1⟩, ?_⟩
    have : (q : ℝ) / P - t₀ = ((q : ℝ) - u) / P := by simp only [u]; field_simp
    rw [this, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right hq hP.le
  by_cases hu : u ≤ P - 1
  · refine ⟨⌊u / 2⌋, ?_⟩
    have hf1 := Int.floor_le (u / 2)
    have hf2 := Int.lt_floor_add_one (u / 2)
    have hf0 : (0 : ℝ) ≤ ⌊u / 2⌋ := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
    refine hkey (2 * ⌊u / 2⌋ + 1) ?_ (by push_cast; linarith) (by push_cast; linarith)
    push_cast
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, (M : ℝ) = 2 ^ N := ⟨2 ^ N, by push_cast; ring⟩
    refine ⟨M - 1, ?_⟩
    have hPM : P = 2 * M := by rw [hM]; simp only [P]; ring
    refine hkey (2 * (M - 1) + 1) ?_ (by push_cast; linarith) (by push_cast; linarith)
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- A continuous control with `y(t) ∈ variational_thomaeY t` on `[0, 1]` is `≤ 0` there. -/
theorem variational_thomaeY_nonpos {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 1))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ variational_thomaeY t) : ∀ t ∈ Icc (0 : ℝ) 1, y t ≤ 0 := by
  intro t₀ ht₀
  by_contra hpos'
  have hpos := not_le.1 hpos'
  obtain ⟨δ, hδ, hδy⟩ := Metric.continuousWithinAt_iff.1 (hy t₀ ht₀) _ (half_pos hpos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hδ (half_pos hpos))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hkI, hkd⟩ := variational_oddDyadic_near ht₀ N
  set t := ((2 * k + 1 : ℤ) : ℝ) / 2 ^ (N + 1)
  have hN' : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  have hpow : (1 : ℝ) / 2 ^ (N + 1) = (1 / 2) ^ (N + 1) := by rw [one_div_pow]
  have hdist : dist t t₀ < δ := by
    rw [Real.dist_eq]
    calc |t - t₀| ≤ 1 / 2 ^ (N + 1) := hkd
      _ < δ := by rw [hpow]; exact lt_of_le_of_lt hN' (hN.trans_le (min_le_left _ _))
  have h1 := hδy hkI hdist
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := hY t hkI
  simp only [variational_thomaeY, mem_Iio, t, variational_dyadicBound_odd] at h2
  have h3 : (1 / 2 : ℝ) ^ (N + 1) < y t₀ / 2 := lt_of_le_of_lt hN' (hN.trans_le (min_le_right _ _))
  linarith [h1.1]

/-- Theorem 7.1 as printed (MS p. 264): `Y(t)` nonempty and convex, `ŷ` continuous with
`ŷ(t) ∈ Int Y(t)` for each `t` (pointwise), optimal among admissible pairs with continuous
controls ⇒ there is a `C¹` costate with (7.9), (7.10), `λ(t₁) = 0`. -/
def theorem_7_1_printed : Prop :=
  ∀ (f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → Set ℝ) (x0 t1 : ℝ) (xh yh : ℝ → ℝ),
    variational_C1 f fx fy → variational_C1 g gx gy → 0 < t1 → (∀ t, Convex ℝ (Y t)) →
    finiteHorizon_Admissible g Y x0 t1 xh yh → ContinuousOn yh (Icc 0 t1) →
    (∀ t ∈ Icc 0 t1, yh t ∈ interior (Y t)) →
    (∀ x y, finiteHorizon_Admissible g Y x0 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) →
    ∃ lam lam' : ℝ → ℝ, Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t ∈ Icc 0 t1, lam' t = -(fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) ∧
      lam t1 = 0

/-- **Theorem 7.1 with pointwise interiority is false** (the variation step "we can always find
`ε_η`", MS p. 262, needs a margin uniform in `t`): `f = y`, `g = 0`, `x₀ = 0`, `t₁ = 1`,
`Y(t) = (−∞, b(t))` with `b((2k+1)/2ⁿ) = 2⁻ⁿ` and `b = 1` elsewhere. Every `Y(t)` is open and
convex and contains `ŷ(t) = 0`, but every continuous admissible control is `≤ 0`
(`variational_thomaeY_nonpos`), so `ŷ = 0` is optimal, while `f_y + λ g_y = 1 ≠ 0`. -/
theorem theorem_7_1_printed_false : ¬ theorem_7_1_printed := by
  intro h
  have hf : variational_C1 (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 1) :=
    ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ y => hasDerivAt_id y, by fun_prop, by fun_prop,
      by fun_prop⟩
  have hg : variational_C1 (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 0) (fun _ _ _ => 0) :=
    ⟨fun _ _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _, by fun_prop,
      by fun_prop, by fun_prop⟩
  obtain ⟨lam, -, -, -, h79, -, -⟩ := h (fun _ _ y => y) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 0) variational_thomaeY 0 1 (fun _ => 0)
    (fun _ => 0) hf hg one_pos (fun _ => convex_Iio _)
    ⟨rfl, fun _ _ => hasDerivWithinAt_const _ _ _, fun t _ => variational_dyadicBound_pos t⟩
    continuousOn_const (fun t _ => by
      rw [variational_thomaeY, interior_Iio]; exact variational_dyadicBound_pos t)
    (fun x y hxy hy => by
      have h0 := variational_thomaeY_nonpos hy hxy.2.2
      have := intervalIntegral.integral_mono_on zero_le_one
        (hy.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (intervalIntegrable_const (c := (0 : ℝ)))
        fun t ht => h0 t ht
      simpa [finiteHorizon_W] using this)
  have := h79 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

end NecessaryConditions

end Acemoglu.OptimalControl
