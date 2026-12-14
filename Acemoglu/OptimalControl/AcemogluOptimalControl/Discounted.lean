/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.InfHorizonNecessity

/-! # Discounted infinite-horizon problems (Acemoglu, §7.5 and §7.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §7.3.2 (MS pp. 279–281), §7.5
(MS pp. 285–288) and Exercises 7.12, 7.13, 7.15, 7.16, 7.21(1).

The problem (7.47)–(7.49): `f(t, x, y) = e^{−ρt}F(x, y)` (`discountedF`), `g(t, x, y) = G(x, y)`
(`autonomousG`).

* Current-value form (7.50)–(7.54): `equation_7_51` (`H = e^{−ρt}Ĥ` with `μ = e^{ρt}λ`),
  `equation_7_52_iff` (`H_y = 0 ↔ Ĥ_y = 0`), `equation_7_53_iff` (`λ̇ = −H_x ↔ μ̇ = ρμ − Ĥ_x`), and
  for a general discount factor `β(t)` (Exercise 7.21(1)): `exercise_7_21_costate_iff`.
* Exercise 7.13 (necessity of (7.52)–(7.54)) is false as printed (abnormal case,
  `exercise_7_13_printed_false`); what holds is that the normal conditions (7.34)–(7.35) for
  `λ` give (7.52)–(7.53) for `μ = e^{ρt}λ`: `exercise_7_13`.
* Exercise 7.15 (time shifts): `discounted_shift` (shifting a pair by `c` multiplies its payoff
  by `e^{ρc}`), `discounted_value_shift` (`V(t, x) = e^{−ρt}V(0, x)`), `exercise_7_15`
  (the shifted optimal pair is optimal from `(s, x₀)`).
* (7.41), stationary HJB, and Exercise 7.16: `exercise_7_16` (the identity
  `V(x₀) = ∫_0^Δ e^{−ρt}F + e^{−ρΔ}V(x̂(Δ))`) and `equation_7_41`
  (`ρV(x̂(t)) = F(x̂, ŷ) + V'(x̂(t)) ẋ̂(t)` wherever `V` is differentiable at `x̂(t)`).
* Theorem 7.14, (7.55) under the book's assumption that the value function is differentiable
  along the path with `μ = V'(x̂)` ((7.44)): `theorem_7_14_tvc_7_55`.
* Theorems 7.15–7.16 (Exercise 7.12), corrected with the sign hypotheses the book omits
  (`μ ≥ 0` and `x̃ ≥ 0` eventually) and without "unique": `theorem_7_15`, `theorem_7_16`
  (from Theorems 7.11–7.12 with `λ = e^{−ρt}μ`). Counterexamples to the printed statements are in
  `DiscountedExamples`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section Discounted

/-- Acemoglu, (7.47), MS p. 285: the discounted payoff flow `e^{−ρt}F(x, y)`. -/
noncomputable def discountedF (ρ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun t z v => Real.exp (-ρ * t) * F z v

/-- Acemoglu, (7.48), MS p. 285: the autonomous law of motion `G(x, y)`. -/
def autonomousG (G : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ z v => G z v

/-- Acemoglu, (7.50)–(7.51), MS p. 285: with `μ = e^{ρt}λ`, the Hamiltonian is `e^{−ρt}` times the
current-value Hamiltonian `Ĥ = F + μG`. -/
theorem equation_7_51 (ρ t lam z v : ℝ) (F G : ℝ → ℝ → ℝ) :
    discountedF ρ F t z v + lam * autonomousG G t z v =
      Real.exp (-ρ * t) * (F z v + Real.exp (ρ * t) * lam * G z v) := by
  simp only [discountedF, autonomousG]
  have : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(lam * G z v)) * this

/-- Acemoglu, (7.52), MS p. 286: with `λ = e^{−ρt}μ`, `H_y = 0` iff `Ĥ_y = 0`. -/
theorem equation_7_52_iff (ρ t μ Fy Gy : ℝ) :
    Real.exp (-ρ * t) * Fy + Real.exp (-ρ * t) * μ * Gy = 0 ↔ Fy + μ * Gy = 0 := by
  constructor
  · intro h
    have hpos := Real.exp_pos (-ρ * t)
    have : Real.exp (-ρ * t) * (Fy + μ * Gy) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact h1
  · intro h
    linear_combination Real.exp (-ρ * t) * h

/-- Acemoglu, Exercise 7.21(1), MS p. 305: with a discount factor `β(t) ≠ 0` and `λ = βμ`, the
costate equation `λ̇ = −(βF_x + λG_x)` holds iff `μ̇ = −(β̇/β)μ − (F_x + μG_x)`. -/
theorem exercise_7_21_costate_iff {β μ : ℝ → ℝ} {t β' Fx Gx : ℝ} (hβ : ∀ s, β s ≠ 0)
    (hβd : HasDerivAt β β' t) :
    HasDerivAt (fun s => β s * μ s) (-(β t * Fx + β t * μ t * Gx)) t ↔
      HasDerivAt μ (-(β' / β t) * μ t - (Fx + μ t * Gx)) t := by
  constructor
  · intro h
    have hq := h.div hβd (hβ t)
    have heq : (fun s => β s * μ s) / β = μ := funext fun s => by
      simp only [Pi.div_apply]
      field_simp [hβ s]
    rw [heq] at hq
    convert hq using 1
    field_simp [hβ t]
    ring
  · intro h
    convert hβd.mul h using 1
    field_simp [hβ t]
    ring

/-- Acemoglu, (7.53), MS p. 286: with `λ = e^{−ρt}μ`, `λ̇ = −H_x = −e^{−ρt}(F_x + μG_x)` iff
`ρμ − μ̇ = Ĥ_x = F_x + μG_x`. -/
theorem equation_7_53_iff {ρ t Fx Gx : ℝ} {μ : ℝ → ℝ} :
    HasDerivAt (fun s => Real.exp (-ρ * s) * μ s)
        (-(Real.exp (-ρ * t) * Fx + Real.exp (-ρ * t) * μ t * Gx)) t ↔
      HasDerivAt μ (ρ * μ t - (Fx + μ t * Gx)) t := by
  have hβd : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  rw [exercise_7_21_costate_iff (fun s => (Real.exp_pos _).ne') hβd]
  have : -(Real.exp (-ρ * t) * -ρ / Real.exp (-ρ * t)) * μ t - (Fx + μ t * Gx) =
      ρ * μ t - (Fx + μ t * Gx) := by
    field_simp [(Real.exp_pos (-ρ * t)).ne']
  rw [this]

/-- Acemoglu, Exercise 7.13, MS p. 302, corrected (normal case): if `λ` satisfies (7.34)–(7.35)
for the discounted problem, then `μ = e^{ρt}λ` satisfies (7.52)–(7.53). -/
theorem exercise_7_13 {ρ : ℝ} {Fx Fy Gx Gy : ℝ → ℝ} {lam : ℝ → ℝ} {t : ℝ}
    (h734 : Real.exp (-ρ * t) * Fy t + lam t * Gy t = 0)
    (h735 : HasDerivAt lam (-(Real.exp (-ρ * t) * Fx t + lam t * Gx t)) t) :
    Fy t + Real.exp (ρ * t) * lam t * Gy t = 0 ∧
      HasDerivAt (fun s => Real.exp (ρ * s) * lam s)
        (ρ * (Real.exp (ρ * t) * lam t) - (Fx t + Real.exp (ρ * t) * lam t * Gx t)) t := by
  have hinv : ∀ s, Real.exp (-ρ * s) * Real.exp (ρ * s) = 1 := fun s => by
    rw [← Real.exp_add]; simp
  refine ⟨?_, ?_⟩
  · linear_combination Real.exp (ρ * t) * h734 - Fy t * hinv t
  · rw [← equation_7_53_iff]
    have heq : (fun s => Real.exp (-ρ * s) * (Real.exp (ρ * s) * lam s)) = lam :=
      funext fun s => by rw [← mul_assoc, hinv s, one_mul]
    rw [heq]
    convert h735 using 2
    rw [← mul_assoc, hinv t, one_mul]

variable {ρ : ℝ} {F G : ℝ → ℝ → ℝ} {x0 x1 : ℝ}

/-- Acemoglu, Exercise 7.15, MS p. 303 (the shift step): shifting an admissible pair of a
discounted autonomous problem by `c` (`t ↦ (x(t + c), y(t + c))`, starting at `t₀ − c`) gives an
admissible pair whose payoff is `e^{ρc}` times the original payoff. -/
theorem discounted_shift {t0 : ℝ} {x y : ℝ → ℝ}
    (h : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) t0 x0 x1 x y) (c : ℝ) :
    InfHorizonAdmissible (discountedF ρ F) (autonomousG G) (t0 - c) x0 x1 (fun t => x (t + c))
        (fun t => y (t + c)) ∧
      infHorizonPayoff (discountedF ρ F) (t0 - c) (fun t => x (t + c)) (fun t => y (t + c)) =
        Real.exp (ρ * c) * infHorizonPayoff (discountedF ρ F) t0 x y := by
  have hfun : (fun t => discountedF ρ F t (x (t + c)) (y (t + c))) =
      fun t => Real.exp (ρ * c) * discountedF ρ F (t + c) (x (t + c)) (y (t + c)) := by
    funext t
    simp only [discountedF]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hint : ∀ T, IntervalIntegrable (fun t => discountedF ρ F t (x (t + c)) (y (t + c)))
      volume (t0 - c) T := by
    intro T
    rw [hfun]
    have := (h.intf (T + c)).comp_add_right c
    simp only [add_sub_cancel_right] at this
    exact this.const_mul _
  have hintg : ∀ T, IntervalIntegrable (fun t => autonomousG G t (x (t + c)) (y (t + c)))
      volume (t0 - c) T := by
    intro T
    have := (h.intg (T + c)).comp_add_right c
    simp only [add_sub_cancel_right] at this
    exact this
  have hval : ∀ T, ∫ t in (t0 - c)..T, discountedF ρ F t (x (t + c)) (y (t + c)) =
      Real.exp (ρ * c) * ∫ t in t0..(T + c), discountedF ρ F t (x t) (y t) := by
    intro T
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => discountedF ρ F t (x t) (y t)) c,
      sub_add_cancel]
  have hlim : Tendsto (fun T => ∫ t in (t0 - c)..T, discountedF ρ F t (x (t + c)) (y (t + c)))
      atTop (𝓝 (Real.exp (ρ * c) * infHorizonPayoff (discountedF ρ F) t0 x y)) := by
    simp_rw [hval]
    exact (h.tendsto_payoff.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).const_mul _
  obtain ⟨S, hS, hd⟩ := h.deriv
  refine ⟨⟨by simp [h.init], ?_, ⟨(· + c) ⁻¹' S, hS.preimage (add_left_injective c),
    fun t ht hts => ?_⟩, fun ε hε => ?_, hint, hintg, ⟨_, hlim⟩⟩,
    infHorizonPayoff_eq_of_tendsto hlim⟩
  · exact h.cont.comp (continuous_id.add continuous_const).continuousOn fun t ht => by
      simp only [mem_Ici] at ht ⊢; linarith
  · exact (hd (t + c) (by linarith) hts).comp_add_const t c
  · exact (tendsto_atTop_add_const_right atTop c tendsto_id).eventually (h.limGe ε hε)

/-- Acemoglu, MS p. 280: in a discounted autonomous problem `V(t, x) = e^{−ρt}V(0, x)`. -/
theorem discounted_value_shift (t z : ℝ) :
    infHorizonValue (discountedF ρ F) (autonomousG G) x1 t z =
      Real.exp (-ρ * t) * infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 z := by
  unfold infHorizonValue
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (Real.exp_pos _).le]
  congr 1
  ext W
  simp only [Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨h1, h2⟩ := discounted_shift hxy t
    rw [sub_self] at h1 h2
    refine ⟨_, ⟨_, _, h1, h2⟩, ?_⟩
    rw [← mul_assoc, ← Real.exp_add]
    simp
  · rintro ⟨W', ⟨x, y, hxy, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := discounted_shift hxy (-t)
    rw [zero_sub, neg_neg] at h1 h2
    exact ⟨_, _, h1, by rw [h2]; ring_nf⟩

/-- Acemoglu, Exercise 7.15, MS p. 303 (as intended: the printed "optimal for the problem
starting at `t = s` with initial condition `x(s) = x₀`" holds for the time-shifted pair): if
`(x̂, ŷ)` is optimal from `(0, x₀)`, then `t ↦ (x̂(t − s), ŷ(t − s))` is optimal from `(s, x₀)`.
(For the tail of `(x̂, ŷ)` itself, from `(s, x̂(s))`, see `lemma_7_1_tail_optimal`.) -/
theorem exercise_7_15 {xh yh : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) (s : ℝ) :
    InfHorizonOptimal (discountedF ρ F) (autonomousG G) s x0 x1 (fun t => xh (t + -s))
      (fun t => yh (t + -s)) := by
  obtain ⟨h1, h2⟩ := discounted_shift h.1 (-s)
  rw [zero_sub, neg_neg] at h1 h2
  refine ⟨h1, fun x y hxy => ?_⟩
  obtain ⟨k1, k2⟩ := discounted_shift hxy s
  rw [sub_self] at k1 k2
  have := h.2 _ _ k1
  rw [k2] at this
  rw [h2]
  have hpos := Real.exp_pos (ρ * s)
  have e : Real.exp (ρ * -s) = (Real.exp (ρ * s))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [e, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- Acemoglu, Exercise 7.16, MS pp. 303–304 (the identity): along an optimal path of a discounted
problem, `V(x₀) = ∫_0^Δ e^{−ρt}F(x̂, ŷ) dt + e^{−ρΔ}V(x̂(Δ))` with `V(x) = V(0, x)`. -/
theorem exercise_7_16 {xh yh : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 x0 =
      (∫ t in (0 : ℝ)..Δ, Real.exp (-ρ * t) * F (xh t) (yh t)) +
        Real.exp (-ρ * Δ) * infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 (xh Δ) := by
  rw [lemma_7_1 h hΔ, discounted_value_shift]
  rfl

/-- Acemoglu, (7.41), MS p. 280, and Exercise 7.16: the stationary HJB equation
`ρV(x̂(t)) = F(x̂(t), ŷ(t)) + V'(x̂(t)) ẋ̂(t)` at every `t > 0` where `V = V(0, ·)` is
differentiable at `x̂(t)`, `x̂` has derivative `G(x̂, ŷ)` and the flow is continuous. -/
theorem equation_7_41 {xh yh : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh) {t V' : ℝ}
    (ht : 0 < t) (hx : HasDerivAt xh (G (xh t) (yh t)) t)
    (hfc : ContinuousAt (fun s => F (xh s) (yh s)) t)
    (hV : HasDerivAt (infHorizonValue (discountedF ρ F) (autonomousG G) x1 0) V' (xh t)) :
    ρ * infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 (xh t) =
      F (xh t) (yh t) + V' * G (xh t) (yh t) := by
  set V := infHorizonValue (discountedF ρ F) (autonomousG G) x1 0 with hVdef
  have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  have hVx : HasDerivAt (fun s => V (xh s)) (V' * G (xh t) (yh t)) t := hV.comp t hx
  have hL : HasDerivAt (fun s => Real.exp (-ρ * s) * V (xh s))
      (Real.exp (-ρ * t) * (-ρ) * V (xh t) + Real.exp (-ρ * t) * (V' * G (xh t) (yh t))) t :=
    hE.mul hVx
  have hfc' : ContinuousAt (fun s => discountedF ρ F s (xh s) (yh s)) t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul hfc
  have hI : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, discountedF ρ F r (xh r) (yh r))
      (discountedF ρ F t (xh t) (yh t)) t :=
    intervalIntegral.integral_hasDerivAt_right (h.1.intf t)
      (infHorizon_stronglyMeasurableAtFilter h.1.intf t) hfc'
  have hR : HasDerivAt (fun s => V x0 - ∫ r in (0 : ℝ)..s, discountedF ρ F r (xh r) (yh r))
      (-discountedF ρ F t (xh t) (yh t)) t := by
    simpa using hI.const_sub (V x0)
  have hev : (fun s => Real.exp (-ρ * s) * V (xh s)) =ᶠ[𝓝 t]
      fun s => V x0 - ∫ r in (0 : ℝ)..s, discountedF ρ F r (xh r) (yh r) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have := exercise_7_16 h (le_of_lt hs)
    simp only [discountedF] at this ⊢
    linarith
  have huniq := hL.unique (hR.congr_of_eventuallyEq hev)
  simp only [discountedF] at huniq
  have hpos := Real.exp_pos (-ρ * t)
  have : Real.exp (-ρ * t) * (ρ * V (xh t) - F (xh t) (yh t) - V' * G (xh t) (yh t)) = 0 := by
    linear_combination -huniq
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hpos.ne'
  · linarith

/-- Acemoglu, Theorem 7.14, (7.55), MS p. 286, under the book's standing assumption that the
value function is differentiable along the optimal path with the current-value costate equal to
its derivative, `μ(t) = V'(x̂(t))` ((7.44) in current value): then
`e^{−ρt}Ĥ(x̂(t), ŷ(t), μ(t)) = ρV(t, x̂(t)) → 0`. -/
theorem theorem_7_14_tvc_7_55 {xh yh μ : ℝ → ℝ}
    (h : InfHorizonOptimal (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hall : ∀ᶠ t in atTop, HasDerivAt xh (G (xh t) (yh t)) t ∧
      ContinuousAt (fun s => F (xh s) (yh s)) t ∧
      HasDerivAt (infHorizonValue (discountedF ρ F) (autonomousG G) x1 0) (μ t) (xh t)) :
    Tendsto (fun t => Real.exp (-ρ * t) * (F (xh t) (yh t) + μ t * G (xh t) (yh t))) atTop
      (𝓝 0) := by
  have hV := infHorizonValue_along_tendsto_zero h
  have hlim : Tendsto (fun t => ρ * infHorizonValue (discountedF ρ F) (autonomousG G) x1 t (xh t))
      atTop (𝓝 0) := by simpa using hV.const_mul ρ
  refine hlim.congr' ?_
  filter_upwards [hall, eventually_gt_atTop 0] with t ht ht0
  rw [discounted_value_shift, ← equation_7_41 h ht0 ht.1 ht.2.1 ht.2.2]
  ring

/-- Acemoglu, Theorem 7.15 (Mangasarian sufficient conditions for discounted infinite-horizon
problems), MS p. 288, and Exercise 7.12, corrected. Let `(x̂, ŷ)` be admissible from `(0, x₀)`,
`μ` satisfy (7.53) `μ̇ = ρμ − Ĥ_x` for `t ≥ 0`, (7.52) `Ĥ_y = 0`, `Ĥ(·, ·, μ(t))` be jointly
concave and differentiable at `(x̂, ŷ)` with derivative `L(t)`, and (7.56)
`e^{−ρt}μ(t)x̂(t) → 0`. If moreover `μ ≥ 0` eventually (a hypothesis the book omits), every
admissible competitor that is eventually nonnegative does no better. -/
theorem theorem_7_15 {xh yh μ : ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hconc : ∀ t, 0 < t → ConcaveOn ℝ univ (fun p : ℝ × ℝ => F p.1 p.2 + μ t * G p.1 p.2))
    (hdiff : ∀ t, 0 < t →
      HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2 + μ t * G p.1 p.2) (L t) (xh t, yh t))
    (h752 : ∀ t, 0 < t → L t (0, 1) = 0)
    (h753 : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - L t (1, 0)) t)
    (hHx : ∀ T, IntervalIntegrable (fun t => L t (1, 0)) volume 0 T)
    (h756 : Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0))
    (hμ : ∀ᶠ t in atTop, 0 ≤ μ t)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 x y)
    (hx : ∀ᶠ t in atTop, 0 ≤ x t) :
    infHorizonPayoff (discountedF ρ F) 0 x y ≤ infHorizonPayoff (discountedF ρ F) 0 xh yh := by
  set lam : ℝ → ℝ := fun s => Real.exp (-ρ * s) * μ s with hlam
  set L' : ℝ → ℝ × ℝ →L[ℝ] ℝ := fun t => Real.exp (-ρ * t) • L t with hL'
  have hfun : ∀ t, (fun p : ℝ × ℝ => discountedF ρ F t p.1 p.2 + lam t * autonomousG G t p.1 p.2)
      = fun p => Real.exp (-ρ * t) * (F p.1 p.2 + μ t * G p.1 p.2) := fun t => by
    funext p
    simp only [discountedF, autonomousG, hlam]
    ring
  have hlamd : ∀ t, 0 ≤ t → HasDerivAt lam (-(L' t (1, 0))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    convert hE.mul (h753 t ht) using 1
    simp [hL']
    ring
  refine theorem_7_11 (L := L') hh (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => (hlamd t ht).continuousAt.continuousWithinAt)
    ⟨∅, countable_empty, fun t ht _ => hlamd t (le_of_lt ht)⟩ (fun T => ?_) hc (fun ε hε => ?_)
  · rw [hfun]
    exact (hconc t ht).smul (Real.exp_pos _).le
  · rw [hfun]
    exact (hdiff t ht).const_smul (Real.exp (-ρ * t))
  · simp [hL', h752 t ht]
  · have : (fun t => L' t (1, 0)) = fun t => Real.exp (-ρ * t) * L t (1, 0) := by
      funext t; simp [hL']
    rw [this]
    exact (hHx T).continuousOn_mul (by fun_prop)
  · refine Eventually.frequently ?_
    filter_upwards [h756.eventually (gt_mem_nhds hε), hμ, hx] with t h1 h2 h3
    have : 0 ≤ lam t * x t := mul_nonneg (mul_nonneg (Real.exp_pos _).le h2) h3
    simp only [hlam] at this ⊢
    nlinarith

/-- Acemoglu, Theorem 7.16 (Arrow sufficient conditions for discounted infinite-horizon problems),
MS p. 288, corrected as Theorem 7.15: `ŷ` maximises `Ĥ(x̂, ·, μ)`, the maximised current-value
Hamiltonian `M̂(t, x) = sup_y [F + μ(t)G]` is concave in `x`, (7.53), (7.56), `μ ≥ 0` eventually,
and the competitor is eventually nonnegative. -/
theorem theorem_7_16 {xh yh μ Hx : ℝ → ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 xh yh)
    (hbdd : ∀ t, 0 < t → ∀ z, BddAbove (range fun v => F z v + μ t * G z v))
    (hmax : ∀ t, 0 < t → ∀ v, F (xh t) v + μ t * G (xh t) v ≤
      F (xh t) (yh t) + μ t * G (xh t) (yh t))
    (hM : ∀ t, 0 < t →
      ConcaveOn ℝ univ (infHorizonArrowM (fun _ z v => F z v) (autonomousG G) μ t))
    (hHxd : ∀ t, 0 < t → HasDerivAt (fun z => F z (yh t) + μ t * G z (yh t)) (Hx t) (xh t))
    (h753 : ∀ t, 0 ≤ t → HasDerivAt μ (ρ * μ t - Hx t) t)
    (hHx : ∀ T, IntervalIntegrable Hx volume 0 T)
    (h756 : Tendsto (fun t => Real.exp (-ρ * t) * μ t * xh t) atTop (𝓝 0))
    (hμ : ∀ᶠ t in atTop, 0 ≤ μ t)
    {x y : ℝ → ℝ} (hc : InfHorizonAdmissible (discountedF ρ F) (autonomousG G) 0 x0 x1 x y)
    (hx : ∀ᶠ t in atTop, 0 ≤ x t) :
    infHorizonPayoff (discountedF ρ F) 0 x y ≤ infHorizonPayoff (discountedF ρ F) 0 xh yh := by
  set lam : ℝ → ℝ := fun s => Real.exp (-ρ * s) * μ s with hlam
  have hfun : ∀ t z v, discountedF ρ F t z v + lam t * autonomousG G t z v =
      Real.exp (-ρ * t) * (F z v + μ t * G z v) := fun t z v => by
    simp only [discountedF, autonomousG, hlam]
    ring
  have hMeq : ∀ t, infHorizonArrowM (discountedF ρ F) (autonomousG G) lam t =
      fun z => Real.exp (-ρ * t) * infHorizonArrowM (fun _ z v => F z v) (autonomousG G) μ t z := by
    intro t
    funext z
    simp only [infHorizonArrowM, hfun]
    exact (Real.mul_iSup_of_nonneg (Real.exp_pos (-ρ * t)).le fun v => F z v + μ t * G z v).symm
  have hlamd : ∀ t, 0 ≤ t → HasDerivAt lam (-(Real.exp (-ρ * t) * Hx t)) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    convert hE.mul (h753 t ht) using 1
    ring
  refine theorem_7_12 (Hx := fun t => Real.exp (-ρ * t) * Hx t) hh (fun t ht z => ?_)
    (fun t ht v => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => (hlamd t ht).continuousAt.continuousWithinAt)
    ⟨∅, countable_empty, fun t ht _ => hlamd t (le_of_lt ht)⟩
    (fun T => (hHx T).continuousOn_mul (by fun_prop)) hc (fun ε hε => ?_)
  · obtain ⟨B, hB⟩ := hbdd t ht z
    refine ⟨Real.exp (-ρ * t) * B, ?_⟩
    rintro _ ⟨v, rfl⟩
    simp only [hfun]
    exact mul_le_mul_of_nonneg_left (hB ⟨v, rfl⟩) (Real.exp_pos _).le
  · simp only [hfun]
    exact mul_le_mul_of_nonneg_left (hmax t ht v) (Real.exp_pos _).le
  · rw [hMeq]
    exact (hM t ht).smul (Real.exp_pos _).le
  · simp only [hfun]
    exact (hHxd t ht).const_mul _
  · refine Eventually.frequently ?_
    filter_upwards [h756.eventually (gt_mem_nhds hε), hμ, hx] with t h1 h2 h3
    have : 0 ≤ lam t * x t := mul_nonneg (mul_nonneg (Real.exp_pos _).le h2) h3
    simp only [hlam] at this ⊢
    nlinarith

end Discounted

end Acemoglu.OptimalControl
