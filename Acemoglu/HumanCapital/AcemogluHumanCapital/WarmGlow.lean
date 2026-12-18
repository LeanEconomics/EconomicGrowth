/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow.SolowDynamics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities

/-! # Capital–skill complementarity in a warm-glow OLG economy (Acemoglu, §10.5)

Acemoglu, *Introduction to Modern Economic Growth*, §10.5 (MS pp. 397–400) and Exercises 10.7,
10.8, 10.16, 10.17.

* (10.29), Exercise 10.7: with constant returns, `F_KH = −(K/H) F_KK > 0`: `equation_10_29`,
  `exercise_10_7` (from Assumption 1 of Chapter 2, `Acemoglu.Solow.assumption_1`).
* (10.32)–(10.33), Exercise 10.16: `c = η m`, `b = (1 − η) m` maximise the normalised
  Cobb–Douglas warm glow, whose maximum is `m`: `warmGlowUtility`, `equation_10_32`,
  `equation_10_33`, `exercise_10_16`.
* (10.34): the first-order condition `a w = γ'(h/a)` characterises the unique optimal human
  capital: `equation_10_34` (sufficiency, strict), `equation_10_34_necessary`.
* (10.35): no income effects, every dynasty chooses the same `h`: `equation_10_35`; `h` is
  strictly increasing in `κ`: `equation_10_35_strictMono`.
* (10.31) with Euler: total income `w H + R K = f(κ) H`: `equation_10_31_income`.
* (10.36): the law of motion `κ(t+1) h(t+1) = (1 − η) f(κ(t)) h(t)`: `equation_10_36`.
* (10.37), Proposition 10.2: unique `κ* > 0` with `κ* = (1 − η) f(κ*)`, the unique positive
  steady state of (10.36): `equation_10_37`, `proposition_10_2`.
* Stability (MS p. 400, Exercise 10.17): every positive equilibrium path converges monotonically
  to `κ*` once the equilibrium map `κ(t) ↦ κ(t+1)` is continuous (no further condition on `f`
  or `γ` is needed): core `warmGlow_orbit` (via EconomicGrowth's
  `Solow1956.DiscreteTime.Map.attracting_orbit`), `proposition_10_2_convergence`,
  `exercise_10_17`; Cobb–Douglas, quadratic-cost instance `warmGlow_cobbDouglas_instance`
  (with `warmGlow_cobbDouglas_foc`).
* Exercise 10.8 (`δ < 1`): `exercise_10_8_income`, `exercise_10_8` (unique steady state,
  global convergence).
-/

namespace Acemoglu.HumanCapital

open Set Filter Topology Acemoglu.Solow Solow1956.Neoclassical

section Complementarity

/-- Under Assumption 1 (Chapter 2), the intensive form `f(k) = F(k, 1, A)` and its derivative are
differentiable on `(0, ∞)`. -/
theorem warmGlow_intensive_differentiable {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A : ℝ}
    (hA : 0 < A) {k : ℝ} (hk : 0 < k) :
    DifferentiableAt ℝ (fun k => F k 1 A) k ∧ DifferentiableAt ℝ (deriv fun k => F k 1 A) k := by
  have hc : ContDiffOn ℝ 2 (fun k => F k 1 A) (Ioi 0) := by
    refine (h1.smooth A hA).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
    intro x hx
    exact ⟨hx, show (0 : ℝ) < 1 by norm_num⟩
  have h2 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hc
  have h3 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp h2.2.2
  exact ⟨(h2.1 k hk).differentiableAt (Ioi_mem_nhds hk),
    (h3.1 k hk).differentiableAt (Ioi_mem_nhds hk)⟩

/-- With constant returns, `F_K(K, H) = f'(K/H)` where `f(k) = F(k, 1, A)`. -/
theorem warmGlow_FK_eq {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A : ℝ} (hA : 0 < A) {K H : ℝ}
    (hK : 0 < K) (hH : 0 < H) :
    deriv (fun K' => F K' H A) K = deriv (fun k => F k 1 A) (K / H) := by
  have heq : (fun K' => F K' H A) =ᶠ[𝓝 K] fun K' => H * F (K' / H) 1 A := by
    filter_upwards [Ioi_mem_nhds hK] with K' hK'
    exact production_intensive_form h1 (le_of_lt hK') hH hA
  rw [heq.deriv_eq]
  have hd := (warmGlow_intensive_differentiable h1 hA (div_pos hK hH)).1.hasDerivAt
  have : HasDerivAt (fun K' => H * F (K' / H) 1 A)
      (H * (deriv (fun k => F k 1 A) (K / H) * (1 / H))) K := by
    have hc := hd.comp K ((hasDerivAt_id' K).div_const H)
    exact hc.const_mul H
  rw [this.deriv]
  field_simp

/-- Acemoglu, (10.29), MS p. 398: with constant returns to scale, the cross partial
`F_KH = ∂F_K/∂H` exists and equals `−(K/H) F_KK`; under Assumption 1 it is strictly positive
(capital and skill are complements). -/
theorem equation_10_29 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A K H : ℝ} (hA : 0 < A)
    (hK : 0 < K) (hH : 0 < H) :
    HasDerivAt (fun H' => deriv (fun K' => F K' H' A) K)
      (-(K / H) * deriv (deriv fun K' => F K' H A) K) H ∧
      0 < -(K / H) * deriv (deriv fun K' => F K' H A) K := by
  have hd2 := (warmGlow_intensive_differentiable h1 hA (div_pos hK hH)).2.hasDerivAt
  -- `F_KK(K, H) = f''(K/H)/H`
  have hFKK : deriv (deriv fun K' => F K' H A) K =
      deriv (deriv fun k => F k 1 A) (K / H) / H := by
    have heq : (deriv fun K' => F K' H A) =ᶠ[𝓝 K]
        fun K' => deriv (fun k => F k 1 A) (K' / H) := by
      filter_upwards [Ioi_mem_nhds hK] with K' hK'
      exact warmGlow_FK_eq h1 hA hK' hH
    have hc : HasDerivAt (fun K' => deriv (fun k => F k 1 A) (K' / H))
        (deriv (deriv fun k => F k 1 A) (K / H) * (1 / H)) K := by
      have hc := hd2.comp K ((hasDerivAt_id' K).div_const H)
      exact hc
    rw [heq.deriv_eq, hc.deriv]
    ring
  refine ⟨?_, ?_⟩
  · have heq : (fun H' => deriv (fun K' => F K' H' A) K) =ᶠ[𝓝 H]
        fun H' => deriv (fun k => F k 1 A) (K / H') := by
      filter_upwards [Ioi_mem_nhds hH] with H' hH'
      exact warmGlow_FK_eq h1 hA hK hH'
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hinv : HasDerivAt (fun H' => K / H') (-(K / H ^ 2)) H := by
      have := (hasDerivAt_inv hH.ne').const_mul K
      convert this using 1
      · ext x
        simp [div_eq_mul_inv]
      · field_simp
    refine (hd2.comp H hinv).congr_deriv ?_
    rw [hFKK]
    field_simp
  · have := h1.FKK_neg K H A hK hH hA
    have hKH : 0 < K / H := div_pos hK hH
    nlinarith

/-- Acemoglu, Exercise 10.7, MS p. 415: under Assumption 1 the inequality (10.29) holds,
`∂²F/∂K∂H ≥ 0` (indeed `> 0`). -/
theorem exercise_10_7 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A K H : ℝ} (hA : 0 < A)
    (hK : 0 < K) (hH : 0 < H) :
    0 < deriv (fun H' => deriv (fun K' => F K' H' A) K) H := by
  obtain ⟨hd, hpos⟩ := equation_10_29 h1 hA hK hH
  rw [hd.deriv]
  exact hpos

end Complementarity

section WarmGlowPreferences

/-- The normalised Cobb–Douglas warm-glow utility `η^{−η}(1−η)^{−(1−η)} c^η b^{1−η}`
(Acemoglu, preferences before (10.26), MS p. 397). -/
noncomputable def warmGlowUtility (η c b : ℝ) : ℝ :=
  η ^ (-η) * (1 - η) ^ (-(1 - η)) * c ^ η * b ^ (1 - η)

/-- Acemoglu, (10.32), MS p. 399: on the budget set `c + b ≤ m`, `c, b ≥ 0`, the warm-glow
utility is at most `m` (weighted AM–GM). -/
theorem equation_10_32 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {m c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hm : c + b ≤ m) : warmGlowUtility η c b ≤ m := by
  have h1η : 0 < 1 - η := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hη.le h1η.le (div_nonneg hc hη.le)
    (div_nonneg hb h1η.le) (by ring)
  rw [Real.div_rpow hc hη.le, Real.div_rpow hb h1η.le] at hamgm
  have hA : 0 < η ^ η := Real.rpow_pos_of_pos hη η
  have hB : 0 < (1 - η) ^ (1 - η) := Real.rpow_pos_of_pos h1η _
  have hl : warmGlowUtility η c b = c ^ η / η ^ η * (b ^ (1 - η) / (1 - η) ^ (1 - η)) := by
    unfold warmGlowUtility
    rw [Real.rpow_neg hη.le, Real.rpow_neg h1η.le]
    field_simp
  rw [hl]
  calc _ ≤ η * (c / η) + (1 - η) * (b / (1 - η)) := hamgm
    _ = c + b := by field_simp
    _ ≤ m := hm

/-- Acemoglu, (10.32)–(10.33), MS p. 399: `c = η m`, `b = (1 − η) m` exhaust the budget and give
utility exactly `m`; so the indirect utility of income `m` is `m`. -/
theorem equation_10_33 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {m : ℝ} (hm : 0 ≤ m) :
    η * m + (1 - η) * m = m ∧ warmGlowUtility η (η * m) ((1 - η) * m) = m := by
  have h1η : 0 < 1 - η := by linarith
  refine ⟨by ring, ?_⟩
  unfold warmGlowUtility
  rw [Real.mul_rpow hη.le hm, Real.mul_rpow h1η.le hm]
  have e1 : η ^ (-η) * η ^ η = 1 := by
    rw [← Real.rpow_add hη]; simp
  have e2 : (1 - η) ^ (-(1 - η)) * (1 - η) ^ (1 - η) = 1 := by
    rw [← Real.rpow_add h1η]; simp
  have e3 : m ^ η * m ^ (1 - η) = m := by
    rcases hm.eq_or_lt with h | h
    · subst h
      rw [Real.zero_rpow hη.ne']
      simp
    · rw [← Real.rpow_add h]; simp
  calc _ = (η ^ (-η) * η ^ η) * ((1 - η) ^ (-(1 - η)) * (1 - η) ^ (1 - η)) *
        (m ^ η * m ^ (1 - η)) := by ring
    _ = m := by rw [e1, e2, e3]; ring

/-- Acemoglu, Exercise 10.16, MS p. 416: (10.32) and (10.33) together: `(η m, (1 − η) m)`
maximises the warm-glow utility on the budget set and the maximum is `m`. -/
theorem exercise_10_16 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ η * m ∧ 0 ≤ (1 - η) * m ∧ η * m + (1 - η) * m ≤ m ∧
      warmGlowUtility η (η * m) ((1 - η) * m) = m ∧
      ∀ c b, 0 ≤ c → 0 ≤ b → c + b ≤ m → warmGlowUtility η c b ≤ m := by
  have h1η : 0 < 1 - η := by linarith
  exact ⟨mul_nonneg hη.le hm, mul_nonneg h1η.le hm, (equation_10_33 hη hη1 hm).1.le,
    (equation_10_33 hη hη1 hm).2, fun c b hc hb h => equation_10_32 hη hη1 hc hb h⟩

/-- Strict tangent-line inequality for a strictly convex function. -/
theorem warmGlow_strict_tangent {γ : ℝ → ℝ} {S : Set ℝ} (hγ : StrictConvexOn ℝ S γ) {x y d : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : y ≠ x) (hd : HasDerivAt γ d x) :
    γ x + d * (y - x) < γ y := by
  rcases lt_or_gt_of_ne hxy with h | h
  · have := hγ.slope_lt_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at this
    nlinarith
  · have := hγ.lt_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at this
    nlinarith

/-- Acemoglu, (10.34), MS p. 399: if `γ` is strictly convex on `[0, ∞)` and `h* ≥ 0` satisfies
`a w = γ'(h*/a)`, then `h*` is the unique maximiser over `h ≥ 0` of the indirect utility
`w h + R b − γ(h/a)` (10.33). -/
theorem equation_10_34 {γ γ' : ℝ → ℝ} (hγ : StrictConvexOn ℝ (Ici 0) γ)
    (hγ' : ∀ e, 0 ≤ e → HasDerivAt γ (γ' e) e) {a w R b hs : ℝ} (ha : 0 < a) (hs0 : 0 ≤ hs)
    (hfoc : a * w = γ' (hs / a)) {h : ℝ} (h0 : 0 ≤ h) (hne : h ≠ hs) :
    w * h + R * b - γ (h / a) < w * hs + R * b - γ (hs / a) := by
  have hne' : h / a ≠ hs / a := fun e => hne (by field_simp at e; linarith)
  have := warmGlow_strict_tangent hγ (div_nonneg hs0 ha.le) (div_nonneg h0 ha.le) hne'
    (hγ' _ (div_nonneg hs0 ha.le))
  rw [← hfoc] at this
  have e : a * w * (h / a - hs / a) = w * h - w * hs := by field_simp
  linarith

/-- Acemoglu, (10.34), MS p. 399 (necessity): an interior maximiser `h* > 0` of
`w h + R b − γ(h/a)` over `h ≥ 0` satisfies `a w = γ'(h*/a)`. -/
theorem equation_10_34_necessary {γ γ' : ℝ → ℝ} {a w R b hs : ℝ} (ha : 0 < a) (hs0 : 0 < hs)
    (hd : HasDerivAt γ (γ' (hs / a)) (hs / a))
    (hmax : ∀ h, 0 ≤ h → w * h + R * b - γ (h / a) ≤ w * hs + R * b - γ (hs / a)) :
    a * w = γ' (hs / a) := by
  have hloc : IsLocalMax (fun h => w * h + R * b - γ (h / a)) hs := by
    filter_upwards [Ioi_mem_nhds hs0] with h hh
    exact hmax h (le_of_lt hh)
  have hD : HasDerivAt (fun h => w * h + R * b - γ (h / a)) (w - γ' (hs / a) / a) hs := by
    have h1 := ((hasDerivAt_id hs).const_mul w).add_const (R * b)
    have h2 := hd.comp hs ((hasDerivAt_id' hs).div_const a)
    refine (h1.sub h2).congr_deriv ?_
    simp only [mul_one]
    ring
  have := hloc.hasDerivAt_eq_zero hD
  field_simp at this
  linarith

/-- Acemoglu, (10.35), MS p. 399: there are no income effects. If `h₁` and `h₂` maximise
`w h + R b_i − γ(h/a)` over `h ≥ 0` for two inherited bequests `b₁, b₂`, then `h₁ = h₂`
(strict convexity of `γ`). -/
theorem equation_10_35 {γ : ℝ → ℝ} (hγ : StrictConvexOn ℝ (Ici 0) γ) {a w R b₁ b₂ h₁ h₂ : ℝ}
    (ha : 0 < a) (h₁0 : 0 ≤ h₁) (h₂0 : 0 ≤ h₂)
    (hmax₁ : ∀ h, 0 ≤ h → w * h + R * b₁ - γ (h / a) ≤ w * h₁ + R * b₁ - γ (h₁ / a))
    (hmax₂ : ∀ h, 0 ≤ h → w * h + R * b₂ - γ (h / a) ≤ w * h₂ + R * b₂ - γ (h₂ / a)) :
    h₁ = h₂ := by
  by_contra hne
  have hne' : h₁ / a ≠ h₂ / a := fun e => hne (by field_simp at e; linarith)
  have hmid := hγ.2 (div_nonneg h₁0 ha.le) (div_nonneg h₂0 ha.le) hne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm0 : 0 ≤ (h₁ + h₂) / 2 := by linarith
  have e : (1 / 2 : ℝ) • (h₁ / a) + (1 / 2 : ℝ) • (h₂ / a) = (h₁ + h₂) / 2 / a := by
    simp only [smul_eq_mul]
    field_simp
  rw [e] at hmid
  simp only [smul_eq_mul] at hmid
  have := hmax₁ _ hm0
  have := hmax₂ h₁ h₁0
  nlinarith

/-- Acemoglu, (10.35), MS p. 399: if `γ'` is strictly increasing on `[0, ∞)` and the wage per
unit of human capital `w(κ)` is strictly increasing, the solution `h(κ) ≥ 0` of
`a w(κ) = γ'(h(κ)/a)` is strictly increasing in `κ`. -/
theorem equation_10_35_strictMono {γ' w hk : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hγ' : StrictMonoOn γ' (Ici 0)) (hw : StrictMonoOn w (Ioi 0)) (hk0 : ∀ κ, 0 < κ → 0 ≤ hk κ)
    (hfoc : ∀ κ, 0 < κ → a * w κ = γ' (hk κ / a)) : StrictMonoOn hk (Ioi 0) := by
  intro x hx y hy hxy
  by_contra hle
  rw [not_lt] at hle
  have h1 : γ' (hk y / a) ≤ γ' (hk x / a) :=
    hγ'.monotoneOn (div_nonneg (hk0 y hy) ha.le) (div_nonneg (hk0 x hx) ha.le)
      (div_le_div_of_nonneg_right hle ha.le)
  rw [← hfoc x hx, ← hfoc y hy] at h1
  have := hw hx hy hxy
  nlinarith

end WarmGlowPreferences

section LawOfMotion

/-- Acemoglu, (10.31) and MS p. 400: with `R = f'(κ)`, `w = f(κ) − κ f'(κ)` and `K = κ H`,
total income is `w H + R K = f(κ) H = Y`. -/
theorem equation_10_31_income (f : ℝ → ℝ) (κ H : ℝ) :
    (f κ - κ * deriv f κ) * H + deriv f κ * (κ * H) = f κ * H := by ring

/-- Acemoglu, (10.36), MS p. 400: if `K(t+1) = (1 − η) f(κ(t)) h(t)` (bequests `(1 − η) m`,
aggregated) and `κ(t) = K(t)/h(t)` with `h(t) > 0`, then
`κ(t+1) h(t+1) = (1 − η) f(κ(t)) h(t)`; with `h(t) = h(κ(t))` (10.35) this is (10.36). -/
theorem equation_10_36 {f hk : ℝ → ℝ} {η : ℝ} {K h κ : ℕ → ℝ} (hpos : ∀ t, 0 < h t)
    (hκ : ∀ t, κ t = K t / h t) (hK : ∀ t, K (t + 1) = (1 - η) * f (κ t) * h t)
    (hh : ∀ t, h t = hk (κ t)) (t : ℕ) :
    κ (t + 1) * hk (κ (t + 1)) = (1 - η) * f (κ t) * hk (κ t) := by
  rw [← hh, ← hh, hκ (t + 1), div_mul_cancel₀ _ (hpos (t + 1)).ne', hK]

/-- `f` from Chapter 2 is strictly increasing on `[0, ∞)`. -/
theorem warmGlow_f_strictMono {f : ℝ → ℝ} (hf : IntensiveTechnology f) :
    StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuous fun x hx => by
    rw [interior_Ici] at hx
    exact hf.marginal_positive x hx

/-- Acemoglu, (10.37), MS p. 400: there is a unique `κ* > 0` with `κ* = (1 − η) f(κ*)`
(Chapter 2's `discreteSolow_existsUnique_steady` with `s = 1 − η`, `δ = 1`). -/
theorem equation_10_37 {f : ℝ → ℝ} (hf : IntensiveTechnology f) {η : ℝ} (hη1 : η < 1) :
    ∃! κs : ℝ, 0 < κs ∧ κs = (1 - η) * f κs := by
  obtain ⟨k, ⟨hk, hfix⟩, huniq⟩ :=
    discreteSolow_existsUnique_steady hf.toWeak (s := 1 - η) (δ := 1) (by linarith) one_pos
  refine ⟨k, ⟨hk, by linarith⟩, fun y ⟨hy, hyfix⟩ => huniq y ⟨hy, by linarith⟩⟩

/-- Acemoglu, Proposition 10.2, MS p. 400: with `h(κ) > 0` for `κ > 0`, the law of motion (10.36)
has a unique positive steady state, `κ*` of (10.37). -/
theorem proposition_10_2 {f hk : ℝ → ℝ} (hf : IntensiveTechnology f) {η : ℝ} (hη1 : η < 1)
    (hpos : ∀ κ, 0 < κ → 0 < hk κ) :
    ∃! κs : ℝ, 0 < κs ∧ κs * hk κs = (1 - η) * f κs * hk κs := by
  have hiff : ∀ κ, 0 < κ → (κ * hk κ = (1 - η) * f κ * hk κ ↔ κ = (1 - η) * f κ) :=
    fun κ hκ => ⟨fun e => mul_right_cancel₀ (hpos κ hκ).ne' e, fun e => by rw [← e]⟩
  obtain ⟨k, ⟨hk0, hfix⟩, huniq⟩ := equation_10_37 hf hη1
  exact ⟨k, ⟨hk0, (hiff k hk0).mpr hfix⟩,
    fun y ⟨hy, hyfix⟩ => huniq y ⟨hy, (hiff y hy).mp hyfix⟩⟩

/-- Global dynamics of `κ(t+1) h(κ(t+1)) = p(κ(t)) h(κ(t))` (the form of (10.36)): if `h` is
positive and nondecreasing, `p` strictly increasing with a unique positive fixed point `κ*`
crossing the diagonal from above, and the equilibrium map `g` (defined by
`g(y) h(g(y)) = p(y) h(y)`) is continuous, then every positive path is monotone and converges to
`κ*` (EconomicGrowth's `attracting_orbit`). -/
theorem warmGlow_orbit {p hk g : ℝ → ℝ} {κs : ℝ} {κ : ℕ → ℝ} (hp : StrictMonoOn p (Ioi 0))
    (hκs : 0 < κs) (hfix : p κs = κs) (hbelow : ∀ y, 0 < y → y < κs → y < p y)
    (habove : ∀ y, κs < y → p y < y) (hpos : ∀ y, 0 < y → 0 < hk y)
    (hmono : MonotoneOn hk (Ioi 0)) (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = p y * hk y)
    (hgc : ContinuousOn g (Ioi 0)) (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = p (κ t) * hk (κ t)) :
    (κ 0 < κs → StrictMono κ ∧ ∀ t, κ t < κs) ∧
      (κs < κ 0 → StrictAnti κ ∧ ∀ t, κs < κ t) ∧
      (κ 0 = κs → ∀ t, κ t = κs) ∧ Tendsto κ atTop (𝓝 κs) := by
  -- `Φ(x) = x h(x)` is strictly increasing on `(0, ∞)`
  have hΦ : StrictMonoOn (fun x => x * hk x) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have h1 := hmono hx hy hxy.le
    have h2 := hpos x hx'
    simp only
    nlinarith
  have hinj : ∀ x y, 0 < x → 0 < y → x * hk x = y * hk y → x = y := fun x y hx hy e =>
    hΦ.injOn hx hy e
  have hlt : ∀ x y, 0 < x → 0 < y → x * hk x < y * hk y → x < y := fun x y hx hy e =>
    (hΦ.lt_iff_lt hx hy).mp e
  have hgmono : StrictMonoOn g (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    obtain ⟨hgx, hex⟩ := hg x hx'
    obtain ⟨hgy, hey⟩ := hg y hy'
    have hpy : 0 < p y := by
      have := mul_pos hgy (hpos _ hgy)
      rw [hey] at this
      exact pos_of_mul_pos_left this (hpos y hy').le
    have := hp hx hy hxy
    have h1 := hmono hx hy hxy.le
    have h2 := hpos x hx'
    refine hlt _ _ hgx hgy ?_
    rw [hex, hey]
    nlinarith
  have hsucc : ∀ t, κ (t + 1) = g (κ t) := fun t =>
    hinj _ _ (hκpos (t + 1)) (hg _ (hκpos t)).1 (by rw [hκ t, (hg _ (hκpos t)).2])
  have hgfix : g κs = κs := hinj _ _ (hg κs hκs).1 hκs (by rw [(hg κs hκs).2, hfix])
  have hgb : ∀ y, 0 < y → y < κs → y < g y := by
    intro y hy hys
    refine hlt _ _ hy (hg y hy).1 ?_
    rw [(hg y hy).2]
    exact mul_lt_mul_of_pos_right (hbelow y hy hys) (hpos y hy)
  have hga : ∀ y, κs < y → g y < y := by
    intro y hy
    have hy0 : 0 < y := hκs.trans hy
    refine hlt _ _ (hg y hy0).1 hy0 ?_
    rw [(hg y hy0).2]
    exact mul_lt_mul_of_pos_right (habove y hy) (hpos y hy0)
  obtain ⟨-, h1, h2, h3, -, h4⟩ :=
    Solow1956.DiscreteTime.Map.attracting_orbit hgmono hgc hκs hgfix hgb hga (hκpos 0) hsucc
  exact ⟨h1, h2, h3, h4⟩

/-- Below and above the steady state of (10.37): `(1 − η) f(y) > y` for `0 < y < κ*` and
`(1 − η) f(y) < y` for `y > κ*`. -/
theorem warmGlow_diagonal {f : ℝ → ℝ} (hf : IntensiveTechnology f) {s κs : ℝ} (hs : 0 < s)
    (hκs : 0 < κs) (hfix : κs = s * f κs) :
    (∀ y, 0 < y → y < κs → y < s * f y) ∧ (∀ y, κs < y → s * f y < y) := by
  have hav := hf.toWeak.average_strictAnti
  have hfk : f κs / κs = 1 / s := by
    rw [div_eq_div_iff hκs.ne' hs.ne']
    linarith
  constructor
  · intro y hy hys
    have := hav (show y ∈ Ioi 0 from hy) (show κs ∈ Ioi 0 from hκs) hys
    simp only [hfk] at this
    rw [lt_div_iff₀ hy, div_mul_eq_mul_div, div_lt_iff₀ hs] at this
    linarith
  · intro y hy
    have hy0 : 0 < y := hκs.trans hy
    have := hav (show κs ∈ Ioi 0 from hκs) (show y ∈ Ioi 0 from hy0) hy
    simp only [hfk] at this
    rw [div_lt_iff₀ hy0, div_mul_eq_mul_div, lt_div_iff₀ hs] at this
    linarith

/-- Acemoglu, Proposition 10.2 and MS p. 400 ("typically stable"): if the human capital choice
`h(κ)` of (10.35) is positive and nondecreasing and the equilibrium map defined by (10.36) is
continuous, every positive equilibrium path converges monotonically to `κ*`. -/
theorem proposition_10_2_convergence {f hk g : ℝ → ℝ} (hf : IntensiveTechnology f) {η : ℝ}
    (hη1 : η < 1) {κs : ℝ} (hκs : 0 < κs) (hfix : κs = (1 - η) * f κs)
    (hpos : ∀ y, 0 < y → 0 < hk y) (hmono : MonotoneOn hk (Ioi 0))
    (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = (1 - η) * f y * hk y)
    (hgc : ContinuousOn g (Ioi 0)) {κ : ℕ → ℝ} (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = (1 - η) * f (κ t) * hk (κ t)) :
    (κ 0 < κs → StrictMono κ ∧ ∀ t, κ t < κs) ∧
      (κs < κ 0 → StrictAnti κ ∧ ∀ t, κs < κ t) ∧
      (κ 0 = κs → ∀ t, κ t = κs) ∧ Tendsto κ atTop (𝓝 κs) := by
  have hs : 0 < 1 - η := by linarith
  obtain ⟨hb, ha⟩ := warmGlow_diagonal hf hs hκs hfix
  have hp : StrictMonoOn (fun y => (1 - η) * f y) (Ioi 0) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left ((warmGlow_f_strictMono hf) (Ioi_subset_Ici_self hx)
      (Ioi_subset_Ici_self hy) hxy) hs
  exact warmGlow_orbit (p := fun y => (1 - η) * f y) hp hκs hfix.symm hb ha hpos hmono hg hgc
    hκpos hκ

/-- Acemoglu, Exercise 10.17, MS p. 416: conditions for stability of the steady state of §10.5.
It suffices that `γ'` be strictly increasing (as for strictly convex differentiable `γ`) and that
the equilibrium map be continuous: then `h(κ)` is strictly increasing by (10.35) and every
positive path converges monotonically to `κ*` (global, hence local, stability). -/
theorem exercise_10_17 {f γ' hk g : ℝ → ℝ} (hf : IntensiveTechnology f) {η a : ℝ}
    (hη1 : η < 1) (ha : 0 < a) (hγ' : StrictMonoOn γ' (Ici 0))
    (hfoc : ∀ κ, 0 < κ → a * Solow1956.DiscreteTime.wage f κ = γ' (hk κ / a))
    (hpos : ∀ y, 0 < y → 0 < hk y)
    (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = (1 - η) * f y * hk y)
    (hgc : ContinuousOn g (Ioi 0)) {κ : ℕ → ℝ} (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = (1 - η) * f (κ t) * hk (κ t)) :
    ∃ κs, 0 < κs ∧ κs = (1 - η) * f κs ∧ Tendsto κ atTop (𝓝 κs) := by
  have hmono : MonotoneOn hk (Ioi 0) :=
    (equation_10_35_strictMono ha hγ' hf.wage_strictMono (fun κ hκ => (hpos κ hκ).le)
      hfoc).monotoneOn
  obtain ⟨κs, ⟨hκs, hfix⟩, -⟩ := equation_10_37 hf hη1
  exact ⟨κs, hκs, hfix,
    (proposition_10_2_convergence hf hη1 hκs hfix hpos hmono hg hgc hκpos hκ).2.2.2⟩

/-- Cobb–Douglas `f(κ) = κ^α` with quadratic effort cost `γ(e) = e²/2` (`γ' = id`): the human
capital choice of (10.35) is `h(κ) = a² (1 − α) κ^α`, i.e. `a w(κ) = γ'(h(κ)/a)`. -/
theorem warmGlow_cobbDouglas_foc {α a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    a * Solow1956.DiscreteTime.wage (fun y => y ^ α) κ = id (a ^ 2 * (1 - α) * κ ^ α / a) := by
  unfold Solow1956.DiscreteTime.wage
  rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl hκ.ne')).deriv, Real.rpow_sub_one hκ.ne']
  simp only [id]
  field_simp

/-- Non-vacuity of `exercise_10_17` and `proposition_10_2_convergence`: for `f(κ) = κ^α`,
`γ(e) = e²/2`, the equilibrium map is `g(y) = ((1 − η) y^{2α})^{1/(1+α)}`; equilibrium paths exist
(iterate `g`), and every positive equilibrium path converges to the `κ*` of (10.37). -/
theorem warmGlow_cobbDouglas_instance {α η a : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη1 : η < 1) (ha : 0 < a) :
    (∃ κ : ℕ → ℝ, (∀ t, 0 < κ t) ∧ ∀ t, κ (t + 1) * (a ^ 2 * (1 - α) * κ (t + 1) ^ α) =
      (1 - η) * κ t ^ α * (a ^ 2 * (1 - α) * κ t ^ α)) ∧
    ∀ κ : ℕ → ℝ, (∀ t, 0 < κ t) → (∀ t, κ (t + 1) * (a ^ 2 * (1 - α) * κ (t + 1) ^ α) =
      (1 - η) * κ t ^ α * (a ^ 2 * (1 - α) * κ t ^ α)) →
      ∃ κs, 0 < κs ∧ κs = (1 - η) * κs ^ α ∧ Tendsto κ atTop (𝓝 κs) := by
  have hf : IntensiveTechnology (fun y : ℝ => y ^ α) := by
    obtain ⟨he, ht⟩ := example_2_1_intensive hα hα1 one_pos
    rw [he] at ht
    simp only [one_mul] at ht
    exact IntensiveTechnology.of_technology ht
  have hs : 0 < 1 - η := by linarith
  have hc : 0 < a ^ 2 * (1 - α) := mul_pos (pow_pos ha 2) (by linarith)
  set g : ℝ → ℝ := fun y => ((1 - η) * (y ^ α * y ^ α)) ^ (1 + α)⁻¹ with hgdef
  have hgpos : ∀ y, 0 < y → 0 < g y := fun y hy => by
    have := Real.rpow_pos_of_pos hy α
    positivity
  have hg : ∀ y, 0 < y → 0 < g y ∧ g y * (a ^ 2 * (1 - α) * g y ^ α) =
      (1 - η) * y ^ α * (a ^ 2 * (1 - α) * y ^ α) := by
    intro y hy
    refine ⟨hgpos y hy, ?_⟩
    have hgy := hgpos y hy
    have hz : 0 ≤ (1 - η) * (y ^ α * y ^ α) := by
      have := Real.rpow_pos_of_pos hy α
      positivity
    have e1 : g y * g y ^ α = g y ^ (1 + α) := by
      rw [Real.rpow_add hgy, Real.rpow_one]
    have e2 : g y ^ (1 + α) = (1 - η) * (y ^ α * y ^ α) :=
      Real.rpow_inv_rpow hz (by linarith)
    calc g y * (a ^ 2 * (1 - α) * g y ^ α) = a ^ 2 * (1 - α) * (g y * g y ^ α) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hgc : ContinuousOn g (Ioi 0) := by
    have hin : ContinuousOn (fun y : ℝ => y ^ α) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    refine ((continuousOn_const.mul (hin.mul hin)).rpow_const fun x _ => Or.inr ?_)
    positivity
  have hpos : ∀ y, 0 < y → 0 < a ^ 2 * (1 - α) * y ^ α := fun y hy =>
    mul_pos hc (Real.rpow_pos_of_pos hy α)
  have hpos' : ∀ t, 0 < g^[t] 1 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hgpos _ ih
  refine ⟨⟨fun t => g^[t] 1, hpos', fun t => ?_⟩, fun κ hκpos hκ => ?_⟩
  · simp only
    rw [Function.iterate_succ_apply']
    exact (hg _ (hpos' t)).2
  · exact exercise_10_17 (γ' := id) hf hη1 ha strictMonoOn_id
      (fun κ hκ => warmGlow_cobbDouglas_foc ha hκ) hpos hg hgc hκpos hκ

/-- Acemoglu, Exercise 10.8, MS p. 415: with depreciation `δ`, `R = f'(κ) + 1 − δ` and total
income is `w H + R K = (f(κ) + (1 − δ) κ) H`; the wage, hence the human capital choice (10.35),
is unchanged. -/
theorem exercise_10_8_income (f : ℝ → ℝ) (δ κ H : ℝ) :
    (f κ - κ * deriv f κ) * H + (deriv f κ + 1 - δ) * (κ * H) = (f κ + (1 - δ) * κ) * H := by
  ring

/-- Acemoglu, Exercise 10.8, MS p. 415: with `δ ∈ (0, 1]` the law of motion becomes
`κ(t+1) h(κ(t+1)) = (1 − η)(f(κ(t)) + (1 − δ) κ(t)) h(κ(t))`; there is still a unique positive
steady state and (under the hypotheses of `proposition_10_2_convergence`) every positive
equilibrium path converges to it monotonically. -/
theorem exercise_10_8 {f hk g : ℝ → ℝ} (hf : IntensiveTechnology f) {η δ : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hpos : ∀ y, 0 < y → 0 < hk y)
    (hmono : MonotoneOn hk (Ioi 0))
    (hg : ∀ y, 0 < y → 0 < g y ∧ g y * hk (g y) = (1 - η) * (f y + (1 - δ) * y) * hk y)
    (hgc : ContinuousOn g (Ioi 0)) {κ : ℕ → ℝ} (hκpos : ∀ t, 0 < κ t)
    (hκ : ∀ t, κ (t + 1) * hk (κ (t + 1)) = (1 - η) * (f (κ t) + (1 - δ) * κ t) * hk (κ t)) :
    ∃ κs, 0 < κs ∧ κs = (1 - η) * (f κs + (1 - δ) * κs) ∧
      (∀ y, 0 < y → y = (1 - η) * (f y + (1 - δ) * y) → y = κs) ∧ Tendsto κ atTop (𝓝 κs) := by
  have hs : 0 < 1 - η := by linarith
  set d := 1 - (1 - η) * (1 - δ) with hd
  have hd0 : 0 < d := by
    have : (1 - η) * (1 - δ) < 1 := by nlinarith
    linarith
  have hiff : ∀ y, y = (1 - η) * (f y + (1 - δ) * y) ↔ (1 - η) * f y = d * y := fun y => by
    constructor <;> intro h <;> linarith
  obtain ⟨κs, ⟨hκs, hfix⟩, huniq⟩ := discreteSolow_existsUnique_steady hf.toWeak hs hd0
  have hfix' : κs = (1 - η) / d * f κs := by
    field_simp
    linarith
  obtain ⟨hb, ha⟩ := warmGlow_diagonal hf (div_pos hs hd0) hκs hfix'
  have hp : StrictMonoOn (fun y => (1 - η) * (f y + (1 - δ) * y)) (Ioi 0) := by
    intro x hx y hy hxy
    have := (warmGlow_f_strictMono hf) (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy
    have : (1 - δ) * x ≤ (1 - δ) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith)
    simp only
    nlinarith
  have hb' : ∀ y, 0 < y → y < κs → y < (1 - η) * (f y + (1 - δ) * y) := by
    intro y hy hys
    have := hb y hy hys
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd0] at this
    linarith
  have ha' : ∀ y, κs < y → (1 - η) * (f y + (1 - δ) * y) < y := by
    intro y hy
    have := ha y hy
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd0] at this
    linarith
  refine ⟨κs, hκs, (hiff κs).mpr hfix, fun y hy e => huniq y ⟨hy, (hiff y).mp e⟩, ?_⟩
  exact (warmGlow_orbit (p := fun y => (1 - η) * (f y + (1 - δ) * y)) hp hκs
    ((hiff κs).mpr hfix).symm hb' ha' hpos hmono hg hgc hκpos hκ).2.2.2

end LawOfMotion

end Acemoglu.HumanCapital
