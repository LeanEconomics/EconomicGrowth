/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXDynamics
import AcemogluStructuralChange.HouseholdNecessity

/-!
# Kongsamut–Rebelo–Xie: necessity of the household's maximum-principle conditions

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 816–820 (Propositions
20.2–20.4, Exercises 20.4 (1), 20.5). The first pass took the household's reduced costate and
transversality conditions (`krx_MaxPrinciple`) as a per-path hypothesis. Here they are derived
from household optimality (`krx_Equilibrium.household`), by the direct variational arguments of
`HouseholdNecessity` (no Pontryagin principle).

* `krx_deriv_continuousOn`: `f'` is continuous on `(0, ∞)` for `f` strictly concave and
  differentiable there (monotone + Darboux), so the equilibrium interest rate is continuous on
  `[0, ∞)` (`krx_r_continuousOn`).
* `krx_equilibrium_necessity`: in every equilibrium (standing assumptions on `f`), the costate
  `μ = A Z^{−ε}` obeys `μ̇ = −(r − ρ)μ` on `[0, ∞)` (Euler equation); the transversality
  expression has lim inf `0`; it tends to `0` if the discounted per-capita capital
  `exp(−∫_0^t (r − n)) K/L` converges.
* `krx_maxPrinciple_of_equilibrium`, `krx_maxPrinciple_iff_converges`: an equilibrium satisfies
  `krx_MaxPrinciple` iff its discounted per-capita capital converges. (`KRXTransversality`
  proves the convergence when a steady state exists.)
* `krx_maxPrinciple_of_cgp`: **every constant growth path satisfies `krx_MaxPrinciple`**, with
  no further hypothesis (along a CGP the transversality expression is `C e^{βt}`, and lim inf `0`
  forces `β < 0`).
* Unconditional versions of the results that assumed `krx_MaxPrinciple`:
  `krx_cgp_necessary_unconditional`, `proposition_20_4_unconditional`,
  `exercise_20_5_unconditional`, `equation_20_22_unconditional`,
  `krx_cgp_employment_unconditional`, `krx_cgp_capital_share_unconditional`,
  `proposition_20_3_unconditional`, `exercise_20_4_1_unconditional` (no BGP at all when
  `g ≠ 0` and `γ^A > 0` or `γ^S > 0`), and `proposition_20_2_unconditional` (the corrected
  Euler equation (20.18) in every equilibrium).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXNecessity

/-- For `f` strictly concave on `[0, ∞)` and differentiable on `(0, ∞)`, `f'` is continuous on
`(0, ∞)`: it is monotone, and by Darboux's theorem its image of `(0, ∞)` is an interval. -/
theorem krx_deriv_continuousOn {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ f k) : ContinuousOn (deriv f) (Ioi 0) := by
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  have himg : OrdConnected (deriv f '' Ioi 0) :=
    (convex_Ioi (0 : ℝ)).ordConnected.image_deriv fun x hx => hdiff x hx
  have hmono : MonotoneOn (fun y => -deriv f y) (Ioi 0) := fun a ha b hb hab =>
    neg_le_neg (hanti.antitoneOn ha hb hab)
  have hmid : ∀ p q v : ℝ, 0 < p → 0 < q → deriv f p ≤ v → v ≤ deriv f q →
      ∃ c ∈ Ioi (0 : ℝ), deriv f c = v := fun p q v hp hq h1 h2 => by
    obtain ⟨c, hc, hcv⟩ := himg.out ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨h1, h2⟩
    exact ⟨c, hc, hcv⟩
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hc : ContinuousAt (fun y => -deriv f y) x := by
    refine continuousAt_of_monotoneOn_of_exists_between hmono (Ioi_mem_nhds hx0) ?_ ?_
    · intro b hb
      have hlt : deriv f x < deriv f (x / 2) := hanti (half_pos hx0) hx0 (by linarith)
      have hb1 : b ≤ max b (-deriv f (x / 2)) := le_max_left _ _
      have hb2 : -deriv f (x / 2) ≤ max b (-deriv f (x / 2)) := le_max_right _ _
      have hb3 : max b (-deriv f (x / 2)) < -deriv f x := max_lt hb (by linarith)
      obtain ⟨c, hc, hcv⟩ := hmid x (x / 2) (-((max b (-deriv f (x / 2)) + -deriv f x) / 2))
        hx0 (half_pos hx0) (by linarith) (by linarith)
      refine ⟨c, hc, ?_⟩
      simp only [hcv, neg_neg, mem_Ioo]
      constructor <;> linarith
    · intro b hb
      have hlt : deriv f (2 * x) < deriv f x :=
        hanti hx0 (show (0 : ℝ) < 2 * x by linarith) (by linarith)
      have hb1 : min b (-deriv f (2 * x)) ≤ b := min_le_left _ _
      have hb2 : min b (-deriv f (2 * x)) ≤ -deriv f (2 * x) := min_le_right _ _
      have hb3 : -deriv f x < min b (-deriv f (2 * x)) := lt_min hb (by linarith)
      obtain ⟨c, hc, hcv⟩ := hmid (2 * x) x (-((min b (-deriv f (2 * x)) + -deriv f x) / 2))
        (by linarith) hx0 (by linarith) (by linarith)
      refine ⟨c, hc, ?_⟩
      simp only [hcv, neg_neg, mem_Ioo]
      constructor <;> linarith
  have h2 : ContinuousAt (fun y => -(-deriv f y)) x := hc.neg
  exact (h2.congr (Eventually.of_forall fun y => neg_neg (deriv f y))).continuousWithinAt

/-- In every equilibrium (standing assumptions on `f`) the interest rate is continuous on
`[0, ∞)`: `r = B^M f'(K/(XL))` there. -/
theorem krx_r_continuousOn {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ContinuousOn P.r (Ici 0) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hfc := krx_deriv_continuousOn hconc hdiff
  have hkc : ContinuousOn (fun t => P.K t / (krx_X E t * krx_L E t)) (Ici 0) := fun t ht =>
    ((h.manufacturing t ht).continuousAt.div ((krx_X_hasDerivAt E t).continuousAt.mul
      (krx_L_hasDerivAt E t).continuousAt)
      (mul_pos (krx_X_pos hE t) (krx_L_pos hE t)).ne').continuousWithinAt
  have hc : ContinuousOn (fun t => E.BM * deriv E.f (P.K t / (krx_X E t * krx_L E t)))
      (Ici 0) := continuousOn_const.mul (hfc.comp hkc fun t ht => (hF t ht).2.2.2.2.2.1)
  refine hc.congr fun t ht => ?_
  rw [h.rM t ht, (hF t ht).2.1]

/-- **Necessity of the household's conditions in every equilibrium** (Acemoglu §20.1,
MS pp. 818–819). Let `f` be strictly concave on `[0, ∞)`, differentiable with `f' > 0` on
`(0, ∞)`, `f(0) ≥ 0`. In every competitive equilibrium there is a costate `μ` with
`μ = A Z^{−ε}` and `μ̇ = −(r − ρ)μ` on `[0, ∞)`; the transversality expression
`e^{−(ρ−n)t}μ(t)K(t)/L(t)` is below every `η > 0` at arbitrarily late dates; and it tends to `0`
whenever the discounted per-capita capital `exp(−∫_0^t (r − n)) K(t)/L(t)` converges. -/
theorem krx_equilibrium_necessity {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → μ t = krx_scale E * krx_Z E P t ^ (-krx_ε E)) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (-(P.r t - E.ρ) * μ t) t) ∧
      (∀ η > 0, ∃ᶠ T in atTop, Real.exp (-(E.ρ - E.n) * T) * μ T * (P.K T / krx_L E T) < η) ∧
      ((∃ L, Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop
          (𝓝 L)) →
        Tendsto (fun t => Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t)) atTop
          (𝓝 0)) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hred := krx_householdOptimal_reduce (θ := E.θ) hA hM hS hpA hpS
    (fun t ht => (hF t ht).2.2.2.1) (fun t ht => (hF t ht).2.2.2.2.1) h.household
    (fun t ht => (hF t ht).2.2.2.2.2.2.2.1) (fun t ht => (hF t ht).2.2.2.2.2.2.2.2.1)
    (fun t ht => (hF t ht).2.2.2.2.2.2.2.2.2)
  have hu'c : ContinuousOn (fun y : ℝ => krx_scale E * y ^ (-krx_ε E)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy))
  obtain ⟨μ, hμ, hμd, hlim, htvc⟩ := krx_household_necessity
    (u' := fun y => krx_scale E * y ^ (-krx_ε E))
    (krx_r_continuousOn hE hconc hdiff hfpos hf0 h)
    (fun y hy => stoneGeary_reducedUtility_hasDerivAt hE.θ_ne_one hA hM hS hpA hpS hy) hu'c
    (fun y hy => mul_pos (stoneGeary_scale_pos hA hM hS hpA hpS) (Real.rpow_pos_of_pos hy _))
    hred
  exact ⟨μ, hμ, hμd, hlim, htvc⟩

/-- An equilibrium whose discounted per-capita capital converges satisfies the household's
maximum-principle conditions. -/
theorem krx_maxPrinciple_of_equilibrium {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    (hconv : ∃ L, Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop
      (𝓝 L)) : krx_MaxPrinciple E P := by
  obtain ⟨μ, hμ, hμd, -, htvc⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  exact ⟨μ, hμ, hμd, htvc hconv⟩

/-- **`krx_MaxPrinciple` characterised.** An equilibrium satisfies the household's
maximum-principle conditions iff its discounted per-capita capital
`exp(−∫_0^t (r − n)) K(t)/L(t)` converges (and then the limit is `0`). -/
theorem krx_maxPrinciple_iff_converges {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    krx_MaxPrinciple E P ↔
      ∃ L, Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop
        (𝓝 L) := by
  refine ⟨fun ⟨μ, hμ, hμd, htvc⟩ => ⟨0, ?_⟩,
    krx_maxPrinciple_of_equilibrium hE hconc hdiff hfpos hf0 h⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  set R := krx_nec_rext P.r with hRd
  have hRc : Continuous R := krx_nec_rext_continuous (krx_r_continuousOn hE hconc hdiff hfpos hf0 h)
  have hR : ∀ t, 0 ≤ t → R t = P.r t := fun t ht => krx_nec_rext_eq ht
  have hμdR : ∀ t, 0 ≤ t → HasDerivAt μ (-(R t - E.ρ) * μ t) t := fun t ht => by
    rw [hR t ht]; exact hμd t ht
  have hμ0 : 0 < μ 0 := by
    rw [hμ 0 le_rfl]
    exact mul_pos (stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
      (krx_pS_pos hE)) (Real.rpow_pos_of_pos (hF 0 le_rfl).2.2.2.2.2.2.1 _)
  have h1 := htvc.const_mul (μ 0)⁻¹
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(household_costate_formula (n := E.n) hRc hμdR ht).2, krx_nec_discount_congr hR ht]
  field_simp

/-- **Every constant growth path satisfies the household's maximum-principle conditions**
(standing assumptions on `f`). The Euler equation holds in every equilibrium; along a CGP, `Z`
grows at a constant rate, so `r` and `k = K/(XL)` are constant for `t > 0` and the transversality
expression is `C e^{βt}` with `C > 0`; its lim inf being `0` forces `β < 0`. -/
theorem krx_maxPrinciple_of_cgp {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hcgp : krx_CGP E P) :
    krx_MaxPrinciple E P := by
  obtain ⟨h, gc, hgc⟩ := hcgp
  obtain ⟨μ, hμ, hμd, hlim, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  refine ⟨μ, hμ, hμd, ?_⟩
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBM := hE.BM_pos
  have hε := hE.ε_pos
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  set Z := krx_Z E P with hZdef
  set kk : ℝ → ℝ := fun t => P.K t / (krx_X E t * krx_L E t) with hkk
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => (hF t ht).2.2.2.2.2.2.1
  -- `Z` grows at the constant rate `gZ = gc/Ση`
  have hcZ : ∀ t, 0 ≤ t → krx_c E P t =
      stoneGeary_kappa E.ηA E.ηM E.ηS (krx_pA E) (krx_pS E) * Z t ^ (E.ηA + E.ηM + E.ηS) :=
    fun t ht => by
      obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht
      simp only [krx_c]
      rw [f1, f2, f3]
      exact stoneGeary_aggregator_demand hA hM hS hpA hpS (hZpos t ht)
  set gZ := gc / (E.ηA + E.ηM + E.ηS) with hgZ
  have hZexp : ∀ t, 0 ≤ t → Z t = Z 0 * Real.exp (gZ * t) := fun t ht => by
    have e := hgc t ht
    rw [hcZ t ht, hcZ 0 le_rfl, mul_assoc] at e
    have e2 := mul_left_cancel₀ (stoneGeary_kappa_pos hA hM hS hpA hpS).ne' e
    have h1 : Z t = (Z t ^ (E.ηA + E.ηM + E.ηS)) ^ (E.ηA + E.ηM + E.ηS)⁻¹ :=
      (Real.rpow_rpow_inv (hZpos t ht).le hs.ne').symm
    rw [h1, e2, Real.mul_rpow (Real.rpow_pos_of_pos (hZpos 0 le_rfl) _).le (Real.exp_pos _).le,
      Real.rpow_rpow_inv (hZpos 0 le_rfl).le hs.ne', ← Real.exp_mul]
    congr 2
    simp only [hgZ]
    field_simp
  -- Euler: `r = ρ + ε gZ` for `t > 0`, so `k` is constant there
  have hZd : ∀ t, 0 < t → HasDerivAt Z (gZ * Z t) t := fun t ht => by
    have h1 := ((hasDerivAt_id' t).const_mul gZ).exp.const_mul (Z 0)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hZexp s (le_of_lt hs)
    · rw [hZexp t ht.le]; ring
  have hr : ∀ t, 0 < t → P.r t = E.ρ + krx_ε E * gZ := fun t ht => by
    have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hε.ne' hZpos hμ hμd ht).1
    have h2 := h1.unique (hZd t ht)
    have hZt := hZpos t ht.le
    field_simp at h2
    simp only [krx_ε]
    linarith
  have hkpos : ∀ t, 0 ≤ t → 0 < kk t := fun t ht => (hF t ht).2.2.2.2.2.1
  have hrk : ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f (kk t) := fun t ht => by
    rw [h.rM t ht, (hF t ht).2.1]
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  set kbar := kk 1 with hkbar
  have hkconst : ∀ t, 0 < t → kk t = kbar := fun t ht => by
    have e : E.BM * deriv E.f (kk t) = E.BM * deriv E.f (kk 1) := by
      rw [← hrk t ht.le, ← hrk 1 zero_le_one, hr t ht, hr 1 one_pos]
    exact hanti.injOn (hkpos t ht.le) (hkpos 1 zero_le_one) (mul_left_cancel₀ hBM.ne' e)
  have hkb : 0 < kbar := hkpos 1 zero_le_one
  have hKL : ∀ t, 0 < t → P.K t / krx_L E t = kbar * krx_X E t := fun t ht => by
    have e := hkconst t ht
    simp only [hkk] at e
    rw [← e]
    field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  -- the transversality expression is `C e^{βt}`
  have hZ0 := hZpos 0 le_rfl
  set β := -(E.ρ - E.n) - krx_ε E * gZ + E.g with hβ
  set C := krx_scale E * Z 0 ^ (-krx_ε E) * kbar * E.X0 with hC
  have hCpos : 0 < C := by
    have := stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS
    have := Real.rpow_pos_of_pos hZ0 (-krx_ε E)
    have := hE.X0_pos
    simp only [hC, krx_scale]
    positivity
  have hform : ∀ t, 0 < t → Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t) =
      C * Real.exp (β * t) := fun t ht => by
    rw [hμ t ht.le, hKL t ht, hZexp t ht.le, Real.mul_rpow hZ0.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    simp only [hC, hβ, krx_X]
    rw [show (-(E.ρ - E.n) - krx_ε E * gZ + E.g) * t =
        -(E.ρ - E.n) * t + gZ * t * -krx_ε E + E.g * t by ring, Real.exp_add, Real.exp_add]
    ring
  have hβneg : β < 0 := by
    by_contra hb
    push Not at hb
    obtain ⟨T, hT, hT0⟩ := ((hlim C hCpos).and_eventually (eventually_gt_atTop 0)).exists
    rw [hform T hT0] at hT
    have : 1 ≤ Real.exp (β * T) := Real.one_le_exp (mul_nonneg hb hT0.le)
    nlinarith
  have h1 := (krx_exp_neg_tendsto (d := -β) (by linarith)).const_mul C
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hform t ht, neg_neg]

/-- Acemoglu, Proposition 20.4 ("only if"; Exercise 20.5 (1)), with `g ≠ 0`, **unconditional**:
every CGP has (20.21), a constant `k ≡ k̄` with `B^M f'(k̄) = ρ + εg`, and `Z` growing at `g`
(`krx_cgp_necessary` without the hypothesis `krx_MaxPrinciple`). -/
theorem krx_cgp_necessary_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) :
    krx_Δ E = 0 ∧ ∃ kbar : ℝ, 0 < kbar ∧ E.BM * deriv E.f kbar = E.ρ + krx_ε E * E.g ∧
      (∀ t, 0 ≤ t → P.K t = kbar * krx_X E t * krx_L E t) ∧
      ∀ t, 0 ≤ t → krx_Z E P t = krx_Z E P 0 * Real.exp (E.g * t) :=
  krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp)

/-- Acemoglu, Proposition 20.4 (1), MS p. 819, **unconditional**: with `g ≠ 0`, if a CGP
exists then (20.21) `γ^A/B^A = γ^S/B^S` holds. -/
theorem proposition_20_4_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0) :
    (∃ P, krx_CGP E P) → E.γA / E.BA = E.γS / E.BS := fun ⟨_, hP⟩ =>
  (krx_Δ_eq_zero_iff hE).mp (krx_cgp_necessary_unconditional hE hconc hdiff hfpos hf0 hg hP).1

/-- Acemoglu, Exercise 20.5, MS p. 845, **unconditional** (`exercise_20_5` without
`krx_MaxPrinciple`). -/
theorem exercise_20_5_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) :
    ∃ kstar, 0 < kstar ∧ E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g ∧
      (∀ k, 0 < k → E.BM * deriv E.f k = E.ρ + krx_ε E * E.g → k = kstar) ∧
      (∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = kstar) ∧
      (E.ηA + E.ηM + E.ηS = 1 → krx_ε E = E.θ) :=
  exercise_20_5 hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp)

/-- Acemoglu, (20.22), MS p. 820, **unconditional**: in every CGP (`g ≠ 0`),
`ċ^A = g(c^A − γ^A)`, `ċ^M = g c^M`, `ċ^S = g(c^S + γ^S)` at every `t > 0`. -/
theorem equation_20_22_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.cA (E.g * (P.cA t - E.γA)) t ∧ HasDerivAt P.cM (E.g * P.cM t) t ∧
      HasDerivAt P.cS (E.g * (P.cS t + E.γS)) t :=
  equation_20_22 hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp) ht

/-- Acemoglu, Proposition 20.4, MS p. 820, sectoral employment (corrected), **unconditional**
(`krx_cgp_employment` without `krx_MaxPrinciple`). -/
theorem krx_cgp_employment_unconditional {E : krx_Economy} {P : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0) (hcgp : krx_CGP E P) {kstar t : ℝ}
    (hk : ∀ s, 0 ≤ s → P.K s / (krx_X E s * krx_L E s) = kstar) (ht : 0 < t) :
    HasDerivAt P.LA (E.n * P.LA t - E.g * (E.γA * krx_L E t /
        (E.BA * krx_X E t * E.f kstar))) t ∧
      HasDerivAt P.LM (E.n * P.LM t) t ∧
      HasDerivAt P.LS (E.n * P.LS t + E.g * (E.γS * krx_L E t /
        (E.BS * krx_X E t * E.f kstar))) t :=
  krx_cgp_employment hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp) hk ht

/-- Acemoglu, Proposition 20.4, MS p. 820 (constant interest rate and capital share),
**unconditional** (`krx_cgp_capital_share` without `krx_MaxPrinciple`). -/
theorem krx_cgp_capital_share_unconditional {E : krx_Economy} {P : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0) (hcgp : krx_CGP E P) :
    ∃ kstar, 0 < kstar ∧ ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f kstar ∧
      P.r t * P.K t = kstar * deriv E.f kstar / E.f kstar *
        (E.BM * krx_X E t * krx_L E t * E.f kstar) :=
  krx_cgp_capital_share hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp)

/-- Acemoglu, Proposition 20.3, MS p. 819 (Exercise 20.4 (1)), with `g ≠ 0`,
**unconditional**: if `γ^A > 0` or `γ^S > 0`, no balanced growth path exists at all. A BGP with
common rate `0` is a CGP, which satisfies `krx_MaxPrinciple` (`krx_maxPrinciple_of_cgp`) and is
excluded by `proposition_20_3`; with a nonzero common rate, (20.19)–(20.20) at all dates force
`γ^A = γ^S = 0`. -/
theorem proposition_20_3_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P := by
  rintro ⟨P, hbgp⟩
  have ⟨h, gb, hgb⟩ := hbgp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  by_cases hgb0 : gb = 0
  · have hcgp : krx_CGP E P := ⟨h, 0, fun t ht => by
      obtain ⟨e1, e2, e3⟩ := hgb t ht
      rw [hgb0, zero_mul, Real.exp_zero, mul_one] at e1 e2 e3
      simp only [krx_c, e1, e2, e3, zero_mul, Real.exp_zero, mul_one]⟩
    exact proposition_20_3 hE hconc hdiff hfpos hf0 hg hγ
      ⟨P, hbgp, krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp⟩
  · have h19 : ∀ t, 0 ≤ t → krx_pA E * (P.cA t - E.γA) / E.ηA = P.cM t / E.ηM ∧
        krx_pS E * (P.cS t + E.γS) / E.ηS = P.cM t / E.ηM := fun t ht => by
      obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht
      rw [f1, f2, f3]
      exact ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩
    have hA' : ∀ t, 0 < t → (krx_pA E * P.cA 0 * E.ηM - E.ηA * P.cM 0) * Real.exp (gb * t) +
        (-(krx_pA E * E.γA * E.ηM)) = 0 := fun t ht => by
      have e := (h19 t ht.le).1
      obtain ⟨e1, e2, -⟩ := hgb t ht.le
      rw [e1, e2, div_eq_div_iff hA.ne' hM.ne'] at e
      linear_combination e
    have hS' : ∀ t, 0 < t → (krx_pS E * P.cS 0 * E.ηM - E.ηS * P.cM 0) * Real.exp (gb * t) +
        krx_pS E * E.γS * E.ηM = 0 := fun t ht => by
      have e := (h19 t ht.le).2
      obtain ⟨-, e2, e3⟩ := hgb t ht.le
      rw [e3, e2, div_eq_div_iff hS.ne' hM.ne'] at e
      linear_combination e
    obtain ⟨-, hγA⟩ := krx_two_exp hgb0 hA'
    obtain ⟨-, hγS⟩ := krx_two_exp hgb0 hS'
    have hγA0 : E.γA = 0 := by
      have : krx_pA E * E.γA * E.ηM = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exact h2
      · linarith
    have hγS0 : E.γS = 0 := by
      rcases mul_eq_zero.mp hγS with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exact h2
      · linarith
    rcases hγ with h1 | h1 <;> linarith

/-- Acemoglu, Exercise 20.4 (1), MS p. 844, **unconditional**
(`proposition_20_3_unconditional`). -/
theorem exercise_20_4_1_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P :=
  proposition_20_3_unconditional hE hconc hdiff hfpos hf0 hg hγ

/-- Acemoglu, Proposition 20.2, (20.18) corrected, MS p. 819, **unconditional**: in every
equilibrium (standing assumptions on `f`), at every `t > 0`, `ċ^M = c^M (r − ρ)/ε` with
`ε = 1 − (1 − θ)Ση` (the printed `(r − ρ)/θ` when `Ση = 1`). Only the Euler part of the
necessity theorem is used. -/
theorem proposition_20_2_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∀ t, 0 < t → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t ∧
      (E.ηA + E.ηM + E.ηS = 1 → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / E.θ)) t) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  obtain ⟨μ, hμ, hμd, -, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  intro t ht
  have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
    (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hE.ε_pos.ne'
    (fun s hs => (hF s hs).2.2.2.2.2.2.1) hμ hμd ht).2
  have h2 : HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t := by
    rw [(hF t ht.le).2.2.2.2.2.2.2.2.1]
    exact krx_hasDerivAt_of_eqOn (fun s hs => (hF s hs).2.2.2.2.2.2.2.2.1) h1 ht
  refine ⟨h2, fun h1' => ?_⟩
  have : krx_ε E = E.θ := by simp only [krx_ε, stoneGeary_elasticity, h1']; ring
  rwa [this] at h2

end KRXNecessity

end Acemoglu.StructuralChange
