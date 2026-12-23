/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXEquilibrium

/-!
# Kongsamut–Rebelo–Xie: no balanced growth, constant growth paths (Props 20.3–20.4)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 819–820, Propositions 20.3
and 20.4, Exercises 20.4 (1) and 20.5.

* `krx_CGP`: an equilibrium whose aggregate consumption (20.3) grows at a constant rate (taken
  for all `t ≥ 0`, as in the proposition's "`k(t) = k*` for all `t`"); `krx_BGP`: all three
  per-capita consumptions grow at one common constant rate.
* `krx_cgp_exists` (Proposition 20.4, "if"): under (20.21), with `B^M f'(k*) = ρ + εg`,
  `ρ − n > (1 − θ)Ση·g`, `K(0) = k*X(0)L(0)` and services demand positive at `t = 0`, the path
  with `k ≡ k*`, `Z = z*X` is a CGP satisfying the household's maximum principle.
* `krx_cgp_necessary` (Proposition 20.4, "only if"): if `g ≠ 0`, every CGP that satisfies the
  maximum-principle conditions has (20.21), `k ≡ k̄` with `B^M f'(k̄) = ρ + εg`, and `Z` growing at
  rate `g`. The proof equates `Z(t) + Δ = X(t)(B^M f(k̄) − (n + g)k̄)` and separates exponentials
  (`krx_three_exp`); the transversality condition excludes the stationary-`Z` case.
* `proposition_20_4`, `exercise_20_5` (with `k*` characterised by `B^M f'(k*) = ρ + εg`;
  `ρ + θg` when `Ση = 1`).
* `proposition_20_3`, `exercise_20_4_1`: with `g ≠ 0` and `γ^A > 0` or `γ^S > 0`, no BGP satisfying
  the maximum principle exists.
* In every CGP: (20.22) (`equation_20_22`), employment growth (corrected, `krx_cgp_employment`),
  constant interest rate and constant capital share (`krx_cgp_capital_share`).

Corrections (see the counterexamples in `KRXCounterexamples`): the hypothesis `g ≠ 0` is needed
in Propositions 20.3 and 20.4; existence also needs `K(0) = k*X(0)L(0)`; Prop 20.4's employment
growth rates miss a factor `L(t)`; the transversality condition needs `ρ − n > (1 − θ)Ση·g`.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXGrowth

/-- Aggregate per-capita consumption (20.3) along a path. -/
noncomputable def krx_c (E : krx_Economy) (P : krx_Path) (t : ℝ) : ℝ :=
  stoneGeary_aggregator E.ηA E.ηM E.ηS E.γA E.γS (P.cA t) (P.cM t) (P.cS t)

/-- Acemoglu, MS p. 819: a constant growth path — an equilibrium in which aggregate consumption
grows at a constant rate. -/
def krx_CGP (E : krx_Economy) (P : krx_Path) : Prop :=
  krx_Equilibrium E P ∧ ∃ gc : ℝ, ∀ t, 0 ≤ t → krx_c E P t = krx_c E P 0 * Real.exp (gc * t)

/-- Acemoglu, MS p. 819: a balanced growth path — an equilibrium in which consumption of all
three goods grows at the same constant rate. -/
def krx_BGP (E : krx_Economy) (P : krx_Path) : Prop :=
  krx_Equilibrium E P ∧ ∃ gb : ℝ, ∀ t, 0 ≤ t → P.cA t = P.cA 0 * Real.exp (gb * t) ∧
    P.cM t = P.cM 0 * Real.exp (gb * t) ∧ P.cS t = P.cS 0 * Real.exp (gb * t)

/-- Normalised CGP consumption `z* = B^M f(k*) − (n + g)k*`. -/
noncomputable def krx_zstar (E : krx_Economy) (kstar : ℝ) : ℝ :=
  E.BM * E.f kstar - (E.n + E.g) * kstar

/-- `e^{−dt} → 0` for `d > 0`. -/
theorem krx_exp_neg_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t => Real.exp (-d * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd) tendsto_id)

/-- Acemoglu, Proposition 20.4, MS p. 819 ("if"), with the hypotheses it needs. Let (20.21)
hold, `n, g ≥ 0`, `f` strictly concave on `[0, ∞)`, differentiable with continuous `f'` on
`(0, ∞)`, `f(0) ≥ 0`; let `k* > 0` solve `B^M f'(k*) = ρ + εg` (`ε = 1 − (1 − θ)Ση`), let
`ρ − n > (1 − ε)g = (1 − θ)Ση·g`, `K(0) = k*X(0)L(0)` and let services demand be positive at
`t = 0`. Then the path with `k ≡ k*` and `Z = z*X` is a CGP satisfying the household's maximum
principle, with constant interest rate `r = B^M f'(k*)`. -/
theorem krx_cgp_exists {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfc : ContinuousOn (deriv E.f) (Ioi 0)) (hf0 : 0 ≤ E.f 0) (hn : 0 ≤ E.n) (hg : 0 ≤ E.g)
    (hΔ : krx_Δ E = 0) {kstar : ℝ} (hk0 : 0 < kstar)
    (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (hd : 0 < E.ρ - E.n - (1 - krx_ε E) * E.g) (hK0 : E.K0 = kstar * E.X0 * E.L0)
    (hserv : E.γS < E.ηS * (krx_zstar E kstar * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E)) :
    krx_CGP E (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)) ∧
      krx_MaxPrinciple E (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)) ∧
      (∀ t, 0 ≤ t → (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)).K t /
        (krx_X E t * krx_L E t) = kstar) ∧
      (∀ t, 0 ≤ t → (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)).r t =
        E.BM * deriv E.f kstar) := by
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hBM := hE.BM_pos
  set d := E.ρ - E.n - (1 - krx_ε E) * E.g with hdd
  have hW := (krx_wage_strictMono hconc hdiff).2 kstar hk0
  have hrd : E.ρ + krx_ε E * E.g = d + (E.n + E.g) := by simp only [hdd]; ring
  have hfp : 0 < deriv E.f kstar := by
    have : 0 < E.BM * deriv E.f kstar := by rw [hks, hrd]; linarith
    exact pos_of_mul_pos_right this hBM.le
  have hfk : 0 < E.f kstar := by nlinarith
  have hz : 0 < krx_zstar E kstar := by
    unfold krx_zstar
    have h1 : E.BM * (kstar * deriv E.f kstar) < E.BM * E.f kstar :=
      mul_lt_mul_of_pos_left (by linarith) hBM
    have h2 : E.BM * (kstar * deriv E.f kstar) = kstar * (d + (E.n + E.g)) := by
      rw [← hrd, ← hks]; ring
    nlinarith
  have hzle : krx_zstar E kstar ≤ E.BM * E.f kstar := by
    unfold krx_zstar
    have : 0 ≤ (E.n + E.g) * kstar := by positivity
    linarith
  have hX1 : ∀ t, 0 ≤ t → E.X0 ≤ krx_X E t := fun t ht => by
    unfold krx_X
    have : 1 ≤ Real.exp (E.g * t) := Real.one_le_exp (by positivity)
    nlinarith [hE.X0_pos]
  obtain ⟨heq, hmp, hk⟩ := krx_equilibrium_of_detrended hE (k := fun _ => kstar)
    (c := fun _ => krx_zstar E kstar)
    (μ := fun t => Real.exp (-d * t) * krx_zstar E kstar ^ (-krx_ε E)) hfc
    (fun _ _ => hk0) (fun _ _ => hfk)
    (fun t _ => (hasDerivAt_const t kstar).congr_deriv
      (by rw [hΔ, zero_div]; unfold krx_zstar; ring))
    (fun _ _ => hz) continuousOn_const (fun t _ => by simp only [hdd])
    (fun t _ => by
      have := ((hasDerivAt_id' t).const_mul (-d)).exp.mul_const (krx_zstar E kstar ^ (-krx_ε E))
      refine this.congr_deriv ?_
      rw [hks, hrd]
      ring)
    (by
      have := (krx_exp_neg_tendsto (d := d) (by simpa only [hdd] using hd)).mul_const
        (krx_zstar E kstar ^ (-krx_ε E) * kstar)
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      ring)
    hK0
    (fun t ht => by
      refine lt_of_lt_of_le hserv ?_
      have := krx_pS_pos hE
      gcongr
      exact hX1 t ht)
    (fun t _ => by
      rw [hΔ, zero_div, add_zero]
      have : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) < 1 := by
        rw [div_lt_one hs]; linarith
      nlinarith)
  refine ⟨⟨heq, E.g * (E.ηA + E.ηM + E.ηS), fun t _ => ?_⟩, hmp, hk, fun t _ => ?_⟩
  · have hpA := krx_pA_pos hE
    have hpS := krx_pS_pos hE
    simp only [krx_c, krx_detrendedPath]
    rw [stoneGeary_aggregator_demand hA hM hS hpA hpS (mul_pos hz (krx_X_pos hE t)),
      stoneGeary_aggregator_demand hA hM hS hpA hpS (mul_pos hz (krx_X_pos hE 0))]
    simp only [krx_X, mul_zero, Real.exp_zero, mul_one]
    rw [← mul_assoc, Real.mul_rpow (mul_pos hz hE.X0_pos).le (Real.exp_pos _).le,
      ← Real.exp_mul]
    ring_nf
  · simp only [krx_detrendedPath]

/-- Three exponentials with distinct nonzero rates are linearly independent with the
constants: `A e^{at} + B e^{bt} + C = 0` for all `t > 0` forces `A = B = C = 0`. -/
theorem krx_three_exp {A B C a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : ∀ t, 0 < t → A * Real.exp (a * t) + B * Real.exp (b * t) + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  set x := Real.exp a with hx
  set y := Real.exp b with hy
  have e1 := h 1 one_pos
  have e2 := h 2 two_pos
  have e3 := h 3 (by norm_num)
  have p2 : ∀ c : ℝ, Real.exp (c * 2) = Real.exp c * Real.exp c := fun c => by
    rw [← Real.exp_add]; ring_nf
  have p3 : ∀ c : ℝ, Real.exp (c * 3) = Real.exp c * Real.exp c * Real.exp c := fun c => by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [mul_one, mul_one] at e1
  rw [p2, p2] at e2
  rw [p3, p3] at e3
  have hx0 : 0 < x := Real.exp_pos a
  have hy0 : 0 < y := Real.exp_pos b
  have hx1 : x ≠ 1 := fun h' => ha ((Real.exp_eq_one_iff a).mp h')
  have hy1 : y ≠ 1 := fun h' => hb ((Real.exp_eq_one_iff b).mp h')
  have hxy : x ≠ y := fun h' => hab (Real.exp_injective h')
  have hA : A * x * (x - 1) * (x - y) = 0 := by linear_combination e3 - e2 - y * (e2 - e1)
  have hA0 : A = 0 := by
    rcases mul_eq_zero.mp hA with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd h3 hx0.ne'
      · exact absurd (sub_eq_zero.mp h2) hx1
    · exact absurd (sub_eq_zero.mp h1) hxy
  have hB : B * y * (y - 1) = 0 := by rw [hA0] at e1 e2; linear_combination e2 - e1
  have hB0 : B = 0 := by
    rcases mul_eq_zero.mp hB with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 hy0.ne'
    · exact absurd (sub_eq_zero.mp h1) hy1
  refine ⟨hA0, hB0, ?_⟩
  rw [hA0, hB0] at e1
  linarith

/-- Two exponential values with `g ≠ 0`: `A e^{g} + C = 0` and `A e^{2g} + C = 0` force
`A = C = 0`. -/
theorem krx_two_exp {A C g : ℝ} (hg : g ≠ 0)
    (h : ∀ t, 0 < t → A * Real.exp (g * t) + C = 0) : A = 0 ∧ C = 0 := by
  have e1 := h 1 one_pos
  have e2 := h 2 two_pos
  have hne : Real.exp (g * 1) ≠ Real.exp (g * 2) := fun h' => by
    have := Real.exp_injective h'
    exact hg (by linarith)
  have hA : A * (Real.exp (g * 1) - Real.exp (g * 2)) = 0 := by linear_combination e1 - e2
  have hA0 : A = 0 := by
    rcases mul_eq_zero.mp hA with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.mp h1) hne
  refine ⟨hA0, ?_⟩
  rw [hA0] at e1
  linarith

/-- Equilibrium facts used repeatedly: by Proposition 20.1 the sectoral ratios equal
`k = K/(XL)`, prices are (20.16)–(20.17), and by (20.19)–(20.20) the bundle is the Stone–Geary
bundle at `Z`. -/
theorem krx_equilibrium_facts {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∀ t, 0 ≤ t →
      P.KA t / (krx_X E t * P.LA t) = P.K t / (krx_X E t * krx_L E t) ∧
      P.KM t / (krx_X E t * P.LM t) = P.K t / (krx_X E t * krx_L E t) ∧
      P.KS t / (krx_X E t * P.LS t) = P.K t / (krx_X E t * krx_L E t) ∧
      P.pA t = krx_pA E ∧ P.pS t = krx_pS E ∧ 0 < P.K t / (krx_X E t * krx_L E t) ∧
      0 < krx_Z E P t ∧
      P.cA t = stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (krx_Z E P t) ∧
      P.cM t = stoneGeary_demandM E.ηA E.ηM E.ηS (krx_Z E P t) ∧
      P.cS t = stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (krx_Z E P t) := by
  have h20_1 : ∀ t, 0 ≤ t →
      P.KA t / (krx_X E t * P.LA t) = P.KM t / (krx_X E t * P.LM t) ∧
      P.KM t / (krx_X E t * P.LM t) = P.KS t / (krx_X E t * P.LS t) ∧
      P.KS t / (krx_X E t * P.LS t) =
        (P.KA t + P.KM t + P.KS t) / (krx_X E t * (P.LA t + P.LM t + P.LS t)) ∧
      P.pA t = E.BM / E.BA ∧ P.pS t = E.BM / E.BS := fun t ht =>
    proposition_20_1 hconc hdiff hfpos hf0 hE.BA_pos
    hE.BM_pos hE.BS_pos (krx_X_pos hE t) (h.KA_pos t ht) (h.KM_pos t ht) (h.KS_pos t ht)
    (h.LA_pos t ht) (h.LM_pos t ht) (h.LS_pos t ht) (h.rA t ht) (h.rM t ht) (h.rS t ht)
    (h.wA t ht) (h.wM t ht) (h.wS t ht)
  have hpA : ∀ t, 0 ≤ t → P.pA t = krx_pA E := fun t ht => (h20_1 t ht).2.2.2.1
  have hpS : ∀ t, 0 ≤ t → P.pS t = krx_pS E := fun t ht => (h20_1 t ht).2.2.2.2
  have hpAc : ContinuousOn P.pA (Ici 0) :=
    continuousOn_const.congr fun t ht => hpA t ht
  have hpSc : ContinuousOn P.pS (Ici 0) :=
    continuousOn_const.congr fun t ht => hpS t ht
  have hint := proposition_20_2_intratemporal hE.θ_ne_one hE.ηA_pos hE.ηM_pos hE.ηS_pos
    (fun t ht => by rw [hpA t ht]; exact krx_pA_pos hE)
    (fun t ht => by rw [hpS t ht]; exact krx_pS_pos hE) hpAc hpSc h.household
  intro t ht
  obtain ⟨e1, e2, e3, e4, e5⟩ := h20_1 t ht
  have hK : P.K t = P.KA t + P.KM t + P.KS t := (h.capital t ht).symm
  have hLt : krx_L E t = P.LA t + P.LM t + P.LS t := (h.labour t ht).symm
  have hkk : P.K t / (krx_X E t * krx_L E t) = P.KS t / (krx_X E t * P.LS t) := by
    rw [hK, hLt, e3]
  obtain ⟨i1, i2⟩ := hint t ht
  rw [hpA t ht] at i1
  rw [hpS t ht] at i2
  have hf := h.household.1
  have hZ : 0 < krx_Z E P t := by
    unfold krx_Z stoneGeary_supernumerary
    have := mul_pos (krx_pA_pos hE) (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos (krx_pS_pos hE) (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  obtain ⟨f1, f2, f3⟩ := stoneGeary_foc_unique hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
    (krx_pS_pos hE) i1 i2 rfl
  refine ⟨by rw [hkk, ← e2, ← e1], by rw [hkk, ← e2], hkk.symm, hpA t ht, hpS t ht, ?_, hZ,
    f1, f2, f3⟩
  rw [hkk]
  exact div_pos (h.KS_pos t ht) (mul_pos (krx_X_pos hE t) (h.LS_pos t ht))

/-- Acemoglu, Proposition 20.4, MS p. 819 ("only if"; Exercise 20.5 (1)), with the hypothesis
`g ≠ 0`. Let `f` be strictly concave on `[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)`,
`f(0) ≥ 0`. In every CGP satisfying the household's maximum-principle conditions: (20.21)
holds (`Δ = 0`), the effective capital–labour ratio is constant at a `k̄` with
`B^M f'(k̄) = ρ + εg`, and supernumerary expenditure grows at the rate `g`. -/
theorem krx_cgp_necessary {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) :
    krx_Δ E = 0 ∧ ∃ kbar : ℝ, 0 < kbar ∧ E.BM * deriv E.f kbar = E.ρ + krx_ε E * E.g ∧
      (∀ t, 0 ≤ t → P.K t = kbar * krx_X E t * krx_L E t) ∧
      ∀ t, 0 ≤ t → krx_Z E P t = krx_Z E P 0 * Real.exp (E.g * t) := by
  obtain ⟨h, gc, hgc⟩ := hcgp
  obtain ⟨μ, hμ, hμd, htvc⟩ := hmp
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
  -- aggregate consumption is `κ Z^{Ση}`, so `Z` grows at the constant rate `gZ = gc/Ση`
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
  -- Euler: `r = ρ + ε gZ` for `t > 0`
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
  -- `k` is constant for `t > 0`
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
  have hk0 : kk 0 = kbar := by
    have hKc : ContinuousAt P.K 0 := (h.manufacturing 0 le_rfl).continuousAt
    have hc : ContinuousAt kk 0 := by
      simp only [hkk]
      refine hKc.div ?_ (mul_pos (krx_X_pos hE 0) (krx_L_pos hE 0)).ne'
      exact ((krx_X_hasDerivAt E 0).continuousAt).mul (krx_L_hasDerivAt E 0).continuousAt
    have t1 : Tendsto kk (𝓝[>] 0) (𝓝 (kk 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto kk (𝓝[>] 0) (𝓝 kbar) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hkconst t ht).symm
    exact tendsto_nhds_unique t1 t2
  have hkall : ∀ t, 0 ≤ t → kk t = kbar := fun t ht => by
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0]; exact hk0
    · exact hkconst t h0
  have hKeq : ∀ t, 0 ≤ t → P.K t = kbar * krx_X E t * krx_L E t := fun t ht => by
    have e := hkall t ht
    simp only [hkk] at e
    rw [← e]
    field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  have hkb : 0 < kbar := hkall 1 zero_le_one ▸ hkpos 1 zero_le_one
  -- aggregate resource constraint: `Z + Δ = X φ` for `t > 0`
  set φ := E.BM * E.f kbar - (E.n + E.g) * kbar with hφ
  have hres : ∀ t, 0 < t → Z t + krx_Δ E = krx_X E t * φ := fun t ht => by
    obtain ⟨e1, e2, e3, -, -, -, -, -, -, -⟩ := hF t ht.le
    have hkt : P.K t / (krx_X E t * krx_L E t) = kbar := hkall t ht.le
    have hm := h.manufacturing t ht.le
    rw [e2, hkt] at hm
    have ha := h.agriculture t ht.le
    rw [e1, hkt] at ha
    have hsv := h.services t ht.le
    rw [e3, hkt] at hsv
    have hKd : HasDerivAt P.K ((E.n + E.g) * (kbar * krx_X E t * krx_L E t)) t := by
      have h1 := ((krx_X_hasDerivAt E t).const_mul kbar).mul (krx_L_hasDerivAt E t)
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hKeq s (le_of_lt hs)
      · ring
    have e := hKd.unique hm
    have hlab := h.labour t ht.le
    have hX := krx_X_pos hE t
    have hL := krx_L_pos hE t
    have hZt : Z t = krx_pA E * (P.cA t - E.γA) + P.cM t + krx_pS E * (P.cS t + E.γS) := rfl
    have hLM : P.LM t = krx_L E t - P.LA t - P.LS t := by linarith
    rw [hLM] at e
    have hcA : P.cA t = E.BA * (krx_X E t * P.LA t) * E.f kbar / krx_L E t := by
      rw [← ha]; field_simp
    have hcS : P.cS t = E.BS * (krx_X E t * P.LS t) * E.f kbar / krx_L E t := by
      rw [← hsv]; field_simp
    have hcM : P.cM t = (krx_X E t * E.BM * (krx_L E t - P.LA t - P.LS t) * E.f kbar -
        (E.n + E.g) * kbar * krx_X E t * krx_L E t) / krx_L E t := by
      rw [eq_div_iff hL.ne']
      have := e
      linarith
    rw [hZt, hcA, hcS, hcM]
    simp only [krx_Δ, krx_pA, krx_pS, hφ]
    have hBA := hE.BA_pos
    have hBS := hE.BS_pos
    field_simp
    ring
  -- separate the exponentials
  have hsep : ∀ t, 0 < t →
      Z 0 * Real.exp (gZ * t) + (-(E.X0 * φ)) * Real.exp (E.g * t) + krx_Δ E = 0 :=
    fun t ht => by
      have := hres t ht
      rw [hZexp t ht.le] at this
      simp only [krx_X] at this
      linarith
  have hZ0 := hZpos 0 le_rfl
  by_cases hgg : gZ = E.g
  · -- the CGP case
    have hsep' : ∀ t, 0 < t → (Z 0 - E.X0 * φ) * Real.exp (E.g * t) + krx_Δ E = 0 :=
      fun t ht => by have := hsep t ht; rw [hgg] at this; linarith
    obtain ⟨-, hΔ⟩ := krx_two_exp hg hsep'
    refine ⟨hΔ, kbar, hkb, ?_, hKeq, fun t ht => by rw [hZexp t ht, hgg]⟩
    rw [← hgg, ← hkall 1 zero_le_one, ← hrk 1 zero_le_one, hr 1 one_pos]
  · by_cases hg0 : gZ = 0
    · -- stationary `Z`: excluded by the transversality condition
      exfalso
      have hsep' : ∀ t, 0 < t → (-(E.X0 * φ)) * Real.exp (E.g * t) + (Z 0 + krx_Δ E) = 0 :=
        fun t ht => by
          have := hsep t ht
          rw [hg0, zero_mul, Real.exp_zero, mul_one] at this
          linarith
      obtain ⟨hφ0, -⟩ := krx_two_exp hg hsep'
      have hφz : φ = 0 := by
        have := hE.X0_pos
        rcases mul_eq_zero.mp (neg_eq_zero.mp hφ0) with h1 | h1
        · linarith
        · exact h1
      have hrρ : E.BM * deriv E.f kbar = E.ρ := by
        rw [← hkall 1 zero_le_one, ← hrk 1 zero_le_one, hr 1 one_pos, hg0, mul_zero, add_zero]
      have hW := (krx_wage_strictMono hconc hdiff).2 kbar hkb
      -- `n + g > ρ`
      have hngρ : E.ρ < E.n + E.g := by
        have h1 : E.BM * (kbar * deriv E.f kbar) < E.BM * E.f kbar :=
          mul_lt_mul_of_pos_left (by linarith) hBM
        have h2 : E.BM * E.f kbar = (E.n + E.g) * kbar := by simp only [hφ] at hφz; linarith
        have h3 : E.BM * (kbar * deriv E.f kbar) = E.ρ * kbar := by rw [← hrρ]; ring
        nlinarith
      -- the transversality expression is `C e^{(n + g − ρ)t}`, `C > 0`
      set C := krx_scale E * Z 0 ^ (-krx_ε E) * kbar * E.X0 with hC
      have hCpos : 0 < C := by
        have := stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS
        have := Real.rpow_pos_of_pos hZ0 (-krx_ε E)
        have := hE.X0_pos
        positivity
      have hge : ∀ t, 0 ≤ t → C ≤ Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t) :=
        fun t ht => by
          rw [hμ t ht, hKeq t ht, hZexp t ht, hg0, zero_mul, Real.exp_zero, mul_one]
          have hL := krx_L_pos hE t
          have e : Real.exp (-(E.ρ - E.n) * t) * (krx_scale E * Z 0 ^ (-krx_ε E)) *
              (kbar * krx_X E t * krx_L E t / krx_L E t) =
              C * Real.exp ((E.n + E.g - E.ρ) * t) := by
            rw [mul_div_cancel_right₀ _ hL.ne']
            simp only [hC, krx_X]
            rw [show (E.n + E.g - E.ρ) * t = -(E.ρ - E.n) * t + E.g * t by ring, Real.exp_add]
            ring
          rw [e]
          have : 1 ≤ Real.exp ((E.n + E.g - E.ρ) * t) :=
            Real.one_le_exp (mul_nonneg (by linarith) ht)
          nlinarith
      have hev := htvc.eventually (gt_mem_nhds hCpos)
      obtain ⟨t, h1, h2⟩ := (hev.and (eventually_ge_atTop 0)).exists
      linarith [hge t h2]
    · -- three distinct rates: `Z(0) = 0`, impossible
      exfalso
      obtain ⟨h1, -, -⟩ := krx_three_exp hg0 hg hgg hsep
      linarith

/-- A path that agrees on `[0, ∞)` with a differentiable function has the same derivative at
every `t > 0`. -/
theorem krx_hasDerivAt_of_eqOn {F G : ℝ → ℝ} {G' t : ℝ} (h : ∀ s, 0 ≤ s → F s = G s)
    (hG : HasDerivAt G G' t) (ht : 0 < t) : HasDerivAt F G' t := by
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact h s (le_of_lt hs)

/-- Acemoglu, Proposition 20.4, MS p. 819, as corrected. Let `f` be strictly concave on
`[0, ∞)`, differentiable with continuous positive `f'` on `(0, ∞)`, `f(0) ≥ 0`, and `n ≥ 0`,
`g > 0`. (1) If a CGP satisfying the household's maximum principle exists, (20.21)
`γ^A/B^A = γ^S/B^S` holds. (2) Conversely, under (20.21), if `k* > 0` solves
`B^M f'(k*) = ρ + εg`, `ρ − n > (1 − θ)Ση·g`, `K(0) = k*X(0)L(0)` and services demand is
positive at `t = 0`, such a CGP exists. -/
theorem proposition_20_4 {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfc : ContinuousOn (deriv E.f) (Ioi 0)) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hn : 0 ≤ E.n) (hg : 0 < E.g) :
    ((∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P) → E.γA / E.BA = E.γS / E.BS) ∧
      (E.γA / E.BA = E.γS / E.BS → ∀ kstar, 0 < kstar →
        E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g →
        0 < E.ρ - E.n - (1 - krx_ε E) * E.g → E.K0 = kstar * E.X0 * E.L0 →
        E.γS < E.ηS * (krx_zstar E kstar * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) →
        ∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P) := by
  refine ⟨fun ⟨P, hP, hmp⟩ => ?_, fun h21 kstar hk0 hks hd hK0 hserv => ?_⟩
  · exact (krx_Δ_eq_zero_iff hE).mp
      (krx_cgp_necessary hE hconc hdiff hfpos hf0 hg.ne' hP hmp).1
  · obtain ⟨h1, h2, -⟩ := krx_cgp_exists hE hconc hdiff hfc hf0 hn hg.le
      ((krx_Δ_eq_zero_iff hE).mpr h21) hk0 hks hd hK0 hserv
    exact ⟨_, h1, h2⟩

/-- Acemoglu, Exercise 20.5, MS p. 845: (1) Proposition 20.4 (`proposition_20_4`); (2) the CGP
effective capital–labour ratio is the unique `k* > 0` with `B^M f'(k*) = ρ + εg`
(`= ρ + θg` when `Ση = 1`), and every CGP with the maximum principle has `k ≡ k*`. -/
theorem exercise_20_5 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) :
    ∃ kstar, 0 < kstar ∧ E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g ∧
      (∀ k, 0 < k → E.BM * deriv E.f k = E.ρ + krx_ε E * E.g → k = kstar) ∧
      (∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = kstar) ∧
      (E.ηA + E.ηM + E.ηS = 1 → krx_ε E = E.θ) := by
  obtain ⟨-, kbar, hkb, hks, hK, -⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  refine ⟨kbar, hkb, hks, fun k hk hk' => hanti.injOn hk hkb
    (mul_left_cancel₀ hE.BM_pos.ne' (hk'.trans hks.symm)), fun t ht => ?_, fun h1 => ?_⟩
  · rw [hK t ht]
    field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  · simp only [krx_ε, stoneGeary_elasticity, h1]
    ring

/-- Acemoglu, (20.22), MS p. 820: in every CGP satisfying the maximum principle (`g ≠ 0`),
`ċ^A = g(c^A − γ^A)`, `ċ^M = g c^M` and `ċ^S = g(c^S + γ^S)` at every `t > 0`. -/
theorem equation_20_22 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.cA (E.g * (P.cA t - E.γA)) t ∧ HasDerivAt P.cM (E.g * P.cM t) t ∧
      HasDerivAt P.cS (E.g * (P.cS t + E.γS)) t := by
  obtain ⟨-, -, -, -, -, hZ⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 hcgp.1
  set Z0 := krx_Z E P 0
  have hs : E.ηA + E.ηM + E.ηS ≠ 0 := by
    have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; positivity
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have he : HasDerivAt (fun s => Z0 * Real.exp (E.g * s)) (E.g * (Z0 * Real.exp (E.g * t))) t := by
    have := ((hasDerivAt_id' t).const_mul E.g).exp.const_mul Z0
    convert this using 1; ring
  have hZt := hZ t ht.le
  obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht.le
  refine ⟨krx_hasDerivAt_of_eqOn (G := fun s => stoneGeary_demandA E.ηA E.ηM E.ηS E.γA
      (krx_pA E) (Z0 * Real.exp (E.g * s))) (fun s hs' => by rw [(hF s hs').2.2.2.2.2.2.2.1,
        hZ s hs']) ?_ ht,
    krx_hasDerivAt_of_eqOn (G := fun s => stoneGeary_demandM E.ηA E.ηM E.ηS
      (Z0 * Real.exp (E.g * s))) (fun s hs' => by rw [(hF s hs').2.2.2.2.2.2.2.2.1,
        hZ s hs']) ?_ ht,
    krx_hasDerivAt_of_eqOn (G := fun s => stoneGeary_demandS E.ηA E.ηM E.ηS E.γS
      (krx_pS E) (Z0 * Real.exp (E.g * s))) (fun s hs' => by rw [(hF s hs').2.2.2.2.2.2.2.2.2,
        hZ s hs']) ?_ ht⟩
  · rw [f1, hZt]
    unfold stoneGeary_demandA
    have := (he.mul_const (E.ηA / ((E.ηA + E.ηM + E.ηS) * krx_pA E))).const_add E.γA
    convert this using 1
    · funext s; field_simp
    · field_simp; ring
  · rw [f2, hZt]
    unfold stoneGeary_demandM
    have := (he.mul_const (E.ηM / (E.ηA + E.ηM + E.ηS)))
    convert this using 1
    · funext s; field_simp
    · field_simp
  · rw [f3, hZt]
    unfold stoneGeary_demandS
    have := (he.mul_const (E.ηS / ((E.ηA + E.ηM + E.ηS) * krx_pS E))).sub_const E.γS
    convert this using 1
    · funext s; field_simp
    · field_simp; ring

/-- Acemoglu, Proposition 20.4, MS p. 820, sectoral employment, **corrected**: in every CGP
satisfying the maximum principle (`g ≠ 0`, `k ≡ k*`), at every `t > 0`,
`L̇^A = n L^A − g γ^A L/(B^A X f(k*))`, `L̇^M = n L^M`, `L̇^S = n L^S + g γ^S L/(B^S X f(k*))`;
i.e. `L̇^A/L^A = n − g γ^A L(t)/(B^A X(t) f(k*) L^A(t))`. The book omits the factor `L(t)`
(`krx_employment_printed_false`). -/
theorem krx_cgp_employment {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) {kstar t : ℝ}
    (hk : ∀ s, 0 ≤ s → P.K s / (krx_X E s * krx_L E s) = kstar) (ht : 0 < t) :
    HasDerivAt P.LA (E.n * P.LA t - E.g * (E.γA * krx_L E t /
        (E.BA * krx_X E t * E.f kstar))) t ∧
      HasDerivAt P.LM (E.n * P.LM t) t ∧
      HasDerivAt P.LS (E.n * P.LS t + E.g * (E.γS * krx_L E t /
        (E.BS * krx_X E t * E.f kstar))) t := by
  obtain ⟨hΔ, -, -, -, -, hZ⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 hcgp.1
  have h := hcgp.1
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBA := hE.BA_pos
  have hBS := hE.BS_pos
  have hX0 := hE.X0_pos
  have hL0 := hE.L0_pos
  set Z0 := krx_Z E P 0
  -- `f(k*) > 0` from the agricultural market
  have hfk : 0 < E.f kstar := by
    have ha := h.agriculture 0 le_rfl
    rw [(hF 0 le_rfl).1, hk 0 le_rfl] at ha
    have hc := h.household.1.cA_pos 0 le_rfl
    have hcA : 0 < P.cA 0 := lt_of_le_of_lt hE.γA_nonneg hc
    have h1 : 0 < P.cA 0 * krx_L E 0 := mul_pos hcA (krx_L_pos hE 0)
    rw [ha] at h1
    have h2 : 0 < E.BA * (krx_X E 0 * P.LA 0) :=
      mul_pos hBA (mul_pos (krx_X_pos hE 0) (h.LA_pos 0 le_rfl))
    exact pos_of_mul_pos_right h1 h2.le
  -- closed forms on `[0, ∞)`
  set a1 := E.γA * E.L0 / (E.BA * E.X0 * E.f kstar)
  set a2 := E.ηA * Z0 / ((E.ηA + E.ηM + E.ηS) * krx_pA E) * E.L0 / (E.BA * E.X0 * E.f kstar)
  set b1 := E.γS * E.L0 / (E.BS * E.X0 * E.f kstar)
  set b2 := E.ηS * Z0 / ((E.ηA + E.ηM + E.ηS) * krx_pS E) * E.L0 / (E.BS * E.X0 * E.f kstar)
  have hLA : ∀ s, 0 ≤ s → P.LA s = a1 * Real.exp ((E.n - E.g) * s) + a2 * Real.exp (E.n * s) :=
    fun s hs' => by
      have ha := h.agriculture s hs'
      rw [(hF s hs').1, hk s hs'] at ha
      have hX := krx_X_pos hE s
      have hden : 0 < E.BA * krx_X E s * E.f kstar := by positivity
      have e1 : P.LA s = P.cA s * krx_L E s / (E.BA * krx_X E s * E.f kstar) := by
        rw [eq_div_iff hden.ne', ha]; ring
      rw [e1, (hF s hs').2.2.2.2.2.2.2.1, hZ s hs']
      simp only [a1, a2, krx_X, krx_L, stoneGeary_demandA]
      rw [show (E.n - E.g) * s = E.n * s - E.g * s by ring, Real.exp_sub]
      field_simp [hpA.ne', hs.ne', hfk.ne', hBA.ne', hX0.ne']
  have hLS : ∀ s, 0 ≤ s → P.LS s = -(b1 * Real.exp ((E.n - E.g) * s)) + b2 * Real.exp (E.n * s) :=
    fun s hs' => by
      have ha := h.services s hs'
      rw [(hF s hs').2.2.1, hk s hs'] at ha
      have hX := krx_X_pos hE s
      have hden : 0 < E.BS * krx_X E s * E.f kstar := by positivity
      have e1 : P.LS s = P.cS s * krx_L E s / (E.BS * krx_X E s * E.f kstar) := by
        rw [eq_div_iff hden.ne', ha]; ring
      rw [e1, (hF s hs').2.2.2.2.2.2.2.2.2, hZ s hs']
      simp only [b1, b2, krx_X, krx_L, stoneGeary_demandS]
      rw [show (E.n - E.g) * s = E.n * s - E.g * s by ring, Real.exp_sub]
      field_simp [hpS.ne', hs.ne', hfk.ne', hBS.ne', hX0.ne']
      ring
  have hab : a1 = b1 := by
    have h21 := (krx_Δ_eq_zero_iff hE).mp hΔ
    simp only [a1, b1]
    rw [show E.γA * E.L0 / (E.BA * E.X0 * E.f kstar) = E.γA / E.BA * (E.L0 / (E.X0 * E.f kstar))
      by field_simp, h21]
    field_simp
  have hLM : ∀ s, 0 ≤ s → P.LM s = (E.L0 - a2 - b2) * Real.exp (E.n * s) := fun s hs' => by
    have := h.labour s hs'
    rw [hLA s hs', hLS s hs', hab] at this
    simp only [krx_L] at this
    linarith
  have d1 : ∀ c : ℝ, HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t :=
    fun c => by
      have := ((hasDerivAt_id' t).const_mul c).exp
      convert this using 1; ring
  have hLt : krx_L E t = E.L0 * Real.exp (E.n * t) := rfl
  have hXt : krx_X E t = E.X0 * Real.exp (E.g * t) := rfl
  have hq : E.γA * krx_L E t / (E.BA * krx_X E t * E.f kstar) =
      a1 * Real.exp ((E.n - E.g) * t) := by
    rw [hLt, hXt, show (E.n - E.g) * t = E.n * t - E.g * t by ring, Real.exp_sub]
    simp only [a1]
    field_simp
  have hq' : E.γS * krx_L E t / (E.BS * krx_X E t * E.f kstar) =
      b1 * Real.exp ((E.n - E.g) * t) := by
    rw [hLt, hXt, show (E.n - E.g) * t = E.n * t - E.g * t by ring, Real.exp_sub]
    simp only [b1]
    field_simp
  refine ⟨krx_hasDerivAt_of_eqOn hLA (((d1 _).const_mul a1).add ((d1 _).const_mul a2)) ht
      |>.congr_deriv ?_,
    krx_hasDerivAt_of_eqOn hLM ((d1 _).const_mul (E.L0 - a2 - b2)) ht |>.congr_deriv ?_,
    krx_hasDerivAt_of_eqOn hLS (((d1 _).const_mul b1).neg.add ((d1 _).const_mul b2)) ht
      |>.congr_deriv ?_⟩
  · rw [hLA t ht.le, hq]; ring
  · rw [hLM t ht.le]; ring
  · rw [hLS t ht.le, hq']; ring

/-- Acemoglu, Proposition 20.4, MS p. 820 ("the share of national income accruing to capital is
constant"): in every CGP satisfying the maximum principle (`g ≠ 0`), the interest rate is
constant, `r = B^M f'(k*)`, and capital income `rK` is the constant share `k* f'(k*)/f(k*)` of
the value of output `B^M X L f(k*)`. -/
theorem krx_cgp_capital_share {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) :
    ∃ kstar, 0 < kstar ∧ ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f kstar ∧
      P.r t * P.K t = kstar * deriv E.f kstar / E.f kstar *
        (E.BM * krx_X E t * krx_L E t * E.f kstar) := by
  obtain ⟨-, kbar, hkb, -, hK, -⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 hcgp.1
  have hW := (krx_wage_strictMono hconc hdiff).2 kbar hkb
  have hfk : 0 < E.f kbar := by
    have := hfpos kbar hkb
    nlinarith
  refine ⟨kbar, hkb, fun t ht => ?_⟩
  have hkt : P.K t / (krx_X E t * krx_L E t) = kbar := by
    rw [hK t ht]; field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  have hr : P.r t = E.BM * deriv E.f kbar := by rw [hcgp.1.rM t ht, (hF t ht).2.1, hkt]
  refine ⟨hr, ?_⟩
  rw [hr, hK t ht]
  field_simp

/-- Acemoglu, Proposition 20.3, MS p. 819 (Exercise 20.4 (1)), with the hypothesis `g ≠ 0`:
if `γ^A > 0` or `γ^S > 0`, no balanced growth path satisfying the household's maximum principle
exists. With a nonzero common growth rate, (20.19)–(20.20) at two dates force `γ^A = γ^S = 0`;
with a zero rate, the path would be a CGP with stationary `Z`, which `krx_cgp_necessary`
excludes. -/
theorem proposition_20_3 {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P ∧ krx_MaxPrinciple E P := by
  rintro ⟨P, ⟨h, gb, hgb⟩, hmp⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  by_cases hgb0 : gb = 0
  · -- constant consumption: a CGP with stationary `Z`
    have hconst : ∀ t, 0 ≤ t → P.cA t = P.cA 0 ∧ P.cM t = P.cM 0 ∧ P.cS t = P.cS 0 :=
      fun t ht => by
        obtain ⟨e1, e2, e3⟩ := hgb t ht
        rw [hgb0, zero_mul, Real.exp_zero, mul_one] at e1 e2 e3
        exact ⟨e1, e2, e3⟩
    have hcgp : krx_CGP E P := ⟨h, 0, fun t ht => by
      obtain ⟨e1, e2, e3⟩ := hconst t ht
      simp only [krx_c, e1, e2, e3, zero_mul, Real.exp_zero, mul_one]⟩
    obtain ⟨-, -, -, -, -, hZ⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
    have hZ1 := hZ 1 zero_le_one
    have hZc : krx_Z E P 1 = krx_Z E P 0 := by
      obtain ⟨e1, e2, e3⟩ := hconst 1 zero_le_one
      simp only [krx_Z, e1, e2, e3]
    rw [hZc, mul_one] at hZ1
    have hZ0 := (hF 0 le_rfl).2.2.2.2.2.2.1
    have : Real.exp E.g = 1 := by
      have := mul_left_cancel₀ hZ0.ne' (hZ1.symm.trans (mul_one _).symm)
      exact this
    exact hg ((Real.exp_eq_one_iff _).mp this)
  · -- nonzero common rate: (20.19)–(20.20) at all dates force `γ^A = γ^S = 0`
    have h19 : ∀ t, 0 ≤ t → krx_pA E * (P.cA t - E.γA) / E.ηA = P.cM t / E.ηM ∧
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

/-- Acemoglu, Exercise 20.4 (1), MS p. 844: Proposition 20.3 (`proposition_20_3`). -/
theorem exercise_20_4_1 {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P ∧ krx_MaxPrinciple E P :=
  proposition_20_3 hE hconc hdiff hfpos hf0 hg hγ

end KRXGrowth

end Acemoglu.StructuralChange
