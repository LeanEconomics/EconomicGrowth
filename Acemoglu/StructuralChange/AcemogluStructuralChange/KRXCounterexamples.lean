/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXGrowth

/-!
# Kongsamut–Rebelo–Xie: concrete economies and the printed errors (Acemoglu §20.1)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 815–820.

All examples use `f(k) = √k` (`krx_sqrt_facts`), `B^j = 1`, `θ = 2`.

* `krx_example1`: `Ση = 1`, `L(0) = 2`, `g = 1/8`, `γ^A = γ^S = 1/10`: a CGP with the maximum
  principle (non-vacuity of `krx_CGP`, `krx_MaxPrinciple`, `krx_Equilibrium`).
* `krx_employment_printed_false` (Prop 20.4, p. 820): the printed `L̇^A/L^A` fails there
  (`L(t) = 2 ≠ 1`).
* `equation_20_18_printed_false` (Prop 20.2, p. 819): with `Ση = 3` (`krx_example2`) an
  equilibrium has `ċ^M/c^M = 1/16 ≠ (r − ρ)/θ = 1/8`.
* `proposition_20_2_tvc`: along a CGP-form path the transversality condition holds iff
  `ρ − n > (1 − θ)Ση·g`; `proposition_20_2_tvc_printed_false`: Assumption 4 (`ρ − n > (1 − θ)g`)
  does not suffice.
* `krx_example3` (`g = 0`, `γ^A/B^A ≠ γ^S/B^S`): a stationary equilibrium, which is both a BGP
  and a CGP: `proposition_20_3_printed_false`, `proposition_20_4_only_if_printed_false`.
* `proposition_20_4_if_printed_false`: (20.21) holds but `K(0) ≠ k*X(0)L(0)`, and no CGP with the
  maximum principle exists.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXCounterexamples

/-- `f(k) = √k`: strictly concave on `[0, ∞)`, differentiable with `f'(k) = 1/(2√k) > 0`
continuous on `(0, ∞)`, `f(0) = 0`, `f'(1) = 1/2`. -/
theorem krx_sqrt_facts :
    StrictConcaveOn ℝ (Ici 0) Real.sqrt ∧ (∀ k, 0 < k → DifferentiableAt ℝ Real.sqrt k) ∧
      ContinuousOn (deriv Real.sqrt) (Ioi 0) ∧ (∀ k, 0 < k → 0 < deriv Real.sqrt k) ∧
      0 ≤ Real.sqrt 0 ∧ (∀ k, 0 < k → deriv Real.sqrt k = 1 / (2 * Real.sqrt k)) := by
  have hd : ∀ k, 0 < k → deriv Real.sqrt k = 1 / (2 * Real.sqrt k) := fun k hk =>
    (Real.hasDerivAt_sqrt hk.ne').deriv
  refine ⟨Real.strictConcaveOn_sqrt, fun k hk => (Real.hasDerivAt_sqrt hk.ne').differentiableAt,
    ?_, fun k hk => by rw [hd k hk]; have := Real.sqrt_pos.mpr hk; positivity,
    by simp, hd⟩
  have : ContinuousOn (fun k => 1 / (2 * Real.sqrt k)) (Ioi 0) := by
    refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
    intro k hk
    have := Real.sqrt_pos.mpr (mem_Ioi.mp hk)
    positivity
  exact this.congr fun k hk => hd k hk

theorem krx_sqrt_deriv_one : deriv Real.sqrt 1 = 1 / 2 := by
  rw [krx_sqrt_facts.2.2.2.2.2 1 one_pos, Real.sqrt_one]; norm_num

/-- Example economy 1: `θ = 2`, `ρ = 1/4`, `n = 0`, `g = 1/8`, `η^j = 1/3`, `γ^A = γ^S = 1/10`,
`B^j = 1`, `L(0) = 2`, `X(0) = 1`, `K(0) = 2`, `f = √·`; `ε = θ = 2`, `k* = 1`, `z* = 7/8`. -/
noncomputable def krx_example1 : krx_Economy where
  θ := 2
  ρ := 1 / 4
  n := 0
  g := 1 / 8
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 1 / 10
  γS := 1 / 10
  BA := 1
  BM := 1
  BS := 1
  L0 := 2
  X0 := 1
  K0 := 2
  f := Real.sqrt

theorem krx_example1_admissible : krx_Admissible krx_example1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example1, stoneGeary_elasticity]

/-- Non-vacuity: economy 1 has a CGP satisfying the household's maximum principle (Proposition
20.4, `krx_cgp_exists`), with `k ≡ 1`. -/
theorem krx_example1_cgp :
    krx_CGP krx_example1 (krx_detrendedPath krx_example1 (fun _ => 1)
        (fun _ => krx_zstar krx_example1 1)) ∧
      krx_MaxPrinciple krx_example1 (krx_detrendedPath krx_example1 (fun _ => 1)
        (fun _ => krx_zstar krx_example1 1)) ∧
      ∀ t, 0 ≤ t → (krx_detrendedPath krx_example1 (fun _ => 1)
        (fun _ => krx_zstar krx_example1 1)).K t / (krx_X krx_example1 t *
          krx_L krx_example1 t) = 1 := by
  obtain ⟨hc, hd, hcd, -, h0, -⟩ := krx_sqrt_facts
  obtain ⟨h1, h2, h3, -⟩ := krx_cgp_exists krx_example1_admissible hc hd hcd h0
    (by norm_num [krx_example1]) (by norm_num [krx_example1])
    (by norm_num [krx_Δ, krx_pA, krx_pS, krx_example1]) one_pos
    (by simp only [krx_example1, krx_ε, stoneGeary_elasticity]; rw [krx_sqrt_deriv_one]; norm_num)
    (by norm_num [krx_example1, krx_ε, stoneGeary_elasticity])
    (by norm_num [krx_example1])
    (by norm_num [krx_example1, krx_zstar, krx_pS])
  exact ⟨h1, h2, h3⟩

/-- Acemoglu, Proposition 20.4, MS p. 820: the printed employment growth rate
`L̇^A/L^A = n − g(γ^A/L^A)/(B^A X f(k*))` is false when `L(t) ≠ 1`; in economy 1 at `t = 1`
(`L = 2`) it contradicts the correct rate of `krx_cgp_employment`. -/
theorem krx_employment_printed_false :
    ¬ ∀ (E : krx_Economy) (P : krx_Path) (kstar : ℝ), krx_Admissible E → krx_CGP E P →
      krx_MaxPrinciple E P → (∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = kstar) →
      ∀ t, 0 < t → HasDerivAt P.LA (P.LA t * (E.n - E.g * (E.γA / P.LA t) /
        (E.BA * krx_X E t * E.f kstar))) t := by
  intro H
  obtain ⟨hcgp, hmp, hk⟩ := krx_example1_cgp
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  have hE := krx_example1_admissible
  have h1 := H _ _ 1 hE hcgp hmp hk 1 one_pos
  have h2 := (krx_cgp_employment hE hc hd hfp h0 (by norm_num [krx_example1]) hcgp hmp hk
    one_pos).1
  have e := h1.unique h2
  have hLA := hcgp.1.LA_pos 1 zero_le_one
  set LA := (krx_detrendedPath krx_example1 (fun _ => 1) (fun _ => krx_zstar krx_example1 1)).LA 1
  have hX : krx_X krx_example1 1 = Real.exp (1 / 8) := by
    simp [krx_X, krx_example1]
  have hL : krx_L krx_example1 1 = 2 := by simp [krx_L, krx_example1]
  rw [hX, hL] at e
  simp only [krx_example1, Real.sqrt_one] at e
  field_simp at e
  have := Real.exp_pos (1 / 8)
  nlinarith

/-- Example economy 2: as economy 1 but `η^j = 1` (`Ση = 3`), `g = 1/16`, `L(0) = 1`,
`K(0) = 1`; `ε = 1 − (1 − θ)Ση = 4`, `k* = 1`, `z* = 15/16`. -/
noncomputable def krx_example2 : krx_Economy where
  θ := 2
  ρ := 1 / 4
  n := 0
  g := 1 / 16
  ηA := 1
  ηM := 1
  ηS := 1
  γA := 1 / 10
  γS := 1 / 10
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1
  f := Real.sqrt

theorem krx_example2_admissible : krx_Admissible krx_example2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example2, stoneGeary_elasticity]

/-- Acemoglu, (20.18), MS p. 819: the printed Euler equation `ċ^M/c^M = (r − ρ)/θ` is false
without `Ση = 1`. In economy 2 (`Ση = 3`) the CGP is an equilibrium with `r = 1/2`,
`(r − ρ)/θ = 1/8`, but `ċ^M/c^M = g = 1/16 = (r − ρ)/ε` (`equation_20_18`). -/
theorem equation_20_18_printed_false :
    ¬ ∀ (E : krx_Economy) (P : krx_Path), krx_Admissible E → krx_Equilibrium E P →
      ∀ t, 0 < t → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / E.θ)) t := by
  intro H
  have hE := krx_example2_admissible
  obtain ⟨hc, hd, hcd, hfp, h0, -⟩ := krx_sqrt_facts
  obtain ⟨hcgp, hmp, -, hr⟩ := krx_cgp_exists hE hc hd hcd h0
    (by norm_num [krx_example2]) (by norm_num [krx_example2])
    (by norm_num [krx_Δ, krx_pA, krx_pS, krx_example2]) one_pos
    (by simp only [krx_example2, krx_ε, stoneGeary_elasticity]; rw [krx_sqrt_deriv_one]; norm_num)
    (by norm_num [krx_example2, krx_ε, stoneGeary_elasticity])
    (by norm_num [krx_example2])
    (by norm_num [krx_example2, krx_zstar, krx_pS])
  have h1 := H _ _ hE hcgp.1 1 one_pos
  have h2 := (equation_20_22 hE hc hd hfp h0 (by norm_num [krx_example2]) hcgp hmp one_pos).2.1
  have e := h1.unique h2
  have hcM := hcgp.1.household.1.cM_pos 1 zero_le_one
  rw [hr 1 zero_le_one] at e
  simp only [krx_example2] at e hcM
  rw [krx_sqrt_deriv_one] at e
  nlinarith

/-- Acemoglu, Proposition 20.2, MS p. 819, the transversality condition, corrected. Along a
CGP-form path (`a = kX`, `μ = A(zX)^{−ε}`, `X = X(0)e^{gt}`), the transversality condition
`e^{−(ρ−n)t}μ(t)a(t) → 0` holds iff `ρ − n > (1 − ε)g = (1 − θ)Ση·g`. -/
theorem proposition_20_2_tvc {ρ n g ε A z k X0 : ℝ} (hA : 0 < A) (hz : 0 < z) (hk : 0 < k)
    (hX : 0 < X0) :
    Tendsto (fun t => Real.exp (-(ρ - n) * t) * (A * (z * (X0 * Real.exp (g * t))) ^ (-ε)) *
        (k * (X0 * Real.exp (g * t)))) atTop (𝓝 0) ↔ 0 < ρ - n - (1 - ε) * g := by
  set C := A * (z * X0) ^ (-ε) * k * X0 with hC
  have hCpos : 0 < C := by have := Real.rpow_pos_of_pos (mul_pos hz hX) (-ε); positivity
  have he : ∀ t, Real.exp (-(ρ - n) * t) * (A * (z * (X0 * Real.exp (g * t))) ^ (-ε)) *
      (k * (X0 * Real.exp (g * t))) = C * Real.exp (-(ρ - n - (1 - ε) * g) * t) := fun t => by
    rw [← mul_assoc z, Real.mul_rpow (mul_pos hz hX).le (Real.exp_pos _).le, ← Real.exp_mul]
    simp only [hC]
    rw [show -(ρ - n - (1 - ε) * g) * t = -(ρ - n) * t + g * t * -ε + g * t by ring,
      Real.exp_add, Real.exp_add]
    ring
  simp only [he]
  constructor
  · intro h
    by_contra hd
    have hd' := not_lt.mp hd
    obtain ⟨t, h1, h2⟩ := ((h.eventually (gt_mem_nhds hCpos)).and (eventually_ge_atTop 0)).exists
    have : 1 ≤ Real.exp (-(ρ - n - (1 - ε) * g) * t) :=
      Real.one_le_exp (mul_nonneg (by linarith) h2)
    nlinarith
  · intro hd
    have := (krx_exp_neg_tendsto hd).const_mul C
    rwa [mul_zero] at this

/-- Acemoglu, Proposition 20.2, MS p. 819: "provided Assumption 4 holds, the transversality
condition is satisfied" is false without `Ση = 1`. With `θ = 1/2`, `η^j = 1/2` (`Ση = 3/2`,
`ε = 1/4`), `n = 0`, `g = 1`, `ρ = 5/8`, Assumption 4 `ρ − n > (1 − θ)g` holds but the CGP's
transversality condition fails (`ρ − n < (1 − θ)Ση·g = 3/4`). -/
theorem proposition_20_2_tvc_printed_false :
    ¬ ∀ θ ρ n g ηA ηM ηS : ℝ, 0 < ηA → 0 < ηM → 0 < ηS →
      0 < stoneGeary_elasticity θ ηA ηM ηS → θ ≠ 1 → (1 - θ) * g < ρ - n →
      ∀ A z k X0 : ℝ, 0 < A → 0 < z → 0 < k → 0 < X0 →
        Tendsto (fun t => Real.exp (-(ρ - n) * t) *
          (A * (z * (X0 * Real.exp (g * t))) ^ (-stoneGeary_elasticity θ ηA ηM ηS)) *
          (k * (X0 * Real.exp (g * t)))) atTop (𝓝 0) := by
  intro H
  have h := H (1 / 2) (5 / 8) 0 1 (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [stoneGeary_elasticity]) (by norm_num) (by norm_num) 1 1 1 1
    one_pos one_pos one_pos one_pos
  rw [proposition_20_2_tvc one_pos one_pos one_pos one_pos] at h
  norm_num [stoneGeary_elasticity] at h

/-- Example economy 3: no technical progress, `g = 0`; `θ = 2`, `ρ = 1/2`, `n = 0`, `η^j = 1/3`,
`γ^A = 1/10 ≠ γ^S = 1/20` (so (20.21) fails, `Δ = 1/20`), `B^j = 1`, `L(0) = X(0) = K(0) = 1`;
`k* = 1`, `z* = 19/20`. -/
noncomputable def krx_example3 : krx_Economy where
  θ := 2
  ρ := 1 / 2
  n := 0
  g := 0
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 1 / 10
  γS := 1 / 20
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1
  f := Real.sqrt

theorem krx_example3_admissible : krx_Admissible krx_example3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example3, stoneGeary_elasticity]

theorem krx_example3_X (t : ℝ) : krx_X krx_example3 t = 1 := by simp [krx_X, krx_example3]

/-- Economy 3 has a stationary equilibrium satisfying the maximum principle. -/
theorem krx_example3_equilibrium :
    krx_Equilibrium krx_example3 (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) ∧
      krx_MaxPrinciple krx_example3
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) := by
  have hE := krx_example3_admissible
  obtain ⟨-, -, hcd, -, -, -⟩ := krx_sqrt_facts
  have hd : (0 : ℝ) < krx_example3.ρ - krx_example3.n - (1 - krx_ε krx_example3) * krx_example3.g :=
    by norm_num [krx_example3]
  obtain ⟨h1, h2, -⟩ := krx_equilibrium_of_detrended hE (k := fun _ => 1) (c := fun _ => 19 / 20)
    (μ := fun t => Real.exp (-(krx_example3.ρ - krx_example3.n -
      (1 - krx_ε krx_example3) * krx_example3.g) * t) * (19 / 20 : ℝ) ^ (-krx_ε krx_example3))
    hcd (fun _ _ => one_pos) (fun _ _ => by simp [krx_example3])
    (fun t _ => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by
      rw [krx_example3_X]; norm_num [krx_Δ, krx_pA, krx_pS, krx_example3]))
    (fun _ _ => by norm_num) continuousOn_const (fun _ _ => rfl)
    (fun t _ => by
      have := ((hasDerivAt_id' t).const_mul (-(krx_example3.ρ - krx_example3.n -
        (1 - krx_ε krx_example3) * krx_example3.g))).exp.mul_const
        ((19 / 20 : ℝ) ^ (-krx_ε krx_example3))
      refine this.congr_deriv ?_
      simp only [krx_example3]
      rw [krx_sqrt_deriv_one]
      ring)
    (by
      have := (krx_exp_neg_tendsto hd).mul_const ((19 / 20 : ℝ) ^ (-krx_ε krx_example3) * 1)
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      ring)
    (by norm_num [krx_example3])
    (fun t _ => by rw [krx_example3_X]; norm_num [krx_example3, krx_pS])
    (fun t _ => by rw [krx_example3_X]; norm_num [krx_example3, krx_Δ, krx_pA, krx_pS])
  exact ⟨h1, h2⟩

/-- Economy 3's equilibrium has constant consumption of all three goods. -/
theorem krx_example3_constant (t : ℝ) :
    (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cA t =
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cA 0 ∧
      (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cM t =
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cM 0 ∧
      (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cS t =
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cS 0 := by
  simp [krx_detrendedPath, krx_example3_X]

/-- Acemoglu, Proposition 20.3, MS p. 819: false as printed without `g ≠ 0`. Economy 3 has
`γ^A > 0`, `g = 0`, and a BGP (every consumption constant, rate `0`) satisfying the maximum
principle. -/
theorem proposition_20_3_printed_false :
    ¬ ∀ E : krx_Economy, krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      (0 < E.γA ∨ 0 < E.γS) → ¬ ∃ P, krx_BGP E P ∧ krx_MaxPrinciple E P := by
  intro H
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  obtain ⟨heq, hmp⟩ := krx_example3_equilibrium
  refine H krx_example3 krx_example3_admissible hc hd hfp h0 (Or.inl (by norm_num [krx_example3]))
    ⟨_, ⟨heq, 0, fun t _ => ?_⟩, hmp⟩
  obtain ⟨e1, e2, e3⟩ := krx_example3_constant t
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact ⟨e1, e2, e3⟩

/-- Acemoglu, Proposition 20.4, MS p. 819 ("only if"): false as printed without `g ≠ 0`.
Economy 3 has a CGP satisfying the maximum principle although `γ^A/B^A ≠ γ^S/B^S`. -/
theorem proposition_20_4_only_if_printed_false :
    ¬ ∀ E : krx_Economy, krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      (∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P) → E.γA / E.BA = E.γS / E.BS := by
  intro H
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  obtain ⟨heq, hmp⟩ := krx_example3_equilibrium
  have h := H krx_example3 krx_example3_admissible hc hd hfp h0
    ⟨_, ⟨heq, 0, fun t _ => ?_⟩, hmp⟩
  · norm_num [krx_example3] at h
  · obtain ⟨e1, e2, e3⟩ := krx_example3_constant t
    simp only [krx_c, e1, e2, e3, zero_mul, Real.exp_zero, mul_one]

/-- Economy 1 with `K(0) = 1 ≠ k*X(0)L(0) = 2`. -/
noncomputable def krx_example1' : krx_Economy := { krx_example1 with K0 := 1 }

/-- Acemoglu, Proposition 20.4, MS p. 819 ("if"): false as printed for a given `K(0)`. Economy
`krx_example1'` satisfies (20.21), `g > 0`, `ρ − n > (1 − θ)Ση·g` and all assumptions on `f`, but
`K(0) ≠ k*X(0)L(0)`, and no CGP satisfying the maximum principle exists (every such CGP has
`k ≡ k* = 1`, `krx_cgp_necessary`). -/
theorem proposition_20_4_if_printed_false :
    ¬ ∀ E : krx_Economy, krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      0 ≤ E.n → 0 < E.g → 0 < E.ρ - E.n - (1 - krx_ε E) * E.g →
      E.γA / E.BA = E.γS / E.BS → ∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P := by
  intro H
  obtain ⟨hc, hd, -, hfp, h0, hder⟩ := krx_sqrt_facts
  have hE : krx_Admissible krx_example1' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example1', krx_example1, stoneGeary_elasticity]
  obtain ⟨P, hcgp, hmp⟩ := H krx_example1' hE hc hd hfp h0
    (by norm_num [krx_example1', krx_example1]) (by norm_num [krx_example1', krx_example1])
    (by norm_num [krx_example1', krx_example1, krx_ε, stoneGeary_elasticity])
    (by norm_num [krx_example1', krx_example1])
  obtain ⟨-, kbar, hkb, hks, hK, -⟩ := krx_cgp_necessary hE hc hd hfp h0
    (by norm_num [krx_example1', krx_example1]) hcgp hmp
  have hk1 : kbar = 1 := by
    simp only [krx_example1', krx_example1, krx_ε, stoneGeary_elasticity] at hks
    rw [hder kbar hkb] at hks
    have hsq : Real.sqrt kbar = 1 := by
      have := Real.sqrt_pos.mpr hkb
      field_simp at hks
      linarith
    have := Real.sq_sqrt hkb.le
    rw [hsq] at this
    linarith
  have h0' := hK 0 le_rfl
  rw [hcgp.1.init, hk1] at h0'
  norm_num [krx_X, krx_L, krx_example1', krx_example1] at h0'

end KRXCounterexamples

end Acemoglu.StructuralChange
