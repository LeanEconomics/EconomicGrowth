/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXCounterexamples

/-!
# Kongsamut–Rebelo–Xie: Proposition 20.2 and transitional dynamics (Exercises 20.3, 20.4, 20.6)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 819–820, and Exercises 20.3,
20.4 (2) and 20.6 (MS pp. 844–845).

* `proposition_20_2`: in every equilibrium (`f` strictly concave, `θ ≠ 1`) the intratemporal
  conditions (20.19)–(20.20) hold at all dates with `p^A = B^M/B^A`, `p^S = B^M/B^S`; if the
  household's maximum-principle conditions hold, `ċ^M/c^M = (r − ρ)/ε` (`= (r − ρ)/θ` when
  `Ση = 1`, the hypothesis the book omits). `exercise_20_3` collects sufficiency, the Euler
  equation and (20.19)–(20.20) for the household problem.
* `exercise_20_6` (global stability under (20.21)): with Cass primitives for
  `f̂ = B^M f`, CRRA elasticity `ε`, `d = ρ − n − (1 − ε)g > 0`, `m = n + g`, Chapter 8's
  Proposition 8.7 gives the unique saddle path of normalised capital, converging monotonically to
  `k*`; whenever services demand and manufacturing employment stay positive along it, it is a
  competitive equilibrium satisfying the maximum principle.
* `exercise_20_4_2` (existence of an equilibrium path, (20.21) and `k(0) < k*`): positivity of
  services demand at `t = 0` suffices (manufacturing employment is then automatic).
* `exercise_20_6_instance`: non-vacuity (Cobb–Douglas `√k`, `k(0) = 1/2 < k* = 1`).

Not formalised here: existence of equilibrium when (20.21) fails (the detrended system then has
the non-autonomous term `Δ/X(t)`; stable manifolds of non-autonomous flows are deferred under
programme decision 6), and uniqueness of the equilibrium (needs necessity of the maximum
principle, decision 6).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth
  RamseyCassKoopmans

section KRXDynamics

/-- Acemoglu, Proposition 20.2, MS p. 819 (corrected). In every equilibrium, with `f` strictly
concave on `[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)` and `f(0) ≥ 0`: (20.19)–(20.20)
hold at every `t ≥ 0` (with `p^A = B^M/B^A`, `p^S = B^M/B^S`); and if the household's
maximum-principle conditions hold, then at every `t > 0` `ċ^M = c^M (r − ρ)/ε`,
`ε = 1 − (1 − θ)Ση`, which is the printed (20.18) `(r − ρ)/θ` when `Ση = 1`. -/
theorem proposition_20_2 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    (∀ t, 0 ≤ t → P.pA t * (P.cA t - E.γA) / E.ηA = P.cM t / E.ηM ∧
      P.pS t * (P.cS t + E.γS) / E.ηS = P.cM t / E.ηM) ∧
    (krx_MaxPrinciple E P → ∀ t, 0 < t →
      HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t ∧
        (E.ηA + E.ηM + E.ηS = 1 → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / E.θ)) t)) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  refine ⟨fun t ht => ?_, fun hmp t ht => ?_⟩
  · obtain ⟨-, -, -, e4, e5, -, -, f1, f2, f3⟩ := hF t ht
    rw [e4, e5, f1, f2, f3]
    exact ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩
  · obtain ⟨μ, hμ, hμd, -⟩ := hmp
    have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hE.ε_pos.ne'
      (fun s hs => (hF s hs).2.2.2.2.2.2.1) hμ hμd ht).2
    have h2 : HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t := by
      rw [(hF t ht.le).2.2.2.2.2.2.2.2.1]
      exact krx_hasDerivAt_of_eqOn (fun s hs => (hF s hs).2.2.2.2.2.2.2.2.1) h1 ht
    refine ⟨h2, fun h1' => ?_⟩
    have : krx_ε E = E.θ := by simp only [krx_ε, stoneGeary_elasticity, h1']; ring
    rwa [this] at h2

/-- Acemoglu, Exercise 20.3, MS p. 844. For the household problem of §20.1 (`krx_HouseholdFeasible`,
`krx_objective`, `krx_HouseholdOptimal`; part (1)) with constant prices: (2) the reduced
Hamiltonian conditions with the transversality condition make the Stone–Geary plan optimal, and
give the Euler equation `Ż = Z (r − ρ)/ε` for `t > 0`; (3) the plan satisfies (20.19)–(20.20). -/
theorem exercise_20_3 {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ} {r w a Z μ : ℝ → ℝ}
    (hθ : θ ≠ 1) (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS)
    (hε : 0 < stoneGeary_elasticity θ ηA ηM ηS) (hr : Continuous r) (h0 : a 0 = a0)
    (hZ : ∀ t, 0 ≤ t → 0 < Z t) (hZc : ContinuousOn Z (Ici 0))
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + (w t - (pA * γA - pS * γS)) - Z t) t)
    (hμ : ∀ t, 0 ≤ t → μ t =
      stoneGeary_scale θ ηA ηM ηS pA pS * Z t ^ (-stoneGeary_elasticity θ ηA ηM ηS))
    (hμd : ∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) atTop (𝓝 0)) :
    krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w (fun _ => pA) (fun _ => pS) a0 a
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z t)) ∧
    (∀ t, 0 < t → HasDerivAt Z (Z t * ((r t - ρ) / stoneGeary_elasticity θ ηA ηM ηS)) t) ∧
    (∀ t, pA * (stoneGeary_demandA ηA ηM ηS γA pA (Z t) - γA) / ηA =
        stoneGeary_demandM ηA ηM ηS (Z t) / ηM ∧
      pS * (stoneGeary_demandS ηA ηM ηS γS pS (Z t) + γS) / ηS =
        stoneGeary_demandM ηA ηM ηS (Z t) / ηM) :=
  ⟨krx_household_sufficiency hθ hA hM hS hpA hpS hε hr h0 hZ hZc ha hμ hμd htvc,
    fun _ ht => (equation_20_18 (ηA := ηA) (ηM := ηM) (ηS := ηS)
      (stoneGeary_scale_pos hA hM hS hpA hpS) hε.ne' hZ hμ hμd ht).1,
    fun _ => ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩⟩

/-- Acemoglu, Exercise 20.6, MS p. 845 (global stability of the CGP), under (20.21). Let
`f̂ = B^M f` with CRRA elasticity `ε` satisfy Chapter 8's Cass primitives with
`d = ρ − n − (1 − ε)g` and `m = n + g`, and `k(0) = K(0)/(X(0)L(0)) > 0`. Then there are
normalised capital and consumption paths `k, z` with `k(0) = k(0)`, `k → k*` (the CGP ratio),
monotonically (`k ↑` if `k(0) < k*`, `k ↓` if `k(0) > k*`), and whenever services demand and
manufacturing employment are positive along them, the induced path is a competitive equilibrium
satisfying the household's maximum principle, with effective capital–labour ratio `k`. -/
theorem exercise_20_6 {E : krx_Economy} (hE : krx_Admissible E) (hΔ : krx_Δ E = 0)
    (P : CassPrimitives (fun k => E.BM * E.f k) (crraUtility (krx_ε E))
      (E.ρ - E.n - (1 - krx_ε E) * E.g) (E.n + E.g + 0))
    (hk0 : 0 < E.K0 / (E.X0 * E.L0)) :
    ∃ k c : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 ≤ t → 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (E.BM * E.f (k t) - (E.n + E.g) * k t - c t) t) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧
      (E.K0 / (E.X0 * E.L0) < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < E.K0 / (E.X0 * E.L0) → StrictAntiOn k (Ici 0)) ∧
      ((∀ t, 0 ≤ t →
          E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) ∧
          (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t < E.BM * E.f (k t)) →
        krx_Equilibrium E (krx_detrendedPath E k c) ∧
          krx_MaxPrinciple E (krx_detrendedPath E k c) ∧
          ∀ t, 0 ≤ t → (krx_detrendedPath E k c).K t / (krx_X E t * krx_L E t) = k t) := by
  have hε := hE.ε_pos
  have hε1 : krx_ε E ≠ 1 := by
    have h1 := hE.θ_ne_one
    have hs : 0 < E.ηA + E.ηM + E.ηS := by
      have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
    simp only [krx_ε, stoneGeary_elasticity]
    intro h
    have : (1 - E.θ) * (E.ηA + E.ηM + E.ηS) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · linarith
  obtain ⟨k, c, μ, h0, hsol, hkpos, -, htvc, hlim, -, hmono, hanti, -, -⟩ :=
    proposition_8_7 (θ := krx_ε E) (δ := 0) hε hε1 P hk0
  obtain ⟨hcpos, hcc, hkd, hμ, hμd⟩ := hsol
  have hderiv : deriv (fun k => E.BM * E.f k) = fun x => E.BM * deriv E.f x :=
    deriv_const_mul_field' _
  have hkd' : ∀ t, 0 ≤ t → HasDerivAt k (E.BM * E.f (k t) - (E.n + E.g) * k t - c t) t :=
    fun t ht => (hkd t ht).congr_deriv (by ring)
  refine ⟨k, c, h0, hkpos, hcpos, hkd', hlim, hmono, fun h => (hanti h).1, fun hcond => ?_⟩
  have hBM := hE.BM_pos
  have hfc : ContinuousOn (deriv E.f) (Ioi 0) := by
    have h1 := P.f_prime_cont
    rw [hderiv] at h1
    refine (h1.div_const E.BM).congr fun x _ => ?_
    field_simp
  have hfk : ∀ t, 0 ≤ t → 0 < E.f (k t) := fun t ht => by
    have hW := (krx_wage_strictMono P.f_conc P.f_diff).2 (k t) (hkpos t ht)
    have hfp := P.f_prime_pos (k t) (hkpos t ht)
    have hz : E.BM * E.f 0 = 0 := P.f_zero
    rw [hderiv] at hfp hW
    have : 0 < E.BM * E.f (k t) := by nlinarith [hkpos t ht]
    exact pos_of_mul_pos_right this hBM.le
  refine krx_equilibrium_of_detrended hE hfc hkpos hfk
    (fun t ht => (hkd' t ht).congr_deriv (by rw [hΔ, zero_div, sub_zero])) hcpos hcc
    (fun t ht => by
      rw [hμ t ht, (continuousHamiltonian_crra_derivs hε1 (hcpos t ht)).1.deriv])
    (fun t ht => (hμd t ht).congr_deriv (by rw [hderiv]; ring))
    ((htvc.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [hμ T hT]))) (by rw [h0]; field_simp [hE.X0_pos.ne', hE.L0_pos.ne'])
    (fun t ht => (hcond t ht).1) (fun t ht => by rw [hΔ, zero_div, add_zero]; exact (hcond t ht).2)

/-- Acemoglu, Exercise 20.4 (2), MS p. 845 (existence of an equilibrium path), in the case
(20.21) and `k(0) < k*`. With the hypotheses of `exercise_20_6` and `g ≥ 0`, along the saddle
path manufacturing employment is automatically positive, and services demand stays positive
if it is positive at `t = 0`; then an equilibrium (satisfying the maximum principle) exists. -/
theorem exercise_20_4_2 {E : krx_Economy} (hE : krx_Admissible E) (hΔ : krx_Δ E = 0)
    (hg : 0 ≤ E.g)
    (P : CassPrimitives (fun k => E.BM * E.f k) (crraUtility (krx_ε E))
      (E.ρ - E.n - (1 - krx_ε E) * E.g) (E.n + E.g + 0))
    (hk0 : 0 < E.K0 / (E.X0 * E.L0)) (hlow : E.K0 / (E.X0 * E.L0) < cassSteady P) :
    ∃ k c : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ Tendsto k atTop (𝓝 (cassSteady P)) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → 0 < c t) ∧
      (E.γS < E.ηS * (c 0 * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) →
        krx_Equilibrium E (krx_detrendedPath E k c) ∧
          krx_MaxPrinciple E (krx_detrendedPath E k c) ∧
          ∀ t, 0 ≤ t → (krx_detrendedPath E k c).K t / (krx_X E t * krx_L E t) = k t) := by
  obtain ⟨k, c, h0, hkpos, hcpos, hkd, hlim, hmono, -, hcond⟩ := exercise_20_6 hE hΔ P hk0
  obtain ⟨hkm, hcm⟩ := hmono hlow
  refine ⟨k, c, h0, hlim, hkm, hcpos, fun hs0 => hcond fun t ht => ⟨?_, ?_⟩⟩
  · refine lt_of_lt_of_le hs0 ?_
    have hpS := krx_pS_pos hE
    have hs : 0 < E.ηA + E.ηM + E.ηS := by
      have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
    have hc : c 0 ≤ c t := hcm.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hX : E.X0 ≤ krx_X E t := by
      unfold krx_X
      have : 1 ≤ Real.exp (E.g * t) := Real.one_le_exp (mul_nonneg hg ht)
      nlinarith [hE.X0_pos]
    have hp : c 0 * E.X0 ≤ c t * krx_X E t := mul_le_mul hc hX hE.X0_pos.le (hcpos t ht).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hE.ηS_pos.le)
      (by positivity)
  · -- `k̇ ≥ 0` along the increasing path, so `z ≤ f̂(k) − (n + g)k`
    have hd0 : 0 ≤ E.BM * E.f (k t) - (E.n + E.g) * k t - c t := by
      have h1 := ((hkd t ht).hasDerivWithinAt (s := Ici 0)).derivWithin
        (uniqueDiffOn_Ici 0 t (mem_Ici.mpr ht))
      rw [← h1]
      exact hkm.monotoneOn.derivWithin_nonneg
    have hm : 0 ≤ (E.n + E.g) * k t := by
      have := P.m_pos
      have := hkpos t ht
      have : 0 < E.n + E.g := by linarith
      positivity
    have hlt : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) < 1 := by
      have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos
      rw [div_lt_one (by linarith)]; linarith
    have := hcpos t ht
    nlinarith

/-- Example economy 4 (for Exercise 20.6): homothetic case `γ^A = γ^S = 0`, `θ = 2`, `ρ = 1/4`,
`n = 0`, `g = 1/8`, `η^j = 1/3`, `B^j = 1`, `L(0) = X(0) = 1`, `K(0) = 1/2`, `f(k) = k^{1/2}`. -/
noncomputable def krx_example4 : krx_Economy where
  θ := 2
  ρ := 1 / 4
  n := 0
  g := 1 / 8
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 0
  γS := 0
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1 / 2
  f := fun k => k ^ (1 / 2 : ℝ)

/-- Non-vacuity of Exercises 20.4 (2) and 20.6: in economy 4 (`k(0) = 1/2 < k* = 1`) an
equilibrium satisfying the maximum principle exists and its effective capital–labour ratio
rises monotonically to `k* = 1`. -/
theorem exercise_20_6_instance :
    ∃ k c : ℝ → ℝ, Tendsto k atTop (𝓝 1) ∧ StrictMonoOn k (Ici 0) ∧
      krx_Equilibrium krx_example4 (krx_detrendedPath krx_example4 k c) ∧
      krx_MaxPrinciple krx_example4 (krx_detrendedPath krx_example4 k c) := by
  have hE : krx_Admissible krx_example4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example4, stoneGeary_elasticity]
  have hε : krx_ε krx_example4 = 2 := by
    norm_num [krx_ε, krx_example4, stoneGeary_elasticity]
  have hfun : (fun k => krx_example4.BM * krx_example4.f k) = fun k : ℝ => k ^ (1 / 2 : ℝ) := by
    funext k; simp [krx_example4]
  have hP : CassPrimitives (fun k => krx_example4.BM * krx_example4.f k)
      (crraUtility (krx_ε krx_example4))
      (krx_example4.ρ - krx_example4.n - (1 - krx_ε krx_example4) * krx_example4.g)
      (krx_example4.n + krx_example4.g + 0) := by
    rw [hfun, hε]
    exact AKMM.ContinuousTime.ramseySaddle_primitives (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [krx_example4]) (by norm_num [krx_example4])
  have hks : cassSteady hP = 1 := by
    refine cassSteady_eq hP one_pos ?_
    rw [hfun, hε]
    have := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := 1 / 2) (Or.inl one_ne_zero)
    rw [this.deriv]
    norm_num [krx_example4]
  obtain ⟨k, c, -, hlim, hmono, hcpos, hcond⟩ := exercise_20_4_2 hE
    (by norm_num [krx_Δ, krx_example4]) (by norm_num [krx_example4]) hP
    (by norm_num [krx_example4]) (by rw [hks]; norm_num [krx_example4])
  rw [hks] at hlim
  have := hcond (by
    have := hcpos 0 le_rfl
    simp only [krx_example4, krx_pS]
    positivity)
  exact ⟨k, c, hlim, hmono, this.1, this.2.1⟩

end KRXDynamics

end Acemoglu.StructuralChange
