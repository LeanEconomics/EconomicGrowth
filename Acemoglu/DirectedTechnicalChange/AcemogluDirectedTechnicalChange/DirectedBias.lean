/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluSolow.CobbDouglasCES

/-!
# Factor-augmenting and factor-biased technical change (Acemoglu §15.2)

Acemoglu, *Introduction to Modern Economic Growth*, §15.2, MS pp. 567–570, and Exercise 15.1.

* Factor-augmenting change: the condition `∂F/∂A = (L/A) ∂F/∂L` holds iff `F` has the form
  `F(AL, H)`: `definition_15_lAugmenting_iff`; the `H` version `definition_15_hAugmenting_iff`;
  an instance of the derivative hypothesis `bias_HasPartials_instance`.
* Factor-biased change: `IsLBiased`, `IsHBiased` (sign of `∂(MP_L/MP_H)/∂A`).
* The two-factor CES `directedCES` (`γ_L + γ_H = 1`) is Ch. 2's `cesProduction`:
  `directedCES_eq_cesProduction`. Its relative marginal product (15.1) `equation_15_1`
  (Exercise 15.1: `exercise_15_1`); `σ` is the inverse log-slope `equation_15_sigma_logslope`;
  `H`-augmenting change is `H`-biased iff `σ > 1`, `L`-biased iff `σ < 1`:
  `equation_15_1_bias_deriv`, `proposition_15_bias_iff`, `proposition_15_lbias_iff`.
* Weak and strong equilibrium bias: `HasWeakEquilibriumBias`, `HasStrongEquilibriumBias`; for the
  CES weak bias is the sign of `d (A_H/A_L)^{(σ-1)/σ} / d(H/L)`: `equation_15_weak_bias_ces`.
* The Leontief limit `σ → 0`: `directedCES_tendsto_leontief` (reusing Ch. 2's
  `example_2_3_limit_zero`); from the kink `A_L L = A_H H` any rise in `A_H` drives the relative
  marginal product of `H` to `0`: `equation_15_leontief_price_zero`. The printed starting point
  `γ_L A_L L = γ_H A_H H` is wrong: `equation_15_leontief_printed_false`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Augmenting

/-- Acemoglu, §15.2, MS p. 568: technical change is `L`-augmenting when
`∂F/∂A = (L/A) ∂F/∂L` at every point with `L, A > 0`; `FL`, `FA` are the partial derivatives of
`F(L, H, A)` in `L` and `A`. -/
def IsLAugmenting (FL FA : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ L H A, 0 < L → 0 < A → FA L H A = L / A * FL L H A

/-- The joint derivative hypothesis: for each `H`, `(L, A) ↦ F(L, H, A)` is differentiable at
positive points with partial derivatives `FL`, `FA`. -/
def bias_HasPartials (F FL FA : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ L H A, 0 < L → 0 < A → HasFDerivAt (fun q : ℝ × ℝ => F q.1 H q.2)
    (FL L H A • ContinuousLinearMap.fst ℝ ℝ ℝ + FA L H A • ContinuousLinearMap.snd ℝ ℝ ℝ) (L, A)

theorem bias_hasDerivAt_L {F FL FA : ℝ → ℝ → ℝ → ℝ} (hF : bias_HasPartials F FL FA)
    {L H A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    HasDerivAt (fun L' => F L' H A) (FL L H A) L := by
  have hq : HasDerivAt (fun L' : ℝ => (L', A)) ((1 : ℝ), (0 : ℝ)) L :=
    (hasDerivAt_id L).prodMk (hasDerivAt_const L A)
  have h := (hF L H A hL hA).comp_hasDerivAt L hq
  simpa [Function.comp_def] using h

theorem bias_hasDerivAt_A {F FL FA : ℝ → ℝ → ℝ → ℝ} (hF : bias_HasPartials F FL FA)
    {L H A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    HasDerivAt (fun A' => F L H A') (FA L H A) A := by
  have hq : HasDerivAt (fun A' : ℝ => (L, A')) ((0 : ℝ), (1 : ℝ)) A :=
    (hasDerivAt_const A L).prodMk (hasDerivAt_id A)
  have h := (hF L H A hL hA).comp_hasDerivAt A hq
  simpa [Function.comp_def] using h

/-- Acemoglu, §15.2, MS p. 568: **`L`-augmenting change is the form `F(AL, H)`**. For a
differentiable `F(L, H, A)`, `∂F/∂A = (L/A) ∂F/∂L` on `L, A > 0` iff `F(L, H, A) = G(AL, H)` for
some `G`. -/
theorem definition_15_lAugmenting_iff {F FL FA : ℝ → ℝ → ℝ → ℝ}
    (hF : bias_HasPartials F FL FA) :
    IsLAugmenting FL FA ↔ ∃ G : ℝ → ℝ → ℝ, ∀ L H A, 0 < L → 0 < A → F L H A = G (A * L) H := by
  constructor
  · intro hpde
    refine ⟨fun x H => F x H 1, fun L H A hL hA => ?_⟩
    set φ : ℝ → ℝ := fun a => F (L * A / a) H a
    have hφ : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt φ 0 a := by
      intro a ha
      have ha' : (0 : ℝ) < a := ha
      have hℓ : 0 < L * A / a := by positivity
      have hc : HasDerivAt (fun a' : ℝ => L * A / a') (-(L * A) / a ^ 2) a := by
        have := (hasDerivAt_inv ha'.ne').const_mul (L * A)
        convert this using 1
        · funext a'; rw [div_eq_mul_inv]
        · field_simp
      have hq : HasDerivAt (fun a' : ℝ => (L * A / a', a')) (-(L * A) / a ^ 2, (1 : ℝ)) a :=
        hc.prodMk (hasDerivAt_id a)
      have h := HasFDerivAt.comp_hasDerivAt (f := fun a' : ℝ => (L * A / a', a')) a
        (hF (L * A / a) H a hℓ ha') hq
      have h0 : FL (L * A / a) H a * (-(L * A) / a ^ 2) + FA (L * A / a) H a * 1 = 0 := by
        rw [hpde _ _ _ hℓ ha']
        field_simp
        ring
      have e : (FL (L * A / a) H a • ContinuousLinearMap.fst ℝ ℝ ℝ +
          FA (L * A / a) H a • ContinuousLinearMap.snd ℝ ℝ ℝ) (-(L * A) / a ^ 2, (1 : ℝ)) =
          FL (L * A / a) H a * (-(L * A) / a ^ 2) + FA (L * A / a) H a * 1 := by
        simp [smul_eq_mul]
      rw [e, h0] at h
      exact h
    have hdiff : DifferentiableOn ℝ φ (Ioi 0) := fun a ha =>
      (hφ a ha).differentiableAt.differentiableWithinAt
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected hdiff
      (fun a ha => (hφ a ha).deriv) (show A ∈ Ioi (0 : ℝ) from hA)
      (show (1 : ℝ) ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr one_pos)
    simp only [φ, div_one] at hconst
    rw [mul_div_assoc, div_self hA.ne', mul_one] at hconst
    rw [hconst, mul_comm]
  · rintro ⟨G, hG⟩ L H A hL hA
    have hG1 : ∀ L' H' A', 0 < L' → 0 < A' → F L' H' A' = F (A' * L') H' 1 := by
      intro L' H' A' hL' hA'
      rw [hG L' H' A' hL' hA', hG (A' * L') H' 1 (by positivity) one_pos, one_mul]
    have hg : HasDerivAt (fun x => F x H 1) (FL (A * L) H 1) (A * L) :=
      bias_hasDerivAt_L hF (by positivity) one_pos
    have hdA : HasDerivAt (fun A' => F L H A') (FL (A * L) H 1 * L) A := by
      have h := hg.comp A ((hasDerivAt_id A).mul_const L)
      simp only [one_mul] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hA] with A' hA'
      exact hG1 L H A' hL hA'
    have hdL : HasDerivAt (fun L' => F L' H A) (FL (A * L) H 1 * A) L := by
      have h := hg.comp L ((hasDerivAt_id L).const_mul A)
      simp only [mul_one] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hL] with L' hL'
      exact hG1 L' H A hL' hA
    rw [(bias_hasDerivAt_A hF hL hA).unique hdA, (bias_hasDerivAt_L hF hL hA).unique hdL]
    field_simp

/-- Acemoglu, §15.2, MS p. 568: `H`-augmenting change (`∂F/∂A = (H/A) ∂F/∂H`) is the form
`F(L, AH)`; this is `definition_15_lAugmenting_iff` with the roles of `L` and `H` exchanged. -/
theorem definition_15_hAugmenting_iff {F FH FA : ℝ → ℝ → ℝ → ℝ}
    (hF : bias_HasPartials (fun H L A => F L H A) (fun H L A => FH L H A)
      (fun H L A => FA L H A)) :
    (∀ L H A, 0 < H → 0 < A → FA L H A = H / A * FH L H A) ↔
      ∃ G : ℝ → ℝ → ℝ, ∀ L H A, 0 < H → 0 < A → F L H A = G L (A * H) := by
  have h := definition_15_lAugmenting_iff hF
  simp only [IsLAugmenting] at h
  constructor
  · intro hpde
    obtain ⟨G, hG⟩ := h.mp (fun H L A hH hA => hpde L H A hH hA)
    exact ⟨fun L x => G x L, fun L H A hH hA => hG H L A hH hA⟩
  · rintro ⟨G, hG⟩ L H A hH hA
    exact h.mpr ⟨fun x L => G L x, fun H' L' A' hH' hA' => hG L' H' A' hH' hA'⟩ H L A hH hA

/-- Non-vacuity: `F(L, H, A) = AL + H` has the partial derivatives `F_L = A`, `F_A = L`, and is
`L`-augmenting. -/
theorem bias_HasPartials_instance :
    bias_HasPartials (fun L H A => A * L + H) (fun _ _ A => A) (fun L _ _ => L) ∧
      IsLAugmenting (fun _ _ A => A) (fun L _ _ => L) := by
  refine ⟨fun L H A _ _ => ?_, fun L H A _ hA => by field_simp⟩
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((L, A) : ℝ × ℝ))).mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((L, A) : ℝ × ℝ)))).add_const H
  simpa [add_comm] using h

end Augmenting

section Biased

/-- The relative marginal product `MP_H / MP_L` of a two-factor function `F(L, H)`. -/
noncomputable def relativeMPH (F : ℝ → ℝ → ℝ) (L H : ℝ) : ℝ :=
  deriv (fun H' => F L H') H / deriv (fun L' => F L' H) L

/-- Acemoglu, §15.2, MS p. 568: change in `A` is `L`-biased at `(L, H, A)` if it raises
`MP_L/MP_H`, i.e. `∂(MP_L/MP_H)/∂A ≥ 0`. -/
def IsLBiased (F : ℝ → ℝ → ℝ → ℝ) (L H A : ℝ) : Prop :=
  0 ≤ deriv (fun A' => (relativeMPH (fun L' H' => F L' H' A') L H)⁻¹) A

/-- Acemoglu, §15.2, MS p. 568: change in `A` is `H`-biased at `(L, H, A)` if it raises
`MP_H/MP_L`. -/
def IsHBiased (F : ℝ → ℝ → ℝ → ℝ) (L H A : ℝ) : Prop :=
  0 ≤ deriv (fun A' => relativeMPH (fun L' H' => F L' H' A') L H) A

/-- Acemoglu, §15.2, MS p. 568: the two-factor CES production function
`Y = [γ_L (A_L L)^{(σ-1)/σ} + γ_H (A_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`. -/
noncomputable def directedCES (γL γH σ AL AH L H : ℝ) : ℝ :=
  (γL * (AL * L) ^ ((σ - 1) / σ) + γH * (AH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- With `γ_L + γ_H = 1` the CES of §15.2 is Ch. 2's (2.37) with `K = H`, `A_K = A_H`. -/
theorem directedCES_eq_cesProduction {γL γH σ AL AH L H : ℝ} (hγ : γL + γH = 1) :
    directedCES γL γH σ AL AH L H = Acemoglu.Solow.cesProduction 1 AH AL γH σ H L := by
  rw [directedCES, Acemoglu.Solow.cesProduction, one_mul, show γL = 1 - γH by linarith,
    add_comm]

/-- The closed form of (15.1): `γ (A_H/A_L)^{(σ-1)/σ} (H/L)^{-1/σ}` with `γ = γ_H/γ_L`. -/
noncomputable def cesRelativeMPH (γL γH σ AL AH L H : ℝ) : ℝ :=
  γH / γL * (AH / AL) ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹)

theorem bias_sigma_exponent {σ : ℝ} (hσ : 0 < σ) : (σ - 1) / σ - 1 = -σ⁻¹ := by
  field_simp
  ring

/-- Acemoglu, (15.1), MS p. 569: **the relative marginal product of the CES**,
`MP_H/MP_L = γ (A_H/A_L)^{(σ-1)/σ} (H/L)^{-1/σ}`, `γ = γ_H/γ_L`. Derived from Ch. 2's
`example_2_3_sigma`. -/
theorem equation_15_1 {γL γH σ AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L)
    (hH : 0 < H) :
    relativeMPH (directedCES γL γH σ AL AH) L H = cesRelativeMPH γL γH σ AL AH L H := by
  have hγH1 : γH < 1 := by linarith
  have hfun : ∀ L' H', directedCES γL γH σ AL AH L' H' =
      Acemoglu.Solow.cesProduction 1 AH AL γH σ H' L' := fun L' H' =>
    directedCES_eq_cesProduction hγ
  simp only [relativeMPH, hfun]
  have h := (Acemoglu.Solow.example_2_3_sigma (AH := 1) one_pos hAH hAL hγH hγH1 hσ hσ1 hH
    hL).1
  rw [h, cesRelativeMPH, bias_sigma_exponent hσ, show γH / γL = γH / (1 - γH) by
    rw [show γL = 1 - γH by linarith]]
  have hr : (σ - 1) / σ = 1 + -σ⁻¹ := by field_simp; ring
  rw [Real.div_rpow hAH.le hAL.le, hr, Real.rpow_add hAH, Real.rpow_add hAL, Real.rpow_one,
    Real.rpow_one]
  have : (1 - γH) ≠ 0 := by linarith
  have := Real.rpow_pos_of_pos hAH (-σ⁻¹)
  have := Real.rpow_pos_of_pos hAL (-σ⁻¹)
  field_simp

/-- Acemoglu, Exercise 15.1, MS p. 604: derive (15.1). -/
theorem exercise_15_1 {γL γH σ AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L)
    (hH : 0 < H) :
    relativeMPH (directedCES γL γH σ AL AH) L H =
      γH / γL * (AH / AL) ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) :=
  equation_15_1 hγL hγH hγ hσ hσ1 hAL hAH hL hH

/-- Acemoglu, §15.2, MS p. 569: **`σ` is the elasticity of substitution**,
`σ = -(d log(MP_H/MP_L) / d log(H/L))⁻¹`, in the sense of Ch. 2's (2.36). -/
theorem equation_15_sigma_logslope {γL γH σ AL AH κ : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hAL : 0 < AL) (hAH : 0 < AH) :
    Acemoglu.Solow.equation_2_36 (fun κ => γH / γL * (AH / AL) ^ ((σ - 1) / σ) * κ ^ (-σ⁻¹)) κ =
      σ := by
  have hc : 0 < γH / γL * (AH / AL) ^ ((σ - 1) / σ) := by
    have := Real.rpow_pos_of_pos (div_pos hAH hAL) ((σ - 1) / σ)
    positivity
  rw [Acemoglu.Solow.equation_2_36_power hc, inv_neg, neg_neg, inv_inv]

/-- The derivative of (15.1) in `A_H`: `(σ-1)/σ · (MP_H/MP_L) / A_H`. -/
theorem equation_15_1_hasDerivAt {γL γH σ AL AH L H : ℝ} (hAL : 0 < AL) (hAH : 0 < AH) :
    HasDerivAt (fun AH' => cesRelativeMPH γL γH σ AL AH' L H)
      ((σ - 1) / σ * cesRelativeMPH γL γH σ AL AH L H / AH) AH := by
  have h1 : HasDerivAt (fun AH' : ℝ => AH' / AL) (1 / AL) AH := by
    simpa using (hasDerivAt_id AH).div_const AL
  have h2 := (h1.rpow_const (p := (σ - 1) / σ) (Or.inl (div_pos hAH hAL).ne'))
  have h3 := (h2.const_mul (γH / γL)).mul_const ((H / L) ^ (-σ⁻¹))
  refine h3.congr_deriv ?_
  simp only [cesRelativeMPH]
  rw [Real.rpow_sub_one (div_pos hAH hAL).ne']
  field_simp

/-- Acemoglu, §15.2, MS p. 569: the derivative of `MP_H/MP_L` (15.1) with respect to `A_H` is
`(σ-1)/σ · (MP_H/MP_L)/A_H`; so `H`-augmenting change is `H`-biased (strictly) iff `σ > 1`,
`L`-biased iff `σ < 1`, and neutral when `σ = 1`. -/
theorem equation_15_1_bias_deriv {γL γH σ AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hσ : 0 < σ) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L) (hH : 0 < H) :
    (0 < deriv (fun AH' => cesRelativeMPH γL γH σ AL AH' L H) AH ↔ 1 < σ) ∧
      (deriv (fun AH' => cesRelativeMPH γL γH σ AL AH' L H) AH < 0 ↔ σ < 1) ∧
      (deriv (fun AH' => cesRelativeMPH γL γH σ AL AH' L H) AH = 0 ↔ σ = 1) := by
  rw [(equation_15_1_hasDerivAt hAL hAH).deriv]
  have hR : 0 < cesRelativeMPH γL γH σ AL AH L H := by
    have := Real.rpow_pos_of_pos (div_pos hAH hAL) ((σ - 1) / σ)
    have := Real.rpow_pos_of_pos (div_pos hH hL) (-σ⁻¹)
    simp only [cesRelativeMPH]; positivity
  have hpos : 0 < cesRelativeMPH γL γH σ AL AH L H / AH / σ := by positivity
  have e : (σ - 1) / σ * cesRelativeMPH γL γH σ AL AH L H / AH =
      (σ - 1) * (cesRelativeMPH γL γH σ AL AH L H / AH / σ) := by
    field_simp
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_right hpos]; constructor <;> intro h <;> linarith
  · constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  · rw [mul_eq_zero, or_iff_left hpos.ne']; constructor <;> intro h <;> linarith

/-- The CES relative marginal product as a function of `A_H` agrees with (15.1) near `A_H`. -/
theorem bias_relativeMPH_eventually {γL γH σ AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L)
    (hH : 0 < H) :
    (fun AH' => relativeMPH (fun L' H' => directedCES γL γH σ AL AH' L' H') L H) =ᶠ[𝓝 AH]
      fun AH' => cesRelativeMPH γL γH σ AL AH' L H := by
  filter_upwards [Ioi_mem_nhds hAH] with AH' hAH'
  exact equation_15_1 hγL hγH hγ hσ hσ1 hAL hAH' hL hH

/-- Acemoglu, §15.2, MS p. 569: **`H`-augmenting change is `H`-biased iff `σ > 1`** (for the
CES with `σ ≠ 1`; for `σ > 1` the derivative is strictly positive). -/
theorem proposition_15_bias_iff {γL γH σ AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L)
    (hH : 0 < H) :
    IsHBiased (fun L' H' AH' => directedCES γL γH σ AL AH' L' H') L H AH ↔ 1 < σ := by
  simp only [IsHBiased]
  rw [(bias_relativeMPH_eventually hγL hγH hγ hσ hσ1 hAL hAH hL hH).deriv_eq]
  obtain ⟨h1, -, h3⟩ := equation_15_1_bias_deriv (L := L) (H := H) hγL hγH hσ hAL hAH hL hH
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact h1.mp h
    · exact absurd (h3.mp h.symm) hσ1
  · intro h; exact (h1.mpr h).le

/-- Acemoglu, §15.2, MS p. 569: with gross complements (`σ < 1`) `H`-augmenting change is
`L`-biased: `∂(MP_L/MP_H)/∂A_H ≥ 0` iff `σ < 1` (for `σ ≠ 1`). -/
theorem proposition_15_lbias_iff {γL γH σ AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L)
    (hH : 0 < H) :
    IsLBiased (fun L' H' AH' => directedCES γL γH σ AL AH' L' H') L H AH ↔ σ < 1 := by
  simp only [IsLBiased]
  have hev : (fun AH' => (relativeMPH (fun L' H' => directedCES γL γH σ AL AH' L' H') L H)⁻¹)
      =ᶠ[𝓝 AH] fun AH' => (cesRelativeMPH γL γH σ AL AH' L H)⁻¹ := by
    filter_upwards [bias_relativeMPH_eventually hγL hγH hγ hσ hσ1 hAL hAH hL hH] with x hx
    rw [hx]
  rw [hev.deriv_eq]
  have hR : 0 < cesRelativeMPH γL γH σ AL AH L H := by
    have := Real.rpow_pos_of_pos (div_pos hAH hAL) ((σ - 1) / σ)
    have := Real.rpow_pos_of_pos (div_pos hH hL) (-σ⁻¹)
    simp only [cesRelativeMPH]; positivity
  have hd := (equation_15_1_hasDerivAt (γL := γL) (γH := γH) (σ := σ) (L := L) (H := H) hAL
    hAH).fun_inv hR.ne'
  rw [hd.deriv]
  obtain ⟨h1, h2, h3⟩ := equation_15_1_bias_deriv (L := L) (H := H) hγL hγH hσ hAL hAH hL hH
  rw [(equation_15_1_hasDerivAt hAL hAH).deriv] at h1 h2 h3
  have hsq : 0 < cesRelativeMPH γL γH σ AL AH L H ^ 2 := by positivity
  rw [neg_div, neg_nonneg, div_nonpos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_le.mpr hsq)
    · rcases h.lt_or_eq with h | h
      · exact h2.mp h
      · exact absurd (h3.mp h) hσ1
  · intro h; exact Or.inr ⟨(h2.mpr h).le, hsq.le⟩

end Biased

section EquilibriumBias

/-- Acemoglu, §15.2, MS p. 570: **weak equilibrium bias** at relative supply `h`: with relative
marginal product `rel(a, h)` (`a = A_H/A_L`) and induced technology `a(h)`,
`∂rel/∂a · da/dh ≥ 0`. -/
def HasWeakEquilibriumBias (rel : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (h : ℝ) : Prop :=
  0 ≤ deriv (fun x => rel x h) (a h) * deriv a h

/-- Acemoglu, §15.2, MS p. 570: **strong equilibrium bias** at `h`:
`d rel(a(h), h)/dh > 0`. -/
def HasStrongEquilibriumBias (rel : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (h : ℝ) : Prop :=
  0 < deriv (fun h' => rel (a h') h') h

/-- Acemoglu, §15.2, MS p. 570: for the CES relative marginal product
`rel(a, h) = γ a^{(σ-1)/σ} h^{-1/σ}`, weak equilibrium bias holds iff
`d a(h)^{(σ-1)/σ}/dh ≥ 0`. -/
theorem equation_15_weak_bias_ces {γ σ h : ℝ} {a : ℝ → ℝ} {a' : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (ha : 0 < a h) (had : HasDerivAt a a' h) :
    HasWeakEquilibriumBias (fun x h => γ * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹)) a h ↔
      0 ≤ deriv (fun h' => a h' ^ ((σ - 1) / σ)) h := by
  simp only [HasWeakEquilibriumBias]
  have hx : HasDerivAt (fun x => γ * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
      (γ * ((σ - 1) / σ * a h ^ ((σ - 1) / σ - 1)) * h ^ (-σ⁻¹)) (a h) :=
    ((Real.hasDerivAt_rpow_const (Or.inl ha.ne')).const_mul γ).mul_const _
  have hy := had.rpow_const (p := (σ - 1) / σ) (Or.inl ha.ne')
  rw [hx.deriv, had.deriv, hy.deriv]
  have hc : 0 < γ * h ^ (-σ⁻¹) := by
    have := Real.rpow_pos_of_pos hh (-σ⁻¹); positivity
  have e : γ * ((σ - 1) / σ * a h ^ ((σ - 1) / σ - 1)) * h ^ (-σ⁻¹) * a' =
      (γ * h ^ (-σ⁻¹)) * (a' * ((σ - 1) / σ) * a h ^ ((σ - 1) / σ - 1)) := by ring
  rw [e, mul_nonneg_iff_of_pos_left hc]

end EquilibriumBias

section Leontief

/-- Acemoglu, §15.2, MS p. 569: as `σ → 0` the CES tends to the Leontief function
`min(A_L L, A_H H)` (the distribution weights drop out; Ch. 2's `example_2_3_limit_zero`). -/
theorem directedCES_tendsto_leontief {γL γH AL AH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hAL : 0 < AL) (hAH : 0 < AH) (hL : 0 < L) (hH : 0 < H) :
    Tendsto (fun σ => directedCES γL γH σ AL AH L H) (𝓝[>] 0) (𝓝 (min (AH * H) (AL * L))) := by
  have h := Acemoglu.Solow.example_2_3_limit_zero (AH := 1) hAH hAL hγH (by linarith) hH hL
  rw [one_mul] at h
  refine h.congr fun σ => ?_
  rw [directedCES_eq_cesProduction hγ]

/-- (15.1) rewritten as `γ (A_H/A_L) (A_H H/(A_L L))^{-1/σ}`. -/
theorem bias_relMP_rewrite {γL γH σ AL AH L H : ℝ} (hσ : 0 < σ) (hAL : 0 < AL) (hAH : 0 < AH)
    (hL : 0 < L) (hH : 0 < H) :
    cesRelativeMPH γL γH σ AL AH L H =
      γH / γL * (AH / AL) * (AH * H / (AL * L)) ^ (-σ⁻¹) := by
  have hr : (σ - 1) / σ = 1 + -σ⁻¹ := by field_simp; ring
  rw [cesRelativeMPH, hr, Real.rpow_add (div_pos hAH hAL), Real.rpow_one,
    show AH * H / (AL * L) = AH / AL * (H / L) by field_simp,
    Real.mul_rpow (div_pos hAH hAL).le (div_pos hH hL).le]
  ring

/-- `x^{-1/σ} → 0` as `σ → 0⁺` when `x > 1`, and `→ ∞` when `0 < x < 1`. -/
theorem bias_rpow_neg_inv_tendsto {x : ℝ} :
    (1 < x → Tendsto (fun σ : ℝ => x ^ (-σ⁻¹)) (𝓝[>] 0) (𝓝 0)) ∧
      (0 < x → x < 1 → Tendsto (fun σ : ℝ => x ^ (-σ⁻¹)) (𝓝[>] 0) atTop) := by
  have hneg : Tendsto (fun σ : ℝ => -σ⁻¹) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  exact ⟨fun hx => (tendsto_rpow_atBot_of_base_gt_one x hx).comp hneg,
    fun hx0 hx1 => (tendsto_rpow_atBot_of_base_lt_one x hx0 hx1).comp hneg⟩

/-- Acemoglu, §15.2, MS p. 570 (corrected): near the Leontief limit, starting from the kink
`A_L L = A_H H` of the limit `min(A_L L, A_H H)`, any increase in `A_H` creates an excess of
`H`-services and the relative marginal product (price) of `H` tends to `0` as `σ → 0`. -/
theorem equation_15_leontief_price_zero {γL γH AL AH AH' L H : ℝ} (hAL : 0 < AL)
    (hAH : 0 < AH) (hL : 0 < L) (hH : 0 < H) (hkink : AL * L = AH * H) (hup : AH < AH') :
    Tendsto (fun σ => cesRelativeMPH γL γH σ AL AH' L H) (𝓝[>] 0) (𝓝 0) := by
  have hAH' : 0 < AH' := hAH.trans hup
  have hx : 1 < AH' * H / (AL * L) := by
    rw [one_lt_div (by positivity), hkink]
    exact mul_lt_mul_of_pos_right hup hH
  have h := ((bias_rpow_neg_inv_tendsto (x := AH' * H / (AL * L))).1 hx).const_mul
    (γH / γL * (AH' / AL))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [bias_relMP_rewrite hσ hAL hAH' hL hH]

/-- Acemoglu, §15.2, MS p. 570: the printed version starts from `γ_L A_L L = γ_H A_H H` and claims
that a small increase in `A_H` sends the price of `H` to `0` as `σ → 0`. False: with
`γ_H = 2/3`, `γ_L = 1/3`, `A_L = L = H = 1`, `A_H = 1/2` the printed equality holds, but every
`A_H' ∈ (1/2, 1)` leaves `H`-services scarce and `MP_H/MP_L → ∞`. -/
theorem equation_15_leontief_printed_false :
    ¬ ∀ γL γH AL AH L H : ℝ, 0 < γL → 0 < γH → γL + γH = 1 → 0 < AL → 0 < AH → 0 < L → 0 < H →
      γL * AL * L = γH * AH * H → ∃ δ > 0, ∀ AH' ∈ Ioo AH (AH + δ),
        Tendsto (fun σ => cesRelativeMPH γL γH σ AL AH' L H) (𝓝[>] 0) (𝓝 0) := by
  intro hp
  obtain ⟨δ, hδ, hall⟩ := hp (1 / 3) (2 / 3) 1 (1 / 2) 1 1 (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  set a := 1 / 2 + min δ (1 / 2) / 2 with ha
  have hm : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hm2 : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hmδ : min δ (1 / 2) ≤ δ := min_le_left _ _
  have ha1 : a < 1 := by linarith
  have ha0 : 0 < a := by linarith
  have h0 := hall a ⟨by linarith, by linarith⟩
  have hinf := ((bias_rpow_neg_inv_tendsto (x := a * 1 / (1 * 1))).2 (by simpa using ha0)
    (by simpa using ha1)).const_mul_atTop (show (0 : ℝ) < 2 / 3 / (1 / 3) * (a / 1) by positivity)
  have hinf' : Tendsto (fun σ => cesRelativeMPH (1 / 3) (2 / 3) σ 1 a 1 1) (𝓝[>] 0) atTop := by
    refine hinf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [bias_relMP_rewrite hσ one_pos ha0 one_pos one_pos]
  exact not_tendsto_nhds_of_tendsto_atTop hinf' 0 h0

end Leontief

end Acemoglu.DirectedTechnicalChange
