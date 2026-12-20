import Mathlib
import AcemogluSolow.CobbDouglasCES
import AKMMGrowth
import UzawaModern.Growth.Uzawa
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The baseline model of directed technical change: static equilibrium (Acemoglu §15.3.1)

Acemoglu, *Introduction to Modern Economic Growth*, §15.3.1, MS pp. 570–577.

* Machine demand (15.13)–(15.14) `equation_15_13` and the monopoly price `p^x = 1`
  `equation_15_monopoly_price` (both from AKMM's Romer `eq_13_33`); profits (15.15)
  `equation_15_15`; derived production (15.16)–(15.17) `equation_15_16`; the factor wage
  `w_L = β/(1-β) p_L^{1/β} N_L` `equation_15_wage`.
* The derived elasticity `σ = 1 + (ε-1)β = ε - (ε-1)(1-β)` `equation_15_sigma_def`, positive
  `directedBaseline_sigma_pos`; `σ ≷ 1 ⇔ ε ≷ 1`: `equation_15_sigma_gt_one_iff`,
  `equation_15_sigma_lt_one_iff`, `equation_15_sigma_eq_one_iff`.
* The final good: the intermediate price ratio is `γ (Y_H/Y_L)^{-1/ε}`
  `equation_15_18_marginal` (from (15.1)); the fixed point (15.18) `equation_15_18`; relative wages
  (15.19) `equation_15_19` and `σ = -(d log ω / d log(H/L))⁻¹` `equation_15_19_sigma`.
* BGP values (15.24) `equation_15_24` (HJB with `V̇ = 0`) and `equation_15_24_integral` (the
  present value (15.8)); the ratio `V_H/V_L = p^{1/β} H/L` `equation_15_VH_VL`, (15.25)
  `equation_15_25` and its monotonicity in `H/L` `equation_15_25_mono`; technology market clearing
  (15.26) iff (15.27): `equation_15_27`; relative profitability below/above one off (15.27):
  `directedBaseline_relProfit_lt_one_iff`, `directedBaseline_relProfit_gt_one_iff`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Machines

/-- Acemoglu, (15.13), MS p. 573: **machine demand**. A sector-`L` producer facing machine price
`p^x > 0` maximises `p_L x^{1-β} L^β/(1-β) - p^x x` over `x ≥ 0` at `x = (p_L/p^x)^{1/β} L`
(AKMM's Romer `eq_13_33` with `A = p_L/(1-β)`). -/
theorem equation_15_13 {pL px β L x : ℝ} (hpL : 0 < pL) (hpx : 0 < px) (hβ : 0 < β)
    (hβ1 : β < 1) (hL : 0 < L) (hx : 0 ≤ x) :
    pL / (1 - β) * L ^ β * x ^ (1 - β) - px * x ≤
      pL / (1 - β) * L ^ β * ((pL / px) ^ (1 / β) * L) ^ (1 - β) -
        px * ((pL / px) ^ (1 / β) * L) := by
  have h1β : 0 < 1 - β := by linarith
  have h := (AKMM.Growth.eq_13_33 (A := pL / (1 - β)) (by positivity) hβ hβ1 hpx hL hx).1
  have e : AKMM.Growth.romerXMon (pL / (1 - β)) β px L = (pL / px) ^ (1 / β) * L := by
    simp only [AKMM.Growth.romerXMon, AKMM.Growth.romerX]
    congr 2
    field_simp
  rwa [e] at h

/-- Acemoglu, MS p. 573: **the monopoly price**. A machine monopolist with marginal cost
`ψ = 1 - β` facing the iso-elastic demand of (15.13) chooses quantity `x` to maximise
`p_L L^β x^{1-β} - ψ x`; the optimum is `x = p_L^{1/β} L` and the price there is `p^x = 1`. -/
theorem equation_15_monopoly_price {pL β L x : ℝ} (hpL : 0 < pL) (hβ : 0 < β) (hβ1 : β < 1)
    (hL : 0 < L) (hx : 0 ≤ x) :
    pL * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        pL * L ^ β * (pL ^ (1 / β) * L) ^ (1 - β) - (1 - β) * (pL ^ (1 / β) * L) ∧
      pL * L ^ β * (pL ^ (1 / β) * L) ^ (-β) = 1 := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.eq_13_33 (A := pL) hpL hβ hβ1 h1β hL hx
  have e : AKMM.Growth.romerXMon pL β (1 - β) L = pL ^ (1 / β) * L := by
    simp only [AKMM.Growth.romerXMon, AKMM.Growth.romerX]
    congr 2
    field_simp
  rw [e, div_self h1β.ne'] at h
  exact h

/-- Acemoglu, (15.15), MS p. 574: with `p^x = 1` and `x = p_L^{1/β} L`, profits per machine are
`(1 - ψ) x = β p_L^{1/β} L`. -/
theorem equation_15_15 {pL β L : ℝ} :
    1 * (pL ^ (1 / β) * L) - (1 - β) * (pL ^ (1 / β) * L) = β * pL ^ (1 / β) * L := by
  ring

/-- Acemoglu, (15.16), MS p. 574: **derived production**. With `x = p_L^{1/β} L` for all
`ν ∈ [0, N_L]`, `Y_L = (1/(1-β)) N_L x^{1-β} L^β = p_L^{(1-β)/β} N_L L/(1-β)`. -/
theorem equation_15_16 {pL β NL L : ℝ} (hpL : 0 < pL) (hL : 0 < L) :
    1 / (1 - β) * (NL * (pL ^ (1 / β) * L) ^ (1 - β)) * L ^ β =
      1 / (1 - β) * pL ^ ((1 - β) / β) * NL * L := by
  rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hpL.le]
  have e : L ^ (1 - β) * L ^ β = L := by
    rw [← Real.rpow_add hL]; simp
  rw [show 1 / β * (1 - β) = (1 - β) / β by ring]
  linear_combination (1 / (1 - β) * NL * pL ^ ((1 - β) / β)) * e

/-- Acemoglu, (15.19), MS p. 575: **the factor price**. At given machines `x = p_L^{1/β} L` per
variety, the marginal value product of `L` in sector `L`,
`∂/∂L [p_L N_L x^{1-β} L^β/(1-β)]`, equals `w_L = β/(1-β) p_L^{1/β} N_L`. -/
theorem equation_15_wage {pL β NL L : ℝ} (hpL : 0 < pL) (hβ : 0 < β) (hL : 0 < L) :
    HasDerivAt (fun L' => pL * (1 / (1 - β) * (NL * (pL ^ (1 / β) * L) ^ (1 - β)) * L' ^ β))
      (β / (1 - β) * pL ^ (1 / β) * NL) L := by
  have h := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hL.ne')).const_mul
    (1 / (1 - β) * (NL * (pL ^ (1 / β) * L) ^ (1 - β)))).const_mul pL
  refine h.congr_deriv ?_
  rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hpL.le]
  have e1 : L ^ (1 - β) * L ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hL]; simp
  have e2 : pL * pL ^ (1 / β * (1 - β)) = pL ^ (1 / β) := by
    rw [show 1 / β * (1 - β) = 1 / β - 1 by field_simp, Real.rpow_sub_one hpL.ne']
    field_simp
  calc pL * (1 / (1 - β) * (NL * (pL ^ (1 / β * (1 - β)) * L ^ (1 - β))) * (β * L ^ (β - 1)))
      = β / (1 - β) * (pL * pL ^ (1 / β * (1 - β))) * NL * (L ^ (1 - β) * L ^ (β - 1)) := by
        ring
    _ = _ := by rw [e1, e2, mul_one]

end Machines

section DerivedElasticity

/-- Acemoglu, MS p. 574: the two expressions for the derived elasticity agree,
`ε - (ε-1)(1-β) = 1 + (ε-1)β`. -/
theorem equation_15_sigma_def (ε β : ℝ) : ε - (ε - 1) * (1 - β) = 1 + (ε - 1) * β := by ring

theorem directedBaseline_sigma_pos {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < 1 + (ε - 1) * β := by nlinarith

/-- Acemoglu, MS p. 576: `σ > 1 ⇔ ε > 1` (for `β > 0`). -/
theorem equation_15_sigma_gt_one_iff {ε β : ℝ} (hβ : 0 < β) : 1 < 1 + (ε - 1) * β ↔ 1 < ε := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Acemoglu, MS p. 576: `σ < 1 ⇔ ε < 1`. -/
theorem equation_15_sigma_lt_one_iff {ε β : ℝ} (hβ : 0 < β) : 1 + (ε - 1) * β < 1 ↔ ε < 1 := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Acemoglu, MS p. 576: `σ = 1 ⇔ ε = 1`. -/
theorem equation_15_sigma_eq_one_iff {ε β : ℝ} (hβ : 0 < β) : 1 + (ε - 1) * β = 1 ↔ ε = 1 := by
  constructor
  · intro h
    have : (ε - 1) * β = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hβ.ne'
  · intro h; rw [h]; ring

end DerivedElasticity

section RelativePrices

/-- Positive reals with equal logarithms are equal. -/
theorem directedBaseline_eq_of_log_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a = Real.log b) : a = b :=
  Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h

/-- Acemoglu, (15.18) first line, MS p. 574: the ratio of the marginal products of the final good
(15.3) in `Y_H` and `Y_L` is `γ (Y_H/Y_L)^{-1/ε}` (this is (15.1) with `σ = ε`, `A_L = A_H = 1`).
-/
theorem equation_15_18_marginal {γL γH ε YL YH : ℝ} (hγL : 0 < γL) (hγH : 0 < γH)
    (hγ : γL + γH = 1) (hε : 0 < ε) (hε1 : ε ≠ 1) (hYL : 0 < YL) (hYH : 0 < YH) :
    relativeMPH (directedCES γL γH ε 1 1) YL YH = γH / γL * (YH / YL) ^ (-ε⁻¹) := by
  rw [equation_15_1 hγL hγH hγ hε hε1 one_pos one_pos hYL hYH, cesRelativeMPH, div_one,
    Real.one_rpow, mul_one]

/-- The ratio of the derived outputs (15.16)–(15.17):
`Y_H/Y_L = (p_H/p_L)^{(1-β)/β} N_H H/(N_L L)`. -/
theorem directedBaseline_output_ratio {pL pH β NL NH L H : ℝ} (hpL : 0 < pL) (hpH : 0 < pH)
    (hβ1 : β < 1) (hNL : 0 < NL) (hL : 0 < L) :
    (1 / (1 - β) * pH ^ ((1 - β) / β) * NH * H) / (1 / (1 - β) * pL ^ ((1 - β) / β) * NL * L) =
      (pH / pL) ^ ((1 - β) / β) * (NH * H / (NL * L)) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [Real.div_rpow hpH.le hpL.le]
  have := Real.rpow_pos_of_pos hpL ((1 - β) / β)
  field_simp

/-- Acemoglu, (15.18), MS p. 574: **the relative price of the intermediates**. With
`σ = 1 + (ε-1)β`, a positive `p = p_H/p_L` satisfies `p = γ (Y_H/Y_L)^{-1/ε}` with the derived
outputs (15.16)–(15.17) iff `p = γ^{εβ/σ} (N_H H/(N_L L))^{-β/σ}`. -/
theorem equation_15_18 {γ ε β σ pL pH NL NH L H : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hβ : 0 < β)
    (hβ1 : β < 1) (hσ : σ = 1 + (ε - 1) * β) (hpL : 0 < pL) (hpH : 0 < pH) (hNL : 0 < NL)
    (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    pH / pL = γ * ((1 / (1 - β) * pH ^ ((1 - β) / β) * NH * H) /
        (1 / (1 - β) * pL ^ ((1 - β) / β) * NL * L)) ^ (-ε⁻¹) ↔
      pH / pL = γ ^ (ε * β / σ) * (NH * H / (NL * L)) ^ (-β / σ) := by
  rw [directedBaseline_output_ratio hpL hpH hβ1 hNL hL]
  have hσ0 : 0 < σ := by rw [hσ]; nlinarith
  set p := pH / pL with hp
  have hp0 : 0 < p := div_pos hpH hpL
  set X := NH * H / (NL * L)
  have hX : 0 < X := by positivity
  have hpX : 0 < p ^ ((1 - β) / β) * X := by positivity
  have hl : ∀ q : ℝ, 0 < q → (p = q ↔ Real.log p = Real.log q) := fun q hq =>
    ⟨fun h => by rw [h], fun h => directedBaseline_eq_of_log_eq hp0 hq h⟩
  rw [hl _ (by positivity), hl _ (by positivity)]
  rw [Real.log_mul hγ.ne' (by positivity), Real.log_rpow hpX, Real.log_mul (by positivity) hX.ne',
    Real.log_rpow hp0, Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ,
    Real.log_rpow hX]
  constructor
  · intro h
    field_simp
    field_simp at h
    rw [hσ]
    linear_combination h
  · intro h
    field_simp at h
    field_simp
    rw [hσ] at h
    linear_combination h

/-- Acemoglu, (15.19), MS p. 575: **relative factor prices**. With `p` as in (15.18),
`ω = w_H/w_L = p^{1/β} N_H/N_L = γ^{ε/σ} (N_H/N_L)^{(σ-1)/σ} (H/L)^{-1/σ}`. -/
theorem equation_15_19 {γ ε β σ NL NH L H : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (γ ^ (ε * β / σ) * (NH * H / (NL * L)) ^ (-β / σ)) ^ (1 / β) * (NH / NL) =
      γ ^ (ε / σ) * (NH / NL) ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) := by
  have hN : 0 < NH / NL := div_pos hNH hNL
  have hh : 0 < H / L := div_pos hH hL
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  rw [show NH * H / (NL * L) = NH / NL * (H / L) by field_simp]
  rw [Real.log_mul (by positivity) hN.ne', Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow (by positivity),
    Real.log_mul hN.ne' hh.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow hN,
    Real.log_rpow hh]
  field_simp
  ring

/-- Acemoglu, MS p. 575: `σ = -(d log ω / d log(H/L))⁻¹` for (15.19), in the sense of Ch. 2's
(2.36). -/
theorem equation_15_19_sigma {γ ε σ NL NH κ : ℝ} (hγ : 0 < γ) (hNL : 0 < NL) (hNH : 0 < NH) :
    Acemoglu.Solow.equation_2_36
      (fun h => γ ^ (ε / σ) * (NH / NL) ^ ((σ - 1) / σ) * h ^ (-σ⁻¹)) κ = σ := by
  have hc : 0 < γ ^ (ε / σ) * (NH / NL) ^ ((σ - 1) / σ) := by
    have := Real.rpow_pos_of_pos hγ (ε / σ)
    have := Real.rpow_pos_of_pos (div_pos hNH hNL) ((σ - 1) / σ)
    positivity
  rw [Acemoglu.Solow.equation_2_36_power hc, inv_neg, neg_neg, inv_inv]

end RelativePrices

section Values

/-- Acemoglu, (15.24), MS p. 575: in a BGP (`V̇ = 0`, constant `r > 0`), the HJB equation (15.9)
`rV - V̇ = π` with `π = β p_L^{1/β} L` gives `V_L = β p_L^{1/β} L / r`. -/
theorem equation_15_24 {r V pL β L : ℝ} (hr : 0 < r) :
    r * V - 0 = β * pL ^ (1 / β) * L ↔ V = β * pL ^ (1 / β) * L / r := by
  rw [sub_zero, eq_div_iff hr.ne', mul_comm]

/-- Acemoglu, (15.8) and (15.24), MS p. 572: with constant `r > 0` and profits `π`, the present
value `∫_t^∞ e^{-r(s-t)} π ds` equals `π/r`. -/
theorem equation_15_24_integral {r π t : ℝ} (hr : 0 < r) :
    ∫ s in Ioi t, Real.exp (-(r * (s - t))) * π = π / r := by
  have hsub : ∀ s : ℝ, -(r * (s - t)) = -(r * s) + r * t := fun s => by ring
  have e1 : (∫ s in Ioi t, Real.exp (-(r * (s - t))) * π) =
      Real.exp (r * t) * π * ∫ s in Ioi t, Real.exp (-(r * s)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext s
    rw [hsub, Real.exp_add]
    ring
  have e2 : (∫ s in Ioi t, Real.exp (-(r * s))) = Real.exp (-(r * t)) / r := by
    have h2 := MeasureTheory.integral_comp_mul_left_Ioi (fun u => Real.exp (-u)) t hr
    rw [h2, integral_exp_neg_Ioi, smul_eq_mul]
    field_simp
  rw [e1, e2]
  have : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp
  linear_combination π * this

/-- Acemoglu, MS p. 576: `V_H/V_L = (p_H/p_L)^{1/β} H/L` from (15.24). -/
theorem equation_15_VH_VL {r pL pH β L H : ℝ} (hr : 0 < r) (hβ : 0 < β) (hpL : 0 < pL)
    (hpH : 0 < pH) (hL : 0 < L) :
    (β * pH ^ (1 / β) * H / r) / (β * pL ^ (1 / β) * L / r) = (pH / pL) ^ (1 / β) * (H / L) := by
  rw [Real.div_rpow hpH.le hpL.le]
  have := Real.rpow_pos_of_pos hpL (1 / β)
  field_simp

/-- Acemoglu, (15.25), MS p. 576: substituting (15.18),
`V_H/V_L = γ^{ε/σ} (N_H/N_L)^{-1/σ} (H/L)^{(σ-1)/σ}`. -/
theorem equation_15_25 {γ ε β σ NL NH L H : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (γ ^ (ε * β / σ) * (NH * H / (NL * L)) ^ (-β / σ)) ^ (1 / β) * (H / L) =
      γ ^ (ε / σ) * (NH / NL) ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ) := by
  have hN : 0 < NH / NL := div_pos hNH hNL
  have hh : 0 < H / L := div_pos hH hL
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  rw [show NH * H / (NL * L) = NH / NL * (H / L) by field_simp]
  rw [Real.log_mul (by positivity) hh.ne', Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow (by positivity),
    Real.log_mul hN.ne' hh.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hγ, Real.log_rpow hN,
    Real.log_rpow hh]
  field_simp
  ring

/-- Acemoglu, MS p. 576: (15.25) is strictly increasing in `H/L` when `σ > 1` and strictly
decreasing when `σ < 1` (the market-size effect against the price effect). -/
theorem equation_15_25_mono {c σ : ℝ} (hc : 0 < c) (hσ0 : 0 < σ) :
    (1 < σ → StrictMonoOn (fun h : ℝ => c * h ^ ((σ - 1) / σ)) (Ioi 0)) ∧
      (σ < 1 → StrictAntiOn (fun h : ℝ => c * h ^ ((σ - 1) / σ)) (Ioi 0)) := by
  constructor
  · intro hσ h1 h1p h2 _ h12
    have : 0 < (σ - 1) / σ := div_pos (by linarith) hσ0
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt h1p) h12 this) hc
  · intro hσ h1 h1p h2 _ h12
    have : (σ - 1) / σ < 0 := div_neg_of_neg_of_pos (by linarith) hσ0
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h1p h12 this) hc

/-- The BGP technology ratio (15.27): `(N_H/N_L)* = η^σ γ^ε (H/L)^{σ-1}`. -/
noncomputable def bgpTechRatio (η γ ε σ L H : ℝ) : ℝ := η ^ σ * γ ^ ε * (H / L) ^ (σ - 1)

theorem bgpTechRatio_pos {η γ ε σ L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hL : 0 < L) (hH : 0 < H) :
    0 < bgpTechRatio η γ ε σ L H := by
  have := Real.rpow_pos_of_pos hη σ
  have := Real.rpow_pos_of_pos hγ ε
  have := Real.rpow_pos_of_pos (div_pos hH hL) (σ - 1)
  simp only [bgpTechRatio]; positivity

/-- The relative profitability `η V_H/V_L` from (15.25) can be written
`(N*/N)^{1/σ}` with `N = N_H/N_L` and `N*` from (15.27). -/
theorem directedBaseline_relProfit_eq {η γ ε σ N L H : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hσ0 : 0 < σ) (hN : 0 < N) (hL : 0 < L) (hH : 0 < H) :
    η * (γ ^ (ε / σ) * N ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) =
      (bgpTechRatio η γ ε σ L H / N) ^ σ⁻¹ := by
  have hh : 0 < H / L := div_pos hH hL
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp only [bgpTechRatio]
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.26)–(15.27), MS pp. 576–577: **technology market clearing**. The BGP condition
`η_L V_L = η_H V_H`, i.e. `η (V_H/V_L) = 1` with (15.25), holds iff
`N_H/N_L = η^σ γ^ε (H/L)^{σ-1}`. -/
theorem equation_15_27 {η γ ε σ NL NH L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    η * (γ ^ (ε / σ) * (NH / NL) ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) = 1 ↔
      NH / NL = bgpTechRatio η γ ε σ L H := by
  have hN : 0 < NH / NL := div_pos hNH hNL
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  rw [directedBaseline_relProfit_eq hη hγ hσ0 hN hL hH]
  constructor
  · intro h
    have h1 : bgpTechRatio η γ ε σ L H / (NH / NL) = 1 := by
      have := congrArg (fun x : ℝ => x ^ σ) h
      simp only [Real.one_rpow] at this
      rwa [← Real.rpow_mul (div_pos hB hN).le, inv_mul_cancel₀ hσ0.ne', Real.rpow_one] at this
    rw [div_eq_one_iff_eq hN.ne'] at h1
    exact h1.symm
  · intro h
    rw [h, div_self hB.ne', Real.one_rpow]

/-- Off the BGP ratio: `η V_H/V_L < 1` iff `N_H/N_L > (N_H/N_L)*` (too many `H`-machines). -/
theorem directedBaseline_relProfit_lt_one_iff {η γ ε σ N L H : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hσ0 : 0 < σ) (hN : 0 < N) (hL : 0 < L) (hH : 0 < H) :
    η * (γ ^ (ε / σ) * N ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) < 1 ↔
      bgpTechRatio η γ ε σ L H < N := by
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  rw [directedBaseline_relProfit_eq hη hγ hσ0 hN hL hH,
    Real.rpow_lt_one_iff_of_pos (div_pos hB hN)]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.mpr (inv_pos.mpr hσ0).le)
    · exact (div_lt_one hN).mp h
  · intro h; exact Or.inr ⟨(div_lt_one hN).mpr h, inv_pos.mpr hσ0⟩

/-- Off the BGP ratio: `η V_H/V_L > 1` iff `N_H/N_L < (N_H/N_L)*` (too few `H`-machines). -/
theorem directedBaseline_relProfit_gt_one_iff {η γ ε σ N L H : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hσ0 : 0 < σ) (hN : 0 < N) (hL : 0 < L) (hH : 0 < H) :
    1 < η * (γ ^ (ε / σ) * N ^ (-σ⁻¹) * (H / L) ^ ((σ - 1) / σ)) ↔
      N < bgpTechRatio η γ ε σ L H := by
  have hB := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  rw [directedBaseline_relProfit_eq hη hγ hσ0 hN hL hH,
    Real.one_lt_rpow_iff_of_pos (div_pos hB hN)]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact (one_lt_div hN).mp h
    · exact absurd h (not_lt.mpr (inv_pos.mpr hσ0).le)
  · intro h; exact Or.inl ⟨(one_lt_div hN).mpr h, inv_pos.mpr hσ0⟩

end Values

end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Balanced growth and factor prices with directed technical change (Acemoglu §§15.3.1–15.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 575–580, Exercises 15.2, 15.4, 15.5
and 15.21.

* The numeraire (15.10) `equation_15_10_iff`; the sector return `η_f π_f` `sectorReturn`; the
  BGP interest rate `bgpInterest` (the bracket of (15.28)–(15.29)) and prices `bgpPrice`:
  they satisfy (15.10) `directedBaseline_bgpPrice_numeraire`; equal returns plus (15.10) force
  `r = r*` `directedBaseline_interest_unique`; off equal returns one sector beats `r*`
  `directedBaseline_max_return_ge`.
* A BGP equilibrium `IsDirectedBGP`; **Proposition 15.1** `proposition_15_1` (unique BGP,
  (15.27) and growth (15.29)), with existence `directedBaseline_bgp_exists`, positive growth and
  `g* < r*` `directedBaseline_growth_bounds`, the transversality condition (15.23)
  `directedBaseline_tvc`, positive consumption `directedBaseline_consumption_pos`; Exercise 15.2
  `exercise_15_2`.
* **Proposition 15.3** (weak bias) `proposition_15_3`; (15.30) `equation_15_30` (Exercise 15.4
  `exercise_15_4`); **Proposition 15.4** `proposition_15_4` and the converse
  `proposition_15_4_iff`; the endogenous-technology demand is flatter, `σ - 2 ≥ -1/σ`:
  `equation_15_30_flatter`.
* Exercise 15.5 (sign of `∂g*/∂γ_H`): `exercise_15_5`. Exercise 15.21: corrected `exercise_15_21_1`
  (`p ∝ (H/L)^{-β}`), `exercise_15_21_1_printed_false`; trade at `p' < p` `exercise_15_21_2`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Numeraire

/-- Acemoglu, (15.10), MS p. 572: for `ε ≠ 1` and positive prices, the ideal price index
`[γ_L^ε p_L^{1-ε} + γ_H^ε p_H^{1-ε}]^{1/(1-ε)}` equals one iff the bracket equals one. -/
theorem equation_15_10_iff {γL γH ε pL pH : ℝ} (hγL : 0 < γL) (hγH : 0 < γH) (hε1 : ε ≠ 1)
    (hpL : 0 < pL) (hpH : 0 < pH) :
    (γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔
      γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1 := by
  have hB : 0 < γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) := by positivity
  have he : 1 / (1 - ε) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr (Ne.symm hε1))
  constructor
  · intro h
    have := congrArg (fun x : ℝ => x ^ (1 - ε)) h
    simp only [Real.one_rpow] at this
    rwa [← Real.rpow_mul hB.le, one_div_mul_cancel (sub_ne_zero.mpr (Ne.symm hε1)),
      Real.rpow_one] at this
  · intro h; rw [h, Real.one_rpow]

/-- The return to research in sector `f`, `η_f π_f = η_f β p_f^{1/β} f` (`f = L, H`). -/
noncomputable def sectorReturn (ηf β p f : ℝ) : ℝ := ηf * (β * p ^ (1 / β) * f)

/-- The bracket `B = γ_H^ε (η_H H)^{σ-1} + γ_L^ε (η_L L)^{σ-1}` of (15.28)–(15.29). -/
noncomputable def bgpBracket (ε σ γL γH ηL ηH L H : ℝ) : ℝ :=
  γH ^ ε * (ηH * H) ^ (σ - 1) + γL ^ ε * (ηL * L) ^ (σ - 1)

/-- Acemoglu, (15.29), MS p. 577: the BGP interest rate `r* = β B^{1/(σ-1)}`. -/
noncomputable def bgpInterest (β ε σ γL γH ηL ηH L H : ℝ) : ℝ :=
  β * bgpBracket ε σ γL γH ηL ηH L H ^ (1 / (σ - 1))

/-- Acemoglu, (15.29), MS p. 577: the BGP growth rate `g* = (r* - ρ)/θ`. -/
noncomputable def bgpGrowth (β ε σ γL γH ηL ηH L H ρ θ : ℝ) : ℝ :=
  (bgpInterest β ε σ γL γH ηL ηH L H - ρ) / θ

/-- The BGP price of sector `f`'s good: the `p_f` with `η_f β p_f^{1/β} f = r*`. -/
noncomputable def bgpPrice (r β ηf f : ℝ) : ℝ := (r / (β * ηf * f)) ^ β

theorem bgpBracket_pos {ε σ γL γH ηL ηH L H : ℝ} (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) : 0 < bgpBracket ε σ γL γH ηL ηH L H := by
  unfold bgpBracket; positivity

theorem bgpInterest_pos {β ε σ γL γH ηL ηH L H : ℝ} (hβ : 0 < β) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) :
    0 < bgpInterest β ε σ γL γH ηL ηH L H := by
  have := bgpBracket_pos (ε := ε) (σ := σ) hγL hγH hηL hηH hL hH
  unfold bgpInterest; positivity

/-- From `η_f β p^{1/β} f = r`, `p^{1-ε} = (r/β)^{1-σ} (η_f f)^{σ-1}` when `σ - 1 = (ε-1)β`. -/
theorem directedBaseline_price_pow {ηf β ε σ p f r : ℝ} (hηf : 0 < ηf) (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hp : 0 < p) (hf : 0 < f) (hr : sectorReturn ηf β p f = r) :
    p ^ (1 - ε) = (r / β) ^ (1 - σ) * (ηf * f) ^ (σ - 1) := by
  rw [← hr]
  unfold sectorReturn
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  rw [hσ]
  field_simp
  ring

/-- At `r = r*` the prices `bgpPrice` earn the return `r*` in both sectors. -/
theorem directedBaseline_bgpPrice_return {r β ηf f : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hηf : 0 < ηf) (hf : 0 < f) : sectorReturn ηf β (bgpPrice r β ηf f) f = r := by
  unfold sectorReturn bgpPrice
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hβ.ne', Real.rpow_one]
  field_simp

/-- Acemoglu, MS p. 577: the BGP prices satisfy the numeraire (15.10). -/
theorem directedBaseline_bgpPrice_numeraire {β ε σ γL γH ηL ηH L H : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) :
    γL ^ ε * bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηL L ^ (1 - ε) +
      γH ^ ε * bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηH H ^ (1 - ε) = 1 := by
  set r := bgpInterest β ε σ γL γH ηL ηH L H
  have hr : 0 < r := bgpInterest_pos hβ hγL hγH hηL hηH hL hH
  have hB := bgpBracket_pos (ε := ε) (σ := σ) hγL hγH hηL hηH hL hH
  have hpL : 0 < bgpPrice r β ηL L := by unfold bgpPrice; positivity
  have hpH : 0 < bgpPrice r β ηH H := by unfold bgpPrice; positivity
  rw [directedBaseline_price_pow hηL hβ hσ hpL hL (directedBaseline_bgpPrice_return hr hβ hηL hL),
    directedBaseline_price_pow hηH hβ hσ hpH hH (directedBaseline_bgpPrice_return hr hβ hηH hH)]
  have hrb : (r / β) ^ (1 - σ) = (bgpBracket ε σ γL γH ηL ηH L H)⁻¹ := by
    simp only [r, bgpInterest]
    rw [mul_div_cancel_left₀ _ hβ.ne', ← Real.rpow_mul hB.le,
      show 1 / (σ - 1) * (1 - σ) = -1 by field_simp [sub_ne_zero.mpr hσ1]; ring,
      Real.rpow_neg_one]
  rw [hrb]
  have e : γL ^ ε * ((bgpBracket ε σ γL γH ηL ηH L H)⁻¹ * (ηL * L) ^ (σ - 1)) +
      γH ^ ε * ((bgpBracket ε σ γL γH ηL ηH L H)⁻¹ * (ηH * H) ^ (σ - 1)) =
      bgpBracket ε σ γL γH ηL ηH L H * (bgpBracket ε σ γL γH ηL ηH L H)⁻¹ := by
    unfold bgpBracket; ring
  rw [e, mul_inv_cancel₀ hB.ne']

/-- Acemoglu, MS p. 577: **uniqueness of the BGP interest rate**. If the prices satisfy (15.10)
and both sectors earn the same return `r`, then `r = r*`. -/
theorem directedBaseline_interest_unique {β ε σ γL γH ηL ηH L H pL pH r : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH)
    (hnum : γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1)
    (hrL : sectorReturn ηL β pL L = r) (hrH : sectorReturn ηH β pH H = r) :
    r = bgpInterest β ε σ γL γH ηL ηH L H := by
  have hr : 0 < r := by rw [← hrL]; unfold sectorReturn; positivity
  have hB := bgpBracket_pos (ε := ε) (σ := σ) hγL hγH hηL hηH hL hH
  rw [directedBaseline_price_pow hηL hβ hσ hpL hL hrL,
    directedBaseline_price_pow hηH hβ hσ hpH hH hrH] at hnum
  have h1 : (r / β) ^ (1 - σ) * bgpBracket ε σ γL γH ηL ηH L H = 1 := by
    unfold bgpBracket; linear_combination hnum
  have hl := congrArg Real.log h1
  rw [Real.log_one, Real.log_mul (by positivity) hB.ne', Real.log_rpow (by positivity)] at hl
  unfold bgpInterest
  refine directedBaseline_eq_of_log_eq hr (by positivity) ?_
  rw [Real.log_mul hβ.ne' (by positivity), Real.log_rpow hB, Real.log_div hr.ne' hβ.ne'] at *
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  field_simp
  linear_combination (-1 : ℝ) * hl

theorem directedBaseline_sectorReturn_strictMono {ηf β f : ℝ} (hηf : 0 < ηf) (hβ : 0 < β)
    (hf : 0 < f) : StrictMonoOn (fun p => sectorReturn ηf β p f) (Ioi 0) := by
  intro a ha b _ hab
  have : a ^ (1 / β) < b ^ (1 / β) := Real.rpow_lt_rpow (le_of_lt ha) hab (by positivity)
  simp only [sectorReturn]
  have := mul_lt_mul_of_pos_left this hβ
  have := mul_lt_mul_of_pos_right this hf
  exact mul_lt_mul_of_pos_left this hηf

/-- Acemoglu, MS p. 577 (and Exercise 15.2): **one sector always earns at least `r*`**. For any
prices satisfying (15.10), `max(η_L π_L, η_H π_H) ≥ r*`. -/
theorem directedBaseline_max_return_ge {β ε σ γL γH ηL ηH L H pL pH : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH)
    (hnum : γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1) :
    bgpInterest β ε σ γL γH ηL ηH L H ≤
      max (sectorReturn ηL β pL L) (sectorReturn ηH β pH H) := by
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  set r := bgpInterest β ε σ γL γH ηL ηH L H
  have hr : 0 < r := bgpInterest_pos hβ hγL hγH hηL hηH hL hH
  by_contra hlt
  push Not at hlt
  have hqL : 0 < bgpPrice r β ηL L := by unfold bgpPrice; positivity
  have hqH : 0 < bgpPrice r β ηH H := by unfold bgpPrice; positivity
  have hltL : pL < bgpPrice r β ηL L := by
    by_contra h; push Not at h
    have := (directedBaseline_sectorReturn_strictMono hηL hβ hL).monotoneOn hqL hpL h
    rw [directedBaseline_bgpPrice_return hr hβ hηL hL] at this
    exact absurd (lt_of_le_of_lt this (lt_of_le_of_lt (le_max_left _ _) hlt)) (lt_irrefl _)
  have hltH : pH < bgpPrice r β ηH H := by
    by_contra h; push Not at h
    have := (directedBaseline_sectorReturn_strictMono hηH hβ hH).monotoneOn hqH hpH h
    rw [directedBaseline_bgpPrice_return hr hβ hηH hH] at this
    exact absurd (lt_of_le_of_lt this (lt_of_le_of_lt (le_max_right _ _) hlt)) (lt_irrefl _)
  have hstar := directedBaseline_bgpPrice_numeraire hβ hσ hσ1 hγL hγH hηL hηH hL hH
  have hgL := Real.rpow_pos_of_pos hγL ε
  have hgH := Real.rpow_pos_of_pos hγH ε
  rcases lt_or_gt_of_ne hε1 with hε | hε
  · have h1 := Real.rpow_lt_rpow hpL.le hltL (by linarith : 0 < 1 - ε)
    have h2 := Real.rpow_lt_rpow hpH.le hltH (by linarith : 0 < 1 - ε)
    nlinarith [mul_lt_mul_of_pos_left h1 hgL, mul_lt_mul_of_pos_left h2 hgH]
  · have h1 := Real.rpow_lt_rpow_of_neg hpL hltL (by linarith : 1 - ε < 0)
    have h2 := Real.rpow_lt_rpow_of_neg hpH hltH (by linarith : 1 - ε < 0)
    nlinarith [mul_lt_mul_of_pos_left h1 hgL, mul_lt_mul_of_pos_left h2 hgH]

end Numeraire

section BGP

/-- Acemoglu, §15.3.1, MS pp. 575–577: a **BGP equilibrium** with `N_f(t) = n_f e^{gt}`,
`Z_f = Ṅ_f/η_f = g n_f e^{gt}/η_f`, constant prices `p_L, p_H` and interest rate `r`:
(15.10); (15.18) at the constant ratio `n_H/n_L`; values (15.24) `V_f = β p_f^{1/β} f/r`; free
entry (15.20)–(15.21) with equality where `Z_f > 0`; `g ≥ 0`; the Euler equation (15.22). -/
def IsDirectedBGP (β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH : ℝ) : Prop :=
  0 < pL ∧ 0 < pH ∧ 0 < nL ∧ 0 < nH ∧ 0 < r ∧ 0 ≤ g ∧
    γL ^ ε * pL ^ (1 - ε) + γH ^ ε * pH ^ (1 - ε) = 1 ∧
    pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ) ∧
    sectorReturn ηL β pL L / r ≤ 1 ∧ sectorReturn ηH β pH H / r ≤ 1 ∧
    (0 < g * nL / ηL → sectorReturn ηL β pL L / r = 1) ∧
    (0 < g * nH / ηH → sectorReturn ηH β pH H / r = 1) ∧
    g = (r - ρ) / θ

/-- In a BGP with equal returns the technology ratio is (15.27). -/
theorem directedBaseline_ratio_of_equal_returns {β ε σ γL γH ηL ηH L H pL pH nL nH r : ℝ}
    (hβ : 0 < β) (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL) (hnH : 0 < nH)
    (h1518 : pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ))
    (hrL : sectorReturn ηL β pL L = r) (hrH : sectorReturn ηH β pH H = r) (hr : 0 < r) :
    nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  rw [← equation_15_27 (div_pos hηH hηL) (div_pos hγH hγL) hσ0 hnL hnH hL hH,
    ← equation_15_25 (β := β) (div_pos hγH hγL) hβ hσ0 hnL hnH hL hH, ← h1518,
    ← equation_15_VH_VL hr hβ hpL hpH hL]
  unfold sectorReturn at hrL hrH
  have key : ηH * pH ^ (1 / β) * H = ηL * pL ^ (1 / β) * L := by
    have : β * (ηH * pH ^ (1 / β) * H) = β * (ηL * pL ^ (1 / β) * L) := by
      linear_combination hrH - hrL
    exact mul_left_cancel₀ hβ.ne' this
  have := Real.rpow_pos_of_pos hpL (1 / β)
  field_simp
  linear_combination key

/-- Acemoglu, Proposition 15.1 and Exercise 15.2, MS p. 577: **uniqueness**. Under the first
inequality of (15.28), `r* > ρ`, every BGP has both free-entry conditions binding, `r = r*`,
growth `g = g*` of (15.29) and technology ratio (15.27). -/
theorem directedBaseline_bgp_unique {β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH : ℝ}
    (hβ : 0 < β) (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hσ0 : 0 < σ) (hγL : 0 < γL)
    (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (hbgp : IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH) :
    sectorReturn ηL β pL L / r = 1 ∧ sectorReturn ηH β pH H / r = 1 ∧
      r = bgpInterest β ε σ γL γH ηL ηH L H ∧ g = bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  obtain ⟨hpL, hpH, hnL, hnH, hr, hg, hnum, h1518, hfeL, hfeH, hcsL, hcsH, heul⟩ := hbgp
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  have hg0 : 0 < g := by
    rcases hg.lt_or_eq with h | h
    · exact h
    · exfalso
      have hrρ : r = ρ := by
        rw [← h, eq_div_iff hθ.ne', zero_mul] at heul; linarith
      have hmax := directedBaseline_max_return_ge hβ hσ hε1 hγL hγH hηL hηH hL hH hpL hpH hnum
      have hL' := (div_le_one hr).mp hfeL
      have hH' := (div_le_one hr).mp hfeH
      have := max_le hL' hH'
      linarith
  have eL := hcsL (by positivity)
  have eH := hcsH (by positivity)
  have hrL : sectorReturn ηL β pL L = r := by rwa [div_eq_one_iff_eq hr.ne'] at eL
  have hrH : sectorReturn ηH β pH H = r := by rwa [div_eq_one_iff_eq hr.ne'] at eH
  have hrs := directedBaseline_interest_unique hβ hσ hσ1 hγL hγH hηL hηH hL hH hpL hpH hnum hrL
    hrH
  refine ⟨eL, eH, hrs, ?_, directedBaseline_ratio_of_equal_returns hβ hσ0 hγL hγH hηL hηH hL hH
    hpL hpH hnL hnH h1518 hrL hrH hr⟩
  rw [heul, hrs, bgpGrowth]

/-- Acemoglu, Proposition 15.1, MS p. 577: **existence**. If `r* > ρ`, then from any `n_L > 0`
the prices `bgpPrice`, interest rate `r*`, growth `g*` and `n_H = (N_H/N_L)* n_L` form a BGP. -/
theorem directedBaseline_bgp_exists {β ε σ γL γH ηL ηH ρ θ L H nL : ℝ} (hβ : 0 < β)
    (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ) (hnL : 0 < nL)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H) :
    IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H (bgpInterest β ε σ γL γH ηL ηH L H)
      (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηL L)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηH H) nL
      (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL) := by
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  set r := bgpInterest β ε σ γL γH ηL ηH L H
  have hr : 0 < r := bgpInterest_pos hβ hγL hγH hηL hηH hL hH
  have hN := bgpTechRatio_pos (ε := ε) (σ := σ) (div_pos hηH hηL) (div_pos hγH hγL) hL hH
  have hqL : 0 < bgpPrice r β ηL L := by unfold bgpPrice; positivity
  have hqH : 0 < bgpPrice r β ηH H := by unfold bgpPrice; positivity
  have hrL := directedBaseline_bgpPrice_return hr hβ hηL hL
  have hrH := directedBaseline_bgpPrice_return hr hβ hηH hH
  refine ⟨hqL, hqH, hnL, by positivity, hr, ?_,
    directedBaseline_bgpPrice_numeraire hβ hσ hσ1 hγL hγH hηL hηH hL hH, ?_, ?_, ?_,
    fun _ => ?_, fun _ => ?_, rfl⟩
  · unfold bgpGrowth; exact div_nonneg (by linarith) hθ.le
  · refine directedBaseline_eq_of_log_eq (div_pos hqH hqL) (by positivity) ?_
    simp only [bgpPrice, bgpTechRatio]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    field_simp
    ring
  · rw [hrL, div_self hr.ne']
  · rw [hrH, div_self hr.ne']
  · rw [hrL, div_self hr.ne']
  · rw [hrH, div_self hr.ne']

/-- Acemoglu, Proposition 15.1, MS p. 577: under (15.28) the BGP growth rate is positive and
below the interest rate, `0 < g* < r*`. -/
theorem directedBaseline_growth_bounds {β ε σ γL γH ηL ηH ρ θ L H : ℝ} (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (h1528' : (1 - θ) * bgpInterest β ε σ γL γH ηL ηH L H < ρ) :
    0 < bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < bgpInterest β ε σ γL γH ηL ηH L H := by
  unfold bgpGrowth
  refine ⟨div_pos (by linarith) hθ, ?_⟩
  rw [div_lt_iff₀ hθ]
  linarith

/-- Acemoglu, (15.23), MS p. 575: **the transversality condition** on a BGP with `g < r`:
`e^{-rt}(N_L(t) V_L + N_H(t) V_H) → 0` for `N_f(t) = n_f e^{gt}`. -/
theorem directedBaseline_tvc {r g nL nH VL VH : ℝ} (hgr : g < r) :
    Tendsto (fun t => Real.exp (-(r * t)) * (nL * Real.exp (g * t) * VL +
      nH * Real.exp (g * t) * VH)) atTop (𝓝 0) := by
  have h : Tendsto (fun t => Real.exp (-((r - g) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hgr))
  have h2 := h.const_mul (nL * VL + nH * VH)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  have : Real.exp (-(r * t)) * Real.exp (g * t) = Real.exp (-((r - g) * t)) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (-(nL * VL + nH * VH)) * this

/-- Acemoglu, (15.4), MS p. 571: **consumption on the BGP**. With both returns equal to `r`,
output `Y = p_L Y_L + p_H Y_H` from (15.16)–(15.17), machine spending
`X = (1-β)(n_L p_L^{1/β} L + n_H p_H^{1/β} H)` and research `Z = g(n_L/η_L + n_H/η_H)`,
`C = Y - X - Z = (n_L/η_L + n_H/η_H)(r(2-β)/(1-β) - g)`, positive when `g < r`. -/
theorem directedBaseline_consumption_pos {β ηL ηH L H pL pH nL nH r g : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hηL : 0 < ηL) (hηH : 0 < ηH) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL)
    (hnH : 0 < nH) (hrL : sectorReturn ηL β pL L = r) (hrH : sectorReturn ηH β pH H = r)
    (hr : 0 < r) (hgr : g < r) :
    pL * (1 / (1 - β) * pL ^ ((1 - β) / β) * nL * L) +
          pH * (1 / (1 - β) * pH ^ ((1 - β) / β) * nH * H) -
        (1 - β) * (nL * pL ^ (1 / β) * L + nH * pH ^ (1 / β) * H) -
        g * (nL / ηL + nH / ηH) =
      (nL / ηL + nH / ηH) * (r * (2 - β) / (1 - β) - g) ∧
    0 < (nL / ηL + nH / ηH) * (r * (2 - β) / (1 - β) - g) := by
  have h1β : 0 < 1 - β := by linarith
  have hp : ∀ p : ℝ, 0 < p → p * p ^ ((1 - β) / β) = p ^ (1 / β) := fun p hp => by
    rw [show (1 - β) / β = 1 / β - 1 by field_simp, Real.rpow_sub_one hp.ne']
    field_simp
  refine ⟨?_, ?_⟩
  · have eL : pL * (1 / (1 - β) * pL ^ ((1 - β) / β) * nL * L) =
        1 / (1 - β) * (pL * pL ^ ((1 - β) / β)) * nL * L := by ring
    have eH : pH * (1 / (1 - β) * pH ^ ((1 - β) / β) * nH * H) =
        1 / (1 - β) * (pH * pH ^ ((1 - β) / β)) * nH * H := by ring
    rw [eL, eH, hp pL hpL, hp pH hpH]
    unfold sectorReturn at hrL hrH
    field_simp
    linear_combination nL * ηH * (2 - β) * hrL + nH * ηL * (2 - β) * hrH
  · have : 0 < r * (2 - β) / (1 - β) - g := by
      rw [sub_pos, lt_div_iff₀ h1β]; nlinarith
    positivity

/-- Acemoglu, **Proposition 15.1**, MS p. 577. Under (15.28) (`r* > ρ` and `(1-θ) r* < ρ`) there
is a BGP from every `n_L > 0` (with `n_H/n_L` given by (15.27)), every BGP has `r = r*`,
`g = g*` of (15.29) and the ratio (15.27), and `0 < g* < r*` (so the TVC holds:
`directedBaseline_tvc`). -/
theorem proposition_15_1 {β ε σ γL γH ηL ηH ρ θ L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (h1528' : (1 - θ) * bgpInterest β ε σ γL γH ηL ηH L H < ρ) :
    (∀ nL, 0 < nL → IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H (bgpInterest β ε σ γL γH ηL ηH L H)
      (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηL L)
      (bgpPrice (bgpInterest β ε σ γL γH ηL ηH L H) β ηH H) nL
      (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL)) ∧
    (∀ r g pL pH nL nH, IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH →
      r = bgpInterest β ε σ γL γH ηL ηH L H ∧ g = bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) ∧
    0 < bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < bgpInterest β ε σ γL γH ηL ηH L H := by
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  refine ⟨fun nL hnL => directedBaseline_bgp_exists hβ hσ hε1 hσ0 hγL hγH hηL hηH hL hH hθ hnL
    h1528, fun r g pL pH nL nH h => ?_, directedBaseline_growth_bounds hθ h1528 h1528'⟩
  obtain ⟨-, -, h1, h2, h3⟩ :=
    directedBaseline_bgp_unique hβ hσ hε1 hσ0 hγL hγH hηL hηH hL hH hθ h1528 h
  exact ⟨h1, h2, h3⟩

/-- Acemoglu, Exercise 15.2, MS p. 604: in any BGP (15.27) holds and both free-entry conditions
bind under (15.28); the growth rate is (15.29); and on the BGP the transversality condition
(15.23) holds. -/
theorem exercise_15_2 {β ε σ γL γH ηL ηH ρ θ L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) (hσ : σ = 1 + (ε - 1) * β) (hε1 : ε ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH)
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ)
    (h1528 : ρ < bgpInterest β ε σ γL γH ηL ηH L H)
    (h1528' : (1 - θ) * bgpInterest β ε σ γL γH ηL ηH L H < ρ) :
    (∀ r g pL pH nL nH, IsDirectedBGP β ε σ γL γH ηL ηH ρ θ L H r g pL pH nL nH →
      sectorReturn ηL β pL L / r = 1 ∧ sectorReturn ηH β pH H / r = 1 ∧
      g = bgpGrowth β ε σ γL γH ηL ηH L H ρ θ ∧
      nH / nL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) ∧
    ∀ nL nH VL VH : ℝ, Tendsto (fun t => Real.exp (-(bgpInterest β ε σ γL γH ηL ηH L H * t)) *
      (nL * Real.exp (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ * t) * VL +
        nH * Real.exp (bgpGrowth β ε σ γL γH ηL ηH L H ρ θ * t) * VH)) atTop (𝓝 0) := by
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  refine ⟨fun r g pL pH nL nH h => ?_, fun nL nH VL VH =>
    directedBaseline_tvc (directedBaseline_growth_bounds hθ h1528 h1528').2⟩
  obtain ⟨h1, h2, -, h4, h5⟩ :=
    directedBaseline_bgp_unique hβ hσ hε1 hσ0 hγL hγH hηL hηH hL hH hθ h1528 h
  exact ⟨h1, h2, h4, h5⟩

end BGP

section FactorPrices

/-- Acemoglu, (15.30), MS p. 579: **the BGP relative wage**. Substituting (15.27) into (15.19),
`ω* = γ^{ε/σ} ((N_H/N_L)*)^{(σ-1)/σ} (H/L)^{-1/σ} = η^{σ-1} γ^ε (H/L)^{σ-2}`. -/
theorem equation_15_30 {η γ ε σ L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ) (hL : 0 < L)
    (hH : 0 < H) :
    γ ^ (ε / σ) * bgpTechRatio η γ ε σ L H ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) =
      η ^ (σ - 1) * γ ^ ε * (H / L) ^ (σ - 2) := by
  have hN := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ hL hH
  have hh : 0 < H / L := div_pos hH hL
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp only [bgpTechRatio] at hN ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, Exercise 15.4, MS p. 604: derive (15.30). -/
theorem exercise_15_4 {η γ ε σ L H : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ) (hL : 0 < L)
    (hH : 0 < H) :
    γ ^ (ε / σ) * bgpTechRatio η γ ε σ L H ^ ((σ - 1) / σ) * (H / L) ^ (-σ⁻¹) =
      η ^ (σ - 1) * γ ^ ε * (H / L) ^ (σ - 2) :=
  equation_15_30 hη hγ hσ0 hL hH

/-- The BGP technology ratio as a function of `h = H/L`, `h ↦ η^σ γ^ε h^{σ-1}`. -/
theorem directedBaseline_techRatio_hasDerivAt {η γ ε σ h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun h' => bgpTechRatio η γ ε σ 1 h')
      (η ^ σ * γ ^ ε * ((σ - 1) * h ^ (σ - 1 - 1))) h := by
  have := (Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl hh.ne')).const_mul (η ^ σ * γ ^ ε)
  simpa [bgpTechRatio] using this

/-- Acemoglu, **Proposition 15.3**, MS p. 578: **weak equilibrium bias always holds**. With the
relative wage `ω(N, h) = γ^{ε/σ} N^{(σ-1)/σ} h^{-1/σ}` of (15.19) and the induced technology
`N*(h)` of (15.27), `∂ω/∂N · dN*/dh ≥ 0` at every `h = H/L > 0`, whatever `σ`. -/
theorem proposition_15_3 {η γ ε σ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ) (hh : 0 < h) :
    HasWeakEquilibriumBias (fun x h => γ ^ (ε / σ) * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
      (fun h' => bgpTechRatio η γ ε σ 1 h') h := by
  have hN := bgpTechRatio_pos (ε := ε) (σ := σ) hη hγ one_pos hh
  rw [equation_15_weak_bias_ces (by positivity) hh hN (directedBaseline_techRatio_hasDerivAt hh)]
  set c := (η ^ σ * γ ^ ε) ^ ((σ - 1) / σ)
  have hc : 0 < c := by positivity
  have hev : (fun h' => bgpTechRatio η γ ε σ 1 h' ^ ((σ - 1) / σ)) =ᶠ[𝓝 h]
      fun h' => c * h' ^ ((σ - 1) * ((σ - 1) / σ)) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have hx0 : 0 < x := hx
    simp only [bgpTechRatio, div_one, c]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul c).deriv]
  have h1 : 0 ≤ (σ - 1) * ((σ - 1) / σ) := by
    rw [← mul_div_assoc]; exact div_nonneg (mul_self_nonneg _) hσ0.le
  have h2 := Real.rpow_pos_of_pos hh ((σ - 1) * ((σ - 1) / σ) - 1)
  exact mul_nonneg hc.le (mul_nonneg h1 h2.le)

/-- Acemoglu, MS p. 578: when `σ = 1` the BGP technology ratio does not depend on `H/L`. -/
theorem proposition_15_3_sigma_one {η γ ε L H : ℝ} :
    bgpTechRatio η γ ε 1 L H = η * γ ^ ε := by
  simp [bgpTechRatio]

/-- Acemoglu, **Proposition 15.4**, MS p. 579: **strong bias for `σ > 2`**. If `σ > 2` the BGP
relative wage (15.30) is strictly increasing in `H/L`, and there is strong equilibrium bias at
every `h > 0`. -/
theorem proposition_15_4 {η γ ε σ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ2 : 2 < σ) :
    StrictMonoOn (fun h => η ^ (σ - 1) * γ ^ ε * h ^ (σ - 2)) (Ioi 0) ∧
      ∀ h, 0 < h → HasStrongEquilibriumBias
        (fun x h => γ ^ (ε / σ) * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
        (fun h' => bgpTechRatio η γ ε σ 1 h') h := by
  have hc : 0 < η ^ (σ - 1) * γ ^ ε := by positivity
  refine ⟨fun a ha b _ hab => mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)) hc, fun h hh => ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hev : (fun h' => γ ^ (ε / σ) * bgpTechRatio η γ ε σ 1 h' ^ ((σ - 1) / σ) *
      h' ^ (-σ⁻¹)) =ᶠ[𝓝 h] fun h' => η ^ (σ - 1) * γ ^ ε * h' ^ (σ - 2) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have := equation_15_30 (ε := ε) hη hγ hσ0 one_pos hx
    simpa using this
  simp only [HasStrongEquilibriumBias]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul _).deriv]
  have := Real.rpow_pos_of_pos hh (σ - 2 - 1)
  have : 0 < σ - 2 := by linarith
  positivity

/-- Acemoglu, Proposition 15.4, MS p. 579: the converse — strong equilibrium bias holds iff
`σ > 2`. -/
theorem proposition_15_4_iff {η γ ε σ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ0 : 0 < σ)
    (hh : 0 < h) :
    HasStrongEquilibriumBias (fun x h => γ ^ (ε / σ) * x ^ ((σ - 1) / σ) * h ^ (-σ⁻¹))
      (fun h' => bgpTechRatio η γ ε σ 1 h') h ↔ 2 < σ := by
  have hev : (fun h' => γ ^ (ε / σ) * bgpTechRatio η γ ε σ 1 h' ^ ((σ - 1) / σ) *
      h' ^ (-σ⁻¹)) =ᶠ[𝓝 h] fun h' => η ^ (σ - 1) * γ ^ ε * h' ^ (σ - 2) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have := equation_15_30 (ε := ε) hη hγ hσ0 one_pos hx
    simpa using this
  simp only [HasStrongEquilibriumBias]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul _).deriv]
  have hc : 0 < η ^ (σ - 1) * γ ^ ε * h ^ (σ - 2 - 1) := by positivity
  have e : η ^ (σ - 1) * γ ^ ε * ((σ - 2) * h ^ (σ - 2 - 1)) =
      (σ - 2) * (η ^ (σ - 1) * γ ^ ε * h ^ (σ - 2 - 1)) := by ring
  rw [e, mul_pos_iff_of_pos_right hc, sub_pos]

/-- Acemoglu, MS p. 580: **the endogenous-technology relative demand is flatter**: the
log-slope `σ - 2` of (15.30) is never below the log-slope `-1/σ` of (15.19), with equality only
at `σ = 1`; when `σ ≤ 2` (both downward-sloping) `|σ - 2| ≤ 1/σ`. -/
theorem equation_15_30_flatter {σ : ℝ} (hσ0 : 0 < σ) :
    -σ⁻¹ ≤ σ - 2 ∧ (-σ⁻¹ = σ - 2 ↔ σ = 1) ∧ (σ ≤ 2 → |σ - 2| ≤ σ⁻¹) := by
  have key : σ - 2 + σ⁻¹ = (σ - 1) ^ 2 / σ := by field_simp; ring
  have hnn : 0 ≤ (σ - 1) ^ 2 / σ := div_nonneg (sq_nonneg _) hσ0.le
  refine ⟨by linarith, ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩, fun h2 => ?_⟩
  · have : (σ - 1) ^ 2 / σ = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · nlinarith [sq_nonneg (σ - 1)]
    · exact absurd h hσ0.ne'
  · rw [abs_of_nonpos (by linarith)]; linarith

end FactorPrices

section Exercises

/-- Acemoglu, Exercise 15.21(1), MS p. 607 (corrected): in the BGP (equal returns
`η_L π_L = η_H π_H`) the relative price is `p = p_H/p_L = (η H/L)^{-β}`, i.e. proportional to
`(H/L)^{-β}`. -/
theorem exercise_15_21_1 {β ηL ηH L H pL pH : ℝ} (hβ : 0 < β) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH)
    (heq : sectorReturn ηL β pL L = sectorReturn ηH β pH H) :
    pH / pL = (ηH / ηL * (H / L)) ^ (-β) := by
  unfold sectorReturn at heq
  have hl := congrArg Real.log heq
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at hl
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp at hl
  linear_combination (-1 : ℝ) * hl

/-- Acemoglu, Exercise 15.21(1), MS p. 607: the printed `p ∝ (H/L)^β` is false: the BGP price
`(η h)^{-β}` is not `c h^β` for any constant `c` (compare `h = 1` and `h = 2`). -/
theorem exercise_15_21_1_printed_false {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ¬ ∃ c : ℝ, ∀ h : ℝ, 0 < h → (η * h) ^ (-β) = c * h ^ β := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 one_pos
  have h2 := hc 2 two_pos
  rw [mul_one, Real.one_rpow, mul_one] at h1
  rw [← h1, Real.mul_rpow hη.le two_pos.le] at h2
  have hηb : 0 < η ^ (-β) := by positivity
  have h3 : (2 : ℝ) ^ (-β) = 2 ^ β := by
    have := mul_left_cancel₀ hηb.ne' h2
    exact this
  have h4 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h5 : (1 : ℝ) < 2 ^ β := Real.one_lt_rpow (by norm_num) hβ
  linarith

/-- Acemoglu, Exercise 15.21(2), MS p. 607: if trade imposes a relative price `p' < p*` below the
autarky BGP price `p* = (η h)^{-β}`, then `η (V_H/V_L) = η p'^{1/β} h < 1`: at a common interest
rate, research directed at `H` earns less than research directed at `L` (the price effect), so
`Z_H = 0` whenever `L`-research is (weakly) profitable. -/
theorem exercise_15_21_2 {η β h p' : ℝ} (hη : 0 < η) (hβ : 0 < β) (hh : 0 < h) (hp' : 0 < p')
    (hlt : p' < (η * h) ^ (-β)) : η * p' ^ (1 / β) * h < 1 := by
  have h1 : p' ^ (1 / β) < ((η * h) ^ (-β)) ^ (1 / β) :=
    Real.rpow_lt_rpow hp'.le hlt (by positivity)
  rw [← Real.rpow_mul (by positivity), show -β * (1 / β) = -1 by field_simp,
    Real.rpow_neg_one] at h1
  have hηh : 0 < η * h := by positivity
  calc η * p' ^ (1 / β) * h = (η * h) * p' ^ (1 / β) := by ring
    _ < (η * h) * (η * h)⁻¹ := mul_lt_mul_of_pos_left h1 hηh
    _ = 1 := mul_inv_cancel₀ hηh.ne'

/-- Sign of `(q^y - 1)/(yβ)` (for `y ≠ 0`, `β > 0`): positive iff `q > 1`, negative iff
`q < 1`. -/
theorem directedBaseline_sign_lemma {q y β : ℝ} (hq : 0 < q) (hy : y ≠ 0) (hβ : 0 < β) :
    (0 < (q ^ y - 1) / (y * β) ↔ 1 < q) ∧ ((q ^ y - 1) / (y * β) < 0 ↔ q < 1) := by
  have hgt : 1 < q → 0 < (q ^ y - 1) / (y * β) := fun h1 => by
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact div_pos_of_neg_of_neg (by linarith [Real.rpow_lt_one_of_one_lt_of_neg h1 hy])
        (mul_neg_of_neg_of_pos hy hβ)
    · exact div_pos (by linarith [Real.one_lt_rpow h1 hy]) (mul_pos hy hβ)
  have hlt : q < 1 → (q ^ y - 1) / (y * β) < 0 := fun h1 => by
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact div_neg_of_pos_of_neg (by linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hq h1 hy])
        (mul_neg_of_neg_of_pos hy hβ)
    · exact div_neg_of_neg_of_pos (by linarith [Real.rpow_lt_one hq.le h1 hy]) (mul_pos hy hβ)
  have heq : q = 1 → (q ^ y - 1) / (y * β) = 0 := fun h1 => by
    rw [h1, Real.one_rpow, sub_self, zero_div]
  refine ⟨⟨fun h => ?_, hgt⟩, ⟨fun h => ?_, hlt⟩⟩
  · rcases lt_trichotomy q 1 with h1 | h1 | h1
    · linarith [hlt h1]
    · linarith [heq h1]
    · exact h1
  · rcases lt_trichotomy q 1 with h1 | h1 | h1
    · exact h1
    · linarith [heq h1]
    · linarith [hgt h1]

/-- Acemoglu, Exercise 15.5, MS p. 605: **the effect of `γ` on growth (15.29)**. With
`γ_L = 1 - γ_H`, `∂g*/∂γ_H > 0` iff `γ (η H/L)^β > 1` and `< 0` iff `γ (η H/L)^β < 1`
(`γ = γ_H/γ_L`, `η = η_H/η_L`), whatever the sign of `σ - 1`: the effect is ambiguous. (The
requested intuition is not formalised.) -/
theorem exercise_15_5 {β ε σ ηL ηH L H ρ θ γH : ℝ} (hβ : 0 < β) (hσ : σ = 1 + (ε - 1) * β)
    (hε : 0 < ε) (hε1 : ε ≠ 1) (hγ0 : 0 < γH) (hγ1 : γH < 1) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ) :
    (0 < deriv (fun γ => bgpGrowth β ε σ (1 - γ) γ ηL ηH L H ρ θ) γH ↔
        1 < γH / (1 - γH) * (ηH * H / (ηL * L)) ^ β) ∧
      (deriv (fun γ => bgpGrowth β ε σ (1 - γ) γ ηL ηH L H ρ θ) γH < 0 ↔
        γH / (1 - γH) * (ηH * H / (ηL * L)) ^ β < 1) := by
  have hγL : 0 < 1 - γH := by linarith
  have hε1' : ε - 1 ≠ 0 := sub_ne_zero.mpr hε1
  set a := (ηH * H) ^ (σ - 1)
  set b := (ηL * L) ^ (σ - 1)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set B := γH ^ ε * a + (1 - γH) ^ ε * b
  have hB : 0 < B := by positivity
  have hB' : HasDerivAt (fun γ => γ ^ ε * a + (1 - γ) ^ ε * b)
      (ε * γH ^ (ε - 1) * a - ε * (1 - γH) ^ (ε - 1) * b) γH := by
    have h1 := (Real.hasDerivAt_rpow_const (p := ε) (Or.inl hγ0.ne')).mul_const a
    have h2 := (((hasDerivAt_id γH).const_sub 1).rpow_const (p := ε)
      (Or.inl hγL.ne')).mul_const b
    refine (h1.add h2).congr_deriv ?_
    simp only [id]
    ring
  have hfull := (((hB'.rpow_const (p := 1 / (σ - 1)) (Or.inl hB.ne')).const_mul β).sub_const
    ρ).div_const θ
  have e : (fun γ => bgpGrowth β ε σ (1 - γ) γ ηL ηH L H ρ θ) =
      fun γ => (β * (γ ^ ε * a + (1 - γ) ^ ε * b) ^ (1 / (σ - 1)) - ρ) / θ := by
    funext γ
    simp only [bgpGrowth, bgpInterest, bgpBracket, a, b]
  rw [e, hfull.deriv]
  set q := γH / (1 - γH) * (ηH * H / (ηL * L)) ^ β
  have hq : 0 < q := by positivity
  have hfac : γH ^ (ε - 1) * a = (1 - γH) ^ (ε - 1) * b * q ^ (ε - 1) := by
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    simp only [a, b, q]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    rw [hσ]
    ring
  have hK : 0 < β * ε * (1 - γH) ^ (ε - 1) * b * B ^ (1 / (σ - 1) - 1) / θ := by positivity
  have hD : β * ((ε * γH ^ (ε - 1) * a - ε * (1 - γH) ^ (ε - 1) * b) * (1 / (σ - 1)) *
        B ^ (1 / (σ - 1) - 1)) / θ =
      (β * ε * (1 - γH) ^ (ε - 1) * b * B ^ (1 / (σ - 1) - 1) / θ) *
        ((q ^ (ε - 1) - 1) / ((ε - 1) * β)) := by
    have hσ1 : σ - 1 = (ε - 1) * β := by rw [hσ]; ring
    rw [show ε * γH ^ (ε - 1) * a = ε * (γH ^ (ε - 1) * a) by ring, hfac, hσ1]
    field_simp
  rw [hD]
  obtain ⟨s1, s2⟩ := directedBaseline_sign_lemma hq hε1' hβ
  rw [mul_pos_iff_of_pos_left hK, s1]
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro h
    exact s2.mp (by
      by_contra hc; push Not at hc
      exact absurd h (not_lt.mpr (mul_nonneg hK.le hc)))
  · intro h
    exact mul_neg_of_pos_of_neg hK (s2.mpr h)

end Exercises


end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Transitional dynamics of the baseline model (Acemoglu Proposition 15.2, Exercise 15.3)

Acemoglu, *Introduction to Modern Economic Growth*, MS p. 577 and Exercise 15.3 (p. 604).

* Relative profitability off the BGP ratio: `η_H π_H > η_L π_L` iff `N_H/N_L < (N_H/N_L)*`
  `directedTransition_return_order`, and the converse ordering `directedTransition_return_order'`.
* The hint of Exercise 15.3: if both free-entry conditions bind near `t`, then by (15.9) both
  returns equal `r(t)` and `N_H/N_L = (N_H/N_L)*` at `t`: `exercise_15_3_hint`.
* A path `IsDirectedPath` ((15.7), (15.9), (15.15), (15.18), (15.20)–(15.21)); research in one
  sector makes the technology ratio move monotonically: `directedTransition_ratio_mono`.
* The core estimate: when the interest rate equals one sector's return and the other sector's
  return exceeds it by a factor `1 + c`, the idle sector's value is at least `(1 + c)/η`:
  `directedTransition_core`.
* **Proposition 15.2, second case (printed with the wrong inequality)**: from
  `N_H(0)/N_L(0) < (N_H/N_L)*` a path with `Z_H = 0`, `Z_L > 0` throughout is impossible:
  `proposition_15_2_printed_case_impossible` (the printed second case repeats the first case's
  hypothesis; the intended hypothesis is `N_H(0)/N_L(0) > (N_H/N_L)*`); its hypotheses are
  satisfiable: `directedTransition_path_instance`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Returns

/-- With prices satisfying (15.18), `η_H π_H = η_L π_L · (N*/N)^{1/σ}` where `N = n_H/n_L`. -/
theorem directedTransition_return_ratio {β ε σ γL γH ηL ηH L H pL pH nL nH : ℝ} (hβ : 0 < β)
    (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L)
    (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL) (hnH : 0 < nH)
    (h1518 : pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ)) :
    sectorReturn ηH β pH H = sectorReturn ηL β pL L *
      (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H / (nH / nL)) ^ σ⁻¹ := by
  rw [← directedBaseline_relProfit_eq (div_pos hηH hηL) (div_pos hγH hγL) hσ0 (div_pos hnH hnL)
    hL hH, ← equation_15_25 (β := β) (div_pos hγH hγL) hβ hσ0 hnL hnH hL hH, ← h1518,
    Real.div_rpow hpH.le hpL.le]
  unfold sectorReturn
  have := Real.rpow_pos_of_pos hpL (1 / β)
  field_simp

/-- Acemoglu, MS p. 577: with prices (15.18), research directed at `H` is more profitable,
`η_H π_H > η_L π_L`, iff `N_H/N_L < (N_H/N_L)*`. -/
theorem directedTransition_return_order {β ε σ γL γH ηL ηH L H pL pH nL nH : ℝ} (hβ : 0 < β)
    (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L)
    (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL) (hnH : 0 < nH)
    (h1518 : pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ)) :
    sectorReturn ηL β pL L < sectorReturn ηH β pH H ↔
      nH / nL < bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  rw [directedTransition_return_ratio hβ hσ0 hγL hγH hηL hηH hL hH hpL hpH hnL hnH h1518,
    ← directedBaseline_relProfit_gt_one_iff (div_pos hηH hηL) (div_pos hγH hγL) hσ0
      (div_pos hnH hnL) hL hH,
    directedBaseline_relProfit_eq (div_pos hηH hηL) (div_pos hγH hγL) hσ0 (div_pos hnH hnL) hL hH]
  have hs : 0 < sectorReturn ηL β pL L := by unfold sectorReturn; positivity
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Acemoglu, MS p. 577: with prices (15.18), research directed at `L` is more profitable iff
`N_H/N_L > (N_H/N_L)*`. -/
theorem directedTransition_return_order' {β ε σ γL γH ηL ηH L H pL pH nL nH : ℝ} (hβ : 0 < β)
    (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L)
    (hH : 0 < H) (hpL : 0 < pL) (hpH : 0 < pH) (hnL : 0 < nL) (hnH : 0 < nH)
    (h1518 : pH / pL = (γH / γL) ^ (ε * β / σ) * (nH * H / (nL * L)) ^ (-β / σ)) :
    sectorReturn ηH β pH H < sectorReturn ηL β pL L ↔
      bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H < nH / nL := by
  rw [directedTransition_return_ratio hβ hσ0 hγL hγH hηL hηH hL hH hpL hpH hnL hnH h1518,
    ← directedBaseline_relProfit_lt_one_iff (div_pos hηH hηL) (div_pos hγH hγL) hσ0
      (div_pos hnH hnL) hL hH,
    directedBaseline_relProfit_eq (div_pos hηH hηL) (div_pos hγH hγL) hσ0 (div_pos hnH hnL) hL hH]
  have hs : 0 < sectorReturn ηL β pL L := by unfold sectorReturn; positivity
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- If `η V(s) = 1` for all `s` near `t` and `V` solves the HJB equation (15.9)
`rV - V̇ = π`, then `η π(t) = r(t)`. -/
theorem directedTransition_rate_of_binding {η t : ℝ} {r V π : ℝ → ℝ} (hη : 0 < η)
    (hV : HasDerivAt V (r t * V t - π t) t) (hbind : ∀ᶠ s in 𝓝 t, η * V s = 1) :
    η * π t = r t := by
  have hconst : V =ᶠ[𝓝 t] fun _ => η⁻¹ := by
    filter_upwards [hbind] with s hs
    field_simp; linarith
  have h0 : HasDerivAt V 0 t := (hasDerivAt_const t η⁻¹).congr_of_eventuallyEq hconst
  have h1 := hV.unique h0
  have hVt : V t = η⁻¹ := hconst.self_of_nhds
  rw [hVt] at h1
  field_simp at h1
  linarith

/-- Acemoglu, Exercise 15.3 (hint), MS p. 604: if both free-entry conditions (15.20)–(15.21)
hold with equality near `t`, then by (15.9) both returns equal `r(t)`, and with prices (15.18)
the technology ratio is the BGP ratio (15.27). So off (15.27) they cannot both bind. -/
theorem exercise_15_3_hint {β ε σ γL γH ηL ηH L H t : ℝ} {r VL VH pL pH NL NH : ℝ → ℝ}
    (hβ : 0 < β) (hσ0 : 0 < σ) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hpL : 0 < pL t) (hpH : 0 < pH t) (hNL : 0 < NL t)
    (hNH : 0 < NH t)
    (h1518 : pH t / pL t = (γH / γL) ^ (ε * β / σ) * (NH t * H / (NL t * L)) ^ (-β / σ))
    (hVL : HasDerivAt VL (r t * VL t - β * pL t ^ (1 / β) * L) t)
    (hVH : HasDerivAt VH (r t * VH t - β * pH t ^ (1 / β) * H) t)
    (hbL : ∀ᶠ s in 𝓝 t, ηL * VL s = 1) (hbH : ∀ᶠ s in 𝓝 t, ηH * VH s = 1) :
    NH t / NL t = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  have hrL := directedTransition_rate_of_binding (π := fun s => β * pL s ^ (1 / β) * L) hηL hVL hbL
  have hrH := directedTransition_rate_of_binding (π := fun s => β * pH s ^ (1 / β) * H) hηH hVH hbH
  have hr : 0 < r t := by rw [← hrL]; positivity
  exact directedBaseline_ratio_of_equal_returns hβ hσ0 hγL hγH hηL hηH hL hH hpL hpH hNL hNH
    h1518 hrL hrH hr

end Returns

section Paths

/-- Acemoglu, §15.3.1, MS pp. 572–575: a **candidate equilibrium path** on `[0, ∞)`:
`Ṅ_f = η_f Z_f` (15.7) with `Z_f ≥ 0`; prices (15.18) at `N_H(t)/N_L(t)`; values `V_f ≥ 0`
solving the HJB equation (15.9) with profits (15.15); free entry (15.20)–(15.21). -/
def IsDirectedPath (β ε σ γL γH ηL ηH L H : ℝ) (r NL NH ZL ZH pL pH VL VH : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    0 < NL t ∧ 0 < NH t ∧ 0 < pL t ∧ 0 < pH t ∧ 0 ≤ ZL t ∧ 0 ≤ ZH t ∧ 0 ≤ VL t ∧ 0 ≤ VH t ∧
    HasDerivAt NL (ηL * ZL t) t ∧ HasDerivAt NH (ηH * ZH t) t ∧
    pH t / pL t = (γH / γL) ^ (ε * β / σ) * (NH t * H / (NL t * L)) ^ (-β / σ) ∧
    HasDerivAt VL (r t * VL t - β * pL t ^ (1 / β) * L) t ∧
    HasDerivAt VH (r t * VH t - β * pH t ^ (1 / β) * H) t ∧
    ηL * VL t ≤ 1 ∧ ηH * VH t ≤ 1 ∧ (0 < ZL t → ηL * VL t = 1) ∧ (0 < ZH t → ηH * VH t = 1)

/-- A function with nonnegative derivative on `[0, ∞)` is monotone there. -/
theorem directedTransition_monotoneOn {f f' : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) : MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hf t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [(hf t (le_of_lt ht)).deriv]
    exact hf' t (le_of_lt ht)

/-- Acemoglu, Proposition 15.2, MS p. 577: if only `L`-research takes place on `[0, ∞)`
(`Z_H = 0`), then `N_H` is constant and `N_L` nondecreasing, so `N_H/N_L` is nonincreasing. -/
theorem directedTransition_ratio_mono {β ε σ γL γH ηL ηH L H : ℝ}
    {r NL NH ZL ZH pL pH VL VH : ℝ → ℝ}
    (hp : IsDirectedPath β ε σ γL γH ηL ηH L H r NL NH ZL ZH pL pH VL VH) (hηL : 0 < ηL)
    (hZH : ∀ t, 0 ≤ t → ZH t = 0) :
    ∀ t, 0 ≤ t → NH t / NL t ≤ NH 0 / NL 0 := by
  have hLm := directedTransition_monotoneOn (fun t ht => (hp t ht).2.2.2.2.2.2.2.2.1)
    (fun t ht => mul_nonneg hηL.le (hp t ht).2.2.2.2.1)
  have hHm := directedTransition_monotoneOn (f' := fun t => ηH * ZH t)
    (fun t ht => (hp t ht).2.2.2.2.2.2.2.2.2.1) (fun t ht => by simp [hZH t ht])
  have hHa := directedTransition_monotoneOn (f := fun t => -NH t) (f' := fun t => -(ηH * ZH t))
    (fun t ht => (hp t ht).2.2.2.2.2.2.2.2.2.1.neg) (fun t ht => by simp [hZH t ht])
  intro t ht
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := (Set.mem_Ici.mpr le_rfl)
  have hNHt : NH t = NH 0 := le_antisymm (by have := hHa h0 ht ht; simp at this; linarith)
    (hHm h0 ht ht)
  have hNL : NL 0 ≤ NL t := hLm h0 ht ht
  have h1 := (hp 0 le_rfl).1
  have h2 := (hp 0 le_rfl).2.1
  rw [hNHt]
  exact div_le_div_of_nonneg_left h2.le h1 hNL

/-- **The core estimate.** On `[t₀, ∞)` let `R' = r`, let `V` solve the HJB equation
`rV - V̇ = π`, let `η π ≥ (1 + c) r`, `V ≥ 0`, and `e^{-R(t)} → 0`. Then
`η V(t₀) ≥ 1 + c`: the idle sector's value exceeds the cost of entry. -/
theorem directedTransition_core {t0 c η : ℝ} {R r V π : ℝ → ℝ}
    (hR : ∀ t, t0 ≤ t → HasDerivAt R (r t) t)
    (hV : ∀ t, t0 ≤ t → HasDerivAt V (r t * V t - π t) t)
    (hgap : ∀ t, t0 ≤ t → (1 + c) * r t ≤ η * π t) (hV0 : ∀ t, t0 ≤ t → 0 ≤ V t) (hη : 0 < η)
    (hexp : Tendsto (fun t => Real.exp (-R t)) atTop (𝓝 0)) : 1 + c ≤ η * V t0 := by
  set F : ℝ → ℝ := fun t => Real.exp (-R t) * (η * V t) - (1 + c) * Real.exp (-R t)
  have hF : ∀ t, t0 ≤ t → HasDerivAt F
      (Real.exp (-R t) * ((1 + c) * r t - η * π t)) t := by
    intro t ht
    have he := (hR t ht).neg.exp
    have h1 := he.mul ((hV t ht).const_mul η)
    have h2 := he.const_mul (1 + c)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn F (Ici t0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t0)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hF t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hF t (le_of_lt ht)).deriv]
      have := hgap t (le_of_lt ht)
      have := Real.exp_pos (-R t)
      nlinarith
  have hlow : ∀ t, t0 ≤ t → -((1 + c) * Real.exp (-R t)) ≤ F t0 := by
    intro t ht
    have h1 := hanti ((Set.mem_Ici.mpr le_rfl)) ht ht
    have h2 : 0 ≤ Real.exp (-R t) * (η * V t) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hη.le (hV0 t ht))
    simp only [F] at h1 ⊢
    linarith
  have hlim : Tendsto (fun t => -((1 + c) * Real.exp (-R t))) atTop (𝓝 0) := by
    have := (hexp.const_mul (1 + c)).neg
    simpa using this
  have h0 : 0 ≤ F t0 := le_of_tendsto hlim (eventually_atTop.mpr ⟨t0, hlow⟩)
  simp only [F] at h0
  have hpos := Real.exp_pos (-R t0)
  have : 0 ≤ Real.exp (-R t0) * (η * V t0 - (1 + c)) := by linarith
  have := (mul_nonneg_iff_of_pos_left hpos).mp this
  linarith

/-- Acemoglu, **Proposition 15.2**, MS p. 577: **the printed second case cannot occur**. The book
states, under the same hypothesis `N_H(0)/N_L(0) < (N_H/N_L)*` as the first case, that
`Z_H = 0` and `Z_L > 0` until the ratio reaches `(N_H/N_L)*`. On such a path the ratio only falls
(`directedTransition_ratio_mono`), so `Z_H = 0`, `Z_L > 0` forever; then `r = η_L π_L` by (15.9),
`η_H π_H ≥ (1 + c) η_L π_L` with `1 + c = ((N_H/N_L)*/(N_H(0)/N_L(0)))^{1/σ}`, and the core
estimate gives `η_H V_H > 1`, violating free entry (15.21). The transversality condition (15.23)
enters through `R' = r` and `e^{-R}(N_L V_L + N_H V_H) → 0`. The intended hypothesis of the
second case is `N_H(0)/N_L(0) > (N_H/N_L)*`. -/
theorem proposition_15_2_printed_case_impossible {β ε σ γL γH ηL ηH L H : ℝ}
    {r R NL NH ZL ZH pL pH VL VH : ℝ → ℝ} (hβ : 0 < β) (hσ0 : 0 < σ) (hγL : 0 < γL)
    (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H)
    (hp : IsDirectedPath β ε σ γL γH ηL ηH L H r NL NH ZL ZH pL pH VL VH)
    (hR : ∀ t, 0 ≤ t → HasDerivAt R (r t) t)
    (htvc : Tendsto (fun t => Real.exp (-R t) * (NL t * VL t + NH t * VH t)) atTop (𝓝 0))
    (h0 : NH 0 / NL 0 < bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) :
    ¬ ∀ t, 0 ≤ t → ZH t = 0 ∧ 0 < ZL t := by
  intro hpath
  have hZH : ∀ t, 0 ≤ t → ZH t = 0 := fun t ht => (hpath t ht).1
  have hratio := directedTransition_ratio_mono hp hηL hZH
  have hbindL : ∀ t, 0 ≤ t → ηL * VL t = 1 := fun t ht =>
    (hp t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hpath t ht).2
  -- the interest rate equals the `L` return for `t > 0`
  have hrL : ∀ t, 1 ≤ t → ηL * (β * pL t ^ (1 / β) * L) = r t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    refine directedTransition_rate_of_binding (π := fun s => β * pL s ^ (1 / β) * L) hηL
      (hp t ht0).2.2.2.2.2.2.2.2.2.2.2.1 ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < t by linarith)] with s hs
    exact hbindL s (le_of_lt hs)
  -- the return gap
  set Nstar := bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H
  have hN0 : 0 < NH 0 / NL 0 := div_pos (hp 0 le_rfl).2.1 (hp 0 le_rfl).1
  set c := (Nstar / (NH 0 / NL 0)) ^ σ⁻¹ - 1
  have hc : 0 < c := by
    have : 1 < Nstar / (NH 0 / NL 0) := (one_lt_div hN0).mpr h0
    have := Real.one_lt_rpow this (inv_pos.mpr hσ0)
    simp only [c]; linarith
  have hgap : ∀ t, 1 ≤ t → (1 + c) * r t ≤ ηH * (β * pH t ^ (1 / β) * H) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    obtain ⟨hNL, hNH, hpL, hpH, -, -, -, -, -, -, h1518, -⟩ := hp t ht0
    have hret := directedTransition_return_ratio hβ hσ0 hγL hγH hηL hηH hL hH hpL hpH hNL hNH
      h1518
    unfold sectorReturn at hret
    rw [hret, hrL t ht]
    have hNt : 0 < NH t / NL t := div_pos hNH hNL
    have hNs : 0 < Nstar := bgpTechRatio_pos (div_pos hηH hηL) (div_pos hγH hγL) hL hH
    have hle : Nstar / (NH 0 / NL 0) ≤ Nstar / (NH t / NL t) :=
      div_le_div_of_nonneg_left hNs.le hNt (hratio t ht0)
    have hmono := Real.rpow_le_rpow (div_pos hNs hN0).le hle (inv_pos.mpr hσ0).le
    have hr : 0 < r t := by rw [← hrL t ht]; have := hpL; positivity
    simp only [c]
    nlinarith
  -- `e^{-R} → 0` from the transversality condition
  have hexp : Tendsto (fun t => Real.exp (-R t)) atTop (𝓝 0) := by
    have hNLm := directedTransition_monotoneOn (fun t ht => (hp t ht).2.2.2.2.2.2.2.2.1)
      (fun t ht => mul_nonneg hηL.le (hp t ht).2.2.2.2.1)
    have hNL0 := (hp 0 le_rfl).1
    have hk : 0 < NL 0 / ηL := div_pos hNL0 hηL
    have hsq : Tendsto (fun t => Real.exp (-R t) * (NL 0 / ηL)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htvc ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact mul_nonneg (Real.exp_pos _).le hk.le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        obtain ⟨hNLt, hNHt, -, -, -, -, hVLt, hVHt, -⟩ := hp t ht
        have hVL : VL t = 1 / ηL := by
          have := hbindL t ht; field_simp; linarith
        have hNLle : NL 0 ≤ NL t := hNLm (Set.mem_Ici.mpr le_rfl) ht ht
        have : NL 0 / ηL ≤ NL t * VL t + NH t * VH t := by
          rw [hVL]
          have := mul_nonneg hNHt.le hVHt
          have : NL 0 / ηL ≤ NL t * (1 / ηL) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hNLle hηL.le
          linarith
        exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    have := hsq.div_const (NL 0 / ηL)
    simp only [zero_div] at this
    refine this.congr fun t => ?_
    field_simp
  have hcore := directedTransition_core (t0 := 1) (η := ηH) (R := R) (r := r)
    (π := fun s => β * pH s ^ (1 / β) * H) (fun t ht => hR t (by linarith))
    (fun t ht => (hp t (by linarith)).2.2.2.2.2.2.2.2.2.2.2.2.1) hgap
    (fun t ht => (hp t (by linarith)).2.2.2.2.2.2.2.1) hηH hexp
  have hfe := (hp 1 zero_le_one).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  linarith

/-- Non-vacuity of the hypotheses of `proposition_15_2_printed_case_impossible`: a stationary
path with no research, `N_H/N_L = (N_H/N_L)*/2`, prices (15.18), a constant interest rate above
both returns and constant values `V_f = π_f/r` satisfies `IsDirectedPath`, `R' = r`, the
transversality condition and `N_H(0)/N_L(0) < (N_H/N_L)*`. -/
theorem directedTransition_path_instance {β ε σ γL γH ηL ηH L H : ℝ} (hβ : 0 < β)
    (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H) :
    ∃ r R NL NH ZL ZH pL pH VL VH : ℝ → ℝ,
      IsDirectedPath β ε σ γL γH ηL ηH L H r NL NH ZL ZH pL pH VL VH ∧
      (∀ t, 0 ≤ t → HasDerivAt R (r t) t) ∧
      Tendsto (fun t => Real.exp (-R t) * (NL t * VL t + NH t * VH t)) atTop (𝓝 0) ∧
      NH 0 / NL 0 < bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H := by
  set Ns := bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H
  have hNs : 0 < Ns := bgpTechRatio_pos (div_pos hηH hηL) (div_pos hγH hγL) hL hH
  set n := Ns / 2
  have hn : 0 < n := by positivity
  set q := (γH / γL) ^ (ε * β / σ) * (n * H / (1 * L)) ^ (-β / σ)
  have hq : 0 < q := by positivity
  set πL := β * (1 : ℝ) ^ (1 / β) * L
  set πH := β * q ^ (1 / β) * H
  have hπL : 0 < πL := by positivity
  have hπH : 0 < πH := by positivity
  set r0 := ηL * πL + ηH * πH + 1
  have hr0 : 0 < r0 := by positivity
  refine ⟨fun _ => r0, fun t => r0 * t, fun _ => 1, fun _ => n, fun _ => 0, fun _ => 0,
    fun _ => 1, fun _ => q, fun _ => πL / r0, fun _ => πH / r0, fun t _ => ?_, fun t _ => ?_,
    ?_, ?_⟩
  · refine ⟨one_pos, hn, one_pos, hq, le_rfl, le_rfl, by positivity, by positivity,
      by simpa using hasDerivAt_const t (1 : ℝ), by simpa using hasDerivAt_const t n,
      by rw [div_one], ?_, ?_, ?_, ?_, fun h => absurd h (lt_irrefl 0),
      fun h => absurd h (lt_irrefl 0)⟩
    · have := hasDerivAt_const t (πL / r0)
      convert this using 1
      simp only [πL]; field_simp; ring
    · have := hasDerivAt_const t (πH / r0)
      convert this using 1
      simp only [πH]; field_simp; ring
    · rw [mul_div_assoc', div_le_one hr0]; simp only [r0]; nlinarith
    · rw [mul_div_assoc', div_le_one hr0]; simp only [r0]; nlinarith
  · simpa using (hasDerivAt_id t).const_mul r0
  · have h : Tendsto (fun t => Real.exp (-(r0 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr0)
    simpa using h.mul_const (1 * (πL / r0) + n * (πH / r0))
  · simp only [div_one, n]
    linarith

end Paths

end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Pareto optimal allocations with directed technical change (Acemoglu §15.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, §15.3.4, MS pp. 584–585, Exercises 15.6 and
15.7.

* CES duality: for prices with `g_1^s c_1^{1-s} + g_2^s c_2^{1-s} = 1`, a CES aggregate is at
  most the value `c_1 y_1 + c_2 y_2`, with equality when `c_f y_f` is proportional to
  `g_f^s c_f^{1-s}`: `directedWelfare_ces_duality`, `directedWelfare_ces_duality_eq`.
* (15.31) corrected: the planner's maximal net output is
  `Y^S = β (1-β)^{-1/β} [γ_L^{ε/σ} (N_L L)^{(σ-1)/σ} + γ_H^{ε/σ} (N_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`,
  attained at the no-markup machines `x^S = (1-β)^{-1/β} p^{1/β} f`: `equation_15_31`
  (Exercise 15.6 `exercise_15_6`). The printed weights `γ_f^ε` are wrong:
  `equation_15_31_printed_false`.
* `Y^S(N_L, N_H) ≤ A^S (N_L/η_L + N_H/η_H)` with `A^S = (1-β)^{-1/β} r*`, with equality at the
  ratio (15.27): `directedWelfare_AK_bound`, `directedWelfare_AK_bound_eq`.
* **Proposition 15.5** `proposition_15_5`: the stationary planner path has the equilibrium ratio
  (15.27), grows at `g^S = ((1-β)^{-1/β} r* - ρ)/θ > g*`, and is catching-up optimal among all
  feasible paths (via AKMM's `ak_optimal`); Exercise 15.7 `exercise_15_7`. The printed `g^S`
  with `(1-γ)^ε`, `γ^ε` (for `γ = γ_H/γ_L`) is wrong: `proposition_15_5_printed_false`.
-/

namespace Acemoglu.DirectedTechnicalChange

open Filter Topology Set

section Duality

/-- The term identity behind CES duality: with `w = g^s c^{1-s}`, `S > 0` and `r = (s-1)/s`,
`g y^r = S^r w^{1-r} (c y/S)^r`. -/
theorem directedWelfare_ces_term {g s c y S : ℝ} (hg : 0 < g) (hs : 0 < s) (hc : 0 < c)
    (hy : 0 < y) (hS : 0 < S) :
    g * y ^ ((s - 1) / s) =
      S ^ ((s - 1) / s) * ((g ^ s * c ^ (1 - s)) ^ (1 - (s - 1) / s) *
        (c * y / S) ^ ((s - 1) / s)) := by
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- **CES duality** (Hölder): if `g_1^s c_1^{1-s} + g_2^s c_2^{1-s} = 1` (`s > 0`, `s ≠ 1`), then
`[g_1 y_1^{(s-1)/s} + g_2 y_2^{(s-1)/s}]^{s/(s-1)} ≤ c_1 y_1 + c_2 y_2`. -/
theorem directedWelfare_ces_duality {g1 g2 s c1 c2 y1 y2 : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hs : 0 < s) (hs1 : s ≠ 1) (hc1 : 0 < c1) (hc2 : 0 < c2) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hnum : g1 ^ s * c1 ^ (1 - s) + g2 ^ s * c2 ^ (1 - s) = 1) :
    (g1 * y1 ^ ((s - 1) / s) + g2 * y2 ^ ((s - 1) / s)) ^ (s / (s - 1)) ≤ c1 * y1 + c2 * y2 := by
  set r := (s - 1) / s with hr
  set S := c1 * y1 + c2 * y2
  have hS : 0 < S := by positivity
  set w1 := g1 ^ s * c1 ^ (1 - s)
  set w2 := g2 ^ s * c2 ^ (1 - s)
  have hw1 : 0 < w1 := by positivity
  have hw2 : 0 < w2 := by positivity
  set q1 := c1 * y1 / S
  set q2 := c2 * y2 / S
  have hq1 : 0 < q1 := by positivity
  have hq2 : 0 < q2 := by positivity
  have hq : q1 + q2 = 1 := by simp only [q1, q2, S]; field_simp
  set T := w1 ^ (1 - r) * q1 ^ r + w2 ^ (1 - r) * q2 ^ r
  have hsum : g1 * y1 ^ r + g2 * y2 ^ r = S ^ r * T := by
    rw [directedWelfare_ces_term hg1 hs hc1 hy1 hS, directedWelfare_ces_term hg2 hs hc2 hy2 hS]
    ring
  have hexp : s / (s - 1) = r⁻¹ := by rw [hr, inv_div]
  have hS1 : (S ^ r) ^ r⁻¹ = S := by
    rw [← Real.rpow_mul hS.le, mul_inv_cancel₀, Real.rpow_one]
    rw [hr]; exact div_ne_zero (sub_ne_zero.mpr hs1) hs.ne'
  rw [hsum, hexp]
  have hT : 0 < T := by positivity
  rcases lt_or_gt_of_ne hs1 with hs' | hs'
  · -- `0 < s < 1`: `r < 0`
    have hr0 : r < 0 := div_neg_of_neg_of_pos (by linarith) hs
    have hα : s * (1 - r) = 1 := by rw [hr]; field_simp; ring
    have hT1 : 1 ≤ T := by
      have hA : ∀ w q : ℝ, 0 < w → 0 < q →
          w ≤ s * (w ^ (1 - r) * q ^ r) + (1 - s) * q := by
        intro w q hw hq
        have hAM := Real.geom_mean_le_arith_mean2_weighted (w₁ := s) (w₂ := 1 - s)
          (p₁ := w ^ (1 - r) * q ^ r) (p₂ := q) hs.le (by linarith) (by positivity) hq.le
          (by ring)
        have e : (w ^ (1 - r) * q ^ r) ^ s * q ^ (1 - s) = w := by
          refine directedBaseline_eq_of_log_eq (by positivity) hw ?_
          simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
          have : r * s + (1 - s) = 0 := by rw [hr]; field_simp; ring
          linear_combination (Real.log w) * hα + (Real.log q) * this
        rw [e] at hAM
        exact hAM
      have h1 := hA w1 q1 hw1 hq1
      have h2 := hA w2 q2 hw2 hq2
      have hw : w1 + w2 = 1 := hnum
      nlinarith
    have hle : S ^ r ≤ S ^ r * T := le_mul_of_one_le_right (by positivity) hT1
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (inv_nonpos.mpr hr0.le)
    rwa [hS1] at this
  · -- `s > 1`: `0 < r < 1`
    have hr0 : 0 < r := div_pos (by linarith) hs
    have hr1 : r < 1 := by rw [hr, div_lt_one hs]; linarith
    have hT1 : T ≤ 1 := by
      have hA : ∀ w q : ℝ, 0 < w → 0 < q → w ^ (1 - r) * q ^ r ≤ (1 - r) * w + r * q :=
        fun w q hw hq => Real.geom_mean_le_arith_mean2_weighted (by linarith) hr0.le hw.le hq.le
          (by ring)
      have h1 := hA w1 q1 hw1 hq1
      have h2 := hA w2 q2 hw2 hq2
      have hw : w1 + w2 = 1 := hnum
      simp only [T]
      nlinarith
    have hle : S ^ r * T ≤ S ^ r := mul_le_of_le_one_right (by positivity) hT1
    have := Real.rpow_le_rpow (by positivity) hle (inv_nonneg.mpr hr0.le)
    rwa [hS1] at this

/-- **CES duality, equality case**: if moreover `c_f y_f = k (g_f^s c_f^{1-s})` for a common
`k`, the CES aggregate equals `c_1 y_1 + c_2 y_2`. -/
theorem directedWelfare_ces_duality_eq {g1 g2 s c1 c2 y1 y2 k : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hs : 0 < s) (hs1 : s ≠ 1) (hc1 : 0 < c1) (hc2 : 0 < c2) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hnum : g1 ^ s * c1 ^ (1 - s) + g2 ^ s * c2 ^ (1 - s) = 1)
    (hk1 : c1 * y1 = k * (g1 ^ s * c1 ^ (1 - s))) (hk2 : c2 * y2 = k * (g2 ^ s * c2 ^ (1 - s))) :
    (g1 * y1 ^ ((s - 1) / s) + g2 * y2 ^ ((s - 1) / s)) ^ (s / (s - 1)) = c1 * y1 + c2 * y2 := by
  set r := (s - 1) / s with hr
  set S := c1 * y1 + c2 * y2
  have hS : 0 < S := by positivity
  have hSk : S = k := by simp only [S]; rw [hk1, hk2]; linear_combination k * hnum
  have hk : 0 < k := hSk ▸ hS
  have hsum : g1 * y1 ^ r + g2 * y2 ^ r = S ^ r := by
    rw [directedWelfare_ces_term hg1 hs hc1 hy1 hS, directedWelfare_ces_term hg2 hs hc2 hy2 hS,
      hk1, hk2, hSk]
    have hw1 : 0 < g1 ^ s * c1 ^ (1 - s) := by positivity
    have hw2 : 0 < g2 ^ s * c2 ^ (1 - s) := by positivity
    rw [mul_div_cancel_left₀ _ hk.ne', mul_div_cancel_left₀ _ hk.ne',
      ← Real.rpow_add hw1, ← Real.rpow_add hw2, sub_add_cancel, Real.rpow_one, Real.rpow_one,
      ← mul_add, hnum, mul_one]
  rw [hsum, show s / (s - 1) = r⁻¹ by rw [hr, inv_div], ← Real.rpow_mul hS.le, mul_inv_cancel₀,
    Real.rpow_one]
  rw [hr]; exact div_ne_zero (sub_ne_zero.mpr hs1) hs.ne'

end Duality

section NetOutput

/-- Acemoglu, (15.5)–(15.6), MS p. 571: sector output with `x` units of each of the `N` machine
varieties and factor `f`: `Y_f = N x^{1-β} f^β/(1-β)`. -/
noncomputable def sectorOutput (β N f x : ℝ) : ℝ := 1 / (1 - β) * N * x ^ (1 - β) * f ^ β

/-- Acemoglu, §15.3.4, MS p. 584: the planner's net output `Y - X` with machines `x_L`, `x_H` per
variety, `Y` the CES (15.3) and `X = (1-β)(N_L x_L + N_H x_H)`. -/
noncomputable def plannerNetOutput (β ε γL γH NL NH L H xL xH : ℝ) : ℝ :=
  directedCES γL γH ε 1 1 (sectorOutput β NL L xL) (sectorOutput β NH H xH) -
    (1 - β) * (NL * xL + NH * xH)

/-- Acemoglu, (15.31) corrected, MS p. 584:
`Y^S = β (1-β)^{-1/β} [γ_L^{ε/σ} (N_L L)^{(σ-1)/σ} + γ_H^{ε/σ} (N_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`. -/
noncomputable def plannerYS (β ε σ γL γH NL NH L H : ℝ) : ℝ :=
  β * (1 - β) ^ (-(1 / β)) * (γL ^ (ε / σ) * (NL * L) ^ ((σ - 1) / σ) +
    γH ^ (ε / σ) * (NH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- The one-sector planner problem: `c Y_f(x) - (1-β) N x ≤ N β (c/(1-β))^{1/β} f`, with
equality at `x* = (c/(1-β))^{1/β} f`, where also `c Y_f(x*) = N f (c/(1-β))^{1/β}`. -/
theorem directedWelfare_sector_bound {β c N f x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hN : 0 < N) (hf : 0 < f) (hx : 0 ≤ x) :
    c * sectorOutput β N f x - (1 - β) * (N * x) ≤ N * (β * (c / (1 - β)) ^ (1 / β) * f) ∧
      c * sectorOutput β N f ((c / (1 - β)) ^ (1 / β) * f) =
        N * f * (c / (1 - β)) ^ (1 / β) := by
  have h1β : 0 < 1 - β := by linarith
  set u := (c / (1 - β)) ^ (1 / β)
  have hu : 0 < u := by positivity
  have huβ : u ^ β = c / (1 - β) := by
    simp only [u]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hval : c / (1 - β) * f ^ β * (u * f) ^ (1 - β) = u * f := by
    rw [Real.mul_rpow hu.le hf.le, ← huβ]
    have e1 : u ^ β * u ^ (1 - β) = u := by rw [← Real.rpow_add hu]; simp
    have e2 : f ^ β * f ^ (1 - β) = f := by rw [← Real.rpow_add hf]; simp
    calc u ^ β * f ^ β * (u ^ (1 - β) * f ^ (1 - β))
        = (u ^ β * u ^ (1 - β)) * (f ^ β * f ^ (1 - β)) := by ring
      _ = u * f := by rw [e1, e2]
  have hbound := equation_15_13 (pL := c) (px := 1 - β) (L := f) hc h1β hβ hβ1 hf hx
  have e : ∀ y, c * sectorOutput β N f y = N * (c / (1 - β) * f ^ β * y ^ (1 - β)) := fun y => by
    simp only [sectorOutput]; ring
  refine ⟨?_, ?_⟩
  · rw [e]
    have := mul_le_mul_of_nonneg_left hbound hN.le
    rw [hval] at this
    simp only [u] at this ⊢
    nlinarith
  · rw [e, hval]; ring

/-- The planner's shadow prices `c_f = (γ_f^{ε/σ} (N_f f)^{-1/σ} M^{1/(σ-1)})^β`. -/
noncomputable def plannerPrice (β ε σ γf Nf f M : ℝ) : ℝ :=
  (γf ^ (ε / σ) * (Nf * f) ^ (-σ⁻¹) * M ^ (1 / (σ - 1))) ^ β

theorem directedWelfare_price_share {β ε σ γf Nf f M : ℝ}
    (hσ : σ = 1 + (ε - 1) * β) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγ : 0 < γf) (hN : 0 < Nf)
    (hf : 0 < f) (hM : 0 < M) :
    γf ^ ε * plannerPrice β ε σ γf Nf f M ^ (1 - ε) =
      γf ^ (ε / σ) * (Nf * f) ^ ((σ - 1) / σ) / M := by
  unfold plannerPrice
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  have hs1 : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  have hb : β * (1 - ε) = 1 - σ := by rw [hσ]; ring
  field_simp
  linear_combination (ε * Real.log γf * (σ - 1) - (Real.log Nf + Real.log f) * (σ - 1)
    + σ * Real.log M) * hb

theorem directedWelfare_price_value {β ε σ γf Nf f M : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hγ : 0 < γf) (hN : 0 < Nf) (hf : 0 < f) (hM : 0 < M) :
    (plannerPrice β ε σ γf Nf f M / (1 - β)) ^ (1 / β) * (Nf * f) =
      (1 - β) ^ (-(1 / β)) * (γf ^ (ε / σ) * (Nf * f) ^ ((σ - 1) / σ)) * M ^ (1 / (σ - 1)) := by
  have h1β : 0 < 1 - β := by linarith
  unfold plannerPrice
  refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.31) and Exercise 15.6, MS p. 584 (corrected): **the planner's net output**.
For all positive machine levels `x_L, x_H` (per variety), net output `Y - X` is at most
`Y^S = β (1-β)^{-1/β} [γ_L^{ε/σ} (N_L L)^{(σ-1)/σ} + γ_H^{ε/σ} (N_H H)^{(σ-1)/σ}]^{σ/(σ-1)}`, and
`Y^S` is attained (at the no-markup machines `x_f = (c_f/(1-β))^{1/β} f`, `c_f` the planner's
shadow prices). Proof: CES duality at the shadow prices plus the one-sector problems. -/
theorem equation_15_31 {β ε σ γL γH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hε1 : ε ≠ 1) (hσ : σ = 1 + (ε - 1) * β) (hγL : 0 < γL) (hγH : 0 < γH) (hNL : 0 < NL)
    (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (∀ xL xH, 0 < xL → 0 < xH →
      plannerNetOutput β ε γL γH NL NH L H xL xH ≤ plannerYS β ε σ γL γH NL NH L H) ∧
    ∃ xL xH, 0 < xL ∧ 0 < xH ∧
      plannerNetOutput β ε γL γH NL NH L H xL xH = plannerYS β ε σ γL γH NL NH L H := by
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  have h1β : 0 < 1 - β := by linarith
  set ρ' := (σ - 1) / σ
  set aL := γL ^ (ε / σ) * (NL * L) ^ ρ'
  set aH := γH ^ (ε / σ) * (NH * H) ^ ρ'
  have haL : 0 < aL := by positivity
  have haH : 0 < aH := by positivity
  set M := aL + aH
  have hM : 0 < M := by positivity
  set cL := plannerPrice β ε σ γL NL L M
  set cH := plannerPrice β ε σ γH NH H M
  have hcL : 0 < cL := by simp only [cL, plannerPrice]; positivity
  have hcH : 0 < cH := by simp only [cH, plannerPrice]; positivity
  have hsL := directedWelfare_price_share (β := β) hσ hσ0 hσ1 hγL hNL hL hM
  have hsH := directedWelfare_price_share (β := β) hσ hσ0 hσ1 hγH hNH hH hM
  have hnum : γL ^ ε * cL ^ (1 - ε) + γH ^ ε * cH ^ (1 - ε) = 1 := by
    rw [hsL, hsH, ← add_div, div_eq_one_iff_eq hM.ne']
  set κ := (1 - β) ^ (-(1 / β))
  have hvL := directedWelfare_price_value (ε := ε) hβ hβ1 hσ0 hγL hNL hL hM
  have hvH := directedWelfare_price_value (ε := ε) hβ hβ1 hσ0 hγH hNH hH hM
  set uL := (cL / (1 - β)) ^ (1 / β)
  set uH := (cH / (1 - β)) ^ (1 / β)
  have huL : 0 < uL := by positivity
  have huH : 0 < uH := by positivity
  have hMpow : M * M ^ (1 / (σ - 1)) = M ^ (σ / (σ - 1)) := by
    rw [← Real.rpow_one_add' hM.le]
    · congr 1; field_simp [sub_ne_zero.mpr hσ1]; ring
    · have : (1 : ℝ) + 1 / (σ - 1) = σ / (σ - 1) := by field_simp [sub_ne_zero.mpr hσ1]; ring
      rw [this]; exact div_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1)
  have hYS : NL * (β * uL * L) + NH * (β * uH * H) = plannerYS β ε σ γL γH NL NH L H := by
    have e : NL * (β * uL * L) + NH * (β * uH * H) =
        β * (uL * (NL * L) + uH * (NH * H)) := by ring
    rw [e, hvL, hvH]
    simp only [plannerYS]
    rw [← hMpow]
    simp only [M, aL, aH, ρ']
    ring
  have hces : ∀ yL yH, directedCES γL γH ε 1 1 yL yH =
      (γL * yL ^ ((ε - 1) / ε) + γH * yH ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) := fun yL yH => by
    simp [directedCES]
  refine ⟨fun xL xH hxL hxH => ?_, ?_⟩
  · have hYL : 0 < sectorOutput β NL L xL := by unfold sectorOutput; positivity
    have hYH : 0 < sectorOutput β NH H xH := by unfold sectorOutput; positivity
    have hdual := directedWelfare_ces_duality hγL hγH hε hε1 hcL hcH hYL hYH hnum
    have hbL := (directedWelfare_sector_bound (N := NL) (f := L) hβ hβ1 hcL hNL hL hxL.le).1
    have hbH := (directedWelfare_sector_bound (N := NH) (f := H) hβ hβ1 hcH hNH hH hxH.le).1
    rw [← hYS]
    simp only [plannerNetOutput, hces]
    nlinarith
  · refine ⟨uL * L, uH * H, by positivity, by positivity, ?_⟩
    have hxL := (directedWelfare_sector_bound (N := NL) (f := L) hβ hβ1 hcL hNL hL
      (by positivity : (0 : ℝ) ≤ uL * L)).2
    have hxH := (directedWelfare_sector_bound (N := NH) (f := H) hβ hβ1 hcH hNH hH
      (by positivity : (0 : ℝ) ≤ uH * H)).2
    have hYL : 0 < sectorOutput β NL L (uL * L) := by unfold sectorOutput; positivity
    have hYH : 0 < sectorOutput β NH H (uH * H) := by unfold sectorOutput; positivity
    set k := κ * M ^ (σ / (σ - 1))
    have hMk : M ^ (σ / (σ - 1)) / M = M ^ (1 / (σ - 1)) := by
      rw [← hMpow]; field_simp
    have hk1 : cL * sectorOutput β NL L (uL * L) = k * (γL ^ ε * cL ^ (1 - ε)) := by
      rw [hxL, hsL, show NL * L * uL = uL * (NL * L) by ring, hvL, ← hMk]
      simp only [k, κ]
      field_simp
    have hk2 : cH * sectorOutput β NH H (uH * H) = k * (γH ^ ε * cH ^ (1 - ε)) := by
      rw [hxH, hsH, show NH * H * uH = uH * (NH * H) by ring, hvH, ← hMk]
      simp only [k, κ]
      field_simp
    have heq := directedWelfare_ces_duality_eq hγL hγH hε hε1 hcL hcH hYL hYH hnum hk1 hk2
    rw [← hYS]
    simp only [plannerNetOutput, hces]
    rw [heq, hxL, hxH]
    ring


/-- Acemoglu, Exercise 15.6, MS p. 605: derive (15.31) (corrected weights `γ_f^{ε/σ}`). -/
theorem exercise_15_6 {β ε σ γL γH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hε1 : ε ≠ 1) (hσ : σ = 1 + (ε - 1) * β) (hγL : 0 < γL) (hγH : 0 < γH) (hNL : 0 < NL)
    (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    (∀ xL xH, 0 < xL → 0 < xH →
      plannerNetOutput β ε γL γH NL NH L H xL xH ≤ plannerYS β ε σ γL γH NL NH L H) ∧
    ∃ xL xH, 0 < xL ∧ 0 < xH ∧
      plannerNetOutput β ε γL γH NL NH L H xL xH = plannerYS β ε σ γL γH NL NH L H :=
  equation_15_31 hβ hβ1 hε hε1 hσ hγL hγH hNL hNH hL hH

/-- Acemoglu, (15.31), MS p. 584: the printed weights `γ_f^ε` (instead of `γ_f^{ε/σ}`) are wrong:
with `β = 1/2`, `ε = 2` (so `σ = 3/2`), `γ_L = γ_H = 1/2` and `N_L = N_H = L = H = 1`, the
planner attains a net output above the printed value. -/
theorem equation_15_31_printed_false :
    ¬ ∀ β ε σ γL γH NL NH L H : ℝ, 0 < β → β < 1 → 0 < ε → ε ≠ 1 → σ = 1 + (ε - 1) * β →
      0 < γL → 0 < γH → γL + γH = 1 → 0 < NL → 0 < NH → 0 < L → 0 < H →
      ∀ xL xH, 0 < xL → 0 < xH → plannerNetOutput β ε γL γH NL NH L H xL xH ≤
        β * (1 - β) ^ (-(1 / β)) * (γL ^ ε * (NL * L) ^ ((σ - 1) / σ) +
          γH ^ ε * (NH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)) := by
  intro h
  have hσ : (3 / 2 : ℝ) = 1 + (2 - 1) * (1 / 2) := by norm_num
  obtain ⟨-, xL, xH, hxL, hxH, heq⟩ := equation_15_31 (β := 1 / 2) (ε := 2) (σ := 3 / 2)
    (γL := 1 / 2) (γH := 1 / 2) (NL := 1) (NH := 1) (L := 1) (H := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num) one_pos one_pos
    one_pos one_pos
  have hle := h (1 / 2) 2 (3 / 2) (1 / 2) (1 / 2) 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
    one_pos one_pos xL xH hxL hxH
  rw [heq] at hle
  simp only [plannerYS] at hle
  have hlt : (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) / (3 / 2)) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (1 / 2) ^ (2 : ℝ) := by positivity
  have hbr : (1 / 2 : ℝ) ^ (2 : ℝ) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) +
      (1 / 2) ^ (2 : ℝ) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) <
      (1 / 2 : ℝ) ^ ((2 : ℝ) / (3 / 2)) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) +
      (1 / 2) ^ ((2 : ℝ) / (3 / 2)) * (1 * 1) ^ ((3 / 2 - 1) / (3 / 2)) := by
    simp only [mul_one]; linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hbr (show (0 : ℝ) < 3 / 2 / (3 / 2 - 1) by
    norm_num)
  have hc : (0 : ℝ) < 1 / 2 * (1 - 1 / 2 : ℝ) ^ (-(1 / (1 / 2 : ℝ))) := by positivity
  have := mul_lt_mul_of_pos_left hpow hc
  linarith

end NetOutput

section Planner

/-- Acemoglu, MS p. 585: **the AK bound**. `Y^S(N_L, N_H) ≤ (1-β)^{-1/β} r* (N_L/η_L + N_H/η_H)`,
CES duality for the aggregate with elasticity `σ` (weights `γ_f^{ε/σ}`) at prices
`B^{1/(σ-1)}/(η_f f)`. -/
theorem directedWelfare_AK_bound {β ε σ γL γH ηL ηH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    plannerYS β ε σ γL γH NL NH L H ≤
      (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH) := by
  have h1β : 0 < 1 - β := by linarith
  set B := bgpBracket ε σ γL γH ηL ηH L H
  have hB : 0 < B := bgpBracket_pos hγL hγH hηL hηH hL hH
  have hw : ∀ γf ηf f : ℝ, 0 < γf → 0 < ηf → 0 < f →
      (γf ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηf * f)) ^ (1 - σ) =
        γf ^ ε * (ηf * f) ^ (σ - 1) / B := fun γf ηf f hγ hη hf => by
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    field_simp
    ring
  have hnum : (γL ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηL * L)) ^ (1 - σ) +
      (γH ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηH * H)) ^ (1 - σ) = 1 := by
    rw [hw γL ηL L hγL hηL hL, hw γH ηH H hγH hηH hH, ← add_div, div_eq_one_iff_eq hB.ne']
    simp only [B, bgpBracket]; ring
  have hd := directedWelfare_ces_duality (g1 := γL ^ (ε / σ)) (g2 := γH ^ (ε / σ))
    (y1 := NL * L) (y2 := NH * H) (by positivity) (by positivity) hσ0 hσ1 (by positivity)
    (by positivity) (by positivity) (by positivity) hnum
  have hk : 0 < β * (1 - β) ^ (-(1 / β)) := by positivity
  have := mul_le_mul_of_nonneg_left hd hk.le
  simp only [plannerYS, bgpInterest]
  calc β * (1 - β) ^ (-(1 / β)) * (γL ^ (ε / σ) * (NL * L) ^ ((σ - 1) / σ) +
        γH ^ (ε / σ) * (NH * H) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))
      ≤ β * (1 - β) ^ (-(1 / β)) * (B ^ (1 / (σ - 1)) / (ηL * L) * (NL * L) +
        B ^ (1 / (σ - 1)) / (ηH * H) * (NH * H)) := this
    _ = _ := by field_simp; rfl

/-- Acemoglu, MS p. 585: the AK bound holds with equality at the technology ratio (15.27). -/
theorem directedWelfare_AK_bound_eq {β ε σ γL γH ηL ηH NL NH L H : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL)
    (hηH : 0 < ηH) (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H)
    (hratio : NH / NL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H) :
    plannerYS β ε σ γL γH NL NH L H =
      (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH) := by
  have h1β : 0 < 1 - β := by linarith
  set B := bgpBracket ε σ γL γH ηL ηH L H
  have hB : 0 < B := bgpBracket_pos hγL hγH hηL hηH hL hH
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  have hw : ∀ γf ηf f : ℝ, 0 < γf → 0 < ηf → 0 < f →
      (γf ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηf * f)) ^ (1 - σ) =
        γf ^ ε * (ηf * f) ^ (σ - 1) / B := fun γf ηf f hγ hη hf => by
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    field_simp
    ring
  have hnum : (γL ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηL * L)) ^ (1 - σ) +
      (γH ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηH * H)) ^ (1 - σ) = 1 := by
    rw [hw γL ηL L hγL hηL hL, hw γH ηH H hγH hηH hH, ← add_div, div_eq_one_iff_eq hB.ne']
    simp only [B, bgpBracket]; ring
  set k := B ^ (1 / (σ - 1)) * B * NL / (ηL * (γL ^ ε * (ηL * L) ^ (σ - 1)))
  have hk1 : B ^ (1 / (σ - 1)) / (ηL * L) * (NL * L) =
      k * ((γL ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηL * L)) ^ (1 - σ)) := by
    rw [hw γL ηL L hγL hηL hL]
    simp only [k]
    field_simp
  have hNH' : NH = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * NL := by
    rw [← hratio]; field_simp
  have hk2 : B ^ (1 / (σ - 1)) / (ηH * H) * (NH * H) =
      k * ((γH ^ (ε / σ)) ^ σ * (B ^ (1 / (σ - 1)) / (ηH * H)) ^ (1 - σ)) := by
    rw [hw γH ηH H hγH hηH hH]
    simp only [k]
    refine directedBaseline_eq_of_log_eq (by positivity) (by positivity) ?_
    rw [hNH']
    simp only [bgpTechRatio]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  have hd := directedWelfare_ces_duality_eq (g1 := γL ^ (ε / σ)) (g2 := γH ^ (ε / σ))
    (y1 := NL * L) (y2 := NH * H) (by positivity) (by positivity) hσ0 hσ1 (by positivity)
    (by positivity) (by positivity) (by positivity) hnum hk1 hk2
  simp only [plannerYS, bgpInterest]
  rw [hd]
  field_simp
  rfl

/-- Acemoglu, Proposition 15.5, MS p. 585: the planner's stationary growth rate
`g^S = ((1-β)^{-1/β} r* - ρ)/θ`. -/
noncomputable def plannerGrowth (β ε σ γL γH ηL ηH L H ρ θ : ℝ) : ℝ :=
  ((1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H - ρ) / θ

/-- Acemoglu, Proposition 15.5, MS p. 585: `g^S > g*`, since `(1-β)^{-1/β} > 1`. -/
theorem directedWelfare_growth_gt {β ε σ γL γH ηL ηH L H ρ θ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH) (hL : 0 < L) (hH : 0 < H)
    (hθ : 0 < θ) :
    bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < plannerGrowth β ε σ γL γH ηL ηH L H ρ θ := by
  have hr := bgpInterest_pos (ε := ε) (σ := σ) hβ hγL hγH hηL hηH hL hH
  have h1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith)
      (by have := one_div_pos.mpr hβ; linarith)
  unfold bgpGrowth plannerGrowth
  rw [div_lt_div_iff_of_pos_right hθ]
  nlinarith

/-- Acemoglu, **Proposition 15.5** and Exercise 15.7, MS p. 585. Let
`A^S = (1-β)^{-1/β} r*` and suppose `(1-θ) A^S < ρ` (boundedness) and `u` concave with
`u'(c) = c^{-θ}`. From `N_L(0) = n_L`, `N_H(0) = (N_H/N_L)* n_L` (the equilibrium ratio (15.27)):
(1) the stationary path `N_f(t) = N_f(0) e^{g^S t}`, `Z = g^S K`, `C = (A^S - g^S) K` with
`K = N_L/η_L + N_H/η_H` is feasible: `C = Y^S(N_L, N_H) - Z_L - Z_H`; (2) it is catching-up optimal
against every feasible path (`Ṅ_f = η_f Z_f`, `Z_f ≥ 0` continuous, `C = Y^S - Z_L - Z_H > 0`
continuous); (3) `g^S > g*`. The proof reduces the planner's problem to an AK model in `K`
(`directedWelfare_AK_bound`) and applies AKMM's `ak_optimal`. -/
theorem proposition_15_5 {β ε σ γL γH ηL ηH L H ρ θ nL : ℝ} {u : ℝ → ℝ}
    {NL' NH' ZL' ZH' C' : ℝ → ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (hε1 : ε ≠ 1)
    (hσ : σ = 1 + (ε - 1) * β) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hL : 0 < L) (hH : 0 < H) (hθ : 0 < θ) (hnL : 0 < nL)
    (hbound : (1 - θ) * ((1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hpath : ∀ t, 0 ≤ t → 0 < NL' t ∧ 0 < NH' t ∧ 0 ≤ ZL' t ∧ 0 ≤ ZH' t ∧
      HasDerivAt NL' (ηL * ZL' t) t ∧ HasDerivAt NH' (ηH * ZH' t) t ∧
      C' t = plannerYS β ε σ γL γH (NL' t) (NH' t) L H - ZL' t - ZH' t ∧ 0 < C' t)
    (hZL : ContinuousOn ZL' (Ici 0)) (hZH : ContinuousOn ZH' (Ici 0))
    (hC : ContinuousOn C' (Ici 0)) (h0L : NL' 0 = nL)
    (h0H : NH' 0 = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL) :
    let A := (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H
    let g := plannerGrowth β ε σ γL γH ηL ηH L H ρ θ
    let K0 := nL / ηL + bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL / ηH
    (∀ t, (A - g) * (K0 * Real.exp (g * t)) =
      plannerYS β ε σ γL γH (nL * Real.exp (g * t))
        (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL * Real.exp (g * t)) L H -
        g * (nL * Real.exp (g * t)) / ηL -
        g * (bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H * nL * Real.exp (g * t)) / ηH) ∧
    (∀ ε' > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u ((A - g) * (K0 * Real.exp (g * t)))) + ε') ∧
    bgpGrowth β ε σ γL γH ηL ηH L H ρ θ < g := by
  intro A g K0
  have hσ0 : 0 < σ := by rw [hσ]; exact directedBaseline_sigma_pos hε.le hβ hβ1
  have hσ1 : σ ≠ 1 := by
    rw [hσ]; intro h; exact hε1 ((equation_15_sigma_eq_one_iff hβ).mp h)
  set Ns := bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H
  have hNs : 0 < Ns := bgpTechRatio_pos (div_pos hηH hηL) (div_pos hγH hγL) hL hH
  have hK0 : 0 < K0 := by positivity
  refine ⟨fun t => ?_, fun ε' hε' => ?_, directedWelfare_growth_gt hβ hβ1 hγL hγH hηL hηH hL hH hθ⟩
  · have he := Real.exp_pos (g * t)
    rw [directedWelfare_AK_bound_eq hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH (by positivity)
      (by positivity) hL hH (by field_simp; rfl)]
    simp only [A, K0]
    ring
  · -- the AK reduction
    set k' : ℝ → ℝ := fun t => NL' t / ηL + NH' t / ηH
    set c'' : ℝ → ℝ := fun t => A * k' t - (ZL' t + ZH' t)
    have hkd : ∀ t, 0 ≤ t → HasDerivAt k' ((A - 0 - 0) * k' t - c'' t) t := by
      intro t ht
      obtain ⟨-, -, -, -, hdL, hdH, -⟩ := hpath t ht
      refine ((hdL.div_const ηL).add (hdH.div_const ηH)).congr_deriv ?_
      simp only [c'']
      field_simp
      ring
    have hCle : ∀ t, 0 ≤ t → C' t ≤ c'' t := by
      intro t ht
      obtain ⟨h1, h2, -, -, -, -, hCt, -⟩ := hpath t ht
      have := directedWelfare_AK_bound (ε := ε) hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH h1 h2 hL hH
      simp only [c'', k', A]
      rw [hCt]
      linarith
    have hcpos : ∀ t, 0 ≤ t → 0 < c'' t := fun t ht =>
      lt_of_lt_of_le (hpath t ht).2.2.2.2.2.2.2 (hCle t ht)
    have hkc : ContinuousOn k' (Ici 0) := fun t ht =>
      ((hkd t ht).continuousAt).continuousWithinAt
    have hcc : ContinuousOn c'' (Ici 0) :=
      (continuousOn_const.mul hkc).sub (hZL.add hZH)
    have hbd : A - 0 - ρ < θ * (A - 0 - 0) := by simp only [sub_zero]; linarith
    have hak := AKMM.Growth.ak_optimal (A := A) (δ := 0) (n := 0) (k0 := K0) (k' := k')
      (c' := c'') hθ hK0 hbd hconc hu (fun t ht => by
        obtain ⟨h1, h2, -⟩ := hpath t ht; simp only [k']; positivity)
      hcpos hcc hkd (by simp only [k', K0]; rw [h0L, h0H]) ε' hε'
    have hg : AKMM.Growth.akG A 0 ρ θ = g := by
      simp only [AKMM.Growth.akG, g, plannerGrowth, A, sub_zero]
    simp only [hg, sub_zero, neg_mul] at hak
    have humono : MonotoneOn u (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun y hy => (hu y hy).continuousAt.continuousWithinAt) (fun y hy => ?_)
        (fun y hy => ?_)
      · rw [interior_Ioi] at hy
        exact (hu y hy).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi] at hy
        rw [(hu y hy).deriv]; exact (Real.rpow_pos_of_pos hy _).le
    have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
    filter_upwards [hak, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    refine le_trans ?_ (by simpa [neg_mul] using hT)
    have hint : ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) → (∀ t, 0 ≤ t → 0 < f t) →
        IntervalIntegrable (fun t => Real.exp (-(ρ * t)) * u (f t)) MeasureTheory.volume 0 T := by
      intro f hf hfpos
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT0]
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine hucont.comp (hf.mono Set.Icc_subset_Ici_self) ?_
      intro t ht; exact hfpos t ht.1
    refine intervalIntegral.integral_mono_on hT0
      (by simpa [neg_mul] using hint C' hC (fun t ht => (hpath t ht).2.2.2.2.2.2.2))
      (hint c'' hcc hcpos) ?_
    intro t ht
    have h1 := (hpath t ht.1).2.2.2.2.2.2.2
    simp only [neg_mul]
    exact mul_le_mul_of_nonneg_left (humono h1 (hcpos t ht.1) (hCle t ht.1))
      (Real.exp_pos _).le

/-- Acemoglu, Exercise 15.7, MS p. 605: prove Proposition 15.5 (see `proposition_15_5`). The
hinted costate ratio `μ_H/μ_L = η_L/η_H` corresponds to the AK reduction in
`K = N_L/η_L + N_H/η_H`: one unit of output buys `η_f` units of `N_f`, so the two technologies
have the same shadow value per unit of research spending exactly at the ratio (15.27), where
the AK bound binds. -/
theorem exercise_15_7 {β ε σ γL γH ηL ηH NL NH L H : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hγL : 0 < γL) (hγH : 0 < γH) (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hNL : 0 < NL) (hNH : 0 < NH) (hL : 0 < L) (hH : 0 < H) :
    plannerYS β ε σ γL γH NL NH L H ≤
        (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH) ∧
      (NH / NL = bgpTechRatio (ηH / ηL) (γH / γL) ε σ L H →
        plannerYS β ε σ γL γH NL NH L H =
          (1 - β) ^ (-(1 / β)) * bgpInterest β ε σ γL γH ηL ηH L H * (NL / ηL + NH / ηH)) :=
  ⟨directedWelfare_AK_bound hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH hNL hNH hL hH,
    directedWelfare_AK_bound_eq hβ hβ1 hσ0 hσ1 hγL hγH hηL hηH hNL hNH hL hH⟩

/-- Acemoglu, Proposition 15.5, MS p. 585: the printed growth rate, with `(1-γ)^ε` on `η_H H` and
`γ^ε` on `η_L L` for the chapter's `γ = γ_H/γ_L`, is wrong: with `β = 1/2`, `ε = 2`,
`γ_L = γ_H = 1/2` (so `γ = 1`), `η_f = L = H = 1`, `ρ = 0`, `θ = 1` the printed rate is `2` while
the planner's rate is `1/2`. -/
theorem proposition_15_5_printed_false :
    ¬ ∀ β ε σ γL γH ηL ηH L H ρ θ : ℝ, 0 < β → β < 1 → 0 < ε → ε ≠ 1 →
      σ = 1 + (ε - 1) * β → 0 < γL → 0 < γH → γL + γH = 1 → 0 < ηL → 0 < ηH → 0 < L → 0 < H →
      0 < θ → plannerGrowth β ε σ γL γH ηL ηH L H ρ θ =
        ((1 - β) ^ (-(1 / β)) * β * ((1 - γH / γL) ^ ε * (ηH * H) ^ (σ - 1) +
          (γH / γL) ^ ε * (ηL * L) ^ (σ - 1)) ^ (1 / (σ - 1)) - ρ) / θ := by
  intro h
  have h1 := h (1 / 2) 2 (3 / 2) (1 / 2) (1 / 2) 1 1 1 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    one_pos one_pos one_pos one_pos
  simp only [plannerGrowth, bgpInterest, bgpBracket] at h1
  norm_num [Real.rpow_two] at h1

end Planner


end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Directed technical change with knowledge spillovers (Acemoglu, §15.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.4 (MS pp. 585–589), with
Exercises 15.8–15.11, 15.12(2) and 15.13. The two-sector economy of §15.3 (final good
`[γ_L Y_L^{(ε−1)/ε} + γ_H Y_H^{(ε−1)/ε}]^{ε/(ε−1)}`, machine varieties `N_L`, `N_H`, derived
elasticity `σ = 1 + (ε − 1)β`) in which research is done by `S` scientists with the innovation
possibilities frontier (15.32) `Ṅ_L = η_L N_L^{(1+δ)/2} N_H^{(1−δ)/2} S_L`,
`Ṅ_H = η_H N_L^{(1−δ)/2} N_H^{(1+δ)/2} S_H`. Throughout `γ = γ_H/γ_L`, `η = η_H/η_L`,
`N = N_H/N_L`, `h = H/L`.

* Statics (from §15.3): the relative price (15.18) `spilloverDTC_relPrice`, the relative profit
  `π_H/π_L = p^{1/β}h` (`spilloverDTC_relProfit`, closed form `spilloverDTC_relProfit_eq`) and the
  relative wage `ω = p^{1/β}N` (15.19) (`spilloverDTC_relWage`, `spilloverDTC_relWage_eq`).
* (15.32): growth rates in terms of `N` (`equation_15_32`); the relative marginal research
  productivity `η N^δ`, equal to `η` for `δ = 0` and `ηN` for `δ = 1`
  (`spilloverDTC_research_ratio`).
* **Exercise 15.8**: free entry for a research firm with linear technology (`exercise_15_8`), giving
  (15.34)–(15.35) (`equation_15_34_35`); (15.36) from both free-entry equalities (`equation_15_36`).
* (15.37) (**Exercise 15.9**): technology market clearing `ηN^δπ_H/π_L = 1` holds iff `N = N*`
  (`equation_15_37`, `exercise_15_9`), provided `δσ ≠ 1`; key identity
  `ηN^δπ_H/π_L = (N*/N)^{(1−δσ)/σ}` (`spilloverDTC_clearing_eq`); for `δσ = 1` the condition does
  not involve `N` (`equation_15_37_knife_edge`); `δ = 0` gives (15.27)
  (`equation_15_37_delta_zero`).
* (15.38): the long-run relative wage (`equation_15_38`).
* (15.39): the scientist allocation, corrected (`equation_15_39`), and the printed form refuted
  (`equation_15_39_printed_false`).
* **Proposition 15.6** (**Exercise 15.10**): uniqueness of the BGP, the allocation of scientists and
  the growth rate (15.40) (`proposition_15_6`), existence with `g* > 0`
  (`proposition_15_6_exists`, `equation_15_40`), the transversality condition
  (`spilloverDTC_tvc_iff`, `proposition_15_6_tvc`); all together `exercise_15_10`.
* **Exercise 15.11**: `S_H*` rises with `η_H` when `1 < σ < 1/δ`, falls when `σ < 1`
  (`exercise_15_11_mono`, `exercise_15_11_anti`).
* **Exercise 15.12(2)**: the derivative of `η N^δ π_H/π_L` in `N` is negative iff `δσ < 1`
  (`exercise_15_12_2`).
* **Proposition 15.8** (**Exercise 15.13**): weak equilibrium bias holds iff `δσ < 1` (for `σ ≠ 1`)
  (`proposition_15_8`, `exercise_15_13`); the printed version (no `σ < 1/δ`) is false
  (`proposition_15_8_printed_false`, at `δ = 0.9`, `σ = 1.5`).
* **Proposition 15.9**: strong bias when `2 − δ < σ < 1/δ` (`proposition_15_9`), none when
  `σ < 2 − δ` (`proposition_15_9_converse`); printed version
  false (`proposition_15_9_printed_false`); for `δ = 1` the region is empty
  (`proposition_15_9_delta_one_empty`) and `ω*` always falls (`proposition_15_9_delta_one`).
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set

section SpilloverStatics

/-- Acemoglu, (15.18), MS p. 574: the relative price `p = p_H/p_L = γ^{εβ/σ}(N h)^{−β/σ}` of the
two intermediate goods, with `N = N_H/N_L` and `h = H/L`. -/
noncomputable def spilloverDTC_relPrice (γ ε β σ N h : ℝ) : ℝ :=
  γ ^ (ε * β / σ) * (N * h) ^ (-β / σ)

/-- Acemoglu, (15.15) and (15.24), MS pp. 574–575: relative profits (and relative BGP values)
`π_H/π_L = V_H/V_L = p^{1/β} H/L`. -/
noncomputable def spilloverDTC_relProfit (γ ε β σ N h : ℝ) : ℝ :=
  spilloverDTC_relPrice γ ε β σ N h ^ (1 / β) * h

/-- Acemoglu, (15.19), MS p. 575: the relative wage (relative marginal product)
`ω = w_H/w_L = p^{1/β} N_H/N_L`. -/
noncomputable def spilloverDTC_relWage (γ ε β σ N h : ℝ) : ℝ :=
  spilloverDTC_relPrice γ ε β σ N h ^ (1 / β) * N

theorem spilloverDTC_relPrice_pos {γ ε β σ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h) :
    0 < spilloverDTC_relPrice γ ε β σ N h := by
  unfold spilloverDTC_relPrice; positivity

/-- Acemoglu, (15.25), MS p. 576: `π_H/π_L = γ^{ε/σ} N^{−1/σ} h^{(σ−1)/σ}`. -/
theorem spilloverDTC_relProfit_eq {γ ε β σ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_relProfit γ ε β σ N h =
      γ ^ (ε / σ) * N ^ (-1 / σ) * h ^ ((σ - 1) / σ) := by
  have hp := spilloverDTC_relPrice_pos (ε := ε) (β := β) (σ := σ) hγ hN hh
  unfold spilloverDTC_relProfit
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_relPrice at hp ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, (15.19), MS p. 575: `ω = γ^{ε/σ} N^{(σ−1)/σ} h^{−1/σ}`. -/
theorem spilloverDTC_relWage_eq {γ ε β σ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_relWage γ ε β σ N h =
      γ ^ (ε / σ) * N ^ ((σ - 1) / σ) * h ^ (-1 / σ) := by
  have hp := spilloverDTC_relPrice_pos (ε := ε) (β := β) (σ := σ) hγ hN hh
  unfold spilloverDTC_relWage
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_relPrice at hp ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, (15.32), MS p. 586: with `N = N_H/N_L`, the growth rates implied by the innovation
possibilities frontier are `Ṅ_L/N_L = η_L N^{(1−δ)/2} S_L` and `Ṅ_H/N_H = η_H N^{(δ−1)/2} S_H`. -/
theorem equation_15_32 {ηL ηH δ NL NH SL SH : ℝ} (hL : 0 < NL) (hH : 0 < NH) :
    ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * SL / NL =
        ηL * (NH / NL) ^ ((1 - δ) / 2) * SL ∧
      ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * SH / NH =
        ηH * (NH / NL) ^ ((δ - 1) / 2) * SH := by
  have e1 : NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) / NL = (NH / NL) ^ ((1 - δ) / 2) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  have e2 : NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) / NH = (NH / NL) ^ ((δ - 1) / 2) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  constructor
  · rw [← e1]; ring
  · rw [← e2]; ring

/-- Acemoglu, §15.4, MS p. 586: the relative marginal productivity of scientists in the two
research lines, `(∂Ṅ_H/∂S_H)/(∂Ṅ_L/∂S_L) = η (N_H/N_L)^δ`; it is `η` with no state dependence
(`δ = 0`) and `η N_H/N_L` with extreme state dependence (`δ = 1`). -/
theorem spilloverDTC_research_ratio {ηL ηH δ NL NH : ℝ} (hηL : 0 < ηL) (hL : 0 < NL)
    (hH : 0 < NH) :
    ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) / (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2)) =
        ηH / ηL * (NH / NL) ^ δ ∧
      (δ = 0 → ηH / ηL * (NH / NL) ^ δ = ηH / ηL) ∧
      (δ = 1 → ηH / ηL * (NH / NL) ^ δ = ηH / ηL * (NH / NL)) := by
  refine ⟨?_, fun h => by simp [h], fun h => by simp [h]⟩
  have key : NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) / (NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2)) =
      (NH / NL) ^ δ := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  rw [← key]
  field_simp

end SpilloverStatics

section SpilloverFreeEntry

/-- Acemoglu, Exercise 15.8, MS p. 605: **free entry in research**. A research firm hiring `S ≥ 0`
scientists at wage `w` obtains `a` (the value of the new machines one scientist produces, e.g.
`a = η_L N_L^{(1+δ)/2} N_H^{(1−δ)/2} V_L`) per scientist. `S` maximises `(a − w)S` over `S ≥ 0` iff
`a ≤ w`, with equality when `S > 0`: these are (15.34) and (15.35). -/
theorem exercise_15_8 {a w S : ℝ} (hS : 0 ≤ S) :
    (∀ S', 0 ≤ S' → (a - w) * S' ≤ (a - w) * S) ↔ a ≤ w ∧ (0 < S → a = w) := by
  constructor
  · intro h
    have h1 : a ≤ w := by
      by_contra hc
      push Not at hc
      have := h (S + 1) (by linarith)
      nlinarith
    refine ⟨h1, fun hSpos => ?_⟩
    have := h 0 le_rfl
    by_contra hne
    have hlt : a - w < 0 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · linarith
      · exact absurd h' hne
    nlinarith
  · rintro ⟨h1, h2⟩ S' hS'
    rcases eq_or_lt_of_le hS with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hS'
    · rw [h2 hpos, sub_self, zero_mul, zero_mul]

/-- Acemoglu, (15.34)–(15.35), MS p. 586: the free-entry conditions for the two research lines,
from `exercise_15_8` applied to each line. -/
theorem equation_15_34_35 {ηL ηH δ NL NH VL VH wS SL SH : ℝ} (hSL : 0 ≤ SL) (hSH : 0 ≤ SH)
    (hoptL : ∀ S', 0 ≤ S' →
      (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL - wS) * S' ≤
        (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL - wS) * SL)
    (hoptH : ∀ S', 0 ≤ S' →
      (ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH - wS) * S' ≤
        (ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH - wS) * SH) :
    (ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL ≤ wS ∧
        (0 < SL → ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL = wS)) ∧
      (ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH ≤ wS ∧
        (0 < SH → ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH = wS)) :=
  ⟨(exercise_15_8 hSL).1 hoptL, (exercise_15_8 hSH).1 hoptH⟩

/-- Acemoglu, (15.36), MS p. 586: when both free-entry conditions hold with equality,
`η_L N_L^δ V_L = η_H N_H^δ V_H`. -/
theorem equation_15_36 {ηL ηH δ NL NH VL VH wS : ℝ} (hL : 0 < NL) (hH : 0 < NH)
    (hEL : ηL * NL ^ ((1 + δ) / 2) * NH ^ ((1 - δ) / 2) * VL = wS)
    (hEH : ηH * NL ^ ((1 - δ) / 2) * NH ^ ((1 + δ) / 2) * VH = wS) :
    ηL * NL ^ δ * VL = ηH * NH ^ δ * VH := by
  have hc : 0 < NL ^ ((1 - δ) / 2) * NH ^ ((1 - δ) / 2) := by positivity
  have eL : NL ^ ((1 + δ) / 2) = NL ^ δ * NL ^ ((1 - δ) / 2) := by
    rw [← Real.rpow_add hL]; ring_nf
  have eH : NH ^ ((1 + δ) / 2) = NH ^ δ * NH ^ ((1 - δ) / 2) := by
    rw [← Real.rpow_add hH]; ring_nf
  rw [eL] at hEL
  rw [eH] at hEH
  have : (ηL * NL ^ δ * VL) * (NL ^ ((1 - δ) / 2) * NH ^ ((1 - δ) / 2)) =
      (ηH * NH ^ δ * VH) * (NL ^ ((1 - δ) / 2) * NH ^ ((1 - δ) / 2)) := by
    linear_combination hEL - hEH
  exact mul_right_cancel₀ hc.ne' this

end SpilloverFreeEntry

section SpilloverRelativeTechnology

/-- Acemoglu, (15.37), MS p. 587: the BGP relative technology
`N* = η^{σ/(1−δσ)} γ^{ε/(1−δσ)} h^{(σ−1)/(1−δσ)}`. -/
noncomputable def spilloverDTC_Nstar (η γ ε σ δ h : ℝ) : ℝ :=
  η ^ (σ / (1 - δ * σ)) * γ ^ (ε / (1 - δ * σ)) * h ^ ((σ - 1) / (1 - δ * σ))

/-- Acemoglu, (15.38), MS p. 587: the long-run relative wage
`ω* = η^{(σ−1)/(1−δσ)} γ^{(1−δ)ε/(1−δσ)} h^{(σ−2+δ)/(1−δσ)}`. -/
noncomputable def spilloverDTC_omegaStar (η γ ε σ δ h : ℝ) : ℝ :=
  η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) *
    h ^ ((σ - 2 + δ) / (1 - δ * σ))

/-- The technology-market-clearing ratio `η N^δ π_H/π_L = (η_H N_H^δ π_H)/(η_L N_L^δ π_L)`;
(15.36) says it equals `1`. -/
noncomputable def spilloverDTC_clearing (η γ ε β σ δ N h : ℝ) : ℝ :=
  η * N ^ δ * spilloverDTC_relProfit γ ε β σ N h

theorem spilloverDTC_Nstar_pos {η γ ε σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) :
    0 < spilloverDTC_Nstar η γ ε σ δ h := by
  unfold spilloverDTC_Nstar; positivity

theorem spilloverDTC_omegaStar_pos {η γ ε σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) :
    0 < spilloverDTC_omegaStar η γ ε σ δ h := by
  unfold spilloverDTC_omegaStar; positivity

/-- The key identity behind (15.37) and Proposition 15.7:
`η N^δ π_H/π_L = (N*/N)^{(1−δσ)/σ}`. -/
theorem spilloverDTC_clearing_eq {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_clearing η γ ε β σ δ N h =
      (spilloverDTC_Nstar η γ ε σ δ h / N) ^ ((1 - δ * σ) / σ) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  unfold spilloverDTC_clearing
  rw [spilloverDTC_relProfit_eq hγ hN hh hβ hσ]
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_Nstar at hS ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.37), MS p. 587: when `δσ ≠ 1`, technology market clearing (15.36) holds iff
the relative technology is `N*`. -/
theorem equation_15_37 {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_clearing η γ ε β σ δ N h = 1 ↔ N = spilloverDTC_Nstar η γ ε σ δ h := by
  rw [spilloverDTC_clearing_eq hη hγ hN hh hβ hσ hds]
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  have he : (1 - δ * σ) / σ ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hds)) hσ
  constructor
  · intro h1
    have h2 : spilloverDTC_Nstar η γ ε σ δ h / N = 1 := by
      have := congrArg (fun y => y ^ ((1 - δ * σ) / σ)⁻¹) h1
      simp only [Real.one_rpow] at this
      rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ he, Real.rpow_one] at this
    field_simp at h2
    exact h2.symm
  · intro h1
    rw [← h1, div_self hN.ne', Real.one_rpow]

/-- Acemoglu, Exercise 15.9, MS p. 605: derive (15.37) (see `equation_15_37`). -/
theorem exercise_15_9 {η γ ε β σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_clearing η γ ε β σ δ (spilloverDTC_Nstar η γ ε σ δ h) h = 1 :=
  (equation_15_37 hη hγ (spilloverDTC_Nstar_pos hη hγ hh) hh hβ hσ hds).2 rfl

/-- Acemoglu, §15.4, MS p. 587 (the knife edge `δσ = 1`, not treated in the text): then
`η N^δ π_H/π_L = η γ^{ε/σ} h^{(σ−1)/σ}` does not depend on `N`, so (15.36) either holds for every
relative technology or for none. -/
theorem equation_15_37_knife_edge {η γ ε β σ δ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ = 1) :
    spilloverDTC_clearing η γ ε β σ δ N h = η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) := by
  unfold spilloverDTC_clearing
  rw [spilloverDTC_relProfit_eq hγ hN hh hβ hσ]
  have hδ : δ = 1 / σ := by field_simp; linarith
  have : N ^ δ * N ^ (-1 / σ) = 1 := by
    rw [← Real.rpow_add hN, hδ, show 1 / σ + -1 / σ = 0 by ring, Real.rpow_zero]
  calc η * N ^ δ * (γ ^ (ε / σ) * N ^ (-1 / σ) * h ^ ((σ - 1) / σ))
      = η * (N ^ δ * N ^ (-1 / σ)) * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) := by ring
    _ = _ := by rw [this, mul_one]

/-- Acemoglu, §15.4, MS p. 587: with no state dependence (`δ = 0`), (15.37) reduces to the
lab-equipment relative technology (15.27), `N* = η^σ γ^ε h^{σ−1}`. -/
theorem equation_15_37_delta_zero (η γ ε σ h : ℝ) :
    spilloverDTC_Nstar η γ ε σ 0 h = η ^ σ * γ ^ ε * h ^ (σ - 1) := by
  simp [spilloverDTC_Nstar]

/-- Acemoglu, (15.38), MS p. 587: substituting (15.37) into (15.19) gives the long-run relative
wage `ω*`. -/
theorem equation_15_38 {η γ ε β σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h) h =
      spilloverDTC_omegaStar η γ ε σ δ h := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  rw [spilloverDTC_relWage_eq hγ hS hh hβ hσ]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (spilloverDTC_omegaStar_pos hη hγ hh)) ?_
  unfold spilloverDTC_Nstar at hS ⊢
  unfold spilloverDTC_omegaStar
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

end SpilloverRelativeTechnology

section SpilloverBGP

/-- Acemoglu, (15.40), MS p. 587: the BGP growth rate
`g* = η_L η_H N^{(δ−1)/2} S / (η_H N^{δ−1} + η_L)`. -/
noncomputable def spilloverDTC_gstar (ηL ηH δ S N : ℝ) : ℝ :=
  ηL * ηH * N ^ ((δ - 1) / 2) * S / (ηH * N ^ (δ - 1) + ηL)

/-- BGP scientists in the `L` line: `S_L = S η N^{δ−1}/(1 + η N^{δ−1})`. -/
noncomputable def spilloverDTC_SLstar (ηL ηH δ S N : ℝ) : ℝ :=
  S * (ηH / ηL * N ^ (δ - 1)) / (1 + ηH / ηL * N ^ (δ - 1))

/-- BGP scientists in the `H` line: `S_H = S/(1 + η N^{δ−1})`. -/
noncomputable def spilloverDTC_SHstar (ηL ηH δ S N : ℝ) : ℝ :=
  S / (1 + ηH / ηL * N ^ (δ - 1))

theorem spilloverDTC_half_sq {N δ : ℝ} (hN : 0 < N) :
    N ^ ((δ - 1) / 2) * N ^ ((δ - 1) / 2) = N ^ (δ - 1) ∧
      N ^ ((1 - δ) / 2) * N ^ ((δ - 1) / 2) = 1 := by
  constructor
  · rw [← Real.rpow_add hN]; ring_nf
  · rw [← Real.rpow_add hN]; ring_nf; exact Real.rpow_zero N

/-- Acemoglu, Proposition 15.6 and (15.40), MS p. 587 (Exercise 15.10): **uniqueness of the BGP
with knowledge spillovers.** Suppose `δσ ≠ 1`. Any BGP — a relative technology `N > 0`
satisfying (15.36), an allocation `S_L + S_H = S` of scientists with both lines growing at a common
rate `g` — has `N = N*` from (15.37), the allocation `S_L*`, `S_H*`, and `g = g*` from (15.40). -/
theorem proposition_15_6 {ηL ηH γ ε β σ δ S h : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) {N SL SH g : ℝ} (hN : 0 < N)
    (hsum : SL + SH = S) (hclear : spilloverDTC_clearing (ηH / ηL) γ ε β σ δ N h = 1)
    (hgL : ηL * N ^ ((1 - δ) / 2) * SL = g) (hgH : ηH * N ^ ((δ - 1) / 2) * SH = g) :
    N = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧ SL = spilloverDTC_SLstar ηL ηH δ S N ∧
      SH = spilloverDTC_SHstar ηL ηH δ S N ∧ g = spilloverDTC_gstar ηL ηH δ S N := by
  have hNe : N = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h :=
    (equation_15_37 (div_pos hηH hηL) hγ hN hh hβ hσ hds).1 hclear
  obtain ⟨hsq, hone⟩ := spilloverDTC_half_sq (δ := δ) hN
  have hD : 0 < 1 + ηH / ηL * N ^ (δ - 1) := by positivity
  have h2 : ηL * SL = ηH * N ^ (δ - 1) * SH := by
    have h1 : ηL * N ^ ((1 - δ) / 2) * SL * N ^ ((δ - 1) / 2) =
        ηH * N ^ ((δ - 1) / 2) * SH * N ^ ((δ - 1) / 2) := by rw [hgL, hgH]
    rw [← hsq]
    calc ηL * SL = ηL * SL * (N ^ ((1 - δ) / 2) * N ^ ((δ - 1) / 2)) := by rw [hone, mul_one]
      _ = ηL * N ^ ((1 - δ) / 2) * SL * N ^ ((δ - 1) / 2) := by ring
      _ = _ := by rw [h1]; ring
  have hSL : SL = ηH / ηL * N ^ (δ - 1) * SH := by
    field_simp
    linarith
  have hSH : SH = spilloverDTC_SHstar ηL ηH δ S N := by
    unfold spilloverDTC_SHstar
    rw [eq_div_iff hD.ne', ← hsum, hSL]; ring
  refine ⟨hNe, ?_, hSH, ?_⟩
  · unfold spilloverDTC_SLstar
    rw [hSL, hSH]; unfold spilloverDTC_SHstar; field_simp
  · rw [← hgH, hSH]
    unfold spilloverDTC_SHstar spilloverDTC_gstar
    field_simp
    ring

/-- Acemoglu, Proposition 15.6 and (15.40), MS p. 587 (Exercise 15.10): **existence of the BGP**.
At `N = N*` the allocation `S_L*`, `S_H*` uses all scientists, both lines are active and grow at
the common rate `g*` of (15.40), and `g* > 0`. -/
theorem proposition_15_6_exists {ηL ηH δ S N : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hS : 0 < S)
    (hN : 0 < N) :
    0 < spilloverDTC_SLstar ηL ηH δ S N ∧ 0 < spilloverDTC_SHstar ηL ηH δ S N ∧
      spilloverDTC_SLstar ηL ηH δ S N + spilloverDTC_SHstar ηL ηH δ S N = S ∧
      ηL * N ^ ((1 - δ) / 2) * spilloverDTC_SLstar ηL ηH δ S N =
        spilloverDTC_gstar ηL ηH δ S N ∧
      ηH * N ^ ((δ - 1) / 2) * spilloverDTC_SHstar ηL ηH δ S N =
        spilloverDTC_gstar ηL ηH δ S N ∧
      0 < spilloverDTC_gstar ηL ηH δ S N := by
  obtain ⟨hsq, hone⟩ := spilloverDTC_half_sq (δ := δ) hN
  have hD : 0 < 1 + ηH / ηL * N ^ (δ - 1) := by positivity
  unfold spilloverDTC_SLstar spilloverDTC_SHstar spilloverDTC_gstar
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, by positivity⟩
  · field_simp; ring
  · have hk : N ^ ((1 - δ) / 2) * N ^ (δ - 1) = N ^ ((δ - 1) / 2) := by
      rw [← Real.rpow_add hN]; ring_nf
    calc ηL * N ^ ((1 - δ) / 2) * (S * (ηH / ηL * N ^ (δ - 1)) / (1 + ηH / ηL * N ^ (δ - 1)))
        = ηL * ηH * (N ^ ((1 - δ) / 2) * N ^ (δ - 1)) * S / (ηH * N ^ (δ - 1) + ηL) := by
          field_simp; ring
      _ = _ := by rw [hk]
  · field_simp
    rw [← hsq]; ring

/-- Acemoglu, (15.40), MS p. 587: the BGP growth rate evaluated at `N*`. -/
theorem equation_15_40 {ηL ηH γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hS : 0 < S) :
    ηH * spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ^ ((δ - 1) / 2) *
        spilloverDTC_SHstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) =
      spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) :=
  (proposition_15_6_exists hηL hηH hS (spilloverDTC_Nstar_pos (div_pos hηH hηL) hγ hh)).2.2.2.2.1

/-- Acemoglu, (15.39), MS p. 587, **corrected**: in the BGP,
`S_L*/(S − S_L*) = η^{(1−σ)/(1−δσ)} γ^{−ε(1−δ)/(1−δσ)} h^{−(σ−1)(1−δ)/(1−δσ)}` with
`γ = γ_H/γ_L`. -/
theorem equation_15_39 {ηL ηH γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hS : 0 < S) (hds : δ * σ ≠ 1) :
    spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) /
        (S - spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) =
      (ηH / ηL) ^ ((1 - σ) / (1 - δ * σ)) * γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) *
        h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hη : 0 < ηH / ηL := div_pos hηH hηL
  set N := spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h with hNdef
  have hN : 0 < N := spilloverDTC_Nstar_pos hη hγ hh
  have hD : 0 < 1 + ηH / ηL * N ^ (δ - 1) := by positivity
  have hratio : spilloverDTC_SLstar ηL ηH δ S N / (S - spilloverDTC_SLstar ηL ηH δ S N) =
      ηH / ηL * N ^ (δ - 1) := by
    unfold spilloverDTC_SLstar
    have : S - S * (ηH / ηL * N ^ (δ - 1)) / (1 + ηH / ηL * N ^ (δ - 1)) =
        S / (1 + ηH / ηL * N ^ (δ - 1)) := by field_simp; ring
    rw [this]; field_simp
  rw [hratio]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  rw [hNdef]
  unfold spilloverDTC_Nstar
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.39), MS p. 587, **printed form refuted**. The book prints the `γ` factor as
`((1−γ)/γ)^{−ε(1−δ)/(1−δσ)}`, which is meaningful only when `γ_H = γ` and `γ_L = 1 − γ` (the
notation of Proposition 15.5). Even in that reading it is wrong: at `δ = 0`, `η = h = 1`, `ε = 2`,
`γ_H = 2/3`, `γ_L = 1/3` the true ratio is `(γ_H/γ_L)^{−2} = 1/4`, the printed one `4`. -/
theorem equation_15_39_printed_false :
    ¬ ∀ ηL ηH γ ε σ δ S h : ℝ, 0 < ηL → 0 < ηH → 0 < γ → γ < 1 → 0 < h → 0 < S → δ ≤ 1 →
      δ * σ ≠ 1 →
      spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) (γ / (1 - γ)) ε σ δ h) /
          (S - spilloverDTC_SLstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) (γ / (1 - γ)) ε σ δ h)) =
        (ηH / ηL) ^ ((1 - σ) / (1 - δ * σ)) * ((1 - γ) / γ) ^ (-(ε * (1 - δ)) / (1 - δ * σ)) *
          h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
  intro H
  have h1 := H 1 1 (2 / 3) 2 2 0 1 1 one_pos one_pos (by norm_num) (by norm_num) one_pos one_pos
    (by norm_num) (by norm_num)
  rw [equation_15_39 one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)] at h1
  norm_num at h1

/-- Acemoglu, Proposition 15.6, MS p. 587: **the transversality condition**. On the BGP the
interest rate is `r = ρ + θg` (Euler equation) and the value of assets grows at `g`; the
discounted value `e^{−rt}e^{gt}` tends to zero iff `(1 − θ)g < ρ`, the condition of the
proposition. -/
theorem spilloverDTC_tvc_iff {θ ρ g : ℝ} :
    Tendsto (fun t => Real.exp (-(ρ + θ * g) * t) * Real.exp (g * t)) atTop (𝓝 0) ↔
      (1 - θ) * g < ρ := by
  have hfun : (fun t => Real.exp (-(ρ + θ * g) * t) * Real.exp (g * t)) =
      fun t => Real.exp (((1 - θ) * g - ρ) * t) := by
    funext t; rw [← Real.exp_add]; ring_nf
  rw [hfun]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hge : ∀ t, 0 ≤ t → 1 ≤ Real.exp (((1 - θ) * g - ρ) * t) := fun t ht =>
      Real.one_le_exp (mul_nonneg (by linarith) ht)
    have := ge_of_tendsto h (eventually_atTop.2 ⟨0, fun t ht => hge t ht⟩)
    norm_num at this
  · intro h
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : (1 - θ) * g - ρ < 0))

/-- Acemoglu, Proposition 15.6, MS p. 587: under the condition `(1 − θ)g* < ρ` the BGP of
`proposition_15_6` satisfies the transversality condition. -/
theorem proposition_15_6_tvc {ηL ηH δ S N θ ρ : ℝ}
    (hcond : (1 - θ) * spilloverDTC_gstar ηL ηH δ S N < ρ) :
    Tendsto (fun t => Real.exp (-(ρ + θ * spilloverDTC_gstar ηL ηH δ S N) * t) *
      Real.exp (spilloverDTC_gstar ηL ηH δ S N * t)) atTop (𝓝 0) :=
  spilloverDTC_tvc_iff.2 hcond

/-- Acemoglu, Exercise 15.10, MS p. 605: prove Proposition 15.6 — a BGP is unique
(`proposition_15_6`), it exists with growth rate `g* > 0` (`proposition_15_6_exists`), and under
`(1 − θ)g* < ρ` the transversality condition holds (`spilloverDTC_tvc_iff`). -/
theorem exercise_15_10 {ηL ηH γ ε β σ δ S h θ ρ : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ)
    (hh : 0 < h) (hS : 0 < S) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1)
    (hcond : (1 - θ) * spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) < ρ) :
    (∀ N SL SH g, 0 < N → SL + SH = S → spilloverDTC_clearing (ηH / ηL) γ ε β σ δ N h = 1 →
        ηL * N ^ ((1 - δ) / 2) * SL = g → ηH * N ^ ((δ - 1) / 2) * SH = g →
        N = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧ g = spilloverDTC_gstar ηL ηH δ S N) ∧
      0 < spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) ∧
      Tendsto (fun t => Real.exp (-(ρ + θ * spilloverDTC_gstar ηL ηH δ S
          (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) * t) *
        Real.exp (spilloverDTC_gstar ηL ηH δ S (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) * t))
        atTop (𝓝 0) := by
  refine ⟨fun N SL SH g hN hsum hclear hgL hgH => ?_, ?_, proposition_15_6_tvc hcond⟩
  · have := proposition_15_6 hηL hηH hγ hh hβ hσ hds hN hsum hclear hgL hgH
    exact ⟨this.1, this.2.2.2⟩
  · exact (proposition_15_6_exists hηL hηH hS
      (spilloverDTC_Nstar_pos (div_pos hηH hηL) hγ hh)).2.2.2.2.2

end SpilloverBGP

section SpilloverScientists

/-- `η N*^{δ−1} = η^{(1−σ)/(1−δσ)} C` with `C = γ^{−ε(1−δ)/(1−δσ)} h^{−(σ−1)(1−δ)/(1−δσ)}`. -/
theorem spilloverDTC_eta_Nstar {η γ ε σ δ h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h)
    (hds : δ * σ ≠ 1) :
    η * spilloverDTC_Nstar η γ ε σ δ h ^ (δ - 1) =
      η ^ ((1 - σ) / (1 - δ * σ)) *
        (γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ))) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hN := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_Nstar at hN ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, Exercise 15.11, MS p. 605: if `1 < σ` and `δσ < 1`, the number of BGP scientists in
`H`-augmenting research, `S_H*`, is strictly increasing in `η_H`. -/
theorem exercise_15_11_mono {ηL γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hγ : 0 < γ) (hh : 0 < h)
    (hS : 0 < S) (hσ1 : 1 < σ) (hds : δ * σ < 1) :
    StrictMonoOn (fun ηH => spilloverDTC_SHstar ηL ηH δ S
      (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have e : ∀ x, 0 < x → spilloverDTC_SHstar ηL x δ S (spilloverDTC_Nstar (x / ηL) γ ε σ δ h) =
      S / (1 + (x / ηL) ^ ((1 - σ) / (1 - δ * σ)) *
        (γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)))) := by
    intro x hx
    unfold spilloverDTC_SHstar
    rw [spilloverDTC_eta_Nstar (div_pos hx hηL) hγ hh hds.ne]
  simp only
  rw [e a ha, e b hb]
  have hC : 0 < γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
    positivity
  have hexp : (1 - σ) / (1 - δ * σ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hlt : (b / ηL) ^ ((1 - σ) / (1 - δ * σ)) < (a / ηL) ^ ((1 - σ) / (1 - δ * σ)) :=
    Real.rpow_lt_rpow_of_neg (div_pos ha hηL) (div_lt_div_of_pos_right hab hηL) hexp
  apply div_lt_div_of_pos_left hS (by positivity)
  nlinarith

/-- Acemoglu, Exercise 15.11, MS p. 605: if `σ < 1` (and `δσ < 1`), `S_H*` is strictly
decreasing in `η_H`. -/
theorem exercise_15_11_anti {ηL γ ε σ δ S h : ℝ} (hηL : 0 < ηL) (hγ : 0 < γ) (hh : 0 < h)
    (hS : 0 < S) (hσ1 : σ < 1) (hds : δ * σ < 1) :
    StrictAntiOn (fun ηH => spilloverDTC_SHstar ηL ηH δ S
      (spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h)) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have e : ∀ x, 0 < x → spilloverDTC_SHstar ηL x δ S (spilloverDTC_Nstar (x / ηL) γ ε σ δ h) =
      S / (1 + (x / ηL) ^ ((1 - σ) / (1 - δ * σ)) *
        (γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)))) := by
    intro x hx
    unfold spilloverDTC_SHstar
    rw [spilloverDTC_eta_Nstar (div_pos hx hηL) hγ hh hds.ne]
  simp only
  rw [e a ha, e b hb]
  have hC : 0 < γ ^ (-(ε * (1 - δ)) / (1 - δ * σ)) * h ^ (-((σ - 1) * (1 - δ)) / (1 - δ * σ)) := by
    positivity
  have hexp : 0 < (1 - σ) / (1 - δ * σ) := div_pos (by linarith) (by linarith)
  have hlt : (a / ηL) ^ ((1 - σ) / (1 - δ * σ)) < (b / ηL) ^ ((1 - σ) / (1 - δ * σ)) :=
    Real.rpow_lt_rpow (div_pos ha hηL).le (div_lt_div_of_pos_right hab hηL) hexp
  apply div_lt_div_of_pos_left hS (by positivity)
  nlinarith

end SpilloverScientists

section SpilloverBias

/-- `η N^δ π_H/π_L = η γ^{ε/σ} h^{(σ−1)/σ} N^{δ − 1/σ}` as a function of `N > 0`. -/
theorem spilloverDTC_clearing_pow {η γ ε β σ δ N h : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_clearing η γ ε β σ δ N h =
      η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ) := by
  unfold spilloverDTC_clearing
  rw [spilloverDTC_relProfit_eq hγ hN hh hβ hσ, show δ - 1 / σ = δ + -1 / σ by ring,
    Real.rpow_add hN]
  ring

/-- Acemoglu, Exercise 15.12(2), MS p. 605: the derivative of `η N^δ V_H/V_L` (that is,
`N_H^δ V_H/(N_L^δ V_L)` up to the constant `η`) with respect to `N = N_H/N_L` is
`c(δ − 1/σ)N^{δ−1/σ−1}`, which is negative iff `δσ < 1` (for `σ > 0`). -/
theorem exercise_15_12_2 {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ) :
    HasDerivAt (fun x => spilloverDTC_clearing η γ ε β σ δ x h)
        (η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1))) N ∧
      (η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1)) < 0 ↔
        δ * σ < 1) := by
  constructor
  · have hd : HasDerivAt (fun x => η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * x ^ (δ - 1 / σ))
        (η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1))) N :=
      (Real.hasDerivAt_rpow_const (Or.inl hN.ne')).const_mul _
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hN] with x hx
    exact spilloverDTC_clearing_pow hγ hx hh hβ hσ.ne'
  · have hc : 0 < η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ - 1) := by positivity
    have key : δ - 1 / σ < 0 ↔ δ * σ < 1 := by
      rw [sub_neg, lt_div_iff₀ hσ]
    rw [← key]
    constructor
    · intro hlt
      by_contra hc'
      push Not at hc'
      have : 0 ≤ η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) * N ^ (δ - 1 / σ - 1)) := by
        have := mul_nonneg hc.le hc'
        linarith [show η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) *
          N ^ (δ - 1 / σ - 1)) = η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ - 1) *
          (δ - 1 / σ) by ring]
      linarith
    · intro hlt
      have := mul_neg_of_pos_of_neg hc hlt
      linarith [show η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * ((δ - 1 / σ) *
        N ^ (δ - 1 / σ - 1)) = η * γ ^ (ε / σ) * h ^ ((σ - 1) / σ) * N ^ (δ - 1 / σ - 1) *
        (δ - 1 / σ) by ring]

/-- The relative wage at the technology induced by `h'`, evaluated at factor ratio `x`:
`ω(N*(h'), x) = η^{(σ−1)/(1−δσ)} γ^{(1−δ)ε/(1−δσ)} h'^{(σ−1)²/(σ(1−δσ))} x^{−1/σ}`. -/
theorem spilloverDTC_relWage_Nstar {η γ ε β σ δ h' x : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hh' : 0 < h') (hx : 0 < x) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h') x =
      η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) *
        h' ^ ((σ - 1) ^ 2 / (σ * (1 - δ * σ))) * x ^ (-1 / σ) := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh'
  rw [spilloverDTC_relWage_eq hγ hS hx hβ hσ]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  unfold spilloverDTC_Nstar at hS ⊢
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, §15.2 and §15.4, MS pp. 569, 588: **weak equilibrium (relative) bias**: a rise in
`H/L` from `h₁` to `h₂` induces a change in BGP technology that raises the relative marginal
product of `H` at every factor ratio `x`. -/
def spilloverDTC_WeakBias (η γ ε β σ δ : ℝ) : Prop :=
  ∀ h₁ h₂ x, 0 < h₁ → h₁ < h₂ → 0 < x →
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₁) x ≤
      spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₂) x

/-- Acemoglu, §15.2 and §15.4, MS pp. 569, 589: **strong equilibrium (relative) bias**: the
long-run relative wage `ω*` is strictly increasing in `H/L`. -/
def spilloverDTC_StrongBias (η γ ε σ δ : ℝ) : Prop :=
  StrictMonoOn (fun h => spilloverDTC_omegaStar η γ ε σ δ h) (Ioi 0)

/-- Acemoglu, Proposition 15.8, MS p. 588, **corrected** (Exercise 15.13): with `σ > 0` and
`δσ < 1` there is weak equilibrium bias, strictly so (`ω(N*(h₁), x) < ω(N*(h₂), x)`) when
`σ ≠ 1`. The hypothesis `δσ < 1` (`σ < 1/δ`) is missing in the book. -/
theorem proposition_15_8 {η γ ε β σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) :
    spilloverDTC_WeakBias η γ ε β σ δ ∧
      (σ ≠ 1 → ∀ h₁ h₂ x, 0 < h₁ → h₁ < h₂ → 0 < x →
        spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₁) x <
          spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ δ h₂) x) := by
  have he : 0 ≤ (σ - 1) ^ 2 / (σ * (1 - δ * σ)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hσ.le (by linarith))
  constructor
  · intro h₁ h₂ x h1 h12 hx
    rw [spilloverDTC_relWage_Nstar hη hγ h1 hx hβ hσ.ne' hds.ne,
      spilloverDTC_relWage_Nstar hη hγ (h1.trans h12) hx hβ hσ.ne' hds.ne]
    have := Real.rpow_le_rpow h1.le h12.le he
    have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
    have hX : 0 < x ^ (-1 / σ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hA.le) hX.le
  · intro hσ1 h₁ h₂ x h1 h12 hx
    rw [spilloverDTC_relWage_Nstar hη hγ h1 hx hβ hσ.ne' hds.ne,
      spilloverDTC_relWage_Nstar hη hγ (h1.trans h12) hx hβ hσ.ne' hds.ne]
    have he' : 0 < (σ - 1) ^ 2 / (σ * (1 - δ * σ)) :=
      div_pos (by positivity [sub_ne_zero.2 hσ1]) (mul_pos hσ (by linarith))
    have := Real.rpow_lt_rpow h1.le h12 he'
    have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
    have hX : 0 < x ^ (-1 / σ) := by positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left this hA) hX

/-- Acemoglu, Exercise 15.13, MS p. 605: prove Proposition 15.8 (see `proposition_15_8`). -/
theorem exercise_15_13 {η γ ε β σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) : spilloverDTC_WeakBias η γ ε β σ δ :=
  (proposition_15_8 hη hγ hβ hσ hds).1

/-- `2^e < 1` for `e < 0`. -/
theorem spilloverDTC_two_rpow_lt_one {e : ℝ} (he : e < 0) : (2 : ℝ) ^ e < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he

/-- Acemoglu, Proposition 15.8, MS p. 588, **printed version false**: "there is always weak
equilibrium bias" fails at `δ = 0.9`, `σ = 1.5` (`ε = 2`, `β = 1/2`, `η = γ = 1`), where
`δσ = 1.35 > 1`: raising `H/L` from `1` to `2` lowers the relative marginal product of `H` at the
factor ratio `1`. -/
theorem proposition_15_8_printed_false :
    ¬ ∀ η γ ε β σ δ : ℝ, 0 < η → 0 < γ → 0 < β → β < 1 → σ = 1 + (ε - 1) * β → δ ≤ 1 →
      spilloverDTC_WeakBias η γ ε β σ δ := by
  intro H
  have h := H 1 1 2 (1 / 2) (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 2 1 one_pos (by norm_num) one_pos
  rw [spilloverDTC_relWage_Nstar one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num),
    spilloverDTC_relWage_Nstar one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num)] at h
  simp only [Real.one_rpow, one_mul, mul_one] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 1) ^ 2 / (3 / 2 * (1 - 9 / 10 * (3 / 2)))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

/-- Acemoglu, Proposition 15.9, MS p. 589, **corrected**: if `2 − δ < σ` and `δσ < 1` there is
strong equilibrium bias. The hypothesis `δσ < 1` is missing in the book. -/
theorem proposition_15_9 {η γ ε σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hds : δ * σ < 1)
    (hσ : 2 - δ < σ) : spilloverDTC_StrongBias η γ ε σ δ := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold spilloverDTC_omegaStar
  have he : 0 < (σ - 2 + δ) / (1 - δ * σ) := div_pos (by linarith) (by linarith)
  have := Real.rpow_lt_rpow ha.le hab he
  have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
  exact mul_lt_mul_of_pos_left this hA

/-- Acemoglu, Proposition 15.9, MS p. 589: conversely, with `δσ < 1` and `σ < 2 − δ` the long-run
relative wage is strictly decreasing in `H/L` (no strong bias). -/
theorem proposition_15_9_converse {η γ ε σ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hds : δ * σ < 1)
    (hσ : σ < 2 - δ) :
    StrictAntiOn (fun h => spilloverDTC_omegaStar η γ ε σ δ h) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold spilloverDTC_omegaStar
  have he : (σ - 2 + δ) / (1 - δ * σ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have := Real.rpow_lt_rpow_of_neg ha hab he
  have hA : 0 < η ^ ((σ - 1) / (1 - δ * σ)) * γ ^ ((1 - δ) * ε / (1 - δ * σ)) := by positivity
  exact mul_lt_mul_of_pos_left this hA

/-- Acemoglu, Proposition 15.9, MS p. 589, **printed version false**: "if `σ > 2 − δ` there is
strong bias" fails at `δ = 0.9`, `σ = 1.5 > 1.1 = 2 − δ` (`η = γ = 1`): `ω*(2) < ω*(1)`. -/
theorem proposition_15_9_printed_false :
    ¬ ∀ η γ ε σ δ : ℝ, 0 < η → 0 < γ → 0 < σ → δ ≤ 1 → 2 - δ < σ →
      spilloverDTC_StrongBias η γ ε σ δ := by
  intro H
  have h := H 1 1 2 (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2)) (by norm_num : (1 : ℝ) < 2)
  simp only [spilloverDTC_omegaStar, Real.one_rpow, one_mul] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 2 + 9 / 10) / (1 - 9 / 10 * (3 / 2))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

/-- Acemoglu, Proposition 15.9, MS p. 589: for `δ = 1` the region `2 − δ < σ < 1/δ` is empty. -/
theorem proposition_15_9_delta_one_empty {σ : ℝ} : ¬ (2 - 1 < σ ∧ 1 * σ < 1) := by
  rintro ⟨h1, h2⟩; linarith

/-- Acemoglu, Proposition 15.9, MS p. 589: with extreme state dependence `δ = 1` and `σ ≠ 1`,
`ω* = η^{(σ−1)/(1−σ)} h^{−1}` is strictly decreasing in `H/L`: there is never strong bias. -/
theorem proposition_15_9_delta_one {η γ ε σ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ : σ ≠ 1) :
    StrictAntiOn (fun h => spilloverDTC_omegaStar η γ ε σ 1 h) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold spilloverDTC_omegaStar
  have h1 : 1 - 1 * σ ≠ 0 := by intro h; apply hσ; linarith
  have he : (σ - 2 + 1) / (1 - 1 * σ) = -1 := by field_simp; ring
  rw [he]
  have := Real.rpow_lt_rpow_of_neg ha hab (by norm_num : (-1 : ℝ) < 0)
  have hA : 0 < η ^ ((σ - 1) / (1 - 1 * σ)) * γ ^ ((1 - 1) * ε / (1 - 1 * σ)) := by positivity
  exact mul_lt_mul_of_pos_left this hA

end SpilloverBias

end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Transitional dynamics with knowledge spillovers (Acemoglu, Proposition 15.7)

Acemoglu, *Introduction to Modern Economic Growth*, §15.4, Proposition 15.7 (MS p. 588) and
Exercise 15.12(1). With `N = N_H/N_L`, the technology-market-clearing ratio
`η N^δ π_H/π_L = (N*/N)^{(1−δσ)/σ}` (`spilloverDTC_clearing_eq`) says which research line is more
profitable. When all scientists work in one line the other stock is constant and the active stock
obeys `Ṅ_H = η_H N_L^{(1−δ)/2} N_H^{(1+δ)/2} S` (or the `L` analogue), an ODE `ẋ = a x^q` with
`a > 0`.

* The scalar ODE `ẋ = a x^q` with `x > 0`: `x` is strictly increasing
  (`spilloverDTC_ode_strictMono`), reaches every level `X > x(0)` in finite time and stays below
  it before (`spilloverDTC_ode_reach`), and tends to infinity (`spilloverDTC_ode_tendsto`).
* Direction of research: with `δσ < 1`, `H`-research is strictly more profitable iff `N < N*`
  (`spilloverDTC_direction_stable`); with `δσ > 1` the comparison is reversed
  (`spilloverDTC_direction_unstable`); free entry in both lines forces `N = N*`
  (`exercise_15_12_1`).
* **Proposition 15.7** (`σ < 1/δ`): from `N(0) < N*` the bang-bang path with only `H`-research
  reaches `N*` in finite time, with `H`-research the profitable one throughout
  (`proposition_15_7_stable_below`); from `N(0) > N*` the path with only `L`-research reaches `N*`
  in finite time (`proposition_15_7_stable_above`). The book's second case has the inequality
  reversed (`proposition_15_7_printed_false`).
* **Proposition 15.7** (`σ > 1/δ`): from `N(0) > N*`, `H`-research stays the profitable line and
  `N → ∞` (`proposition_15_7_unstable_above`); from `N(0) < N*`, `L`-research stays profitable and
  `N → 0` (`proposition_15_7_unstable_below`).

What is formalised is the bang-bang path consistent at every date with the comparison of the
two free-entry conditions at constant BGP interest rates (values proportional to flow profits);
the uniqueness of the full equilibrium path with time-varying values is not formalised.
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set

section SpilloverODE

/-- The solution of `ẋ = a x^q` (`a > 0`, `x > 0`) is strictly increasing on `[0, ∞)`. -/
theorem spilloverDTC_ode_strictMono {f : ℝ → ℝ} {a q : ℝ} (ha : 0 < a)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hf : ∀ t, 0 ≤ t → HasDerivAt f (a * f t ^ q) t) :
    StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
  rw [interior_Ici] at ht
  rw [(hf t (le_of_lt ht)).deriv]
  have := hpos t (le_of_lt ht)
  positivity

/-- `x^q ≥ min(x₀^q, M^q)` for `x ∈ [x₀, M]`, `x₀ > 0`. -/
theorem spilloverDTC_rpow_ge_min {x x0 M q : ℝ} (hx0 : 0 < x0) (h1 : x0 ≤ x) (h2 : x ≤ M) :
    min (x0 ^ q) (M ^ q) ≤ x ^ q := by
  rcases le_total 0 q with hq | hq
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hx0.le h1 hq)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hx0.trans_le h1) h2 hq)

/-- The solution of `ẋ = a x^q` reaches every level `X > x(0)` in finite time `T > 0`, staying
below `X` on `[0, T)`. -/
theorem spilloverDTC_ode_reach {f : ℝ → ℝ} {a q X : ℝ} (ha : 0 < a)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hf : ∀ t, 0 ≤ t → HasDerivAt f (a * f t ^ q) t)
    (hX : f 0 < X) : ∃ T, 0 < T ∧ f T = X ∧ ∀ t ∈ Ico 0 T, f t < X := by
  have hmono := spilloverDTC_ode_strictMono ha hpos hf
  have hf0 : 0 < f 0 := hpos 0 le_rfl
  have hcont : ContinuousOn f (Ici 0) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  set c := a * min (f 0 ^ q) (X ^ q) with hc
  have hcpos : 0 < c := by
    have : 0 < min (f 0 ^ q) (X ^ q) := lt_min (by positivity) (by positivity [hf0.trans hX])
    positivity
  set T0 := (X - f 0) / c with hT0
  have hT0pos : 0 < T0 := div_pos (by linarith) hcpos
  -- some time in `[0, T0]` has `X ≤ f t`
  have hex : ∃ t ∈ Icc 0 T0, X ≤ f t := by
    by_contra hne
    push Not at hne
    have hlow : c * (T0 - 0) ≤ f T0 - f 0 := by
      refine (convex_Icc 0 T0).mul_sub_le_image_sub_of_le_deriv (hcont.mono Icc_subset_Ici_self)
        (fun t ht => ?_) (fun t ht => ?_) 0 (left_mem_Icc.2 hT0pos.le) T0
        (right_mem_Icc.2 hT0pos.le) hT0pos.le
      · rw [interior_Icc] at ht
        exact (hf t ht.1.le).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [(hf t ht.1.le).deriv]
        have h1 : f 0 ≤ f t := hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (le_of_lt ht.1) ht.1.le
        have h2 : f t ≤ X := (hne t ⟨ht.1.le, ht.2.le⟩).le
        exact mul_le_mul_of_nonneg_left (spilloverDTC_rpow_ge_min hf0 h1 h2) ha.le
    have : c * T0 = X - f 0 := by rw [hT0]; field_simp
    have := hne T0 (right_mem_Icc.2 hT0pos.le)
    linarith
  set A := Icc 0 T0 ∩ f ⁻¹' Ici X with hA
  have hAclosed : IsClosed A :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, hft⟩ := hex
    exact ⟨t, ht, hft⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf A with hTdef
  have hTA : T ∈ A := hAclosed.csInf_mem hAne hAbdd
  have hbelow : ∀ t ∈ Ico 0 T, f t < X := by
    intro t ht
    by_contra hge
    push Not at hge
    have htA : t ∈ A := ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hge⟩
    have := csInf_le hAbdd htA
    linarith [ht.2]
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hTA.1.1 with h | h
    · have : f T = f 0 := by rw [← h]
      have := hTA.2
      simp only [Set.mem_preimage, Set.mem_Ici] at this
      linarith
    · exact h
  refine ⟨T, hTpos, ?_, hbelow⟩
  have hge : X ≤ f T := hTA.2
  rcases eq_or_lt_of_le hge with h | h
  · exact h.symm
  · exfalso
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hTpos.le (hcont.mono Icc_subset_Ici_self)
      ⟨hX.le, h.le⟩
    rcases eq_or_lt_of_le hs.2 with hsT | hsT
    · rw [hsT] at hfs; linarith
    · have := hbelow s ⟨hs.1, hsT⟩; linarith

/-- The solution of `ẋ = a x^q` (`a > 0`, `x > 0` on `[0, ∞)`) tends to infinity. -/
theorem spilloverDTC_ode_tendsto {f : ℝ → ℝ} {a q : ℝ} (ha : 0 < a)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hf : ∀ t, 0 ≤ t → HasDerivAt f (a * f t ^ q) t) :
    Tendsto f atTop atTop := by
  have hmono := spilloverDTC_ode_strictMono ha hpos hf
  refine tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨T, hT, hfT, -⟩ := spilloverDTC_ode_reach (X := max b (f 0) + 1) ha hpos hf
    (by linarith [le_max_right b (f 0)])
  refine ⟨T, fun t ht => ?_⟩
  have := hmono.monotoneOn (mem_Ici.2 hT.le) (mem_Ici.2 (hT.le.trans ht)) ht
  linarith [le_max_left b (f 0)]

end SpilloverODE

section SpilloverDirection

/-- Acemoglu, Proposition 15.7 and Exercise 15.12(1), MS pp. 588, 605: with `σ > 0` and `δσ < 1`,
`η_H N_H^δ π_H > η_L N_L^δ π_L` (ratio `> 1`) iff `N < N*`, and `< 1` iff `N > N*`: research is
directed at the relatively scarce technology. -/
theorem spilloverDTC_direction_stable {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hN : 0 < N) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ) (hds : δ * σ < 1) :
    (N < spilloverDTC_Nstar η γ ε σ δ h → 1 < spilloverDTC_clearing η γ ε β σ δ N h) ∧
      (spilloverDTC_Nstar η γ ε σ δ h < N → spilloverDTC_clearing η γ ε β σ δ N h < 1) := by
  rw [spilloverDTC_clearing_eq hη hγ hN hh hβ hσ.ne' hds.ne]
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  have he : 0 < (1 - δ * σ) / σ := div_pos (by linarith) hσ
  refine ⟨fun hlt => Real.one_lt_rpow ((one_lt_div hN).2 hlt) he, fun hlt => ?_⟩
  exact Real.rpow_lt_one (by positivity) ((div_lt_one hN).2 hlt) he

/-- Acemoglu, Proposition 15.7 and Exercise 15.12(1), MS pp. 588, 605: with `σ > 0` and `δσ > 1`
the comparison is reversed: `H`-research is strictly more profitable iff `N > N*`: research is
directed at the relatively abundant technology. -/
theorem spilloverDTC_direction_unstable {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hN : 0 < N) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ) (hds : 1 < δ * σ) :
    (spilloverDTC_Nstar η γ ε σ δ h < N → 1 < spilloverDTC_clearing η γ ε β σ δ N h) ∧
      (N < spilloverDTC_Nstar η γ ε σ δ h → spilloverDTC_clearing η γ ε β σ δ N h < 1) := by
  rw [spilloverDTC_clearing_eq hη hγ hN hh hβ hσ.ne' hds.ne']
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  have he : (1 - δ * σ) / σ < 0 := div_neg_of_neg_of_pos (by linarith) hσ
  refine ⟨fun hlt => Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by positivity)
    ((div_lt_one hN).2 hlt) he, fun hlt => ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div hN).2 hlt) he

/-- Acemoglu, Exercise 15.12(1), MS p. 605: when (15.37) fails, the two free-entry conditions
cannot both hold with equality: `η_H N_H^δ π_H ≠ η_L N_L^δ π_L` whenever `N ≠ N*` (`δσ ≠ 1`). -/
theorem exercise_15_12_1 {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1)
    (hne : N ≠ spilloverDTC_Nstar η γ ε σ δ h) :
    spilloverDTC_clearing η γ ε β σ δ N h ≠ 1 :=
  fun h1 => hne ((equation_15_37 hη hγ hN hh hβ hσ hds).1 h1)

end SpilloverDirection

section SpilloverProp157

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ < 1/δ`, `N_H(0)/N_L(0) < N*`: with all
scientists in `H`-research (`S_H = S`, `S_L = 0`, so `N_L ≡ N_L(0)`) and
`Ṅ_H = η_H N_L^{(1−δ)/2} N_H^{(1+δ)/2} S`, the ratio `N_H/N_L` reaches `N*` at a finite date `T`;
before `T` it is below `N*` and `H`-research is strictly the more profitable line, so this
allocation is consistent with free entry. -/
theorem proposition_15_7_stable_below {ηL ηH γ ε β σ δ h S NL0 : ℝ} {NH : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) (hS : 0 < S) (hNL0 : 0 < NL0) (hpos : ∀ t, 0 ≤ t → 0 < NH t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NH (ηH * NL0 ^ ((1 - δ) / 2) * NH t ^ ((1 + δ) / 2) * S) t)
    (h0 : NH 0 / NL0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) :
    ∃ T, 0 < T ∧ NH T / NL0 = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
      ∀ t ∈ Ico 0 T, NH t / NL0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
        1 < spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH t / NL0) h := by
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NH ((ηH * NL0 ^ ((1 - δ) / 2) * S) * NH t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  obtain ⟨T, hT, hfT, hbelow⟩ := spilloverDTC_ode_reach
    (X := spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h * NL0) (by positivity) hpos hode'
    ((div_lt_iff₀ hNL0).1 h0)
  refine ⟨T, hT, by rw [hfT]; field_simp, fun t ht => ?_⟩
  have hlt : NH t / NL0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h :=
    (div_lt_iff₀ hNL0).2 (hbelow t ht)
  exact ⟨hlt, (spilloverDTC_direction_stable (div_pos hηH hηL) hγ
    (div_pos (hpos t ht.1) hNL0) hh hβ hσ hds).1 hlt⟩

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ < 1/δ`, `N_H(0)/N_L(0) > N*` (**corrected**:
the book prints `<` here): with all scientists in `L`-research (`N_H ≡ N_H(0)`) and
`Ṅ_L = η_L N_L^{(1+δ)/2} N_H^{(1−δ)/2} S`, the ratio `N_H/N_L` falls to `N*` at a finite date
`T`; before `T` it is above `N*` and `L`-research is strictly the more profitable line. -/
theorem proposition_15_7_stable_above {ηL ηH γ ε β σ δ h S NH0 : ℝ} {NL : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) (hS : 0 < S) (hNH0 : 0 < NH0) (hpos : ∀ t, 0 ≤ t → 0 < NL t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NL (ηL * NL t ^ ((1 + δ) / 2) * NH0 ^ ((1 - δ) / 2) * S) t)
    (h0 : spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH0 / NL 0) :
    ∃ T, 0 < T ∧ NH0 / NL T = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
      ∀ t ∈ Ico 0 T, spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH0 / NL t ∧
        spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH0 / NL t) h < 1 := by
  have hNs := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) (div_pos hηH hηL) hγ hh
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NL ((ηL * NH0 ^ ((1 - δ) / 2) * S) * NL t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  have hL0 := hpos 0 le_rfl
  obtain ⟨T, hT, hfT, hbelow⟩ := spilloverDTC_ode_reach
    (X := NH0 / spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) (by positivity) hpos hode'
    (by rw [lt_div_iff₀ hNs]; rw [lt_div_iff₀ hL0] at h0; linarith)
  refine ⟨T, hT, by rw [hfT]; field_simp, fun t ht => ?_⟩
  have hLt := hpos t ht.1
  have hlt : spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH0 / NL t := by
    have := hbelow t ht
    rw [lt_div_iff₀ hNs] at this
    rw [lt_div_iff₀ hLt]; linarith
  exact ⟨hlt, (spilloverDTC_direction_stable (div_pos hηH hηL) hγ (div_pos hNH0 hLt) hh hβ hσ
    hds).2 hlt⟩

/-- Acemoglu, Proposition 15.7, MS p. 588, **printed second case refuted**: the book says that if
`N_H(0)/N_L(0) < N*` then `Z_H = 0` and `Z_L > 0` (research only in the `L` line). With `σ < 1/δ`
this is impossible: below `N*`, `H`-research is strictly more profitable, so free entry rules out
active `L`-research with idle `H`-research (instance `δ = 0`, `σ = 3/2`, `β = 1/2`,
`η = γ = h = 1`, `N = 1/2 < N* = 1`). -/
theorem proposition_15_7_printed_false :
    ¬ ∀ η γ ε β σ δ N h : ℝ, 0 < η → 0 < γ → 0 < N → 0 < h → 0 < β → 0 < σ → δ * σ < 1 →
      N < spilloverDTC_Nstar η γ ε σ δ h → spilloverDTC_clearing η γ ε β σ δ N h ≤ 1 := by
  intro H
  have hS : spilloverDTC_Nstar 1 1 2 (3 / 2) 0 1 = 1 := by simp [spilloverDTC_Nstar]
  have h1 := H 1 1 2 (1 / 2) (3 / 2) 0 (1 / 2) 1 one_pos one_pos (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by rw [hS]; norm_num)
  have h2 := (spilloverDTC_direction_stable (η := 1) (γ := 1) (ε := 2) (β := 1 / 2) (σ := 3 / 2)
    (δ := 0) (N := 1 / 2) (h := 1) one_pos one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num)).1 (by rw [hS]; norm_num)
  linarith

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ > 1/δ`, `N_H(0)/N_L(0) > N*`: along the path
with only `H`-research, `N_H/N_L` stays above `N*`, `H`-research stays strictly the more
profitable line, and `N_H/N_L → ∞`. -/
theorem proposition_15_7_unstable_above {ηL ηH γ ε β σ δ h S NL0 : ℝ} {NH : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : 1 < δ * σ) (hS : 0 < S) (hNL0 : 0 < NL0) (hpos : ∀ t, 0 ≤ t → 0 < NH t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NH (ηH * NL0 ^ ((1 - δ) / 2) * NH t ^ ((1 + δ) / 2) * S) t)
    (h0 : spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH 0 / NL0) :
    (∀ t, 0 ≤ t → spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH t / NL0 ∧
        1 < spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH t / NL0) h) ∧
      Tendsto (fun t => NH t / NL0) atTop atTop := by
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NH ((ηH * NL0 ^ ((1 - δ) / 2) * S) * NH t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  have hmono := spilloverDTC_ode_strictMono (by positivity) hpos hode'
  refine ⟨fun t ht => ?_, (spilloverDTC_ode_tendsto (by positivity) hpos hode').atTop_div_const
    hNL0⟩
  have hge : NH 0 / NL0 ≤ NH t / NL0 :=
    div_le_div_of_nonneg_right (hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht) hNL0.le
  have hlt := h0.trans_le hge
  exact ⟨hlt, (spilloverDTC_direction_unstable (div_pos hηH hηL) hγ (div_pos (hpos t ht) hNL0) hh
    hβ hσ hds).1 hlt⟩

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ > 1/δ`, `N_H(0)/N_L(0) < N*`: along the path
with only `L`-research, `N_H/N_L` stays below `N*`, `L`-research stays strictly the more
profitable line, and `N_H/N_L → 0`. -/
theorem proposition_15_7_unstable_below {ηL ηH γ ε β σ δ h S NH0 : ℝ} {NL : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : 1 < δ * σ) (hS : 0 < S) (hNH0 : 0 < NH0) (hpos : ∀ t, 0 ≤ t → 0 < NL t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NL (ηL * NL t ^ ((1 + δ) / 2) * NH0 ^ ((1 - δ) / 2) * S) t)
    (h0 : NH0 / NL 0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) :
    (∀ t, 0 ≤ t → NH0 / NL t < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
        spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH0 / NL t) h < 1) ∧
      Tendsto (fun t => NH0 / NL t) atTop (𝓝 0) := by
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NL ((ηL * NH0 ^ ((1 - δ) / 2) * S) * NL t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  have hmono := spilloverDTC_ode_strictMono (by positivity) hpos hode'
  refine ⟨fun t ht => ?_,
    (spilloverDTC_ode_tendsto (by positivity) hpos hode').const_div_atTop NH0⟩
  have hle : NH0 / NL t ≤ NH0 / NL 0 :=
    div_le_div_of_nonneg_left hNH0.le (hpos 0 le_rfl)
      (hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
  have hlt := hle.trans_lt h0
  exact ⟨hlt, (spilloverDTC_direction_unstable (div_pos hηH hηL) hγ (div_pos hNH0 (hpos t ht)) hh
    hβ hσ hds).2 hlt⟩

end SpilloverProp157

end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Directed technical change without scale effects (Acemoglu, §15.5)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.5 (MS pp. 589–590), with
Exercises 15.15–15.17. The innovation possibilities frontier (15.41) is `Ṅ_f = η_f N_f^λ S_f`,
`λ ∈ (0, 1]`, and the number of scientists grows at rate `n`. The relative-technology algebra is
that of §15.4 with `δ` replaced by `λ`, so the results reuse `spilloverDTC_*`.

* (15.42) (**Exercise 15.15**): along a BGP with `S(t) = S₀e^{nt}` the number of varieties grows at
  `n/(1−λ)` (`equation_15_42`, `exercise_15_15`); such a path exists (`semiEndogDTC_bgp_exists`).
  Output, homogeneous of degree one in `(N_L L, N_H H)`, grows at `n/(1−λ) + m` when workers grow
  at `m` and output per worker at `n/(1−λ)` (`semiEndogDTC_output_growth`): the book's "aggregate
  output grows at `n/(1−λ)`" holds only with a constant workforce.
* **Exercise 15.16**: with `λ = 1` the unique solution is
  `N(t) = N(0) exp(ηS₀(e^{nt} − 1)/n)` (`exercise_15_16_solution`, `exercise_15_16_unique`); there
  is no BGP (`exercise_15_16`); `N` grows faster than every exponential
  (`exercise_15_16_superexponential`) but is finite at every date, so the book's "output would reach
  infinity in finite time" is false (`exercise_15_16_printed_false`).
* (15.43)–(15.44) (**Exercise 15.17**): technology market clearing and the relative technology
  (`equation_15_43`, `equation_15_44`, `exercise_15_17`); (15.45) (`equation_15_45`).
* **Proposition 15.10**, corrected: weak bias when `λσ < 1` (`proposition_15_10`), the printed
  version false (`proposition_15_10_printed_false`); **Proposition 15.11**, corrected: strong bias
  when `2 − λ < σ < 1/λ` (`proposition_15_11`), printed version false
  (`proposition_15_11_printed_false`).
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set

section SemiEndogBGP

/-- `t ↦ e^{kt}` has derivative `k e^{kt}`. -/
theorem semiEndogDTC_hasDerivAt_exp_lin (k t : ℝ) :
    HasDerivAt (fun t => Real.exp (k * t)) (k * Real.exp (k * t)) t := by
  have := ((hasDerivAt_id' t).const_mul k).exp
  convert this using 1; ring

/-- `t ↦ N₀ e^{gt}` has derivative `g N₀ e^{gt}`. -/
theorem semiEndogDTC_hasDerivAt_exp (N0 g t : ℝ) :
    HasDerivAt (fun t => N0 * Real.exp (g * t)) (g * (N0 * Real.exp (g * t))) t := by
  have := (semiEndogDTC_hasDerivAt_exp_lin g t).const_mul N0
  convert this using 1; ring

/-- Acemoglu, (15.42), MS p. 590: if `N(t) = N₀e^{gt}` (`N₀ > 0`) solves
`Ṅ = η N^λ S₀e^{nt}` with `λ < 1`, then `g = n/(1 − λ)`. -/
theorem equation_15_42 {η lam S0 n N0 g : ℝ} (hη : 0 < η) (hS0 : 0 < S0) (hN0 : 0 < N0)
    (hlam : lam < 1)
    (hode : ∀ t, HasDerivAt (fun t => N0 * Real.exp (g * t))
      (η * (N0 * Real.exp (g * t)) ^ lam * (S0 * Real.exp (n * t))) t) :
    g = n / (1 - lam) := by
  have key : ∀ t, g * (N0 * Real.exp (g * t)) =
      η * N0 ^ lam * S0 * Real.exp ((lam * g + n) * t) := by
    intro t
    rw [(semiEndogDTC_hasDerivAt_exp N0 g t).unique (hode t), Real.mul_rpow hN0.le
      (Real.exp_pos _).le, ← Real.exp_mul, add_mul, Real.exp_add]
    ring_nf
  have h0 := key 0
  have h1 := key 1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have hc : 0 < η * N0 ^ lam * S0 := by positivity
  have he : Real.exp g = Real.exp (lam * g + n) := by
    have : (η * N0 ^ lam * S0) * Real.exp g = (η * N0 ^ lam * S0) * Real.exp (lam * g + n) := by
      rw [← h1, ← h0]; ring
    exact mul_left_cancel₀ hc.ne' this
  have := Real.exp_injective he
  have h1l : (1 - lam) ≠ 0 := by linarith
  field_simp
  linarith

/-- Acemoglu, Exercise 15.15, MS p. 605: derive (15.42) (see `equation_15_42`). -/
theorem exercise_15_15 {η lam S0 n N0 g : ℝ} (hη : 0 < η) (hS0 : 0 < S0) (hN0 : 0 < N0)
    (hlam : lam < 1)
    (hode : ∀ t, HasDerivAt (fun t => N0 * Real.exp (g * t))
      (η * (N0 * Real.exp (g * t)) ^ lam * (S0 * Real.exp (n * t))) t) :
    g = n / (1 - lam) :=
  equation_15_42 hη hS0 hN0 hlam hode

/-- Acemoglu, (15.42), MS p. 590: the BGP exists: with `g = n/(1−λ) > 0` and
`N₀ = (ηS₀/g)^{1/(1−λ)}`, `N(t) = N₀e^{gt}` solves `Ṅ = ηN^λS₀e^{nt}`. -/
theorem semiEndogDTC_bgp_exists {η lam S0 n : ℝ} (hη : 0 < η) (hS0 : 0 < S0) (hn : 0 < n)
    (hlam : lam < 1) :
    ∀ t, HasDerivAt (fun t => (η * S0 / (n / (1 - lam))) ^ (1 / (1 - lam)) *
        Real.exp (n / (1 - lam) * t))
      (η * ((η * S0 / (n / (1 - lam))) ^ (1 / (1 - lam)) *
        Real.exp (n / (1 - lam) * t)) ^ lam * (S0 * Real.exp (n * t))) t := by
  intro t
  have h1l : 0 < 1 - lam := by linarith
  set g := n / (1 - lam) with hg
  have hgpos : 0 < g := div_pos hn h1l
  set N0 := (η * S0 / g) ^ (1 / (1 - lam)) with hN0
  have hN0pos : 0 < N0 := by positivity
  have hpow : N0 ^ (1 - lam) = η * S0 / g := by
    rw [hN0, ← Real.rpow_mul (by positivity), one_div_mul_cancel h1l.ne', Real.rpow_one]
  have hlev : g * N0 = η * N0 ^ lam * S0 := by
    have : N0 = N0 ^ lam * N0 ^ (1 - lam) := by
      rw [← Real.rpow_add hN0pos]; simp
    rw [hpow] at this
    calc g * N0 = g * (N0 ^ lam * (η * S0 / g)) := by rw [← this]
      _ = _ := by field_simp
  have hexp : g = lam * g + n := by rw [hg]; field_simp; ring
  convert semiEndogDTC_hasDerivAt_exp N0 g t using 1
  rw [Real.mul_rpow hN0pos.le (Real.exp_pos _).le, ← Real.exp_mul]
  calc η * (N0 ^ lam * Real.exp (g * t * lam)) * (S0 * Real.exp (n * t))
      = η * N0 ^ lam * S0 * Real.exp ((lam * g + n) * t) := by
        rw [add_mul, Real.exp_add]; ring_nf
    _ = g * (N0 * Real.exp (g * t)) := by rw [← hexp, ← hlev]; ring

/-- Acemoglu, (15.42), MS p. 590: output `Y = F(N_L L, N_H H)` with `F` homogeneous of degree one.
If both technologies grow at `g` and both kinds of workers at `m`, output grows at `g + m` and
output per worker at `g`. With `g = n/(1−λ)`: aggregate output grows at `n/(1−λ) + m`, which is
`n/(1−λ)` only for a constant workforce (`m = 0`); income per worker grows at `n/(1−λ)`. -/
theorem semiEndogDTC_output_growth {F : ℝ → ℝ → ℝ}
    (hF : ∀ c x y, 0 < c → F (c * x) (c * y) = c * F x y) {NL0 NH0 L0 H0 g m : ℝ}
    (hL0 : 0 < L0) (t : ℝ) :
    F (NL0 * Real.exp (g * t) * (L0 * Real.exp (m * t)))
        (NH0 * Real.exp (g * t) * (H0 * Real.exp (m * t))) =
      Real.exp ((g + m) * t) * F (NL0 * L0) (NH0 * H0) ∧
      F (NL0 * Real.exp (g * t) * (L0 * Real.exp (m * t)))
          (NH0 * Real.exp (g * t) * (H0 * Real.exp (m * t))) / (L0 * Real.exp (m * t)) =
        Real.exp (g * t) * (F (NL0 * L0) (NH0 * H0) / L0) := by
  have e : ∀ X Z : ℝ, X * Real.exp (g * t) * (Z * Real.exp (m * t)) =
      Real.exp ((g + m) * t) * (X * Z) := by
    intro X Z; rw [add_mul, Real.exp_add]; ring
  rw [e, e, hF _ _ _ (Real.exp_pos _)]
  refine ⟨rfl, ?_⟩
  rw [add_mul, Real.exp_add]
  field_simp

end SemiEndogBGP

section SemiEndogLambdaOne

/-- Acemoglu, Exercise 15.16, MS p. 605: with `λ = 1`, `N(t) = N₀ exp(ηS₀(e^{nt} − 1)/n)` solves
`Ṅ = η N S₀ e^{nt}` (`n ≠ 0`). -/
theorem exercise_15_16_solution {η S0 n N0 : ℝ} (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n))
      (η * (N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n)) * (S0 * Real.exp (n * t))) t := by
  have h2 := ((((semiEndogDTC_hasDerivAt_exp_lin n t).sub_const 1).const_mul
    (η * S0)).div_const n).exp.const_mul N0
  convert h2 using 1
  field_simp

/-- Acemoglu, Exercise 15.16, MS p. 605: the solution of `Ṅ = η N S₀ e^{nt}` with `N(0) = N₀` is
unique: it is `N₀ exp(ηS₀(e^{nt} − 1)/n)`. -/
theorem exercise_15_16_unique {η S0 n : ℝ} {N : ℝ → ℝ} (hn : n ≠ 0)
    (hode : ∀ t, HasDerivAt N (η * N t * (S0 * Real.exp (n * t))) t) (t : ℝ) :
    N t = N 0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) := by
  set E : ℝ → ℝ := fun t => Real.exp (-(η * S0 * (Real.exp (n * t) - 1) / n)) with hE
  have hEd : ∀ t, HasDerivAt E (-(η * S0 * Real.exp (n * t)) * E t) t := by
    intro t
    have := (((((semiEndogDTC_hasDerivAt_exp_lin n t).sub_const 1).const_mul
      (η * S0)).div_const n).neg).exp
    convert this using 1
    simp only [hE, Pi.neg_apply]
    field_simp
  have hM : ∀ t, HasDerivAt (fun t => N t * E t) 0 t := by
    intro t
    convert (hode t).mul (hEd t) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hM t).differentiableAt) (fun t => (hM t).deriv) t 0
  simp only [hE, mul_zero, Real.exp_zero, sub_self, zero_div, neg_zero, mul_one] at hconst
  have hpos : 0 < Real.exp (-(η * S0 * (Real.exp (n * t) - 1) / n)) := Real.exp_pos _
  calc N t = N t * Real.exp (-(η * S0 * (Real.exp (n * t) - 1) / n)) *
        Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) := by
          rw [mul_assoc, ← Real.exp_add]; simp
    _ = _ := by rw [hconst]

/-- Acemoglu, Exercise 15.16, MS p. 605: with `λ = 1` and growing scientists (`n ≠ 0`,
`ηS₀ ≠ 0`) there is no BGP: no exponential path `N₀e^{gt}` (`N₀ ≠ 0`) solves
`Ṅ = η N S₀ e^{nt}`. -/
theorem exercise_15_16 {η S0 n : ℝ} (hn : n ≠ 0) (hηS : η * S0 ≠ 0) :
    ¬ ∃ N0 g : ℝ, N0 ≠ 0 ∧ ∀ t, HasDerivAt (fun t => N0 * Real.exp (g * t))
      (η * (N0 * Real.exp (g * t)) * (S0 * Real.exp (n * t))) t := by
  rintro ⟨N0, g, hN0, hode⟩
  have key : ∀ t, g = η * S0 * Real.exp (n * t) := by
    intro t
    have h := (semiEndogDTC_hasDerivAt_exp N0 g t).unique (hode t)
    have hne : N0 * Real.exp (g * t) ≠ 0 := mul_ne_zero hN0 (Real.exp_pos _).ne'
    have : g * (N0 * Real.exp (g * t)) = (η * S0 * Real.exp (n * t)) * (N0 * Real.exp (g * t)) :=
      by rw [h]; ring
    exact mul_right_cancel₀ hne this
  have h0 := key 0
  have h1 := key 1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have : Real.exp n = 1 := by
    have := h0.symm.trans h1
    have h2 : η * S0 * 1 = η * S0 * Real.exp n := by rw [mul_one]; exact this
    exact (mul_left_cancel₀ hηS h2).symm
  exact hn (by simpa using this)

/-- Acemoglu, §15.5, MS p. 590 and Exercise 15.16: with `λ = 1`, `n > 0`, `ηS₀ > 0`, the stock of
varieties grows faster than any exponential: `N(t)e^{−ct} → ∞` for every `c`. -/
theorem exercise_15_16_superexponential {η S0 n N0 : ℝ} (hn : 0 < n) (hηS : 0 < η * S0)
    (hN0 : 0 < N0) (c : ℝ) :
    Tendsto (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) * Real.exp (-c * t))
      atTop atTop := by
  have hfun : (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n) * Real.exp (-c * t)) =
      fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n - c * t) := by
    funext t; rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [hfun]
  refine Tendsto.const_mul_atTop hN0 (Real.tendsto_exp_atTop.comp ?_)
  set a := η * S0 / n with ha
  have hapos : 0 < a := div_pos hηS hn
  -- lower bound by a quadratic minus a linear term
  have hbound : ∀ t, 0 ≤ t → a * (n * t) ^ 2 / 2 - c * t - a ≤
      η * S0 * (Real.exp (n * t) - 1) / n - c * t := by
    intro t ht
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hn.le ht)
    have : η * S0 * (Real.exp (n * t) - 1) / n = a * (Real.exp (n * t) - 1) := by
      rw [ha]; field_simp
    rw [this]
    nlinarith [mul_nonneg hapos.le (mul_nonneg hn.le ht)]
  refine tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨0, hbound⟩) ?_
  refine tendsto_atTop_atTop.2 fun b => ⟨max 1 ((|b| + |c| + a + 1) * 2 / (a * n ^ 2)),
    fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht2 : (|b| + |c| + a + 1) * 2 / (a * n ^ 2) ≤ t := (le_max_right _ _).trans ht
  have han : 0 < a * n ^ 2 := by positivity
  rw [div_le_iff₀ han] at ht2
  have hb := le_abs_self b
  have hc := neg_abs_le c
  have hct : c * t ≤ |c| * t := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  nlinarith [abs_nonneg b, abs_nonneg c]

/-- Acemoglu, §15.5, MS p. 590, **printed claim false**: "when `λ = 1` … output would reach
infinity in finite time". The solution `N(t) = N₀ exp(ηS₀(e^{nt} − 1)/n)` of `Ṅ = ηNS₀e^{nt}`
is continuous on all of `ℝ`, so it does not tend to infinity at any finite date. -/
theorem exercise_15_16_printed_false {η S0 n N0 : ℝ} (hn : n ≠ 0) :
    ¬ ∃ T : ℝ, Tendsto (fun t => N0 * Real.exp (η * S0 * (Real.exp (n * t) - 1) / n))
      (𝓝[<] T) atTop := by
  rintro ⟨T, hT⟩
  have hc := ((exercise_15_16_solution (η := η) (S0 := S0) (N0 := N0) hn T).continuousAt)
  exact not_tendsto_atTop_of_tendsto_nhds (hc.tendsto.mono_left nhdsWithin_le_nhds) hT

end SemiEndogLambdaOne

section SemiEndogBias

/-- Acemoglu, (15.43), MS p. 590 (Exercise 15.17): when both free-entry conditions
`η_f N_f^λ V_f = w_S` hold, `η_L N_L^λ V_L = η_H N_H^λ V_H`; with `V_f` proportional to `π_f`
this is the technology-market-clearing condition `η N^λ π_H/π_L = 1`. -/
theorem equation_15_43 {ηL ηH lam NL NH VL VH wS : ℝ} (hL : ηL * NL ^ lam * VL = wS)
    (hH : ηH * NH ^ lam * VH = wS) : ηL * NL ^ lam * VL = ηH * NH ^ lam * VH :=
  hL.trans hH.symm

/-- Acemoglu, (15.43)–(15.44), MS p. 590: with relative profits `π_H/π_L` as in §15.3,
`η_L N_L^λ π_L = η_H N_H^λ π_H` holds iff `N_H/N_L = η^{σ/(1−λσ)}γ^{ε/(1−λσ)}h^{(σ−1)/(1−λσ)}`
(for `λσ ≠ 1`). -/
theorem equation_15_44 {ηL ηH γ ε β σ lam NL NH h πL : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hγ : 0 < γ) (hL : 0 < NL) (hH : 0 < NH) (hh : 0 < h) (hπL : 0 < πL) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hls : lam * σ ≠ 1) :
    ηL * NL ^ lam * πL = ηH * NH ^ lam * (πL * spilloverDTC_relProfit γ ε β σ (NH / NL) h) ↔
      NH / NL = spilloverDTC_Nstar (ηH / ηL) γ ε σ lam h := by
  rw [← equation_15_37 (div_pos hηH hηL) hγ (div_pos hH hL) hh hβ hσ hls]
  unfold spilloverDTC_clearing
  rw [Real.div_rpow hH.le hL.le]
  have hNL : 0 < NL ^ lam := by positivity
  constructor
  · intro h1
    field_simp
    exact mul_right_cancel₀ hπL.ne' (by linear_combination -h1)
  · intro h1
    field_simp at h1
    linear_combination (-πL) * h1

/-- Acemoglu, Exercise 15.17, MS p. 605: derive (15.43) and (15.44): free entry in both lines and
`V_H/V_L = π_H/π_L` give the relative technology (15.44). -/
theorem exercise_15_17 {ηL ηH γ ε β σ lam NL NH h VL wS : ℝ} (hηL : 0 < ηL) (hηH : 0 < ηH)
    (hγ : 0 < γ) (hL : 0 < NL) (hH : 0 < NH) (hh : 0 < h) (hVL : 0 < VL) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hls : lam * σ ≠ 1) (hEL : ηL * NL ^ lam * VL = wS)
    (hEH : ηH * NH ^ lam * (VL * spilloverDTC_relProfit γ ε β σ (NH / NL) h) = wS) :
    NH / NL = spilloverDTC_Nstar (ηH / ηL) γ ε σ lam h :=
  (equation_15_44 hηL hηH hγ hL hH hh hVL hβ hσ hls).1 (equation_15_43 hEL hEH)

/-- Acemoglu, (15.45), MS p. 590: the long-run relative wage without scale effects,
`ω* = η^{(σ−1)/(1−λσ)}γ^{(1−λ)ε/(1−λσ)}h^{(σ−2+λ)/(1−λσ)}`. -/
theorem equation_15_45 {η γ ε β σ lam h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hh : 0 < h)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hls : lam * σ ≠ 1) :
    spilloverDTC_relWage γ ε β σ (spilloverDTC_Nstar η γ ε σ lam h) h =
      spilloverDTC_omegaStar η γ ε σ lam h :=
  equation_15_38 hη hγ hh hβ hσ hls

/-- Acemoglu, Proposition 15.10, MS p. 590, **corrected**: with `σ > 0` and `λσ < 1` there is weak
equilibrium bias (strict for `σ ≠ 1`). The hypothesis `λσ < 1` is missing in the book. (The book's
proof reference "Exercise 15.8" should be to Exercise 15.17.) -/
theorem proposition_15_10 {η γ ε β σ lam : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : β ≠ 0)
    (hσ : 0 < σ) (hls : lam * σ < 1) : spilloverDTC_WeakBias η γ ε β σ lam :=
  (proposition_15_8 hη hγ hβ hσ hls).1

/-- Acemoglu, Proposition 15.10, MS p. 590, **printed version false**: "there is always weak
bias" fails at `λ = 0.9 ∈ (0, 1]`, `σ = 1.5` (`ε = 2`, `β = 1/2`), where `λσ > 1`. -/
theorem proposition_15_10_printed_false :
    ¬ ∀ η γ ε β σ lam : ℝ, 0 < η → 0 < γ → 0 < β → β < 1 → σ = 1 + (ε - 1) * β → 0 < lam →
      lam ≤ 1 → spilloverDTC_WeakBias η γ ε β σ lam := by
  intro H
  have h := H 1 1 2 (1 / 2) (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 1 2 1 one_pos (by norm_num) one_pos
  rw [spilloverDTC_relWage_Nstar one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num),
    spilloverDTC_relWage_Nstar one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num)] at h
  simp only [Real.one_rpow, one_mul, mul_one] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 1) ^ 2 / (3 / 2 * (1 - 9 / 10 * (3 / 2)))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

/-- Acemoglu, Proposition 15.11, MS p. 590, **corrected**: if `2 − λ < σ` and `λσ < 1` there is
strong equilibrium bias. -/
theorem proposition_15_11 {η γ ε σ lam : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hls : lam * σ < 1)
    (hσ : 2 - lam < σ) : spilloverDTC_StrongBias η γ ε σ lam :=
  proposition_15_9 hη hγ hls hσ

/-- Acemoglu, Proposition 15.11, MS p. 590, **printed version false**: at `λ = 0.9`, `σ = 1.5`
(`σ > 2 − λ`) the long-run relative wage falls with `H/L`. -/
theorem proposition_15_11_printed_false :
    ¬ ∀ η γ ε σ lam : ℝ, 0 < η → 0 < γ → 0 < σ → 0 < lam → lam ≤ 1 → 2 - lam < σ →
      spilloverDTC_StrongBias η γ ε σ lam := by
  intro H
  have h := H 1 1 2 (3 / 2) (9 / 10) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (1 : ℝ) < 2)
  simp only [spilloverDTC_omegaStar, Real.one_rpow, one_mul] at h
  have : (2 : ℝ) ^ (((3 / 2 : ℝ) - 2 + 9 / 10) / (1 - 9 / 10 * (3 / 2))) < 1 :=
    spilloverDTC_two_rpow_lt_one (by norm_num)
  linarith

end SemiEndogBias

end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Endogenous labour-augmenting technological change (Acemoglu, §15.6)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.6 (MS pp. 591–594), with
Exercises 15.22(1), 15.23–15.25. The second factor is capital, `H = K`, with machine varieties
`N_L`, `N_K`, capital accumulating at the exogenous rate `K̇/K = s_K` (15.46), labour `L`
constant, `γ = γ_K/γ_L`.

* Sector statics (15.15)–(15.17): derived sector output (`laborAugmenting_sectorOutput`,
  `laborAugmenting_sectorOutput_eq`), factor prices as marginal products
  (`laborAugmenting_factorPrice_eq`, `laborAugmenting_marginal_product`), and total machine
  profits `N π = (1 − β) × factor payments` (`laborAugmenting_profit_share`); the relative factor
  price `r/w_L` is (15.19) with `H = K` (`laborAugmenting_ratio`).
* **Proposition 15.12**: `σ < 1` and rising `K/L` make `N_L/N_K` rise (`proposition_15_12`).
* **Proposition 15.13** (**Exercise 15.22(1)**): with `δ < 1`, (15.37) at every date and
  capital deepening, the relative price of the intermediates is not constant: no BGP
  (`proposition_15_13`, `exercise_15_22_1`).
* (15.47) (**Exercise 15.23**): with `δ = 1`, technology market clearing gives
  `rK/(w_L L) = η⁻¹` (`equation_15_47`, `exercise_15_23`); with the exact value of the growing
  capital-sector profits it is `η⁻¹(r − s_K)/r`, still constant (`equation_15_47_exact`,
  `laborAugmenting_value_growing`).
* (15.48): constant capital share and (15.46) give `Ṅ_L/N_L − Ṅ_K/N_K = s_K` (`equation_15_48`).
* (15.49) (**Exercise 15.24**), corrected: `r = β/(1−β) γ_K^{ε/σ} N_K [γ_L^{ε/σ} z^{(σ−1)/σ} +
  γ_K^{ε/σ}]^{1/(σ−1)}` with `z = N_L L/(N_K K)` (`equation_15_49`, `exercise_15_24`); the printed
  formula is false (`equation_15_49_printed_false`).
* **Proposition 15.14**: on any constant growth path (`laborAugmenting_IsCGP`) `N_K` is
  constant, all scientists work on labour-augmenting machines, `N_L` grows at `s_K`, and
  necessarily `s_K = η_L S` (`proposition_15_14_necessary`); when `s_K = η_L S` the constant growth
  path exists, with interest rate that can be any positive target such as `ρ + θ s_K`
  (`proposition_15_14`); the printed claim (existence for every `s_K`) is false
  (`proposition_15_14_printed_false`); output on the path has Uzawa's labour-augmenting
  representation (`proposition_15_14_uzawa`, from EG `labor_augmenting_representation`), with a
  concrete instance (`proposition_15_14_uzawa_instance`).
* **Exercise 15.25**: uniqueness — the capital share pins `z`, the interest rate pins `N_K`, and
  the path from given initial stocks is unique (`exercise_15_25`).
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set MeasureTheory

section LaborAugmentingStatics

/-- Acemoglu, (15.16)–(15.17), MS p. 574: derived output of the sector using factor `X` with
`N` machine varieties at relative price `p`: `Y = p^{(1−β)/β} N X/(1 − β)`. -/
noncomputable def laborAugmenting_sectorOutput (β p N X : ℝ) : ℝ :=
  p ^ ((1 - β) / β) * N * X / (1 - β)

/-- Acemoglu, §15.3, MS p. 575: the factor price is the value marginal product
`β p Y/X` of the factor in its sector. -/
noncomputable def laborAugmenting_factorPrice (β p N X : ℝ) : ℝ :=
  β * p * laborAugmenting_sectorOutput β p N X / X

/-- Acemoglu, (15.15), MS p. 574: profit per machine `π = β p^{1/β} X`. -/
noncomputable def laborAugmenting_profit (β p X : ℝ) : ℝ :=
  β * p ^ (1 / β) * X

/-- `p · p^{(1−β)/β} = p^{1/β}`. -/
theorem laborAugmenting_rpow_combine {β p : ℝ} (hp : 0 < p) (hβ : β ≠ 0) :
    p * p ^ ((1 - β) / β) = p ^ (1 / β) := by
  conv_lhs => arg 1; rw [← Real.rpow_one p]
  rw [← Real.rpow_add hp]
  congr 1
  field_simp
  ring

/-- Acemoglu, (15.16), MS p. 574: with machine demand `x = p^{1/β}X` for each of the `N`
varieties, `(1−β)⁻¹ (N x^{1−β}) X^β = p^{(1−β)/β} N X/(1−β)`. -/
theorem laborAugmenting_sectorOutput_eq {β p N X : ℝ} (hp : 0 < p) (hX : 0 < X) :
    1 / (1 - β) * (N * (p ^ (1 / β) * X) ^ (1 - β)) * X ^ β =
      laborAugmenting_sectorOutput β p N X := by
  unfold laborAugmenting_sectorOutput
  rw [Real.mul_rpow (by positivity) hX.le, ← Real.rpow_mul hp.le]
  have h1 : X ^ (1 - β) * X ^ β = X := by
    rw [← Real.rpow_add hX]; simp
  have h2 : 1 / β * (1 - β) = (1 - β) / β := by ring
  rw [h2]
  calc 1 / (1 - β) * (N * (p ^ ((1 - β) / β) * X ^ (1 - β))) * X ^ β
      = p ^ ((1 - β) / β) * N * (X ^ (1 - β) * X ^ β) / (1 - β) := by ring
    _ = _ := by rw [h1]

/-- Acemoglu, §15.3, MS p. 575: in the sector production function
`(1−β)⁻¹ M X^β` (`M = ∫ x^{1−β}` fixed), the value marginal product of `X` is `β p Y/X`. -/
theorem laborAugmenting_marginal_product {β p M X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun X => p * (1 / (1 - β) * M * X ^ β))
      (β * (p * (1 / (1 - β) * M * X ^ β)) / X) X := by
  have := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hX.ne')).const_mul
    (1 / (1 - β) * M)).const_mul p
  convert this using 1
  rw [Real.rpow_sub hX, Real.rpow_one]
  field_simp

/-- The factor price `β p Y/X` equals `β/(1−β) p^{1/β} N`. -/
theorem laborAugmenting_factorPrice_eq {β p N X : ℝ} (hp : 0 < p) (hX : 0 < X) (hβ : β ≠ 0) :
    laborAugmenting_factorPrice β p N X = β / (1 - β) * p ^ (1 / β) * N := by
  unfold laborAugmenting_factorPrice laborAugmenting_sectorOutput
  rw [← laborAugmenting_rpow_combine hp hβ]
  field_simp

/-- Acemoglu, §15.6, MS p. 593: total profits of the machines of a sector are a fraction
`1 − β` of that sector's factor payments, `N π = (1 − β) w X`. -/
theorem laborAugmenting_profit_share {β p N X : ℝ} (hp : 0 < p) (hX : 0 < X) (hβ : β ≠ 0)
    (hβ1 : β ≠ 1) :
    N * laborAugmenting_profit β p X = (1 - β) * laborAugmenting_factorPrice β p N X * X := by
  rw [laborAugmenting_factorPrice_eq hp hX hβ]
  unfold laborAugmenting_profit
  have : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ1)
  field_simp

/-- Acemoglu, (15.19) with `H = K`, MS p. 593: `r/w_L = (p_K/p_L)^{1/β} N_K/N_L`; with
`p_K/p_L` from (15.18) this is the relative wage `spilloverDTC_relWage` at `(N_K/N_L, K/L)`. -/
theorem laborAugmenting_ratio {γ ε β σ pL pK NL NK K L : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hβ : β ≠ 0) (hβ1 : β ≠ 1) (hNL : 0 < NL)
    (hp : pK / pL = spilloverDTC_relPrice γ ε β σ (NK / NL) (K / L)) :
    laborAugmenting_factorPrice β pK NK K / laborAugmenting_factorPrice β pL NL L =
      spilloverDTC_relWage γ ε β σ (NK / NL) (K / L) := by
  rw [laborAugmenting_factorPrice_eq hpK hK hβ, laborAugmenting_factorPrice_eq hpL hL hβ]
  unfold spilloverDTC_relWage
  rw [← hp, Real.div_rpow hpK.le hpL.le]
  have : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ1)
  have h1 : 0 < pL ^ (1 / β) := by positivity
  field_simp

end LaborAugmentingStatics

section LaborAugmentingBias

/-- Acemoglu, Proposition 15.12, MS p. 592: with `H = K`, `0 < σ < 1` and `δ ≤ 1`, if `K/L` is
strictly increasing over time then so is the BGP ratio `N_L/N_K = 1/N*` of (15.27)/(15.37)
(`δ = 0` gives (15.27)): technological change is labour-augmenting. -/
theorem proposition_15_12 {η γ ε σ δ : ℝ} {k : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ : 0 < σ)
    (hσ1 : σ < 1) (hδ : δ ≤ 1) (hk : ∀ t, 0 < k t) (hmono : StrictMono k) :
    StrictMono (fun t => 1 / spilloverDTC_Nstar η γ ε σ δ (k t)) := by
  intro a b hab
  have hds : δ * σ < 1 := by
    rcases le_or_gt 0 δ with h0 | h0
    · nlinarith
    · nlinarith
  have he : (σ - 1) / (1 - δ * σ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hlt : spilloverDTC_Nstar η γ ε σ δ (k b) < spilloverDTC_Nstar η γ ε σ δ (k a) := by
    unfold spilloverDTC_Nstar
    have := Real.rpow_lt_rpow_of_neg (hk a) (hmono hab) he
    have hA : 0 < η ^ (σ / (1 - δ * σ)) * γ ^ (ε / (1 - δ * σ)) := by positivity
    exact mul_lt_mul_of_pos_left this hA
  exact one_div_lt_one_div_of_lt (spilloverDTC_Nstar_pos hη hγ (hk b)) hlt

/-- `p(N*(k), k) = γ^{εβ/σ} C k^{−β(1−δ)/(1−δσ)}`, in logarithms. -/
theorem laborAugmenting_log_price {η γ ε β σ δ k : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hk : 0 < k)
    (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    Real.log (spilloverDTC_relPrice γ ε β σ (spilloverDTC_Nstar η γ ε σ δ k) k) =
      ε * β / σ * Real.log γ - β / σ * (σ / (1 - δ * σ) * Real.log η +
        ε / (1 - δ * σ) * Real.log γ) - β * (1 - δ) / (1 - δ * σ) * Real.log k := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  unfold spilloverDTC_relPrice spilloverDTC_Nstar
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, Proposition 15.13, MS p. 592 (Exercise 15.22(1)): **no BGP with `δ < 1`**. Suppose
`0 < β`, `δ < 1`, `δσ ≠ 1`, technology market clearing (15.36) holds at every date (so `N_K/N_L`
is given by (15.37)), and `K/L = k₀e^{s_K t}` with `s_K > 0` (15.46). Then the relative price
`p_K/p_L` of (15.18) is not constant, so the path is not a BGP. -/
theorem proposition_15_13 {η γ ε β σ δ k0 sK : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hk0 : 0 < k0) (hsK : 0 < sK) (hβ : 0 < β) (hσ : σ ≠ 0) (hδ : δ < 1) (hds : δ * σ ≠ 1)
    (hN : ∀ t, 0 < N t)
    (hclear : ∀ t, spilloverDTC_clearing η γ ε β σ δ (N t) (k0 * Real.exp (sK * t)) = 1) :
    ¬ ∀ t, spilloverDTC_relPrice γ ε β σ (N t) (k0 * Real.exp (sK * t)) =
      spilloverDTC_relPrice γ ε β σ (N 0) (k0 * Real.exp (sK * 0)) := by
  intro hconst
  have hNt : ∀ t, N t = spilloverDTC_Nstar η γ ε σ δ (k0 * Real.exp (sK * t)) := fun t =>
    (equation_15_37 hη hγ (hN t) (by positivity) hβ.ne' hσ hds).1 (hclear t)
  have h1 := hconst 1
  rw [hNt 1, hNt 0] at h1
  have h2 := congrArg Real.log h1
  rw [laborAugmenting_log_price hη hγ (by positivity) hσ hds,
    laborAugmenting_log_price hη hγ (by positivity) hσ hds] at h2
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hc : β * (1 - δ) / (1 - δ * σ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hβ.ne' (by linarith)) hds'
  have h3 : Real.log (k0 * Real.exp (sK * 1)) = Real.log (k0 * Real.exp (sK * 0)) := by
    have := mul_left_cancel₀ hc (by linarith : β * (1 - δ) / (1 - δ * σ) *
      Real.log (k0 * Real.exp (sK * 1)) = β * (1 - δ) / (1 - δ * σ) *
      Real.log (k0 * Real.exp (sK * 0)))
    exact this
  rw [Real.log_mul hk0.ne' (Real.exp_pos _).ne', Real.log_mul hk0.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h3
  linarith

/-- Acemoglu, Exercise 15.22(1), MS p. 607: prove Proposition 15.13 (see `proposition_15_13`). -/
theorem exercise_15_22_1 {η γ ε β σ δ k0 sK : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hk0 : 0 < k0) (hsK : 0 < sK) (hβ : 0 < β) (hσ : σ ≠ 0) (hδ : δ < 1) (hds : δ * σ ≠ 1)
    (hN : ∀ t, 0 < N t)
    (hclear : ∀ t, spilloverDTC_clearing η γ ε β σ δ (N t) (k0 * Real.exp (sK * t)) = 1) :
    ¬ ∀ t, spilloverDTC_relPrice γ ε β σ (N t) (k0 * Real.exp (sK * t)) =
      spilloverDTC_relPrice γ ε β σ (N 0) (k0 * Real.exp (sK * 0)) :=
  proposition_15_13 hη hγ hk0 hsK hβ hσ hδ hds hN hclear

end LaborAugmentingBias

section LaborAugmentingShares

/-- Acemoglu, (15.47), MS p. 593 (Exercise 15.23): with `δ = 1`, BGP technology market clearing
`η_L N_L π_L = η_K N_K π_K` gives `rK/(w_L L) = η_L/η_K = η⁻¹`, where `r` and `w_L` are the
value marginal products of capital and labour. -/
theorem equation_15_47 {β ηL ηK pL pK NL NK K L : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hNL : 0 < NL) (hηK : 0 < ηK) (hβ : 0 < β) (hβ1 : β < 1)
    (hTMC : ηL * (NL * laborAugmenting_profit β pL L) =
      ηK * (NK * laborAugmenting_profit β pK K)) :
    laborAugmenting_factorPrice β pK NK K * K / (laborAugmenting_factorPrice β pL NL L * L) =
      ηL / ηK := by
  rw [laborAugmenting_profit_share hpL hL hβ.ne' hβ1.ne,
    laborAugmenting_profit_share hpK hK hβ.ne' hβ1.ne] at hTMC
  have hw : 0 < laborAugmenting_factorPrice β pL NL L := by
    rw [laborAugmenting_factorPrice_eq hpL hL hβ.ne']
    have : 0 < 1 - β := by linarith
    positivity
  have h1 : 0 < 1 - β := by linarith
  rw [div_eq_div_iff (by positivity) hηK.ne']
  nlinarith

/-- Acemoglu, Exercise 15.23, MS p. 607: derive (15.47) (see `equation_15_47`). -/
theorem exercise_15_23 {β ηL ηK pL pK NL NK K L : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hNL : 0 < NL) (hηK : 0 < ηK) (hβ : 0 < β) (hβ1 : β < 1)
    (hTMC : ηL * (NL * laborAugmenting_profit β pL L) =
      ηK * (NK * laborAugmenting_profit β pK K)) :
    laborAugmenting_factorPrice β pK NK K * K / (laborAugmenting_factorPrice β pL NL L * L) =
      ηL / ηK :=
  equation_15_47 hpL hpK hK hL hNL hηK hβ hβ1 hTMC

/-- Acemoglu, §15.6, MS p. 593: the value of a stream of profits `π₀e^{gs}` discounted at the
constant rate `r > g` is `π₀/(r − g)`. Capital-sector profits `β p_K^{1/β} K` grow with `K`, so
`V_K = π_K/(r − s_K)`, not `π_K/r`. -/
theorem laborAugmenting_value_growing {r g π0 : ℝ} (hrg : g < r) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-r * s) * (π0 * Real.exp (g * s)) = π0 / (r - g) := by
  have hfun : (fun s => Real.exp (-r * s) * (π0 * Real.exp (g * s))) =
      fun s => π0 * Real.exp ((g - r) * s) := by
    funext s; rw [mul_left_comm, ← Real.exp_add]; ring_nf
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by linarith : g - r < 0) 0, mul_zero,
    Real.exp_zero]
  have h1 : g - r ≠ 0 := by linarith
  have h2 : r - g ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, (15.47), MS p. 593, **exact version**: with `V_L = π_L/r` (constant labour-sector
profits) and `V_K = π_K/(r − s_K)` (capital-sector profits growing at `s_K < r`), technology
market clearing `η_L N_L V_L = η_K N_K V_K` gives `rK/(w_L L) = η⁻¹ (r − s_K)/r`: the capital
share is constant, though not equal to `η⁻¹` as printed. -/
theorem equation_15_47_exact {β ηL ηK pL pK NL NK K L r sK : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hNL : 0 < NL) (hηK : 0 < ηK) (hβ : 0 < β) (hβ1 : β < 1)
    (hr : 0 < r) (hsK : sK < r)
    (hTMC : ηL * (NL * (laborAugmenting_profit β pL L / r)) =
      ηK * (NK * (laborAugmenting_profit β pK K / (r - sK)))) :
    laborAugmenting_factorPrice β pK NK K * K / (laborAugmenting_factorPrice β pL NL L * L) =
      ηL / ηK * ((r - sK) / r) := by
  have hrs : 0 < r - sK := by linarith
  have hTMC' : ηL * (r - sK) / r * (NL * laborAugmenting_profit β pL L) =
      ηK * (NK * laborAugmenting_profit β pK K) := by
    field_simp at hTMC ⊢; linarith
  rw [laborAugmenting_profit_share hpL hL hβ.ne' hβ1.ne,
    laborAugmenting_profit_share hpK hK hβ.ne' hβ1.ne] at hTMC'
  have hw : 0 < laborAugmenting_factorPrice β pL NL L := by
    rw [laborAugmenting_factorPrice_eq hpL hL hβ.ne']
    have : 0 < 1 - β := by linarith
    positivity
  have h1 : 0 < 1 - β := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  field_simp at hTMC'
  nlinarith

/-- Acemoglu, §15.6, MS p. 593: the capital share
`rK/(w_L L) = ω(N_K/N_L, K/L)·K/L = γ^{ε/σ}(N_K K/(N_L L))^{(σ−1)/σ}`. -/
theorem laborAugmenting_capShare_eq {γ ε β σ N k : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hk : 0 < k)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_relWage γ ε β σ N k * k = γ ^ (ε / σ) * (N * k) ^ ((σ - 1) / σ) := by
  rw [spilloverDTC_relWage_eq hγ hN hk hβ hσ]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- A constant capital share with `σ ≠ 1` forces `N_K K/(N_L L)` to be constant. -/
theorem laborAugmenting_m_const {γ ε β σ c : ℝ} {N k : ℝ → ℝ} (hγ : 0 < γ)
    (hN : ∀ t, 0 < N t) (hk : ∀ t, 0 < k t) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hc : ∀ t, spilloverDTC_relWage γ ε β σ (N t) (k t) * k t = c) (t : ℝ) :
    N t * k t = N 0 * k 0 := by
  have h := (hc t).trans (hc 0).symm
  rw [laborAugmenting_capShare_eq hγ (hN t) (hk t) hβ hσ,
    laborAugmenting_capShare_eq hγ (hN 0) (hk 0) hβ hσ] at h
  have hg : 0 < γ ^ (ε / σ) := by positivity
  have h2 := mul_left_cancel₀ hg.ne' h
  have hpos1 : 0 < N t * k t := mul_pos (hN t) (hk t)
  have hpos0 : 0 < N 0 * k 0 := mul_pos (hN 0) (hk 0)
  have he : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.2 hσ1) hσ
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hpos1) (Set.mem_Ioi.2 hpos0) ?_
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow hpos1, Real.log_rpow hpos0] at h3
  exact mul_left_cancel₀ he h3

/-- Acemoglu, (15.48), MS p. 593: if the capital share `rK/(w_L L)` is constant (as (15.47)
implies), `σ ≠ 1`, labour is constant and `K̇ = s_K K` (15.46), then
`Ṅ_L/N_L − Ṅ_K/N_K = s_K`. -/
theorem equation_15_48 {γ ε β σ c sK L : ℝ} {NK NL K dNK dNL : ℝ → ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hNK : ∀ t, 0 < NK t) (hNL : ∀ t, 0 < NL t) (hKp : ∀ t, 0 < K t) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hσ1 : σ ≠ 1) (hK : ∀ t, HasDerivAt K (sK * K t) t)
    (hdNK : ∀ t, HasDerivAt NK (dNK t) t) (hdNL : ∀ t, HasDerivAt NL (dNL t) t)
    (hc : ∀ t, spilloverDTC_relWage γ ε β σ (NK t / NL t) (K t / L) * (K t / L) = c) (t : ℝ) :
    dNL t / NL t - dNK t / NK t = sK := by
  have hm := laborAugmenting_m_const (N := fun t => NK t / NL t) (k := fun t => K t / L) hγ
    (fun t => div_pos (hNK t) (hNL t)) (fun t => div_pos (hKp t) hL) hβ hσ hσ1 hc
  set m0 := NK 0 / NL 0 * (K 0 / L) with hm0
  have hf : (fun t => NK t * K t / NL t) = fun _ => m0 * L := by
    funext s
    have := hm s
    rw [← this]
    have := hNL s
    field_simp
  have hd : HasDerivAt (fun t => NK t * K t / NL t)
      (((dNK t * K t + NK t * (sK * K t)) * NL t - NK t * K t * dNL t) / NL t ^ 2) t :=
    ((hdNK t).mul (hK t)).div (hdNL t) (hNL t).ne'
  rw [hf] at hd
  have h0 := hd.unique (hasDerivAt_const t (m0 * L))
  have hNLt := hNL t
  have hNKt := hNK t
  have hKt := hKp t
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · field_simp
    have : NK t * K t * (dNL t * NK t - NL t * dNK t - sK * NK t * NL t) = 0 := by
      linear_combination (-NK t) * h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos hNKt hKt).ne'
    · linarith
  · exact absurd h0 (pow_pos hNLt 2).ne'

end LaborAugmentingShares

section LaborAugmentingInterest

/-- Acemoglu, (15.49), MS p. 593, corrected: the interest rate (marginal product of capital) as
a function of `N_K` and `z = N_L L/(N_K K)`:
`r = β/(1−β) γ_K^{ε/σ} N_K [γ_L^{ε/σ} z^{(σ−1)/σ} + γ_K^{ε/σ}]^{1/(σ−1)}`. -/
noncomputable def laborAugmenting_interest (γL γK ε β σ NK z : ℝ) : ℝ :=
  β / (1 - β) * γK ^ (ε / σ) * NK *
    (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1))

/-- The coefficient of `N_K` in `laborAugmenting_interest` is positive. -/
theorem laborAugmenting_interest_coef_pos {γL γK ε β σ z : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < β / (1 - β) * γK ^ (ε / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1)) := by
  have : 0 < 1 - β := by linarith
  positivity

theorem laborAugmenting_interest_eq_coef (γL γK ε β σ NK z : ℝ) :
    laborAugmenting_interest γL γK ε β σ NK z = β / (1 - β) * γK ^ (ε / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1)) * NK := by
  unfold laborAugmenting_interest; ring

/-- Acemoglu, (15.49), MS p. 593 (Exercise 15.24), **corrected**. Let `σ = 1 + (ε − 1)β`,
`0 < β < 1`, `ε ≠ 1`, prices normalised by (15.10) `γ_L^ε p_L^{1−ε} + γ_K^ε p_K^{1−ε} = 1`, the
relative price `p_K/p_L` given by (15.18), and `r = β/(1−β) p_K^{1/β} N_K` the value marginal
product of capital (`laborAugmenting_factorPrice_eq`). Then `r` is `laborAugmenting_interest` at
`z = N_L L/(N_K K)`. -/
theorem equation_15_49 {γL γK ε β σ pL pK NL NK K L : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hpL : 0 < pL) (hpK : 0 < pK) (hNL : 0 < NL) (hNK : 0 < NK) (hK : 0 < K) (hL : 0 < L)
    (hβ : 0 < β) (hβ1 : β < 1) (hε0 : 0 ≤ ε) (hε : ε ≠ 1) (hσdef : σ = 1 + (ε - 1) * β)
    (hnorm : γL ^ ε * pL ^ (1 - ε) + γK ^ ε * pK ^ (1 - ε) = 1)
    (hp : pK / pL = spilloverDTC_relPrice (γK / γL) ε β σ (NK / NL) (K / L)) :
    β / (1 - β) * pK ^ (1 / β) * NK =
      laborAugmenting_interest γL γK ε β σ NK (NL * L / (NK * K)) := by
  have hσ1 : σ - 1 ≠ 0 := by
    rw [hσdef]; simp only [add_sub_cancel_left]
    exact mul_ne_zero (sub_ne_zero.2 hε) hβ.ne'
  have hσ : σ ≠ 0 := by rw [hσdef]; nlinarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = pK / pL := ⟨_, rfl⟩
  rw [← hpdef] at hp
  have hpp : 0 < p := by rw [hpdef]; exact div_pos hpK hpL
  obtain ⟨z, hz⟩ : ∃ z, z = NL * L / (NK * K) := ⟨_, rfl⟩
  have hzp : 0 < z := by rw [hz]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = γL ^ ε * p ^ (ε - 1) + γK ^ ε := ⟨_, rfl⟩
  have hBp : 0 < B := by rw [hB]; positivity
  -- normalisation in terms of p_K and B
  have hpL' : pL ^ (1 - ε) = pK ^ (1 - ε) * p ^ (ε - 1) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [hpdef]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  have hKB : pK ^ (1 - ε) * B = 1 := by
    have h := hnorm
    rw [hpL'] at h
    rw [hB]
    linear_combination h
  -- p_K^{1/β} = B^{1/(σ-1)}
  have hpow : pK ^ (1 / β) = B ^ (1 / (σ - 1)) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    have hl := congrArg Real.log hKB
    rw [Real.log_one, Real.log_mul (by positivity) hBp.ne', Real.log_rpow hpK] at hl
    rw [Real.log_rpow hpK, Real.log_rpow hBp]
    have h1e : (1 - ε) ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
    have hlog : Real.log pK = Real.log B / (ε - 1) := by
      have h1e' : ε - 1 ≠ 0 := sub_ne_zero.2 hε
      field_simp
      linarith
    rw [hlog, hσdef]
    have h1e' : ε - 1 ≠ 0 := sub_ne_zero.2 hε
    field_simp
    ring
  -- B = γ_K^{ε(σ-1)/σ} * Inner
  have hInner : B = γK ^ (ε * (σ - 1) / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) := by
    have e1 : γL ^ ε * p ^ (ε - 1) =
        γK ^ (ε * (σ - 1) / σ) * (γL ^ (ε / σ) * z ^ ((σ - 1) / σ)) := by
      refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
        (Set.mem_Ioi.2 (by positivity)) ?_
      rw [hp, hz]
      unfold spilloverDTC_relPrice
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
      rw [hσdef] at hσ ⊢
      field_simp
      ring
    have e2 : γK ^ ε = γK ^ (ε * (σ - 1) / σ) * γK ^ (ε / σ) := by
      rw [← Real.rpow_add hγK]; congr 1; field_simp; ring
    rw [hB, e1, e2]; ring
  have hfin : B ^ (1 / (σ - 1)) = γK ^ (ε / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1)) := by
    rw [hInner, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hγK.le]
    congr 2
    field_simp
  unfold laborAugmenting_interest
  rw [hpow, hfin, ← hz]
  ring

/-- Acemoglu, Exercise 15.24, MS p. 607: derive (15.49) (see `equation_15_49`). -/
theorem exercise_15_24 {γL γK ε β σ pL pK NL NK K L : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hpL : 0 < pL) (hpK : 0 < pK) (hNL : 0 < NL) (hNK : 0 < NK) (hK : 0 < K) (hL : 0 < L)
    (hβ : 0 < β) (hβ1 : β < 1) (hε0 : 0 ≤ ε) (hε : ε ≠ 1) (hσdef : σ = 1 + (ε - 1) * β)
    (hnorm : γL ^ ε * pL ^ (1 - ε) + γK ^ ε * pK ^ (1 - ε) = 1)
    (hp : pK / pL = spilloverDTC_relPrice (γK / γL) ε β σ (NK / NL) (K / L)) :
    laborAugmenting_factorPrice β pK NK K =
      laborAugmenting_interest γL γK ε β σ NK (NL * L / (NK * K)) := by
  rw [laborAugmenting_factorPrice_eq hpK hK hβ.ne']
  exact equation_15_49 hγL hγK hpL hpK hNL hNK hK hL hβ hβ1 hε0 hε hσdef hnorm hp

/-- Acemoglu, (15.49), MS p. 593, **printed formula false**. The book prints
`r = βγ_K N_K[γ_L z^{(σ−1)/σ} + γ_L]^{1/(σ−1)}`. At `γ_L = γ_K = 1`, `N_L = N_K = K = L = 1`,
`β = 1/2`, `ε = 3` (`σ = 2`) the equilibrium has `p_K = p_L = √2` and `r = 2`, while the printed
formula gives `1`. (Besides the repeated `γ_L`, the printed formula lacks the factor `1/(1−β)`
and the exponents `ε/σ` on the `γ`'s.) -/
theorem equation_15_49_printed_false :
    ¬ ∀ γL γK ε β σ pL pK NL NK K L : ℝ, 0 < γL → 0 < γK → 0 < pL → 0 < pK → 0 < NL →
      0 < NK → 0 < K → 0 < L → 0 < β → β < 1 → 0 ≤ ε → ε ≠ 1 → σ = 1 + (ε - 1) * β →
      γL ^ ε * pL ^ (1 - ε) + γK ^ ε * pK ^ (1 - ε) = 1 →
      pK / pL = spilloverDTC_relPrice (γK / γL) ε β σ (NK / NL) (K / L) →
      laborAugmenting_factorPrice β pK NK K =
        β * γK * NK * (γL * (NL * L / (NK * K)) ^ ((σ - 1) / σ) + γL) ^ (1 / (σ - 1)) := by
  intro H
  have hs : (0 : ℝ) < √2 := by positivity
  have hsq : (√2 : ℝ) ^ (2 : ℝ) = 2 := by
    rw [Real.rpow_two, Real.sq_sqrt (by norm_num)]
  have hm2 : (√2 : ℝ) ^ (-2 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg hs.le, hsq]; norm_num
  have h := H 1 1 3 (1 / 2) 2 √2 √2 1 1 1 1 one_pos one_pos hs hs one_pos one_pos one_pos
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hm2])
    (by unfold spilloverDTC_relPrice; norm_num)
  rw [laborAugmenting_factorPrice_eq hs one_pos (by norm_num)] at h
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, hsq] at h
  norm_num at h

end LaborAugmentingInterest

section LaborAugmentingCGP

/-- Acemoglu, §15.6, MS p. 593: a **constant growth path** of the capital model with extreme
state dependence (`δ = 1`): positive stocks, `K̇ = s_K K` (15.46), the innovation possibilities
frontier `Ṅ_K = η_K N_K S_K`, `Ṅ_L = η_L N_L S_L` (15.32 at `δ = 1`), all `S` scientists employed
(their wage is positive), a constant capital share `rK/(w_L L)` (what technology market
clearing (15.47) delivers) and a constant interest rate (15.49) (needed by (15.22) for constant
consumption growth). -/
def laborAugmenting_IsCGP (γL γK ε β σ ηL ηK S sK L : ℝ) (NK NL K SK SL : ℝ → ℝ) : Prop :=
  (∀ t, 0 < NK t ∧ 0 < NL t ∧ 0 < K t) ∧ (∀ t, HasDerivAt K (sK * K t) t) ∧
    (∀ t, HasDerivAt NK (ηK * NK t * SK t) t) ∧ (∀ t, HasDerivAt NL (ηL * NL t * SL t) t) ∧
    (∀ t, 0 ≤ SK t ∧ 0 ≤ SL t ∧ SK t + SL t = S) ∧
    (∃ c, ∀ t, spilloverDTC_relWage (γK / γL) ε β σ (NK t / NL t) (K t / L) * (K t / L) = c) ∧
    (∃ r0, ∀ t, laborAugmenting_interest γL γK ε β σ (NK t) (NL t * L / (NK t * K t)) = r0)

/-- Acemoglu, Proposition 15.14, MS p. 593, **necessary conditions**: on any constant growth
path (`σ ≠ 1`, `0 < β < 1`, `η_K > 0`), `N_K` is constant, no scientist works on
capital-augmenting machines, all work on labour-augmenting ones, `N_L` grows at `s_K` (purely
labour-augmenting technological change), and therefore `s_K = η_L S`. -/
theorem proposition_15_14_necessary {γL γK ε β σ ηL ηK S sK L : ℝ} {NK NL K SK SL : ℝ → ℝ}
    (hγL : 0 < γL) (hγK : 0 < γK) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β < 1) (hσ : σ ≠ 0)
    (hσ1 : σ ≠ 1) (hηK : 0 < ηK)
    (hcgp : laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L NK NL K SK SL) :
    (∀ t, NK t = NK 0) ∧ (∀ t, SK t = 0) ∧ (∀ t, SL t = S) ∧ (∀ t, ηL * SL t = sK) ∧
      sK = ηL * S := by
  obtain ⟨hpos, hK, hNK, hNL, hS, ⟨c, hc⟩, ⟨r0, hr⟩⟩ := hcgp
  have hm := laborAugmenting_m_const (N := fun t => NK t / NL t) (k := fun t => K t / L)
    (div_pos hγK hγL) (fun t => div_pos (hpos t).1 (hpos t).2.1)
    (fun t => div_pos (hpos t).2.2 hL) hβ.ne' hσ hσ1 hc
  -- `z = N_L L/(N_K K)` is constant
  have hz : ∀ t, NL t * L / (NK t * K t) = NL 0 * L / (NK 0 * K 0) := by
    intro t
    have h := hm t
    obtain ⟨a1, a2, a3⟩ := hpos t
    obtain ⟨b1, b2, b3⟩ := hpos 0
    field_simp at h ⊢
    linarith
  have hNKc : ∀ t, NK t = NK 0 := by
    intro t
    have h := (hr t).trans (hr 0).symm
    rw [hz t, laborAugmenting_interest_eq_coef, laborAugmenting_interest_eq_coef] at h
    have hcoef := laborAugmenting_interest_coef_pos (ε := ε) (σ := σ) hγL hγK
      (by obtain ⟨b1, b2, b3⟩ := hpos 0; positivity : 0 < NL 0 * L / (NK 0 * K 0)) hβ hβ1
    exact mul_left_cancel₀ hcoef.ne' h
  have hSK : ∀ t, SK t = 0 := by
    intro t
    have hfun : NK = fun _ => NK 0 := funext hNKc
    have h := (hNK t).unique (by rw [hfun]; exact hasDerivAt_const t (NK 0))
    have hNKt := (hpos t).1
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (mul_pos hηK hNKt).ne'
    · exact h1
  have hSL : ∀ t, SL t = S := fun t => by linarith [(hS t).2.2, hSK t]
  have h48 := equation_15_48 (div_pos hγK hγL) hL (fun t => (hpos t).1) (fun t => (hpos t).2.1)
    (fun t => (hpos t).2.2) hβ.ne' hσ hσ1 hK hNK hNL hc
  have hgrow : ∀ t, ηL * SL t = sK := by
    intro t
    have h := h48 t
    rw [hSK t] at h
    have := (hpos t).1
    have := (hpos t).2.1
    field_simp at h
    linarith
  refine ⟨hNKc, hSK, hSL, hgrow, ?_⟩
  rw [← hSL 0]; exact (hgrow 0).symm

/-- Acemoglu, Proposition 15.14, MS p. 593, **existence (corrected)**: if `s_K = η_L S`, then for
any `N_K⁰, N_L⁰, K⁰ > 0` the path `N_K ≡ N_K⁰`, `N_L = N_L⁰e^{s_K t}`, `K = K⁰e^{s_K t}`,
`S_K = 0`, `S_L = S` is a constant growth path: only labour-augmenting technological change, a
constant interest rate and a constant capital share. -/
theorem proposition_15_14 {γL γK ε β σ ηL ηK S sK L NK0 NL0 K0 : ℝ} (hγL : 0 < γL)
    (hγK : 0 < γK) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hL : 0 < L) (hNK0 : 0 < NK0) (hNL0 : 0 < NL0)
    (hK0 : 0 < K0) (hS : 0 ≤ S) (hsK : sK = ηL * S) :
    laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L (fun _ => NK0)
      (fun t => NL0 * Real.exp (sK * t)) (fun t => K0 * Real.exp (sK * t)) (fun _ => 0)
      (fun _ => S) := by
  have hz : ∀ t, NL0 * Real.exp (sK * t) * L / (NK0 * (K0 * Real.exp (sK * t))) =
      NL0 * L / (NK0 * K0) := by
    intro t; have := Real.exp_pos (sK * t); field_simp
  have hr : ∀ t, NK0 / (NL0 * Real.exp (sK * t)) * (K0 * Real.exp (sK * t) / L) =
      NK0 / NL0 * (K0 / L) := by
    intro t; have := Real.exp_pos (sK * t); field_simp
  refine ⟨fun t => ⟨hNK0, by positivity, by positivity⟩, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ⟨le_rfl, hS, by ring⟩,
    ⟨(γK / γL) ^ (ε / σ) * (NK0 / NL0 * (K0 / L)) ^ ((σ - 1) / σ), fun t => ?_⟩,
    ⟨laborAugmenting_interest γL γK ε β σ NK0 (NL0 * L / (NK0 * K0)), fun t => ?_⟩⟩
  · convert semiEndogDTC_hasDerivAt_exp K0 sK t using 1
  · simpa using hasDerivAt_const t NK0
  · convert semiEndogDTC_hasDerivAt_exp NL0 sK t using 1
    rw [hsK]; ring
  · rw [laborAugmenting_capShare_eq (div_pos hγK hγL) (div_pos hNK0 (by positivity))
      (div_pos (by positivity) hL) hβ hσ, hr t]
  · rw [hz t]

/-- Acemoglu, Proposition 15.14, MS p. 593: the interest rate on the constant growth path can be
given any positive value `r*` (for instance `ρ + θ s_K`, as the Euler equation (15.22) requires)
by the choice of the constant `N_K`. -/
theorem laborAugmenting_interest_solve {γL γK ε β σ z r : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    ∃ NK0, 0 < NK0 ∧ laborAugmenting_interest γL γK ε β σ NK0 z = r := by
  have hc := laborAugmenting_interest_coef_pos (ε := ε) (σ := σ) hγL hγK hz hβ hβ1
  refine ⟨r / (β / (1 - β) * γK ^ (ε / σ) *
    (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1))), div_pos hr hc, ?_⟩
  rw [laborAugmenting_interest_eq_coef]
  have h1 : (1 - β) ≠ 0 := (by linarith : (0 : ℝ) < 1 - β).ne'
  field_simp

/-- Acemoglu, Proposition 15.14, MS p. 593, **printed claim false**: the book asserts a constant
growth path for every exogenous `s_K > 0`. With `s_K ≠ η_L S` none exists (instance
`s_K = 2`, `η_L = S = 1`, `σ = 2`, `β = 1/2`). -/
theorem proposition_15_14_printed_false :
    ¬ ∀ γL γK ε β σ ηL ηK S sK L : ℝ, 0 < γL → 0 < γK → 0 < L → 0 < β → β < 1 → σ ≠ 0 →
      σ ≠ 1 → 0 < ηL → 0 < ηK → 0 < S → 0 < sK →
      ∃ NK NL K SK SL : ℝ → ℝ, laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L NK NL K SK SL := by
  intro H
  obtain ⟨NK, NL, K, SK, SL, hcgp⟩ := H 1 1 3 (1 / 2) 2 1 1 1 2 1 one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos one_pos one_pos
    (by norm_num)
  have := (proposition_15_14_necessary one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos hcgp).2.2.2.2
  norm_num at this

/-- Acemoglu, Exercise 15.25, MS p. 607: **uniqueness**. (i) Two constant growth paths with the
same initial stocks coincide: `N_K` is constant and `N_L`, `K` grow at `s_K` from their initial
values. (ii) The capital share pins down `z = N_L L/(N_K K)` (`σ ≠ 1`) and, given `z`, the
interest rate pins down `N_K`. -/
theorem exercise_15_25 {γL γK ε β σ ηL ηK S sK L : ℝ} {NK NL K SK SL : ℝ → ℝ}
    (hγL : 0 < γL) (hγK : 0 < γK) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β < 1) (hσ : σ ≠ 0)
    (hσ1 : σ ≠ 1) (hηK : 0 < ηK)
    (hcgp : laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L NK NL K SK SL) :
    (∀ t, NK t = NK 0 ∧ NL t = NL 0 * Real.exp (sK * t) ∧ K t = K 0 * Real.exp (sK * t)) ∧
      (∀ m1 m2, 0 < m1 → 0 < m2 → (γK / γL) ^ (ε / σ) * m1 ^ ((σ - 1) / σ) =
        (γK / γL) ^ (ε / σ) * m2 ^ ((σ - 1) / σ) → m1 = m2) ∧
      (∀ z N1 N2, 0 < z → laborAugmenting_interest γL γK ε β σ N1 z =
        laborAugmenting_interest γL γK ε β σ N2 z → N1 = N2) := by
  have hnec := proposition_15_14_necessary hγL hγK hL hβ hβ1 hσ hσ1 hηK hcgp
  obtain ⟨hpos, hK, -, hNL, -, -, -⟩ := hcgp
  -- an ODE `ẋ = s x` has the solution `x(0)e^{st}`
  have hexpsol : ∀ (x : ℝ → ℝ), (∀ t, HasDerivAt x (sK * x t) t) →
      ∀ t, x t = x 0 * Real.exp (sK * t) := by
    intro x hx t
    have hM : ∀ t, HasDerivAt (fun t => x t * Real.exp (-sK * t)) 0 t := by
      intro t
      convert (hx t).mul (semiEndogDTC_hasDerivAt_exp_lin (-sK) t) using 1
      ring
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hM t).differentiableAt) (fun t => (hM t).deriv) t 0
    simp only [mul_zero, Real.exp_zero, mul_one] at hconst
    calc x t = x t * Real.exp (-sK * t) * Real.exp (sK * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = _ := by rw [hconst]
  refine ⟨fun t => ⟨hnec.1 t, hexpsol NL (fun t => ?_) t, hexpsol K hK t⟩, ?_, ?_⟩
  · convert hNL t using 1
    rw [← hnec.2.2.2.1 t]; ring
  · intro m1 m2 h1 h2 heq
    have hg : 0 < (γK / γL) ^ (ε / σ) := by positivity
    have h := mul_left_cancel₀ hg.ne' heq
    have he : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.2 hσ1) hσ
    refine Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) ?_
    have h3 := congrArg Real.log h
    rw [Real.log_rpow h1, Real.log_rpow h2] at h3
    exact mul_left_cancel₀ he h3
  · intro z N1 N2 hz heq
    rw [laborAugmenting_interest_eq_coef, laborAugmenting_interest_eq_coef] at heq
    exact mul_left_cancel₀ (laborAugmenting_interest_coef_pos hγL hγK hz hβ hβ1).ne' heq

/-- The constant growth path of `proposition_15_14` as EG's `BalancedGrowthData`: start `0`,
output `F(N_K⁰K⁰, N_L⁰L)`, investment `s_K K⁰`, consumption the rest, everything except labour
growing at `s_K`, no depreciation. -/
noncomputable def laborAugmenting_cgpData (F : ℝ → ℝ → ℝ) (NK0 NL0 K0 L sK : ℝ) :
    UzawaModern.Uzawa.BalancedGrowthData :=
  ⟨0, F (NK0 * K0) (NL0 * L), F (NK0 * K0) (NL0 * L) - sK * K0, sK * K0, K0, L, sK, sK, sK, sK,
    0, 0⟩

/-- Acemoglu, Proposition 15.14 and MS p. 594, **link to Uzawa's theorem**: on the constant
growth path, output `Y(t) = F(N_K K(t), N_L(t) L)` (`F` with constant returns) with
`N_K ≡ N_K⁰`, `N_L = N_L⁰e^{s_K t}`, `K = K⁰e^{s_K t}`, investment `s_K K`, consumption
`Y − s_K K ≥ 0`, fits EG's `BalancedGrowthData` (`laborAugmenting_cgpData`); Uzawa's
labour-augmenting representation
(`UzawaModern.Uzawa.BalancedGrowthData.labor_augmenting_representation`) then writes output with
the date-0 technology and labour-augmenting index `A(t) = e^{s_K t} = N_L(t)/N_L⁰`. -/
theorem proposition_15_14_uzawa {F : ℝ → ℝ → ℝ}
    (hF : ∀ a x y, 0 < x → 0 < y → 0 < a → F (a * x) (a * y) = a * F x y)
    {NK0 NL0 K0 L sK : ℝ} (hNK0 : 0 < NK0) (hNL0 : 0 < NL0) (hK0 : 0 < K0) (hL : 0 < L)
    (hsK : 0 < sK) (hC : sK * K0 ≤ F (NK0 * K0) (NL0 * L)) (t : ℝ) (ht : 0 ≤ t) :
    (laborAugmenting_cgpData F NK0 NL0 K0 L sK).technology t =
        NL0 * Real.exp (sK * t) / NL0 ∧
      (laborAugmenting_cgpData F NK0 NL0 K0 L sK).output t =
        F (NK0 * (laborAugmenting_cgpData F NK0 NL0 K0 L sK).capital t)
          (NL0 * ((laborAugmenting_cgpData F NK0 NL0 K0 L sK).technology t *
            (laborAugmenting_cgpData F NK0 NL0 K0 L sK).labor t)) := by
  set p := laborAugmenting_cgpData F NK0 NL0 K0 L sK with hp
  have htech : p.technology t = Real.exp (sK * t) := by
    simp [p, laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.technology]
  refine ⟨by rw [htech]; field_simp, ?_⟩
  have key := p.labor_augmenting_representation (F := fun K X s =>
      F (NK0 * K) (NL0 * Real.exp (sK * s) * X)) hK0 hL
    (show 0 ≤ F (NK0 * K0) (NL0 * L) - sK * K0 by linarith)
    (show 0 < sK * K0 by positivity) (fun s _ => ?_) (fun s _ => ?_)
    (fun s _ => ?_) (fun K X a hK hX ha => ?_) t ht
  · rw [key]
    simp [p, laborAugmenting_cgpData]
  · simp [p, laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.output,
      UzawaModern.Uzawa.BalancedGrowthData.consumption,
      UzawaModern.Uzawa.BalancedGrowthData.investment, UzawaModern.Uzawa.trajectory]
    ring
  · have h := UzawaModern.Uzawa.hasDerivAt_trajectory K0 sK 0 s
    have e : p.investment s - p.depreciation * p.capital s =
        sK * UzawaModern.Uzawa.trajectory K0 sK 0 s := by
      rw [hp]
      simp only [laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.investment,
        UzawaModern.Uzawa.BalancedGrowthData.capital, UzawaModern.Uzawa.trajectory]
      ring
    rw [e]
    exact h
  · simp only [p, laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.output,
      UzawaModern.Uzawa.BalancedGrowthData.capital, UzawaModern.Uzawa.BalancedGrowthData.labor,
      UzawaModern.Uzawa.trajectory, sub_zero, zero_mul, Real.exp_zero, mul_one]
    rw [show NK0 * (K0 * Real.exp (sK * s)) = Real.exp (sK * s) * (NK0 * K0) by ring,
      show NL0 * Real.exp (sK * s) * L = Real.exp (sK * s) * (NL0 * L) by ring,
      hF _ _ _ (by positivity) (by positivity) (Real.exp_pos _)]
    ring
  · simp only [p, laborAugmenting_cgpData, mul_zero, Real.exp_zero, mul_one]
    rw [show NK0 * (a * K) = a * (NK0 * K) by ring, show NL0 * (a * X) = a * (NL0 * X) by ring]
    exact hF _ _ _ (by positivity) (by positivity) ha

/-- Non-vacuity of `proposition_15_14_uzawa`: the linear (constant-returns) technology
`F(x, y) = x + y` with `N_K⁰ = N_L⁰ = K⁰ = L = 1`, `s_K = 1/2` satisfies its hypotheses. -/
theorem proposition_15_14_uzawa_instance :
    (∀ a x y : ℝ, 0 < x → 0 < y → 0 < a → (a * x) + (a * y) = a * (x + y)) ∧
      (1 / 2 : ℝ) * 1 ≤ (1 * 1) + (1 * 1) :=
  ⟨fun a x y _ _ _ => by ring, by norm_num⟩

end LaborAugmentingCGP

end Acemoglu.DirectedTechnicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Jones's Pareto approach to labour-augmenting technical change (Acemoglu, §15.8)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.8 (MS pp. 595–600), with
Exercises 15.30–15.32. Ideas `(a_i, b_i)` are Leontief techniques `Y = min{b_i K, a_i L}` (15.50)
with independent Pareto coefficients. The Pareto law is Mathlib's `paretoMeasure t r` (scale `t`,
index `r`), whose survival function is `(x/t)^{−r}` for `x ≥ t` (`jonesPareto_measure_Ioi`); the
book's `G(y) = 1 − B y^{−α}` is the case `B = t^α`.

* (15.50)/(15.53): the Leontief technique and the global production function
  (`jonesPareto_leontief`, `jonesPareto_global`).
* (15.51): for independent Pareto `a`, `b`, `Pr[a > a₀, b > b₀] = (b₀/γ_b)^{−β}(a₀/γ_a)^{−α}`
  above the scales (`equation_15_51`; all thresholds: `jonesPareto_joint_survival`).
* (15.52), corrected: `Pr[Ỹ ≤ y] = 1 − γK^βL^α y^{−(α+β)}` for `y ≥ max{γ_b K, γ_a L}`
  (`equation_15_52`); with the printed `min` it is false (`equation_15_52_printed_false`).
* (15.54): the maximum of `N` independent draws has CDF `H^N` (`equation_15_54`); it tends to `0`
  pointwise when `H < 1` (`equation_15_54_tendsto_zero`).
* (15.55)–(15.56): with `n(N) = (γN K^βL^α)^{1/(α+β)}`, `H(n y)^N = (1 − y^{−(α+β)}/N)^N`
  (`equation_15_55`) and `Pr[max ≤ n(N)y] → exp(−y^{−(α+β)})` (`equation_15_56`, from Mathlib's
  `Real.tendsto_one_add_div_pow_exp`); the Fréchet CDF and its limits (`jonesPareto_frechet`).
  Non-vacuity: an iid Pareto sequence (`jonesPareto_iid_instance`).
* Footnote 3, p. 599, **false as stated**: without normalisation the maximum of iid Pareto draws
  has no limiting distribution (`footnote_15_3_printed_false`).
* **Exercise 15.30**: a three-idea economy where using two ideas beats the best single one, so the
  competitive allocation uses several ideas and (15.53) is not the aggregate (`exercise_15_30`).
* **Exercise 15.31**, corrected: the Pareto variance is finite iff `α > 2`
  (`exercise_15_31`); printed "infinite" is false (`exercise_15_31_printed_false`).
* **Exercise 15.32**: `E[y | y > y₀] = αy₀/(α − 1)` for `α > 1` (`exercise_15_32`); the
  conditional mean is infinite iff `α ≤ 1` (`exercise_15_32_integrable_iff`).
-/

namespace Acemoglu.DirectedTechnicalChange

open MeasureTheory ProbabilityTheory Real Filter Topology Set

section JonesParetoLaw

/-- On `(x, ∞)` with `x ≥ t > 0`, the Pareto density is `r t^r y^{−(r+1)}`. -/
theorem jonesPareto_pdf_eq {t r x y : ℝ} (htx : t ≤ x) (hy : x < y) :
    paretoPDFReal t r y = r * t ^ r * y ^ (-(r + 1)) := by
  simp [paretoPDFReal, htx.trans hy.le]

/-- `∫_{(x,∞)} r t^r y^{−(r+1)} dy = (x/t)^{−r}` for `0 < t`, `0 < r`, `0 < x`. -/
theorem jonesPareto_integral_tail {t r x : ℝ} (ht : 0 < t) (hr : 0 < r) (hx : 0 < x) :
    ∫ y in Ioi x, r * t ^ r * y ^ (-(r + 1)) = (x / t) ^ (-r) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx,
    Real.div_rpow hx.le ht.le, Real.rpow_neg ht.le]
  have h1 : -(r + 1) + 1 = -r := by ring
  rw [h1, Real.rpow_neg hx.le]
  have : 0 < t ^ r := by positivity
  field_simp

/-- Acemoglu, §15.8, MS p. 597: the Pareto survival function, `P(y > x) = (x/t)^{−r}` for
`x ≥ t`. -/
theorem jonesPareto_measure_Ioi {t r x : ℝ} (ht : 0 < t) (hr : 0 < r) (htx : t ≤ x) :
    paretoMeasure t r (Ioi x) = ENNReal.ofReal ((x / t) ^ (-r)) := by
  have hx : 0 < x := ht.trans_le htx
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun y => ENNReal.ofReal
    (r * t ^ r * y ^ (-(r + 1)))) (fun y hy => by
      simp only [paretoPDF]; rw [jonesPareto_pdf_eq htx hy])]
  rw [← ofReal_integral_eq_lintegral_ofReal, jonesPareto_integral_tail ht hr hx]
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have : 0 < y := hx.trans hy
    simp only [Pi.zero_apply]
    positivity

/-- The Pareto survival function on all of `ℝ`: `(x/t)^{−r}` above the scale, `1` below. -/
noncomputable def jonesPareto_survival (t r x : ℝ) : ℝ :=
  if t ≤ x then (x / t) ^ (-r) else 1

theorem jonesPareto_measureReal_Ioi {t r x : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (paretoMeasure t r).real (Ioi x) = jonesPareto_survival t r x := by
  have := isProbabilityMeasure_paretoMeasure ht hr
  unfold jonesPareto_survival
  split_ifs with htx
  · rw [measureReal_def, jonesPareto_measure_Ioi ht hr htx, ENNReal.toReal_ofReal]
    have : 0 < x := ht.trans_le htx
    positivity
  · push Not at htx
    have h1 : paretoMeasure t r (Ioi t) = 1 := by
      rw [jonesPareto_measure_Ioi ht hr le_rfl, div_self ht.ne', Real.one_rpow,
        ENNReal.ofReal_one]
    have h2 : paretoMeasure t r (Ioi x) = 1 :=
      le_antisymm prob_le_one (h1 ▸ measure_mono (Ioi_subset_Ioi htx.le))
    rw [measureReal_def, h2, ENNReal.toReal_one]

theorem jonesPareto_survival_pos {t r x : ℝ} (ht : 0 < t) : 0 < jonesPareto_survival t r x := by
  unfold jonesPareto_survival
  split_ifs with h
  · have : 0 < x := ht.trans_le h
    positivity
  · exact one_pos

end JonesParetoLaw

section JonesParetoLeontief

/-- Acemoglu, (15.50), MS p. 597: output from idea `(a, b)` with Leontief technology,
`min{bK, aL}`. -/
noncomputable def jonesPareto_leontief (a b K L : ℝ) : ℝ := min (b * K) (a * L)

/-- Acemoglu, (15.53), MS p. 598: the global production function with `N` ideas and a single
idea in use, `max_{i<N} min{b_i K, a_i L}`. -/
noncomputable def jonesPareto_global (a b : ℕ → ℝ) (N : ℕ) (K L : ℝ) : ℝ :=
  ⨆ i : Fin N, jonesPareto_leontief (a i) (b i) K L

/-- Acemoglu, (15.53)–(15.54), MS p. 598: with `N ≥ 1` ideas, global output is at most `y` iff
every idea produces at most `y`. -/
theorem jonesPareto_global_le_iff {a b : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {K L y : ℝ} :
    jonesPareto_global a b N K L ≤ y ↔ ∀ i < N, jonesPareto_leontief (a i) (b i) K L ≤ y := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold jonesPareto_global
  rw [ciSup_le_iff (Set.finite_range _).bddAbove]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

end JonesParetoLeontief

section JonesParetoJoint

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For independent `a`, `b` with Pareto laws `(γ_a, α)` and `(γ_b, β)`, the joint survival
function is the product of the marginal ones at every threshold. -/
theorem jonesPareto_joint_survival {P : Measure Ω} [IsProbabilityMeasure P] {a b : Ω → ℝ}
    {γa γb α β : ℝ} (hγa : 0 < γa) (hγb : 0 < γb) (hα : 0 < α) (hβ : 0 < β)
    (ha : Measurable a) (hb : Measurable b) (hind : IndepFun a b P)
    (hla : P.map a = paretoMeasure γa α) (hlb : P.map b = paretoMeasure γb β) (a0 b0 : ℝ) :
    P.real {ω | a0 < a ω ∧ b0 < b ω} =
      jonesPareto_survival γb β b0 * jonesPareto_survival γa α a0 := by
  have hset : {ω | a0 < a ω ∧ b0 < b ω} = a ⁻¹' Ioi a0 ∩ b ⁻¹' Ioi b0 := by ext; simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi
    measurableSet_Ioi, ENNReal.toReal_mul, ← Measure.map_apply ha measurableSet_Ioi,
    ← Measure.map_apply hb measurableSet_Ioi, hla, hlb, ← measureReal_def, ← measureReal_def,
    jonesPareto_measureReal_Ioi hγa hα, jonesPareto_measureReal_Ioi hγb hβ]
  ring

/-- Acemoglu, (15.51), MS p. 598: for independent Pareto coefficients and thresholds above the
scales, `Pr[a_i > a and b_i > b] = (b/γ_b)^{−β}(a/γ_a)^{−α}`. (The book writes `≥`; the
laws are continuous, so this makes no difference.) -/
theorem equation_15_51 {P : Measure Ω} [IsProbabilityMeasure P] {a b : Ω → ℝ}
    {γa γb α β a0 b0 : ℝ} (hγa : 0 < γa) (hγb : 0 < γb) (hα : 0 < α) (hβ : 0 < β)
    (ha : Measurable a) (hb : Measurable b) (hind : IndepFun a b P)
    (hla : P.map a = paretoMeasure γa α) (hlb : P.map b = paretoMeasure γb β)
    (ha0 : γa ≤ a0) (hb0 : γb ≤ b0) :
    P.real {ω | a0 < a ω ∧ b0 < b ω} = (b0 / γb) ^ (-β) * (a0 / γa) ^ (-α) := by
  rw [jonesPareto_joint_survival hγa hγb hα hβ ha hb hind hla hlb]
  simp [jonesPareto_survival, ha0, hb0]

/-- Acemoglu, (15.52), MS p. 598, **corrected**: the output `Ỹ = min{bK, aL}` of one idea has
`Pr[Ỹ ≤ y] = 1 − γK^βL^α y^{−(α+β)}`, `γ = γ_a^α γ_b^β`, for `y ≥ max{γ_b K, γ_a L}` (the book
prints `min`). -/
theorem equation_15_52 {P : Measure Ω} [IsProbabilityMeasure P] {a b : Ω → ℝ}
    {γa γb α β K L y : ℝ} (hγa : 0 < γa) (hγb : 0 < γb) (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < K) (hL : 0 < L) (ha : Measurable a) (hb : Measurable b) (hind : IndepFun a b P)
    (hla : P.map a = paretoMeasure γa α) (hlb : P.map b = paretoMeasure γb β)
    (hy : max (γb * K) (γa * L) ≤ y) :
    P.real {ω | jonesPareto_leontief (a ω) (b ω) K L ≤ y} =
      1 - γa ^ α * γb ^ β * K ^ β * L ^ α * y ^ (-(α + β)) := by
  have hyK : γb ≤ y / K := by rw [le_div_iff₀ hK]; linarith [le_max_left (γb * K) (γa * L)]
  have hyL : γa ≤ y / L := by rw [le_div_iff₀ hL]; linarith [le_max_right (γb * K) (γa * L)]
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) (le_max_left (γb * K) (γa * L) |>.trans hy)
  have hcompl : {ω | jonesPareto_leontief (a ω) (b ω) K L ≤ y} =
      {ω | y / L < a ω ∧ y / K < b ω}ᶜ := by
    ext ω
    simp only [jonesPareto_leontief, Set.mem_ofPred_eq, Set.mem_compl_iff, min_le_iff,
      not_and_or, not_lt, le_div_iff₀ hK, le_div_iff₀ hL]
    exact or_comm
  have hmeas : MeasurableSet {ω | y / L < a ω ∧ y / K < b ω} :=
    (measurableSet_lt measurable_const ha).inter (measurableSet_lt measurable_const hb)
  rw [hcompl, measureReal_compl hmeas, probReal_univ,
    equation_15_51 hγa hγb hα hβ ha hb hind hla hlb hyL hyK]
  congr 1
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  ring

/-- Two independent Pareto(1, 1) coordinates on `Fin 2 → ℝ` (a concrete instance of the
hypotheses of `equation_15_51`–`equation_15_52`). -/
theorem jonesPareto_pair_instance :
    IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1) ∧
      IndepFun (fun ω : Fin 2 → ℝ => ω 0) (fun ω => ω 1)
        (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1) ∧
      (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1).map (fun ω => ω 0) = paretoMeasure 1 1 ∧
      (Measure.pi fun _ : Fin 2 => paretoMeasure 1 1).map (fun ω => ω 1) = paretoMeasure 1 1 := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  refine ⟨inferInstance, ?_, (measurePreserving_eval _ 0).map_eq,
    (measurePreserving_eval _ 1).map_eq⟩
  have h := iIndepFun_pi (μ := fun _ : Fin 2 => paretoMeasure 1 1)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  exact h.indepFun (by decide : (0 : Fin 2) ≠ 1)

/-- Acemoglu, (15.52), MS p. 598, **printed range false**: with `y ≥ min{γ_b K, γ_a L}` only, the
formula fails. Instance: `γ_a = γ_b = α = β = 1`, `K = 2`, `L = 1`, `y = 3/2`; then
`Pr[Ỹ ≤ y] = 1/3` while the formula gives `1/9`. -/
theorem equation_15_52_printed_false :
    ¬ ∀ (P : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure P] (a b : (Fin 2 → ℝ) → ℝ)
      (γa γb α β K L y : ℝ), 0 < γa → 0 < γb → 0 < α → 0 < β → 0 < K → 0 < L →
      Measurable a → Measurable b → IndepFun a b P → P.map a = paretoMeasure γa α →
      P.map b = paretoMeasure γb β → min (γb * K) (γa * L) ≤ y →
      P.real {ω | jonesPareto_leontief (a ω) (b ω) K L ≤ y} =
        1 - γa ^ α * γb ^ β * K ^ β * L ^ α * y ^ (-(α + β)) := by
  intro H
  obtain ⟨hP, hind, hla, hlb⟩ := jonesPareto_pair_instance
  have h := H _ (fun ω => ω 0) (fun ω => ω 1) 1 1 1 1 2 1 (3 / 2) one_pos one_pos one_pos
    one_pos two_pos one_pos (measurable_pi_apply 0) (measurable_pi_apply 1) hind hla hlb
    (by norm_num)
  have hcompl : {ω : Fin 2 → ℝ | jonesPareto_leontief (ω 0) (ω 1) 2 1 ≤ 3 / 2} =
      {ω | 3 / 2 < ω 0 ∧ 3 / 4 < ω 1}ᶜ := by
    ext ω
    simp only [jonesPareto_leontief, Set.mem_ofPred_eq, Set.mem_compl_iff, min_le_iff,
      not_and_or, not_lt]
    constructor <;> rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hmeas : MeasurableSet {ω : Fin 2 → ℝ | 3 / 2 < ω 0 ∧ 3 / 4 < ω 1} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  rw [hcompl, measureReal_compl hmeas, probReal_univ,
    jonesPareto_joint_survival one_pos one_pos one_pos one_pos (measurable_pi_apply 0)
      (measurable_pi_apply 1) hind hla hlb] at h
  simp only [jonesPareto_survival] at h
  norm_num at h

end JonesParetoJoint

section JonesParetoMaximum

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Acemoglu, (15.54), MS p. 598: if `Y_0, Y_1, …` are independent with common CDF `H`, the
maximum of the first `N` has CDF `H^N`: `Pr[Y_i ≤ y for all i < N] = H(y)^N`. -/
theorem equation_15_54 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {H : ℝ → ℝ} (hind : iIndepFun Y P) (hH : ∀ i y, P.real {ω | Y i ω ≤ y} = H y)
    (N : ℕ) (y : ℝ) :
    P.real {ω | ∀ i < N, Y i ω ≤ y} = H y ^ N := by
  have hset : {ω | ∀ i < N, Y i ω ≤ y} = ⋂ i ∈ Finset.range N, Y i ⁻¹' Iic y := by
    ext ω; simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  have : ∀ i ∈ Finset.range N, (P (Y i ⁻¹' Iic y)).toReal = H y := fun i _ => by
    rw [← measureReal_def, ← hH i y]; rfl
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]

/-- Acemoglu, §15.8, MS p. 598: when `0 ≤ H(y) < 1`, `H(y)^N → 0`: without normalisation the
maximum of the draws grows without bound. -/
theorem equation_15_54_tendsto_zero {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) :
    Tendsto (fun N : ℕ => h ^ N) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

/-- Acemoglu, (15.55), MS p. 599: with `H(z) = 1 − c z^{−s}` (`c = γK^βL^α`, `s = α + β`) and
the normaliser `n = (cN)^{1/s}`, `H(n y)^N = (1 − y^{−s}/N)^N`. -/
theorem equation_15_55 {c s y : ℝ} {N : ℕ} (hc : 0 < c) (hs : 0 < s) (hy : 0 < y) (hN : 0 < N) :
    (1 - c * ((c * N) ^ (1 / s) * y) ^ (-s)) ^ N = (1 - y ^ (-s) / N) ^ N := by
  congr 2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
  field_simp
  ring

/-- Acemoglu, (15.56)–(15.57), MS p. 599: **the Fréchet limit**. Let `Y_0, Y_1, …` be independent
with `Pr[Y_i ≤ z] = 1 − c z^{−s}` for all `z ≥ z̄` (`c > 0`, `s = α + β > 0`; (15.52) above
`max{γ_b K, γ_a L}`). Then for every `y > 0`,
`Pr[max_{i<N} Y_i ≤ (cN)^{1/s} y] → exp(−y^{−s})` as `N → ∞`. -/
theorem equation_15_56 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {c s zbar y : ℝ} (hc : 0 < c) (hs : 0 < s) (hy : 0 < y)
    (hind : iIndepFun Y P)
    (hH : ∀ i z, zbar ≤ z → P.real {ω | Y i ω ≤ z} = 1 - c * z ^ (-s)) :
    Tendsto (fun N : ℕ => P.real {ω | ∀ i < N, Y i ω ≤ (c * N) ^ (1 / s) * y}) atTop
      (𝓝 (Real.exp (-y ^ (-s)))) := by
  have hlim := Real.tendsto_one_add_div_pow_exp (-y ^ (-s))
  -- eventually the normalised threshold exceeds `z̄`
  have hgrow : Tendsto (fun N : ℕ => (c * N) ^ (1 / s) * y) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).atTop_mul_const hy
  refine hlim.congr' ?_
  filter_upwards [hgrow.eventually_ge_atTop zbar, eventually_gt_atTop 0] with N hN hN0
  -- the first `N` draws, above `z̄`, are iid with CDF `1 − c z^{−s}`
  have hset : {ω | ∀ i < N, Y i ω ≤ (c * N) ^ (1 / s) * y} =
      ⋂ i ∈ Finset.range N, Y i ⁻¹' Iic ((c * N) ^ (1 / s) * y) := by ext ω; simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  have : ∀ i ∈ Finset.range N, (P (Y i ⁻¹' Iic ((c * N) ^ (1 / s) * y))).toReal =
      1 - c * ((c * N) ^ (1 / s) * y) ^ (-s) := fun i _ => by
    rw [← measureReal_def, ← hH i _ hN]; rfl
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range,
    equation_15_55 hc hs hy hN0]
  congr 2
  ring

/-- Acemoglu, (15.56)–(15.57), MS p. 599: the Fréchet CDF `exp(−y^{−s})` (`s > 0`) is a
distribution function on `(0, ∞)`: it tends to `1` as `y → ∞` and to `0` as `y → 0⁺`. -/
theorem jonesPareto_frechet {s : ℝ} (hs : 0 < s) :
    Tendsto (fun y => Real.exp (-y ^ (-s))) atTop (𝓝 1) ∧
      Tendsto (fun y => Real.exp (-y ^ (-s))) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have h := (tendsto_rpow_neg_atTop hs).neg
    rw [neg_zero] at h
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2
  · have h1 : Tendsto (fun y : ℝ => y ^ (-s)) (𝓝[>] 0) atTop := by
      have := (tendsto_rpow_atTop hs).comp tendsto_inv_nhdsGT_zero
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp, Real.inv_rpow (le_of_lt hy), Real.rpow_neg (le_of_lt hy)]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

/-- Non-vacuity of `equation_15_54`–`equation_15_56`: the coordinates of `ℕ → ℝ` under the
infinite product of `paretoMeasure t r` are independent with common Pareto law; above `t` their
CDF is `1 − t^r z^{−r}`, the form required in `equation_15_56` with `c = t^r`, `s = r`. -/
theorem jonesPareto_iid_instance {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
    iIndepFun (fun i (ω : ℕ → ℝ) => ω i) (Measure.infinitePi fun _ => paretoMeasure t r) ∧
      ∀ i z, t ≤ z → (Measure.infinitePi fun _ => paretoMeasure t r).real
        {ω : ℕ → ℝ | ω i ≤ z} = 1 - t ^ r * z ^ (-r) := by
  intro hP
  refine ⟨iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id), fun i z hz => ?_⟩
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ => paretoMeasure t r) i
  have hset : {ω : ℕ → ℝ | ω i ≤ z} = (fun ω : ℕ → ℝ => ω i) ⁻¹' (Ioi z)ᶜ := by
    ext ω; simp
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply i)
    measurableSet_Ioi.compl, hmap, ← measureReal_def, measureReal_compl measurableSet_Ioi,
    probReal_univ, jonesPareto_measureReal_Ioi ht hr]
  simp only [jonesPareto_survival, hz, ↓reduceIte]
  rw [Real.div_rpow (ht.trans_le hz).le ht.le, Real.rpow_neg ht.le]
  field_simp

end JonesParetoMaximum

section JonesParetoFootnote

/-- The Pareto CDF is strictly below `1` everywhere. -/
theorem jonesPareto_cdf_lt_one {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (y : ℝ) :
    cdf (paretoMeasure t r) y < 1 := by
  have := isProbabilityMeasure_paretoMeasure ht hr
  rw [cdf_eq_real, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    jonesPareto_measureReal_Ioi ht hr]
  linarith [jonesPareto_survival_pos (r := r) (x := y) ht]

/-- Acemoglu, footnote 3, MS p. 599, **false as stated**: "regardless of `F`, the distribution of
the highest of `N` independent draws converges to Weibull, Gumbel or Fréchet". Without
normalisation, for the Pareto law itself `F(y)^N → 0` at every `y`, so the maximum has no
limiting distribution function at all (a limit `G` would have to tend to `1` at `∞`). (With
affine normalisation, a non-degenerate limit exists only for some `F`: Fisher–Tippett–Gnedenko.) -/
theorem footnote_15_3_printed_false {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ¬ ∃ G : ℝ → ℝ, Tendsto G atTop (𝓝 1) ∧
      ∀ y, Tendsto (fun N : ℕ => cdf (paretoMeasure t r) y ^ N) atTop (𝓝 (G y)) := by
  rintro ⟨G, hG1, hG⟩
  have hzero : ∀ y, G y = 0 := fun y =>
    tendsto_nhds_unique (hG y) (equation_15_54_tendsto_zero (cdf_nonneg _ y)
      (jonesPareto_cdf_lt_one ht hr y))
  rw [show G = fun _ => 0 from funext hzero] at hG1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hG1)

end JonesParetoFootnote

section JonesParetoMoments

/-- `(pdf y).toReal = pdf_real y`. -/
theorem jonesPareto_pdf_toReal (t r y : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (paretoPDF t r y).toReal = paretoPDFReal t r y :=
  ENNReal.toReal_ofReal (paretoPDFReal_nonneg ht hr y)

/-- Integrability against the Pareto law reduces to integrability of `pdf · g` on `(t, ∞)`. -/
theorem jonesPareto_integrable_iff {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (g : ℝ → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    IntegrableOn g s (paretoMeasure t r) ↔
      IntegrableOn (fun y => paretoPDFReal t r y * g y) s := by
  rw [IntegrableOn, paretoMeasure, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul'
      (show Measurable (paretoPDF t r) from (measurable_paretoPDFReal t r).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpdf : ∀ x, (ENNReal.ofReal (paretoPDFReal t r x)).toReal = paretoPDFReal t r x :=
    fun x => ENNReal.toReal_ofReal (paretoPDFReal_nonneg ht.le hr.le x)
  simp only [smul_eq_mul, paretoPDF, hpdf]
  rfl

/-- Acemoglu, Exercise 15.31, MS p. 610, **corrected**: the Pareto law with scale `t` and index
`α` has finite variance iff `α > 2`. -/
theorem exercise_15_31 {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    evariance id (paretoMeasure t α) < ⊤ ↔ 2 < α := by
  have := isProbabilityMeasure_paretoMeasure ht hα
  rw [evariance_lt_top_iff_memLp aestronglyMeasurable_id,
    memLp_two_iff_integrable_sq aestronglyMeasurable_id, ← integrableOn_univ,
    jonesPareto_integrable_iff ht hα _ _ MeasurableSet.univ]
  have heq : (fun y => paretoPDFReal t α y * id y ^ 2) =
      (Ici t).indicator (fun y => α * t ^ α * y ^ (1 - α)) := by
    funext y
    simp only [Set.indicator, Set.mem_Ici, paretoPDFReal, id]
    split_ifs with h
    · have hy : 0 < y := ht.trans_le h
      rw [show (1 - α) = -(α + 1) + 2 by ring, Real.rpow_add hy, Real.rpow_two]
      ring
    · ring
  rw [heq, integrableOn_univ, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  rw [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)),
    ← IntegrableOn, integrableOn_Ioi_rpow_iff ht]
  constructor <;> intro h <;> linarith

/-- Acemoglu, p. 597 and Exercise 15.31, MS pp. 597, 610, **printed claim false**: "the variance
of a Pareto-distributed variable is infinite" fails for `α = 3`. -/
theorem exercise_15_31_printed_false :
    ¬ ∀ t α : ℝ, 0 < t → 0 < α → evariance id (paretoMeasure t α) = ⊤ := by
  intro H
  have h := (exercise_15_31 one_pos (by norm_num : (0 : ℝ) < 3)).2 (by norm_num)
  rw [H 1 3 one_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- Acemoglu, Exercise 15.32, MS p. 610: the conditional mean `E[y | y > y₀]` is finite iff
`α > 1`: `y` is integrable on `(y₀, ∞)` (`y₀ ≥ t`) iff `α > 1`. -/
theorem exercise_15_32_integrable_iff {t α y0 : ℝ} (ht : 0 < t) (hα : 0 < α) (hy0 : t ≤ y0) :
    IntegrableOn (fun y => y) (Ioi y0) (paretoMeasure t α) ↔ 1 < α := by
  have hy0p : 0 < y0 := ht.trans_le hy0
  rw [jonesPareto_integrable_iff ht hα _ _ measurableSet_Ioi]
  have heq : EqOn (fun y => paretoPDFReal t α y * y) (fun y => α * t ^ α * y ^ (-α)) (Ioi y0) := by
    intro y hy
    have hyp : 0 < y := hy0p.trans hy
    simp only
    rw [jonesPareto_pdf_eq hy0 hy, show -α = -(α + 1) + 1 by ring, Real.rpow_add hyp,
      Real.rpow_one]
    ring
  rw [integrableOn_congr_fun heq measurableSet_Ioi, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)), ← IntegrableOn,
    integrableOn_Ioi_rpow_iff hy0p]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 15.32, MS p. 610: for `α > 1` and `y₀ ≥ t`,
`E[y | y > y₀] = (∫_{y>y₀} y dP)/P(y > y₀) = α y₀/(α − 1)`, proportional to `y₀`. (The book's
display has a stray factor `C^{−α}`.) -/
theorem exercise_15_32 {t α y0 : ℝ} (ht : 0 < t) (hα : 1 < α) (hy0 : t ≤ y0) :
    (∫ y in Ioi y0, y ∂(paretoMeasure t α)) / (paretoMeasure t α).real (Ioi y0) =
      α * y0 / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hy0p : 0 < y0 := ht.trans_le hy0
  rw [jonesPareto_measureReal_Ioi ht hα0]
  simp only [jonesPareto_survival, hy0, ↓reduceIte]
  rw [paretoMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul'
    _ (show Measurable (paretoPDF t α) from (measurable_paretoPDFReal t α).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : EqOn (fun y => (paretoPDF t α y).toReal • y) (fun y => α * t ^ α * y ^ (-α))
      (Ioi y0) := by
    intro y hy
    have hyp : 0 < y := hy0p.trans hy
    simp only [smul_eq_mul, paretoPDF]
    rw [ENNReal.toReal_ofReal (paretoPDFReal_nonneg ht.le hα0.le y), jonesPareto_pdf_eq hy0 hy,
      show -α = -(α + 1) + 1 by ring, Real.rpow_add hyp,
      Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hy0p, Real.div_rpow hy0p.le ht.le,
    Real.rpow_neg hy0p.le, Real.rpow_neg ht.le, show -α + 1 = -(α - 1) by ring,
    Real.rpow_neg hy0p.le]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : y0 ^ (α - 1) * y0 = y0 ^ α := by
    rw [← Real.rpow_add_one hy0p.ne']; ring_nf
  have : 0 < t ^ α := by positivity
  have : 0 < y0 ^ (α - 1) := by positivity
  field_simp
  rw [← h2]

end JonesParetoMoments

section JonesParetoAggregation

/-- Acemoglu, Exercise 15.30, MS p. 610: **with competitive factor markets several ideas are
used.** Three ideas `(a, b)`: `(1, 1)`, `(9/10, 10)`, `(10, 9/10)`, with `K = L = 1`. Used alone,
idea 1 is best (output `1`; the others give `9/10`). Splitting capital and labour between ideas
2 and 3 (`(k, l) = (81/1000, 9/10)` and `(919/1000, 1/10)`) produces `1.6371 > 1`. So
output-maximising (competitive) allocations use more than one idea, and the single-idea global
production function (15.53) understates output: the exact aggregation of §15.8 fails
(part 2). -/
theorem exercise_15_30 :
    jonesPareto_leontief 1 1 1 1 = 1 ∧ jonesPareto_leontief (9 / 10) 10 1 1 = 9 / 10 ∧
      jonesPareto_leontief 10 (9 / 10) 1 1 = 9 / 10 ∧
      (81 / 1000 : ℝ) + 919 / 1000 = 1 ∧ (9 / 10 : ℝ) + 1 / 10 = 1 ∧
      max (jonesPareto_leontief 1 1 1 1)
          (max (jonesPareto_leontief (9 / 10) 10 1 1) (jonesPareto_leontief 10 (9 / 10) 1 1)) <
        min (10 * (81 / 1000)) (9 / 10 * (9 / 10)) +
          min (9 / 10 * (919 / 1000)) (10 * (1 / 10)) := by
  simp only [jonesPareto_leontief]
  norm_num

end JonesParetoAggregation

end Acemoglu.DirectedTechnicalChange

set_option linter.style.longLine false
#print axioms Acemoglu.DirectedTechnicalChange.IsLAugmenting
#print axioms Acemoglu.DirectedTechnicalChange.bias_HasPartials
#print axioms Acemoglu.DirectedTechnicalChange.bias_hasDerivAt_L
#print axioms Acemoglu.DirectedTechnicalChange.bias_hasDerivAt_A
#print axioms Acemoglu.DirectedTechnicalChange.definition_15_lAugmenting_iff
#print axioms Acemoglu.DirectedTechnicalChange.definition_15_hAugmenting_iff
#print axioms Acemoglu.DirectedTechnicalChange.bias_HasPartials_instance
#print axioms Acemoglu.DirectedTechnicalChange.relativeMPH
#print axioms Acemoglu.DirectedTechnicalChange.IsLBiased
#print axioms Acemoglu.DirectedTechnicalChange.IsHBiased
#print axioms Acemoglu.DirectedTechnicalChange.directedCES
#print axioms Acemoglu.DirectedTechnicalChange.directedCES_eq_cesProduction
#print axioms Acemoglu.DirectedTechnicalChange.cesRelativeMPH
#print axioms Acemoglu.DirectedTechnicalChange.bias_sigma_exponent
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_1
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_1
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_sigma_logslope
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_1_hasDerivAt
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_1_bias_deriv
#print axioms Acemoglu.DirectedTechnicalChange.bias_relativeMPH_eventually
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_bias_iff
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_lbias_iff
#print axioms Acemoglu.DirectedTechnicalChange.HasWeakEquilibriumBias
#print axioms Acemoglu.DirectedTechnicalChange.HasStrongEquilibriumBias
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_weak_bias_ces
#print axioms Acemoglu.DirectedTechnicalChange.directedCES_tendsto_leontief
#print axioms Acemoglu.DirectedTechnicalChange.bias_relMP_rewrite
#print axioms Acemoglu.DirectedTechnicalChange.bias_rpow_neg_inv_tendsto
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_leontief_price_zero
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_leontief_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_13
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_monopoly_price
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_15
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_16
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_wage
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_sigma_def
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_sigma_pos
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_sigma_gt_one_iff
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_sigma_lt_one_iff
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_sigma_eq_one_iff
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_eq_of_log_eq
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_18_marginal
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_output_ratio
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_18
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_19
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_19_sigma
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_24
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_24_integral
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_VH_VL
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_25
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_25_mono
#print axioms Acemoglu.DirectedTechnicalChange.bgpTechRatio
#print axioms Acemoglu.DirectedTechnicalChange.bgpTechRatio_pos
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_relProfit_eq
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_27
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_relProfit_lt_one_iff
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_relProfit_gt_one_iff
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_10_iff
#print axioms Acemoglu.DirectedTechnicalChange.sectorReturn
#print axioms Acemoglu.DirectedTechnicalChange.bgpBracket
#print axioms Acemoglu.DirectedTechnicalChange.bgpInterest
#print axioms Acemoglu.DirectedTechnicalChange.bgpGrowth
#print axioms Acemoglu.DirectedTechnicalChange.bgpPrice
#print axioms Acemoglu.DirectedTechnicalChange.bgpBracket_pos
#print axioms Acemoglu.DirectedTechnicalChange.bgpInterest_pos
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_price_pow
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_bgpPrice_return
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_bgpPrice_numeraire
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_interest_unique
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_sectorReturn_strictMono
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_max_return_ge
#print axioms Acemoglu.DirectedTechnicalChange.IsDirectedBGP
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_ratio_of_equal_returns
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_bgp_unique
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_bgp_exists
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_growth_bounds
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_tvc
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_consumption_pos
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_1
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_2
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_30
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_4
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_techRatio_hasDerivAt
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_3
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_3_sigma_one
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_4
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_4_iff
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_30_flatter
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_21_1
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_21_1_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_21_2
#print axioms Acemoglu.DirectedTechnicalChange.directedBaseline_sign_lemma
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_5
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_return_ratio
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_return_order
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_return_order'
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_rate_of_binding
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_3_hint
#print axioms Acemoglu.DirectedTechnicalChange.IsDirectedPath
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_monotoneOn
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_ratio_mono
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_core
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_2_printed_case_impossible
#print axioms Acemoglu.DirectedTechnicalChange.directedTransition_path_instance
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_ces_term
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_ces_duality
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_ces_duality_eq
#print axioms Acemoglu.DirectedTechnicalChange.sectorOutput
#print axioms Acemoglu.DirectedTechnicalChange.plannerNetOutput
#print axioms Acemoglu.DirectedTechnicalChange.plannerYS
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_sector_bound
#print axioms Acemoglu.DirectedTechnicalChange.plannerPrice
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_price_share
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_price_value
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_31
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_6
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_31_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_AK_bound
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_AK_bound_eq
#print axioms Acemoglu.DirectedTechnicalChange.plannerGrowth
#print axioms Acemoglu.DirectedTechnicalChange.directedWelfare_growth_gt
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_5
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_7
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_5_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relPrice
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relProfit
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relWage
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relPrice_pos
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relProfit_eq
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relWage_eq
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_32
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_research_ratio
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_8
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_34_35
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_36
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_Nstar
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_omegaStar
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_clearing
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_Nstar_pos
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_omegaStar_pos
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_clearing_eq
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_37
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_9
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_37_knife_edge
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_37_delta_zero
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_38
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_gstar
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_SLstar
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_SHstar
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_half_sq
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_6
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_6_exists
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_40
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_39
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_39_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_tvc_iff
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_6_tvc
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_10
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_eta_Nstar
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_11_mono
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_11_anti
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_clearing_pow
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_12_2
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_relWage_Nstar
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_WeakBias
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_StrongBias
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_8
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_13
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_two_rpow_lt_one
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_8_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_9
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_9_converse
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_9_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_9_delta_one_empty
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_9_delta_one
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_ode_strictMono
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_rpow_ge_min
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_ode_reach
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_ode_tendsto
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_direction_stable
#print axioms Acemoglu.DirectedTechnicalChange.spilloverDTC_direction_unstable
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_12_1
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_7_stable_below
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_7_stable_above
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_7_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_7_unstable_above
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_7_unstable_below
#print axioms Acemoglu.DirectedTechnicalChange.semiEndogDTC_hasDerivAt_exp_lin
#print axioms Acemoglu.DirectedTechnicalChange.semiEndogDTC_hasDerivAt_exp
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_42
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_15
#print axioms Acemoglu.DirectedTechnicalChange.semiEndogDTC_bgp_exists
#print axioms Acemoglu.DirectedTechnicalChange.semiEndogDTC_output_growth
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_16_solution
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_16_unique
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_16
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_16_superexponential
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_16_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_43
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_44
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_17
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_45
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_10
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_10_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_11
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_11_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_sectorOutput
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_factorPrice
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_profit
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_rpow_combine
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_sectorOutput_eq
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_marginal_product
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_factorPrice_eq
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_profit_share
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_ratio
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_12
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_log_price
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_13
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_22_1
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_47
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_23
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_value_growing
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_47_exact
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_capShare_eq
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_m_const
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_48
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_interest
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_interest_coef_pos
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_interest_eq_coef
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_49
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_24
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_49_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_IsCGP
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_14_necessary
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_14
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_interest_solve
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_14_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_25
#print axioms Acemoglu.DirectedTechnicalChange.laborAugmenting_cgpData
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_14_uzawa
#print axioms Acemoglu.DirectedTechnicalChange.proposition_15_14_uzawa_instance
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_pdf_eq
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_integral_tail
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_measure_Ioi
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_survival
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_measureReal_Ioi
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_survival_pos
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_leontief
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_global
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_global_le_iff
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_joint_survival
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_51
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_52
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_pair_instance
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_52_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_54
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_54_tendsto_zero
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_55
#print axioms Acemoglu.DirectedTechnicalChange.equation_15_56
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_frechet
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_iid_instance
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_cdf_lt_one
#print axioms Acemoglu.DirectedTechnicalChange.footnote_15_3_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_pdf_toReal
#print axioms Acemoglu.DirectedTechnicalChange.jonesPareto_integrable_iff
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_31
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_31_printed_false
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_32_integrable_iff
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_32
#print axioms Acemoglu.DirectedTechnicalChange.exercise_15_30
