/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import LSSearchUnemployment.McCall
import AcemogluDynamicProgramming.ContractionMapping
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Search for ideas (Acemoglu §16.5.2)

A risk-neutral entrepreneur draws techniques `a` from a distribution `H` on `[0, ā]` (a
probability measure on `ℝ` carried by `[0, ā]`, with no density assumed), and either produces
forever with the current technique (value `a/(1 − β)`) or searches once more. The Bellman operator
(16.28) acts on `C([0, ā])`, the bounded continuous functions on `Icc 0 ā` with the sup metric;
the expectation (16.27) integrates `V` against `H` after projecting `ℝ` onto `[0, ā]`.

* (16.26)–(16.28): `ideaSearch_EV`, `ideaSearch_T`; Blackwell's conditions
  (`ideaSearch_T_mono`, `ideaSearch_T_discount`) make `T` a contraction (Theorem 6.9,
  `equation_16_28_contraction`); its unique fixed point (Theorem 6.7, `equation_16_28_unique`) is
  `V(a) = max{a, R}/(1 − β)` (`ideaSearch_V`, `equation_16_28`, `equation_16_26`), with
  `R = ideaSearch_R` the McCall reservation wage at zero income (Ljungqvist–Sargent, reused).
* The digression: by Theorem 6.8 every fixed point is nondecreasing and of the form
  `max{a/(1 − β), k}` (`ideaSearch_fixedPoint_theorem_6_8`); flat on `[0, R]`, then linear with
  slope `1/(1 − β)` (`equation_16_28_flat_linear`, `ideaSearch_V_strictMonoOn`).
* The cutoff rule (`ideaSearch_cutoff_rule`, `ideaSearch_reject_iff`).
* (16.29) `equation_16_29`; (16.30) `equation_16_30_split`, `equation_16_30`,
  `equation_16_30_R` (`R = β/(1 − βH(R)) ∫_{a > R} a dH`); (16.31) `equation_16_31`,
  `equation_16_31_setIntegral`, the unique root `equation_16_31_unique`.
* `γ(R) = β/(1 − β) ∫ (a − R)⁺ dH` (`ideaSearch_gamma`): `γ′(R) = −β(1 − H(R))/(1 − β)`
  wherever `H` is continuous (`ideaSearch_gamma_deriv`), negative when `H(R) < 1`
  (`ideaSearch_gamma_deriv_neg`); `γ` is nonincreasing (`ideaSearch_gamma_antitone`). As printed
  (`γ′ < 0` throughout) it fails at the top of the support: `γ′(1) = 0` for `H` uniform on
  `[0, 1]` (`equation_16_31_gamma_printed_false`).
* `R` is nondecreasing in `β` (`ideaSearch_R_mono_beta`), strictly when `∫ a dH > 0`
  (`ideaSearch_R_strictMono_beta`); for `H = δ₀` it is `0` for every `β`
  (`ideaSearch_R_dirac_zero`).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open Acemoglu.DynamicProgramming (definition_6_1 definition_6_2 theorem_6_7 theorem_6_8
  theorem_6_9_continuous)
open LS.SearchUnemployment (lsCdf lsCdf_le_one lsCdf_nonneg mcVal mcH eq_6_3_3 mc_hstar_eq
  mc_eq_6_3_3_iff mc_h_antitone mc_h_deriv mc_integrable_posPart)
open SargentStachurski.AdditionalApplications (hstar wstar integrable_max_wage)

section SearchForIdeas

variable {H : Measure ℝ} [IsProbabilityMeasure H] {abar β : ℝ}

/-- A distribution on `[0, ā]` has an integrable mean. -/
theorem ideaSearch_integrable_id (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar) : Integrable id H := by
  refine Integrable.mono' (integrable_const abar) aemeasurable_id.aestronglyMeasurable ?_
  filter_upwards [hsupp] with a ha
  rw [Real.norm_eq_abs, id, abs_of_nonneg ha.1]
  exact ha.2

/-- Acemoglu, (16.27), MS p. 636: the expected continuation value `EV = ∫₀^ā V(a) dH(a)` of a
continuous `V` on `[0, ā]` (extended to `ℝ` by projecting onto `[0, ā]`). -/
noncomputable def ideaSearch_EV (H : Measure ℝ) (hā : 0 ≤ abar) (V : Icc 0 abar →ᵇ ℝ) : ℝ :=
  ∫ x, V (projIcc 0 abar hā x) ∂H

theorem ideaSearch_integrable (hā : 0 ≤ abar) (V : Icc 0 abar →ᵇ ℝ) :
    Integrable (fun x => V (projIcc 0 abar hā x)) H :=
  (V.compContinuous ⟨projIcc 0 abar hā, continuous_projIcc⟩).integrable H

/-- Acemoglu, (16.28), MS p. 637: the Bellman operator `TV(a) = max{a/(1 − β), β∫V dH}` on
`C([0, ā])`. -/
noncomputable def ideaSearch_T (H : Measure ℝ) (hā : 0 ≤ abar) (β : ℝ) (V : Icc 0 abar →ᵇ ℝ) :
    Icc 0 abar →ᵇ ℝ :=
  mkOfCompact ⟨fun a => max (a.1 / (1 - β)) (β * ideaSearch_EV H hā V),
    (continuous_subtype_val.div_const _).max continuous_const⟩

omit [IsProbabilityMeasure H] in
theorem ideaSearch_T_apply (hā : 0 ≤ abar) (V : Icc 0 abar →ᵇ ℝ) (a : Icc 0 abar) :
    ideaSearch_T H hā β V a = max (a.1 / (1 - β)) (β * ideaSearch_EV H hā V) := rfl

theorem ideaSearch_EV_mono (hā : 0 ≤ abar) {f g : Icc 0 abar →ᵇ ℝ} (hfg : f ≤ g) :
    ideaSearch_EV H hā f ≤ ideaSearch_EV H hā g :=
  integral_mono (ideaSearch_integrable hā f) (ideaSearch_integrable hā g) fun _ => hfg _

theorem ideaSearch_EV_add_const (hā : 0 ≤ abar) (f : Icc 0 abar →ᵇ ℝ) (c : ℝ) :
    ideaSearch_EV H hā (f + const _ c) = ideaSearch_EV H hā f + c := by
  unfold ideaSearch_EV
  simp only [coe_add, Pi.add_apply, const_apply]
  rw [integral_add (ideaSearch_integrable hā f) (integrable_const c), integral_const]
  simp

/-- Blackwell's monotonicity for (16.28) (MS p. 637). -/
theorem ideaSearch_T_mono (hā : 0 ≤ abar) (hβ0 : 0 ≤ β) {f g : Icc 0 abar →ᵇ ℝ} (hfg : f ≤ g) :
    ideaSearch_T H hā β f ≤ ideaSearch_T H hā β g := fun _ =>
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (ideaSearch_EV_mono hā hfg) hβ0)

/-- Blackwell's discounting for (16.28) (MS p. 637). -/
theorem ideaSearch_T_discount (hā : 0 ≤ abar) (hβ0 : 0 ≤ β) (f : Icc 0 abar →ᵇ ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    ideaSearch_T H hā β (f + const _ c) ≤ ideaSearch_T H hā β f + const _ (β * c) := fun a => by
  change max _ _ ≤ max _ _ + β * c
  rw [ideaSearch_EV_add_const]
  have := mul_nonneg hβ0 hc
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right this))
    (by nlinarith [le_max_right (a.1 / (1 - β)) (β * ideaSearch_EV H hā f)])

/-- Acemoglu, MS p. 637: by Blackwell's sufficient conditions (Theorem 6.9), `T` in (16.28) is a
contraction of modulus `β` on `C([0, ā])`. -/
theorem equation_16_28_contraction (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    definition_6_1 (ideaSearch_T H hā β) β :=
  theorem_6_9_continuous hβ0 hβ1 (fun _ _ hfg => ideaSearch_T_mono hā hβ0.le hfg)
    (fun f _ hc => ideaSearch_T_discount hā hβ0.le f hc)

/-- Acemoglu, MS p. 637: by the contraction mapping theorem (Theorem 6.7), (16.28) has a unique
solution in `C([0, ā])`. -/
theorem equation_16_28_unique (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! V, ideaSearch_T H hā β V = V :=
  theorem_6_7 (equation_16_28_contraction hā hβ0 hβ1)

/-- The cutoff `R`: the McCall reservation wage with zero unemployment income. -/
noncomputable def ideaSearch_R (H : Measure ℝ) [IsProbabilityMeasure H] (hi : Integrable id H)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ℝ :=
  wstar H hi 0 hβ0.le hβ1

/-- The solution `V(a) = max{a, R}/(1 − β)` of (16.28), as an element of `C([0, ā])`. -/
noncomputable def ideaSearch_V (H : Measure ℝ) [IsProbabilityMeasure H] (abar : ℝ)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) : Icc 0 abar →ᵇ ℝ :=
  mkOfCompact ⟨fun a => mcVal H hi 0 hβ0.le hβ1 a.1,
    (continuous_subtype_val.div_const _).max continuous_const⟩

theorem ideaSearch_hstar (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    hstar H hi 0 hβ0.le hβ1 = ideaSearch_R H hi hβ0 hβ1 / (1 - β) := by
  rw [ideaSearch_R, wstar, mul_div_cancel_left₀ _ (sub_pos.2 hβ1).ne']

theorem ideaSearch_V_apply (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Icc 0 abar) :
    ideaSearch_V H abar hi hβ0 hβ1 a =
      max (a.1 / (1 - β)) (ideaSearch_R H hi hβ0 hβ1 / (1 - β)) := by
  change mcVal H hi 0 hβ0.le hβ1 a.1 = _
  rw [mcVal, ideaSearch_hstar]

/-- `EV` of the solution is `∫ max{a, R}/(1 − β) dH`. -/
theorem ideaSearch_EV_V (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) = ∫ x, mcVal H hi 0 hβ0.le hβ1 x ∂H := by
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hx
  rw [projIcc_of_mem hā hx]
  rfl

/-- Acemoglu, (16.29), MS p. 637: at the cutoff the entrepreneur is indifferent,
`R/(1 − β) = β ∫ V dH`. -/
theorem equation_16_29 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 / (1 - β) =
      β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) := by
  rw [ideaSearch_EV_V hā hsupp, ← ideaSearch_hstar hi hβ0 hβ1, mc_hstar_eq hi 0 hβ0.le hβ1,
    zero_add]
  rfl

/-- Acemoglu, (16.28), MS p. 637: `V(a) = max{a, R}/(1 − β)` solves the Bellman equation, and it is
the only solution in `C([0, ā])`. -/
theorem equation_16_28 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_T H hā β (ideaSearch_V H abar hi hβ0 hβ1) = ideaSearch_V H abar hi hβ0 hβ1 ∧
      ∀ W, ideaSearch_T H hā β W = W → W = ideaSearch_V H abar hi hβ0 hβ1 := by
  have hfix : ideaSearch_T H hā β (ideaSearch_V H abar hi hβ0 hβ1) =
      ideaSearch_V H abar hi hβ0 hβ1 := by
    ext a
    rw [ideaSearch_T_apply, ← equation_16_29 hā hsupp, ideaSearch_V_apply]
  refine ⟨hfix, fun W hW => ?_⟩
  obtain ⟨V, -, hV⟩ := equation_16_28_unique (H := H) hā hβ0 hβ1
  exact (hV W hW).trans (hV _ hfix).symm

/-- Acemoglu, (16.26), MS p. 636: the value function satisfies `V(a) = max{a/(1 − β), βEV}`. -/
theorem equation_16_26 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (a : Icc 0 abar) :
    ideaSearch_V H abar hi hβ0 hβ1 a =
      max (a.1 / (1 - β)) (β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1)) := by
  conv_lhs => rw [← (equation_16_28 hā hsupp hi hβ0 hβ1).1]
  rfl

/-- Acemoglu, the digression of MS p. 637 (Theorem 6.8): with `S′` the nondecreasing functions in
`C([0, ā])` (a closed set) and `S″ ⊆ S′` the functions `max{a/(1 − β), k}` (flat, then linear),
`T(S′) ⊆ S″`, so a fixed point of (16.28) is nondecreasing and flat-then-linear. -/
theorem ideaSearch_fixedPoint_theorem_6_8 (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1)
    {V : Icc 0 abar →ᵇ ℝ} (hV : ideaSearch_T H hā β V = V) :
    Monotone V ∧ ∃ k, ∀ a, V a = max (a.1 / (1 - β)) k := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set S' : Set (Icc 0 abar →ᵇ ℝ) := {W | ∀ a b : Icc 0 abar, a ≤ b → W a ≤ W b} with hS'
  set S'' : Set (Icc 0 abar →ᵇ ℝ) := {W | ∃ k, ∀ a, W a = max (a.1 / (1 - β)) k}
  have hcl : IsClosed S' := by
    simp only [hS', Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (lipschitz_eval_const a).continuous (lipschitz_eval_const b).continuous
  have hne : S'.Nonempty := ⟨const _ 0, fun _ _ _ => le_rfl⟩
  have hmaps : MapsTo (ideaSearch_T H hā β) S' S'' := fun W _ =>
    ⟨β * ideaSearch_EV H hā W, fun _ => rfl⟩
  have hsub : S'' ⊆ S' := by
    rintro W ⟨k, hk⟩ a b hab
    rw [hk, hk]
    exact max_le_max (div_le_div_of_nonneg_right (Subtype.coe_le_coe.2 hab) hp.le) le_rfl
  have h := theorem_6_8 (S'' := S'') (equation_16_28_contraction hā hβ0 hβ1) hV hne hcl
    (fun W hW => hsub (hmaps hW))
  exact ⟨fun a b hab => h.1 a b hab, h.2 hmaps hsub⟩

/-- Acemoglu, MS p. 637: `V` is flat at `R/(1 − β)` on `[0, R]` and equals `a/(1 − β)` (slope
`1/(1 − β)`) on `[R, ā]`. -/
theorem equation_16_28_flat_linear (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ a : Icc 0 abar, a.1 ≤ ideaSearch_R H hi hβ0 hβ1 →
      ideaSearch_V H abar hi hβ0 hβ1 a = ideaSearch_R H hi hβ0 hβ1 / (1 - β)) ∧
    ∀ a : Icc 0 abar, ideaSearch_R H hi hβ0 hβ1 ≤ a.1 →
      ideaSearch_V H abar hi hβ0 hβ1 a = a.1 / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [ideaSearch_V_apply]
    exact max_eq_right (div_le_div_of_nonneg_right ha hp.le)
  · rw [ideaSearch_V_apply]
    exact max_eq_left (div_le_div_of_nonneg_right ha hp.le)

/-- Acemoglu, MS p. 637: after its flat portion `V` is strictly increasing. -/
theorem ideaSearch_V_strictMonoOn (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (ideaSearch_V H abar hi hβ0 hβ1) {a | ideaSearch_R H hi hβ0 hβ1 ≤ a.1} := by
  intro a ha b hb hab
  rw [(equation_16_28_flat_linear hi hβ0 hβ1).2 a ha,
    (equation_16_28_flat_linear hi hβ0 hβ1).2 b hb]
  exact div_lt_div_of_pos_right (Subtype.coe_lt_coe.2 hab) (sub_pos.2 hβ1)

/-- Acemoglu, MS p. 637: the cutoff rule; accepting `a` is optimal (`a/(1 − β) ≥ βEV`) iff
`a ≥ R`. -/
theorem ideaSearch_cutoff_rule (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) ≤ a / (1 - β) ↔
      ideaSearch_R H hi hβ0 hβ1 ≤ a := by
  rw [← equation_16_29 hā hsupp, div_le_div_iff_of_pos_right (sub_pos.2 hβ1)]

/-- Acemoglu, MS p. 637: techniques `a < R` are turned down (searching is strictly better). -/
theorem ideaSearch_reject_iff (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    a / (1 - β) < β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) ↔
      a < ideaSearch_R H hi hβ0 hβ1 := by
  rw [← not_le, ← not_le, ideaSearch_cutoff_rule hā hsupp]

/-- The split behind (16.30), MS p. 638: `∫ V dH = R H(R)/(1 − β) + ∫_{a > R} a/(1 − β) dH`. -/
theorem equation_16_30_split (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) =
      ideaSearch_R H hi hβ0 hβ1 * lsCdf H (ideaSearch_R H hi hβ0 hβ1) / (1 - β) +
        ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), x / (1 - β) ∂H := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set R := ideaSearch_R H hi hβ0 hβ1
  rw [ideaSearch_EV_V hā hsupp hi hβ0 hβ1]
  have hI : Integrable (fun x => mcVal H hi 0 hβ0.le hβ1 x) H := integrable_max_wage hi _ _
  rw [← integral_add_compl (measurableSet_Iic (a := R)) hI, compl_Iic]
  have h1 : ∫ x in Iic R, mcVal H hi 0 hβ0.le hβ1 x ∂H = ∫ _ in Iic R, R / (1 - β) ∂H := by
    refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    rw [mcVal, ideaSearch_hstar hi hβ0 hβ1]
    exact max_eq_right (div_le_div_of_nonneg_right hx hp.le)
  have h2 : ∫ x in Ioi R, mcVal H hi 0 hβ0.le hβ1 x ∂H = ∫ x in Ioi R, x / (1 - β) ∂H := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mcVal, ideaSearch_hstar hi hβ0 hβ1]
    exact max_eq_left (div_le_div_of_nonneg_right (le_of_lt hx) hp.le)
  rw [h1, h2, setIntegral_const, smul_eq_mul, lsCdf]
  ring

/-- Acemoglu, (16.30), MS p. 638: `R/(1 − β) = β[R H(R)/(1 − β) + ∫_{a > R} a/(1 − β) dH]`. -/
theorem equation_16_30 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 / (1 - β) =
      β * (ideaSearch_R H hi hβ0 hβ1 * lsCdf H (ideaSearch_R H hi hβ0 hβ1) / (1 - β) +
        ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), x / (1 - β) ∂H) := by
  rw [equation_16_29 hā hsupp hi hβ0 hβ1, equation_16_30_split hā hsupp]

/-- Acemoglu, MS p. 638: `R = β/(1 − βH(R)) ∫_{a > R} a dH`. -/
theorem equation_16_30_R (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 = β / (1 - β * lsCdf H (ideaSearch_R H hi hβ0 hβ1)) *
      ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), x ∂H := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h := equation_16_30 hā hsupp hi hβ0 hβ1
  set R := ideaSearch_R H hi hβ0 hβ1
  set F := lsCdf H R
  have hF : β * F < 1 := by
    have := mul_le_mul_of_nonneg_left (lsCdf_le_one H R) hβ0.le
    linarith
  rw [integral_div] at h
  set I := ∫ x in Ioi R, x ∂H
  have hq : 0 < 1 - β * F := sub_pos.2 hF
  field_simp at h
  rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
  linear_combination h

/-- Acemoglu, (16.31), MS p. 638: `R = β/(1 − β) ∫ (a − R)⁺ dH`. -/
theorem equation_16_31 (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 =
      β / (1 - β) * ∫ x, max (x - ideaSearch_R H hi hβ0 hβ1) 0 ∂H := by
  have := eq_6_3_3 hi 0 hβ0.le hβ1
  rwa [sub_zero] at this

omit [IsProbabilityMeasure H] in
/-- `∫ (a − r)⁺ dH = ∫_{a > r} (a − r) dH`, the form `∫_R^ā (a − R) dH` of (16.31). -/
theorem ideaSearch_posPart_integral (r : ℝ) :
    ∫ x, max (x - r) 0 ∂H = ∫ x in Ioi r, (x - r) ∂H := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases h : r < x
  · rw [indicator_of_mem (mem_Ioi.2 h), max_eq_left (by linarith)]
  · rw [indicator_of_notMem (by simpa using h), max_eq_right (by linarith [not_lt.1 h])]

/-- Acemoglu, (16.31), MS p. 638, as printed: `R = β/(1 − β) ∫_R^ā (a − R) dH`. -/
theorem equation_16_31_setIntegral (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 =
      β / (1 - β) * ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), (x - ideaSearch_R H hi hβ0 hβ1) ∂H := by
  rw [← ideaSearch_posPart_integral]
  exact equation_16_31 hi hβ0 hβ1

/-- Acemoglu, MS p. 639: (16.31) has a unique solution, the cutoff `R`. -/
theorem equation_16_31_unique (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (r : ℝ) :
    r = β / (1 - β) * ∫ x, max (x - r) 0 ∂H ↔ r = ideaSearch_R H hi hβ0 hβ1 := by
  have := mc_eq_6_3_3_iff hi 0 hβ0.le hβ1 r
  rwa [sub_zero] at this

/-- Acemoglu, MS p. 638: the expected benefit of one more search,
`γ(R) = β/(1 − β) ∫_R^ā (a − R) dH`. -/
noncomputable def ideaSearch_gamma (H : Measure ℝ) (β r : ℝ) : ℝ :=
  β / (1 - β) * ∫ x, max (x - r) 0 ∂H

/-- `γ` is nonincreasing (with or without a density). -/
theorem ideaSearch_gamma_antitone (hi : Integrable id H) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Antitone (ideaSearch_gamma H β) :=
  mc_h_antitone hi hβ0 hβ1

/-- Acemoglu, MS p. 638: `γ′(R) = −β/(1 − β) [1 − H(R)]` at every `R > 0` where the distribution
function `H` is continuous (in particular everywhere when `H` has a density). -/
theorem ideaSearch_gamma_deriv (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar) {r : ℝ} (hr : 0 < r)
    (hF : ContinuousAt (lsCdf H) r) :
    HasDerivAt (ideaSearch_gamma H β) (-(β / (1 - β)) * (1 - lsCdf H r)) r :=
  mc_h_deriv (ideaSearch_integrable_id hsupp) (by filter_upwards [hsupp] with x hx using hx.1)
    hr hF

omit [IsProbabilityMeasure H] in
/-- Acemoglu, MS p. 638: `γ′(R) < 0` where moreover `H(R) < 1`. -/
theorem ideaSearch_gamma_deriv_neg (hβ0 : 0 < β) (hβ1 : β < 1) {r : ℝ} (hlt : lsCdf H r < 1) :
    -(β / (1 - β)) * (1 - lsCdf H r) < 0 := by
  have : 0 < β / (1 - β) := div_pos hβ0 (sub_pos.2 hβ1)
  nlinarith

/-- The uniform distribution on `[0, 1]`. -/
theorem ideaSearch_uniform_isProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Measure.restrict_apply, Real.volume_Icc]⟩

/-- Its distribution function is `H(x) = min{x, 1}` for `x ≥ 0`. -/
theorem ideaSearch_uniform_cdf {x : ℝ} (hx : 0 ≤ x) :
    lsCdf (volume.restrict (Icc (0 : ℝ) 1)) x = min x 1 := by
  have e : Iic x ∩ Icc 0 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [lsCdf, measureReal_restrict_apply measurableSet_Iic, e,
    Real.volume_real_Icc_of_le (le_min hx zero_le_one), sub_zero]

/-- Acemoglu, MS p. 638, **as printed** "`γ′(R) = −β(1 − H(R))/(1 − β) < 0`" fails at the top of
the support: for `H` uniform on `[0, ā] = [0, 1]` (a continuous density), `γ′(1) = 0`. The sign
holds where `H(R) < 1` (`ideaSearch_gamma_deriv_neg`), which is all that uniqueness of the root of
(16.31) needs. -/
theorem equation_16_31_gamma_printed_false {β : ℝ} :
    HasDerivAt (ideaSearch_gamma (volume.restrict (Icc (0 : ℝ) 1)) β) 0 1 := by
  have := ideaSearch_uniform_isProb
  have hsupp : ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), a ∈ Icc 0 1 :=
    ae_restrict_mem measurableSet_Icc
  have hF : ContinuousAt (lsCdf (volume.restrict (Icc (0 : ℝ) 1))) 1 := by
    have heq : (fun x => min x 1) =ᶠ[𝓝 (1 : ℝ)] lsCdf (volume.restrict (Icc (0 : ℝ) 1)) :=
      eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun x hx =>
        (ideaSearch_uniform_cdf (le_of_lt hx)).symm
    exact (continuous_id.min continuous_const).continuousAt.congr heq
  have h := ideaSearch_gamma_deriv (β := β) hsupp zero_lt_one hF
  rwa [ideaSearch_uniform_cdf zero_le_one, min_self, sub_self, mul_zero] at h

theorem ideaSearch_R_nonneg (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ ideaSearch_R H hi hβ0 hβ1 := by
  rw [equation_16_31 hi hβ0 hβ1]
  exact mul_nonneg (div_nonneg hβ0.le (sub_pos.2 hβ1).le)
    (integral_nonneg fun _ => le_max_right _ _)

/-- `R(1 − β) = β ∫ (a − R)⁺ dH`, the form of (16.31) used for comparative statics. -/
theorem ideaSearch_R_mul (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 * (1 - β) =
      β * ∫ x, max (x - ideaSearch_R H hi hβ0 hβ1) 0 ∂H := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  conv_lhs => rw [equation_16_31 hi hβ0 hβ1]
  field_simp

theorem ideaSearch_posPart_antitone (hi : Integrable id H) {r s : ℝ} (hrs : r ≤ s) :
    ∫ x, max (x - s) 0 ∂H ≤ ∫ x, max (x - r) 0 ∂H :=
  integral_mono (mc_integrable_posPart hi s) (mc_integrable_posPart hi r) fun _ =>
    max_le_max (by linarith) le_rfl

/-- Acemoglu, MS p. 639: a more patient entrepreneur has a (weakly) higher cutoff. -/
theorem ideaSearch_R_mono_beta (hi : Integrable id H) {β₁ β₂ : ℝ} (h₁0 : 0 < β₁) (h₁1 : β₁ < 1)
    (h₂0 : 0 < β₂) (h₂1 : β₂ < 1) (hβ : β₁ ≤ β₂) :
    ideaSearch_R H hi h₁0 h₁1 ≤ ideaSearch_R H hi h₂0 h₂1 := by
  set R₁ := ideaSearch_R H hi h₁0 h₁1
  set R₂ := ideaSearch_R H hi h₂0 h₂1
  have e₁ := ideaSearch_R_mul hi h₁0 h₁1
  have e₂ := ideaSearch_R_mul hi h₂0 h₂1
  have hR₂ := ideaSearch_R_nonneg hi h₂0 h₂1
  by_contra hlt
  have hlt : R₂ < R₁ := not_le.1 hlt
  have hJ := ideaSearch_posPart_antitone hi hlt.le
  have hJ0 : 0 ≤ ∫ x, max (x - R₁) 0 ∂H := integral_nonneg fun _ => le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hJ h₂0.le, mul_le_mul_of_nonneg_right hβ hJ0]

/-- Acemoglu, MS p. 639: the cutoff is strictly increasing in `β` when `H` is not concentrated at
`0` (`∫ a dH > 0`). -/
theorem ideaSearch_R_strictMono_beta (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar) (hi : Integrable id H)
    (hmean : 0 < ∫ x, x ∂H) {β₁ β₂ : ℝ} (h₁0 : 0 < β₁) (h₁1 : β₁ < 1) (h₂0 : 0 < β₂)
    (h₂1 : β₂ < 1) (hβ : β₁ < β₂) :
    ideaSearch_R H hi h₁0 h₁1 < ideaSearch_R H hi h₂0 h₂1 := by
  set R₁ := ideaSearch_R H hi h₁0 h₁1
  set R₂ := ideaSearch_R H hi h₂0 h₂1
  have e₁ := ideaSearch_R_mul hi h₁0 h₁1
  have e₂ := ideaSearch_R_mul hi h₂0 h₂1
  have hR₂ := ideaSearch_R_nonneg hi h₂0 h₂1
  have hR₁ : 0 < R₁ := by
    rcases (ideaSearch_R_nonneg hi h₁0 h₁1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : R₁ = 0 := h.symm
      have h0 : ∫ x, max (x - R₁) 0 ∂H = ∫ x, x ∂H := by
        rw [h']
        refine integral_congr_ae ?_
        filter_upwards [hsupp] with x hx
        simp [hx.1]
      rw [h0, ← h, zero_mul] at e₁
      nlinarith
  by_contra hle
  have hle : R₂ ≤ R₁ := not_lt.1 hle
  have hJ := ideaSearch_posPart_antitone hi hle
  have hJ0 : 0 ≤ ∫ x, max (x - R₁) 0 ∂H := integral_nonneg fun _ => le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hJ h₂0.le, mul_le_mul_of_nonneg_right hβ.le hJ0]

/-- Acemoglu, MS p. 639: the strict increase in `β` needs a nondegenerate `H`; for `H = δ₀` the
cutoff is `0` for every `β`. -/
theorem ideaSearch_R_dirac_zero (hi : Integrable id (Measure.dirac (0 : ℝ))) (hβ0 : 0 < β)
    (hβ1 : β < 1) : ideaSearch_R (Measure.dirac 0) hi hβ0 hβ1 = 0 := by
  have h := equation_16_31 hi hβ0 hβ1
  have h0 := ideaSearch_R_nonneg hi hβ0 hβ1
  rw [integral_dirac, zero_sub, max_eq_right (by linarith), mul_zero] at h
  exact h

end SearchForIdeas

end Acemoglu.StochasticDynamicProgramming
