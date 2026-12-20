/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.AghionHowitt

/-! # Uneven growth and endogenous cycles (Acemoglu, §14.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §14.2.2 (MS pp. 520–521), with
Exercises 14.19–14.21. Research labour `L_R` innovates at the rate `η(L_R)L_R` with `η` strictly
decreasing; a two-period cycle has research `L¹_R` while an odd-numbered machine is in use and
`L²_R` while an even-numbered one is.

* (14.28), corrected: the value of an even-numbered machine of quality `λq` is
  `V²(λq) = βλq(L − L²_R)/(ρ + η(L²_R)L²_R)` (`equation_14_28`, from AKMM `quality_value`);
  the printed numerator `βq(L − L²_R)` lacks the factor `λ` (`equation_14_28_printed_false`).
* (14.29)–(14.30), corrected: with `w(q) = βq/(1−β)`, free entry `η(L¹_R)V²(λq) = w(q)` holds
  iff `η(L¹_R)λ(1−β)(L − L²_R)/(ρ + η(L²_R)L²_R) = 1` (no `q`) (`equation_14_30`,
  `exercise_14_19`); the printed (14.30), with a factor `q` in the numerator, cannot hold
  for two different qualities (`equation_14_30_printed_false`).
* **Exercise 14.20(1)**: with `η(L) = 21/(10 + 100L)`, `λ = 2`, `β = 1/2`, `L = 1`, `ρ = 1/10`,
  the corrected (14.30) has the solution `L¹_R = 1/5 ≠ L²_R = 3/5` (`exercise_14_20_1`).
* **Exercise 14.20(2)**: for continuous `η > 0` on `[0, L]` with `λ(1−β)η(0)L > ρ > 0`, a
  steady state `L_R ∈ (0, L)` with constant research exists (`exercise_14_20_2`), also in
  the example of (1) (`exercise_14_20_2_instance`).
* **Exercise 14.21**: a single research firm internalising `ζ(L) = η(L)L` sets
  `ζ'(L_R)V = w` at an interior optimum (`exercise_14_21_foc`); with `ζ(L) = √L` the
  first-order condition is sufficient (`exercise_14_21_sqrt_optimal`) and the cycle equations
  `ζ'(L¹_R)λ(1−β)(L − L²_R)/(ρ + ζ(L²_R)) = 1` (and symmetrically) have the solution
  `L¹_R = 225/841 ≠ L²_R = 121/841` for `λ = 2`, `β = 1/2`, `L = 1`, `ρ = 13/29`
  (`exercise_14_21`): cycles survive internalisation.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set AKMM.Growth

section AghionHowittCycleValues

/-- Acemoglu, (14.28), MS p. 521 (**corrected**): an even-numbered machine of quality `λq`
earns `βλq(L − L²_R)` while research is `L²_R`, and is destroyed at the rate
`η(L²_R)L²_R`; without a bubble its value is `βλq(L − L²_R)/(ρ + η(L²_R)L²_R)`. From AKMM
`quality_value`. -/
theorem equation_14_28 {β lam q L L2 ρ : ℝ} {η : ℝ → ℝ} {V : ℝ → ℝ}
    (hρz : 0 < ρ + η L2 * L2)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((ρ + η L2 * L2) * V t - β * (lam * q) * (L - L2)) t)
    (hnb : Tendsto (fun T => Real.exp (-(ρ + η L2 * L2) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * (lam * q) * (L - L2) / (ρ + η L2 * L2) :=
  quality_value hρz hV hnb

/-- Acemoglu, (14.28), MS p. 521: the printed value `βq(L − L²_R)/(ρ + η(L²_R)L²_R)` differs
from the correct one whenever `λ ≠ 1` (with `β, q > 0`, `L²_R < L`, `ρ + η(L²_R)L²_R > 0`). -/
theorem equation_14_28_printed_false {β lam q L L2 ρ e2 : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hL2 : L2 < L) (hρz : 0 < ρ + e2 * L2) (hlam : lam ≠ 1) :
    β * q * (L - L2) / (ρ + e2 * L2) ≠ β * (lam * q) * (L - L2) / (ρ + e2 * L2) := by
  intro h
  rw [div_left_inj' hρz.ne'] at h
  have : 0 < β * q * (L - L2) := by have : 0 < L - L2 := by linarith
                                    positivity
  apply hlam
  nlinarith

/-- Acemoglu, (14.29)–(14.30) and Exercise 14.19, MS pp. 521, 559 (**corrected**): with
`w(q) = βq/(1−β)` and `V²(λq) = βλq(L − L²_R)/(ρ + η(L²_R)L²_R)`, free entry
`η(L¹_R)V²(λq) = w(q)` holds iff `η(L¹_R)λ(1−β)(L − L²_R)/(ρ + η(L²_R)L²_R) = 1`; the
condition does not involve `q`. -/
theorem equation_14_30 {β lam q L L1 L2 ρ : ℝ} {η : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) :
    η L1 * (β * (lam * q) * (L - L2) / (ρ + η L2 * L2)) = β * q / (1 - β) ↔
      η L1 * (lam * (1 - β) * (L - L2)) / (ρ + η L2 * L2) = 1 := by
  have h1β : 0 < 1 - β := by linarith
  have hc : 0 < β * q / (1 - β) := by positivity
  have key : η L1 * (β * (lam * q) * (L - L2) / (ρ + η L2 * L2)) =
      β * q / (1 - β) * (η L1 * (lam * (1 - β) * (L - L2)) / (ρ + η L2 * L2)) := by
    field_simp
  rw [key]
  constructor
  · intro h
    exact mul_left_cancel₀ hc.ne' (h.trans (mul_one _).symm)
  · intro h
    rw [h, mul_one]

/-- Acemoglu, Exercise 14.19, MS p. 559: **(14.28)–(14.30) together**. If `V¹` and `V²` solve
the HJB equations of the cycle without bubbles, then both free-entry conditions (14.29) hold iff
the corrected (14.30) holds for both parities. -/
theorem exercise_14_19 {β lam q L L1 L2 ρ : ℝ} {η : ℝ → ℝ} {V1 V2 : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hq : 0 < q) (hρ1 : 0 < ρ + η L1 * L1) (hρ2 : 0 < ρ + η L2 * L2)
    (hV1 : ∀ t, 0 ≤ t → HasDerivAt V1 ((ρ + η L1 * L1) * V1 t - β * (lam * q) * (L - L1)) t)
    (hnb1 : Tendsto (fun T => Real.exp (-(ρ + η L1 * L1) * T) * V1 T) atTop (𝓝 0))
    (hV2 : ∀ t, 0 ≤ t → HasDerivAt V2 ((ρ + η L2 * L2) * V2 t - β * (lam * q) * (L - L2)) t)
    (hnb2 : Tendsto (fun T => Real.exp (-(ρ + η L2 * L2) * T) * V2 T) atTop (𝓝 0)) :
    (η L1 * V2 0 = β * q / (1 - β) ∧ η L2 * V1 0 = β * q / (1 - β)) ↔
      (η L1 * (lam * (1 - β) * (L - L2)) / (ρ + η L2 * L2) = 1 ∧
        η L2 * (lam * (1 - β) * (L - L1)) / (ρ + η L1 * L1) = 1) := by
  rw [equation_14_28 hρ1 hV1 hnb1 0 le_rfl, equation_14_28 hρ2 hV2 hnb2 0 le_rfl,
    equation_14_30 hβ0 hβ1 hq, equation_14_30 hβ0 hβ1 hq]

/-- Acemoglu, (14.30), MS p. 521: **the printed (14.30) cannot hold for every `q`**. The
printed condition `η(L¹_R)λ(1−β)q(L − L²_R)/(ρ + η(L²_R)L²_R) = 1` is not homogeneous of
degree zero in `q`; it fails at `2q` whenever it holds at `q`. -/
theorem equation_14_30_printed_false {β lam q L L2 ρ e1 e2 : ℝ}
    (h : e1 * (lam * (1 - β) * q * (L - L2)) / (ρ + e2 * L2) = 1) :
    e1 * (lam * (1 - β) * (2 * q) * (L - L2)) / (ρ + e2 * L2) ≠ 1 := by
  intro h2
  have e : e1 * (lam * (1 - β) * (2 * q) * (L - L2)) / (ρ + e2 * L2) =
      2 * (e1 * (lam * (1 - β) * q * (L - L2)) / (ρ + e2 * L2)) := by ring
  rw [e, h] at h2
  norm_num at h2

end AghionHowittCycleValues

section AghionHowittCycleExercises

/-- The research externality of Exercise 14.20: `η(L) = 21/(10 + 100L)`. -/
noncomputable def aghionHowitt_etaCycle (L : ℝ) : ℝ := 21 / (10 + 100 * L)

/-- Acemoglu, Exercise 14.20(1), MS p. 559: **a two-period cycle**. `η(L) = 21/(10 + 100L)` is
positive and strictly decreasing on `[0, ∞)`, and with `λ = 2`, `β = 1/2`, `L = 1`,
`ρ = 1/10` the corrected (14.30) holds at `L¹_R = 1/5`, `L²_R = 3/5`, both in `(0, L)`. -/
theorem exercise_14_20_1 :
    (∀ L, 0 ≤ L → 0 < aghionHowitt_etaCycle L) ∧
      StrictAntiOn aghionHowitt_etaCycle (Ici 0) ∧
      ((1 : ℝ) / 5 ≠ 3 / 5) ∧
      aghionHowitt_etaCycle (1 / 5) * (2 * (1 - 1 / 2) * (1 - 3 / 5)) /
          (1 / 10 + aghionHowitt_etaCycle (3 / 5) * (3 / 5)) = 1 ∧
      aghionHowitt_etaCycle (3 / 5) * (2 * (1 - 1 / 2) * (1 - 1 / 5)) /
          (1 / 10 + aghionHowitt_etaCycle (1 / 5) * (1 / 5)) = 1 := by
  refine ⟨fun L hL => by unfold aghionHowitt_etaCycle; positivity, ?_, by norm_num,
    by unfold aghionHowitt_etaCycle; norm_num, by unfold aghionHowitt_etaCycle; norm_num⟩
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold aghionHowitt_etaCycle
  apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Acemoglu, Exercise 14.20(2), MS p. 559: **a steady state with constant research**. If `η`
is continuous and positive on `[0, L]`, `ρ > 0` and `λ(1−β)η(0)L > ρ`,
then some `L_R ∈ (0, L)` satisfies `η(L_R)λ(1−β)(L − L_R)/(ρ + η(L_R)L_R) = 1`. -/
theorem exercise_14_20_2 {lam β L ρ : ℝ} {η : ℝ → ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hcont : ContinuousOn η (Icc 0 L))
    (hpos : ∀ x ∈ Icc 0 L, 0 < η x) (h0 : ρ < lam * (1 - β) * η 0 * L) :
    ∃ LR ∈ Ioo 0 L, η LR * (lam * (1 - β) * (L - LR)) / (ρ + η LR * LR) = 1 := by
  set f : ℝ → ℝ := fun x => η x * (lam * (1 - β) * (L - x)) - (ρ + η x * x) with hf
  have hfc : ContinuousOn f (Icc 0 L) := by
    simp only [hf]
    exact (hcont.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).sub
      (continuousOn_const.add (hcont.mul continuousOn_id))
  have hf0 : 0 < f 0 := by simp only [hf]; nlinarith
  have hfL : f L < 0 := by
    have := hpos L ⟨hL.le, le_rfl⟩
    simp only [hf, sub_self, mul_zero, zero_sub]
    nlinarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hL.le hfc ⟨hfL, hf0⟩
  refine ⟨x, hx, ?_⟩
  have hηx := hpos x ⟨hx.1.le, hx.2.le⟩
  have hden : 0 < ρ + η x * x := by nlinarith [hx.1]
  rw [div_eq_one_iff_eq hden.ne']
  simp only [hf] at hfx
  linarith

/-- Acemoglu, Exercise 14.20(2), MS p. 559: in the example of `exercise_14_20_1` the
hypotheses hold, so a steady state with constant research coexists with the cycle. -/
theorem exercise_14_20_2_instance :
    ∃ LR ∈ Ioo (0 : ℝ) 1, aghionHowitt_etaCycle LR * (2 * (1 - 1 / 2) * (1 - LR)) /
      (1 / 10 + aghionHowitt_etaCycle LR * LR) = 1 := by
  refine exercise_14_20_2 one_pos (by norm_num) ?_ ?_ ?_
  · unfold aghionHowitt_etaCycle
    exact continuousOn_const.div (by fun_prop) (fun x hx => by have := hx.1; positivity)
  · intro x hx
    have := hx.1
    unfold aghionHowitt_etaCycle; positivity
  · unfold aghionHowitt_etaCycle; norm_num

/-- Acemoglu, Exercise 14.21, MS p. 559: **a single research firm**. A firm choosing research
labour `L_R` to maximise `ζ(L_R)V − wL_R`, where `ζ(L) = η(L)L` is the aggregate innovation
rate it now internalises, satisfies `ζ'(L_R)V = w` at an interior optimum. -/
theorem exercise_14_21_foc {ζ : ℝ → ℝ} {dζ V w LR : ℝ} (hd : HasDerivAt ζ dζ LR)
    (hmax : IsLocalMax (fun L => ζ L * V - w * L) LR) :
    dζ * V = w := by
  have h : HasDerivAt (fun L => ζ L * V - w * L) (dζ * V - w * 1) LR :=
    (hd.mul_const V).sub ((hasDerivAt_id LR).const_mul w)
  have := hmax.hasDerivAt_eq_zero h
  linarith

/-- Acemoglu, Exercise 14.21, MS p. 559: with `ζ(L) = √L` (`η(L) = 1/√L`, strictly
decreasing) and `V > 0`, research `L_R > 0` with `V/(2√L_R) = w` maximises `√L·V − wL` over
`L ≥ 0`, and `ζ'(L_R) = 1/(2√L_R)`. -/
theorem exercise_14_21_sqrt_optimal {V w LR : ℝ} (hV : 0 < V) (hLR : 0 < LR)
    (hfoc : V / (2 * Real.sqrt LR) = w) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt LR)) LR ∧
      ∀ L, 0 ≤ L → Real.sqrt L * V - w * L ≤ Real.sqrt LR * V - w * LR := by
  refine ⟨by simpa using Real.hasDerivAt_sqrt hLR.ne', fun L hL => ?_⟩
  have hs : 0 < Real.sqrt LR := Real.sqrt_pos.2 hLR
  rw [← hfoc]
  have hL' := Real.sq_sqrt hL
  have hLR' := Real.sq_sqrt hLR.le
  generalize Real.sqrt L = a at *
  generalize Real.sqrt LR = b at *
  subst hL' hLR'
  have key : a * V - V / (2 * b) * a ^ 2 - (b * V - V / (2 * b) * b ^ 2) =
      -(V / (2 * b)) * (a - b) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ V / (2 * b) * (a - b) ^ 2 := by positivity
  linarith

/-- Acemoglu, Exercise 14.21, MS p. 559: **cycles survive internalisation**. With `ζ(L) = √L`,
`λ = 2`, `β = 1/2`, `L = 1`, `ρ = 13/29`, the single-firm cycle equations
`ζ'(L¹)λ(1−β)(L − L²)/(ρ + ζ(L²)) = 1` and `ζ'(L²)λ(1−β)(L − L¹)/(ρ + ζ(L¹)) = 1` hold at
`L¹ = 225/841 ≠ L² = 121/841` (`√L¹ = 15/29`, `√L² = 11/29`). -/
theorem exercise_14_21 :
    ((225 : ℝ) / 841 ≠ 121 / 841) ∧
      1 / (2 * Real.sqrt (225 / 841)) * (2 * (1 - 1 / 2) * (1 - 121 / 841)) /
          (13 / 29 + Real.sqrt (121 / 841)) = 1 ∧
      1 / (2 * Real.sqrt (121 / 841)) * (2 * (1 - 1 / 2) * (1 - 225 / 841)) /
          (13 / 29 + Real.sqrt (225 / 841)) = 1 := by
  have h1 : Real.sqrt (225 / 841) = 15 / 29 := by
    rw [show (225 : ℝ) / 841 = (15 / 29) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt (121 / 841) = 11 / 29 := by
    rw [show (121 : ℝ) / 841 = (11 / 29) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h1, h2]
  norm_num

end AghionHowittCycleExercises

end Acemoglu.Schumpeterian
