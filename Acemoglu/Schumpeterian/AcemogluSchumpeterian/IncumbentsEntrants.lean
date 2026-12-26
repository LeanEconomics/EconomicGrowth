/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.AghionHowitt
import AcemogluNeoclassicalGrowth.Household

/-! # Innovation by incumbents and entrants (Acemoglu, §§14.3.1–14.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §§14.3.1–14.3.2
(MS pp. 522–532), with Exercises 14.1(2) and 14.22. Final good
`Y = (1−β)⁻¹(∫qᵝx^{1−β})Lᵝ` (14.32); incumbents improve their own line `q ↦ λq` at the rate `φz`
for spending `zq`; entrants replace the incumbent with quality `κq` (`κ > λ > 1`) at the rate
`ẑη(ẑ)` per line, each unit of spending (per unit of `q`) giving the rate `η(ẑ)`.

* (14.33) bundled as `incumbentEntrant_Inada` (continuity, `η` strictly decreasing, `zη(z)`
  strictly increasing, `η → 0` at `∞`, `η → ∞` at `0⁺`); instance `η(z) = Bz^{−α}`,
  `0 < α < 1` (`incumbentEntrant_Inada_rpow`).
* Statics (14.36)–(14.42): price `1`, `x = qL`, profit `βqL`, output per line `qL/(1−β)`,
  spending `(1−β)qL` (`incumbentEntrant_monopoly`, from AKMM `eq_13_33`;
  `incumbentEntrant_line_output`) and the aggregates (14.41)–(14.42)
  (`equation_14_41_42`).
* The BGP (14.46)–(14.51): `V(q) = q/(φ(λ−1))` (`equation_14_47`), `V(q) = βLq/(r + ẑη(ẑ))`
  from the HJB (14.43) (`equation_14_48`), free entry `V(q) = q/(κη(ẑ))`, `η(ẑ*) = φ(λ−1)/κ`
  with a unique `ẑ* > 0` (`equation_14_49`, `equation_14_49_exists_unique`); free entry holds
  with equality (14.59) (`equation_14_59`),
  `r* = φ(λ−1)βL − ẑ*η(ẑ*)` (`equation_14_50`) and `g* = (r* − ρ)/θ` (`equation_14_51`).
* **Proposition 14.5**: `g*` is a strictly decreasing function of `ẑ*`, and a more radical
  entry technology (larger `κ`) raises `ẑ*` and lowers `g*` (`proposition_14_5`).
* (14.55), (14.57): the growth decomposition and incumbents' effort (`equation_14_55_57`);
  (14.56) holds iff `z* > 0` and `r* > g*`, and implies `g* > 0` (`equation_14_56`).
* **Proposition 14.6**: under (14.33) and (14.56) the BGP is unique, with `g* > 0`, `z* > 0`,
  the TVC `r* > g*` and the decomposition (14.55) (`proposition_14_6`); the household plan
  on the BGP is optimal (`incumbentEntrant_household_bgp`, from Ch 8
  `household_sufficiency`); Case 1 of the proof (no transitional dynamics when (14.46)
  holds everywhere) (`proposition_14_6_case1`). The proof's claim that (14.46) forces `V`
  linear is false on its own (`proposition_14_6_linearity_printed_false`); (14.60)
  (`equation_14_60`); Case 2's value equation (`proposition_14_6_case2_value_growth`) and its
  final stationarity condition, which lacks a factor `κ` (`proposition_14_6_case2_corrected`,
  `proposition_14_6_case2_printed_false`).
* (14.58): a firm survives to `t` with probability `e^{−ẑ*η(ẑ*)(t−s)} → 0`, and its expected
  size conditional on survival grows at `(λ−1)φz*` (`equation_14_58`).
* **Exercise 14.22**: incumbents never use the entrants' radical technology
  (`exercise_14_22`).
* **Exercise 14.1(2)** (§14.1 baseline model with an incumbent R&D advantage `φ`): the
  incumbent's return per unit of research is `φ(λ−1)/λ − 1`, so zero incumbent R&D is optimal
  iff `φ ≤ λ/(λ−1)` (`exercise_14_1_2_incumbentEntrant`); the printed "for any value of `φ`" is
  false
  (`exercise_14_1_2_incumbentEntrant_printed_false`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory AKMM.Growth
open Acemoglu.NeoclassicalGrowth

section IncumbentEntrantPrimitives

/-- Acemoglu, (14.33), MS p. 524, with the maintained assumptions on `η`: continuous and
strictly decreasing on `(0, ∞)`, `zη(z)` strictly increasing, `η(z) → 0` as `z → ∞` and
`η(z) → ∞` as `z → 0⁺`. -/
def incumbentEntrant_Inada (η : ℝ → ℝ) : Prop :=
  ContinuousOn η (Ioi 0) ∧ StrictAntiOn η (Ioi 0) ∧ StrictMonoOn (fun z => z * η z) (Ioi 0) ∧
    Tendsto η atTop (𝓝 0) ∧ Tendsto η (𝓝[>] 0) atTop

/-- Acemoglu, §14.3.3, MS p. 533: the frequently used form `η(z) = Bz^{−α}` with `B > 0` and
`0 < α < 1` satisfies (14.33) and the maintained assumptions (`incumbentEntrant_Inada`). -/
theorem incumbentEntrant_Inada_rpow {B α : ℝ} (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) :
    incumbentEntrant_Inada (fun z => B * z ^ (-α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((continuousAt_id.rpow_const (Or.inl (ne_of_gt hz))).const_mul B).continuousWithinAt
  · intro a ha b hb hab
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha hab (by linarith)) hB
  · intro a ha b hb hab
    simp only
    have e : ∀ z : ℝ, 0 < z → z * (B * z ^ (-α)) = B * z ^ (1 - α) := fun z hz => by
      rw [Real.rpow_sub hz, Real.rpow_one, Real.rpow_neg hz.le]
      field_simp
    rw [e a ha, e b hb]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)) hB
  · simpa using (tendsto_rpow_neg_atTop hα0).const_mul B
  · exact (tendsto_rpow_neg_nhdsGT_zero (by linarith : -α < 0)).const_mul_atTop hB

/-- Acemoglu, (14.49), MS p. 527: under (14.33) the equation `η(ẑ) = c` has a unique
solution `ẑ > 0` for every `c > 0` (intermediate value theorem and strict monotonicity). -/
theorem equation_14_49_exists_unique {η : ℝ → ℝ} (hη : incumbentEntrant_Inada η) {c : ℝ}
    (hc : 0 < c) : ∃! z, 0 < z ∧ η z = c := by
  obtain ⟨hcont, hanti, -, htop, hzero⟩ := hη
  obtain ⟨b, hb⟩ := (htop.eventually (gt_mem_nhds hc)).exists_forall_of_atTop
  set b' := max b 1
  have hb'1 : 0 < b' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb'2 : η b' < c := hb b' (le_max_left _ _)
  obtain ⟨a, ha1, ha2⟩ :=
    ((hzero.eventually (eventually_gt_atTop c)).and (Ioo_mem_nhdsGT hb'1)).exists
  have hab : a ≤ b' := ha2.2.le
  have hsub : Icc a b' ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le ha2.1 hx.1
  obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc' hab (hcont.mono hsub) ⟨hb'2.le, ha1.le⟩
  refine ⟨z, ⟨hsub hz, hzc⟩, ?_⟩
  rintro y ⟨hy, hyc⟩
  exact hanti.injOn hy (hsub hz) (hyc.trans hzc.symm)

/-- Acemoglu, (14.59) and observation [A] of the proof of Proposition 14.6, MS p. 530: **free
entry holds with equality**. Under (14.33), for any value `V(κq) > 0` of a successful entry, the
return `η(ẑ)V(κq)` from one unit of entry spending exceeds its cost `q` for all small `ẑ > 0`;
so `ẑ = 0` is not an equilibrium and (14.44) holds as an equality. -/
theorem equation_14_59 {η : ℝ → ℝ} (hη : incumbentEntrant_Inada η) {V q : ℝ} (hV : 0 < V) :
    ∀ᶠ z in 𝓝[>] 0, q < η z * V :=
  (hη.2.2.2.2.atTop_mul_const hV).eventually (eventually_gt_atTop q)

end IncumbentEntrantPrimitives

section IncumbentEntrantStatics

/-- Acemoglu, (14.36)–(14.40), MS p. 525: **the monopolist on a line of quality `q`**. Facing
the inverse demand `p(x) = qᵝLᵝx^{−β}` from (14.32) with marginal cost `ψ = 1 − β`, profit
`qᵝLᵝx^{1−β} − (1−β)x` is maximised over `x ≥ 0` at `x = qL` (14.39), where the price is `1`
(14.38) and the profit is `βqL` (14.40). From AKMM `eq_13_33` with `A = qᵝ`. -/
theorem incumbentEntrant_monopoly {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    q ^ β * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        q ^ β * L ^ β * (q * L) ^ (1 - β) - (1 - β) * (q * L) ∧
      q ^ β * L ^ β * (q * L) ^ (-β) = 1 ∧
      1 * (q * L) - (1 - β) * (q * L) = β * q * L := by
  have h1β : 0 < 1 - β := by linarith
  have hX : romerXMon (q ^ β) β (1 - β) L = q * L := by
    unfold romerXMon romerX
    rw [mul_div_assoc, div_self h1β.ne', mul_one, ← Real.rpow_mul hq.le,
      mul_one_div_cancel hβ0.ne', Real.rpow_one]
  have h := eq_13_33 (A := q ^ β) (φ := β) (ψ := 1 - β) (Ly := L) (by positivity) hβ0 hβ1 h1β
    hL hx
  rw [hX] at h
  refine ⟨?_, ?_, by ring⟩
  · have := h.1
    linarith [show q ^ β * L ^ β = q ^ β * L ^ β from rfl]
  · have h2 := h.2
    rw [div_self h1β.ne'] at h2
    exact h2

/-- Acemoglu, (14.41)–(14.42), MS p. 525: with `x = qL`, a line contributes
`(1−β)⁻¹qᵝ(qL)^{1−β}Lᵝ = qL/(1−β)` to output and `(1−β)qL` to machine spending. -/
theorem incumbentEntrant_line_output {β q L : ℝ} (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L) :
    1 / (1 - β) * (q ^ β * (q * L) ^ (1 - β)) * L ^ β = q * L / (1 - β) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : q ^ β * (q * L) ^ (1 - β) * L ^ β = q * L := by
    rw [Real.mul_rpow hq.le hL.le]
    rw [show q ^ β * (q ^ (1 - β) * L ^ (1 - β)) * L ^ β =
      (q ^ β * q ^ (1 - β)) * (L ^ (1 - β) * L ^ β) by ring, ← Real.rpow_add hq,
      ← Real.rpow_add hL, show β + (1 - β) = 1 by ring, show 1 - β + β = 1 by ring,
      Real.rpow_one, Real.rpow_one]
  rw [show 1 / (1 - β) * (q ^ β * (q * L) ^ (1 - β)) * L ^ β =
    q ^ β * (q * L) ^ (1 - β) * L ^ β / (1 - β) by ring, e]

/-- Acemoglu, (14.41)–(14.42), MS p. 525: **aggregates**. With every line at `x = qL`, output
is `Y = QL/(1−β)` and machine spending `X = (1−β)QL`, where `Q = ∫₀¹q(ν)dν`. -/
theorem equation_14_41_42 {β L : ℝ} {q : ℝ → ℝ} (hβ1 : β < 1) (hL : 0 < L)
    (hq : ∀ ν, 0 < q ν) :
    ∫ ν in (0 : ℝ)..1, 1 / (1 - β) * (q ν ^ β * (q ν * L) ^ (1 - β)) * L ^ β =
        (∫ ν in (0 : ℝ)..1, q ν) * L / (1 - β) ∧
      ∫ ν in (0 : ℝ)..1, (1 - β) * (q ν * L) = (1 - β) * (∫ ν in (0 : ℝ)..1, q ν) * L := by
  refine ⟨?_, ?_⟩
  · rw [show (fun ν => 1 / (1 - β) * (q ν ^ β * (q ν * L) ^ (1 - β)) * L ^ β) =
      fun ν => q ν * (L / (1 - β)) by
        funext ν; rw [incumbentEntrant_line_output hβ1 (hq ν) hL]; ring,
      intervalIntegral.integral_mul_const]
    ring
  · rw [show (fun ν => (1 - β) * (q ν * L)) = fun ν => q ν * ((1 - β) * L) by funext ν; ring,
      intervalIntegral.integral_mul_const]
    ring

end IncumbentEntrantStatics

section IncumbentEntrantBGP

/-- Acemoglu, (14.46)–(14.47), MS p. 527: with `V(q) = vq`, the incumbent's interior
first-order condition `φ(V(λq) − V(q)) = q` at some `q > 0` gives `v = 1/(φ(λ−1))`. -/
theorem equation_14_47 {φ lam v q : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (h : φ * (v * (lam * q) - v * q) = q) : v = 1 / (φ * (lam - 1)) := by
  have hl : 0 < lam - 1 := by linarith
  rw [eq_div_iff (by positivity)]
  have : q * (v * φ * (lam - 1) - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Acemoglu, (14.43) and (14.48), MS pp. 526–527: **the HJB equation on the BGP**. With
`V(q) = vq`, `V̇ = 0`, incumbent effort `z` and the interior condition (14.46)
`φ(V(λq) − V(q)) = q`, the HJB equation `rV = βqL − zq + φz(V(λq) − V(q)) − ẑη(ẑ)V`
reduces to `rV = βqL − ẑη(ẑ)V`, i.e. `v = βL/(r + ẑη(ẑ))` when `r + ẑη(ẑ) > 0`. -/
theorem equation_14_48 {β L φ lam v q r z s : ℝ} (hq : 0 < q) (hrs : 0 < r + s)
    (hfoc : φ * (v * (lam * q) - v * q) = q)
    (hjb : r * (v * q) = β * q * L - z * q + φ * z * (v * (lam * q) - v * q) - s * (v * q)) :
    v = β * L / (r + s) := by
  rw [eq_div_iff hrs.ne']
  have h2 : φ * z * (v * (lam * q) - v * q) = z * q := by
    rw [show φ * z * (v * (lam * q) - v * q) = z * (φ * (v * (lam * q) - v * q)) by ring, hfoc]
  rw [h2] at hjb
  have : q * (v * (r + s) - β * L) = 0 := by linear_combination hjb
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Acemoglu, (14.44) and (14.49), MS pp. 526–527: **free entry and the entrants' effort**.
With `V(q) = vq`, free entry `η(ẑ)V(κq) = q` at some `q > 0` gives `v = 1/(κη(ẑ))`; combined
with `v = 1/(φ(λ−1))` from (14.47) it gives `κη(ẑ) = φ(λ−1)`, i.e.
`φ(λ−1)/(κη(ẑ)) = 1`. -/
theorem equation_14_49 {φ lam κ v q e : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (hv : v = 1 / (φ * (lam - 1))) (hfree : e * (v * (κ * q)) = q) :
    κ * e = φ * (lam - 1) ∧ φ * (lam - 1) / (κ * e) = 1 := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hl1 : lam - 1 ≠ 0 := by linarith
  subst hv
  have h1 : κ * e = φ * (lam - 1) := by
    field_simp at hfree
    nlinarith
  refine ⟨h1, ?_⟩
  rw [h1, div_self hl.ne']

/-- Acemoglu, (14.50)–(14.51), MS pp. 527–528: with `v = 1/(φ(λ−1))` and `v = βL/(r + ẑη(ẑ))`,
the BGP interest rate is `r* = φ(λ−1)βL − ẑη(ẑ)`, and the Euler equation `θg = r − ρ` gives
`g* = (φ(λ−1)βL − ẑη(ẑ) − ρ)/θ`. -/
theorem equation_14_50_51 {β L φ lam θ ρ v r s g : ℝ} (hφ : 0 < φ) (hlam : 1 < lam)
    (hθ : 0 < θ) (hrs : 0 < r + s) (h47 : v = 1 / (φ * (lam - 1)))
    (h48 : v = β * L / (r + s)) (heuler : θ * g = r - ρ) :
    r = φ * (lam - 1) * β * L - s ∧ g = (φ * (lam - 1) * β * L - s - ρ) / θ := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hr : r = φ * (lam - 1) * β * L - s := by
    rw [h47] at h48
    field_simp at h48
    linarith
  refine ⟨hr, ?_⟩
  rw [eq_div_iff hθ.ne', ← hr]
  linarith

/-- Acemoglu, (14.50), MS p. 527: the BGP interest rate `r* = φ(λ−1)βL − ẑ*η(ẑ*)`. -/
def equation_14_50 (β L φ lam s : ℝ) : ℝ := φ * (lam - 1) * β * L - s

/-- Acemoglu, (14.51), MS p. 528: the BGP growth rate `g* = (φ(λ−1)βL − ẑ*η(ẑ*) − ρ)/θ`. -/
noncomputable def equation_14_51 (β L φ lam θ ρ s : ℝ) : ℝ :=
  (φ * (lam - 1) * β * L - s - ρ) / θ

/-- Acemoglu, Proposition 14.5, MS p. 528: **entry and growth are negatively related**. (1) If
`zη(z)` is strictly increasing on `(0, ∞)`, then `g* = (φ(λ−1)βL − ẑη(ẑ) − ρ)/θ` (14.51) is a
strictly decreasing function of `ẑ`. (2) Varying the size `κ` of radical innovations: if
`κ₁ < κ₂` and `ẑᵢ > 0` solve `κᵢη(ẑᵢ) = φ(λ−1)` (14.49) with `η` strictly decreasing, then
`ẑ₁ < ẑ₂` and `g*` falls. -/
theorem proposition_14_5 {β L φ lam θ ρ : ℝ} {η : ℝ → ℝ} (hθ : 0 < θ)
    (hmono : StrictMonoOn (fun z => z * η z) (Ioi 0)) :
    StrictAntiOn (fun z => equation_14_51 β L φ lam θ ρ (z * η z)) (Ioi 0) ∧
      ∀ {κ1 κ2 z1 z2 : ℝ}, StrictAntiOn η (Ioi 0) → 0 < κ1 → κ1 < κ2 → 0 < z1 → 0 < z2 →
        κ1 * η z1 = φ * (lam - 1) → κ2 * η z2 = φ * (lam - 1) → 0 < φ * (lam - 1) →
        z1 < z2 ∧ equation_14_51 β L φ lam θ ρ (z2 * η z2) <
          equation_14_51 β L φ lam θ ρ (z1 * η z1) := by
  have hanti : StrictAntiOn (fun z => equation_14_51 β L φ lam θ ρ (z * η z)) (Ioi 0) := by
    intro a ha b hb hab
    have := hmono ha hb hab
    simp only [equation_14_51]
    exact div_lt_div_of_pos_right (by linarith) hθ
  refine ⟨hanti, ?_⟩
  intro κ1 κ2 z1 z2 hη hκ1 hκ12 hz1 hz2 h1 h2 hc
  have hz12 : z1 < z2 := by
    by_contra hle
    have hle := not_lt.mp hle
    have hηle : η z1 ≤ η z2 := hη.antitoneOn hz2 hz1 hle
    have hη2 : 0 < η z2 := by
      have : 0 < κ2 * η z2 := by rw [h2]; exact hc
      exact pos_of_mul_pos_right this (by linarith)
    have : κ1 * η z1 < κ2 * η z2 := by
      calc κ1 * η z1 ≤ κ1 * η z2 := mul_le_mul_of_nonneg_left hηle hκ1.le
        _ < κ2 * η z2 := mul_lt_mul_of_pos_right hκ12 hη2
    linarith
  exact ⟨hz12, hanti hz1 hz2 hz12⟩

/-- Acemoglu, (14.55) and (14.57), MS pp. 528–529: on the BGP the growth rate of `Q` is
`g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)` (14.55), so incumbents' contribution is
`(λ−1)φz* = g* − (κ−1)ẑ*η(ẑ*)` (14.57) and
`z* = (g* − (κ−1)ẑ*η(ẑ*))/((λ−1)φ)`. -/
theorem equation_14_55_57 {φ lam κ z s g : ℝ} (hφ : 0 < φ) (hlam : 1 < lam)
    (h55 : g = (lam - 1) * φ * z + (κ - 1) * s) :
    (lam - 1) * φ * z = g - (κ - 1) * s ∧ z = (g - (κ - 1) * s) / ((lam - 1) * φ) := by
  have hl : 0 < (lam - 1) * φ := mul_pos (by linarith) hφ
  refine ⟨by linarith, ?_⟩
  rw [eq_div_iff hl.ne']
  linarith

/-- Acemoglu, (14.56), MS p. 529: with `r* = φ(λ−1)βL − s`, `g* = (r* − ρ)/θ` and
`z* = (g* − (κ−1)s)/((λ−1)φ)` (`s = ẑ*η(ẑ*)`), condition (14.56)
`φ(λ−1)βL − (θ(κ−1)+1)s > ρ > (1−θ)(φ(λ−1)βL − s)` holds iff `z* > 0` and `r* > g*` (the TVC);
when `κ > 1` and `s ≥ 0` it implies `g* > 0`. -/
theorem equation_14_56 {β L φ lam κ θ ρ s : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hθ : 0 < θ) :
    ((φ * (lam - 1) * β * L - (θ * (κ - 1) + 1) * s > ρ ∧
        ρ > (1 - θ) * (φ * (lam - 1) * β * L - s)) ↔
      (0 < (equation_14_51 β L φ lam θ ρ s - (κ - 1) * s) / ((lam - 1) * φ) ∧
        equation_14_51 β L φ lam θ ρ s < equation_14_50 β L φ lam s)) ∧
      (1 < κ → 0 ≤ s → φ * (lam - 1) * β * L - (θ * (κ - 1) + 1) * s > ρ →
        0 < equation_14_51 β L φ lam θ ρ s) := by
  have hl : 0 < (lam - 1) * φ := mul_pos (by linarith) hφ
  unfold equation_14_51 equation_14_50
  refine ⟨?_, fun hκ hs h => ?_⟩
  · rw [div_pos_iff_of_pos_right hl, sub_pos, lt_div_iff₀ hθ, div_lt_iff₀ hθ]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
  · apply div_pos _ hθ
    nlinarith [mul_nonneg (mul_nonneg hθ.le (by linarith : (0 : ℝ) ≤ κ - 1)) hs]

end IncumbentEntrantBGP

section IncumbentEntrantProposition

/-- Acemoglu, §14.3.2 with Ch 8, MS pp. 314–316, 526: **the household on the BGP**. With a
constant interest rate `r`, wage `w₀e^{gt}`, assets `a₀e^{gt}` and consumption `c₀e^{gt}`
(`c₀ > 0`), the budget `ga₀ = ra₀ + w₀ − c₀`, the CRRA Euler equation `θg = r − ρ` and the TVC
`g < r`, the plan is optimal for the Ch 8 household with `u'(c) = c^{−θ}` (`n = 0`). From
Ch 8 `household_sufficiency`. -/
theorem incumbentEntrant_household_bgp {θ ρ r g a0 w0 c0 : ℝ} {u : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hc0 : 0 < c0) (hbudget : g * a0 = r * a0 + w0 - c0) (heuler : θ * g = r - ρ)
    (htvc : g < r) :
    HouseholdOptimal ρ 0 u (fun _ => r) (fun t => w0 * Real.exp (g * t)) a0
      (fun t => a0 * Real.exp (g * t)) (fun t => c0 * Real.exp (g * t)) := by
  have hμ : ∀ t, (c0 * Real.exp (g * t)) ^ (-θ) = c0 ^ (-θ) * Real.exp (-θ * g * t) := by
    intro t
    rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  refine (household_sufficiency (n := 0) (u' := fun y => y ^ (-θ))
    (μ := fun t => (c0 * Real.exp (g * t)) ^ (-θ)) continuous_const hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => rfl) (fun t _ => ?_) ?_).2
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul a0
    convert h using 1
    linear_combination (-Real.exp (g * t)) * hbudget
  · simp only [hμ]
    have h := ((hasDerivAt_id' t).const_mul (-θ * g)).exp.const_mul (c0 ^ (-θ))
    convert h using 1
    linear_combination (c0 ^ (-θ) * Real.exp (-θ * g * t)) * heuler
  · have e : (fun t => Real.exp (-(ρ - 0) * t) * (c0 * Real.exp (g * t)) ^ (-θ) *
        (a0 * Real.exp (g * t))) = fun t => a0 * c0 ^ (-θ) * Real.exp ((g - r) * t) := by
      funext t
      rw [hμ, show (g - r) * t = -(ρ - 0) * t + -θ * g * t + g * t by
        linear_combination t * heuler, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr htvc))).const_mul (a0 * c0 ^ (-θ))
    simpa [Function.comp_def] using h

/-- Acemoglu, Proposition 14.6, MS p. 530 (BGP part): **existence and uniqueness of the
interior BGP**. Under (14.33) (`incumbentEntrant_Inada`), `φ > 0`, `κ > λ > 1`, `θ > 0`: there
is a unique `ẑ* > 0` with `κη(ẑ*) = φ(λ−1)` (14.49), and if (14.56) holds at `s = ẑ*η(ẑ*)`,
then with `r*` (14.50), `g*` (14.51) and `z* = (g* − (κ−1)s)/((λ−1)φ)` (14.57): `ẑ* > 0`,
`g* > 0`, `z* > 0`, the TVC `r* > g*`, and the decomposition (14.55)
`g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)`. -/
theorem proposition_14_6 {β L φ lam κ θ ρ : ℝ} {η : ℝ → ℝ} (hη : incumbentEntrant_Inada η)
    (hφ : 0 < φ) (hlam : 1 < lam) (hκ : lam < κ) (hθ : 0 < θ) :
    ∃! zh, 0 < zh ∧ κ * η zh = φ * (lam - 1) ∧
      (φ * (lam - 1) * β * L - (θ * (κ - 1) + 1) * (zh * η zh) > ρ →
        ρ > (1 - θ) * (φ * (lam - 1) * β * L - zh * η zh) →
        0 < equation_14_51 β L φ lam θ ρ (zh * η zh) ∧
        0 < (equation_14_51 β L φ lam θ ρ (zh * η zh) - (κ - 1) * (zh * η zh)) /
          ((lam - 1) * φ) ∧
        equation_14_51 β L φ lam θ ρ (zh * η zh) < equation_14_50 β L φ lam (zh * η zh) ∧
        equation_14_51 β L φ lam θ ρ (zh * η zh) =
          (lam - 1) * φ * ((equation_14_51 β L φ lam θ ρ (zh * η zh) -
            (κ - 1) * (zh * η zh)) / ((lam - 1) * φ)) + (κ - 1) * (zh * η zh)) := by
  have hκ0 : 0 < κ := by linarith
  have hc : 0 < φ * (lam - 1) / κ := div_pos (mul_pos hφ (by linarith)) hκ0
  obtain ⟨zh, ⟨hzh, hzc⟩, huniq⟩ := equation_14_49_exists_unique hη hc
  have hκη : κ * η zh = φ * (lam - 1) := by rw [hzc]; field_simp
  have hηpos : 0 < η zh := by rw [hzc]; exact hc
  have hs : 0 ≤ zh * η zh := by positivity
  refine ⟨zh, ⟨hzh, hκη, fun h1 h2 => ?_⟩, ?_⟩
  · have h56 := (equation_14_56 (β := β) (L := L) (κ := κ) (ρ := ρ) (s := zh * η zh) hφ hlam
      hθ)
    obtain ⟨hz, htvc⟩ := h56.1.1 ⟨h1, h2⟩
    refine ⟨h56.2 (by linarith) hs h1, hz, htvc, ?_⟩
    have hl : (lam - 1) * φ ≠ 0 := (mul_pos (by linarith) hφ).ne'
    rw [mul_div_cancel₀ _ hl]
    ring
  · rintro y ⟨hy, hyκ, -⟩
    exact huniq y ⟨hy, by rw [eq_div_iff hκ0.ne']; linarith⟩

/-- Acemoglu, Proposition 14.6, proof, Case 1, MS p. 531: **no transitional dynamics**. Suppose
`V(t, q) = v(t)q` and (14.46) holds at all dates, `φ(λ−1)v(t) = 1`; free entry holds with
equality, `κη(ẑ(t))v(t) = 1` with `ẑ(t) > 0`; and the HJB equation
`r(t)v(t) − v̇(t) = βL − ẑ(t)η(ẑ(t))v(t)`. If `η` is injective on `(0, ∞)` and `ẑ* > 0` solves
`κη(ẑ*) = φ(λ−1)`, then at every date `v(t) = 1/(φ(λ−1))`, `ẑ(t) = ẑ*` and
`r(t) = φ(λ−1)βL − ẑ*η(ẑ*) = r*`. -/
theorem proposition_14_6_case1 {β L φ lam κ zs : ℝ} {η v v' zh r : ℝ → ℝ} (hφ : 0 < φ)
    (hlam : 1 < lam) (hκ : 0 < κ) (hinj : InjOn η (Ioi 0)) (hzs : 0 < zs)
    (hzsη : κ * η zs = φ * (lam - 1)) (h46 : ∀ t, φ * (lam - 1) * v t = 1)
    (hfree : ∀ t, κ * η (zh t) * v t = 1) (hzh : ∀ t, 0 < zh t)
    (hv : ∀ t, HasDerivAt v (v' t) t)
    (hjb : ∀ t, r t * v t - v' t = β * L - zh t * η (zh t) * v t) :
    ∀ t, v t = 1 / (φ * (lam - 1)) ∧ zh t = zs ∧ r t = φ * (lam - 1) * β * L - zs * η zs := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hvc : ∀ t, v t = 1 / (φ * (lam - 1)) := fun t => by
    rw [eq_div_iff hl.ne']; linarith [h46 t]
  have hvfun : v = fun _ => 1 / (φ * (lam - 1)) := funext hvc
  intro t
  have hv0 : v' t = 0 := by
    have h := hv t
    rw [hvfun] at h
    exact h.unique (hasDerivAt_const t _)
  have hη : η (zh t) = η zs := by
    have h := hfree t
    rw [hvc t] at h
    have : κ * η (zh t) = φ * (lam - 1) := by
      field_simp at h; linarith
    have hκne : κ ≠ 0 := hκ.ne'
    apply mul_left_cancel₀ hκne
    rw [this, hzsη]
  have hz : zh t = zs := hinj (hzh t) hzs hη
  refine ⟨hvc t, hz, ?_⟩
  have h := hjb t
  rw [hv0, hvc t, hz] at h
  field_simp at h
  linarith

/-- Acemoglu, Proposition 14.6, proof, MS p. 530: **"in an interior BGP `V` must be linear in
`q`" does not follow from (14.46) alone**. With `φ = 1`, `λ = 2`, the affine `V(q) = q + 1`
satisfies `φ(V(λq) − V(q)) = q` for every `q`, but is not of the form `vq`. (Linearity needs
the HJB equation and free entry as well; the text's BGP analysis assumes it.) -/
theorem proposition_14_6_linearity_printed_false :
    (∀ q : ℝ, 1 * (((2 * q) + 1) - (q + 1)) = q) ∧ ¬ ∃ v : ℝ, ∀ q : ℝ, q + 1 = v * q := by
  refine ⟨fun q => by ring, ?_⟩
  rintro ⟨v, hv⟩
  have := hv 0
  norm_num at this

/-- Acemoglu, (14.60), MS p. 530: **differentiating free entry**. If `η(ẑ(t))V(t) = q` for all
`t` (`V(t)` the value of quality `κq`), with `ẑ, V` differentiable at `t`, `η` differentiable
at `ẑ(t)`, and `η, η', ẑ, V ≠ 0` there, then `ẑ̇/ẑ = (1/ε_η)·V̇/V` with the elasticity
`ε_η = −η'(ẑ)ẑ/η(ẑ)`. -/
theorem equation_14_60 {η zh V : ℝ → ℝ} {η' zh' V' q t : ℝ}
    (hη : HasDerivAt η η' (zh t)) (hz : HasDerivAt zh zh' t) (hV : HasDerivAt V V' t)
    (hfree : ∀ s, η (zh s) * V s = q) (hη0 : η (zh t) ≠ 0) (hη'0 : η' ≠ 0) (hz0 : zh t ≠ 0)
    (hV0 : V t ≠ 0) :
    zh' / zh t = 1 / (-(η' * zh t) / η (zh t)) * (V' / V t) := by
  have hd : HasDerivAt (fun s => η (zh s) * V s) (η' * zh' * V t + η (zh t) * V') t :=
    (hη.comp t hz).mul hV
  have hc : (fun s => η (zh s) * V s) = fun _ => q := funext hfree
  rw [hc] at hd
  have h0 : η' * zh' * V t + η (zh t) * V' = 0 := hd.unique (hasDerivAt_const t q)
  have hzd : zh' = -(η (zh t) * V') / (η' * V t) := by
    field_simp
    linear_combination h0
  rw [hzd]
  field_simp

/-- Acemoglu, Proposition 14.6, proof, Case 2, MS p. 531: when the incumbent does no research
(`z = 0`) the HJB equation is `rV − V̇ = βqL − ẑη(ẑ)V`; with free entry on the line below,
`η(ẑ(q/κ))V(q) = q/κ`, the value grows at `V̇/V = r + ẑη(ẑ) − κβLη(ẑ(q/κ))`. -/
theorem proposition_14_6_case2_value_growth {β L q r s V V' e κ : ℝ} (hV : V ≠ 0)
    (hjb : r * V - V' = β * q * L - s * V) (hfree : e * V = q / κ) (hκ : κ ≠ 0) :
    V' / V = r + s - κ * β * L * e := by
  have hq : q = κ * e * V := by field_simp at hfree; linarith
  rw [div_eq_iff hV]
  rw [hq] at hjb
  linarith

/-- Acemoglu, Proposition 14.6, proof, Case 2, MS p. 532 (**corrected**): the analogous
growth equation one rung up is `V̇(κq)/V(κq) = r + ẑ(κq)η(ẑ(κq)) − κβLη(ẑ(q))`, so stationarity
at a common `ẑ` reads `r + ẑη(ẑ) = κβLη(ẑ)`; at `κη(ẑ*) = φ(λ−1)` it gives `r = r*` of (14.50). -/
theorem proposition_14_6_case2_corrected {β L φ lam κ r s e : ℝ} (hκη : κ * e = φ * (lam - 1))
    (hstat : r + s - κ * β * L * e = 0) : r = equation_14_50 β L φ lam s := by
  unfold equation_14_50
  have : κ * β * L * e = φ * (lam - 1) * β * L := by
    rw [show κ * β * L * e = (κ * e) * β * L by ring, hκη]
  linarith

/-- Acemoglu, Proposition 14.6, proof, Case 2, MS p. 532: **the printed stationarity condition
lacks `κ`**. On the BGP (`r = r*`, `κη(ẑ*) = φ(λ−1)`), the printed
`r + ẑη(ẑ) − βLη(ẑ) = 0` fails whenever `κ > 1` and `φ(λ−1)βL > 0`: its left side is
`φ(λ−1)βL(1 − 1/κ) > 0`. -/
theorem proposition_14_6_case2_printed_false {β L φ lam κ s e : ℝ} (hκ : 1 < κ)
    (hκη : κ * e = φ * (lam - 1)) (hpos : 0 < φ * (lam - 1) * β * L) :
    equation_14_50 β L φ lam s + s - β * L * e ≠ 0 := by
  unfold equation_14_50
  have hκ0 : 0 < κ := by linarith
  have he : e = φ * (lam - 1) / κ := by rw [eq_div_iff hκ0.ne']; linarith
  rw [he]
  have : φ * (lam - 1) * β * L - s + s - β * L * (φ * (lam - 1) / κ) =
      φ * (lam - 1) * β * L * (1 - 1 / κ) := by field_simp; ring
  rw [this]
  have : 0 < 1 - 1 / κ := by rw [sub_pos, div_lt_one hκ0]; exact hκ
  positivity

/-- Acemoglu, (14.58), MS p. 529: **firm dynamics**. A firm is replaced at the rate
`s = ẑ*η(ẑ*) > 0`, so it survives `t ≥ 0` years with probability `e^{−st}` and the probability
`1 − e^{−st}` that it has died tends to `1`; its incremental innovations by `t` are
`N ~ Po(φz*t)`, independent of survival, so conditional on survival its expected size is
`x₀E[λᴺ] = x₀e^{(λ−1)φz*t}`, which exceeds `x₀` for `t > 0` (`λ > 1`, `φz* > 0`). -/
theorem equation_14_58 {s lam x0 : ℝ} {r : NNReal} (hs : 0 < s) (hlam : 1 < lam)
    (hx0 : 0 < x0) (hr : 0 < (r : ℝ)) :
    Tendsto (fun t => 1 - Real.exp (-(s * t))) atTop (𝓝 1) ∧
      ∫ n, x0 * lam ^ n ∂(poissonMeasure r) = x0 * Real.exp ((lam - 1) * r) ∧
      x0 < x0 * Real.exp ((lam - 1) * r) := by
  refine ⟨?_, aghionHowitt_expected_output x0 lam r, ?_⟩
  · have h : Tendsto (fun t => Real.exp (-(s * t))) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))
      simpa [Function.comp_def, neg_mul] using this
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · have hp : 0 < (lam - 1) * r := mul_pos (by linarith) hr
    have : 1 < Real.exp ((lam - 1) * r) := by
      have := Real.add_one_le_exp ((lam - 1) * r)
      linarith
    nlinarith

end IncumbentEntrantProposition

section IncumbentEntrantExercises

/-- Acemoglu, Exercise 14.22, MS p. 559: **incumbents do not use the radical technology**. With
`V(q) = vq`, `v > 0`, and entrants' free entry `η(ẑ)V(κq) = q`, an incumbent spending `e > 0`
on the radical technology moves to `κq` at the rate `eη(ẑ)/q`; its net gain
`(eη(ẑ)/q)(V(κq) − V(q)) − e = −eη(ẑ)v < 0` when `η(ẑ) > 0`. -/
theorem exercise_14_22 {v q κ e eta : ℝ} (hv : 0 < v) (hq : 0 < q) (he : 0 < e)
    (heta : 0 < eta) (hfree : eta * (v * (κ * q)) = q) :
    e * eta / q * (v * (κ * q) - v * q) - e = -(e * eta * v) ∧
      e * eta / q * (v * (κ * q) - v * q) - e < 0 := by
  have h : e * eta / q * (v * (κ * q) - v * q) - e = -(e * eta * v) := by
    calc e * eta / q * (v * (κ * q) - v * q) - e
        = e * (eta * (v * (κ * q))) / q - e * eta * v - e := by field_simp
      _ = e * q / q - e * eta * v - e := by rw [hfree]
      _ = -(e * eta * v) := by field_simp; ring
  exact ⟨h, by rw [h]; have := mul_pos (mul_pos he heta) hv; linarith⟩

/-- Acemoglu, Exercise 14.1(2), MS p. 557 (model of §14.1): with free entry `ηV(λq) = q` and
`V(q) = vq`, `v = 1/(λη)`. An incumbent whose research succeeds at the rate `φη/q` per unit
of spending gains `V(λq) − V(q)` per success; its net return per unit is
`(φη/q)(V(λq) − V(q)) − 1 = φ(λ−1)/λ − 1`, so zero incumbent research is optimal iff
`φ ≤ λ/(λ−1)`. -/
theorem exercise_14_1_2_incumbentEntrant {φ η lam v q : ℝ} (hη : 0 < η) (hlam : 1 < lam)
    (hq : 0 < q)
    (hfree : η * (v * (lam * q)) = q) :
    φ * η / q * (v * (lam * q) - v * q) - 1 = φ * (lam - 1) / lam - 1 ∧
      (φ * (lam - 1) / lam - 1 ≤ 0 ↔ φ ≤ lam / (lam - 1)) := by
  have hl0 : 0 < lam := by linarith
  have hl1 : 0 < lam - 1 := by linarith
  have hv : v = 1 / (lam * η) := by
    rw [eq_div_iff (by positivity)]
    field_simp at hfree
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hv]; field_simp
  · rw [sub_nonpos, div_le_one hl0, le_div_iff₀ hl1]

/-- Acemoglu, Exercise 14.1(2), MS p. 557: **"for any value of `φ` the incumbent chooses zero
R&D" is false**. With `λ = 2` and `φ = 3`, the incumbent's net return per unit of research is
`φ(λ−1)/λ − 1 = 1/2 > 0`, so research is strictly profitable (cf. Exercise 14.8(5)). -/
theorem exercise_14_1_2_incumbentEntrant_printed_false :
    ¬ ∀ φ : ℝ, 0 < φ → φ * (2 - 1) / 2 - 1 ≤ (0 : ℝ) := by
  intro h
  have := h 3 (by norm_num)
  norm_num at this

end IncumbentEntrantExercises

end Acemoglu.Schumpeterian
