/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDirectedTechnicalChange
import AcemogluExpandingVariety

/-!
# Endogenous technology and appropriate technology (Acemoglu, §18.4.3)

The Acemoglu–Zilibotti North–South model of MS pp. 721–727: a continuum of intermediates
`i ∈ [0, 1]` aggregated Cobb–Douglas (18.16), each producible with unskilled labour (productivity
`1 − i`) or skilled labour (productivity `iω`) and the corresponding machines (18.17).

* Sector level: machine demands (from Ch 15's `equation_15_13`) and the misprint in `x_H`
  (`appropriateTech_xH_printed_false`), the monopoly price 1 (Ch 13's `exercise_13_2`), sector
  output (18.18) (`equation_18_18`) and value added per worker.
* **Proposition 18.6** (Exercise 18.21): the threshold structure (`proposition_18_6_threshold`,
  `proposition_18_6_unskilled`, `proposition_18_6_skilled`), prices `P_L(1−i)^{−β}`, `P_H i^{−β}`
  (`proposition_18_6_prices_L`, `_H`) and uniform labour allocations (`proposition_18_6_labour_L`,
  `_H`); the Cobb–Douglas final-good producer equalises expenditures
  (`appropriateTech_cobbDouglas_optimal`).
* The equilibrium in closed form: (18.19)–(18.21) (`equation_18_19`, `equation_18_20`,
  `equation_18_21`), the numeraire `∫₀¹ ln p = 0` (`appropriateTech_numeraire`), expenditure
  equalisation and market clearing, **(18.22) corrected**: `Y = e^{−1}/(1−β)·[(N_L L)^{1/2} +
  (N_H ωH)^{1/2}]²` (`equation_18_22`), refuting the printed constant `exp(−β)`
  (`equation_18_22_printed_false`), and the skill premium (18.23) (`equation_18_23`);
  Exercise 18.22.
* **Proposition 18.7** (Exercise 18.23): equal profits of the two machine types in the North iff
  `N_H/N_L = ωHⁿ/Lⁿ` (18.25), with the Northern relative price, threshold and skill premium
  (`proposition_18_7`).
* **Proposition 18.8** (Exercise 18.24): the steady-state technology uniquely maximises Northern net
  output for given `N_H + N_L` (`proposition_18_8_1`), and `yₙ > y_s`, `yₙ^{eff} > y_s^{eff}`
  (`proposition_18_8_2`).
* Exercise 18.25 (world market for technologies: `exercise_18_25_1`, `exercise_18_25_2`) and
  Exercise 18.26 (the CES version: `exercise_18_26_1`, `exercise_18_26_2`).
-/

namespace Acemoglu.TechnologyDiffusion

open Real Set Filter Topology MeasureTheory

section AppropriateSector

/-- Acemoglu, machine demand with unskilled labour, MS p. 723 (Ch 15's (15.13)): given the price
`p` of intermediate `i` and the price `p^x` of a machine, the producer's profit
`p/(1−β)·((1−i)l)^β x^{1−β} − p^x x` is maximised at `x = (p/p^x)^{1/β}(1−i)l`, which is the
book's `[p((1−i)l)^β/p^x]^{1/β}`. -/
theorem appropriateTech_xL {p px β i l x : ℝ} (hp : 0 < p) (hpx : 0 < px) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hi : i < 1) (hl : 0 < l) (hx : 0 ≤ x) :
    p / (1 - β) * ((1 - i) * l) ^ β * x ^ (1 - β) - px * x ≤
        p / (1 - β) * ((1 - i) * l) ^ β * ((p / px) ^ (1 / β) * ((1 - i) * l)) ^ (1 - β) -
          px * ((p / px) ^ (1 / β) * ((1 - i) * l)) ∧
      (p * ((1 - i) * l) ^ β / px) ^ (1 / β) = (p / px) ^ (1 / β) * ((1 - i) * l) := by
  have hil : 0 < (1 - i) * l := mul_pos (by linarith) hl
  refine ⟨Acemoglu.DirectedTechnicalChange.equation_15_13 hp hpx hβ0 hβ1 hil hx, ?_⟩
  rw [mul_div_right_comm, mul_rpow (by positivity) (by positivity), ← rpow_mul hil.le,
    mul_one_div_cancel hβ0.ne', rpow_one]

/-- Acemoglu, machine demand with skilled labour, MS p. 723 (corrected): the maximiser is
`x_H = [p(iωh)^β/p^x_H]^{1/β} = (p/p^x_H)^{1/β} iωh`. -/
theorem appropriateTech_xH {p px β i ω h x : ℝ} (hp : 0 < p) (hpx : 0 < px) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hi : 0 < i) (hω : 0 < ω) (hh : 0 < h) (hx : 0 ≤ x) :
    p / (1 - β) * (i * ω * h) ^ β * x ^ (1 - β) - px * x ≤
        p / (1 - β) * (i * ω * h) ^ β * ((p / px) ^ (1 / β) * (i * ω * h)) ^ (1 - β) -
          px * ((p / px) ^ (1 / β) * (i * ω * h)) ∧
      (p * (i * ω * h) ^ β / px) ^ (1 / β) = (p / px) ^ (1 / β) * (i * ω * h) := by
  have hil : 0 < i * ω * h := by positivity
  refine ⟨Acemoglu.DirectedTechnicalChange.equation_15_13 hp hpx hβ0 hβ1 hil hx, ?_⟩
  rw [mul_div_right_comm, mul_rpow (by positivity) (by positivity), ← rpow_mul hil.le,
    mul_one_div_cancel hβ0.ne', rpow_one]

/-- **Correction (misprint, MS p. 723).** The printed demand for skill-complementary machines,
`x_H = [p(iωh)^β/p^x_L]^{1/β}`, uses the price of the *unskilled* machines. When `p^x_L ≠ p^x_H` it
is not the producer's choice: with `β = 1/2`, `p = 1`, `iωh = 1`, `p^x_H = 2`, `p^x_L = 1` the
printed quantity `1` earns `0`, less than the `1/2` earned at the correct `x_H = 1/4`. -/
theorem appropriateTech_xH_printed_false :
    let profit : ℝ → ℝ := fun x => 1 / (1 - 1 / 2) * (1 : ℝ) ^ ((1 : ℝ) / 2) *
      x ^ (1 - (1 : ℝ) / 2) - 2 * x
    (1 * 1 ^ ((1 : ℝ) / 2) / 1 : ℝ) ^ (1 / ((1 : ℝ) / 2)) = 1 ∧
      (1 * 1 ^ ((1 : ℝ) / 2) / 2 : ℝ) ^ (1 / ((1 : ℝ) / 2)) = 1 / 4 ∧
        profit 1 < profit (1 / 4) := by
  intro profit
  have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hs : ((1 : ℝ) / 4) ^ (1 - (1 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by simp, ?_, ?_⟩
  · rw [h2, one_rpow, mul_one, rpow_two]; norm_num
  · simp only [profit, one_rpow, mul_one, hs]
    norm_num

/-- Acemoglu, MS p. 724, with Ch 13's (13.9) (`exercise_13_2`): facing the isoelastic demand
`p^{−1/β}E`, a technology monopolist with marginal cost `ψ = 1 − β` charges the price 1. -/
theorem appropriateTech_monopolyPrice {β E p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 0 < E)
    (hp : 0 < p) :
    (p - (1 - β)) * (p ^ (-(1 / β)) * E) ≤ (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * E) := by
  have h := Acemoglu.ExpandingVariety.exercise_13_2 hβ0 hβ1 hE (by linarith : 0 < 1 - β) hp
  rwa [div_self (by linarith : (1 - β) ≠ 0)] at h

/-- Acemoglu, (18.18), MS p. 724: with machine price 1, the demands `x_L = p^{1/β}(1−i)l`,
`x_H = p^{1/β}iωh` give sector output `y = p^{(1−β)/β}[N_L(1−i)l + N_H iωh]/(1−β)`. -/
theorem equation_18_18 {β p NL NH i l h ω : ℝ} (hp : 0 < p) (hi0 : 0 ≤ i)
    (hi1 : i ≤ 1) (hl : 0 ≤ l) (hh : 0 ≤ h) (hω : 0 ≤ ω) :
    1 / (1 - β) * (NL * (p ^ (1 / β) * ((1 - i) * l)) ^ (1 - β) * ((1 - i) * l) ^ β +
        NH * (p ^ (1 / β) * (i * ω * h)) ^ (1 - β) * (i * ω * h) ^ β) =
      1 / (1 - β) * p ^ ((1 - β) / β) * (NL * (1 - i) * l + NH * i * ω * h) := by
  have e : ∀ E : ℝ, 0 ≤ E → (p ^ (1 / β) * E) ^ (1 - β) * E ^ β = p ^ ((1 - β) / β) * E := by
    intro E hE
    rw [mul_rpow (by positivity) hE, ← rpow_mul hp.le, mul_assoc, ← rpow_add' hE (by simp)]
    simp only [sub_add_cancel, rpow_one]
    congr 2; ring
  rw [mul_assoc NL, e _ (mul_nonneg (by linarith) hl), mul_assoc NH,
    e _ (by positivity)]
  ring

/-- Value added per worker, MS p. 724: revenue `p y` minus machine spending `p^{1/β}E` (machines at
price 1), per efficiency unit `E`, is `β/(1−β)·p^{1/β}`; under perfect competition this is the wage
per efficiency unit. -/
theorem appropriateTech_valueAdded {β p E : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    p * (1 / (1 - β) * p ^ ((1 - β) / β) * E) - p ^ (1 / β) * E =
      β / (1 - β) * p ^ (1 / β) * E := by
  have h1β : 1 - β ≠ 0 := by linarith
  have e : p * p ^ ((1 - β) / β) = p ^ (1 / β) := by
    rw [← rpow_one_add' hp.le]
    · congr 1; field_simp; ring
    · rw [show 1 + (1 - β) / β = 1 / β by field_simp; ring]; positivity
  have e2 : p * (1 / (1 - β) * p ^ ((1 - β) / β) * E) =
      1 / (1 - β) * (p * p ^ ((1 - β) / β)) * E := by ring
  rw [e2, e]
  field_simp
  ring

end AppropriateSector

section AppropriateProp186

/-- Relative productivity of skilled to unskilled labour (with their technologies) in sector `i`,
`N_H ω i/(N_L(1−i))`, MS p. 726. -/
noncomputable def appropriateTech_relProd (NL NH ω i : ℝ) : ℝ := NH * ω * i / (NL * (1 - i))

/-- Acemoglu, MS p. 726 (sketch of Proposition 18.7, which is the argument of Proposition 18.6):
relative profitability of skilled workers is strictly increasing in `i ∈ [0, 1)`. -/
theorem appropriateTech_relProd_strictMono {NL NH ω : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) : StrictMonoOn (appropriateTech_relProd NL NH ω) (Ico 0 1) := by
  intro i hi j hj hij
  unfold appropriateTech_relProd
  have h1 : 0 < 1 - i := by linarith [hi.2]
  have h2 : 0 < 1 - j := by linarith [hj.2]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < NH * ω * NL := by positivity
  nlinarith [hi.1]

/-- The threshold of Proposition 18.6 for given wages `w_L, w_H`:
`I = w_H N_L/(w_H N_L + w_L N_H ω)`, where an efficiency unit costs the same with either factor. -/
noncomputable def appropriateTech_threshold (NL NH ω wL wH : ℝ) : ℝ :=
  wH * NL / (wH * NL + wL * NH * ω)

/-- **Proposition 18.6, threshold (Exercise 18.21)**, MS p. 724: `I ∈ (0, 1)`, and unskilled labour
is strictly cheaper per efficiency unit, `w_L/(N_L(1−i)) < w_H/(N_H ωi)`, exactly for `i < I`. -/
theorem proposition_18_6_threshold {NL NH ω wL wH : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) (hwL : 0 < wL) (hwH : 0 < wH) :
    0 < appropriateTech_threshold NL NH ω wL wH ∧ appropriateTech_threshold NL NH ω wL wH < 1 ∧
      ∀ i, 0 < i → i < 1 →
        (wL * (NH * ω * i) < wH * (NL * (1 - i)) ↔
          i < appropriateTech_threshold NL NH ω wL wH) := by
  unfold appropriateTech_threshold
  have hpos : 0 < wL * NH * ω := by positivity
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, fun i _ _ => ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Proposition 18.6 (Exercise 18.21)**, MS p. 724: below the threshold no skilled worker is
employed. If `(l, h) ≥ 0` produces the efficiency units `E` at least cost, `w_L l + w_H h`, then
`h = 0` whenever unskilled labour is strictly cheaper per efficiency unit. -/
theorem proposition_18_6_unskilled {NL NH ω wL wH i l h : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) (hwL : 0 < wL) (hwH : 0 < wH) (hi0 : 0 < i) (hi1 : i < 1) (hl : 0 ≤ l)
    (hh : 0 ≤ h)
    (hmin : ∀ l' h', 0 ≤ l' → 0 ≤ h' →
      NL * (1 - i) * l' + NH * ω * i * h' = NL * (1 - i) * l + NH * ω * i * h →
        wL * l + wH * h ≤ wL * l' + wH * h')
    (hcheap : i < appropriateTech_threshold NL NH ω wL wH) : h = 0 := by
  have hc := ((proposition_18_6_threshold hNL hNH hω hwL hwH).2.2 i hi0 hi1).2 hcheap
  by_contra hne
  have hpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hne)
  have h1i : 0 < 1 - i := by linarith
  have hk : 0 < NL * (1 - i) := by positivity
  have := hmin (l + NH * ω * i * h / (NL * (1 - i))) 0 (by positivity) le_rfl
    (by field_simp; ring)
  have e : wL * (l + NH * ω * i * h / (NL * (1 - i))) + wH * 0 =
      wL * l + wL * (NH * ω * i) * h / (NL * (1 - i)) := by ring
  rw [e] at this
  have h2 : wL * (NH * ω * i) * h / (NL * (1 - i)) < wH * h := by
    rw [div_lt_iff₀ hk]; nlinarith
  linarith

/-- **Proposition 18.6 (Exercise 18.21)**, MS p. 724: above the threshold no unskilled worker is
employed. -/
theorem proposition_18_6_skilled {NL NH ω wL wH i l h : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) (hwL : 0 < wL) (hwH : 0 < wH) (hi0 : 0 < i) (hi1 : i < 1) (hl : 0 ≤ l)
    (hh : 0 ≤ h)
    (hmin : ∀ l' h', 0 ≤ l' → 0 ≤ h' →
      NL * (1 - i) * l' + NH * ω * i * h' = NL * (1 - i) * l + NH * ω * i * h →
        wL * l + wH * h ≤ wL * l' + wH * h')
    (hdear : appropriateTech_threshold NL NH ω wL wH < i) : l = 0 := by
  have hc : wH * (NL * (1 - i)) < wL * (NH * ω * i) := by
    have h' := (proposition_18_6_threshold hNL hNH hω hwL hwH).2.2 i hi0 hi1
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : appropriateTech_threshold NL NH ω wL wH = i := by
        unfold appropriateTech_threshold
        rw [div_eq_iff (by positivity)]; nlinarith
      linarith
    · linarith [h'.1 hlt]
  by_contra hne
  have hpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hne)
  have h1i : 0 < 1 - i := by linarith
  have hk : 0 < NH * ω * i := by positivity
  have := hmin 0 (h + NL * (1 - i) * l / (NH * ω * i)) le_rfl (by positivity)
    (by field_simp; ring)
  have e : wL * 0 + wH * (h + NL * (1 - i) * l / (NH * ω * i)) =
      wH * h + wH * (NL * (1 - i)) * l / (NH * ω * i) := by ring
  rw [e] at this
  have h2 : wH * (NL * (1 - i)) * l / (NH * ω * i) < wL * l := by
    rw [div_lt_iff₀ hk]; nlinarith
  linarith

/-- **Proposition 18.6, prices (Exercise 18.21)**, MS p. 724: in a sector using unskilled labour,
zero profits (value added per worker `β/(1−β)·p^{1/β}N_L(1−i)` equal to `w_L`) hold iff
`p = P_L(1−i)^{−β}` with `P_L = ((1−β)w_L/(βN_L))^β`. -/
theorem proposition_18_6_prices_L {β NL wL i p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hNL : 0 < NL) (hwL : 0 < wL) (hi : i < 1) (hp : 0 < p) :
    β / (1 - β) * p ^ (1 / β) * (NL * (1 - i)) = wL ↔
      p = ((1 - β) * wL / (β * NL)) ^ β * (1 - i) ^ (-β) := by
  have h1i : 0 < 1 - i := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hiff : β / (1 - β) * p ^ (1 / β) * (NL * (1 - i)) = wL ↔
      p ^ (1 / β) = (1 - β) * wL / (β * NL) / (1 - i) := by
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [hiff]
  constructor
  · intro h
    have := congrArg (fun x => x ^ β) h
    rw [← rpow_mul hp.le, one_div_mul_cancel hβ0.ne', rpow_one,
      div_rpow (by positivity) h1i.le] at this
    rw [this, rpow_neg h1i.le, div_eq_mul_inv]
  · intro h
    rw [h, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      mul_one_div_cancel hβ0.ne', rpow_one, ← rpow_mul h1i.le, neg_mul,
      mul_one_div_cancel hβ0.ne', rpow_neg_one]
    ring

/-- **Proposition 18.6, prices (Exercise 18.21)**, MS p. 724: in a sector using skilled labour,
`β/(1−β)·p^{1/β}N_H ωi = w_H` iff `p = P_H i^{−β}` with `P_H = ((1−β)w_H/(βN_H ω))^β`. -/
theorem proposition_18_6_prices_H {β NH ω wH i p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hNH : 0 < NH) (hω : 0 < ω) (hwH : 0 < wH) (hi : 0 < i) (hp : 0 < p) :
    β / (1 - β) * p ^ (1 / β) * (NH * ω * i) = wH ↔
      p = ((1 - β) * wH / (β * (NH * ω))) ^ β * i ^ (-β) := by
  have h1β : 0 < 1 - β := by linarith
  have hiff : β / (1 - β) * p ^ (1 / β) * (NH * ω * i) = wH ↔
      p ^ (1 / β) = (1 - β) * wH / (β * (NH * ω)) / i := by
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [hiff]
  constructor
  · intro h
    have := congrArg (fun x => x ^ β) h
    rw [← rpow_mul hp.le, one_div_mul_cancel hβ0.ne', rpow_one,
      div_rpow (by positivity) hi.le] at this
    rw [this, rpow_neg hi.le, div_eq_mul_inv]
  · intro h
    rw [h, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      mul_one_div_cancel hβ0.ne', rpow_one, ← rpow_mul hi.le, neg_mul,
      mul_one_div_cancel hβ0.ne', rpow_neg_one]
    ring

/-- **Proposition 18.6, labour allocation (Exercise 18.21)**, MS p. 724: if every unskilled sector
`i ∈ (0, I)` with price `P_L(1−i)^{−β}` has expenditure `p(i)y(i) = Y` (Cobb–Douglas), then
employment is the same in all of them, and labour-market clearing `∫₀^I l = L` gives `l = L/I`. -/
theorem proposition_18_6_labour_L {β NL PL Y L I : ℝ} {l : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hNL : 0 < NL) (hPL : 0 < PL) (hI0 : 0 < I) (hI1 : I ≤ 1)
    (hexp : ∀ i ∈ Ioo 0 I, PL * (1 - i) ^ (-β) *
      (1 / (1 - β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β) * (NL * (1 - i) * l i)) = Y)
    (hclear : ∫ i in (0 : ℝ)..I, l i = L) : ∀ i ∈ Ioo 0 I, l i = L / I := by
  have h1β : 0 < 1 - β := by linarith
  set c := (1 - β) * Y / (PL ^ (1 / β) * NL) with hc
  have hconst : ∀ i ∈ Ioo 0 I, l i = c := by
    intro i hi
    have h1i : 0 < 1 - i := by linarith [hi.2]
    have hpow : PL * (1 - i) ^ (-β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β) =
        PL ^ (1 / β) / (1 - i) := by
      have hq : 0 < PL * (1 - i) ^ (-β) := by positivity
      have he : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
      have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he]; positivity
      rw [← rpow_one_add' hq.le hne, he, mul_rpow hPL.le (by positivity), ← rpow_mul h1i.le,
        neg_mul, mul_one_div_cancel hβ0.ne', rpow_neg_one, ← div_eq_mul_inv]
    have h := hexp i hi
    have e : PL * (1 - i) ^ (-β) * (1 / (1 - β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β) *
        (NL * (1 - i) * l i)) = (PL * (1 - i) ^ (-β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β)) *
          (NL * (1 - i) * l i) / (1 - β) := by ring
    rw [e, hpow] at h
    rw [hc, eq_div_iff (by positivity), ← h]
    field_simp
  have hint : ∫ i in (0 : ℝ)..I, l i = c * I := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
    · simp [mul_comm]
    · filter_upwards [Measure.ae_ne volume I] with x hxI hx
      rw [uIoc_of_le hI0.le] at hx
      exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hxI⟩
  intro i hi
  rw [hconst i hi, eq_div_iff hI0.ne', ← hclear, hint]

/-- **Proposition 18.6, labour allocation (Exercise 18.21)**, MS p. 724: in the skilled sectors
`i ∈ (I, 1)` with price `P_H i^{−β}` and `p y = Y`, employment is uniform and equals `H/(1−I)`. -/
theorem proposition_18_6_labour_H {β NH ω PH Y H I : ℝ} {h : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hNH : 0 < NH) (hω : 0 < ω) (hPH : 0 < PH) (hI0 : 0 ≤ I) (hI1 : I < 1)
    (hexp : ∀ i ∈ Ioo I 1, PH * i ^ (-β) *
      (1 / (1 - β) * (PH * i ^ (-β)) ^ ((1 - β) / β) * (NH * i * ω * h i)) = Y)
    (hclear : ∫ i in I..1, h i = H) : ∀ i ∈ Ioo I 1, h i = H / (1 - I) := by
  have h1β : 0 < 1 - β := by linarith
  set c := (1 - β) * Y / (PH ^ (1 / β) * (NH * ω)) with hc
  have hconst : ∀ i ∈ Ioo I 1, h i = c := by
    intro i hi
    have hi0 : 0 < i := lt_of_le_of_lt hI0 hi.1
    have hpow : PH * i ^ (-β) * (PH * i ^ (-β)) ^ ((1 - β) / β) = PH ^ (1 / β) / i := by
      have hq : 0 < PH * i ^ (-β) := by positivity
      have he : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
      have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he]; positivity
      rw [← rpow_one_add' hq.le hne, he, mul_rpow hPH.le (by positivity), ← rpow_mul hi0.le,
        neg_mul, mul_one_div_cancel hβ0.ne', rpow_neg_one, ← div_eq_mul_inv]
    have hh := hexp i hi
    have e : PH * i ^ (-β) * (1 / (1 - β) * (PH * i ^ (-β)) ^ ((1 - β) / β) *
        (NH * i * ω * h i)) = (PH * i ^ (-β) * (PH * i ^ (-β)) ^ ((1 - β) / β)) *
          (NH * i * ω * h i) / (1 - β) := by ring
    rw [e, hpow] at hh
    rw [hc, eq_div_iff (by positivity), ← hh]
    field_simp
  have hint : ∫ i in I..1, h i = c * (1 - I) := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
    · simp [mul_comm]
    · filter_upwards [Measure.ae_ne volume 1] with x hx1 hx
      rw [uIoc_of_le hI1.le] at hx
      exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  intro i hi
  rw [hconst i hi, eq_div_iff (by linarith), ← hclear, hint]

/-- Acemoglu, (18.16), MS p. 722: the Cobb–Douglas final-good producer facing prices `p(i)` with
`∫₀¹ ln p = 0` (the numeraire) and spending `∫₀¹ p y ≤ E` obtains at most `exp ∫₀¹ ln y ≤ E`, with
equality when expenditures are equalised, `p(i)y(i) = E`: "Cobb–Douglas equalises expenditures"
(MS p. 726). -/
theorem appropriateTech_cobbDouglas_optimal {p y : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hp : ∀ i ∈ Icc (0 : ℝ) 1, 0 < p i) (hy : ∀ i ∈ Icc (0 : ℝ) 1, 0 < y i)
    (hnum : ∫ i in (0 : ℝ)..1, Real.log (p i) = 0)
    (hlp : IntervalIntegrable (fun i => Real.log (p i)) volume 0 1)
    (hly : IntervalIntegrable (fun i => Real.log (y i)) volume 0 1)
    (hpy : IntervalIntegrable (fun i => p i * y i) volume 0 1)
    (hbudget : ∫ i in (0 : ℝ)..1, p i * y i ≤ E) :
    Real.exp (∫ i in (0 : ℝ)..1, Real.log (y i)) ≤ E := by
  have hsplit : ∫ i in (0 : ℝ)..1, Real.log (y i) =
      ∫ i in (0 : ℝ)..1, Real.log (p i * y i) := by
    have : ∫ i in (0 : ℝ)..1, Real.log (p i * y i) =
        ∫ i in (0 : ℝ)..1, (Real.log (p i) + Real.log (y i)) := by
      apply intervalIntegral.integral_congr
      intro i hi
      rw [uIcc_of_le zero_le_one] at hi
      exact Real.log_mul (hp i hi).ne' (hy i hi).ne'
    rw [this, intervalIntegral.integral_add hlp hly, hnum, zero_add]
  have hbound : ∫ i in (0 : ℝ)..1, Real.log (p i * y i) ≤
      ∫ i in (0 : ℝ)..1, (p i * y i / E - 1 + Real.log E) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · refine (hlp.add hly).congr fun i hi => ?_
      rw [uIoc_of_le zero_le_one] at hi
      exact (Real.log_mul (hp i ⟨hi.1.le, hi.2⟩).ne' (hy i ⟨hi.1.le, hi.2⟩).ne').symm
    · exact ((hpy.div_const E).sub intervalIntegrable_const).add intervalIntegrable_const
    · intro i hi
      have hq : 0 < p i * y i / E := div_pos (mul_pos (hp i hi) (hy i hi)) hE
      have := Real.log_le_sub_one_of_pos hq
      rw [Real.log_div (mul_pos (hp i hi) (hy i hi)).ne' hE.ne'] at this
      linarith
  rw [intervalIntegral.integral_add ((hpy.div_const E).sub intervalIntegrable_const)
    intervalIntegrable_const, intervalIntegral.integral_sub (hpy.div_const E)
    intervalIntegrable_const, intervalIntegral.integral_div] at hbound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hbound
  have h1 : (∫ i in (0 : ℝ)..1, p i * y i) / E ≤ 1 := by rw [div_le_one hE]; exact hbudget
  rw [hsplit, ← Real.exp_log hE]
  exact Real.exp_le_exp.2 (by linarith)

end AppropriateProp186

section AppropriateEquilibrium

/-- `(N_L L)^{1/2}`. -/
noncomputable def appropriateTech_aL (NL L : ℝ) : ℝ := Real.sqrt (NL * L)

/-- `(N_H ωH)^{1/2}`. -/
noncomputable def appropriateTech_bH (NH ω H : ℝ) : ℝ := Real.sqrt (NH * (ω * H))

/-- The equilibrium threshold, `I = (N_L L)^{1/2}/[(N_L L)^{1/2} + (N_H ωH)^{1/2}]` ((18.21)). -/
noncomputable def appropriateTech_I (NL NH ω L H : ℝ) : ℝ :=
  appropriateTech_aL NL L / (appropriateTech_aL NL L + appropriateTech_bH NH ω H)

/-- The price index `P_L` of labour-intensive intermediates, normalised by `∫₀¹ ln p = 0`:
`ln P_L = −β[1 + ln a − ln(a + b)]` with `a = (N_L L)^{1/2}`, `b = (N_H ωH)^{1/2}`. -/
noncomputable def appropriateTech_PL (β NL NH ω L H : ℝ) : ℝ :=
  Real.exp (-β * (1 + Real.log (appropriateTech_aL NL L) -
    Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)))

/-- The price index `P_H` of skill-intensive intermediates: `ln P_H = −β[1 + ln b − ln(a + b)]`. -/
noncomputable def appropriateTech_PH (β NL NH ω L H : ℝ) : ℝ :=
  Real.exp (-β * (1 + Real.log (appropriateTech_bH NH ω H) -
    Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)))

/-- Equilibrium prices of Proposition 18.6: `p(i) = P_L(1−i)^{−β}` for `i ≤ I`, `P_H i^{−β}`
above. -/
noncomputable def appropriateTech_price (β NL NH ω L H i : ℝ) : ℝ :=
  if i ≤ appropriateTech_I NL NH ω L H then appropriateTech_PL β NL NH ω L H * (1 - i) ^ (-β)
  else appropriateTech_PH β NL NH ω L H * i ^ (-β)

/-- Equilibrium unskilled employment: `L/I` in sectors `i ≤ I`, zero above. -/
noncomputable def appropriateTech_labL (NL NH ω L H i : ℝ) : ℝ :=
  if i ≤ appropriateTech_I NL NH ω L H then L / appropriateTech_I NL NH ω L H else 0

/-- Equilibrium skilled employment: zero for `i ≤ I`, `H/(1−I)` above. -/
noncomputable def appropriateTech_labH (NL NH ω L H i : ℝ) : ℝ :=
  if i ≤ appropriateTech_I NL NH ω L H then 0 else H / (1 - appropriateTech_I NL NH ω L H)

/-- Equilibrium sector output (18.18). -/
noncomputable def appropriateTech_sectorY (β NL NH ω L H i : ℝ) : ℝ :=
  1 / (1 - β) * appropriateTech_price β NL NH ω L H i ^ ((1 - β) / β) *
    (NL * (1 - i) * appropriateTech_labL NL NH ω L H i +
      NH * i * ω * appropriateTech_labH NL NH ω L H i)

/-- Aggregate output in the corrected form of (18.22):
`Y = e^{−1}/(1−β)·[(N_L L)^{1/2} + (N_H ωH)^{1/2}]²`. -/
noncomputable def appropriateTech_output (β NL NH ω L H : ℝ) : ℝ :=
  Real.exp (-1) / (1 - β) * (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2

/-- Wages: value added per worker, `w_L = β/(1−β)·P_L^{1/β}N_L`, `w_H = β/(1−β)·P_H^{1/β}N_H ω`. -/
noncomputable def appropriateTech_wL (β NL NH ω L H : ℝ) : ℝ :=
  β / (1 - β) * appropriateTech_PL β NL NH ω L H ^ (1 / β) * NL

noncomputable def appropriateTech_wH (β NL NH ω L H : ℝ) : ℝ :=
  β / (1 - β) * appropriateTech_PH β NL NH ω L H ^ (1 / β) * (NH * ω)

/-- Standing positivity hypotheses for the equilibrium of §18.4.3. -/
structure appropriateTech_Pos (β NL NH ω L H : ℝ) : Prop where
  hβ0 : 0 < β
  hβ1 : β < 1
  hNL : 0 < NL
  hNH : 0 < NH
  hω : 0 < ω
  hL : 0 < L
  hH : 0 < H

theorem appropriateTech_Pos_instance : appropriateTech_Pos (1 / 2) 1 1 2 1 1 :=
  ⟨by norm_num, by norm_num, one_pos, one_pos, two_pos, one_pos, one_pos⟩

section AppropriateEquilibriumFacts

variable {β NL NH ω L H : ℝ}

theorem appropriateTech_aL_pos (P : appropriateTech_Pos β NL NH ω L H) :
    0 < appropriateTech_aL NL L := Real.sqrt_pos.2 (mul_pos P.hNL P.hL)

theorem appropriateTech_bH_pos (P : appropriateTech_Pos β NL NH ω L H) :
    0 < appropriateTech_bH NH ω H := Real.sqrt_pos.2 (mul_pos P.hNH (mul_pos P.hω P.hH))

theorem appropriateTech_aL_sq (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_aL NL L ^ 2 = NL * L := Real.sq_sqrt (mul_pos P.hNL P.hL).le

theorem appropriateTech_bH_sq (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_bH NH ω H ^ 2 = NH * (ω * H) :=
  Real.sq_sqrt (mul_pos P.hNH (mul_pos P.hω P.hH)).le

theorem appropriateTech_I_mem (P : appropriateTech_Pos β NL NH ω L H) :
    0 < appropriateTech_I NL NH ω L H ∧ appropriateTech_I NL NH ω L H < 1 := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  unfold appropriateTech_I
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

theorem appropriateTech_one_sub_I (P : appropriateTech_Pos β NL NH ω L H) :
    1 - appropriateTech_I NL NH ω L H =
      appropriateTech_bH NH ω H / (appropriateTech_aL NL L + appropriateTech_bH NH ω H) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  unfold appropriateTech_I; field_simp; ring

theorem appropriateTech_PL_pow (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PL β NL NH ω L H ^ (1 / β) = Real.exp (-1) *
      (appropriateTech_aL NL L + appropriateTech_bH NH ω H) / appropriateTech_aL NL L := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hβ := P.hβ0
  unfold appropriateTech_PL
  rw [← Real.exp_mul, show -β * (1 + Real.log (appropriateTech_aL NL L) -
      Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)) * (1 / β) =
      -1 + Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H) -
        Real.log (appropriateTech_aL NL L) by field_simp; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log ha]

theorem appropriateTech_PH_pow (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H ^ (1 / β) = Real.exp (-1) *
      (appropriateTech_aL NL L + appropriateTech_bH NH ω H) / appropriateTech_bH NH ω H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hβ := P.hβ0
  unfold appropriateTech_PH
  rw [← Real.exp_mul, show -β * (1 + Real.log (appropriateTech_bH NH ω H) -
      Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)) * (1 / β) =
      -1 + Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H) -
        Real.log (appropriateTech_bH NH ω H) by field_simp; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hb]

/-- `P_H/P_L = (a/b)^β`. -/
theorem appropriateTech_price_ratio (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
      (appropriateTech_aL NL L / appropriateTech_bH NH ω H) ^ β := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  unfold appropriateTech_PH appropriateTech_PL
  rw [← Real.exp_sub, rpow_def_of_pos (by positivity), Real.log_div ha.ne' hb.ne']
  congr 1; ring

/-- Acemoglu, (18.21), MS p. 725: `I/(1−I) = (N_H ωH/(N_L L))^{−1/2}`. -/
theorem equation_18_21 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_I NL NH ω L H / (1 - appropriateTech_I NL NH ω L H) =
      (NH * (ω * H) / (NL * L)) ^ (-(1 : ℝ) / 2) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_one_sub_I P, ← appropriateTech_aL_sq P, ← appropriateTech_bH_sq P,
    ← div_pow, ← rpow_natCast, ← rpow_mul (by positivity)]
  unfold appropriateTech_I
  rw [show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, rpow_neg_one, inv_div]
  field_simp

/-- Acemoglu, (18.20), MS p. 724: `P_H/P_L = (N_H ωH/(N_L L))^{−β/2}`. -/
theorem equation_18_20 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
      (NH * (ω * H) / (NL * L)) ^ (-β / 2) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_price_ratio P, ← appropriateTech_aL_sq P, ← appropriateTech_bH_sq P,
    ← div_pow, ← rpow_natCast, ← rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (-β / 2) = -β by ring, rpow_neg (by positivity), ← inv_rpow
      (by positivity), inv_div]

/-- Acemoglu, (18.19), MS p. 724: `P_H/P_L = ([N_H ωH/(1−I)]/[N_L L/I])^{−β}`. -/
theorem equation_18_19 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
      ((NH * (ω * H) / (1 - appropriateTech_I NL NH ω L H)) /
        (NL * L / appropriateTech_I NL NH ω L H)) ^ (-β) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_price_ratio P, appropriateTech_one_sub_I P, ← appropriateTech_aL_sq P,
    ← appropriateTech_bH_sq P, rpow_neg (by unfold appropriateTech_I; positivity),
    ← inv_rpow (by unfold appropriateTech_I; positivity)]
  congr 1
  unfold appropriateTech_I
  field_simp

/-- The threshold sector is indifferent, MS p. 724: `P_L(1−I)^{−β} = P_H I^{−β}`. -/
theorem appropriateTech_threshold_indifferent (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PL β NL NH ω L H * (1 - appropriateTech_I NL NH ω L H) ^ (-β) =
      appropriateTech_PH β NL NH ω L H * appropriateTech_I NL NH ω L H ^ (-β) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hI := appropriateTech_I_mem P
  have hPL : 0 < appropriateTech_PL β NL NH ω L H := Real.exp_pos _
  have hr := appropriateTech_price_ratio P
  rw [div_eq_iff hPL.ne'] at hr
  have h1I : 0 < 1 - appropriateTech_I NL NH ω L H := by linarith [hI.2]
  have hab : appropriateTech_aL NL L / appropriateTech_bH NH ω H =
      appropriateTech_I NL NH ω L H / (1 - appropriateTech_I NL NH ω L H) := by
    rw [appropriateTech_one_sub_I P]; unfold appropriateTech_I; field_simp
  rw [hr, hab, div_rpow hI.1.le h1I.le, rpow_neg hI.1.le, rpow_neg h1I.le]
  have : 0 < appropriateTech_I NL NH ω L H ^ β := rpow_pos_of_pos hI.1 β
  have : 0 < (1 - appropriateTech_I NL NH ω L H) ^ β := rpow_pos_of_pos h1I β
  field_simp

/-- The value of `p^{1/β}` in each sector: `P_L^{1/β}/(1−i)` below the threshold, `P_H^{1/β}/i`
above. -/
theorem appropriateTech_price_pow (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    appropriateTech_price β NL NH ω L H i ^ (1 / β) =
      if i ≤ appropriateTech_I NL NH ω L H then
        appropriateTech_PL β NL NH ω L H ^ (1 / β) / (1 - i)
      else appropriateTech_PH β NL NH ω L H ^ (1 / β) / i := by
  have hI := appropriateTech_I_mem P
  have hβ := P.hβ0
  unfold appropriateTech_price
  split_ifs with h
  · have h1i : 0 < 1 - i := by linarith
    have hPL : 0 < appropriateTech_PL β NL NH ω L H := Real.exp_pos _
    rw [mul_rpow hPL.le (by positivity), ← rpow_mul h1i.le, neg_mul,
      mul_one_div_cancel hβ.ne', rpow_neg_one]
    ring
  · have hi : 0 < i := by linarith
    have hPH : 0 < appropriateTech_PH β NL NH ω L H := Real.exp_pos _
    rw [mul_rpow hPH.le (by positivity), ← rpow_mul hi.le, neg_mul,
      mul_one_div_cancel hβ.ne', rpow_neg_one]
    ring

theorem appropriateTech_price_pos (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    0 < appropriateTech_price β NL NH ω L H i := by
  have hI := appropriateTech_I_mem P
  unfold appropriateTech_price
  split_ifs with h
  · have h1i : 0 < 1 - i := by linarith
    have := Real.exp_pos (-β * (1 + Real.log (appropriateTech_aL NL L) -
      Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)))
    unfold appropriateTech_PL; positivity
  · have hi : 0 < i := by linarith
    unfold appropriateTech_PH; positivity

/-- **Expenditure equalisation**, MS p. 726: in equilibrium `p(i)y(i) = Y` in every sector. -/
theorem appropriateTech_expenditure (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    appropriateTech_price β NL NH ω L H i * appropriateTech_sectorY β NL NH ω L H i =
      appropriateTech_output β NL NH ω L H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hI := appropriateTech_I_mem P
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hp := appropriateTech_price_pos P i
  have hpow := appropriateTech_price_pow P i
  have e : appropriateTech_price β NL NH ω L H i *
      appropriateTech_price β NL NH ω L H i ^ ((1 - β) / β) =
        appropriateTech_price β NL NH ω L H i ^ (1 / β) := by
    have he : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
    have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he]; positivity
    rw [← rpow_one_add' hp.le hne, he]
  have hsplit : appropriateTech_price β NL NH ω L H i * appropriateTech_sectorY β NL NH ω L H i =
      1 / (1 - β) * (appropriateTech_price β NL NH ω L H i *
        appropriateTech_price β NL NH ω L H i ^ ((1 - β) / β)) *
        (NL * (1 - i) * appropriateTech_labL NL NH ω L H i +
          NH * i * ω * appropriateTech_labH NL NH ω L H i) := by
    unfold appropriateTech_sectorY; ring
  rw [hsplit, e, hpow]
  unfold appropriateTech_labL appropriateTech_labH appropriateTech_output
  have hsqa := appropriateTech_aL_sq P
  have hsqb := appropriateTech_bH_sq P
  have h1I := appropriateTech_one_sub_I P
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  unfold appropriateTech_I
  rw [appropriateTech_I] at h1I
  rw [h1I]
  generalize appropriateTech_aL NL L = a at *
  generalize appropriateTech_bH NH ω H = b at *
  have hab : a + b ≠ 0 := by positivity
  have hIa : a / (a + b) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hIa0 : 0 < a / (a + b) := by positivity
  split_ifs
  · have h1i : 0 < 1 - i := by linarith
    calc 1 / (1 - β) * (Real.exp (-1) * (a + b) / a / (1 - i)) *
          (NL * (1 - i) * (L / (a / (a + b))) + NH * i * ω * 0)
        = Real.exp (-1) / (1 - β) * (a + b) ^ 2 * (NL * L / a ^ 2) := by
          field_simp; ring
      _ = _ := by rw [← hsqa]; field_simp
  · have hi : 0 < i := by linarith
    calc 1 / (1 - β) * (Real.exp (-1) * (a + b) / b / i) *
          (NL * (1 - i) * 0 + NH * i * ω * (H / (b / (a + b))))
        = Real.exp (-1) / (1 - β) * (a + b) ^ 2 * (NH * (ω * H) / b ^ 2) := by
          field_simp; ring
      _ = _ := by rw [← hsqb]; field_simp

/-- Labour-market clearing: `∫₀^I l = L` and `∫_I^1 h = H`. -/
theorem appropriateTech_clearing (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..appropriateTech_I NL NH ω L H, appropriateTech_labL NL NH ω L H i = L ∧
      ∫ i in appropriateTech_I NL NH ω L H..1, appropriateTech_labH NL NH ω L H i = H := by
  have hI := appropriateTech_I_mem P
  constructor
  · rw [intervalIntegral.integral_congr (g := fun _ => L / appropriateTech_I NL NH ω L H)]
    · have := hI.1.ne'
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
    · intro x hx
      rw [uIcc_of_le hI.1.le] at hx
      simp [appropriateTech_labL, hx.2]
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => H / (1 - appropriateTech_I NL NH ω L H))]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      have : 0 < 1 - appropriateTech_I NL NH ω L H := by linarith
      field_simp
    · refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hI.2.le] at hx
      simp [appropriateTech_labH, not_le.2 hx.1]

/-- `∫₀^I ln(1 − i) di = −I − (1−I) ln(1−I)` and `∫_I^1 ln i di = −(1−I) − I ln I`. -/
theorem appropriateTech_log_integrals {I : ℝ} :
    (∫ i in (0 : ℝ)..I, Real.log (1 - i)) = -I - (1 - I) * Real.log (1 - I) ∧
      (∫ i in I..1, Real.log i) = -(1 - I) - I * Real.log I := by
  constructor
  · rw [intervalIntegral.integral_comp_sub_left (fun x => Real.log x) 1, integral_log]
    simp only [sub_zero, Real.log_one, mul_zero]
    ring
  · rw [integral_log]; simp only [Real.log_one, mul_zero]; ring

/-- `ln p` is integrable on `[0, I]` and on `[I, 1]` (logarithmic singularities only). -/
theorem appropriateTech_logPrice_integrable (P : appropriateTech_Pos β NL NH ω L H) :
    IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i)) volume 0
        (appropriateTech_I NL NH ω L H) ∧
      IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i)) volume
        (appropriateTech_I NL NH ω L H) 1 := by
  have hI := appropriateTech_I_mem P
  have hPL : 0 < appropriateTech_PL β NL NH ω L H := Real.exp_pos _
  have hPH : 0 < appropriateTech_PH β NL NH ω L H := Real.exp_pos _
  constructor
  · refine (intervalIntegrable_const.sub (IntervalIntegrable.const_mul ?_ β)).congr
      (f := fun i => Real.log (appropriateTech_PL β NL NH ω L H) - β * Real.log (1 - i))
      fun i hi => ?_
    · have := (intervalIntegral.intervalIntegrable_log' (a := 1)
        (b := 1 - appropriateTech_I NL NH ω L H)).comp_sub_left 1
      simpa using this
    · rw [uIoc_of_le hI.1.le] at hi
      have h1i : 0 < 1 - i := by linarith [hi.2]
      simp only [appropriateTech_price, hi.2, ite_true]
      rw [Real.log_mul hPL.ne' (by positivity), Real.log_rpow h1i]; ring
  · refine (intervalIntegrable_const.sub
      (intervalIntegral.intervalIntegrable_log'.const_mul β)).congr
      (f := fun i => Real.log (appropriateTech_PH β NL NH ω L H) - β * Real.log i)
      fun i hi => ?_
    rw [uIoc_of_le hI.2.le] at hi
    have hi0 : 0 < i := lt_trans hI.1 hi.1
    simp only [appropriateTech_price, not_le.2 hi.1, ite_false]
    rw [Real.log_mul hPH.ne' (by positivity), Real.log_rpow hi0]; ring

/-- **The numeraire** (MS p. 723): the equilibrium prices satisfy `∫₀¹ ln p(i) di = 0`. -/
theorem appropriateTech_numeraire (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..1, Real.log (appropriateTech_price β NL NH ω L H i) = 0 := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hI := appropriateTech_I_mem P
  set I := appropriateTech_I NL NH ω L H with hIdef
  set PL := appropriateTech_PL β NL NH ω L H with hPLdef
  set PH := appropriateTech_PH β NL NH ω L H with hPHdef
  have hPL : 0 < PL := Real.exp_pos _
  have hPH : 0 < PH := Real.exp_pos _
  have hL : ∀ i ∈ Icc (0 : ℝ) I, Real.log (appropriateTech_price β NL NH ω L H i) =
      Real.log PL - β * Real.log (1 - i) := by
    intro i hi
    have h1i : 0 < 1 - i := by linarith [hi.2]
    simp only [appropriateTech_price, ← hIdef, ← hPLdef, hi.2, ite_true]
    rw [Real.log_mul hPL.ne' (by positivity), Real.log_rpow h1i]; ring
  have hH : ∀ i ∈ Ioc I 1, Real.log (appropriateTech_price β NL NH ω L H i) =
      Real.log PH - β * Real.log i := by
    intro i hi
    have hi0 : 0 < i := lt_trans hI.1 hi.1
    simp only [appropriateTech_price, ← hIdef, ← hPHdef, not_le.2 hi.1, ite_false]
    rw [Real.log_mul hPH.ne' (by positivity), Real.log_rpow hi0]; ring
  have hintL : IntervalIntegrable (fun i => Real.log PL - β * Real.log (1 - i)) volume 0 I := by
    refine intervalIntegrable_const.sub (IntervalIntegrable.const_mul ?_ β)
    have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 1 - I)).comp_sub_left 1
    simpa using this
  have hintH : IntervalIntegrable (fun i => Real.log PH - β * Real.log i) volume I 1 :=
    intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_log'.const_mul β)
  have hiL : IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i))
      volume 0 I := hintL.congr fun i hi => by
        rw [uIoc_of_le hI.1.le] at hi; exact (hL i ⟨hi.1.le, hi.2⟩).symm
  have hiH : IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i))
      volume I 1 := hintH.congr fun i hi => by
        rw [uIoc_of_le hI.2.le] at hi; exact (hH i hi).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiH]
  rw [intervalIntegral.integral_congr (g := fun i => Real.log PL - β * Real.log (1 - i))
    (fun i hi => by rw [uIcc_of_le hI.1.le] at hi; exact hL i hi)]
  rw [intervalIntegral.integral_congr_ae (a := I) (b := 1)
    (g := fun i => Real.log PH - β * Real.log i) (Filter.Eventually.of_forall fun i hi => by
      rw [uIoc_of_le hI.2.le] at hi; exact hH i hi)]
  have hlogL : (∫ i in (0 : ℝ)..I, Real.log (1 - i)) = -I - (1 - I) * Real.log (1 - I) :=
    appropriateTech_log_integrals.1
  have hlogH : (∫ i in I..1, Real.log i) = -(1 - I) - I * Real.log I :=
    appropriateTech_log_integrals.2
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 1 - I)).comp_sub_left 1
          simpa using this.const_mul β),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_log'.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlogL, hlogH]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h1I : 1 - I = appropriateTech_bH NH ω H /
      (appropriateTech_aL NL L + appropriateTech_bH NH ω H) := appropriateTech_one_sub_I P
  rw [h1I, hIdef]
  unfold appropriateTech_I
  rw [hPLdef, hPHdef]
  unfold appropriateTech_PL appropriateTech_PH
  rw [Real.log_exp, Real.log_exp, Real.log_div hb.ne' (by positivity),
    Real.log_div ha.ne' (by positivity)]
  field_simp
  ring

/-- **Acemoglu, (18.22), corrected (Exercise 18.22)**, MS p. 725: aggregate output (18.16) is
`exp ∫₀¹ ln y(i) di = e^{−1}/(1−β)·[(N_L L)^{1/2} + (N_H ωH)^{1/2}]²`. -/
theorem equation_18_22 (P : appropriateTech_Pos β NL NH ω L H) :
    Real.exp (∫ i in (0 : ℝ)..1, Real.log (appropriateTech_sectorY β NL NH ω L H i)) =
      appropriateTech_output β NL NH ω L H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hY : 0 < appropriateTech_output β NL NH ω L H := by
    unfold appropriateTech_output; positivity
  have hI := appropriateTech_I_mem P
  have heq : ∀ i ∈ Icc (0 : ℝ) 1, Real.log (appropriateTech_sectorY β NL NH ω L H i) =
      Real.log (appropriateTech_output β NL NH ω L H) -
        Real.log (appropriateTech_price β NL NH ω L H i) := by
    intro i hi
    have hp := appropriateTech_price_pos P i
    have he := appropriateTech_expenditure P i
    have hy : appropriateTech_sectorY β NL NH ω L H i =
        appropriateTech_output β NL NH ω L H / appropriateTech_price β NL NH ω L H i := by
      rw [← he]; field_simp
    rw [hy, Real.log_div hY.ne' hp.ne']
  have hlp : IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i))
      volume 0 1 :=
    (appropriateTech_logPrice_integrable P).1.trans (appropriateTech_logPrice_integrable P).2
  rw [intervalIntegral.integral_congr (g := fun i => Real.log (appropriateTech_output β NL NH ω L H)
    - Real.log (appropriateTech_price β NL NH ω L H i))
    (fun i hi => by rw [uIcc_of_le zero_le_one] at hi; exact heq i hi),
    intervalIntegral.integral_sub intervalIntegrable_const hlp, appropriateTech_numeraire P]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  exact Real.exp_log hY

end AppropriateEquilibriumFacts

end AppropriateEquilibrium

section AppropriateWages

variable {β NL NH ω L H : ℝ}

/-- `P_H^{1/β}/P_L^{1/β} = a/b`. -/
theorem appropriateTech_pow_ratio (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H ^ (1 / β) / appropriateTech_PL β NL NH ω L H ^ (1 / β) =
      appropriateTech_aL NL L / appropriateTech_bH NH ω H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  have : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp

/-- Wages are value added per worker in every active sector (MS p. 724): for `i ≤ I`,
`β/(1−β)·p(i)^{1/β}N_L(1−i) = w_L`; for `i > I`, `β/(1−β)·p(i)^{1/β}N_H ωi = w_H`. -/
theorem appropriateTech_wages_sectors (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    (i ≤ appropriateTech_I NL NH ω L H →
      β / (1 - β) * appropriateTech_price β NL NH ω L H i ^ (1 / β) * (NL * (1 - i)) =
        appropriateTech_wL β NL NH ω L H) ∧
    (appropriateTech_I NL NH ω L H < i →
      β / (1 - β) * appropriateTech_price β NL NH ω L H i ^ (1 / β) * (NH * ω * i) =
        appropriateTech_wH β NL NH ω L H) := by
  have hI := appropriateTech_I_mem P
  rw [appropriateTech_price_pow P i]
  constructor
  · intro h
    have h1i : 0 < 1 - i := by linarith
    simp only [h, ite_true]; unfold appropriateTech_wL; field_simp
  · intro h
    have hi : 0 < i := by linarith
    simp only [not_le.2 h, ite_false]; unfold appropriateTech_wH; field_simp

/-- The threshold of Proposition 18.6 computed from the equilibrium wages is the equilibrium
threshold (18.21). -/
theorem appropriateTech_wages_threshold (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_threshold NL NH ω (appropriateTech_wL β NL NH ω L H)
      (appropriateTech_wH β NL NH ω L H) = appropriateTech_I NL NH ω L H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  unfold appropriateTech_threshold appropriateTech_wL appropriateTech_wH appropriateTech_I
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  have : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp

/-- **Acemoglu, (18.23) (Exercise 18.22)**, MS p. 725: the skill premium
`w_H/w_L = ω(N_H/N_L)^{1/2}(ωH/L)^{−1/2}`. -/
theorem equation_18_23 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H =
      ω * (NH / NL) ^ ((1 : ℝ) / 2) * (ω * H / L) ^ (-(1 : ℝ) / 2) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hL := P.hL
  have hH := P.hH
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hlhs : appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H =
      appropriateTech_aL NL L / appropriateTech_bH NH ω H * (NH * ω / NL) := by
    rw [← appropriateTech_pow_ratio P]
    unfold appropriateTech_wH appropriateTech_wL
    have : 0 < appropriateTech_PL β NL NH ω L H ^ (1 / β) := by
      rw [appropriateTech_PL_pow P]; positivity
    field_simp
  rw [hlhs]
  have hpos1 : 0 < appropriateTech_aL NL L / appropriateTech_bH NH ω H * (NH * ω / NL) := by
    positivity
  have hpos2 : 0 < ω * (NH / NL) ^ ((1 : ℝ) / 2) * (ω * H / L) ^ (-(1 : ℝ) / 2) := by positivity
  rw [← sq_eq_sq₀ hpos1.le hpos2.le]
  have hR : (ω * (NH / NL) ^ ((1 : ℝ) / 2) * (ω * H / L) ^ (-(1 : ℝ) / 2)) ^ 2 =
      ω ^ 2 * (NH / NL) * (ω * H / L)⁻¹ := by
    rw [mul_pow, mul_pow, ← rpow_natCast ((NH / NL) ^ ((1 : ℝ) / 2)), ← rpow_mul (by positivity),
      ← rpow_natCast ((ω * H / L) ^ (-(1 : ℝ) / 2)), ← rpow_mul (by positivity),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, rpow_one, rpow_neg_one]
  rw [hR, mul_pow, div_pow, appropriateTech_aL_sq P, appropriateTech_bH_sq P]
  field_simp

end AppropriateWages

section AppropriateProp187

variable {β NL NH ω L H : ℝ}

/-- Profit of a monopolist owning one unskilled-labour-complementary machine:
`π_L = βP_L^{1/β}L` (MS p. 726, as in Ch 15's (15.15)). -/
noncomputable def appropriateTech_piL (β NL NH ω L H : ℝ) : ℝ :=
  β * appropriateTech_PL β NL NH ω L H ^ (1 / β) * L

/-- Profit of a skill-complementary machine: `π_H = βP_H^{1/β}ωH`. -/
noncomputable def appropriateTech_piH (β NL NH ω L H : ℝ) : ℝ :=
  β * appropriateTech_PH β NL NH ω L H ^ (1 / β) * (ω * H)

/-- `π_L` aggregates the per-sector profits: `∫₀^I β p(i)^{1/β}(1−i)l(i) di = βP_L^{1/β}L`
(the monopolist sells `p^{1/β}(1−i)l` units at markup `β`). -/
theorem appropriateTech_piL_integral (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..appropriateTech_I NL NH ω L H,
        β * appropriateTech_price β NL NH ω L H i ^ (1 / β) * ((1 - i) *
          appropriateTech_labL NL NH ω L H i) = appropriateTech_piL β NL NH ω L H := by
  have hI := appropriateTech_I_mem P
  rw [intervalIntegral.integral_congr (g := fun _ => β * appropriateTech_PL β NL NH ω L H ^
    (1 / β) * L / appropriateTech_I NL NH ω L H)]
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold appropriateTech_piL
    have := hI.1.ne'
    field_simp
  · intro i hi
    rw [uIcc_of_le hI.1.le] at hi
    have h1i : 0 < 1 - i := by linarith [hi.2, hI.2]
    simp only [appropriateTech_price_pow P i, appropriateTech_labL, hi.2, ite_true]
    field_simp

/-- `π_H` aggregates the per-sector profits: `∫_I^1 β p(i)^{1/β} iω h(i) di = βP_H^{1/β}ωH`. -/
theorem appropriateTech_piH_integral (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in appropriateTech_I NL NH ω L H..1,
        β * appropriateTech_price β NL NH ω L H i ^ (1 / β) * (i * ω *
          appropriateTech_labH NL NH ω L H i) = appropriateTech_piH β NL NH ω L H := by
  have hI := appropriateTech_I_mem P
  have h1I : 0 < 1 - appropriateTech_I NL NH ω L H := by linarith [hI.2]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => β * appropriateTech_PH β NL NH ω L H ^
    (1 / β) * (ω * H) / (1 - appropriateTech_I NL NH ω L H))]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    unfold appropriateTech_piH
    field_simp
  · refine Filter.Eventually.of_forall fun i hi => ?_
    rw [uIoc_of_le hI.2.le] at hi
    have hi0 : 0 < i := lt_trans hI.1 hi.1
    simp only [appropriateTech_price_pow P i, appropriateTech_labH, not_le.2 hi.1, ite_false]
    field_simp

/-- **Proposition 18.7 (Exercise 18.23)**, MS p. 726: with the lab-equipment innovation
possibilities frontier (18.24) (`η_L = η_H`), both kinds of R&D are active in steady state only if
the two machine types are equally profitable in the North, `π_L = π_H` (the hint of
Exercise 18.23), which holds iff `N_H/N_L = ωHⁿ/Lⁿ` (18.25); then `P_H/P_L = (ωHⁿ/Lⁿ)^{−β}`,
`(1 − Iⁿ)/Iⁿ = ωHⁿ/Lⁿ` and `w_H/w_L = ω`. (Global saddle-path stability is not formalised.) -/
theorem proposition_18_7 (P : appropriateTech_Pos β NL NH ω L H) :
    (appropriateTech_piL β NL NH ω L H = appropriateTech_piH β NL NH ω L H ↔
      NH / NL = ω * H / L) ∧
    (NH / NL = ω * H / L →
      appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
          (ω * H / L) ^ (-β) ∧
        (1 - appropriateTech_I NL NH ω L H) / appropriateTech_I NL NH ω L H = ω * H / L ∧
        appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H = ω) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hsa := appropriateTech_aL_sq P
  have hsb := appropriateTech_bH_sq P
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hL := P.hL
  have hH := P.hH
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  -- `b/a = ωH/L` iff the ratio holds
  have hkey : appropriateTech_bH NH ω H / appropriateTech_aL NL L = ω * H / L ↔
      NH / NL = ω * H / L := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, hsa, hsb]
    constructor
    · intro h; field_simp at h ⊢; nlinarith [mul_pos hω hH]
    · intro h; field_simp at h ⊢; linarith
  refine ⟨?_, fun hr => ?_⟩
  · rw [← hkey]
    unfold appropriateTech_piL appropriateTech_piH
    rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
    have : 0 < Real.exp (-1) := Real.exp_pos _
    constructor
    · intro h; field_simp at h ⊢; nlinarith [mul_pos ha hb]
    · intro h; field_simp at h ⊢; nlinarith [mul_pos ha hb]
  · have hba := hkey.2 hr
    refine ⟨?_, ?_, ?_⟩
    · have hab' : appropriateTech_aL NL L / appropriateTech_bH NH ω H = L / (ω * H) := by
        rw [← inv_div, hba, inv_div]
      rw [appropriateTech_price_ratio P, rpow_neg (by positivity), ← inv_rpow (by positivity),
        inv_div, hab']
    · rw [appropriateTech_one_sub_I P, ← hba]; unfold appropriateTech_I; field_simp
    · have hlhs : appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H =
          appropriateTech_aL NL L / appropriateTech_bH NH ω H * (NH * ω / NL) := by
        rw [← appropriateTech_pow_ratio P]
        unfold appropriateTech_wH appropriateTech_wL
        have : 0 < appropriateTech_PL β NL NH ω L H ^ (1 / β) := by
          rw [appropriateTech_PL_pow P]; positivity
        field_simp
      rw [hlhs]
      have : appropriateTech_aL NL L / appropriateTech_bH NH ω H = L / (ω * H) := by
        rw [← inv_div, hba, inv_div]
      rw [this]
      have : NH = NL * (ω * H / L) := by rw [← hr]; field_simp
      rw [this]; field_simp

end AppropriateProp187

section AppropriateProp188

/-- Two-term Cauchy–Schwarz with an exact remainder:
`(√(pr) + √(qt))² + (√(pt) − √(qr))² = (p + q)(r + t)` for `p, q, r, t ≥ 0`. -/
theorem appropriateTech_cs {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (Real.sqrt (p * r) + Real.sqrt (q * t)) ^ 2 + (Real.sqrt (p * t) - Real.sqrt (q * r)) ^ 2 =
      (p + q) * (r + t) := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq, Real.sqrt_mul hp, Real.sqrt_mul hq]
  have h1 := Real.sq_sqrt hp
  have h2 := Real.sq_sqrt hq
  have h3 := Real.sq_sqrt hr
  have h4 := Real.sq_sqrt ht
  nlinarith [h1, h2, h3, h4]

/-- Net output (MS p. 726): `NY = Y − X`, with spending on machines `X = ψ ∫ quantities`
`= (1−β)·(1−β)Y` (machines produced at marginal cost `ψ = 1 − β`; their quantity is `(1−β)Y`). -/
noncomputable def appropriateTech_netOutput (β NL NH ω L H : ℝ) : ℝ :=
  appropriateTech_output β NL NH ω L H - (1 - β) ^ 2 * appropriateTech_output β NL NH ω L H

/-- The machine quantity in equilibrium is `(1−β)Y`: `∫₀¹ p(i)^{1/β}[N_L(1−i)l + N_H iωh] di`. -/
theorem appropriateTech_machine_quantity {β NL NH ω L H : ℝ}
    (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..1, appropriateTech_price β NL NH ω L H i ^ (1 / β) *
        (NL * (1 - i) * appropriateTech_labL NL NH ω L H i +
          NH * i * ω * appropriateTech_labH NL NH ω L H i) =
      (1 - β) * appropriateTech_output β NL NH ω L H := by
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  rw [intervalIntegral.integral_congr
    (g := fun _ => (1 - β) * appropriateTech_output β NL NH ω L H)]
  · simp
  · intro i _
    have he := appropriateTech_expenditure P i
    have hp := appropriateTech_price_pos P i
    have e : appropriateTech_price β NL NH ω L H i * appropriateTech_price β NL NH ω L H i ^
        ((1 - β) / β) = appropriateTech_price β NL NH ω L H i ^ (1 / β) := by
      have he' : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
      have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he']; positivity
      rw [← rpow_one_add' hp.le hne, he']
    rw [← he]
    unfold appropriateTech_sectorY
    simp only
    rw [← e]
    field_simp

/-- **Proposition 18.8 (1) (Exercise 18.24)**, MS p. 727: for a given total `N_L + N_H`, the
steady-state relative technology `N_H/N_L = ωHⁿ/Lⁿ` gives the unique maximum of Northern net
output (Cauchy–Schwarz). -/
theorem proposition_18_8_1 {β NL NH NL' NH' ω L H : ℝ} (P : appropriateTech_Pos β NL NH ω L H)
    (P' : appropriateTech_Pos β NL' NH' ω L H) (hsum : NL + NH = NL' + NH')
    (hstar : NH' / NL' = ω * H / L) :
    appropriateTech_netOutput β NL NH ω L H ≤ appropriateTech_netOutput β NL' NH' ω L H ∧
      (appropriateTech_netOutput β NL NH ω L H = appropriateTech_netOutput β NL' NH' ω L H ↔
        NH / NL = ω * H / L) := by
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hc : 0 < 1 - (1 - β) ^ 2 := by nlinarith [P.hβ1]
  have hnet : ∀ NL NH, appropriateTech_netOutput β NL NH ω L H =
      (1 - (1 - β) ^ 2) * (Real.exp (-1) / (1 - β)) *
        (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2 := by
    intro NL NH; unfold appropriateTech_netOutput appropriateTech_output; ring
  have hK : 0 < (1 - (1 - β) ^ 2) * (Real.exp (-1) / (1 - β)) := by positivity
  have hcs := appropriateTech_cs P.hNL.le P.hNH.le P.hL.le (mul_pos P.hω P.hH).le
  have hcs' := appropriateTech_cs P'.hNL.le P'.hNH.le P'.hL.le (mul_pos P.hω P.hH).le
  have heq' : Real.sqrt (NL' * (ω * H)) = Real.sqrt (NH' * L) := by
    congr 1; have := P'.hNL; have := P.hL; field_simp at hstar; linarith
  rw [heq', sub_self, zero_pow two_ne_zero, add_zero] at hcs'
  have hle : (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2 ≤
      (appropriateTech_aL NL' L + appropriateTech_bH NH' ω H) ^ 2 := by
    unfold appropriateTech_aL appropriateTech_bH
    rw [hcs', ← hsum]; nlinarith [sq_nonneg (Real.sqrt (NL * (ω * H)) - Real.sqrt (NH * L))]
  refine ⟨by rw [hnet, hnet]; exact mul_le_mul_of_nonneg_left hle hK.le, ?_⟩
  rw [hnet, hnet, mul_right_inj' hK.ne']
  unfold appropriateTech_aL appropriateTech_bH
  rw [hcs', ← hsum]
  constructor
  · intro h
    have h0 : (Real.sqrt (NL * (ω * H)) - Real.sqrt (NH * L)) ^ 2 = 0 := by linarith
    have h1 : Real.sqrt (NL * (ω * H)) = Real.sqrt (NH * L) :=
      sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    have h2 := congrArg (fun x => x ^ 2) h1
    rw [Real.sq_sqrt (by have := P.hNL; have := P.hω; have := P.hH; positivity),
      Real.sq_sqrt (by have := P.hNH; have := P.hL; positivity)] at h2
    have := P.hNL; have := P.hL
    field_simp; linarith
  · intro h
    have h2 : NL * (ω * H) = NH * L := by have := P.hNL; have := P.hL; field_simp at h; linarith
    rw [← hcs, h2, sub_self, zero_pow two_ne_zero, add_zero]

/-- **Proposition 18.8 (2) (Exercise 18.24)**, MS p. 727: at the steady-state technology ratio
`N_H/N_L = ωHⁿ/Lⁿ`, if the North is more skill-abundant (`Hⁿ/Lⁿ > Hˢ/Lˢ`) and `ω > 1`, then output
per effective worker and output per worker are higher in the North. -/
theorem proposition_18_8_2 {β NL NH ω Ln Hn Ls Hs : ℝ} (Pn : appropriateTech_Pos β NL NH ω Ln Hn)
    (Ps : appropriateTech_Pos β NL NH ω Ls Hs) (hω1 : 1 < ω) (hstar : NH / NL = ω * Hn / Ln)
    (hskill : Hs / Ls < Hn / Ln) :
    appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) <
        appropriateTech_output β NL NH ω Ln Hn / (Ln + ω * Hn) ∧
      appropriateTech_output β NL NH ω Ls Hs / (Ls + Hs) <
        appropriateTech_output β NL NH ω Ln Hn / (Ln + Hn) := by
  have hβ := Pn.hβ0
  have h1β : 0 < 1 - β := by linarith [Pn.hβ1]
  have hNL := Pn.hNL
  have hNH := Pn.hNH
  have hω := Pn.hω
  have hLn := Pn.hL
  have hHn := Pn.hH
  have hLs := Ps.hL
  have hHs := Ps.hH
  set K := Real.exp (-1) / (1 - β) with hK
  have hKpos : 0 < K := by positivity
  have hcsn := appropriateTech_cs hNL.le hNH.le hLn.le (mul_pos hω hHn).le
  have hcss := appropriateTech_cs hNL.le hNH.le hLs.le (mul_pos hω hHs).le
  have hstar' : NL * (ω * Hn) = NH * Ln := by field_simp at hstar; linarith
  rw [hstar', sub_self, zero_pow two_ne_zero, add_zero] at hcsn
  -- the South is strictly below the bound
  have hne : NL * (ω * Hs) ≠ NH * Ls := by
    intro h
    have : Hs / Ls = Hn / Ln := by
      field_simp
      have e1 : NH = NL * (ω * Hn) / Ln := by field_simp; linarith
      rw [e1] at h
      field_simp at h
      nlinarith [mul_pos hNL hω]
    linarith
  have hgap : 0 < (Real.sqrt (NL * (ω * Hs)) - Real.sqrt (NH * Ls)) ^ 2 := by
    have hx : Real.sqrt (NL * (ω * Hs)) - Real.sqrt (NH * Ls) ≠ 0 := by
      intro h0
      apply hne
      have h1 : Real.sqrt (NL * (ω * Hs)) = Real.sqrt (NH * Ls) := by linarith
      have h2 := congrArg (fun x => x ^ 2) h1
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
  have hYn : appropriateTech_output β NL NH ω Ln Hn = K * ((NL + NH) * (Ln + ω * Hn)) := by
    unfold appropriateTech_output appropriateTech_aL appropriateTech_bH; rw [← hcsn]
  have hYs : appropriateTech_output β NL NH ω Ls Hs < K * ((NL + NH) * (Ls + ω * Hs)) := by
    unfold appropriateTech_output appropriateTech_aL appropriateTech_bH
    rw [← hcss]; nlinarith
  have heffn : appropriateTech_output β NL NH ω Ln Hn / (Ln + ω * Hn) = K * (NL + NH) := by
    rw [hYn]; field_simp
  have heffs : appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) < K * (NL + NH) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨by rw [heffn]; exact heffs, ?_⟩
  -- output per worker: the factor `(L + ωH)/(L + H)` is larger in the North
  have hfac : (Ls + ω * Hs) / (Ls + Hs) < (Ln + ω * Hn) / (Ln + Hn) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : Hs * Ln < Hn * Ls := by rw [div_lt_div_iff₀ hLs hLn] at hskill; linarith
    nlinarith
  have hYs0 : 0 < appropriateTech_output β NL NH ω Ls Hs := by
    unfold appropriateTech_output
    have := appropriateTech_aL_pos Ps
    have := appropriateTech_bH_pos Ps
    positivity
  have e1 : appropriateTech_output β NL NH ω Ls Hs / (Ls + Hs) =
      appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) * ((Ls + ω * Hs) / (Ls + Hs)) := by
    field_simp
  have e2 : appropriateTech_output β NL NH ω Ln Hn / (Ln + Hn) =
      appropriateTech_output β NL NH ω Ln Hn / (Ln + ω * Hn) * ((Ln + ω * Hn) / (Ln + Hn)) := by
    field_simp
  rw [e1, e2, heffn]
  have hpos : 0 < appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) := by positivity
  have hfpos : 0 < (Ls + ω * Hs) / (Ls + Hs) := by positivity
  calc appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) * ((Ls + ω * Hs) / (Ls + Hs))
      < K * (NL + NH) * ((Ls + ω * Hs) / (Ls + Hs)) := mul_lt_mul_of_pos_right heffs hfpos
    _ < K * (NL + NH) * ((Ln + ω * Hn) / (Ln + Hn)) :=
        mul_lt_mul_of_pos_left hfac (by positivity)

end AppropriateProp188

section AppropriatePrinted

/-- **Correction: (18.22) is false as printed** (MS p. 725): the constant is `e^{−1}/(1−β)`, not
`exp(−β)`. With `β = 1/2`, `N_L = N_H = L = H = 1`, `ω = 4`, aggregate output is `18e^{−1}`, while
the printed formula gives `9e^{−1/2}` (they agree only if `e = 4`). -/
theorem equation_18_22_printed_false :
    ¬ ∀ β NL NH ω L H : ℝ, appropriateTech_Pos β NL NH ω L H →
      Real.exp (∫ i in (0 : ℝ)..1, Real.log (appropriateTech_sectorY β NL NH ω L H i)) =
        Real.exp (-β) * (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2 := by
  intro h
  have P : appropriateTech_Pos (1 / 2) 1 1 4 1 1 :=
    ⟨by norm_num, by norm_num, one_pos, one_pos, by norm_num, one_pos, one_pos⟩
  have h1 := h _ _ _ _ _ _ P
  rw [equation_18_22 P] at h1
  unfold appropriateTech_output appropriateTech_aL appropriateTech_bH at h1
  rw [show (1 : ℝ) * 1 = 1 by norm_num, Real.sqrt_one,
    show (1 : ℝ) * (4 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have hx : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hx] at h1
  set x := Real.exp (-(1 / 2)) with hxdef
  have hxpos : 0 < x := Real.exp_pos _
  have hx2 : x = 1 / 2 := by
    norm_num at h1
    have : x * (2 * x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have he : Real.exp (1 / 2) * x = 1 := by rw [hxdef, ← Real.exp_add]; norm_num
  rw [hx2] at he
  have he2 : Real.exp (1 / 2) = 2 := by linarith
  have he1 : Real.exp 1 = 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add, he2]; norm_num
  have := Real.exp_one_lt_d9
  rw [he1] at this
  norm_num at this

end AppropriatePrinted

section AppropriateExercises

/-- The world free-entry gap of Exercise 18.25 for one country, in `s = (N_H/N_L)^{1/2}`,
`x = L^{1/2}`, `z = (ωH)^{1/2}`: `f(s) = (sx − z)(sz + x)`. -/
def appropriateTech_worldGap (x z s : ℝ) : ℝ := (s * x - z) * (s * z + x)

/-- **Exercise 18.25 (1), profits** (MS p. 748): in a country, the profit difference between an
unskilled- and a skill-complementary machine sold there is `βe^{−1}f(s)/s`, so with a world market
for technologies the steady state requires `∑_j f_j(s) = 0`. -/
theorem exercise_18_25_gap {β NL NH ω L H : ℝ} (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_piL β NL NH ω L H - appropriateTech_piH β NL NH ω L H =
      β * Real.exp (-1) * appropriateTech_worldGap (Real.sqrt L) (Real.sqrt (ω * H))
        (Real.sqrt (NH / NL)) / Real.sqrt (NH / NL) := by
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hL := P.hL
  have hH := P.hH
  unfold appropriateTech_piL appropriateTech_piH
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  unfold appropriateTech_aL appropriateTech_bH appropriateTech_worldGap
  rw [Real.sqrt_mul hNL.le, Real.sqrt_mul hNH.le, Real.sqrt_div hNH.le]
  have hu : 0 < Real.sqrt NL := Real.sqrt_pos.2 hNL
  have hv : 0 < Real.sqrt NH := Real.sqrt_pos.2 hNH
  have hx : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hz : 0 < Real.sqrt (ω * H) := Real.sqrt_pos.2 (mul_pos hω hH)
  have hx2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hz2 : Real.sqrt (ω * H) ^ 2 = ω * H := Real.sq_sqrt (mul_pos hω hH).le
  generalize Real.sqrt NL = u at *
  generalize Real.sqrt NH = v at *
  generalize Real.sqrt L = x at *
  generalize Real.sqrt (ω * H) = z at *
  rw [← hx2, ← hz2]
  have : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp
  ring

/-- **Exercise 18.25 (1)** (MS p. 748): with a world market for technologies (North and South), the
steady state `fₙ(s) + f_s(s) = 0` has a unique solution `s > 0`, and it lies strictly between the
two countries' own ratios `z_s/x_s < s < zₙ/xₙ`, i.e. `ωHˢ/Lˢ < N_H/N_L < ωHⁿ/Lⁿ`. -/
theorem exercise_18_25_1 {xn zn xs zs : ℝ} (hxn : 0 < xn) (hzn : 0 < zn) (hxs : 0 < xs)
    (hzs : 0 < zs) (hskill : zs / xs < zn / xn) :
    ∃ s, 0 < s ∧ appropriateTech_worldGap xn zn s + appropriateTech_worldGap xs zs s = 0 ∧
      zs / xs < s ∧ s < zn / xn ∧
      ∀ s', 0 < s' → appropriateTech_worldGap xn zn s' + appropriateTech_worldGap xs zs s' = 0 →
        s' = s := by
  set q : ℝ → ℝ := fun s => appropriateTech_worldGap xn zn s + appropriateTech_worldGap xs zs s
    with hq
  have hcont : Continuous q := by simp only [hq, appropriateTech_worldGap]; fun_prop
  have hlo : q (zs / xs) < 0 := by
    simp only [hq, appropriateTech_worldGap]
    have h1 : zs / xs * xs - zs = 0 := by field_simp; ring
    have h2 : zs / xs * xn - zn < 0 := by
      have := (div_lt_div_iff₀ hxs hxn).1 hskill
      rw [div_mul_eq_mul_div, div_sub' hxs.ne', div_neg_iff]; right; constructor <;> nlinarith
    rw [h1, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos h2 (by positivity)
  have hhi : 0 < q (zn / xn) := by
    simp only [hq, appropriateTech_worldGap]
    have h1 : zn / xn * xn - zn = 0 := by field_simp; ring
    have h2 : 0 < zn / xn * xs - zs := by
      have := (div_lt_div_iff₀ hxs hxn).1 hskill
      rw [div_mul_eq_mul_div, div_sub' hxn.ne', lt_div_iff₀ hxn]; nlinarith
    rw [h1, zero_mul, zero_add]
    exact mul_pos h2 (by positivity)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo hskill.le hcont.continuousOn ⟨hlo, hhi⟩
  have hspos : 0 < s := lt_trans (by positivity) hs.1
  refine ⟨s, hspos, hs0, hs.1, hs.2, fun s' hs' h' => ?_⟩
  simp only [hq, appropriateTech_worldGap] at hs0
  simp only [appropriateTech_worldGap] at h'
  by_contra hne
  have hA : 0 < xn * zn + xs * zs := by positivity
  have key : (s' - s) * ((xn * zn + xs * zs) * (s' + s) + (xn ^ 2 - zn ^ 2 + xs ^ 2 - zs ^ 2)) =
      0 := by linear_combination h' - hs0
  rcases mul_eq_zero.1 key with h0 | h0
  · exact hne (by linarith)
  · have : (xn * zn + xs * zs) * (s' * s + 1) = 0 := by linear_combination s * h0 - hs0
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [mul_pos hs' hspos]

/-- Output in terms of `s = (N_H/N_L)^{1/2}` and total technology `N_L + N_H`:
`Y = e^{−1}/(1−β)·(N_L + N_H)(L^{1/2} + s(ωH)^{1/2})²/(1 + s²)`. -/
theorem appropriateTech_output_ratio {β NL NH ω L H : ℝ} (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_output β NL NH ω L H = Real.exp (-1) / (1 - β) * (NL + NH) *
      ((Real.sqrt L + Real.sqrt (NH / NL) * Real.sqrt (ω * H)) ^ 2 /
        (1 + Real.sqrt (NH / NL) ^ 2)) := by
  have hNL := P.hNL
  have hNH := P.hNH
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  unfold appropriateTech_output appropriateTech_aL appropriateTech_bH
  rw [Real.sqrt_mul hNL.le, Real.sqrt_mul hNH.le, Real.sqrt_div hNH.le]
  have hu : 0 < Real.sqrt NL := Real.sqrt_pos.2 hNL
  have hu2 : Real.sqrt NL ^ 2 = NL := Real.sq_sqrt hNL.le
  have hv2 : Real.sqrt NH ^ 2 = NH := Real.sq_sqrt hNH.le
  generalize Real.sqrt NL = u at *
  generalize Real.sqrt NH = v at *
  rw [← hu2, ← hv2]
  field_simp

/-- `(x + sz)²/(1 + s²) = x² + z² − (sx − z)²/(1 + s²)`. -/
theorem appropriateTech_phi_identity (x z s : ℝ) :
    (x + s * z) ^ 2 / (1 + s ^ 2) = x ^ 2 + z ^ 2 - (s * x - z) ^ 2 / (1 + s ^ 2) := by
  have : 0 < 1 + s ^ 2 := by positivity
  field_simp; ring

/-- The loss `(sx − z)²/(1 + s²)` is strictly increasing in `s` above `z/x`:
`(s₂x−z)²(1+s₁²) − (s₁x−z)²(1+s₂²) = (s₂−s₁)[(s₁x−z)(x+s₂z) + (s₂x−z)(x+s₁z)]`. -/
theorem appropriateTech_loss_strictMono {x z s1 s2 : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h1 : z / x ≤ s1) (h12 : s1 < s2) :
    (s1 * x - z) ^ 2 / (1 + s1 ^ 2) < (s2 * x - z) ^ 2 / (1 + s2 ^ 2) := by
  have hs1 : 0 ≤ s1 * x - z := by rw [div_le_iff₀ hx] at h1; linarith
  have hs2 : 0 < s2 * x - z := by nlinarith
  have hs1p : 0 < s1 := lt_of_lt_of_le (by positivity) h1
  have hs2p : 0 < s2 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : (s2 * x - z) ^ 2 * (1 + s1 ^ 2) - (s1 * x - z) ^ 2 * (1 + s2 ^ 2) =
      (s2 - s1) * ((s1 * x - z) * (x + s2 * z) + (s2 * x - z) * (x + s1 * z)) := by ring
  have hpos : 0 < (s2 - s1) * ((s1 * x - z) * (x + s2 * z) + (s2 * x - z) * (x + s1 * z)) := by
    apply mul_pos (by linarith)
    have : 0 ≤ (s1 * x - z) * (x + s2 * z) := mul_nonneg hs1 (by positivity)
    have : 0 < (s2 * x - z) * (x + s1 * z) := mul_pos hs2 (by positivity)
    linarith
  linarith

/-- **Exercise 18.25 (2)** (MS p. 748): with intellectual property rights enforced in the South, the
equilibrium technology `s_w ∈ (z_s/x_s, zₙ/xₙ)` is less skill-biased than the North-designed
`zₙ/xₙ`. For a given total technology, output per unit `(x + sz)²/(1 + s²)` (the factor of
`appropriateTech_output_ratio`) is then strictly higher in the South and strictly lower in the North
than under the North-only market: the North–South income gap narrows. -/
theorem exercise_18_25_2 {xn zn xs zs sw : ℝ} (hxn : 0 < xn) (hxs : 0 < xs)
    (hzs : 0 < zs) (hlo : zs / xs < sw) (hhi : sw < zn / xn) :
    (xs + zn / xn * zs) ^ 2 / (1 + (zn / xn) ^ 2) < (xs + sw * zs) ^ 2 / (1 + sw ^ 2) ∧
      (xn + sw * zn) ^ 2 / (1 + sw ^ 2) < (xn + zn / xn * zn) ^ 2 / (1 + (zn / xn) ^ 2) := by
  rw [appropriateTech_phi_identity, appropriateTech_phi_identity xs zs sw,
    appropriateTech_phi_identity xn zn sw, appropriateTech_phi_identity xn zn (zn / xn)]
  constructor
  · have := appropriateTech_loss_strictMono hxs hzs hlo.le hhi
    linarith
  · have h0 : zn / xn * xn - zn = 0 := by field_simp; ring
    rw [h0]
    have hsw : 0 < sw := lt_trans (by positivity) hlo
    have hne : sw * xn - zn < 0 := by
      have := (lt_div_iff₀ hxn).1 hhi; linarith
    have : 0 < (sw * xn - zn) ^ 2 / (1 + sw ^ 2) := by
      apply div_pos (by nlinarith) (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    linarith

/-- **Exercise 18.26 (1)** (MS p. 748), from Ch 15's (15.27) (`equation_15_27`) with `η_L = η_H` and
the Northern factor supplies (new technologies are sold only in the North): the steady-state
relative technology is `N_H/N_L = γ^ε (Hⁿ/Lⁿ)^{σ−1}`. -/
theorem exercise_18_26_1 {γ ε σ NL NH Ln Hn : ℝ} (hγ : 0 < γ) (hσ0 : 0 < σ) (hNL : 0 < NL)
    (hNH : 0 < NH) (hLn : 0 < Ln) (hHn : 0 < Hn) :
    1 * (γ ^ (ε / σ) * (NH / NL) ^ (-σ⁻¹) * (Hn / Ln) ^ ((σ - 1) / σ)) = 1 ↔
      NH / NL = Acemoglu.DirectedTechnicalChange.bgpTechRatio 1 γ ε σ Ln Hn :=
  Acemoglu.DirectedTechnicalChange.equation_15_27 one_pos hγ hσ0 hNL hNH hLn hHn

/-- **Exercise 18.26 (2)** (MS p. 748): at `σ = 2` the CES steady state is linear in `Hⁿ/Lⁿ`,
`N_H/N_L = γ^ε Hⁿ/Lⁿ`, the form of (18.25) with `γ^ε` in the role of `ω`, and the exponents of the
relative-wage formula (15.19), `(σ−1)/σ` and `−1/σ`, are the `1/2` and `−1/2` of (18.23). -/
theorem exercise_18_26_2 {γ ε Ln Hn : ℝ} :
    Acemoglu.DirectedTechnicalChange.bgpTechRatio 1 γ ε 2 Ln Hn = γ ^ ε * (Hn / Ln) ∧
      ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ -(2 : ℝ)⁻¹ = -1 / 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold Acemoglu.DirectedTechnicalChange.bgpTechRatio
  norm_num

end AppropriateExercises

end Acemoglu.TechnologyDiffusion
