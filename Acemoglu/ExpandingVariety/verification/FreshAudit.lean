import AKMMGrowth.RomerPlanner
import AKMMGrowth.Jones
import AcemogluNeoclassicalGrowth.Household
import AKMMGrowth.QualityLadders
import TIOProductDifferentiation.DixitStiglitz
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The lab-equipment model: technology, machine demand and the value of a firm

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.1–13.1.2 (MS pp. 473–478) and
Exercises 13.1–13.2 (MS pp. 497–498). Output is
`Y = (1−β)⁻¹(∫_0^N x(ν)^{1−β}dν)L^β`, machines cost `ψ` to produce, and the per-variety problems
are solved pointwise (the allocation is symmetric across varieties, as in the text).

* (13.2) with a symmetric allocation (`equation_13_2`, `labEquip_output`) and its Dixit–Stiglitz
  form with `ε_β = 1/β` (`equation_13_2_dixit_stiglitz`).
* (13.5)–(13.6): the final-good producer's demand `x = p^{−1/β}L` is the global maximiser of
  per-variety profit (`equation_13_6`, from AKMM `eq_13_A_16`).
* Exercise 13.2 and (13.9)–(13.11): the monopolist facing (13.6) charges `ψ/(1−β)` (global
  maximum over all prices, from AKMM `eq_13_33`); with `ψ = 1−β`, `p = 1`, `x = L`, `π = βL`
  (`exercise_13_2`, `equation_13_9`, `equation_13_10_11`).
* (13.12)–(13.13), (13.15): `Y = NL/(1−β)`, `w = βN/(1−β)` (marginal product, from AKMM
  `eq_13_23`), `X = (1−β)NL`, and net output `Y − X = κN = wL + πN` with
  `κ = β(2−β)L/(1−β)` (`equation_13_12`, `equation_13_13`, `equation_13_15`,
  `labEquip_kappa`, `labEquip_net_output`).
* (13.7)–(13.8) with a **time-varying** continuous `r`: the present value (13.7)
  (`labEquip_pv`) is `e^{R(t)}(V(0) − ∫_0^t e^{−R}π)` (`labEquip_value_formula`), it solves
  the HJB equation (13.8) (`equation_13_8`), it is nonnegative when `π ≥ 0`
  (`labEquip_value_nonneg`); conversely (13.8) with the no-bubble condition gives (13.7)
  (`equation_13_7_of_hjb`).
* Exercise 13.1, corrected: the principle-of-optimality identity carries the factor
  `exp(−∫_t^{t+Δ}r)` (`exercise_13_1_step1`) and the limit in steps (3)–(4) uses
  `exp(−r(t)Δ)` (`exercise_13_1_step4`); the printed identity of step (1) and the printed limit
  of step (3) are false (`exercise_13_1_step1_printed_false`,
  `exercise_13_1_step3_printed_false`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section LabEquipmentStatic

/-- Acemoglu, (13.2), MS p. 474: output `Y = (1−β)⁻¹ N x^{1−β} L^β` when each of the `N`
varieties is used in quantity `x`. -/
noncomputable def labEquip_output (β N x L : ℝ) : ℝ := 1 / (1 - β) * (N * x ^ (1 - β)) * L ^ β

/-- Acemoglu, (13.2), MS p. 474: with the symmetric allocation `x(ν) = x`,
`(1−β)⁻¹(∫_0^N x^{1−β}dν)L^β` is `labEquip_output β N x L`. -/
theorem equation_13_2 (β N x L : ℝ) :
    1 / (1 - β) * (∫ _ν in (0 : ℝ)..N, x ^ (1 - β)) * L ^ β = labEquip_output β N x L := by
  simp [labEquip_output, intervalIntegral.integral_const]

/-- Acemoglu, MS pp. 474–475: the Dixit–Stiglitz form `Y = (1−β)⁻¹X̃^{1−β}L^β` with
`X̃ = (∫x^{(ε_β−1)/ε_β})^{ε_β/(ε_β−1)}` and `ε_β = 1/β`: `(ε_β − 1)/ε_β = 1 − β` and, for
`S = ∫x^{1−β} ≥ 0`, `(S^{ε_β/(ε_β−1)})^{1−β} = S`. -/
theorem equation_13_2_dixit_stiglitz {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hS : 0 ≤ S) :
    (1 / β - 1) / (1 / β) = 1 - β ∧ (S ^ ((1 / β) / (1 / β - 1))) ^ (1 - β) = S := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have e1 : (1 / β - 1) / (1 / β) = 1 - β := by field_simp
  refine ⟨e1, ?_⟩
  rw [← Real.rpow_mul hS]
  have : (1 / β) / (1 / β - 1) * (1 - β) = 1 := by
    have : (1 / β - 1) = (1 - β) / β := by field_simp
    rw [this]; field_simp
  rw [this, Real.rpow_one]

/-- `p^{−1/β}` is `(1/p)^{1/β}`. -/
theorem labEquip_rpow_neg_inv {β p : ℝ} (hp : 0 < p) : p ^ (-(1 / β)) = (1 / p) ^ (1 / β) := by
  rw [Real.rpow_neg hp.le, one_div p, Real.inv_rpow hp.le]

/-- Acemoglu, (13.5)–(13.6), MS pp. 475–476: **machine demand**. Given the rental price `p > 0`,
the final-good producer's profit from variety `ν`, `(1−β)⁻¹L^βx^{1−β} − px`, is maximised over
`x ≥ 0` at `x = p^{−1/β}L`, where the first-order condition `L^βx^{−β} = p` holds. From AKMM
`eq_13_A_16` (`A = 1`, `φ = β`, `ψ = p`). -/
theorem equation_13_6 {β L p x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hp : 0 < p)
    (hx : 0 ≤ x) :
    1 / (1 - β) * L ^ β * x ^ (1 - β) - p * x ≤
        1 / (1 - β) * L ^ β * (p ^ (-(1 / β)) * L) ^ (1 - β) - p * (p ^ (-(1 / β)) * L) ∧
      L ^ β * (p ^ (-(1 / β)) * L) ^ (-β) = p := by
  have h := AKMM.Growth.eq_13_A_16 (A := 1) one_pos hβ0 hβ1 hp hL hx
  rw [labEquip_rpow_neg_inv hp]
  simpa using h

/-- The demand curve (13.6) inverts: at `x = p^{−1/β}L`, `L^βx^{−β} = p` and revenue
`px = L^βx^{1−β}`. -/
theorem labEquip_demand_revenue {β L p : ℝ} (hβ0 : 0 < β) (hL : 0 < L) (hp : 0 < p) :
    L ^ β * (p ^ (-(1 / β)) * L) ^ (-β) = p ∧
      p * (p ^ (-(1 / β)) * L) = L ^ β * (p ^ (-(1 / β)) * L) ^ (1 - β) := by
  have hx : 0 < p ^ (-(1 / β)) * L := by positivity
  have h1 : L ^ β * (p ^ (-(1 / β)) * L) ^ (-β) = p := by
    rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hp.le,
      show -(1 / β) * -β = 1 by field_simp, Real.rpow_one, Real.rpow_neg hL.le]
    field_simp
  refine ⟨h1, ?_⟩
  rw [Real.rpow_sub hx, Real.rpow_one]
  nth_rewrite 1 [← h1]
  rw [Real.rpow_neg hx.le]
  field_simp

/-- Acemoglu, Exercise 13.2 and (13.9), MS pp. 477, 498: **the monopoly price**. Facing the
isoelastic demand (13.6) `x(p) = p^{−1/β}L`, the monopolist's profit `(p − ψ)x(p)` is maximised
over all prices `p > 0` at `p = ψ/(1−β)`. Proved from AKMM `eq_13_33` (the problem in
quantities). -/
theorem exercise_13_2 {β L ψ p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hψ : 0 < ψ)
    (hp : 0 < p) :
    (p - ψ) * (p ^ (-(1 / β)) * L) ≤
      (ψ / (1 - β) - ψ) * ((ψ / (1 - β)) ^ (-(1 / β)) * L) := by
  have h1β : 0 < 1 - β := by linarith
  have hps : 0 < ψ / (1 - β) := by positivity
  have hx : 0 ≤ p ^ (-(1 / β)) * L := by positivity
  have h := (AKMM.Growth.eq_13_33 (A := 1) one_pos hβ0 hβ1 hψ hL hx).1
  have hxs : AKMM.Growth.romerXMon 1 β ψ L = (ψ / (1 - β)) ^ (-(1 / β)) * L := by
    unfold AKMM.Growth.romerXMon AKMM.Growth.romerX
    rw [labEquip_rpow_neg_inv hps]
    congr 2
    field_simp
  rw [hxs] at h
  have r1 := (labEquip_demand_revenue hβ0 hL hp).2
  have r2 := (labEquip_demand_revenue hβ0 hL hps).2
  simp only [one_mul] at h
  nlinarith

/-- Acemoglu, (13.9), MS p. 477: with the normalisation `ψ = 1 − β` the monopoly price is
`p^x = 1`. -/
theorem equation_13_9 {β : ℝ} (hβ1 : β < 1) : (1 - β) / (1 - β) = 1 :=
  div_self (by linarith)

/-- Acemoglu, (13.10)–(13.11), MS p. 477: at `p^x = 1` (with `ψ = 1 − β`) the monopolist sells
`x = 1^{−1/β}L = L` machines and earns `π = (1 − (1−β))L = βL`. -/
theorem equation_13_10_11 {β L : ℝ} :
    (1 : ℝ) ^ (-(1 / β)) * L = L ∧ (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * L) = β * L := by
  simp

/-- Acemoglu, (13.12), MS p. 477: with `x = L` for every variety, `Y = NL/(1−β)`. -/
theorem equation_13_12 {β N L : ℝ} (hL : 0 < L) :
    labEquip_output β N L L = N * L / (1 - β) := by
  unfold labEquip_output
  rw [mul_assoc (1 / (1 - β)), mul_assoc N, ← Real.rpow_add hL, show 1 - β + β = 1 by ring,
    Real.rpow_one]
  ring

/-- Acemoglu, (13.13), MS p. 477: **the wage**. Holding the machines at `x = L`, the marginal
product of labour in (13.2) is `βN/(1−β)`. From AKMM `eq_13_23` (`A = 1`, `φ = β`). -/
theorem equation_13_13 {β N L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun l => labEquip_output β N L l) (β / (1 - β) * N) L := by
  have h := AKMM.Growth.eq_13_23 (A := 1) (φ := β) (S := N * L ^ (1 - β)) hL
  have e : (fun l => labEquip_output β N L l) = fun l => 1 / (1 - β) * l ^ β * (N * L ^ (1 - β))
    := by funext l; unfold labEquip_output; ring
  rw [e]
  convert h using 1
  rw [show β * (1 / (1 - β) * L ^ β * (N * L ^ (1 - β))) / L =
    β / (1 - β) * N * (L ^ β * L ^ (1 - β) / L) by ring, ← Real.rpow_add hL,
    show β + (1 - β) = 1 by ring, Real.rpow_one, div_self hL.ne', mul_one]

/-- Acemoglu, (13.15), MS p. 478: spending on machines is `X = ψNx = (1−β)NL` at `x = L`. -/
theorem equation_13_15 (β N L : ℝ) : (1 - β) * (N * L) = (1 - β) * N * L := by ring

/-- Net output per variety in the lab-equipment equilibrium: `κ = β(2−β)L/(1−β)`, so that
`Y − X = κN`. -/
noncomputable def labEquip_kappa (β L : ℝ) : ℝ := β * (2 - β) * L / (1 - β)

/-- Acemoglu, (13.3), (13.12)–(13.15), MS pp. 475–478: net output `Y − X = NL/(1−β) − (1−β)NL`
is `κN`, and it is the wage bill plus profits, `wL + πN` with `w = βN/(1−β)`, `π = βL`. -/
theorem labEquip_net_output {β N L : ℝ} (hβ1 : β < 1) :
    N * L / (1 - β) - (1 - β) * N * L = labEquip_kappa β L * N ∧
      labEquip_kappa β L * N = β / (1 - β) * N * L + β * L * N := by
  have h1β : (1 - β) ≠ 0 := by linarith
  unfold labEquip_kappa
  constructor <;> field_simp <;> ring

/-- Profits are strictly below net output per variety: `βL < κ`. -/
theorem labEquip_profit_lt_kappa {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    β * L < labEquip_kappa β L := by
  have h1β : 0 < 1 - β := by linarith
  unfold labEquip_kappa
  rw [lt_div_iff₀ h1β]
  nlinarith [mul_pos hβ0 hL]

end LabEquipmentStatic

section LabEquipmentValue

/-- Acemoglu, (13.7), MS p. 476: the truncated present value
`∫_t^T exp(−∫_t^s r) π(s) ds`; (13.7) is its limit as `T → ∞`. -/
noncomputable def labEquip_pv (r π : ℝ → ℝ) (t T : ℝ) : ℝ :=
  ∫ s in t..T, Real.exp (-∫ τ in t..s, r τ) * π s

/-- The cumulative integral `R(u) = ∫_0^u r`. -/
theorem labEquip_cum_hasDerivAt {r : ℝ → ℝ} (hr : Continuous r) (u : ℝ) :
    HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, r τ) (r u) u :=
  (hr.integral_hasStrictDerivAt 0 u).hasDerivAt

/-- `∫_t^s r = R(s) − R(t)`. -/
theorem labEquip_integral_split {r : ℝ → ℝ} (hr : Continuous r) (t s : ℝ) :
    ∫ τ in t..s, r τ = (∫ τ in (0 : ℝ)..s, r τ) - ∫ τ in (0 : ℝ)..t, r τ :=
  (intervalIntegral.integral_interval_sub_left (hr.intervalIntegrable _ _)
    (hr.intervalIntegrable _ _)).symm

/-- The discounted integrand `e^{−R(s)}π(s)` is continuous. -/
theorem labEquip_disc_continuous {r π : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π) :
    Continuous fun s => Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * π s := by
  have hR : Continuous fun x => ∫ τ in (0 : ℝ)..x, r τ :=
    continuous_iff_continuousAt.mpr fun u => (labEquip_cum_hasDerivAt hr u).continuousAt
  exact (hR.neg.rexp).mul hπ

/-- The present value in terms of `R = ∫_0 r` and `F = ∫_0 e^{−R}π`:
`∫_t^T e^{−∫_t^s r}π = e^{R(t)}(F(T) − F(t))`. -/
theorem labEquip_pv_eq {r π : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π) (t T : ℝ) :
    labEquip_pv r π t T = Real.exp (∫ τ in (0 : ℝ)..t, r τ) *
      ((∫ s in (0 : ℝ)..T, Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * π s) -
        ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * π s) := by
  unfold labEquip_pv
  have hc := labEquip_disc_continuous hr hπ
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [labEquip_integral_split hr t s, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- Acemoglu, (13.7), MS p. 476: if `V(t)` is the present value (13.7) for every `t ≥ 0`, then
`V(t) = e^{R(t)}(V(0) − ∫_0^t e^{−R}π)` for `t ≥ 0`. -/
theorem labEquip_value_formula {r π V : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π)
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r π t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    V t = Real.exp (∫ τ in (0 : ℝ)..t, r τ) *
      (V 0 - ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * π s) := by
  set F := fun u => ∫ s in (0 : ℝ)..u, Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * π s
  have hF : Tendsto F atTop (𝓝 (V 0)) := by
    refine (hV 0 le_rfl).congr fun T => ?_
    rw [labEquip_pv_eq hr hπ]
    simp only [intervalIntegral.integral_same, Real.exp_zero, sub_zero, one_mul, F]
  have h1 : Tendsto (labEquip_pv r π t) atTop
      (𝓝 (Real.exp (∫ τ in (0 : ℝ)..t, r τ) * (V 0 - F t))) := by
    refine ((hF.sub_const (F t)).const_mul (Real.exp (∫ τ in (0 : ℝ)..t, r τ))).congr
      fun T => ?_
    rw [labEquip_pv_eq hr hπ]
  exact tendsto_nhds_unique (hV t ht) h1

/-- Acemoglu, (13.8), MS p. 476, with a time-varying continuous interest rate: **the HJB
equation**. If `V(t)` is the present value (13.7) of the continuous profit flow `π` for every
`t ≥ 0`, then `V̇(t) = r(t)V(t) − π(t)` (from the right at `t = 0`, two-sided for `t > 0`). -/
theorem equation_13_8 {r π V : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π)
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r π t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt V (r t * V t - π t) (Ici t) t ∧
      (0 < t → HasDerivAt V (r t * V t - π t) t) := by
  set R := fun x => ∫ τ in (0 : ℝ)..x, r τ
  set F := fun u => ∫ s in (0 : ℝ)..u, Real.exp (-R s) * π s
  set W := fun u => Real.exp (R u) * (V 0 - F u)
  have hW : HasDerivAt W (r t * W t - π t) t := by
    have hRd := labEquip_cum_hasDerivAt hr t
    have hFd : HasDerivAt F (Real.exp (-R t) * π t) t :=
      ((labEquip_disc_continuous hr hπ).integral_hasStrictDerivAt 0 t).hasDerivAt
    have h := hRd.exp.mul (hFd.const_sub (V 0))
    convert h using 1
    simp only [W]
    rw [show Real.exp (R t) * -(Real.exp (-R t) * π t) =
      -(Real.exp (R t) * Real.exp (-R t)) * π t by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    ring
  have hVW : ∀ u, 0 ≤ u → V u = W u := fun u hu => labEquip_value_formula hr hπ hV hu
  refine ⟨?_, fun htp => ?_⟩
  · rw [hVW t ht]
    exact hW.hasDerivWithinAt.congr_of_mem (fun u hu => hVW u (ht.trans hu))
      (Set.mem_Ici.mpr le_rfl)
  · have hev : V =ᶠ[𝓝 t] W := by
      filter_upwards [lt_mem_nhds htp] with u hu using hVW u hu.le
    rw [hVW t ht]
    exact hW.congr_of_eventuallyEq hev

/-- Acemoglu, (13.7), MS p. 476: with `π ≥ 0` the value (13.7) is nonnegative. -/
theorem labEquip_value_nonneg {r π V : ℝ → ℝ} (hπ0 : ∀ s, 0 ≤ π s)
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r π t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ V t := by
  refine ge_of_tendsto (hV t ht) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact intervalIntegral.integral_nonneg hT fun s _ => mul_nonneg (Real.exp_pos _).le (hπ0 s)

/-- Acemoglu, MS p. 476: **the converse of (13.8)**. If `V` solves the HJB equation
`V̇ = rV − π` on `[0, ∞)` and satisfies the no-bubble condition
`exp(−∫_t^T r)V(T) → 0` for each `t ≥ 0`, then `V(t)` is the present value (13.7). -/
theorem equation_13_7_of_hjb {r π V : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (r t * V t - π t) t)
    (hnb : ∀ t, 0 ≤ t → Tendsto (fun T => Real.exp (-∫ τ in t..T, r τ) * V T) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (labEquip_pv r π t) atTop (𝓝 (V t)) := by
  have key : ∀ T, t ≤ T →
      labEquip_pv r π t T = V t - Real.exp (-∫ τ in t..T, r τ) * V T := by
    intro T hT
    have hG : ∀ s ∈ uIcc t T, HasDerivAt (fun x => -(Real.exp (-∫ τ in t..x, r τ) * V x))
        (Real.exp (-∫ τ in t..s, r τ) * π s) s := by
      intro s hs
      rw [uIcc_of_le hT] at hs
      have hI : HasDerivAt (fun x => ∫ τ in t..x, r τ) (r s) s :=
        (hr.integral_hasStrictDerivAt t s).hasDerivAt
      have h := (hI.neg.exp.mul (hV s (ht.trans hs.1))).neg
      convert h using 1
      simp only [Pi.neg_apply]
      ring
    have hcont : Continuous fun s => Real.exp (-∫ τ in t..s, r τ) * π s := by
      have : Continuous fun x => ∫ τ in t..x, r τ :=
        continuous_iff_continuousAt.mpr fun u =>
          (hr.integral_hasStrictDerivAt t u).hasDerivAt.continuousAt
      exact this.neg.rexp.mul hπ
    unfold labEquip_pv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable _ _)]
    simp
    ring
  have h := (hnb t ht).const_sub (V t)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT using (key T hT).symm

/-- Acemoglu, Exercise 13.1 (1), MS p. 498, **corrected**: the principle of optimality. For
`t ≥ 0`, `Δ ≥ 0`, `V(t) = ∫_t^{t+Δ} e^{−∫_t^s r}π ds + e^{−∫_t^{t+Δ} r} V(t+Δ)`: the
continuation value carries the discount factor over `[t, t+Δ]`. -/
theorem exercise_13_1_step1 {r π V : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π)
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r π t) atTop (𝓝 (V t))) {t Δ : ℝ} (ht : 0 ≤ t)
    (hΔ : 0 ≤ Δ) :
    V t = labEquip_pv r π t (t + Δ) + Real.exp (-∫ τ in t..t + Δ, r τ) * V (t + Δ) := by
  rw [labEquip_value_formula hr hπ hV ht, labEquip_value_formula (t := t + Δ) hr hπ hV
    (by linarith),
    labEquip_pv_eq hr hπ, labEquip_integral_split hr t (t + Δ)]
  set A := ∫ τ in (0 : ℝ)..t, r τ
  set B := ∫ τ in (0 : ℝ)..t + Δ, r τ
  have e : Real.exp (-(B - A)) * Real.exp B = Real.exp A := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (-(V 0 - ∫ s in (0 : ℝ)..t + Δ,
    Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * π s)) * e

/-- Acemoglu, Exercise 13.1 (3)–(4), MS p. 498, **corrected**: for `t > 0`,
`π(t) + d/dΔ[e^{−r(t)Δ}V(t+Δ)]_{Δ=0} = 0`, which is (13.8). -/
theorem exercise_13_1_step4 {r π V : ℝ → ℝ} (hr : Continuous r) (hπ : Continuous π)
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r π t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun Δ => Real.exp (-r t * Δ) * V (t + Δ)) (-π t) 0 := by
  have hd := (equation_13_8 hr hπ hV ht.le).2 ht
  have h1 : HasDerivAt (fun Δ => V (t + Δ)) (r t * V t - π t) 0 := by
    have hd' : HasDerivAt V (r t * V t - π t) (t + 0) := by simpa using hd
    have := hd'.comp_const_add t 0
    simpa using this
  have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul (-r t)).exp.mul h1
  convert h2 using 1
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, add_zero]
  ring

/-- The constant instance `r ≡ 1`, `π ≡ 1`, `V ≡ 1` satisfies (13.7) at every `t ≥ 0`. -/
theorem labEquip_const_instance :
    ∀ t, 0 ≤ t → Tendsto (labEquip_pv (fun _ => 1) (fun _ => 1) t) atTop (𝓝 ((fun _ => 1) t)) := by
  intro t ht
  refine equation_13_7_of_hjb (V := fun _ => (1 : ℝ)) continuous_const continuous_const
    (fun s _ => by simpa using hasDerivAt_const s (1 : ℝ)) (fun t _ => ?_) ht
  have h : Tendsto (fun T => Real.exp (-(T - t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)
  refine h.congr fun T => ?_
  simp

/-- Acemoglu, Exercise 13.1 (1), MS p. 498, **as printed, false**: the printed identity
`V(t) = ∫_t^{t+Δ}e^{−∫_t^s r}π + ∫_{t+Δ}^∞ e^{−∫_{t+Δ}^s r}π` (the second term is (13.7) at
`t + Δ`, i.e. `V(t+Δ)`) fails for `r ≡ π ≡ V ≡ 1`, `t = 0`, `Δ = 1`. -/
theorem exercise_13_1_step1_printed_false :
    ¬ ∀ r π V : ℝ → ℝ, Continuous r → Continuous π →
      (∀ t, 0 ≤ t → Tendsto (labEquip_pv r π t) atTop (𝓝 (V t))) →
        ∀ t Δ, 0 ≤ t → 0 ≤ Δ → V t = labEquip_pv r π t (t + Δ) + V (t + Δ) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) continuous_const continuous_const
    labEquip_const_instance 0 1 le_rfl zero_le_one
  have hpos : 0 < labEquip_pv (fun _ => (1 : ℝ)) (fun _ => 1) 0 (0 + 1) := by
    unfold labEquip_pv
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s _ => by positivity)
      (by norm_num)
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only at h1
  linarith

/-- Acemoglu, Exercise 13.1 (3), MS p. 498, **as printed, false**: the printed limit
`π(t) + lim_{Δ→0}(e^{r(t)Δ}V(t+Δ) − V(t))/Δ = 0` fails for `r ≡ π ≡ V ≡ 1` (which satisfy
(13.7)): the derivative of `e^{Δ}` at `0` is `1`, not `−π = −1`. -/
theorem exercise_13_1_step3_printed_false :
    ¬ HasDerivAt (fun Δ => Real.exp ((1 : ℝ) * Δ) * (fun _ => (1 : ℝ)) (0 + Δ)) (-1) 0 := by
  intro h
  have h2 : HasDerivAt (fun Δ => Real.exp ((1 : ℝ) * Δ) * (fun _ => (1 : ℝ)) (0 + Δ)) 1 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul (1 : ℝ)).exp
    simpa using this
  have := h.unique h2
  norm_num at this

end LabEquipmentValue

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The lab-equipment model: equilibrium, balanced growth and transitional dynamics

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.2–13.1.4 (MS pp. 476–480),
Propositions 13.1–13.2 and Exercises 13.3–13.5, 13.7 (MS pp. 498–499).

The equilibrium is stated for a general version of the model (`LabEquipEquilibrium`), with
R&D productivity `η`, entry cost `c_R` per unit of R&D, per-firm profit flow `π̄` and net output
per variety `κ` (the resource constraint is `C + Z = κN`); the book's model is `c_R = 1`,
`π̄ = βL`, `κ = β(2−β)L/(1−β)` (`labEquipmentEquilibrium`). The general form is reused for the
policy exercises. The interest rate is an arbitrary continuous path; the firm value is the
present value (13.7); free entry is in complementary-slackness form (13.14); the TVC is (13.17).

* Ex 13.4 / §13.1.4: under `ρc_R < ηπ̄`, free entry binds at every date in **every** equilibrium
  (`exercise_13_4`): where `ηV < c_R` there is no entry, so `C = κN` is locally constant and
  `r = ρ` (`labEquip_rate_no_entry`), and then `V̇ = ρV − π̄` is bounded below zero, driving
  `V` negative, against (13.7). Hence `r ≡ ηπ̄/c_R` (`labEquip_rate_of_entry`).
* With `r` constant, the Euler equation and the resource constraint leave one free constant;
  the TVC kills it (`labEquip_path_of_entry`, via AKMM `ak_footnote_24_general`).
* The balanced path is an equilibrium (`labEquip_bgp_equilibrium`), so the equilibrium exists
  and is unique (`labEquip_equilibrium_unique`).
* Book model: (13.18)–(13.20) (`equation_13_18`, `equation_13_18_rstar`, `equation_13_19`,
  `equation_13_20`), Ex 13.7 TVC iff (13.21)'s second half (`exercise_13_7`, from AKMM
  `romer_tvc_iff`), Proposition 13.1 (`proposition_13_1`), Proposition 13.2
  (`proposition_13_2`).
* Ex 13.4, converse direction: with `ηπ̄ < ρc_R` no equilibrium has entry at every date
  (`exercise_13_4_converse`), and the no-entry path is an equilibrium (`labEquip_no_entry_eqm`).
* Ex 13.3: the equilibrium consumption plan is optimal for the household (Chapter 8's
  `household_sufficiency`, assets `NV`, wage bill `wL`) (`exercise_13_3`).
* Ex 13.5: `g_C > g` contradicts `C ≤ Y` (`exercise_13_5_1`); on a balanced path the
  resource constraint forces `g_C = g` (`exercise_13_5`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section LabEquipmentEquilibrium

/-- Acemoglu, §13.1.2, MS pp. 476–478: **an equilibrium** of the lab-equipment model in a
general form. With the static allocation (13.9)–(13.13) substituted, the dynamic objects are
`N, C, Z` (varieties, consumption, R&D), the interest rate `r` (continuous) and the value `V` of a
patent. Conditions on `[0, ∞)`: (13.4) `Ṅ = ηZ`, `Z ≥ 0`; the resource constraint (13.3) with
(13.15), `C + Z = κN`; the Euler equation (13.16) with `C > 0`; the value (13.7) of the profit
flow `π̄`; free entry (13.14) `ηV ≤ c_R`, `(ηV − c_R)Z = 0`; and the TVC (13.17). -/
structure LabEquipEquilibrium (η cR prof κ ρ θ N0 : ℝ) (N C Z r V : ℝ → ℝ) : Prop where
  init : N 0 = N0
  r_cont : Continuous r
  ndot : ∀ t, 0 ≤ t → HasDerivAt N (η * Z t) t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ Z t
  resource : ∀ t, 0 ≤ t → C t + Z t = κ * N t
  c_pos : ∀ t, 0 ≤ t → 0 < C t
  euler : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((r t - ρ) / θ)) t
  value : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r (fun _ => prof) t) atTop (𝓝 (V t))
  free_entry : ∀ t, 0 ≤ t → η * V t ≤ cR
  slack : ∀ t, 0 ≤ t → (η * V t - cR) * Z t = 0
  tvc : Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * (N t * V t)) atTop (𝓝 0)

/-- Acemoglu, §13.1.2, MS p. 478: the book's equilibrium: `c_R = 1`, `π̄ = βL` (13.11), and
`κ = β(2−β)L/(1−β)`, so that `C + Z = κN` is (13.3) with `Y = NL/(1−β)` (13.12) and
`X = (1−β)NL` (13.15) (`labEquip_resource_iff`). -/
def labEquipmentEquilibrium (β η L ρ θ N0 : ℝ) (N C Z r V : ℝ → ℝ) : Prop :=
  LabEquipEquilibrium η 1 (β * L) (labEquip_kappa β L) ρ θ N0 N C Z r V

/-- Acemoglu, (13.3), (13.12), (13.15), MS pp. 475–478: the resource constraint
`C + X + Z = Y` with `X = (1−β)NL` and `Y = NL/(1−β)` is `C + Z = κN`. -/
theorem labEquip_resource_iff {β L N C Z : ℝ} (hβ1 : β < 1) :
    C + (1 - β) * N * L + Z = N * L / (1 - β) ↔ C + Z = labEquip_kappa β L * N := by
  have h := (labEquip_net_output (N := N) (L := L) hβ1).1
  constructor <;> intro h' <;> linarith

/-- The BGP interest rate `r* = ηπ̄/c_R` of the general model. -/
noncomputable def labEquip_rstar (η cR prof : ℝ) : ℝ := η * prof / cR

/-- The BGP growth rate `g = (r* − ρ)/θ` of the general model. -/
noncomputable def labEquip_g (η cR prof ρ θ : ℝ) : ℝ := (labEquip_rstar η cR prof - ρ) / θ

/-- In an equilibrium the value solves the HJB equation (13.8) (from `equation_13_8`). -/
theorem labEquip_hjb {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt V (r t * V t - prof) (Ici t) t ∧
      (0 < t → HasDerivAt V (r t * V t - prof) t) :=
  equation_13_8 hE.r_cont continuous_const hE.value ht

/-- Acemoglu, §13.1.4 and Exercise 13.4, MS pp. 480, 498: **where free entry is slack the
interest rate is `ρ`**. If `ηV(t) < c_R` then, by continuity, there is no entry just after
`t`, so `C = κN` with `N` locally constant there, `Ċ(t) = 0`, and (13.16) gives `r(t) = ρ`. -/
theorem labEquip_rate_no_entry {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t)
    (hlt : η * V t < cR) : r t = ρ := by
  have hVc : ContinuousWithinAt V (Ici t) t := (labEquip_hjb hE ht).1.continuousWithinAt
  have hev : ∀ᶠ s in 𝓝[≥] t, η * V s < cR := (hVc.const_mul η).eventually_lt_const hlt
  have hZ : ∀ᶠ s in 𝓝[≥] t, Z s = 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hst
    rcases mul_eq_zero.mp (hE.slack s (ht.trans hst)) with h | h
    · linarith
    · exact h
  have hZt : Z t = 0 := hZ.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
  have hCeq : C =ᶠ[𝓝[≥] t] fun s => κ * N s := by
    filter_upwards [hZ, self_mem_nhdsWithin] with s hs hst
    have := hE.resource s (ht.trans hst)
    linarith
  have hCt : C t = κ * N t := by
    have := hE.resource t ht
    linarith
  have h1 : HasDerivWithinAt C (κ * (η * Z t)) (Ici t) t :=
    ((hE.ndot t ht).const_mul κ).hasDerivWithinAt.congr_of_eventuallyEq hCeq hCt
  have h2 := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.euler t ht).hasDerivWithinAt h1
  rw [hZt, mul_zero, mul_zero] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (hE.c_pos t ht).ne'
  · rcases div_eq_zero_iff.mp h with h' | h'
    · linarith
    · exact absurd h' hθ.ne'

/-- Acemoglu, Exercise 13.4 and §13.1.4, MS pp. 480, 498: **free entry binds at every date**.
If `ρc_R < ηπ̄` (in the book `ρ < ηβL`, the first half of (13.21)), every equilibrium has
`ηV(t) = c_R` for all `t ≥ 0`. If `ηV(t₁) < c_R`, then `r = ρ` wherever the inequality holds, so
`V̇ = ρV − π̄ < 0` there; a barrier argument keeps `V` below `V(t₁)` and then `V` falls at a
rate bounded away from zero, becoming negative, against `V ≥ 0` from (13.7). -/
theorem exercise_13_4 {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hprof : 0 < prof) (hgrow : ρ * cR < η * prof) :
    ∀ t, 0 ≤ t → η * V t = cR := by
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht =>
    labEquip_value_nonneg (fun _ => hprof.le) hE.value ht
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hne⟩ := hcon
  have hlt1 : η * V t1 < cR := lt_of_le_of_ne (hE.free_entry t1 ht1) hne
  have hcont : ∀ b, ContinuousOn V (Icc t1 b) := fun b x hx => by
    rcases eq_or_lt_of_le (ht1.trans hx.1) with h0 | hpos
    · refine ((labEquip_hjb hE (ht1.trans hx.1)).1.continuousWithinAt).mono fun y hy => ?_
      rw [← h0]
      exact Set.mem_Ici.mpr (ht1.trans hy.1)
    · exact ((labEquip_hjb hE (ht1.trans hx.1)).2 hpos).continuousAt.continuousWithinAt
  set ε := cR / η - V t1 with hεdef
  have hε : 0 < ε := by
    have : V t1 < cR / η := by rw [lt_div_iff₀' hη]; exact hlt1
    linarith
  have hprofbd : ρ * (cR / η) < prof := by
    rw [mul_div_assoc', div_lt_iff₀ hη]
    linarith
  have hstay : ∀ x, t1 ≤ x → V x ≤ cR / η - ε := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := fun s => r s * V s - prof)
      (hcont x) (fun s hs => (labEquip_hjb hE (ht1.trans hs.1)).1) (B := fun _ => cR / η - ε)
      (B' := fun _ => 0) (by simp [hεdef]) (fun _ => hasDerivAt_const _ _) ?_
      (right_mem_Icc.mpr hx)
    intro s hs heq
    have hs0 : 0 ≤ s := ht1.trans hs.1
    have heq' : V s = cR / η - ε := heq
    have hVs : V s < cR / η := by linarith
    have hlts : η * V s < cR := by rwa [lt_div_iff₀' hη] at hVs
    rw [labEquip_rate_no_entry hE hθ hs0 hlts]
    nlinarith
  set δ := prof - ρ * (cR / η - ε) with hδdef
  have hδ : 0 < δ := by nlinarith
  have hdec : ∀ x, t1 ≤ x → V x ≤ V t1 - δ * (x - t1) := by
    intro x hx
    refine image_le_of_deriv_right_le_deriv_boundary (f' := fun s => r s * V s - prof)
      (hcont x) (fun s hs => (labEquip_hjb hE (ht1.trans hs.1)).1)
      (B := fun y => V t1 - δ * (y - t1)) (B' := fun _ => -δ) (by simp) (by fun_prop)
      (fun s _ => ?_) (fun s hs => ?_) (right_mem_Icc.mpr hx)
    · have := ((hasDerivAt_id' s).sub_const t1).const_mul δ |>.const_sub (V t1)
      simpa using this.hasDerivWithinAt
    · have hs0 : 0 ≤ s := ht1.trans hs.1
      have hVs := hstay s hs.1
      have hlts : η * V s < cR := by
        have : V s < cR / η := by linarith
        rwa [lt_div_iff₀' hη] at this
      rw [labEquip_rate_no_entry hE hθ hs0 hlts]
      nlinarith
  have hx : t1 ≤ t1 + V t1 / δ + 1 := by
    have : 0 ≤ V t1 / δ := div_nonneg (hV0 t1 ht1) hδ.le
    linarith
  have h1 := hdec _ hx
  have h2 := hV0 _ (ht1.trans hx)
  have h3 : δ * (t1 + V t1 / δ + 1 - t1) = V t1 + δ := by field_simp; ring
  linarith

/-- Acemoglu, §13.1.4, MS p. 480: **if free entry binds at every date, `r ≡ ηπ̄/c_R`**:
differentiating `ηV = c_R` gives `V̇ = 0`, and (13.8) gives `rV = π̄`. -/
theorem labEquip_rate_of_entry {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hcR : 0 < cR)
    (hent : ∀ t, 0 ≤ t → η * V t = cR) {t : ℝ} (ht : 0 ≤ t) :
    r t = labEquip_rstar η cR prof := by
  have hVv : ∀ s, 0 ≤ s → V s = cR / η := fun s hs => by
    rw [eq_div_iff hη.ne', mul_comm]; exact hent s hs
  have hc : HasDerivWithinAt V 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (cR / η)).congr_of_mem
      (fun y hy => hVv y (ht.trans hy)) (Set.mem_Ici.mpr le_rfl)
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ (labEquip_hjb hE ht).1 hc
  rw [hVv t ht] at h
  unfold labEquip_rstar
  field_simp at h ⊢
  linarith

/-- The general solution of `Ṅ = ηκN − ηC₀e^{gt}` (`ηκ ≠ g`), from AKMM
`ak_footnote_24_general` (with `A − δ = ηκ` and `n + g_{AK} = g`). -/
theorem labEquip_resource_solution {η κ g c0 : ℝ} {N : ℝ → ℝ} (ρ θ : ℝ) (hm : η * κ - g ≠ 0)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * κ * N t - Real.exp (g * t) * c0) t) :
    ∀ t, 0 ≤ t → N t = (N 0 - c0 / (η * κ - g)) * Real.exp (η * κ * t) +
      c0 / (η * κ - g) * Real.exp (g * t) := by
  set n := g - AKMM.Growth.akG (η * κ) 0 ρ θ
  have hng : n + AKMM.Growth.akG (η * κ) 0 ρ θ = g := by simp only [n]; ring
  have hm' : η * κ - 0 - n - AKMM.Growth.akG (η * κ) 0 ρ θ = η * κ - g := by
    simp only [n]; ring
  have h := AKMM.Growth.ak_footnote_24_general (A := η * κ) (δ := 0) (ρ := ρ) (σ := θ) (n := n)
    (c0 := c0) (K := N) (by rw [hm']; exact hm) (fun t ht => by
      rw [hng, sub_zero]; exact hN t ht)
  intro t ht
  rw [h t ht, hm', hng, sub_zero]

/-- Acemoglu, §13.1.3–13.1.4, MS pp. 479–480: **the equilibrium path once free entry binds**.
If `ηV ≡ c_R` on `[0, ∞)` (so `r ≡ r* = ηπ̄/c_R`), `g = (r* − ρ)/θ < r*` and `r* ≤ ηκ`, then
`C(t) = C(0)e^{gt}`, `N(t) = N(0)e^{gt}`, `C(0) = (κ − g/η)N(0)` and `Z = (g/η)N`: the free
constant in the solution of the resource constraint is killed by the TVC (13.17). -/
theorem labEquip_path_of_entry {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hcR : 0 < cR)
    (hent : ∀ t, 0 ≤ t → η * V t = cR)
    (hg : labEquip_g η cR prof ρ θ < labEquip_rstar η cR prof)
    (hκ : labEquip_rstar η cR prof ≤ η * κ) :
    C 0 = (κ - labEquip_g η cR prof ρ θ / η) * N0 ∧
      ∀ t, 0 ≤ t → C t = C 0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        N t = N0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        Z t = labEquip_g η cR prof ρ θ / η * N t := by
  set g := labEquip_g η cR prof ρ θ with hgdef
  set rs := labEquip_rstar η cR prof with hrsdef
  have hr : ∀ t, 0 ≤ t → r t = rs := fun t ht => labEquip_rate_of_entry hE hη hcR hent ht
  have hVv : ∀ s, 0 ≤ s → V s = cR / η := fun s hs => by
    rw [eq_div_iff hη.ne', mul_comm]; exact hent s hs
  have hC : ∀ t, 0 ≤ t → C t = C 0 * Real.exp (g * t) := by
    intro t ht
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => g)
      continuous_const (y := C) (fun s hs => (hE.euler s hs).congr_deriv (by
        rw [hr s hs]; simp only [hgdef, labEquip_g, hrsdef]; ring)) ht
    rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
  have hm : 0 < η * κ - g := by linarith
  have hN := labEquip_resource_solution (c0 := η * C 0) ρ θ hm.ne' (N := N) (fun t ht => by
    have h := hE.ndot t ht
    have hz : Z t = κ * N t - C t := by have := hE.resource t ht; linarith
    rw [hz, hC t ht] at h
    convert h using 1
    ring)
  set Ξ := N 0 - η * C 0 / (η * κ - g)
  set D := η * C 0 / (η * κ - g)
  have hC0 : 0 < C 0 := hE.c_pos 0 le_rfl
  have hD : 0 < D := by positivity
  -- the TVC term splits into a constant times `e^{(ηκ − r*)t}` and a vanishing term
  have hint : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, r s = rs * t := fun t ht => by
    rw [intervalIntegral.integral_congr (g := fun _ => rs) (fun s hs => by
      rw [uIcc_of_le ht] at hs; exact hr s hs.1), intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm]
  have hsecond : Tendsto (fun t => cR / η * D * Real.exp ((g - rs) * t)) atTop (𝓝 0) :=
    (AKMM.Growth.istc_exp_tendsto_zero_iff (by positivity)).mpr (by linarith)
  have hfirst : Tendsto (fun t => cR / η * Ξ * Real.exp ((η * κ - rs) * t)) atTop (𝓝 0) := by
    have h := hE.tvc.sub hsecond
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hint t ht, hN t ht, hVv t ht]
    have e1 : Real.exp (-(rs * t)) * Real.exp (η * κ * t) = Real.exp ((η * κ - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(rs * t)) * Real.exp (g * t) = Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination (cR / η * Ξ) * e1 + (cR / η * D) * e2
  have hΞ : Ξ = 0 := by
    have hle : |cR / η * Ξ| ≤ 0 := by
      refine ge_of_tendsto (hfirst.abs.trans (by simp)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [abs_mul (cR / η * Ξ), abs_of_pos (Real.exp_pos _)]
      have : 1 ≤ Real.exp ((η * κ - rs) * t) := Real.one_le_exp (by nlinarith)
      nlinarith [abs_nonneg (cR / η * Ξ)]
    have h0 : cR / η * Ξ = 0 := abs_nonpos_iff.mp hle
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hN0 : N 0 = D := by simp only [Ξ] at hΞ; linarith
  rw [hE.init] at hN0
  have hC0eq : C 0 = (κ - g / η) * N0 := by
    rw [hN0]
    simp only [D]
    rw [show κ - g / η = (η * κ - g) / η by field_simp, div_mul_div_comm,
      mul_comm (η * κ - g) (η * C 0), mul_div_mul_right _ _ hm.ne', mul_div_cancel_left₀ _ hη.ne']
  refine ⟨hC0eq, fun t ht => ?_⟩
  have hNt : N t = N0 * Real.exp (g * t) := by
    rw [hN t ht, hΞ, hN0]
    simp
  refine ⟨hC t ht, hNt, ?_⟩
  have hz : Z t = κ * N t - C t := by have := hE.resource t ht; linarith
  rw [hz, hC t ht, hC0eq, hNt]
  ring

/-- Acemoglu, §13.1.3, MS pp. 478–479: **the balanced growth path is an equilibrium**. With
`r* = ηπ̄/c_R > 0`, `0 ≤ g = (r* − ρ)/θ < r*`, `g < ηκ` and `N(0) > 0`, the path `r ≡ r*`,
`V ≡ c_R/η`, `N = N(0)e^{gt}`, `C = (κ − g/η)N`, `Z = (g/η)N` satisfies every equilibrium
condition (the value (13.7) via `equation_13_7_of_hjb`). -/
theorem labEquip_bgp_equilibrium {η cR prof κ ρ θ N0 : ℝ} (hη : 0 < η) (hcR : 0 < cR)
    (hprof : 0 < prof) (hN0 : 0 < N0) (hg0 : 0 ≤ labEquip_g η cR prof ρ θ)
    (hg : labEquip_g η cR prof ρ θ < labEquip_rstar η cR prof)
    (hκ : labEquip_g η cR prof ρ θ < η * κ) :
    LabEquipEquilibrium η cR prof κ ρ θ N0
      (fun t => N0 * Real.exp (labEquip_g η cR prof ρ θ * t))
      (fun t => (κ - labEquip_g η cR prof ρ θ / η) * N0 *
        Real.exp (labEquip_g η cR prof ρ θ * t))
      (fun t => labEquip_g η cR prof ρ θ / η * N0 * Real.exp (labEquip_g η cR prof ρ θ * t))
      (fun _ => labEquip_rstar η cR prof) (fun _ => cR / η) := by
  set g := labEquip_g η cR prof ρ θ with hgdef
  set rs := labEquip_rstar η cR prof with hrsdef
  have hrs : 0 < rs := by simp only [hrsdef, labEquip_rstar]; positivity
  have hκg : 0 < κ - g / η := by
    rw [sub_pos, div_lt_iff₀ hη]; linarith
  have hrsV : rs * (cR / η) - prof = 0 := by
    simp only [hrsdef, labEquip_rstar]; field_simp; ring
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  refine ⟨by simp, continuous_const, fun t _ => ?_, fun t _ => by positivity, fun t _ => ?_,
    fun t _ => by positivity, fun t _ => ?_, fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, ?_⟩
  · convert (hexpd t).const_mul N0 using 1
    field_simp
  · ring
  · convert (hexpd t).const_mul ((κ - g / η) * N0) using 1
    simp only [hgdef, labEquip_g]
    ring
  · refine equation_13_7_of_hjb continuous_const continuous_const
      (fun s _ => by rw [hrsV]; exact hasDerivAt_const s _) (fun s _ => ?_) ht
    have h : Tendsto (fun T => cR / η * Real.exp ((-rs) * T) * Real.exp (rs * s)) atTop
        (𝓝 0) := by
      have := ((AKMM.Growth.istc_exp_tendsto_zero_iff (C := cR / η) (b := -rs)
        (by positivity)).mpr (by linarith)).mul_const (Real.exp (rs * s))
      simpa using this
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [mul_div_cancel₀ _ hη.ne']
  · rw [mul_div_cancel₀ _ hη.ne', sub_self, zero_mul]
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := N0 * (cR / η)) (b := g - rs)
      (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : Real.exp (-(t * rs)) * Real.exp (g * t) = Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring

/-- Acemoglu, Propositions 13.1–13.2, MS pp. 479–480, general form: **existence and
uniqueness of the equilibrium**. If `ρc_R < ηπ̄`, `g < r*` (that is `(1−θ)r* < ρ`) and
`r* ≤ ηκ`, then from any `N(0) > 0` the balanced path is an equilibrium, and every
equilibrium has `r ≡ r*`, `ηV ≡ c_R`, and `N`, `C`, `Z` growing at the constant rate `g` from
`t = 0`. -/
theorem labEquip_equilibrium_unique {η cR prof κ ρ θ N0 : ℝ} (hη : 0 < η) (hcR : 0 < cR)
    (hprof : 0 < prof) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (hgrow : ρ * cR < η * prof)
    (hg : labEquip_g η cR prof ρ θ < labEquip_rstar η cR prof)
    (hκ : labEquip_rstar η cR prof ≤ η * κ) :
    (∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V →
      C 0 = (κ - labEquip_g η cR prof ρ θ / η) * N0 ∧
      ∀ t, 0 ≤ t → r t = labEquip_rstar η cR prof ∧ η * V t = cR ∧
        N t = N0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_g η cR prof ρ θ * t) ∧
        Z t = labEquip_g η cR prof ρ θ / η * N t := by
  have hg0 : 0 ≤ labEquip_g η cR prof ρ θ := by
    unfold labEquip_g labEquip_rstar
    apply div_nonneg _ hθ.le
    rw [sub_nonneg, le_div_iff₀ hcR]
    linarith
  refine ⟨⟨_, _, _, _, _, labEquip_bgp_equilibrium hη hcR hprof hN0 hg0 hg
    (by linarith)⟩, ?_⟩
  intro N C Z r V hE
  have hent := exercise_13_4 hE hη hρ hθ hprof hgrow
  obtain ⟨hC0, hpath⟩ := labEquip_path_of_entry hE hη hcR hent hg hκ
  refine ⟨hC0, fun t ht => ⟨labEquip_rate_of_entry hE hη hcR hent ht, hent t ht,
    (hpath t ht).2.1, (hpath t ht).1, (hpath t ht).2.2⟩⟩

/-- Acemoglu, Exercise 13.4, MS p. 498, the converse direction: **with `ηπ̄ < ρc_R` there is
no equilibrium with entry at every date**. Free entry binding throughout would give
`r ≡ r* < ρ`, so `g < 0`, and the TVC would force `N(t) = N(0)e^{gt}` to fall, while
`Ṅ = ηZ ≥ 0`. -/
theorem exercise_13_4_converse {η cR prof κ ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium η cR prof κ ρ θ N0 N C Z r V) (hη : 0 < η) (hcR : 0 < cR)
    (hθ : 0 < θ) (hprof : 0 < prof) (hN0 : 0 < N0) (hno : η * prof < ρ * cR)
    (hκ : labEquip_rstar η cR prof ≤ η * κ) : ¬ ∀ t, 0 ≤ t → η * V t = cR := by
  intro hent
  have hrs : 0 < labEquip_rstar η cR prof := by unfold labEquip_rstar; positivity
  have hgneg : labEquip_g η cR prof ρ θ < 0 := by
    unfold labEquip_g labEquip_rstar
    apply div_neg_of_neg_of_pos _ hθ
    rw [sub_neg, div_lt_iff₀ hcR]
    linarith
  obtain ⟨_, hpath⟩ := labEquip_path_of_entry hE hη hcR hent (by linarith) hκ
  have h1 : N 1 < N 0 := by
    rw [(hpath 1 zero_le_one).2.1, (hpath 0 le_rfl).2.1]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have : Real.exp (labEquip_g η cR prof ρ θ) < 1 := Real.exp_lt_one_iff.mpr hgneg
    nlinarith
  have hmono : MonotoneOn N (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hE.ndot t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hE.ndot t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hE.ndot t (interior_subset ht)).deriv]
        exact mul_nonneg hη.le (hE.z_nonneg t (interior_subset ht)))
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  linarith

/-- Acemoglu, §13.1.3, MS p. 478 (the case of no entry): with `ηπ̄ < ρc_R` the path with no
research, `N ≡ N(0)`, `C ≡ κN(0)`, `r ≡ ρ` and `V ≡ π̄/ρ` is an equilibrium (`ηV < c_R`). -/
theorem labEquip_no_entry_eqm {η cR prof κ ρ θ N0 : ℝ} (hρ : 0 < ρ) (hprof : 0 < prof)
    (hκ : 0 < κ) (hN0 : 0 < N0)
    (hno : η * prof < ρ * cR) :
    LabEquipEquilibrium η cR prof κ ρ θ N0 (fun _ => N0) (fun _ => κ * N0) (fun _ => 0)
      (fun _ => ρ) (fun _ => prof / ρ) := by
  have hρV : ρ * (prof / ρ) - prof = 0 := by field_simp; ring
  refine ⟨rfl, continuous_const, fun t _ => by simpa using hasDerivAt_const t N0,
    fun _ _ => le_rfl, fun _ _ => by ring, fun _ _ => by positivity,
    fun t _ => by simpa using hasDerivAt_const t (κ * N0), fun t ht => ?_, fun _ _ => ?_,
    fun _ _ => by ring, ?_⟩
  · refine equation_13_7_of_hjb continuous_const continuous_const
      (fun s _ => by rw [hρV]; exact hasDerivAt_const s _) (fun s _ => ?_) ht
    have h : Tendsto (fun T => prof / ρ * Real.exp ((-ρ) * T) * Real.exp (ρ * s)) atTop
        (𝓝 0) := by
      have := ((AKMM.Growth.istc_exp_tendsto_zero_iff (C := prof / ρ) (b := -ρ)
        (by positivity)).mpr (by linarith)).mul_const
        (Real.exp (ρ * s))
      simpa using this
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [mul_div_assoc', div_le_iff₀ hρ]; linarith
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := N0 * (prof / ρ)) (b := -ρ)
      (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf

end LabEquipmentEquilibrium

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The lab-equipment model: balanced growth path and Propositions 13.1–13.2

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.3–13.1.4 (MS pp. 478–480) and
Exercises 13.3, 13.5, 13.7 (MS pp. 498–499), for the book's parametrisation (`c_R = 1`,
`π̄ = βL`, `κ = β(2−β)L/(1−β)`) of the general equilibrium in `LabEquipmentEquilibrium`.

* (13.18): with a constant `r*`, (13.8) and no bubble give `V* = βL/r*` (`equation_13_18`, from
  AKMM `quality_value`); free entry `ηV* = 1` iff `r* = ηβL` (`equation_13_18_rstar`).
* (13.19)–(13.20): with `r ≡ ηβL` the Euler equation gives `C = C(0)e^{g*t}` with
  `g* = (ηβL − ρ)/θ` (`equation_13_19`, `labEquip_gstar`, `equation_13_20`).
* (13.21) gives `g* > 0` and `g* < r*` (`equation_13_21`).
* Exercise 13.7: along the BGP the TVC (13.17) holds iff `(1−θ)ηβL < ρ` (`exercise_13_7`, from
  AKMM `romer_tvc_iff`).
* Proposition 13.1: under (13.21) there is a balanced growth path, every balanced growth path has
  `N`, `C`, `Z` growing at `g*`, and it is unique (`proposition_13_1`, `labEquip_IsBGP`).
* Proposition 13.2: under (13.21), from any `N(0) > 0` the equilibrium exists, is unique and grows
  at `g*` from `t = 0` (`proposition_13_2`).
* Exercise 13.3: on the equilibrium path the household's plan (assets `NV = N/η`, wage bill
  `wL`) is optimal, by Chapter 8's `household_sufficiency` (`exercise_13_3`).
* Exercise 13.5 (`exercise_13_5_1`, `exercise_13_5`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section LabEquipmentBGP

/-- Acemoglu, (13.20), MS p. 479: the equilibrium growth rate `g* = (ηβL − ρ)/θ`. -/
noncomputable def labEquip_gstar (β η L ρ θ : ℝ) : ℝ := (η * β * L - ρ) / θ

/-- The book's `r* = ηβL` and `g*` are the general model's at `c_R = 1`, `π̄ = βL`. -/
theorem labEquip_book_rates (β η L ρ θ : ℝ) :
    labEquip_rstar η 1 (β * L) = η * β * L ∧
      labEquip_g η 1 (β * L) ρ θ = labEquip_gstar β η L ρ θ := by
  unfold labEquip_g labEquip_rstar labEquip_gstar
  constructor <;> ring

/-- Acemoglu, (13.18), MS p. 479: with a constant interest rate `r* > 0`, a value solving
(13.8) `V̇ = r*V − βL` without a bubble is `V* = βL/r*` (from AKMM `quality_value`). -/
theorem equation_13_18 {β L rs : ℝ} {V : ℝ → ℝ} (hrs : 0 < rs)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (rs * V t - β * L) t)
    (hnb : Tendsto (fun T => Real.exp (-rs * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * L / rs := by
  have h := AKMM.Growth.quality_value (r := rs) (z := 0) (πq := β * L) (V := V) (by simpa)
    (fun t ht => by simpa using hV t ht) (by simpa using hnb)
  intro t ht
  simpa using h t ht

/-- Acemoglu, MS p. 479: free entry `ηV* = 1` with `V* = βL/r*` pins down `r* = ηβL`. -/
theorem equation_13_18_rstar {β η L rs : ℝ} (hrs : 0 < rs) :
    η * (β * L / rs) = 1 ↔ rs = η * β * L := by
  rw [mul_div_assoc', div_eq_one_iff_eq hrs.ne']
  constructor <;> intro h <;> linarith

/-- Acemoglu, (13.19), MS p. 479: with `r ≡ r*` the Euler equation (13.16) gives
`C(t) = C(0)e^{(r*−ρ)t/θ}`. -/
theorem equation_13_19 {ρ θ rs : ℝ} {C : ℝ → ℝ}
    (h816 : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((rs - ρ) / θ)) t) {t : ℝ} (ht : 0 ≤ t) :
    C t = C 0 * Real.exp ((rs - ρ) / θ * t) := by
  have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => (rs - ρ) / θ)
    continuous_const (y := C) (fun s hs => (h816 s hs).congr_deriv (mul_comm _ _)) ht
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]

/-- Acemoglu, (13.20), MS p. 479: with `r* = ηβL`, `g* = (r* − ρ)/θ = (ηβL − ρ)/θ`. -/
theorem equation_13_20 (β η L ρ θ : ℝ) :
    (η * β * L - ρ) / θ = labEquip_gstar β η L ρ θ := rfl

/-- Acemoglu, (13.21), MS p. 479: under `ηβL > ρ` and `(1−θ)ηβL < ρ` (with `θ > 0`),
`g* > 0` and `g* < r* = ηβL`. -/
theorem equation_13_21 {β η L ρ θ : ℝ} (hθ : 0 < θ) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    0 < labEquip_gstar β η L ρ θ ∧ labEquip_gstar β η L ρ θ < η * β * L := by
  unfold labEquip_gstar
  refine ⟨div_pos (by linarith) hθ, ?_⟩
  rw [div_lt_iff₀ hθ]
  linarith

/-- Acemoglu, Exercise 13.7 and Proposition 13.1, MS pp. 480, 499: **the TVC on the BGP**. Along
`N(t) = N(0)e^{g*t}` with `V = 1/η` and `r ≡ ηβL`, the TVC (13.17)
`e^{−ηβLt}N(t)V → 0` holds iff `(1−θ)ηβL < ρ` (from AKMM `romer_tvc_iff`). -/
theorem exercise_13_7 {β η L ρ θ N0 : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hN0 : 0 < N0) :
    Tendsto (fun t => Real.exp (-(η * β * L) * t) *
        (N0 * Real.exp (labEquip_gstar β η L ρ θ * t) * (1 / η))) atTop (𝓝 0) ↔
      (1 - θ) * (η * β * L) < ρ := by
  have hr : θ * labEquip_gstar β η L ρ θ + ρ = η * β * L := by
    unfold labEquip_gstar; field_simp; ring
  have h := AKMM.Growth.romer_tvc_iff (σ := θ) (ρ := ρ) (g := labEquip_gstar β η L ρ θ)
    (a0 := N0 * (1 / η)) (by positivity)
  rw [hr] at h
  have e : (fun t => Real.exp (-(η * β * L) * t) *
      (N0 * Real.exp (labEquip_gstar β η L ρ θ * t) * (1 / η))) =
      fun T => Real.exp (-(η * β * L) * T) *
        (N0 * (1 / η) * Real.exp (labEquip_gstar β η L ρ θ * T)) := by
    funext T; ring
  rw [e, h]
  unfold labEquip_gstar
  rw [show (1 - θ) * ((η * β * L - ρ) / θ) = ((1 - θ) * (η * β * L - ρ)) / θ by ring,
    div_lt_iff₀ hθ]
  constructor <;> intro h' <;> nlinarith

/-- Acemoglu, §13.1.2, MS p. 478: **a balanced growth path** is an equilibrium in which `N`,
`C` and `Z` grow at constant rates. -/
def labEquip_IsBGP (β η L ρ θ N0 : ℝ) (N C Z r V : ℝ → ℝ) : Prop :=
  labEquipmentEquilibrium β η L ρ θ N0 N C Z r V ∧ ∃ gN gC gZ : ℝ, ∀ t, 0 ≤ t →
    N t = N0 * Real.exp (gN * t) ∧ C t = C 0 * Real.exp (gC * t) ∧ Z t = Z 0 * Real.exp (gZ * t)

/-- The hypotheses of Propositions 13.1–13.2 give those of `labEquip_equilibrium_unique`. -/
theorem labEquip_book_conditions {β η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (h1 : ρ < η * β * L) (h2 : (1 - θ) * (η * β * L) < ρ) :
    ρ * 1 < η * (β * L) ∧ labEquip_g η 1 (β * L) ρ θ < labEquip_rstar η 1 (β * L) ∧
      labEquip_rstar η 1 (β * L) ≤ η * labEquip_kappa β L := by
  obtain ⟨hr, hg⟩ := labEquip_book_rates β η L ρ θ
  rw [hr, hg]
  refine ⟨by linarith, (equation_13_21 hθ h1 h2).2, ?_⟩
  have := labEquip_profit_lt_kappa hβ0 hβ1 hL
  nlinarith

/-- Acemoglu, Proposition 13.2, MS p. 480: **no transitional dynamics**. Under (13.21) (with
`0 < β < 1`, `η, L, ρ, θ > 0`), from any `N(0) > 0` an equilibrium exists, and in every
equilibrium `r ≡ ηβL`, `ηV ≡ 1`, `C(0) = (κ − g*/η)N(0)`, and technology, consumption and R&D
grow at `g*` from `t = 0` (so does output `Y = NL/(1−β)`, (13.12)). -/
theorem proposition_13_2 {β η L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η L ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η L ρ θ N0 N C Z r V →
      C 0 = (labEquip_kappa β L - labEquip_gstar β η L ρ θ / η) * N0 ∧
      ∀ t, 0 ≤ t → r t = η * β * L ∧ η * V t = 1 ∧
        N t = N0 * Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        Z t = labEquip_gstar β η L ρ θ / η * N t := by
  obtain ⟨c1, c2, c3⟩ := labEquip_book_conditions hβ0 hβ1 hη hL hθ h1 h2
  obtain ⟨hr, hg⟩ := labEquip_book_rates β η L ρ θ
  have h := labEquip_equilibrium_unique hη one_pos (by positivity) hρ hθ hN0 c1 c2 c3
  rw [hr, hg] at h
  exact h

/-- Acemoglu, Proposition 13.1, MS p. 479: **the balanced growth path**. Under (13.21) (with
`0 < β < 1`, `η, L, ρ, θ > 0`, `N(0) > 0`), there is a balanced growth path; in every balanced
growth path technology, consumption and R&D all grow at the same rate `g* > 0`, the interest
rate is `ηβL`, and the path is unique. The TVC part is Exercise 13.7. -/
theorem proposition_13_1 {β η L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    0 < labEquip_gstar β η L ρ θ ∧
    (∃ N C Z r V : ℝ → ℝ, labEquip_IsBGP β η L ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, labEquip_IsBGP β η L ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = η * β * L ∧
        N t = N0 * Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        C t = (labEquip_kappa β L - labEquip_gstar β η L ρ θ / η) * N0 *
          Real.exp (labEquip_gstar β η L ρ θ * t) ∧
        Z t = labEquip_gstar β η L ρ θ / η * N0 * Real.exp (labEquip_gstar β η L ρ θ * t) := by
  have hgpos := (equation_13_21 hθ h1 h2).1
  obtain ⟨hex, huniq⟩ := proposition_13_2 hβ0 hβ1 hη hL hρ hθ hN0 h1 h2
  refine ⟨hgpos, ?_, fun N C Z r V hB t ht => ?_⟩
  · obtain ⟨N, C, Z, r, V, hE⟩ := hex
    obtain ⟨hC0, hpath⟩ := huniq N C Z r V hE
    refine ⟨N, C, Z, r, V, hE, labEquip_gstar β η L ρ θ, labEquip_gstar β η L ρ θ,
      labEquip_gstar β η L ρ θ, fun t ht => ⟨(hpath t ht).2.2.1, (hpath t ht).2.2.2.1, ?_⟩⟩
    rw [(hpath t ht).2.2.2.2, (hpath 0 le_rfl).2.2.2.2, (hpath t ht).2.2.1,
      (hpath 0 le_rfl).2.2.1]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  · obtain ⟨hC0, hpath⟩ := huniq N C Z r V hB.1
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hpath t ht
    refine ⟨h1', h3', by rw [h4', hC0], by rw [h5', h3']; ring⟩

/-- Acemoglu, Exercise 13.3, MS p. 498: **the household side**. On the equilibrium path of
Proposition 13.2 (`θ ≠ 1`), the household with CRRA utility, assets `a = NV = N/η`, interest
rate `ηβL` and wage income `wL = βNL/(1−β)` (13.13) satisfies the budget `ȧ = ra + wL − C`; its
Hamiltonian conditions (8.12)–(8.13) and TVC hold, so its consumption plan is optimal
(`household_sufficiency`) and the market-value TVC (13.17) holds. -/
theorem exercise_13_3 {β η L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hN0 : 0 < N0) (h1 : ρ < η * β * L)
    (h2 : (1 - θ) * (η * β * L) < ρ) :
    Tendsto (fun t => Acemoglu.NeoclassicalGrowth.household_discount 0 (fun _ => η * β * L) t *
        (N0 * Real.exp (labEquip_gstar β η L ρ θ * t) / η)) atTop (𝓝 0) ∧
    Acemoglu.NeoclassicalGrowth.HouseholdOptimal ρ 0 (AKMM.ContinuousTime.crraUtility θ)
      (fun _ => η * β * L)
      (fun t => β / (1 - β) * (N0 * Real.exp (labEquip_gstar β η L ρ θ * t)) * L) (N0 / η)
      (fun t => N0 * Real.exp (labEquip_gstar β η L ρ θ * t) / η)
      (fun t => (labEquip_kappa β L - labEquip_gstar β η L ρ θ / η) * N0 *
        Real.exp (labEquip_gstar β η L ρ θ * t)) := by
  set g := labEquip_gstar β η L ρ θ with hgdef
  set C0 := (labEquip_kappa β L - g / η) * N0 with hC0def
  have hgr := equation_13_21 hθ h1 h2
  have hκ := labEquip_profit_lt_kappa hβ0 hβ1 hL
  have hC0 : 0 < C0 := by
    have : g / η < labEquip_kappa β L := by
      rw [div_lt_iff₀ hη]; nlinarith
    simp only [hC0def]
    exact mul_pos (by linarith) hN0
  have hθg : θ * g = η * β * L - ρ := by simp only [hgdef, labEquip_gstar]; field_simp
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  have hμ : ∀ t, (C0 * Real.exp (g * t)) ^ (-θ) = C0 ^ (-θ) * Real.exp (-θ * g * t) := fun t => by
    rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have hcrra := AKMM.Growth.istc_crra_concave hθ hθ1
  refine Acemoglu.NeoclassicalGrowth.household_sufficiency (u' := fun y => y ^ (-θ))
    (μ := fun t => C0 ^ (-θ) * Real.exp (-θ * g * t)) continuous_const hcrra.1 hcrra.2
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => (hμ t).symm) (fun t _ => ?_) ?_
  · have h := ((hexpd t).const_mul N0).div_const η
    convert h using 1
    have e := (labEquip_net_output (N := N0 * Real.exp (g * t)) (L := L) hβ1).2
    have e2 : (η * β * L - 0) * (N0 * Real.exp (g * t) / η) =
        β * L * (N0 * Real.exp (g * t)) := by rw [sub_zero]; field_simp
    rw [e2]
    linear_combination (-1 : ℝ) * e
  · have := (((hasDerivAt_id' t).const_mul (-θ * g)).exp).const_mul (C0 ^ (-θ))
    convert this using 1
    linear_combination (C0 ^ (-θ) * Real.exp (-θ * g * t)) * hθg
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := C0 ^ (-θ) * (N0 / η))
      (b := g - η * β * L) (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    have e : Real.exp (-(ρ - 0) * t) * Real.exp (-θ * g * t) * Real.exp (g * t) =
        Real.exp ((g - η * β * L) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-t) * hθg
    rw [← e]
    ring

/-- Acemoglu, Exercise 13.5 (1), MS p. 498: **`g_C > g` is infeasible**. If
`C(0)e^{g_C t} ≤ Y(0)e^{gt}` for all `t ≥ 0` (consumption cannot exceed output, (13.3)), with
`C(0), Y(0) > 0`, then `g_C ≤ g`. -/
theorem exercise_13_5_1 {C0 Y0 gC g : ℝ} (hC0 : 0 < C0) (hY0 : 0 < Y0)
    (h : ∀ t, 0 ≤ t → C0 * Real.exp (gC * t) ≤ Y0 * Real.exp (g * t)) : gC ≤ g := by
  by_contra hlt
  push Not at hlt
  set d := gC - g
  have hd : 0 < d := by simp only [d]; linarith
  set t := Y0 / (C0 * d)
  have ht : 0 ≤ t := by positivity
  have h1 := h t ht
  have e : Real.exp (gC * t) = Real.exp (d * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]; congr 1; simp only [d]; ring
  rw [e] at h1
  have h2 : C0 * Real.exp (d * t) ≤ Y0 := by
    have := Real.exp_pos (g * t)
    nlinarith
  have h3 : d * t + 1 ≤ Real.exp (d * t) := Real.add_one_le_exp _
  have h4 : C0 * (d * t) = Y0 := by simp only [t]; field_simp
  nlinarith

/-- Acemoglu, Exercise 13.5, MS p. 498: **on a balanced path consumption grows at the rate of
technology**. If `N(t) = N(0)e^{gt}` and `C(t) = C(0)e^{g_C t}` (`C(0) > 0`) satisfy
`Ṅ = η(κN − C)` (the resource constraint (13.3) with (13.4)) on `[0, ∞)` and `η > 0`, then
`g_C = g` and `C(0) = (κ − g/η)N(0)`. So neither `g_C > g` nor `g_C < g` is possible on a
balanced growth path; when `C` grows more slowly than an exponential `N`, `N` can only grow at
`ηκ ≥ ηβL = r*`, which violates the TVC (the free constant in `labEquip_path_of_entry`). -/
theorem exercise_13_5 {η κ N0 C0 g gC : ℝ} (hη : 0 < η) (hC0 : 0 < C0)
    (hN : ∀ t, 0 ≤ t → HasDerivAt (fun s => N0 * Real.exp (g * s))
      (η * (κ * (N0 * Real.exp (g * t)) - C0 * Real.exp (gC * t))) t) :
    gC = g ∧ C0 = (κ - g / η) * N0 := by
  have hd : ∀ t, HasDerivAt (fun s => N0 * Real.exp (g * s)) (N0 * (g * Real.exp (g * t))) t :=
    fun t => by
      have := (((hasDerivAt_id' t).const_mul g).exp).const_mul N0
      convert this using 1; ring
  have hid : ∀ t, 0 ≤ t → N0 * (g * Real.exp (g * t)) =
      η * (κ * (N0 * Real.exp (g * t)) - C0 * Real.exp (gC * t)) := fun t ht =>
    (hd t).unique (hN t ht)
  have h0 := hid 0 le_rfl
  have h1 := hid 1 zero_le_one
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have hC0eq : C0 = (κ - g / η) * N0 := by
    field_simp
    linarith
  refine ⟨?_, hC0eq⟩
  have e : η * C0 * Real.exp gC = η * C0 * Real.exp g := by
    linear_combination h1 - Real.exp g * h0
  have := mul_left_cancel₀ (mul_pos hη hC0).ne' e
  exact Real.exp_injective this

end LabEquipmentBGP

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The lab-equipment model: Exercises 13.6 and 13.8

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 13.6 and 13.8 (MS p. 499).

* Exercise 13.6, the model in discrete time (`LabEquipDiscreteEqm`; discount factor written `δ`
  since the book reuses `β`): free entry binds at every date when `δ ≤ 1 < δ(1 + ηπ̄)`
  (`exercise_13_6_free_entry`); then `r = ηπ̄` (the same as in continuous time) and
  consumption grows by the factor `G = (δ(1+ηπ̄))^{1/θ}` (`exercise_13_6_rate`); the TVC kills the
  free constant, so from any `N(0) > 0` the economy grows by `G` from `t = 0`
  (`exercise_13_6_unique`), and the balanced path is an equilibrium (`exercise_13_6_bgp`).
* Exercise 13.8 (1)–(3), a world of closed economies with R&D cost `ζ_j`: each country is the
  model with `η_j/ζ_j`, so it grows at `g_j = (η_jβL_j/ζ_j − ρ_j)/θ` from `t = 0`
  (`exercise_13_8_2`); `g_i = g_j` only on the hyperplane
  `ρ_i − ρ_j = (η_i/ζ_i)βL_i − (η_j/ζ_j)βL_j` (`exercise_13_8_3`); and the mathematical part of
  (4): a country with a lower discount rate (otherwise identical) grows faster and its output
  relative to the other's diverges to infinity (`exercise_13_8_4`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set

section LabEquipmentDiscrete

/-- Acemoglu, Exercise 13.6 (1), MS p. 499: **an equilibrium of the discrete-time model**.
Preferences `∑δ^t u(C_t)` (CRRA, `θ > 0`); `N_{t+1} = N_t + ηZ_t`, `Z_t ≥ 0`; resources
`C_t + Z_t = κN_t`; `C_t > 0`; the Euler equation `C_{t+1} = C_t(δ(1+r_{t+1}))^{1/θ}`; the value of
a patent `V_t(1 + r_{t+1}) = π̄ + V_{t+1}` (a patent bought at `t` earns from `t+1` on) with
`V_t ≥ 0` (a present value of positive profits); free entry `ηV_t ≤ 1`,
`(ηV_t − 1)Z_t = 0`; and the TVC `N_tV_t/∏_{s=1}^t(1 + r_s) → 0`. -/
structure LabEquipDiscreteEqm (η prof κ δ θ N0 : ℝ) (N C Z r V : ℕ → ℝ) : Prop where
  init : N 0 = N0
  law : ∀ t, N (t + 1) = N t + η * Z t
  z_nonneg : ∀ t, 0 ≤ Z t
  resource : ∀ t, C t + Z t = κ * N t
  c_pos : ∀ t, 0 < C t
  r_gt : ∀ t, 0 < 1 + r t
  euler : ∀ t, C (t + 1) = C t * (δ * (1 + r (t + 1))) ^ (1 / θ)
  value : ∀ t, V t * (1 + r (t + 1)) = prof + V (t + 1)
  value_nonneg : ∀ t, 0 ≤ V t
  free_entry : ∀ t, η * V t ≤ 1
  slack : ∀ t, (η * V t - 1) * Z t = 0
  tvc : Tendsto (fun t => N t * V t / ∏ s ∈ Finset.range t, (1 + r (s + 1))) atTop (𝓝 0)

/-- Acemoglu, Exercise 13.6 (3), MS p. 499: **free entry binds at every date** when
`δ ≤ 1` and `δ(1 + ηπ̄) > 1` (the discrete analogue of `ηβL > ρ`): if `ηV_t < 1`, then `Z_t = 0`, so
`C_{t+1} ≤ C_t`, the Euler equation gives `δ(1 + r_{t+1}) ≤ 1`, and the value falls by at least
`c = π̄ − (1/δ − 1)/η > 0`; it would become negative. -/
theorem exercise_13_6_free_entry {η prof κ δ θ N0 : ℝ} {N C Z r V : ℕ → ℝ}
    (hE : LabEquipDiscreteEqm η prof κ δ θ N0 N C Z r V) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : 0 < θ) (hgrow : 1 < δ * (1 + η * prof)) : ∀ t, η * V t = 1 := by
  set c := prof - (1 / δ - 1) / η with hc
  have hcpos : 0 < c := by
    simp only [hc]
    rw [sub_pos, div_lt_iff₀ hη, show (1 / δ - 1) = (1 - δ) / δ by field_simp, div_lt_iff₀ hδ]
    nlinarith
  have step : ∀ t, η * V t < 1 → V (t + 1) ≤ V t - c := by
    intro t ht
    have hZ : Z t = 0 := by
      rcases mul_eq_zero.mp (hE.slack t) with h | h
      · linarith
      · exact h
    have hN : N (t + 1) = N t := by rw [hE.law t, hZ, mul_zero, add_zero]
    have hCt : C t = κ * N t := by have := hE.resource t; linarith
    have hC1 : C (t + 1) ≤ C t := by
      have := hE.resource (t + 1)
      have := hE.z_nonneg (t + 1)
      rw [hCt, ← hN]
      linarith
    have hx : δ * (1 + r (t + 1)) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : 1 < (δ * (1 + r (t + 1))) ^ (1 / θ) :=
        Real.one_lt_rpow hgt (by positivity)
      have := hE.euler t
      have hCp := hE.c_pos t
      nlinarith
    have hv := hE.value t
    have hV0 := hE.value_nonneg t
    have hVlt : V t < 1 / η := by rw [lt_div_iff₀' hη]; exact ht
    -- `V_{t+1} = (1 + r_{t+1})V_t − π̄ ≤ V_t/δ − π̄ ≤ V_t − c`
    have h1r : 1 + r (t + 1) ≤ 1 / δ := by rw [le_div_iff₀' hδ]; exact hx
    have hA : V (t + 1) ≤ V t * (1 / δ) - prof := by nlinarith
    have hB : V t * (1 / δ) - prof ≤ V t - c := by
      simp only [hc]
      have : V t * (1 / δ - 1) ≤ 1 / η * (1 / δ - 1) := by
        have : 0 ≤ 1 / δ - 1 := by
          rw [sub_nonneg, le_div_iff₀ hδ]
          linarith
        exact mul_le_mul_of_nonneg_right hVlt.le this
      have e : 1 / η * (1 / δ - 1) = (1 / δ - 1) / η := by ring
      nlinarith
    linarith
  intro t0
  by_contra hne
  have hlt : η * V t0 < 1 := lt_of_le_of_ne (hE.free_entry t0) hne
  have hind : ∀ k : ℕ, η * V (t0 + k) < 1 ∧ V (t0 + k) ≤ V t0 - k * c := by
    intro k
    induction k with
    | zero => simpa using hlt
    | succ k ih =>
      have hs := step (t0 + k) ih.1
      rw [← add_assoc]
      refine ⟨?_, ?_⟩
      · have : V (t0 + k + 1) < V (t0 + k) := by linarith
        nlinarith
      · push_cast
        linarith [ih.2]
  obtain ⟨k, hk⟩ := exists_nat_gt (V t0 / c)
  have h1 := (hind k).2
  have h2 := hE.value_nonneg (t0 + k)
  have : V t0 < k * c := by rwa [div_lt_iff₀ hcpos] at hk
  linarith

/-- Acemoglu, Exercise 13.6 (2), MS p. 499: **with free entry binding, `r_{t+1} = ηπ̄`** (the
same interest rate as `r* = ηβL` in continuous time) and consumption grows by
`G = (δ(1 + ηπ̄))^{1/θ}`: `C_t = C_0G^t`. -/
theorem exercise_13_6_rate {η prof κ δ θ N0 : ℝ} {N C Z r V : ℕ → ℝ}
    (hE : LabEquipDiscreteEqm η prof κ δ θ N0 N C Z r V) (hη : 0 < η)
    (hent : ∀ t, η * V t = 1) :
    (∀ t, r (t + 1) = η * prof) ∧
      ∀ t, C t = C 0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t := by
  have hV : ∀ t, V t = 1 / η := fun t => by rw [eq_div_iff hη.ne', mul_comm]; exact hent t
  have hr : ∀ t, r (t + 1) = η * prof := by
    intro t
    have h := hE.value t
    rw [hV t, hV (t + 1)] at h
    field_simp at h
    linarith
  refine ⟨hr, fun t => ?_⟩
  induction t with
  | zero => simp
  | succ t ih => rw [hE.euler t, ih, hr t, pow_succ]; ring

/-- The general solution of `N_{t+1} = bN_t − cG^t` (`b ≠ G`):
`N_t = (N_0 − D)b^t + DG^t` with `D = c/(b − G)`. -/
theorem labEquip_discrete_solution {b c G : ℝ} {N : ℕ → ℝ} (hbG : b - G ≠ 0)
    (hN : ∀ t, N (t + 1) = b * N t - c * G ^ t) :
    ∀ t, N t = (N 0 - c / (b - G)) * b ^ t + c / (b - G) * G ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hN t, ih, pow_succ, pow_succ]
    field_simp
    ring

/-- Acemoglu, Exercise 13.6 (3), MS p. 499: **no transitional dynamics in discrete time**. If
`δ ≤ 1 < δ(1 + ηπ̄)`, `G = (δ(1+ηπ̄))^{1/θ} < 1 + ηπ̄` (the TVC condition) and `π̄ ≤ κ`, then
in every equilibrium `C_0 = (1 + ηκ − G)N_0/η` and `N_t = N_0G^t`, `C_t = C_0G^t`. -/
theorem exercise_13_6_unique {η prof κ δ θ N0 : ℝ} {N C Z r V : ℕ → ℝ}
    (hE : LabEquipDiscreteEqm η prof κ δ θ N0 N C Z r V) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : 0 < θ) (hprof : 0 < prof) (hgrow : 1 < δ * (1 + η * prof))
    (htv : (δ * (1 + η * prof)) ^ (1 / θ) < 1 + η * prof) (hκ : prof ≤ κ) :
    C 0 = (1 + η * κ - (δ * (1 + η * prof)) ^ (1 / θ)) * N0 / η ∧
      ∀ t, N t = N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t ∧
        C t = C 0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t := by
  set G := (δ * (1 + η * prof)) ^ (1 / θ) with hGdef
  set R := 1 + η * prof
  have hent := exercise_13_6_free_entry hE hη hδ hδ1 hθ hgrow
  obtain ⟨hr, hC⟩ := exercise_13_6_rate hE hη hent
  have hV : ∀ t, V t = 1 / η := fun t => by rw [eq_div_iff hη.ne', mul_comm]; exact hent t
  have hG0 : 0 < G := by positivity
  have hR : 0 < R := by positivity
  set b := 1 + η * κ
  have hbR : R ≤ b := by simp only [R, b]; nlinarith
  have hbG : 0 < b - G := by linarith
  have hlaw : ∀ t, N (t + 1) = b * N t - η * C 0 * G ^ t := by
    intro t
    have hz : Z t = κ * N t - C t := by have := hE.resource t; linarith
    rw [hE.law t, hz, hC t]
    simp only [b]
    ring
  have hsol := labEquip_discrete_solution hbG.ne' hlaw
  set D := η * C 0 / (b - G)
  set Ξ := N 0 - D
  have hD : 0 < D := by have := hE.c_pos 0; positivity
  have hprod : ∀ t, ∏ s ∈ Finset.range t, (1 + r (s + 1)) = R ^ t := fun t => by
    rw [Finset.prod_congr rfl (fun s _ => by rw [hr s]), Finset.prod_const, Finset.card_range]
  -- the TVC: `N_t/(ηR^t) = (Ξ/η)(b/R)^t + (D/η)(G/R)^t → 0`
  have hsecond : Tendsto (fun t : ℕ => D / η * (G / R) ^ t) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ G / R)
      (by rw [div_lt_one hR]; exact htv)).const_mul (D / η)
    simpa using this
  have hfirst : Tendsto (fun t : ℕ => Ξ / η * (b / R) ^ t) atTop (𝓝 0) := by
    have h := hE.tvc.sub hsecond
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    rw [hprod t, hV t, hsol t, div_pow, div_pow]
    have : R ^ t ≠ 0 := by positivity
    field_simp
    ring
  have hΞ : Ξ = 0 := by
    have hle : |Ξ / η| ≤ 0 := by
      refine ge_of_tendsto (hfirst.abs.trans (by simp)) (Eventually.of_forall fun t => ?_)
      rw [abs_mul, abs_of_pos (pow_pos (div_pos (by linarith) hR) t)]
      have : 1 ≤ (b / R) ^ t := one_le_pow₀ (by rw [le_div_iff₀ hR]; linarith)
      nlinarith [abs_nonneg (Ξ / η)]
    have h0 : Ξ / η = 0 := abs_nonpos_iff.mp hle
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hη.ne'
  have hN0D : N0 = D := by rw [← hE.init]; simp only [Ξ] at hΞ; linarith
  refine ⟨?_, fun t => ⟨?_, hC t⟩⟩
  · rw [hN0D]; simp only [D]; field_simp
  · rw [hsol t, hΞ, hN0D]
    simp

/-- Acemoglu, Exercise 13.6 (2), MS p. 499: **the discrete balanced path is an equilibrium**:
with `1 ≤ G = (δ(1+ηπ̄))^{1/θ} < min(1 + ηπ̄, 1 + ηκ)`, `r ≡ ηπ̄`, `V ≡ 1/η`, `N_t = N_0G^t`,
`C_t = (1 + ηκ − G)N_t/η`, `Z_t = (G − 1)N_t/η`. -/
theorem exercise_13_6_bgp {η prof κ δ θ N0 : ℝ} (hη : 0 < η) (hprof : 0 < prof) (hN0 : 0 < N0)
    (hδ : 0 < δ) (hG1 : 1 ≤ (δ * (1 + η * prof)) ^ (1 / θ))
    (htv : (δ * (1 + η * prof)) ^ (1 / θ) < 1 + η * prof)
    (hκ : (δ * (1 + η * prof)) ^ (1 / θ) < 1 + η * κ) :
    LabEquipDiscreteEqm η prof κ δ θ N0
      (fun t => N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t)
      (fun t => (1 + η * κ - (δ * (1 + η * prof)) ^ (1 / θ)) / η *
        (N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t))
      (fun t => ((δ * (1 + η * prof)) ^ (1 / θ) - 1) / η *
        (N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t))
      (fun _ => η * prof) (fun _ => 1 / η) := by
  set G := (δ * (1 + η * prof)) ^ (1 / θ)
  have hG : 0 < G := by linarith
  have hR : 0 < 1 + η * prof := by positivity
  refine ⟨by simp, fun t => ?_,
    fun t => mul_nonneg (div_nonneg (by linarith) hη.le) (by positivity), fun t => ?_,
    fun t => ?_, fun _ => hR, fun t => ?_, fun _ => ?_, fun _ => by positivity, fun _ => ?_,
    fun _ => ?_, ?_⟩
  · simp only [pow_succ]; field_simp; ring
  · field_simp; ring
  · have : 0 < 1 + η * κ - G := by linarith
    positivity
  · simp only [pow_succ]; ring
  · field_simp; ring
  · rw [mul_one_div_cancel hη.ne']
  · rw [mul_one_div_cancel hη.ne', sub_self, zero_mul]
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ G / (1 + η * prof))
      (by rw [div_lt_one hR]; exact htv)).const_mul (N0 / η)
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    rw [Finset.prod_const, Finset.card_range, div_pow]
    have : (1 + η * prof) ^ t ≠ 0 := by positivity
    field_simp

end LabEquipmentDiscrete

section LabEquipmentWorld

/-- Acemoglu, Exercise 13.8 (1)–(2), MS p. 499: **a world of closed economies**. Country `j`
(labour `L_j`, R&D productivity `η_j`, R&D cost `ζ_j` per unit, discount rate `ρ_j`) is the
lab-equipment model with R&D productivity `η_j/ζ_j`. Under (13.21) for each country, each
country's equilibrium exists and is unique, and its technology grows at the constant rate
`g_j = ((η_j/ζ_j)βL_j − ρ_j)/θ` from `t = 0`. -/
theorem exercise_13_8_2 {ι : Type*} {β θ : ℝ} {L η ζ ρ N0 : ι → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ : 0 < θ) (hL : ∀ j, 0 < L j) (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j)
    (hρ : ∀ j, 0 < ρ j) (hN0 : ∀ j, 0 < N0 j)
    (h1 : ∀ j, ρ j < η j / ζ j * β * L j) (h2 : ∀ j, (1 - θ) * (η j / ζ j * β * L j) < ρ j) :
    ∀ j, (∃ N C Z r V : ℝ → ℝ,
        labEquipmentEquilibrium β (η j / ζ j) (L j) (ρ j) θ (N0 j) N C Z r V) ∧
      ∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β (η j / ζ j) (L j) (ρ j) θ (N0 j) N C Z r V →
        ∀ t, 0 ≤ t → N t = N0 j * Real.exp (labEquip_gstar β (η j / ζ j) (L j) (ρ j) θ * t) := by
  intro j
  have h := proposition_13_2 hβ0 hβ1 (div_pos (hη j) (hζ j)) (hL j) (hρ j) hθ (hN0 j) (h1 j) (h2 j)
  exact ⟨h.1, fun N C Z r V hE t ht => ((h.2 N C Z r V hE).2 t ht).2.2.1⟩

/-- Acemoglu, Exercise 13.8 (3), MS p. 499: **different growth rates except in knife-edge
cases**: `g_i = g_j` iff `ρ_i − ρ_j = (η_i/ζ_i)βL_i − (η_j/ζ_j)βL_j`, a single hyperplane in
parameter space (for given technologies, a single value of `ρ_i`). -/
theorem exercise_13_8_3 {β θ ηi Li ρi ηj Lj ρj : ℝ} (hθ : 0 < θ) :
    labEquip_gstar β ηi Li ρi θ = labEquip_gstar β ηj Lj ρj θ ↔
      ρi - ρj = ηi * β * Li - ηj * β * Lj := by
  unfold labEquip_gstar
  rw [div_left_inj' hθ.ne']
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 13.8 (4), MS p. 499, the mathematical claim: **arbitrarily small
differences in discount rates give unbounded income differences**. If two countries differ only
in `ρ_i < ρ_j`, then `g_i > g_j`, and the ratio of outputs `Y_i(t)/Y_j(t)` along their
equilibrium paths `N(0)e^{gt}` tends to infinity. -/
theorem exercise_13_8_4 {β θ η L ρi ρj Ni Nj : ℝ} (hβ1 : β < 1) (hL : 0 < L) (hθ : 0 < θ)
    (hNi : 0 < Ni) (hNj : 0 < Nj) (hρ : ρi < ρj) :
    labEquip_gstar β η L ρj θ < labEquip_gstar β η L ρi θ ∧
      Tendsto (fun t => (Ni * Real.exp (labEquip_gstar β η L ρi θ * t) * L / (1 - β)) /
        (Nj * Real.exp (labEquip_gstar β η L ρj θ * t) * L / (1 - β))) atTop atTop := by
  have hlt : labEquip_gstar β η L ρj θ < labEquip_gstar β η L ρi θ := by
    unfold labEquip_gstar
    exact div_lt_div_of_pos_right (by linarith) hθ
  refine ⟨hlt, ?_⟩
  set d := labEquip_gstar β η L ρi θ - labEquip_gstar β η L ρj θ
  have hd : 0 < d := by simp only [d]; linarith
  have h : Tendsto (fun t => Ni / Nj * Real.exp (d * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)).const_mul_atTop
      (by positivity)
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have h1β : 0 < 1 - β := by linarith
  rw [show d * t = labEquip_gstar β η L ρi θ * t - labEquip_gstar β η L ρj θ * t by
    simp only [d]; ring, Real.exp_sub]
  have : 0 < Real.exp (labEquip_gstar β η L ρj θ * t) := Real.exp_pos _
  field_simp

end LabEquipmentWorld

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The lab-equipment model: the Pareto optimum and Proposition 13.3

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.5 (MS pp. 481–483) and Exercises
13.9–13.11 (MS p. 500). With `a = η(1−β)^{−1/β}βL`, the planner's problem is the AK problem
`Ṅ = aN − ηC`; writing `k = N/η` it is AKMM's AK planner `k̇ = ak − C`, so AKMM's `ak_optimal`
and `ak_footnote_24_unique` apply.

* The static problem: `x^S = (1−β)^{−1/β}L` maximises output net of machine costs
  (`varietyPlanner_static`, from AKMM `eq_13_A_16`), `Y^S = (1−β)^{−1/β}NL`, net output
  `Ỹ^S = (1−β)^{−1/β}βNL` (`varietyPlanner_output`); the equilibrium's machine use `x = L` gives
  strictly less net output, `κ < (1−β)^{−1/β}βL` (`varietyPlanner_kappa_lt`).
* (13.22) / Exercise 13.9: the Hamiltonian conditions give `Ċ/C = (a − ρ)/θ` (`equation_13_22`,
  from AKMM `eq_13_19`); `g^S > g*` (`varietyPlanner_gS_gt`).
* Proposition 13.3, **corrected**: with the missing hypothesis `ρ > (1−θ)a` the path
  `N = N(0)e^{g^S t}` is catching-up optimal from every `N(0) > 0` (`proposition_13_3`), and
  the equilibrium is Pareto suboptimal: along the equilibrium technology path the planner can give
  strictly more consumption at every date (`proposition_13_3_suboptimal`).
* Exercise 13.11: the planner's Euler path satisfying the planner's TVC is unique and grows at
  `g^S` from `t = 0` (`exercise_13_11`).
* Exercise 13.10 and the printed Proposition 13.3: if `(1−θ)a > ρ` no Euler path is feasible
  (`exercise_13_10_general`); at `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`, (13.21) holds, so the
  equilibrium exists and satisfies its TVC, but the planner's path does not exist
  (`exercise_13_10`, `proposition_13_3_printed_false`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section VarietyPlanner

/-- Acemoglu, MS p. 482: the planner's AK coefficient `a = η(1−β)^{−1/β}βL`. -/
noncomputable def varietyPlanner_a (β η L : ℝ) : ℝ := η * (1 - β) ^ (-(1 / β)) * β * L

/-- Acemoglu, (13.22), MS p. 482: the planner's growth rate `g^S = (a − ρ)/θ`. -/
noncomputable def varietyPlanner_gS (β η L ρ θ : ℝ) : ℝ := (varietyPlanner_a β η L - ρ) / θ

/-- Acemoglu, MS p. 481: **the planner's static problem**. Output net of machine costs per
variety, `(1−β)⁻¹L^βx^{1−β} − (1−β)x`, is maximised over `x ≥ 0` at `x^S = (1−β)^{−1/β}L`, where
`L^β(x^S)^{−β} = 1 − β`. From AKMM `eq_13_A_16` (`A = 1`, `φ = β`, `ψ = 1−β`). -/
theorem varietyPlanner_static {β L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hx : 0 ≤ x) :
    1 / (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        1 / (1 - β) * L ^ β * ((1 - β) ^ (-(1 / β)) * L) ^ (1 - β) -
          (1 - β) * ((1 - β) ^ (-(1 / β)) * L) ∧
      L ^ β * ((1 - β) ^ (-(1 / β)) * L) ^ (-β) = 1 - β := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.eq_13_A_16 (A := 1) one_pos hβ0 hβ1 h1β hL hx
  rw [labEquip_rpow_neg_inv h1β]
  simpa using h

/-- Acemoglu, MS pp. 481–482: with `x = x^S` for every variety, `Y^S = (1−β)^{−1/β}NL` and net
output `Y^S − (1−β)Nx^S = (1−β)^{−1/β}βNL`. -/
theorem varietyPlanner_output {β N L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    labEquip_output β N ((1 - β) ^ (-(1 / β)) * L) L = (1 - β) ^ (-(1 / β)) * N * L ∧
      labEquip_output β N ((1 - β) ^ (-(1 / β)) * L) L -
          (1 - β) * (N * ((1 - β) ^ (-(1 / β)) * L)) =
        (1 - β) ^ (-(1 / β)) * β * N * L := by
  have h1β : 0 < 1 - β := by linarith
  have hY : labEquip_output β N ((1 - β) ^ (-(1 / β)) * L) L = (1 - β) ^ (-(1 / β)) * N * L := by
    unfold labEquip_output
    rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul h1β.le]
    have e1 : L ^ (1 - β) * L ^ β = L := by
      rw [← Real.rpow_add hL, show 1 - β + β = 1 by ring, Real.rpow_one]
    have e2 : (1 - β) ^ (-(1 / β) * (1 - β)) = (1 - β) ^ (-(1 / β)) * (1 - β) := by
      rw [show -(1 / β) * (1 - β) = -(1 / β) + 1 by field_simp; ring, Real.rpow_add h1β,
        Real.rpow_one]
    rw [e2]
    calc 1 / (1 - β) * (N * ((1 - β) ^ (-(1 / β)) * (1 - β) * L ^ (1 - β))) * L ^ β
        = (1 - β) ^ (-(1 / β)) * N * (L ^ (1 - β) * L ^ β) * ((1 - β) * (1 / (1 - β))) := by
          ring
      _ = (1 - β) ^ (-(1 / β)) * N * L := by
          rw [e1, mul_one_div_cancel h1β.ne', mul_one]
  refine ⟨hY, ?_⟩
  rw [hY]
  ring

/-- Strict tangent inequality for `y^α`, `0 < α < 1`, at `x > 0`, for `y ≥ 0`, `y ≠ x`. -/
theorem varietyPlanner_rpow_tangent_strict {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x)
    (hy : 0 ≤ y) (hne : y ≠ x) : y ^ α < x ^ α + α * x ^ (α - 1) * (y - x) := by
  have hs : y / x - 1 ≠ 0 := by
    intro h
    apply hne
    have : y / x = 1 := by linarith
    rwa [div_eq_one_iff_eq hx.ne'] at this
  have hb := rpow_one_add_lt_one_add_mul_self (s := y / x - 1) (by
    have : 0 ≤ y / x := div_nonneg hy hx.le
    linarith) hs hα0 hα1
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx.le] at hb
  have hxa : 0 < x ^ α := by positivity
  rw [div_lt_iff₀ hxa] at hb
  rw [Real.rpow_sub_one hx.ne']
  have : x ^ α / x * (y - x) = x ^ α * (y / x - 1) := by field_simp
  rw [mul_assoc, this]
  linarith

/-- Acemoglu, MS p. 482: **the equilibrium wastes net output**. Using `x = L` instead of `x^S`,
net output per variety is `κ = β(2−β)L/(1−β)`, strictly below the planner's
`(1−β)^{−1/β}βL`. -/
theorem varietyPlanner_kappa_lt {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    labEquip_kappa β L < (1 - β) ^ (-(1 / β)) * β * L := by
  have h1β : 0 < 1 - β := by linarith
  set xs := (1 - β) ^ (-(1 / β)) * L with hxs
  have hgt1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  have hxpos : 0 < xs := by positivity
  have hne : L ≠ xs := by
    intro h
    have : 1 * L < (1 - β) ^ (-(1 / β)) * L := mul_lt_mul_of_pos_right hgt1 hL
    rw [← hxs] at this
    linarith
  have hfoc := (varietyPlanner_static hβ0 hβ1 hL hL.le).2
  rw [← hxs] at hfoc
  have htan := varietyPlanner_rpow_tangent_strict (α := 1 - β) h1β (by linarith) hxpos hL.le hne
  have hslope : 1 / (1 - β) * L ^ β * ((1 - β) * xs ^ (1 - β - 1)) = 1 - β := by
    rw [show 1 - β - 1 = -β by ring, ← hfoc]
    field_simp
  have hc : 0 < 1 / (1 - β) * L ^ β := by positivity
  have hlt : 1 / (1 - β) * L ^ β * L ^ (1 - β) - (1 - β) * L <
      1 / (1 - β) * L ^ β * xs ^ (1 - β) - (1 - β) * xs := by
    have := mul_lt_mul_of_pos_left htan hc
    nlinarith
  have hL1 : 1 / (1 - β) * L ^ β * L ^ (1 - β) - (1 - β) * L = labEquip_kappa β L := by
    rw [mul_assoc, ← Real.rpow_add hL, show β + (1 - β) = 1 by ring, Real.rpow_one]
    unfold labEquip_kappa
    field_simp
    ring
  have hxs1 : 1 / (1 - β) * L ^ β * xs ^ (1 - β) - (1 - β) * xs =
      (1 - β) ^ (-(1 / β)) * β * L := by
    have h := (varietyPlanner_output (N := 1) hβ0 hβ1 hL).2
    unfold labEquip_output at h
    rw [← hxs] at h
    linear_combination h
  linarith

/-- Acemoglu, (13.22) and Exercise 13.9, MS pp. 482, 500: **the planner's Euler equation**. With
the current-value Hamiltonian `u(C) + μ(aN − ηC)`, the conditions `C^{−θ} = ημ` (at all dates)
and `μ̇ = ρμ − aμ` give `Ċ/C = (a − ρ)/θ`. From AKMM `eq_13_19` with the present-value costate
`λ = e^{−ρt}ημ`. -/
theorem equation_13_22 {a η ρ θ t cdot : ℝ} {C μ : ℝ → ℝ} (hθ : 0 < θ) (hC : 0 < C t)
    (hcd : HasDerivAt C cdot t) (hfoc : ∀ s, C s ^ (-θ) = η * μ s)
    (hcost : HasDerivAt μ (ρ * μ t - a * μ t) t) :
    cdot / C t = (a - ρ) / θ := by
  have hlam : HasDerivAt (fun s => Real.exp (-ρ * s) * (η * μ s))
      (-((Real.exp (-ρ * t) * (η * μ t)) * (a - 0))) t := by
    have h := (((hasDerivAt_id' t).const_mul (-ρ)).exp).mul (hcost.const_mul η)
    convert h using 1
    ring
  have h := AKMM.Growth.eq_13_19 (A := a) (δ := 0) (ρ := ρ) (σ := θ) (n := 0) (c := C)
    (μ := fun s => Real.exp (-ρ * s) * (η * μ s)) hθ hC hcd
    (fun s => by rw [hfoc s]; simp) hlam
  rw [h]
  unfold AKMM.Growth.akG
  ring

/-- Acemoglu, MS pp. 482–483: `g^S > g*`, since `(1−β)^{−1/β} > 1`. -/
theorem varietyPlanner_gS_gt {β η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) : labEquip_gstar β η L ρ θ < varietyPlanner_gS β η L ρ θ := by
  have h1β : 0 < 1 - β := by linarith
  have hgt1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  unfold labEquip_gstar varietyPlanner_gS varietyPlanner_a
  apply div_lt_div_of_pos_right _ hθ
  have : 0 < η * β * L := by positivity
  nlinarith

/-- Acemoglu, Proposition 13.3, MS p. 483, **corrected** (with the planner's boundedness
condition `ρ > (1−θ)a`, `a = η(1−β)^{−1/β}βL`, which the book states only in Exercise 13.10):
from any `N(0) > 0`, the path `N^S(t) = N(0)e^{g^S t}`, `C^S = (a − g^S)N^S/η` is catching-up
optimal against every feasible path (`Ṅ = aN − ηC`, `N ≥ 0`, `C > 0` continuous) for any concave
`u` with `u'(C) = C^{−θ}`; and `g^S > g*`. From AKMM `ak_optimal` with `k = N/η`. -/
theorem proposition_13_3 {β η L ρ θ N0 : ℝ} {u : ℝ → ℝ} {N' C' : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hN0 : 0 < N0)
    (hS : (1 - θ) * varietyPlanner_a β η L < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hN'0 : N' 0 = N0) (hN' : ∀ t, 0 ≤ t → 0 ≤ N' t) (hC' : ∀ t, 0 ≤ t → 0 < C' t)
    (hCc' : ContinuousOn C' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (varietyPlanner_a β η L * N' t - η * C' t) t) :
    labEquip_gstar β η L ρ θ < varietyPlanner_gS β η L ρ θ ∧
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        u ((varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) *
          (N0 / η * Real.exp (varietyPlanner_gS β η L ρ θ * t)))) + ε := by
  refine ⟨varietyPlanner_gS_gt hβ0 hβ1 hη hL hθ, ?_⟩
  set a := varietyPlanner_a β η L
  have hg : AKMM.Growth.akG a 0 ρ θ = varietyPlanner_gS β η L ρ θ := by
    unfold AKMM.Growth.akG varietyPlanner_gS; simp [a]
  have h := AKMM.Growth.ak_optimal (A := a) (δ := 0) (ρ := ρ) (σ := θ) (n := 0) (k0 := N0 / η)
    (u := u) (k' := fun t => N' t / η) (c' := C') hθ (by positivity) (by nlinarith) hconc hu
    (fun t ht => div_nonneg (hN' t ht) hη.le) hC' hCc' (fun t ht => by
      have := (hNd' t ht).div_const η
      convert this using 1
      field_simp
      ring) (by simp [hN'0])
  rw [hg] at h
  simpa using h

/-- Acemoglu, Proposition 13.3, MS p. 483: **the equilibrium is Pareto suboptimal**. Along any
equilibrium of the book's model, `Ṅ = η(κN − C) = aN − ηC'` with
`C' = C + (a/η − κ)N > C`: the planner can follow the same technology path and give the
household strictly more consumption at every date. -/
theorem proposition_13_3_suboptimal {β η L ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hN0 : 0 < N0)
    (hE : labEquipmentEquilibrium β η L ρ θ N0 N C Z r V) :
    ∀ t, 0 ≤ t →
      C t < C t + (varietyPlanner_a β η L / η - labEquip_kappa β L) * N t ∧
      HasDerivAt N (varietyPlanner_a β η L * N t -
        η * (C t + (varietyPlanner_a β η L / η - labEquip_kappa β L) * N t)) t := by
  have hNpos : ∀ t, 0 ≤ t → 0 < N t := by
    have hmono : MonotoneOn N (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hE.ndot t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hE.ndot t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hE.ndot t (interior_subset ht)).deriv]
          exact mul_nonneg hη.le (hE.z_nonneg t (interior_subset ht)))
    intro t ht
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    rw [hE.init] at this
    linarith
  have hgap : 0 < varietyPlanner_a β η L / η - labEquip_kappa β L := by
    have := varietyPlanner_kappa_lt hβ0 hβ1 hL
    unfold varietyPlanner_a
    rw [show η * (1 - β) ^ (-(1 / β)) * β * L / η = (1 - β) ^ (-(1 / β)) * β * L by
      field_simp]
    linarith
  intro t ht
  refine ⟨by nlinarith [hNpos t ht], ?_⟩
  have h := hE.ndot t ht
  have hz : Z t = labEquip_kappa β L * N t - C t := by
    have := hE.resource t ht; linarith
  rw [hz] at h
  convert h using 1
  field_simp
  ring

/-- Acemoglu, Exercise 13.11, MS p. 500: **no transitional dynamics in the optimum**. If the
planner's consumption follows the Euler path `C = C(0)e^{g^S t}`, `C(0) > 0`, the state obeys
`Ṅ = aN − ηC`, and the planner's TVC `e^{−ρt}μ(t)N(t) → 0` holds with `μ = C^{−θ}/η`, then
under `ρ > (1−θ)a`, `C(0) = (a − g^S)N(0)/η` and `N(t) = N(0)e^{g^S t}`. From AKMM
`ak_footnote_24_unique`. -/
theorem exercise_13_11 {β η L ρ θ C0 : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hθ : 0 < θ) (hC0 : 0 < C0)
    (hS : (1 - θ) * varietyPlanner_a β η L < ρ)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (varietyPlanner_a β η L * N t -
      η * (C0 * Real.exp (varietyPlanner_gS β η L ρ θ * t))) t)
    (htvc : Tendsto (fun t => Real.exp (-ρ * t) *
      ((C0 * Real.exp (varietyPlanner_gS β η L ρ θ * t)) ^ (-θ) / η) * N t) atTop (𝓝 0)) :
    C0 = (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) * N 0 / η ∧
      ∀ t, 0 ≤ t → N t = N 0 * Real.exp (varietyPlanner_gS β η L ρ θ * t) := by
  set a := varietyPlanner_a β η L
  set gS := varietyPlanner_gS β η L ρ θ
  have hg : 0 + AKMM.Growth.akG a 0 ρ θ = gS := by
    unfold AKMM.Growth.akG; simp [gS, varietyPlanner_gS, a]
  have hθg : θ * gS = a - ρ := by simp only [gS, varietyPlanner_gS, a]; field_simp
  have h := AKMM.Growth.ak_footnote_24_unique (A := a) (δ := 0) (ρ := ρ) (σ := θ) (n := 0)
    (c0 := C0) (K := fun t => N t / η) hθ hC0 (by nlinarith) (fun t ht => by
      rw [hg]
      have := (hN t ht).div_const η
      convert this using 1
      field_simp
      ring) (by
      refine htvc.congr fun t => ?_
      rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
      have e : Real.exp (-ρ * t) * Real.exp (gS * t * -θ) = Real.exp (-(a - 0) * t) := by
        rw [← Real.exp_add]; congr 1; linear_combination (-t) * hθg
      rw [← e]
      ring)
  rw [hg] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · rw [h1]
    unfold AKMM.Growth.akG
    simp only [gS, varietyPlanner_gS, a]
    ring
  · have := h2 t ht
    field_simp at this
    linarith

/-- Acemoglu, Exercise 13.10, MS p. 500, general form: **if `(1−θ)a > ρ` the planner's Euler
path is infeasible**. Then `g^S > a`, and for every `C(0) > 0` the solution of
`Ṅ = aN − ηC(0)e^{g^S t}` from `N(0) > 0` becomes negative (so the planner's TVC also fails). -/
theorem exercise_13_10_general {a η ρ θ N0 C0 : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hC0 : 0 < C0) (hN0 : 0 ≤ N0) (hviol : ρ < (1 - θ) * a) (h0 : N 0 = N0)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (a * N t - η * (C0 * Real.exp ((a - ρ) / θ * t))) t) :
    ∃ t, 0 ≤ t ∧ N t < 0 := by
  set g := (a - ρ) / θ
  have hga : a < g := by simp only [g]; rw [lt_div_iff₀ hθ]; linarith
  have hsol := labEquip_resource_solution (η := 1) (κ := a) (g := g) (c0 := η * C0) ρ θ
    (by linarith) (N := N) (fun t ht => by
      convert hN t ht using 1; ring)
  set d := g - a
  have hd : 0 < d := by simp only [d]; linarith
  set D := η * C0 / d
  have hD : 0 < D := by positivity
  set t := N0 / (D * d) + 1
  have ht : 0 ≤ t := by positivity
  refine ⟨t, ht, ?_⟩
  rw [hsol t ht, h0]
  have e1 : 1 * a - g = -d := by simp only [d]; ring
  rw [e1, show η * C0 / -d = -D by rw [div_neg]]
  have he : Real.exp (g * t) = Real.exp (d * t) * Real.exp (1 * a * t) := by
    rw [← Real.exp_add]; congr 1; simp only [d]; ring
  rw [he]
  have hpos := Real.exp_pos (1 * a * t)
  have hlin : d * t + 1 ≤ Real.exp (d * t) := Real.add_one_le_exp _
  have hkey : N0 + D < D * Real.exp (d * t) := by
    have : D * (d * t + 1) ≤ D * Real.exp (d * t) := mul_le_mul_of_nonneg_left hlin hD.le
    have hDt : D * (d * t) = N0 + D * d := by simp only [t]; field_simp
    nlinarith [mul_pos hD hd]
  have := mul_lt_mul_of_pos_right hkey hpos
  nlinarith

/-- The parameters of Exercise 13.10: `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`; then `a = 2`. -/
theorem varietyPlanner_ex_13_10_a : varietyPlanner_a (1 / 2) 1 1 = 2 := by
  unfold varietyPlanner_a
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show -(1 / (1 / 2 : ℝ)) = ((-2 : ℤ) : ℝ) by
    norm_num, Real.rpow_intCast]
  norm_num

/-- Acemoglu, Exercise 13.10, MS p. 500: **the equilibrium satisfies its TVC while the planner's
solution does not exist**. At `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`, (13.21) holds
(`ηβL = 1/2 > 2/5`, `(1−θ)ηβL = 1/4 < 2/5`), so by Proposition 13.2 the equilibrium exists
from any `N(0) > 0` (and its TVC holds by definition); but `(1−θ)a = 1 > 2/5`, so every planner
Euler path from `N(0)` turns negative. -/
theorem exercise_13_10 {N0 : ℝ} (hN0 : 0 < N0) :
    (2 / 5 : ℝ) < 1 * (1 / 2) * 1 ∧ (1 - 1 / 2) * (1 * (1 / 2) * 1) < (2 / 5 : ℝ) ∧
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium (1 / 2) 1 1 (2 / 5) (1 / 2) N0 N C Z r V) ∧
    (2 / 5 : ℝ) < (1 - 1 / 2) * varietyPlanner_a (1 / 2) 1 1 ∧
    ∀ C0 : ℝ, 0 < C0 → ∀ N : ℝ → ℝ, N 0 = N0 →
      (∀ t, 0 ≤ t → HasDerivAt N (varietyPlanner_a (1 / 2) 1 1 * N t -
        1 * (C0 * Real.exp (varietyPlanner_gS (1 / 2) 1 1 (2 / 5) (1 / 2) * t))) t) →
      ∃ t, 0 ≤ t ∧ N t < 0 := by
  have h1 : (2 / 5 : ℝ) < 1 * (1 / 2) * 1 := by norm_num
  have h2 : (1 - 1 / 2) * (1 * (1 / 2) * 1) < (2 / 5 : ℝ) := by norm_num
  refine ⟨h1, h2, (proposition_13_2 (by norm_num) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) hN0 h1 h2).1, by rw [varietyPlanner_ex_13_10_a]; norm_num, ?_⟩
  intro C0 hC0 N h0 hN
  exact exercise_13_10_general (a := varietyPlanner_a (1 / 2) 1 1) one_pos (by norm_num) hC0
    hN0.le (by rw [varietyPlanner_ex_13_10_a]; norm_num) h0 (fun t ht => hN t ht)

/-- Acemoglu, Proposition 13.3, MS p. 483, **as printed, false**: under (13.21) alone the book
claims that from any `N(0) > 0` the optimum grows at the constant rate `g^S`. At the parameters
of Exercise 13.10 (which satisfy (13.21)) no path with `C = C(0)e^{g^S t}`, `C(0) > 0`,
`Ṅ = aN − ηC` and `N ≥ 0` exists from `N(0) = 1`. -/
theorem proposition_13_3_printed_false :
    ¬ ∃ (C0 : ℝ) (N : ℝ → ℝ), 0 < C0 ∧ N 0 = 1 ∧ (∀ t, 0 ≤ t → 0 ≤ N t) ∧
      ∀ t, 0 ≤ t → HasDerivAt N (varietyPlanner_a (1 / 2) 1 1 * N t -
        1 * (C0 * Real.exp (varietyPlanner_gS (1 / 2) 1 1 (2 / 5) (1 / 2) * t))) t := by
  rintro ⟨C0, N, hC0, h0, hnn, hN⟩
  obtain ⟨t, ht, hneg⟩ := (exercise_13_10 one_pos).2.2.2.2 C0 hC0 N h0 hN
  linarith [hnn t ht]

end VarietyPlanner

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The lab-equipment model: policy

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.6 (MS pp. 483–485) and Exercises
13.12–13.15 (MS pp. 500–501). Every policy equilibrium is an instance of the general
`LabEquipEquilibrium` (entry cost `c_R`, profit `π̄`, net output per variety `κ`), so its
existence, uniqueness and constant growth come from `labEquip_equilibrium_unique`.

* Competition policy: with a fringe of cost `γψ`, `γ < 1/(1−β)`, the limit price `γψ` is the
  monopolist's best price below the fringe's cost (13.23) (`equation_13_23`); with
  `γ ≥ 1/(1−β)` the fringe is no threat (`equation_13_23_no_threat`); profit per unit
  `(γ−1)(1−β) < β` (`varietyPolicy_unit_profit`); total profit
  `π̂ = (γ−1)γ^{−1/β}(1−β)^{−(1−β)/β}L < βL` (`varietyPolicy_profit_formula`,
  `varietyPolicy_profit_lt`); hence `ĝ < g*` (`varietyPolicy_ghat_lt`).
* Exercise 13.15 (1)–(2): the limit-price equilibrium exists, is unique and grows at `ĝ`
  (`exercise_13_15_1`); welfare along a balanced path (`varietyPolicy_bgp_welfare`,
  `exercise_13_15_2`).
* Exercise 13.12: a research subsidy `s` attains `g^S` iff `s = 1 − (1−β)^{1/β}`, but not the
  optimal consumption level (`exercise_13_12_1`); a machine subsidy `β` gives the planner's
  machine use and net output (`exercise_13_12_2_static`) and its equilibrium is the planner's
  optimum (`exercise_13_12_2`); so combining the two cannot do better (`exercise_13_12_3`).
* Exercise 13.13: a profit tax `τ` (rebated) gives `g(τ) = (η(1−τ)βL − ρ)/θ`, decreasing in `τ`
  (`exercise_13_13_1`); relative income of two economies is `e^{(g(τ)−g(τ'))t}`
  (`exercise_13_13_2`).
* Exercise 13.14 (1)–(2): with Poisson patent expiry `ι`, `V = βL/(r+ι)` (from AKMM
  `quality_value`), `r* = ηβL − ι`, growth `(ηβL − ι − ρ)/θ` falls with `ι` and is maximised at
  `ι = 0`; the expired machines sell at `1−β` in quantity `(1−β)^{−1/β}L`; on a balanced path the
  expired share is `ι/(g+ι)` (`exercise_13_14`, `exercise_13_14_share`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section VarietyPolicy

/-- Acemoglu, (13.23), MS p. 484: **the limit price**. If the fringe's cost is `γψ` with
`γ < 1/(1−β)`, then among prices `0 < p ≤ γψ` (above `γψ` the fringe takes the market) the
monopolist's profit `(p − ψ)p^{−1/β}L` is maximised at `p = γψ`. -/
theorem equation_13_23 {β L ψ γ p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hψ : 0 < ψ)
    (hγ0 : 0 < γ) (hγ : γ < 1 / (1 - β)) (hp : 0 < p) (hpγ : p ≤ γ * ψ) :
    (p - ψ) * (p ^ (-(1 / β)) * L) ≤ (γ * ψ - ψ) * ((γ * ψ) ^ (-(1 / β)) * L) := by
  have h1β : 0 < 1 - β := by linarith
  have hpg : 0 < γ * ψ := by positivity
  set x := p ^ (-(1 / β)) * L
  set xh := (γ * ψ) ^ (-(1 / β)) * L
  have hx : 0 < x := by positivity
  have hxh : 0 < xh := by positivity
  have hxx : xh ≤ x := by
    have : (γ * ψ) ^ (-(1 / β)) ≤ p ^ (-(1 / β)) :=
      Real.rpow_le_rpow_of_nonpos hp hpγ (neg_nonpos.mpr (by positivity))
    exact mul_le_mul_of_nonneg_right this hL.le
  obtain ⟨d1, r1⟩ := labEquip_demand_revenue hβ0 hL hp
  obtain ⟨d2, r2⟩ := labEquip_demand_revenue hβ0 hL hpg
  have htan := AKMM.Growth.istc_rpow_tangent (α := 1 - β) h1β (by linarith) hxh hx.le
  rw [show 1 - β - 1 = -β by ring] at htan
  have hLb : 0 < L ^ β := by positivity
  have h1 := mul_le_mul_of_nonneg_left htan hLb.le
  have hslope : (1 - β) * γ < 1 := by rw [lt_div_iff₀ h1β] at hγ; linarith
  have e : L ^ β * (xh ^ (1 - β) + (1 - β) * xh ^ (-β) * (x - xh)) =
      L ^ β * xh ^ (1 - β) + (1 - β) * (γ * ψ) * (x - xh) := by
    rw [← d2]; ring
  rw [e] at h1
  have h2 : ((1 - β) * (γ * ψ) - ψ) * (x - xh) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  nlinarith

/-- Acemoglu, MS p. 484: **with `γ ≥ 1/(1−β)` the fringe is no threat**: the unconstrained
monopoly price `ψ/(1−β)` is at most `γψ`, and it maximises profit over all prices
(`exercise_13_2`). -/
theorem equation_13_23_no_threat {β L ψ γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hψ : 0 < ψ) (hγ : 1 / (1 - β) ≤ γ) :
    ψ / (1 - β) ≤ γ * ψ ∧ ∀ p, 0 < p →
      (p - ψ) * (p ^ (-(1 / β)) * L) ≤ (ψ / (1 - β) - ψ) * ((ψ / (1 - β)) ^ (-(1 / β)) * L) := by
  refine ⟨?_, fun p hp => exercise_13_2 hβ0 hβ1 hL hψ hp⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hγ hψ.le

/-- Acemoglu, MS p. 484: with `ψ = 1−β`, the profit per unit at the limit price,
`(γ − 1)(1−β)`, is below the monopoly per-unit profit `β` iff `γ < 1/(1−β)`. -/
theorem varietyPolicy_unit_profit {β γ : ℝ} (hβ1 : β < 1) :
    (γ - 1) * (1 - β) < β ↔ γ < 1 / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  rw [lt_div_iff₀ h1β]
  constructor <;> intro h <;> nlinarith

/-- The limit-price quantity `x̂ = (γ(1−β))^{−1/β}L` and profit `π̂ = (γ−1)(1−β)x̂`. -/
noncomputable def varietyPolicy_profit (β γ L : ℝ) : ℝ :=
  (γ - 1) * (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L)

/-- Acemoglu, MS p. 484: `π̂ = (γ − 1)γ^{−1/β}(1−β)^{−(1−β)/β}L`, the form in the book's `ĝ`. -/
theorem varietyPolicy_profit_formula {β γ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) :
    varietyPolicy_profit β γ L = (γ - 1) * γ ^ (-(1 / β)) * (1 - β) ^ (-((1 - β) / β)) * L := by
  have h1β : 0 < 1 - β := by linarith
  unfold varietyPolicy_profit
  rw [Real.mul_rpow hγ.le h1β.le]
  have : (1 - β) * (1 - β) ^ (-(1 / β)) = (1 - β) ^ (-((1 - β) / β)) := by
    rw [show -((1 - β) / β) = 1 + -(1 / β) by field_simp; ring, Real.rpow_add h1β,
      Real.rpow_one]
  rw [← this]
  ring

/-- Acemoglu, MS p. 484: for `γ ≠ 1/(1−β)` (in particular `1 < γ < 1/(1−β)`), the
limit-price profit is strictly below the monopoly profit: `π̂ < βL`. -/
theorem varietyPolicy_profit_lt {β γ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hγ0 : 0 < γ) (hγ : γ * (1 - β) ≠ 1) : varietyPolicy_profit β γ L < β * L := by
  have h1β : 0 < 1 - β := by linarith
  have hp : 0 < γ * (1 - β) := by positivity
  set xh := (γ * (1 - β)) ^ (-(1 / β)) * L
  have hxh : 0 < xh := by positivity
  have hne : xh ≠ L := by
    intro h
    have h1 : (γ * (1 - β)) ^ (-(1 / β)) = 1 := by
      have : (γ * (1 - β)) ^ (-(1 / β)) * L = 1 * L := by rw [one_mul]; exact h
      exact mul_right_cancel₀ hL.ne' this
    have h2 := congrArg (fun y => y ^ (-β)) h1
    simp only [Real.one_rpow] at h2
    rw [← Real.rpow_mul hp.le, show -(1 / β) * -β = 1 by field_simp, Real.rpow_one] at h2
    exact hγ h2
  obtain ⟨d2, r2⟩ := labEquip_demand_revenue hβ0 hL hp
  have htan := varietyPlanner_rpow_tangent_strict (α := 1 - β) h1β (by linarith) hL hxh.le hne
  rw [show 1 - β - 1 = -β by ring] at htan
  have hLb : 0 < L ^ β := by positivity
  have h1 := mul_lt_mul_of_pos_left htan hLb
  have e1 : L ^ β * L ^ (1 - β) = L := by
    rw [← Real.rpow_add hL, show β + (1 - β) = 1 by ring, Real.rpow_one]
  have e2 : L ^ β * L ^ (-β) = 1 := by
    rw [← Real.rpow_add hL, show β + -β = 0 by ring, Real.rpow_zero]
  have e : L ^ β * (L ^ (1 - β) + (1 - β) * L ^ (-β) * (xh - L)) = L + (1 - β) * (xh - L) := by
    linear_combination (1 : ℝ) * e1 + ((1 - β) * (xh - L)) * e2
  rw [e] at h1
  unfold varietyPolicy_profit
  have : (γ - 1) * (1 - β) * xh = γ * (1 - β) * xh - (1 - β) * xh := by ring
  rw [this, r2]
  nlinarith

/-- Acemoglu, MS pp. 484–485: the growth rate with the limit price,
`ĝ = (ηπ̂ − ρ)/θ`, is below `g* = (ηβL − ρ)/θ`. -/
theorem varietyPolicy_ghat_lt {β η γ L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ : γ * (1 - β) ≠ 1) :
    (η * varietyPolicy_profit β γ L - ρ) / θ < labEquip_gstar β η L ρ θ := by
  unfold labEquip_gstar
  apply div_lt_div_of_pos_right _ hθ
  have := varietyPolicy_profit_lt hβ0 hβ1 hL hγ0 hγ
  nlinarith

/-- Net output per variety with the limit price: `κ̂ = (1−β)⁻¹L^βx̂^{1−β} − (1−β)x̂`. -/
noncomputable def varietyPolicy_kappa (β γ L : ℝ) : ℝ :=
  1 / (1 - β) * L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) -
    (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L)

/-- Profits do not exceed net output: `π̂ ≤ κ̂` (the difference is the wage bill per variety). -/
theorem varietyPolicy_profit_le_kappa {β γ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hγ0 : 0 < γ) : varietyPolicy_profit β γ L ≤ varietyPolicy_kappa β γ L := by
  have h1β : 0 < 1 - β := by linarith
  have hp : 0 < γ * (1 - β) := by positivity
  obtain ⟨_, r2⟩ := labEquip_demand_revenue hβ0 hL hp
  unfold varietyPolicy_profit varietyPolicy_kappa
  have hR : 0 ≤ L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) := by positivity
  have : (γ - 1) * (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L) =
      L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) -
        (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L) := by rw [← r2]; ring
  rw [this]
  have h2 : L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) ≤
      1 / (1 - β) * L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) := by
    rw [mul_assoc]
    have : 1 ≤ 1 / (1 - β) := by rw [le_div_iff₀ h1β]; linarith
    nlinarith
  linarith

/-- Acemoglu, Exercise 13.15 (1), MS p. 501: **the equilibrium with the limit price**. With
`0 < γ`, `γ(1−β) ≠ 1`, `ρ < ηπ̂` and `(1−θ)ηπ̂ < ρ`, the equilibrium (profit `π̂`, net output
`κ̂`) exists from any `N(0) > 0`, is unique, and grows at `ĝ = (ηπ̂ − ρ)/θ` from `t = 0`. -/
theorem exercise_13_15_1 {β η γ L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hγ0 : 0 < γ) (hN0 : 0 < N0)
    (hπ : 0 < varietyPolicy_profit β γ L)
    (h1 : ρ < η * varietyPolicy_profit β γ L)
    (h2 : (1 - θ) * (η * varietyPolicy_profit β γ L) < ρ) :
    (∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPolicy_profit β γ L)
      (varietyPolicy_kappa β γ L) ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPolicy_profit β γ L)
      (varietyPolicy_kappa β γ L) ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = η * varietyPolicy_profit β γ L ∧
        N t = N0 * Real.exp ((η * varietyPolicy_profit β γ L - ρ) / θ * t) := by
  have hrs : labEquip_rstar η 1 (varietyPolicy_profit β γ L) = η * varietyPolicy_profit β γ L :=
    by unfold labEquip_rstar; ring
  have hg : labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ =
      (η * varietyPolicy_profit β γ L - ρ) / θ := by unfold labEquip_g; rw [hrs]
  have hκ := varietyPolicy_profit_le_kappa hβ0 hβ1 hL hγ0
  have h := labEquip_equilibrium_unique (κ := varietyPolicy_kappa β γ L) hη one_pos hπ hρ hθ hN0
    (by linarith) (by rw [hg, hrs, div_lt_iff₀ hθ]; linarith) (by rw [hrs]; nlinarith)
  refine ⟨h.1, fun N C Z r V hE t ht => ?_⟩
  obtain ⟨_, hp⟩ := h.2 N C Z r V hE
  have := hp t ht
  rw [hrs, hg] at this
  exact ⟨this.1, this.2.2.1⟩

/-- Acemoglu, Exercise 13.15 (2), MS p. 501: **welfare along a balanced path**. With CRRA
utility (`θ ≠ 1`), `C(t) = C(0)e^{gt}`, `C(0) > 0`, `ρ > 0` and `ρ > (1−θ)g`,
`∫_0^∞ e^{−ρt}u(C) = (C(0)^{1−θ}/(ρ − (1−θ)g) − 1/ρ)/(1−θ)`. -/
theorem varietyPolicy_bgp_welfare {θ ρ g c0 : ℝ} (hθ1 : θ ≠ 1) (hρ : 0 < ρ) (hc0 : 0 < c0)
    (hk : (1 - θ) * g < ρ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t))) atTop
      (𝓝 ((c0 ^ (1 - θ) / (ρ - (1 - θ) * g) - 1 / ρ) / (1 - θ))) := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  set k := ρ - (1 - θ) * g with hkdef
  have hk0 : 0 < k := by simp only [hkdef]; linarith
  set F := fun t => (-(c0 ^ (1 - θ) * Real.exp (-k * t)) / k + Real.exp (-ρ * t) / ρ) / (1 - θ)
  have hF : ∀ t, HasDerivAt F (Real.exp (-ρ * t) *
      AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t))) t := fun t => by
    have h1 := ((((hasDerivAt_id' t).const_mul (-k)).exp.const_mul (c0 ^ (1 - θ))).neg.div_const
      k).add (((hasDerivAt_id' t).const_mul (-ρ)).exp.div_const ρ)
    have h2 := h1.div_const (1 - θ)
    have e : Real.exp (-ρ * t) * Real.exp (g * t * (1 - θ)) = Real.exp (-k * t) := by
      rw [← Real.exp_add]; congr 1; simp only [hkdef]; ring
    have hie : Real.exp (-ρ * t) * AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t)) =
        (c0 ^ (1 - θ) * Real.exp (-k * t) - Real.exp (-ρ * t)) / (1 - θ) := by
      unfold AKMM.ContinuousTime.crraUtility
      rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, ← e]
      ring
    convert h2 using 1
    rw [hie]
    field_simp
    ring
  have hint : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
      AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t)) = F T - F 0 := fun T =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by
        unfold AKMM.ContinuousTime.crraUtility
        exact (Continuous.mul (by fun_prop) ((Continuous.rpow_const (by fun_prop) fun _ =>
          Or.inl (by positivity)).sub continuous_const |>.div_const _))) _ _)
  simp only [hint]
  have hFT : Tendsto F atTop (𝓝 ((-(c0 ^ (1 - θ) * 0) / k + 0 / ρ) / (1 - θ))) := by
    have e1 : Tendsto (fun t => Real.exp (-k * t)) atTop (𝓝 0) := by
      have := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := 1) (b := -k) one_pos).mpr
        (by linarith)
      simpa using this
    have e2 : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) := by
      have := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := 1) (b := -ρ) one_pos).mpr
        (by linarith)
      simpa using this
    exact (((e1.const_mul (c0 ^ (1 - θ))).neg.div_const k).add (e2.div_const ρ)).div_const _
  convert hFT.sub_const (F 0) using 2
  simp only [F, mul_zero, Real.exp_zero, mul_one, neg_zero, zero_div, add_zero]
  field_simp
  ring

/-- Acemoglu, Exercise 13.15 (2), MS p. 501: **welfare with the limit price**. Under the
hypotheses of `exercise_13_15_1` (and `θ ≠ 1`), equilibrium welfare from `N(0)` is
`(Ĉ(0)^{1−θ}/(ρ − (1−θ)ĝ) − 1/ρ)/(1−θ)` with `Ĉ(0) = (κ̂ − ĝ/η)N(0)`. -/
theorem exercise_13_15_2 {β η γ L ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hγ0 : 0 < γ)
    (hπ : 0 < varietyPolicy_profit β γ L)
    (h1 : ρ < η * varietyPolicy_profit β γ L)
    (h2 : (1 - θ) * (η * varietyPolicy_profit β γ L) < ρ)
    (hE : LabEquipEquilibrium η 1 (varietyPolicy_profit β γ L) (varietyPolicy_kappa β γ L) ρ θ
      N0 N C Z r V) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        AKMM.ContinuousTime.crraUtility θ (C t)) atTop
      (𝓝 ((((varietyPolicy_kappa β γ L - labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ / η) *
        N0) ^ (1 - θ) / (ρ - (1 - θ) * labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ) -
          1 / ρ) / (1 - θ))) := by
  have hrs : labEquip_rstar η 1 (varietyPolicy_profit β γ L) = η * varietyPolicy_profit β γ L :=
    by unfold labEquip_rstar; ring
  have hg : labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ =
      (η * varietyPolicy_profit β γ L - ρ) / θ := by unfold labEquip_g; rw [hrs]
  have hκ := varietyPolicy_profit_le_kappa hβ0 hβ1 hL hγ0
  have hgr : labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ <
      labEquip_rstar η 1 (varietyPolicy_profit β γ L) := by
    rw [hg, hrs, div_lt_iff₀ hθ]; linarith
  have hent := exercise_13_4 hE hη hρ hθ hπ (by linarith)
  obtain ⟨hC0, hpath⟩ := labEquip_path_of_entry hE hη one_pos hent hgr (by rw [hrs]; nlinarith)
  have hk : (1 - θ) * labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ < ρ := by
    rw [hg]
    rw [show (1 - θ) * ((η * varietyPolicy_profit β γ L - ρ) / θ) =
      ((1 - θ) * (η * varietyPolicy_profit β γ L - ρ)) / θ by ring, div_lt_iff₀ hθ]
    nlinarith
  have hW := varietyPolicy_bgp_welfare hθ1 hρ (hE.c_pos 0 le_rfl) hk
  rw [← hC0]
  refine hW.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  rw [(hpath t ht.1).1]

/-- Acemoglu, Exercise 13.12 (1), MS p. 500: **research subsidies**. With a subsidy `s < 1` to
R&D (entry cost `c_R = 1 − s`), the equilibrium growth rate `(ηβL/(1−s) − ρ)/θ` equals `g^S`
iff `s = 1 − (1−β)^{1/β}`; at that subsidy, on the balanced path the consumption level
`(κ − g^S/η)N(0)` is strictly below the planner's `(a − g^S)N(0)/η` (machines are still used at
`x = L`), so the optimum is not replicated. -/
theorem exercise_13_12_1 {β η L ρ θ s N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (hs : s < 1) (hN0 : 0 < N0) :
    (labEquip_g η (1 - s) (β * L) ρ θ = varietyPlanner_gS β η L ρ θ ↔
      s = 1 - (1 - β) ^ (1 / β)) ∧
    (labEquip_kappa β L - varietyPlanner_gS β η L ρ θ / η) * N0 <
      (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) * N0 / η := by
  have h1β : 0 < 1 - β := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hq : 0 < (1 - β) ^ (1 / β) := by positivity
  have hinv : (1 - β) ^ (-(1 / β)) = 1 / (1 - β) ^ (1 / β) := by
    rw [Real.rpow_neg h1β.le, inv_eq_one_div]
  constructor
  · unfold labEquip_g labEquip_rstar varietyPlanner_gS varietyPlanner_a
    rw [hinv]
    constructor
    · intro h
      have h' := (div_left_inj' hθ.ne').mp h
      have hpos : 0 < η * β * L := by positivity
      have h'' : η * β * L * (1 - β) ^ (1 / β) = η * β * L * (1 - s) := by
        field_simp at h'
        linarith
      have := mul_left_cancel₀ hpos.ne' h''
      linarith
    · intro h
      rw [show 1 - s = (1 - β) ^ (1 / β) by linarith]
      field_simp
  · have hlt := varietyPlanner_kappa_lt hβ0 hβ1 hL
    have : labEquip_kappa β L - varietyPlanner_gS β η L ρ θ / η <
        (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) / η := by
      unfold varietyPlanner_a
      rw [sub_div, show η * (1 - β) ^ (-(1 / β)) * β * L / η = (1 - β) ^ (-(1 / β)) * β * L by
        field_simp]
      linarith
    calc (labEquip_kappa β L - varietyPlanner_gS β η L ρ θ / η) * N0
        < (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) / η * N0 :=
          mul_lt_mul_of_pos_right this hN0
      _ = (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) * N0 / η := by ring

/-- Acemoglu, Exercise 13.12 (2), MS p. 500: **a machine subsidy, static part**. If final-good
producers pay `(1−s)p` per machine, demand is `x = ((1−s)p)^{−1/β}L` and the monopolist's
profit is `(1−s)^{−1/β}` times the unsubsidised one, so the price is still `ψ/(1−β)`; with
`s = β` and `ψ = 1−β`, `x = (1−β)^{−1/β}L = x^S`, profit is `β(1−β)^{−1/β}L = a/η`, and net
output per variety (output less machine costs) is also `a/η`. -/
theorem exercise_13_12_2_static {β η L ψ s p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hψ : 0 < ψ) (hs : s < 1) (hp : 0 < p) :
    (p - ψ) * (((1 - s) * p) ^ (-(1 / β)) * L) ≤
        (ψ / (1 - β) - ψ) * (((1 - s) * (ψ / (1 - β))) ^ (-(1 / β)) * L) ∧
      ((1 - β) * 1) ^ (-(1 / β)) * L = (1 - β) ^ (-(1 / β)) * L ∧
      (1 - (1 - β)) * ((1 - β) ^ (-(1 / β)) * L) = varietyPlanner_a β η L / η ∧
      labEquip_output β 1 ((1 - β) ^ (-(1 / β)) * L) L - (1 - β) * (1 * ((1 - β) ^ (-(1 / β)) * L))
        = varietyPlanner_a β η L / η := by
  have h1β : 0 < 1 - β := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hps : 0 < ψ / (1 - β) := by positivity
  have hmono := exercise_13_2 hβ0 hβ1 hL hψ hp
  have hsc : 0 < (1 - s) ^ (-(1 / β)) := by positivity
  have ha : varietyPlanner_a β η L / η = (1 - β) ^ (-(1 / β)) * β * L := by
    unfold varietyPlanner_a; field_simp
  refine ⟨?_, by rw [mul_one], by rw [ha]; ring, ?_⟩
  · rw [Real.mul_rpow h1s.le hp.le, Real.mul_rpow h1s.le hps.le]
    have := mul_le_mul_of_nonneg_left hmono hsc.le
    nlinarith
  · rw [ha]
    have := (varietyPlanner_output (N := 1) hβ0 hβ1 hL).2
    linarith

/-- Acemoglu, Exercise 13.12 (2), MS p. 500: **the machine-subsidy equilibrium is the optimum**.
With the subsidy `β` (financed lump-sum), profit and net output per variety are both `a/η`; if
`ρ < a` and `(1−θ)a < ρ`, the equilibrium exists from any `N(0) > 0`, is unique, and follows
the planner's path: `N = N(0)e^{g^S t}`, `C = (a − g^S)(N(0)/η)e^{g^S t}`. -/
theorem exercise_13_12_2 {β η L ρ θ N0 : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hN0 : 0 < N0) (h1 : ρ < varietyPlanner_a β η L)
    (h2 : (1 - θ) * varietyPlanner_a β η L < ρ) :
    (∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPlanner_a β η L / η)
      (varietyPlanner_a β η L / η) ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPlanner_a β η L / η)
      (varietyPlanner_a β η L / η) ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → N t = N0 * Real.exp (varietyPlanner_gS β η L ρ θ * t) ∧
        C t = (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) *
          (N0 / η * Real.exp (varietyPlanner_gS β η L ρ θ * t)) := by
  set a := varietyPlanner_a β η L
  have ha : 0 < a := by linarith
  have hrs : labEquip_rstar η 1 (a / η) = a := by unfold labEquip_rstar; field_simp
  have hg : labEquip_g η 1 (a / η) ρ θ = varietyPlanner_gS β η L ρ θ := by
    unfold labEquip_g varietyPlanner_gS; rw [hrs]
  have hgr : varietyPlanner_gS β η L ρ θ < a := by
    unfold varietyPlanner_gS; rw [div_lt_iff₀ hθ]; linarith
  have h := labEquip_equilibrium_unique (κ := a / η) (prof := a / η) hη one_pos (by positivity)
    hρ hθ hN0
    (by rw [mul_one, mul_div_cancel₀ _ hη.ne']; exact h1) (by rw [hg, hrs]; exact hgr)
    (by rw [hrs, mul_div_cancel₀ _ hη.ne'])
  refine ⟨h.1, fun N C Z r V hE t ht => ?_⟩
  obtain ⟨hC0, hp⟩ := h.2 N C Z r V hE
  rw [hg] at hC0 hp
  refine ⟨(hp t ht).2.2.1, ?_⟩
  rw [(hp t ht).2.2.2.1, hC0]
  field_simp

/-- Acemoglu, Exercise 13.12 (3), MS p. 500: **adding research subsidies cannot improve on the
machine subsidy**: the machine-subsidy equilibrium consumption path is catching-up optimal
against every feasible path of the planner's problem (Proposition 13.3, corrected). -/
theorem exercise_13_12_3 {β η L ρ θ N0 : ℝ} {u : ℝ → ℝ} {N C Z r V N' C' : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0)
    (h1 : ρ < varietyPlanner_a β η L) (h2 : (1 - θ) * varietyPlanner_a β η L < ρ)
    (hE : LabEquipEquilibrium η 1 (varietyPlanner_a β η L / η) (varietyPlanner_a β η L / η) ρ θ
      N0 N C Z r V)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hN'0 : N' 0 = N0) (hN' : ∀ t, 0 ≤ t → 0 ≤ N' t) (hC' : ∀ t, 0 ≤ t → 0 < C' t)
    (hCc' : ContinuousOn C' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (varietyPlanner_a β η L * N' t - η * C' t) t) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C t)) + ε := by
  have hopt := (proposition_13_3 hβ0 hβ1 hη hL hθ hN0 h2 hconc hu hN'0 hN' hC' hCc' hNd').2
  have hpath := (exercise_13_12_2 hη hρ hθ hN0 h1 h2).2 N C Z r V hE
  intro ε hε
  filter_upwards [hopt ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  refine hT.trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT0] at ht
  rw [(hpath t ht.1).2]

/-- Acemoglu, Exercise 13.13 (1), MS p. 500: **a profit tax**. With corporate profits taxed at
`0 ≤ τ < 1` (revenue rebated lump-sum, so the resource constraint is unchanged), the equilibrium
from any `N(0) > 0` exists, is unique and grows at `g(τ) = (η(1−τ)βL − ρ)/θ` from `t = 0`,
provided `ρ < η(1−τ)βL` and `(1−θ)η(1−τ)βL < ρ`; and `g(τ)` is strictly decreasing in `τ`. -/
theorem exercise_13_13_1 {β η L ρ θ τ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hN0 : 0 < N0)
    (h1 : ρ < η * ((1 - τ) * (β * L))) (h2 : (1 - θ) * (η * ((1 - τ) * (β * L))) < ρ) :
    ((∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 ((1 - τ) * (β * L)) (labEquip_kappa β L) ρ θ
      N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 ((1 - τ) * (β * L)) (labEquip_kappa β L) ρ θ
      N0 N C Z r V → ∀ t, 0 ≤ t →
        N t = N0 * Real.exp ((η * ((1 - τ) * (β * L)) - ρ) / θ * t)) ∧
    ∀ τ', τ < τ' → (η * ((1 - τ') * (β * L)) - ρ) / θ < (η * ((1 - τ) * (β * L)) - ρ) / θ := by
  have h1τ : 0 < 1 - τ := by linarith
  have hbL : 0 < β * L := by positivity
  have hrs : labEquip_rstar η 1 ((1 - τ) * (β * L)) = η * ((1 - τ) * (β * L)) := by
    unfold labEquip_rstar; ring
  have hg : labEquip_g η 1 ((1 - τ) * (β * L)) ρ θ = (η * ((1 - τ) * (β * L)) - ρ) / θ := by
    unfold labEquip_g; rw [hrs]
  have hκ := labEquip_profit_lt_kappa hβ0 hβ1 hL
  have hτκ : (1 - τ) * (β * L) ≤ labEquip_kappa β L := by nlinarith
  have h := labEquip_equilibrium_unique (κ := labEquip_kappa β L) (prof := (1 - τ) * (β * L)) hη
    one_pos (by positivity) hρ hθ hN0 (by linarith) (by rw [hg, hrs, div_lt_iff₀ hθ]; linarith)
    (by rw [hrs]; nlinarith)
  refine ⟨⟨h.1, fun N C Z r V hE t ht => ?_⟩, fun τ' hτ' => ?_⟩
  · obtain ⟨_, hp⟩ := h.2 N C Z r V hE
    rw [← hg]
    exact (hp t ht).2.2.1
  · apply div_lt_div_of_pos_right _ hθ
    nlinarith

/-- Acemoglu, Exercise 13.13 (2), MS p. 500: **relative income under different taxes**. Two
economies with the same technology and the same `N(0) > 0`, taxed at `τ` and `τ'` (both
satisfying the hypotheses of `exercise_13_13_1`), have output `Y = NL/(1−β)` in the ratio
`Y_τ(t)/Y_τ'(t) = e^{(g(τ) − g(τ'))t}` at every `t ≥ 0`. -/
theorem exercise_13_13_2 {β η L ρ θ τ τ' N0 : ℝ} {N C Z r V N' C' Z' r' V' : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hτ0' : 0 ≤ τ') (hτ' : τ' < 1) (hN0 : 0 < N0)
    (h1 : ρ < η * ((1 - τ) * (β * L))) (h2 : (1 - θ) * (η * ((1 - τ) * (β * L))) < ρ)
    (h1' : ρ < η * ((1 - τ') * (β * L))) (h2' : (1 - θ) * (η * ((1 - τ') * (β * L))) < ρ)
    (hE : LabEquipEquilibrium η 1 ((1 - τ) * (β * L)) (labEquip_kappa β L) ρ θ N0 N C Z r V)
    (hE' : LabEquipEquilibrium η 1 ((1 - τ') * (β * L)) (labEquip_kappa β L) ρ θ N0
      N' C' Z' r' V') {t : ℝ} (ht : 0 ≤ t) :
    (N t * L / (1 - β)) / (N' t * L / (1 - β)) =
      Real.exp (((η * ((1 - τ) * (β * L)) - ρ) / θ - (η * ((1 - τ') * (β * L)) - ρ) / θ) * t) := by
  have h1β : 0 < 1 - β := by linarith
  set x := (η * ((1 - τ) * (β * L)) - ρ) / θ
  set y := (η * ((1 - τ') * (β * L)) - ρ) / θ
  rw [(exercise_13_13_1 hβ0 hβ1 hη hL hρ hθ hτ0 hτ hN0 h1 h2).1.2 N C Z r V hE t ht,
    (exercise_13_13_1 hβ0 hβ1 hη hL hρ hθ hτ0' hτ' hN0 h1' h2').1.2 N' C' Z' r' V' hE' t ht,
    show (x - y) * t = x * t - y * t by ring, Real.exp_sub]
  have hNe : N0 * L / (1 - β) ≠ 0 := by positivity
  rw [show N0 * Real.exp (x * t) * L / (1 - β) = N0 * L / (1 - β) * Real.exp (x * t) by ring,
    show N0 * Real.exp (y * t) * L / (1 - β) = N0 * L / (1 - β) * Real.exp (y * t) by ring,
    mul_div_mul_left _ _ hNe]

/-- Acemoglu, Exercise 13.14 (1)–(2), MS pp. 500–501: **patents expiring at the Poisson rate
`ι`**. With a constant interest rate `r` (`r + ι > 0`), the value of a patent solves
`V̇ = (r + ι)V − βL` (the patent is lost at rate `ι`); without a bubble `V = βL/(r + ι)` (AKMM
`quality_value`). Free entry `ηV = 1` then gives `r* = ηβL − ι` and growth
`g(ι) = (ηβL − ι − ρ)/θ`, strictly decreasing in `ι`, so over `ι ≥ 0` growth is maximised at
`ι = 0`. A machine whose patent has expired is supplied at marginal cost `1−β`, in quantity
`(1−β)^{−1/β}L` by (13.6), which exceeds `L`. -/
theorem exercise_13_14 {β η L ρ θ ι r : ℝ} {V : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hθ : 0 < θ) (hri : 0 < r + ι)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((r + ι) * V t - β * L) t)
    (hnb : Tendsto (fun T => Real.exp (-(r + ι) * T) * V T) atTop (𝓝 0))
    (hfe : η * V 0 = 1) :
    (∀ t, 0 ≤ t → V t = β * L / (r + ι)) ∧ r = η * β * L - ι ∧
      (r - ρ) / θ = (η * β * L - ι - ρ) / θ ∧
      (∀ ι', ι < ι' → (η * β * L - ι' - ρ) / θ < (η * β * L - ι - ρ) / θ) ∧
      L < (1 - β) ^ (-(1 / β)) * L := by
  have h1β : 0 < 1 - β := by linarith
  have hval := AKMM.Growth.quality_value (r := r) (z := ι) (πq := β * L) hri hV hnb
  have hr : r = η * β * L - ι := by
    have h0 := hval 0 le_rfl
    rw [h0, mul_div_assoc', div_eq_one_iff_eq hri.ne'] at hfe
    linarith
  refine ⟨hval, hr, by rw [hr], fun ι' hι' => div_lt_div_of_pos_right (by linarith) hθ, ?_⟩
  have hgt1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  nlinarith

/-- Acemoglu, Exercise 13.14 (1), MS p. 500: **the share of expired patents on a balanced
path**. If `N = N_m + N_c` grows at `g`, the monopolised and competitive varieties are the
constant shares `1 − σ` and `σ`, and expiry moves varieties at rate `ι` (`Ṅ_c = ιN_m`), then
`σ = ι/(g + ι)` (for `g + ι ≠ 0`). -/
theorem exercise_13_14_share {g ι σ N0 : ℝ} (hN0 : 0 < N0) (hgι : g + ι ≠ 0)
    (hNc : HasDerivAt (fun t => σ * (N0 * Real.exp (g * t)))
      (ι * ((1 - σ) * (N0 * Real.exp (g * 0)))) 0) : σ = ι / (g + ι) := by
  have hd : HasDerivAt (fun t => σ * (N0 * Real.exp (g * t))) (σ * (N0 * g)) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).const_mul g).exp).const_mul N0).const_mul σ
    convert this using 1; simp
  have h := hNc.unique hd
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  rw [eq_div_iff hgι]
  have : N0 * (σ * (g + ι) - ι) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hN0.ne'
  · linarith

end VarietyPolicy

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Growth with knowledge spillovers (Acemoglu, §13.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 13, §13.2 (MS pp. 485–488), with
Exercises 13.16–13.17. The lab-equipment economy of §13.1 with the innovation possibilities
frontier `Ṅ = ηNL_R` (13.24): final good `Y = (1−β)⁻¹(∫₀^N x^{1−β})L_E^β`, machines at marginal
cost `ψ = 1 − β`, labour `L_E + L_R = L`, CRRA households with parameter `θ`.

This is the model of AKMM, §13.5.1 (Romer 1990), with AKMM's `(A, φ, ψ, σ, L_y)` equal to
Acemoglu's `(1, β, 1 − β, θ, L_E)`; AKMM's `romerX 1 β (1 − β) = 1` (`spillover_X_one`).

* The household lemma used for every balanced growth path of the chapter: a plan growing at
  a constant rate with constant `r`, satisfying the budget, the CRRA Euler equation and
  `g + n < r`, is optimal (`spillover_household_bgp`, from Ch 8 `household_sufficiency`).
* Statics: the monopolist's problem gives `x = L_E` at price `1` and profit `βL_E` (13.26)
  (`equation_13_26`, from AKMM `eq_13_33`); output (13.25) and the wage `βN/(1−β)`
  (`equation_13_25`); consumption `C = β(2−β)NL_E/(1−β)` (`spillover_consumption`).
* (13.24) (`equation_13_24`); free entry (13.27) gives `V = β/((1−β)η)` (`equation_13_27`);
  the HJB equation then gives (13.28) `r* = (1−β)ηL_E*` (`equation_13_28`, from AKMM
  `eq_13_41`); the Euler equation (13.29) (`equation_13_29`).
* (13.30): `L_E* = (θηL + ρ)/((1−β)η + θη)` is the unique solution (`equation_13_30`, from
  AKMM `eq_13_44`); `L_R*`, `r*`, `g*` in closed form (`spillover_LR_star`,
  `spillover_r_star`, `spillover_g_star`); (13.31) is `g* > 0` together with the TVC
  `(1−θ)g* < ρ` (`equation_13_31`); the scale effect (`spillover_scale_effect`).
* **Proposition 13.4**: under (13.31) the balanced growth path exists from every `N(0) > 0`,
  with growth `g* > 0`, and the household plan on it is optimal (`proposition_13_4`); instance
  `proposition_13_4_instance`.
* **Exercise 13.16**: along any equilibrium the dynamics of `L_E` reduce to one ODE
  (`exercise_13_16_ode`, from AKMM `eq_13_43`); with the TVC the only solution is
  `L_E ≡ L_E*` (no transitional dynamics) (`exercise_13_16`, from AKMM `romer_footnote_33`),
  and the TVC holds on the BGP iff (13.31) (`exercise_13_16_tvc`).
* **Exercise 13.17**: the planner's static machine choice and net output
  (`exercise_13_17_static`); its growth rate `g^S = (ηL − ρ)/θ` and `L_E^S`
  (`exercise_13_17_growth`); the path with constant `L_E^S` from date 0 is optimal from every
  `N(0)` (no transitional dynamics) (`exercise_13_17_optimal`); `g^S > g*`
  (`exercise_13_17_gt`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set AKMM.Growth Acemoglu.NeoclassicalGrowth

section SpilloverHousehold

/-- `e^{kt}`, scaled by a positive constant, tends to `0` iff `k < 0`. -/
theorem spillover_exp_tendsto_zero_iff {C k : ℝ} (hC : 0 < C) :
    Tendsto (fun t => C * Real.exp (k * t)) atTop (𝓝 0) ↔ k < 0 :=
  istc_exp_tendsto_zero_iff hC

/-- Acemoglu, §§13.2–13.4 with Ch 8, MS pp. 314–316: **the household on a balanced growth
path**. With a constant interest rate `r`, per-capita wage `w₀e^{gt}`, assets `a₀e^{gt}` and
consumption `c₀e^{gt}` (`c₀ > 0`), if the per-capita budget `ȧ = (r − n)a + w − c` holds
(`ga₀ = (r − n)a₀ + w₀ − c₀`), the CRRA Euler equation `θg = r − ρ` holds, and `g + n < r`, then
the plan is optimal for the household of Ch 8 (utility `u` concave with `u'(c) = c^{−θ}`) and
satisfies the strict no-Ponzi condition. -/
theorem spillover_household_bgp {θ ρ n r g a0 w0 c0 : ℝ} {u : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hc0 : 0 < c0) (hbudget : g * a0 = (r - n) * a0 + w0 - c0) (heuler : θ * g = r - ρ)
    (htvc : g + n < r) :
    Tendsto (fun t => household_discount n (fun _ => r) t * (a0 * Real.exp (g * t))) atTop
        (𝓝 0) ∧
      HouseholdOptimal ρ n u (fun _ => r) (fun t => w0 * Real.exp (g * t)) a0
        (fun t => a0 * Real.exp (g * t)) (fun t => c0 * Real.exp (g * t)) := by
  have hμ : ∀ t, (c0 * Real.exp (g * t)) ^ (-θ) = c0 ^ (-θ) * Real.exp (-θ * g * t) := by
    intro t
    rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  refine household_sufficiency (u' := fun y => y ^ (-θ))
    (μ := fun t => (c0 * Real.exp (g * t)) ^ (-θ)) continuous_const hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => rfl) (fun t _ => ?_) ?_
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul a0
    convert h using 1
    linear_combination (-Real.exp (g * t)) * hbudget
  · simp only [hμ]
    have h := ((hasDerivAt_id' t).const_mul (-θ * g)).exp.const_mul (c0 ^ (-θ))
    convert h using 1
    linear_combination (c0 ^ (-θ) * Real.exp (-θ * g * t)) * heuler
  · have e : (fun t => Real.exp (-(ρ - n) * t) * (c0 * Real.exp (g * t)) ^ (-θ) *
        (a0 * Real.exp (g * t))) = fun t => a0 * c0 ^ (-θ) * Real.exp ((g + n - r) * t) := by
      funext t
      rw [hμ, show (g + n - r) * t = -(ρ - n) * t + -θ * g * t + g * t by
        linear_combination t * heuler, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr htvc))).const_mul (a0 * c0 ^ (-θ))
    simpa [Function.comp_def] using h

end SpilloverHousehold

section SpilloverStatics

/-- With AKMM's `(A, φ, ψ) = (1, β, 1 − β)`, the Romer constant `X = A(1−φ)/ψ` is `1`. -/
theorem spillover_X_one {β : ℝ} (hβ1 : β < 1) : romerX 1 β (1 - β) = 1 := by
  have : (1 - β) ≠ 0 := by linarith
  unfold romerX; field_simp

/-- With AKMM's `(A, φ, ψ) = (1, β, 1 − β)`, the monopoly quantity `X^{1/φ}L_y` is `L_E`. -/
theorem spillover_XMon {β LE : ℝ} (hβ1 : β < 1) : romerXMon 1 β (1 - β) LE = LE := by
  unfold romerXMon; rw [spillover_X_one hβ1, Real.one_rpow, one_mul]

/-- Acemoglu, (13.25), MS p. 487: with `L_E` workers in production and every machine at
`x = L_E`, output `(1−β)⁻¹L_E^β(Nx^{1−β})` is `NL_E/(1−β)`, and the wage (the marginal product
of production labour) is `w = βN/(1−β)` (as in (13.13)). From AKMM `eq_13_23`. -/
theorem equation_13_25 {β N LE : ℝ} (hβ1 : β < 1) (hLE : 0 < LE) :
    1 / (1 - β) * LE ^ β * (N * LE ^ (1 - β)) = N * LE / (1 - β) ∧
      HasDerivAt (fun l => 1 / (1 - β) * l ^ β * (N * LE ^ (1 - β))) (β * N / (1 - β)) LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hpow : LE ^ β * LE ^ (1 - β) = LE := by
    rw [← Real.rpow_add hLE, show β + (1 - β) = 1 by ring, Real.rpow_one]
  have e : 1 / (1 - β) * LE ^ β * (N * LE ^ (1 - β)) = N * LE / (1 - β) := by
    rw [show 1 / (1 - β) * LE ^ β * (N * LE ^ (1 - β)) =
      N * (LE ^ β * LE ^ (1 - β)) / (1 - β) by field_simp, hpow]
  refine ⟨e, ?_⟩
  have h := eq_13_23 (A := 1) (φ := β) (S := N * LE ^ (1 - β)) hLE
  convert h using 1
  rw [e]
  field_simp

/-- Acemoglu, (13.26), MS p. 487: **the monopolist's problem**. Facing the inverse demand
`p(x) = L_E^βx^{−β}` and marginal cost `ψ = 1 − β`, profit `L_E^βx^{1−β} − (1−β)x` is maximised
over `x ≥ 0` at `x = L_E`, where the price is `1` and profit is `π = βL_E`. From AKMM
`eq_13_33`. -/
theorem equation_13_26 {β LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hLE : 0 < LE) (hx : 0 ≤ x) :
    LE ^ β * x ^ (1 - β) - (1 - β) * x ≤ LE ^ β * LE ^ (1 - β) - (1 - β) * LE ∧
      LE ^ β * LE ^ (1 - β) - (1 - β) * LE = β * LE ∧ LE ^ β * LE ^ (-β) = 1 := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := eq_13_33 (A := 1) (φ := β) (ψ := 1 - β) one_pos hβ0 hβ1 (by linarith) hLE hx
  rw [spillover_XMon hβ1] at h
  simp only [one_mul] at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [← Real.rpow_add hLE, show β + (1 - β) = 1 by ring, Real.rpow_one]; ring
  · rw [h.2, div_self h1β]

/-- Acemoglu, MS p. 487: goods-market clearing. Consumption is output net of machine spending
`ψNx = (1−β)NL_E`: `C = NL_E/(1−β) − (1−β)NL_E = β(2−β)NL_E/(1−β)`. -/
theorem spillover_consumption {β N LE : ℝ} (hβ1 : β < 1) :
    N * LE / (1 - β) - (1 - β) * N * LE = β * (2 - β) / (1 - β) * N * LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  field_simp; ring

end SpilloverStatics

section SpilloverBGP

/-- Acemoglu, (13.24), MS p. 486: with `Ṅ = ηNL_R` and `L_R = L − L_E`, the growth rate of
varieties is `Ṅ/N = η(L − L_E)` (AKMM `eq_13_42`); with `L_R` constant, `N(t) = N(0)e^{ηL_Rt}`
solves (13.24). -/
theorem equation_13_24 {η L LE N Ndot N0 : ℝ} (hN : 0 < N) (h : Ndot = η * N * (L - LE)) :
    Ndot / N = η * (L - LE) ∧ ∀ t, HasDerivAt (fun s => N0 * Real.exp (η * (L - LE) * s))
      (η * (N0 * Real.exp (η * (L - LE) * t)) * (L - LE)) t := by
  refine ⟨eq_13_42 hN h, fun t => ?_⟩
  have h := ((hasDerivAt_id' t).const_mul (η * (L - LE))).exp.const_mul N0
  convert h using 1; ring

/-- Acemoglu, (13.27), MS p. 487: free entry `ηNV = w` with the wage `w = βN/(1−β)` holds iff
the value of a blueprint is the constant `V = β/((1−β)η)`. -/
theorem equation_13_27 {β η N V : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hN : 0 < N) :
    η * N * V = β * N / (1 - β) ↔ V = β / ((1 - β) * η) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp at h ⊢; nlinarith [h]
  · rw [h]; field_simp

/-- Acemoglu, (13.28), MS p. 487: with `V = β/((1−β)η)` constant (`V̇ = 0`), the HJB equation
`rV − V̇ = π = βL_E` gives `r = (1−β)ηL_E`. From AKMM `eq_13_41`. -/
theorem equation_13_28 {β η LE r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hjb : r * (β / ((1 - β) * η)) - 0 = β * LE) : r = (1 - β) * η * LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := eq_13_41 (A := 1) (φ := β) (ψ := 1 - β) (Ly := LE) (r := r) one_pos hβ0 hβ1
    (by linarith) hη (by
      rw [spillover_X_one hβ1, Real.one_rpow, Real.one_rpow]
      field_simp at hjb ⊢; linarith)
  linarith

/-- Acemoglu, (13.29), MS p. 487: if consumption `C(t) = C(0)e^{gt}` (`C(0) ≠ 0`) satisfies the
Euler equation `Ċ/C = (r − ρ)/θ` (13.16) at a constant `r`, then `g = (r − ρ)/θ`. -/
theorem equation_13_29 {θ r ρ g C0 t : ℝ} (hC0 : C0 ≠ 0)
    (heuler : HasDerivAt (fun s => C0 * Real.exp (g * s))
      (C0 * Real.exp (g * t) * ((r - ρ) / θ)) t) : g = (r - ρ) / θ := by
  have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul C0
  have := heuler.unique h
  have hE : C0 * Real.exp (g * t) ≠ 0 := mul_ne_zero hC0 (Real.exp_pos _).ne'
  apply mul_left_cancel₀ hE
  linear_combination -this

/-- Acemoglu, (13.30), MS p. 488: the BGP production employment. AKMM's `romerLyStar` at
`(φ, σ) = (β, θ)` is `(θηL + ρ)/((1−β)η + θη)`. -/
theorem spillover_LE_star_eq {β η θ ρ L : ℝ} (hη : 0 < η) :
    romerLyStar β η θ ρ L = (θ * η * L + ρ) / ((1 - β) * η + θ * η) := by
  unfold romerLyStar
  rw [show (1 - β) * η + θ * η = (1 - β + θ) * η by ring]
  field_simp

/-- Acemoglu, (13.30), MS p. 488: **the BGP employment level**. The Euler growth rate
`((1−β)ηL_E − ρ)/θ` equals the rate of technological progress `η(L − L_E)` iff
`L_E = L_E* = (θηL + ρ)/((1−β)η + θη)`. From AKMM `eq_13_44`. -/
theorem equation_13_30 {β η θ ρ L LE : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    ((1 - β) * η * LE - ρ) / θ = η * (L - LE) ↔
      LE = (θ * η * L + ρ) / ((1 - β) * η + θ * η) := by
  rw [← spillover_LE_star_eq hη, ← eq_13_44 hβ1 hη hθ]
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- The BGP rate of technological progress `g* = η(L − L_E*)` of §13.2. -/
noncomputable def spilloverG (β η θ ρ L : ℝ) : ℝ := η * (L - romerLyStar β η θ ρ L)

/-- The BGP interest rate `r* = (1−β)ηL_E*` of §13.2. -/
noncomputable def spilloverR (β η θ ρ L : ℝ) : ℝ := (1 - β) * η * romerLyStar β η θ ρ L

/-- Acemoglu, MS p. 487: research employment on the BGP,
`L_R* = L − L_E* = ((1−β)L − ρ/η)/(1−β+θ)`, positive iff `ρ < (1−β)ηL`. AKMM
`romer_Lr_star`. -/
theorem spillover_LR_star {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    L - romerLyStar β η θ ρ L = ((1 - β) * L - ρ / η) / (1 - β + θ) ∧
      (0 < L - romerLyStar β η θ ρ L ↔ ρ < (1 - β) * η * L) :=
  romer_Lr_star hβ1 hη hθ

/-- Acemoglu, MS p. 487: the BGP interest rate `r* = (1−β)ηL_E* = (1−β)(θηL + ρ)/(1−β+θ)`.
AKMM `eq_13_45`. -/
theorem spillover_r_star {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    spilloverR β η θ ρ L = (1 - β) * (η * θ * L + ρ) / (1 - β + θ) := by
  rw [← eq_13_45 hβ1 hη hθ]; unfold spilloverR; ring

/-- Acemoglu, (13.29)–(13.30), MS pp. 487–488: the BGP growth rate
`g* = η(L − L_E*) = ((1−β)ηL − ρ)/(1−β+θ)`, and it equals the Euler rate `(r* − ρ)/θ`. AKMM
`eq_13_46`. -/
theorem spillover_g_star {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ) :
    spilloverG β η θ ρ L = ((1 - β) * η * L - ρ) / (1 - β + θ) ∧
      spilloverG β η θ ρ L = (spilloverR β η θ ρ L - ρ) / θ := by
  have h := eq_13_46 (ρ := ρ) (L := L) hβ1 hη hθ
  refine ⟨h.1, ?_⟩
  unfold spilloverG spilloverR
  rw [h.1, show (1 - β) * η * romerLyStar β η θ ρ L = η * (1 - β) * romerLyStar β η θ ρ L by
    ring, h.2]

/-- Acemoglu, (13.31), MS p. 488: with `g = (r − ρ)/θ` (`θ > 0`), condition (13.31)
`(1−θ)r < ρ < r` is equivalent to `g > 0` together with the transversality condition
`(1−θ)g < ρ` (i.e. `r > g`). -/
theorem equation_13_31 {θ ρ r : ℝ} (hθ : 0 < θ) :
    ((1 - θ) * r < ρ ∧ ρ < r) ↔ (0 < (r - ρ) / θ ∧ (1 - θ) * ((r - ρ) / θ) < ρ) := by
  have e : θ * ((1 - θ) * ((r - ρ) / θ) - ρ) = (1 - θ) * r - ρ := by field_simp; ring
  rw [div_pos_iff_of_pos_right hθ, sub_pos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hc)]
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    nlinarith [mul_pos hθ (sub_pos.mpr h1)]

/-- Acemoglu, MS p. 488: **the scale effect**. Under `ρ < (1−β)ηL` the BGP growth rate
`((1−β)ηL − ρ)/(1−β+θ)` is strictly increasing in `L` (and strictly decreasing in `ρ` and in
`θ > 0`). AKMM `romer_comparative_statics`. -/
theorem spillover_scale_effect {β η θ ρ L : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (h : ρ < (1 - β) * η * L) :
    StrictMono (fun L' => ((1 - β) * η * L' - ρ) / (1 - β + θ)) ∧
      StrictAnti (fun ρ' => ((1 - β) * η * L - ρ') / (1 - β + θ)) ∧
      StrictAntiOn (fun θ' => ((1 - β) * η * L - ρ) / (1 - β + θ')) (Ioi 0) := by
  obtain ⟨h1, h2, h3⟩ := romer_comparative_statics hβ1 hη hθ h
  exact ⟨h3, h1, h2⟩

/-- Acemoglu, **Proposition 13.4**, MS p. 488. In the knowledge-spillover model with
`0 < β < 1`, `η, θ, ρ, L > 0`, under (13.31) `(1−θ)r* < ρ < r*` (`r* = (1−β)ηL_E*`, `L_E*` from
(13.30)), from any `N(0) > 0` there is a balanced growth path: `0 < L_E* < L`; technology
`N(t) = N(0)e^{g*t}` grows at `g* = η(L − L_E*) = (r* − ρ)/θ > 0` and satisfies (13.24); free
entry (13.27) holds with `V = β/((1−β)η)`; the HJB equation holds (`r*V = βL_E*`); and the
per-capita household plan (assets `VN/L`, wage `βN/(1−β)`, consumption
`β(2−β)L_E*N/((1−β)L)`, all growing at `g*`) is optimal at the interest rate `r*` (Ch 8
`HouseholdOptimal`, CRRA `u'(c) = c^{−θ}`). Consumption and output grow at `g*` too. -/
theorem proposition_13_4 {β η θ ρ L N0 : ℝ} {u : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : 0 < η) (hθ : 0 < θ) (hρ : 0 < ρ) (hL : 0 < L) (hN0 : 0 < N0)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (h1331 : (1 - θ) * spilloverR β η θ ρ L < ρ ∧ ρ < spilloverR β η θ ρ L) :
    0 < romerLyStar β η θ ρ L ∧ romerLyStar β η θ ρ L < L ∧ 0 < spilloverG β η θ ρ L ∧
      spilloverG β η θ ρ L = (spilloverR β η θ ρ L - ρ) / θ ∧
      (∀ t, HasDerivAt (fun s => N0 * Real.exp (spilloverG β η θ ρ L * s))
        (η * (N0 * Real.exp (spilloverG β η θ ρ L * t)) * (L - romerLyStar β η θ ρ L)) t) ∧
      (∀ t, η * (N0 * Real.exp (spilloverG β η θ ρ L * t)) * (β / ((1 - β) * η)) =
        β * (N0 * Real.exp (spilloverG β η θ ρ L * t)) / (1 - β)) ∧
      spilloverR β η θ ρ L * (β / ((1 - β) * η)) - 0 = β * romerLyStar β η θ ρ L ∧
      HouseholdOptimal ρ 0 u (fun _ => spilloverR β η θ ρ L)
        (fun t => β * N0 / (1 - β) * Real.exp (spilloverG β η θ ρ L * t))
        (β / ((1 - β) * η) * N0 / L)
        (fun t => β / ((1 - β) * η) * N0 / L * Real.exp (spilloverG β η θ ρ L * t))
        (fun t => β * (2 - β) / (1 - β) * romerLyStar β η θ ρ L * N0 / L *
          Real.exp (spilloverG β η θ ρ L * t)) := by
  have h1β : 0 < 1 - β := by linarith
  have hLE : 0 < romerLyStar β η θ ρ L := by unfold romerLyStar; positivity
  obtain ⟨hgdef, hgeul⟩ := spillover_g_star hβ1 hη hθ
  have hg : 0 < spilloverG β η θ ρ L := by
    rw [hgeul]; exact div_pos (by linarith [h1331.2]) hθ
  have hLEL : romerLyStar β η θ ρ L < L := by
    have : 0 < η * (L - romerLyStar β η θ ρ L) := hg
    nlinarith [(mul_pos_iff_of_pos_left hη).mp this]
  have htvc := ((equation_13_31 hθ).1 h1331).2
  rw [← hgeul] at htvc
  have hr : spilloverR β η θ ρ L = θ * spilloverG β η θ ρ L + ρ := by
    rw [hgeul]; field_simp; ring
  refine ⟨hLE, hLEL, hg, hgeul, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (spilloverG β η θ ρ L)).exp.const_mul N0
    convert h using 1
    unfold spilloverG; ring
  · field_simp
  · unfold spilloverR; field_simp; ring
  · have h2β : 0 < 2 - β := by linarith
    refine (spillover_household_bgp hconc hu (by positivity) ?_ (by rw [hr]; ring)
      (by rw [hr]; nlinarith)).2
    have hgL : spilloverG β η θ ρ L = η * (L - romerLyStar β η θ ρ L) := rfl
    unfold spilloverR
    rw [hgL]
    field_simp
    ring

/-- Non-vacuity of Proposition 13.4: `β = 1/2`, `η = θ = L = N(0) = 1`, `ρ = 1/10` and log
utility (`θ = 1`) satisfy its hypotheses: `L_E* = 11/15`, `r* = 11/30`, `g* = 4/15`. -/
theorem proposition_13_4_instance :
    romerLyStar (1 / 2) 1 1 (1 / 10) 1 = 11 / 15 ∧ spilloverR (1 / 2) 1 1 (1 / 10) 1 = 11 / 30 ∧
      spilloverG (1 / 2) 1 1 (1 / 10) 1 = 4 / 15 ∧
      HouseholdOptimal (1 / 10) 0 Real.log (fun _ => spilloverR (1 / 2) 1 1 (1 / 10) 1)
        (fun t => 1 / 2 * 1 / (1 - 1 / 2) * Real.exp (spilloverG (1 / 2) 1 1 (1 / 10) 1 * t))
        (1 / 2 / ((1 - 1 / 2) * 1) * 1 / 1)
        (fun t => 1 / 2 / ((1 - 1 / 2) * 1) * 1 / 1 *
          Real.exp (spilloverG (1 / 2) 1 1 (1 / 10) 1 * t))
        (fun t => 1 / 2 * (2 - 1 / 2) / (1 - 1 / 2) * romerLyStar (1 / 2) 1 1 (1 / 10) 1 *
          1 / 1 * Real.exp (spilloverG (1 / 2) 1 1 (1 / 10) 1 * t)) := by
  have hLE : romerLyStar (1 / 2) 1 1 (1 / 10) 1 = 11 / 15 := by unfold romerLyStar; norm_num
  have hR : spilloverR (1 / 2) 1 1 (1 / 10) 1 = 11 / 30 := by
    unfold spilloverR; rw [hLE]; norm_num
  refine ⟨hLE, hR, by unfold spilloverG; rw [hLE]; norm_num, ?_⟩
  refine (proposition_13_4 (by norm_num) (by norm_num) one_pos one_pos (by norm_num) one_pos
    one_pos strictConcaveOn_log_Ioi.concaveOn (fun y hy => ?_) ?_).2.2.2.2.2.2.2
  · rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'
  · rw [hR]; norm_num

end SpilloverBGP

section SpilloverDynamics

/-- Acemoglu, Exercise 13.16 (first step), MS p. 501: **the single ODE**. With free entry at all
dates `V` is constant, so the HJB equation gives `r(t) = (1−β)ηL_E(t)`; if consumption is
`C = κL_EN` with `κ = β(2−β)/(1−β)` (goods-market clearing), the Euler equation
`Ċ/C = (r − ρ)/θ` holds and `Ṅ = η(L − L_E)N`, then
`L̇_E/L_E = (η(1−β+θ)L_E − ρ)/θ − ηL`. From AKMM `eq_13_43`. -/
theorem exercise_13_16_ode {β η θ ρ L t LEdot : ℝ} {LE N C : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hθ : 0 < θ) (hLE : 0 < LE t) (hN : 0 < N t)
    (hC : C = fun s => β * (2 - β) / (1 - β) * LE s * N s) (hLEd : HasDerivAt LE LEdot t)
    (hNd : HasDerivAt N (η * (L - LE t) * N t) t)
    (heuler : HasDerivAt C (C t * ((1 - β) * η * LE t - ρ) / θ) t) :
    LEdot / LE t = (η * (1 - β + θ) * LE t - ρ) / θ - η * L := by
  have h1β : 0 < 1 - β := by linarith
  have hκ : β * (2 - β) / (1 - β) ≠ 0 := by
    have : 0 < 2 - β := by linarith
    positivity
  exact eq_13_43 (φ := β) hκ hθ hLE hN hC hLEd hNd (by
    convert heuler using 2; ring)

/-- Acemoglu, Exercise 13.16 and MS p. 488 ("no transitional dynamics"; the text's pointer to
Exercise 13.17 should be to Exercise 13.16). If `L_E > 0` solves the ODE of
`exercise_13_16_ode` on `[0, ∞)`, `M` is the market discount factor (`Ṁ = −r M`,
`r = (1−β)ηL_E`), `N` follows (13.24), and the TVC `M(T)VN(T) → 0` holds for the constant
blueprint value `V > 0` (household wealth is `VN`), then `L_E(t) = L_E*` for all `t ≥ 0`: the
economy is on the BGP from date 0. From AKMM `romer_footnote_33`. -/
theorem exercise_13_16 {β η θ ρ L V : ℝ} {LE M N : ℝ → ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hθ : 0 < θ) (hρ : 0 < ρ) (hL : 0 < L) (hV : 0 < V) (hpos : ∀ t, 0 ≤ t → 0 < LE t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt LE (LE t * ((η * (1 - β + θ) * LE t - ρ) / θ - η * L)) t)
    (hM : ∀ t, 0 ≤ t → 0 < M t) (hN : ∀ t, 0 ≤ t → 0 < N t)
    (hMd : ∀ t, 0 ≤ t → HasDerivAt M (-((1 - β) * η * LE t) * M t) t)
    (hNd : ∀ t, 0 ≤ t → HasDerivAt N (η * (L - LE t) * N t) t)
    (htvc : Tendsto (fun T => M T * V * N T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → LE t = romerLyStar β η θ ρ L :=
  romer_footnote_33 hβ1 hη hθ hρ hL hV hpos hode hM hN
    (fun t ht => by convert hMd t ht using 2; ring) hNd htvc

/-- Acemoglu, Exercise 13.16 (TVC), MS p. 501: on the BGP household wealth is
`a(T) = a₀e^{g*T}` (`a₀ > 0`) and `r* = θg* + ρ`, so the TVC `e^{−r*T}a(T) → 0` holds iff
`(1−θ)g* < ρ`, which under `θ > 0` is the left inequality of (13.31) (`equation_13_31`). AKMM
`romer_tvc_iff`. -/
theorem exercise_13_16_tvc {β η θ ρ L a0 : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (ha0 : 0 < a0) :
    Tendsto (fun T => Real.exp (-spilloverR β η θ ρ L * T) *
        (a0 * Real.exp (spilloverG β η θ ρ L * T))) atTop (𝓝 0) ↔
      (1 - θ) * spilloverR β η θ ρ L < ρ := by
  have hr : spilloverR β η θ ρ L = θ * spilloverG β η θ ρ L + ρ := by
    rw [(spillover_g_star hβ1 hη hθ).2]; field_simp; ring
  rw [hr, romer_tvc_iff ha0]
  have e : θ * ((1 - θ) * spilloverG β η θ ρ L - ρ) =
      (1 - θ) * (θ * spilloverG β η θ ρ L + ρ) - ρ := by ring
  constructor <;> intro h
  · nlinarith [mul_pos hθ (sub_pos.mpr h)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hc)]

end SpilloverDynamics

section SpilloverPlanner

/-- Acemoglu, Exercise 13.17 (static part), MS p. 501: per variety the planner maximises net
output `(1−β)⁻¹L_E^βx^{1−β} − (1−β)x` at `x^S = (1/(1−β))^{1/β}L_E = (1−β)^{−1/β}L_E`, and with
every variety there consumption is `C = M L_EN` with `M = β(1−β)^{−1/β}`. From AKMM
`eq_13_A_16`, `eq_13_A_17`. -/
theorem exercise_13_17_static {β LE N x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hLE : 0 < LE)
    (hx : 0 ≤ x) :
    1 / (1 - β) * LE ^ β * x ^ (1 - β) - (1 - β) * x ≤
        1 / (1 - β) * LE ^ β * ((1 / (1 - β)) ^ (1 / β) * LE) ^ (1 - β) -
          (1 - β) * ((1 / (1 - β)) ^ (1 / β) * LE) ∧
      (1 / (1 - β)) ^ (1 / β) = (1 - β) ^ (-(1 / β)) ∧
      1 / (1 - β) * LE ^ β * (N * ((1 / (1 - β)) ^ (1 / β) * LE) ^ (1 - β)) -
          (1 - β) * N * ((1 / (1 - β)) ^ (1 / β) * LE) =
        β * (1 - β) ^ (-(1 / β)) * LE * N := by
  have h1β : 0 < 1 - β := by linarith
  have hinv : (1 / (1 - β)) ^ (1 / β) = (1 - β) ^ (-(1 / β)) := by
    rw [one_div (1 - β), Real.inv_rpow h1β.le, Real.rpow_neg h1β.le]
  refine ⟨(eq_13_A_16 one_pos hβ0 hβ1 h1β hLE hx).1, hinv, ?_⟩
  rw [eq_13_A_17 one_pos hβ0 hβ1 h1β hLE, hinv]
  field_simp

/-- Acemoglu, Exercise 13.17 (growth), MS p. 501: the planner's Euler equation gives
`Ċ/C = (ηL − ρ)/θ`; on a path with constant `L_E` this equals `η(L − L_E)` iff
`L_E^S = ((θ − 1)L + ρ/η)/θ`, and then `g^S = η(L − L_E^S) = (ηL − ρ)/θ`. AKMM
`romer_planner_Ly`, `eq_13_50`. -/
theorem exercise_13_17_growth {η θ ρ L LE : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : (η * L - ρ) / θ = η * (L - LE)) :
    LE = ((θ - 1) * L + ρ / η) / θ ∧ η * (L - ((θ - 1) * L + ρ / η) / θ) = (η * L - ρ) / θ :=
  ⟨romer_planner_Ly hθ hη h, eq_13_50 hθ hη⟩

/-- Acemoglu, Exercise 13.17 (optimality, no transitional dynamics), MS p. 501. With net
consumption `C = M L_EN` (`M > 0`, `exercise_13_17_static`) and `Ṅ = η(L − L_E)N`, i.e.
`Ṅ = ηLN − ηC/M`, and `(1−θ)ηL < ρ`, the path with consumption
`C(t) = (ηL − g^S)(M/η)N(0)e^{g^St}`, `g^S = (ηL − ρ)/θ` — constant `L_E = L_E^S` from date
0 — is catching-up optimal from every `N(0) > 0` against all feasible paths. AKMM
`romer_planner_optimal`. -/
theorem exercise_13_17_optimal {θ ρ η L M N0 : ℝ} {u : ℝ → ℝ} {N' c' : ℝ → ℝ} (hθ : 0 < θ)
    (hη : 0 < η) (hM : 0 < M) (hN0 : 0 < N0) (hbound : (1 - θ) * η * L < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hN' : ∀ t, 0 ≤ t → 0 ≤ N' t) (hc' : ∀ t, 0 ≤ t → 0 < c' t)
    (hcc' : ContinuousOn c' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (η * L * N' t - η * c' t / M) t) (h0 : N' 0 = N0) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u ((η * L - (η * L - ρ) / θ) *
        (M / η * N0 * Real.exp ((η * L - ρ) / θ * t)))) + ε :=
  romer_planner_optimal hθ hη hM hN0 hbound hconc hu hN' hc' hcc' hNd' h0

/-- Acemoglu, Exercise 13.17 and MS p. 488: **the equilibrium grows too slowly**. If
`0 < β < 1`, `θ > 0` and `ρ < ηL`, then `g* = η(L − L_E*) < g^S = (ηL − ρ)/θ`. AKMM
`romer_planner_growth_gt`. -/
theorem exercise_13_17_gt {β η θ ρ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hθ : 0 < θ) (hL : 0 < L) (hρL : ρ < η * L) :
    spilloverG β η θ ρ L < (η * L - ρ) / θ := by
  rw [(spillover_g_star hβ1 hη hθ).1]
  exact romer_planner_growth_gt hβ0 hβ1 hθ hη hL hρL

end SpilloverPlanner

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Growth without scale effects (Acemoglu, §13.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 13, §13.3 (MS pp. 488–491), with
Exercises 13.18–13.20. The knowledge-spillover economy of §13.2 with population
`L(t) = L(0)e^{nt}`, preferences (13.32) `∫e^{−(ρ−n)t}u(c)` and limited spillovers
`Ṅ = ηN^φL_R` (13.33), `φ < 1`. This is AKMM's Jones model (§13.5.1), with AKMM's
`(φ, ε, σ)` equal to Acemoglu's `(β, φ, θ)`.

* (13.33) as a growth rate (`equation_13_33`); labour clearing (13.34) is built into the BGP.
* **Exercise 13.18 / (13.35)**: with profits `βL_E` growing at `n`, the value of a blueprint is
  `V = βL_E/(r* − n)`, the unique no-bubble solution of the HJB equation (`exercise_13_18`,
  from AKMM `eq_13_54`, `jones_value_unique`); with `w = βN/(1−β)` free entry reads
  `ηN^{φ−1}(1−β)L_E/(r* − n) = 1` (`equation_13_35`). The text prints `r*` for `r* − n`
  (`equation_13_35_printed_false`).
* (13.36): free entry at all dates forces `g_N = n/(1−φ)` (`equation_13_36`, AKMM
  `eq_13_56`); (13.37): output grows at `g_N + n`, consumption per capita at `g_N`
  (`equation_13_37`).
* The BGP interest rate: the Euler equation of the Ch 8 household (`ċ/c = (r − ρ)/θ`) gives
  `r* = θn/(1−φ) + ρ` (`semiEndog_r_star`); the printed `r* = θg_N* + ρ − n` is off by `n`, and
  its claim `r* > 0` can fail (`semiEndog_r_star_printed_false`).
* **Proposition 13.5** (corrected): under the missing hypothesis `(1−θ)n/(1−φ) + n < ρ`, the
  BGP exists and the household plan on it is optimal (`proposition_13_5`); the hypothesis is
  exactly the TVC (`proposition_13_5_tvc_iff`, `proposition_13_5_hypothesis_needed`); on any
  BGP the level `N(t)` is pinned down (`proposition_13_5_level_unique`, AKMM
  `jones_N_unique`), so a BGP from date 0 exists only for one `N(0)`
  (`proposition_13_5_initial_N_printed_false`); instance `proposition_13_5_instance`.
* **Exercise 13.19**: (2) the planner's BGP also grows at `n/(1−φ)` (`exercise_13_19_2`, AKMM
  `jones_planner_bgp`); (3) a research subsidy or Poisson patent expiry leaves growth at
  `n/(1−φ)` and only moves the research share (`exercise_13_19_3`,
  `exercise_13_19_3_shares`). Part (1) (transitional dynamics) is not formalised.
* **Exercise 13.20**: on the BGP income per capita is strictly increasing in the population
  level (`exercise_13_20`, AKMM `jones_level_effect`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set AKMM.Growth Acemoglu.NeoclassicalGrowth

section SemiEndogBasics

/-- Acemoglu, (13.33), MS p. 489: with `Ṅ = ηN^φL_R` the growth rate is
`Ṅ/N = ηN^{φ−1}L_R`. -/
theorem equation_13_33 {η φ N LR : ℝ} (hN : 0 < N) :
    η * N ^ φ * LR / N = η * N ^ (φ - 1) * LR := by
  rw [Real.rpow_sub_one hN.ne']; ring

/-- Acemoglu, Exercise 13.18 and (13.35), MS pp. 490, 501: **the value of a blueprint**.
Profits are `π = βL_E(t) = βL_E(0)e^{nt}`. (i) `V(t) = βL_E(0)e^{nt}/(r − n)` solves the HJB
equation `V̇ = rV − π`; (ii) if `r > n` it is the only solution without a bubble
(`e^{−rT}V(T) → 0`). The denominator is `r − n` because profits grow at the rate `n`. From AKMM
`eq_13_54`, `jones_value_unique`. -/
theorem exercise_13_18 {β r n LE0 : ℝ} {V : ℝ → ℝ} (hrn : n < r)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (r * V t - β * LE0 * Real.exp (n * t)) t)
    (hnb : Tendsto (fun T => Real.exp (-r * T) * V T) atTop (𝓝 0)) :
    (∀ t, HasDerivAt (fun s => β * LE0 * Real.exp (n * s) / (r - n))
      (r * (β * LE0 * Real.exp (n * t) / (r - n)) - β * LE0 * Real.exp (n * t)) t) ∧
      ∀ t, 0 ≤ t → V t = β * (LE0 * Real.exp (n * t)) / (r - n) := by
  refine ⟨fun t => eq_13_54 hrn.ne', fun t ht => ?_⟩
  rw [jones_value_unique hrn hV hnb t ht]; ring

/-- Acemoglu, (13.35) and the display after it, MS p. 490: free entry
`ηN^φ·βL_E/(r − n) = w` with `w = βN/(1−β)` holds iff `ηN^{φ−1}(1−β)L_E/(r − n) = 1`, iff
(AKMM's (13.55)) `L_E/(r − n) = N^{1−φ}/(η(1−β))`. -/
theorem equation_13_35 {β η φ r n N LE : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hN : 0 < N) (hrn : n < r) :
    (η * N ^ φ * (β * LE / (r - n)) = β * N / (1 - β) ↔
        η * N ^ (φ - 1) * (1 - β) * LE / (r - n) = 1) ∧
      (η * N ^ (φ - 1) * (1 - β) * LE / (r - n) = 1 ↔
        LE / (r - n) = N ^ (1 - φ) / (η * (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hrn' : 0 < r - n := by linarith
  have hNφ : 0 < N ^ φ := by positivity
  have hsub : N ^ (φ - 1) = N ^ φ / N := Real.rpow_sub_one hN.ne' φ
  have hsub2 : N ^ (1 - φ) = N / N ^ φ := by
    rw [Real.rpow_sub hN, Real.rpow_one]
  rw [hsub, hsub2]
  constructor
  · constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith [h]
  · constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith [h]

/-- Acemoglu, MS p. 490: **the printed free-entry condition is wrong**. The display after (13.35)
has `r*` where `r* − n` belongs: at `η = N = L_E = 1`, `β = 1/2`, `n = 1/2`, `r* = 1` (any `φ`),
(13.35) with `w = βN/(1−β)` holds, but `ηN^{φ−1}(1−β)L_E/r* = 1/2 ≠ 1`. -/
theorem equation_13_35_printed_false (φ : ℝ) :
    (1 : ℝ) * 1 ^ φ * (1 / 2 * 1 / (1 - 1 / 2)) = 1 / 2 * 1 / (1 - 1 / 2) ∧
      ¬ ((1 : ℝ) * 1 ^ (φ - 1) * (1 - 1 / 2) * 1 / 1 = 1) := by
  simp only [Real.one_rpow]; norm_num

/-- Acemoglu, (13.36), MS p. 490: **the growth rate of technology**. If `L_E(t) = L_E(0)e^{nt}`
(`L_E(0) > 0`), `r > n`, and free entry `L_E/(r − n) = N^{1−φ}/(η(1−β))` holds at every date,
then `Ṅ/N = n/(1−φ)`. AKMM `eq_13_56`. -/
theorem equation_13_36 {β η φ r n LE0 t Ndot : ℝ} {N : ℝ → ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hφ : φ < 1) (hrn : n < r) (hLE0 : 0 < LE0) (hN : ∀ s, 0 < N s)
    (hNd : HasDerivAt N Ndot t)
    (hfe : ∀ s, LE0 * Real.exp (n * s) / (r - n) = N s ^ (1 - φ) / (η * (1 - β))) :
    Ndot / N t = n / (1 - φ) :=
  eq_13_56 hβ1 hη hφ hrn hLE0 hN hNd hfe

/-- Acemoglu, (13.37), MS p. 490: on the BGP with `N(t) = N(0)e^{g_Nt}` and
`L_E(t) = L_E(0)e^{nt}`, output `Y = NL_E/(1−β)` grows at `g_N + n` and consumption per capita
`c = κNL_E/L` (constant `L_E/L = L_E(0)/L(0)`) grows at `g_N`. -/
theorem equation_13_37 {β gN n N0 LE0 L0 κ t : ℝ} (hL0 : L0 ≠ 0) :
    N0 * Real.exp (gN * t) * (LE0 * Real.exp (n * t)) / (1 - β) =
        N0 * LE0 / (1 - β) * Real.exp ((gN + n) * t) ∧
      κ * (N0 * Real.exp (gN * t)) * (LE0 * Real.exp (n * t)) / (L0 * Real.exp (n * t)) =
        κ * N0 * LE0 / L0 * Real.exp (gN * t) := by
  refine ⟨by rw [add_mul, Real.exp_add]; ring, ?_⟩
  have : Real.exp (n * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The semi-endogenous growth rate `g_N* = n/(1−φ)` (13.36). -/
noncomputable def semiEndogG (φ n : ℝ) : ℝ := n / (1 - φ)

/-- The (corrected) BGP interest rate `r* = θg_N* + ρ` of §13.3. -/
noncomputable def semiEndogR (θ ρ φ n : ℝ) : ℝ := θ * semiEndogG φ n + ρ

/-- Acemoglu, MS p. 490: **the BGP interest rate, corrected**. The household of (13.32) has
per-capita Euler equation `ċ/c = (r − ρ)/θ` ((8.31); the discount `ρ − n` of the per-capita
objective cancels against the per-capita return `r − n`); with `ċ/c = g_N* = n/(1−φ)` (13.37)
this gives `r* = θn/(1−φ) + ρ`. -/
theorem semiEndog_r_star {θ ρ φ n r : ℝ} (hθ : 0 < θ) :
    (r - ρ) / θ = semiEndogG φ n ↔ r = semiEndogR θ ρ φ n := by
  unfold semiEndogR
  constructor <;> intro h
  · rw [← h]; field_simp; ring
  · rw [h]; field_simp; ring

/-- Acemoglu, MS p. 490: **the printed `r*` is off by `n`**. The two printed expressions agree,
`θg_N* + ρ − n = (φ − (1−θ))n/(1−φ) + ρ`, but they differ from the Euler-equation value
`θg_N* + ρ` whenever `n ≠ 0`; and the printed claim `r* > 0` fails at `φ = 0`, `θ = 1/2`,
`n = 1/10`, `ρ = 1/100` (printed value `−1/25`), while the corrected `r*` is positive whenever
`n ≥ 0`, `φ < 1`, `θ, ρ > 0`. -/
theorem semiEndog_r_star_printed_false {θ ρ φ n : ℝ} (hφ : φ < 1) :
    θ * semiEndogG φ n + ρ - n = (φ - (1 - θ)) * n / (1 - φ) + ρ ∧
      (n ≠ 0 → θ * semiEndogG φ n + ρ - n ≠ semiEndogR θ ρ φ n) ∧
      ((1 / 2 : ℝ) * semiEndogG 0 (1 / 10) + 1 / 100 - 1 / 10 = -1 / 25) ∧
      (0 < θ → 0 < ρ → 0 ≤ n → 0 < semiEndogR θ ρ φ n) := by
  have h1φ : 0 < 1 - φ := by linarith
  refine ⟨?_, fun hn h => hn ?_, ?_, fun hθ hρ hn => ?_⟩
  · unfold semiEndogG; field_simp; ring
  · unfold semiEndogR at h; linarith
  · unfold semiEndogG; norm_num
  · unfold semiEndogR semiEndogG; positivity

end SemiEndogBasics

section SemiEndogBGP

/-- The BGP level constant `K = ηL(0)/(g_N* + (r* − n)/(1−β))`, so that `N(t)^{1−φ} = Ke^{nt}`
on the BGP (AKMM `jones_N_unique`). -/
noncomputable def semiEndogK (β η θ ρ φ n L0 : ℝ) : ℝ :=
  η * L0 / (semiEndogG φ n + (semiEndogR θ ρ φ n - n) / (1 - β))

/-- Acemoglu, Proposition 13.5 (TVC), MS p. 490: on the BGP per-capita wealth grows at
`g_N* = n/(1−φ)`; the household's TVC `e^{−(r*−n)T}a(T) → 0` (`a(T) = a₀e^{g_N*T}`, `a₀ > 0`)
holds iff `(1−θ)n/(1−φ) + n < ρ`. -/
theorem proposition_13_5_tvc_iff {θ ρ φ n a0 : ℝ} (ha0 : 0 < a0) :
    Tendsto (fun T => Real.exp (-(semiEndogR θ ρ φ n - n) * T) *
        (a0 * Real.exp (semiEndogG φ n * T))) atTop (𝓝 0) ↔
      (1 - θ) * semiEndogG φ n + n < ρ := by
  have e : ∀ T, Real.exp (-(semiEndogR θ ρ φ n - n) * T) * (a0 * Real.exp (semiEndogG φ n * T))
      = a0 * Real.exp ((semiEndogG φ n - (semiEndogR θ ρ φ n - n)) * T) := fun T => by
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  simp only [e]
  rw [spillover_exp_tendsto_zero_iff ha0]
  unfold semiEndogR
  constructor <;> intro h <;> linarith

/-- Acemoglu, **Proposition 13.5** (corrected), MS p. 490. Let `0 < β < 1`, `η, θ, L(0) > 0`,
`φ < 1`, `n > 0`, and assume the hypothesis missing from the printed statement,
`(1−θ)n/(1−φ) + n < ρ`. With `g = n/(1−φ)`, `r* = θg + ρ`, `K = semiEndogK`, `N(0) = K^{1/(1−φ)}`
and, for all `t`, `N(t) = N(0)e^{gt}`, `L_E(t) = (r* − n)Ke^{nt}/(η(1−β))`,
`L_R(t) = gKe^{nt}/η`, `V(t) = βL_E(t)/(r* − n)`:
`r* − n > g > 0`, `K > 0`; labour clears, `L_E + L_R = L(0)e^{nt}`, with `L_E, L_R > 0`;
(13.33) `Ṅ = ηN^φL_R` holds; free entry `ηN^φV = βN/(1−β)` holds; `V` solves the HJB equation
`V̇ = r*V − βL_E`; and the per-capita household plan (assets `VN/L`, wage `βN/(1−β)`,
consumption `β(2−β)L_EN/((1−β)L)`, all growing at `g`) is optimal for the Ch 8 household of
(13.32) at the interest rate `r*`. So technology and consumption per capita grow at `g`, output
at `g + n` (`equation_13_37`). -/
theorem proposition_13_5 {β η θ ρ φ n L0 : ℝ} {u : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : 0 < η) (hφ : φ < 1) (hn : 0 < n) (hL0 : 0 < L0)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hbound : (1 - θ) * semiEndogG φ n + n < ρ) :
    semiEndogG φ n < semiEndogR θ ρ φ n - n ∧ 0 < semiEndogG φ n ∧
      0 < semiEndogK β η θ ρ φ n L0 ∧
      (∀ t, (semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) /
          (η * (1 - β)) + semiEndogG φ n * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) / η =
          L0 * Real.exp (n * t) ∧
        0 < (semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) /
          (η * (1 - β)) ∧
        0 < semiEndogG φ n * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) / η) ∧
      (∀ t, HasDerivAt
        (fun s => semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) * Real.exp (semiEndogG φ n * s))
        (η * (semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) * Real.exp (semiEndogG φ n * t)) ^ φ *
          (semiEndogG φ n * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) / η)) t) ∧
      (∀ t, η * (semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) *
          Real.exp (semiEndogG φ n * t)) ^ φ *
          (β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) /
            (η * (1 - β))) / (semiEndogR θ ρ φ n - n)) =
        β * (semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) * Real.exp (semiEndogG φ n * t)) /
          (1 - β)) ∧
      (∀ t, HasDerivAt
        (fun s => β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
          Real.exp (n * s) / (semiEndogR θ ρ φ n - n))
        (semiEndogR θ ρ φ n *
          (β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
            Real.exp (n * t) / (semiEndogR θ ρ φ n - n)) -
          β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
            Real.exp (n * t)) t) ∧
      HouseholdOptimal ρ n u (fun _ => semiEndogR θ ρ φ n)
        (fun t => β * semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / (1 - β) *
          Real.exp (semiEndogG φ n * t))
        (β * semiEndogK β η θ ρ φ n L0 / (η * (1 - β)) *
          semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / L0)
        (fun t => β * semiEndogK β η θ ρ φ n L0 / (η * (1 - β)) *
          semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / L0 * Real.exp (semiEndogG φ n * t))
        (fun t => β * (2 - β) / (1 - β) *
          ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
          semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / L0 * Real.exp (semiEndogG φ n * t)) := by
  have h1β : 0 < 1 - β := by linarith
  have h1φ : 0 < 1 - φ := by linarith
  have h2β : 0 < 2 - β := by linarith
  set g := semiEndogG φ n with hgdef
  set r := semiEndogR θ ρ φ n with hrdef
  set K := semiEndogK β η θ ρ φ n L0 with hKdef
  have hg : 0 < g := by rw [hgdef]; unfold semiEndogG; positivity
  have hgφ : g * (1 - φ) = n := by rw [hgdef]; unfold semiEndogG; field_simp
  have hr : r = θ * g + ρ := rfl
  have hrn : g < r - n := by rw [hr]; nlinarith
  have hrn' : 0 < r - n := by linarith
  have hD : 0 < g + (r - n) / (1 - β) := by positivity
  have hK : 0 < K := by change 0 < η * L0 / (g + (r - n) / (1 - β)); positivity
  have hKD : K * (g + (r - n) / (1 - β)) = η * L0 := by
    change η * L0 / (g + (r - n) / (1 - β)) * (g + (r - n) / (1 - β)) = η * L0
    field_simp
  set N0 := K ^ (1 / (1 - φ)) with hN0def
  have hN0 : 0 < N0 := by positivity
  have hN0φ : N0 ^ φ * K = N0 := by
    rw [hN0def, ← Real.rpow_mul hK.le, ← Real.rpow_add_one hK.ne']
    congr 1; field_simp; ring
  have hNφ : ∀ t, (N0 * Real.exp (g * t)) ^ φ = N0 ^ φ * Real.exp (g * φ * t) := fun t => by
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  have hgt : ∀ t, Real.exp (g * t) = Real.exp (g * φ * t) * Real.exp (n * t) := fun t => by
    rw [← Real.exp_add]; congr 1; rw [← hgφ]; ring
  refine ⟨hrn, hg, hK, fun t => ⟨?_, by positivity, by positivity⟩, fun t => ?_, fun t => ?_,
    fun t => eq_13_54 (show n < r by linarith).ne', ?_⟩
  · have e : (r - n) * K * Real.exp (n * t) / (η * (1 - β)) + g * K * Real.exp (n * t) / η =
        K * (g + (r - n) / (1 - β)) * Real.exp (n * t) / η := by field_simp; ring
    rw [e, hKD]; field_simp
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul N0
    convert h using 1
    rw [hNφ, hgt t]
    have : η * (N0 ^ φ * Real.exp (g * φ * t)) * (g * K * Real.exp (n * t) / η) =
        g * (N0 ^ φ * K) * (Real.exp (g * φ * t) * Real.exp (n * t)) := by field_simp
    rw [this, hN0φ]; ring
  · rw [hNφ, hgt t]
    have : η * (N0 ^ φ * Real.exp (g * φ * t)) *
        (β * ((r - n) * K * Real.exp (n * t) / (η * (1 - β))) / (r - n)) =
        β * (N0 ^ φ * K) * (Real.exp (g * φ * t) * Real.exp (n * t)) / (1 - β) := by
      field_simp
    rw [this, hN0φ]; ring
  · refine (spillover_household_bgp hconc hu (by positivity) ?_ (by rw [hr]; ring) (by linarith)).2
    have hL0eq : L0 = K * (g + (r - n) / (1 - β)) / η := by rw [hKD]; field_simp
    rw [hL0eq]
    field_simp
    ring

/-- Acemoglu, Proposition 13.5, MS p. 490: **the missing hypothesis is needed**. At `θ = 1/2`,
`φ = 1/2`, `n = 1/10`, `ρ = 1/20` (so `(1−θ)n/(1−φ) + n = 1/5 > ρ`) the BGP candidate violates
the household's TVC: `e^{−(r*−n)T}e^{g_N*T}` does not tend to `0`. -/
theorem proposition_13_5_hypothesis_needed :
    ¬ Tendsto (fun T => Real.exp (-(semiEndogR (1 / 2) (1 / 20) (1 / 2) (1 / 10) - 1 / 10) * T) *
        (1 * Real.exp (semiEndogG (1 / 2) (1 / 10) * T))) atTop (𝓝 0) := by
  rw [proposition_13_5_tvc_iff one_pos]
  unfold semiEndogG; norm_num

/-- Acemoglu, Proposition 13.5, MS p. 490: **the BGP level of technology is unique**. If at some
date `N > 0`, free entry `L_E/(r − n) = N^{1−φ}/(η(1−β))` holds, technology grows at
`ηN^{φ−1}L_R = n/(1−φ)`, and labour clears, `L_E + L_R = L`, then
`N^{1−φ} = ηL/(n/(1−φ) + (r − n)/(1−β))`; with `r = r*` this is `semiEndogK`. AKMM `eq_13_59`,
`jones_N_unique`. -/
theorem proposition_13_5_level_unique {β η φ r n L N LE LR : ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hφ : φ < 1) (hn : 0 < n) (hrn : n < r) (hN : 0 < N)
    (hfe : LE / (r - n) = N ^ (1 - φ) / (η * (1 - β)))
    (hgrowth : η * N ^ (φ - 1) * LR = n / (1 - φ)) (hclear : LE + LR = L) :
    N ^ (1 - φ) = η * L / (semiEndogG φ n + (r - n) / (1 - β)) := by
  have h := jones_N_unique (t := 0) (L := L) hβ1 hη hφ hn hrn hfe (eq_13_59 hη hφ hn hN hgrowth).1
    (by rw [mul_zero, Real.exp_zero, mul_one]; exact hclear)
  rw [mul_zero, Real.exp_zero, mul_one] at h
  unfold semiEndogG; exact h

/-- Acemoglu, Proposition 13.5, MS p. 490: **"starting from any `N(0) > 0`" is false** for a BGP
from date 0. If `N(0)^{1−φ}` differs from `semiEndogK` (the level of `proposition_13_5`), no
allocation `L_E, L_R` at date 0 satisfies free entry at `r*`, the BGP growth rate
`n/(1−φ)` and labour clearing: the economy can only approach the BGP (Exercise 13.19(1)). -/
theorem proposition_13_5_initial_N_printed_false {β η θ ρ φ n L0 N0 : ℝ} (hβ1 : β < 1)
    (hη : 0 < η) (hφ : φ < 1) (hn : 0 < n) (hrn : n < semiEndogR θ ρ φ n) (hN0 : 0 < N0)
    (hne : N0 ^ (1 - φ) ≠ semiEndogK β η θ ρ φ n L0) :
    ¬ ∃ LE LR : ℝ, LE / (semiEndogR θ ρ φ n - n) = N0 ^ (1 - φ) / (η * (1 - β)) ∧
      η * N0 ^ (φ - 1) * LR = n / (1 - φ) ∧ LE + LR = L0 := by
  rintro ⟨LE, LR, h1, h2, h3⟩
  exact hne (proposition_13_5_level_unique hβ1 hη hφ hn hrn hN0 h1 h2 h3)

/-- Non-vacuity of Proposition 13.5: `β = 1/2`, `η = L(0) = 1`, `φ = 1/2`, `n = 1/100`,
`ρ = 1/20` and log utility (`θ = 1`) satisfy its hypotheses (`(1−θ)g + n = 1/100 < ρ`), so the
household plan on the BGP is optimal. -/
theorem proposition_13_5_instance :
    HouseholdOptimal (1 / 20) (1 / 100) Real.log (fun _ => semiEndogR 1 (1 / 20) (1 / 2) (1 / 100))
      (fun t => 1 / 2 *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) /
        (1 - 1 / 2) * Real.exp (semiEndogG (1 / 2) (1 / 100) * t))
      (1 / 2 * semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 / (1 * (1 - 1 / 2)) *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) / 1)
      (fun t => 1 / 2 * semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 / (1 * (1 - 1 / 2)) *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) / 1 *
        Real.exp (semiEndogG (1 / 2) (1 / 100) * t))
      (fun t => 1 / 2 * (2 - 1 / 2) / (1 - 1 / 2) *
        ((semiEndogR 1 (1 / 20) (1 / 2) (1 / 100) - 1 / 100) *
          semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 / (1 * (1 - 1 / 2))) *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) / 1 *
        Real.exp (semiEndogG (1 / 2) (1 / 100) * t)) := by
  refine (proposition_13_5 (β := 1 / 2) (η := 1) (θ := 1) (ρ := 1 / 20) (φ := 1 / 2)
    (n := 1 / 100) (L0 := 1) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos strictConcaveOn_log_Ioi.concaveOn (fun y hy => ?_) ?_).2.2.2.2.2.2.2
  · rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'
  · unfold semiEndogG; norm_num

end SemiEndogBGP

section SemiEndogExercises

/-- Acemoglu, Exercise 13.19(2), MS p. 501: **the planner's balanced growth**. For the planner
(net consumption `MNL_E`, `Ṅ = ηN^φ(Le^{nt} − L_E)`), along `N = N(0)e^{gt}`, if the growth rate
of `N` and the bracket of the costate equation are both constant in `t` (AKMM (13.A.24)–
(13.A.25)), then `g = n/(1−φ)`: the optimum grows at the equilibrium rate (13.36). AKMM
`jones_planner_bgp`. -/
theorem exercise_13_19_2 {η φ n L M N0 g k1 k2 : ℝ} {c : ℝ → ℝ} (hη : 0 < η) (hφ : φ < 1)
    (hL : 0 < L) (hN0 : 0 < N0)
    (h25 : ∀ t, η * (N0 * Real.exp (g * t)) ^ (φ - 1) * L * Real.exp (n * t) -
      η * c t * (N0 * Real.exp (g * t)) ^ (φ - 2) / M = k1)
    (h24 : ∀ t, φ * (N0 * Real.exp (g * t)) ^ (φ - 1) * L * Real.exp (n * t) +
      (1 - φ) * c t * (N0 * Real.exp (g * t)) ^ (φ - 2) / M = k2) :
    g = semiEndogG φ n :=
  jones_planner_bgp hη hφ hL hN0 h25 h24

/-- Acemoglu, Exercise 13.19(3), MS p. 501: **policy does not affect long-run growth**. (i) With
a research subsidy at rate `s < 1` free entry is `ηN^φV = (1−s)w`, i.e.
`L_E/(r − n) = (1−s)N^{1−φ}/(η(1−β))`; (ii) with patents expiring at Poisson rate `ι ≥ 0` the
value is `V = βL_E/(r + ι − n)`, so free entry is `L_E/(r + ι − n) = N^{1−φ}/(η(1−β))`. In both
cases, if free entry holds at all dates, `Ṅ/N = n/(1−φ)`. AKMM `eq_13_56`. -/
theorem exercise_13_19_3 {β η φ r n LE0 t Ndot sub ι : ℝ} {N : ℝ → ℝ} (hβ1 : β < 1)
    (hη : 0 < η) (hφ : φ < 1) (hrn : n < r) (hLE0 : 0 < LE0) (hN : ∀ s, 0 < N s)
    (hNd : HasDerivAt N Ndot t) (hsub : sub < 1) (hι : 0 ≤ ι) :
    ((∀ s, LE0 * Real.exp (n * s) / (r - n) = (1 - sub) * N s ^ (1 - φ) / (η * (1 - β))) →
        Ndot / N t = semiEndogG φ n) ∧
      ((∀ s, LE0 * Real.exp (n * s) / (r + ι - n) = N s ^ (1 - φ) / (η * (1 - β))) →
        Ndot / N t = semiEndogG φ n) := by
  have h1s : 0 < 1 - sub := by linarith
  refine ⟨fun hfe => eq_13_56 (η := η / (1 - sub)) hβ1 (by positivity) hφ hrn hLE0 hN hNd
    (fun s => by rw [hfe s]; field_simp), fun hfe => ?_⟩
  have h := eq_13_56 (r := r + ι) (n := n) (Ly0 := LE0) hβ1 hη hφ (by linarith) hLE0 hN hNd
    (fun s => by rw [hfe s])
  exact h

/-- Acemoglu, Exercise 13.19(3), MS p. 501: **policy moves the research share**. On the BGP,
`ηN^{φ−1}L_R = g` and free entry `ηN^{φ−1}(1−β)L_E = (1−s)(r + ι − n)` give
`L_R/L_E = g(1−β)/((1−s)(r + ι − n))` (with `r = r*` unaffected by policy, as the Euler
equation pins it); this ratio rises strictly with the subsidy `s < 1` and falls strictly with
the expiry rate `ι ≥ 0` (for `g > 0`, `r > n`). -/
theorem exercise_13_19_3_shares {β g r n ι sub X LE LR : ℝ} (hβ1 : β < 1) (hg : 0 < g)
    (hrn : n < r) (hι : 0 ≤ ι) (hsub : sub < 1) (hLE : 0 < LE)
    (hgrowth : X * LR = g) (hfe : X * (1 - β) * LE = (1 - sub) * (r + ι - n)) :
    LR / LE = g * (1 - β) / ((1 - sub) * (r + ι - n)) ∧
      StrictMonoOn (fun s' => g * (1 - β) / ((1 - s') * (r - n))) (Iio 1) ∧
      StrictAntiOn (fun ι' => g * (1 - β) / (r + ι' - n)) (Ici 0) := by
  have h1β : 0 < 1 - β := by linarith
  have h1s : 0 < 1 - sub := by linarith
  have hD : 0 < (1 - sub) * (r + ι - n) := by
    have : 0 < r + ι - n := by linarith
    positivity
  refine ⟨?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have hX : X ≠ 0 := by
      intro h0; rw [h0] at hgrowth; linarith
    rw [div_eq_div_iff hLE.ne' hD.ne', ← hfe]
    rw [← hgrowth]; ring
  · simp only [mem_Iio] at ha hb
    have h1 : 0 < (1 - b) * (r - n) := mul_pos (by linarith) (by linarith)
    have h2 : (1 - b) * (r - n) < (1 - a) * (r - n) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    exact div_lt_div_of_pos_left (by positivity) h1 h2
  · simp only [mem_Ici] at ha hb
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- Acemoglu, Exercise 13.20, MS p. 501: **larger population, higher income per capita**. On the
BGP income per capita is `y = (1−s_R)N/(1−β)` with `N^{1−φ} = ηs_RL/g`, i.e.
`y = 𝒜(s^{1/(1−φ)}L^{1/(1−φ)})` with `𝒜 = (1−s_R)/(1−β) > 0` and `s = ηs_R/g > 0` common to
both countries. If `0 < L₁(0) < L₂(0)` then at every date `y₂(t) > y₁(t)`. AKMM
`jones_level_effect`. (The comparison is along the two BGPs.) -/
theorem exercise_13_20 {𝒜 φ s n L1 L2 : ℝ} (h𝒜 : 0 < 𝒜) (hφ : φ < 1) (hs : 0 < s)
    (hL1 : 0 < L1) (h12 : L1 < L2) (t : ℝ) :
    𝒜 * (s ^ (1 / (1 - φ)) * (L1 * Real.exp (n * t)) ^ (1 / (1 - φ))) <
      𝒜 * (s ^ (1 / (1 - φ)) * (L2 * Real.exp (n * t)) ^ (1 / (1 - φ))) := by
  have hE := Real.exp_pos (n * t)
  exact (jones_level_effect h𝒜 hφ hs).1 (mem_Ioi.mpr (by positivity))
    (mem_Ioi.mpr (by nlinarith)) (mul_lt_mul_of_pos_right h12 hE)

end SemiEndogExercises

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Growth with expanding product varieties (Acemoglu, §13.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 13, §13.4 (MS pp. 491–495), with
Exercises 13.24–13.26. Log utility (13.38) over the CES index (13.39) with `ε > 1`, varieties
produced one-for-one from labour (13.40), `Ṅ = ηNL_R` (13.41), labour clearing (13.42), the
ideal price index as numeraire (13.44). Write `α = 1/(ε − 1)`.

* (13.39)/(13.48): with a symmetric allocation the index is `N^{ε/(ε−1)}c`
  (`productVariety_index_symm`), so `C = (L − L_R)N^{1/(ε−1)}` (`equation_13_48`).
* (13.43): the CES demand with the ideal price index exhausts expenditure `PC` and has index
  `C` (`equation_13_43`); **Exercise 13.24**: the first-order conditions give
  `c_ν/c_ν' = (p_ν/p_ν')^{−ε}`, and the budget then gives (13.43) (`exercise_13_24`).
* (13.44) with symmetric prices: `p = N^{1/(ε−1)}` (`equation_13_44`). **Exercise 13.25**:
  the costate `μ = 1/C` with `μ̇ = −(r − ρ)μ` gives (13.45) `Ċ/C = r − ρ` (`exercise_13_25`).
* The monopoly price `εw/(ε−1)` (`productVariety_monopoly_price`, from Tirole `eq_7_19`);
  (13.46), (13.47), (13.49) (`equation_13_46`, `equation_13_47`, `equation_13_49`); the wage
  and the blueprint value under the numeraire (`productVariety_wage`).
* **Correction.** The value `V = w/(ηN) ∝ N^{1/(ε−1)−1}` is not constant on a BGP unless
  `ε = 2` (`productVariety_V_constant_printed_false`), so `V = π/r*` and
  `r* = η(L − L_R*)/(ε−1)` are false; the HJB equation gives `r = ηL/(ε−1) − ηL_R` at every
  date (`productVariety_hjb_r`, `productVariety_r_star_printed_false`). The BGP has
  `L_R* = L/ε − (ε−1)ρ/(εη)` and `g* = (ηL/(ε−1) − ρ)/ε` (`proposition_13_6_bgp_iff`), not the
  printed `L/2 − (ε−1)ρ/(2η)` and (13.50) `(ηL/(ε−1) − ρ)/2`
  (`proposition_13_6_printed_false`, `equation_13_50_printed_false`); the two agree iff
  `ε = 2` (`proposition_13_6_printed_eps_two`).
* **Proposition 13.6** (corrected, with the missing hypothesis `ηL > (ε−1)ρ`): the BGP exists,
  satisfies (13.41), the HJB and Euler equations, and the household plan is optimal
  (`proposition_13_6`, `productVariety_LR_pos`); instance `proposition_13_6_instance`.
* **Exercise 13.26**: (1) the TVC always holds (`exercise_13_26_1`); (2) any equilibrium
  satisfies one ODE for `L_E = L − L_R` (`exercise_13_26_ode`), whose only solution compatible
  with the TVC is `L_E ≡ L − L_R*` (`exercise_13_26_2`, from AKMM `romer_footnote_33`); (3) the
  planner's path with `L_E^S = (ε−1)ρ/η`, growth `g^S = ηL/(ε−1) − ρ`, is optimal from every
  `N(0)` (`exercise_13_26_3`, from AKMM `romer_planner_optimal`), and `g^S = εg* > g*`
  (`exercise_13_26_3_gt`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set MeasureTheory AKMM.Growth Acemoglu.NeoclassicalGrowth

section ProductVarietyStatics

/-- Acemoglu, (13.39), MS p. 491: with every variety consumed at `c > 0` the CES index
`(∫₀^N c^{(ε−1)/ε})^{ε/(ε−1)}` is `N^{ε/(ε−1)}c`. -/
theorem productVariety_index_symm {ε N c : ℝ} (hε : 1 < ε) (hN : 0 ≤ N) (hc : 0 < c) :
    (∫ _ in (0 : ℝ)..N, c ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) = N ^ (ε / (ε - 1)) * c := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hε1 : ε ≠ 0 := by linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.mul_rpow hN (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le]
  rw [show (ε - 1) / ε * (ε / (ε - 1)) = 1 by field_simp, Real.rpow_one]

/-- Acemoglu, (13.48), MS p. 493: with `c = (L − L_R)/N` (13.46), `C = N^{ε/(ε−1)}c` is
`(L − L_R)N^{1/(ε−1)}`. -/
theorem equation_13_48 {ε N L LR : ℝ} (hε : 1 < ε) (hN : 0 < N) :
    N ^ (ε / (ε - 1)) * ((L - LR) / N) = (L - LR) * N ^ (1 / (ε - 1)) := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  rw [show ε / (ε - 1) = 1 / (ε - 1) + 1 by field_simp; ring, Real.rpow_add_one hN.ne']
  field_simp

/-- The ideal price index `P = (∫₀^N p^{1−ε})^{1/(1−ε)}` of (13.43)–(13.44). -/
noncomputable def productVariety_priceIndex (ε N : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ ν in (0 : ℝ)..N, p ν ^ (1 - ε)) ^ (1 / (1 - ε))

/-- Acemoglu, (13.43), MS p. 492: **the CES demand**. For prices `p > 0` on `[0, N]` (`N > 0`,
`p^{1−ε}` integrable) and `C > 0`, the demand `c(ν) = p(ν)^{−ε}/P^{−ε}·C` with the ideal price
index `P` costs exactly `PC` and attains the index `(∫c^{(ε−1)/ε})^{ε/(ε−1)} = C`. -/
theorem equation_13_43 {ε N C : ℝ} {p : ℝ → ℝ} (hε : 1 < ε) (hN : 0 < N)
    (hp : ∀ ν ∈ Icc 0 N, 0 < p ν)
    (hint : IntervalIntegrable (fun ν => p ν ^ (1 - ε)) volume 0 N) (hC : 0 < C) :
    ∫ ν in (0 : ℝ)..N, p ν * (p ν ^ (-ε) / productVariety_priceIndex ε N p ^ (-ε) * C) =
        productVariety_priceIndex ε N p * C ∧
      (∫ ν in (0 : ℝ)..N,
          (p ν ^ (-ε) / productVariety_priceIndex ε N p ^ (-ε) * C) ^ ((ε - 1) / ε)) ^
        (ε / (ε - 1)) = C := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hε1 : ε ≠ 0 := by linarith
  have h1ε : (1 - ε) ≠ 0 := by linarith
  set S := ∫ ν in (0 : ℝ)..N, p ν ^ (1 - ε) with hSdef
  have hS : 0 < S := intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun ν hν => Real.rpow_pos_of_pos (hp ν (Ioo_subset_Icc_self hν)) _) hN
  set P := productVariety_priceIndex ε N p with hPdef
  have hP : 0 < P := by rw [hPdef]; unfold productVariety_priceIndex; positivity
  have hPS : P ^ (1 - ε) = S := by
    rw [hPdef]; unfold productVariety_priceIndex
    rw [← hSdef, ← Real.rpow_mul hS.le, show 1 / (1 - ε) * (1 - ε) = 1 by field_simp,
      Real.rpow_one]
  have huIcc : uIcc 0 N = Icc 0 N := uIcc_of_le hN.le
  constructor
  · have e : ∀ ν ∈ uIcc 0 N, p ν * (p ν ^ (-ε) / P ^ (-ε) * C) = p ν ^ (1 - ε) * (P ^ ε * C) := by
      intro ν hν
      rw [huIcc] at hν
      have hpν := hp ν hν
      rw [Real.rpow_neg hP.le, show 1 - ε = 1 + -ε by ring, Real.rpow_add hpν, Real.rpow_one]
      field_simp
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const, ← hSdef, ← hPS,
      show P ^ (1 - ε) * (P ^ ε * C) = P ^ ε * P ^ (1 - ε) * C by ring, ← Real.rpow_add hP,
      show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  · have e : ∀ ν ∈ uIcc 0 N, (p ν ^ (-ε) / P ^ (-ε) * C) ^ ((ε - 1) / ε) =
        p ν ^ (1 - ε) * (P ^ (ε - 1) * C ^ ((ε - 1) / ε)) := by
      intro ν hν
      rw [huIcc] at hν
      have hpν := hp ν hν
      rw [div_eq_mul_inv, ← Real.rpow_neg hP.le, neg_neg,
        Real.mul_rpow (by positivity) hC.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hpν.le, ← Real.rpow_mul hP.le]
      rw [show -ε * ((ε - 1) / ε) = 1 - ε by field_simp; ring,
        show ε * ((ε - 1) / ε) = ε - 1 by field_simp]
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const, ← hSdef, ← hPS,
      ← mul_assoc, ← Real.rpow_add hP, show 1 - ε + (ε - 1) = 0 by ring, Real.rpow_zero,
      one_mul, ← Real.rpow_mul hC.le, show (ε - 1) / ε * (ε / (ε - 1)) = 1 by field_simp,
      Real.rpow_one]

/-- Acemoglu, Exercise 13.24, MS p. 502: **deriving (13.43)**. (i) If the first-order
conditions `λp_ν = Ψc_ν^{−1/ε}` hold for two varieties (`λ, Ψ, p, c > 0`; `Ψ = C^{1/ε}` is the
marginal index), then `c_ν/c_ν' = (p_ν/p_ν')^{−ε}`. (ii) So `c = κp^{−ε}` on `[0, N]`;
substituting into the budget `∫pc = PC` (expenditure `PC`) gives `κ = P^εC`, i.e. (13.43). -/
theorem exercise_13_24 {ε N C lam Ψ κ p1 p2 c1 c2 : ℝ} {p c : ℝ → ℝ} (hε : 1 < ε)
    (hlam : 0 < lam) (hΨ : 0 < Ψ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hfoc1 : lam * p1 = Ψ * c1 ^ (-(1 / ε))) (hfoc2 : lam * p2 = Ψ * c2 ^ (-(1 / ε)))
    (hN : 0 < N) (hp : ∀ ν ∈ Icc 0 N, 0 < p ν)
    (hint : IntervalIntegrable (fun ν => p ν ^ (1 - ε)) volume 0 N)
    (hc : ∀ ν ∈ Icc 0 N, c ν = κ * p ν ^ (-ε))
    (hbudget : ∫ ν in (0 : ℝ)..N, p ν * c ν = productVariety_priceIndex ε N p * C) :
    c1 / c2 = (p1 / p2) ^ (-ε) ∧ κ = productVariety_priceIndex ε N p ^ ε * C := by
  have hε1 : ε ≠ 0 := by linarith
  have h1ε : (1 - ε) ≠ 0 := by linarith
  constructor
  · have hratio : p1 / p2 = (c1 / c2) ^ (-(1 / ε)) := by
      rw [Real.div_rpow hc1.le hc2.le]
      have : lam * p1 / (lam * p2) = Ψ * c1 ^ (-(1 / ε)) / (Ψ * c2 ^ (-(1 / ε))) := by
        rw [hfoc1, hfoc2]
      rw [mul_div_mul_left _ _ hlam.ne', mul_div_mul_left _ _ hΨ.ne'] at this
      exact this
    rw [hratio, ← Real.rpow_mul (div_pos hc1 hc2).le,
      show -(1 / ε) * -ε = 1 by field_simp, Real.rpow_one]
  · set S := ∫ ν in (0 : ℝ)..N, p ν ^ (1 - ε) with hSdef
    have hS : 0 < S := intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun ν hν => Real.rpow_pos_of_pos (hp ν (Ioo_subset_Icc_self hν)) _) hN
    set P := productVariety_priceIndex ε N p with hPdef
    have hP : 0 < P := by rw [hPdef]; unfold productVariety_priceIndex; positivity
    have hPS : P ^ (1 - ε) = S := by
      rw [hPdef]; unfold productVariety_priceIndex
      rw [← hSdef, ← Real.rpow_mul hS.le, show 1 / (1 - ε) * (1 - ε) = 1 by field_simp,
        Real.rpow_one]
    have e : ∀ ν ∈ uIcc 0 N, p ν * c ν = p ν ^ (1 - ε) * κ := by
      intro ν hν
      rw [uIcc_of_le hN.le] at hν
      rw [hc ν hν, show 1 - ε = 1 + -ε by ring, Real.rpow_add (hp ν hν), Real.rpow_one]
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const, ← hSdef,
      ← hPS] at hbudget
    have hPε : P ^ ε * P ^ (1 - ε) = P := by
      rw [← Real.rpow_add hP, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
    have hPpos : 0 < P ^ (1 - ε) := by positivity
    apply mul_right_cancel₀ hPpos.ne'
    rw [mul_comm κ, hbudget, mul_assoc, mul_comm C, ← mul_assoc, hPε]

/-- Acemoglu, (13.44), MS p. 492: with a common price `p > 0` for all `N > 0` varieties, the
numeraire `(∫₀^N p^{1−ε})^{1/(1−ε)} = 1` holds iff `p = N^{1/(ε−1)}`. -/
theorem equation_13_44 {ε N p : ℝ} (hε : 1 < ε) (hN : 0 < N) (hp : 0 < p) :
    (∫ _ in (0 : ℝ)..N, p ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔ p = N ^ (1 / (ε - 1)) := by
  have h1ε : (1 - ε) ≠ 0 := by linarith
  have hε0 : (ε - 1) ≠ 0 := by linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.mul_rpow hN.le (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le,
    show (1 - ε) * (1 / (1 - ε)) = 1 by field_simp, Real.rpow_one]
  have hinv : N ^ (1 / (1 - ε)) * N ^ (1 / (ε - 1)) = 1 := by
    rw [← Real.rpow_add hN, show 1 / (1 - ε) + 1 / (ε - 1) = 0 by field_simp; ring,
      Real.rpow_zero]
  have hpos : 0 < N ^ (1 / (1 - ε)) := by positivity
  constructor <;> intro h
  · apply mul_left_cancel₀ hpos.ne'; rw [h, hinv]
  · rw [h, hinv]

/-- Acemoglu, Exercise 13.25 and (13.45), MS pp. 493, 502: **the Euler equation**. In the
current-value Hamiltonian `log C + μ(ra + w − C)` the first-order condition is `μC = 1` and the
costate equation is `μ̇ = −(r − ρ)μ`; then `Ċ = (r − ρ)C`. (Sufficiency of these conditions is
Ch 8 `household_sufficiency`, used in `proposition_13_6`.) -/
theorem exercise_13_25 {r ρ t : ℝ} {C μ : ℝ → ℝ} (hfoc : ∀ s, C s * μ s = 1)
    (hμ : HasDerivAt μ (-(r - ρ) * μ t) t) : HasDerivAt C (C t * (r - ρ)) t := by
  have hμt : μ t ≠ 0 := by
    intro h0; have := hfoc t; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hC : C = fun s => (μ s)⁻¹ := by
    funext s
    have hμs : μ s ≠ 0 := by
      intro h0; have := hfoc s; rw [h0, mul_zero] at this; exact zero_ne_one this
    exact eq_inv_of_mul_eq_one_left (hfoc s)
  rw [hC]
  convert hμ.inv hμt using 1
  field_simp

/-- Acemoglu, MS p. 493: **the monopoly price**. Facing iso-elastic demand `kp^{−ε}` (`k > 0`,
from (13.43)) and constant marginal cost `w > 0`, the price `εw/(ε−1)` maximises
`(p − w)kp^{−ε}` over `p > 0` and is the only maximiser. From Tirole `eq_7_19` with
`ρ = (ε−1)/ε`. -/
theorem productVariety_monopoly_price {ε k w : ℝ} (hε : 1 < ε) (hk : 0 < k) (hw : 0 < w) :
    TIO.Monopoly.IsMonopolyPrice (fun x => k * x ^ (-ε)) (fun q => w * q) (ε * w / (ε - 1)) ∧
      ∀ pm, TIO.Monopoly.IsMonopolyPrice (fun x => k * x ^ (-ε)) (fun q => w * q) pm →
        pm = ε * w / (ε - 1) := by
  have hε0 : 0 < ε := by linarith
  have hε1 : 0 < ε - 1 := by linarith
  have h := TIO.ProductDifferentiation.eq_7_19 (k := k) (c := w) (ρ := (ε - 1) / ε) hk hw
    (div_pos hε1 hε0) (by rw [div_lt_one hε0]; linarith)
  have e1 : 1 / (1 - (ε - 1) / ε) = ε := by field_simp; ring
  have e2 : w / ((ε - 1) / ε) = ε * w / (ε - 1) := by field_simp
  simp only [e1, e2] at h
  exact h

/-- Acemoglu, (13.46), MS p. 493: with equal employment `l` in each of the `N > 0` varieties,
labour clearing `Nl + L_R = L` (13.42) gives `c = l = (L − L_R)/N`. -/
theorem equation_13_46 {N L LR l : ℝ} (hN : 0 < N) (h : N * l + LR = L) :
    l = (L - LR) / N := by
  rw [eq_div_iff hN.ne']; linarith

/-- Acemoglu, (13.47), MS p. 493: at the price `εw/(ε−1)` and `c = (L − L_R)/N`, profits are
`(p − w)c = (L − L_R)w/((ε−1)N)`. -/
theorem equation_13_47 {ε N L LR w : ℝ} (hε : 1 < ε) :
    (ε * w / (ε - 1) - w) * ((L - LR) / N) = 1 / (ε - 1) * ((L - LR) / N) * w := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  field_simp; ring

/-- Acemoglu, (13.49) and the display after it, MS pp. 493–494: with free entry `ηNV = w`,
profits (13.47) are `π = (L − L_R)ηV/(ε−1)`. -/
theorem equation_13_49 {ε η N L LR w V : ℝ} (hN : 0 < N) (hfe : η * N * V = w) :
    1 / (ε - 1) * ((L - LR) / N) * w = 1 / (ε - 1) * (L - LR) * η * V := by
  rw [← hfe]; field_simp

/-- Acemoglu, MS pp. 492–493: **wage and blueprint value under the numeraire**. If the common
price is `p = N^{1/(ε−1)}` (13.44) and `p = εw/(ε−1)`, then `w = (ε−1)N^{1/(ε−1)}/ε`, and free
entry `ηNV = w` gives `V = (ε−1)N^{1/(ε−1)−1}/(εη)`. -/
theorem productVariety_wage {ε η N w V : ℝ} (hε : 1 < ε) (hη : 0 < η) (hN : 0 < N)
    (hp : ε * w / (ε - 1) = N ^ (1 / (ε - 1))) (hfe : η * N * V = w) :
    w = (ε - 1) / ε * N ^ (1 / (ε - 1)) ∧ V = (ε - 1) / (ε * η) * N ^ (1 / (ε - 1) - 1) := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hε1 : ε ≠ 0 := by linarith
  have hw : w = (ε - 1) / ε * N ^ (1 / (ε - 1)) := by
    rw [← hp]; field_simp
  refine ⟨hw, ?_⟩
  have hV : V = w / (η * N) := by rw [← hfe]; field_simp
  rw [Real.rpow_sub_one hN.ne', hV, hw]
  field_simp

end ProductVarietyStatics

section ProductVarietyBGP

/-- Acemoglu, MS p. 494, **corrected**: the HJB equation along any path. If `N > 0` follows
`Ṅ = ηL_RN` at `t`, the blueprint value is `V = kN^{1/(ε−1)−1}` (`k > 0`, from
`productVariety_wage`), profits are `π = (L − L_R)ηV/(ε−1)` (13.49), and `rV − V̇ = π`, then
`r = ηL/(ε−1) − ηL_R`. (The text instead uses `V̇ = 0`.) -/
theorem productVariety_hjb_r {ε η k L LR r t Vdot : ℝ} {N : ℝ → ℝ} (hε : 1 < ε) (hk : 0 < k)
    (hN : 0 < N t) (hNd : HasDerivAt N (η * LR * N t) t)
    (hVd : HasDerivAt (fun s => k * N s ^ (1 / (ε - 1) - 1)) Vdot t)
    (hjb : r * (k * N t ^ (1 / (ε - 1) - 1)) - Vdot =
      1 / (ε - 1) * (L - LR) * η * (k * N t ^ (1 / (ε - 1) - 1))) :
    r = η * L / (ε - 1) - η * LR := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hd := (hNd.rpow_const (p := 1 / (ε - 1) - 1) (Or.inl hN.ne')).const_mul k
  have hV := hVd.unique hd
  have hpow : N t ^ (1 / (ε - 1) - 1 - 1) * N t = N t ^ (1 / (ε - 1) - 1) := by
    rw [Real.rpow_sub_one hN.ne' (1 / (ε - 1) - 1)]; field_simp
  have hVpos : 0 < k * N t ^ (1 / (ε - 1) - 1) := by positivity
  have key : Vdot = (1 / (ε - 1) - 1) * η * LR * (k * N t ^ (1 / (ε - 1) - 1)) := by
    rw [hV, ← hpow]; ring
  rw [key] at hjb
  apply mul_right_cancel₀ hVpos.ne'
  have e : (η * L / (ε - 1) - η * LR) * (k * N t ^ (1 / (ε - 1) - 1)) =
      1 / (ε - 1) * (L - LR) * η * (k * N t ^ (1 / (ε - 1) - 1)) +
        (1 / (ε - 1) - 1) * η * LR * (k * N t ^ (1 / (ε - 1) - 1)) := by
    field_simp; ring
  rw [e]; linarith

/-- Acemoglu, MS p. 494: **the printed "V constant" is false**. Along `N(t) = N₀e^{gt}`
(`N₀ > 0`, `g ≠ 0`) the value `V = kN^{1/(ε−1)−1}` (`k ≠ 0`) is not constant when `ε ≠ 2`:
`V(1) ≠ V(0)`. -/
theorem productVariety_V_constant_printed_false {ε k N0 g : ℝ} (hε : 1 < ε) (hε2 : ε ≠ 2)
    (hk : k ≠ 0) (hN0 : 0 < N0) (hg : g ≠ 0) :
    k * (N0 * Real.exp (g * 1)) ^ (1 / (ε - 1) - 1) ≠
      k * (N0 * Real.exp (g * 0)) ^ (1 / (ε - 1) - 1) := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  rw [mul_zero, Real.exp_zero, mul_one, mul_one, Real.mul_rpow hN0.le (Real.exp_pos _).le,
    ← Real.exp_mul]
  intro h
  have hN0p : 0 < N0 ^ (1 / (ε - 1) - 1) := by positivity
  have h1 : Real.exp (g * (1 / (ε - 1) - 1)) = 1 := by
    have := mul_left_cancel₀ hk h
    nlinarith [this]
  rw [Real.exp_eq_one_iff] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hg h2
  · apply hε2
    have : 1 / (ε - 1) = 1 := by linarith
    field_simp at this; linarith

/-- The corrected BGP research employment `L_R* = L/ε − (ε−1)ρ/(εη)` of §13.4. -/
noncomputable def productVarietyLR (ε η ρ L : ℝ) : ℝ := L / ε - (ε - 1) * ρ / (ε * η)

/-- The corrected BGP growth rate of consumption `g* = (ηL/(ε−1) − ρ)/ε` of §13.4. -/
noncomputable def productVarietyG (ε η ρ L : ℝ) : ℝ := (η * L / (ε - 1) - ρ) / ε

/-- Acemoglu, MS p. 494, **corrected**: **the BGP research employment**. On a BGP with constant
`L_R`, consumption `C = (L − L_R)N^{1/(ε−1)}` (13.48) grows at `ηL_R/(ε−1)`, the HJB equation
gives `r = ηL/(ε−1) − ηL_R` (`productVariety_hjb_r`), and the Euler equation (13.45) requires
`ηL_R/(ε−1) = r − ρ`. This holds iff `L_R = L_R* = L/ε − (ε−1)ρ/(εη)`, and then the growth
rate is `g* = (ηL/(ε−1) − ρ)/ε` and `r* = g* + ρ`. -/
theorem proposition_13_6_bgp_iff {ε η ρ L LR : ℝ} (hε : 1 < ε) (hη : 0 < η) :
    (η * LR / (ε - 1) = η * L / (ε - 1) - η * LR - ρ ↔ LR = productVarietyLR ε η ρ L) ∧
      η * productVarietyLR ε η ρ L / (ε - 1) = productVarietyG ε η ρ L ∧
      η * L / (ε - 1) - η * productVarietyLR ε η ρ L = productVarietyG ε η ρ L + ρ := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hε1 : ε ≠ 0 := by linarith
  refine ⟨?_, by unfold productVarietyLR productVarietyG; field_simp,
    by unfold productVarietyLR productVarietyG; field_simp; ring⟩
  unfold productVarietyLR
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp; ring

/-- Acemoglu, Proposition 13.6, MS p. 494: **the missing hypothesis**. `L_R* > 0` (equivalently
`g* > 0`) iff `(ε−1)ρ < ηL`; and `L_R* < L` always (for `ρ ≥ 0`). -/
theorem productVariety_LR_pos {ε η ρ L : ℝ} (hε : 1 < ε) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hL : 0 < L) :
    (0 < productVarietyLR ε η ρ L ↔ (ε - 1) * ρ < η * L) ∧
      (0 < productVarietyG ε η ρ L ↔ (ε - 1) * ρ < η * L) ∧ productVarietyLR ε η ρ L < L := by
  have hε0 : 0 < ε - 1 := by linarith
  have hε1 : 0 < ε := by linarith
  have e1 : productVarietyLR ε η ρ L = (η * L - (ε - 1) * ρ) / (ε * η) := by
    unfold productVarietyLR; field_simp
  have e2 : productVarietyG ε η ρ L = (η * L - (ε - 1) * ρ) / ((ε - 1) * ε) := by
    unfold productVarietyG; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_pos_iff_of_pos_right (by positivity), sub_pos]
  · rw [e2, div_pos_iff_of_pos_right (by positivity), sub_pos]
  · unfold productVarietyLR
    have : L / ε < L := div_lt_self hL (by linarith)
    have : 0 ≤ (ε - 1) * ρ / (ε * η) := by positivity
    linarith

/-- Acemoglu, **Proposition 13.6** (corrected), MS p. 494. Let `ε > 1`, `η, ρ, L, N(0) > 0` and
`(ε−1)ρ < ηL` (missing from the printed statement). With `L_R = L_R*`, `g_N = ηL_R*`,
`g* = (ηL/(ε−1) − ρ)/ε`, `r* = g* + ρ`, `N(t) = N(0)e^{g_Nt}`: `0 < L_R* < L`, `g* > 0` and
`g* = g_N/(ε−1)`; (13.41) holds; `N(t)^{1/(ε−1)} = N(0)^{1/(ε−1)}e^{g*t}`, so the wage
`(ε−1)N^{1/(ε−1)}/ε`, the consumption expenditure `C = (L − L_R*)N^{1/(ε−1)}` and the wealth
`NV = w/η` all grow at `g*`; the HJB equation holds with `r*` (`V̇ = r*V − π`); the Euler
equation (13.45) holds; and the per-capita household plan is optimal (log utility, Ch 8
`HouseholdOptimal`) at the interest rate `r*`. -/
theorem proposition_13_6 {ε η ρ L N0 : ℝ} (hε : 1 < ε) (hη : 0 < η) (hρ : 0 < ρ) (hL : 0 < L)
    (hN0 : 0 < N0) (hpos : (ε - 1) * ρ < η * L) :
    0 < productVarietyLR ε η ρ L ∧ productVarietyLR ε η ρ L < L ∧ 0 < productVarietyG ε η ρ L ∧
      η * productVarietyLR ε η ρ L / (ε - 1) = productVarietyG ε η ρ L ∧
      (∀ t, HasDerivAt (fun s => N0 * Real.exp (η * productVarietyLR ε η ρ L * s))
        (η * productVarietyLR ε η ρ L * (N0 * Real.exp (η * productVarietyLR ε η ρ L * t))) t) ∧
      (∀ t, (N0 * Real.exp (η * productVarietyLR ε η ρ L * t)) ^ (1 / (ε - 1)) =
        N0 ^ (1 / (ε - 1)) * Real.exp (productVarietyG ε η ρ L * t)) ∧
      (∀ t, HasDerivAt (fun s => (ε - 1) / (ε * η) * N0 ^ (1 / (ε - 1)) *
          Real.exp (productVarietyG ε η ρ L * s) /
            (N0 * Real.exp (η * productVarietyLR ε η ρ L * s)))
        ((productVarietyG ε η ρ L + ρ) * ((ε - 1) / (ε * η) * N0 ^ (1 / (ε - 1)) *
            Real.exp (productVarietyG ε η ρ L * t) /
              (N0 * Real.exp (η * productVarietyLR ε η ρ L * t))) -
          1 / (ε - 1) * (L - productVarietyLR ε η ρ L) * η *
            ((ε - 1) / (ε * η) * N0 ^ (1 / (ε - 1)) * Real.exp (productVarietyG ε η ρ L * t) /
              (N0 * Real.exp (η * productVarietyLR ε η ρ L * t)))) t) ∧
      (∀ t, HasDerivAt (fun s => (L - productVarietyLR ε η ρ L) * N0 ^ (1 / (ε - 1)) *
          Real.exp (productVarietyG ε η ρ L * s))
        ((L - productVarietyLR ε η ρ L) * N0 ^ (1 / (ε - 1)) *
          Real.exp (productVarietyG ε η ρ L * t) * (productVarietyG ε η ρ L + ρ - ρ)) t) ∧
      HouseholdOptimal ρ 0 Real.log (fun _ => productVarietyG ε η ρ L + ρ)
        (fun t => (ε - 1) / ε * N0 ^ (1 / (ε - 1)) * Real.exp (productVarietyG ε η ρ L * t))
        ((ε - 1) / (ε * η * L) * N0 ^ (1 / (ε - 1)))
        (fun t => (ε - 1) / (ε * η * L) * N0 ^ (1 / (ε - 1)) *
          Real.exp (productVarietyG ε η ρ L * t))
        (fun t => (L - productVarietyLR ε η ρ L) / L * N0 ^ (1 / (ε - 1)) *
          Real.exp (productVarietyG ε η ρ L * t)) := by
  have hε0 : 0 < ε - 1 := by linarith
  have hε1 : 0 < ε := by linarith
  obtain ⟨hLRpos, hGpos, hLRL⟩ := productVariety_LR_pos hε hη hρ.le hL
  have hLR := hLRpos.mpr hpos
  have hG := hGpos.mpr hpos
  obtain ⟨-, hGdef, hrdef⟩ := proposition_13_6_bgp_iff (LR := 0) hε hη (ρ := ρ) (L := L)
  set LR := productVarietyLR ε η ρ L with hLRdef
  set g := productVarietyG ε η ρ L with hgdef
  have hpow : ∀ t, (N0 * Real.exp (η * LR * t)) ^ (1 / (ε - 1)) =
      N0 ^ (1 / (ε - 1)) * Real.exp (g * t) := fun t => by
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul, ← hGdef]
    congr 2; ring
  refine ⟨hLR, hLRL, hG, hGdef, fun t => ?_, hpow, fun t => ?_, fun t => ?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (η * LR)).exp.const_mul N0
    convert h using 1; ring
  · have h1 := ((hasDerivAt_id' t).const_mul g).exp.const_mul
      ((ε - 1) / (ε * η) * N0 ^ (1 / (ε - 1)))
    have h2 := ((hasDerivAt_id' t).const_mul (η * LR)).exp.const_mul N0
    have hne : N0 * Real.exp (η * LR * t) ≠ 0 := by positivity
    have h := h1.div h2 hne
    convert h using 1
    have hLRe : LR = L / ε - (ε - 1) * ρ / (ε * η) := rfl
    rw [← hGdef]
    field_simp
    rw [hLRe]
    field_simp
    ring
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul
      ((L - LR) * N0 ^ (1 / (ε - 1)))
    convert h using 1; ring
  · refine (spillover_household_bgp (θ := 1) strictConcaveOn_log_Ioi.concaveOn
      (fun y hy => by rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne')
      (by have : 0 < L - LR := by linarith
          positivity) ?_ (by ring) (by linarith)).2
    have hLRe : LR = L / ε - (ε - 1) * ρ / (ε * η) := rfl
    have hge : g = (η * L / (ε - 1) - ρ) / ε := rfl
    rw [hLRe, hge]
    field_simp
    ring

/-- Non-vacuity of Proposition 13.6: `ε = 3`, `η = L = N(0) = 1`, `ρ = 1/10` satisfy
`(ε−1)ρ = 1/5 < ηL = 1`; there `L_R* = 4/15` and `g* = 2/15`. -/
theorem proposition_13_6_instance :
    productVarietyLR 3 1 (1 / 10) 1 = 4 / 15 ∧ productVarietyG 3 1 (1 / 10) 1 = 2 / 15 ∧
      HouseholdOptimal (1 / 10) 0 Real.log (fun _ => productVarietyG 3 1 (1 / 10) 1 + 1 / 10)
        (fun t => (3 - 1) / 3 * 1 ^ ((1 : ℝ) / (3 - 1)) *
          Real.exp (productVarietyG 3 1 (1 / 10) 1 * t))
        ((3 - 1) / (3 * 1 * 1) * 1 ^ ((1 : ℝ) / (3 - 1)))
        (fun t => (3 - 1) / (3 * 1 * 1) * 1 ^ ((1 : ℝ) / (3 - 1)) *
          Real.exp (productVarietyG 3 1 (1 / 10) 1 * t))
        (fun t => (1 - productVarietyLR 3 1 (1 / 10) 1) / 1 * 1 ^ ((1 : ℝ) / (3 - 1)) *
          Real.exp (productVarietyG 3 1 (1 / 10) 1 * t)) := by
  refine ⟨by unfold productVarietyLR; norm_num, by unfold productVarietyG; norm_num, ?_⟩
  exact (proposition_13_6 (ε := 3) (η := 1) (ρ := 1 / 10) (L := 1) (N0 := 1) (by norm_num)
    one_pos (by norm_num) one_pos one_pos (by norm_num)).2.2.2.2.2.2.2.2

/-- Acemoglu, MS p. 494: **the printed BGP is not an equilibrium**. The printed
`L_R* = L/2 − (ε−1)ρ/(2η)` violates the BGP condition of `proposition_13_6_bgp_iff`
(Euler equation with the HJB interest rate) at `ε = 3`, `η = L = 1`, `ρ = 1/10`, although these
parameters satisfy `(ε−1)ρ < ηL`. -/
theorem proposition_13_6_printed_false :
    ¬ ∀ ε η ρ L : ℝ, 1 < ε → 0 < η → 0 < ρ → 0 < L → (ε - 1) * ρ < η * L →
      η * (L / 2 - (ε - 1) * ρ / (2 * η)) / (ε - 1) =
        η * L / (ε - 1) - η * (L / 2 - (ε - 1) * ρ / (2 * η)) - ρ := by
  intro h
  have := h 3 1 (1 / 10) 1 (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
  norm_num at this

/-- Acemoglu, (13.50), MS p. 494: **the printed growth rate is wrong**: at `ε = 3`, `η = L = 1`,
`ρ = 1/10` the printed `(ηL/(ε−1) − ρ)/2 = 1/5`, while the BGP growth rate is
`g* = (ηL/(ε−1) − ρ)/ε = 2/15`. -/
theorem equation_13_50_printed_false :
    ((1 : ℝ) * 1 / (3 - 1) - 1 / 10) / 2 ≠ productVarietyG 3 1 (1 / 10) 1 := by
  unfold productVarietyG; norm_num

/-- Acemoglu, MS p. 494: the printed `r* = η(L − L_R*)/(ε−1)` disagrees with the HJB interest
rate `ηL/(ε−1) − ηL_R` (`productVariety_hjb_r`) whenever `ε ≠ 2`, `η ≠ 0` and `L_R ≠ 0`. -/
theorem productVariety_r_star_printed_false {ε η L LR : ℝ} (hε : 1 < ε) (hε2 : ε ≠ 2)
    (hη : η ≠ 0) (hLR : LR ≠ 0) :
    η * (L - LR) / (ε - 1) ≠ η * L / (ε - 1) - η * LR := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  intro h
  rw [div_eq_iff hε0, sub_mul, div_mul_cancel₀ _ hε0] at h
  have : η * LR * (ε - 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hη h2
    · exact hLR h2
  · exact hε2 (by linarith)

/-- Acemoglu, MS p. 494: the printed formulas are right exactly when `ε = 2`:
`L_R*(ε = 2) = L/2 − ρ/(2η)` and `g*(ε = 2) = (ηL − ρ)/2`. -/
theorem proposition_13_6_printed_eps_two {η ρ L : ℝ} :
    productVarietyLR 2 η ρ L = L / 2 - (2 - 1) * ρ / (2 * η) ∧
      productVarietyG 2 η ρ L = (η * L / (2 - 1) - ρ) / 2 := by
  unfold productVarietyLR productVarietyG; norm_num

end ProductVarietyBGP

section ProductVarietyExercises

/-- Acemoglu, Exercise 13.26(1), MS p. 503: **the TVC always holds**. On the BGP wealth grows at
`g*` and is discounted at `r* = g* + ρ`, so `e^{−r*T}a₀e^{g*T} → 0` for every `ρ > 0`. -/
theorem exercise_13_26_1 {ε η ρ L a0 : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun T => Real.exp (-(productVarietyG ε η ρ L + ρ) * T) *
      (a0 * Real.exp (productVarietyG ε η ρ L * T))) atTop (𝓝 0) := by
  have e : ∀ T, Real.exp (-(productVarietyG ε η ρ L + ρ) * T) *
      (a0 * Real.exp (productVarietyG ε η ρ L * T)) = a0 * Real.exp (-ρ * T) := fun T => by
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  simp only [e]
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hρ))).const_mul a0
  simpa [Function.comp_def] using h

/-- Acemoglu, Exercise 13.26(2) (first step), MS p. 503: **the single ODE**. Along any
equilibrium, with `L_E = L − L_R`, `Ṅ = η(L − L_E)N`, consumption `C = L_EN^{1/(ε−1)}`
(13.48), the HJB interest rate `r = ηL/(ε−1) − η(L − L_E)` (`productVariety_hjb_r`) and the
Euler equation `Ċ = (r − ρ)C` (13.45), production employment satisfies
`L̇_E = L_E(ηεL_E/(ε−1) − ρ − ηL)`. -/
theorem exercise_13_26_ode {ε η ρ L t LEdot : ℝ} {LE N C : ℝ → ℝ} (hε : 1 < ε)
    (hN : 0 < N t) (hC : C = fun s => LE s * N s ^ (1 / (ε - 1)))
    (hLEd : HasDerivAt LE LEdot t) (hNd : HasDerivAt N (η * (L - LE t) * N t) t)
    (heuler : HasDerivAt C (C t * (η * L / (ε - 1) - η * (L - LE t) - ρ)) t) :
    LEdot = LE t * (η * ε / (ε - 1) * LE t - ρ - η * L) := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hd := hLEd.mul (hNd.rpow_const (p := 1 / (ε - 1)) (Or.inl hN.ne'))
  rw [hC] at heuler
  have hu := heuler.unique hd
  simp only at hu
  have hpow : N t ^ (1 / (ε - 1) - 1) * N t = N t ^ (1 / (ε - 1)) := by
    rw [Real.rpow_sub_one hN.ne']; field_simp
  have hP : 0 < N t ^ (1 / (ε - 1)) := by positivity
  rw [← hpow] at hu
  have hNp : 0 < N t ^ (1 / (ε - 1) - 1) := by positivity
  apply mul_right_cancel₀ (mul_pos hNp hN).ne'
  have e : LEdot * (N t ^ (1 / (ε - 1) - 1) * N t) =
      LE t * (N t ^ (1 / (ε - 1) - 1) * N t) * (η * L / (ε - 1) - η * (L - LE t) - ρ) -
        LE t * (η * (L - LE t) * N t * (1 / (ε - 1)) * N t ^ (1 / (ε - 1) - 1)) := by
    linear_combination -hu
  rw [e]
  field_simp
  ring

/-- Acemoglu, Exercise 13.26(2), MS p. 503: **no transitional dynamics**. If `L_E > 0` solves the
ODE of `exercise_13_26_ode` on `[0, ∞)`, `M` is the market discount factor (`Ṁ = −rM`,
`r = ηL/(ε−1) − η(L − L_E)`), `N > 0` follows `Ṅ = η(L − L_E)N`, and the TVC
`M(T)N(T)^{1/(ε−1)} → 0` holds (household wealth is `NV = w/η ∝ N^{1/(ε−1)}`), then
`L_E(t) = L − L_R*` for all `t ≥ 0`. From AKMM `romer_footnote_33` with `σ = 1` and AKMM's
`φ = (ε−2)/(ε−1)`, applied to the discount `MN^{1/(ε−1)−1}`. -/
theorem exercise_13_26_2 {ε η ρ L : ℝ} {LE M N : ℝ → ℝ} (hε : 1 < ε) (hη : 0 < η)
    (hρ : 0 < ρ) (hL : 0 < L) (hpos : ∀ t, 0 ≤ t → 0 < LE t)
    (hode : ∀ t, 0 ≤ t → HasDerivAt LE (LE t * (η * ε / (ε - 1) * LE t - ρ - η * L)) t)
    (hM : ∀ t, 0 ≤ t → 0 < M t) (hN : ∀ t, 0 ≤ t → 0 < N t)
    (hMd : ∀ t, 0 ≤ t → HasDerivAt M (-(η * L / (ε - 1) - η * (L - LE t)) * M t) t)
    (hNd : ∀ t, 0 ≤ t → HasDerivAt N (η * (L - LE t) * N t) t)
    (htvc : Tendsto (fun T => M T * N T ^ (1 / (ε - 1))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → LE t = L - productVarietyLR ε η ρ L := by
  have hε0 : (ε - 1) ≠ 0 := by linarith
  have hε1 : ε ≠ 0 := by linarith
  have hφ : (ε - 2) / (ε - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hφe : 1 - (ε - 2) / (ε - 1) = 1 / (ε - 1) := by field_simp; ring
  have hstar : romerLyStar ((ε - 2) / (ε - 1)) η 1 ρ L = L - productVarietyLR ε η ρ L := by
    unfold romerLyStar productVarietyLR
    rw [show 1 - (ε - 2) / (ε - 1) + 1 = ε / (ε - 1) by field_simp; ring]
    field_simp; ring
  intro t ht
  rw [← hstar]
  refine romer_footnote_33 (V := 1) (M := fun s => M s * N s ^ (1 / (ε - 1) - 1)) (N := N)
    hφ hη one_pos hρ hL one_pos hpos (fun s hs => ?_) (fun s hs => ?_) hN (fun s hs => ?_)
    hNd ?_ t ht
  · convert hode s hs using 2
    rw [hφe]; field_simp; ring
  · have := hM s hs; have := hN s hs; positivity
  · have hNs := hN s hs
    have hd := (hMd s hs).mul ((hNd s hs).rpow_const (p := 1 / (ε - 1) - 1) (Or.inl hNs.ne'))
    convert hd using 1
    rw [hφe]
    have hpow : N s ^ (1 / (ε - 1) - 1 - 1) * N s = N s ^ (1 / (ε - 1) - 1) := by
      rw [Real.rpow_sub_one hNs.ne' (1 / (ε - 1) - 1)]; field_simp
    rw [← hpow]
    field_simp
    ring
  · refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hNT := hN T hT
    rw [Real.rpow_sub_one hNT.ne']
    field_simp

/-- Acemoglu, Exercise 13.26(3), MS p. 503: **the planner's optimum**. Write
`η' = η/(ε−1)`. Against every feasible path (`N' > 0` with `Ṅ' = η(L − L_E')N'`, `L_E' > 0`
continuous, from `N'(0) = N(0) > 0`), with utility `log(L_E'N'^{1/(ε−1)})`, the planner's path
`C(t) = (η'L − g^S)(1/η')N(0)^{1/(ε−1)}e^{g^St}`, `g^S = η'L − ρ`, is catching-up optimal; it
has constant `L_E^S = ρ/η' = (ε−1)ρ/η` from date 0 (no transitional dynamics). From AKMM
`romer_planner_optimal` (`σ = 1`, `M = 1`) applied to `Ñ = N^{1/(ε−1)}`, which follows
`dÑ/dt = η'(L − L_E)Ñ`. -/
theorem exercise_13_26_3 {ε η ρ L N0 : ℝ} {N' LE' : ℝ → ℝ} (hε : 1 < ε) (hη : 0 < η)
    (hρ : 0 < ρ) (hN0 : 0 < N0) (hN' : ∀ t, 0 ≤ t → 0 < N' t) (hLE' : ∀ t, 0 ≤ t → 0 < LE' t)
    (hcont : ContinuousOn LE' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (η * (L - LE' t) * N' t) t) (h0 : N' 0 = N0) :
    ∀ e > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T,
        Real.exp (-ρ * t) * Real.log (LE' t * N' t ^ (1 / (ε - 1))) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * Real.log ((η / (ε - 1) * L -
        (η / (ε - 1) * L - ρ) / 1) * (1 / (η / (ε - 1)) * N0 ^ (1 / (ε - 1)) *
          Real.exp ((η / (ε - 1) * L - ρ) / 1 * t)))) + e := by
  have hε0 : 0 < ε - 1 := by linarith
  have hcN : ContinuousOn N' (Ici 0) := fun t ht =>
    (hNd' t ht).continuousAt.continuousWithinAt
  have hcc : ContinuousOn (fun t => LE' t * N' t ^ (1 / (ε - 1))) (Ici 0) :=
    hcont.mul (hcN.rpow_const (fun t ht => Or.inl (hN' t ht).ne'))
  refine romer_planner_optimal (σ := 1) (η := η / (ε - 1)) (M := 1) (L := L)
    (N' := fun t => N' t ^ (1 / (ε - 1))) (c' := fun t => LE' t * N' t ^ (1 / (ε - 1)))
    one_pos (by positivity) one_pos (by positivity) (by linarith)
    strictConcaveOn_log_Ioi.concaveOn
    (fun y hy => by rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne')
    (fun t ht => by have := hN' t ht; positivity)
    (fun t ht => by have := hN' t ht; have := hLE' t ht; positivity) hcc (fun t ht => ?_)
    (by simp only [h0])
  have hNt := hN' t ht
  have hd := (hNd' t ht).rpow_const (p := 1 / (ε - 1)) (Or.inl hNt.ne')
  convert hd using 1
  have hpow : N' t ^ (1 / (ε - 1) - 1) * N' t = N' t ^ (1 / (ε - 1)) := by
    rw [Real.rpow_sub_one hNt.ne']; field_simp
  rw [← hpow]
  field_simp

/-- Acemoglu, Exercise 13.26(3), MS p. 503: **the equilibrium grows too slowly**. With
`(ε−1)ρ < ηL`, the planner's growth `g^S = ηL/(ε−1) − ρ` equals `εg*` and exceeds the
equilibrium rate `g*`. (Against the printed (13.50), `g^S` would be `2g*`.) -/
theorem exercise_13_26_3_gt {ε η ρ L : ℝ} (hε : 1 < ε) (hpos : (ε - 1) * ρ < η * L) :
    η * L / (ε - 1) - ρ = ε * productVarietyG ε η ρ L ∧
      productVarietyG ε η ρ L < η * L / (ε - 1) - ρ := by
  have hε0 : 0 < ε - 1 := by linarith
  have hε1 : 0 < ε := by linarith
  have hgS : 0 < η * L / (ε - 1) - ρ := by
    rw [sub_pos, lt_div_iff₀ hε0]; linarith
  refine ⟨by unfold productVarietyG; field_simp, ?_⟩
  unfold productVarietyG
  rw [div_lt_iff₀ hε1]
  nlinarith

end ProductVarietyExercises

end Acemoglu.ExpandingVariety

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 13.21–13.23 (Acemoglu, Chapter 13)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 13.21–13.23 (MS pp. 502–503).

* `productVariety_exp_const`: `Ae^{kt}` constant in `t` with `A ≠ 0` forces `k = 0`.
* **Exercise 13.21** (lab equipment with `Ṅ = ηN^{−φ}Z`, `φ > 0`): free entry gives
  `V = N^φ/η` (`exercise_13_21_2`); along `N = N₀e^{gt}` with constant `r`, the HJB equation with
  profits `βL(0)e^{nt}` forces `φg = n` (`exercise_13_21_hjb`); so without population growth
  there is no sustained growth (`exercise_13_21_3`), and with it `g = n/φ`
  (`exercise_13_21_4`).
* **Exercise 13.22** (machines depreciating at `δ`, rented): the monopolist's rental problem with
  user cost `(r + δ)ψ` is AKMM's monopoly problem; under the normalisation `(r + δ)ψ = 1 − β`
  quantity, rental price and profit are those of §13.1 (`exercise_13_22`).
* **Exercise 13.23** (`Y = (∫y^β)^{1/β}`, `y = l`, `Ṅ = ηN^φL_R`): it is the §13.4 economy with
  `ε = 1/(1−β)` (`exercise_13_23_epsilon`); (1) with `φ = 1`, `n = 0` and CRRA `θ` the BGP has
  `L_R = (αηL − ρ)/(η(1 + θα))`, `α = (1−β)/β`, and growth `α(αηL − ρ)/(1 + θα)`, which
  depends on `θ` and `L` (`exercise_13_23_1`); (2) with `φ = 1`, `n > 0` and a constant research
  share the growth rate `ηs_RL(0)e^{nt}` rises without bound — no BGP (`exercise_13_23_2`);
  (3) with `φ < 1`, `n > 0` the BGP has `g_N = n/(1−φ)` and per-capita consumption growth
  `αn/(1−φ)`, independent of `L` (`exercise_13_23_3`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set AKMM.Growth

section VarietyExercise21

/-- If `Ae^{kt} = B` for all `t` and `A ≠ 0`, then `k = 0`. -/
theorem productVariety_exp_const {A B k : ℝ} (hA : A ≠ 0)
    (h : ∀ t, A * Real.exp (k * t) = B) : k = 0 := by
  have h0 := h 0
  have h1 := h 1
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  rw [mul_one, ← h0] at h1
  have : Real.exp k = 1 := by
    have := mul_left_cancel₀ hA (h1.trans (mul_one A).symm)
    exact this
  exact Real.exp_eq_one_iff k |>.mp this

/-- Acemoglu, Exercise 13.21(2), MS p. 502: with `Ṅ = ηN^{−φ}Z` and R&D paid in final good, free
entry `ηN^{−φ}V = 1` holds iff `V = N^φ/η` (`N, η > 0`). Factor prices and profits are those of
§13.1 (`equation_13_25`, `equation_13_26` with `L_E = L`). -/
theorem exercise_13_21_2 {η φ N V : ℝ} (hη : 0 < η) (hN : 0 < N) :
    η * N ^ (-φ) * V = 1 ↔ V = N ^ φ / η := by
  rw [Real.rpow_neg hN.le]
  have : 0 < N ^ φ := by positivity
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp

/-- Acemoglu, Exercise 13.21(3)–(4), MS p. 502: **the HJB equation pins the growth rate**. Along
`N(t) = N₀e^{gt}` (`N₀ > 0`) with free entry `V = N^φ/η` and a constant `r`, if the HJB equation
`V̇ = rV − π` holds at every date with profits `π = βL(0)e^{nt}` (`β, L(0) > 0`), then
`φg = n`. -/
theorem exercise_13_21_hjb {η φ g r n β L0 N0 : ℝ} (hN0 : 0 < N0) (hβ : 0 < β)
    (hL0 : 0 < L0)
    (hjb : ∀ t, HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ φ / η)
      (r * ((N0 * Real.exp (g * t)) ^ φ / η) - β * L0 * Real.exp (n * t)) t) :
    φ * g = n := by
  have hpow : ∀ s, (N0 * Real.exp (g * s)) ^ φ / η = N0 ^ φ / η * Real.exp (φ * g * s) := by
    intro s
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have key : ∀ t, (r - φ * g) * (N0 ^ φ / η) * Real.exp ((φ * g - n) * t) = β * L0 := by
    intro t
    have h1 := hjb t
    simp only [hpow] at h1
    have h2 := ((hasDerivAt_id' t).const_mul (φ * g)).exp.const_mul (N0 ^ φ / η)
    have hu := h1.unique h2
    have hE : Real.exp ((φ * g - n) * t) * Real.exp (n * t) = Real.exp (φ * g * t) := by
      rw [← Real.exp_add]; ring_nf
    have hEn : 0 < Real.exp (n * t) := Real.exp_pos _
    apply mul_right_cancel₀ hEn.ne'
    calc (r - φ * g) * (N0 ^ φ / η) * Real.exp ((φ * g - n) * t) * Real.exp (n * t)
        = (r - φ * g) * (N0 ^ φ / η) * Real.exp (φ * g * t) := by rw [mul_assoc _ _ (Real.exp _),
          hE]
      _ = β * L0 * Real.exp (n * t) := by linear_combination hu
  have hc : (r - φ * g) * (N0 ^ φ / η) ≠ 0 := by
    intro h0
    have := key 0
    rw [h0, zero_mul] at this
    have : 0 < β * L0 := by positivity
    linarith
  have := productVariety_exp_const hc key
  linarith

/-- Acemoglu, Exercise 13.21(3), MS p. 502: **no sustained growth without population growth**.
With constant population (`n = 0`) and `φ > 0`, the HJB equation of `exercise_13_21_hjb` along
`N = N₀e^{gt}` forces `g = 0`. -/
theorem exercise_13_21_3 {η φ g r β L N0 : ℝ} (hφ : 0 < φ) (hN0 : 0 < N0)
    (hβ : 0 < β) (hL : 0 < L)
    (hjb : ∀ t, HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ φ / η)
      (r * ((N0 * Real.exp (g * t)) ^ φ / η) - β * L * Real.exp (0 * t)) t) :
    g = 0 := by
  have := exercise_13_21_hjb hN0 hβ hL hjb
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact h

/-- Acemoglu, Exercise 13.21(4), MS p. 502: **semi-endogenous growth with population growth**.
With `L(t) = L(0)e^{nt}` and `φ > 0`, the HJB equation forces `g = n/φ`; output
`NL/(1−β)` then grows at `n/φ + n` and income per capita at `n/φ`. -/
theorem exercise_13_21_4 {η φ g r n β L0 N0 : ℝ} (hφ : 0 < φ) (hN0 : 0 < N0)
    (hβ : 0 < β) (hL0 : 0 < L0)
    (hjb : ∀ t, HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ φ / η)
      (r * ((N0 * Real.exp (g * t)) ^ φ / η) - β * L0 * Real.exp (n * t)) t) :
    g = n / φ := by
  have := exercise_13_21_hjb hN0 hβ hL0 hjb
  field_simp
  linarith

end VarietyExercise21

section VarietyExercise22

/-- Acemoglu, Exercise 13.22(2)–(3), MS p. 502: **depreciating machines, rented**. A machine
costs `ψ` and depreciates at `δ`, so the flow (user) cost of renting it out is `(r + δ)ψ`. The
monopolist facing the rental demand `R(x) = L^βx^{−β}` maximises `L^βx^{1−β} − (r + δ)ψx`: by
AKMM `eq_13_33` the optimum is `x = ((1−β)/((r+δ)ψ))^{1/β}L` at the rental price
`(r + δ)ψ/(1−β)`. Under the normalisation `(r + δ)ψ = 1 − β` (the analogue of `ψ = 1 − β`)
this is `x = L`, rental price `1` and profit `βL`, exactly as in §13.1 (`equation_13_26`). -/
theorem exercise_13_22 {β r δ ψ L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < (r + δ) * ψ)
    (hL : 0 < L) (hx : 0 ≤ x) :
    (1 * L ^ β * x ^ (1 - β) - (r + δ) * ψ * x ≤
        1 * L ^ β * romerXMon 1 β ((r + δ) * ψ) L ^ (1 - β) -
          (r + δ) * ψ * romerXMon 1 β ((r + δ) * ψ) L ∧
      1 * L ^ β * romerXMon 1 β ((r + δ) * ψ) L ^ (-β) = (r + δ) * ψ / (1 - β)) ∧
    ((r + δ) * ψ = 1 - β → romerXMon 1 β ((r + δ) * ψ) L = L ∧
      L ^ β * x ^ (1 - β) - (r + δ) * ψ * x ≤ β * L ∧ (r + δ) * ψ / (1 - β) = 1) := by
  refine ⟨eq_13_33 one_pos hβ0 hβ1 hu hL hx, fun hn => ?_⟩
  have h1β : (1 - β) ≠ 0 := by linarith
  have h26 := equation_13_26 hβ0 hβ1 hL hx
  rw [hn, spillover_XMon hβ1, div_self h1β]
  exact ⟨rfl, h26.2.1 ▸ h26.1, rfl⟩

end VarietyExercise22

section VarietyExercise23

/-- Acemoglu, Exercise 13.23, MS p. 502: with `Y = (∫₀^N y^β)^{1/β}` the elasticity of
substitution is `ε = 1/(1−β) > 1`, and `1/(ε−1) = (1−β)/β = α`; the monopoly price
`εw/(ε−1)` (`productVariety_monopoly_price`) is `w/β`. So the economy is that of §13.4 with
`ε = 1/(1−β)`. -/
theorem exercise_13_23_epsilon {β w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 < 1 / (1 - β) ∧ 1 / (1 / (1 - β) - 1) = (1 - β) / β ∧
      1 / (1 - β) * w / (1 / (1 - β) - 1) = w / β := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨by rw [lt_div_iff₀ h1β]; linarith, ?_, ?_⟩
  · have : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp; ring
    rw [this]; field_simp
  · have : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp; ring
    rw [this]; field_simp

/-- Acemoglu, Exercise 13.23(1), MS p. 503: **the BGP with `φ = 1`, `n = 0`**. With
`α = (1−β)/β`, the HJB interest rate `r = αηL − ηL_R` (`productVariety_hjb_r` with
`1/(ε−1) = α`) and the CRRA Euler equation `θg_C = r − ρ` with `g_C = αηL_R` (output
`Y = N^αL_E`) hold iff `L_R = (αηL − ρ)/(η(1 + θα))`; the growth rate
`α(αηL − ρ)/(1 + θα)` rises with `L` and falls with `θ` (for `αηL > ρ`). -/
theorem exercise_13_23_1 {α η θ ρ L LR : ℝ} (hα : 0 < α) (hη : 0 < η) (hθ : 0 < θ)
    (hpos : ρ < α * η * L) :
    (θ * (α * η * LR) = α * η * L - η * LR - ρ ↔ LR = (α * η * L - ρ) / (η * (1 + θ * α))) ∧
      StrictMono (fun L' => α * (α * η * L' - ρ) / (1 + θ * α)) ∧
      StrictAntiOn (fun θ' => α * (α * η * L - ρ) / (1 + θ' * α)) (Ioi 0) := by
  have hd : 0 < 1 + θ * α := by positivity
  refine ⟨?_, fun a b hab => ?_, fun a ha b hb hab => ?_⟩
  · rw [eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · simp only
    apply div_lt_div_of_pos_right _ hd
    have : α * η * a < α * η * b := mul_lt_mul_of_pos_left hab (by positivity)
    nlinarith
  · simp only [mem_Ioi] at ha hb
    simp only
    apply div_lt_div_of_pos_left (by nlinarith) (by positivity)
    nlinarith

/-- Acemoglu, Exercise 13.23(2), MS p. 503: **`φ = 1` with population growth has no BGP**. With
a constant research share `s_R > 0` of `L(0)e^{nt}` (`n > 0`), the growth rate of technology
`ηs_RL(0)e^{nt}` is strictly increasing and unbounded. -/
theorem exercise_13_23_2 {η sR L0 n : ℝ} (hη : 0 < η) (hsR : 0 < sR) (hL0 : 0 < L0)
    (hn : 0 < n) :
    StrictMono (fun t => η * sR * L0 * Real.exp (n * t)) ∧
      Tendsto (fun t => η * sR * L0 * Real.exp (n * t)) atTop atTop := by
  have hc : 0 < η * sR * L0 := by positivity
  refine ⟨fun a b hab => ?_, ?_⟩
  · simp only
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hn)) hc
  · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hn)).const_mul_atTop hc

/-- Acemoglu, Exercise 13.23(3), MS p. 503: **`φ < 1`, `n > 0`**. Free entry `ηN^φV = w` gives
`V = βN^{α−φ}/η`, and the HJB equation on a BGP needs `π/V ∝ N^{φ−1}L_E` constant. Along
`N = N₀e^{gt}` (`N₀ > 0`), `L_E = L_E(0)e^{nt}` (`L_E(0) ≠ 0`), if `N^{φ−1}L_E` is constant
then `g = n/(1−φ)`, and per-capita consumption `N^αL_E/L` grows at `αn/(1−φ)`: it depends on `n`
but not on `L`. -/
theorem exercise_13_23_3 {φ g n N0 LE0 κ : ℝ} (hφ : φ < 1) (hN0 : 0 < N0) (hLE0 : LE0 ≠ 0)
    (h : ∀ t, (N0 * Real.exp (g * t)) ^ (φ - 1) * (LE0 * Real.exp (n * t)) = κ) :
    g = n / (1 - φ) := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have e : ∀ t, N0 ^ (φ - 1) * LE0 * Real.exp (((φ - 1) * g + n) * t) = κ := by
    intro t
    rw [← h t, Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul,
      show ((φ - 1) * g + n) * t = g * t * (φ - 1) + n * t by ring, Real.exp_add]
    ring
  have hA : N0 ^ (φ - 1) * LE0 ≠ 0 := mul_ne_zero (by positivity) hLE0
  have := productVariety_exp_const hA e
  field_simp
  linarith

end VarietyExercise23

end Acemoglu.ExpandingVariety

set_option linter.style.longLine false
#print axioms Acemoglu.ExpandingVariety.labEquip_output
#print axioms Acemoglu.ExpandingVariety.equation_13_2
#print axioms Acemoglu.ExpandingVariety.equation_13_2_dixit_stiglitz
#print axioms Acemoglu.ExpandingVariety.labEquip_rpow_neg_inv
#print axioms Acemoglu.ExpandingVariety.equation_13_6
#print axioms Acemoglu.ExpandingVariety.labEquip_demand_revenue
#print axioms Acemoglu.ExpandingVariety.exercise_13_2
#print axioms Acemoglu.ExpandingVariety.equation_13_9
#print axioms Acemoglu.ExpandingVariety.equation_13_10_11
#print axioms Acemoglu.ExpandingVariety.equation_13_12
#print axioms Acemoglu.ExpandingVariety.equation_13_13
#print axioms Acemoglu.ExpandingVariety.equation_13_15
#print axioms Acemoglu.ExpandingVariety.labEquip_kappa
#print axioms Acemoglu.ExpandingVariety.labEquip_net_output
#print axioms Acemoglu.ExpandingVariety.labEquip_profit_lt_kappa
#print axioms Acemoglu.ExpandingVariety.labEquip_pv
#print axioms Acemoglu.ExpandingVariety.labEquip_cum_hasDerivAt
#print axioms Acemoglu.ExpandingVariety.labEquip_integral_split
#print axioms Acemoglu.ExpandingVariety.labEquip_disc_continuous
#print axioms Acemoglu.ExpandingVariety.labEquip_pv_eq
#print axioms Acemoglu.ExpandingVariety.labEquip_value_formula
#print axioms Acemoglu.ExpandingVariety.equation_13_8
#print axioms Acemoglu.ExpandingVariety.labEquip_value_nonneg
#print axioms Acemoglu.ExpandingVariety.equation_13_7_of_hjb
#print axioms Acemoglu.ExpandingVariety.exercise_13_1_step1
#print axioms Acemoglu.ExpandingVariety.exercise_13_1_step4
#print axioms Acemoglu.ExpandingVariety.labEquip_const_instance
#print axioms Acemoglu.ExpandingVariety.exercise_13_1_step1_printed_false
#print axioms Acemoglu.ExpandingVariety.exercise_13_1_step3_printed_false
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.mk
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.init
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.r_cont
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.ndot
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.z_nonneg
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.resource
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.c_pos
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.euler
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.value
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.free_entry
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.slack
#print axioms Acemoglu.ExpandingVariety.LabEquipEquilibrium.tvc
#print axioms Acemoglu.ExpandingVariety.labEquipmentEquilibrium
#print axioms Acemoglu.ExpandingVariety.labEquip_resource_iff
#print axioms Acemoglu.ExpandingVariety.labEquip_rstar
#print axioms Acemoglu.ExpandingVariety.labEquip_g
#print axioms Acemoglu.ExpandingVariety.labEquip_hjb
#print axioms Acemoglu.ExpandingVariety.labEquip_rate_no_entry
#print axioms Acemoglu.ExpandingVariety.exercise_13_4
#print axioms Acemoglu.ExpandingVariety.labEquip_rate_of_entry
#print axioms Acemoglu.ExpandingVariety.labEquip_resource_solution
#print axioms Acemoglu.ExpandingVariety.labEquip_path_of_entry
#print axioms Acemoglu.ExpandingVariety.labEquip_bgp_equilibrium
#print axioms Acemoglu.ExpandingVariety.labEquip_equilibrium_unique
#print axioms Acemoglu.ExpandingVariety.exercise_13_4_converse
#print axioms Acemoglu.ExpandingVariety.labEquip_no_entry_eqm
#print axioms Acemoglu.ExpandingVariety.labEquip_gstar
#print axioms Acemoglu.ExpandingVariety.labEquip_book_rates
#print axioms Acemoglu.ExpandingVariety.equation_13_18
#print axioms Acemoglu.ExpandingVariety.equation_13_18_rstar
#print axioms Acemoglu.ExpandingVariety.equation_13_19
#print axioms Acemoglu.ExpandingVariety.equation_13_20
#print axioms Acemoglu.ExpandingVariety.equation_13_21
#print axioms Acemoglu.ExpandingVariety.exercise_13_7
#print axioms Acemoglu.ExpandingVariety.labEquip_IsBGP
#print axioms Acemoglu.ExpandingVariety.labEquip_book_conditions
#print axioms Acemoglu.ExpandingVariety.proposition_13_2
#print axioms Acemoglu.ExpandingVariety.proposition_13_1
#print axioms Acemoglu.ExpandingVariety.exercise_13_3
#print axioms Acemoglu.ExpandingVariety.exercise_13_5_1
#print axioms Acemoglu.ExpandingVariety.exercise_13_5
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.mk
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.init
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.law
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.z_nonneg
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.resource
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.c_pos
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.r_gt
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.euler
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.value
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.value_nonneg
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.free_entry
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.slack
#print axioms Acemoglu.ExpandingVariety.LabEquipDiscreteEqm.tvc
#print axioms Acemoglu.ExpandingVariety.exercise_13_6_free_entry
#print axioms Acemoglu.ExpandingVariety.exercise_13_6_rate
#print axioms Acemoglu.ExpandingVariety.labEquip_discrete_solution
#print axioms Acemoglu.ExpandingVariety.exercise_13_6_unique
#print axioms Acemoglu.ExpandingVariety.exercise_13_6_bgp
#print axioms Acemoglu.ExpandingVariety.exercise_13_8_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_8_3
#print axioms Acemoglu.ExpandingVariety.exercise_13_8_4
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_a
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_gS
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_static
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_output
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_rpow_tangent_strict
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_kappa_lt
#print axioms Acemoglu.ExpandingVariety.equation_13_22
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_gS_gt
#print axioms Acemoglu.ExpandingVariety.proposition_13_3
#print axioms Acemoglu.ExpandingVariety.proposition_13_3_suboptimal
#print axioms Acemoglu.ExpandingVariety.exercise_13_11
#print axioms Acemoglu.ExpandingVariety.exercise_13_10_general
#print axioms Acemoglu.ExpandingVariety.varietyPlanner_ex_13_10_a
#print axioms Acemoglu.ExpandingVariety.exercise_13_10
#print axioms Acemoglu.ExpandingVariety.proposition_13_3_printed_false
#print axioms Acemoglu.ExpandingVariety.equation_13_23
#print axioms Acemoglu.ExpandingVariety.equation_13_23_no_threat
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_unit_profit
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_profit
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_profit_formula
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_profit_lt
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_ghat_lt
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_kappa
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_profit_le_kappa
#print axioms Acemoglu.ExpandingVariety.exercise_13_15_1
#print axioms Acemoglu.ExpandingVariety.varietyPolicy_bgp_welfare
#print axioms Acemoglu.ExpandingVariety.exercise_13_15_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_12_1
#print axioms Acemoglu.ExpandingVariety.exercise_13_12_2_static
#print axioms Acemoglu.ExpandingVariety.exercise_13_12_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_12_3
#print axioms Acemoglu.ExpandingVariety.exercise_13_13_1
#print axioms Acemoglu.ExpandingVariety.exercise_13_13_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_14
#print axioms Acemoglu.ExpandingVariety.exercise_13_14_share
#print axioms Acemoglu.ExpandingVariety.spillover_exp_tendsto_zero_iff
#print axioms Acemoglu.ExpandingVariety.spillover_household_bgp
#print axioms Acemoglu.ExpandingVariety.spillover_X_one
#print axioms Acemoglu.ExpandingVariety.spillover_XMon
#print axioms Acemoglu.ExpandingVariety.equation_13_25
#print axioms Acemoglu.ExpandingVariety.equation_13_26
#print axioms Acemoglu.ExpandingVariety.spillover_consumption
#print axioms Acemoglu.ExpandingVariety.equation_13_24
#print axioms Acemoglu.ExpandingVariety.equation_13_27
#print axioms Acemoglu.ExpandingVariety.equation_13_28
#print axioms Acemoglu.ExpandingVariety.equation_13_29
#print axioms Acemoglu.ExpandingVariety.spillover_LE_star_eq
#print axioms Acemoglu.ExpandingVariety.equation_13_30
#print axioms Acemoglu.ExpandingVariety.spilloverG
#print axioms Acemoglu.ExpandingVariety.spilloverR
#print axioms Acemoglu.ExpandingVariety.spillover_LR_star
#print axioms Acemoglu.ExpandingVariety.spillover_r_star
#print axioms Acemoglu.ExpandingVariety.spillover_g_star
#print axioms Acemoglu.ExpandingVariety.equation_13_31
#print axioms Acemoglu.ExpandingVariety.spillover_scale_effect
#print axioms Acemoglu.ExpandingVariety.proposition_13_4
#print axioms Acemoglu.ExpandingVariety.proposition_13_4_instance
#print axioms Acemoglu.ExpandingVariety.exercise_13_16_ode
#print axioms Acemoglu.ExpandingVariety.exercise_13_16
#print axioms Acemoglu.ExpandingVariety.exercise_13_16_tvc
#print axioms Acemoglu.ExpandingVariety.exercise_13_17_static
#print axioms Acemoglu.ExpandingVariety.exercise_13_17_growth
#print axioms Acemoglu.ExpandingVariety.exercise_13_17_optimal
#print axioms Acemoglu.ExpandingVariety.exercise_13_17_gt
#print axioms Acemoglu.ExpandingVariety.equation_13_33
#print axioms Acemoglu.ExpandingVariety.exercise_13_18
#print axioms Acemoglu.ExpandingVariety.equation_13_35
#print axioms Acemoglu.ExpandingVariety.equation_13_35_printed_false
#print axioms Acemoglu.ExpandingVariety.equation_13_36
#print axioms Acemoglu.ExpandingVariety.equation_13_37
#print axioms Acemoglu.ExpandingVariety.semiEndogG
#print axioms Acemoglu.ExpandingVariety.semiEndogR
#print axioms Acemoglu.ExpandingVariety.semiEndog_r_star
#print axioms Acemoglu.ExpandingVariety.semiEndog_r_star_printed_false
#print axioms Acemoglu.ExpandingVariety.semiEndogK
#print axioms Acemoglu.ExpandingVariety.proposition_13_5_tvc_iff
#print axioms Acemoglu.ExpandingVariety.proposition_13_5
#print axioms Acemoglu.ExpandingVariety.proposition_13_5_hypothesis_needed
#print axioms Acemoglu.ExpandingVariety.proposition_13_5_level_unique
#print axioms Acemoglu.ExpandingVariety.proposition_13_5_initial_N_printed_false
#print axioms Acemoglu.ExpandingVariety.proposition_13_5_instance
#print axioms Acemoglu.ExpandingVariety.exercise_13_19_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_19_3
#print axioms Acemoglu.ExpandingVariety.exercise_13_19_3_shares
#print axioms Acemoglu.ExpandingVariety.exercise_13_20
#print axioms Acemoglu.ExpandingVariety.productVariety_index_symm
#print axioms Acemoglu.ExpandingVariety.equation_13_48
#print axioms Acemoglu.ExpandingVariety.productVariety_priceIndex
#print axioms Acemoglu.ExpandingVariety.equation_13_43
#print axioms Acemoglu.ExpandingVariety.exercise_13_24
#print axioms Acemoglu.ExpandingVariety.equation_13_44
#print axioms Acemoglu.ExpandingVariety.exercise_13_25
#print axioms Acemoglu.ExpandingVariety.productVariety_monopoly_price
#print axioms Acemoglu.ExpandingVariety.equation_13_46
#print axioms Acemoglu.ExpandingVariety.equation_13_47
#print axioms Acemoglu.ExpandingVariety.equation_13_49
#print axioms Acemoglu.ExpandingVariety.productVariety_wage
#print axioms Acemoglu.ExpandingVariety.productVariety_hjb_r
#print axioms Acemoglu.ExpandingVariety.productVariety_V_constant_printed_false
#print axioms Acemoglu.ExpandingVariety.productVarietyLR
#print axioms Acemoglu.ExpandingVariety.productVarietyG
#print axioms Acemoglu.ExpandingVariety.proposition_13_6_bgp_iff
#print axioms Acemoglu.ExpandingVariety.productVariety_LR_pos
#print axioms Acemoglu.ExpandingVariety.proposition_13_6
#print axioms Acemoglu.ExpandingVariety.proposition_13_6_instance
#print axioms Acemoglu.ExpandingVariety.proposition_13_6_printed_false
#print axioms Acemoglu.ExpandingVariety.equation_13_50_printed_false
#print axioms Acemoglu.ExpandingVariety.productVariety_r_star_printed_false
#print axioms Acemoglu.ExpandingVariety.proposition_13_6_printed_eps_two
#print axioms Acemoglu.ExpandingVariety.exercise_13_26_1
#print axioms Acemoglu.ExpandingVariety.exercise_13_26_ode
#print axioms Acemoglu.ExpandingVariety.exercise_13_26_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_26_3
#print axioms Acemoglu.ExpandingVariety.exercise_13_26_3_gt
#print axioms Acemoglu.ExpandingVariety.productVariety_exp_const
#print axioms Acemoglu.ExpandingVariety.exercise_13_21_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_21_hjb
#print axioms Acemoglu.ExpandingVariety.exercise_13_21_3
#print axioms Acemoglu.ExpandingVariety.exercise_13_21_4
#print axioms Acemoglu.ExpandingVariety.exercise_13_22
#print axioms Acemoglu.ExpandingVariety.exercise_13_23_epsilon
#print axioms Acemoglu.ExpandingVariety.exercise_13_23_1
#print axioms Acemoglu.ExpandingVariety.exercise_13_23_2
#print axioms Acemoglu.ExpandingVariety.exercise_13_23_3
