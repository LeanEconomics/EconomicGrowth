/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMGrowth.RomerPlanner
import AKMMGrowth.Jones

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
