/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluDirectedTechnicalChange.DirectedBGP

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
