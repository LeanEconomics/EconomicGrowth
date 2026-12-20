/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologicalChange.DixitStiglitz

/-! # A continuum of varieties, free entry and limit prices (Acemoglu §12.4.2, §12.4.4)

Acemoglu, *Introduction to Modern Economic Growth*, §12.4.2 and §12.4.4, MS pp. 463–466, with
Exercise 12.13 (MS p. 471).

* **Continuum** (p. 463): with a constant price on `[0, N]`,
  `P = (∫₀ᴺ p^{1−ε})^{1/(1−ε)} = N^{−1/(ε−1)}p` (`claim_12_4_2_index`); the CES index of an
  equal split of `C̄` is `N^{1/(ε−1)}C̄` (`claim_12_4_2_love_of_variety`); a single variety's price
  does not affect `P` (`claim_12_4_2_negligible`).
* **Profits and (12.16)** (p. 464): `π = (m − g)/(εN)` (`claim_12_4_2_profit`); the printed
  `π = ψ(m − g)/(εN)` is wrong (`claim_12_4_2_profit_printed_false`); the free-entry condition
  is `(m − g(N^{−1/(ε−1)}εψ/(ε − 1), m))/(εN) = μ` (`equation_12_16`), not the printed one with
  the extra `ψ` (`equation_12_16_printed_false`).
* **Limit prices** (pp. 465–466): against a fringe with unit cost `γψ`, `γ > 1`, the monopoly
  price is unconstrained iff `γ ≥ ε/(ε − 1)` (`claim_12_4_4_unconstrained`), otherwise the
  firm charges `γψ` (`claim_12_4_4_limit`); profits are `(γ − 1)(m − g)/(γN)` with
  `P = N^{−1/(ε−1)}γψ` and the corrected entry condition (`claim_12_4_4_entry`); the printed
  entry condition is wrong (`claim_12_4_4_entry_printed_false`).
* **Exercise 12.13** with `U = C + v(y)` (the printed `Cv + (y)`), `v(y) = y^{1−α}/(1 − α)`: the
  household's `g(P, m) = P^{1/α}` (`exercise_12_13_household`); the planner controlling prices
  chooses the equilibrium firm scale `ψc = (ε − 1)μ` and `N^{1/(ε−1)}(m − εμN)^α = ψ`
  (`exercise_12_13_1`); the free-entry equilibrium has the same scale and
  `N^{1/(ε−1)}(m − εμN)^α = εψ/(ε − 1)` (`exercise_12_13_3`).
-/

namespace Acemoglu.TechnologicalChange

open Set Filter Topology MeasureTheory

/-! ### A continuum of varieties (p. 463) -/

/-- The ideal price index over a continuum `[0, N]` of varieties with prices `p(i)`. -/
noncomputable def contPriceIndex (ε N : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ i in (0 : ℝ)..N, p i ^ (1 - ε)) ^ (1 / (1 - ε))

/-- The CES index over a continuum `[0, N]` of varieties with consumption `c(i)`. -/
noncomputable def contIndex (ε N : ℝ) (c : ℝ → ℝ) : ℝ :=
  (∫ i in (0 : ℝ)..N, c i ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))

/-- Acemoglu, §12.4.2, MS p. 463: with every variety in `[0, N]` priced at `p > 0`,
`P = N^{−1/(ε−1)}p`, as in (12.15). -/
theorem claim_12_4_2_index {ε N p : ℝ} (hε : 1 < ε) (hN : 0 < N) (hp : 0 < p) :
    contPriceIndex ε N (fun _ => p) = N ^ (-1 / (ε - 1)) * p := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε2 : 1 - ε ≠ 0 := by linarith
  rw [contPriceIndex, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    Real.mul_rpow hN.le (Real.rpow_nonneg hp.le _), one_div,
    Real.rpow_rpow_inv hp.le hε2]
  congr 2
  field_simp
  ring

/-- Acemoglu, §12.4.2, MS p. 463 (love of variety with a continuum): spreading `C̄ > 0` evenly
over `[0, N]` gives `C = N^{1/(ε−1)}C̄`. -/
theorem claim_12_4_2_love_of_variety {ε N Cbar : ℝ} (hε : 1 < ε) (hN : 0 < N) (hC : 0 < Cbar) :
    contIndex ε N (fun _ => Cbar / N) = N ^ (1 / (ε - 1)) * Cbar := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := by linarith
  have hq : 0 < Cbar / N := div_pos hC hN
  rw [contIndex, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    Real.mul_rpow hN.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
  rw [show (ε - 1) / ε * (ε / (ε - 1)) = 1 by field_simp, Real.rpow_one]
  have e : ε / (ε - 1) = 1 / (ε - 1) + 1 := by field_simp; ring
  rw [e, Real.rpow_add_one hN.ne']
  field_simp

/-- Acemoglu, §12.4.2, MS p. 464: "the supplier of each variety is infinitesimal" — changing the
price of one variety `i` leaves the price index unchanged. -/
theorem claim_12_4_2_negligible (ε N : ℝ) (p : ℝ → ℝ) (i x : ℝ) :
    contPriceIndex ε N (Function.update p i x) = contPriceIndex ε N p := by
  unfold contPriceIndex
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume i] with t ht _
  rw [Function.update_of_ne ht]

/-- Acemoglu, §12.4.2, MS p. 464: each firm's profit with a continuum of varieties at the
markup price, `C = (m − g)/P` and `P = N^{−1/(ε−1)}εψ/(ε − 1)`: `π = (m − g)/(εN)` (the same
algebra as `claim_12_4_1_profit`; `E = m − g(P, m)`). -/
theorem claim_12_4_2_profit {ε ψ N E : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hN : 0 < N) :
    (dsMarkupPrice ε ψ - ψ) * dsDemand ε (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)
        (E / (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) (dsMarkupPrice ε ψ) = E / (ε * N) :=
  (claim_12_4_1_profit (E := E) hε hψ hN).2.1

/-- Acemoglu, §12.4.2, MS p. 464, false as printed: the continuum profit is not
`ψ(m − g)/(εN)`. With `ε = 2`, `ψ = 2`, `N = 1`, `m − g = 1`: `π = 1/2`, the printed formula
gives `1`. -/
theorem claim_12_4_2_profit_printed_false :
    ¬ ∀ ε ψ N E : ℝ, 1 < ε → 0 < ψ → 0 < N →
      (dsMarkupPrice ε ψ - ψ) * dsDemand ε (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)
        (E / (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) (dsMarkupPrice ε ψ) =
          ψ * E / (ε * N) := by
  intro h
  have h1 := h 2 2 1 1 (by norm_num) (by norm_num) one_pos
  rw [claim_12_4_2_profit (by norm_num) (by norm_num) one_pos] at h1
  norm_num at h1

/-- Acemoglu, equation (12.16), MS p. 464, corrected: with free entry at fixed cost `μ`, the
zero-profit condition is `(m − g(N^{−1/(ε−1)}εψ/(ε − 1), m))/(εN) = μ`. -/
theorem equation_12_16 {ε ψ N μ m : ℝ} {g : ℝ → ℝ → ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hN : 0 < N) :
    let P := N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ
    ((dsMarkupPrice ε ψ - ψ) * dsDemand ε P ((m - g P m) / P) (dsMarkupPrice ε ψ) = μ ↔
      (m - g P m) / (ε * N) = μ) := by
  intro P
  rw [claim_12_4_2_profit hε hψ hN]

/-- Acemoglu, equation (12.16), MS p. 464, false as printed: the printed condition
`ψ(m − g)/(εN) = μ` differs from the zero-profit condition. With `g ≡ 0`, `m = 1`, `ε = 2`,
`ψ = 2`, `μ = 1/2`, profits are zero at `N = 1`, where the printed condition fails. -/
theorem equation_12_16_printed_false :
    (dsMarkupPrice 2 2 - 2) * dsDemand 2 ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 2)
        ((1 - 0) / ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 2)) (dsMarkupPrice 2 2) =
        1 / 2 ∧
      ¬ (2 * (1 - 0) / (2 * 1) : ℝ) = 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  rw [claim_12_4_2_profit (by norm_num) (by norm_num) one_pos]
  norm_num

/-! ### Limit prices with a competitive fringe (pp. 465–466) -/

/-- A monopolist's profit when a fringe can supply the same variety at unit cost `γψ`
(Bertrand within the variety, ties to the monopolist): it sells the demand `(p/P)^{−ε}C` only if
`p ≤ γψ`. -/
noncomputable def fringeProfit (ε P C ψ γ p : ℝ) : ℝ :=
  (p - ψ) * (if p ≤ γ * ψ then dsDemand ε P C p else 0)

/-- The iso-elastic profit `(p − ψ)p^{−ε}` is strictly increasing on `[ψ, εψ/(ε − 1)]`. -/
theorem ds_profit_strictMonoOn {ε ψ : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) :
    StrictMonoOn (fun p => (p - ψ) * p ^ (-ε)) (Icc ψ (dsMarkupPrice ε ψ)) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun p => (p - ψ) * p ^ (-ε))
      (1 * x ^ (-ε) + (x - ψ) * (-ε * x ^ (-ε - 1))) x := fun x hx =>
    ((hasDerivAt_id x).sub_const ψ).mul (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx
    exact (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [(hd x hx0).deriv]
    have e : x ^ (-ε) = x ^ (-ε - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne']; ring_nf
    rw [e]
    have hpos : 0 < x ^ (-ε - 1) := Real.rpow_pos_of_pos hx0 _
    have hlt : (ε - 1) * x < ε * ψ := by
      have := hx.2
      rw [dsMarkupPrice, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at this
      linarith
    nlinarith

/-- `(p/P)^{−ε}C = P^εC·p^{−ε}` for `p, P > 0`. -/
theorem ds_demand_eq {ε P C p : ℝ} (hP : 0 < P) (hp : 0 < p) :
    dsDemand ε P C p = P ^ ε * C * p ^ (-ε) := by
  rw [dsDemand, Real.div_rpow hp.le hP.le, Real.rpow_neg hP.le, Real.rpow_neg hp.le]
  field_simp

/-- Acemoglu, §12.4.4, MS p. 465, the unconstrained case: if `γ ≥ ε/(ε − 1)`, the monopoly
price `εψ/(ε − 1)` is at most `γψ` (so the fringe cannot profitably produce, `pᴹ − γψ ≤ 0`) and
it maximises the monopolist's profit against the fringe over all `p > 0`. -/
theorem claim_12_4_4_unconstrained {ε P C ψ γ : ℝ} (hε : 1 < ε) (hP : 0 < P) (hC : 0 < C)
    (hψ : 0 < ψ) (hγ : ε / (ε - 1) ≤ γ) :
    dsMarkupPrice ε ψ - γ * ψ ≤ 0 ∧
      ∀ p, 0 < p → fringeProfit ε P C ψ γ p ≤ fringeProfit ε P C ψ γ (dsMarkupPrice ε ψ) := by
  have hle : dsMarkupPrice ε ψ ≤ γ * ψ := by
    rw [dsMarkupPrice]; exact mul_le_mul_of_nonneg_right hγ hψ.le
  obtain ⟨-, hmax, -, -⟩ := equation_12_14 hε hP hC hψ
  refine ⟨by linarith, fun p hp => ?_⟩
  unfold fringeProfit
  simp only [hle, ↓reduceIte]
  split_ifs
  · exact hmax p hp
  · rw [mul_zero]
    have := hmax ψ hψ
    rw [sub_self, zero_mul] at this
    exact this

/-- Acemoglu, §12.4.4, MS pp. 465–466, the limit price: if `1 < γ < ε/(ε − 1)`, then
`γψ < εψ/(ε − 1)` and `p = γψ` maximises the monopolist's profit against the fringe over all
`p > 0`. -/
theorem claim_12_4_4_limit {ε P C ψ γ : ℝ} (hε : 1 < ε) (hP : 0 < P) (hC : 0 < C) (hψ : 0 < ψ)
    (hγ1 : 1 < γ) (hγ : γ < ε / (ε - 1)) :
    γ * ψ < dsMarkupPrice ε ψ ∧
      ∀ p, 0 < p → fringeProfit ε P C ψ γ p ≤ fringeProfit ε P C ψ γ (γ * ψ) := by
  have hlt : γ * ψ < dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; exact mul_lt_mul_of_pos_right hγ hψ
  have hk : 0 < P ^ ε * C := mul_pos (Real.rpow_pos_of_pos hP _) hC
  have hγψ : ψ < γ * ψ := by nlinarith
  have hv0 : fringeProfit ε P C ψ γ (γ * ψ) = (γ * ψ - ψ) * dsDemand ε P C (γ * ψ) := by
    unfold fringeProfit; simp only [le_refl, ↓reduceIte]
  have hγψ0 : 0 < γ * ψ := by linarith
  have hval : (γ * ψ - ψ) * dsDemand ε P C (γ * ψ) =
      P ^ ε * C * ((γ * ψ - ψ) * (γ * ψ) ^ (-ε)) := by
    rw [ds_demand_eq hP hγψ0]; ring
  have hposv : 0 < (γ * ψ - ψ) * dsDemand ε P C (γ * ψ) := by
    rw [hval]
    have : 0 < (γ * ψ) ^ (-ε) := Real.rpow_pos_of_pos hγψ0 _
    have : 0 < γ * ψ - ψ := by linarith
    positivity
  refine ⟨hlt, fun p hp => ?_⟩
  rw [hv0]
  unfold fringeProfit
  split_ifs with h
  · rcases le_or_gt p ψ with h1 | h1
    · have : (p - ψ) * dsDemand ε P C p ≤ 0 := by
        rw [ds_demand_eq hP hp]
        have : 0 ≤ P ^ ε * C * p ^ (-ε) := by
          have := Real.rpow_pos_of_pos hp (-ε); positivity
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this
      linarith
    · rw [ds_demand_eq hP hp, hval]
      have hm := (ds_profit_strictMonoOn hε hψ).monotoneOn ⟨h1.le, by linarith⟩
        ⟨hγψ.le, hlt.le⟩ h
      have : (p - ψ) * (P ^ ε * C * p ^ (-ε)) = P ^ ε * C * ((p - ψ) * p ^ (-ε)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hm hk.le
  · rw [mul_zero]; exact hposv.le

/-- Acemoglu, §12.4.4, MS p. 466, profits and free entry under limit pricing: with every
variety priced at `γψ`, `P = N^{−1/(ε−1)}γψ`, spending `E = m − g(P, m)` and `C = E/P`, each firm
earns `π = (γ − 1)E/(γN)`; the entry condition is `(γ − 1)(m − g(N^{−1/(ε−1)}γψ, m))/(γN) = μ`. -/
theorem claim_12_4_4_entry {ε ψ γ N μ m : ℝ} {g : ℝ → ℝ → ℝ} (hε : 1 < ε) (hψ : 0 < ψ)
    (hγ : 1 < γ) (hN : 0 < N) :
    let P := N ^ (-1 / (ε - 1)) * (γ * ψ)
    (γ * ψ - ψ) * dsDemand ε P ((m - g P m) / P) (γ * ψ) = (γ - 1) * (m - g P m) / (γ * N) ∧
      ((γ * ψ - ψ) * dsDemand ε P ((m - g P m) / P) (γ * ψ) = μ ↔
        (γ - 1) * (m - g P m) / (γ * N) = μ) := by
  intro P
  have hp : 0 < γ * ψ := by nlinarith
  have h : (γ * ψ - ψ) * dsDemand ε P ((m - g P m) / P) (γ * ψ) =
      (γ - 1) * (m - g P m) / (γ * N) := by
    simp only [P]
    rw [ds_symmetric_demand hε hN hp]
    field_simp
  exact ⟨h, by rw [h]⟩

/-- Acemoglu, §12.4.4, MS p. 466, false as printed: the entry condition
`N^{−ε/(ε−1)}γψ(m − g(N^{−1/(ε−1)}εψ/(ε − 1))) = μ` is not the zero-profit condition. With
`g ≡ 0`, `m = 1`, `ε = 2`, `γ = 3/2`, `ψ = 1`, `μ = 1/3`, profits are zero at `N = 1`, where
the printed left side is `3/2`. -/
theorem claim_12_4_4_entry_printed_false :
    (3 / 2 * 1 - 1) * dsDemand 2 ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * (3 / 2 * 1))
        ((1 - 0) / ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * (3 / 2 * 1))) (3 / 2 * 1) = 1 / 3 ∧
      (1 : ℝ) ^ (-(2 : ℝ) / ((2 : ℝ) - 1)) * (3 / 2 * 1) * (1 - 0) ≠ 1 / 3 := by
  obtain ⟨h, -⟩ := claim_12_4_4_entry (ε := 2) (ψ := 1) (γ := 3 / 2) (N := 1) (μ := 1 / 3)
    (m := 1) (g := fun _ _ => 0) (by norm_num) one_pos (by norm_num) one_pos
  refine ⟨?_, ?_⟩
  · rw [h]; norm_num
  · rw [Real.one_rpow]; norm_num

/-! ### Exercise 12.13 (p. 471) -/

/-- The utility `v(y) = y^{1−α}/(1 − α)` of Exercise 12.13. -/
noncomputable def ex13v (α y : ℝ) : ℝ := y ^ (1 - α) / (1 - α)

/-- `v` lies below its tangent: `v(y) ≤ v(y*) + y*^{−α}(y − y*)` for `y ≥ 0`, `y* > 0`,
`0 < α < 1` (Bernoulli's inequality). -/
theorem ex13v_tangent {α y ys : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y) (hys : 0 < ys) :
    ex13v α y ≤ ex13v α ys + ys ^ (-α) * (y - ys) := by
  have hb := rpow_one_add_le_one_add_mul_self (s := y / ys - 1) (p := 1 - α)
    (by have := div_nonneg hy hys.le; linarith) (by linarith) (by linarith)
  rw [add_sub_cancel] at hb
  have hys' : 0 < ys ^ (1 - α) := Real.rpow_pos_of_pos hys _
  have hy' : y ^ (1 - α) = ys ^ (1 - α) * (y / ys) ^ (1 - α) := by
    rw [← Real.mul_rpow hys.le (div_nonneg hy hys.le), mul_div_cancel₀ _ hys.ne']
  have hm : ys ^ (-α) = ys ^ (1 - α) / ys := by
    rw [← Real.rpow_sub_one hys.ne']; ring_nf
  unfold ex13v
  rw [hy', hm]
  have h1α : 0 < 1 - α := by linarith
  rw [div_add' _ _ _ h1α.ne', div_le_div_iff_of_pos_right h1α]
  have := mul_le_mul_of_nonneg_left hb hys'.le
  have e : ys ^ (1 - α) * (1 + (1 - α) * (y / ys - 1)) =
      ys ^ (1 - α) + (1 - α) * (ys ^ (1 - α) / ys * (y - ys)) := by
    field_simp
  linarith

/-- Acemoglu, Exercise 12.13, MS p. 471, the household (with `U = C + v(y)`, the misprinted
`Cv + (y)`): for `P > 0`, `0 < α < 1`, the choice `y = P^{1/α}` maximises
`(m − y)/P + v(y)` over all `y ≥ 0`, so `g(P, m) = P^{1/α}` in (12.12) (when `P^{1/α} < m`), and
`v′(y) = y^{−α} = 1/P` there. -/
theorem exercise_12_13_household {α P m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hP : 0 < P) :
    (P ^ (1 / α)) ^ (-α) = 1 / P ∧
      ∀ y, 0 ≤ y → (m - y) / P + ex13v α y ≤ (m - P ^ (1 / α)) / P + ex13v α (P ^ (1 / α)) := by
  have hys : 0 < P ^ (1 / α) := Real.rpow_pos_of_pos hP _
  have hd : (P ^ (1 / α)) ^ (-α) = 1 / P := by
    rw [← Real.rpow_mul hP.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one,
      one_div]
  refine ⟨hd, fun y hy => ?_⟩
  have := ex13v_tangent hα0 hα1 hy hys
  rw [hd] at this
  have e : (m - y) / P = (m - P ^ (1 / α)) / P - 1 / P * (y - P ^ (1 / α)) := by ring
  rw [e]
  linarith

/-- Acemoglu, Exercise 12.13(1), MS p. 471: the planner controlling prices chooses `N > 0`
varieties and total variety output `X > 0` (each variety `c = X/N`, costing `ψc + μ`) to
maximise `W = N^{1/(ε−1)}X + v(m − ψX − μN)`. At an interior maximum (`y = m − ψX − μN > 0`) the
first-order conditions give the equilibrium firm scale `ψc = (ε − 1)μ`, hence `y = m − εμN`, and
`N^{1/(ε−1)}y^α = ψ`. -/
theorem exercise_12_13_1 {ε ψ μ m α N X : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hα1 : α < 1)
    (hN : 0 < N) (hX : 0 < X) (hy : 0 < m - ψ * X - μ * N)
    (hmax : ∀ N' X', 0 < N' → 0 < X' → 0 < m - ψ * X' - μ * N' →
      N' ^ (1 / (ε - 1)) * X' + ex13v α (m - ψ * X' - μ * N') ≤
        N ^ (1 / (ε - 1)) * X + ex13v α (m - ψ * X - μ * N)) :
    ψ * (X / N) = (ε - 1) * μ ∧ m - ψ * X - μ * N = m - ε * μ * N ∧
      N ^ (1 / (ε - 1)) * (m - ψ * X - μ * N) ^ α = ψ := by
  set y := m - ψ * X - μ * N with hydef
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hv : ∀ z, 0 < z → HasDerivAt (ex13v α) (z ^ (-α)) z := by
    intro z hz
    have := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hz.ne')).div_const (1 - α)
    unfold ex13v
    refine this.congr_deriv ?_
    rw [show (1 - α - 1) = -α by ring]
    field_simp
  -- the first-order condition in `X`
  have hX0 : N ^ (1 / (ε - 1)) - ψ * y ^ (-α) = 0 := by
    have hpath : HasDerivAt (fun X' => m - ψ * X' - μ * N) (-ψ) X := by
      simpa using ((hasDerivAt_id X).const_mul ψ).const_sub m |>.sub_const (μ * N)
    have hd := ((hasDerivAt_id X).const_mul (N ^ (1 / (ε - 1)))).add
      ((hv y hy).comp X hpath)
    have hloc : IsLocalMax (fun X' => N ^ (1 / (ε - 1)) * X' + ex13v α (m - ψ * X' - μ * N))
        X := by
      have hc : ContinuousAt (fun X' => m - ψ * X' - μ * N) X := hpath.continuousAt
      have hev : ∀ᶠ X' in 𝓝 X, 0 < X' ∧ 0 < m - ψ * X' - μ * N :=
        (lt_mem_nhds hX).and (hc.eventually (lt_mem_nhds hy))
      filter_upwards [hev] with X' hX'
      exact hmax N X' hN hX'.1 hX'.2
    have := hloc.hasDerivAt_eq_zero hd
    simp only [mul_one] at this
    linarith
  -- the first-order condition in `N`
  have hN0 : 1 / (ε - 1) * N ^ (1 / (ε - 1) - 1) * X - μ * y ^ (-α) = 0 := by
    have hpath : HasDerivAt (fun N' => m - ψ * X - μ * N') (-μ) N := by
      simpa using ((hasDerivAt_id N).const_mul μ).const_sub (m - ψ * X)
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 / (ε - 1)) (Or.inl hN.ne')).mul_const X).add
      ((hv y hy).comp N hpath)
    have hloc : IsLocalMax (fun N' => N' ^ (1 / (ε - 1)) * X + ex13v α (m - ψ * X - μ * N'))
        N := by
      have hc : ContinuousAt (fun N' => m - ψ * X - μ * N') N := hpath.continuousAt
      have hev : ∀ᶠ N' in 𝓝 N, 0 < N' ∧ 0 < m - ψ * X - μ * N' :=
        (lt_mem_nhds hN).and (hc.eventually (lt_mem_nhds hy))
      filter_upwards [hev] with N' hN'
      exact hmax N' X hN'.1 hX hN'.2
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  have hNa : 0 < N ^ (1 / (ε - 1)) := Real.rpow_pos_of_pos hN _
  have hya : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy _
  rw [Real.rpow_sub_one hN.ne'] at hN0
  have hyv : y ^ (-α) = N ^ (1 / (ε - 1)) / ψ := by
    rw [eq_div_iff hψ.ne']; linarith
  have hscale : ψ * (X / N) = (ε - 1) * μ := by
    rw [hyv] at hN0
    have h1 : N ^ (1 / (ε - 1)) * (X / N) / (ε - 1) = N ^ (1 / (ε - 1)) * μ / ψ := by
      have e1 : 1 / (ε - 1) * (N ^ (1 / (ε - 1)) / N) * X =
          N ^ (1 / (ε - 1)) * (X / N) / (ε - 1) := by ring
      have e2 : μ * (N ^ (1 / (ε - 1)) / ψ) = N ^ (1 / (ε - 1)) * μ / ψ := by ring
      linarith
    rw [div_eq_div_iff hε1 hψ.ne'] at h1
    have h2 : N ^ (1 / (ε - 1)) * (X / N * ψ) = N ^ (1 / (ε - 1)) * (μ * (ε - 1)) := by
      linarith
    have := mul_left_cancel₀ hNa.ne' h2
    linarith
  refine ⟨hscale, ?_, ?_⟩
  · have : ψ * X = (ε - 1) * μ * N := by
      field_simp at hscale; linarith
    rw [hydef]; linarith
  · have hyy : y ^ α * y ^ (-α) = 1 := by
      rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
    rw [hyv] at hyy
    field_simp at hyy
    linarith

/-- Acemoglu, Exercise 12.13(3), MS p. 471: in the free-entry equilibrium with the markup price,
`P = N^{−1/(ε−1)}εψ/(ε − 1)`, zero profits `(p − ψ)c = μ` give the same firm scale
`ψc = (ε − 1)μ`; with the household's `y = g(P, m) = P^{1/α}` the condition (12.16)
`(m − y)/(εN) = μ` reads `y = m − εμN`, and `y^α = P` gives
`N^{1/(ε−1)}y^α = εψ/(ε − 1)` — compared with `ψ` for the planner (`exercise_12_13_1`), the
markup `ε/(ε − 1)` drives the difference. -/
theorem exercise_12_13_3 {ε ψ μ m α N c : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hα0 : 0 < α)
    (hN : 0 < N) :
    ((dsMarkupPrice ε ψ - ψ) * c = μ ↔ ψ * c = (ε - 1) * μ) ∧
      ((m - (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) ^ (1 / α)) / (ε * N) = μ ↔
        (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) ^ (1 / α) = m - ε * μ * N) ∧
      N ^ (1 / (ε - 1)) * ((N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) ^ (1 / α)) ^ α =
        ε / (ε - 1) * ψ := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hpm : 0 < dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; have : 0 < ε - 1 := by linarith
    positivity
  have hP : 0 < N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ :=
    mul_pos (Real.rpow_pos_of_pos hN _) hpm
  refine ⟨?_, ?_, ?_⟩
  · have e : dsMarkupPrice ε ψ - ψ = ψ / (ε - 1) := by
      rw [dsMarkupPrice]; field_simp; ring
    rw [e]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  · have : 0 < ε * N := mul_pos (by linarith) hN
    rw [div_eq_iff this.ne']
    constructor <;> intro h <;> linarith
  · rw [← Real.rpow_mul hP.le, show 1 / α * α = 1 by field_simp, Real.rpow_one, ← mul_assoc,
      ← Real.rpow_add hN, show 1 / (ε - 1) + -1 / (ε - 1) = 0 by ring, Real.rpow_zero, one_mul,
      dsMarkupPrice]

end Acemoglu.TechnologicalChange
